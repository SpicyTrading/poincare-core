/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Covering.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen
import PoincareCore.Part172
import PoincareCore.Part173
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => BorelSpace
local notation:max "Qh" => ContMDiffOn
local notation:max "Qi" => ConnectedSpace
local notation:max "Qj" => IsCompact
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => Diffeomorph
local notation:max "Qm" => ContDiffAt
local notation:max "Qn" => Continuous
local notation:max "Qo" => NormedAddCommGroup
local notation:max "Qp" => DifferentiableAt
local notation:max "Qq" => ContDiffOn
local notation:max "Qr" => HasDerivAt
local notation:max "Qs" => NormedSpace
local notation:max "Qt" => PreconnectedSpace
local notation:max "Qu" => ContinuousOn
local notation:max "Qv" => HasDerivWithinAt
local notation:max "Qw" => ContDiff
local notation:max "Qx" => TangentBundle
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
def aeOp : aGH.{u} where
  transport n {X} _ := dLI X n
  naturality := by
    intro n X Y _ _ f x y p a
    refine Quotient.inductionOn a ?_
    intro a
    exact Quotient.sound (GenLoop.aeOq p a f)
theorem u1u :
    Nonempty aGH.{u} :=
  ⟨aeOp⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
namespace PoincareMT.Proofs.M59.b38
variable {S X : Type*} [Qb S] [T2Space S] [Qb X]
  (q : b38 (Fin 1) S) {x : X}
theorem aeOL
    (hcomm : ∀ a b : FundamentalGroup X x, a * b = b * a)
    {f g : GenLoop (Fin 1) X x} (h : (q.descend f).Homotopic (q.descend g)) :
    GenLoop.Homotopic f g := by
  obtain ⟨H⟩ := h
  let p := genLoopEquivOfUnique (Fin 1) f
  let r := genLoopEquivOfUnique (Fin 1) g
  let K : p.toContinuousMap.Homotopy r.toContinuousMap := {
    toFun v := H (v.1, q.map (fun _ => v.2))
    continuous_toFun := by fun_prop
    map_zero_left := fun t => (H.apply_zero _).trans (q.dwE f _)
    map_one_left := fun t => (H.apply_one _).trans (q.dwE g _) }
  have hK : ∀ t, K (t, 0) = K (t, 1) := by
    intro t
    change H (t, q.map (fun _ => 0)) = H (t, q.map (fun _ => 1))
    rw [q.cf7 _ ⟨0, Or.inl rfl⟩,
      q.cf7 _ ⟨0, Or.inr rfl⟩]
  have hp := Path.aeOV hcomm p r K hK
  have he : (⟦f⟧ : HomotopyGroup (Fin 1) X x) = ⟦g⟧ :=
    (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).injective (Quotient.sound hp)
  exact Quotient.exact he
end PoincareMT.Proofs.M59.b38
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
namespace PoincareMT.Proofs.M59
open PoincareMT.Proofs.M02
variable {N P S X Y : Type*} [Qb X] [Qb Y]
  {x : X} {y : Y}
def e7X (N : Type*) (f : C(X, Y)) (h : f x = y) :
    C(GenLoop N X x, GenLoop N Y y) :=
  ⟨a2q f h,
    ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val).subtype_mk _⟩
theorem fBH (N : Type*) (f : C(X, Y)) (h : f x = y) :
    e7X N f h GenLoop.const = GenLoop.const := by ext v; exact h
def cFO (S : Type*) [Qb S] (f : C(X, Y)) : C(C(S, X), C(S, Y)) :=
  ⟨ContinuousMap.comp f, ContinuousMap.continuous_postcomp f⟩
theorem djf (S : Type*) [Qb S]
    (f : C(X, Y)) (h : f x = y) :
    cFO S f (ContinuousMap.const S x) = ContinuousMap.const S y := by
  ext z
  exact h
theorem sjP (f : C(X, Y)) (h : f x = y)
    (a : GenLoop N (GenLoop P X x) GenLoop.const) :
    GenLoop.genLoopGenLoopEquiv y
      (a2q (e7X P f h) (fBH P f h) a) =
    a2q f h (GenLoop.genLoopGenLoopEquiv x a) := by ext v; rfl
theorem sjQ (e : N ≃ P) (f : C(X, Y)) (h : f x = y)
    (a : GenLoop N X x) :
    GenLoop.congr y e (a2q f h a) = a2q f h (GenLoop.congr x e a) := by
  ext v
  rfl
section Descent
variable [Qb S] [T2Space S] (q : b38 P S)
theorem aePl (f : C(X, Y)) (h : f x = y) (a : GenLoop P X x) :
    q.descend (a2q f h a) = f.comp (q.descend a) := by
  ext z
  obtain ⟨v, rfl⟩ := q.surjective z
  change q.descend (a2q f h a) (q.map v) = f (q.descend a (q.map v))
  rw [q.dwE, q.dwE]
  rfl
theorem sjR (f : C(X, Y)) (h : f x = y)
    (a : HomotopyGroup N (GenLoop P X x) GenLoop.const) :
    beL N q.eGB q.eGC
      (beL N (e7X P f h) (fBH P f h) a) =
    beL N (cFO S f) (djf S f h)
      (beL N q.eGB q.eGC a) := by
  refine Quotient.inductionOn a fun a => ?_
  apply congrArg (fun b => (⟦b⟧ : HomotopyGroup N C(S, Y) (ContinuousMap.const S y)))
  ext v z
  exact ContinuousMap.congr_fun (aePl q f h (a v)) z
end Descent
end PoincareMT.Proofs.M59
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory
open scoped Simplicial MonoidalCategory
universe u
namespace PoincareMT.Proofs.M59
variable {J : Type u} [PartialOrder J]
  (s : Finset J) (v : J) (hv : v ∈ s) (hmin : ∀ j ∈ s, v ≤ j)
def gj3 {n : ℕ} (z : (buI s).toSSet _⦋n⦌) :
    (buI s).toSSet _⦋n + 1⦌ := by
  refine ⟨z.val.precomp (homOfLE (hmin _ (z.property 0))), ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact hv
  | succ i => exact z.property i
theorem aeQP {n : ℕ} (z : (buI s).toSSet _⦋n⦌) :
    (buI s).toSSet.δ 0 (gj3 s v hv hmin z) = z := by
  apply Subtype.ext
  apply nerve.ext_of_isThin
  funext i
  rfl
theorem aeQQ {n : ℕ} (i : Fin (n + 2))
    (z : (buI s).toSSet _⦋n + 1⦌) :
    (buI s).toSSet.δ i.succ (gj3 s v hv hmin z) =
      gj3 s v hv hmin ((buI s).toSSet.δ i z) := by
  apply Subtype.ext
  apply nerve.ext_of_isThin
  funext j
  change ComposableArrows.Precomp.obj z.val v (i.succ.succAbove j) =
    ComposableArrows.Precomp.obj ((nerve J).δ i z.val) v j
  cases j using Fin.cases with
  | zero => rw [Fin.succ_succAbove_zero]; rfl
  | succ j => rw [Fin.succ_succAbove_succ]; rfl
theorem aeQR {n : ℕ} (i : Fin (n + 1))
    (z : (buI s).toSSet _⦋n⦌) :
    (buI s).toSSet.σ i.succ (gj3 s v hv hmin z) =
      gj3 s v hv hmin ((buI s).toSSet.σ i z) := by
  apply Subtype.ext
  apply nerve.ext_of_isThin
  funext j
  change ComposableArrows.Precomp.obj z.val v (i.succ.predAbove j) =
    ComposableArrows.Precomp.obj ((nerve J).σ i z.val) v j
  cases j using Fin.cases with
  | zero => rw [Fin.predAbove_right_zero]; rfl
  | succ j => rw [Fin.succ_predAbove_succ]; rfl
def skx : (buI s).toSSet _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ v, fun _ => hv⟩
theorem aeQS (z : (buI s).toSSet _⦋0⦌) :
    (buI s).toSSet.δ 1 (gj3 s v hv hmin z) =
      skx s v hv := by
  apply Subtype.ext
  apply nerve.ext_of_isThin
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i
def g5e (F : Type u) : SimplicialObject.Augmented (Type u) where
  left := (SimplicialObject.const (Type u)).obj F ⊗ (buI s).toSSet
  right := F
  hom := { app _ := ↾Prod.fst }
def aeQg (F : Type u) :
    SimplicialObject.Augmented.ExtraDegeneracy (g5e s F) where
  s' := ↾fun a => (a, skx s v hv)
  s _ := ↾fun z => (z.1, gj3 s v hv hmin z.2)
  s'_comp_ε := rfl
  s₀_comp_δ₁ := by
    apply ConcreteCategory.hom_ext
    intro z
    exact Prod.ext rfl (aeQS s v hv hmin z.2)
  s_comp_δ₀ n := by
    apply ConcreteCategory.hom_ext
    intro z
    exact Prod.ext rfl (aeQP s v hv hmin z.2)
  s_comp_δ n i := by
    apply ConcreteCategory.hom_ext
    intro z
    exact Prod.ext rfl (aeQQ s v hv hmin i z.2)
  s_comp_σ n i := by
    apply ConcreteCategory.hom_ext
    intro z
    exact Prod.ext rfl (aeQR s v hv hmin i z.2)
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
theorem qQ9 (J : Type u) [PartialOrder J] [Finite J] (n : ℕ) :
    Finite ((nerve J) _⦋n⦌) :=
  Finite.of_injective (fun s : (nerve J) _⦋n⦌ => s.obj)
    (fun _ _ h => nerve.ext_of_isThin h)
theorem aeQa (J : Type u) [PartialOrder J] [Fintype J] :
    (nerve J).HasDimensionLT (Fintype.card J) where
  degenerate_eq_top n hn := by
    apply Set.eq_univ_of_forall
    intro s
    apply ((nerve J).mem_degenerate_iff_notMem_nonDegenerate s).mpr
    intro hs
    exact (Nat.not_lt_of_ge hn) (aeQb J ⟨s, hs⟩)
variable {E X : Type u} [Qb E] [Qb X]
  [CompactSpace E] [T2Space X] (p : C(E, X)) (hp : IsCoveringMap p)
  (J : Type u) [PartialOrder J]
  (χ : nerve J ⟶ TopCat.toSSet.obj (TopCat.of X))
include hp
theorem aeNT [Finite J] (n : ℕ) :
    Finite ((co8 p (nerve J) χ).nonDegenerate n) := by
  let := qQ9 J n
  let := qRa p (nerve J) χ hp n
  exact inferInstance
omit [CompactSpace E] [T2Space X] in
theorem aeNZ [Fintype J] (n : ℕ)
    (hn : Fintype.card J ≤ n) :
    IsZero (((co8 p (nerve J) χ).normalizedChainComplex
      akY.{u}).X n) := by
  let := aeQa J
  let := aeQc p (nerve J) χ hp (Fintype.card J)
  exact (co8 p (nerve J) χ).isZero_normalizedChainComplex_X_of_hasDimensionLT
    akY n (Fintype.card J) hn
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
open scoped Classical in
def c6S (v : J) : (aJm J).space := by
  refine ⟨fun i => if i = v then 1 else 0, ?_⟩
  have h := (aeP6 ({v} : Finset J)
    (Finset.singleton_nonempty v) (by simp)).1
  simpa only [Finset.card_singleton, Nat.cast_one, inv_one, Finset.mem_singleton] using h
def gj1 (s : Finset J) (v : J) (hv : v ∈ s) :
    bpO s := by
  classical
  refine ⟨c6S v, ?_⟩
  apply (d2f s _).mpr
  exact ⟨v, hv, by simp [c6S]⟩
variable (s : Finset J) (v : J) (hv : v ∈ s) (hmin : ∀ j ∈ s, v ≤ j)
include hv hmin
open scoped Classical in
theorem skj (z : bpO s) (t : I) :
    let w := fun i => (1 - (t : ℝ)) * bKE s z.val.val i +
      (t : ℝ) * (c6S v).val i
    w ∈ (aJm J).space ∧ dLO s w = 1 := by
  classical
  let r := bKE s z.val.val
  let w := fun i => (1 - (t : ℝ)) * r i + (t : ℝ) * (c6S v).val i
  have hr := (bQB J r).mp (nJd s z)
  have agu := (bQB J _).mp (c6S v).property
  have hsupp (i : J) (hi : i ∉ s) : w i = 0 := by
    have hiv : i ≠ v := fun h => hi (h ▸ hv)
    simp only [w, r, bKE, if_neg hi, c6S,
      if_neg hiv, mul_zero, add_zero]
  have hri (i : J) (hi : w i ≠ 0) (hiv : i ≠ v) : r i ≠ 0 := by
    intro h
    simp only [w, h, c6S, if_neg hiv, mul_zero, add_zero] at hi
    exact hi rfl
  have hmem : w ∈ (aJm J).space := by
    apply (bQB J _).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (hr.1 i))
        (mul_nonneg t.property.1 (agu.1 i))
    · change (∑ i : J, ((1 - (t : ℝ)) * r i + (t : ℝ) * (c6S v).val i)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hr.2.1, agu.2.1]
      ring
    · intro i j hi hj
      by_cases hiv : i = v
      · subst i
        exact Or.inl (hmin j (by by_contra h; exact hj (hsupp j h)))
      by_cases hjv : j = v
      · subst j
        exact Or.inr (hmin i (by by_contra h; exact hi (hsupp i h)))
      · exact hr.2.2 i j (hri i hi hiv) (hri j hj hjv)
  exact ⟨hmem, nJe s ⟨w, hmem⟩ hsupp⟩
def skk : (skl s).Homotopy
    (ContinuousMap.const _ (gj1 s v hv)) := by
  classical
  refine {
    toFun := fun q => ⟨⟨fun i => (1 - (q.1 : ℝ)) *
      bKE s q.2.val.val i + (q.1 : ℝ) * (c6S v).val i,
      (skj s v hv hmin q.2 q.1).1⟩, ?_⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }
  · change 0 < dLO s _
    rw [(skj s v hv hmin q.2 q.1).2]
    exact zero_lt_one
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp
        ((nJf s).comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (1 - (0 : ℝ)) * bKE s z.val.val i +
      0 * (c6S v).val i = bKE s z.val.val i
    ring
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (1 - (1 : ℝ)) * bKE s z.val.val i +
      1 * (c6S v).val i = (c6S v).val i
    ring
def skh :
    (ContinuousMap.id (bpO s)).Homotopy
      (ContinuousMap.const _ (gj1 s v hv)) :=
  (nJg s).trans (skk s v hv hmin)
theorem aePW (t : I) :
    skh s v hv hmin (t, gj1 s v hv) =
      gj1 s v hv := by
  classical
  have hsupp : ∀ i ∉ s, (gj1 s v hv).val.val i = 0 := by
    intro i hi
    change (if i = v then (1 : ℝ) else 0) = 0
    exact if_neg (fun h : i = v => hi (h.symm ▸ hv))
  change ((nJg s).trans
    (skk s v hv hmin)) (t, _) = _
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact aeP7 s _ hsupp _
  · apply Subtype.ext
    apply Subtype.ext
    change (fun i => (1 - _) * bKE s
      (gj1 s v hv).val.val i + _ * (c6S v).val i) = _
    rw [skm s _ hsupp]
    funext i
    change (1 - _) * (c6S v).val i + _ * (c6S v).val i =
      (c6S v).val i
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
theorem sko (s : Finset J) {n : ℕ}
    (z : (buI s).toSSet _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    fBV z.val t ∈ bpO s := by
  classical
  have hsupp (j : J) (hj : j ∉ s) : (fBV z.val t).val j = 0 := by
    change FunOnFinite.linearMap ℝ ℝ z.val.obj t.val j = 0
    rw [FunOnFinite.linearMap_apply_apply]
    apply Finset.sum_eq_zero
    intro i hi
    exact (hj ((Finset.mem_filter.mp hi).2 ▸ z.property i)).elim
  change 0 < dLO s _
  rw [nJe s _ hsupp]
  exact zero_lt_one
variable {E : Type u} [Qb E] (p : C(E, (aJm J).space))
def emf (s : Finset J) : Set E :=
  p ⁻¹' bpO s
def aeQF (s : Finset J) {n : ℕ}
    (z : (eGD p (cVi J) s).toSSet _⦋n⦌) :
    C(stdSimplex ℝ (Fin (n + 1)), emf p s) := by
  refine ⟨fun t => ⟨(TopCat.of E).toSSetObjEquiv _ z.val.val.2 t, ?_⟩, ?_⟩
  · change p ((TopCat.of E).toSSetObjEquiv _ z.val.val.2 t) ∈
      bpO s
    have h := congrArg (fun a => (TopCat.of (aJm J).space).toSSetObjEquiv _ a t)
      z.val.property
    change p ((TopCat.of E).toSSetObjEquiv _ z.val.val.2 t) =
      fBV z.val.val.1 t at h
    rw [h]
    exact sko s ⟨z.val.val.1, z.property⟩ t
  · exact ((TopCat.of E).toSSetObjEquiv _ z.val.val.2).continuous.subtype_mk _
def cXN (s : Finset J) :
    (eGD p (cVi J) s).toSSet ⟶
      TopCat.toSSet.obj (TopCat.of (emf p s)) :=
  nJn _ _ (fun _ z => aeQF p s z) (by
    intro n m f z
    ext t : 1
    apply Subtype.ext
    rfl)
theorem aeQv (s : Finset J) :
    cXN p s ≫ TopCat.toSSet.map
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
          C(emf p s, E))) =
      (eGD p (cVi J) s).ι ≫
        dH7 p (nerve J) (cVi J) := by
  ext n : 1
  apply ConcreteCategory.hom_ext
  intro z
  apply ((TopCat.of E).toSSetObjEquiv n).injective
  rfl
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
theorem sjL
    (hcompact : Qj (univ : Set M)) (n : Nat) (p : M)
    (F G : C((Fin n → I), yW (M := M)))
    (H : C(I × ((Fin n → I) × q9), M))
    (h0 : ∀ v z, H (0, (v, z)) = F v z)
    (h1 : ∀ v z, H (1, (v, z)) = G v z) :
    ∃ K : F.Homotopy G, ∀ v,
      F v = aky p → G v = aky p →
      (∀ t z, H (t, (v, z)) = p) → ∀ t, K (t, v) = aky p := by
  obtain ⟨epsilon, he, iJ⟩ := aeNd.{u, 0} hcompact
  let i85 : C((Fin (n + 1) → I) × q9, M) :=
    H.comp ⟨fun q => (q.1 0, (fun i => q.1 i.succ, q.2)), by fun_prop⟩
  obtain ⟨A, hA, kUt⟩ := sjI (n + 1) i85 p he
  let j : C(I × (Fin n → I), Fin (n + 1) → I) :=
    ⟨fun q => Fin.cons q.1 q.2, by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact continuous_fst
      · exact (continuous_apply i).comp continuous_snd⟩
  let A0 : C((Fin n → I), yW (M := M)) :=
    A.comp (j.comp ⟨fun v => (0, v), continuous_const.prodMk continuous_id⟩)
  let A1 : C((Fin n → I), yW (M := M)) :=
    A.comp (j.comp ⟨fun v => (1, v), continuous_const.prodMk continuous_id⟩)
  have hA0 : ∀ v z, dist (A0 v z) (F v z) < epsilon := by
    intro v z
    have h := hA (j (0, v)) z
    change dist (A0 v z) (H (0, (v, z))) < epsilon at h
    rwa [h0] at h
  have hA1 : ∀ v z, dist (G v z) (A1 v z) < epsilon := by
    intro v z
    have h := hA (j (1, v)) z
    change dist (A1 v z) (H (1, (v, z))) < epsilon at h
    rw [h1] at h
    simpa only [dist_comm] using h
  obtain ⟨K0, hK0⟩ := iJ F A0 hA0
  obtain ⟨K1, hK1⟩ := iJ A1 G hA1
  let KA : A0.Homotopy A1 := {
    toContinuousMap := A.comp j
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  refine ⟨K0.trans (KA.trans K1), ?_⟩
  intro v hF hG hH
  have hAC (t : I) : A (j (t, v)) = aky p :=
    kUt _ (fun z => hH t z)
  have hk0 (t : I) : K0 (t, v) = aky p := hK0 t v p hF (hAC 0)
  have hk1 (t : I) : K1 (t, v) = aky p := hK1 t v p (hAC 1) hG
  intro t
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hk0 _
  · rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hAC _
    · exact hk1 _
theorem aeMK
    (hcompact : Qj (univ : Set M)) (n : Nat) (p : M)
    (F G : GenLoop (Fin n) (yW (M := M)) (aky p))
    (H : C(I × ((Fin n → I) × q9), M))
    (h0 : ∀ v z, H (0, (v, z)) = F v z)
    (h1 : ∀ v z, H (1, (v, z)) = G v z)
    (fq : ∀ t v, v ∈ Cube.boundary (Fin n) → ∀ z, H (t, (v, z)) = p) :
    GenLoop.Homotopic F G := by
  obtain ⟨K, hK⟩ := sjL hcompact n p F.val G.val H h0 h1
  exact ⟨{ toHomotopy := K, prop' := fun t v hv =>
    (hK v (GenLoop.boundary F v hv) (GenLoop.boundary G v hv)
      (fun s z => fq s v hv z) t).trans (GenLoop.boundary F v hv).symm }⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
namespace PoincareMT
theorem aeNi :
    Nonempty (Proofs.M59.b38 (Fin 1) q9) := by
  obtain ⟨q, hq, aiS⟩ := Proofs.M02.e67
    (N := Fin 1) (ι := Fin 2) (by simp)
  have aaW : Metric.sphere (0 : aW) 1 = {z : aW | ‖z‖ = 1} := by
    ext z
    simp only [Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq]
  let e : Metric.sphere (0 : aW) 1 ≃ₜ q9 := Homeomorph.setCongr aaW
  let Q : C((Fin 1 → I), q9) :=
    ⟨fun v => e (q v), e.continuous.comp q.continuous⟩
  have hz : (fun _ : Fin 1 => (0 : I)) ∈ Cube.boundary (Fin 1) := ⟨0, Or.inl rfl⟩
  refine ⟨{
    map := Q
    pole := Q (fun _ => 0)
    surjective := e.surjective.comp hq.surjective
    cf7 := ?_
    dQZ := ?_ }⟩
  · intro v hv
    exact congrArg e ((aiS v (fun _ => 0)).mpr (Or.inr ⟨hv, hz⟩))
  · intro v w
    exact e.injective.eq_iff.trans (aiS v w)
noncomputable def gjD : Proofs.M59.b38 (Fin 1) q9 :=
  Classical.choice aeNi
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open CategoryTheory
open scoped Manifold ContDiff Topology unitInterval
universe u
namespace PoincareMT.Proofs.M59
open M02
theorem aeOa
    {X : Type u} [Qb X] {n : ℕ} {x y : X}
    (p : Path x y) (a : HomotopyGroup.Pi (n + 1) X x) :
    bX4 (ModuleCat.of ℤ (ULift.{u} ℤ))
      (TopCat.of X) n y ((dLI X (n + 1)).map p a) =
    bX4 (ModuleCat.of ℤ (ULift.{u} ℤ))
      (TopCat.of X) n x a := by
  refine Quotient.inductionOn a ?_
  intro a
  exact aeOb _ (TopCat.of X) p a
theorem aeOc
    {X : Type u} [Qb X] [SimplyConnectedSpace X]
    (f : C(X, X)) (x : X) (p : Path x (f x))
    (nIS : Subsingleton (HomotopyGroup.Pi 2 X (f x)))
    (hH : dri f = LinearMap.id)
    (a : HomotopyGroup.Pi 3 X x) :
    aBg (n := 3) f rfl a =
      (dLI X 3).map p a := by
  let R := ModuleCat.of ℤ (ULift.{u} ℤ)
  have nW (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2) :
      Subsingleton (HomotopyGroup.Pi k X (f x)) := by
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · exact HomotopyGroup.pi1EquivFundamentalGroup.injective.subsingleton
    · exact nIS
  have hH' : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) R 3 = 𝟙 _ := by
    apply ModuleCat.hom_ext
    exact hH
  apply edF (TopCat.of X) (f x) 1 nW
  rw [aeOa]
  change bX4 R (TopCat.of X) 2 (f x)
    (beL (Fin 3) f rfl a) = _
  have hnat := (f0t R
    (TopCat.ofHom f) 2 x a).symm
  change bX4 R (TopCat.of X) 2 (f x)
    (beL (Fin 3) f rfl a) =
      bX4 R (TopCat.of X) 2 x a ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) R 3 at hnat
  simpa only [hH', Category.comp_id] using hnat
theorem aeN3
    (P02 : bLV.{u})
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [SimplyConnectedSpace M]
    (f : C(M, M)) (x : M) (p : Path x (f x))
    (hH : dri f = LinearMap.id)
    (a : HomotopyGroup.Pi 3 M x) :
    aBg (n := 3) f rfl a =
      (dLI M 3).map p a := by
  obtain ⟨T⟩ := P02 (M := M)
  let B := dLI M 2
  let q : Path (f x) T.basepoint := PathConnectedSpace.somePath (f x) T.basepoint
  have hi : Function.Injective (B.map q) :=
    (show Function.LeftInverse (B.map q.symm) (B.map q) from B.esy q).injective
  let := T.ff4
  exact aeOc f x p
    hi.subsingleton hH a
end PoincareMT.Proofs.M59
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology unitInterval
noncomputable section
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem aeNu (q : aGf) (x : M)
    (F : C(abk, yW (M := M)))
    (p : Path (F q.pole) (aky x)) :
    ∃ Gamma : beX (M := M),
      bvG q x Gamma ∧ F.Homotopic (boF Gamma) := by
  let a : GenLoop (Fin 2) (yW (M := M)) (F q.pole) :=
    ⟨F.comp q.map, fun z hz => congrArg F (q.cf7 z hz)⟩
  let b := GenLoop.cdU p a
  let G := q.descend b
  have hbase : G q.pole = aky x := q.sjD b
  have aag := sjC q x G hbase
  let Gamma := kD8 q x G hbase aag
  have H : F.Homotopic G := (GenLoop.d19 p a).sjT
    q.map q.surjective q.dQZ F G (fun _ => rfl)
    (fun z => (q.dwE b z).symm)
  refine ⟨Gamma, sjE q x G hbase aag, H.trans ?_⟩
  exact ⟨kEi.compContinuousMap G⟩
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
theorem aeM4 (q : aGf) (x : M)
    (Gamma Delta : beX (M := M))
    (ahj : bvG q x Gamma) (aOs : bvG q x Delta)
    (alR : bCF Gamma = bCF Delta) :
    oMG Gamma Delta := by
  classical
  obtain ⟨H, hH⟩ := sjK q x Gamma Delta ahj aOs alR
  let G (t : I) := kD8 q x (H.curry t) (hH t)
    (sjC q x (H.curry t) (hH t))
  let J (t : I) := if t = 0 then Gamma else if t = 1 then Delta else G t
  have ae5 (t : I) (c : abk) (z : q9) :
      (J t).family c z = H (t, c) z := by
    dsimp only [J]
    split_ifs with h0 h1
    · subst t
      rw [H.apply_zero]
      rfl
    · subst t
      rw [H.apply_one]
      rfl
    · exact fBE (H (t, c)) z
  have d5d (t : I) (c : abk) (z : q9) :
      aSw ((J t).family c) z = aSw (H (t, c)) z := by
    dsimp only [J]
    split_ifs with h0 h1
    · subst t
      rw [H.apply_zero]
      rfl
    · subst t
      rw [H.apply_one]
      rfl
    · exact jcC (H (t, c)) z
  refine ⟨J, ahj.1.trans aOs.1.symm, alR, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp only [J]
    split_ifs
    · rfl
    · exact aOs.1.trans ahj.1.symm
    · exact ahj.1.symm
  · exact kEe H.continuous
      (fun p => ae5 p.1 p.2) (fun p => d5d p.1 p.2)
  · simp [J]
  · simp [J]
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Alexandrov
private theorem sAK {r : ℝ → ℝ} {t : ℝ}
    (hr : Qm ℝ 2 r t) :
    deriv (deriv (fun s => Real.cosh (r s))) t =
      Real.cosh (r t) * deriv r t ^ 2 +
        Real.sinh (r t) * deriv (deriv r) t := by
  have fO : deriv (fun s => Real.cosh (r s)) =ᶠ[𝓝 t]
      (fun s => Real.sinh (r s) * deriv r s) := by
    filter_upwards [hr.eventually (by norm_num)] with s hs
    exact (hs.differentiableAt (by norm_num)).hasDerivAt.cosh.deriv
  have hrd : Qp ℝ (deriv r) t :=
    (hr.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd := (((hr.differentiableAt (by norm_num)).hasDerivAt.sinh).mul
    hrd.hasDerivAt).deriv
  change deriv (fun s => Real.sinh (r s) * deriv r s) t =
    Real.cosh (r t) * deriv r t * deriv r t + Real.sinh (r t) * deriv (deriv r) t at hd
  rw [fO.deriv_eq, hd]
  ring
theorem sAL {r : ℝ → ℝ} {t l C : ℝ}
    (hr : Qm ℝ 2 r t) (hrpos : 0 < r t) (hl : 0 ≤ l)
    (hbound : deriv (deriv r) t ≤
      (Real.cosh (r t) / Real.sinh (r t)) * (C - deriv r t ^ 2)) :
    deriv (deriv (fun s => Real.cosh (l + r s))) t ≤
      (Real.sinh (l + r t) * Real.cosh (r t) / Real.sinh (r t)) * C := by
  have dMj : 0 < Real.sinh (r t) := Real.sinh_pos_iff.mpr hrpos
  have hshift := sAK ((contDiffAt_const (c := l)).add hr)
  simp only [deriv_const_add'] at hshift
  rw [hshift]
  have sAM : 0 ≤ Real.sinh (l + r t) :=
    Real.sinh_nonneg_iff.mpr (add_nonneg hl hrpos.le)
  have hmul := mul_le_mul_of_nonneg_left hbound sAM
  have hcoeff : Real.cosh (l + r t) ≤
      Real.sinh (l + r t) * Real.cosh (r t) / Real.sinh (r t) := by
    apply (le_div_iff₀ dMj).mpr
    rw [Real.cosh_add, Real.sinh_add]
    have hid := Real.cosh_sq_sub_sinh_sq (r t)
    have hl' : 0 ≤ Real.sinh l := Real.sinh_nonneg_iff.mpr hl
    nlinarith
  have sAN := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (deriv r t))
  calc
    _ ≤ (Real.sinh (l + r t) * Real.cosh (r t) / Real.sinh (r t)) * deriv r t ^ 2 +
        Real.sinh (l + r t) *
          ((Real.cosh (r t) / Real.sinh (r t)) * (C - deriv r t ^ 2)) :=
      add_le_add sAN hmul
    _ = _ := by ring
theorem sAO {d C ε : ℝ}
    (hd : 0 < d) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      (Real.sinh d * Real.cosh ((1 - δ) * d) / Real.sinh ((1 - δ) * d)) * C ≤
        Real.cosh d * C + ε := by
  let A : ℝ → ℝ := fun δ =>
    (Real.sinh d * Real.cosh ((1 - δ) * d) / Real.sinh ((1 - δ) * d)) * C
  have dMj : Real.sinh d ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hd)
  have hcont : ContinuousAt A 0 := by
    apply ContinuousAt.mul_const
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simpa only [sub_zero, one_mul] using dMj
  have hzero : A 0 = Real.cosh d * C := by
    dsimp [A]
    simp only [sub_zero, one_mul]
    field_simp
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), A δ < Real.cosh d * C + ε :=
    hcont.eventually_lt continuousAt_const (by rw [hzero]; linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let δ := min (r / 2) (1 / 4 : ℝ)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨δ, hδ, (min_le_right _ _).trans (by norm_num), ?_⟩
  exact (hball (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hδ] using hδr)).le
end Poincare.Alexandrov
namespace PoincareMT.RiemannianMetric.Alexandrov
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qi M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem sAP
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g)
    (hsec : ∀ x (u v : Qc (𝓡 n) x), -1 ≤ D.oH x u v)
    (p : M) {γ : ℝ → M} {I : Set ℝ} {t δ : ℝ}
    (hγ : g.og γ I) (ht : t ∈ I) (hpx : p ≠ γ t)
    (hδ : 0 < δ) (aqE : δ ≤ 1 / 2) :
    ∃ u : ℝ → ℝ, Qm ℝ 2 u t ∧
      u t = Real.cosh (g.edist p (γ t)).toReal ∧
      (∀ᶠ s in 𝓝 t, Real.cosh (g.edist p (γ s)).toReal ≤ u s) ∧
      deriv (deriv u) t ≤
        (Real.sinh (g.edist p (γ t)).toReal *
          Real.cosh ((1 - δ) * (g.edist p (γ t)).toReal) /
            Real.sinh ((1 - δ) * (g.edist p (γ t)).toReal)) *
          g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) := by
  obtain ⟨ε, η, R, L, e, v, B, hε, hη, hη0, hη1, bRU, hR, hdR,
      hL, hnorm, he, he0, hed, ads, hv, hv0, hx, aB7, hsplit,
      hleft, hmin, hi, hvB, hBU, heB, hB, hBi, hzero, ceo, arJ⟩ :=
    g.jfC D hcomplete p (γ t) hpx hδ aqE
  let d := (g.edist p (γ t)).toReal
  have hd : 0 < d := by
    have := norm_pos_iff.mpr hv0
    rw [aB7] at this
    dsimp [d]
    nlinarith [ENNReal.toReal_nonneg (a := g.edist p (γ t))]
  have hxB : B v = γ t := (heB hvB).symm.trans hx
  have htB : γ t ∈ B.target := hxB ▸ B.map_source hvB
  have hγt := Conjugate.Realization.aVh hγ ht
  have hrt : ‖B.symm (γ t)‖ = ‖v‖ := by rw [← hxB, B.left_inv hvB]
  have fDb : ‖B.symm (γ t)‖ = (1 - δ) * d := hrt.trans aB7
  have hr : Qm ℝ 2 (fun s => ‖B.symm (γ s)‖) t := by
    have h := (ceo.contMDiffAt (B.open_target.mem_nhds htB)).comp t hγt
    exact (contMDiffAt_iff_contDiffAt.mp h).of_le (by norm_cast)
  let u : ℝ → ℝ := fun s => Real.cosh (δ * d + ‖B.symm (γ s)‖)
  have hu : Qm ℝ 2 u t := by
    exact (contDiffAt_const.add hr).cosh
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · dsimp [u]
    rw [fDb, show δ * d + (1 - δ) * d = d by ring]
  · filter_upwards [hγt.continuousAt.preimage_mem_nhds
      (B.open_target.mem_nhds htB)] with s hs
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg (add_nonneg (mul_nonneg hδ.le hd.le) (norm_nonneg _))]
    exact arJ (γ s) hs
  · have hi1 : (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := by
      have h := hi 1 (by simp)
      rw [one_smul] at h
      exact h
    have hbound := sAF g D hsec he hnorm
      (fun w hw => (ads w hw).1) B heB hBi hv hvB hv0 hi1 hmin hγ ht hx
    have h := Poincare.Alexandrov.sAL hr
      (by rw [hrt]; exact norm_pos_iff.mpr hv0) (mul_nonneg hδ.le hd.le)
      (by rw [hrt]; exact hbound)
    rw [fDb, show δ * d + (1 - δ) * d = d by ring] at h
    exact h
theorem sAz
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g)
    (hsec : ∀ x (u v : Qc (𝓡 n) x), -1 ≤ D.oH x u v)
    (p : M) {γ : ℝ → M} {I : Set ℝ} {t : ℝ}
    (hγ : g.og γ I) (ht : t ∈ I) (hpx : p ≠ γ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ → ℝ, Qm ℝ 2 u t ∧
      u t = Real.cosh (g.edist p (γ t)).toReal ∧
      (∀ᶠ s in 𝓝 t, Real.cosh (g.edist p (γ s)).toReal ≤ u s) ∧
      deriv (deriv u) t ≤ Real.cosh (g.edist p (γ t)).toReal *
        g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) + ε := by
  have hd : 0 < (g.edist p (γ t)).toReal := by
    let := g.toMetricSpace
    exact dist_pos.mpr hpx
  obtain ⟨δ, hδ, aqE, hcoef⟩ :=
    Poincare.Alexandrov.sAO
      (C := g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) hd hε
  obtain ⟨u, hu, ayF, arJ, hbound⟩ :=
    sAP g D hcomplete hsec p hγ ht hpx hδ aqE
  exact ⟨u, hu, ayF, arJ, hbound.trans hcoef⟩
end PoincareMT.RiemannianMetric.Alexandrov
end
end
section
noncomputable section
open Set
namespace Poincare.apI
variable {X : Type*} [MetricSpace X]
theorem aNs.mono {c c' : ℝ} {p y : X}
    (h : aNs c' p y) (hcc' : c ≤ c') :
    aNs c p y := by
  intro s hs
  obtain ⟨z, hz, bsp⟩ := h s hs
  exact ⟨z, hz, (mul_le_mul_of_nonneg_right hcc' dist_nonneg).trans_lt bsp⟩
theorem aNs.of_subtype {U : Set X} {c : ℝ} {p y : U}
    (h : aNs c p y) :
    aNs c p.val y.val := by
  intro s hs
  obtain ⟨z, hz, bsp⟩ := h s hs
  exact ⟨z.val, hz, bsp⟩
theorem ssJ {U : Set X} (hU : IsOpen U)
    (c : ℝ) (p y : U) :
    aNs c p y ↔ aNs c p.val y.val := by
  refine ⟨aNs.of_subtype, ?_⟩
  intro h s hs
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y.val y.property
  obtain ⟨z, hz, bsp⟩ := h (min s ε) (lt_min hs hε)
  have hzU : z ∈ U := hball (by
    rw [Metric.mem_ball, dist_comm]
    exact hz.trans_le (min_le_right _ _))
  exact ⟨⟨z, hzU⟩, hz.trans_le (min_le_left _ _), bsp⟩
theorem ssK
    (X : Poincare.GromovHausdorff.axe) {L : ℝ} (hL : 0 < L)
    (c : ℝ) (p y : (Poincare.GromovHausdorff.asB X L hL).carrier) :
    aNs c p y ↔ aNs c p.val y.val :=
  ssJ Metric.isOpen_ball c p y
end Poincare.apI
namespace Poincare.GromovHausdorff
theorem g6s
    (X : axe) [ProperSpace X.carrier]
    {L : ℝ} (hL : 0 < L) (x : (asB X L hL).carrier) {δ : ℝ}
    (aMU : dist X.base x.val + δ < L) :
    Qj (Metric.closedBall x δ) := by
  apply Subtype.isCompact_iff.mpr
  have himage : (Subtype.val : (asB X L hL).carrier → X.carrier) ''
      Metric.closedBall x δ = Metric.closedBall x.val δ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      have hdist : dist x.val z ≤ δ := by
        simpa only [Metric.mem_closedBall, dist_comm] using hz
      have aYy : z ∈ Metric.ball X.base L := by
        rw [Metric.mem_ball, dist_comm]
        exact (dist_triangle X.base x.val z).trans_lt
          ((add_le_add le_rfl hdist).trans_lt aMU)
      exact ⟨⟨z, aYy⟩, hz, rfl⟩
  rw [himage]
  exact isCompact_closedBall x.val δ
end Poincare.GromovHausdorff
end
end
section
noncomputable section
open Set Filter Topology
open Poincare.apI
open scoped Manifold ContDiff
universe u
namespace PoincareMT.RiemannianMetric
theorem ssA
    {n : ℕ} {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)]
    [∀ j, T3Space (M j)] [∀ j, PreconnectedSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M j)]
    [∀ j, IsManifold (𝓡 n) ∞ (M j)]
    (g : ∀ j, PoincareMT.RiemannianMetric n (M j))
    (hc : ∀ j, PoincareMT.mC (g j))
    {c b ρ : ℝ} (hc1 : c < 1) (hb : 0 < b) (hρ : 0 < ρ)
    (p : ∀ j, M j)
    (href : Tendsto (fun j => letI := (g j).toMetricSpace; aoR c b (p j))
      atTop (𝓝 0)) :
    ∃ q : ∀ j, M j,
      (∀ j, letI := (g j).toMetricSpace
        dist (p j) (q j) ≤ ρ ∧
        aoR c b (q j) ≤ aoR c b (p j) ∧
        ∀ z : M j, dist (p j) z ≤ ρ →
          aoR c b (q j) ≤ 2 * aoR c b z) ∧
      Tendsto (fun j => letI := (g j).toMetricSpace; aoR c b (q j))
        atTop (𝓝 0) := by
  classical
  let (j : ℕ) : MetricSpace (M j) := (g j).toMetricSpace
  have ao3 (j : ℕ) : ∃ q : M j,
      dist (p j) q ≤ ρ ∧ aoR c b q ≤ aoR c b (p j) ∧
      ∀ z : M j, dist (p j) z ≤ ρ →
        aoR c b q ≤ 2 * aoR c b z := by
    have hcompact : IsCompact (Metric.closedBall (p j) ρ) := by
      rw [(g j).toMetricSpace_closedBall (p j) hρ.le]
      exact (g j).aEl (hc j) (p j) ρ
    obtain ⟨q, hq, cqL, aKC⟩ :=
      (g j).nMY (hc j) hc1 hb hcompact
        (Metric.mem_closedBall_self hρ.le)
    refine ⟨q, ?_, cqL, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_comm] using hq
    · intro z hz
      exact aKC z (by simpa only [Metric.mem_closedBall, dist_comm] using hz)
  choose q aV6 cqL aKC using ao3
  refine ⟨q, fun j => ⟨aV6 j, cqL j, aKC j⟩, ?_⟩
  exact squeeze_zero (fun j => djB c b (q j)) cqL href
end PoincareMT.RiemannianMetric
namespace Poincare.apI
theorem nMZ
    {X : ℕ → Type*} [∀ j, MetricSpace (X j)]
    (p q z : ∀ j, X j) {ρ : ℝ} (hρ : 0 < ρ)
    (hpq : Tendsto (fun j => dist (p j) (q j)) atTop (𝓝 0))
    (hqz : Tendsto (fun j => dist (q j) (z j)) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, z j ∈ Metric.closedBall (p j) ρ := by
  have hsum : Tendsto (fun j => dist (p j) (q j) + dist (q j) (z j))
      atTop (𝓝 0) := by simpa only [add_zero] using hpq.add hqz
  filter_upwards [hsum.eventually_lt_const hρ] with j hj
  rw [Metric.mem_closedBall, dist_comm]
  exact ((dist_triangle (p j) (q j) (z j)).trans_lt hj).le
theorem nM0
    {X : ℕ → Type*} [∀ j, MetricSpace (X j)]
    (c b : ℝ) (q z : ∀ j, X j)
    (hpos : ∀ᶠ j in atTop, 0 < aoR c b (q j))
    (iJ : ∀ᶠ j in atTop,
      aoR c b (q j) ≤ 2 * aoR c b (z j))
    (hzero : Tendsto (fun j => aoR c b (z j)) atTop (𝓝 0)) :
    ∃ y : ∀ j, X j,
      (∀ j, dist (z j) (y j) ≤ aoR c b (z j)) ∧
      (∀ᶠ j in atTop,
        aoR c b (q j) / 4 < dist (z j) (y j) ∧
        dist (z j) (y j) ≤ b ∧ ¬ aNs c (z j) (y j)) ∧
      Tendsto (fun j => dist (z j) (y j)) atTop (𝓝 0) := by
  classical
  have hw (j : ℕ) : ∃ y : X j, dist (z j) y ≤ aoR c b (z j) ∧
      (0 < aoR c b (q j) ∧
          aoR c b (q j) ≤ 2 * aoR c b (z j) →
        aoR c b (q j) / 4 < dist (z j) y ∧
          dist (z j) y ≤ b ∧ ¬ aNs c (z j) y) := by
    by_cases hj : 0 < aoR c b (q j) ∧
        aoR c b (q j) ≤ 2 * aoR c b (z j)
    · obtain ⟨y, cN2, cN3, hyb, bZA⟩ :=
        nM1
          (show 0 ≤ aoR c b (q j) / 4 from
            div_nonneg (djB c b (q j)) (by norm_num))
          (show aoR c b (q j) / 4 < aoR c b (z j) by
            linarith only [hj.1, hj.2])
      exact ⟨y, cN3, fun _ => ⟨cN2, hyb, bZA⟩⟩
    · exact ⟨z j, by simpa only [dist_self] using djB c b (z j),
        fun h => False.elim (hj h)⟩
  choose y bgC hy using hw
  refine ⟨y, bgC, ?_, squeeze_zero (fun _ => dist_nonneg) bgC hzero⟩
  filter_upwards [hpos, iJ] with j hjpos g6q
  exact hy j ⟨hjpos, g6q⟩
end Poincare.apI
end
end
section
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology Bundle
theorem PoincareMT.RiemannianMetric.swR
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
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
    let q := r / (4 * A ^ k)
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
        (∀ x : afj F U c, ∀ y : M,
          g.edist (incl x) y ≤ ENNReal.ofReal (40*r) → y ∈ U) →
        ∀ p : afj F U c, ∃ V : Opens M,
      (V : Set M) ⊆ U ∧ incl ⁻¹' (V : Set M) = connectedComponent p ∧
      (∀ x ∈ connectedComponent p, ∀ y : M,
        g.edist (incl x) y ≤ ENNReal.ofReal (min (20*r) (q/8)) → y ∈ V) ∧
      ∃ a2w : ∀ x ∈ V, Function.Surjective
        (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) F x),
        letI := ajb (m := m) hF V a2w c
        letI := akU (m := m) hF V a2w c
        let C := Poincare.atD (EuclideanSpace ℝ (Fin m)) p
        let gC := gL.aFF p
        let gV := g.aoz hF V a2w c
        ∃ e : C ≃ₘ⟮𝓡 m, 𝓡 m⟯ afj F V c,
          (∀ x : C, abe F V c (e x) = incl x.val) ∧
          ConnectedSpace (afj F V c) ∧
          (IsCompact (connectedComponent p) → CompactSpace (afj F V c)) ∧
          (∀ (x : C) (v w : TangentSpace (𝓡 m) x),
            gV.inner (e x) (mfderiv (𝓡 m) (𝓡 m) e x v)
              (mfderiv (𝓡 m) (𝓡 m) e x w) = gC.inner x v w) ∧
          (∀ x y : C, gV.edist (e x) (e y) = gC.edist x y) ∧
          MeasurePreserving e gC.e6 gV.e6 ∧
          (∀ x : C, gC.abj.aF x =
            gV.abj.aF (e x)) ∧
          ∀ F : afj F V c → ℝ,
            (∫ x, F (e x) ∂gC.e6) = ∫ y, F y ∂gV.e6 := by
  classical
  let A := 9 * Real.exp (128*C*r)
  let q := r / (4*A^k)
  let F := fun y i => f i y
  let hF : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ F := contMDiff_pi_space.mpr hf
  obtain ⟨hreg, hlocal⟩ :=
    g.kHc D hc f h hf hh U
      hδ cQ hC hunit atY mD aJw hH hr
  refine ⟨hreg, ?_⟩
  intro c
  dsimp only
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hF U hreg c
  let := akU (m := m) hF U hreg c
  let L := afj F U c
  let incl := abe F U c
  intro adr p
  let := g.toMetricSpace
  let E : Set M := Set.range incl
  let S : Set M := incl '' connectedComponent p
  have hA : 0 < A := by dsimp [A]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hSU : S ⊆ U := by rintro x ⟨y, hy, rfl⟩; exact y.1.2
  have hSE : S ⊆ E := image_subset_range _ _
  have hsep : ∀ x ∈ S, ∀ y ∈ E, dist x y < q → y ∈ S := by
    rintro x ⟨xL, hxL, rfl⟩ y ⟨yL, rfl⟩ hxy
    have abK : ENNReal.ofReal (A^k) * g.edist (incl xL) (incl yL) <
        ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal (g.edist_ne_top (incl xL) (incl yL)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ A^k)]
      apply (ENNReal.ofReal_lt_ofReal_iff hr).mpr
      change A^k * dist (incl xL) (incl yL) < r
      have hb := (lt_div_iff₀ (by positivity : 0 < 4*A^k)).mp hxy
      nlinarith
    have hj := (hlocal c xL yL (adr xL) abK).2
    refine ⟨yL, ?_, rfl⟩
    rw [connectedComponent_eq hxL]
    exact pathComponent_subset_component xL hj
  have hb : ∀ x ∈ S, Metric.closedBall x (40*r) ⊆ U := by
    rintro x ⟨xL, hxL, rfl⟩
    rw [g.toMetricSpace_closedBall (incl xL) (by positivity)]
    exact adr xL
  obtain ⟨sxX, hVo, hVU, hVE, kHt⟩ :=
    Metric.sxY U.isOpen hSE hSU
      (by positivity : 0 < 40*r) hq hsep hb
  let V : Opens M := ⟨sxX, hVo⟩
  have hVC : incl ⁻¹' (V : Set M) = connectedComponent p := by
    ext x
    constructor
    · intro hx
      have hxS : incl x ∈ S := by rw [← hVE]; exact ⟨hx, mem_range_self x⟩
      obtain ⟨y, hy, hxy⟩ := hxS
      have hyx := (b8O F U c).injective hxy
      exact hyx ▸ hy
    · intro hx
      have hxS : incl x ∈ S := ⟨x, hx, rfl⟩
      rw [← hVE] at hxS
      exact hxS.1
  have a2w : ∀ x ∈ V, Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) F x) :=
    fun x hx => hreg x (hVU hx)
  refine ⟨V, hVU, hVC, ?_, a2w,
    g.swE hF U hreg c p V hVU hVC a2w⟩
  intro x hx y hy
  have oT : min (40*r/2) (q/8) = min (20*r) (q/8) := by congr 1; ring
  have azk : y ∈ Metric.closedBall (incl x) (min (40*r/2) (q/8)) := by
    rw [oT, g.toMetricSpace_closedBall (incl x) (by positivity)]
    exact hy
  exact kHt (incl x) ⟨x, hx, rfl⟩ azk
end
section
set_option maxHeartbeats 800000
open Set MeasureTheory PoincareMT
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
universe u
theorem PoincareMT.aO.nNI
    {m : ℕ} {M : Type u} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) M]
    [IsManifold (𝓡 (m + 2)) ∞ M]
    {g : RiemannianMetric (m + 2) M} (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    {I : Set ℝ} (hI : IsOpen I)
    (kZ : IsProperMap (I.restrictPreimage f))
    (hreg : ∀ x, f x ∈ I → mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0)
    {a b α C κ : ℝ} (ha : 0 < a) (hab : a < b)
    (hm : 2 ≤ m + 1) (hα : 0 < α) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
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
    let DL := fun t => (RiemannianMetric.arI
      hf U (g.atu hf) t g).abj
    let Q := α * C + ((m + 2 : ℕ) : ℝ) ^ 2
    let P := α * C * (((m + 1 : ℕ) : ℝ) * (1 + α) * α ^ 3 + α ^ 2) +
      ((m + 1 : ℕ) : ℝ) * (α ^ 2 + α ^ 3)
    (∀ t ∈ Icc a (3 * b / 2),
      (∫ z, max 0 ((DL t).aF z)
        ∂g.awL hf U (g.atu hf) t) ≤
      C * (κ + ∫ z, D.bVD f K (α / t) (aai f U t z)
        ∂g.awL hf U (g.atu hf) t)) →
    (∫ x in f ⁻¹' Icc a b, max 0 (D.aF x) ∂g.e6) ≤
      2 * Q * (∫ x in f ⁻¹' Icc a (3 * b / 2), K x ∂g.e6) +
      3 * α * C * κ * b + 2 * P * (3 * b / 2) ^ m + 4 * α * b ^ m := by
  let U := g.ahS hf
  let Q := α * C + ((m + 2 : ℕ) : ℝ) ^ 2
  let P := α * C * (((m + 1 : ℕ) : ℝ) * (1 + α) * α ^ 3 + α ^ 2) +
    ((m + 1 : ℕ) : ℝ) * (α ^ 2 + α ^ 3)
  let R := ∫ x in f ⁻¹' Icc a b, max 0 (D.aF x) ∂g.e6
  let J := ∫ x in f ⁻¹' Icc a (3 * b / 2), K x ∂g.e6
  dsimp only
  intro hind
  have hbpos : 0 < b := ha.trans hab
  have hbb : b ≤ 3 * b / 2 := by linarith only [hbpos]
  have hcompact := Poincare.bRN.dxc kZ abC
  have hU : f ⁻¹' Icc a (3 * b / 2) ⊆ U := fun x hx =>
    (g.cx4 hf x).mpr (hreg x (abC hx))
  have hiK := (hKc.mono hU).integrableOn_compact hcompact (μ := g.e6)
  have hiR := ((continuous_const (y := (0 : ℝ))).max
    D.ayr).continuousOn.integrableOn_compact hcompact
      (μ := g.e6)
  have hQ : 0 ≤ Q := add_nonneg (mul_nonneg hα.le hC) (sq_nonneg _)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have aB6 : 0 ≤ α * C * κ := mul_nonneg (mul_nonneg hα.le hC) hκ
  have o9 : Icc b (3 * b / 2) ⊆ I := by
    intro t ht
    exact abC ⟨hab.le.trans ht.1, ht.2⟩
  have suP : ∀ t ∈ Ioo b (3 * b / 2),
      R / 2 ≤ Q * J + 3 * α * C * κ * b / 2 + P * (3 * b / 2) ^ m -
        deriv (g.aTd hf) t := by
    intro t ht
    have hsub : Icc a t ⊆ Icc a (3 * b / 2) :=
      fun _ hx => ⟨hx.1, hx.2.trans ht.2.le⟩
    have g6L : f ⁻¹' Icc a t ⊆ f ⁻¹' Icc a (3 * b / 2) :=
      preimage_mono hsub
    have hat : a < t := hab.trans ht.1
    have hinter := D.suB
      hf hI kZ hreg ha hat hm hα hC (hsub.trans abC) hKc
      (fun x hx => hK x (g6L hx)) (fun x hx => hsec x (g6L hx))
      (fun s hs => aeW s (hsub hs)) (fun s hs => agQ s (hsub hs))
      (fun x hx => oM x (g6L hx)) (fun s hs => hind s (hsub hs))
    have kG7 : R ≤ ∫ x in f ⁻¹' Icc a t, max 0 (D.aF x) ∂g.e6 :=
      setIntegral_mono_set (hiR.mono_set g6L)
        (Filter.Eventually.of_forall (fun _ => le_max_left _ _))
        (Filter.Eventually.of_forall (fun _ hx => ⟨hx.1, hx.2.trans ht.1.le⟩))
    have suQ : 0 ≤ᵐ[g.e6.restrict (f ⁻¹' Icc a (3 * b / 2))] K := by
      filter_upwards [ae_restrict_mem ((isClosed_Icc.preimage hf.continuous).measurableSet)] with x hx
      exact hK x hx
    have suR : (∫ x in f ⁻¹' Icc a t, K x ∂g.e6) ≤ J :=
      setIntegral_mono_set hiK suQ (Filter.Eventually.of_forall g6L)
    have nNN := mul_le_mul_of_nonneg_left suR
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hQ)
    have hquot : R / 2 ≤ Q * J + α * C * κ * (t - a) + P * t ^ m -
        deriv (g.aTd hf) t := by
      dsimp only [Q, P] at nNN ⊢
      nlinarith only [hinter, kG7, nNN]
    have htime := mul_le_mul_of_nonneg_left
      (show t - a ≤ 3 * b / 2 by linarith only [ha, ht.2]) aB6
    have aoK := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ha.trans hat).le ht.2.le m) hP
    nlinarith only [hquot, htime, aoK]
  have hsmooth := (D.fCQ hf hI kZ hreg).1
  have kF := Poincare.apI.sqX
    hbpos (by omega : 1 ≤ m + 1) (hsmooth.continuousOn.mono o9)
    ((hsmooth.differentiableOn (by simp)).mono (Ioo_subset_Icc_self.trans o9))
    (aeW b ⟨hab.le, hbb⟩) (g.jeR hf (3 * b / 2)) suP
  simp only [Nat.add_sub_cancel] at kF
  change R ≤ 2 * Q * J + 3 * α * C * κ * b + 2 * P * (3 * b / 2) ^ m + 4 * α * b ^ m
  nlinarith only [kF]
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem ucS
    {M : Type u} [Qb M] [T2Space M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M}
    {gamma : yW (M := M)}
    (D : aok g gamma) :
    ∃ D' : aok g gamma,
      (∀ z : q9, D'.map z = gamma z) ∧ D'.area = D.area := by
  exact nRA g D
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem mdr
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
      let g := fun y ↦ ((G.embedding k).inverse
        (0, ((L.embedding k).toFun (0, y)).2)).2
      ∀ x ∈ G.m4.awj 0 r, g (f x) = x := by
  obtain ⟨j, hj⟩ := G.aoZ
    ((G.m4.w9 0).aLd azO
      G.m4.base r)
  filter_upwards [eyI C F H G L aBC aET
      azO aHw hsource hr, eventually_ge_atTop j] with k hk hjk
  dsimp only at hk ⊢
  intro x hx
  rw [hk.2.2 x hx]
  have hxE : x ∈ G.exhaustion k := G.auQ hjk (hj (subset_closure hx))
  have htime : (G.embedding k).toFun (0, x) =
      (0, ((G.embedding k).toFun (0, x)).2) :=
    Prod.ext ((G.embedding k).bv0 0 x) rfl
  rw [← htime]
  exact congrArg Prod.snd ((G.embedding k).tA (0, x) ⟨aBC, hxE⟩)
theorem yEm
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
            ENNReal.ofReal (D ^ 2) * (G.m4.w9 0).edist x y ∧
          (G.m4.w9 0).edist x y ≤
            ENNReal.ofReal (D ^ 2) * (L.m4.w9 0).edist (f x) (f y) := by
  filter_upwards [mdq C F H G L aBC aET
      azO aHw hsource d7 hr hD,
    mdq C H F L G aET aBC aHw azO
      (fun k r ↦ (hsource k r).symm) (fun k ↦ (d7 k).symm)
      (mul_pos (by norm_num : (0 : ℝ) < 4) hr) hD,
    eyI C F H G L aBC aET
      azO aHw hsource hr,
    mdr C F H G L aBC aET
      azO aHw hsource hr] with k yI wL hmap yQ
  dsimp only at yI wL hmap yQ ⊢
  intro x hx y hy
  refine ⟨yI x hx y hy, ?_⟩
  have hb := wL _ (hmap.1 hx) _ (hmap.1 hy)
  simpa only [yQ x hx, yQ y hy] using hb
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Topology NNReal
namespace PoincareMT.adL
theorem yEg
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)]
    {Y : Type*} [MetricSpace Y]
    (f : ∀ i, ℕ → X i → Y) (D : ℕ → ℝ≥0)
    (hlip : ∀ i k, LipschitzWith (D i) (f i k))
    (T : ℕ → Set Y) (hT : ∀ i, Qj (T i))
    (hmap : ∀ i k x, f i k x ∈ T i) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ F : ∀ i, X i → Y,
      (∀ i, Qn (F i)) ∧
      ∀ i, TendstoUniformly (fun k ↦ f i (σ k)) (F i) atTop := by
  let b (i k : ℕ) : BoundedContinuousFunction (X i) Y :=
    BoundedContinuousFunction.mkOfCompact ⟨f i k, (hlip i k).continuous⟩
  have hcompact (i : ℕ) : Qj (closure (range (b i))) := by
    apply BoundedContinuousFunction.arzela_ascoli (T i) (hT i)
    · rintro g x ⟨k, rfl⟩
      exact hmap i k x
    · apply (LipschitzWith.uniformEquicontinuous
        (fun g : range (b i) ↦ (g.val : X i → Y)) (D i) ?_).equicontinuous
      rintro ⟨g, k, rfl⟩
      exact hlip i k
  let A (i : ℕ) := closure (range (b i))
  let (i : ℕ) : CompactSpace (A i) := isCompact_iff_compactSpace.mp (hcompact i)
  let q (k : ℕ) : ∀ i, A i := fun i ↦ ⟨b i k, subset_closure (mem_range_self k)⟩
  obtain ⟨F, _, σ, hσ, hconv⟩ := isCompact_univ.tendsto_subseq
    (x := q) (fun _ ↦ mem_univ _)
  refine ⟨σ, hσ, fun i ↦ (F i).val, fun i ↦ (F i).val.continuous, ?_⟩
  intro i
  apply (BoundedContinuousFunction.tendsto_iff_tendstoUniformly
    (F := fun k ↦ b i (σ k)) (f := (F i).val)).mp
  exact (continuous_subtype_val.tendsto (F i)).comp
    ((continuous_apply i).tendsto F |>.comp hconv)
theorem p4S
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, CompactSpace (X i)]
    {Y : Type*} [MetricSpace Y]
    (f : ∀ i, ℕ → X i → Y) (D : ℕ → ℝ≥0) (p : Y)
    (T : ℕ → Set Y) (hT : ∀ i, Qj (T i))
    (adX : ∀ i, ∀ᶠ k in atTop,
      LipschitzWith (D i) (f i k) ∧ ∀ x, f i k x ∈ T i) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ F : ∀ i, X i → Y,
      (∀ i, Qn (F i)) ∧
      ∀ i, TendstoUniformly (fun k ↦ f i (σ k)) (F i) atTop := by
  classical
  choose N hN using fun i ↦ eventually_atTop.mp (adX i)
  let g (i k : ℕ) : X i → Y := if N i ≤ k then f i k else fun _ ↦ p
  have hg (i k : ℕ) : LipschitzWith (D i) (g i k) := by
    dsimp only [g]
    split_ifs with hk
    · exact (hN i k hk).1
    · exact (LipschitzWith.const p).weaken (by positivity)
  have hm (i k : ℕ) (x : X i) : g i k x ∈ T i ∪ {p} := by
    dsimp only [g]
    split_ifs with hk
    · exact Or.inl ((hN i k hk).2 x)
    · exact Or.inr rfl
  obtain ⟨σ, hσ, F, hF, hconv⟩ := yEg g D hg
    (fun i ↦ T i ∪ {p}) (fun i ↦ (hT i).union isCompact_singleton) hm
  refine ⟨σ, hσ, F, hF, fun i ↦ ?_⟩
  apply tendstoUniformlyOn_univ.mp
  apply (tendstoUniformlyOn_univ.mpr (hconv i)).congr
  filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop (N i))] with k hk
  intro x _
  simp only [g, if_pos hk]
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
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
  {K : oz n M} {S : afq K}
theorem jZ2 (G : ahf S)
    (P : agf K)
    (k : ℕ) (x : G.limit.carrier.carrier) {τ : ℝ} (hτ : 0 < τ) :
    0 < G.aA5 k x τ :=
  P.cTU _ _ _ (mul_pos (S.iO _) hτ)
theorem yCA
    (G : ahf S) (P : agf K)
    {τ : ℝ} (hτ : 0 < τ) (q : G.limit.carrier.carrier) :
    ∃ U : Set G.limit.carrier.carrier, IsOpen U ∧ q ∈ U ∧
      ∃ C : ℝ, ∀ᶠ k in atTop, ∀ y ∈ U, ∀ z ∈ U,
        |Real.sqrt (G.aA5 k y τ) -
          Real.sqrt (G.aA5 k z τ)| ≤ C := by
  let c := (chartAt (Qa ℝ (Fin n)) q).symm
  let a := (chartAt (Qa ℝ (Fin n)) q) q
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_source a
    (mem_chart_target (Qa ℝ (Fin n)) q)
  have hclosed : Metric.closedBall a (r / 2) ⊆ c.source := fun x hx =>
    hball (by
      change dist x a < r
      have hd : dist x a ≤ r / 2 := hx
      linarith)
  obtain ⟨B, hB⟩ := G.p4R P q
    (isCompact_closedBall a (r / 2)) hclosed hτ (le_refl τ)
  refine ⟨c '' Metric.ball a (r / 2),
    c.isOpen_image_of_subset_source Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hclosed), ?_,
    (Real.sqrt (3 / τ) / 2 * B) * r, ?_⟩
  · refine ⟨a, Metric.mem_ball_self (by linarith), ?_⟩
    exact (chartAt (Qa ℝ (Fin n)) q).left_inv (mem_chart_source _ q)
  · filter_upwards [hB, bq5 (by norm_num : (-1 : ℝ) < 0)]
      with k hk hk₀ y hy z hz
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨he, hei⟩ := G.drm k q
    have h := P.p3N S.reference
      (S.rescaling (G.subsequence k)) hτ (G.aBJ k q) he hei hk.1
      (hk.2 τ ⟨le_rfl, le_rfl⟩) hx hw
    have hd : dist x w ≤ r := by
      have hd' := dist_triangle x a w
      rw [dist_comm a w] at hd'
      have hx' : dist x a < r / 2 := hx
      have hw' : dist w a < r / 2 := hw
      linarith
    change |Real.sqrt (aat K.flow 0 S.reference (G.bUo k (c x))
        (S.scale (G.subsequence k) * τ)) -
      Real.sqrt (aat K.flow 0 S.reference (G.bUo k (c w))
        (S.scale (G.subsequence k) * τ))| ≤ _
    rw [G.eWH k q hk₀ x,
      G.eWH k q hk₀ w] at h
    exact h.trans (mul_le_mul_of_nonneg_left hd (by positivity))
theorem yCB
    (G : ahf S) (P : agf K)
    {τ : ℝ} (hτ : 0 < τ) {A : Set G.limit.carrier.carrier} (hA : Qj A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ x ∈ A, G.aA5 k x τ ≤ C := by
  let : Qt G.limit.carrier.carrier := ⟨G.limit.carrier.connected.isPreconnected⟩
  have hbase : ∃ C : ℝ, ∀ᶠ k in atTop,
      |Real.sqrt (G.aA5 k G.limit.base τ)| ≤ C := by
    refine ⟨Real.sqrt ((n : ℝ) / 2 * max (τ ^ 2) (τ ^ 2)⁻¹), .of_forall ?_⟩
    intro k
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    unfold aA5
    rw [G.p4H]
    exact S.p3T P _ hτ
  obtain ⟨C, hC, hc⟩ := Poincare.Analysis.yCC
    (fun k x => Real.sqrt (G.aA5 k x τ))
    (G.yCA P hτ) hbase hA
  refine ⟨C ^ 2, sq_nonneg C, ?_⟩
  filter_upwards [hc] with k hk x hx
  have hs := hk x hx
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hs
  nlinarith [Real.sq_sqrt (G.jZ2 P k x hτ).le,
    Real.sqrt_nonneg (G.aA5 k x τ)]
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
  [SecondCountableTopology M] [Qi M]
  {K : oz n M} {S : afq K}
theorem yA1
    (G : ahf S) (q : G.limit.carrier.carrier)
    {A : Set (Qa ℝ (Fin n))} (hA : Qj A)
    (lC : A ⊆ (extChartAt (𝓡 n) q).target)
    {s t : ℝ} (hst : s ≤ t) (ht : t < 0) :
    TendstoUniformlyOn (fun k (z : ℝ × Qa ℝ (Fin n)) =>
      G.eWJ k q z.1 z.2)
      (fun z => (G.limit.flow.metric z.1).c7
        (extChartAt (𝓡 n) q).symm z.2) atTop (Icc s t ×ˢ A) := by
  let : Qo (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  have hc : Qj ((extChartAt (𝓡 n) q).symm '' A) :=
    hA.image_of_continuousOn ((contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono lC)
  obtain ⟨j, hj⟩ := G.aoZ hc
  obtain ⟨m, hms, hmt⟩ := ((bq5 (hst.trans_lt ht)).and
    (bq5 ht)).exists
  let i := max j m
  have hdom : Icc s t ×ˢ A ⊆ {z | z.1 ∈ a9r i ∧
      z.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion i} := by
    intro z hz
    have cuF : z.1 ∈ a9r m :=
      ⟨(mem_of_mem_nhds hms).1.trans hz.1.1, hz.1.2.trans (mem_of_mem_nhds hmt).2⟩
    exact ⟨eWE (le_max_right j m) cuF, lC hz.2,
      G.auQ (le_max_left j m) (hj (mem_image_of_mem _ hz.2))⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := ε / ((n : ℝ) ^ 2 + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N, _, hN⟩ := G.aWC q i 0 (Icc s t ×ˢ A)
    (isCompact_Icc.prod hA) hdom δ hδ
  filter_upwards [eventually_ge_atTop N] with k hk z hz
  have hentry (a b : Fin n) :
      |(G.eWJ k q z.1 z.2 -
        (G.limit.flow.metric z.1).c7 (extChartAt (𝓡 n) q).symm z.2)
          (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)| ≤ δ := by
    have hh := (hN k hk a b z hz).le
    change |bUk (G.embedding k) q a b z -
      G.limit.carrier.ahT q
        (fun t x v w => (G.limit.flow.metric t).inner x v w) a b z| ≤ δ
    simpa only [bUm, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] using hh
  have hh := atf.fFz _ hδ.le hentry
  have cQ : (n : ℝ) ^ 2 * δ < ε := by
    dsimp [δ]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (by positivity : 0 < (n : ℝ) ^ 2 + 1)).mpr (by nlinarith)
  simpa only [dist_eq_norm, norm_sub_rev] using hh.trans_lt cQ
theorem yA2
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∀ᶠ k : ℕ in atTop, ∀ τ ∈ Icc α β, a9r k ∈ 𝓝 (-τ) := by
  filter_upwards [bq5 (neg_neg_of_pos hα),
    bq5 (neg_neg_of_pos (hα.trans_le hαβ))] with k hkα hkβ τ hτ
  have ha := Icc_mem_nhds_iff.mp hkα
  have hb := Icc_mem_nhds_iff.mp hkβ
  exact Icc_mem_nhds (by linarith [hb.1, hτ.2]) (by linarith [ha.2, hτ.1])
theorem yA4
    (G : ahf S) (q : G.limit.carrier.carrier)
    {A : Set (Qa ℝ (Fin n))} (hA : Qj A)
    (lC : A ⊆ (chartAt (Qa ℝ (Fin n)) q).target)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    TendstoUniformlyOn
      (fun k (z : Qa ℝ (Fin n) × ℝ) =>
        ((S.rescaling (G.subsequence k)).flow.metric (-z.2)).c7
          (G.aBJ k q) z.1)
      (fun z => (G.limit.flow.metric (-z.2)).c7
        (chartAt (Qa ℝ (Fin n)) q).symm z.1) atTop (A ×ˢ Icc α β) := by
  have fNo : A ⊆ (extChartAt (𝓡 n) q).target := by
    simpa only [extChartAt_target, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, preimage_id, range_id, inter_univ] using lC
  have h := (G.yA1 q hA fNo
    (neg_le_neg hαβ) (neg_neg_of_pos hα)).comp
      (fun z : Qa ℝ (Fin n) × ℝ => (-z.2, z.1))
  have hm : A ×ˢ Icc α β ⊆ (fun z : Qa ℝ (Fin n) × ℝ => (-z.2, z.1)) ⁻¹'
      (Icc (-β) (-α) ×ˢ A) := fun z hz => ⟨⟨neg_le_neg hz.2.2, neg_le_neg hz.2.1⟩, hz.1⟩
  apply (h.mono hm).congr
  filter_upwards [G.eWG q hA lC,
    bq5 (by norm_num : (-1 : ℝ) < 0),
    yA2 hα hαβ] with k hk hbase ht z hz
  exact (G.p4c k q hbase (ht z.2 hz.2)
    (hk hz.1)).symm
theorem mcP
    (G : ahf S) (q : G.limit.carrier.carrier)
    {A : Set (Qa ℝ (Fin n))} (hA : Qj A)
    (lC : A ⊆ (chartAt (Qa ℝ (Fin n)) q).target)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    TendstoUniformlyOn
      (fun k (z : Qa ℝ (Fin n) × ℝ) =>
        aO.Dirichlet.as3
          ((S.rescaling (G.subsequence k)).flow.metric (-z.2))
          (G.aBJ k q) z.1)
      (fun z => aO.Dirichlet.as3
        (G.limit.flow.metric (-z.2)) (chartAt (Qa ℝ (Fin n)) q).symm z.1)
      atTop (A ×ˢ Icc α β) := by
  let e := (chartAt (Qa ℝ (Fin n)) q).symm
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨(contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp),
      (contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp)⟩
  have hdom : A ×ˢ Icc α β ⊆ bY.aAD.domain (Iio 0) e := by
    intro z hz
    exact ⟨lC hz.1, by simpa only [interior_Iio, mem_preimage, mem_Iio] using neg_neg_of_pos (hα.trans_le hz.2.1)⟩
  have hcont := (bY.aAD.cux
    G.limit.flow e contMDiffOn_chart_symm contMDiffOn_chart).continuousOn.mono hdom
  simpa only [dF0.p4d] using
    dF0.p4e (hA.prod isCompact_Icc) hcont
      (fun z hz => (G.limit.flow.metric (-z.2)).aVi
        (hD.mfderiv_injective (lC hz.1)))
      (G.yA4
        q hA lC hα hαβ)
theorem p37
    (G : ahf S) (q : G.limit.carrier.carrier)
    {A : Set (Qa ℝ (Fin n))} (hA : Qj A)
    (lC : A ⊆ (chartAt (Qa ℝ (Fin n)) q).target)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ z ∈ A ×ˢ Icc α β, ∀ i j,
      |aO.Dirichlet.as3
        ((S.rescaling (G.subsequence k)).flow.metric (-z.2))
        (G.aBJ k q) z.1 i j| ≤ C := by
  let e := (chartAt (Qa ℝ (Fin n)) q).symm
  have hdom : A ×ˢ Icc α β ⊆ bY.aAD.domain (Iio 0) e := by
    intro z hz
    exact ⟨lC hz.1, by simpa only [interior_Iio, mem_preimage, mem_Iio] using neg_neg_of_pos (hα.trans_le hz.2.1)⟩
  have hcont : Qu (fun z => aO.Dirichlet.as3
      (G.limit.flow.metric (-z.2)) e z.1) (A ×ˢ Icc α β) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (bY.aAD.evr G.limit.flow e
      contMDiffOn_chart_symm contMDiffOn_chart i j).continuousOn.mono hdom
  obtain ⟨C, hC, hb⟩ := dF0.mcS
    (hA.prod isCompact_Icc) hcont
      (G.mcP
        q hA lC hα hαβ)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with k hk z hz i j
  simpa only [Real.norm_eq_abs] using
    (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (hk z hz))
end PoincareMT.ahf
end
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
theorem jZY (g : RiemannianMetric n M)
    (e : OpenPartialHomeomorph (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (Qa ℝ (Fin n))} (hO : IsOpen O)
    (hOc : Qj (closure O)) (hOs : closure O ⊆ e.source)
    {u : Qa ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hu : LipschitzOnWith L u O) :
    IntegrableOn (fun x => g.zR e x *
      fderiv ℝ u x ((g.c7 e x).inverse (fderiv ℝ u x))) O := by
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
  simpa only [aO.Dirichlet.cYh] using
    Poincare.Analysis.Elliptic.yBc hO hu hA
end PoincareMT.RiemannianMetric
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
namespace RiemannianMetric
theorem yBd
    {g h : RiemannianMetric n M} {c : ℝ}
    (hs : ∀ x (v w : Qc (𝓡 n) x), g.inner x v w = c * h.inner x v w)
    (e : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n)) :
    g.c7 e x = c • h.c7 e x := by
  ext v w
  exact hs _ _ _
theorem yBe
    {g h : RiemannianMetric n M} {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ x (v w : Qc (𝓡 n) x), g.inner x v w = c * h.inner x v w)
    (e : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n)) :
    g.zR e x = Real.sqrt (c ^ n) * h.zR e x := by
  have f0G : Matrix.of (fun i j : Fin n => g.inner (e x)
      (mfderiv (𝓡 n) (𝓡 n) e x (EuclideanSpace.basisFun (Fin n) ℝ i))
      (mfderiv (𝓡 n) (𝓡 n) e x (EuclideanSpace.basisFun (Fin n) ℝ j))) =
      c • Matrix.of (fun i j : Fin n => h.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x (EuclideanSpace.basisFun (Fin n) ℝ i))
        (mfderiv (𝓡 n) (𝓡 n) e x (EuclideanSpace.basisFun (Fin n) ℝ j))) := by
    ext i j
    exact hs _ _ _
  unfold zR
  rw [f0G, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (pow_nonneg hc _)]
theorem yBf
    {g h : RiemannianMetric n M} {c : ℝ} (hc : 0 < c)
    (hs : ∀ x (v w : Qc (𝓡 n) x), g.inner x v w = c * h.inner x v w)
    {e : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (he : Function.Injective (mfderiv (𝓡 n) (𝓡 n) e x))
    (a : Qa ℝ (Fin n) →L[ℝ] ℝ) :
    (g.c7 e x).inverse a = c⁻¹ • (h.c7 e x).inverse a := by
  apply (g.aVi he).inverse_apply_eq.mpr
  rw [yBd hs]
  simp only [smul_apply, map_smul,
    (h.aVi he).self_apply_inverse, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]
end RiemannianMetric
variable [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
namespace aUH
variable {K : oz n M} {s : ℝ} (R : aUH K s)
theorem mcX {τ : ℝ} (hτ : 0 < τ)
    (e : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n)) :
    (R.flow.metric (-τ)).zR e x =
      Real.sqrt ((1 / s) ^ n) * (K.flow.metric (0 - s * τ)).zR e x := by
  have hs : ∀ y (v w : Qc (𝓡 n) y),
      (R.flow.metric (-τ)).inner y v w = (1 / s) * (K.flow.metric (0 - s * τ)).inner y v w := by
    intro y v w
    simpa only [mul_neg, zero_sub] using R.dVx (-τ) (neg_neg_of_pos hτ) y v w
  exact RiemannianMetric.yBe
    (one_div_pos.mpr R.ai5).le hs e x
theorem jZZ {τ : ℝ} (hτ : 0 < τ)
    {e : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (he : Function.Injective (mfderiv (𝓡 n) (𝓡 n) e x))
    (a : Qa ℝ (Fin n) →L[ℝ] ℝ) :
    ((R.flow.metric (-τ)).c7 e x).inverse a =
      s • ((K.flow.metric (0 - s * τ)).c7 e x).inverse a := by
  have hs : ∀ y (v w : Qc (𝓡 n) y),
      (R.flow.metric (-τ)).inner y v w = (1 / s) * (K.flow.metric (0 - s * τ)).inner y v w := by
    intro y v w
    simpa only [mul_neg, zero_sub] using R.dVx (-τ) (neg_neg_of_pos hτ) y v w
  simpa only [one_div, inv_inv] using
    RiemannianMetric.yBf
      (one_div_pos.mpr R.ai5) hs he a
end aUH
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
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M]
  {K : oz n M}
theorem yCP
    (P : agf K) (p x y : M) {τ : ℝ} (hτ : 0 < τ) :
    |Real.sqrt (aat K.flow 0 p x τ) - Real.sqrt (aat K.flow 0 p y τ)| ≤
      (2 * Real.sqrt (3 / τ)) * ((K.flow.metric (0 - τ)).edist x y).toReal := by
  let g := K.flow.metric (0 - τ)
  have hcomplete : mC g := K.complete (0 - τ) (by linarith)
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hdist⟩ :=
    g.bzJ hcomplete x y
  let f : ℝ → ℝ := fun s => Real.sqrt (aat K.flow 0 p (γ s) τ)
  let D : ℝ≥0 := Real.toNNReal ((2 * Real.sqrt (3 / τ)) * (g.edist x y).toReal)
  have hD : (D : ℝ) = (2 * Real.sqrt (3 / τ)) * (g.edist x y).toReal :=
    Real.coe_toNNReal _ (by positivity)
  have hlocal : ∀ t ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝[Icc (0 : ℝ) 1] t, LipschitzOnWith D f U := by
    intro t ht
    obtain ⟨U, hU, htU, hbound⟩ := P.yCQ p (γ t) hτ
    have htI : t ∈ Ioo (-ε) (1 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpre : γ ⁻¹' U ∈ 𝓝 t :=
      (hγ.contMDiffAt htI).continuousAt.preimage_mem_nhds (hU.mem_nhds htU)
    refine ⟨γ ⁻¹' U ∩ Icc (0 : ℝ) 1,
      inter_mem (mem_nhdsWithin_of_mem_nhds hpre) self_mem_nhdsWithin,
      LipschitzOnWith.of_dist_le_mul ?_⟩
    intro s hs v hv
    have hb := hbound (γ s) hs.1 (γ v) hv.1
    have hd : (g.edist (γ s) (γ v)).toReal = |s - v| * (g.edist x y).toReal := by
      rw [hdist s hs.2 v hv.2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    change |f s - f v| ≤ _ at hb
    change dist (f s) (f v) ≤ _
    rw [Real.dist_eq, Real.dist_eq, hD]
    exact hb.trans_eq (by rw [hd]; ring)
  have h := Poincare.Analysis.yCR
    (by norm_num : (0 : ℝ) ≤ 1) D hlocal
  simpa only [f, hγ0, hγ1, hD, sub_zero, mul_one, abs_sub_comm] using h
theorem yCI
    (P : agf K) (p x y : M) {τ : ℝ} (hτ : 0 < τ) :
    aat K.flow 0 p y τ ≤
      (Real.sqrt (aat K.flow 0 p x τ) +
        (2 * Real.sqrt (3 / τ)) * ((K.flow.metric (0 - τ)).edist x y).toReal) ^ 2 := by
  have h := P.yCP p x y hτ
  have hxy := (abs_le.mp h).1
  have hx := Real.sqrt_nonneg (aat K.flow 0 p x τ)
  have hy := Real.sqrt_nonneg (aat K.flow 0 p y τ)
  have hd : 0 ≤ (2 * Real.sqrt (3 / τ)) * ((K.flow.metric (0 - τ)).edist x y).toReal := by positivity
  nlinarith [Real.sq_sqrt (P.cTU p y τ hτ).le]
end PoincareMT.agf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory VectorField
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem aO.yBu
    {g : RiemannianMetric n M} (D : aO g)
    (e : OpenPartialHomeomorph (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {f φ : M → ℝ} (hφ : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (e x)) :
    mvfderiv (𝓡 n) f (e x) (D.gradient φ (e x)) =
      fderiv ℝ (φ ∘ e) x
        ((g.c7 e x).inverse (fderiv ℝ (f ∘ e) x)) := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hi : (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible := ⟨hD.mfderiv hx, rfl⟩
  have hchain := congrArg (fun A => A (mpullback (𝓡 n) (𝓡 n) e (D.gradient φ) x))
    (mvfderiv_comp x hf (hD.mdifferentiableAt hx))
  simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
    ContinuousLinearMap.comp_apply] at hchain
  have hleft : fderiv ℝ (f ∘ e) x (mpullback (𝓡 n) (𝓡 n) e (D.gradient φ) x) =
      mvfderiv (𝓡 n) f (e x) (D.gradient φ (e x)) := by
    change fderiv ℝ (f ∘ e) x (mpullback (𝓡 n) (𝓡 n) e (D.gradient φ) x) =
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x (mpullback (𝓡 n) (𝓡 n) e (D.gradient φ) x))
      at hchain
    change _ = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (e x) (D.gradient φ (e x))
    simpa only [mpullback, hi.self_apply_inverse] using hchain
  rw [← hleft, D.p32 e he hei hφ hx,
    aO.p33 g (hD.mfderiv_injective hx)]
namespace agf
open aO.Dirichlet
variable [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
  {K : oz n M}
theorem mcW
    (P : agf K) (p : M) {τ : ℝ} (hτ : 0 < τ)
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hOs : O ⊆ e.source)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) (hφ0 : ∀ x, 0 ≤ φ x) :
    let g := K.flow.metric (0 - τ)
    let D := K.flow.connection (0 - τ)
    let l := fun x => aat K.flow 0 p (e x) τ
    let B := fun x => (φ x *
      (-fderiv ℝ l x ((g.c7 e x).inverse (fderiv ℝ l x)) +
        D.aF (e x) + (l x - (n : ℝ)) / τ) -
      2 * fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ l x))) *
      g.zR e x
    IntegrableOn B O ∧ (∫ x in O, B x) ≤ 0 := by
  let g := K.flow.metric (0 - τ)
  let D := K.flow.connection (0 - τ)
  let ψ := c7D e φ
  let l := fun q => aat K.flow 0 p q τ
  let B := fun q => ψ q * (-aTL K.flow 0
    (fun z => aat K.flow 0 p z.1 z.2) τ q +
    D.aF q + (l q - (n : ℝ)) / τ)
  let d := fun q => mvfderiv (𝓡 n) l q (D.gradient ψ q)
  let F := fun q => B q - 2 * d q
  have hφs : tsupport φ ⊆ e.source := hφO.trans hOs
  have hψ := g8F e hei hφ hφc hφs
  have hψc := jha e hφc hφs
  have hψs : tsupport ψ ⊆ e.target := by
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := dj8 e hφc hφs hy
    exact e.map_source (hφs hx)
  have hψ0 : ∀ y, 0 ≤ ψ y := by
    intro y
    dsimp only [ψ, c7D]
    by_cases hy : y ∈ e.target
    · simpa only [indicator_of_mem hy, Function.comp_apply] using hφ0 (e.symm y)
    · simp only [indicator_of_notMem hy, le_refl]
  have hw := P.yAy p hτ hψ hψc hψ0
  simp only [auP] at hw
  have hB : Integrable B g.e6 := hw.1
  have hd : Integrable d g.e6 := hw.2.1
  have hF : Integrable F g.e6 := hB.sub (hd.const_mul 2)
  have hFi : (∫ q, F q ∂g.e6) ≤ 0 := by
    dsimp only [F]
    rw [integral_sub hB (hd.const_mul 2), integral_const_mul]
    exact hw.2.2
  have avB {y : M} (hy : y ∉ tsupport ψ) : F y = 0 := by
    dsimp only [F, B, d]
    rw [image_eq_zero_of_notMem_tsupport hy, D.bVB hy]
    simp only [map_zero, mul_zero, zero_mul, sub_zero]
  obtain ⟨hi, apo⟩ := g.tyc e he hei hF.integrableOn
  have ajC : (∫ y in e.target, F y ∂g.e6) = ∫ y, F y ∂g.e6 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => avB (fun hs => hy (hψs hs)))
  have hzero {x : EuclideanSpace ℝ (Fin n)} (hxs : x ∈ e.source) (xQ : x ∉ O) :
      F (e x) * g.zR e x = 0 := by
    have hx : e x ∉ tsupport ψ := by
      intro hs
      obtain ⟨y, hy, hyx⟩ := dj8 e hφc hφs hs
      exact xQ ((e.injOn (hφs hy) hxs hyx) ▸ hφO hy)
    rw [avB hx, zero_mul]
  have arT : (∫ x in e.source, F (e x) * g.zR e x) =
      ∫ x in O, F (e x) * g.zR e x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_source.measurableSet hOs
      (fun x hx => hzero hx.1 hx.2)
  obtain ⟨V⟩ := P.cAZ (τ + 1) (by linarith)
  obtain ⟨R⟩ := V.dVC p
  have hae := iCi R hτ (by linarith) e he hei
  have heq : (fun x => F (e x) * g.zR e x) =ᵐ[volume.restrict O]
      (fun x => (φ x *
        (-fderiv ℝ (l ∘ e) x ((g.c7 e x).inverse (fderiv ℝ (l ∘ e) x)) +
          D.aF (e x) + (l (e x) - (n : ℝ)) / τ) -
        2 * fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ (l ∘ e) x))) *
          g.zR e x) := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hO.measurableSet] with x hx xQ
    obtain ⟨r⟩ := R.dFY (e x, τ) (hx (hOs xQ))
    have hl : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) l (e x) :=
      (iCg r).mdifferentiableAt (by simp)
    have hψφ : (ψ ∘ e) =ᶠ[𝓝 x] φ := by
      filter_upwards [e.open_source.mem_nhds (hOs xQ)] with y hy
      exact gms e φ hy
    have hnorm := D.jZ0 e he hei (hOs xQ) hl
    have hpair := D.yBu e he hei hψ (hOs xQ) hl
    rw [hψφ.fderiv_eq] at hpair
    dsimp only [F, B, d]
    rw [show ψ (e x) = φ x from gms e φ (hOs xQ),
      mcE, hnorm, hpair]
  refine ⟨(hi.mono_set hOs).congr heq, ?_⟩
  change (∫ x in O, _) ≤ 0
  dsimp only [g, D, l, Function.comp_def] at heq
  rw [← integral_congr_ae heq, ← arT, ← apo, ajC]
  exact hFi
end agf
end PoincareMT
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open Poincare.Geometry.Riemannian.akh
open scoped Topology Manifold ContDiff Bundle
universe u
namespace PoincareMT.cvx
theorem lGe :
    ∃ K : ℝ, ∀ {M : Type u} [Qb M]
      [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
      [Qf M] [Qg M] [T2Space M] [T3Space M]
      (g : RiemannianMetric 3 M) (D : aO g)
      (f : e8 → M) {ε r : ℝ}, 0 < ε → ε < 1 / 2 → 0 < r →
      IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
        (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) →
      acF ε 0 (fun z v w => r⁻¹ ^ 2 * oP g f z v w) →
      ∀ a : M → ℝ,
      Qh (𝓡 3) 𝓘(ℝ, ℝ) ∞ a (f '' (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)) →
      (∀ z ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹, a (f z) = z.2) →
      ∀ {z : e8}, z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ →
      ∀ v : Qc (𝓡 3) (f z), g.cV (f z) v = 1 →
      |D.k8 a (f z) v v| ≤ K * ε / r ^ 2 := by
  let e : n6 ≃L[ℝ] Qa ℝ (Fin 3) :=
    (RiemannianMetric.alu 2).trans d9.cBy
  let ell : Qa ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ).comp e.symm.toContinuousLinearMap
  let A : ℝ := (2 * (max 1 ‖e.toContinuousLinearMap‖) ^ 2)⁻¹
  let d : ℝ := 216 * ‖e.symm.toContinuousLinearMap‖ ^ 3
  have d55 : 0 < max 1 ‖e.toContinuousLinearMap‖ :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hA : 0 < A := by dsimp [A]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  refine ⟨3 * ‖ell‖ * d / (2 * A ^ 2), ?_⟩
  intro M _ _ _ _ _ _ _ g D f ε r hε aHu hr hf lZ a ha foU z hz u hu
  rcases z with ⟨q, s⟩
  have a1J : ε ≤ 1 := aHu.le.trans (by norm_num)
  let p := e (0, s)
  obtain ⟨B, hp, hBs, hBi, lC⟩ := yI1 hf q hz e
  have hpx : B p = f (q, s) := by
    rw [lC]
    simp only [Function.comp_apply, p, e.symm_apply_apply, bym,
      a9O]
  have hB : B.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨hBs.mdifferentiableOn (by simp), hBi.mdifferentiableOn (by simp)⟩
  have hinv : (mfderiv (𝓡 3) (𝓡 3) B p).IsInvertible := ⟨hB.mfderiv hp, rfl⟩
  obtain ⟨v, hv⟩ := hinv.surjective u
  have jG (w : n6) :
      (r ^ 2 / 2) * ‖w‖ ^ 2 ≤ g.aiY (bym f q) (0, s) w w := by
    have h := ieF g hε.le a1J hf.contMDiffOn lZ q hz w
    have kF : (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤
        bmK g f (r⁻¹ ^ 2) q (0, s) w w :=
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans h
    change (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ r⁻¹ ^ 2 *
      g.aiY (bym f q) (0, s) w w at kF
    calc
      _ = r ^ 2 * ((1 / 2 : ℝ) * ‖w‖ ^ 2) := by ring
      _ ≤ r ^ 2 * (r⁻¹ ^ 2 * g.aiY
          (bym f q) (0, s) w w) :=
        mul_le_mul_of_nonneg_left kF (sq_nonneg r)
      _ = _ := by field_simp [hr.ne']
  have hell (w : Qa ℝ (Fin 3)) :
      (A * r ^ 2) * ‖w‖ ^ 2 ≤ g.c7 B p w w := by
    have h := lFT e
      (g.aiY (bym f q) (0, s)) jG w
    rw [lC]
    change _ ≤ g.aiY (bym f q ∘ e.symm) p w w
    erw [g.jLE e.symm.toContinuousLinearMap
      ((dBM hf.contMDiffOn q (y := e.symm p)
        (by simpa only [p, e.symm_apply_apply] using hz)).mdifferentiableAt (by simp))]
    rw [show e.symm.toContinuousLinearMap p = (0, s) from e.symm_apply_apply _]
    exact h
  have nQ : ‖fderiv ℝ (g.c7 B) p‖ ≤ d * r ^ 2 * ε := by
    rw [lC]
    have h := lGh g hε a1J hr
      hf.contMDiffOn lZ q hz e
    exact h.trans_eq (by dsimp only [d]; ring)
  have hunit : g.c7 B p v v = 1 := by
    have hpos : 0 ≤ g.inner (f (q, s)) u u := by
      by_cases hz : u = 0
      · simp [hz]
      · exact (g.pos (f (q, s)) u hz).le
    have hsq := congrArg (fun t : ℝ => t ^ 2) hu
    dsimp only [RiemannianMetric.cV] at hsq
    rw [Real.sq_sqrt hpos, one_pow] at hsq
    change g.inner (B p) (mfderiv (𝓡 3) (𝓡 3) B p v)
      (mfderiv (𝓡 3) (𝓡 3) B p v) = 1
    rw [hv, hpx]
    exact hsq
  have hcomp : (fun x : Qa ℝ (Fin 3) => a (B x)) =ᶠ[𝓝 p] ell := by
    have iJ : ∀ᶠ y in 𝓝 p, (e.symm y).2 ∈ Ioo (-ε⁻¹) ε⁻¹ :=
      (continuous_snd.comp e.symm.continuous).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by simpa only [Function.comp_apply, p, e.symm_apply_apply] using hz))
    filter_upwards [iJ] with y hy
    rw [lC]
    exact foU _ ⟨mem_univ _, hy⟩
  have mek : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ a (B p) := by
    rw [hpx]
    apply ha.contMDiffAt
    rw [← hf.isLocalHomeomorphOn.map_nhds_eq ⟨mem_univ q, hz⟩]
    exact Filter.image_mem_map ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ q, hz⟩)
  have h := abq.pgC
    ell hA hd hr hε.le hell nQ hunit
  have aze := d9.pgB D B hBs hBi hp mek hcomp v v
  rw [hv, hpx] at aze
  rw [aze, abs_neg]
  exact h
end PoincareMT.cvx
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
open abq ah8 aRH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem ouj (D : aO g)
    (b : M) {φ : aW → M} {a : aW → ℝ} {O : Set aW}
    {p : aW} (hO : IsOpen O) (hp : p ∈ O) (d e : aW)
    (hφ : ContMDiffOn (𝓡 2) (𝓡 n) ∞ φ O)
    (lC : ∀ q ∈ O, φ q ∈ (extChartAt (𝓡 n) b).source)
    (ai3 :
      let c := extChartAt (𝓡 n) b
      let u := c ∘ φ
      let B := g.c7 c.symm
      ∀ q ∈ O,
        aco (aaZ B) u (fun r => fderiv ℝ u r d) d q +
          aco (aaZ B) u (fun r => fderiv ℝ u r e) e q = 0)
    (hdd : ∀ q ∈ O, g.inner (φ q) (mfderiv (𝓡 2) (𝓡 n) φ q d)
      (mfderiv (𝓡 2) (𝓡 n) φ q d) = a q)
    (hee : ∀ q ∈ O, g.inner (φ q) (mfderiv (𝓡 2) (𝓡 n) φ q e)
      (mfderiv (𝓡 2) (𝓡 n) φ q e) = a q)
    (hde : ∀ q ∈ O, g.inner (φ q) (mfderiv (𝓡 2) (𝓡 n) φ q d)
      (mfderiv (𝓡 2) (𝓡 n) φ q e) = 0)
    (ha : 0 < a p) :
    ((fderiv ℝ a p d) ^ 2 + (fderiv ℝ a p e) ^ 2) / a p -
      2 * D.jW (φ p) (mfderiv (𝓡 2) (𝓡 n) φ p d)
        (mfderiv (𝓡 2) (𝓡 n) φ p e) (mfderiv (𝓡 2) (𝓡 n) φ p d)
        (mfderiv (𝓡 2) (𝓡 n) φ p e) ≤
      fderiv ℝ (fun q => fderiv ℝ a q d) p d +
        fderiv ℝ (fun q => fderiv ℝ a q e) p e := by
  let c := extChartAt (𝓡 n) b
  let u := c ∘ φ
  let B := g.c7 c.symm
  have hφq (q : aW) (hq : q ∈ O) : ContMDiffAt (𝓡 2) (𝓡 n) ∞ φ q :=
    hφ.contMDiffAt (hO.mem_nhds hq)
  have hc (q : aW) (hq : q ∈ O) : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (φ q) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using lC q hq)
  have hu : ContDiffOn ℝ ∞ u O := by
    intro q hq
    exact (contMDiffAt_iff_contDiffAt.mp ((hc q hq).comp q (hφq q hq))).contDiffWithinAt
  have hdu (q : aW) (hq : q ∈ O) (v : aW) :
      fderiv ℝ u q v = mfderiv (𝓡 n) (𝓡 n) c (φ q)
        (mfderiv (𝓡 2) (𝓡 n) φ q v) := by
    have h := mfderiv_comp q ((hc q hq).mdifferentiableAt (by simp))
      ((hφq q hq).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact congrArg (fun L => L v) h
  have hpair (q : aW) (hq : q ∈ O) (v w : aW) :
      B (u q) (fderiv ℝ u q v) (fderiv ℝ u q w) =
        g.inner (φ q) (mfderiv (𝓡 2) (𝓡 n) φ q v) (mfderiv (𝓡 2) (𝓡 n) φ q w) := by
    rw [hdu q hq v, hdu q hq w]
    exact c7J g b (lC q hq) _ _
  have hR : B (u p) (be2 B (u p) (fderiv ℝ u p d)
      (fderiv ℝ u p e) (fderiv ℝ u p e)) (fderiv ℝ u p d) =
      D.jW (φ p) (mfderiv (𝓡 2) (𝓡 n) φ p d)
        (mfderiv (𝓡 2) (𝓡 n) φ p e) (mfderiv (𝓡 2) (𝓡 n) φ p d)
        (mfderiv (𝓡 2) (𝓡 n) φ p e) := by
    rw [hdu p hp d, hdu p hp e]
    erw [dM0 g D b (lC p hp)]
    exact c7J g b (lC p hp) _ _
  have hnonneg (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ B (u p) v v := by
    change 0 ≤ g.inner (c.symm (u p)) (mfderiv (𝓡 n) (𝓡 n) c.symm (u p) v)
      (mfderiv (𝓡 n) (𝓡 n) c.symm (u p) v)
    by_cases hv : mfderiv (𝓡 n) (𝓡 n) c.symm (u p) v = 0
    · rw [hv]
      simp
    · exact (g.pos _ _ hv).le
  have h := q6.sO1 hO
    (isOpen_extChartAt_target b) hp d e hu (g.apf b)
    (fun q hq => c.map_source (lC q hq))
    (fun _ _ _ _ => g.symm _ _ _) (fun _ hx => g.aDh b hx)
    hnonneg ai3
    (fun q hq => (hpair q hq d d).trans (hdd q hq))
    (fun q hq => (hpair q hq e e).trans (hee q hq))
    (fun q hq => (hpair q hq d e).trans (hde q hq)) ha
  rw [hR] at h
  exact h
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M30
theorem mfR
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M}
    (D : aO g) (hD : D.adt) (x : M)
    {K : ℝ} (hK : 0 ≤ K)
    (hR : D.aF x ≤ K)
    (hX : D.agn x ≤ K) :
    |D.iQ x| ≤ 13 * K := by
  obtain ⟨k1, k2, k3, h12, h23, asM, hscalar, hnorm⟩ :=
    D.eHK hD x
  have hneg : -k3 ≤ K := by
    have yMS : -D.a1j x ≤ K :=
      (le_max_left _ _).trans hX
    simpa only [asM] using yMS
  rw [abs_of_nonneg (show 0 ≤ D.iQ x from Real.sqrt_nonneg _)]
  exact Poincare.p72 (R₀ := K)
    h12 h23 hscalar hnorm hR le_rfl hK (by linarith)
theorem yMT
    (hC : kD.{u})
    (F : uO.{u}) (p : F.point)
    {K : ℝ} (hK : 0 ≤ K)
    (hR : F.scalar p ≤ K)
    (hX : (F.connection p.1).agn p.2 ≤ K) :
    |F.aPX p| ≤ 13 * K := by
  exact mfR (F.connection p.1)
    (hC.acO 3 (F.slice p.1).carrier (F.metric p.1) (F.connection p.1))
    p.2 hK hR hX
theorem j0M
    (hC : kD.{u}) (S : aew.{u})
    (ajQ : ∀ k, da2 (S.flow k))
    (B : ℝ) (hB : 0 ≤ B) (eta : ℝ) (jh : 0 < eta) :
    ∀ᶠ k : ℕ in atTop, ∀ t, t ∈ (S.flow k).interval →
      ∀ x : ((S.flow k).slice t).carrier,
        (S.flow k).scalar ⟨t, x⟩ ≤ B * S.scale k →
        |(S.flow k).aPX ⟨t, x⟩| ≤ (13 * max B 1) * S.scale k ∧
          ((S.flow k).connection t).agn x ≤ eta * S.scale k := by
  filter_upwards [p73 S ajQ B hB (min eta 1)
    (lt_min jh zero_lt_one)] with k hk
  intro t ht x hR
  have hQ : 0 < S.scale k := S.aez k
  have hK : 0 ≤ max B 1 * S.scale k :=
    mul_nonneg (zero_le_one.trans (le_max_right B 1)) hQ.le
  have hR' : (S.flow k).scalar ⟨t, x⟩ ≤ max B 1 * S.scale k :=
    hR.trans (mul_le_mul_of_nonneg_right (le_max_left B 1) hQ.le)
  have hX := hk t ht x hR
  have hX' : ((S.flow k).connection t).agn x ≤
      max B 1 * S.scale k :=
    hX.trans (mul_le_mul_of_nonneg_right
      ((min_le_right eta 1).trans (le_max_right B 1)) hQ.le)
  refine ⟨?_, hX.trans (mul_le_mul_of_nonneg_right (min_le_left eta 1) hQ.le)⟩
  simpa only [mul_assoc] using
    yMT hC (S.flow k) ⟨t, x⟩
      hK hR' hX'
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30.Cylinder
private noncomputable def p8c (F : uO.{u})
    {s t : ℝ} (h : s = t) :
    (F.slice s).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (F.slice t).carrier := by
  subst t
  exact Diffeomorph.refl (𝓡 3) (F.slice s).carrier ∞
private theorem mf0 (F : uO.{u})
    {s t : ℝ} (h : s = t) (x : (F.slice s).carrier) :
    (⟨t, p8c F h x⟩ : F.point) = (⟨s, x⟩ : F.point) := by
  subst t
  rfl
private theorem j0R (a q t0 s : ℝ) :
    a + (t0 + s) / q = (a + t0 / q) + s / q := by
  simp only [add_div, add_assoc]
variable {F : uO.{u}} {C : l5.{u}}
  {a q : ℝ} {J : mO} {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
  (t0 : J.domain)
  (V : TopologicalSpace.Opens (F.slice (a + t0.val / q)).carrier)
  (hV : (V : Set (F.slice (a + t0.val / q)).carrier) ⊆
    e.forward t0.val t0.property '' (U : Set C.carrier))
  {I : Set ℝ}
  (hI : I ⊆ (fun s : ℝ => t0.val + s) ⁻¹' J.domain)
noncomputable def bX7 :
    abI F (F.slice (a + t0.val / q))
      (a + t0.val / q) q I V := by
  let H0 := baT e t0
  let D (s : ℝ) := p8c F (j0R a q t0.val s)
  have az2 (y : (F.slice (a + t0.val / q)).carrier) (hy : y ∈ H0.target) :
      e.inverse t0.val t0.property y ∈ U := H0.map_target hy
  let R : abI F (F.slice (a + t0.val / q))
      (a + t0.val / q) q I H0.target := {
    iO := e.iO
    forward := fun s hs => D s ∘ e.forward (t0.val + s) (hI hs) ∘
      e.inverse t0.val t0.property
    inverse := fun s hs => e.forward t0.val t0.property ∘
      e.inverse (t0.val + s) (hI hs) ∘ (D s).symm
    aa6 := fun s hs => (D s).contMDiff.comp_contMDiffOn
      ((e.aa6 (t0.val + s) (hI hs)).comp
        (e.yF t0.val t0.property) az2)
    yF := by
      intro s hs
      apply (e.aa6 t0.val t0.property).comp
      · apply (e.yF (t0.val + s) (hI hs)).comp
          (D s).symm.contMDiff.contMDiffOn
        rintro y ⟨x, hx, rfl⟩
        change (D s).symm (D s (e.forward (t0.val + s) (hI hs)
          (e.inverse t0.val t0.property x))) ∈
            e.forward (t0.val + s) (hI hs) '' (U : Set C.carrier)
        rw [Diffeomorph.symm_apply_apply]
        exact mem_image_of_mem (e.forward (t0.val + s) (hI hs)) (az2 x hx)
      · rintro y ⟨x, hx, rfl⟩
        change e.inverse (t0.val + s) (hI hs)
          ((D s).symm (D s (e.forward (t0.val + s) (hI hs)
            (e.inverse t0.val t0.property x)))) ∈ U
        rw [Diffeomorph.symm_apply_apply,
          e.tA (t0.val + s) (hI hs) (az2 x hx)]
        exact az2 x hx
    tA := by
      intro s hs x hx
      simpa only [Function.comp_apply, Diffeomorph.symm_apply_apply,
        e.tA (t0.val + s) (hI hs) (az2 x hx)] using
          e.z7 t0.val t0.property hx
    z7 := by
      intro s hs y hy
      obtain ⟨x, hx, rfl⟩ := hy
      simp only [Function.comp_apply, Diffeomorph.symm_apply_apply,
        e.tA (t0.val + s) (hI hs) (az2 x hx),
        e.z7 t0.val t0.property hx]
    embedding := by
      have lB : Topology.IsEmbedding (fun s : I => t0.val + s.val) :=
        (Homeomorph.addLeft t0.val).isEmbedding.comp
          (Topology.IsEmbedding.subtypeVal :
            Topology.IsEmbedding (Subtype.val : I → ℝ))
      have oD : Topology.IsEmbedding
          (fun y : H0.target =>
            (⟨e.inverse t0.val t0.property y.val, az2 y.val y.property⟩ : U)) :=
        H0.symm.toHomeomorphSourceTarget.isEmbedding
      have h := e.embedding.comp
        ((lB.codRestrict J.domain (fun s => hI s.property)).prodMap oD)
      convert h using 1
      funext p
      exact mf0 F (j0R a q t0.val p.1.val) _
    aAZ := by
      intro s hs x hx
      obtain ⟨b, y, δ, hδ, agg⟩ := e.aAZ
        (t0.val + s) (hI hs) (e.inverse t0.val t0.property x) (az2 x hx)
      refine ⟨b, y, δ, hδ, ?_⟩
      intro s' hs' iJ
      have bpW : |(t0.val + s') - (t0.val + s)| < δ := by
        rw [show (t0.val + s') - (t0.val + s) = s' - s by ring]
        exact iJ
      obtain ⟨hb, yI⟩ := agg (t0.val + s') (hI hs') bpW
      have ht := j0R a q t0.val s'
      have hb' : (a + t0.val / q) + s' / q ∈ (F.box b).interval := ht ▸ hb
      refine ⟨hb', ?_⟩
      have aAW :
          (⟨(a + t0.val / q) + s' / q,
            D s' (e.forward (t0.val + s') (hI hs')
              (e.inverse t0.val t0.property x))⟩ : F.point) =
          (⟨(a + t0.val / q) + s' / q,
            (F.box b).forward _ hb' y⟩ : F.point) := by
        calc
          _ = (⟨a + (t0.val + s') / q,
            e.forward (t0.val + s') (hI hs')
              (e.inverse t0.val t0.property x)⟩ : F.point) :=
                mf0 F ht _
          _ = (⟨a + (t0.val + s') / q, (F.box b).forward _ hb y⟩ : F.point) :=
            congrArg (Sigma.mk _) yI
          _ = _ := congrArg
            (fun t : (F.box b).interval =>
              (⟨t.val, (F.box b).forward t.val t.property y⟩ : F.point))
            (show (⟨a + (t0.val + s') / q, hb⟩ : (F.box b).interval) =
              ⟨(a + t0.val / q) + s' / q, hb'⟩ from Subtype.ext ht)
      exact eq_of_heq (Sigma.mk.inj_iff.mp aAW).2 }
  exact R.restrict Subset.rfl hV
@[simp] theorem p8d (s : ℝ) (hs : s ∈ I)
    (y : (F.slice (a + t0.val / q)).carrier) :
    (bX7 e t0 V hV hI).aaF s hs y =
      e.aaF (t0.val + s) (hI hs)
        (e.inverse t0.val t0.property y) :=
  mf0 F (j0R a q t0.val s) _
theorem yNh (hzero : (0 : ℝ) ∈ I)
    (y : (F.slice (a + t0.val / q)).carrier) (hy : y ∈ V) :
    (bX7 e t0 V hV hI).aaF 0 hzero y =
      (⟨a + t0.val / q, y⟩ : F.point) := by
  rw [p8d]
  calc
    _ = e.aaF t0.val t0.property (e.inverse t0.val t0.property y) :=
      congrArg (fun s : J.domain =>
        e.aaF s.val s.property (e.inverse t0.val t0.property y))
        (show (⟨t0.val + 0, hI hzero⟩ : J.domain) = t0 from
          Subtype.ext (add_zero t0.val))
    _ = _ := congrArg (fun x : (F.slice (a + t0.val / q)).carrier =>
      (⟨a + t0.val / q, x⟩ : F.point))
      (e.z7 t0.val t0.property (hV hy))
end PoincareMT.M30.Cylinder
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
noncomputable def b69 (S : aew.{u})
    (k : ℕ) (t : ℝ) :
    RiemannianMetric 3
      ((S.flow k).slice ((S.base k).1 + t / S.scale k)).carrier :=
  M13.ado ((S.flow k).metric ((S.base k).1 + t / S.scale k))
    (S.scale k) (S.aez k)
noncomputable def bX8
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (k : ℕ) (t : ℝ)
    (ht : t ∈ Icc (-G.exhaustion.time k) 0) :
    OpenPartialHomeomorph G.limit.carrier.carrier
      ((S.flow (G.subsequence k)).slice
        ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))).carrier := by
  let W : mO := {
    domain := Icc (-G.exhaustion.time k) 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨-G.exhaustion.time k,
      ⟨le_rfl, neg_nonpos.mpr (G.exhaustion.af7 k).le⟩,
      0, ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩,
      (neg_lt_zero.mpr (G.exhaustion.af7 k)).ne⟩ }
  let U : TopologicalSpace.Opens G.limit.rS.carrier :=
    ⟨G.exhaustion.space k, G.exhaustion.ak0 k⟩
  exact Cylinder.baT (J := W) (U := U) (G.embedding k) ⟨t, ht⟩
theorem dGb
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (k : ℕ) (t : ℝ)
    (ht : t ∈ Icc (-G.exhaustion.time k) 0) {x : G.limit.carrier.carrier}
    (hx : x ∈ G.exhaustion.space k) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (bX8 G k t ht) x :=
  (G.embedding k).aa6 t ht x hx |>.contMDiffAt
    ((G.exhaustion.ak0 k).mem_nhds hx)
theorem fpI
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (k : ℕ) (t : ℝ)
    (ht : t ∈ Icc (-G.exhaustion.time k) 0)
    {y : ((S.flow (G.subsequence k)).slice
      ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))).carrier}
    (hy : y ∈ (bX8 G k t ht).target) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (bX8 G k t ht).symm y :=
  ((G.embedding k).yF t ht y hy).contMDiffAt
    ((bX8 G k t ht).open_target.mem_nhds hy)
theorem edY
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) {K : Set G.limit.carrier.carrier}
    (hK : Qj K) : ∃ j, K ⊆ G.exhaustion.space j := by
  exact hK.elim_directed_cover G.exhaustion.space G.exhaustion.ak0
    (by
      change K ⊆ (⋃ j, G.exhaustion.space j : Set G.limit.rS.carrier)
      rw [G.exhaustion.bDj]
      exact subset_univ _)
    G.exhaustion.avu.directed_le
theorem p9w
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J) :
    ∃ N : ℕ, ∀ k : ℕ, t ∈ Icc (-G.exhaustion.time (k + N)) 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (G.exhaustion.bJr {t} isCompact_singleton (singleton_subset_iff.mpr ht))
  exact ⟨N, fun k => hN (k + N) (by omega) (mem_singleton t)⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.M30.bep
theorem yLL
    {n : ℕ} {M : ℕ → Type u} [∀ k, Qb (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k} {A : ℝ}
    (G : bep g p A)
    (hcover : ∀ R : ℝ, 0 < R → ∃ l : ℕ, ∀ᶠ k in atTop,
      (g (G.subsequence k)).ball (p (G.subsequence k)) R ⊆
        G.embedding k '' G.exhaustion l) :
    G.f9.aio G.adP := by
  let : Qb G.f9.carrier := G.f9.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qe (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let : EMetricSpace G.f9.carrier :=
    G.f9.bck G.adP
  let : Qt G.f9.carrier :=
    d5.gwi G.f9 G.adP
  have hcompact (R : ℝ) (hR : 0 < R) :
      Qj (closure (G.adP.ball G.base R)) := by
    obtain ⟨l, hl⟩ := hcover (2 * R) (by positivity)
    exact (G.aWt l).of_isClosed_subset isClosed_closure
      (closure_mono (G.yL3 hl))
  change CompleteSpace G.f9.carrier
  apply EMetric.complete_of_cauchySeq_tendsto
  intro s hs
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff'.mp hs 1 zero_lt_one
  let d := edist (s N) G.base
  have hd : d ≠ ⊤ := Poincare.cOd _ _
  let R : ℝ := d.toReal + 2
  have hR : 0 < R := by dsimp [R]; positivity
  have htail : ∀ᶠ k in atTop, s k ∈ closure (G.adP.ball G.base R) := by
    filter_upwards [eventually_ge_atTop N] with k hk
    apply subset_closure
    change edist G.base (s k) < ENNReal.ofReal R
    rw [edist_comm]
    calc
      edist (s k) G.base ≤ edist (s k) (s N) + d := edist_triangle _ _ _
      _ < 1 + d := ENNReal.add_lt_add_right hd (hN k hk)
      _ ≤ ENNReal.ofReal R := by
        dsimp [R]
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num),
          ENNReal.ofReal_toReal hd]
        norm_num
        simpa only [add_comm d] using
          add_le_add_left (by norm_num : (1 : ℝ≥0∞) ≤ 2) d
  obtain ⟨x, _, hx⟩ := (hcompact R hR).isComplete (map s atTop) hs
    (le_principal_iff.mpr htail)
  exact ⟨x, hx⟩
end PoincareMT.M30.bep
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M30
open bY.Splitting
theorem ySG
    {M : Type u} [Qb M] [T2Space M] [Qi M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {a b : ℝ} (hab : a < b) (hC : kD.{u})
    (F : bY 3 M (Icc a b))
    (yZ : ∀ t ∈ Icc a b, ∀ x, (F.connection t).aaO x)
    (aBm : ∃ p, (F.connection b).iQ p ≠ 0)
    (x : M) (v w : Qc (𝓡 3) x)
    (hv : (F.metric b).inner x v v = 1)
    (hw : (F.metric b).inner x w w = 1)
    (hvw : (F.metric b).inner x v w = 0)
    (hzero : (F.connection b).jW x v w v w = 0) :
    ∀ y : M, at3 (F.connection b) y = 1 := by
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
  obtain ⟨frame, hframe⟩ := hframe.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ (TangentSpace (𝓡 3) x) = Fintype.card (Fin 3) from
      finrank_euclideanSpace_fin)
  have jOj : frame 1 = v := by simpa using hframe 1 (by simp)
  have qae : frame 2 = w := by simpa using hframe 2 (by simp)
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hsec : ∀ t ∈ Icc a b, (F.connection t).ahW := by
    intro t ht y u z
    exact (F.connection t).aLF
      y (yZ t ht y) u z
  have hD := hC.acO 3 M (F.metric b) (F.connection b)
  have aQ9 := ySH
    hab hC F yZ x v w hzero
  obtain ⟨z, hz, hzn⟩ :=
    (F.connection b).lWm hD x (hsec b hb x)
      frame (by simpa only [jOj, qae] using hzero)
      (by simpa only [jOj, qae] using aQ9)
  have hpos : 0 < at3 (F.connection b) x := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨z, (a9b _ _ _).mpr hzn⟩, ?_⟩
    intro heq
    exact hz (congrArg Subtype.val heq)
  obtain ⟨p, hp⟩ := aBm
  have j4 := (F.connection b).gC2
    hD p (yZ b hb p) hp
  have hxp := eus hC hab F hsec
    (show b ∈ Ioc a b from ⟨hab, le_rfl⟩) x p
  intro y
  have hxy := eus hC hab F hsec
    (show b ∈ Ioc a b from ⟨hab, le_rfl⟩) x y
  omega
end PoincareMT.M30
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
def bvZ.war (S : bvZ)
    (F : bY 3 M (Iic 0)) (f : aZ × ℝ → M)
    (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
    (d7 : ∀ t, t ≤ 0 → ∀ p : aZ × ℝ,
      ∀ v w : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) p,
      (F.metric t).inner (f p)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f p v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f p w) = S.bmR t p v w) :
    bY 2 aZ (Iic 0) := by
  refine {
    metric := S.metric
    connection := S.connection
    interval := F.interval
    nontrivial := F.nontrivial
    smooth := ?_
    equation := ?_
  }
  · let i : aZ → M := fun x => f (x, 0)
    have hi : Qk (𝓡 2) (𝓡 3) ∞ i :=
      hf.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    have hid (x : aZ) (v : Qc (𝓡 2) x) :
        mfderiv (𝓡 2) (𝓡 3) i x v =
          mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (x, 0) (v, 0) := by
      change mfderiv (𝓡 2) (𝓡 3) (f ∘ fun x => (x, 0)) x v = _
      erw [mfderiv_comp_apply _ (hf.mdifferentiable (by simp) _)
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const), mfderiv_prod_left]
      rfl
    have ajq (x : aZ) : Function.Injective (mfderiv (𝓡 2) (𝓡 3) i x) := by
      intro v w hvw
      rw [hid, hid] at hvw
      exact congrArg Prod.fst ((hf.mfderivToContinuousLinearEquiv (by simp) (x, 0)).injective hvw)
    apply (F.smooth.lDG i hi ajq).congr
    rintro ⟨t, x⟩ ht
    congr 1
    ext v w
    change (S.metric t).inner x v w = (F.metric t).inner (i x)
      (mfderiv (𝓡 2) (𝓡 3) i x v) (mfderiv (𝓡 2) (𝓡 3) i x w)
    rw [hid, hid]
    simpa only [bvZ.bmR, mul_zero, add_zero] using
      (d7 t ht.1 (x, 0) (v, 0) (w, 0)).symm
  · intro t ht x v w
    have he := F.equation t ht (f (x, 0))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (x, 0) (v, 0))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (x, 0) (w, 0))
    rw [(S.metric t).sWT (F.metric t)
      (S.connection t) (F.connection t) f hf.contMDiff (d7 t ht)] at he
    apply he.congr
    · intro s hs
      simpa only [bvZ.bmR, mul_zero, add_zero] using
        (d7 s hs (x, 0) (v, 0) (w, 0)).symm
    · simpa only [bvZ.bmR, mul_zero, add_zero] using
        (d7 t ht (x, 0) (v, 0) (w, 0)).symm
variable [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M] {K : oz 3 M}
def ais.jKF
    (C : ais K) : bY 2 aZ (Iic 0) :=
  C.sphere.war K.flow C.cover C.aY4 C.bTz
theorem ais.v6v
    (C : ais K) {t u : ℝ} (ht : t ≤ 0) (hu : u ≤ 0)
    (p x : aZ) (v w : Qc (𝓡 2) x) :
    (C.sphere.metric (t + u / (C.sphere.connection t).aF p)).inner x v w =
      (1 - u) * (C.sphere.metric t).inner x v w :=
  bY.Splitting.lDz C.jKF C.sphere.round ht p hu x v w
end PoincareMT
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open scoped ContDiff
namespace PoincareMT
theorem lFz
    {F : Qa ℝ (Fin 3) →
      Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ}
    {x : Qa ℝ (Fin 3)} (hF : Qm ℝ ∞ F x)
    (m : ℕ) {C : ℝ}
    (h : ∀ i j, ‖iteratedFDeriv ℝ m (fun y => F y
      (afE i) (afE j)) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ m F x‖ ≤ 9 * C := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).reindex ((finRotate 3).symm)
  have hb (i : Fin 3) : b i = afE i := by
    rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_toBasis]
    rfl
  have hh := aaI.es5 b hF m
    (fun i j => by simpa only [hb] using h i j)
  norm_num at hh ⊢
  exact hh
private theorem whd
    {E V : Type*} [Qo E] [Qs ℝ E]
    [Qo V] [Qs ℝ V] (F G : E → V) (x : E) :
    ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 G x‖ =
      ‖fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ G) x‖ := by
  simp only [← dist_eq_norm, iteratedFDeriv_succ_eq_comp_right,
    Function.comp_apply, LinearIsometryEquiv.dist_map, iteratedFDeriv_zero_eq_comp]
theorem wg8
    {F G : Qa ℝ (Fin 3) →
      Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ}
    {x : Qa ℝ (Fin 3)}
    (hF : Qm ℝ ∞ F x) (hG : Qm ℝ ∞ G x) {C : ℝ}
    (h : ∀ m : ℕ, m ≤ 2 → ∀ i j,
      ‖iteratedFDeriv ℝ m (fun y =>
        F y (afE i) (afE j) -
        G y (afE i) (afE j)) x‖ ≤ C) :
    ‖F x - G x‖ ≤ 9 * C ∧
      ‖fderiv ℝ F x - fderiv ℝ G x‖ ≤ 9 * C ∧
      ‖fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ G) x‖ ≤ 9 * C := by
  have hall (m : ℕ) (hm : m ≤ 2) : ‖iteratedFDeriv ℝ m (F - G) x‖ ≤ 9 * C :=
    lFz (hF.sub hG) m
      (fun i j => by simpa only [Pi.sub_apply, sub_apply] using h m hm i j)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [norm_iteratedFDeriv_zero, Pi.sub_apply] using hall 0 (by norm_num)
  · have h1 := hall 1 (by norm_num)
    rw [norm_iteratedFDeriv_one,
      fderiv_sub (hF.differentiableAt (by simp)) (hG.differentiableAt (by simp))] at h1
    exact h1
  · have h2 := hall 2 (by norm_num)
    have htwo : (2 : ℕ∞ω) ≤ ∞ := by decide
    rw [iteratedFDeriv_sub_apply (hF.of_le htwo) (hG.of_le htwo),
      whd] at h2
    exact h2
end PoincareMT
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators InnerProductSpace
namespace PoincareMT
private theorem wgR (p v : n6) :
    fderiv ℝ (fun x : n6 => 32 / (‖x.1‖ ^ 2 + 4) ^ 2) p v =
      (-128 / (‖p.1‖ ^ 2 + 4) ^ 3) * ⟪p.1, v.1⟫_ℝ := by
  have hn := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.norm_sq
    (x := p)
  have ht := (hasDerivAt_const (‖p.1‖ ^ 2) (32 : ℝ)).div
    (((hasDerivAt_id (‖p.1‖ ^ 2)).add_const 4).pow 2)
    (show (‖p.1‖ ^ 2 + 4) ^ 2 ≠ 0 by positivity)
  have hd := (ht.comp_hasFDerivAt p hn).fderiv
  change fderiv ℝ (fun x : n6 => 32 / (‖x.1‖ ^ 2 + 4) ^ 2) p = _ at hd
  rw [hd]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Pi.pow_apply, id_eq]
  change ((0 * (‖p.1‖ ^ 2 + 4) ^ 2 - 32 * (2 * (‖p.1‖ ^ 2 + 4) ^ (2 - 1) * 1)) /
    ((‖p.1‖ ^ 2 + 4) ^ 2) ^ 2) * (2 * ⟪p.1, v.1⟫_ℝ) = _
  field_simp
  ring
theorem wgS (q : aZ)
    (p v : n6) (a b : Fin 3) :
    fderiv ℝ (fun x => ab6 0
      (chartAt (Qa ℝ (Fin 2)) q) x a b) p v =
      (-128 / (‖p.1‖ ^ 2 + 4) ^ 3) * ⟪p.1, v.1⟫_ℝ *
        ⟪(oK a).1, (oK b).1⟫_ℝ := by
  have heq : (fun x => ab6 0
      (chartAt (Qa ℝ (Fin 2)) q) x a b) =
      fun x : n6 =>
        (32 / (‖x.1‖ ^ 2 + 4) ^ 2) *
          ⟪(oK a).1, (oK b).1⟫_ℝ +
          (oK a).2 * (oK b).2 := by
    funext x
    rw [bS4]
    ring
  rw [heq, fderiv_add_const, fderiv_mul_const]
  simp only [smul_apply, smul_eq_mul, wgR]
  ring
  exact ((contDiff_const.div
    ((((contDiff_norm_sq ℝ).comp contDiff_fst).add contDiff_const).pow 2)
    (fun x => pow_ne_zero 2 (by positivity : ‖x.1‖ ^ 2 + 4 ≠ 0))) :
      ContDiff ℝ ∞ _).differentiable (by simp) p
theorem wgT (q : aZ) (s : ℝ)
    (a b : Fin 3) (v w : n6) :
    fderiv ℝ (fun p => fderiv ℝ (fun x => ab6 0
      (chartAt (Qa ℝ (Fin 2)) q) x a b) p v) (0, s) w =
      -2 * ⟪w.1, v.1⟫_ℝ *
        ⟪(oK a).1, (oK b).1⟫_ℝ := by
  simp_rw [wgS]
  let F : n6 → ℝ := fun p => -128 / (‖p.1‖ ^ 2 + 4) ^ 3
  let L : n6 →L[ℝ] ℝ :=
    (innerSL ℝ v.1).comp (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ)
  have hF : Qp ℝ F (0, s) := by
    dsimp [F]
    exact ((contDiff_const.div
      ((((contDiff_norm_sq ℝ).comp contDiff_fst).add contDiff_const).pow 3)
      (fun x => pow_ne_zero 3 (by positivity : ‖x.1‖ ^ 2 + 4 ≠ 0))) :
        ContDiff ℝ ∞ _).differentiable (by simp) (0, s)
  have heq (p : n6) : ⟪p.1, v.1⟫_ℝ = L p :=
    real_inner_comm _ _
  simp_rw [heq]
  change fderiv ℝ (fun p => F p * L p * _) (0, s) w = _
  rw [fderiv_mul_const, fderiv_fun_mul hF L.differentiableAt]
  simp [F, L, ContinuousLinearMap.fderiv]
  ring
  exact hF.mul L.differentiableAt
theorem jLi (q : aZ) (s : ℝ)
    (a b i j : Fin 3) :
    |fderiv ℝ (fun p => fderiv ℝ (fun x => ab6 0
      (chartAt (Qa ℝ (Fin 2)) q) x a b) p
      (oK j)) (0, s) (oK i)| ≤ 2 := by
  rw [wgT]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [oK, EuclideanSpace.inner_single_left]
theorem wgU (q : aZ) (s : ℝ)
    (a b : Fin 3) :
    |(ab6 0 (chartAt (Qa ℝ (Fin 2)) q) (0, s))⁻¹ a b| ≤ 1 := by
  have hg : ab6 0 (chartAt (Qa ℝ (Fin 2)) q) (0, s) =
      Matrix.diagonal ![(2 : ℝ), 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [bS4, oK,
        Matrix.diagonal, EuclideanSpace.inner_single_left]
  have hi : (Matrix.diagonal ![(2 : ℝ), 2, 1])⁻¹ =
      Matrix.diagonal ![(1 / 2 : ℝ), 1 / 2, 1] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal]
  rw [hg, hi]
  fin_cases a <;> fin_cases b <;> norm_num [Matrix.diagonal]
theorem wgV (q : aZ) (s : ℝ)
    (a b d i : Fin 3) :
    |fderiv ℝ (fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q) p a b d) (0, s)
      (oK i)| ≤ 9 := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let G := fun (j : Fin 3) p => (ab6 0 c p)⁻¹ a j
  let F := fun (j k l : Fin 3) p =>
    fderiv ℝ (fun x => ab6 0 c x j k) p (oK l)
  let H := fun (j : Fin 3) p => F d j b p + F b j d p - F b d j p
  have hG (j : Fin 3) : Qp ℝ (G j) (0, s) :=
    (lFx (by norm_num) q a j).differentiable (by simp) (0, s)
  have hF (j k l : Fin 3) : Qp ℝ (F j k l) (0, s) :=
    (((a22 0 q j k).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const).differentiable (by simp) (0, s)
  have hH (j : Fin 3) : Qp ℝ (H j) (0, s) :=
    ((hF d j b).add (hF b j d)).sub (hF b d j)
  have hH0 (j : Fin 3) : H j (0, s) = 0 := by
    simp [H, F, c, esW]
  have hDH (j : Fin 3) :
      |fderiv ℝ (H j) (0, s) (oK i)| ≤ 6 := by
    dsimp only [H]
    rw [fderiv_fun_sub ((hF d j b).fun_add (hF b j d)) (hF b d j),
      fderiv_fun_add (hF d j b) (hF b j d)]
    simp only [sub_apply, add_apply]
    have h1 := jLi q s d j i b
    have h2 := jLi q s b j i d
    have h3 := jLi q s b d i j
    exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add h1 h2)) h3).trans (by norm_num))
  have hsum : Qp ℝ (fun p => ∑ j, G j p * H j p) (0, s) :=
    DifferentiableAt.fun_sum fun j _ => (hG j).mul (hH j)
  change |fderiv ℝ (fun p => (1 / 2 : ℝ) * ∑ j, G j p * H j p) (0, s)
    (oK i)| ≤ 9
  rw [fderiv_const_mul hsum, fderiv_fun_sum (u := Finset.univ)
    (A := fun j p => G j p * H j p) (fun j _ => (hG j).mul (hH j))]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  simp_rw [fderiv_fun_mul (hG _) (hH _), hH0, zero_smul, add_zero,
    smul_apply, smul_eq_mul]
  rw [abs_mul]
  calc
    _ ≤ |(1 / 2 : ℝ)| * ∑ j : Fin 3,
        |G j (0, s) * fderiv ℝ (H j) (0, s) (oK i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ |(1 / 2 : ℝ)| * ∑ _j : Fin 3, (6 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact (mul_le_mul (wgU q s a j)
        (hDH j) (abs_nonneg _) zero_le_one).trans (by norm_num)
    _ = 9 := by norm_num
theorem pfb :
    ‖(RiemannianMetric.alu 2).symm.toContinuousLinearMap‖ ≤ 1 := by
  apply ((RiemannianMetric.alu 2).symm.toContinuousLinearMap).opNorm_le_bound
    zero_le_one
  intro x
  rw [one_mul]
  change ‖(Poincare.EuclideanSpace.aYw x, x 0)‖ ≤ ‖x‖
  rw [Prod.norm_def]
  apply max_le
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hx := EuclideanSpace.norm_sq_eq x
    have ht := EuclideanSpace.norm_sq_eq (Poincare.EuclideanSpace.aYw x)
    simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton,
      Poincare.EuclideanSpace.aYw, WithLp.ofLp_toLp] at hx ht
    change ‖WithLp.toLp 2 (fun i : Fin 2 => x i.succ)‖ ^ 2 ≤ ‖x‖ ^ 2
    nlinarith only [hx, ht, sq_nonneg ‖x 0‖]
  · exact PiLp.norm_apply_le x 0
theorem wgW
    (q : aZ) (i j : Fin 3) :
    fderiv ℝ (fun x => aYb x
      (afE i) (afE j)) 0 = 0 := by
  let T := (RiemannianMetric.alu 2).symm
  have heq : (fun x => aYb x
      (afE i) (afE j)) =
      (fun p => ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p i j) ∘ T := by
    funext x
    simpa only [Function.comp_def, Prod.mk_zero_zero, zero_add] using
      eSB q 0 x i j
  rw [heq, fderiv_comp 0
    ((a22 0 q i j).differentiable (by simp) _) T.differentiableAt]
  simp only [map_zero, T, show (0 : n6) = (0, 0) from rfl,
    esW, ContinuousLinearMap.zero_comp]
theorem wgX
    (q : aZ) (i j : Fin 3) :
    ‖iteratedFDeriv ℝ 2 (fun x => aYb x
      (afE i) (afE j)) 0‖ ≤ 18 := by
  let E := fun p => ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p i j
  have hEd : Qp ℝ (fderiv ℝ E) (0, 0) :=
    ((a22 0 q i j).fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) (0, 0)
  have xO (k l : Fin 3) :
      ‖fderiv ℝ (fderiv ℝ E) (0, 0) (oK k)
        (oK l)‖ ≤ 2 := by
    have h := jLi q 0 i j k l
    change |fderiv ℝ (fun p => fderiv ℝ E p (oK l))
      (0, 0) (oK k)| ≤ 2 at h
    rw [fderiv_clm_apply hEd (differentiableAt_const _)] at h
    simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply, Real.norm_eq_abs] using h
  have aFt (k : Fin 3) :
      ‖fderiv ℝ (fderiv ℝ E) (0, 0) (oK k)‖ ≤ 6 := by
    exact (cAB _ (by norm_num) (xO k)).trans_eq
      (by norm_num)
  have htwo : ‖iteratedFDeriv ℝ 2 E (0, 0)‖ ≤ 18 := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    exact (cAB _ (by norm_num) aFt).trans_eq (by norm_num)
  let T := (RiemannianMetric.alu 2).symm
  have heq : (fun x => aYb x
      (afE i) (afE j)) = E ∘ T := by
    funext x
    simpa only [Function.comp_def, E, Prod.mk_zero_zero, zero_add] using
      eSB q 0 x i j
  rw [heq]
  have h := Poincare.Analysis.Calculus.fgZ
    T E 2 0
  simp only [map_zero] at h
  exact h.trans ((mul_le_mul htwo
    (pow_le_one₀ (norm_nonneg _) pfb)
    (sq_nonneg _) (by norm_num)).trans_eq (by norm_num))
namespace d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem wgY
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a : Fin 4 → Fin 3) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
    let E := fun (b : Fin 2 → Fin 3) p =>
      abt 0 c N.azh 0 p b
    |fderiv ℝ (fun p => fderiv ℝ (E (fun j => a j.succ.succ)) p
      (oK (a 1))) (0, s)
      (oK (a 0))| ≤ 232 * N.epsilon := by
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
  have hR (i : Fin 2) (d : Fin 3) : |R i d| ≤ 36 * N.epsilon := by
    dsimp only [R]
    rw [abs_mul]
    exact (mul_le_mul (wgV q s _ _ _ _)
      (hzero _) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hsum : |∑ i : Fin 2, ∑ d : Fin 3, R i d| ≤ 216 * N.epsilon := by
    calc
      _ ≤ ∑ i : Fin 2, |∑ d : Fin 3, R i d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 2, ∑ d : Fin 3, |R i d| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 2, ∑ _d : Fin 3, 36 * N.epsilon :=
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
theorem wgZ
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (r : ℕ) (hr : r ≤ 2) (i j : Fin 3) :
    ‖iteratedFDeriv ℝ r (fun p =>
      vh N.azh
        (chartAt (Qa ℝ (Fin 2)) q) p i j -
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p i j)
      (0, s)‖ ≤ 2116 * N.epsilon := by
  have hε := N.epsilon_pos
  let c := chartAt (Qa ℝ (Fin 2)) q
  let E := fun p => vh N.azh c p i j -
    ab6 0 c p i j
  have hN : Qm ℝ ∞ (fun p =>
      vh N.azh c p i j) (0, s) := by
    apply (N.esV.1 q i j).contDiffAt
    rw [bfL]
    exact (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hs⟩
  have hE : Qm ℝ ∞ E (0, s) :=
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
  have hEd : Qp ℝ (fderiv ℝ E) (0, s) :=
    (hE.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have id4 (k l : Fin 3) :
      ‖fderiv ℝ (fderiv ℝ E) (0, s) (oK k)
        (oK l)‖ ≤ 232 * N.epsilon := by
    have h := N.wgY q hs ![k, l, i, j]
    change |fderiv ℝ (fun p => fderiv ℝ E p
      (oK l)) (0, s) (oK k)| ≤
        232 * N.epsilon at h
    rw [fderiv_clm_apply hEd (differentiableAt_const _)] at h
    simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply, Real.norm_eq_abs] using h
  have id5 (k : Fin 3) :
      ‖fderiv ℝ (fderiv ℝ E) (0, s) (oK k)‖ ≤
        3 * (232 * N.epsilon) :=
    cAB _ (by positivity) (id4 k)
  have htwo : ‖iteratedFDeriv ℝ 2 E (0, s)‖ ≤ 2088 * N.epsilon := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    have h := cAB
      (fderiv ℝ (fderiv ℝ E) (0, s))
      (show 0 ≤ 3 * (232 * N.epsilon) by positivity) id5
    nlinarith
  change ‖iteratedFDeriv ℝ r E (0, s)‖ ≤ _
  interval_cases r <;> nlinarith
theorem wg0
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (r : ℕ) (hr : r ≤ 2) (i j : Fin 3) :
    ‖iteratedFDeriv ℝ r (fun x =>
      N.bv2 q s x
          (afE i) (afE j) -
        aYb x
          (afE i) (afE j)) 0‖ ≤
      2116 * N.epsilon := by
  have hε := N.epsilon_pos
  let T := (RiemannianMetric.alu 2).symm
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
  have hpow : ‖T.toContinuousLinearMap‖ ^ r ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) pfb
  exact h.trans ((mul_le_mul (N.wgZ q hs r hr i j)
    hpow (pow_nonneg (norm_nonneg _) _) (by positivity)).trans_eq (mul_one _))
end d9
end PoincareMT
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT
def fks : Measure aZ :=
  (ac3 (Poincare.Geometry.Riemannian.akh.ady 2)
    2 (by norm_num)).e6
def cbJ : ℝ≥0∞ :=
  fks univ
theorem ior :
    cBw = fks.prod volume := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  let h : RiemannianMetric 2 aZ :=
    ac3 (Poincare.Geometry.Riemannian.akh.ady 2)
      2 (by norm_num)
  let e := aLm
  have d7 : ∀ (z : aZ × ℝ)
      (v w : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      aHr.inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
      h.inner z.1 v.1 w.1 + v.2 * w.2 := by
    intro z v w
    rw [d73]
    change ada 0 z v w =
      (ac3 (Poincare.Geometry.Riemannian.akh.ady 2)
        2 (by norm_num)).inner z.1 v.1 w.1 + v.2 * w.2
    rw [a0l,
      Poincare.Geometry.Riemannian.akh.buU]
    simp only [ada, sub_zero, mul_one,
      RiemannianMetric.a8E]
  have hpres := h.g6n aHr e d7
  have he : (e : e8 → e8) = id := rfl
  simpa only [he, Measure.map_id, cBw,
    fks, h] using hpres.map_eq.symm
theorem wiX : 0 < cbJ := by
  let h : RiemannianMetric 2 aZ :=
    ac3 (Poincare.Geometry.Riemannian.akh.ady 2)
      2 (by norm_num)
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty
    (E := Qa ℝ (Fin 3)) (x := 0) (r := 1)).mpr zero_le_one
  let q : aZ := ⟨x, hx⟩
  exact (h.d4J q (R := 1) zero_lt_one).trans_le
    (measure_mono (subset_univ _))
theorem jLw : cbJ < ⊤ := by
  exact (ac3 (Poincare.Geometry.Riemannian.akh.ady 2)
    2 (by norm_num)).cy3 isCompact_univ
theorem pfW :
    0 < cbJ.toReal :=
  ENNReal.toReal_pos wiX.ne'
    jLw.ne
theorem wiC
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) (S : Set ℝ) :
    (∫⁻ z in (univ : Set aZ) ×ˢ S,
      F z.2 ∂cBw) =
      cbJ * ∫⁻ t in S, F t := by
  let : IsFiniteMeasure fks :=
    ⟨jLw⟩
  rw [ior,
    setLIntegral_prod (fun z : aZ × ℝ => F z.2)
      (hF.comp measurable_snd).aemeasurable]
  simp only [Measure.restrict_univ, lintegral_const,
    cbJ, mul_comm]
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem lGi (N : d9 g) :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c2a N) N.carrier := by
  letI := RiemannianMetric.aAN (n := 2) (M := aZ)
  intro x hx
  have hi := N.afX.contMDiffAt
    (N.rO.mem_nhds hx)
  have hsnd : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : aZ × ℝ => z.2) (N.dD x) :=
    contMDiffAt_snd
  change ContMDiffWithinAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
    (fun y => (N.dD y).2) N.carrier x
  simpa [c2a, Function.comp_def] using
    (hsnd.comp _ hi).contMDiffWithinAt
theorem pgt
    (N : d9 g) {γ : ℝ → M} {L : ℝ}
    (hγ : g.og γ (Icc 0 L))
    (hγN : ∀ t ∈ Icc 0 L, γ t ∈ N.carrier)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    Qr (c2a N ∘ γ)
      (mvfderiv (𝓡 3) (c2a N) (γ t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)) t := by
  letI := RiemannianMetric.aAN (n := 2) (M := aZ)
  let F : ℝ → ℝ := c2a N ∘ γ
  have fO (t : ℝ) (ht : t ∈ Icc 0 L) :
      Qr F (deriv F t) t := by
    have hf := (N.lGi.contMDiffAt
      (N.rO.mem_nhds (hγN t ht))).of_le
      (show (1 : ℕ∞ω) ≤ ∞ by simp)
    apply DifferentiableAt.hasDerivAt
    apply (contMDiffAt_iff_contDiffAt.mp
      (hf.comp t (hγ.contMDiffAt ht))).differentiableAt
      (by simp)
  have hdu : deriv F t =
      mvfderiv (𝓡 3) (c2a N) (γ t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) := by
    have heq := congrArg (fun L => L (1 : ℝ))
      (mfderiv_comp t
        (((N.lGi).contMDiffAt
          (N.rO.mem_nhds (hγN t ht))).mdifferentiableAt
          (by simp))
        ((hγ.contMDiffAt ht).mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at heq
    change deriv F t =
      mvfderiv (𝓡 3) (c2a N) (γ t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) at heq
    exact heq
  have pgD := fO t ht
  rw [hdu] at pgD
  exact pgD
theorem wkj
    (D : aO g) (N : d9 g) {γ : ℝ → M} {L : ℝ}
    (hγ : g.og γ (Icc 0 L))
    (hγN : ∀ t ∈ Icc 0 L, γ t ∈ N.carrier)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    Qr (deriv (c2a N ∘ γ))
      (D.k8 (c2a N) (γ t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)) t := by
  letI := RiemannianMetric.aAN (n := 2) (M := aZ)
  exact D.dMC
    N.rO N.lGi hγ ht (hγN t ht)
end PoincareMT.d9
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d9
theorem lGe :
    ∃ K : ℝ, ∀ {M : Type u} [Qb M]
      [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
      [Qf M] [Qg M] [T2Space M] [T3Space M]
      {g : RiemannianMetric 3 M} (N : d9 g)
      {x : M}, x ∈ N.carrier → ∀ v : Qc (𝓡 3) x,
      g.cV x v = 1 →
      |N.connection.k8 N.c2a x v v| ≤ K * N.epsilon / N.scale ^ 2 := by
  let e : n6 ≃L[ℝ] Qa ℝ (Fin 3) :=
    (RiemannianMetric.alu 2).trans cBy
  let a : ℝ := (2 * (max 1 ‖e.toContinuousLinearMap‖) ^ 2)⁻¹
  let d : ℝ := 216 * ‖e.symm.toContinuousLinearMap‖ ^ 3
  have hA : 0 < max 1 ‖e.toContinuousLinearMap‖ :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  refine ⟨3 * ‖jLF‖ * d / (2 * a ^ 2), ?_⟩
  intro M _ _ _ _ _ _ _ g N x hx u hu
  let q := (N.dD x).1
  let s := (N.dD x).2
  have hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := (N.aa3 x hx).2
  let p := e (0, s)
  let B := N.b1V q
  have hp : p ∈ B.source := N.wkB q hs
  have hpx : B p = x := by
    rw [show B p = N.cO (q, s) from N.wkC q hs]
    exact N.aif hx
  have hB : B.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨(N.pgz q).mdifferentiableOn (by simp),
      (N.pgA q).mdifferentiableOn (by simp)⟩
  have hinv : (mfderiv (𝓡 3) (𝓡 3) B p).IsInvertible := ⟨hB.mfderiv hp, rfl⟩
  obtain ⟨v, hv⟩ := hinv.surjective u
  have lC : (B : Qa ℝ (Fin 3) → M) =
      N.bym q ∘ e.symm := rfl
  have jG (w : n6) :
      (N.scale ^ 2 / 2) * ‖w‖ ^ 2 ≤
        g.aiY (N.bym q) (0, s) w w := by
    have h := N.ieF q hs w
    have kF : (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤
        N.bmK q (0, s) w w :=
      (mul_le_mul_of_nonneg_right (by linarith [N.aiJ]) (sq_nonneg _)).trans h
    change (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ N.scale⁻¹ ^ 2 *
      g.aiY (N.bym q) (0, s) w w at kF
    have hh := mul_le_mul_of_nonneg_left kF (sq_nonneg N.scale)
    calc
      _ = N.scale ^ 2 * ((1 / 2 : ℝ) * ‖w‖ ^ 2) := by ring
      _ ≤ N.scale ^ 2 * (N.scale⁻¹ ^ 2 *
          g.aiY (N.bym q) (0, s) w w) := hh
      _ = _ := by field_simp [N.iO.ne']
  have hell (w : Qa ℝ (Fin 3)) :
      (a * N.scale ^ 2) * ‖w‖ ^ 2 ≤ g.c7 B p w w := by
    have h := lFT e
      (g.aiY (N.bym q) (0, s)) jG w
    rw [lC]
    change _ ≤ g.aiY (N.bym q ∘ e.symm) p w w
    erw [g.jLE e.symm.toContinuousLinearMap
      ((N.dBM q (y := e.symm p)
        (by simpa only [p, e.symm_apply_apply] using hs)).mdifferentiableAt (by simp))]
    rw [show e.symm.toContinuousLinearMap p = (0, s) from e.symm_apply_apply _]
    exact h
  have nQ : ‖fderiv ℝ (g.c7 B) p‖ ≤ d * N.scale ^ 2 * N.epsilon := by
    rw [lC]
    have h := N.lGh q hs e
    calc
      _ ≤ 216 * N.epsilon * N.scale ^ 2 * ‖e.symm.toContinuousLinearMap‖ ^ 3 := h
      _ = _ := by dsimp only [d]; ring
  have hunit : g.c7 B p v v = 1 := by
    have hpos : 0 ≤ g.inner x u u := by
      by_cases hz : u = 0
      · simp [hz]
      · exact (g.pos x u hz).le
    have hsq := congrArg (fun t : ℝ => t ^ 2) hu
    dsimp only [RiemannianMetric.cV] at hsq
    rw [Real.sq_sqrt hpos, one_pow] at hsq
    change g.inner (B p) (mfderiv (𝓡 3) (𝓡 3) B p v)
      (mfderiv (𝓡 3) (𝓡 3) B p v) = 1
    rw [hv, hpx]
    exact hsq
  have h := abq.pgC
    jLF ha hd N.iO N.epsilon_pos.le hell nQ hunit
  have aze := N.wkE N.connection q hp v v
  change N.connection.k8 N.c2a (B p)
    (mfderiv (𝓡 3) (𝓡 3) B p v) (mfderiv (𝓡 3) (𝓡 3) B p v) = _ at aze
  rw [hv, hpx] at aze
  rw [aze, abs_neg]
  exact h
end PoincareMT.d9
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aaI
abbrev aaT (n : ℕ) :=
  Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ
abbrev afh (n : ℕ) := aaT n ×
  (Qa ℝ (Fin n) →L[ℝ] aaT n) ×
  (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] aaT n)
def aax {n : ℕ} (B : Qa ℝ (Fin n) → aaT n)
    (x : Qa ℝ (Fin n)) : afh n :=
  (B x, fderiv ℝ B x, fderiv ℝ (fderiv ℝ B) x)
def aKk {n : ℕ} (J : afh n) (u v : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) := J.1.inverse (asL J.2.1 u v)
def aY3 {n : ℕ} (J : afh n) (u w v z : Qa ℝ (Fin n)) : ℝ :=
  (2⁻¹ : ℝ) * (J.2.2 u z w v - J.2.2 u v w z - J.2.2 w z u v + J.2.2 w v u z) +
    (-J.2.1 u (aKk J w z) v + J.2.1 w (aKk J u z) v +
      J.1 (aKk J u (aKk J w z)) v -
      J.1 (aKk J w (aKk J u z)) v)
def byo {n : ℕ} (J : afh n) (u v : Qa ℝ (Fin n)) : ℝ :=
  ∑ i, ∑ j, EuclideanSpace.proj j (J.1.inverse (EuclideanSpace.proj i)) *
    aY3 J u (EuclideanSpace.basisFun (Fin n) ℝ i) v
      (EuclideanSpace.basisFun (Fin n) ℝ j)
def a5C (n : ℕ) (J : afh n) : aaT n :=
  ∑ i, ∑ j, (-2 * byo J (EuclideanSpace.basisFun (Fin n) ℝ i)
    (EuclideanSpace.basisFun (Fin n) ℝ j)) •
      (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)).smulRight
        (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ j))
theorem fUK {n : ℕ} {J : afh n} (hJ : J.1.IsInvertible)
    {u v : afh n → Qa ℝ (Fin n)}
    (hu : Qm ℝ ∞ u J) (hv : Qm ℝ ∞ v J) :
    Qm ℝ ∞ (fun K => aKk K (u K) (v K)) J := by
  let E := Qa ℝ (Fin n)
  have hI : Qm ℝ ∞ (fun K : afh n => K.1.inverse) J :=
    hJ.contDiffAt_map_inverse.comp J contDiffAt_fst
  have hf : Qw ℝ ∞ (fun A : E →L[ℝ] E →L[ℝ] ℝ => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).contDiff
  have hf' : Qw ℝ ∞ (fun A : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).contDiff
  unfold aKk asL
  fun_prop
theorem d8l {n : ℕ} {J : afh n} (hJ : J.1.IsInvertible)
    (u w v z : Qa ℝ (Fin n)) :
    Qm ℝ ∞ (fun K => aY3 K u w v z) J := by
  have hΓ (a b : Qa ℝ (Fin n)) :
      Qm ℝ ∞ (fun K => aKk K a b) J :=
    fUK hJ contDiffAt_const contDiffAt_const
  have hΓΓ (a b c : Qa ℝ (Fin n)) :
      Qm ℝ ∞ (fun K => aKk K a (aKk K b c)) J :=
    fUK hJ contDiffAt_const (hΓ b c)
  unfold aY3
  fun_prop
theorem etz {n : ℕ} {J : afh n} (hJ : J.1.IsInvertible)
    (u v : Qa ℝ (Fin n)) :
    Qm ℝ ∞ (fun K => byo K u v) J := by
  have hI : Qm ℝ ∞ (fun K : afh n => K.1.inverse) J :=
    hJ.contDiffAt_map_inverse.comp J contDiffAt_fst
  unfold byo
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp J
    (hI.clm_apply contDiffAt_const)).mul (d8l hJ _ _ _ _)
theorem ebl (n : ℕ) :
    IsOpen {J : afh n | J.1.IsInvertible} :=
  ContinuousLinearEquiv.isOpen.preimage continuous_fst
theorem pry (n : ℕ) :
    Qq ℝ ∞ (a5C n) {J : afh n | J.1.IsInvertible} := by
  intro J hJ
  apply ContDiffAt.contDiffWithinAt
  unfold a5C
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact (contDiffAt_const.mul (etz hJ _ _)).smul contDiffAt_const
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem lLC {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    aKk (aax g.jd x) u v = D.aeZ u v x :=
  (D.bbL x u v).symm
theorem dBT {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x u w v z : Qa ℝ (Fin n)) :
    aY3 (aax g.jd x) u w v z =
      D.jW x u w v z := by
  rw [D.kO9]
  simp only [aY3, lLC D]
  rfl
theorem ePR {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    byo (aax g.jd x) u v = D.e4 x u v := by
  rw [D.kPa]
  simp only [byo, dBT D,
    RiemannianMetric.aJA]
  rfl
end PoincareMT.aaI
end
end
section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aaI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem zmm
    (n q : ℕ) (K : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M : Type*} [Qb M]
        [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        {g : RiemannianMetric n M} (D : aO g)
        {U : Set (Qa ℝ (Fin n))}, IsOpen U →
        ∀ {e : Qa ℝ (Fin n) → M}, Qh (𝓡 n) (𝓡 n) ∞ e U →
        (∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible) →
        ∀ {x : Qa ℝ (Fin n)}, x ∈ U →
        (∀ v, a * ‖v‖ ^ 2 ≤ g.c7 e x v v) →
        (∀ v, g.c7 e x v v ≤ b * ‖v‖ ^ 2) →
        (∀ s ≤ q + 1, D.aah s (e x) ≤ K s) →
        (∀ j, 1 ≤ j → j ≤ q → ‖iteratedFDeriv ℝ j (g.c7 e) x‖ ≤ A ^ j) →
        ∀ p r : Fin n, ‖iteratedFDeriv ℝ (q + 1)
          (fun y => D.e4 (e y)
            (mfderiv (𝓡 n) (𝓡 n) e y (EuclideanSpace.basisFun (Fin n) ℝ p))
            (mfderiv (𝓡 n) (𝓡 n) e y (EuclideanSpace.basisFun (Fin n) ℝ r))) x‖ ≤
          C * (1 + ‖iteratedFDeriv ℝ (q + 1) (g.c7 e) x‖) := by
  obtain ⟨C, hC, hbound⟩ := zmB
    n q (Real.sqrt b) (Real.sqrt_nonneg b) K hK ha b A hA
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ g D U hU e he hi x hx jG j4 kq qO p r
  have hcoeff : Qq ℝ ∞ (g.c7 e) U := fun y hy =>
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
  have m5 : (fun y => DE.e4 y (EuclideanSpace.basisFun (Fin n) ℝ p)
      (EuclideanSpace.basisFun (Fin n) ℝ r)) =ᶠ[𝓝 x]
      (fun y => D.e4 (e y)
        (mfderiv (𝓡 n) (𝓡 n) e y (EuclideanSpace.basisFun (Fin n) ℝ p))
        (mfderiv (𝓡 n) (𝓡 n) e y (EuclideanSpace.basisFun (Fin n) ℝ r))) := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact DE.bgB D hV (he.mono hVU) d7 hy _ _
  have hnorm (w : Qa ℝ (Fin n)) : gE.cV x w ≤ Real.sqrt b * ‖w‖ := by
    have h := Real.sqrt_le_sqrt (j4 w)
    rw [Real.sqrt_mul hb, Real.sqrt_sq (norm_nonneg w)] at h
    change Real.sqrt (gE.jd x w w) ≤ _
    rw [heq x hxV]
    exact h
  have hell (w : Qa ℝ (Fin n)) : a * ‖w‖ ^ 2 ≤ gE.jd x w w := by
    rw [heq x hxV]
    exact jG w
  have ceo : ‖gE.jd x‖ ≤ b := by
    apply atf.cyO _ hb
    · exact gE.symm x
    · intro v
      have hn : 0 ≤ gE.jd x v v := (mul_nonneg ha.le (sq_nonneg _)).trans
        (hell v)
      rw [abs_of_nonneg hn, heq x hxV]
      exact j4 v
  have zmH (m : ℕ) : DE.aah m x = D.aah m (e x) :=
    DE.ckG D hV (he.mono hVU)
      (fun y hy => hi y (hVU hy)) d7 m hxV
  have h := hbound gE DE x ceo hell hnorm
    (fun s hs => by rw [zmH]; exact kq s hs)
    (fun j hj hjq => by rw [(hB.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]; exact qO j hj hjq) p r
  rw [(m5.iteratedFDeriv (𝕜 := ℝ) (q + 1)).eq_of_nhds,
    (hB.iteratedFDeriv (𝕜 := ℝ) (q + 1)).eq_of_nhds] at h
  exact h
end PoincareMT.aaI
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def ffM
    (g : ℝ → RiemannianMetric n M) (D : (t : ℝ) → aO (g t))
    (T : ℝ) (C : Set M) (η : ℝ → M → ℝ) (L G : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, ∀ x ∈ interior C, 0 < η t x →
    ∀ ε > 0, ∃ e : ℝ → M → ℝ, ∃ ed : ℝ, ∃ U : Set M,
      IsOpen U ∧ x ∈ U ∧ Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (e t) U ∧
      e t x = η t x ∧ (∀ᶠ y in 𝓝 x, e t y ≤ η t y) ∧
      (∀ᶠ s in 𝓝[ Icc 0 t ] t, e s x ≤ η s x) ∧
      Qv (fun s => e s x) ed (Icc 0 t) t ∧
      aOX (g t) (e t) x ≤ G * η t x ∧
      ed - (D t).laplacian (e t) x ≤ L + ε
private theorem uVk (c d L G Θ : ℝ) :
    0 ≤ dQL c d L G Θ := by
  unfold dQL
  exact (show (0 : ℝ) ≤ 1 by norm_num).trans
    ((le_max_left _ _).trans (le_max_right _ _))
theorem uVl
    (g : ℝ → RiemannianMetric n M) (D : (t : ℝ) → aO (g t))
    {C : Set M} (hC : Qj C) {T θ Θ c d L G : ℝ}
    (hθ : 0 < θ) (hθT : θ ≤ T) (hθΘ : θ ≤ Θ)
    (hc : 0 < c) (hd : 0 ≤ d) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (Q η : ℝ → M → ℝ)
    (hQ : Qu (Function.uncurry Q) (Icc 0 T ×ˢ C))
    (hη : Qu (Function.uncurry η) (Icc 0 T ×ˢ C))
    (hQ0 : ∀ t ∈ Icc 0 T, ∀ x ∈ C, 0 ≤ Q t x)
    (hη0 : ∀ t ∈ Icc 0 T, ∀ x ∈ C, 0 ≤ η t x)
    (hη1 : ∀ t ∈ Icc 0 T, ∀ x ∈ C, η t x ≤ 1)
    (fq : ∀ t ∈ Icc 0 T, ∀ x ∈ C \ interior C, η t x = 0)
    (oD : ∀ t ∈ Ioc 0 T, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (Q t))
    (htime : ∀ t ∈ Ioc 0 T, ∀ x : M,
      DifferentiableWithinAt ℝ (fun s => Q s x) (Icc 0 T) t)
    (alz : ∀ t ∈ Icc (θ / 2) θ, ∀ x ∈ interior C,
      θ * (derivWithin (fun s => Q s x) (Icc 0 T) t -
        (D t).laplacian (Q t) x) ≤ -c * Q t x ^ 2 + d)
    (hsupport : ffM g D T C η L G)
    {x : M} (hx : x ∈ C) (hxη : η θ x = 1) :
    Q θ x ≤ 2 * dQL c d (Θ * L) (Θ * G) (1 / 2) := by
  let φ : ℝ → ℝ := fun s => θ / 2 + θ * s
  have hφc : Qn φ := continuous_const.add (continuous_const.mul continuous_id)
  have hφd (s : ℝ) : Qr φ θ s := by
    change HasDerivAt (fun r : ℝ => θ / 2 + θ * r) θ s
    simpa only [id, mul_one] using
      (((hasDerivAt_id s).const_mul θ).const_add (θ / 2))
  have jy8 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
      φ s ∈ Icc (θ / 2) θ := by
    dsimp only [φ]
    constructor
    · nlinarith only [mul_nonneg hθ.le hs.1]
    · nlinarith only [mul_le_mul_of_nonneg_left hs.2 hθ.le]
  have hφT : MapsTo φ (Icc (0 : ℝ) (1 / 2)) (Icc 0 T) := by
    intro s hs
    exact ⟨(half_pos hθ).le.trans (jy8 hs).1, (jy8 hs).2.trans hθT⟩
  have hφpos {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) : φ s ∈ Ioc 0 T :=
    ⟨(half_pos hθ).trans_le (jy8 ⟨hs.1.le, hs.2⟩).1,
      (hφT ⟨hs.1.le, hs.2⟩).2⟩
  have oKt (s : ℝ) : MapsTo φ (Icc 0 s) (Icc 0 (φ s)) := by
    intro r hr
    dsimp only [φ]
    constructor
    · nlinarith only [hθ, mul_nonneg hθ.le hr.1]
    · nlinarith only [mul_le_mul_of_nonneg_left hr.2 hθ.le]
  have hmap : Qn (fun p : ℝ × M => (φ p.1, p.2)) :=
    (hφc.comp continuous_fst).prodMk continuous_snd
  have gwy : MapsTo (fun p : ℝ × M => (φ p.1, p.2))
      (Icc (0 : ℝ) (1 / 2) ×ˢ C) (Icc 0 T ×ˢ C) :=
    fun p hp => ⟨hφT hp.1, hp.2⟩
  have hQ' : Qu (Function.uncurry (fun s y => Q (φ s) y))
      (Icc (0 : ℝ) (1 / 2) ×ˢ C) := hQ.comp hmap.continuousOn gwy
  have hη' : Qu (Function.uncurry (fun s y => η (φ s) y))
      (Icc (0 : ℝ) (1 / 2) ×ˢ C) := hη.comp hmap.continuousOn gwy
  have lil : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ∀ y ∈ interior C, ∃ qd : ℝ,
      Qv (fun r => Q (φ r) y) qd (Icc 0 s) s ∧
        qd - θ * (D (φ s)).laplacian (Q (φ s)) y ≤ -c * Q (φ s) y ^ 2 + d := by
    intro s hs y hy
    let qd := derivWithin (fun r => Q r y) (Icc 0 T) (φ s)
    refine ⟨qd * θ, ?_, ?_⟩
    · exact (htime (φ s) (hφpos hs) y).hasDerivWithinAt.comp s
        (hφd s).hasDerivWithinAt (fun r hr => hφT ⟨hr.1, hr.2.trans hs.2⟩)
    · have hh := alz (φ s) (jy8 ⟨hs.1.le, hs.2⟩) y hy
      dsimp only [qd]
      nlinarith only [hh]
  have hsupport' : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), ∀ y ∈ interior C,
      0 < η (φ s) y → ∀ ε > 0,
      ∃ e : ℝ → M → ℝ, ∃ ed : ℝ, ∃ U : Set M,
        IsOpen U ∧ y ∈ U ∧ Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (e s) U ∧
        e s y = η (φ s) y ∧ (∀ᶠ z in 𝓝 y, e s z ≤ η (φ s) z) ∧
        (∀ᶠ r in 𝓝[ Icc 0 s ] s, e r y ≤ η (φ r) y) ∧
        Qv (fun r => e r y) ed (Icc 0 s) s ∧
        θ * aOX (g (φ s)) (e s) y ≤ (Θ * G) * η (φ s) y ∧
        ed - θ * (D (φ s)).laplacian (e s) y ≤ Θ * L + ε := by
    intro s hs y hy hyη ε hε
    obtain ⟨e, ed, U, hU, hyU, he, heq, ibK, ibL, hed, lio, jy9⟩ :=
      hsupport (φ s) (hφpos hs) y hy hyη (ε / θ) (div_pos hε hθ)
    refine ⟨fun r z => e (φ r) z, ed * θ, U, hU, hyU, he, heq, ibK, ?_, ?_, ?_, ?_⟩
    · exact (hφc.continuousAt.continuousWithinAt.tendsto_nhdsWithin
        (oKt s)).eventually ibL
    · exact hed.comp s (hφd s).hasDerivWithinAt (oKt s)
    · have abK := mul_le_mul_of_nonneg_left lio hθ.le
      have hcap := mul_le_mul_of_nonneg_right hθΘ (mul_nonneg hG hyη.le)
      nlinarith only [abK, hcap]
    · have abK := mul_le_mul_of_nonneg_left jy9 hθ.le
      have hcap := mul_le_mul_of_nonneg_right hθΘ hL
      have zL : θ * (ε / θ) = ε := by field_simp [ne_of_gt hθ]
      nlinarith only [abK, hcap, zL]
  have hΘ : 0 ≤ Θ := hθ.le.trans hθΘ
  have hb := oKu (fun s => g (φ s)) (fun s => D (φ s)) hC
    (S := 1 / 2) (κ := θ) (c := c) (d := d) (L := Θ * L) (G := Θ * G)
    (Θ := 1 / 2) (a := 0) (I := 0)
    (by norm_num) hθ.le hc hd (mul_nonneg hΘ hL) (mul_nonneg hΘ hG)
    (by norm_num) (by norm_num) (by norm_num)
    (fun s y => Q (φ s) y) (fun s y => η (φ s) y) hQ' hη'
    (fun s hs y hy => hQ0 (φ s) (hφT hs) y hy)
    (fun s hs y hy => hη0 (φ s) (hφT hs) y hy)
    (fun s hs y hy => hη1 (φ s) (hφT hs) y hy)
    (fun s hs y hy => fq (φ s) (hφT hs) y hy)
    (by intro y hy; simp)
    (fun s hs => oD (φ s) (hφpos hs)) lil hsupport'
  have hfinal := hb (1 / 2) ⟨by norm_num, le_rfl⟩ x hx
  have uVm : φ (1 / 2) = θ := by dsimp [φ]; ring
  rw [uVm, hxη, zero_add, mul_one,
    max_eq_right (uVk c d (Θ * L) (Θ * G) (1 / 2))] at hfinal
  linarith only [hfinal]
noncomputable def dBa (H : ℝ) : ℝ :=
  1 / (2 * (9 * H ^ 2 + 1) ^ 2)
noncomputable def dBb (n m : ℕ) (Λ H : ℝ) : ℝ :=
  (Λ * clR n m * H ^ 3 +
    (Λ * clR n (m + 1) * H + 1) * (9 * H ^ 2 + 1)) ^ 2 / 2 +
    (Λ * clR n (m + 1) * H ^ 2) ^ 2 / 4 * (9 * H ^ 2 + 1)
noncomputable def daP {g : RiemannianMetric n M}
    (l m : ℕ) (ρ H : ℝ) (D : aO g) (x : M) : ℝ :=
  (8 * H ^ 2 + 1 + bIE l ρ D m x) * bIE l ρ D (m + 1) x
private theorem oKv (H : ℝ) : 0 < dBa H := by
  unfold dBa
  positivity
private theorem oKw (n m : ℕ) (Λ H : ℝ) :
    0 ≤ dBb n m Λ H := by
  unfold dBb
  positivity
private theorem oKx {g : RiemannianMetric n M}
    (l m : ℕ) (ρ H : ℝ) (D : aO g) (x : M) :
    0 ≤ daP l m ρ H D x := by
  unfold daP bIE
  positivity
private theorem oKy {g : RiemannianMetric n M}
    (l m : ℕ) (ρ H : ℝ) (D : aO g) (x : M) :
    (ρ ^ (m + 1 - l) * D.aah (m + 1) x) ^ 2 ≤
      daP l m ρ H D x := by
  have hW : 0 ≤ bIE l ρ D (m + 1) x := by
    unfold bIE
    positivity
  have hA : 1 ≤ 8 * H ^ 2 + 1 + bIE l ρ D m x := by
    have hm : 0 ≤ bIE l ρ D m x := by
      unfold bIE
      positivity
    nlinarith only [sq_nonneg H, hm]
  simpa only [daP, bIE, mul_pow, one_mul] using
    mul_le_mul_of_nonneg_right hA hW
private theorem oKz {g : RiemannianMetric n M}
    (l m : ℕ) (ρ H : ℝ) (D : aO g) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (daP l m ρ H D) := by
  have hE (j : ℕ) :
      Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (D.aah j y) ^ 2) := by
    apply contMDiff_tensorNorm_sq
    induction j with
    | zero => exact isSmoothCovariantTensor_riemannEvaluation D
    | succ j ih => exact aBA D ih
  have hW (j : ℕ) : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (bIE l ρ D j) :=
    contMDiff_const.mul (hE j)
  exact (contMDiff_const.add (hW m)).mul (hW (m + 1))
private theorem oKA {T : ℝ} (F : bY n M (Icc 0 T))
    (l m : ℕ) (ρ H : ℝ) (C : Set M) :
    Qu (Function.uncurry (fun t => daP l m ρ H (F.connection t)))
      (Icc 0 T ×ˢ C) := by
  have hW (j : ℕ) : Qu
      (fun p : ℝ × M => bIE l ρ (F.connection p.1) j p.2)
      (Icc 0 T ×ˢ C) := by
    exact continuousOn_const.mul
      ((contMDiffOn_flow_curvatureDerivativeEnergy F j).continuousOn.mono
        (fun p hp => ⟨hp.1, mem_univ p.2⟩))
  exact (continuousOn_const.add (hW m)).mul (hW (m + 1))
private theorem oKB {T : ℝ} (F : bY n M (Icc 0 T))
    (l m : ℕ) (ρ H : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : M) :
    DifferentiableWithinAt ℝ
      (fun s => daP l m ρ H (F.connection s) x) (Icc 0 T) t := by
  have hW (j : ℕ) : DifferentiableWithinAt ℝ
      (fun s => bIE l ρ (F.connection s) j x) (Icc 0 T) t := by
    have sO : Qk 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun s : ℝ => (s, x)) := contMDiff_id.prodMk contMDiff_const
    have hE : Qq ℝ ∞
        (fun s => ((F.connection s).aah j x) ^ 2) (Icc 0 T) :=
      (contMDiffOn_flow_curvatureDerivativeEnergy F j).comp
        sO.contMDiffOn (fun s hs => ⟨hs, mem_univ x⟩) |>.contDiffOn
    exact (hE.differentiableOn (by simp) t ht).const_mul ((ρ ^ (j - l)) ^ 2)
  exact ((hW m).const_add (8 * H ^ 2 + 1)).mul (hW (m + 1))
private theorem oKC {T : ℝ} (F : bY n M (Icc 0 T))
    {l m : ℕ} (hlm : l ≤ m) {ρ Θ H : ℝ}
    (hρ : 0 ≤ ρ) (hρΘ : ρ ^ 2 ≤ Θ) (hH : 0 ≤ H)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : M)
    (hbound : ∀ j ≤ m, ρ ^ (j - l) * (F.connection t).aah j x ≤ H) :
    ρ ^ 2 * (derivWithin (fun s => daP l m ρ H (F.connection s) x)
      (Icc 0 T) t - (F.connection t).laplacian
        (daP l m ρ H (F.connection t)) x) ≤
      -dBa H *
        (daP l m ρ H (F.connection t) x) ^ 2 +
        dBb n m (c0A l Θ) H := by
  have hh := uVn F hlm hρ hρΘ hH ht x hbound
  dsimp only at hh
  dsimp only [daP, dBa,
    dBb] at hh ⊢
  have aoW (s : ℝ) :
      daP l m ρ H (F.connection s) =
        (fun y =>
          (8 * H ^ 2 + 1 +
              bIE l ρ (F.connection s) m y) *
            bIE l ρ (F.connection s) (m + 1) y) := rfl
  rw [aoW t]
  convert hh using 1 <;> ring
theorem uVf
    {T : ℝ} (F : bY n M (Icc 0 T)) {C : Set M} (hC : IsCompact C)
    {l m : ℕ} (hlm : l ≤ m) {θ Θ H L G : ℝ}
    (hθ : 0 < θ) (hθT : θ ≤ T) (hθΘ : θ ≤ Θ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hG : 0 ≤ G) (η : ℝ → M → ℝ)
    (hη : ContinuousOn (Function.uncurry η) (Icc 0 T ×ˢ C))
    (hη0 : ∀ t ∈ Icc 0 T, ∀ x ∈ C, 0 ≤ η t x)
    (hη1 : ∀ t ∈ Icc 0 T, ∀ x ∈ C, η t x ≤ 1)
    (fq : ∀ t ∈ Icc 0 T, ∀ x ∈ C \ interior C, η t x = 0)
    (hsupport : ffM F.metric F.connection T C η L G)
    (hbound : ∀ j ≤ m, ∀ t ∈ Icc (θ / 2) θ, ∀ x ∈ C,
      (Real.sqrt θ) ^ (j - l) * (F.connection t).aah j x ≤ H)
    {x : M} (hx : x ∈ C) (hxη : η θ x = 1) :
    let U := dQL (dBa H)
      (dBb n m (c0A l Θ) H)
      (Θ * L) (Θ * G) (1 / 2)
    (F.connection θ).aah (m + 1) x ≤
      (1 + Real.sqrt (2 * U)) / θ ^ (((m + 1 - l : ℕ) : ℝ) / 2) := by
  let U := dQL (dBa H)
    (dBb n m (c0A l Θ) H)
    (Θ * L) (Θ * G) (1 / 2)
  let Q : ℝ → M → ℝ :=
    fun s => daP l m (Real.sqrt θ) H (F.connection s)
  have hρ : 0 ≤ Real.sqrt θ := Real.sqrt_nonneg θ
  have gsh : (Real.sqrt θ) ^ 2 = θ := Real.sq_sqrt hθ.le
  have hρΘ : (Real.sqrt θ) ^ 2 ≤ Θ := by
    rw [gsh]
    exact hθΘ
  have alz : ∀ s ∈ Icc (θ / 2) θ, ∀ y ∈ interior C,
      θ * (derivWithin (fun r => Q r y) (Icc 0 T) s -
        (F.connection s).laplacian (Q s) y) ≤
      -dBa H * Q s y ^ 2 +
        dBb n m (c0A l Θ) H := by
    intro s hs y hy
    have hsT : s ∈ Ioc 0 T :=
      ⟨(half_pos hθ).trans_le hs.1, hs.2.trans hθT⟩
    simpa only [gsh] using oKC F hlm hρ hρΘ hH hsT y
      (fun j hj => hbound j hj s hs y (interior_subset hy))
  have bsX : Q θ x ≤ 2 * U :=
    uVl F.metric F.connection hC hθ hθT hθΘ
      (oKv H) (oKw n m _ H) hL hG Q η
      (oKA F l m (Real.sqrt θ) H C) hη
      (fun s hs y hy => oKx l m (Real.sqrt θ) H (F.connection s) y)
      hη0 hη1 fq
      (fun s hs => oKz l m (Real.sqrt θ) H (F.connection s))
      (fun s hs y => oKB F l m (Real.sqrt θ) H
        ⟨hs.1.le, hs.2⟩ y)
      alz hsupport hx hxη
  have hnorm := Real.le_sqrt_of_sq_le
    ((oKy l m (Real.sqrt θ) H (F.connection θ) x).trans bsX)
  have uVo : 0 < (Real.sqrt θ) ^ (m + 1 - l) :=
    pow_pos (Real.sqrt_pos.2 hθ) _
  have ckh : θ ^ (((m + 1 - l : ℕ) : ℝ) / 2) =
      (Real.sqrt θ) ^ (m + 1 - l) := by
    rw [Real.rpow_div_two_eq_sqrt _ hθ.le, Real.rpow_natCast]
  change (F.connection θ).aah (m + 1) x ≤
    (1 + Real.sqrt (2 * U)) / θ ^ (((m + 1 - l : ℕ) : ℝ) / 2)
  rw [ckh]
  apply (le_div_iff₀ uVo).2
  calc
    _ = (Real.sqrt θ) ^ (m + 1 - l) *
        (F.connection θ).aah (m + 1) x := mul_comm _ _
    _ ≤ Real.sqrt (2 * U) := hnorm
    _ ≤ 1 + Real.sqrt (2 * U) := by linarith
theorem uVe
    {T : ℝ} (F : bY n M (Icc 0 T)) {C : Set M} (hC : IsCompact C)
    (m : ℕ) {Θ H K L G : ℝ} (hT : 0 < T) (hTΘ : T ≤ Θ)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (η : ℝ → M → ℝ)
    (hη : ContinuousOn (Function.uncurry η) (Icc 0 T ×ˢ C))
    (hη0 : ∀ t ∈ Icc 0 T, ∀ x ∈ C, 0 ≤ η t x)
    (hη1 : ∀ t ∈ Icc 0 T, ∀ x ∈ C, η t x ≤ 1)
    (fq : ∀ t ∈ Icc 0 T, ∀ x ∈ C \ interior C, η t x = 0)
    (hsupport : ffM F.metric F.connection T C η L G)
    (hbound : ∀ j ≤ m, ∀ t ∈ Icc 0 T, ∀ x ∈ C,
      (F.connection t).aah j x ≤ H)
    (z5 : ∀ x ∈ C, (F.connection 0).aah (m + 1) x ≤ K)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : M} (hx : x ∈ C) (hxη : η t x = 1) :
    let U := max ((9 * H ^ 2 + 1) * K ^ 2)
      (dQL (dBa H)
        (dBb n m (max 1 Θ) H) L G (1 + Θ))
    (F.connection t).aah (m + 1) x ≤ 1 + Real.sqrt U := by
  let Q : ℝ → M → ℝ := fun s => daP 0 m 1 H (F.connection s)
  let U := max ((9 * H ^ 2 + 1) * K ^ 2)
    (dQL (dBa H)
      (dBb n m (max 1 Θ) H) L G (1 + Θ))
  have hQ0 (s : ℝ) (y : M) : 0 ≤ Q s y :=
    oKx 0 m 1 H (F.connection s) y
  have oC : ∀ y ∈ C, 1 * η 0 y * Q 0 y ≤ (9 * H ^ 2 + 1) * K ^ 2 := by
    intro y hy
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hNm : 0 ≤ (F.connection 0).aah m y := Real.sqrt_nonneg _
    have hNk : 0 ≤ (F.connection 0).aah (m + 1) y := Real.sqrt_nonneg _
    have hm : ((F.connection 0).aah m y) ^ 2 ≤ H ^ 2 :=
      (sq_le_sq₀ hNm hH).2 (hbound m le_rfl 0 h0T y hy)
    have hk : ((F.connection 0).aah (m + 1) y) ^ 2 ≤ K ^ 2 :=
      (sq_le_sq₀ hNk hK).2 (z5 y hy)
    have hQ : Q 0 y ≤ (9 * H ^ 2 + 1) * K ^ 2 := by
      have hA : 8 * H ^ 2 + 1 + ((F.connection 0).aah m y) ^ 2 ≤
          9 * H ^ 2 + 1 := by linarith only [hm]
      simpa only [Q, daP, bIE, one_pow, one_mul] using
        mul_le_mul hA hk (sq_nonneg _) (by positivity : 0 ≤ 9 * H ^ 2 + 1)
    calc
      1 * η 0 y * Q 0 y ≤ Q 0 y := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hη1 0 h0T y hy) (hQ0 0 y)
      _ ≤ (9 * H ^ 2 + 1) * K ^ 2 := hQ
  have alz : ∀ s ∈ Ioc 0 T, ∀ y ∈ interior C, ∃ qd : ℝ,
      HasDerivWithinAt (fun r => Q r y) qd (Icc 0 s) s ∧
        qd - 1 * (F.connection s).laplacian (Q s) y ≤
          -dBa H * Q s y ^ 2 +
            dBb n m (max 1 Θ) H := by
    intro s hs y hy
    refine ⟨derivWithin (fun r => Q r y) (Icc 0 T) s, ?_, ?_⟩
    · exact (oKB F 0 m 1 H ⟨hs.1.le, hs.2⟩ y).hasDerivWithinAt.mono
        (fun r hr => ⟨hr.1, hr.2.trans hs.2⟩)
    · have hρΘ : (1 : ℝ) ^ 2 ≤ max 1 Θ := by simpa using le_max_left (1 : ℝ) Θ
      have hh := oKC F (Nat.zero_le m) (by norm_num : (0 : ℝ) ≤ 1)
        hρΘ hH hs y (fun j hj => by
          simpa only [one_pow, one_mul] using hbound j hj s ⟨hs.1.le, hs.2⟩ y
            (interior_subset hy))
      simpa only [one_pow, one_mul, c0A, pow_zero, mul_one] using hh
  have hsupport' : ∀ s ∈ Ioc 0 T, ∀ y ∈ interior C, 0 < η s y →
      ∀ ε > 0, ∃ e : ℝ → M → ℝ, ∃ ed : ℝ, ∃ V : Set M,
        IsOpen V ∧ y ∈ V ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (e s) V ∧
        e s y = η s y ∧ (∀ᶠ z in 𝓝 y, e s z ≤ η s z) ∧
        (∀ᶠ r in 𝓝[ Icc 0 s ] s, e r y ≤ η r y) ∧
        HasDerivWithinAt (fun r => e r y) ed (Icc 0 s) s ∧
        1 * aOX (F.metric s) (e s) y ≤ G * η s y ∧
        ed - 1 * (F.connection s).laplacian (e s) y ≤ L + ε := by
    simpa only [ffM, one_mul] using hsupport
  have hb := oKu F.metric F.connection hC
    (S := T) (κ := 1) (c := dBa H)
    (d := dBb n m (max 1 Θ) H) (L := L) (G := G)
    (Θ := 1 + Θ) (a := 1) (I := (9 * H ^ 2 + 1) * K ^ 2)
    hT (by norm_num) (oKv H) (oKw n m _ H)
    hL hG (by norm_num) (by positivity) (by linarith only [hTΘ]) Q η
    (oKA F 0 m 1 H C) hη (fun s hs y hy => hQ0 s y)
    hη0 hη1 fq oC
    (fun s hs => oKz 0 m 1 H (F.connection s)) alz hsupport'
  have aqO : (1 + t) * Q t x ≤ U := by
    simpa only [hxη, mul_one] using hb t ht x hx
  have bsX : Q t x ≤ U := by
    have aiL : 1 ≤ 1 + t := by linarith only [ht.1]
    have uVq : Q t x ≤ (1 + t) * Q t x := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right aiL (hQ0 t x)
    exact uVq.trans aqO
  have aek : ((F.connection t).aah (m + 1) x) ^ 2 ≤ U := by
    simpa only [one_pow, one_mul] using
      (oKy 0 m 1 H (F.connection t) x).trans bsX
  have hnorm := Real.le_sqrt_of_sq_le aek
  change (F.connection t).aah (m + 1) x ≤ 1 + Real.sqrt U
  linarith only [hnorm]
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology unitInterval
universe u
namespace PoincareMT
variable {M N O : Type u}
  [Qb M] [Qd lQ M] [Qe (𝓡 3) ∞ M]
  [Qb N] [Qd lQ N] [Qe (𝓡 3) ∞ N]
  [Qb O] [Qd lQ O] [Qe (𝓡 3) ∞ O]
theorem u2B {f : C(M, N)}
    (L : bto f) (gamma : yW (M := M))
    (z : q9) : L.map gamma z = f (gamma z) := by
  rw [← (L.map gamma).boundary, L.dQ0, gamma.boundary]
noncomputable def u2C : bto (ContinuousMap.id M) where
  map := ContinuousMap.id _
  dQ0 := fun _ _ => rfl
  cto := fun _ => rfl
noncomputable def u2D {f : C(M, N)} {g : C(N, O)}
    (L : bto f) (K : bto g) :
    bto (g.comp f) where
  map := K.map.comp L.map
  dQ0 := fun gamma z => by
    change (K.map (L.map gamma)).extension z = g (f (gamma.extension z))
    rw [K.dQ0, L.dQ0]
  cto := fun x => by
    change K.map (L.map (aky x)) = aky (g (f x))
    rw [L.cto, K.cto]
theorem lkc
    (B : aGH.{u}) (x : M)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)) :
    bIH B x x (ContinuousMap.id M) alpha alpha := by
  refine ⟨u2C, Path.refl x,
    ⟨Path.refl (aky x), fun _ _ => rfl⟩, ?_⟩
  exact ((B.transport 2).map_refl _).trans (u2E alpha)
theorem jAc
    (B : aGH.{u})
    {x : M} {y : N} {z : O} {f : C(M, N)} {g : C(N, O)}
    {alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)}
    {beta : HomotopyGroup.Pi 2 (yW (M := N)) (aky y)}
    {gamma : HomotopyGroup.Pi 2 (yW (M := O)) (aky z)}
    (h₁ : bIH B x y f alpha beta)
    (h₂ : bIH B y z g beta gamma) :
    bIH B x z (g.comp f) alpha gamma := by
  obtain ⟨L, p, lp, aam⟩ := h₁
  obtain ⟨K, q, lq, kN⟩ := h₂
  let r := p.map g.continuous
  let lr : Path (aky (g (f x))) (aky (g y)) :=
    (lp.loop.map K.map.continuous).cast
      (K.cto (f x)).symm (K.cto y).symm
  let lpr : fNb r :=
    { loop := lr
      pointwise := fun t c => by
        change K.map (lp.loop t) c = g (p t)
        rw [u2B, lp.pointwise] }
  let lpq : fNb (r.trans q) :=
    { loop := lr.trans lq.loop
      pointwise := fun t c => by
        simp only [Path.trans_apply]
        split_ifs
        · exact lpr.pointwise _ c
        · exact lq.pointwise _ c }
  refine ⟨u2D L K, r.trans q, lpq, ?_⟩
  have hnat := oM5 B K.map lp.loop lr
    (K.cto (f x)) (K.cto y) (fun _ => rfl)
    (aBg (n := 2) L.map (L.caT rfl) alpha)
  change bfF.map (B.transport 2) (lr.trans lq.loop)
      (aBg (n := 2) (K.map.comp L.map)
        ((congrArg K.map (L.caT rfl)).trans (K.cto (f x))) alpha) = gamma
  refine ((B.transport 2 (X := yW (M := O))).map_trans
    lr lq.loop _).trans ?_
  rw [← lke L.map K.map (L.caT rfl) (K.cto (f x))]
  exact (congrArg (bfF.map (B.transport 2) lq.loop) hnat).trans
    ((congrArg (fun b => bfF.map (B.transport 2) lq.loop
      (aBg (n := 2) K.map (K.cto y) b)) aam).trans kN)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Generalized.asS
section Scalar
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T r : ℝ} {x : (G.slices T).Point} {K : mO}
  {C : Type u} [Qb C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  [T2Space C] [SecondCountableTopology C]
theorem u5L
    (j5 : aaM.{u} n)
    (B : byh G T x r K C)
    (t : (G.oZ.interval K).Point) (c : C) :
    |afA G.wC (B.embedding.tol9 (t, c))| ≤
      (n : ℝ) ^ 2 * (r⁻¹) ^ 2 := by
  obtain ⟨F, _, hRm, hR⟩ := idg j5 B
  rw [← hR t c]
  apply (bkD (F.connection t.val) c).trans
  rw [hRm t c]
  exact mul_le_mul_of_nonneg_left (B.apC t c) (sq_nonneg (n : ℝ))
end Scalar
theorem u5G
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
        Qj (closure ((G.slices T).abN.ball x r)) →
        ∀ (E : acB G T x.val) (epsilon : ℝ),
          0 < epsilon → epsilon ≤ oB →
          ∀ (H : alT G T (epsilon * r ^ 2) x.val E)
            (W : Set (G.Horizontal x.val)),
            W ⊆ H.carrier →
            (∀ Z, Z ∈ W →
              Real.sqrt (G.e9.q8.inner x.val Z Z) ≤
                1 / (8 * Real.sqrt epsilon)) →
            (∀ Z, Z ∈ W → ∀ s ∈ Ioo 0 (epsilon * r ^ 2),
              -(n : ℝ) ^ 2 * (r⁻¹) ^ 2 ≤
                afA G.wC (E.gamma Z (Real.sqrt s))) ∧
            m7 (G.slices (T - epsilon * r ^ 2)).abN
              (H.ahe '' W) < ⊤ ∧
            m7 (G.slices (T - epsilon * r ^ 2)).abN
              (H.ahe '' W) ≤
              ENNReal.ofReal (Real.exp ((n : ℝ) * epsilon)) ^ n *
                m7 (G.slices T).abN
                  ((G.slices T).abN.ball x r) := by
  obtain ⟨oB, aQs, dQ9, abP⟩ :=
    u5M jo n j5 acC
  refine ⟨oB, aQs, dQ9, ?_⟩
  intro X _ time I G T x r K C _ _ _ _ _ B hcompact E epsilon hepsilon bIr
    H W hWH cQ
  have hr := B.radius_pos
  have ha : 0 < Real.sqrt (epsilon * r ^ 2) := Real.sqrt_pos.mpr H.ai5
  have hSr : Real.sqrt (epsilon * r ^ 2) ≤ Real.sqrt epsilon * r := by
    rw [Real.sqrt_mul hepsilon.le, Real.sqrt_sq hr.le]
  have hlift (Z : G.Horizontal x.val) (hZ : Z ∈ W) :=
    abP X time I G T x r K C B hcompact E epsilon hepsilon bIr
      (Real.sqrt (epsilon * r ^ 2)) ha Z (H.awG Z (hWH hZ))
      (Real.sqrt (epsilon * r ^ 2)) ha.le le_rfl hSr (cQ Z hZ)
  have ht : T - epsilon * r ^ 2 ∈ K.domain := by
    rw [B.dQ7]
    have he : epsilon ≤ 1 / 2 := bIr.trans dQ9
    constructor <;> nlinarith [sq_nonneg r,
      mul_le_mul_of_nonneg_right he (sq_nonneg r), H.ai5]
  let t : (G.oZ.interval K).Point := ⟨T - epsilon * r ^ 2, ht⟩
  let V : Set C := {c | (G.slices T).abN.edist x (B.aSP c) ≤
    ENNReal.ofReal (5 * r / 12)}
  have himage : H.ahe '' W ⊆
      aFR B.embedding.toaFv G.slices t '' V := by
    rintro q ⟨Z, hZ, rfl⟩
    obtain ⟨L, _, hL⟩ := hlift Z hZ
    have haI : Real.sqrt (epsilon * r ^ 2) ∈ Icc 0 (Real.sqrt (epsilon * r ^ 2)) :=
      ⟨ha.le, le_rfl⟩
    have j6 := (hL _ haI).1
    have htime := congrArg G.e9.rW j6
    rw [B.embedding.asE, E.clock Z _ (H.awG Z (hWH hZ)),
      Real.sq_sqrt H.ai5.le] at htime
    have hLt : (L (Real.sqrt (epsilon * r ^ 2))).1 = t := Subtype.ext htime
    refine ⟨(L (Real.sqrt (epsilon * r ^ 2))).2, (hL _ haI).2.1, ?_⟩
    apply Subtype.ext
    change B.embedding.tol9 (t, (L (Real.sqrt (epsilon * r ^ 2))).2) = _
    calc
      _ = B.embedding.tol9 (L (Real.sqrt (epsilon * r ^ 2))) :=
        (congrArg (fun z => B.embedding.tol9
          (z, (L (Real.sqrt (epsilon * r ^ 2))).2)) hLt).symm
      _ = E.gamma Z (Real.sqrt (epsilon * r ^ 2)) := j6
      _ = (H.ahe Z).val :=
        ((H.bPn Z (hWH hZ)).trans (H.cgc Z (hWH hZ))).symm
  obtain ⟨adr, z9⟩ := u5N j5 B hcompact t
  refine ⟨?_, (measure_mono himage).trans_lt
    (idi _ adr), ?_⟩
  · intro Z hZ s hs
    obtain ⟨L, _, hL⟩ := hlift Z hZ
    have yT : Real.sqrt s ∈ Icc 0 (Real.sqrt (epsilon * r ^ 2)) :=
      ⟨Real.sqrt_nonneg s, Real.sqrt_le_sqrt hs.2.le⟩
    have hscalar := u5L j5 B
      (L (Real.sqrt s)).1 (L (Real.sqrt s)).2
    rw [(hL _ yT).1] at hscalar
    have h := (abs_le.mp hscalar).1
    linarith
  · have cya : (n : ℝ) * (r⁻¹) ^ 2 * (T - t.val) = (n : ℝ) * epsilon := by
      dsimp only [t]
      field_simp
      ring
    rw [cya] at z9
    exact (measure_mono himage).trans z9
end PoincareMT.Generalized.asS
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bY
theorem ij7
    {n : ℕ} {M : Type u} [Qb M] [T3Space M] [Qi M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (hC : ai0.{u}) (hn : 1 ≤ n)
    (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (kq : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≤ 0, ∀ x,
      (F.connection t).iQ x ≤ K)
    (f : M → ℝ) (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : RiemannianMetric.aJ6 (F.connection 0) f)
    (hzero : RiemannianMetric.aIC (F.connection 0) f) :
    ∀ t ≤ 0, (F.connection t).gradient f = (F.connection 0).gradient f ∧
      RiemannianMetric.aJ6 (F.connection t) f ∧
      RiemannianMetric.aIC (F.connection t) f := by
  intro t ht
  rcases lt_or_eq_of_le ht with ht | rfl
  · have hsub : Icc t 0 ⊆ Iic 0 := fun _ hs => hs.2
    let G := Poincare.Geometry.bY.ad8.asr F hsub ordConnected_Icc
      ⟨t, left_mem_Icc.mpr ht.le, 0, right_mem_Icc.mpr ht.le, ht.ne⟩
    have a1t : ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc t 0, ∀ x,
        (G.connection s).iQ x ≤ K := by
      obtain ⟨K, hK, hb⟩ := hbound
      exact ⟨K, hK, fun s hs x => hb s hs.2 x⟩
    exact Splitting.lyg hC hn ht G
      (fun s hs => hcomplete s hs.2) (fun s hs => kq s hs.2)
      a1t f hf hunit hzero t ⟨le_rfl, ht.le⟩
  · exact ⟨rfl, hunit, hzero⟩
end PoincareMT.bY
end
section
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.o8c
open aw8 aUD cgR anS
  doU bI6 c1I
  dCZ gBX
variable {n : ℕ} {M iota : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [Qf M] [Qg M] [Fintype iota]
  (F : iota → akQ (n := n) (M := M))
  (charts : a6P (n := n) (M := M)) (g0 : RiemannianMetric n M)
  {base : M} {K : Set M} (C : cbu (n := n) base K)
def gCc (i : Fin n) (s : iota) (x : M) : ℝ :=
  g0.inner x (F s x) (C.field i x)
theorem lBr (i : Fin n) (s : iota) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (gCc F g0 C i s) :=
  cmL (cIX g0) (F s) (C.field i)
def cgY (s : iota) (x : M) : ℝ :=
  charts.d9V (F s) x + ∑ a : iota, ∑ i : Fin n,
    ae1 (F a) (b6p C g0 (F a) i) x *
      gCc F g0 C i s x
theorem o8d (s : iota) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (cgY F charts g0 C s) :=
  (charts.il4 (F s)).add
    (ContMDiff.sum (fun a _ => ContMDiff.sum (fun i _ =>
      (bPK (jII C g0 (F a) i) (F a)).mul
        (lBr F g0 C i s))))
def gCd (i j : Fin n) (ab : iota × iota) : M → ℝ :=
  fR6 F g0 (C.field i) (C.field j) ab
theorem il9 (i j : Fin n) (ab : iota × iota) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (gCd F g0 C i j ab) :=
  (lBr F g0 C i ab.1).mul
    (lBr F g0 C j ab.2)
def lBs (i j : Fin n) (ab : iota × iota) (x : M) : ℝ :=
  -a3c F charts (gCd F g0 C i j ab) x -
    ∑ s : iota, cgY F charts g0 C s x *
      ae1 (F s) (gCd F g0 C i j ab) x
theorem o8e (i j : Fin n) (ab : iota × iota) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (lBs F charts g0 C i j ab) :=
  (ilz F charts (il9 F g0 C i j ab)).neg.sub
    (ContMDiff.sum (fun s _ => (o8d F charts g0 C s).mul
      (bPK (il9 F g0 C i j ab) (F s))))
def lBt (i j : Fin n) (ab : iota × iota) (s : iota) (x : M) : ℝ :=
  2 * ae1 (F s) (gCd F g0 C i j ab) x -
    cgY F charts g0 C s x * gCd F g0 C i j ab x
theorem o8f (i j : Fin n) (ab : iota × iota) (s : iota) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (lBt F charts g0 C i j ab s) :=
  (contMDiff_const.mul
    (bPK (il9 F g0 C i j ab) (F s))).sub
    ((o8d F charts g0 C s).mul
      (il9 F g0 C i j ab))
def fR7 (i j : Fin n) (ab : iota × iota) (q : M → ℝ) (x : M) : ℝ :=
  lBs F charts g0 C i j ab x * q x +
    ∑ s : iota, lBt F charts g0 C i j ab s x * ae1 (F s) q x
theorem o8g (i j : Fin n) (ab : iota × iota)
    {q : M → ℝ} (hq : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ q) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fR7 F charts g0 C i j ab q) :=
  ((o8e F charts g0 C i j ab).mul hq).add
    (ContMDiff.sum (fun s _ => (o8f F charts g0 C i j ab s).mul
      (bPK hq (F s))))
def d9X (h : alv (n := n) (M := M)) (i j : Fin n) (x : M) : ℝ :=
  ∑ ab : iota × iota, fR7 F charts g0 C i j ab (aps F h ab) x
theorem o8h (h : alv (n := n) (M := M)) (i j : Fin n) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (d9X F charts g0 C h i j) :=
  ContMDiff.sum (fun ab _ => o8g F charts g0 C i j ab
    (bC3 F h ab))
def dST (i j : Fin n) (ab : iota × iota) :
    List iota → List (baP (n := n) (M := M) (iota := iota))
  | [] => by
      classical
      exact [⟨lBs F charts g0 C i j ab,
        o8e F charts g0 C i j ab, []⟩] ++
        Finset.univ.toList.map (fun s : iota =>
          ⟨lBt F charts g0 C i j ab s,
            o8f F charts g0 C i j ab s, [s]⟩)
  | s :: word => cR8 F s (dST i j ab word)
theorem lBu (i j : Fin n) (ab : iota × iota) (word : List iota) :
    ∀ t ∈ dST F charts g0 C i j ab word, t.word.length ≤ word.length + 1 := by
  classical
  induction word with
  | nil =>
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · have ht' := List.mem_singleton.mp ht
      subst t
      simp
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
      simp
  | cons s word ih =>
    rw [dST]
    have h := jIG F s
      (dST F charts g0 C i j ab word) ih
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
theorem v1o (i j : Fin n) (ab : iota × iota) (word : List iota)
    {q : M → ℝ} (hq : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ q) (x : M) :
    aUE F (dST F charts g0 C i j ab word) q x =
      aiC F word (fR7 F charts g0 C i j ab q) x := by
  classical
  induction word generalizing x with
  | nil =>
    simp [dST, aUE, fR7,
      List.map_map, Function.comp_def, Finset.sum_map_toList, aiC]
  | cons s word ih =>
    rw [dST, jIH F s _ hq,
      doR]
    exact congrArg (fun f : M → ℝ => ae1 (F s) f x) (funext ih)
theorem v1p (h : alv (n := n) (M := M))
    (i j : Fin n) (word : List iota) (x : M) :
    aiC F word (d9X F charts g0 C h i j) x =
      ∑ ab : iota × iota,
        aUE F (dST F charts g0 C i j ab word)
          (aps F h ab) x := by
  change aiC F word (fun y => ∑ ab : iota × iota,
    fR7 F charts g0 C i j ab (aps F h ab) y) x = _
  rw [fi3 Finset.univ F word _ (fun ab _ =>
    o8g F charts g0 C i j ab (bC3 F h ab))]
  apply Finset.sum_congr rfl
  intro ab _
  exact (v1o F charts g0 C i j ab word
    (bC3 F h ab) x).symm
section v1q
variable (μ : Measure M) [IsFiniteMeasure μ]
def lBv {k : ℕ} (i j : Fin n) (word : List iota) (hw : word.length ≤ k) :
    a1P (iota := iota) μ (k + 1) →L[ℝ] Lp ℝ 2 μ :=
  ∑ ab : iota × iota,
    (bPM μ (dST F charts g0 C i j ab word)
      (fun t ht => (lBu F charts g0 C i j ab word t ht).trans
        (Nat.add_le_add_right hw 1))).comp (ContinuousLinearMap.proj ab)
theorem v1r {k : ℕ} (i j : Fin n) (word : List iota)
    (hw : word.length ≤ k) (Q : a1P (iota := iota) μ (k + 1))
    (h : alv (n := n) (M := M))
    (hQ : ∀ ab w (hw : w.length ≤ k + 1),
      Q ab (aui w hw) =ᵐ[μ] aiC F w (aps F h ab)) :
    lBv F charts g0 C μ i j word hw Q =ᵐ[μ]
      aiC F word (d9X F charts g0 C h i j) := by
  let q (ab : iota × iota) : Lp ℝ 2 μ :=
    bPM μ (dST F charts g0 C i j ab word)
      (fun t ht => (lBu F charts g0 C i j ab word t ht).trans
        (Nat.add_le_add_right hw 1)) (Q ab)
  have hq (ab : iota × iota) : q ab =ᵐ[μ]
      aUE F (dST F charts g0 C i j ab word)
        (aps F h ab) :=
    fi4 F μ (dST F charts g0 C i j ab word)
      (fun t ht => (lBu F charts g0 C i j ab word t ht).trans
        (Nat.add_le_add_right hw 1)) (Q ab) (aps F h ab) (hQ ab)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ q, ae_all_iff.mpr hq]
    with x hsum bFe
  simp only [lBv, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  change (∑ ab : iota × iota, q ab) x = _
  rw [hsum]
  simp only [bFe]
  exact (v1p F charts g0 C h i j word x).symm
def lBw (k : ℕ) : a1P (iota := iota) μ (k + 1) →L[ℝ]
    ((Fin n × Fin n) → aTB iota k → Lp ℝ 2 μ) :=
  ContinuousLinearMap.pi (fun ij => ContinuousLinearMap.pi (fun word =>
    lBv F charts g0 C μ ij.1 ij.2 (List.ofFn word.2)
      (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ word.1.isLt)))
theorem v1s {k : ℕ} (Q : a1P (iota := iota) μ (k + 1))
    (h : alv (n := n) (M := M))
    (hQ : ∀ ab w (hw : w.length ≤ k + 1),
      Q ab (aui w hw) =ᵐ[μ] aiC F w (aps F h ab))
    (i j : Fin n) (word : List iota) (hw : word.length ≤ k) :
    lBw F charts g0 C μ k Q (i, j) (aui word hw) =ᵐ[μ]
      aiC F word (d9X F charts g0 C h i j) := by
  simp only [lBw, ContinuousLinearMap.pi_apply, cgT]
  exact v1r F charts g0 C μ i j word hw Q h hQ
end v1q
theorem v1t (V : akQ (n := n) (M := M))
    {x : M} (hx : x ∈ (chartAt (Qa ℝ (Fin n)) base).source)
    (jh : C.eta x = 1) (axi : C.zeta x = 1) (i : Fin n) :
    b6p C g0 V i x = (boQ base x hx).repr (V x) i := by
  let b := boQ base x hx
  have aaL (j : Fin n) : C.field j x = b j := by
    change C.zeta x • oX base j x = b j
    rw [axi, one_smul]
    exact bMh base x hx j
  have a7E (j k : Fin n) : C.matrix g0 x j k = g0.inner x (b j) (b k) := by
    change C.eta x * g0.inner x (oX base j x) (oX base k x) +
      (1 - C.eta x) * (1 : Matrix (Fin n) (Fin n) ℝ) j k = _
    rw [jh]
    simp only [one_mul, sub_self, zero_mul, add_zero]
    rw [bMh base x hx j, bMh base x hx k]
  have hpair : (fun j => g0.inner x (C.field j x) (V x)) =
      (C.matrix g0 x).mulVec (fun k => b.repr (V x) k) := by
    funext j
    change g0.inner x (C.field j x) (V x) =
      ∑ k, C.matrix g0 x j k * b.repr (V x) k
    conv_lhs => rw [aaL j, ← b.sum_repr (V x)]
    simp only [map_sum, map_smul, smul_eq_mul, a7E]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hinv := (C.matrix g0 x).nonsing_inv_mul
    ((C.matrix g0 x).isUnit_iff_isUnit_det.mp (C.fjl g0 x).isUnit)
  change ((C.matrix g0 x)⁻¹.mulVec (fun j => g0.inner x (C.field j x) (V x))) i = _
  rw [hpair, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
theorem v1u {x : M} (hx : x ∈ K) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ a y, y ∈ U →
      F a y = ∑ i, b6p C g0 (F a) i y • C.field i y := by
  have iJ : ∀ᶠ y in 𝓝 x, ∀ a,
      F a y = ∑ i, b6p C g0 (F a) i y • C.field i y := by
    filter_upwards [C.dSH x hx, C.cSc x (C.cSe hx),
      (chartAt (Qa ℝ (Fin n)) base).open_source.mem_nhds
        (C.b6n (C.cSe hx))] with y jh axi hy
    intro a
    let b := boQ base y hy
    calc
      _ = ∑ i, b.repr (F a y) i • b i := (b.sum_repr (F a y)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [v1t g0 C (F a) hy jh axi i]
        change b.repr (F a y) i • b i =
          b.repr (F a y) i • (C.zeta y • oX base i y)
        rw [axi, Pi.one_apply, one_smul, bMh base y hy i]
  obtain ⟨U, hU, hUopen, hxU⟩ := eventually_nhds_iff.mp iJ
  exact ⟨U, hUopen, hxU, fun a y hy => hU y hy a⟩
theorem v1v
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    {x : M} (hx : x ∈ K) (i j : Fin n) :
    (∑ a, b6p C g0 (F a) i x * b6p C g0 (F a) j x) =
      (C.matrix g0 x)⁻¹ i j := by
  have hxU := C.b6n (C.cSe hx)
  have hm : C.matrix g0 x = bTv g0 base (extChartAt (𝓡 n) base x) := by
    rw [(C.gBW g0 (C.dSH x hx)).eq_of_nhds]
    exact o8i g0 base hxU
  calc
    _ = ∑ a, (boQ base x hxU).repr (F a x) i *
        (boQ base x hxU).repr (F a x) j := by
      apply Finset.sum_congr rfl
      intro a _
      rw [lA1 C g0 (F a) hx i, lA1 C g0 (F a) hx j]
    _ = (bTv g0 base (extChartAt (𝓡 n) base x))⁻¹ i j :=
      fjv.v1w g0 F hF base hxU i j
    _ = _ := by rw [← hm]
theorem v1x
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    (i : Fin n) (f : M → ℝ) (x : M) :
    ae1 (C.field i) f x =
      ∑ s, gCc F g0 C i s x * ae1 (F s) f x := by
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x (C.field i x) = _
  rw [← hF x (C.field i x), map_sum]
  simp only [map_smul, smul_eq_mul, gCc, ae1]
theorem v1y
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    {f : M → ℝ} (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : x ∈ K) :
    a3c F charts f x =
      -(∑ i : Fin n, ∑ j : Fin n,
        (C.matrix g0 x)⁻¹ i j * aiC C.field [i, j] f x) -
      ∑ s : iota, cgY F charts g0 C s x * ae1 (F s) f x := by
  classical
  obtain ⟨U, hUopen, hxU, hframe⟩ := v1u F g0 C hx
  have fO (a : iota) (q : M → ℝ) : ae1 (F a) q x =
      ∑ i, b6p C g0 (F a) i x * ae1 (C.field i) q x := by
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q x (F a x) = _
    rw [hframe a x hxU, map_sum]
    simp only [map_smul, smul_eq_mul, ae1]
  have kJ (a : iota) : aiC F [a, a] f x =
      (∑ i : Fin n, ∑ j : Fin n,
        b6p C g0 (F a) i x * b6p C g0 (F a) j x *
          aiC C.field [i, j] f x) +
      ∑ i : Fin n, ae1 (F a) (b6p C g0 (F a) i) x *
        ae1 (C.field i) f x := by
    have h := v1z C.field
      (fun a y => F a y) (fun a i => b6p C g0 (F a) i) hUopen
      (fun a i => (jII C g0 (F a) i).contMDiffOn)
      hframe hf a a hxU
    change aiC F [a, a] f x = _ at h
    rw [h]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, ← fO a (b6p C g0 (F a) j)]
  have htop :
      (∑ a : iota, ∑ i : Fin n, ∑ j : Fin n,
        b6p C g0 (F a) i x * b6p C g0 (F a) j x *
          aiC C.field [i, j] f x) =
        ∑ i : Fin n, ∑ j : Fin n,
          (C.matrix g0 x)⁻¹ i j * aiC C.field [i, j] f x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, v1v F g0 C hF hx i j]
  have gCe : (∑ a : iota, aiC F [a, a] f x) =
      (∑ i : Fin n, ∑ j : Fin n,
        (C.matrix g0 x)⁻¹ i j * aiC C.field [i, j] f x) +
      ∑ a : iota, ∑ i : Fin n,
        ae1 (F a) (b6p C g0 (F a) i) x *
          ae1 (C.field i) f x := by
    simp_rw [kJ]
    rw [Finset.sum_add_distrib, htop]
  have mD :
      (∑ a : iota, ∑ i : Fin n,
        ae1 (F a) (b6p C g0 (F a) i) x *
          ae1 (C.field i) f x) =
      ∑ s : iota, (∑ a : iota, ∑ i : Fin n,
        ae1 (F a) (b6p C g0 (F a) i) x *
          gCc F g0 C i s x) * ae1 (F s) f x := by
    simp_rw [v1x F g0 C hF, Finset.mul_sum]
    simp only [← mul_assoc, Finset.sum_mul]
    calc
      _ = ∑ a : iota, ∑ s : iota, ∑ i : Fin n,
          (ae1 (F a) (b6p C g0 (F a) i) x *
            gCc F g0 C i s x) * ae1 (F s) f x := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  have aam :
      (∑ s : iota, cgY F charts g0 C s x * ae1 (F s) f x) =
      (∑ s : iota, charts.d9V (F s) x * ae1 (F s) f x) +
      ∑ a : iota, ∑ i : Fin n,
        ae1 (F a) (b6p C g0 (F a) i) x *
          ae1 (C.field i) f x := by
    simp only [cgY, add_mul, Finset.sum_add_distrib]
    rw [mD]
  have z8 : a3c F charts f x =
      -(∑ a : iota, aiC F [a, a] f x) -
        ∑ s : iota, charts.d9V (F s) x * ae1 (F s) f x := by
    simp only [a3c, a6P.dcf,
      doR, fRL, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [z8, gCe]
  linarith [aam]
theorem v1A
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    (h : alv (n := n) (M := M)) (i j : Fin n) {x : M} (hx : x ∈ K) :
    bdV F charts g0 h x (C.field i x) (C.field j x) =
      -(∑ a : Fin n, ∑ b : Fin n, (C.matrix g0 x)⁻¹ a b *
        aiC C.field [a, b] (fun y => h y (C.field i y) (C.field j y)) x) +
      d9X F charts g0 C h i j x := by
  classical
  let c := gCd F g0 C i j
  let q := aps F h
  let H : M → ℝ := fun y => h y (C.field i y) (C.field j y)
  have hc (ab : iota × iota) : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (c ab) :=
    il9 F g0 C i j ab
  have hq (ab : iota × iota) : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q ab) :=
    bC3 F h ab
  have hH : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ H :=
    cmL h (C.field i) (C.field j)
  have lBx : H = fun y => ∑ ab : iota × iota, c ab y * q ab y := by
    funext y
    have hid := congrArg (fun L => L (C.field i y) (C.field j y))
      (ilp g0 F hF h y)
    rw [fjc] at hid
    apply hid.symm.trans
    apply Finset.sum_congr rfl
    intro ab _
    change h y (F ab.1 y) (F ab.2 y) * g0.inner y (F ab.1 y) (C.field i y) *
      g0.inner y (F ab.2 y) (C.field j y) =
        (g0.inner y (F ab.1 y) (C.field i y) *
          g0.inner y (F ab.2 y) (C.field j y)) * h y (F ab.1 y) (F ab.2 y)
    ring
  have hderiv (s : iota) : ae1 (F s) H x =
      ∑ ab : iota × iota, (c ab x * ae1 (F s) (q ab) x +
        q ab x * ae1 (F s) (c ab) x) := by
    rw [lBx, o8j Finset.univ (F s)
      (fun ab y => c ab y * q ab y) (fun ab _ => (hc ab).mul (hq ab))]
    apply Finset.sum_congr rfl
    intro ab _
    exact d9U (F s) ((hc ab).mdifferentiable (by simp) x)
      ((hq ab).mdifferentiable (by simp) x)
  have bFa :
      (∑ s : iota, cgY F charts g0 C s x * ae1 (F s) H x) =
      ∑ ab : iota × iota, ∑ s : iota, cgY F charts g0 C s x *
        (c ab x * ae1 (F s) (q ab) x +
          q ab x * ae1 (F s) (c ab) x) := by
    simp_rw [hderiv, Finset.mul_sum]
    exact Finset.sum_comm
  have hentry (ab : iota × iota) :
      fR7 F charts g0 C i j ab (q ab) x =
      -q ab x * a3c F charts (c ab) x +
        2 * (∑ s : iota, ae1 (F s) (c ab) x *
          ae1 (F s) (q ab) x) -
        ∑ s : iota, cgY F charts g0 C s x *
          (c ab x * ae1 (F s) (q ab) x +
            q ab x * ae1 (F s) (c ab) x) := by
    calc
      _ = -q ab x * a3c F charts (c ab) x +
          ∑ s : iota, ((2 * ae1 (F s) (c ab) x -
            cgY F charts g0 C s x * c ab x) *
            ae1 (F s) (q ab) x -
              (cgY F charts g0 C s x *
                ae1 (F s) (c ab) x) * q ab x) := by
        change (-a3c F charts (c ab) x -
          ∑ s : iota, cgY F charts g0 C s x *
            ae1 (F s) (c ab) x) * q ab x +
          (∑ s : iota, (2 * ae1 (F s) (c ab) x -
            cgY F charts g0 C s x * c ab x) *
              ae1 (F s) (q ab) x) = _
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      _ = -q ab x * a3c F charts (c ab) x +
          ∑ s : iota, (2 * (ae1 (F s) (c ab) x *
            ae1 (F s) (q ab) x) -
            cgY F charts g0 C s x *
              (c ab x * ae1 (F s) (q ab) x +
                q ab x * ae1 (F s) (c ab) x)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have bHJ : d9X F charts g0 C h i j x =
      -(∑ ab : iota × iota, q ab x * a3c F charts (c ab) x) +
        2 * (∑ ab : iota × iota, ∑ s : iota,
          ae1 (F s) (c ab) x * ae1 (F s) (q ab) x) -
        ∑ s : iota, cgY F charts g0 C s x * ae1 (F s) H x := by
    change (∑ ab : iota × iota, fR7 F charts g0 C i j ab (q ab) x) = _
    simp_rw [hentry]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, bFa]
    simp only [neg_mul, Finset.sum_neg_distrib]
  have xO := o8k F charts g0 hF h
    (C.field i) (C.field j) isOpen_univ (C.field i).contMDiff.contMDiffOn
      (C.field j).contMDiff.contMDiffOn (Set.mem_univ x)
  change bdV F charts g0 h x (C.field i x) (C.field j x) =
    a3c F charts H x -
      (∑ ab : iota × iota, q ab x * a3c F charts (c ab) x) +
      2 * (∑ ab : iota × iota, ∑ s : iota,
        ae1 (F s) (c ab) x * ae1 (F s) (q ab) x) at xO
  rw [v1y F charts g0 C hF hH hx] at xO
  rw [xO, bHJ]
  ring
theorem v1B
    (g : RiemannianMetric n M) (h : alv (n := n) (M := M))
    (d7 : ∀ (x : M) (v w : Qc (𝓡 n) x),
      g.inner x v w = g0.inner x v w + h x v w)
    {x : M} (hx : x ∈ K) (a b i j : Fin n) :
    C.dC5 g0 g x a b i j = aiC C.field [a, b]
      (fun y => h y (C.field i y) (C.field j y)) x := by
  have iJ : (fun y => C.matrix g y i j - C.matrix g0 y i j) =ᶠ[𝓝 x]
      fun y => h y (C.field i y) (C.field j y) := by
    filter_upwards [C.gBW g (C.dSH x hx),
      C.gBW g0 (C.dSH x hx),
      C.cSb (C.cSc x (C.cSe hx)) i,
      C.cSb (C.cSc x (C.cSe hx)) j]
      with y hG hG0 hi hj
    rw [hG, hG0, hi, hj]
    change g.inner y (oX base i y) (oX base j y) -
      g0.inner y (oX base i y) (oX base j y) = _
    rw [d7]
    ring
  have fO : ae1 (C.field b)
      (fun y => C.matrix g y i j - C.matrix g0 y i j) =
      fun y => ae1 (C.field b) (fun z => C.matrix g z i j) y -
        ae1 (C.field b) (fun z => C.matrix g0 z i j) y := by
    funext y
    exact jIF (C.field b)
      ((C.fjm g i j).mdifferentiable (by simp) y)
      ((C.fjm g0 i j).mdifferentiable (by simp) y)
  have kJ := jIF (C.field a)
    (f := ae1 (C.field b) (fun y => C.matrix g y i j))
    (q := ae1 (C.field b) (fun y => C.matrix g0 y i j))
    ((bPK (C.fjm g i j) (C.field b)).mdifferentiable
      (by simp) x)
    ((bPK (C.fjm g0 i j) (C.field b)).mdifferentiable
      (by simp) x)
  change ae1 (C.field a)
      (ae1 (C.field b) (fun y => C.matrix g y i j)) x -
    ae1 (C.field a)
      (ae1 (C.field b) (fun y => C.matrix g0 y i j)) x = _
  exact kJ.symm.trans
    ((congrArg (fun f : M → ℝ => ae1 (C.field a) f x) fO.symm).trans
      (lz7 C.field [a, b] iJ).eq_of_nhds)
theorem v1C
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    {g : RiemannianMetric n M} (D : aO g) (B : aO g0)
    (h : alv (n := n) (M := M))
    (d7 : ∀ (x : M) (v w : Qc (𝓡 n) x),
      g.inner x v w = g0.inner x v w + h x v w)
    {x : M} (hx : x ∈ K) (i j : Fin n) :
    fjw F charts D B h x (C.field i x) (C.field j x) =
      C.residual g0 g x i j + d9X F charts g0 C h i j x := by
  have aaL (a : Fin n) : C.field a x = oX base a x :=
    (C.cSb (C.cSc x (C.cSe hx)) a).eq_of_nhds
  have aCM : bPN (C.jet g0 x).value⁻¹
      (C.dC5 g0 g x) i j =
      ∑ a : Fin n, ∑ b : Fin n, (C.matrix g0 x)⁻¹ a b *
        aiC C.field [a, b] (fun y => h y (C.field i y) (C.field j y)) x := by
    change (∑ a : Fin n, ∑ b : Fin n, (C.matrix g0 x)⁻¹ a b *
      C.dC5 g0 g x a b i j) = _
    simp_rw [v1B g0 C g h d7 hx]
  rw [v1D, lBy,
    v1A F charts g0 C hF h i j hx,
    C.vYp g0 g B D hx i j, aCM, aaL i, aaL j]
  ring
end PoincareMT.o8c
end
end
section
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace PoincareMT.c88
open anS gBX dCZ
open amv gry
universe u v w z
variable {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M]
  [Qf M] [Qg M] (μ : Measure M) [IsFiniteMeasure μ]
  {V W : Type v} [Qo V] [Qs ℝ V]
  [FiniteDimensional ℝ V] [Qo W] [Qs ℝ W]
  {E : Type w} [Qo E] [Qs ℝ E]
  {H : Type z} [Qo H] [Qs ℝ H] {T : ℝ}
def fSa (B : W →L[ℝ] E →L[ℝ] H) :
    C(M, W) →L[ℝ] Lp E 2 μ →L[ℝ] Lp H 2 μ :=
  (B.holderL μ (⊤ : ENNReal) 2 2).comp (ContinuousMap.toLp (⊤ : ENNReal) μ ℝ)
set_option backward.isDefEq.respectTransparency false in
theorem o9a (B : W →L[ℝ] E →L[ℝ] H)
    (A : C(M, W)) (Q : Lp E 2 μ) :
    fSa μ B A Q =ᵐ[μ] fun x => B (A x) (Q x) := by
  filter_upwards [B.coeFn_holder (r := (2 : ENNReal))
    (ContinuousMap.toLp (⊤ : ENNReal) μ ℝ A) Q,
    ContinuousMap.coeFn_toLp (p := (⊤ : ENNReal)) (μ := μ) (𝕜 := ℝ) A] with x hx hA
  change fSa μ B A Q x =
    B ((ContinuousMap.toLp (⊤ : ENNReal) μ ℝ A) x) (Q x) at hx
  rw [hA] at hx
  exact hx
def ae4p (Q : cI8 (Lp E 2 μ) T) : cI8 (Lp (E × ℝ) 2 μ) T :=
  ((ContinuousLinearMap.inl ℝ E ℝ).compLpL 2 μ).compLpL 2 (aeL T) Q +
    (memLp_const ((memLp_const ((0 : E), (1 : ℝ))).toLp
      (fun _ : M => ((0 : E), (1 : ℝ))))).toLp
      (fun _ : ℝ => (memLp_const ((0 : E), (1 : ℝ))).toLp
        (fun _ : M => ((0 : E), (1 : ℝ))))
variable {n : ℕ}
def v5c :
    (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) →L[ℝ]
      (cBk n × ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  ((ContinuousLinearMap.compL ℝ (cBk n × ℝ)
    (cBk n) (Matrix (Fin n) (Fin n) ℝ)).flip
    (ContinuousLinearMap.fst ℝ (cBk n) ℝ)).comp
      (v3h.comp
        (ContinuousLinearMap.fst ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ))) +
  ((ContinuousLinearMap.compL ℝ (cBk n × ℝ)
    ℝ (Matrix (Fin n) (Fin n) ℝ)).flip
    (ContinuousLinearMap.snd ℝ (cBk n) ℝ)).comp
      ((ContinuousLinearMap.lsmul ℝ ℝ (E := Matrix (Fin n) (Fin n) ℝ)).flip.comp
        (ContinuousLinearMap.snd ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)))
@[simp] theorem ae4q
    (A L : Matrix (Fin n) (Fin n) ℝ) (Q : cBk n) (c : ℝ) :
    v5c (A, L) (Q, c) = bPN A Q + c • L := rfl
def v5d (b0 : C(M, Matrix (Fin n) (Fin n) ℝ))
    (v : b9O C(M, aSg (n := n) × db9 n) T) :
    b9O C(M, Matrix (Fin n) (Fin n) ℝ ×
      aSg (n := n) × db9 n) T :=
  ((ContinuousLinearMap.inr ℝ (Matrix (Fin n) (Fin n) ℝ)
    (aSg (n := n) × db9 n)).compLeftContinuous ℝ M).compLeftContinuous
      ℝ (Icc (0 : ℝ) T) v +
  ContinuousMap.const (Icc (0 : ℝ) T)
    ((ContinuousLinearMap.inl ℝ (Matrix (Fin n) (Fin n) ℝ)
      (aSg (n := n) × db9 n)).compLeftContinuous ℝ M b0)
@[simp] theorem ae4r (b0 : C(M, Matrix (Fin n) (Fin n) ℝ))
    (v : b9O C(M, aSg (n := n) × db9 n) T)
    (t : Icc (0 : ℝ) T) (x : M) : v5d b0 v t x = (b0 x, v t x) := by
  change (0, v t x) + (b0 x, 0) = (b0 x, v t x)
  simp
open fjn c1I
def jJD : ((E →L[ℝ] ℝ) × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip
    (ContinuousLinearMap.fst ℝ E ℝ)).comp (ContinuousLinearMap.fst ℝ (E →L[ℝ] ℝ) ℝ) +
  ((ContinuousLinearMap.compL ℝ (E × ℝ) ℝ ℝ).flip
    (ContinuousLinearMap.snd ℝ E ℝ)).comp
      ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip.comp
        (ContinuousLinearMap.snd ℝ (E →L[ℝ] ℝ) ℝ))
@[simp] theorem ae4s (L : E →L[ℝ] ℝ) (c : ℝ)
    (Q : E) (a : ℝ) : jJD (L, c) (Q, a) = L Q + a * c := rfl
variable {iota : Type v}
def jJE (Q : Lp E 2 μ) : Lp (E × ℝ) 2 μ :=
  (ContinuousLinearMap.inl ℝ E ℝ).compLpL 2 μ Q +
    (memLp_const ((0 : E), (1 : ℝ))).toLp (fun _ : M => ((0 : E), (1 : ℝ)))
theorem v5e :
    Qw ℝ ∞ (jJE (E := E) μ) :=
  ((ContinuousLinearMap.inl ℝ E ℝ).compLpL 2 μ).contDiff.add contDiff_const
theorem v5f (Q : Lp E 2 μ) :
    jJE μ Q =ᵐ[μ] fun x => (Q x, (1 : ℝ)) := by
  let c : Lp (E × ℝ) 2 μ :=
    (memLp_const ((0 : E), (1 : ℝ))).toLp (fun _ : M => ((0 : E), (1 : ℝ)))
  filter_upwards [(ContinuousLinearMap.inl ℝ E ℝ).coeFn_compLpL Q,
    (memLp_const ((0 : E), (1 : ℝ)) :
      MemLp (fun _ : M => ((0 : E), (1 : ℝ))) 2 μ).coeFn_toLp,
    Lp.coeFn_add ((ContinuousLinearMap.inl ℝ E ℝ).compLpL 2 μ Q) c] with x hQ hc hadd
  change ((ContinuousLinearMap.inl ℝ E ℝ).compLpL 2 μ Q + c) x = _
  change c x = ((0 : E), (1 : ℝ)) at hc
  rw [hadd, Pi.add_apply, hQ, hc]
  simp only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add]
abbrev lB1 (p : Expr iota n) (m : ℕ) :=
  C(M, cI6 p m → ℝ) × Lp (dcd p m → ℝ) 2 μ
def jJF (p : Expr iota n) (m : ℕ) :
    C(cI6 p m → ℝ, ((dcd p m → ℝ) →L[ℝ] ℝ) × ℝ) :=
  ⟨fun low => (gB5 p m low, gB4 p m low),
    ((o7x p m).prodMk (o7w p m)).continuous⟩
theorem v5g (p : Expr iota n) (m : ℕ) :
    Qw ℝ ∞ (jJF p m) :=
  (o7x p m).prodMk (o7w p m)
def gCf (p : Expr iota n) (m : ℕ)
    (z : lB1 μ p m) : Lp ℝ 2 μ :=
  fSa μ jJD
    ((jJF p m).comp z.1) (jJE μ z.2)
theorem o8N (p : Expr iota n) (m : ℕ) :
    Qw ℝ ∞ (gCf μ p m) := by
  have aB6 := dO1.gCb M
    (jJF p m) (v5g p m)
  exact ((fSa μ
    (jJD (E := dcd p m → ℝ))).contDiff.comp
      (aB6.comp contDiff_fst)).clm_apply
    ((v5e μ).comp contDiff_snd)
theorem v5h (p : Expr iota n) (m : ℕ)
    (z : lB1 μ p m) :
    gCf μ p m z =ᵐ[μ] fun x =>
      gB4 p m (z.1 x) + gB5 p m (z.1 x) (z.2 x) := by
  filter_upwards [o9a μ jJD
    ((jJF p m).comp z.1) (jJE μ z.2),
    v5f μ z.2] with x hx hQ
  change gCf μ p m z x = _ at hx
  rw [hx, hQ]
  change gB5 p m (z.1 x) (z.2 x) + 1 * gB4 p m (z.1 x) = _
  rw [one_mul, add_comm]
theorem o8O (p : Expr iota n) (m : ℕ)
    (hp : p.degree ≤ 2 * m) (z : lB1 μ p m)
    (values : M → Atom iota n → ℝ)
    (lyN : ∀ x, (fun a : cI6 p m => values x a.val.val) = z.1 x)
    (jJG : (fun x => fun a : dcd p m => values x a.val.val) =ᵐ[μ] z.2) :
    gCf μ p m z =ᵐ[μ] fun x => p.eval (values x) := by
  filter_upwards [v5h μ p m z, jJG] with x hx hQ
  rw [hx, ← lyN x, ← hQ]
  exact (vZt p m hp (values x)).symm
def bIg (hT : 0 ≤ T) : b9O E T →L[ℝ] cI8 E T :=
  (eLr hT (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip).flip
    ((memLp_const (1 : ℝ)).toLp (fun _ : ℝ => (1 : ℝ)))
theorem fH4 (hT : 0 ≤ T) (A : b9O E T) :
    ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
      bIg hT A t = A ⟨t, ht⟩ := by
  let c : cI8 ℝ T := (memLp_const (1 : ℝ)).toLp (fun _ : ℝ => (1 : ℝ))
  filter_upwards [jpO hT
    (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip A c,
    (memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (aeL T)).coeFn_toLp]
    with t ht hc
  intro htmem
  change product hT (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip A c t = _
  rw [ht htmem, hc]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, one_smul]
section v5i
open aw8 fjo
open scoped Manifold
variable [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Fintype iota]
open doU bI6
theorem jJr
    (F : iota → akQ (n := n) (M := M)) {a : M} {K : Set M}
    (C : cbu (n := n) a K) (g0 : RiemannianMetric n M) (m : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧
      ∃ Inv : C(M, Matrix (Fin n) (Fin n) ℝ) → C(M, Matrix (Fin n) (Fin n) ℝ),
      Qw ℝ ∞ Inv ∧
      ∀ Q : aMF (M := M) (iota := iota) m, ‖Q‖ < delta →
        ∀ x, Inv (b6q F C g0 Q) x =
          (b6q F C g0 Q x)⁻¹ := by
  have hU : IsOpen {A : Matrix (Fin n) (Fin n) ℝ | A.det ≠ 0} :=
    isOpen_ne_fun continuous_id.matrix_det continuous_const
  obtain ⟨epsilon, hepsilon, Inv, hInv, gCo⟩ :=
    o8W hU c1J
      (fun A hA => fRs A hA)
      (eRR C g0)
      (fun x => ((C.matrix g0 x).isUnit_iff_isUnit_det.mp
        (C.fjl g0 x).isUnit).ne_zero)
  let L := gB6 (k := m) F C g0
  have alq : 0 < ‖L‖ + 1 := by positivity
  refine ⟨epsilon / (‖L‖ + 1), div_pos hepsilon alq, Inv, hInv, ?_⟩
  intro Q c1l x
  have hprod : ‖Q‖ * (‖L‖ + 1) < epsilon := (lt_div_iff₀ alq).mp c1l
  have iJ : ‖b6q F C g0 Q - eRR C g0‖ <
      epsilon := by
    rw [vZB]
    change ‖L Q‖ < epsilon
    exact (L.le_opNorm Q).trans_lt (by nlinarith [norm_nonneg Q])
  exact gCo (b6q F C g0 Q) iJ x
theorem v5j
    (F : iota → akQ (n := n) (M := M)) {a : M} {K : Set M}
    (C : cbu (n := n) a K) (g0 : RiemannianMetric n M)
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    (p : Expr (Fin n ⊕ iota) n) (m : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧
      ∃ dQ : aMF (M := M) (iota := iota) m → C(M, cI6 p m → ℝ),
      Qw ℝ ∞ dQ ∧
      ∀ Q : aMF (M := M) (iota := iota) m, ‖Q‖ < delta →
        ∀ g : RiemannianMetric n M,
        (∀ ab w (hw : w.length ≤ m) x,
          Q ab (aui w hw) x = aiC F w (a1O F g g0 ab) x) →
        ∀ x b, dQ Q x b =
          aJK (aYa F C) (boT C g0 g) x b.val.val := by
  obtain ⟨delta, hdelta, Inv, hInv, gCo⟩ :=
    jJr F C g0 m
  refine ⟨delta, hdelta,
    jIU F C g0 p m Inv,
    vZF F C g0 p m Inv hInv, ?_⟩
  intro Q c1l g hQ x b
  exact vZG F C g0 hF p m Inv Q g hQ (gCo Q c1l) x b
theorem v3Z
    (F : iota → akQ (n := n) (M := M)) {a : M} {K : Set M}
    (C : cbu (n := n) a K) (g0 : RiemannianMetric n M)
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v) (m : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧
      ∃ A : aMF (M := M) (iota := iota) m →
          C(M, Matrix (Fin n) (Fin n) ℝ),
      Qw ℝ ∞ A ∧ A 0 = 0 ∧
      ∀ Q : aMF (M := M) (iota := iota) m, ‖Q‖ < delta →
        ∀ g : RiemannianMetric n M,
        (∀ ab w (hw : w.length ≤ m) x,
          Q ab (aui w hw) x = aiC F w (a1O F g g0 ab) x) →
        ∀ x, A Q x = (C.matrix g x)⁻¹ - (C.matrix g0 x)⁻¹ := by
  obtain ⟨delta, hdelta, Inv, hInv, gCo⟩ :=
    jJr F C g0 m
  let A : aMF (M := M) (iota := iota) m →
      C(M, Matrix (Fin n) (Fin n) ℝ) := fun Q =>
    Inv (b6q F C g0 Q) - Inv (eRR C g0)
  have hzero : b6q F C g0
      (0 : aMF (M := M) (iota := iota) m) =
        eRR C g0 := by
    simp only [b6q, map_zero, add_zero]
  refine ⟨delta, hdelta, A,
    (hInv.comp (o7A F C g0)).sub contDiff_const, ?_, ?_⟩
  · change Inv (b6q F C g0 0) - Inv (eRR C g0) = 0
    rw [hzero, sub_self]
  · intro Q c1l g hQ x
    have hbg := gCo 0 (by simpa only [norm_zero] using hdelta) x
    rw [hzero] at hbg
    change Inv (b6q F C g0 Q) x - Inv (eRR C g0) x = _
    rw [gCo Q c1l x, hbg, jIS F C g0 hF Q g hQ x]
    rfl
theorem v32
    (F : iota → akQ (n := n) (M := M)) {a : M} {K : Set M}
    (C : cbu (n := n) a K) (g0 : RiemannianMetric n M)
    (hF : ∀ (x : M) (v : Qc (𝓡 n) x),
      (∑ a, g0.inner x (F a x) v • F a x) = v)
    (p : Expr (Fin n ⊕ iota) n) (m k : ℕ)
    (hp : p.degree ≤ 2 * m) (hk : p.aA3 false ≤ k) :
    ∃ delta : ℝ, 0 < delta ∧
      ∃ dQ : (aMF (M := M) (iota := iota) m ×
          a1P (iota := iota) μ k) → Lp ℝ 2 μ,
      Qw ℝ ∞ dQ ∧
      ∀ Q : aMF (M := M) (iota := iota) m, ‖Q‖ < delta →
        ∀ H : a1P (iota := iota) μ k, ∀ g : RiemannianMetric n M,
        (∀ ab w (hw : w.length ≤ m) x,
          Q ab (aui w hw) x = aiC F w (a1O F g g0 ab) x) →
        (∀ ab w (hw : w.length ≤ k),
          H ab (aui w hw) =ᵐ[μ] aiC F w (a1O F g g0 ab)) →
        dQ (Q, H) =ᵐ[μ] fun x =>
          p.eval (aJK (aYa F C) (boT C g0 g) x) := by
  obtain ⟨delta, hdelta, low, nW, v5k⟩ :=
    v5j F C g0 hF p m
  refine ⟨delta, hdelta, fun z =>
    gCf μ p m (low z.1, jIW F C g0 μ p m k hk z.2),
    (o8N μ p m).comp
      ((nW.comp contDiff_fst).prodMk
        ((vZI F C g0 μ p m k hk).comp contDiff_snd)), ?_⟩
  intro Q c1l H g hQ hH
  apply o8O μ p m hp
    (low Q, jIW F C g0 μ p m k hk H)
    (fun x => aJK (aYa F C) (boT C g0 g) x)
  · intro x
    funext b
    exact (v5k Q c1l g hQ x b).symm
  · exact (vZJ F C g0 μ hF p m k hk H g hH).symm
end v5i
end PoincareMT.c88
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.h1G
open dO1 aw8 byw cgR
  c1I bI6 eRw
  lAh amv
universe u v
section v4U
variable {P F : Type v} [Qo P] [Qs ℝ P]
  [Qo F] [Qs ℝ F]
  {K : Type u} [Qb K] [CompactSpace K]
set_option synthInstance.maxHeartbeats 400000 in
theorem oi2 {U : Set P} (hU : IsOpen U)
    (f : P → C(K, F)) (A : P → C(K, P →L[ℝ] F)) {p : P} (hp : p ∈ U)
    (hA : ContinuousAt A p)
    (hder : ∀ q ∈ U, ∀ x : K, HasFDerivAt (fun a => f a x) (A q x) q) :
    HasFDerivAt f
      ((c9g K (A p)).comp (ContinuousLinearMap.const ℝ K)) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro eps oQ
  obtain ⟨r, hr, lZ⟩ := (Metric.continuousAt_iff (f := A) (a := p)).mp hA eps oQ
  obtain ⟨s, hs, hsU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let d : ℝ := min r s
  have hd : 0 < d := lt_min hr hs
  have hdU : ball p d ⊆ U := fun q hq =>
    hsU ((ball_subset_ball (min_le_right r s)) hq)
  filter_upwards [ball_mem_nhds p hd] with q hq
  apply (ContinuousMap.norm_le _ (mul_nonneg oQ.le (norm_nonneg _))).mpr
  intro x
  have hbound : ∀ a ∈ ball p d, ‖A a x - A p x‖ ≤ eps := by
    intro a ha
    have haa : dist a p < r := (mem_ball.mp ha).trans_le (min_le_left r s)
    have hnorm : ‖A a - A p‖ < eps := by
      have hdist := lZ haa
      rw [dist_eq_norm (A a) (A p)] at hdist
      exact hdist
    exact ((A a - A p).norm_coe_le_norm x).trans hnorm.le
  have awd := (convex_ball p d).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun a => f a x) (f' := fun a => A a x) (φ := A p x)
    (fun a ha => (hder a (hdU ha) x).hasFDerivWithinAt)
    hbound (mem_ball_self hd) hq
  change ‖f q x - f p x - A p x (q - p)‖ ≤ eps * ‖q - p‖
  exact awd
variable {n : ℕ} {M : Type u} [Qb M] [CompactSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "I" => 𝓡 n
theorem v4V {U : Set P} (hU : IsOpen U)
    (f : P × M → F) (k : ℕ)
    (hf : Qh (𝓘(ℝ, P).prod I) 𝓘(ℝ, F) (k + 1) f (U ×ˢ univ)) :
    Qh (𝓘(ℝ, P).prod I) 𝓘(ℝ, P →L[ℝ] F) k
      (fun q => fderiv ℝ (fun a => f (a, q.2)) q.1) (U ×ˢ univ) := by
  intro q hq
  have hfa := hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq)
  have hcomp : ContMDiffAt ((𝓘(ℝ, P).prod I).prod 𝓘(ℝ, P)) 𝓘(ℝ, F)
      (k + 1) (fun z : (P × M) × P => f (z.2, z.1.2)) (q, q.1) :=
    hfa.comp (q, q.1) (contMDiffAt_snd.prodMk contMDiffAt_fst.snd)
  have hd := hcomp.mfderiv (fun z : P × M => fun a : P => f (a, z.2))
    Prod.fst (contMDiffAt_fst (n := (k : WithTop ℕ∞))) (by simp)
  simpa only [inTangentCoordinates_model_space, mfderiv_eq_fderiv] using
    hd.contMDiffWithinAt
set_option synthInstance.maxHeartbeats 400000 in
theorem v4W {U : Set P} (hU : IsOpen U)
    (k : ℕ) (f : P × M → F)
    (hf : Qh (𝓘(ℝ, P).prod I) 𝓘(ℝ, F) k f (U ×ˢ univ)) :
    Qq ℝ k (fun p => ContinuousMap.mkD (fun x => f (p, x)) 0) U := by
  induction k generalizing F with
  | zero =>
    exact contDiffOn_zero.mpr (ContinuousMap.continuousOn_mkD_of_uncurry
      (fun p x => f (p, x)) 0 hf.continuousOn)
  | succ k ih =>
    let D : P × M → P →L[ℝ] F := fun q => fderiv ℝ (fun a => f (a, q.2)) q.1
    let A : P → C(M, P →L[ℝ] F) := fun p =>
      ContinuousMap.mkD (fun x => D (p, x)) 0
    let dzl : P → C(M, F) := fun p => ContinuousMap.mkD (fun x => f (p, x)) 0
    have hD : Qh (𝓘(ℝ, P).prod I) 𝓘(ℝ, P →L[ℝ] F) k
        D (U ×ˢ univ) := v4V hU f k hf
    have hA : Qq ℝ k A U := ih D hD
    have v4X (p : P) (hp : p ∈ U) : Qn (fun x => f (p, x)) :=
      hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hp, mem_univ x⟩)
    have v4Y (p : P) (hp : p ∈ U) : Qn (fun x => D (p, x)) :=
      hD.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hp, mem_univ x⟩)
    have hder (p : P) (hp : p ∈ U) (x : M) :
        HasFDerivAt (fun a => dzl a x) (A p x) p := by
      have hfa := hf.contMDiffAt
        ((hU.prod isOpen_univ).mem_nhds (show (p, x) ∈ U ×ˢ univ from ⟨hp, mem_univ x⟩))
      have hsmooth : Qm ℝ (k + 1) (fun a => f (a, x)) p :=
        (hfa.comp p (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt
      have heq : (fun a => dzl a x) =ᶠ[𝓝 p] (fun a => f (a, x)) := by
        filter_upwards [hU.mem_nhds hp] with a ha
        exact ContinuousMap.mkD_apply_of_continuous (v4X a ha)
      have hd := (hsmooth.differentiableAt (by simp)).hasFDerivAt
      have hAp : A p x = fderiv ℝ (fun a => f (a, x)) p :=
        ContinuousMap.mkD_apply_of_continuous (v4Y p hp)
      rw [hAp]
      exact hd.congr_of_eventuallyEq heq
    rw [show (↑(k + 1) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by simp]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn).mpr
    refine ⟨by simp, fun p =>
      (c9g      M (A p)).comp (ContinuousLinearMap.const ℝ M), ?_, ?_⟩
    · have hpoint : Qq ℝ k
          (fun p => (c9g M (A p) : C(M, P) →L[ℝ] C(M, F))) U := by
        simpa only [Function.comp_def, v4Z] using
          (lB0 M :
            C(M, P →L[ℝ] F) →L[ℝ] (C(M, P) →L[ℝ] C(M, F))).contDiff.comp_contDiffOn hA
      exact hpoint.clm_comp (show ContDiffOn ℝ k
        (fun _ : P => (ContinuousLinearMap.const ℝ M : P →L[ℝ] C(M, P))) U from
          contDiffOn_const)
    · intro p hp
      exact (oi2 hU dzl A hp
        ((hA.continuousOn p hp).continuousAt (hU.mem_nhds hp)) hder).hasFDerivWithinAt
theorem v40 {U : Set P} (hU : IsOpen U)
    (f : P × M → F)
    (hf : Qh (𝓘(ℝ, P).prod I) 𝓘(ℝ, F) ∞ f (U ×ˢ univ)) :
    Qq ℝ ∞ (fun p => ContinuousMap.mkD (fun x => f (p, x)) 0) U := by
  apply contDiffOn_infty.mpr
  intro k
  exact v4W (n := n) hU k f
    (hf.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
end v4U
section v41
variable {P : Type v} [Qo P] [Qs ℝ P]
  {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "I" => 𝓡 n
theorem lAa {U : Set P}
    (dQ : P → Ql I I M M ∞)
    (aaV : Qh (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (X : akQ (n := n) (M := M)) :
    Qh (𝓘(ℝ, P).prod I) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun q : P × M => (⟨dQ q.1 q.2,
        mfderiv I I (dQ q.1) q.2 (X q.2)⟩ : Qx I M))
      (U ×ˢ univ) := by
  intro q hq
  have hf : ContMDiffWithinAt ((𝓘(ℝ, P).prod I).prod I) I ∞
      (fun z : (P × M) × M => dQ z.1.1 z.2)
      ((U ×ˢ univ) ×ˢ univ) (q, q.2) :=
    (aaV q hq).comp (q, q.2)
      (f := fun z : (P × M) × M => (z.1.1, z.2))
      (contMDiffWithinAt_fst.fst.prodMk contMDiffWithinAt_snd)
      (fun (z : (P × M) × M) (hz : z ∈ (U ×ˢ univ) ×ˢ univ) => ⟨hz.1.1, hz.2⟩)
  have hd := ContMDiffWithinAt.mfderivWithin
    (n := ∞) (m := ∞) (f := fun z : P × M => (dQ z.1 : M → M))
    (g := Prod.snd) hf contMDiffWithinAt_snd hq
    (fun _ _ => mem_univ _) (by simp) uniqueMDiffOn_univ
  have hsnd : Qk (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
      (Prod.snd : P × M → M) := contMDiff_snd
  have aaL : ContMDiffWithinAt (𝓘(ℝ, P).prod I) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun z : P × M => (⟨z.2, X z.2⟩ : Qx I M)) (U ×ˢ univ) q :=
    ((X.contMDiff.comp hsnd) q).contMDiffWithinAt
  have happ := ContMDiffWithinAt.clm_apply_of_inCoordinates
    (IB₁ := I) (IB₂ := I) (IM := 𝓘(ℝ, P).prod I)
    (b₁ := Prod.snd) (b₂ := fun z : P × M => dQ z.1 z.2) hd aaL (aaV q hq)
  simpa only [mfderivWithin_univ] using happ
theorem v42 {U : Set P}
    (g0 : RiemannianMetric n M) (dQ : P → Ql I I M M ∞)
    (aaV : Qh (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (X Y : akQ (n := n) (M := M)) :
    Qh (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : P × M => g0.inner (dQ q.1 q.2)
        (mfderiv I I (dQ q.1) q.2 (X q.2))
        (mfderiv I I (dQ q.1) q.2 (Y q.2))) (U ×ˢ univ) := by
  have d7 := g0.contMDiff.comp_contMDiffOn aaV
  have hpair := ContMDiffOn.clm_bundle_apply₂
    (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := Qc I) (E₂ := Qc I) (E₃ := fun _ : M => ℝ)
    (b := fun q : P × M => dQ q.1 q.2)
    (ψ := fun q => g0.inner (dQ q.1 q.2)) d7
    (lAa dQ aaV X)
    (lAa dQ aaV Y)
  intro q hq
  exact (Bundle.contMDiffWithinAt_totalSpace.mp (hpair q hq)).2
theorem o5Q {U : Set P}
    (f : P × M → ℝ)
    (hf : Qh (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ f (U ×ˢ univ))
    (X : akQ (n := n) (M := M)) :
    Qh (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : P × M => ae1 X (fun x => f (q.1, x)) q.2)
      (U ×ˢ univ) := by
  intro q hq
  have hcomp : ContMDiffWithinAt ((𝓘(ℝ, P).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (P × M) × M => f (z.1.1, z.2))
      ((U ×ˢ univ) ×ˢ univ) (q, q.2) :=
    (hf q hq).comp (q, q.2)
      (f := fun z : (P × M) × M => (z.1.1, z.2))
      (contMDiffWithinAt_fst.fst.prodMk contMDiffWithinAt_snd)
      (fun (z : (P × M) × M) (hz : z ∈ (U ×ˢ univ) ×ˢ univ) => ⟨hz.1.1, hz.2⟩)
  have hd := ContMDiffWithinAt.mfderivWithin
    (n := ∞) (m := ∞) (f := fun z : P × M => fun x : M => f (z.1, x))
    (g := Prod.snd) hcomp contMDiffWithinAt_snd hq
    (fun _ _ => mem_univ _) (by simp) uniqueMDiffOn_univ
  have hsnd : Qk (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
      (Prod.snd : P × M → M) := contMDiff_snd
  have aaL : ContMDiffWithinAt (𝓘(ℝ, P).prod I) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun z : P × M => (⟨z.2, X z.2⟩ : Qx I M)) (U ×ˢ univ) q :=
    ((X.contMDiff.comp hsnd) q).contMDiffWithinAt
  have happ := ContMDiffWithinAt.clm_apply_of_inCoordinates
    (IB₁ := I) (IB₂ := 𝓘(ℝ, ℝ)) (IM := 𝓘(ℝ, P).prod I)
    (b₁ := Prod.snd) (b₂ := f) hd aaL (hf q hq)
  have hscalar := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).contMDiffAt.comp_contMDiffWithinAt
    q happ
  simpa only [Function.comp_def, mfderivWithin_univ, ae1] using hscalar
theorem v43 {iota : Type*} {U : Set P}
    (V : iota → akQ (n := n) (M := M)) (w : List iota)
    (f : P × M → ℝ)
    (hf : Qh (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ f (U ×ˢ univ)) :
    Qh (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : P × M => aiC V w (fun x => f (q.1, x)) q.2)
      (U ×ˢ univ) := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    exact o5Q _ ih (V i)
end v41
section v44
set_option synthInstance.maxHeartbeats 400000
variable {P : Type} [Qo P] [Qs ℝ P]
  {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [SecondCountableTopology M] [Qf M] [Qg M]
local notation "I" => 𝓡 n
variable (g0 : RiemannianMetric n M) (dQ : P → Ql I I M M ∞)
def background (g0 : RiemannianMetric n M) (dQ : P → Ql I I M M ∞)
    (p : P) : RiemannianMetric n M := bAL g0 (dQ p)
theorem v45 (g0 : RiemannianMetric n M) (dQ : P → Ql I I M M ∞)
    (p : P) (x : M) (v w : Qc I x) :
    (background g0 dQ p).inner x v w =
      g0.inner (dQ p x) (mfderiv I I (dQ p) x v) (mfderiv I I (dQ p) x w) :=
  gBw g0 (dQ p) x v w
def seed (g0 : RiemannianMetric n M) (dQ : P → Ql I I M M ∞)
    (p : P) : alv (n := n) (M := M) :=
  cIX (background g0 dQ p) - cIX g0
theorem o9r (g0 : RiemannianMetric n M) (dQ : P → Ql I I M M ∞)
    (p : P) (x : M) (v w : Qc I x) :
    seed g0 dQ p x v w =
      g0.inner (dQ p x) (mfderiv I I (dQ p) x v) (mfderiv I I (dQ p) x w) -
        g0.inner x v w := by
  change (background g0 dQ p).inner x v w - g0.inner x v w = _
  rw [v45]
theorem o9s (g0 : RiemannianMetric n M) (dQ : P → Ql I I M M ∞)
    (p : P) (x : M) (v w : Qc I x) :
    seed g0 dQ p x v w = seed g0 dQ p x w v := by
  change (background g0 dQ p).inner x v w - g0.inner x v w =
    (background g0 dQ p).inner x w v - g0.inner x w v
  rw [(background g0 dQ p).symm x v w, g0.symm x v w]
theorem lkn (g0 : RiemannianMetric n M) (dQ : P → Ql I I M M ∞)
    (bi2 : dQ 0 = Diffeomorph.refl I M ∞) : seed g0 dQ 0 = 0 := by
  ext x v w
  rw [o9r, bi2]
  simp only [Diffeomorph.coe_refl, mfderiv_id, ContinuousLinearMap.id_apply, id_eq, sub_self]
  rfl
variable {g0} (d : Data g0)
theorem v46 (dQ : P → Ql I I M M ∞) (d : Data g0)
    (p : P) (ab : d.agP) :
    aps d.fields (seed g0 dQ p) ab =
      a1O d.fields (background g0 dQ p) g0 ab := rfl
theorem v47 (dQ : P → Ql I I M M ∞) (d : Data g0) {U : Set P}
    (aaV : Qh (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ)) (ab : d.agP) :
    Qh (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : P × M => aps d.fields (seed g0 dQ q.1) ab q.2) (U ×ˢ univ) := by
  have hpull := v42 g0 dQ aaV
    (d.fields ab.1) (d.fields ab.2)
  have hsnd : Qk (𝓘(ℝ, P).prod (𝓡 n)) (𝓡 n) ∞
      (Prod.snd : P × M → M) := contMDiff_snd
  have hbase := (cmL (cIX g0) (d.fields ab.1) (d.fields ab.2)).comp
    hsnd
  simpa only [aps, o9r, v48, Function.comp_def] using
    hpull.sub hbase.contMDiffOn
theorem v49 (dQ : P → Ql I I M M ∞) (d : Data g0) {U : Set P}
    (aaV : Qh (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (ab : d.agP) (w : List (Fin d.ai1)) :
    Qh (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : P × M => aiC d.fields w
        (aps d.fields (seed g0 dQ q.1) ab) q.2) (U ×ˢ univ) :=
  v43 d.fields w _ (v47 dQ d aaV ab)
def fRx (dQ : P → Ql I I M M ∞) (d : Data g0) (k : ℕ) (p : P) :
    aMF (M := M) (iota := Fin d.ai1) k :=
  fun ab w => ⟨aiC d.fields (List.ofFn w.2)
      (aps d.fields (seed g0 dQ p) ab),
    (cbt d.fields (List.ofFn w.2)
      (bC3 d.fields (seed g0 dQ p) ab)).continuous⟩
theorem vWb (dQ : P → Ql I I M M ∞) (d : Data g0)
    (k : ℕ) (p : P) (ab : d.agP)
    (w : List (Fin d.ai1)) (hw : w.length ≤ k) (x : M) :
    fRx dQ d k p ab (aui w hw) x =
      aiC d.fields w (a1O d.fields (background g0 dQ p) g0 ab) x := by
  simp only [fRx, cgT, ContinuousMap.coe_mk, v46]
theorem o6c (dQ : P → Ql I I M M ∞) (d : Data g0)
    {U : Set P} (hU : IsOpen U)
    (aaV : Qh (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ)) (k : ℕ) :
    Qq ℝ ∞ (fRx dQ d k) U := by
  apply contDiffOn_pi.mpr
  intro ab
  apply contDiffOn_pi.mpr
  intro w
  have hc := v40 hU
    (fun q : P × M => aiC d.fields (List.ofFn w.2)
      (aps d.fields (seed g0 dQ q.1) ab) q.2)
    (v49 dQ d aaV ab (List.ofFn w.2))
  have heq : (fun p => fRx dQ d k p ab w) =
      (fun p => ContinuousMap.mkD (aiC d.fields (List.ofFn w.2)
        (aps d.fields (seed g0 dQ p) ab)) 0) := by
    funext p
    exact (ContinuousMap.mkD_of_continuous
      (cbt d.fields (List.ofFn w.2)
        (bC3 d.fields (seed g0 dQ p) ab)).continuous).symm
  rw [heq]
  exact hc
theorem o6d (dQ : P → Ql I I M M ∞) (d : Data g0)
    (bi2 : dQ 0 = Diffeomorph.refl I M ∞) (k : ℕ) :
    fRx dQ d k 0 = 0 := by
  funext ab w
  apply ContinuousMap.ext
  intro x
  change aiC d.fields (List.ofFn w.2)
    (aps d.fields (seed g0 dQ 0) ab) x = 0
  rw [lkn g0 dQ bi2]
  change aiC d.fields (List.ofFn w.2) (0 : M → ℝ) x = 0
  have hz (word : List (Fin d.ai1)) : aiC d.fields word (0 : M → ℝ) = 0 := by
    induction word with
    | nil => rfl
    | cons i word ih =>
      rw [doR, ih]
      funext y
      change mfderiv I 𝓘(ℝ, ℝ) (fun _ : M => (0 : ℝ)) y (d.fields i y) = 0
      simp
  exact congrFun (hz _) x
theorem v5a (dQ : P → Ql I I M M ∞) (d : Data g0)
    (k : ℕ) (p : P) :
    dSE d k (seed g0 dQ p) =
      fun ab w => ContinuousMap.toLp 2 d.charts.measure ℝ (fRx dQ d k p ab w) := rfl
theorem v5b (dQ : P → Ql I I M M ∞) (d : Data g0)
    {U : Set P} (hU : IsOpen U)
    (aaV : Qh (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ)) (k : ℕ) :
    Qq ℝ ∞ (fun p => dSE d k (seed g0 dQ p)) U := by
  apply contDiffOn_pi.mpr
  intro ab
  apply contDiffOn_pi.mpr
  intro w
  exact (ContinuousMap.toLp 2 d.charts.measure ℝ :
    C(M, ℝ) →L[ℝ] Lp ℝ 2 d.charts.measure).contDiff.comp_contDiffOn
      (contDiffOn_pi.mp (contDiffOn_pi.mp (o6c dQ d hU aaV k) ab) w)
def gBB (dQ : P → Ql I I M M ∞) (d : Data g0)
    (r : ℕ) (p : P) : State d.awV :=
  b6m d r (dSE d (2 * r) (seed g0 dQ p))
theorem vVZ (dQ : P → Ql I I M M ∞) (d : Data g0)
    (r : ℕ) (p : P) :
    gBB dQ d r p =
      d.aqv (2 * r) (seed g0 dQ p) (o9s g0 dQ p) :=
  lz3 d r (seed g0 dQ p) (o9s g0 dQ p)
theorem vV1 (dQ : P → Ql I I M M ∞) (d : Data g0)
    {U : Set P} (hU : IsOpen U)
    (aaV : Qh (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ)) (r : ℕ) :
    Qq ℝ ∞ (gBB dQ d r) U :=
  (b6m d r).contDiff.comp_contDiffOn
    (v5b dQ d hU aaV (2 * r))
theorem vV2 (dQ : P → Ql I I M M ∞) (d : Data g0)
    (bi2 : dQ 0 = Diffeomorph.refl I M ∞) (r : ℕ) :
    gBB dQ d r 0 = 0 := by
  have aWX : dSE d (2 * r) (seed g0 dQ 0) = 0 := by
    rw [v5a, o6d dQ d bi2]
    funext ab w
    exact map_zero _
  rw [gBB, aWX, map_zero]
end v44
end PoincareMT.h1G
end
end
section
set_option maxHeartbeats 1600000
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lAU
open fjn fjo gBX
open c1I aw8
universe u v
variable {iota : Type u} {n : ℕ} [Fintype iota]
def cI5 (a b : Fin n) : Expr iota n :=
  .add (.atom (.inverse false a b)) (.neg (.atom (.inverse true a b)))
def cmO (word : List iota) (i j : Fin n) : Expr iota n :=
  .add (.atom (.metric false word i j)) (.neg (.atom (.metric true word i j)))
def lAV (e : Fin n → iota) (a b i j : Fin n) : Expr iota n :=
  .mul (cI5 a b) (cmO [e a, e b] i j)
def o66 (e : Fin n → iota) (a b i j : Fin n)
    (word : List iota) : Expr iota n :=
  .mul (cI5 a b) (cmO (word ++ [e a, e b]) i j)
def ilK (e : Fin n → iota) (a b i j : Fin n)
    (word : List iota) : Expr iota n :=
  Expr.sumList (fRP word) (fun p =>
    .mul ((cI5 a b).bmP p.1)
      (cmO (p.2 ++ [e a, e b]) i j))
@[simp] theorem vYs (a b : Fin n) :
    (cI5 (iota := iota) a b).degree = 0 := by
  simp [cI5, Expr.degree, Atom.weight]
@[simp] theorem vYt (a b : Fin n) (label : Bool) :
    (cI5 (iota := iota) a b).aA3 label = 0 := by
  simp [cI5, Expr.aA3]
@[simp] theorem vYu (word : List iota) (i j : Fin n) :
    (cmO word i j).degree = word.length := by
  simp [cmO, Expr.degree, Atom.weight]
@[simp] theorem vYv
    (word : List iota) (i j : Fin n) (label : Bool) :
    (cmO word i j).aA3 label = word.length := by
  cases label <;> simp [cmO, Expr.aA3]
theorem vYw
    (eRK suffix : List iota) (i j : Fin n) :
    (cmO suffix i j).bmP eRK =
      cmO (eRK ++ suffix) i j := by
  induction eRK with
  | nil => rfl
  | cons a eRK ih =>
    change Expr.derivative a ((cmO suffix i j).bmP eRK) = _
    rw [ih]
    rfl
theorem vYx (e : Fin n → iota)
    (a b i j : Fin n) (word : List iota) :
    (ilK e a b i j word).degree ≤ word.length + 2 := by
  apply Expr.o67
  intro p hp
  obtain ⟨hpos, hlen⟩ := o68 word p hp
  have hcoeff := Expr.lAW p.1
    (cI5 (iota := iota) a b)
  simp only [vYs, zero_add] at hcoeff
  change ((cI5 a b).bmP p.1).degree +
    (cmO (p.2 ++ [e a, e b]) i j).degree ≤ _
  rw [vYu]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega
theorem vYy (e : Fin n → iota)
    (a b i j : Fin n) (word : List iota) (label : Bool) :
    (ilK e a b i j word).aA3 label ≤ word.length + 1 := by
  apply Expr.o69
  intro p hp
  obtain ⟨hpos, hlen⟩ := o68 word p hp
  have hcoeff := Expr.lAX p.1
    (cI5 (iota := iota) a b) label
  simp only [vYt, zero_add] at hcoeff
  change max (((cI5 a b).bmP p.1).aA3 label)
    ((cmO (p.2 ++ [e a, e b]) i j).aA3 label) ≤ _
  rw [vYv]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega
def ilL (e : Fin n → iota) (i j : Fin n) : Expr iota n :=
  Expr.sumFin (fun a => Expr.sumFin (fun b => lAV e a b i j))
def gBY (e : Fin n → iota) (i j : Fin n) (word : List iota) : Expr iota n :=
  Expr.sumFin (fun a => Expr.sumFin (fun b => o66 e a b i j word))
def fRQ (e : Fin n → iota) (i j : Fin n) (word : List iota) : Expr iota n :=
  Expr.sumFin (fun a => Expr.sumFin (fun b => ilK e a b i j word))
theorem vYz (e : Fin n → iota) (i j : Fin n) (word : List iota) :
    (fRQ e i j word).degree ≤ word.length + 2 :=
  Expr.cSf _ _ (fun a => Expr.cSf _ _
    (fun b => vYx e a b i j word))
theorem vYA (e : Fin n → iota)
    (i j : Fin n) (word : List iota) (label : Bool) :
    (fRQ e i j word).aA3 label ≤ word.length + 1 :=
  Expr.dSN _ _ _ (fun a => Expr.dSN _ _ _
    (fun b => vYy e a b i j word label))
def fRR (e : Fin n → iota) (i j : Fin n) : Expr iota n :=
  .add (ilL e i j) (d9S e i j)
def fjp (e : Fin n → iota) (i j : Fin n) (word : List iota) : Expr iota n :=
  .add (fRQ e i j word) ((d9S e i j).bmP word)
theorem vYB (e : Fin n → iota) (i j : Fin n) (word : List iota) :
    (fjp e i j word).degree ≤ word.length + 2 := by
  change max (fRQ e i j word).degree
    ((d9S e i j).bmP word).degree ≤ _
  exact max_le (vYz e i j word)
    ((vYC e i j word).trans (by omega))
theorem vYD (e : Fin n → iota)
    (i j : Fin n) (word : List iota) :
    (fjp e i j word).aA3 false ≤ word.length + 1 := by
  change max ((fRQ e i j word).aA3 false)
    (((d9S e i j).bmP word).aA3 false) ≤ _
  exact max_le (vYA e i j word false)
    ((vYE e i j word).trans (by omega))
private theorem vYF (word : List iota) (p q : Expr iota n) :
    (Expr.add p q).bmP word =
      Expr.add (p.bmP word) (q.bmP word) := by
  induction word with
  | nil => rfl
  | cons a word ih =>
    change Expr.derivative a ((Expr.add p q).bmP word) = _
    rw [ih]
    rfl
private theorem vYG {α : Type*} (a : iota)
    (l : List α) (f : α → Expr iota n) :
    (Expr.sumList l f).derivative a = Expr.sumList l (fun x => (f x).derivative a) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change Expr.add ((f x).derivative a) ((Expr.sumList l f).derivative a) =
      Expr.add ((f x).derivative a) (Expr.sumList l (fun x => (f x).derivative a))
    rw [ih]
private theorem vYH {α : Type*} (word : List iota)
    (l : List α) (f : α → Expr iota n) :
    (Expr.sumList l f).bmP word =
      Expr.sumList l (fun x => (f x).bmP word) := by
  induction word with
  | nil => rfl
  | cons a word ih =>
    rw [Expr.bmP, ih, vYG]
    rfl
private theorem vYI (word : List iota) (f : Fin n → Expr iota n) :
    (Expr.sumFin f).bmP word =
      Expr.sumFin (fun a => (f a).bmP word) :=
  vYH word _ f
section Native
variable {M : Type v} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [Qf M] [Qg M]
  (F : iota → akQ (n := n) (M := M))
  (G : Bool → M → Matrix (Fin n) (Fin n) ℝ)
theorem vYJ (a b : Fin n) (x : M) :
    (cI5 a b).eval (aJK F G x) =
      (G false x)⁻¹ a b - (G true x)⁻¹ a b := by
  simp only [cI5, Expr.eval, aJK, sub_eq_add_neg]
variable (hG : ∀ b, Qk (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
    (fun x i j => G b x i j)) (hdet : ∀ b x, (G b x).det ≠ 0)
include hG hdet
theorem lAY
    (eRK suffix : List iota) (i j : Fin n) (x : M) :
    (cmO (eRK ++ suffix) i j).eval (aJK F G x) =
      aiC F eRK (fun y =>
        (cmO suffix i j).eval (aJK F G y)) x := by
  rw [← vYw]
  exact Expr.ilM _ F G hG hdet eRK x
theorem vYK (word : List iota) (i j : Fin n) (x : M) :
    (cmO word i j).eval (aJK F G x) =
      aiC F word (fun y => G false y i j - G true y i j) x := by
  have h := lAY F G hG hdet word [] i j x
  simpa only [List.append_nil, cmO, Expr.eval, aJK,
    fRL, sub_eq_add_neg] using h
theorem vYL (e : Fin n → iota) (a b i j : Fin n)
    (word : List iota) (x : M) :
    ((lAV e a b i j).bmP word).eval (aJK F G x) =
      (o66 e a b i j word).eval (aJK F G x) +
        (ilK e a b i j word).eval (aJK F G x) := by
  rw [Expr.ilM _ F G hG hdet]
  change aiC F word (fun y =>
    (cI5 a b).eval (aJK F G y) *
      (cmO [e a, e b] i j).eval (aJK F G y)) x = _
  rw [vYM F word
    ((cI5 a b).fjq F G hG hdet)
    ((cmO [e a, e b] i j).fjq F G hG hdet)]
  change _ = (cI5 a b).eval (aJK F G x) *
    (cmO (word ++ [e a, e b]) i j).eval (aJK F G x) + _
  rw [lAY F G hG hdet word [e a, e b] i j x]
  congr 1
  rw [ilK, Expr.o7a]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [Expr.eval, Expr.ilM _ F G hG hdet,
    lAY F G hG hdet p.2 [e a, e b] i j x]
theorem vYN (e : Fin n → iota) (i j : Fin n)
    (word : List iota) (x : M) :
    ((ilL e i j).bmP word).eval (aJK F G x) =
      (gBY e i j word).eval (aJK F G x) +
        (fRQ e i j word).eval (aJK F G x) := by
  simp only [ilL, vYI, Expr.dC6,
    vYL F G hG hdet, gBY, fRQ,
    Finset.sum_add_distrib]
theorem vYO (e : Fin n → iota) (i j : Fin n)
    (word : List iota) (x : M) :
    (gBY e i j word).eval (aJK F G x) =
      ∑ a, ∑ b, ((G false x)⁻¹ a b - (G true x)⁻¹ a b) *
        aiC F (word ++ [e a, e b])
          (fun y => G false y i j - G true y i j) x := by
  simp only [gBY, Expr.dC6]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change (cI5 a b).eval (aJK F G x) *
    (cmO (word ++ [e a, e b]) i j).eval (aJK F G x) = _
  rw [vYJ F G, vYK F G hG hdet]
theorem vYP (e : Fin n → iota) (i j : Fin n)
    (word : List iota) (x : M) :
    ((fRR e i j).bmP word).eval (aJK F G x) =
      (gBY e i j word).eval (aJK F G x) +
        (fjp e i j word).eval (aJK F G x) := by
  simp only [fRR, vYF, Expr.eval,
    vYN F G hG hdet, fjp]
  ring
end Native
section Compatible
open anS doU bI6
variable {M : Type v} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] {a : M} {K : Set M}
  (F : iota → akQ (n := n) (M := M)) (C : cbu (n := n) a K)
  (g0 g : RiemannianMetric n M)
theorem vYQ (i j : Fin n) (x : M) :
    (ilL Sum.inl i j).eval
        (aJK (aYa F C) (boT C g0 g) x) =
      bPN ((C.matrix g x)⁻¹ - (C.matrix g0 x)⁻¹)
        (C.dC5 g0 g x) i j := by
  simp only [ilL, Expr.dC6, lAV, cI5,
    cmO, Expr.eval, aJK, boT]
  change (∑ k, ∑ l, ((C.matrix g x)⁻¹ k l + -(C.matrix g0 x)⁻¹ k l) *
    ((C.jet g x).second k l i j + -(C.jet g0 x).second k l i j)) = _
  simp only [bPN, cbu.dC5, Matrix.sub_apply,
    Pi.sub_apply, sub_eq_add_neg]
theorem o7b (i j : Fin n) (x : M) :
    (fRR Sum.inl i j).eval
        (aJK (aYa F C) (boT C g0 g) x) =
      C.residual g0 g x i j := by
  rw [fRR, Expr.eval, vYQ,
    vYR]
  have hp : cgV (C.jet g0 x) + C.fRM g0 g x =
      cgV (C.jet g x) := by
    dsimp only [cbu.fRM]
    abel
  have hq : (C.jet g0 x).second + C.dC5 g0 g x = (C.jet g x).second := by
    dsimp only [cbu.dC5]
    abel
  have hvalue : (C.jet g0 x).value + (C.fRM g0 g x).1 = (C.jet g x).value :=
    congrArg Prod.fst hp
  have hsplit := c88.vYS (C.jet g0 x)
    (C.fRM g0 g x) (C.dC5 g0 g x)
    (by rw [hvalue]; exact C.fjl g x)
    (by rw [hq]; exact C.vYj g x)
    (by rw [hq]; exact C.vYl g x)
  rw [hvalue, hp] at hsplit
  exact (congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) hsplit).symm
theorem vYT (i j : Fin n) (word : List iota) (x : M) :
    ((fRR Sum.inl i j).bmP (word.map Sum.inr)).eval
        (aJK (aYa F C) (boT C g0 g) x) =
      aiC F word (fun y => C.residual g0 g y i j) x := by
  rw [Expr.ilM _ (aYa F C) (boT C g0 g)
    (gBZ C g0 g) (gB0 C g0 g)]
  have heq : (fun y => (fRR Sum.inl i j).eval
      (aJK (aYa F C) (boT C g0 g) y)) =
        fun y => C.residual g0 g y i j :=
    funext (o7b F C g0 g i j)
  rw [heq, o7c]
theorem vYU (i j : Fin n) (word : List iota) (x : M) :
    aiC F word (fun y => C.residual g0 g y i j) x =
      (gBY Sum.inl i j (word.map Sum.inr)).eval
          (aJK (aYa F C) (boT C g0 g) x) +
        (fjp Sum.inl i j (word.map Sum.inr)).eval
          (aJK (aYa F C) (boT C g0 g) x) := by
  letI : Qf M := borel M
  letI : Qg M := ⟨rfl⟩
  rw [← vYT F C g0 g i j word x]
  exact vYP (aYa F C) (boT C g0 g)
    (gBZ C g0 g) (gB0 C g0 g)
    Sum.inl i j (word.map Sum.inr) x
end Compatible
end PoincareMT.lAU
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Set Filter FourierTransform
open scoped Manifold ContDiff Bundle Topology BigOperators SchwartzMap LineDeriv
  BoundedContinuousFunction
namespace PoincareMT.fRl
open aw8 byw aUD anS
  doU bI6 lAu
  dCZ bFo
  fJD bIl c1L
  k5H gtD bOV
universe u
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [Qf M] [Qg M]
  {g0 : RiemannianMetric n M} (d : Data g0)
  (L : aXl d.charts)
local notation "E" => EuclideanSpace ℝ (Fin n)
def aTC (a : L.patches) : cbu (n := n) a.val.1.val (tsupport (L.weight a)) :=
  Classical.choice (lAv a.val.1.val (isClosed_tsupport (L.weight a)).isCompact
    (L.bvT a))
def eRD (a : L.patches) (i : Fin d.ai1) :
    akQ (n := n) (M := M) :=
  ⟨fun x => (aTC d L a).eta x • d.fields i x,
    (aTC d L a).gBF.smul_section (d.fields i).contMDiff⟩
def ilr (a : L.patches) (i : Fin d.ai1) (j : Fin n)
    (x : M) : ℝ :=
  (aTC d L a).eta x *
    af5 a.val.1.val (d.fields i) (chartAt E a.val.1.val x) j
theorem lAw (a : L.patches)
    (i : Fin d.ai1) (j : Fin n) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ilr d L a i j) :=
  a6P.ils a.val.1.val
    (aTC d L a).gBF (aTC d L a).b6n
    (dSG a.val.1.val (d.fields i) j)
theorem vWS (p : M) (V : akQ (n := n) (M := M))
    {x : M} (hx : x ∈ (chartAt E p).source) :
    (∑ j, af5 p V (chartAt E p x) j • oX p j x) = V x := by
  let e := doV p x hx
  have jU : af5 p V (chartAt E p x) = e (V x) := by
    change mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E p)
      ((chartAt E p).symm (chartAt E p x)) (V ((chartAt E p).symm (chartAt E p x))) = _
    rw [(chartAt E p).left_inv hx]
    change mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E p) x (V x) =
      (doV p x hx : Qc (𝓡 n) x →L[ℝ] E) (V x)
    rw [gBG]
    rfl
  calc
    _ = e.symm (∑ j, af5 p V (chartAt E p x) j • (PiLp.basisFun 2 ℝ (Fin n)) j) := by
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro j _
      rw [bMh p x hx j]
      rfl
    _ = e.symm (af5 p V (chartAt E p x)) := by
      congr 1
      simpa only [PiLp.basisFun_repr] using
        (PiLp.basisFun 2 ℝ (Fin n)).sum_repr (af5 p V (chartAt E p x))
    _ = V x := by rw [jU]; exact e.symm_apply_apply (V x)
theorem vWT (a : L.patches) (i : Fin d.ai1) (x : M) :
    eRD d L a i x =
      ∑ j, ilr d L a i j x • (aTC d L a).field j x := by
  let C := aTC d L a
  change C.eta x • d.fields i x =
    ∑ j, (C.eta x * af5 a.val.1.val (d.fields i) (chartAt E a.val.1.val x) j) • C.field j x
  by_cases hz : C.eta x = 0
  · simp only [hz, zero_smul, zero_mul, Finset.sum_const_zero]
  · have er1 : x ∈ tsupport C.eta := subset_tsupport C.eta hz
    have hx : x ∈ (chartAt E a.val.1.val).source := C.b6n er1
    have aaL (j : Fin n) : C.field j x = oX a.val.1.val j x :=
      (C.cSb (C.cSc x er1) j).eq_of_nhds
    simp_rw [aaL, mul_smul]
    rw [← Finset.smul_sum, vWS a.val.1.val (d.fields i) hx]
def dC2 (a : L.patches) (w : List (Fin d.ai1)) :
    List (baP (n := n) (M := M) (iota := Fin n)) :=
  fRA (aTC d L a).field (ilr d L a)
    (lAw d L a) w
theorem fje (a : L.patches) (w : List (Fin d.ai1)) :
    ∀ t ∈ dC2 d L a w, t.word.length ≤ w.length :=
  vWU (aTC d L a).field (ilr d L a)
    (lAw d L a) w
theorem o6y (a : L.patches) (w : List (Fin d.ai1))
    {f : M → ℝ} (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    aUE (aTC d L a).field (dC2 d L a w) f x =
      aiC (eRD d L a) w f x :=
  vWV (aTC d L a).field (ilr d L a)
    (lAw d L a) (eRD d L a)
    (vWT d L a) w hf x
def gBH (a : L.patches) (ab : d.agP) (k s : ℕ)
    (hs : s ≤ k) : amv.State d.awV →L[ℝ]
      (aTB (Fin n) s → Lp ℝ 2 d.charts.measure) :=
  ContinuousLinearMap.pi (fun w => (L.fRB a).comp
    (d9L d L a ab k (List.ofFn w.2)
      ((show (List.ofFn w.2).length ≤ s by
        simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt).trans hs)))
def gBI (ab : d.agP) (k : ℕ) (w : List (Fin d.ai1))
    (hw : w.length ≤ k) :
    amv.State d.awV →L[ℝ] Lp ℝ 2 d.charts.measure :=
  ∑ a : L.patches,
    (bPM d.charts.measure (dC2 d L a w) (fje d L a w)).comp
      (gBH d L a ab k w.length hw)
theorem vWW (a : L.patches) (ab : d.agP)
    (k : ℕ) (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qc (𝓡 n) x), h x v w = h x w v) :
    fRC d L a ab k (d.aqv k h hsymm) =
      (d.byx L a ab h).toLp 2 volume := by
  change L.aVO a
    (d.aTD ab (d.baR k (d.aqv k h hsymm))) = _
  rw [d.lAx]
  exact d.jIh L a ab h
theorem vWX (a : L.patches)
    (ab : d.agP) (k : ℕ) (w : List (Fin n)) (hw : w.length ≤ k)
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v v' : Qc (𝓡 n) x), h x v v' = h x v' v) :
    d9L d L a ab k w hw (d.aqv k h hsymm) =
      (a3b w (d.byx L a ab h)).toLp 2 volume := by
  apply jIi d L a ab k w hw
    (d.aqv k h hsymm)
    (fun v => (a3b v (d.byx L a ab h)).toLp 2 volume)
  · exact (vWW d L a ab k h hsymm).symm
  · intro v _ i φ
    change inner ℝ
      ((∂_{EuclideanSpace.single i (1 : ℝ)}
        (a3b v (d.byx L a ab h))).toLp 2 volume)
      (φ.toLp 2 volume) = _
    have hid := jIj
      (a3b v (d.byx L a ab h)) φ
      (EuclideanSpace.single i (1 : ℝ))
    linarith only [hid]
theorem gBJ {ι : Type*}
    (F : ι → akQ (n := n) (M := M)) (w : List ι)
    {f : M → ℝ} {K : Set M} (hK : IsClosed K) (hf : ∀ x ∉ K, f x = 0)
    {x : M} (hx : x ∉ K) : aiC F w f x = 0 := by
  induction w generalizing x with
  | nil => exact hf x hx
  | cons i w ih =>
    have hz : aiC F w f =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      exact ih hy
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (aiC F w f) x (F i x) = 0
    calc
      _ = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun _ : M => (0 : ℝ)) x (F i x) :=
        congrArg (fun A : Qc (𝓡 n) x →L[ℝ] ℝ => A (F i x))
          (hz.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)))
      _ = 0 := by simp
theorem o6z {ι : Type*}
    (F G : ι → akQ (n := n) (M := M)) (w : List ι) (f : M → ℝ) {x : M}
    (hFG : ∀ i, (F i : (y : M) → Qc (𝓡 n) y) =ᶠ[𝓝 x] G i) :
    aiC F w f =ᶠ[𝓝 x] aiC G w f := by
  induction w with
  | nil => exact Filter.EventuallyEq.rfl
  | cons i w ih =>
    filter_upwards [ih.eventuallyEq_nhds, hFG i] with y hy hiy
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (aiC F w f) y (F i y) =
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (aiC G w f) y (G i y)
    exact (congrArg (fun A => A (F i y))
      (hy.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)))).trans
      (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (aiC G w f) y) hiy)
theorem vWY (p : M) {x : M}
    (hx : x ∈ (chartAt E p).source) (i : Fin n) :
    mfderiv (𝓡 n) 𝓘(ℝ, E) (chartAt E p) x (oX p i x) =
      EuclideanSpace.single i (1 : ℝ) := by
  rw [bMh p x hx i]
  change @Eq E
    ((mfderiv (𝓡 n) 𝓘(ℝ, E) (extChartAt (𝓡 n) p) x : Qc (𝓡 n) x →L[ℝ] E)
      ((doV p x hx).symm ((PiLp.basisFun 2 ℝ (Fin n)) i)))
    (EuclideanSpace.single i (1 : ℝ))
  rw [← gBG p x hx]
  change (doV p x hx)
    ((doV p x hx).symm ((PiLp.basisFun 2 ℝ (Fin n)) i)) =
    EuclideanSpace.single i (1 : ℝ)
  exact ((doV p x hx).apply_symm_apply _).trans
    (PiLp.basisFun_apply 2 ℝ (Fin n) i)
theorem o6A (p : M)
    (F : Fin n → akQ (n := n) (M := M))
    {x : M} (hx : x ∈ (chartAt E p).source)
    (hF : ∀ i, (F i : (y : M) → Qc (𝓡 n) y) =ᶠ[𝓝 x] oX p i)
    (w : List (Fin n)) (φ : 𝓢(E, ℝ)) {f : M → ℝ}
    (hf : f =ᶠ[𝓝 x] fun y => φ (chartAt E p y)) :
    aiC F w f =ᶠ[𝓝 x]
      fun y => a3b w φ (chartAt E p y) := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    filter_upwards [ih.eventuallyEq_nhds, hF i,
      (chartAt E p).open_source.mem_nhds hx] with y hy hiy hyU
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (aiC F w f) y (F i y) =
      fderiv ℝ (a3b w φ) (chartAt E p y)
        (EuclideanSpace.single i (1 : ℝ))
    rw [hy.mfderiv_eq, hiy]
    have hchain := mfderiv_comp_apply y
      (((a3b w φ).smooth (⊤ : ℕ∞)).contMDiff.mdifferentiable
        (by simp) (chartAt E p y))
      ((mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt hyU)
      (oX p i y)
    rw [mfderiv_eq_fderiv, vWY p hyU i] at hchain
    exact hchain
theorem vWZ (a : L.patches) (w : List (Fin d.ai1))
    (f : M → ℝ) (x : M) :
    aiC (eRD d L a) w (fun y => L.weight a y * f y) x =
      aiC d.fields w (fun y => L.weight a y * f y) x := by
  by_cases hx : x ∈ tsupport (L.weight a)
  · apply (o6z
      (eRD d L a) d.fields w (fun y => L.weight a y * f y) ?_).eq_of_nhds
    intro i
    filter_upwards [(aTC d L a).dSH x hx] with y hy
    change (aTC d L a).eta y • d.fields i y = d.fields i y
    rw [hy, Pi.one_apply, one_smul]
  · rw [gBJ (eRD d L a) w
      (isClosed_tsupport (L.weight a)) (fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]) hx,
      gBJ d.fields w (isClosed_tsupport (L.weight a))
        (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]) hx]
theorem vW0 (a : L.patches) (ab : d.agP)
    (h : alv (n := n) (M := M)) (w : List (Fin n))
    {x : M} (hx : x ∈ tsupport (L.weight a)) :
    aiC (aTC d L a).field w
        (fun y => L.weight a y * aps d.fields h ab y) x =
      a3b w (d.byx L a ab h) (L.chart a x) := by
  let C := aTC d L a
  have hxU := L.bvT a hx
  have er1 : x ∈ tsupport C.eta := by
    apply subset_tsupport C.eta
    change C.eta x ≠ 0
    rw [show C.eta x = (1 : ℝ) by
      simpa only [Pi.one_apply] using (C.dSH x hx).eq_of_nhds]
    exact one_ne_zero
  apply (o6A a.val.1.val C.field hxU
    (fun i => C.cSb (C.cSc x er1) i)
    w (d.byx L a ab h) ?_).eq_of_nhds
  filter_upwards [(chartAt E a.val.1.val).open_source.mem_nhds hxU] with y hy
  rw [d.lAy,
    cI1 a.val.1.val _ ((chartAt E a.val.1.val).map_source hy),
    (chartAt E a.val.1.val).left_inv hy]
theorem vW1 (a : L.patches) (ab : d.agP)
    (h : alv (n := n) (M := M)) (w : List (Fin n)) :
    L.fRB a ((a3b w
      (d.byx L a ab h)).toLp 2 volume) =ᵐ[d.charts.measure]
        aiC (aTC d L a).field w
          (fun y => L.weight a y * aps d.fields h ab y) := by
  have hrec := fjf.jIk (L.chart a)
    (isClosed_tsupport (L.weight a)).measurableSet (L.bvT a)
    (L.jIl a) (L.jIm a)
    ((a3b w (d.byx L a ab h)).memLp 2 volume)
  apply hrec.trans
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ tsupport (L.weight a)
  · rw [indicator_of_mem hx]
    exact (vW0 d L a ab h w hx).symm
  · rw [indicator_of_notMem hx]
    exact (gBJ (aTC d L a).field w
      (isClosed_tsupport (L.weight a))
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]) hx).symm
theorem vW2 (a : L.patches)
    (ab : d.agP) (k s : ℕ) (hs : s ≤ k)
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v v' : Qc (𝓡 n) x), h x v v' = h x v' v)
    (w : List (Fin n)) (hw : w.length ≤ s) :
    gBH d L a ab k s hs (d.aqv k h hsymm)
      (aui w hw) =ᵐ[d.charts.measure]
        aiC (aTC d L a).field w
          (fun y => L.weight a y * aps d.fields h ab y) := by
  change L.fRB a (d9L d L a ab k
    (List.ofFn (aui w hw).2) _ (d.aqv k h hsymm)) =ᵐ[_] _
  rw [vWX, cgT]
  exact vW1 d L a ab h w
theorem lAz (ab : d.agP) (k : ℕ)
    (w : List (Fin d.ai1)) (hw : w.length ≤ k)
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v v' : Qc (𝓡 n) x), h x v v' = h x v' v) :
    gBI d L ab k w hw (d.aqv k h hsymm) =ᵐ[d.charts.measure]
      aiC d.fields w (aps d.fields h ab) := by
  let q (a : L.patches) : Lp ℝ 2 d.charts.measure :=
    bPM d.charts.measure (dC2 d L a w) (fje d L a w)
      (gBH d L a ab k w.length hw
        (d.aqv k h hsymm))
  have hq (a : L.patches) : q a =ᵐ[d.charts.measure]
      aiC d.fields w (fun y => L.weight a y * aps d.fields h ab y) := by
    apply (fi4 (aTC d L a).field d.charts.measure
      (dC2 d L a w) (fje d L a w)
      (gBH d L a ab k w.length hw
        (d.aqv k h hsymm))
      (fun y => L.weight a y * aps d.fields h ab y)
      (vW2 d L a ab k w.length hw
        h hsymm)).trans
    apply Eventually.of_forall
    intro x
    have hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => L.weight a y * aps d.fields h ab y) :=
      (L.b1L a).mul (bC3 d.fields h ab)
    rw [o6y d L a w hf, vWZ]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ q, ae_all_iff.mpr hq] with x hsum hqx
  simp only [gBI, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  change (∑ a : L.patches, q a) x = _
  rw [hsum]
  have asY : (fun y => ∑ a : L.patches, L.weight a y * aps d.fields h ab y) =
      aps d.fields h ab := by
    funext y
    rw [← Finset.sum_mul, L.weight_sum, one_mul]
  calc
    _ = ∑ a : L.patches, aiC d.fields w
        (fun y => L.weight a y * aps d.fields h ab y) x :=
      Finset.sum_congr rfl (fun a _ => hqx a)
    _ = aiC d.fields w
        (fun y => ∑ a : L.patches, L.weight a y * aps d.fields h ab y) x :=
      (fi3 Finset.univ d.fields w
        (fun a y => L.weight a y * aps d.fields h ab y)
        (fun a _ => (L.b1L a).mul (bC3 d.fields h ab)) x).symm
    _ = _ := congrArg (fun f => aiC d.fields w f x) asY
def d9E (k s : ℕ) (hs : s ≤ k) :
    amv.State d.awV →L[ℝ]
      (d.agP → aTB (Fin d.ai1) s → Lp ℝ 2 d.charts.measure) :=
  ContinuousLinearMap.pi (fun ab => ContinuousLinearMap.pi (fun w =>
    gBI d L ab k (List.ofFn w.2)
      ((show (List.ofFn w.2).length ≤ s by
        simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt).trans hs)))
theorem o6B (k s : ℕ) (hs : s ≤ k)
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v v' : Qc (𝓡 n) x), h x v v' = h x v' v)
    (ab : d.agP) (w : List (Fin d.ai1)) (hw : w.length ≤ s) :
    d9E d L k s hs (d.aqv k h hsymm) ab
      (aui w hw) =ᵐ[d.charts.measure] aiC d.fields w (aps d.fields h ab) := by
  change gBI d L ab k (List.ofFn (aui w hw).2) _
    (d.aqv k h hsymm) =ᵐ[_] _
  simp only [cgT]
  exact lAz d L ab k w (hw.trans hs) h hsymm
def dSI (k : ℕ) (φ : 𝓢(E, ℝ)) : aTB (Fin n) k → ahl n :=
  fun w => (a3b (List.ofFn w.2) φ).toLp 2 volume
def fRD (k : ℕ) : (p : ℕ) → (w : List (Fin n)) →
    2 * p + w.length ≤ k →
    (aTB (Fin n) k → ahl n) →L[ℝ] cmM n
  | 0, w, hw => ((fourierCLM ℂ (cmM n)).restrictScalars ℝ).comp
      (aTt.comp
        (ContinuousLinearMap.proj (aui w (by omega))))
  | p + 1, w, hw => fRD k p w (by omega) -
      (cQl : ℂ) • ∑ i : Fin n,
        fRD k p (i :: i :: w) (by simp only [List.length_cons]; omega)
theorem vW3 (k p : ℕ) (w : List (Fin n))
    (hw : 2 * p + w.length ≤ k) (φ : 𝓢(E, ℝ)) :
    fRD k p w hw (dSI k φ) =
      cmN (2 * (p : ℝ))
        ((a3b w φ).postcompCLM Complex.ofRealCLM) := by
  induction p generalizing w with
  | zero =>
    simp only [fRD, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, dSI, cgT]
    change 𝓕 (aTt ((a3b w φ).toLp 2 volume)) = _
    rw [vW4, SchwartzMap.toLp_fourier_eq]
    simp only [Nat.cast_zero, mul_zero, cmN,
      ContinuousLinearMap.comp_apply, SchwartzMap.toLpCLM_apply, o6C]
  | succ p ih =>
    simp only [fRD, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
    rw [ih w (by omega), Nat.cast_add_one, mul_add, mul_one, o6D]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [ih (i :: i :: w) (by simp only [List.length_cons]; omega)]
    congr 1
    simp only [a3b, dz8, vW5]
def eRE (k p : ℕ) (w : List (Fin n)) (hw : 2 * p + w.length ≤ k)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) :
    (aTB (Fin n) k → ahl n) →L[ℝ] E →ᵇ ℝ :=
  (jIn hp).comp (fRD k p w hw)
theorem vW6 (k p : ℕ) (w : List (Fin n))
    (hw : 2 * p + w.length ≤ k) (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) (φ : 𝓢(E, ℝ)) :
    eRE k p w hw hp (dSI k φ) =
      (a3b w φ).toBoundedContinuousFunction := by
  ext x
  change jIn hp (fRD k p w hw (dSI k φ)) x = _
  rw [vW3]
  exact congrFun (vW7 hp
    (a3b w φ)) x
theorem o6E (q : List (Fin n) → ahl n) (k p : ℕ)
    (w : List (Fin n)) (hw : 2 * p + w.length ≤ k)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) (S : ℕ → 𝓢(E, ℝ))
    (hS : ∀ v : List (Fin n), v.length ≤ k →
      Tendsto (fun j => (a3b v (S j)).toLp 2 volume) atTop (𝓝 (q v))) :
    Tendsto (fun j => (a3b w (S j)).toBoundedContinuousFunction)
      atTop (𝓝 (eRE k p w hw hp (fun v => q (List.ofFn v.2)))) := by
  have ht : Tendsto (fun j => dSI k (S j)) atTop
      (𝓝 (fun v : aTB (Fin n) k => q (List.ofFn v.2))) := by
    apply tendsto_pi_nhds.mpr
    intro v
    exact hS (List.ofFn v.2)
      (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ v.1.isLt)
  simpa only [Function.comp_def, vW6] using
    ((eRE k p w hw hp).continuous.tendsto _).comp ht
theorem vW8 (q : List (Fin n) → ahl n) (k p : ℕ)
    (w : List (Fin n)) (hw : 2 * p + w.length ≤ k)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) (hq : btJ q k)
    {K : Set E} (hK : Qj K) (hqK : ∀ᵐ y ∂volume, y ∉ K → q [] y = 0) :
    eRE k p w hw hp (fun v => q (List.ofFn v.2)) =ᵐ[volume] q w := by
  have hwk : w.length ≤ k := by omega
  obtain ⟨S, _, hS⟩ := ilq q k hK hqK
    (fun v hv i φ => by
      simpa only [bLz, SchwartzMap.lineDerivOp_apply_eq_fderiv]
        using hq v hv i φ) (by norm_num : (0 : ℝ) < 1)
  have hc := o6E q k p w hw hp S hS
  obtain ⟨b, hb, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hS w hwk)).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr
    (fun j : ℕ => (a3b w (S (b j))).coeFn_toLp 2 volume)] with x hx hpoint
  have hd := ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto _).comp
    (hc.comp hb.tendsto_atTop)
  have hs : Tendsto (fun j => a3b w (S (b j)) x) atTop (𝓝 (q w x)) := by
    simpa only [hpoint] using hx
  exact tendsto_nhds_unique hd hs
theorem vW9 (q : List (Fin n) → ahl n) (k p : ℕ)
    (w : List (Fin n)) (hw : 2 * p + w.length ≤ k)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) (hq : btJ q k)
    {K : Set E} (hK : Qj K) (hqK : ∀ᵐ y ∂volume, y ∉ K → q [] y = 0)
    {x : E} (hx : x ∉ K) :
    eRE k p w hw hp (fun v => q (List.ofFn v.2)) x = 0 := by
  obtain ⟨r, hr, hKr⟩ := hK.exists_cthickening_subset_open isClosed_singleton.isOpen_compl
    (show K ⊆ ({x} : Set E)ᶜ by intro y hy hxy; exact hx (hxy ▸ hy))
  have hxr : x ∉ Metric.cthickening r K := by
    intro h
    exact hKr h rfl
  obtain ⟨S, hsupport, hS⟩ := ilq q k hK hqK
    (fun v hv i φ => by
      simpa only [bLz, SchwartzMap.lineDerivOp_apply_eq_fderiv]
        using hq v hv i φ) hr
  have hzero (j : ℕ) : a3b w (S j) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hxr
      ((hsupport j).2 (lAA w (S j) h)))
  have hlim : Tendsto (fun j => a3b w (S j) x) atTop
      (𝓝 (eRE k p w hw hp (fun v => q (List.ofFn v.2)) x)) :=
    ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto _).comp
      (o6E q k p w hw hp S hS)
  exact tendsto_nhds_unique hlim (by simpa only [hzero] using
    (tendsto_const_nhds               : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
def ilu (a : L.patches) (ab : d.agP) (k s : ℕ) (hs : s ≤ k) :
    amv.State d.awV →L[ℝ] (aTB (Fin n) s → ahl n) :=
  ContinuousLinearMap.pi (fun w => d9L d L a ab k (List.ofFn w.2)
    ((show (List.ofFn w.2).length ≤ s by
      simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt).trans hs))
def eRF (a : L.patches) : Set E :=
  L.chart a '' tsupport (L.weight a)
theorem jIo (a : L.patches) :
    Qj (eRF d L a) :=
  (L.bI7 a).image_of_continuousOn
    ((L.chart a).continuousOn.mono (L.bvT a))
theorem lAB (a : L.patches) (ab : d.agP)
    (k : ℕ) (z : amv.State d.awV) :
    ∀ᵐ x ∂volume, x ∉ eRF d L a → fRC d L a ab k z x = 0 := by
  filter_upwards [L.jIp a (d.aTD ab (d.baR k z))]
    with x hx hnot
  change L.aVO a (d.aTD ab (d.baR k z)) x = 0
  rw [hx]
  have hz : L.aHt a x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    apply hnot
    exact fjg a.val.1.val (L.bI7 a)
      (L.bvT a) (L.eRG a) hs
  rw [hz, zero_mul]
def ilv (a : L.patches) (ab : d.agP)
    (k s p : ℕ) (hs : 2 * p + s ≤ k) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (w : List (Fin n)) (hw : w.length ≤ s) :
    amv.State d.awV →L[ℝ] E →ᵇ ℝ :=
  (eRE (2 * p + s) p w (by omega) hp).comp
    (ilu d L a ab k (2 * p + s) hs)
theorem vXa (a : L.patches) (ab : d.agP)
    (k s p : ℕ) (hs : 2 * p + s ≤ k) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (w : List (Fin n)) (hw : w.length ≤ s) (z : amv.State d.awV) :
    ilv d L a ab k s p hs hp w hw z =ᵐ[volume]
      d9L d L a ab k w (by omega) z := by
  obtain ⟨q, hq0, hq⟩ := jIq d k L a ab z
  have ht : ilu d L a ab k (2 * p + s) hs z =
      fun v => q (List.ofFn v.2) := by
    funext v
    exact jIi d L a ab k (List.ofFn v.2) _ z q hq0 hq
  have hsupport : ∀ᵐ x ∂volume, x ∉ eRF d L a → q [] x = 0 := by
    rw [hq0]
    exact lAB d L a ab k z
  change eRE (2 * p + s) p w _ hp
    (ilu d L a ab k (2 * p + s) hs z) =ᵐ[volume] _
  rw [ht, jIi d L a ab k w (by omega) z q hq0 hq]
  exact vW8 q (2 * p + s) p w (by omega) hp (hq.mono hs)
    (jIo d L a) hsupport
theorem vXb (a : L.patches) (ab : d.agP)
    (k s p : ℕ) (hs : 2 * p + s ≤ k) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (w : List (Fin n)) (hw : w.length ≤ s) (z : amv.State d.awV)
    {x : E} (hx : x ∉ eRF d L a) :
    ilv d L a ab k s p hs hp w hw z x = 0 := by
  obtain ⟨q, hq0, hq⟩ := jIq d k L a ab z
  have ht : ilu d L a ab k (2 * p + s) hs z =
      fun v => q (List.ofFn v.2) := by
    funext v
    exact jIi d L a ab k (List.ofFn v.2) _ z q hq0 hq
  have hsupport : ∀ᵐ y ∂volume, y ∉ eRF d L a → q [] y = 0 := by
    rw [hq0]
    exact lAB d L a ab k z
  change eRE (2 * p + s) p w _ hp
    (ilu d L a ab k (2 * p + s) hs z) x = 0
  rw [ht]
  exact vW9 q (2 * p + s) p w (by omega) hp (hq.mono hs)
    (jIo d L a) hsupport hx
def lAC (a : L.patches) : (E →ᵇ ℝ) →L[ℝ] C(M, ℝ) := by
  let C := aTC d L a
  let P : (E →ᵇ ℝ) →ₗ[ℝ] C(M, ℝ) := {
    toFun := fun f => ⟨fun x => C.eta x * f (L.chart a x), by
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : x ∈ tsupport C.eta
      · exact C.gBF.continuous.continuousAt.mul
          (f.continuous.continuousAt.comp
            ((L.chart a).continuousOn.continuousAt
              ((L.chart a).open_source.mem_nhds (C.b6n hx))))
      · have heq : (fun y => C.eta y * f (L.chart a y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
          rw [hy, Pi.zero_apply, zero_mul]
        exact continuousAt_const.congr_of_eventuallyEq heq⟩
    map_add' := by intro f g; ext x; exact mul_add _ _ _
    map_smul' := by
      intro c f
      ext x
      change C.eta x * (c * f (L.chart a x)) = c * (C.eta x * f (L.chart a x))
      ring }
  exact P.mkContinuous 1 (fun f => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
    intro x
    change ‖C.eta x * f (L.chart a x)‖ ≤ ‖f‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (C.jIr x).1]
    exact (mul_le_mul (C.jIr x).2 (f.norm_coe_le_norm (L.chart a x))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
@[simp] theorem vXc (a : L.patches) (f : E →ᵇ ℝ) (x : M) :
    lAC d L a f x = (aTC d L a).eta x * f (L.chart a x) := rfl
theorem vXd (a : L.patches) (ab : d.agP)
    (k s p : ℕ) (hs : 2 * p + s ≤ k) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (w : List (Fin n)) (hw : w.length ≤ s) (z : amv.State d.awV) :
    L.fRB a (d9L d L a ab k w (by omega) z) =ᵐ[d.charts.measure]
      lAC d L a (ilv d L a ab k s p hs hp w hw z) := by
  let f := ilv d L a ab k s p hs hp w hw z
  have hae : (f : E → ℝ) =ᵐ[volume] d9L d L a ab k w (by omega) z :=
    vXa                                                   d L a ab k s p hs hp w hw z
  have hf : MemLp (f : E → ℝ) 2 volume :=
    (Lp.memLp (d9L d L a ab k w (by omega) z)).ae_eq hae.symm
  have heq : hf.toLp f = d9L d L a ab k w (by omega) z :=
    Lp.ext                                     (hf.coeFn_toLp.trans hae)
  rw [← heq]
  apply (fjf.jIk (L.chart a)
    (isClosed_tsupport (L.weight a)).measurableSet (L.bvT a)
    (L.jIl a) (L.jIm a) hf).trans
  apply Eventually.of_forall
  intro x
  rw [vXc]
  by_cases hx : x ∈ tsupport (L.weight a)
  · rw [indicator_of_mem hx, ((aTC d L a).dSH x hx).eq_of_nhds,
      Pi.one_apply, one_mul]
  · rw [indicator_of_notMem hx]
    by_cases hxU : x ∈ (L.chart a).source
    · have beQ : L.chart a x ∉ eRF d L a := by
        rintro ⟨y, hy, hexy⟩
        have hyx : y = x :=
          (L.chart a).injOn (L.bvT a hy) hxU hexy
        exact hx (hyx ▸ hy)
      have hz := vXb d L a ab k s p hs hp w hw z beQ
      change 0 = (aTC d L a).eta x * f (L.chart a x)
      rw [hz, mul_zero]
    · rw [show (aTC d L a).eta x = 0 from
        image_eq_zero_of_notMem_tsupport (fun h => hxU ((aTC d L a).b6n h)),
        zero_mul]
def lAD (a : L.patches) (ab : d.agP)
    (k s p : ℕ) (hs : 2 * p + s ≤ k) (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) :
    amv.State d.awV →L[ℝ] (aTB (Fin n) s → C(M, ℝ)) :=
  ContinuousLinearMap.pi (fun w => (lAC d L a).comp
    (ilv d L a ab k s p hs hp (List.ofFn w.2)
      (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt)))
theorem vXe (a : L.patches) (ab : d.agP)
    (k s p : ℕ) (hs : 2 * p + s ≤ k) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (z : amv.State d.awV) (w : aTB (Fin n) s) :
    gBH d L a ab k s (by omega) z w =ᵐ[d.charts.measure]
      lAD d L a ab k s p hs hp z w :=
  vXd d L a ab k s p hs hp (List.ofFn w.2)
    (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ w.1.isLt) z
theorem vXf {ι : Type*} (μ : Measure M) [IsFiniteMeasure μ]
    {k : ℕ} (terms : List (baP (n := n) (M := M) (iota := ι)))
    (h : ∀ t ∈ terms, t.word.length ≤ k)
    (Q : aTB ι k → Lp ℝ 2 μ) (R : aTB ι k → C(M, ℝ))
    (hQ : ∀ w, Q w =ᵐ[μ] R w) :
    bPM μ terms h Q =ᵐ[μ] fjh terms h R := by
  induction terms with
  | nil => exact Lp.coeFn_zero ℝ 2 μ
  | cons t terms ih =>
    let w := aui t.word (h t List.mem_cons_self)
    let rest := bPM μ terms (fun s hs => h s (List.mem_cons_of_mem t hs)) Q
    have hrest : rest =ᵐ[μ] fjh terms
        (fun s hs => h s (List.mem_cons_of_mem t hs)) R := ih _
    filter_upwards [d9M μ t.coefficient t.smooth (Q w), hQ w, hrest,
      Lp.coeFn_add (bs1 μ t.coefficient t.smooth (Q w)) rest]
      with x hc hqx hr hadd
    change (bs1 μ t.coefficient t.smooth (Q w) + rest) x = _
    rw [hadd, Pi.add_apply, hc, hqx, hr]
    rfl
def fRy (ab : d.agP) (k p : ℕ) (w : List (Fin d.ai1))
    (hw : 2 * p + w.length ≤ k) (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) :
    amv.State d.awV →L[ℝ] C(M, ℝ) :=
  ∑ a : L.patches,
    (fjh (dC2 d L a w) (fje d L a w)).comp
      (lAD d L a ab k w.length p hw hp)
theorem vXg (ab : d.agP) (k p : ℕ)
    (w : List (Fin d.ai1)) (hw : 2 * p + w.length ≤ k)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) (z : amv.State d.awV) :
    gBI d L ab k w (by omega) z =ᵐ[d.charts.measure]
      fRy d L ab k p w hw hp z := by
  let Q (a : L.patches) := gBH d L a ab k w.length (by omega) z
  let R (a : L.patches) := lAD d L a ab k w.length p hw hp z
  let q (a : L.patches) :=
    bPM d.charts.measure (dC2 d L a w) (fje d L a w) (Q a)
  have hq (a : L.patches) : q a =ᵐ[d.charts.measure]
      fjh (dC2 d L a w) (fje d L a w) (R a) :=
    vXf d.charts.measure (dC2 d L a w)
      (fje d L a w) (Q a) (R a)
      (vXe d L a ab k w.length p hw hp z)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ q, ae_all_iff.mpr hq] with x hsum hqx
  simp only [gBI, fRy, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousMap.sum_apply]
  change (∑ a : L.patches, q a) x = _
  rw [hsum]
  exact Finset.sum_congr rfl (fun a _ => hqx a)
theorem o6i (ab : d.agP) (k p : ℕ)
    (w : List (Fin d.ai1)) (hw : 2 * p + w.length ≤ k)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v v' : Qc (𝓡 n) x), h x v v' = h x v' v) (x : M) :
    fRy d L ab k p w hw hp (d.aqv k h hsymm) x =
      aiC d.fields w (aps d.fields h ab) x := by
  apply congrFun (MeasureTheory.Measure.eq_of_ae_eq
    ((vXg d L ab k p w hw hp (d.aqv k h hsymm)).symm.trans
      (lAz d L ab k w (by omega) h hsymm))
    (fRy d L ab k p w hw hp (d.aqv k h hsymm)).continuous
    (cbt d.fields w (bC3 d.fields h ab)).continuous) x
def o6F (k s p : ℕ) (hs : 2 * p + s ≤ k)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) :
    amv.State d.awV →L[ℝ]
      (d.agP → aTB (Fin d.ai1) s → C(M, ℝ)) :=
  ContinuousLinearMap.pi (fun ab => ContinuousLinearMap.pi (fun w =>
    fRy d L ab k p (List.ofFn w.2)
      (by have h := Nat.le_of_lt_succ w.1.isLt; simp only [List.length_ofFn]; omega) hp))
theorem vXh (k s p : ℕ) (hs : 2 * p + s ≤ k)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v v' : Qc (𝓡 n) x), h x v v' = h x v' v)
    (ab : d.agP) (w : List (Fin d.ai1)) (hw : w.length ≤ s) (x : M) :
    o6F d L k s p hs hp (d.aqv k h hsymm) ab
      (aui w hw) x = aiC d.fields w (aps d.fields h ab) x := by
  change fRy d L ab k p (List.ofFn (aui w hw).2) _ hp
    (d.aqv k h hsymm) x = _
  simp only [cgT]
  exact o6i d L ab k p w (by omega) hp h hsymm x
end PoincareMT.fRl
end
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
theorem zgv
    {M : Type u} [Qb M] [T2Space M] [Qi M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (hC : kD.{u}) (F : bY 3 M (Iio 0))
    (yZ : ∀ t < 0, ∀ x, (F.connection t).aaO x)
    {t : ℝ} (ht : t < 0)
    (aBm : ∃ p, (F.connection t).iQ p ≠ 0) (x : M) :
    0 < (F.connection t).aF x := by
  obtain ⟨p, hp⟩ := aBm
  have hD := hC.acO 3 M (F.metric t) (F.connection t)
  have j4 := (F.connection t).gC2 hD p (yZ t ht p) hp
  let G := Poincare.Geometry.bY.ad8.asr F
    (show Icc (t - 1) t ⊆ Iio 0 from fun _ hs => lt_of_le_of_lt hs.2 ht)
    ordConnected_Icc ⟨t - 1, by simp, t, by simp, by linarith⟩
  have hsec : ∀ s ∈ Icc (t - 1) t, (G.connection s).ahW := by
    intro s hs y a b
    exact (F.connection s).aLF
      y (yZ s (lt_of_le_of_lt hs.2 ht) y) a b
  have oD := Splitting.eus hC (by linarith : t - 1 < t)
    G hsec (show t ∈ Ioc (t - 1) t by constructor <;> linarith) x p
  change Splitting.at3 (F.connection t) x =
    Splitting.at3 (F.connection t) p at oD
  by_contra hpos
  have hzero : (F.connection t).aF x = 0 :=
    le_antisymm (le_of_not_gt hpos)
      ((Real.sqrt_nonneg _).trans
        ((F.connection t).cq0 hD x (yZ t ht x)))
  have m5 (v : Qc (𝓡 3) x) : (F.connection t).e4 x v v = 0 := by
    have h := (F.connection t).aH9 hD x
      (yZ t ht x) v
    rw [hzero, zero_mul] at h
    exact le_antisymm h.2 h.1
  have aNB : Splitting.bcv (F.connection t) x = ⊤ := by
    apply top_unique
    intro v _
    apply (Splitting.a9b _ _ _).mpr
    exact Splitting.dSn (F.connection t) hD x
      (fun w => (m5 w).ge) (m5 v)
  have hdim : Splitting.at3 (F.connection t) x = 3 := by
    unfold Splitting.at3
    rw [aNB]
    simp [TangentSpace]
  omega
end PoincareMT.bY
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
  {K : oz 3 M} {S : afq K}
theorem cbB (hC : kD.{u})
    (L : awI S) (t : ℝ) (ht : t < 0)
    (x : L.convergence.limit.carrier.carrier) :
    0 < (L.convergence.limit.flow.connection t).aF x := by
  let : Qi L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  let : Qi (ULift.{u} L.convergence.limit.carrier.carrier) :=
    Homeomorph.ulift.connectedSpace_iff.mpr inferInstance
  let : Qd (Qa ℝ (Fin 3))
      (ULift.{u} L.convergence.limit.carrier.carrier) :=
    Poincare.Manifold.aMS _ L.convergence.limit.carrier.carrier
  let : Qe (𝓡 3) ∞ (ULift.{u} L.convergence.limit.carrier.carrier) :=
    Poincare.Manifold.aTa (𝓡 3) L.convergence.limit.carrier.carrier
  let F := L.convergence.limit.flow
  let G : bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0) := F.ulift
  have hop (s : ℝ) (hs : s < 0) (y : ULift.{u} L.convergence.limit.carrier.carrier) :
      (G.connection s).aaO y :=
    (F.cAl s y).mpr
      (L.convergence.limit.au2 s hs y.down)
  have hn : ∃ p, (G.connection t).iQ p ≠ 0 := by
    obtain ⟨p, hp⟩ := L.fS6 t ht
    exact ⟨ULift.up p, by simpa only [G, F.b0V] using hp⟩
  simpa only [G, F.bWR] using
    G.zgv hC hop ht hn (ULift.up x)
end PoincareMT.awI
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.akq
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M] [CompactSpace M]
theorem zjk (hC : kD.{u})
    (S : akq 3 M) :
    ∃ G : apL S, Nonempty (cig G) := by
  obtain ⟨G⟩ := gMT S
  exact ⟨G, G.qjy hC⟩
theorem jK2
    (hC : kD.{u}) (S : akq 3 M) :
    aC7 S.metric S.connection := by
  obtain ⟨G, ⟨C⟩⟩ := S.zjk hC
  let E : bDC (G.flow.metric (-1)) S.metric 1 :=
    { map := Diffeomorph.refl (𝓡 3) M ∞
      inner_eq := by
        intro x v w
        simp [G.drH] }
  exact E.qiX (by norm_num)
    (G.flow.connection (-1)) S.connection (C.gKY (-1) (by norm_num))
end PoincareMT.akq
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.akq
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
theorem zfE (S : akq 3 M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p x : M,
      |S.potential x - S.potential p| ≤
        (S.bjD p + C * (S.metric.edist p x).toReal) *
          (S.metric.edist p x).toReal := by
  obtain ⟨C, hC, hbound⟩ := S.j3A
  refine ⟨C, hC, fun p x => ?_⟩
  by_cases hpx : p = x
  · subst x
    let := S.metric.toMetricSpace
    have heq : S.metric.edist p p = 0 := by change edist p p = 0; exact edist_self p
    simp [heq]
  have hL : 0 < (S.metric.edist p x).toReal := by
    let := S.metric.toMetricSpace
    change 0 < dist p x
    exact dist_pos.mpr hpx
  let L := (S.metric.edist p x).toReal
  obtain ⟨γ, hγ0, hγL, ow, oM, _⟩ :=
    S.metric.cGa S.complete p x hL
  change γ L = x at hγL
  let v := fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s 1
  let f := S.potential ∘ γ
  let d := deriv f
  have hf (s : ℝ) (hs : s ∈ Icc 0 L) : Qm ℝ 1 f s :=
    contMDiffAt_iff_contDiffAt.mp (((S.a65 _).of_le (by simp)).comp s
      (ow.contMDiffAt hs))
  have hd (s : ℝ) (hs : s ∈ Icc 0 L) : Qr d
      (S.connection.k8 S.potential (γ s) (v s) (v s)) s :=
    S.connection.dMC isOpen_univ
      S.a65.contMDiffOn ow hs (mem_univ _)
  have hunit (s : ℝ) (hs : s ∈ Icc 0 L) :
      S.metric.inner (γ s) (v s) (v s) = 1 := by
    let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
      ⟨S.metric.toRiemannianMetric⟩
    have hn : 0 ≤ S.metric.inner (γ s) (v s) (v s) := by
      change 0 ≤ inner ℝ (v s) (v s)
      exact real_inner_self_nonneg
    have aek := Real.sq_sqrt hn
    change (S.metric.cV (γ s) (v s)) ^ 2 = _ at aek
    rw [oM s hs] at aek
    norm_num at aek
    exact aek.symm
  have zfF (s : ℝ) (hs : s ∈ Icc 0 L) : |d s - d 0| ≤ C * L := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r hr => (hd r hr).hasDerivWithinAt)
      (fun r hr => by
        rw [Real.norm_eq_abs]
        simpa only [hunit r (Ico_subset_Icc_self hr), mul_one] using hbound (γ r) (v r))
      s hs
    simpa only [Real.norm_eq_abs, sub_zero] using
      h.trans (mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using hs.2) hC)
  have hd0 : |d 0| ≤ S.bjD p := by
    have hγd := (ow.contMDiffAt (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, hL.le⟩)).mdifferentiableAt
      (by simp : (1 : ℕ∞ω) ≠ 0)
    have hder : Qr f (mvfderiv (𝓡 3) S.potential (γ 0) (v 0)) 0 :=
      (((S.a65 _).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
        hγd.hasMFDerivAt).hasFDerivAt.hasDerivAt
    have h := S.connection.b4x S.potential (γ 0) (v 0)
    rw [oM 0 ⟨le_rfl, hL.le⟩, mul_one, ← hder.deriv, hγ0] at h
    exact h
  have cID (s : ℝ) (hs : s ∈ Icc 0 L) :
      |d s| ≤ S.bjD p + C * L := by
    have htri : |d s| ≤ |d s - d 0| + |d 0| := by
      simpa only [sub_add_cancel] using abs_add_le (d s - d 0) (d 0)
    linarith [zfF s hs]
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r hr => ((hf r hr).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt)
    (fun r hr => by simpa only [Real.norm_eq_abs] using cID r (Ico_subset_Icc_self hr))
    L (show L ∈ Icc 0 L from ⟨hL.le, le_rfl⟩)
  simpa only [Real.norm_eq_abs, sub_zero, f, Function.comp_apply, hγ0, hγL] using h
theorem zfG (S : akq 3 M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : M, 1 ≤ S.bjD p →
      ∀ r : ℝ, 0 ≤ r → ∀ x : M, (S.metric.edist p x).toReal ≤ r →
        |S.bYa p x| ≤ r + C * r ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := S.zfE
  refine ⟨C, hC, fun p hp r hr x hx => ?_⟩
  let d := (S.metric.edist p x).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have ha : 0 < S.bjD p := lt_of_lt_of_le zero_lt_one hp
  rw [bYa, abs_div, abs_of_pos ha]
  apply (div_le_iff₀ ha).mpr
  have h := hbound p x
  change |S.potential x - S.potential p| ≤ (S.bjD p + C * d) * d at h
  have hdr : d ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hd hx 2
  have hCdr := mul_le_mul_of_nonneg_left hdr hC
  have hadr := mul_le_mul_of_nonneg_left hx ha.le
  have hmul := mul_le_mul_of_nonneg_left hp (mul_nonneg hC (sq_nonneg r))
  nlinarith
end PoincareMT.akq
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
noncomputable section
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
private theorem zem (g : RiemannianMetric 3 M)
    (D : aO g) (c : ℝ) (hc : 0 < c) (x : M) :
    (asA g D c hc).iQ x =
      c⁻¹ * D.iQ x := by
  classical
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := (g.orthonormalBasis x).toBasis
  let G := Matrix.of (fun i j => g.inner x (b i) (b j))
  have hG : G = 1 := by
    ext i j
    exact (g.orthonormalBasis x).inner_eq_ite i j
  let D' := asA g D c hc
  obtain ⟨A, hA⟩ := D.ene x
  obtain ⟨A', hA'⟩ := D'.ene x
  rw [D'.eHI x b A' hA',
    D.eHI x b A hA]
  have acN : Matrix.of (fun i j => (ac3 g c hc).inner x (b i) (b j)) =
      c • G := rfl
  have hinv : (c • G)⁻¹ = c⁻¹ • G⁻¹ := by
    rw [hG]
    apply Matrix.inv_eq_right_inv
    simp [smul_smul, hc.ne']
  simp only [acN, cqX, hinv, Matrix.smul_apply, smul_eq_mul,
    D', c7x]
  have heq (i j : Fin 4 → Fin (Module.finrank ℝ (Qc (𝓡 3) x))) :
      (∏ r, c⁻¹ * G⁻¹ (i r) (j r)) *
          (c * D.jW x (b (i 0)) (b (i 1)) (b (i 2)) (b (i 3)) *
            (c * D.jW x (b (j 0)) (b (j 1)) (b (j 2)) (b (j 3)))) =
        (c⁻¹) ^ 2 * ((∏ r, G⁻¹ (i r) (j r)) *
          (D.jW x (b (i 0)) (b (i 1)) (b (i 2)) (b (i 3)) *
            D.jW x (b (j 0)) (b (j 1)) (b (j 2)) (b (j 3)))) := by
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  simp_rw [heq, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc.le)]
namespace bDC
variable {g h : RiemannianMetric 3 M} {c : ℝ}
theorem aPX (E : bDC g h c) (hc : 0 < c)
    (D : aO g) (D' : aO h) (x : M) :
    D'.iQ x = c⁻¹ * D.iQ (E.map x) := by
  rw [← zem g D c hc]
  exact D'.bj7
    (asA g D c hc) isOpen_univ
    E.map.contMDiff.contMDiffOn (fun y _ u v => E.inner_eq y u v) (mem_univ x)
theorem if0 (E : bDC g h c) (hc : 0 < c)
    (D : aO g) (D' : aO h)
    (hD : ∀ x, D.aaO x) (x : M) :
    D'.aaO x := by
  apply (D'.bOd
    (asA g D c hc) isOpen_univ
    E.map.contMDiff.contMDiffOn (fun y _ u v => E.inner_eq y u v) (mem_univ x)).mpr
  exact jL1 g D c hc _ (hD _)
variable [Qf M] [Qg M] [T3Space M]
theorem mmC (E : bDC g h c) (hc : 0 < c)
    (D : aO g) (D' : aO h) {κ : ℝ}
    (hκ : a9p g D κ) : a9p h D' κ := by
  refine ⟨hκ.1, fun p r hr hbound => ?_⟩
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hb : E.map '' h.ball p r = g.ball (E.map p) (r / Real.sqrt c) := by
    rw [RiemannianMetric.g6l h (ac3 g c hc)
      E.map (fun y u v => E.inner_eq y u v), d2v]
  have hbase := hκ.2 (E.map p) (r / Real.sqrt c) (div_pos hr hs) (by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := hb.symm ▸ hq
    have h := hbound y hy
    rw [E.aPX hc D D', abs_mul, abs_of_pos (inv_pos.mpr hc)] at h
    have hpow : (r / Real.sqrt c)⁻¹ ^ 2 = c * r⁻¹ ^ 2 := by
      rw [inv_div, div_pow, Real.sq_sqrt hc.le]
      simp only [div_eq_mul_inv, inv_pow]
    rw [hpow]
    calc
      |D.iQ (E.map y)| = c * (c⁻¹ * |D.iQ (E.map y)|) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      _ ≤ c * r⁻¹ ^ 2 := mul_le_mul_of_nonneg_left h hc.le)
  have hvol : m7 h (h.ball p r) =
      ENNReal.ofReal (Real.sqrt c) ^ 3 *
        m7 g (g.ball (E.map p) (r / Real.sqrt c)) := by
    simp only [auP]
    rw [RiemannianMetric.fEX h (ac3 g c hc)
      E.map (fun y u v => E.inner_eq y u v), d2v,
      djz, Measure.smul_apply, smul_eq_mul]
  rw [hvol]
  calc
    ENNReal.ofReal (κ * r ^ 3) = ENNReal.ofReal (Real.sqrt c) ^ 3 *
        ENNReal.ofReal (κ * (r / Real.sqrt c) ^ 3) := by
      rw [← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_mul (pow_nonneg hs.le _)]
      congr 1
      field_simp
    _ ≤ _ := by gcongr
end bDC
variable [Qf M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M]
namespace apL
variable {S : akq 3 M} (G : apL S)
def amX : bY 3 M (Iic 0) :=
  G.flow.translate (-1)
    (by rintro _ ⟨t, ht, rfl⟩; change t + -1 < 0; linarith [show t ≤ 0 from ht])
    ordConnected_Iic ⟨-1, by simp, 0, by simp, by norm_num⟩
theorem eze : G.amX.metric 0 = S.metric := by
  simpa only [amX, bY.translate, zero_add] using G.drH
theorem qie :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, t ≤ 0 → ∀ x : M,
      |(G.amX.connection t).iQ x| ≤ B := by
  obtain ⟨B, hB, hbound⟩ := S.a72
  refine ⟨B, hB, fun t ht x => ?_⟩
  have ht' : t + -1 < 0 := by linarith
  have hc : 0 < |t + -1| := abs_pos.mpr ht'.ne
  have hc1 : 1 ≤ |t + -1| := by rw [abs_of_neg ht']; linarith
  obtain ⟨E⟩ := G.ccu (t + -1) ht'
  change |(G.flow.connection (t + -1)).iQ x| ≤ B
  rw [E.aPX hc S.connection, abs_mul, abs_of_pos (inv_pos.mpr hc)]
  calc
    |t + -1|⁻¹ * |S.connection.iQ (E.map x)| ≤
        |t + -1|⁻¹ * B := mul_le_mul_of_nonneg_left (hbound _) (inv_nonneg.mpr hc.le)
    _ ≤ B := by
      have hinv : |t + -1|⁻¹ ≤ 1 := (inv_le_one₀ hc).mpr hc1
      nlinarith
def eXS : oz 3 M where
  flow := G.amX
  kappa := S.kappa
  aqS := S.aqS
  complete := by
    intro t ht
    obtain ⟨E⟩ := G.ccu (t + -1) (by linarith)
    exact E.aio (abs_pos.mpr (by linarith)) S.complete
  au2 := by
    intro t ht x
    obtain ⟨E⟩ := G.ccu (t + -1) (by linarith)
    exact E.if0 (abs_pos.mpr (by linarith))
      S.connection (G.flow.connection (t + -1)) S.cUe x
  a72 := by
    intro t ht
    obtain ⟨B, hB, hbound⟩ := G.qie
    exact ⟨B, hB, hbound t ht⟩
  a6N := by
    intro t ht
    obtain ⟨E⟩ := G.ccu (t + -1) (by linarith)
    obtain ⟨x, hx⟩ := S.a6N
    refine ⟨E.map.symm x, ?_⟩
    change (G.flow.connection (t + -1)).iQ (E.map.symm x) ≠ 0
    rw [E.aPX (abs_pos.mpr (by linarith)) S.connection,
      E.map.apply_symm_apply]
    exact mul_ne_zero (inv_ne_zero (abs_pos.mpr (by linarith)).ne') hx
  asd := by
    intro r₀ hr₀ t ht p r hr cru hbound
    obtain ⟨E⟩ := G.ccu (t + -1) (by linarith)
    have hκ := E.mmC (abs_pos.mpr (by linarith)) S.connection
      (G.flow.connection (t + -1)) S.dFW
    apply hκ.2 p r hr
    exact hbound t ⟨by nlinarith [sq_pos_of_pos hr], le_rfl⟩
end apL
end PoincareMT
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
noncomputable section
namespace PoincareMT.akq
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
theorem mmF
    (S : akq 3 M)
    (hD : S.connection.adt)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ
      (S.connection.gradient S.potential)) (t : ℝ) :
    Qr (fun s => S.connection.aF (γ s))
      (2 * S.connection.e4 (γ t)
        (S.connection.gradient S.potential (γ t))
        (S.connection.gradient S.potential (γ t))) t := by
  have hF := (S.connection.atH (γ t)).mdifferentiableAt
    (by simp)
  have hcomp := hF.hasMFDerivAt.comp t (hγ t)
  have hder := (hasMFDerivAt_iff_hasFDerivAt.mp hcomp).hasDerivAt
  change HasDerivAt (S.connection.aF ∘ γ)
    (mvfderiv (𝓡 3) S.connection.aF (γ t)
      ((1 : ℝ) • S.connection.gradient S.potential (γ t))) t at hder
  rw [one_smul, S.zd5 hD] at hder
  simpa only [Function.comp_def] using hder
theorem qid
    (S : akq 3 M)
    (hD : S.connection.adt)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ
      (S.connection.gradient S.potential))
    (m5 : ∀ x : M, ∀ v : Qc (𝓡 3) x,
      0 ≤ S.connection.e4 x v v) :
    Monotone (fun t => S.connection.aF (γ t)) := by
  have hdiff : ∀ t, Qp ℝ
      (fun s => S.connection.aF (γ s)) t := by
    intro t
    exact (S.mmF hD hγ t).differentiableAt
  apply monotone_of_deriv_nonneg hdiff
  intro t
  rw [(S.mmF hD hγ t).deriv]
  exact mul_nonneg (by norm_num) (m5 _ _)
theorem zej
    (S : akq 3 M) {a : ℝ}
    (ha : ∀ x : M, a ≤ S.potential x → 1 ≤
      S.metric.inner x (S.connection.gradient S.potential x)
        (S.connection.gradient S.potential x))
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ
      (S.connection.gradient S.potential)) :
    ∃ t : ℝ, t ≤ 0 ∧ S.potential (γ t) ≤ a := by
  have hd (t : ℝ) : Qr (S.potential ∘ γ)
      (S.metric.inner (γ t) (S.connection.gradient S.potential (γ t))
        (S.connection.gradient S.potential (γ t))) t := by
    have h := RiemannianMetric.kNK
      S.a65 hγ t
    rw [S.connection.aha]
    exact h
  by_contra h
  have habove (t : ℝ) (ht : t ≤ 0) : a < S.potential (γ t) := by
    by_contra hn
    exact h ⟨t, ht, le_of_not_gt hn⟩
  let t : ℝ := -(S.potential (γ 0) - a + 1)
  have ht : t ≤ 0 := by dsimp [t]; linarith [habove 0 le_rfl]
  have hdiff : Differentiable ℝ (S.potential ∘ γ) := fun s => (hd s).differentiableAt
  have hbound := (convex_Iic (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
    hdiff.continuous.continuousOn hdiff.differentiableOn
    (C := (1 : ℝ)) (fun s hs => by
      rw [(hd s).deriv]
      exact ha (γ s) (habove s (show s ∈ Iic (0 : ℝ) from interior_subset hs)).le)
    t ht 0 (by simp) ht
  dsimp only [Function.comp_def] at hbound
  dsimp [t] at hbound
  linarith [habove t ht]
theorem zek
    (S : akq 3 M)
    (hD : S.connection.adt)
    (hR : ∀ x : M, 0 < S.connection.aF x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : M, c ≤ S.connection.aF x := by
  obtain ⟨a, ha⟩ := S.j3K hD 1
  obtain ⟨p, hp⟩ := S.zel
  let b := max a (S.potential p)
  have lP : ({x : M | S.potential x ≤ b}).Nonempty :=
    ⟨p, show S.potential p ≤ max a (S.potential p) from le_max_right _ _⟩
  have hcont : Qn S.connection.aF :=
    (show ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S.connection.aF from
      S.connection.atH).continuous
  obtain ⟨q, hq, hmin⟩ := (S.mmA b).exists_isMinOn
    lP hcont.continuousOn
  refine ⟨S.connection.aF q, hR q, ?_⟩
  obtain ⟨C, hC, aze⟩ := S.j3A
  obtain ⟨Φ, h0, hΦ, -, -⟩ :=
    S.connection.mmi S.complete
      S.a65 hC aze
  intro x
  obtain ⟨t, ht, htx⟩ := S.zej
    (a := b) (fun y hy => (ha y ((le_max_left _ _).trans hy)).le) (hΦ x)
  have hmono := S.qid hD (hΦ x)
    (fun y v => (S.connection.aH9
      hD y (S.cUe y) v).1)
  have hx : S.connection.aF (Φ t x) ≤
      S.connection.aF (Φ 0 x) := hmono ht
  rw [h0 x] at hx
  exact (hmin htx).trans hx
end PoincareMT.akq
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Splitting
open RiemannianMetric
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M] [Qi M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem qjh
    (hC : kD.{u}) (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (hdim : ∀ t ∈ Icc a b, ∀ x,
      at3 (F.connection t) x = at3 (F.connection a) x)
    (t : ℝ) (ht : t ∈ Icc a b) (x : M) :
    bcv (F.connection t) x = bcv (F.connection a) x := by
  let : FiniteDimensional ℝ (Qc (𝓡 n) x) := by
    unfold TangentSpace
    infer_instance
  apply Submodule.eq_of_le_of_finrank_eq
    (lyf hC hab F hsec x ⟨le_rfl, hab.le⟩ ht ht.1)
  exact hdim t ht x
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bDC
open bY.Splitting
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g h : RiemannianMetric n M} {c : ℝ}
theorem e4 (E : bDC g h c) (hc : 0 < c)
    (D : aO g) (D' : aO h) (x : M)
    (u v : Qc (𝓡 n) x) :
    D'.e4 x u v = D.e4 (E.map x)
      (mfderiv (𝓡 n) (𝓡 n) E.map x u) (mfderiv (𝓡 n) (𝓡 n) E.map x v) := by
  rw [← dj1 g D c hc]
  exact D'.bgB (asA g D c hc)
    isOpen_univ E.map.contMDiff.contMDiffOn
    (fun y _ a b => E.inner_eq y a b) (mem_univ x) u v
theorem at3 (E : bDC g h c) (hc : 0 < c)
    (D : aO g) (D' : aO h) (x : M) :
    bY.Splitting.at3 D' x =
      bY.Splitting.at3 D (E.map x) := by
  let L := (E.map.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have mm1 (z : Qc (𝓡 n) x) :
      mfderiv (𝓡 n) (𝓡 n) E.map x z = L z := rfl
  have qja (z : Qc (𝓡 n) (E.map x)) :
      mfderiv (𝓡 n) (𝓡 n) E.map x (L.symm z) = z := by
    rw [mm1, L.apply_symm_apply]
  have hker : bcv D (E.map x) = (bcv D' x).map L.toLinearMap := by
    ext v
    rw [Submodule.mem_map_equiv, a9b, a9b]
    constructor
    · intro hv w
      have hrel := E.e4 hc D D' x (L.symm v) w
      rw [qja, mm1] at hrel
      rw [hrel]
      exact hv (L w)
    · intro hv w
      obtain ⟨z, rfl⟩ := L.surjective w
      have hz := hv z
      have hrel := E.e4 hc D D' x (L.symm v) z
      rw [qja, mm1] at hrel
      rw [← hrel]
      exact hz
  unfold bY.Splitting.at3
  rw [hker, LinearEquiv.finrank_map_eq]
end PoincareMT.bDC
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
def auR (D : aO g) :=
  {p : Qx (𝓡 n) M |
    g.inner p.proj p.snd p.snd = 1 ∧ ∀ w, D.e4 p.proj p.snd w = 0}
instance (D : aO g) : Qb (auR D) :=
  inferInstanceAs (Qb {p : Qx (𝓡 n) M |
    g.inner p.proj p.snd p.snd = 1 ∧ ∀ w, D.e4 p.proj p.snd w = 0})
def am7 (D : aO g) (p : auR D) : M := p.1.proj
theorem fW5 (D : aO g) :
    Qn (am7 D) :=
  (FiberBundle.continuous_proj (Qa ℝ (Fin n)) (Qc (𝓡 n))).comp
    continuous_subtype_val
theorem qi6 (D : aO g) (x : M)
    (hdim : at3 D x = 1) (v w : Qc (𝓡 n) x)
    (hv : ∀ z, D.e4 x v z = 0) (hw : ∀ z, D.e4 x w z = 0)
    (hvu : g.inner x v v = 1) (hwu : g.inner x w w = 1) :
    w = v ∨ w = -v := by
  let v' : bcv D x := ⟨v, (a9b D x v).mpr hv⟩
  have hv0 : v' ≠ 0 := by
    intro h
    have he : v = 0 := congrArg Subtype.val h
    simp only [he, map_zero] at hvu
    norm_num at hvu
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v' hv0).mp hdim
    ⟨w, (a9b D x w).mpr hw⟩
  have hc' : c • v = w := congrArg Subtype.val hc
  have hc2 : c * c = 1 := by
    rw [← hc'] at hwu
    simpa only [map_smul, smul_apply, smul_eq_mul, hvu, mul_one] using hwu
  have zhq : c = 1 ∨ c = -1 := by
    have : (c - 1) * (c + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases zhq with rfl | rfl
  · exact Or.inl (by simpa only [one_smul] using hc'.symm)
  · exact Or.inr (by simpa only [neg_one_smul] using hc'.symm)
abbrev fmQ := ({1, -1} : Set ℝ)
instance : Fintype fmQ := ((Set.finite_singleton (-1 : ℝ)).insert 1).fintype
instance : DiscreteTopology fmQ := inferInstance
def lWb
    (D : aO g) {U : Set M}
    (V : (y : M) → Qc (𝓡 n) y)
    (hV : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) U)
    (hdim : ∀ y ∈ U, at3 D y = 1)
    (hunit : ∀ y ∈ U, g.inner y (V y) (V y) = 1)
    (aag : ∀ y ∈ U, ∀ w, D.e4 y (V y) w = 0) :
    (am7 D ⁻¹' U) ≃ₜ U × fmQ := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let P := am7 D ⁻¹' U
  let q : P → ℝ := fun p => g.inner p.1.1.proj p.1.1.snd (V p.1.1.proj)
  have hpm (p : P) : p.1.1.snd = V p.1.1.proj ∨ p.1.1.snd = -V p.1.1.proj :=
    qi6 D _ (hdim _ p.2) _ _ (aag _ p.2) p.1.2.2
      (hunit _ p.2) p.1.2.1
  have hu (p : P) : g.inner p.1.1.proj (V p.1.1.proj) (V p.1.1.proj) = 1 :=
    hunit _ p.2
  have hq (p : P) : q p ∈ ({1, -1} : Set ℝ) := by
    change q p = 1 ∨ q p = -1
    rcases hpm p with h | h
    · exact Or.inl (by simp only [q, h, hu p])
    · exact Or.inr (by simp only [q, h, map_neg, neg_apply, hu p])
  let f : P → U × fmQ := fun p => ⟨⟨am7 D p.1, p.2⟩, ⟨q p, hq p⟩⟩
  let i : U × fmQ → P := fun z =>
    ⟨⟨⟨z.1.1, z.2.1 • V z.1.1⟩, by
      constructor
      · simp only [map_smul, smul_apply, smul_eq_mul, hunit _ z.1.2, mul_one]
        rcases z.2.2 with h | h
        · rw [h]; norm_num
        · rw [Set.mem_singleton_iff.mp h]; norm_num
      · intro w
        rw [← bS8, map_smul, LinearMap.smul_apply, bS8,
          aag _ z.1.2 w, smul_zero]⟩, z.1.2⟩
  refine
    { toFun := f
      invFun := i
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    change TotalSpace.mk _ (q p • V p.1.1.proj) = p.1.1
    have he : q p • V p.1.1.proj = p.1.1.snd := by
      rcases hpm p with h | h
      · simp only [q, h, hu p, one_smul]
      · simp only [q, h, map_neg, neg_apply, hu p, neg_one_smul]
    rw [he]
  · intro z
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change g.inner z.1.1 (z.2.1 • V z.1.1) (V z.1.1) = z.2.1
      simp only [map_smul, smul_apply, smul_eq_mul, hunit _ z.1.2, mul_one]
  · have hp : Qn (fun p : P => am7 D p.1) :=
      (fW5 D).comp continuous_subtype_val
    have hs : Qn (fun p : P => (V p.1.1.proj : Qx (𝓡 n) M)) :=
      hV.continuousOn.comp_continuous hp (fun p => p.2)
    have aVd : Qn q :=
      (continuous_subtype_val.comp continuous_subtype_val).inner_bundle hs
    exact (hp.subtype_mk _).prodMk (aVd.subtype_mk _)
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_prod_of_discrete_right.mpr
    intro s
    exact (hV.const_smul_section (a := s.1)).continuousOn.domRestrict
theorem qi7
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (hdim : ∀ y : M, at3 (F.connection b) y = 1) (x : M) :
    IsEvenlyCovered (am7 (F.connection b)) x fmQ := by
  obtain ⟨U, V, hU, hx, hV, hn⟩ :=
    pco hC hab F hsec hdim x
  exact ⟨inferInstance, U, hx, hU,
    hU.preimage (fW5 (F.connection b)),
    lWb (F.connection b) V hV (fun y _ => hdim y)
      (fun y hy => (hn y hy).1) (fun y hy => (hn y hy).2.1), fun _ => rfl⟩
theorem jKJ
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (hdim : ∀ y : M, at3 (F.connection b) y = 1) :
    IsCoveringMap (am7 (F.connection b)) :=
  fun x => (qi7
    hC hab F hsec hdim x).to_isEvenlyCovered_preimage
theorem pcp
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (hdim : ∀ y : M, at3 (F.connection b) y = 1) (x : M) :
    Nat.card (am7 (F.connection b) ⁻¹' {x}) = 2 := by
  rw [← Nat.card_congr (qi7
    hC hab F hsec hdim x).fiberHomeomorph.toEquiv]
  exact Set.ncard_pair (by norm_num : (1 : ℝ) ≠ -1)
def bGC (D : aO g) (p : auR D) : auR D :=
  ⟨⟨p.1.proj, -p.1.snd⟩, by
    constructor
    · simpa only [map_neg, neg_apply, neg_neg] using p.2.1
    · intro w
      rw [← bS8, map_neg, LinearMap.neg_apply, bS8,
        p.2.2 w, neg_zero]⟩
theorem iF3 (D : aO g) :
    Qn (bGC D) := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro p
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(fW5 D).continuousAt, ?_⟩
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) p.1.proj
  have hc := ((FiberBundle.continuousAt_totalSpace
    (Qa ℝ (Fin n)) (fun q : auR D => q.1) (x₀ := p)).mp
      continuous_subtype_val.continuousAt).2
  apply hc.neg.congr
  have iJ : ∀ᶠ q : auR D in 𝓝 p, q.1.proj ∈ e.baseSet :=
    (fW5 D).continuousAt.eventually
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))
  filter_upwards [iJ] with q hq
  change -(e q.1).2 = (e ⟨q.1.proj, -q.1.snd⟩).2
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hq,
    ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hq, map_neg]
theorem gC3 (D : aO g) :
    Function.Involutive (bGC D) := by
  intro p
  apply Subtype.ext
  simp only [bGC, neg_neg]
def pcq (D : aO g) : auR D ≃ₜ auR D where
  toFun := bGC D
  invFun := bGC D
  left_inv := gC3 D
  right_inv := gC3 D
  continuous_toFun := iF3 D
  continuous_invFun := iF3 D
theorem jKK (D : aO g)
    (p : auR D) : bGC D p ≠ p := by
  intro h
  have he : -p.1.snd = p.1.snd := TotalSpace.mk_inj.mp (congrArg Subtype.val h)
  have hv0 : p.1.snd = 0 := by
    have : (2 : ℝ) • p.1.snd = 0 := by
      rw [two_smul]
      nth_rw 1 [← he]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hu := p.2.1
  simp only [hv0, map_zero] at hu
  norm_num at hu
@[simp] theorem pcr (D : aO g)
    (p : auR D) :
    am7 D (bGC D p) = am7 D p := rfl
end PoincareMT.bY.Splitting
namespace PoincareMT.bY
end PoincareMT.bY
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.bY
variable {M : Type*} [Qb M] [Qf M] [Qg M]
  [T3Space M] [CompactSpace M] [Qt M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {J : Set ℝ}
theorem zkI (F : bY 2 M J)
    (hpos : ∀ s ∈ interior J, ∀ x, 0 < (F.connection s).aF x)
    {t : ℝ} (ht : t ∈ interior J) :
    Qr
      (fun s => ∫ x, (F.connection s).aF x *
        Real.log ((F.connection s).aF x) ∂(F.metric s).e6)
      ((∫ x, ((F.connection t).aF x) ^ 2 ∂(F.metric t).e6) -
        ∫ x, (F.metric t).inner x
          ((F.connection t).gradient (F.connection t).aF x)
          ((F.connection t).gradient (F.connection t).aF x) /
          (F.connection t).aF x ∂(F.metric t).e6) t := by
  let D := F.connection t
  let R := D.aF
  have hR : ∀ x, 0 < R x := hpos t ht
  have hu : ∀ s ∈ interior J, ∀ x : M,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => (F.connection p.1).aF p.2 *
          Real.log ((F.connection p.1).aF p.2)) (s, x) := by
    intro s hs x
    have h := F.mnf hs x
    exact h.mul (aO.gpY h (hpos s hs x))
  have hv (x : M) : Qr
      (fun s => (F.connection s).aF x *
        Real.log ((F.connection s).aF x))
      ((D.laplacian R x + R x ^ 2) * (Real.log (R x) + 1)) t := by
    have h := F.gDa ht x
    convert h.mul (h.log (hR x).ne') using 1 <;> try rfl
    change (D.laplacian R x + R x ^ 2) * (Real.log (R x) + 1) =
      (D.laplacian R x + R x ^ 2) * Real.log (R x) +
      R x * ((D.laplacian R x + R x ^ 2) / R x)
    field_simp [(hR x).ne']
  have h := F.mni ht hu hv
  have qjW : Integrable (D.laplacian R) (F.metric t).e6 :=
    (D.bBM D.atH).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have qjX : Integrable (fun x => Real.log (R x) * D.laplacian R x)
      (F.metric t).e6 :=
    ((D.qjY hR).mul
      (D.bBM D.atH)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have esf : Integrable (fun x => R x ^ 2) (F.metric t).e6 :=
    (D.ayr.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq : (∫ x, (D.laplacian R x + R x ^ 2) * (Real.log (R x) + 1) -
      R x * (R x * Real.log (R x)) ∂(F.metric t).e6) =
      (∫ x, R x ^ 2 ∂(F.metric t).e6) -
        ∫ x, (F.metric t).inner x (D.gradient R x) (D.gradient R x) / R x
          ∂(F.metric t).e6 := by
    calc
      _ = ∫ x, (Real.log (R x) * D.laplacian R x + D.laplacian R x) + R x ^ 2
          ∂(F.metric t).e6 := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = _ := by
        have zkV : Integrable (fun x => Real.log (R x) * D.laplacian R x +
            D.laplacian R x) (F.metric t).e6 := qjX.add qjW
        rw [integral_add zkV esf, integral_add qjX qjW,
          D.j4f D.atH,
          D.zkW hR]
        ring
  exact heq ▸ h
end PoincareMT.bY
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oz
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
theorem zj3 (K : oz 2 M)
    {τ : ℝ} (path : adA K.flow 0 0 τ) {C : ℝ} (hC : 0 < C) :
    ((K.flow.metric 0).edist (path.curve 0) (path.curve τ)).toReal ≤
      (ag4 K.flow 0 0 τ path.curve + 2 * C ^ 2 * Real.sqrt τ) / (2 * C) := by
  let g := K.flow.metric 0
  let : Bundle.RiemannianBundle (Qc (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply g.toReal_edist_endpoints_le_of_interior_bound path.ordered path.continuous
  intro a b ha hab hb
  have hsub : Icc a b ⊆ Ioo 0 τ :=
    fun s hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have oM := (g.qgB isOpen_Ioo path.regular).mono hsub
  have hd := g.eIb hab (path.regular.mono hsub) oM
  have hn : 0 ≤ ∫ s in a..b,
      g.cV (path.curve s) (jV (n := 2) path.curve s) :=
    intervalIntegral.integral_nonneg hab (fun _ _ => Real.sqrt_nonneg _)
  have hd' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  dsimp only [jV] at hn
  rw [ENNReal.toReal_ofReal hn] at hd'
  apply hd'.trans
  apply Poincare.Analysis.zj4 ha hab hb.le hC path.a1G
    (fun s hs => K.iCs path.curve hs.1) oM
  intro s hs
  have hss : 0 ≤ s := (hsub hs).1.le
  have hR := (K.flow.connection (0 - s)).ezb
    (path.curve s) (K.au2 (0 - s) (by linarith) (path.curve s))
  have hg := K.qgD (s := 0 - s) (t := 0) (by linarith) le_rfl
    (path.curve s) (jV (n := 2) path.curve s)
  have hnorm : 0 ≤ g.inner (path.curve s) (jV (n := 2) path.curve s)
      (jV (n := 2) path.curve s) :=
    show 0 ≤ inner ℝ (jV (n := 2) path.curve s)
      (jV (n := 2) path.curve s) from real_inner_self_nonneg
  change Real.sqrt s * (Real.sqrt (g.inner (path.curve s)
    (jV (n := 2) path.curve s) (jV (n := 2) path.curve s))) ^ 2 ≤ _
  rw [Real.sq_sqrt hnorm]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg s)
  change g.inner _ _ _ ≤ _
  linarith
theorem zj5 (K : oz 2 M)
    {τ : ℝ} (path : adA K.flow 0 0 τ) :
    ((K.flow.metric 0).edist (path.curve 0) (path.curve τ)).toReal ^ 2 /
      (2 * Real.sqrt τ) ≤ ag4 K.flow 0 0 τ path.curve := by
  let d := ((K.flow.metric 0).edist (path.curve 0) (path.curve τ)).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 path.ordered
  by_cases hd0 : d = 0
  · change d ^ 2 / (2 * Real.sqrt τ) ≤ _
    simpa only [hd0, zero_pow (by decide : 2 ≠ 0), zero_div] using
      K.j3s                        path.curve path.ordered.le
  have akF : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  let C := d / (2 * Real.sqrt τ)
  have hC : 0 < C := div_pos akF (by positivity)
  have hCd : C * (2 * Real.sqrt τ) = d := by dsimp [C]; field_simp
  have h := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp
    (K.zj3 path hC)
  change d * (2 * C) ≤ _ at h
  have hmid : C * d ≤ ag4 K.flow 0 0 τ path.curve := by nlinarith [hCd]
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt τ)).mpr
  change d ^ 2 ≤ _
  calc
    d ^ 2 = (C * d) * (2 * Real.sqrt τ) := by rw [← hCd]; ring
    _ ≤ ag4 K.flow 0 0 τ path.curve * (2 * Real.sqrt τ) :=
      mul_le_mul_of_nonneg_right hmid (by positivity)
theorem zj6 (K : oz 2 M)
    (p q : M) {τ : ℝ} (hτ : 0 < τ) :
    ((K.flow.metric 0).edist p q).toReal ^ 2 / (4 * τ) ≤ aat K.flow 0 p q τ := by
  rw [aat, dif_pos hτ]
  have hnonempty : Set.Nonempty {L : ℝ |
      ∃ path : adA K.flow 0 0 τ,
        path.curve 0 = p ∧ path.curve τ = q ∧ L = ag4 K.flow 0 0 τ path.curve} := by
    obtain ⟨path, hp, hq⟩ := K.mlV p q hτ
    exact ⟨_, path, hp, hq, rfl⟩
  have hbound : ((K.flow.metric 0).edist p q).toReal ^ 2 / (2 * Real.sqrt τ) ≤
      sInf {L : ℝ | ∃ path : adA K.flow 0 0 τ,
        path.curve 0 = p ∧ path.curve τ = q ∧ L = ag4 K.flow 0 0 τ path.curve} := by
    apply le_csInf hnonempty
    rintro L ⟨path, hp, hq, rfl⟩
    simpa only [hp, hq] using K.zj5 path
  have heq : ((K.flow.metric 0).edist p q).toReal ^ 2 / (4 * τ) =
      (((K.flow.metric 0).edist p q).toReal ^ 2 / (2 * Real.sqrt τ)) / (2 * Real.sqrt τ) := by
    rw [div_div]
    congr 1
    nlinarith [Real.sq_sqrt hτ.le]
  rw [heq]
  exact div_le_div_of_nonneg_right hbound (by positivity)
theorem zac (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ) (A : ℝ) :
    {q | aat K.flow 0 p q τ ≤ A} ⊆
      {q | (K.flow.metric 0).edist p q ≤ ENNReal.ofReal (Real.sqrt (4 * τ * A))} := by
  intro q hq
  have hsq := (div_le_iff₀ (by positivity : 0 < 4 * τ)).mp
    ((K.zj6 p q hτ).trans hq)
  have hd : ((K.flow.metric 0).edist p q).toReal ≤ Real.sqrt (4 * τ * A) :=
    Real.le_sqrt_of_sq_le (by simpa only [mul_comm A] using hsq)
  exact (ENNReal.ofReal_toReal ((K.flow.metric 0).edist_ne_top p q)).symm.le.trans
    (ENNReal.ofReal_le_ofReal hd)
end PoincareMT.oz
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {M : Type*} [Qb M] [T2Space M] [Qt M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
omit [T2Space M] [Qt M] [Qe (𝓡 2) ∞ M] in
theorem zlF
    {f : M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) f (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ t) :
    deriv (f ∘ γ) t = mvfderiv (𝓡 2) f (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) := by
  have hd := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp t hf hγ)
  rw [mfderiv_eq_fderiv] at hd
  change fderiv ℝ (f ∘ γ) t 1 = mvfderiv (𝓡 2) f (γ t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) at hd
  simpa only [fderiv_eq_smul_deriv, one_smul] using hd
theorem zlf (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qk (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {γ : ℝ → M} {ε C c : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (ow : g.og γ (Ioo (-ε) (1 + ε)))
    (oM : ∀ t ∈ Ioo (-ε) (1 + ε),
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = C)
    (hmin : g.edist (γ 0) (γ 1) = ENNReal.ofReal C)
    (aqb : D.gradient f (γ 0) = 0) (hR : D.aF (γ 0) ≠ 2 * lambda)
    (hc : c ∈ Ioo (0 : ℝ) 1) : deriv (f ∘ γ) c ≠ 0 := by
  have hfs := D.dGu hf adR
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have hF : Qq ℝ ∞ (f ∘ γ) (Ioo (-ε) (1 + ε)) := by
    intro t ht
    exact (contMDiffAt_iff_contDiffAt.mp ((hfs (γ t)).comp t
      (Conjugate.Realization.aVh ow ht))).contDiffWithinAt
  have hφ : Qq ℝ ∞ (deriv (f ∘ γ)) (Ioo (-ε) (1 + ε)) := by
    intro t ht
    exact (((hF.contDiffAt (isOpen_Ioo.mem_nhds ht)).fderiv_right (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  apply D.zlB hε hC ow oM hmin hφ
  · intro t ht
    exact (D.zlb hf adR isOpen_Ioo ow
      oM (by constructor <;> linarith [ht.1, ht.2])).deriv
  · rw [zlF ((hfs (γ 0)).mdifferentiableAt (by simp))
      ((ow.contMDiffAt h0).mdifferentiableAt (by simp)), ← D.aha, aqb]
    simp
  · rw [(D.j3H hf adR ow h0 (oM 0 h0)).deriv]
    apply mul_ne_zero
    · intro h
      apply hR
      linarith
    · exact pow_ne_zero 2 hC.ne'
  · exact hc
end PoincareMT.aO
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {M : Type*} [Qb M] [Qf M] [Qg M]
  [T3Space M] [Qt M] [CompactSpace M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem zlv (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (aaY : 0 < lambda)
    (hf : Qk (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (eaz : ∀ x, 0 ≤ D.aF x)
    {p z : M} (hp : D.gradient f p = 0) (hpz : f p < f z) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s t : ℝ, f p < s → t < f z → s ≤ t →
      ∀ H : ℝ → ℝ, Qn H →
        (∫ x in f ⁻¹' Icc s t, H (f x) ∂g.e6) =
          c * ∫ u in Icc s t, H u := by
  have hfs := D.dGu hf adR
  let q : ℝ → ℝ := fun t =>
    2 * lambda * (t - f p) - D.aF p * (Real.exp (t - f p) - 1)
  let r : ℝ → ℝ := fun t => D.aF p * Real.exp (t - f p)
  have hQ (x : M) : D.aiZ f x = q (f x) :=
    D.mnn hf adR hp x
  have hR (x : M) : D.aF x = r (f x) :=
    D.fql hf adR p x
  have hreg (x : M) (hx : f x ∈ Ioo (f p) (f z)) :
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x ≠ 0 := by
    intro hh
    exact D.zlw aaY hf adR hx.1 hx.2 (eaz x)
      ((g.dw2 f x).mpr hh)
  have hq (t : ℝ) (ht : t ∈ Ioo (f p) (f z)) : 0 < q t := by
    obtain ⟨x, hx⟩ := intermediate_value_univ p z hf.continuous (Ioo_subset_Icc_self ht)
    rw [← hx, ← hQ]
    exact Real.sqrt_pos.mp ((g.b8S f x).mpr
      (hreg x (by rwa [hx])))
  have hqd (t : ℝ) : Qr q (2 * lambda - r t) t := by
    have hu := (hasDerivAt_id t).sub_const (f p)
    convert (hu.const_mul (2 * lambda)).sub ((hu.exp.sub_const 1).const_mul
      (D.aF p)) using 1 <;> first | rfl | simp [r]
  have kZ : IsProperMap ((Ioo (f p) (f z)).restrictPreimage f) :=
    Poincare.kF2 hf.continuous _
      isCompact_univ (subset_univ _)
  obtain ⟨c, hc⟩ := D.zln hfs adR
    kZ hreg (fun x _ => hQ x) (fun x _ => hR x) hq (fun t _ => hqd t)
  have hm : (f p + f z) / 2 ∈ Ioo (f p) (f z) := by constructor <;> linarith
  refine ⟨c, ?_, ?_⟩
  · rw [← hc _ hm]
    exact div_nonneg (g.jeR hfs _) (Real.sqrt_nonneg _)
  · intro s t hps htz hst H hH
    have hsub : Icc s t ⊆ Ioo (f p) (f z) := by
      intro u hu
      constructor <;> linarith [hu.1, hu.2]
    exact D.zlj hfs
      (isClosed_Icc.preimage hf.continuous).isCompact
      (fun x hx => hreg x (hsub hx)) (fun x _ => hQ x)
      (fun u hu => hc u (hsub hu)) hH
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY.Splitting
theorem vLV
    {n : ℕ} {M : Type u} [Qb M] [T3Space M] [Qi M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (hC : kD.{u}) (hn : 1 ≤ n) {b : ℝ}
    (F : bY n M (Iic b))
    (hc : ∀ t ≤ b, mC (F.metric t))
    (hop : ∀ t ≤ b, ∀ x, (F.connection t).aaO x)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≤ b, ∀ x,
      (F.connection t).iQ x ≤ K)
    (f : M → ℝ) (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hu : RiemannianMetric.aJ6 (F.connection b) f)
    (hz : RiemannianMetric.aIC (F.connection b) f) :
    ∀ t ≤ b, (F.connection t).gradient f = (F.connection b).gradient f ∧
      RiemannianMetric.aJ6 (F.connection t) f ∧
      RiemannianMetric.aIC (F.connection t) f := by
  intro t ht
  have hab : t - 1 < b := by linarith
  have hsub : Icc (t - 1) b ⊆ Iic b := fun _ hs => hs.2
  let G := Poincare.Geometry.bY.ad8.asr F hsub ordConnected_Icc
    ⟨t - 1, left_mem_Icc.mpr hab.le, b, right_mem_Icc.mpr hab.le, hab.ne⟩
  obtain ⟨K, hK, hnorm⟩ := hbound
  exact lyg hC hn hab G
    (fun s hs => hc s hs.2) (fun s hs => hop s hs.2)
    ⟨K, hK, fun s hs => hnorm s hs.2⟩ f hf hu hz t ⟨by linarith, ht⟩
end PoincareMT.bY.Splitting
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT
theorem x8Q : eOr.{u} := by
  refine { pUk := ?_, transport := ?_ }
  · exact x8R
  · intro B G40 g₀ D W A K C hC T hT x H
    exact x8P D W (A.cAs T hT x) K C H B
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
theorem pId
    {lambda u theta epsilon : ℝ} (aaY : lambda ∈ Icc (0 : ℝ) 1)
    (hu : u ≤ 0) (lX : 0 < theta) (c : ℝ)
    (B : e8 → V →L[ℝ] V →L[ℝ] ℝ)
    (hB : akJ epsilon (fun z v w => B z v w))
    (m : ℕ) (z : e8)
    (hz : (ayO lambda c z).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ah1 u
        (awJ lambda c (fun z v w => B z v w)) m z ≤
      (1 + theta) * ah1 u (fun z v w => B z v w) m
        (ayO lambda c z) +
      (1 + theta⁻¹) * (lambda ^ 2 - 1) ^ 2 := by
  let p : V := (chartAt E₂ z.1 z.1, z.2)
  let T (j : ℕ) := abt u (chartAt E₂ z.1)
    (awJ lambda c (fun z v w => B z v w)) j p
  let D (j : ℕ) := abt u (chartAt E₂ z.1)
    (fun z v w => B z v w) j (aCj lambda c p)
  let W (j : ℕ) (a : Fin (2 + j) → Fin 3) :=
    (∏ i, aNf lambda (a i)) * D j a
  have hp : aCj lambda c p ∈
      (chartAt E₂ z.1).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    ⟨(chartAt E₂ z.1).map_source (mem_chart_source E₂ z.1), hz⟩
  have hbound (j : ℕ) :
      akP u (chartAt E₂ z.1) p (T j) ≤
        (1 + theta) * akP u (chartAt E₂ z.1)
          (aCj lambda c p) (D j) +
        (if j = 0 then (1 + theta⁻¹) * (lambda ^ 2 - 1) ^ 2 else 0) := by
    have htri := lXD (hu.trans_lt zero_lt_one)
      z.1 z.2 (T j) (W j) lX
    have hnorm : akP u (chartAt E₂ z.1) p (W j) ≤
        akP u (chartAt E₂ z.1)
          (aCj lambda c p) (D j) :=
      xwV aaY hu z.1 z.2 (D j)
    cases j with
    | zero =>
      have hdiff : (fun a => T 0 a - W 0 a) =
          c2Q (lambda ^ 2 - 1) (r := 2) := by
        funext a
        have h := lXB
          lambda c u B z.1 p a
        change T 0 a = W 0 a +
          (lambda ^ 2 - 1) * (if a 0 = 2 ∧ a 1 = 2 then (1 : ℝ) else 0) at h
        rw [h]
        simp only [c2Q, Fin.forall_fin_two]
        ring
      rw [hdiff, xwW
        (hu.trans_lt zero_lt_one).ne] at htri
      exact htri.trans (add_le_add
        (mul_le_mul_of_nonneg_left hnorm (by positivity)) le_rfl)
    | succ j =>
      have hdiff : (fun a => T (j + 1) a - W (j + 1) a) = fun _ => (0 : ℝ) := by
        funext a
        have h := pH1 lambda c
          (hu.trans_lt zero_lt_one) B z.1 ((chartAt E₂ z.1).open_target.prod isOpen_Ioo)
          (hB z.1) j p hp a
        change T (j + 1) a = W (j + 1) a at h
        exact sub_eq_zero.mpr h
      rw [hdiff] at htri
      have hzero : akP u (chartAt E₂ z.1) p
          (fun _ : Fin (2 + (j + 1)) → Fin 3 => (0 : ℝ)) = 0 := by
        simp [akP]
      change akP u (chartAt E₂ z.1) p (T (j + 1)) ≤
        (1 + theta) * akP u (chartAt E₂ z.1) p (W (j + 1)) +
          (1 + theta⁻¹) * akP u (chartAt E₂ z.1) p
            (fun _ : Fin (2 + (j + 1)) → Fin 3 => (0 : ℝ)) at htri
      rw [hzero, mul_zero, add_zero] at htri
      simp only [Nat.succ_ne_zero, if_false, add_zero]
      exact htri.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have hsum := Finset.sum_le_sum (s := Finset.range (m + 1)) (fun j _ => hbound j)
  change (∑ j ∈ Finset.range (m + 1),
      akP u (chartAt E₂ z.1) p (T j)) ≤
    (1 + theta) * (∑ j ∈ Finset.range (m + 1),
      akP u (chartAt E₂ z.1)
        (aCj lambda c p) (D j)) +
      (1 + theta⁻¹) * (lambda ^ 2 - 1) ^ 2
  apply hsum.trans_eq
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
end PoincareMT.Proofs.je
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
open bY.Splitting
theorem xoS
    {M : Type u} [Qb M] [T2Space M] [Qi M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    (yZ : ∀ t ∈ Icc a b,
      ∀ x, (F.connection t).aaO x)
    (aNB : ∃ x z, z ≠ 0 ∧ ∀ w, (F.connection b).e4 x z w = 0)
    (aBm : ∃ p, (F.connection b).iQ p ≠ 0)
    (hC : kD.{u}) :
    ∀ x, at3 (F.connection b) x = 1 := by
  have hsec : ∀ t ∈ Icc a b, (F.connection t).ahW :=
    fun t ht x => (F.connection t).aLF
      x (yZ t ht x)
  obtain ⟨x0, z, hz, hzr⟩ := aNB
  obtain ⟨p, hp⟩ := aBm
  have hpos : 0 < at3 (F.connection b) x0 := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨z, (a9b _ _ _).mpr hzr⟩,
      fun h => hz (congrArg Subtype.val h)⟩
  have oD (y z : M) : at3 (F.connection b) y =
      at3 (F.connection b) z :=
    eus hC hab F hsec
      (show b ∈ Ioc a b from ⟨hab, le_rfl⟩) y z
  have j4 := (F.connection b).gC2
    (hC.acO 3 M (F.metric b) (F.connection b)) p
    (yZ b (right_mem_Icc.mpr hab.le) p) hp
  intro x
  have hx0 := oD x x0
  have hxp := oD x p
  omega
end PoincareMT.je
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.alE.bnc.Cylinders
variable {F : kW.{u}} {W : al9 F}
  {C : l5.{u}} {origin scale : ℝ} {J : Set ℝ} {U : Set C.carrier}
  (e : rJ F C origin scale J U)
theorem ybb (A : c3g W)
    (s : ℝ) (hs : s ∈ J) (hsA : origin + s / scale ∈ A.interval)
    (t : ℝ) (ht : t ∈ J) (htA : origin + t / scale ∈ A.interval)
    (x : C.carrier) (hx : x ∈ U) (y : A.box.carrier.carrier)
    (hy : forward W (origin + s / scale) (A.box.forward _ hsA y) = e.forward s hs x) :
    forward W (origin + t / scale) (A.box.forward _ htA y) = e.forward t ht x := by
  rw [← A.aNd A.lower A.upper A.ordered
    (A.jXp.trans W.afN) (A.dD8.mono_right Ioc_subset_Icc_self)
    (origin + s / scale) (origin + t / scale) (A.adn hsA)
    (A.adn htA) hsA htA y, hy]
  exact e.aNd A.lower A.upper A.ordered
    (A.jXp.trans W.afN) (A.dD8.mono_right Ioc_subset_Icc_self)
    s hs t ht (A.adn hsA) (A.adn htA) x hx
theorem ybc (s : ℝ) (hs : s ∈ J)
    (hT : origin + s / scale ∈ F.lG)
    (hTW : origin + s / scale ∈ W.interval)
    [Nonempty (F.slice (origin + s / scale)).carrier]
    (A : dVg W hT hTW)
    (t : ℝ) (ht : t ∈ J) (htA : origin + t / scale ∈ A.interval)
    (x : C.carrier) (hx : x ∈ U) (y : (brq.carrier hT).carrier)
    (hy : forward W (origin + s / scale) (A.identify _ A.agF y) = e.forward s hs x) :
    forward W (origin + t / scale) (A.identify _ htA y) = e.forward t ht x := by
  let E := F.event (origin + s / scale) hT
  by_cases hpre : origin + t / scale < origin + s / scale
  · have iAo := A.eV9 ⟨htA, hpre⟩
    have ybd := e.aVR s hs hT t ht iAo x hx
    have hret := e.aY5 s hs hT t ht iAo x hx
    rw [A.pVt] at hy
    have jU : (E.abr ⟨origin + t / scale, iAo⟩).symm
        (e.forward t ht x) = y.val := by
      have heq := congrArg E.abT.inverse (hret.trans hy.symm)
      exact (E.abT.tA (interior_subset ybd)).symm.trans
        (heq.trans (E.abT.tA (interior_subset y.property)))
    rw [A.eV8 _ htA hpre]
    change E.abr ⟨origin + t / scale, iAo⟩ y.val = e.forward t ht x
    rw [← jU]
    exact (E.abr ⟨origin + t / scale, iAo⟩).apply_symm_apply _
  · by_cases hr : A.right ∈ W.interval
    · have pVH : origin + s / scale ∈ Icc (origin + s / scale) A.right :=
        ⟨le_rfl, A.dVh.le⟩
      have pVI : origin + t / scale ∈ Icc (origin + s / scale) A.right :=
        ⟨le_of_not_gt hpre, htA.2.2.le⟩
      rw [← A.pVC (origin + s / scale) A.right A.dVh
        ((A.iAl hr).trans W.afN) (A.jXm hr)
        (origin + s / scale) (origin + t / scale) pVH pVI A.agF htA y, hy]
      exact e.aNd (origin + s / scale) A.right A.dVh
        ((A.iAl hr).trans W.afN) (A.jXm hr)
        s hs t ht pVH pVI x hx
    · have lB : origin + t / scale = origin + s / scale := le_antisymm
        ((A.gJL.resolve_left hr) _ htA.1) (le_of_not_gt hpre)
      have hts : t = s := (div_left_inj' e.iO.ne').mp (add_left_cancel lB)
      subst t
      exact hy
theorem ybe
    (L : ∀ t, t ∈ F.lG → t ∈ W.interval →
      a6O 3 (F.slice t).carrier)
    (htime : ∀ s ∈ J, origin + s / scale ∈ W.interval) (s : ℝ) (hs : s ∈ J) :
    ∃ b : eye W, ∃ hb : origin + s / scale ∈ (ba2 W L b).interval,
      Function.Surjective ((ba2 W L b).forward _ hb) ∧
      ∀ t ht (htb : origin + t / scale ∈ (ba2 W L b).interval) x, x ∈ U →
        ∀ y, forward W (origin + s / scale) ((ba2 W L b).forward _ hb y) =
          e.forward s hs x →
        forward W (origin + t / scale) ((ba2 W L b).forward _ htb y) =
          e.forward t ht x := by
  classical
  by_cases hT : origin + s / scale ∈ F.lG
  · let q : {t // t ∈ F.lG ∩ W.interval} :=
      ⟨origin + s / scale, hT, htime s hs⟩
    let := W.cm9 _ (htime s hs)
    refine ⟨Sum.inr ⟨q⟩, (cTI W q).agF,
      (cTI W q).pVv _, ?_⟩
    intro t ht htb x hx y hy
    exact ybc e s hs hT (htime s hs) (cTI W q) t ht htb x hx y hy
  · let z : (slice W (origin + s / scale)).carrier :=
      Classical.choice ((aXf W _).mpr (htime s hs))
    obtain ⟨A, hA, hsA, _⟩ :=
      (Classical.choose_spec (jXi W)).2 _ (htime s hs) hT z
    refine ⟨Sum.inl ⟨⟨A, hA⟩⟩, hsA, A.pVJ _ hsA, ?_⟩
    intro t ht htb x hx y hy
    exact ybb e A s hs hsA t ht htb x hx y hy
end PoincareMT.alE.bnc.Cylinders
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.alE.bnc
variable {F : kW.{u}} (W : al9 F)
  (L : ∀ t, t ∈ F.lG → t ∈ W.interval →
    a6O 3 (F.slice t).carrier)
theorem yaq (i : eye W) (t : ℝ)
    (ht : t ∈ (ba2 W L i).interval) (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (s : ℝ) (hs : s ∈ (ba2 W L i).interval)
    (hs' : s ∈ Ico (F.event t hT).kQ t) (x : (ba2 W L i).carrier.carrier) :
    ((F.event t hT).abr ⟨s, hs'⟩).symm
      (forward W s ((ba2 W L i).forward s hs x)) ∈
        interior (F.event t hT).acu := by
  cases i with
  | inl a => exact (a.down.val.regular ht hT).elim
  | inr e =>
    let := W.cm9 e.down.val e.down.property.2
    have he := (cTI W e.down).jXh
      (L _ e.down.property.1 e.down.property.2) ht hT
    subst t
    change ((F.event e.down.val e.down.property.1).abr ⟨s, hs'⟩).symm
      (forward W s ((cTI W e.down).identify s hs x)) ∈ _
    rw [(cTI W e.down).eV8 s hs hs'.2]
    simp only [brq.pre, forward, Diffeomorph.symm_apply_apply]
    exact x.property
theorem yar (i : eye W) (t : ℝ)
    (ht : t ∈ (ba2 W L i).interval) (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (s : ℝ) (hs : s ∈ (ba2 W L i).interval)
    (hs' : s ∈ Ico (F.event t hT).kQ t) (x : (ba2 W L i).carrier.carrier) :
    (F.event t hT).abT.map
      (((F.event t hT).abr ⟨s, hs'⟩).symm
        (forward W s ((ba2 W L i).forward s hs x))) =
      forward W t ((ba2 W L i).forward t ht x) := by
  cases i with
  | inl a => exact (a.down.val.regular ht hT).elim
  | inr e =>
    let := W.cm9 e.down.val e.down.property.2
    have he := (cTI W e.down).jXh
      (L _ e.down.property.1 e.down.property.2) ht hT
    subst t
    change (F.event e.down.val e.down.property.1).abT.map
      (((F.event e.down.val e.down.property.1).abr ⟨s, hs'⟩).symm
        (forward W s ((cTI W e.down).identify s hs x))) =
      forward W e.down.val ((cTI W e.down).identify e.down.val ht x)
    rw [(cTI W e.down).eV8 s hs hs'.2]
    simp only [brq.pre, forward, Diffeomorph.symm_apply_apply]
    exact ((cTI W e.down).pVt x).symm
def realization : aG8 (generalized W L) F where
  afN := W.afN
  forward t _ := forward W t
  inverse := inverse W
  az5 t _ := az5 W t
  aa6 t _ := aa6 W t
  yF := yF W
  tA := tA W
  z7 := z7 W
  amg t _ := amg W t
  aNd := l7b W L
  bcA i t ht hT _ _ x :=
    ((ba2 W L i).forward t ht x).property.2 hT
  aVR := yaq W L
  aY5 := yar W L
end PoincareMT.alE.bnc
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem ybX {ι : Type*}
    (N : ι → d9 g) {K : Set M} (hK : Qj K)
    (hcenter : ∀ i, (N i).center ∈ K)
    {s : ℝ} (hs : 0 < s) (jg : ∀ i, s ≤ (N i).scale)
    (hdisjoint : Pairwise fun i j => Disjoint (N i).carrier (N j).carrier) :
    Finite ι := by
  classical
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qc (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  have hsep {i j : ι} (hij : i ≠ j) :
      ENNReal.ofReal (s / 4) ≤ edist (N i).center (N j).center := by
    have hNi := (N i).aDr (N i).center |>.mp
      (N i).aay
    have hNj := (N j).abQ (N j).aay
    have hinv : 1 ≤ (N i).epsilon⁻¹ := by
      apply (one_le_inv₀ (N i).epsilon_pos).mpr
      linarith [(N i).aiJ]
    have hmid : (N i).center ∈
        (N i).region (-(N i).epsilon⁻¹ / 2) ((N i).epsilon⁻¹ / 2) := by
      refine ⟨hNi.1, ?_, ?_⟩ <;> rw [hNi.2] <;> linarith
    have hout : (N j).center ∉ (N i).carrier :=
      fun hi => disjoint_left.mp (hdisjoint hij) hi hNj
    apply (ENNReal.ofReal_le_ofReal ?_).trans
      ((N i).l4V hmid hout)
    have hmul := mul_le_mul_of_nonneg_left hinv (N i).iO.le
    linarith [jg i]
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover
    (fun p : M => Metric.eball p (ENNReal.ofReal (s / 8)))
    (fun _ => Metric.isOpen_eball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨x, by simp [Metric.mem_eball, hs]⟩)
  have hfinite (p : M) :
      {i : ι | (N i).center ∈ Metric.eball p (ENNReal.ofReal (s / 8))}.Finite := by
    apply Set.Subsingleton.finite
    intro i hi j hj
    by_contra hij
    have hlt : edist (N i).center (N j).center < ENNReal.ofReal (s / 4) := by
      calc
        edist (N i).center (N j).center ≤
            edist (N i).center p + edist p (N j).center := edist_triangle _ _ _
        _ < ENNReal.ofReal (s / 8) + ENNReal.ofReal (s / 8) :=
          ENNReal.add_lt_add hi (by simpa only [mem_ofPred_eq, Metric.mem_eball,
            edist_comm] using hj)
        _ = ENNReal.ofReal (s / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    exact (not_lt_of_ge (hsep hij)) hlt
  apply Set.finite_univ_iff.mp
  apply (S.finite_toSet.biUnion fun p _ => hfinite p).subset
  intro i hi
  obtain ⟨p, hp, hc⟩ := mem_iUnion₂.mp (hS (hcenter i))
  exact mem_iUnion₂.mpr ⟨p, hp, hc⟩
end PoincareMT.d9
namespace PoincareMT.arM
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem ybG (Q : arM H)
    {ι : Type*} {epsilon q : ℝ} (hε : epsilon < 1 / 2) (hq : 0 < q)
    (N : ι → aIR Q.extension epsilon)
    (oW : ∀ i, Q.arD (N i).center = q)
    (hdisjoint : Pairwise fun i j => Disjoint (N i).carrier (N j).carrier) :
    Finite ι := by
  refine d9.ybX
    (fun i => (N i).atU hε) (Q.gIT q)
    ?_ (Real.rpow_pos_of_pos hq (-1 / 2 : ℝ)) ?_ hdisjoint
  · intro i
    change (Q.extension.extended.connection T).aF (N i).center ≤ q
    rw [← Q.bcI, oW i]
  · intro i
    change q ^ (-1 / 2 : ℝ) ≤ (N i).scale
    rw [(N i).bII, ← Q.bcI, oW i]
end PoincareMT.arM
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
theorem ygm (i : ι) (x y : (R i).output.carrier) :
    (bUi I R U hU hd hc).edist (blo I R U hU hd hc i x)
      (blo I R U hU hd hc i y) ≤ (R i).metric.edist x y := by
  have h := (R i).metric.bSm
    (bUi I R U hU hd hc)
    ((eWd I R U hU hd hc i).contMDiff.of_le (by simp))
    (C := 1) zero_lt_one (fun z v => by
      rw [gJX]
      simp) x y
  simpa using h
theorem ygn (i : ι) :
    (bUi I R U hU hd hc).ball
      (blo I R U hU hd hc i (R i).tip)
      ((I i).b9.scale * (g₀.s9.radius + 3)) ⊆
        blo I R U hU hd hc i ''
          ((R i).at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)) := by
  let e := cTN I R U hU hd hc i
  let r₀ := (I i).b9.scale * (g₀.s9.radius + 3)
  have hr₀ : 0 < r₀ := mul_pos (I i).b9.iO
    (by linarith [g₀.s9.radius_pos])
  have hcompact : Qj (closure ((R i).metric.ball (R i).tip r₀)) :=
    (R i).jYf.of_isClosed_subset isClosed_closure
      (closure_mono (R i).lTN)
  have hinv : ∀ y ∈ e.target, ContMDiffAt (𝓡 3) (𝓡 3) 1 e.symm y := by
    intro y hy
    exact ((l8N I R U hU hd hc i y hy).contMDiffAt
      (e.open_target.mem_nhds hy)).of_le (by simp)
  have hbound : ∀ y ∈ e '' closure ((R i).metric.ball (R i).tip r₀),
      ∀ v : Qc (𝓡 3) y,
      (R i).metric.cV (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y v) ≤
        1 * (bUi I R U hU hd hc).cV y v := by
    rintro y ⟨x, hx, rfl⟩ v
    have hm := ygo I R U hU hd hc i
      (e.map_source (mem_univ x)) v v
    dsimp [RiemannianMetric.cV]
    rw [hm, one_mul]
  intro y hy
  obtain ⟨r, hdr, cru⟩ := exists_between (ENNReal.toReal_lt_of_lt_ofReal hy)
  have hdist : y ∈ (bUi I R U hU hd hc).ball (e (R i).tip) r := by
    change (bUi I R U hU hd hc).edist
      (blo I R U hU hd hc i (R i).tip) y < ENNReal.ofReal r
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt (hy.trans_le le_top))]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hdr)).mpr hdr
  have hcover := (R i).metric.dcr
    (bUi I R U hU hd hc) e (R i).tip hr₀ (C := 1) zero_lt_one
    (by simpa using cru) hcompact (by simp [e]) hinv hbound hdist
  obtain ⟨x, hx, hxy⟩ := hcover
  refine ⟨x, (R i).lTN ?_, hxy⟩
  change (R i).metric.edist (R i).tip x < ENNReal.ofReal (1 * r) at hx
  exact hx.trans_le (ENNReal.ofReal_le_ofReal (by simpa using cru.le))
theorem ygp (i : ι) :
    blo I R U hU hd hc i ''
      closure ((R i).at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)) ⊆
        {y | (bUi I R U hU hd hc).edist
          (blo I R U hU hd hc i (R i).tip) y ≤
            ENNReal.ofReal ((I i).b9.scale * (g₀.s9.radius + 5))} := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : (R i).output.carrier → Type _) :=
    ⟨(R i).metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qc (𝓡 3) : (R i).output.carrier → Type _) :=
    ⟨⟨(R i).metric.inner, (R i).metric.toContinuousRiemannianMetric.continuous,
      fun _ _ _ => rfl⟩⟩
  let : EMetricSpace (R i).output.carrier :=
    EMetricSpace.ofRiemannianMetric (𝓡 3) (R i).output.carrier
  have hclosed : closure ((R i).at6 ''
      g₀.metric.ball 0 (g₀.s9.radius + 4)) ⊆
      {x | (R i).metric.edist (R i).tip x ≤
        ENNReal.ofReal ((I i).b9.scale * (g₀.s9.radius + 5))} := by
    apply closure_minimal
    · intro x hx
      have hb : (R i).metric.edist (R i).tip x <
          ENNReal.ofReal ((I i).b9.scale * (g₀.s9.radius + 5)) :=
        (R i).lTO hx
      exact hb.le
    · exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  rintro y ⟨x, hx, rfl⟩
  exact (ygm I R U hU hd hc i (R i).tip x).trans (hclosed hx)
end PoincareMT.alE.Terminal.Gluing
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Finite ι] {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
theorem ygs
    (hcompact : Qj (closure (U : Set S.carrier)))
    (fq : frontier (U : Set S.carrier) ⊆ ⋃ i, (I i).b9.lK)
    (abH : ∀ i, ((I i).aAn : Set S.carrier) ⊆ U)
    (kH : ∀ i, (U : Set S.carrier) ∩ (I i).b9.region (-1) 1 ⊆ (I i).aAn) :
    CompactSpace (vY I R U hU hd hc).carrier := by
  let rE : Set S.carrier := ⋃ i, (I i).b9.region (-1) 1
  let A : Set S.carrier := closure (U : Set S.carrier) \ rE
  have sW : IsOpen rE := isOpen_iUnion (fun i => (I i).b9.a5F (-1) 1)
  have hA : Qj A := hcompact.inter_right sW.isClosed_compl
  have hAU : A ⊆ U := by
    intro x hx
    by_contra hxu
    have cW : x ∈ frontier (U : Set S.carrier) :=
      ⟨hx.1, by simpa only [U.isOpen.interior_eq] using hxu⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (fq cW)
    exact hx.2 (mem_iUnion.mpr ⟨i, (I i).b9.ygt hi⟩)
  let A' : Set U := Subtype.val ⁻¹' A
  have hA' : Qj A' := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    hA (fun x hx => ⟨⟨x, hAU hx⟩, rfl⟩)
  let Q := (vY I R U hU hd hc).carrier
  let A₀ : Set Q := b2w I R U hU hd hc '' A'
  let B : ι → Set Q := fun i => blo I R U hU hd hc i ''
    ((R i).collapse '' (I i).b9.iAU ∪
      closure ((R i).at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)))
  have hA₀ : Qj A₀ := hA'.image (iAN I R U hU hd hc).continuous
  have hB (i : ι) : Qj (B i) :=
    ((R i).ygu.union (R i).jYf).image
      (dra I R U hU hd hc i).continuous
  have hbase (x : U) : b2w I R U hU hd hc x ∈ A₀ ∪ ⋃ i, B i := by
    by_cases hx : x.val ∈ rE
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      have hxneg : x.val ∈ (I i).aAn := kH i ⟨x.property, hxi⟩
      rw [eWe I R U hU hd hc i x hxneg]
      exact Or.inr (mem_iUnion.mpr ⟨i,
        mem_image_of_mem _ (Or.inl (mem_image_of_mem _
          ((I i).b9.ygv hxi)))⟩)
    · exact Or.inl ⟨x, ⟨subset_closure x.property, hx⟩, rfl⟩
  have hcover : (univ : Set Q) ⊆ A₀ ∪ ⋃ i, B i := by
    intro q _
    rcases jXZ I R U hU hd hc q with ⟨x, rfl⟩ | ⟨i, y, rfl⟩
    · exact hbase x
    · have hy : y ∈ (R i).collapse '' ((I i).aAn : Set S.carrier) ∪
          closure ((R i).at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)) := by
        exact Set.eq_univ_iff_forall.mp (R i).lTM y
      rcases hy with ⟨x, hx, rfl⟩ | hy
      · exact (eWe I R U hU hd hc i ⟨x, abH i hx⟩ hx) ▸
          hbase ⟨x, abH i hx⟩
      · exact Or.inr (mem_iUnion.mpr ⟨i, mem_image_of_mem _ (Or.inr hy)⟩)
  exact isCompact_univ_iff.mp
    ((hA₀.union (isCompact_iUnion hB)).of_isClosed_subset isClosed_univ hcover)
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
  (ach : Pairwise (fun i j => Disjoint (I i).b9.carrier (I j).b9.carrier))
  (hUn : ∀ i, (U : Set S.carrier) ∩ (I i).b9.carrier = (I i).aAn)
include ach hUn in
theorem yf3 (x : U) (v w : Qc (𝓡 3) x.val) :
    (bUi I R U hU hd hc).inner (aRt I R U hU hd hc x.val)
      (mfderiv (𝓡 3) (𝓡 3) (aRt I R U hU hd hc) x.val v)
      (mfderiv (𝓡 3) (𝓡 3) (aRt I R U hU hd hc) x.val w) = g.inner x.val v w := by
  let hv := Poincare.auM (𝓡 3) U x
  let e := hv.mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨a, ha⟩ := e.surjective v
  obtain ⟨b, hb⟩ := e.surjective w
  change mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → S.carrier) x a = v at ha
  change mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → S.carrier) x b = w at hb
  have heq : aRt I R U hU hd hc ∘ (Subtype.val : U → S.carrier) =
      b2w I R U hU hd hc :=
    funext (jYd I R U hU hd hc ach hUn)
  have hm := (jYe I R U hU hd hc ach hUn x.val
    (jYc I U none x.property)).mdifferentiableAt (by simp)
  have hder (z : Qc (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) (b2w I R U hU hd hc) x z =
        mfderiv (𝓡 3) (𝓡 3) (aRt I R U hU hd hc) x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → S.carrier) x z) := by
    rw [← heq]
    exact mfderiv_comp_apply x hm (hv.mdifferentiableAt (by simp)) z
  erw [← ha, ← hb, ← hder a, ← hder b,
    jYd I R U hU hd hc ach hUn x]
  exact l8v I R U hU hd hc x a b
include ach hUn in
theorem yf4 (i : ι) (x : S.carrier)
    (hx : x ∈ ((I i).aAn : Set S.carrier) ∪ (I i).b9.lK)
    (v w : Qc (𝓡 3) x) :
    (bUi I R U hU hd hc).inner (aRt I R U hU hd hc x)
      (mfderiv (𝓡 3) (𝓡 3) (aRt I R U hU hd hc) x v)
      (mfderiv (𝓡 3) (𝓡 3) (aRt I R U hU hd hc) x w) = g.inner x v w := by
  have hxC : x ∈ (I i).bMM := hx.elim
    (fun h => (I i).cvn h)
    (fun h => (I i).dFG h)
  have heq : aRt I R U hU hd hc =ᶠ[𝓝 x]
      blo I R U hU hd hc i ∘ (R i).collapse := by
    filter_upwards [(I i).bMM.isOpen.mem_nhds hxC] with y hy
    exact fZ6 I R U hU hd hc ach hUn i y hy
  have hdR := ((R i).cCe x hxC).contMDiffAt
    ((I i).bMM.isOpen.mem_nhds hxC)
  have hder (z : Qc (𝓡 3) x) := mfderiv_comp_apply x
    ((eWd I R U hU hd hc i _).mdifferentiableAt (by simp))
    (hdR.mdifferentiableAt (by simp)) z
  erw [heq.mfderiv_eq, hder v, hder w,
    fZ6 I R U hU hd hc ach hUn i x hxC,
    gJX]
  exact (R i).bTJ x hx v w
variable (cW : frontier (U : Set S.carrier) ⊆ ⋃ i, (I i).b9.lK)
include cW in
omit [Countable ι] in
theorem gJ5 :
    closure (U : Set S.carrier) ⊆ c3i I U := by
  intro x hx
  by_cases hxU : x ∈ U
  · exact jYc I U none hxU
  · have hxf : x ∈ frontier (U : Set S.carrier) := by
      rw [frontier, U.isOpen.interior_eq]
      exact ⟨hx, hxU⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (cW hxf)
    exact jYc I U (some i)
      ((I i).dFG hi)
def iAO : ak4 S (vY I R U hU hd hc)
    (closure (U : Set S.carrier))
    (aRt I R U hU hd hc '' closure (U : Set S.carrier)) where
  map := aRt I R U hU hd hc
  inverse := gJ4 I R U hU hd hc
  aoi := rfl
  axZ := by
    let : Nonempty S.carrier := hU.map Subtype.val
    exact (l8I I R U hU hd hc ach hUn).invFunOn_image
      (gJ5 I U cW)
  tA := fun _ hx => yfZ I R U hU hd hc ach hUn _
    (gJ5 I U cW hx)
  z7 := fun _ hy => pXV I R U hU hd hc _
    (image_mono (gJ5 I U cW) hy)
  agA := (iAT I R U hU hd hc ach hUn).mono
    (gJ5 I U cW)
  yF := (yf2 I R U hU hd hc ach hUn).mono
    (image_mono (gJ5 I U cW))
include ach hUn cW in
theorem l8J (x : S.carrier) (hx : x ∈ closure (U : Set S.carrier))
    (v w : Qc (𝓡 3) x) :
    (bUi I R U hU hd hc).inner (aRt I R U hU hd hc x)
      (mfderiv (𝓡 3) (𝓡 3) (aRt I R U hU hd hc) x v)
      (mfderiv (𝓡 3) (𝓡 3) (aRt I R U hU hd hc) x w) = g.inner x v w := by
  by_cases hxU : x ∈ U
  · exact yf3 I R U hU hd hc ach hUn ⟨x, hxU⟩ v w
  · have hxf : x ∈ frontier (U : Set S.carrier) := by
      rw [frontier, U.isOpen.interior_eq]
      exact ⟨hx, hxU⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (cW hxf)
    exact yf4 I R U hU hd hc ach hUn i x (Or.inr hi) v w
include ach hUn cW in
theorem yf5 (hcompact : Qj (closure (U : Set S.carrier))) :
    Qj (aRt I R U hU hd hc '' closure (U : Set S.carrier)) :=
  hcompact.image_of_continuousOn ((iAO I R U hU hd hc ach hUn cW).agA.continuousOn)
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
omit [Qf M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] in
theorem l8H (_R : aCQ g₀ I)
    (z : axX I.b9.epsilon) (hz : z.2.val < 0) :
    (I.b9.coordinate z).val ∈ I.aAn := by
  refine ⟨(I.b9.coordinate z).property, ?_⟩
  rw [I.b9.dD_left]
  exact ⟨z.2.property.1, hz⟩
theorem jYb (z : axX I.b9.epsilon) :
    R.cTM z ∈ closure (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)) ↔
      0 ≤ z.2.val := by
  constructor
  · intro hz
    by_contra hn
    have hneg := lt_of_not_ge hn
    rw [R.gJ1 z hneg] at hz
    have hout : R.collapse (I.b9.coordinate z) ∈
        (closure (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)))ᶜ :=
      R.dqp.symm ▸ mem_image_of_mem _ (R.l8H z hneg)
    exact hout hz
  · intro hz
    rw [R.fZ4 z hz]
    exact (R.drb.symm _).val.property
theorem yfV : Function.Injective R.cTM := by
  intro z w hzw
  by_cases hz : z.2.val < 0
  · have hw : w.2.val < 0 := by
      by_contra hn
      have hcap := (R.jYb w).mpr (le_of_not_gt hn)
      rw [← hzw] at hcap
      exact (not_le.mpr hz) ((R.jYb z).mp hcap)
    apply I.b9.coordinate.injective
    apply Subtype.ext
    apply R.b6U.injOn
      (I.cvn (R.l8H z hz))
      (I.cvn (R.l8H w hw))
    simpa only [R.gJ1 z hz, R.gJ1 w hw] using hzw
  · have hw : 0 ≤ w.2.val := by
      apply (R.jYb w).mp
      rw [← hzw]
      exact (R.jYb z).mpr (le_of_not_gt hz)
    have hcap : R.foH z (le_of_not_gt hz) = R.foH w hw := by
      apply R.drb.symm.injective
      apply Subtype.ext
      apply Subtype.ext
      simpa only [R.fZ4 z (le_of_not_gt hz),
        R.fZ4 w hw] using hzw
    simpa only [R.yfv] using
      congrArg R.foG hcap
theorem pXR (q : aZ × Ico (0 : ℝ) 1) :
    R.cTM (R.foG q) = (R.drb.symm q).val.val := by
  rw [R.fZ4 _
    (mul_nonneg (inv_nonneg.mpr I.b9.epsilon_pos.le) q.2.property.1),
    R.yfu]
theorem yfW : Function.Surjective
    (fun z => (⟨R.cTM z, R.pXJ z⟩ : {y : R.output.carrier // y ≠ R.tip})) := by
  intro y
  by_cases hy : y.val ∈ closure (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4))
  · let q := R.drb ⟨⟨y.val, hy⟩, y.property⟩
    refine ⟨R.foG q, Subtype.ext ?_⟩
    change R.cTM (R.foG q) = y.val
    rw [R.pXR]
    exact congrArg (fun z => z.val.val)
      (R.drb.symm_apply_apply ⟨⟨y.val, hy⟩, y.property⟩)
  · have hout : y.val ∈ R.collapse '' (I.aAn : Set M) := R.dqp ▸ hy
    obtain ⟨x, hx, hxy⟩ := hout
    let z := I.b9.coordinate.symm ⟨x, hx.1⟩
    have jU : (I.b9.coordinate z).val = x :=
      congrArg Subtype.val (I.b9.coordinate.apply_symm_apply ⟨x, hx.1⟩)
    have hz : z.2.val < 0 := by
      have h := I.b9.dD_left z
      rw [jU] at h
      rw [← show (I.b9.dD x).2 = z.2.val from congrArg Prod.snd h]
      exact hx.2.2
    refine ⟨z, Subtype.ext ?_⟩
    change R.cTM z = y.val
    rw [R.gJ1 z hz, jU]
    exact hxy
def edn : axX I.b9.epsilon ≃ {y : R.output.carrier // y ≠ R.tip} :=
  Equiv.ofBijective (fun z => ⟨R.cTM z, R.pXJ z⟩)
    ⟨fun _ _ h => R.yfV (congrArg Subtype.val h), R.yfW⟩
@[simp] theorem pXS (z : axX I.b9.epsilon) :
    (R.edn z).val = R.cTM z := rfl
theorem yfT (y : {y : R.output.carrier // y ≠ R.tip})
    (hy : y.val ∈ closure (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4))) :
    R.edn.symm y =
      R.foG (R.drb ⟨⟨y.val, hy⟩, y.property⟩) := by
  apply R.edn.injective
  rw [R.edn.apply_symm_apply]
  apply Subtype.ext
  rw [R.pXS, R.pXR]
  exact (congrArg (fun z => z.val.val)
    (R.drb.symm_apply_apply ⟨⟨y.val, hy⟩, y.property⟩)).symm
theorem pXQ (y : {y : R.output.carrier // y ≠ R.tip})
    (hy : y.val ∈ closure (R.collapse '' (I.aAn : Set M))) :
    (I.b9.coordinate (R.edn.symm y)).val = R.bm5 y.val := by
  obtain ⟨x, hx, hxy⟩ := R.l8z hy
  have hxN : x ∈ I.b9.carrier := hx.elim (fun h => h.1)
    (fun h => I.b9.abQ h)
  have hxc : x ∈ I.bMM := hx.elim
    (fun h => I.cvn h)
    (fun h => I.dFG h)
  have hx0 : (I.b9.dD x).2 ≤ 0 := hx.elim
    (fun h => h.2.2.le) (fun h => ((adY.b2a I.b9).mp h).2.le)
  let z := I.b9.coordinate.symm ⟨x, hxN⟩
  have jU : (I.b9.coordinate z).val = x :=
    congrArg Subtype.val (I.b9.coordinate.apply_symm_apply ⟨x, hxN⟩)
  have hz : z.2.val ≤ 0 := by
    have h := I.b9.dD_left z
    rw [jU] at h
    rw [← show (I.b9.dD x).2 = z.2.val from congrArg Prod.snd h]
    exact hx0
  have he : R.edn z = y := by
    apply Subtype.ext
    rw [R.pXS, R.l8C z hz, jU]
    exact hxy
  rw [← he, R.edn.symm_apply_apply, jU]
  change x = R.bm5 (R.cTM z)
  rw [R.l8C z hz, jU, R.b6U hxc]
end PoincareMT.aCQ
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.bpd
theorem pYl {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g) (t : ℝ) :
    aUJ D t ↔ b4s D t := by
  simp only [aUJ, dpS, b4s, mem_univ, forall_true_left]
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
theorem eV4 : T ∈ (flow I C R E hC hRP hB aBT hE).lG :=
  mem_insert _ _
theorem dVf (t : ℝ) (ht : T < t) :
    t ∉ (flow I C R E hC hRP hB aBT hE).lG := l8Z I t ht
theorem fot : ∃ d : ℝ, 0 < d ∧
    Ioo T (T + d) ⊆ (flow I C R E hC hRP hB aBT hE).vO ∧
    Disjoint (flow I C R E hC hRP hB aBT hE).lG (Ioo T (T + d)) := by
  have ahM : ∃ d : ℝ, 0 < d ∧
      Ioo T (T + d) ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B} := by
    by_cases hfinite : B = ⊤
    · refine ⟨1, by norm_num, fun t ht => ⟨(I.a6V.trans ht.1).le, ?_⟩⟩
      rw [hfinite]
      exact ENNReal.ofReal_lt_top
    · have hTB := (ENNReal.ofReal_lt_iff_lt_toReal I.a6V.le hfinite).mp hB
      refine ⟨B.toReal - T, sub_pos.mpr hTB, fun t ht => ?_⟩
      have ht0 : 0 ≤ t := (I.a6V.trans ht.1).le
      refine ⟨ht0, (ENNReal.ofReal_lt_iff_lt_toReal ht0 hfinite).mpr ?_⟩
      linarith [ht.2]
  obtain ⟨d, hd, hJ⟩ := ahM
  exact ⟨d, hd, hJ, disjoint_left.mpr (fun t ht hti => l8Z I t hti.1 ht)⟩
theorem amQ
    (ab5 : ∀ t, T ≤ t ∧ ENNReal.ofReal t < B → aUJ (R.connection t) t) :
    ai7 (flow I C R E hC hRP hB aBT hE) := by
  intro t ht
  have hcopy (p q : a11.bln.{u}) (hpq : p = q)
      (D : aO p.2) (hD : aUJ D t) :
      aUJ
        (a11.relabel (C := fun z => aO z.2) hpq D) t := by
    subst q
    exact hD
  change aUJ (ajG.connection F T C R t) t
  unfold ajG.connection
  by_cases h : t < T
  · rw [dif_pos h]
    exact hcopy ⟨F.slice t, F.metric t⟩ _ (ajG.bA9 F T C R h).symm
      (F.connection t) (I.amQ t (I.azJ ▸ (show t ∈ Ico 0 T from ⟨ht.1, h⟩)))
  · rw [dif_neg h]
    exact hcopy ⟨C, R.metric t⟩ _ (ajG.cnY F T C R (le_of_not_gt h)).symm
      (R.connection t) (ab5 t ⟨le_of_not_gt h, ht.2⟩)
theorem yhC
    (ab5 : ∀ t, T ≤ t ∧ ENNReal.ofReal t < B → b4s (R.connection t) t) :
    ai7 (flow I C R E hC hRP hB aBT hE) :=
  amQ I C R E hC hRP hB aBT hE
    (fun t ht => (pYl (R.connection t) t).mpr (ab5 t ht))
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
theorem wD7
    (g : ℝ → RiemannianMetric 3 A.carrier) (D : ∀ t, aO (g t))
    (g₀ : RiemannianMetric 3 A.carrier) {T : ℝ}
    (hlim : a6T A A g g₀ id univ T) (q : A.carrier) :
    ∃ U ∈ 𝓝 q, ∃ d > 0, ∃ L ≥ 0,
      ∀ t ∈ Ioo (T - d) T, ∀ x ∈ U, (D t).iQ x ≤ L := by
  let c := extChartAt (𝓡 3) q
  let p : c.target := ⟨c q, mem_extChartAt_target q⟩
  obtain ⟨r, hr, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds p.2)
  let K := Metric.closedBall p.1 r
  let l : Filter (ℝ × c.target) := (𝓝[<] T) ×ˢ 𝓝 p
  have jU : Tendsto (fun i : ℝ × c.target => i.2.1) l (𝓝[K] p.1) := by
    rw [nhdsWithin_eq_nhds.mpr (Metric.closedBall_mem_nhds _ hr)]
    exact continuous_subtype_val.continuousAt.tendsto.comp tendsto_snd
  obtain ⟨L, hL, hconv⟩ := wCM
    (fun i : ℝ × c.target => g i.1) (fun i => D i.1) g₀ q (fun i => i.2.1)
    (fun i => i.2.2) p.1 p.2 (fun k _ a b =>
      wCQ g g₀ hlim q (isCompact_closedBall p.1 r) hK
        (l := l) tendsto_fst (Metric.mem_closedBall_self hr.le) jU k a b)
  have hbound : ∀ᶠ i : ℝ × c.target in l,
      (D i.1).iQ (c.symm i.2.1) ≤ L + 1 := by
    have hlt : ∀ᶠ i : ℝ × c.target in l,
        (D i.1).iQ (c.symm i.2.1) < L + 1 :=
      hconv (Iio_mem_nhds (show L < L + 1 by linarith))
    exact hlt.mono fun _ hi => hi.le
  obtain ⟨pa, hpa, pb, hpb, ad7⟩ := eventually_prod_iff.mp hbound
  obtain ⟨s, hs, htime⟩ := (nhdsLT_basis T).mem_iff.mp hpa
  obtain ⟨V, hV, asj⟩ := (mem_nhds_subtype c.target p {y | pb y}).mp hpb
  let U := c.source ∩ c ⁻¹' (c.target ∩ V)
  have hU : U ∈ 𝓝 q := by
    apply inter_mem
    · exact (isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q)
    · have hc : ContinuousAt c q :=
        continuousAt_extChartAt (I := 𝓡 3) q
      exact hc (inter_mem ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds p.2) hV)
  refine ⟨U, hU, T - s, sub_pos.mpr hs, L + 1, by linarith, ?_⟩
  intro t ht x hx
  have hts : t ∈ Ioo s T := by constructor <;> linarith [ht.1, ht.2]
  have hb := ad7 (htime hts) (asj (show (⟨c x, hx.2.1⟩ : c.target) ∈
    Subtype.val ⁻¹' V from hx.2.2))
  simpa only [c.left_inv hx.1] using hb
theorem wD8
    (g : ℝ → RiemannianMetric 3 A.carrier) (D : ∀ t, aO (g t))
    (g₀ : RiemannianMetric 3 A.carrier) {T : ℝ}
    (hA : Qj (univ : Set A.carrier))
    (hlim : a6T A A g g₀ id univ T) :
    ∃ d > 0, ∃ L ≥ 0,
      ∀ t ∈ Ioo (T - d) T, ∀ x, (D t).iQ x ≤ L := by
  classical
  choose U hU d hd L hL hb using wD7 g D g₀ hlim
  obtain ⟨s, _, hcover⟩ := hA.elim_nhds_subcover U (fun x _ => hU x)
  have hfinite : ∀ s : Finset A.carrier,
      ∃ d₀ > 0, ∃ L₀ ≥ 0, ∀ x ∈ s, d₀ ≤ d x ∧ L x ≤ L₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, 0, le_rfl, by simp⟩
    | @insert x s hxs ih =>
      obtain ⟨d₀, hd₀, L₀, hL₀, hs⟩ := ih
      refine ⟨min d₀ (d x), lt_min hd₀ (hd x), max L₀ (L x),
        hL₀.trans (le_max_left _ _), ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
      · exact ⟨(min_le_left _ _).trans (hs y hy).1,
          (hs y hy).2.trans (le_max_left _ _)⟩
  obtain ⟨d₀, hd₀, L₀, hL₀, hs⟩ := hfinite s
  refine ⟨d₀, hd₀, L₀, hL₀, ?_⟩
  intro t ht x
  obtain ⟨q, hq, hx⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  exact (hb q t ⟨by linarith [(hs q hq).1, ht.1], ht.2⟩ x hx).trans (hs q hq).2
end PoincareMT.M51
namespace PoincareMT.a6T
theorem wA3
    (A B : l5.{u})
    (g : ℝ → RiemannianMetric 3 A.carrier) (D : ∀ t, aO (g t))
    (gT : RiemannianMetric 3 B.carrier)
    (f : Ql (𝓡 3) (𝓡 3) A.carrier B.carrier ∞)
    (T : ℝ) (hA : Qj (univ : Set A.carrier))
    (hlim : a6T A B g gT f univ T) :
    ∃ d > 0, ∃ L ≥ 0,
      ∀ t ∈ Ioo (T - d) T, ∀ x, (D t).iQ x ≤ L :=
  M51.wD8 g D
    (gT.atF f f.isLocalDiffeomorph) hA
    (M51.wD9 g gT f hlim)
end PoincareMT.a6T
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
variable {M N : Type u}
  [Qb M] [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T3Space M] [Qf M] [Qg M]
  [Qb N] [Qd (Qa ℝ (Fin 3)) N]
  [Qe (𝓡 3) ∞ N] [T3Space N] [Qf N] [Qg N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
  {e : Ql (𝓡 3) (𝓡 3) M N ∞}
noncomputable def aBD.boV {D' : aO h} {C : ℝ}
    (K : aBD h D' C) (he : ame g h e 1)
    (H : aI5 g h e 1) (D : aO g) :
    aBD g D C := by
  have hpair (x : M) (v w : Qc (𝓡 3) x)
      (hv : aO.afl g x v w) :
      aO.afl h (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) := by
    simpa only [aO.afl, he x v v, he x w w,
      he x v w, one_mul] using hv
  exact {
    an2 := K.an2
    basepoint := e.symm K.basepoint
    carrier := e ⁻¹' K.carrier
    arX := by
      rw [K.arX]
      exact M48.preimage_connectedComponent e.toHomeomorph K.basepoint
    compact := e.toHomeomorph.isCompact_preimage.mpr K.compact
    topology := by
      rcases K.topology with hQ | hQ
      · obtain ⟨Q⟩ := hQ
        exact Or.inl ⟨Q.boV e⟩
      · obtain ⟨Q⟩ := hQ
        exact Or.inr ⟨Q.boV e⟩
    bPk := by
      intro x hx v w hv
      have hbound := K.bPk (e x) hx _ _ (hpair x v w hv)
      simpa only [H.fbi D D', div_one] using hbound
    a6h := by
      intro x hx v w hv
      rw [H.fS4 D D']
      have hbound := K.a6h (e x) hx _ _ (hpair x v w hv)
      simpa only [H.fbi D D', div_one] using hbound
    bIJ := by
      rw [H.inY,
        H.maZ D D' K.carrier (fun r => r ^ (-1 / 2 : ℝ))]
      exact K.bIJ
    bvH := by
      rw [H.inY,
        H.maZ D D' K.carrier (fun r => r ^ (-1 / 2 : ℝ))]
      exact K.bvH }
omit [T3Space M] [Qf M] [Qg M]
  [T3Space N] [Qf N] [Qg N] in
theorem M48.ytd (he : ame g h e 1)
    {X : Type u} [Qb X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    (i : X → N) (hi : Qk (𝓡 3) (𝓡 3) ∞ i) :
    bax g (e.symm ∘ i) = bax h i := by
  let j := e.symm ∘ i
  have hj := e.symm.contMDiff.comp hi
  have hcomp : e ∘ j = i := by
    funext x
    exact e.apply_symm_apply _
  funext x v
  have hd : (mfderiv (𝓡 3) (𝓡 3) e (j x)).comp (mfderiv (𝓡 3) (𝓡 3) j x) =
      mfderiv (𝓡 3) (𝓡 3) i x := by
    rw [← mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _)
      (hj.mdifferentiable (by simp) _), hcomp]
  have hv (w : Qc (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) e (j x) (mfderiv (𝓡 3) (𝓡 3) j x w) =
        mfderiv (𝓡 3) (𝓡 3) i x w := congrArg (fun A => A w) hd
  have hm := he (j x) (mfderiv (𝓡 3) (𝓡 3) j x (v 0))
    (mfderiv (𝓡 3) (𝓡 3) j x (v 1))
  rw [hv, hv, one_mul] at hm
  dsimp only [j, Function.comp_apply] at hm
  rw [e.apply_symm_apply] at hm
  exact hm.symm
noncomputable def amn.boV {epsilon : ℝ}
    (K : amn h epsilon) (he : ame g h e 1) :
    amn g epsilon where
  epsilon_pos := K.epsilon_pos
  basepoint := e.symm K.basepoint
  carrier := e ⁻¹' K.carrier
  arX := by
    rw [K.arX]
    exact M48.preimage_connectedComponent e.toHomeomorph K.basepoint
  compact := e.toHomeomorph.isCompact_preimage.mpr K.compact
  model := K.model
  bSX := K.bSX
  ctt := K.ctt
  afY := K.afY
  aCP := K.aCP
  bPl := K.bPl
  forward := e.symm ∘ K.forward
  inverse := K.inverse ∘ e
  bPm := by
    rw [Set.range_comp, K.bPm]
    exact e.toHomeomorph.symm.image_eq_preimage_symm _
  az5 := e.symm.toHomeomorph.isOpenEmbedding.comp K.az5
  aa6 := e.symm.contMDiff.comp K.aa6
  yF := K.yF.comp e.contMDiff.contMDiffOn (fun _ hx => hx)
  tA := fun x => by
    dsimp only [Function.comp_apply]
    rw [e.apply_symm_apply]
    exact K.tA x
  z7 := fun x hx => by
    dsimp only [Function.comp_apply]
    rw [K.z7 hx, e.symm_apply_apply]
  scale := K.scale
  iO := K.iO
  aj0 := by
    rw [M48.ytd he K.forward K.aa6]
    exact K.aj0
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT
variable {M : Type u} {N : Type v}
  [Qb M] [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T3Space M] [Qf M] [Qg M]
  [Qb N] [Qd (Qa ℝ (Fin 3)) N]
  [Qe (𝓡 3) ∞ N] [T3Space N] [Qf N] [Qg N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
  {e : Ql (𝓡 3) (𝓡 3) M N ∞}
noncomputable def d9.boV (K : d9 h)
    (he : ame g h e 1) (H : aI5 g h e 1)
    (D : aO g) : d9 g := by
  let coordinate := e.symm ∘ K.cO
  let eU : (e ⁻¹' K.carrier) ≃ₜ K.carrier := e.toHomeomorph.sets rfl
  have apV : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate
      (univ ×ˢ Ioo (-K.epsilon⁻¹) K.epsilon⁻¹) :=
    e.symm.contMDiff.comp_contMDiffOn K.acz
  have hscalar : D.aF (e.symm K.center) = K.connection.aF K.center := by
    simpa using H.c18 D K.connection (e.symm K.center)
  have mK : es0 g K.epsilon K.scale coordinate := by
    constructor
    apply acF.congr (B' := fun z v w =>
      K.scale⁻¹ ^ 2 * oP h K.cO z v w) ?_
      K.aj0.close
    intro z hz v w
    have hdiff := (apV.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
    have hcomp : e ∘ coordinate = K.cO := by
      funext y
      exact e.apply_symm_apply _
    have hd : (mfderiv (𝓡 3) (𝓡 3) e (coordinate z)).comp
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) K.cO z := by
      rw [← mfderiv_comp z (e.contMDiff.mdifferentiable (by simp) _) hdiff, hcomp]
    have hv (v : aiK z) :
        mfderiv (𝓡 3) (𝓡 3) e (coordinate z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) K.cO z v :=
      congrArg (fun A => A v) hd
    have hm := he (coordinate z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z w)
    rw [hv v, hv w, one_mul] at hm
    dsimp only [coordinate, Function.comp_apply] at hm
    rw [e.apply_symm_apply] at hm
    exact congrArg (fun r : ℝ => K.scale⁻¹ ^ 2 * r) hm.symm
  exact {
    epsilon := K.epsilon
    epsilon_pos := K.epsilon_pos
    aiJ := K.aiJ
    scale := K.scale
    iO := K.iO
    center := e.symm K.center
    connection := D
    aiy := hscalar.symm ▸ K.aiy
    aye := by rw [hscalar]; exact K.aye
    carrier := e ⁻¹' K.carrier
    rO := K.rO.preimage e.continuous
    coordinate := K.coordinate.trans eU.symm
    cO := coordinate
    cO_eq := by
      intro z
      change e.symm (K.coordinate z) = e.symm (K.cO (z.1, z.2))
      rw [K.cO_eq]
    acz := apV
    dD := K.dD ∘ e
    aa3 := fun x hx => K.aa3 (e x) hx
    dD_left := by
      intro z
      change K.dD (e (e.symm (K.coordinate z))) = _
      rw [e.apply_symm_apply]
      exact K.dD_left z
    dD_right := by
      intro x hx
      apply Subtype.ext
      have hi := congrArg Subtype.val (K.dD_right (e x) hx)
      change e.symm ((K.coordinate _) : N) = x
      dsimp only [Function.comp_apply]
      rw [hi, e.symm_apply_apply]
    afX := K.afX.comp
      e.contMDiff.contMDiffOn (fun _ hx => hx)
    lK := e ⁻¹' K.lK
    amF := by
      ext x
      change (e x ∈ K.lK) ↔ x ∈ coordinate '' (univ ×ˢ {0})
      rw [K.amF]
      constructor
      · rintro ⟨z, hz, hzx⟩
        refine ⟨z, hz, ?_⟩
        dsimp only [coordinate, Function.comp_apply]
        rw [hzx, e.symm_apply_apply]
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (e.apply_symm_apply _).symm⟩
    aay := by
      change e (e.symm K.center) ∈ K.lK
      rw [e.apply_symm_apply]
      exact K.aay
    abQ := fun _ hx => K.abQ hx
    aj0 := mK }
theorem d9.pdN (K : d9 h)
    (he : ame g h e 1) (H : aI5 g h e 1)
    (D : aO g) (a b : ℝ) :
    (K.boV he H D).region a b = e ⁻¹' K.region a b := rfl
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.aC8
variable {F : kW.{u}} (E : aC8 F)
theorem ipK {s t : ℝ} (hs : s ∈ F.vO) (ht : t ∈ F.vO)
    {x : (F.slice s).carrier} {y : (F.slice t).carrier}
    (hst : s = t) (hxy : HEq x y) :
    HEq (E.identify s hs x) (E.identify t ht y) := by
  subst t
  exact heq_of_eq (congrArg (E.identify s hs) (eq_of_heq hxy))
theorem yr6 {s t : ℝ} (hs : s ∈ F.vO) (ht : t ∈ F.vO)
    {x : (E.extended.slice s).carrier} {y : (E.extended.slice t).carrier}
    (hst : s = t) (hxy : HEq x y) :
    HEq ((E.identify s hs).symm x) ((E.identify t ht).symm y) := by
  subst t
  exact heq_of_eq (congrArg (E.identify s hs).symm (eq_of_heq hxy))
theorem bkE (t : ℝ) (ht : t ∈ F.vO) :
    ame (F.metric t) (E.extended.metric t) (E.identify t ht) 1 := by
  intro x v w
  simpa only [one_mul] using E.amg t ht x v w
theorem fkW (t : ℝ) (ht : t ∈ F.vO) :
    ame (E.extended.metric t) (F.metric t) (E.identify t ht).symm 1 := by
  let e := E.identify t ht
  intro y v w
  have hcomp : e ∘ e.symm = id := by
    funext z
    exact e.apply_symm_apply z
  have hd := mfderiv_comp y (e.contMDiff.mdifferentiable (by simp) (e.symm y))
    (e.symm.contMDiff.mdifferentiable (by simp) y)
  rw [hcomp, mfderiv_id] at hd
  have hv (z : Qc (𝓡 3) y) :
      mfderiv (𝓡 3) (𝓡 3) e (e.symm y)
        (mfderiv (𝓡 3) (𝓡 3) e.symm y z) = z :=
    (congrArg (fun A => A z) hd).symm
  have he := E.amg t ht (e.symm y)
    (mfderiv (𝓡 3) (𝓡 3) e.symm y v) (mfderiv (𝓡 3) (𝓡 3) e.symm y w)
  change (E.extended.metric t).inner (e (e.symm y))
    (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y v))
    (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y w)) = _ at he
  rw [hv v, hv w, e.apply_symm_apply] at he
  simpa only [one_mul] using he.symm
theorem ctA (m13 : avd.{u} 3)
    (t : ℝ) (ht : t ∈ F.vO) :
    aI5 (F.metric t) (E.extended.metric t) (E.identify t ht) 1 :=
  m13.bkE _ _ _ _ _ 1 (by norm_num) (E.bkE t ht)
theorem maO (m13 : avd.{u} 3)
    (t : ℝ) (ht : t ∈ F.vO) :
    aI5 (E.extended.metric t) (F.metric t) (E.identify t ht).symm 1 :=
  m13.bkE _ _ _ _ _ 1 (by norm_num) (E.fkW t ht)
theorem yr7 (m13 : avd.{u} 3)
    (t : ℝ) (ht : t ∈ F.vO) (x : (F.slice t).carrier)
    (mo : auT F t x) :
    auT E.extended t (E.identify t ht x) := by
  let e := E.identify t ht
  have H : aI5 (E.extended.metric t) (F.metric t) e.symm 1 :=
    E.maO m13 t ht
  have he : ame (E.extended.metric t) (F.metric t) e.symm 1 :=
    E.fkW t ht
  intro y hy v w hpair
  have aZ5 : e.symm y ∈ connectedComponent x := by
    have h := e.symm.continuous.mapsTo_connectedComponent (e x) hy
    simpa only [e.symm_apply_apply] using h
  have ea2 : aO.afl (F.metric t) (e.symm y)
      (mfderiv (𝓡 3) (𝓡 3) e.symm y v) (mfderiv (𝓡 3) (𝓡 3) e.symm y w) := by
    simpa only [aO.afl, he y v v, he y w w,
      he y v w, one_mul] using hpair
  have h := mo (e.symm y) aZ5 _ _ ea2
  simpa only [H.fbi (E.extended.connection t) (F.connection t), div_one] using h
end PoincareMT.aC8
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
namespace btn
variable (P : btn.{u}) {F : kW.{u}} {T : ℝ}
  {L : aRq F T} (R : dFO L)
include P
theorem ysa (b : R.history.generalized.alS)
    (a c : ℝ) (hac : a < c) (hJ : Icc a c ⊆ F.vO)
    (hS : Disjoint F.lG (Ioc a c))
    (t s : ℝ) (ht : t ∈ Icc a c) (hs : s ∈ Icc a c)
    (htb : t ∈ (R.history.generalized.box b).interval)
    (hsb : s ∈ (R.history.generalized.box b).interval)
    (x : (R.history.generalized.box b).carrier.carrier) :
    ((R.history.generalized.box b).flow.connection s).aF x =
      ((F.am3 a c hac hJ hS).flow.connection s).aF
        (((F.am3 a c hac hJ hS).identify ⟨t, ht⟩).symm
          (R.history.history.forward t (ba0 _ b htb)
            ((R.history.generalized.box b).forward t htb x))) := by
  let B := F.am3 a c hac hJ hS
  rw [P.ysb R b s hsb x]
  rw [← R.history.history.aNd b a c hac hJ hS t s ht hs htb hsb x]
  exact B.jY5 ⟨s, hs⟩ (F.connection s) _
theorem ysc {J : Set ℝ} {r C : ℝ}
    (hJ : R.history.generalized.interval ⊆ J)
    (hderiv : l6F F J r C)
    (b : R.history.generalized.alS) (t : ℝ)
    (ht : t ∈ interior (R.history.generalized.box b).interval)
    (l7 : t ∉ F.lG)
    (x : (R.history.generalized.box b).carrier.carrier)
    (hQ : r⁻¹ ^ 2 ≤ ((R.history.generalized.box b).flow.connection t).aF x) :
    ∃ d, Qr
      (fun s => ((R.history.generalized.box b).flow.connection s).aF x) d t ∧
        |d| ≤ C * ((R.history.generalized.box b).flow.connection t).aF x ^ 2 := by
  let E := F.lG ∩ L.cvl.interval
  have hE : E.Finite := L.cvl.eTg
  have hnot : t ∉ E := fun h => l7 h.1
  have hnb : ((R.history.generalized.box b).interval \ E) ∈ 𝓝 t :=
    inter_mem (mem_interior_iff_mem_nhds.mp ht) (hE.isClosed.isOpen_compl.mem_nhds hnot)
  obtain ⟨a, c, htc, biR, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hnb
  have hti : t ∈ Ioo a c := Icc_mem_nhds_iff.mp biR
  have hac : a < c := hti.1.trans hti.2
  have agg : Icc a c ⊆ (R.history.generalized.box b).interval := fun s hs => (hsub hs).1
  have hdom : Icc a c ⊆ F.vO :=
    fun s hs => R.history.history.afN (ba0 _ b (agg hs))
  have hfree : Disjoint F.lG (Ioc a c) := by
    apply disjoint_left.mpr
    intro s hs hsc
    have hb := hsub ⟨hsc.1.le, hsc.2⟩
    apply hb.2
    exact ⟨hs, R.history.aPg ▸ ba0 _ b hb.1⟩
  let B := F.am3 a c hac hdom hfree
  let y := (B.identify ⟨t, htc⟩).symm
    (R.history.history.forward t (ba0 _ b (interior_subset ht))
      ((R.history.generalized.box b).forward t (interior_subset ht) x))
  have heq (s : ℝ) (hs : s ∈ Icc a c) :
      ((R.history.generalized.box b).flow.connection s).aF x =
        (B.flow.connection s).aF y :=
    P.ysa R b a c hac hdom hfree t s htc hs
      (interior_subset ht) (agg hs) x
  have ap3 : r⁻¹ ^ 2 ≤ (B.flow.connection t).aF y := by
    rw [← heq t htc]
    exact hQ
  obtain ⟨d, hd, hb⟩ := hderiv a c hac hdom hfree y t
    ⟨hJ (ba0 _ b (interior_subset ht)), hti⟩ ap3
  refine ⟨d, hd.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [biR] with s hs
    exact heq s hs
  · simpa only [heq t htc] using hb
theorem ysd {J : Set ℝ} {r C r' : ℝ}
    (hJ : R.history.generalized.interval ⊆ J)
    (hderiv : l6F F J r C)
    (aby : r⁻¹ ^ 2 < r'⁻¹ ^ 2)
    (b : R.history.generalized.alS) (t : ℝ)
    (ht : t ∈ (R.history.generalized.box b).interval)
    (x : (R.history.generalized.box b).carrier.carrier)
    (hQ : r'⁻¹ ^ 2 ≤ ((R.history.generalized.box b).flow.connection t).aF x) :
    ∃ d, Qv
      (fun s => ((R.history.generalized.box b).flow.connection s).aF x) d
      (R.history.generalized.box b).interval t ∧
        |d| ≤ C * ((R.history.generalized.box b).flow.connection t).aF x ^ 2 := by
  let E := F.lG ∩ L.cvl.interval
  apply M48.yse (E := E)
    (R.history.generalized.box b).flow.interval.convex
    (R.history.generalized.box b).flow.nontrivial L.cvl.eTg
    ((R.history.generalized.box b).flow.gws x)
    ?_ t ht (aby.trans_le hQ)
  intro s hs hqs
  apply P.ysc R hJ hderiv b s hs.1 _ x hqs.le
  intro ae3
  apply hs.2
  exact ⟨ae3, R.history.aPg ▸ ba0 _ b (interior_subset hs.1)⟩
end btn
theorem bfZ.ysf
    {S : afB.{u}} (A : bfZ S)
    (P : btn.{u}) {p : afC S.constants}
    {F : kW.{u}} {O : adG F}
    (hp : S.avL p) (old : apF p F O)
    {Q : cbO.{u} p} {N : bMu p Q}
    (controls : dcK p F O Q N)
    {L : aRq F O.H} (R : dFO L)
    (b : R.history.generalized.alS) (t : ℝ)
    (ht : t ∈ (R.history.generalized.box b).interval)
    (x : (R.history.generalized.box b).carrier.carrier)
    (hQ : (A.ch5 N.nO)⁻¹ ^ 2 ≤
      ((R.history.generalized.box b).flow.connection t).aF x) :
    ∃ d, Qv
      (fun s => ((R.history.generalized.box b).flow.connection s).aF x) d
      (R.history.generalized.box b).interval t ∧
        |d| ≤ S.aiz.awW *
          ((R.history.generalized.box b).flow.connection t).aF x ^ 2 := by
  apply P.ysd R _ (A.continuation hp old controls).ysg
    (A.p1n N.r_pos) b t ht x hQ
  intro s hs
  exact (show s ∈ L.cvl.interval from R.history.aPg ▸ hs)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.Proofs.wI
variable {M : Type*} [Qb M] [T3Space M] [Qf M] [Qg M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem ykB {x : M} (hx : x ∈ N.core) : x ∈ N.carrier := by
  rw [N.ar6] at hx
  have h := interior_subset hx
  rw [N.al8] at h
  exact h.1
theorem l9x {x : M} (hx : x ∈ N.core)
    {B : ℝ} (hB : N.aan ≤ B) :
    (∀ y ∈ g.ball x (N.ajj x),
      N.connection.aF y ≤ (N.ajj x)⁻¹ ^ 2) ∧
    (N.ajj x)⁻¹ ^ 2 ≤ B * N.connection.aF x := by
  have hq := N.aOC x hx
  have bDp := ykB N hx
  have apn : x ∈ g.ball x (N.ajj x) := by
    simpa [RiemannianMetric.ball, RiemannianMetric.edist,
      Manifold.riemannianEDist_self] using ENNReal.ofReal_pos.mpr hq
  obtain ⟨b, hb, hratio⟩ := N.aKj
  let f : {y : M // y ∈ g.ball x (N.ajj x)} → ℝ :=
    fun y => N.connection.aF y.val
  have hf (y : {y : M // y ∈ g.ball x (N.ajj x)}) :
      f y ≤ B * N.connection.aF x := by
    apply (hratio x bDp y (N.aZP x hx (subset_closure y.property))).trans
    exact mul_le_mul_of_nonneg_right (hb.le.trans hB) (N.ahx x bDp).le
  have hbounded : BddAbove (range f) := ⟨B * N.connection.aF x, by
    rintro _ ⟨y, rfl⟩
    exact hf y⟩
  have hnonempty : (range f).Nonempty := ⟨f ⟨x, apn⟩, mem_range_self _⟩
  constructor
  · intro y hy
    rw [← N.a28 x hx]
    exact le_csSup hbounded (mem_range.mpr ⟨⟨y, hy⟩, rfl⟩)
  · rw [← N.a28 x hx]
    exact csSup_le hnonempty (by rintro _ ⟨y, rfl⟩; exact hf y)
theorem ykC {x : M} (hx : x ∈ N.core)
    {B : ℝ} (hB : N.aan ≤ B) :
    ENNReal.ofReal (B⁻¹ * N.ajj x ^ 3) ≤
      m7 g (g.ball x (N.ajj x)) := by
  have am1 := N.axN.trans_le hB
  obtain ⟨b, hb, z9⟩ := N.bkV
  apply le_trans _ (z9 x hx)
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (((inv_le_inv₀ am1 N.axN).mpr hB).trans hb.le)
    (pow_nonneg (N.aOC x hx).le _)
theorem l1h {x : M} (hx : x ∈ N.core)
    {r : ℝ} (hr : 0 < r)
    (tW : r⁻¹ ^ 2 ≤ N.connection.aF x) : N.ajj x ≤ r := by
  have hq := N.aOC x hx
  have apn : x ∈ g.ball x (N.ajj x) := by
    simpa [RiemannianMetric.ball, RiemannianMetric.edist,
      Manifold.riemannianEDist_self] using ENNReal.ofReal_pos.mpr hq
  have hscalar := (l9x N hx (le_refl N.aan)).1 x apn
  have hi := (sq_le_sq₀ (inv_pos.mpr hr).le (inv_pos.mpr hq).le).mp (tW.trans hscalar)
  exact (inv_le_inv₀ hr hq).mp hi
theorem ykD {x : M} (hx : x ∈ N.core)
    {B s : ℝ} (hB1 : 1 ≤ B) (hB : N.aan ≤ B) (hs : 0 < s)
    (hscalar : N.connection.aF x ≤ 9 * s⁻¹ ^ 2) :
    s ≤ 3 * B * N.ajj x := by
  have hq := N.aOC x hx
  have am1 : 0 < B := zero_lt_one.trans_le hB1
  have hsup := (l9x N hx hB).2.trans
    (mul_le_mul_of_nonneg_left hscalar am1.le)
  have abK := mul_le_mul_of_nonneg_right hsup (sq_nonneg (s * N.ajj x))
  field_simp [hs.ne', hq.ne'] at abK
  have b9g : B ≤ B ^ 2 := by nlinarith
  have hsq := mul_le_mul_of_nonneg_right b9g (by positivity : 0 ≤ 9 * N.ajj x ^ 2)
  have hnonneg : 0 ≤ 3 * B * N.ajj x := by positivity
  nlinarith
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
open Set Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M04
end PoincareMT.M04
open PoincareMT.aaH
namespace PoincareMT.Proofs.wI
open PoincareMT.M04
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
structure l9z (F : bY n M J) where
  carrier : Type u
  topology : Qb carrier
  compact : CompactSpace carrier
  point : carrier → M
  ivF : Qn point
  left : (z : carrier) → Qc (𝓡 n) (point z)
  right : (z : carrier) → Qc (𝓡 n) (point z)
  independent : ∀ z, LinearIndependent ℝ ![left z, right z]
  complete : ∀ t m : ℝ,
    (∀ z, m * aj1 (F.metric t) (point z) (left z) (right z) ≤
      (F.connection t).jW (point z) (left z) (right z) (left z) (right z)) →
    ∀ y : M, ∀ a b : Qc (𝓡 n) y,
      m * aj1 (F.metric t) y a b ≤ (F.connection t).jW y a b a b
  ivG : ∀ U : Set M, ∀ t m : ℝ,
    (∀ z, point z ∈ U →
      m * aj1 (F.metric t) (point z) (left z) (right z) ≤
        (F.connection t).jW (point z) (left z) (right z) (left z) (right z)) →
    ∀ y ∈ U, ∀ a b : Qc (𝓡 n) y,
      m * aj1 (F.metric t) y a b ≤ (F.connection t).jW y a b a b
  gHh : Qu (fun p : ℝ × carrier =>
    (F.connection p.1).jW (point p.2) (left p.2) (right p.2)
      (left p.2) (right p.2) /
      aj1 (F.metric p.1) (point p.2) (left p.2) (right p.2)) (J ×ˢ univ)
attribute [instance] l9z.topology l9z.compact
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem iuY [CompactSpace M] (F : bY n M J) :
    Nonempty (l9z F) := by
  classical
  let E := Qa ℝ (Fin n)
  let e := fun c : M => trivializationAt E (Qc (𝓡 n) : M → Type _) c
  obtain ⟨s, K, hK, hKe, hcover⟩ := ljs (n := n) (M := M)
  let P := a7S n
  let C := (i : s) × (K i.1) × P
  let (c : M) : CompactSpace (K c) := isCompact_iff_compactSpace.mp (hK c)
  let : CompactSpace P := isCompact_iff_compactSpace.mp (d7C n)
  let : CompactSpace C := inferInstance
  let X : C → M := fun z => z.2.1.1
  let U : (z : C) → Qc (𝓡 n) (X z) :=
    fun z => (e z.1.1).symmL ℝ (X z) z.2.2.1.1
  let V : (z : C) → Qc (𝓡 n) (X z) :=
    fun z => (e z.1.1).symmL ℝ (X z) z.2.2.1.2
  have hX : Qn X := by
    apply continuous_sigma
    intro i
    exact continuous_subtype_val.comp continuous_fst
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
  refine ⟨{
    carrier := C
    topology := inferInstance
    compact := inferInstance
    point := X
    ivF := hX
    left := U
    right := V
    independent := hlin
    complete := ?_
    ivG := ?_
    gHh := ?_
  }⟩
  · intro t m h y a b
    have caS : y ∈ ⋃ c ∈ s, K c := hcover ▸ mem_univ y
    obtain ⟨c, hc, hyK⟩ := mem_iUnion₂.mp caS
    apply l2v (F.connection t) c y (hKe c hyK) m _ a b
    intro p hp
    exact h ⟨⟨c, hc⟩, ⟨⟨y, hyK⟩, ⟨p, hp⟩⟩⟩
  · intro S t m h y hy a b
    have caS : y ∈ ⋃ c ∈ s, K c := hcover ▸ mem_univ y
    obtain ⟨c, hc, hyK⟩ := mem_iUnion₂.mp caS
    apply l2v (F.connection t) c y (hKe c hyK) m _ a b
    intro p hp
    exact h ⟨⟨c, hc⟩, ⟨⟨y, hyK⟩, ⟨p, hp⟩⟩⟩ hy
  · let q : ℝ → C → ℝ := fun t z =>
      (F.connection t).jW (X z) (U z) (V z) (U z) (V z) /
        aj1 (F.metric t) (X z) (U z) (V z)
    have hqc : Qn (fun p : J × C => q p.1 p.2) := by
      let D := (i : s) × ((K i.1) × P) × J
      let d : C × J ≃ₜ D := Homeomorph.sigmaProdDistrib
      have h : Qn (fun z : D => q z.2.2 ⟨z.1, z.2.1⟩) := by
        apply continuous_sigma
        intro i
        have hp : Qn (fun p : ((K i.1) × P) × J =>
            (((p.2 : ℝ), (p.1.1 : M)), (p.1.2 : E × E))) := by fun_prop
        exact (fMS F i.1).comp_continuous hp
          (fun p => ⟨⟨p.2.2, hKe i.1 p.1.1.2⟩, p.1.2.2⟩)
      have hs : Qn (fun p : C × J => q p.2 p.1) := h.comp d.continuous
      exact hs.comp continuous_swap
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hmap : Qn (fun p : J ×ˢ (univ : Set C) =>
        ((⟨p.1.1, p.2.1⟩ : J), p.1.2)) := by fun_prop
    exact hqc.comp hmap
end PoincareMT.Proofs.wI
end
attribute [-instance] PoincareMT.Proofs.wI.l9z.compact PoincareMT.Proofs.wI.l9z.topology
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.M15
export PoincareMT.aDq.asS (fYn)
end PoincareMT.M15
namespace PoincareMT.Proofs.wI
structure eyo {F : kW.{u}} {O : adG F}
    {D : bcN F O} (H : ccb D) (auO l0 V : ℝ) where
  exponential : acB H.e9.geometry.toacL D.time
    ((H.e9.geometry.ag2 D.time).identification H.center).val
  tau : ℝ
  ai5 : 0 < tau
  pZh : tau ≤ auO
  pZi : (D.radius / 2) ^ 2 ≤ tau
  bhj : D.time - tau ∈ H.e9.history.generalized.interval
  stable : alT H.e9.geometry.toacL D.time tau
    ((H.e9.geometry.ag2 D.time).identification H.center).val exponential
  W : Set (H.e9.geometry.toacL.Horizontal
    ((H.e9.geometry.ag2 D.time).identification H.center).val)
  W_open : IsOpen W
  pZj : W ⊆ stable.carrier
  bmG : ∀ Z ∈ W, exponential.bmG Z (Real.sqrt tau) ≤ l0
  pZk : ENNReal.ofReal V ≤
    m7
      (H.e9.geometry.toacL.slices (D.time - tau)).abN
      (stable.ahe '' W)
noncomputable def eyo.configuration
    (P : aBn.{u}) {F : kW.{u}} {O : adG F}
    {D : bcN F O} {H : ccb D} {auO l0 V : ℝ}
    (Q : eyo H auO l0 V) :
    dBu H.e9.geometry.toacL D.time
      ((H.e9.geometry.ag2 D.time).identification H.center)
      Q.exponential auO l0 V (D.radius / 2) _ _
      (M15.fYn H.e9.geometry P.m13 H.center
        (half_pos D.radius_pos) H.cylinder H.afN H.based H.curvature) where
  caU := Q.tau
  fgg := Q.ai5
  fgi := Q.pZh
  fNv := Q.pZi
  bhj := Q.bhj
  dBv := H.dBv
  stable := Q.stable
  W := Q.W
  W_open := Q.W_open
  fgj := Q.pZj
  fNw := Q.bmG
  fgk := Q.pZk
theorem eyo.volume (P : aBn.{u})
    {K : agd} (p : afC K)
    {auO l0 V : ℝ} (U : bvJ.{u} 3 auO l0 V)
    {F : kW.{u}} {O : adG F}
    {D : bcN F O} {H : ccb D}
    (Q : eyo H auO l0 V) :
    ENNReal.ofReal (dFK p U * D.radius ^ 3) ≤
      m7 (F.metric D.time) ((F.metric D.time).ball D.center D.radius) := by
  have h := H.e9.pMb U P H.agF H.center
    (half_pos D.radius_pos) H.cylinder H.afN H.based H.curvature
    Q.exponential (Q.configuration P) rfl
  rw [H.bfG] at h
  exact (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (pZc p U)
      (pow_nonneg D.radius_pos.le 3))).trans h
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M10
export PoincareMT.abG (cS3)
end PoincareMT.M10
namespace PoincareMT.Proofs.wI
theorem bcN.l9t {F : kW.{u}}
    {O : adG F} (D : bcN F O)
    {y : (F.slice D.time).carrier} (hy : y ∈ (F.metric D.time).ball D.center D.radius) :
    (F.connection D.time).iQ y ≤ D.radius⁻¹ ^ 2 := by
  have hzero : (0 : ℝ) ∈ Icc (-D.radius ^ 2) 0 := ⟨by nlinarith [sq_nonneg D.radius], le_rfl⟩
  have h := D.curvature 0 hzero y hy
  have hp : (⟨D.time + 0 / 1, D.cylinder.forward 0 hzero y⟩ :
      (t : ℝ) × (F.slice t).carrier) = ⟨D.time, y⟩ :=
    Sigma.ext (by simp) (D.based hzero y hy)
  have hnorm := congrArg (fun p : (t : ℝ) × (F.slice t).carrier =>
    (F.connection p.1).iQ p.2) hp
  exact hnorm ▸ h
theorem bcN.pZl {F : kW.{u}}
    {O : adG F} (D : bcN F O) :
    (F.connection D.time).aF D.center ≤ 9 * D.radius⁻¹ ^ 2 := by
  have hcenter : D.center ∈ (F.metric D.time).ball D.center D.radius := by
    let : Bundle.RiemannianBundle (Qc (𝓡 3) : (F.slice D.time).carrier → Type _) :=
      ⟨(F.metric D.time).toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 3) D.center D.center < ENNReal.ofReal D.radius
    simpa only [Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr D.radius_pos
  have htrace := (le_abs_self _).trans
    (M10.cS3 (F.metric D.time) (F.connection D.time) D.center)
  norm_num only [Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num] at htrace
  exact htrace.trans (mul_le_mul_of_nonneg_left (D.l9t hcenter) (by norm_num))
theorem l1f
    {M : Type*} [Qb M] [Qf M] [Qg M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g) {s : ℝ} (hs : 0 < s)
    (hscalar : N.connection.aF N.center ≤ 9 * s⁻¹ ^ 2) :
    s ≤ 3 * N.scale := by
  have jg := N.iO
  have aC5 : N.scale⁻¹ ^ 2 = N.connection.aF N.center := by
    rw [N.aye, inv_pow,
      ← Real.rpow_mul_natCast N.aiy.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
  rw [← aC5] at hscalar
  have abK := mul_le_mul_of_nonneg_right hscalar (sq_nonneg (s * N.scale))
  field_simp [hs.ne', jg.ne'] at abK
  nlinarith
end PoincareMT.Proofs.wI
end
section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 1200000 in
theorem xe4 (g₀ : k5)
    (C q : ℝ) (hC : 0 ≤ C) {r : ℝ} (hr : 0 < r)
    {eta : ℝ} (jh : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ {M : Type u} [Qb M] [Qd E₃ M] [Qe (𝓡 3) ∞ M]
        {g : RiemannianMetric 3 M} (N : d9 g)
        (j8 : aoH g₀ < N.epsilon⁻¹) (cQ : N.epsilon < 1 / 200),
        N.epsilon ≤ delta →
      Nonempty (azy g₀
        (lTH g₀ (apN g₀ N.epsilon))
        (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r N.aiy
          (b6T N cQ) hr)
        (chF g₀ (cCd g₀ N)) N.scale eta) := by
  let R := eta⁻¹
  let t := auy g₀ R
  let m := ⌊eta⁻¹⌋₊
  have hR : 0 < R := inv_pos.mpr jh
  have ht : 0 < t := (bPU g₀ R).mpr hR
  let K : Set E₃ := Metric.closedBall 0 t
  let iuN : Set E₃ := Metric.closedBall 0 (2 * t + 1)
  have hK : Qj K := isCompact_closedBall _ _
  have xko : Qj iuN := isCompact_closedBall _ _
  obtain ⟨B0, hB0, xkp⟩ :=
    jOd g₀.metric g₀.connection hK m
  let rho := eta / (2 * (B0 + 1))
  have jD : 0 < rho := by dsimp [rho]; positivity
  have hbound : B0 * rho ^ 2 < eta ^ 2 := by
    dsimp [rho]
    rw [div_pow, ← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < (2 * (B0 + 1)) ^ 2)).mpr
    have hc : B0 < (2 * (B0 + 1)) ^ 2 := by nlinarith [sq_nonneg B0]
    nlinarith only [mul_lt_mul_of_pos_right hc (sq_pos_of_pos jh)]
  obtain ⟨a, ha1, ha2, xkq⟩ := xkr g₀ hK m
    (by linarith only [jD] : 0 < rho / 2)
  have ha : 0 < a := zero_lt_one.trans ha1
  let tolerance := rho / (2 * (2 : ℝ) ^ (m + 2))
  have a2B : 0 < tolerance := by dsimp [tolerance]; positivity
  obtain ⟨xks, hdN, enA⟩ :=
    xkg g₀ C q hr xko m a2B
  obtain ⟨cCh, hdI, himage⟩ := xkt C
    (xku g₀ ha1 hR)
  refine ⟨min xks cCh, lt_min hdN hdI, ?_⟩
  intro M _ _ _ g N j8 cQ hepsilon
  let L := apN g₀ N.epsilon
  let H := a0X g₀ N j8 C q (1 - 6 * N.epsilon) r N.aiy
    (b6T N cQ) hr
  let f := ddq g₀ L a
  let B := fun p => N.connection.aF N.center • H.c7 f p
  let F := fun p => N.connection.aF N.center •
    H.c7 (bcF g₀ L) p - g₀.metric.jd p
  obtain ⟨jSJ, xkv⟩ := enA N j8
    (hepsilon.trans (min_le_left _ _)) (b6T N cQ)
  have aMU := (himage N.epsilon N.epsilon_pos.le
    (hepsilon.trans (min_le_right _ _))).2
  have aB7 : ‖(2 * t + 1) • EuclideanSpace.basisFun (Fin 3) ℝ 0‖ = 2 * t + 1 := by
    rw [norm_smul, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one,
      mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have xkw : 2 * t + 1 < auy g₀ L := by
    have hv := jSJ (show (2 * t + 1) • EuclideanSpace.basisFun (Fin 3) ℝ 0 ∈ iuN by
      simpa only [iuN, Metric.mem_closedBall, dist_zero_right, aB7] using
        (le_refl (2 * t + 1)))
    simpa only [Metric.mem_ball, dist_zero_right, aB7] using hv
  have aSS : a * auy g₀ R ≤ auy g₀ L := by
    change a * t ≤ _
    nlinarith only [ha2, ht, xkw]
  let U : Set E₃ := Metric.ball 0 (t + 1 / 4)
  have hU : IsOpen U := Metric.isOpen_ball
  have hKU : K ⊆ U := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right]
    linarith only [hx]
  have pDZ (x : E₃) (hx : x ∈ U) : a • x ∈ iuN := by
    have hxn : ‖x‖ < t + 1 / 4 := by simpa only [U, Metric.mem_ball, dist_zero_right] using hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have hm := mul_lt_mul_of_pos_left hxn ha
    nlinarith only [hm, ha2, ht]
  have xkx : Qh (𝓡 3) (𝓡 3) ∞ f U :=
    (dEP g₀ L).comp
      ((contDiff_id.const_smul a).contMDiff.contMDiffOn)
      (fun x hx => jSJ (pDZ x hx))
  have aHj : Qq ℝ ∞ B U := by
    intro x hx
    exact ((H.aii
      ((xkx x hx).contMDiffAt (hU.mem_nhds hx))).const_smul
        (N.connection.aF N.center)).contDiffWithinAt
  have hF (x : E₃) (hx : x ∈ iuN) : Qm ℝ ∞ F x :=
    ((H.aii
      ((dEP g₀ L x (jSJ hx)).contMDiffAt
        (Metric.isOpen_ball.mem_nhds (jSJ hx)))).const_smul
          (N.connection.aF N.center)).sub
            (g₀.metric.afL x)
  have hD : Qw ℝ ∞ (eUJ g₀ a) :=
    (pD0 g₀).comp
      (f := fun x : E₃ => (a, x)) (contDiff_const.prodMk contDiff_id)
  have fHD : IsOpen (g₀.metric.ball 0 R) := by
    rw [bf2 g₀ hR]
    exact Metric.isOpen_ball
  have dqt : g₀.metric.ball 0 R ⊆ K := by
    rw [bf2 g₀ hR]
    exact Metric.ball_subset_closedBall
  have nQ (p : E₃) (hp : p ∈ g₀.metric.ball 0 R) (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (B - g₀.metric.jd) p‖ ≤ rho := by
    have hpK := dqt hp
    have hpa := pDZ p (hKU hpK)
    have heq : B - g₀.metric.jd =ᶠ[nhds p]
        fun x => a ^ 2 • F (a • x) + eUJ g₀ a x := by
      filter_upwards [fHD.mem_nhds hp] with x hx
      exact xke g₀ ha hR aSS H
        (N.connection.aF N.center) hx
    have abK : Qm ℝ ∞ (fun x => a ^ 2 • F (a • x)) p :=
      ((hF _ hpa).comp p (contDiffAt_id.const_smul a)).const_smul (a ^ 2)
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds,
      fun_iteratedFDeriv_add_apply (i := j) (abK.of_le (by exact_mod_cast le_top))
        (hD.contDiffAt.of_le (by exact_mod_cast le_top))]
    apply (norm_add_le _ _).trans
    have hb := xky ha ha2.le (hF _ hpa)
      a2B.le (xkv j hj _ hpa) hj
    have hc := xkq j hj p hpK
    have xkz : (2 : ℝ) ^ (m + 2) * tolerance = rho / 2 := by
      dsimp [tolerance]
      field_simp
    rw [xkz] at hb
    linarith only [hb, hc]
  have aam : 0 < (1 - 6 * N.epsilon) * Real.exp (-2 * C * N.epsilon) :=
    mul_pos (b6T N cQ) (Real.exp_pos _)
  refine ⟨{
    aIP := jh
    iO := N.iO
    map := f
    inverse := gG4 g₀ L a
    cuI := xkA g₀ (cCd g₀ N) a
    agA := pD1 g₀ ha hR aSS
    yF := (xkB g₀ L a).contMDiffOn
    gE3 := xkC g₀
      (cCd g₀ N) ha hR aSS H N.iO aam
      (fun y => (lU8 g₀ N j8 cQ hC q hr y).1)
      aMU.le
    tA := xkD g₀ ha hR aSS
    z7 := fun y _ => pD2 g₀ ha y
    eRy := xkE g₀ ha hR aSS H
    aX1 := ?_
  }⟩
  refine ⟨B0 * rho ^ 2, hbound, ?_⟩
  intro p hp
  have bb3 : (fun x v => N.scale⁻¹ ^ 2 * dcU H f x v) =
      (fun x v => B x (v 0) (v 1)) := by
    funext x v
    rw [lU7 N]
    rfl
  rw [bb3]
  exact xkp U hU hKU B aHj rho jD.le p (dqt hp)
    (fun j hj => nQ p hp j hj)
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped PoincareMT.dFs
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem xSK
    {J : Set ℝ} {L : akC.{u} J} {F : uO.{u}}
    {I : mO} {origin scale : ℝ} {U : Set L.rS.carrier}
    (e : abI F L.rS origin scale I.domain U)
    (hU : IsOpen U) (q : L.rS.carrier) (r : ℕ) (a b : Fin 3)
    (z : ℝ × Qa ℝ (Fin 3))
    (hz : z.1 ∈ I.domain ∧ z.2 ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm z.2 ∈ U) :
    iteratedFDeriv ℝ r (fun y => azQ e q a b (z.1, y)) z.2 =
      (iteratedFDerivWithin ℝ r (azQ e q a b)
        (I.domain ×ˢ (extChartAt (𝓡 3) q).target) z).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin 3))) := by
  apply jPg
    (pPz e hU q a b)
    (Proofs.M11.exE I)
    ((continuousOn_extChartAt_symm q).isOpen_inter_preimage
      (isOpen_extChartAt_target q) hU) inter_subset_left hz.1 hz.2
  exact WithTop.coe_le_coe.mpr le_top
set_option backward.isDefEq.respectTransparency false in
theorem pPy
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (q : G.limit.rS.carrier) (j r : ℕ)
    (K : Set (ℝ × Qa ℝ (Fin 3))) (hK : Qj K)
    (hdom : K ⊆ {z | z ∈ aXr G.limit q ∧
      (extChartAt (𝓡 3) q).symm z.2 ∈ G.exhaustion.space j})
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
      K ⊆ Icc (-G.exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target ∧
      ∀ a b : Fin 3, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ r
            (fun y => azQ (G.embedding k) q a b (z.1, y)) z.2 -
          iteratedFDeriv ℝ r
            (fun y => d5.ahT G.limit.carrier q
              (fun t x v w => (G.limit.flow.metric t).inner x v w) a b (z.1, y)) z.2‖ <
          epsilon := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := ℝ) (fun _ : Fin r =>
      ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin 3)))
  let fYS : mO := ⟨J, G.limit.flow.interval, G.limit.flow.nontrivial⟩
  have hJ := Proofs.M11.exE fYS
  have hcoeff := l3a
    G.limit.flow.smooth (isOpen_extChartAt_target q)
    (contMDiffOn_extChartAt_symm (n := ∞) q)
    (contDiff_id : Qw ℝ ∞ (fun t : ℝ => t)) (fun _ ht => ht)
  have aZq (a b : Fin 3) : Qq ℝ ∞
      (d5.ahT G.limit.carrier q
        (fun t x v w => (G.limit.flow.metric t).inner x v w) a b)
      (aXr G.limit q) :=
    (hcoeff.clm_apply (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ a))).clm_apply
      (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ b))
  obtain ⟨N, hjN, hN⟩ := G.aWC q j r K hK hdom epsilon hepsilon
  refine ⟨N, hjN, fun k hk => ⟨(hN k hk).1, fun a b z hz => ?_⟩⟩
  have hzk := (hN k hk).1 hz
  have hzl := (hdom hz).1
  let Itime : mO := {
    domain := Icc (-G.exhaustion.time k) 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨-G.exhaustion.time k,
      ⟨le_rfl, neg_nonpos.mpr (G.exhaustion.af7 k).le⟩,
      0, ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩,
      (neg_lt_zero.mpr (G.exhaustion.af7 k)).ne⟩ }
  let Dk := iteratedFDerivWithin ℝ r (azQ (G.embedding k) q a b)
    (Icc (-G.exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target) z
  let D0 := iteratedFDerivWithin ℝ r
    (d5.ahT G.limit.carrier q
      (fun t x v w => (G.limit.flow.metric t).inner x v w) a b)
    (aXr G.limit q) z
  have hsource : iteratedFDeriv ℝ r
      (fun y => azQ (G.embedding k) q a b (z.1, y)) z.2 = P Dk :=
    xSK (I := Itime) (G.embedding k)
      (G.exhaustion.ak0 k) q r a b z
      ⟨hzk.1, hzk.2, G.exhaustion.avu (hjN.trans hk) (hdom hz).2⟩
  have abE : iteratedFDeriv ℝ r
      (fun y => d5.ahT G.limit.carrier q
        (fun t x v w => (G.limit.flow.metric t).inner x v w) a b (z.1, y)) z.2 = P D0 :=
    flM (aZq a b) hJ
      (isOpen_extChartAt_target q) hzl.1 hzl.2 (WithTop.coe_le_coe.mpr le_top)
  rw [hsource, abE, ← map_sub]
  exact ((Dk - D0).norm_compContinuous_linearIsometry_le
    (fun _ : Fin r => LinearIsometry.inr ℝ ℝ (Qa ℝ (Fin 3)))).trans_lt
      ((hN k hk).2 a b z hz)
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
theorem dFt
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J)
    {K : Set G.limit.rS.carrier} (hK : Qj K) :
    ∃ j, K ⊆ G.exhaustion.space j :=
  hK.elim_directed_cover G.exhaustion.space G.exhaustion.ak0
    (fun x _ => G.exhaustion.bDj.symm ▸ mem_univ x)
    G.exhaustion.avu.directed_le
theorem pPb
    {F : uO.{u}} {T accuracy : ℝ}
    {E : awo F T} (horn : apt E accuracy) :
    IsPreconnected horn.carrier := by
  let : Qi aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  let : Qi (Ico (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ico (by norm_num : (0 : ℝ) < 1))
  let : Qi horn.carrier :=
    horn.coordinate.surjective.connectedSpace horn.coordinate.continuous
  simpa only [image_univ, Subtype.range_val] using
    (isPreconnected_univ : IsPreconnected (univ : Set horn.carrier)).image
      (Subtype.val : horn.carrier → (E.extended.slice T).carrier)
      continuous_subtype_val.continuousOn
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
variable {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qd (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qe (𝓡 3) ∞ (M k)] [∀ k, Qf (M k)]
  [∀ k, Qg (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
  [∀ k, SecondCountableTopology (M k)]
  {F : ℕ → uO.{u}} {T : ℕ → ℝ}
  (H : ∀ k, zX (F k) (T k) (M k))
  (Q : ∀ k, arM (H k))
  (x : ∀ k, ((Q k).extension.extended.slice (T k)).carrier)
  (hpos : ∀ k, 0 < ((Q k).extension.extended.connection (T k)).aF (x k))
  (hdiv : Tendsto (fun k =>
    ((Q k).extension.extended.connection (T k)).aF (x k)) atTop atTop)
theorem xXw
    (jo : kD.{u}) {B : ℝ}
    (hB : ∀ k, (H k).awW = B)
    (aix : ∀ k, (H k).r₀⁻¹ ^ 2 <
      4 * (a10 H Q x hpos hdiv).scale k)
    (k : ℕ) (t : ℝ) (ht : t ∈ (Q k).extension.extended.interval)
    (y : ((Q k).extension.extended.slice t).carrier)
    (hy : 4 * (a10 H Q x hpos hdiv).scale k ≤
      ((Q k).extension.extended.connection t).aF y)
    (v : Qc (𝓡 3) y)
    (hv : ((Q k).extension.extended.metric t).inner y v v = 1) :
    |mvfderiv (𝓡 3) ((Q k).extension.extended.connection t).aF y v| ≤
      B * ((Q k).extension.extended.connection t).aF y ^ (3 / 2 : ℝ) := by
  simpa only [hB k] using xXV
    jo (H k) (Q k).extension t ht y ((aix k).trans_le hy) v hv
theorem xXx
    (jo : kD.{u}) {B : ℝ}
    (hB : ∀ k, (H k).awW = B)
    (aix : ∀ k, (H k).r₀⁻¹ ^ 2 <
      4 * (a10 H Q x hpos hdiv).scale k)
    (k : ℕ) (b : (Q k).extension.extended.alS) (t : ℝ)
    (ht : t ∈ ((Q k).extension.extended.box b).interval)
    (y : ((Q k).extension.extended.box b).carrier.carrier)
    (hy : 4 * (a10 H Q x hpos hdiv).scale k ≤
      (((Q k).extension.extended.box b).flow.connection t).aF y) :
    ∃ d : ℝ, Qv
      (fun s => (((Q k).extension.extended.box b).flow.connection s).aF y) d
      ((Q k).extension.extended.box b).interval t ∧
      |d| ≤ B * (((Q k).extension.extended.box b).flow.connection t).aF y ^ 2 := by
  simpa only [hB k] using xXL
    jo (H k) (Q k).extension b t ht y ((aix k).trans_le hy)
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
open Set Filter
namespace PoincareMT.nD
def fV7 (k : ℕ) : ℝ := (k : ℝ) + 2
theorem fV8 (k : ℕ) : 1 < fV7 k := by
  dsimp [fV7]
  linarith [Nat.cast_nonneg (α := ℝ) k]
abbrev gGb (g0 : k5) (k : ℕ) :=
  bJv g0.s9 (fV8 k)
structure brj (g0 : k5) where
  time : ℝ
  af7 : 0 < time
  flow (k : ℕ) : bY 3 (gGb g0 k) (Icc 0 time)
  aPW (k : ℕ) :
    (flow k).metric 0 = dEC g0.s9 (fV8 k)
  apC : ℕ → ℝ
  bound_pos (m : ℕ) : 0 < apC m
  fV0 (m k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 time) (q : gGb g0 k) :
    ((flow k).connection t).aah m q ≤ apC m
theorem w0j (P : byI)
    (g0 : k5) (E0 : aHV g0) :
    Nonempty (brj g0) := by
  classical
  obtain ⟨T, B, hT, hB, is0⟩ := w0o P g0 E0
  choose F oC _hcomplete kL using
    fun k => is0 (fV7 k) (fV8 k)
  choose C hC hderiv using
    fun m => w0V P.curvature g0 E0 hT hB m
  exact ⟨{
    time := T
    af7 := hT
    flow := F
    aPW := oC
    apC := C
    bound_pos := hC
    fV0 := fun m k => hderiv m (fV7 k) (fV8 k)
      (F k) (oC k) (kL k) }⟩
theorem brj.itf {g0 : k5}
    (A : brj g0) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 A.time)
    (q : gGb g0 k) :
    ((A.flow k).connection t).iQ q ≤ A.apC 0 := by
  simpa only [aO.aXU] using A.fV0 0 k t ht q
theorem eUe (g0 : k5)
    {K : Set cZ} (hK : Qj K) :
    ∀ᶠ k : ℕ in atTop, K ⊆ bjs g0.s9 (fV7 k + 1) := by
  obtain ⟨L, _hL, hKL⟩ := pwY g0.s9 hK
  obtain ⟨N, hN⟩ := exists_nat_gt L
  filter_upwards [eventually_ge_atTop N] with k hk
  apply hKL.trans (lQw g0.s9 ?_)
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
  dsimp [fV7]
  linarith
end PoincareMT.nD
end
