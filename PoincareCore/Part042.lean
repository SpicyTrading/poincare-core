/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Topology.Algebra.Support
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PoincareCore.Part037
import PoincareCore.Part038
import PoincareCore.Part036
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => IsManifold
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => ContMDiffAt
local notation:max "Qi" => NormedSpace
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => MDifferentiableAt
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => MeasurableSpace
local notation:max "Qn" => OpenPartialHomeomorph
local notation:max "Qo" => IsCompact
local notation:max "Qp" => Continuous
local notation:max "Qq" => MeasurableSet
local notation:max "Qr" => ContDiffAt
local notation:max "Qs" => HasDerivAt
local notation:max "Qt" => HasCompactSupport
local notation:max "Qu" => BorelSpace
local notation:max "Qv" => BoundedContinuousFunction
local notation:max "Qw" => InnerProductSpace
local notation:max "Qx" => ConnectedSpace
local notation:max "Qy" => TendstoUniformlyOn
local notation:max "Qz" => ContDiff
local notation:max "Ja" => ContDiffOn
local notation:max "Jb" => IsContinuousRiemannianBundle
local notation:max "Jc" => CompleteSpace
local notation:max "Jd" => PartialDiffeomorph
local notation:max "Je" => LipschitzOnWith
local notation:max "Jf" => OrthonormalBasis
local notation:max "Jg" => DifferentiableAt
local notation:max "Jh" => TangentBundle
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def bkC {r : ℕ} (S T : r6 n M r) :
    r6 n M (r * 2) :=
  fun x w =>
    S x (fun i => w (finProdFinEquiv (i, (0 : Fin 2)))) *
      T x (fun i => w (finProdFinEquiv (i, (1 : Fin 2))))
private theorem lhq {r : ℕ} {α : Type*}
    (w : Fin (r * 2) → α) (i : Fin r) (a : Fin 2) (v : α) :
    (fun j => Function.update w (finProdFinEquiv (i, a)) v
      (finProdFinEquiv (j, a))) =
      Function.update (fun j => w (finProdFinEquiv (j, a))) i v := by
  classical
  apply Function.update_comp_eq_of_injective'
  intro j k h
  exact congrArg Prod.fst (finProdFinEquiv.injective h)
private theorem jyH {r : ℕ} {α : Type*}
    (w : Fin (r * 2) → α) (i : Fin r) (a b : Fin 2) (hab : a ≠ b) (v : α) :
    (fun j => Function.update w (finProdFinEquiv (i, a)) v
      (finProdFinEquiv (j, b))) = (fun j => w (finProdFinEquiv (j, b))) := by
  classical
  apply Function.update_comp_eq_of_forall_ne'
  intro j h
  exact hab (congrArg Prod.snd (finProdFinEquiv.injective h)).symm
omit [Qf (𝓡 n) ∞ M] in
private theorem oJh {r : ℕ}
    (S T : r6 n M r) (x : M)
    (w : Fin (r * 2) → Qb (𝓡 n) x) (i : Fin r)
    (v : Qb (𝓡 n) x) :
    bkC S T x (Function.update w (finProdFinEquiv (i, (0 : Fin 2))) v) =
      S x (Function.update (fun j => w (finProdFinEquiv (j, (0 : Fin 2)))) i v) *
        T x (fun j => w (finProdFinEquiv (j, (1 : Fin 2)))) := by
  simp only [bkC, lhq,
    jyH w i 0 1 (by decide) v]
omit [Qf (𝓡 n) ∞ M] in
private theorem oJi {r : ℕ}
    (S T : r6 n M r) (x : M)
    (w : Fin (r * 2) → Qb (𝓡 n) x) (i : Fin r)
    (v : Qb (𝓡 n) x) :
    bkC S T x (Function.update w (finProdFinEquiv (i, (1 : Fin 2))) v) =
      S x (fun j => w (finProdFinEquiv (j, (0 : Fin 2)))) *
        T x (Function.update (fun j => w (finProdFinEquiv (j, (1 : Fin 2)))) i v) := by
  simp only [bkC, lhq,
    jyH w i 1 0 (by decide) v]
theorem jyG {r : ℕ}
    {S T : r6 n M r}
    (hS : vX S) (hT : vX T) :
    vX (bkC S T) := by
  classical
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hS.1 x
    obtain ⟨B, hB⟩ := hT.1 x
    refine ⟨MultilinearMap.mk' (R := ℝ) (bkC S T x) ?_ ?_, fun _ => rfl⟩
    · intro w j a b
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
      fin_cases k
      · change bkC S T x (Function.update w (finProdFinEquiv (i, (0 : Fin 2))) (a + b)) =
          bkC S T x (Function.update w (finProdFinEquiv (i, (0 : Fin 2))) a) +
            bkC S T x (Function.update w (finProdFinEquiv (i, (0 : Fin 2))) b)
        simp only [oJh, hA, A.map_update_add, add_mul]
      · change bkC S T x (Function.update w (finProdFinEquiv (i, (1 : Fin 2))) (a + b)) =
          bkC S T x (Function.update w (finProdFinEquiv (i, (1 : Fin 2))) a) +
            bkC S T x (Function.update w (finProdFinEquiv (i, (1 : Fin 2))) b)
        simp only [oJi, hB, B.map_update_add, mul_add]
    · intro w j c a
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
      fin_cases k
      · change bkC S T x (Function.update w (finProdFinEquiv (i, (0 : Fin 2))) (c • a)) =
          c • bkC S T x (Function.update w (finProdFinEquiv (i, (0 : Fin 2))) a)
        simp only [oJh, hA, A.map_update_smul, smul_eq_mul]
        ring
      · change bkC S T x (Function.update w (finProdFinEquiv (i, (1 : Fin 2))) (c • a)) =
          c • bkC S T x (Function.update w (finProdFinEquiv (i, (1 : Fin 2))) a)
        simp only [oJi, hB, B.map_update_smul, smul_eq_mul]
        ring
  · intro U hU X hX
    exact (hS.2 U hU (fun i => X (finProdFinEquiv (i, (0 : Fin 2))))
      (fun i => hX (finProdFinEquiv (i, (0 : Fin 2))))).mul
      (hT.2 U hU (fun i => X (finProdFinEquiv (i, (1 : Fin 2))))
        (fun i => hX (finProdFinEquiv (i, (1 : Fin 2)))))
private theorem lhr {r : ℕ} {α : Type*}
    (S T : (Fin r → α) → ℝ) (w : Fin (r * 2) → α) (K : Fin (r * 2) → α) :
    (∑ j : Fin (r * 2),
      S (fun i => Function.update w j (K j) (finProdFinEquiv (i, (0 : Fin 2)))) *
        T (fun i => Function.update w j (K j) (finProdFinEquiv (i, (1 : Fin 2))))) =
      (∑ i : Fin r,
        S (Function.update (fun j => w (finProdFinEquiv (j, (0 : Fin 2)))) i
          (K (finProdFinEquiv (i, (0 : Fin 2)))))) *
        T (fun j => w (finProdFinEquiv (j, (1 : Fin 2)))) +
      S (fun j => w (finProdFinEquiv (j, (0 : Fin 2)))) *
        (∑ i : Fin r,
          T (Function.update (fun j => w (finProdFinEquiv (j, (1 : Fin 2)))) i
            (K (finProdFinEquiv (i, (1 : Fin 2)))))) := by
  classical
  let f (j : Fin (r * 2)) :=
    S (fun i => Function.update w j (K j) (finProdFinEquiv (i, (0 : Fin 2)))) *
      T (fun i => Function.update w j (K j) (finProdFinEquiv (i, (1 : Fin 2))))
  have h01 (i : Fin r) (v : α) := jyH w i 0 1 (by decide) v
  have h10 (i : Fin r) (v : α) := jyH w i 1 0 (by decide) v
  change (∑ j, f j) = _
  rw [← finProdFinEquiv.sum_comp f, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, f, lhq, h01, h10]
  rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem jyI (D : aO g) {r : ℕ}
    {S T : r6 n M r}
    (hS : vX S) (hT : vX T)
    (x : M) (u : Qb (𝓡 n) x)
    (w : Fin (r * 2) → Qb (𝓡 n) x) :
    D.j7 (bkC S T) x (Fin.cons u w) =
      D.j7 S x
          (Fin.cons u (fun i => w (finProdFinEquiv (i, (0 : Fin 2))))) *
        T x (fun i => w (finProdFinEquiv (i, (1 : Fin 2)))) +
      S x (fun i => w (finProdFinEquiv (i, (0 : Fin 2)))) *
        D.j7 T x
          (Fin.cons u (fun i => w (finProdFinEquiv (i, (1 : Fin 2))))) := by
  classical
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) x
  let V (i : Fin (r * 2)) := FiberBundle.extend E (w i)
  let s := fun y => S y (fun i => V (finProdFinEquiv (i, (0 : Fin 2))) y)
  let t := fun y => T y (fun i => V (finProdFinEquiv (i, (1 : Fin 2))) y)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hV (i : Fin (r * 2)) :
      Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (V i)) e.baseSet :=
    avC (w i)
  have hs : Qk (𝓡 n) 𝓘(ℝ, ℝ) s x :=
    ((hS.2 e.baseSet e.open_baseSet (fun i => V (finProdFinEquiv (i, (0 : Fin 2))))
      (fun i => hV (finProdFinEquiv (i, (0 : Fin 2))))).contMDiffAt
        (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have ht : Qk (𝓡 n) 𝓘(ℝ, ℝ) t x :=
    ((hT.2 e.baseSet e.open_baseSet (fun i => V (finProdFinEquiv (i, (1 : Fin 2))))
      (fun i => hV (finProdFinEquiv (i, (1 : Fin 2))))).contMDiffAt
        (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd : mvfderiv (𝓡 n) (fun y => bkC S T y (fun i => V i y)) x u =
      S x (fun i => w (finProdFinEquiv (i, (0 : Fin 2)))) *
          mvfderiv (𝓡 n) t x u +
        T x (fun i => w (finProdFinEquiv (i, (1 : Fin 2)))) *
          mvfderiv (𝓡 n) s x u := by
    have h := congrArg (fun L => L u) (mvfderiv_fun_mul hs ht)
    simpa only [bkC, s, t, V, add_apply,
      smul_apply, smul_eq_mul, FiberBundle.extend_apply_self] using h
  simp only [aO.j7, Fin.cons_zero, Fin.cons_succ]
  change mvfderiv (𝓡 n) (fun y => bkC S T y (fun i => V i y)) x u -
      (∑ j, bkC S T x
        (Function.update w j (D.connection (V j) x u))) = _
  rw [hd]
  have hc := lhr (S x) (T x) w (fun j => D.connection (V j) x u)
  change (∑ j, bkC S T x
    (Function.update w j (D.connection (V j) x u))) = _ at hc
  rw [hc]
  dsimp only [s, t, V]
  ring
set_option backward.isDefEq.respectTransparency false in
private theorem lht (D : aO g) {r : ℕ}
    {T : r6 n M r} (hT : vX T)
    {U : Set M} (hU : IsOpen U)
    {A : (y : M) → Qb (𝓡 n) y}
    {V : Fin r → (y : M) → Qb (𝓡 n) y}
    (hA : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% A) U)
    (hV : ∀ i, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (V i)) U) {x : M} (hx : x ∈ U) :
    mvfderiv (𝓡 n) (fun y => T y (fun i => V i y)) x (A x) =
      D.j7 T x (Fin.cons (A x) (fun i => V i x)) +
        ∑ i, T x (Function.update (fun j => V j x) i (D.connection (V i) x (A x))) := by
  let AV : Fin (r + 1) → (y : M) → Qb (𝓡 n) y := Fin.cons A V
  have hAV (i : Fin (r + 1)) : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (AV i)) U := by
    cases i using Fin.cases with
    | zero => exact hA
    | succ j => exact hV j
  have h := bWh D hT hU hAV hx
  have he : (fun i => AV i x) = Fin.cons (A x) (fun i => V i x) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [he] at h
  simp only [aHm, AV, Fin.cons_zero, Fin.cons_succ] at h
  exact sub_eq_iff_eq_add.mp h
set_option backward.isDefEq.respectTransparency false in
private theorem lhu (D : aO g) {r : ℕ}
    {T : r6 n M r} (hT : vX T)
    {U : Set M} (hU : IsOpen U)
    {A B : (y : M) → Qb (𝓡 n) y}
    {V : Fin r → (y : M) → Qb (𝓡 n) y}
    (hA : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% A) U)
    (hB : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% B) U)
    (hV : ∀ i, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (V i)) U) {x : M} (hx : x ∈ U) :
    mvfderiv (𝓡 n) (fun y => D.j7 T y
      (Fin.cons (B y) (fun i => V i y))) x (A x) =
      D.aaC T 2 x
          (Fin.cons (A x) (Fin.cons (B x) (fun i => V i x))) +
        D.j7 T x
          (Fin.cons (D.connection B x (A x)) (fun i => V i x)) +
        ∑ i, D.j7 T x
          (Fin.cons (B x)
            (Function.update (fun j => V j x) i (D.connection (V i) x (A x)))) := by
  let BV : Fin (r + 1) → (y : M) → Qb (𝓡 n) y := Fin.cons B V
  have hBV (i : Fin (r + 1)) : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (BV i)) U := by
    cases i using Fin.cases with
    | zero => exact hB
    | succ j => exact hV j
  have h := lht D
    (aBA D hT) hU hA hBV hx
  have he (y : M) : (fun i => BV i y) = Fin.cons (B y) (fun i => V i y) := by
    funext i
    cases i using Fin.cases <;> rfl
  simp only [he, Fin.sum_univ_succ, BV, Fin.cons_zero, Fin.cons_succ,
    Fin.update_cons_zero, ← Fin.cons_update] at h
  simpa only [aO.aaC, add_assoc] using h
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem uRT (D : aO g) {r : ℕ}
    {S T : r6 n M r}
    (hS : vX S) (hT : vX T)
    (x : M) (u v : Qb (𝓡 n) x)
    (w : Fin (r * 2) → Qb (𝓡 n) x) :
    D.aaC (bkC S T) 2 x
        (Fin.cons u (Fin.cons v w)) =
      D.aaC S 2 x
          (Fin.cons u (Fin.cons v
            (fun i => w (finProdFinEquiv (i, (0 : Fin 2)))))) *
        T x (fun i => w (finProdFinEquiv (i, (1 : Fin 2)))) +
      D.j7 S x
          (Fin.cons v (fun i => w (finProdFinEquiv (i, (0 : Fin 2))))) *
        D.j7 T x
          (Fin.cons u (fun i => w (finProdFinEquiv (i, (1 : Fin 2))))) +
      D.j7 S x
          (Fin.cons u (fun i => w (finProdFinEquiv (i, (0 : Fin 2))))) *
        D.j7 T x
          (Fin.cons v (fun i => w (finProdFinEquiv (i, (1 : Fin 2))))) +
      S x (fun i => w (finProdFinEquiv (i, (0 : Fin 2)))) *
        D.aaC T 2 x
          (Fin.cons u (Fin.cons v
            (fun i => w (finProdFinEquiv (i, (1 : Fin 2)))))) := by
  classical
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) x
  let A := FiberBundle.extend E u
  let B := FiberBundle.extend E v
  let V (i : Fin (r * 2)) := FiberBundle.extend E (w i)
  let V0 (i : Fin r) := V (finProdFinEquiv (i, (0 : Fin 2)))
  let V1 (i : Fin r) := V (finProdFinEquiv (i, (1 : Fin 2)))
  let even : Fin r → Qb (𝓡 n) x :=
    fun i => w (finProdFinEquiv (i, (0 : Fin 2)))
  let odd : Fin r → Qb (𝓡 n) x :=
    fun i => w (finProdFinEquiv (i, (1 : Fin 2)))
  let s := fun y => S y (fun i => V0 i y)
  let t := fun y => T y (fun i => V1 i y)
  let ds := fun y => D.j7 S y (Fin.cons (B y) (fun i => V0 i y))
  let dt := fun y => D.j7 T y (Fin.cons (B y) (fun i => V1 i y))
  let K (i : Fin (r * 2)) := D.connection (V i) x u
  let KB := D.connection B x u
  let cs := ∑ i : Fin r, S x (Function.update even i (K (finProdFinEquiv (i, (0 : Fin 2)))))
  let ct := ∑ i : Fin r, T x (Function.update odd i (K (finProdFinEquiv (i, (1 : Fin 2)))))
  let cds := ∑ i : Fin r, D.j7 S x
    (Fin.cons v (Function.update even i (K (finProdFinEquiv (i, (0 : Fin 2))))))
  let cdt := ∑ i : Fin r, D.j7 T x
    (Fin.cons v (Function.update odd i (K (finProdFinEquiv (i, (1 : Fin 2))))))
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hA : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% A) e.baseSet :=
    avC u
  have hB : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% B) e.baseSet :=
    avC v
  have hV (i : Fin (r * 2)) :
      Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (V i)) e.baseSet :=
    avC (w i)
  have hV0 (i : Fin r) :
      Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (V0 i)) e.baseSet :=
    hV (finProdFinEquiv (i, (0 : Fin 2)))
  have hV1 (i : Fin r) :
      Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (V1 i)) e.baseSet :=
    hV (finProdFinEquiv (i, (1 : Fin 2)))
  let BV0 : Fin (r + 1) → (y : M) → Qb (𝓡 n) y := Fin.cons B V0
  let BV1 : Fin (r + 1) → (y : M) → Qb (𝓡 n) y := Fin.cons B V1
  have lhx (i : Fin (r + 1)) : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (BV0 i)) e.baseSet := by
    cases i using Fin.cases with
    | zero => exact hB
    | succ j => exact hV0 j
  have uRV (i : Fin (r + 1)) : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (BV1 i)) e.baseSet := by
    cases i using Fin.cases with
    | zero => exact hB
    | succ j => exact hV1 j
  have uRW : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ s e.baseSet :=
    hS.2 e.baseSet e.open_baseSet V0 hV0
  have uRX : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ t e.baseSet :=
    hT.2 e.baseSet e.open_baseSet V1 hV1
  have uRY : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ ds e.baseSet := by
    apply ((aBA D hS).2
      e.baseSet e.open_baseSet BV0 lhx).congr
    intro y hy
    apply congrArg (D.j7 S y)
    funext i
    cases i using Fin.cases <;> rfl
  have uRZ : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ dt e.baseSet := by
    apply ((aBA D hT).2
      e.baseSet e.open_baseSet BV1 uRV).congr
    intro y hy
    apply congrArg (D.j7 T y)
    funext i
    cases i using Fin.cases <;> rfl
  have hs : Qk (𝓡 n) 𝓘(ℝ, ℝ) s x :=
    (uRW.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have ht : Qk (𝓡 n) 𝓘(ℝ, ℝ) t x :=
    (uRX.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hds : Qk (𝓡 n) 𝓘(ℝ, ℝ) ds x :=
    (uRY.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdt : Qk (𝓡 n) 𝓘(ℝ, ℝ) dt x :=
    (uRZ.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have uR0 : s x = S x even := by simp only [s, V0, V, even, FiberBundle.extend_apply_self]
  have uR1 : t x = T x odd := by simp only [t, V1, V, odd, FiberBundle.extend_apply_self]
  have uR2 : ds x = D.j7 S x (Fin.cons v even) := by
    simp only [ds, B, V0, V, even, FiberBundle.extend_apply_self]
  have uR3 : dt x = D.j7 T x (Fin.cons v odd) := by
    simp only [dt, B, V1, V, odd, FiberBundle.extend_apply_self]
  have uR4 : mvfderiv (𝓡 n) s x u =
      D.j7 S x (Fin.cons u even) + cs := by
    simpa only [s, A, V0, V, even, K, cs, FiberBundle.extend_apply_self] using
      lht D hS e.open_baseSet hA hV0 hx
  have uR5 : mvfderiv (𝓡 n) t x u =
      D.j7 T x (Fin.cons u odd) + ct := by
    simpa only [t, A, V1, V, odd, K, ct, FiberBundle.extend_apply_self] using
      lht D hT e.open_baseSet hA hV1 hx
  have uR6 : mvfderiv (𝓡 n) ds x u =
      D.aaC S 2 x (Fin.cons u (Fin.cons v even)) +
        D.j7 S x (Fin.cons KB even) + cds := by
    simpa only [ds, A, B, V0, V, even, KB, K, cds, FiberBundle.extend_apply_self] using
      lhu D hS e.open_baseSet hA hB hV0 hx
  have uR7 : mvfderiv (𝓡 n) dt x u =
      D.aaC T 2 x (Fin.cons u (Fin.cons v odd)) +
        D.j7 T x (Fin.cons KB odd) + cdt := by
    simpa only [dt, A, B, V1, V, odd, KB, K, cdt, FiberBundle.extend_apply_self] using
      lhu D hT e.open_baseSet hA hB hV1 hx
  have oA :
      (fun y => D.j7 (bkC S T) y
        (Fin.cons (B y) (fun i => V i y))) =
      (fun y => ds y * t y + s y * dt y) := by
    funext y
    exact jyI D hS hT y (B y) (fun i => V i y)
  have oJl :
      mvfderiv (𝓡 n) (fun y => D.j7 (bkC S T) y
        (Fin.cons (B y) (fun i => V i y))) x u =
      mvfderiv (𝓡 n) ds x u * t x + ds x * mvfderiv (𝓡 n) t x u +
        mvfderiv (𝓡 n) s x u * dt x + s x * mvfderiv (𝓡 n) dt x u := by
    rw [oA]
    change mvfderiv (𝓡 n) (ds * t + s * dt) x u = _
    rw [mvfderiv_add (hds.mul ht) (hs.mul hdt),
      mvfderiv_mul hds ht, mvfderiv_mul hs hdt]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [uR0, uR1, uR2, uR3, uR4, uR5, uR6, uR7] at oJl
  have bn1 :
      (∑ j : Fin (r * 2), D.j7 (bkC S T) x
        (Fin.cons v (Function.update w j (K j)))) =
      (cds * T x odd + D.j7 S x (Fin.cons v even) * ct) +
        (cs * D.j7 T x (Fin.cons v odd) + S x even * cdt) := by
    simp_rw [jyI D hS hT]
    rw [Finset.sum_add_distrib]
    have h1 := lhr
      (fun z => D.j7 S x (Fin.cons v z)) (T x) w K
    have h2 := lhr
      (S x) (fun z => D.j7 T x (Fin.cons v z)) w K
    exact congrArg₂ (fun a b : ℝ => a + b) h1 h2
  have oJm :
      mvfderiv (𝓡 n) (fun y => D.j7 (bkC S T) y
        (Fin.cons (B y) (fun i => V i y))) x u =
      D.aaC (bkC S T) 2 x
          (Fin.cons u (Fin.cons v w)) +
        D.j7 (bkC S T) x (Fin.cons KB w) +
        ∑ j, D.j7 (bkC S T) x
          (Fin.cons v (Function.update w j (K j))) := by
    simpa only [A, B, V, KB, K, FiberBundle.extend_apply_self] using
      lhu D (jyG hS hT)
        e.open_baseSet hA hB hV hx
  have hKB := jyI D hS hT x KB w
  rw [hKB, bn1] at oJm
  linear_combination oJl - oJm
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology NNReal BigOperators
universe u
namespace PoincareMT.bY.Frame
private lemma dSo
    {E G : Type*} [Qe E] [Qi ℝ E]
    [Qe G] [Qi ℝ G] [FiniteDimensional ℝ E]
    {f : ℝ → E →L[ℝ] G} {S : Set ℝ} {t : ℝ}
    (hf : ∀ v, DifferentiableWithinAt ℝ (fun s => f s v) S t) :
    DifferentiableWithinAt ℝ f S t := by
  let d := Module.finrank ℝ E
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.differentiableAt.comp_differentiableWithinAt t
    (differentiableWithinAt_pi.mpr fun i => hf _)
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
noncomputable def cmG (F : bY n M (Ico a b)) (x : M) (t : ℝ) :
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  (- (1 / 2 : ℝ)) • derivWithin (fun s => (F.metric s).inner x) (Ico a b) t
theorem fQV (F : bY n M (Ico a b))
    (x : M) {t : ℝ} (ht : t ∈ Ico a b) (v w : Qb (𝓡 n) x) :
    cmG F x t v w = (F.connection t).e4 x v w := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  let : Qe (Qb (𝓡 n) x) := inferInstance
  let : Qi ℝ (Qb (𝓡 n) x) := inferInstance
  let : Qe (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  have hd : DifferentiableWithinAt ℝ (fun s => (F.metric s).inner x) (Ico a b) t :=
    dSo fun u =>
      dSo fun z => (F.equation t ht x u z).differentiableWithinAt
  have he := ((hd.hasDerivWithinAt.clm_apply (hasDerivWithinAt_const t (Ico a b) v)).clm_apply
    (hasDerivWithinAt_const t (Ico a b) w)).derivWithin (uniqueDiffOn_Ico a b t ht)
  rw [(F.equation t ht x v w).derivWithin (uniqueDiffOn_Ico a b t ht)] at he
  simp only [map_zero, add_zero] at he
  simp only [cmG, smul_apply, smul_eq_mul]
  rw [← he]
  ring
noncomputable def bC2 (F : bY n M (Ico a b)) (x : M) (t : ℝ) :
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  ((F.metric t).inner x).inverse.comp (cmG F x t)
theorem gAK (F : bY n M (Ico a b))
    (x : M) {t : ℝ} (ht : t ∈ Ico a b) (v w : Qb (𝓡 n) x) :
    (F.metric t).inner x (bC2 F x t v) w =
      (F.connection t).e4 x v w := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  let : Qe (Qb (𝓡 n) x) := inferInstance
  let : Qi ℝ (Qb (𝓡 n) x) := inferInstance
  let : Qe (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  change (F.metric t).inner x (((F.metric t).inner x).inverse (cmG F x t v)) w = _
  rw [((F.metric t).akx x).self_apply_inverse]
  exact fQV F x ht v w
theorem pgI (F : bY n M (Ico a b)) (x : M)
    {t : ℝ} (ht : t ∈ Ico a b) (v : Qb (𝓡 n) x) :
    bC2 F x t v =
      ∑ i, (F.connection t).e4 x v ((F.metric t).orthonormalBasis x i) •
        (F.metric t).orthonormalBasis x i := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let e := (F.metric t).orthonormalBasis x
  have h := e.sum_repr (bC2 F x t v)
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [OrthonormalBasis.repr_apply_apply, real_inner_comm]
  exact gAK F x ht v (e i)
end PoincareMT.bY.Frame
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Set Filter
universe u v
namespace PoincareMT.aFv
noncomputable section
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {T : ayA K} {C : Type v} [Qc C]
  [Qd (Qa ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
def ic8 (e : aFv F T C) (t : T.Point) (x : C) :
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ := by
  letI : Qe (Qb (𝓡 n) x) :=
    inferInstanceAs (Qe (Qa ℝ (Fin n)))
  letI : Qi ℝ (Qb (𝓡 n) x) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
  letI : Qe (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qe (ahC n))
  letI : Qi ℝ (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qi ℝ (ahC n))
  letI : Qe (F.Horizontal (e.tol9 (t, x))) :=
    Submodule.normedAddCommGroup _
  letI : Qi ℝ (F.Horizontal (e.tol9 (t, x))) :=
    Submodule.normedSpace _
  exact (F.q8.inner (e.tol9 (t, x))).bilinearComp
    (e.da3 t x) (e.da3 t x)
theorem oN0 (e : aFv F T C)
    (t : T.Point) {V : (x : C) → Qb (𝓡 n) x} {x : C}
    (hV : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun y => TotalSpace.mk' (Qa ℝ (Fin n)) y (V y)) x) :
    Qh (𝓡 n) ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun y => TotalSpace.mk' (Qa ℝ (Fin n)) (E := F.Horizontal)
        (e.tol9 (t, y)) (e.da3 t y (V y))) x := by
  have he : Qj (𝓡 n) (gI n) ∞
      (fun y => e.tol9 (t, y)) :=
    e.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hd : Qh (𝓡 n)
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun y => TotalSpace.mk' (ahC n)
        (E := (Qb (gI n) : F.Point → Type _))
        (e.tol9 (t, y))
        (mfderiv (𝓡 n) (gI n) (fun z => e.tol9 (t, z)) y (V y))) x :=
    ((he x).mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
      (b₁ := id) (b₂ := fun y : C => e.tol9 (t, y)) hV (he x)
  have hp : Qj
      ((gI n).prod 𝓘(ℝ, ahC n))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun w : Jh (gI n) F.Point =>
        TotalSpace.mk' (Qa ℝ (Fin n)) (E := F.Horizontal) w.proj
          (F.aou w.proj w.2)) := F.b5W
  apply ((hp _).comp x hd).congr_of_eventuallyEq
  exact Eventually.of_forall fun y => rfl
theorem u4U (e : aFv F T C) (t : T.Point) :
    Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        x (e.ic8 t x)) := by
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply bkb
  intro v
  apply bkb
  intro w
  let E := Qa ℝ (Fin n)
  let a := trivializationAt E (Qb (𝓡 n) : C → Type _) x
  have hx : x ∈ a.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have aaL (z : E) : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun y : C => TotalSpace.mk' E y (a.symmL ℝ y z)) x := by
    have hc : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (fun y : C => TotalSpace.mk' E (E := Bundle.Trivial C E) y z) x := by
      rw [contMDiffAt_totalSpace]
      exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := z)⟩
    exact (a.contMDiffAt_symmL (IB := 𝓡 n) (n := ∞) hx).clm_bundle_apply hc
  have he : Qj (𝓡 n) (gI n) ∞
      (fun y => e.tol9 (t, y)) :=
    e.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have h := ((F.q8.contMDiff _).comp x (he x)).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Bundle.Trivial F.Point ℝ)
    (e.oN0 t (aaL v))
    (e.oN0 t (aaL w))
  have hh := (contMDiffAt_totalSpace.mp h).2
  apply hh.congr_of_eventuallyEq
  filter_upwards [a.open_baseSet.mem_nhds hx] with y hy
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial C ℝ) hy hy (by simp)]
  simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, ic8, ContinuousLinearMap.bilinearComp_apply]
  change F.q8.inner _ (e.da3 t y (a.symm y v))
      (e.da3 t y (a.symm y w)) =
    F.q8.inner _ (e.da3 t y (a.symmL ℝ y v))
      (e.da3 t y (a.symmL ℝ y w))
  rw [a.symmL_apply hy, a.symmL_apply hy]
def lkH (e : aFv F T C) (t : T.Point) :
    RiemannianMetric n C where
  inner := e.ic8 t
  symm x v w := F.q8.symm _ _ _
  pos x v hv := F.q8.pos _ _ (fun h =>
    hv (e.oN1 t x (h.trans (map_zero _).symm)))
  isVonNBounded x := by
    have h := (F.q8.isVonNBounded (e.tol9 (t, x))).image
      (e.abS t x).symm.toContinuousLinearMap
    apply h.subset
    intro v hv
    exact ⟨e.abS t x v, hv,
      (e.abS t x).symm_apply_apply v⟩
  contMDiff := e.u4U t
theorem u4V (e : aFv F T C) (t : T.Point)
    (x : C) (v w : Qb (𝓡 n) x) :
    (e.lkH t).inner x v w =
      F.q8.inner (e.tol9 (t, x))
        (e.abS t x v) (e.abS t x w) := rfl
end
end PoincareMT.aFv
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff
namespace TopologicalSpace.Opens
variable {E : Type*} [Qe E] [Qi ℝ E] (U : Opens E)
theorem lvF :
    Qj (𝓘(ℝ, E)).tangent (𝓘(ℝ, E)) ∞
      (fun v : TangentBundle (𝓘(ℝ, E)) U => (show E from v.2)) := by
  have hi : Qj (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (Subtype.val : U → E) :=
    contMDiff_subtype_val
  have h := (contMDiff_snd_tangentBundle_modelSpace E (𝓘(ℝ, E)) (n := ∞)).comp
    (hi.contMDiff_tangentMap (m := ∞) (by simp))
  convert h using 1
  funext v
  dsimp only [Function.comp_def, tangentMap]
  rw [PoincareMT.Proofs.M11.cIN]
  rfl
theorem ii9 (x y : U) (v : Qb (𝓘(ℝ, E)) y) :
    (trivializationAt E (Qb (𝓘(ℝ, E)) : U → Type _) x).continuousLinearMapAt
      ℝ y v = (show E from v) := by
  have hy : y ∈ (chartAt E x).source := by
    rw [U.bAE]
    exact mem_univ y
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hy]
  change mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (Subtype.val : U → E) y v = v
  rw [PoincareMT.Proofs.M11.cIN]
  rfl
theorem vBI (x y : U) (v : E) :
    (trivializationAt E (Qb (𝓘(ℝ, E)) : U → Type _) x).symmL ℝ y v = v := by
  let e := trivializationAt E (Qb (𝓘(ℝ, E)) : U → Type _) x
  have hy : y ∈ e.baseSet := by
    change y ∈ (chartAt E x).source
    rw [U.bAE]
    exact mem_univ y
  have h := e.symmL_continuousLinearMapAt (R := ℝ) hy
    (show TangentSpace (𝓘(ℝ, E)) y from v)
  rw [U.ii9] at h
  exact h
theorem vEe (v : E) :
    Qj (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun y : U => TotalSpace.mk' E
        (E := (Qb (𝓘(ℝ, E)) : U → Type _)) y v) := by
  intro x
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_id, ?_⟩
  convert (contMDiffAt_const (c := v) :
    ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (fun _ : U => v) x) using 1
  funext y
  have hy : y ∈ (trivializationAt E (Qb (𝓘(ℝ, E)) : U → Type _) x).baseSet := by
    change y ∈ (chartAt E x).source
    rw [U.bAE]
    exact mem_univ y
  let e := trivializationAt E (Qb (𝓘(ℝ, E)) : U → Type _) x
  exact (e.continuousLinearMapAt_apply_of_mem ℝ hy v).symm.trans
    (U.ii9 x y v)
variable {EP HP P : Type*} [Qe EP] [Qi ℝ EP]
  [Qc HP] {L : ModelWithCorners ℝ EP HP}
  [Qc P] [Qd HP P]
theorem vDB {k : ℕ∞ω}
    {b : P → U} {v : P → E} {S : Set P} {z : P}
    (hb : ContMDiffWithinAt L (𝓘(ℝ, E)) k b S z)
    (hv : ContMDiffWithinAt L (𝓘(ℝ, E)) k v S z) :
    ContMDiffWithinAt L (𝓘(ℝ, E)).tangent k
      (fun a => TotalSpace.mk' E (E := (Qb (𝓘(ℝ, E)) : U → Type _))
        (b a) (v a)) S z := by
  apply Bundle.contMDiffWithinAt_totalSpace.mpr
  refine ⟨hb, ?_⟩
  convert hv using 1
  funext a
  let e := trivializationAt E (Qb (𝓘(ℝ, E)) : U → Type _) (b z)
  have ha : b a ∈ e.baseSet := by
    change b a ∈ (chartAt E (b z)).source
    rw [U.bAE]
    exact mem_univ _
  exact (e.continuousLinearMapAt_apply_of_mem ℝ ha (v a)).symm.trans
    (U.ii9 (b z) (b a) (v a))
variable [FiniteDimensional ℝ E]
theorem vCq
    {D : (∀ x : U, Qb (𝓘(ℝ, E)) x) →
      ∀ x : U, Qb (𝓘(ℝ, E)) x →L[ℝ] Qb (𝓘(ℝ, E)) x}
    (hD : IsCovariantDerivativeOn E D univ)
    {V : ∀ x : U, Qb (𝓘(ℝ, E)) x} {x : U}
    (hV : Qk (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent (T% V) x)
    (v : Qb (𝓘(ℝ, E)) x) :
    (show E from D V x v) =
      mvfderiv (𝓘(ℝ, E)) (fun y : U => (show E from V y)) x v +
        (show E from D (fun _ : U => (show E from V x)) x v) := by
  let e := trivializationAt E (Qb (𝓘(ℝ, E)) : U → Type _) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  have hinv (w : E) : e.symmL ℝ x w = w := by
    have h := e.symmL_continuousLinearMapAt (R := ℝ) hx
      (show TangentSpace (𝓘(ℝ, E)) x from w)
    rw [U.ii9] at h
    exact h
  dsimp only [e] at hinv
  have hconst := (U.vEe (V x) x).mdifferentiableAt (by simp)
  have h₁ := e.jFF
    (hD.mono (subset_univ e.baseSet)) hx hV v
  have h₂ := e.jFF
    (hD.mono (subset_univ e.baseSet)) hx hconst v
  simp only [e, ii9] at h₁ h₂
  simp only [mvfderiv_const, zero_apply, hinv, zero_add] at h₁ h₂
  rw [h₁, h₂]
end TopologicalSpace.Opens
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace TopologicalSpace.Opens
variable {E : Type*} [Qe E] [Qi ℝ E] (U : Opens E)
  (u : ℝ → U) (η : ℝ → E) {s v : ℝ}
theorem vCc
    (hu : Qh (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 u s)
    (hη : Qr ℝ 1 η s) (hshift : (u s).val + v • η s ∈ U) :
    Qh (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 (fun t => U.bCZ (u t) (v • η t)) s := by
  have hηv : Qh (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) 1 (fun t => v • η t) s :=
    ((contDiffAt_const (c := v)).smul hη).contMDiffAt
  exact (((U.dCp _ hshift).contMDiffAt
    (U.d84.mem_nhds hshift)).of_le (by simp)).comp s (hu.prodMk hηv)
theorem vCd
    (hu : Jg ℝ (fun t => (u t).val) s)
    (hη : Jg ℝ η s) (hshift : (u s).val + v • η s ∈ U) :
    Qs (fun t => (U.bCZ (u t) (v • η t)).val)
      (deriv (fun t => (u t).val) s + v • deriv η s) s := by
  have hcont := hu.continuousAt.add (hη.continuousAt.const_smul v)
  apply (hu.hasDerivAt.add (hη.hasDerivAt.const_smul v)).congr_of_eventuallyEq
  filter_upwards [hcont.preimage_mem_nhds (U.isOpen.mem_nhds hshift)] with t ht
  exact U.dCm ht
end TopologicalSpace.Opens
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
open Set
open scoped Manifold ContDiff
namespace PoincareMT.k6
variable {n : ℕ} (U : TopologicalSpace.Opens (Qa ℝ (Fin n)))
  (g : ℝ → RiemannianMetric n U)
theorem dSa (x y : U) (t : ℝ)
    (v w : Qa ℝ (Fin n)) :
    Proofs.M11.bTp g x (t, y.val) v w = (g t).inner y v w := by
  change (g t).inner ((chartAt (Qa ℝ (Fin n)) x).symm y.val)
    (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) x).symm y.val v)
    (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) x).symm y.val w) = _
  rw [U.vB8]
  change (g t).inner ((chartAt (Qa ℝ (Fin n)) x).symm y.val) v w = _
  rw [U.fQb]
noncomputable def bTo (T : ℝ) (x : U)
    (z : ℝ × Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  (2 * Real.sqrt z.1) • Proofs.M11.bTp g x (T - z.1, z.2)
theorem luD (T : ℝ) (x y : U) (t : ℝ)
    (v w : Qa ℝ (Fin n)) :
    bTo U g T x (t, y.val) v w =
      (2 * Real.sqrt t) * (g (T - t)).inner y v w := by
  simp only [bTo, smul_apply, smul_eq_mul,
    dSa]
theorem lvy (T : ℝ) (x : U)
    (z : ℝ × Qa ℝ (Fin n)) (v w : Qa ℝ (Fin n)) :
    bTo U g T x z v w = bTo U g T x z w v := by
  change (2 * Real.sqrt z.1) * Proofs.M11.bTp g x (T - z.1, z.2) v w =
    (2 * Real.sqrt z.1) * Proofs.M11.bTp g x (T - z.1, z.2) w v
  rw [Proofs.M11.jFE g x (T - z.1) z.2 v w]
theorem gzY {K J : Set ℝ}
    (hg : RiemannianMetric.ahF g K) (T : ℝ) (x : U)
    (hpos : ∀ t ∈ J, 0 < t) (htime : ∀ t ∈ J, T - t ∈ K) :
    Ja ℝ ∞ (bTo U g T x) (J ×ˢ (U : Set _)) := by
  let : Qe (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : Qi ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let : Qe
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : Qi ℝ
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  have hm := Proofs.M11.dCs g K hg x
  have hmap : Ja ℝ ∞ (fun z : ℝ × Qa ℝ (Fin n) => (T - z.1, z.2))
      (J ×ˢ (U : Set _)) := (contDiffOn_const.sub contDiffOn_fst).prodMk contDiffOn_snd
  have hmem : MapsTo (fun z : ℝ × Qa ℝ (Fin n) => (T - z.1, z.2))
      (J ×ˢ (U : Set _)) (K ×ˢ (Proofs.M11.byu (n := n) x : Set _)) := by
    intro z hz
    refine ⟨htime z.1 hz.1, ?_⟩
    change z.2 ∈ (chartAt (Qa ℝ (Fin n)) x).target
    rw [U.dov]
    exact hz.2
  exact (contDiffOn_const.mul (contDiffOn_fst.sqrt (fun z hz => (hpos z.1 hz.1).ne'))).smul
    (hm.comp hmap hmem)
theorem vB9 (T : ℝ) (x : U) {t : ℝ} (ht : 0 < t)
    {y : Qa ℝ (Fin n)} (hy : y ∈ U) (v : Qa ℝ (Fin n)) (hv : v ≠ 0) :
    0 < bTo U g T x (t, y) v v := by
  rw [show y = (⟨y, hy⟩ : U).val from rfl, luD]
  exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr ht)) ((g (T - t)).pos _ v hv)
end PoincareMT.k6
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped Topology NNReal ENNReal
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X} {n : ℕ}
private theorem pkd
    (r s : ℝ≥0)
    (u v : Metric.sphere (0 : Qa ℝ (Fin n)) 1) :
    dist ((r : ℝ) • (u : Qa ℝ (Fin n)))
      ((s : ℝ) • (v : Qa ℝ (Fin n))) =
      Real.sqrt (((r : ℝ) - s) ^ 2 + r * s * dist u v ^ 2) := by
  have hu : ‖(u : Qa ℝ (Fin n))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using u.property
  have hv : ‖(v : Qa ℝ (Fin n))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using v.property
  have aek : dist ((r : ℝ) • (u : Qa ℝ (Fin n)))
      ((s : ℝ) • (v : Qa ℝ (Fin n))) ^ 2 =
      ((r : ℝ) - s) ^ 2 + r * s * dist u v ^ 2 := by
    simp only [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg,
      abs_of_nonneg s.coe_nonneg, real_inner_smul_left, real_inner_smul_right, hu, hv]
    ring
  rw [← aek, Real.sqrt_sq dist_nonneg]
def gDU (mK : ap7 p)
    (e : a3f p mK ≃ᵢ Metric.sphere (0 : Qa ℝ (Fin n)) 1) :
    AsymptoticCone p mK → Qa ℝ (Fin n) := by
  exact @SeparationQuotient.lift (ℝ≥0 × a3f p mK)
    (Qa ℝ (Fin n))
    (eaE mK).toUniformSpace.toTopologicalSpace
    (fun a => (a.1 : ℝ) • (e a.2 : Qa ℝ (Fin n))) (fun a b hab => by
      apply dist_eq_zero.mp
      rw [pkd, e.dist_eq]
      exact @Inseparable.dist_eq_zero _ (eaE mK) a b hab)
@[simp] theorem jMt (mK : ap7 p)
    (e : a3f p mK ≃ᵢ Metric.sphere (0 : Qa ℝ (Fin n)) 1)
    (a : ℝ≥0 × a3f p mK) :
    gDU mK e (b6C mK a) =
      (a.1 : ℝ) • (e a.2 : Qa ℝ (Fin n)) := rfl
theorem pke (mK : ap7 p)
    (e : a3f p mK ≃ᵢ Metric.sphere (0 : Qa ℝ (Fin n)) 1) :
    Isometry (gDU mK e) := by
  apply Isometry.of_dist_eq
  intro a b
  obtain ⟨a, rfl⟩ := cBB mK a
  obtain ⟨b, rfl⟩ := cBB mK b
  rw [jMt, jMt,
    pkd, e.dist_eq, eSU]
theorem pkf (mK : ap7 p)
    (e : a3f p mK ≃ᵢ Metric.sphere (0 : Qa ℝ (Fin n)) 1)
    (z : AsymptoticCone p mK) :
    ‖gDU mK e z‖ = alk mK z := by
  obtain ⟨a, rfl⟩ := cBB mK z
  have hu : ‖(e a.2 : Qa ℝ (Fin n))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using (e a.2).property
  simp only [jMt, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg a.1.coe_nonneg, hu, mul_one, fkK]
theorem wts (mK : ap7 p)
    (hn : 1 ≤ n)
    (e : a3f p mK ≃ᵢ Metric.sphere (0 : Qa ℝ (Fin n)) 1) :
    Function.Surjective (gDU mK e) := by
  let : NeZero n := ⟨by omega⟩
  intro x
  by_cases hx : x = 0
  · obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (E := Qa ℝ (Fin n))).mpr
      (show (0 : ℝ) ≤ 1 by norm_num)
    refine ⟨b6C mK (0, e.symm ⟨u, hu⟩), ?_⟩
    simp [hx]
  · let u : Metric.sphere (0 : Qa ℝ (Fin n)) 1 :=
      ⟨NormedSpace.normalize x, by
        simpa only [Metric.mem_sphere, dist_zero_right] using NormedSpace.norm_normalize hx⟩
    refine ⟨b6C mK (‖x‖₊, e.symm u), ?_⟩
    rw [jMt, e.apply_symm_apply]
    exact NormedSpace.norm_smul_normalize x
def jMu (mK : ap7 p) (hn : 1 ≤ n)
    (e : a3f p mK ≃ᵢ Metric.sphere (0 : Qa ℝ (Fin n)) 1) :
    AsymptoticCone p mK ≃ᵢ Qa ℝ (Fin n) where
  toEquiv := Equiv.ofBijective (gDU mK e)
    ⟨(pke mK e).injective,
      wts mK hn e⟩
  isometry_toFun := pke mK e
@[simp] theorem pkh (mK : ap7 p)
    (hn : 1 ≤ n)
    (e : a3f p mK ≃ᵢ Metric.sphere (0 : Qa ℝ (Fin n)) 1)
    (z : AsymptoticCone p mK) :
    jMu mK hn e z =
      gDU mK e z := rfl
theorem wtt (mK : ap7 p) (hn : 1 ≤ n)
    (e : a3f p mK ≃ᵢ Metric.sphere (0 : Qa ℝ (Fin n)) 1)
    (R : ℝ) :
    jMu mK hn e ''
      {z | (alk mK z : ℝ) < R} =
        Metric.ball (0 : Qa ℝ (Fin n)) R := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right, pkh,
      pkf] using hz
  · intro hx
    obtain ⟨z, rfl⟩ := (jMu mK hn e).surjective x
    refine ⟨z, ?_, rfl⟩
    simpa only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right, pkh,
      pkf] using hx
theorem wtu
    (mK : ap7 p) (hn : 1 ≤ n)
    (e : a3f p mK ≃ᵢ Metric.sphere (0 : Qa ℝ (Fin n)) 1) :
    Measure.euclideanHausdorffMeasure n
      {z : AsymptoticCone p mK | alk mK z < 1} =
        ENNReal.ofReal (PoincareMT.RiemannianMetric.axf n) := by
  let E := jMu mK hn e
  have aE4 (s : Set (AsymptoticCone p mK)) :
      Measure.euclideanHausdorffMeasure n (E '' s) = Measure.euclideanHausdorffMeasure n s := by
    simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
      E.hausdorffMeasure_image]
  have hball : E '' {z | alk mK z < 1} =
      Metric.ball (0 : Qa ℝ (Fin n)) 1 := by
    convert wtt mK hn e 1 using 2
    ext z
    exact_mod_cast (Iff.rfl : alk mK z < 1 ↔
      alk mK z < 1)
  rw [← aE4, hball, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    PoincareMT.RiemannianMetric.axf,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]
end Poincare.air.alU
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem wnv
    (hC : kD.{u}) (F : bY n M J)
    {a b : ℝ} (hJ : Icc a b ⊆ interior J)
    (hcomplete : mC (F.metric b))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    (p : M) (r : ℝ) {L : ℝ} (hL : 0 ≤ L)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {x₀ : M}
    (hx₀ : x₀ ∈ (F.metric t₀).ball p r)
    (hR₀ : 0 < (F.connection t₀).aF x₀) :
    ∃ t ∈ Icc a t₀, ∃ x ∈ (F.metric t).ball p r,
      (F.connection t₀).aF x₀ ≤ (F.connection t).aF x ∧
      ((F.metric t).edist p x).toReal +
          2 * L / Real.sqrt ((F.connection t).aF x) ≤
        ((F.metric t₀).edist p x₀).toReal +
          2 * L / Real.sqrt ((F.connection t₀).aF x₀) ∧
      ∀ s ∈ Icc a t, ∀ y ∈ (F.metric s).ball p r,
        ((F.metric s).edist p y).toReal ≤ ((F.metric t).edist p x).toReal +
          L / Real.sqrt ((F.connection t).aF x) →
        (F.connection s).aF y ≤ 4 * (F.connection t).aF x := by
  let S : Set (ℝ × M) := {z | z.1 ∈ Icc a b ∧ z.2 ∈ (F.metric z.1).ball p r}
  let K : Set (ℝ × M) := Icc a b ×ˢ {x | (F.metric b).edist p x ≤ ENNReal.ofReal r}
  let q : ℝ × M → ℝ := fun z => Real.sqrt ((F.connection z.1).aF z.2)
  let radius : ℝ × M → ℝ := fun z => ((F.metric z.1).edist p z.2).toReal
  have hb : b ∈ Icc a b := ⟨ht₀.1.trans ht₀.2, le_rfl⟩
  have hSK : S ⊆ K := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    refine ⟨hs, ?_⟩
    have hball := F.c2c hJ p r hs hb hs.2
      (fun t ht x _ v => m5 t ht x v) hy
    exact (show (F.metric b).edist p y < ENNReal.ofReal r from hball).le
  have hK : Qo K := isCompact_Icc.prod
    ((F.metric b).aEl hcomplete p r)
  have hq : Ql q K := Real.continuous_sqrt.comp_continuousOn
    ((hC.azp n M J F).continuousOn.mono (fun z hz =>
      ⟨interior_subset (hJ hz.1), mem_univ _⟩))
  have hbound : BddAbove (q '' S) := (hK.bddAbove_image hq).mono (image_mono hSK)
  obtain ⟨⟨t, x⟩, htx, htt, hRx, hrad, hlocal⟩ :=
    Poincare.acI.ioC S q radius Prod.fst hbound hL
      (show (t₀, x₀) ∈ S from ⟨ht₀, hx₀⟩) (Real.sqrt_pos.mpr hR₀)
  have hR (s : ℝ) (hs : s ∈ Icc a b) (y : M) :
      0 ≤ (F.connection s).aF y :=
    Finset.sum_nonneg (fun i _ => m5 s hs y _)
  have wnw : (F.connection t₀).aF x₀ ≤
      (F.connection t).aF x := by
    have hsq := sq_le_sq₀ (Real.sqrt_nonneg ((F.connection t₀).aF x₀))
      (Real.sqrt_nonneg ((F.connection t).aF x))
    simpa only [Real.sq_sqrt hR₀.le, Real.sq_sqrt (hR t htx.1 x)] using hsq.mpr hRx
  refine ⟨t, ⟨htx.1.1, htt⟩, x, htx.2, wnw, hrad, ?_⟩
  intro s hs y hy hdist
  have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans htx.1.2⟩
  have h := hlocal (s, y) ⟨hs', hy⟩ hs.2 hdist
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg ((F.connection s).aF y)) h
  dsimp only [q] at hsq
  nlinarith [Real.sq_sqrt (hR s hs' y), Real.sq_sqrt (hR t htx.1 x)]
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem wn3
    (hC : kD.{u}) (F : bY n M J)
    {a t₀ : ℝ} (hJ : Icc a t₀ ⊆ interior J)
    (hcomplete : mC (F.metric t₀))
    (m5 : ∀ t ∈ Icc a t₀, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    (p : M) (r : ℝ) {L α : ℝ} (hL : 0 ≤ L) (hα : 0 < α)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc a t₀) {x₁ : M}
    (hx₁ : x₁ ∈ (F.metric t₁).ball p r)
    (ap3 : α ≤ (F.connection t₁).aF x₁ * (t₁ - a)) :
    ∃ τ ∈ Icc a t₁, ∃ y ∈ (F.metric τ).ball p r,
      ∃ Q : ℝ, Q = (F.connection τ).aF y ∧
        0 < Q ∧ (F.connection t₁).aF x₁ ≤ Q ∧
        α ≤ Q * (τ - a) ∧
        ((F.metric τ).edist p y).toReal + 2 * L / Real.sqrt Q ≤
          ((F.metric t₁).edist p x₁).toReal +
            2 * L / Real.sqrt ((F.connection t₁).aF x₁) ∧
        ∀ s ∈ Icc (τ - α / (2 * Q)) τ, ∀ z ∈ (F.metric s).ball p r,
          ((F.metric s).edist p z).toReal ≤
              ((F.metric τ).edist p y).toReal + L / Real.sqrt Q →
          (F.connection s).aF z ≤ 4 * Q := by
  let S : Set (ℝ × M) := {z | z.1 ∈ Icc a t₀ ∧
    z.2 ∈ (F.metric z.1).ball p r ∧
    α ≤ (F.connection z.1).aF z.2 * (z.1 - a)}
  let K : Set (ℝ × M) := Icc a t₀ ×ˢ
    {x | (F.metric t₀).edist p x ≤ ENNReal.ofReal r}
  let q : ℝ × M → ℝ := fun z =>
    Real.sqrt ((F.connection z.1).aF z.2)
  let radius : ℝ × M → ℝ := fun z =>
    ((F.metric z.1).edist p z.2).toReal
  have htop : t₀ ∈ Icc a t₀ := ⟨ht₁.1.trans ht₁.2, le_rfl⟩
  have hSK : S ⊆ K := by
    rintro ⟨s, z⟩ ⟨hs, hz, _⟩
    refine ⟨hs, ?_⟩
    have hball := F.c2c hJ p r hs htop hs.2
      (fun t ht x _ v => m5 t ht x v) hz
    exact (show (F.metric t₀).edist p z < ENNReal.ofReal r from hball).le
  have hK : Qo K := isCompact_Icc.prod
    ((F.metric t₀).aEl hcomplete p r)
  have hq : Ql q K := Real.continuous_sqrt.comp_continuousOn
    ((hC.azp n M J F).continuousOn.mono (fun z hz =>
      ⟨interior_subset (hJ hz.1), mem_univ _⟩))
  have hbound : BddAbove (q '' S) :=
    (hK.bddAbove_image hq).mono (image_mono hSK)
  have hR (s : ℝ) (hs : s ∈ Icc a t₀) (z : M) :
      0 ≤ (F.connection s).aF z :=
    Finset.sum_nonneg (fun i _ => m5 s hs z _)
  have hR₁ : 0 < (F.connection t₁).aF x₁ := by
    have hta : 0 < t₁ - a := by
      have wn4 : 0 ≤ t₁ - a := sub_nonneg.mpr ht₁.1
      by_contra h
      have : t₁ - a = 0 := le_antisymm (le_of_not_gt h) wn4
      rw [this, mul_zero] at ap3
      linarith
    have hnonneg := hR t₁ ht₁ x₁
    nlinarith
  obtain ⟨⟨τ, y⟩, hτy, htime, evw, hrad, hlocal⟩ :=
    Poincare.acI.ioC S q radius Prod.fst
      hbound hL
      (show (t₁, x₁) ∈ S from ⟨ht₁, hx₁, ap3⟩)
      (Real.sqrt_pos.mpr hR₁)
  have hτ : τ ∈ Icc a t₁ := ⟨hτy.1.1, htime⟩
  have hτ₀ : τ ∈ Icc a t₀ := hτy.1
  have hy : y ∈ (F.metric τ).ball p r := hτy.2.1
  have wn5 : α ≤
      (F.connection τ).aF y * (τ - a) := hτy.2.2
  let Q : ℝ := (F.connection τ).aF y
  have hq₁ : 0 < q (t₁, x₁) := by
    dsimp only [q]
    exact Real.sqrt_pos.mpr hR₁
  have hqτ : 0 < q (τ, y) := lt_of_lt_of_le hq₁ evw
  have hQ : 0 < Q := by
    dsimp only [Q]
    exact Real.sqrt_pos.mp hqτ
  have lHa : α ≤ Q * (τ - a) := by
    simpa only [Q] using wn5
  have hτa : a < τ := by
    have hprod : 0 < Q * (τ - a) := hα.trans_le lHa
    nlinarith [hprod]
  have hfrac : α / (2 * Q) ≤ (τ - a) / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * Q)).2
    nlinarith [lHa]
  have hbase : a ≤ τ - α / (2 * Q) := by linarith
  have hQ₁ : (F.connection t₁).aF x₁ ≤ Q := by
    have aek := mul_self_le_mul_self (Real.sqrt_nonneg
      ((F.connection t₁).aF x₁)) evw
    dsimp only [q] at aek
    nlinarith [Real.sq_sqrt hR₁.le, Real.sq_sqrt hQ.le]
  refine ⟨τ, hτ, y, hy, Q, rfl, hQ, hQ₁, lHa, hrad, ?_⟩
  intro s hs z hz hdist
  have hsτ : s ≤ τ := hs.2
  have hsa : a ≤ s := hbase.trans hs.1
  have jm4 : s ∈ Icc a t₀ :=
    ⟨hsa, hsτ.trans hτ₀.2⟩
  have wn6 :
      α ≤ (F.connection s).aF z * (s - a) ∨
        (F.connection s).aF z * (s - a) < α :=
    by
      rcases lt_or_ge ((F.connection s).aF z * (s - a)) α with h | h
      · exact Or.inr h
      · exact Or.inl h
  rcases wn6 with wn7 | hbelow
  · have be0 : radius (s, z) ≤ radius (τ, y) + L / q (τ, y) := by
      simpa only [radius, q, Q] using hdist
    have bbJ := hlocal (s, z) ⟨jm4, hz, wn7⟩ hsτ be0
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg
      ((F.connection s).aF z)) bbJ
    dsimp only [q, Q] at hsq ⊢
    nlinarith [Real.sq_sqrt (hR s jm4 z), Real.sq_sqrt (hR τ hτy.1 y)]
  · have wn8 : 0 < s - a := by
      have lHb : α / (2 * Q) ≤ s - a := by linarith [hs.1]
      have : 0 < α / (2 * Q) := by positivity
      exact this.trans_le lHb
    have dlj : α ≤ 2 * Q * (s - a) := by
      have lHb : α / (2 * Q) ≤ s - a := by linarith [hs.1]
      have hmul := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * Q)).mp lHb
      nlinarith [hmul]
    have hlt : (F.connection s).aF z * (s - a) <
        (2 * Q) * (s - a) := hbelow.trans_le dlj
    have dl9 : (F.connection s).aF z < 2 * Q := by
      by_contra hnot
      have hle : 2 * Q ≤ (F.connection s).aF z := le_of_not_gt hnot
      have hmul := mul_le_mul_of_nonneg_right hle wn8.le
      linarith
    linarith
end PoincareMT.bY
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
structure b6A : Prop where
  fkA :
    ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      [T3Space M] (g : RiemannianMetric n M) (x y : M),
      letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      letI : Jb (Qa ℝ (Fin n))
          (Qb (𝓡 n) : M → Type _) :=
        ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
      letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
      edist x y = g.edist x y
  phj :
    ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      [T2Space M] [T3Space M] [SecondCountableTopology M],
      ∀ T₀ T₁ : ℝ, T₀ < T₁ →
      ∀ F : bY n M (Set.Ioo T₀ T₁),
      (∀ t ∈ Set.Ioo T₀ T₁, mC (F.metric t)) →
      (∀ t ∈ Set.Ioo T₀ T₁, ∀ x : M,
        aO.aaO (F.connection t) x) →
      (∀ t ∈ Set.Ioo T₀ T₁, ∃ K : ℝ, 0 ≤ K ∧
        ∀ x : M, aO.bEA (F.connection t) K x) →
      ∀ t ∈ Set.Ioo T₀ T₁, ∀ x : M, ∀ v : Qb (𝓡 n) x,
        ∃ dR : ℝ,
          HasDerivWithinAt (fun s ↦ (F.connection s).aF x) dR
            (Set.Ioo T₀ T₁) t ∧
          dR + (F.connection t).aF x / (t - T₀) +
              2 * (mvfderiv (𝓡 n)
                (fun y ↦ (F.connection t).aF y) x) v +
              2 * (F.connection t).e4 x v v ≥ 0
  phk :
    ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      [T2Space M] [T3Space M] [SecondCountableTopology M],
      ∀ T₀ T₁ t₁ t₂ : ℝ, T₀ < t₁ → t₁ < t₂ → t₂ < T₁ →
      ∀ F : bY n M (Set.Ioo T₀ T₁),
      (∀ t ∈ Set.Ioo T₀ T₁, mC (F.metric t)) →
      (∀ t ∈ Set.Ioo T₀ T₁, ∀ x : M,
        aO.aaO (F.connection t) x) →
      (∀ t ∈ Set.Ioo T₀ T₁, ∃ K : ℝ, 0 ≤ K ∧
        ∀ x : M, aO.bEA (F.connection t) K x) →
      ∀ γ : ℝ → M, Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Set.Icc t₁ t₂) →
      ∀ x₁ x₂ : M, γ t₁ = x₁ → γ t₂ = x₂ →
      (F.connection t₂).aF x₂ * (t₂ - T₀) ≥
        (F.connection t₁).aF x₁ * (t₁ - T₀) *
          Real.exp (-b1W F γ t₁ t₂ / 2)
  fkB :
      ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qx M],
      ∀ F : bY n M (Set.Iic 0),
      (∀ t ≤ 0, mC (F.metric t)) →
      (∀ t ≤ 0, ∀ x : M,
        aO.aaO (F.connection t) x) →
      (∀ t ≤ 0, ∃ K : ℝ, 0 ≤ K ∧
        ∀ x : M, aO.bEA (F.connection t) K x) →
      (∀ t ≤ 0, ∃ x : M, (F.connection t).iQ x ≠ 0) →
      ∀ t ≤ 0, ∀ x : M, ∀ v : Qb (𝓡 n) x,
        ∃ dR : ℝ,
          HasDerivWithinAt (fun s ↦ (F.connection s).aF x) dR
            (Set.Iic 0) t ∧
          dR + 2 * (mvfderiv (𝓡 n)
            (fun y ↦ (F.connection t).aF y) x) v +
            2 * (F.connection t).e4 x v v ≥ 0
  lGN :
    ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qx M],
      ∀ F : bY n M (Set.Iic 0),
      (∀ t ≤ 0, mC (F.metric t)) →
      (∀ t ≤ 0, ∀ x : M,
        aO.aaO (F.connection t) x) →
      (∀ t ≤ 0, ∃ K : ℝ, 0 ≤ K ∧
        ∀ x : M, aO.bEA (F.connection t) K x) →
      (∀ t ≤ 0, ∃ x : M, (F.connection t).iQ x ≠ 0) →
      ∀ t₁ t₂ : ℝ, t₁ < t₂ → t₂ ≤ 0 → ∀ γ : ℝ → M,
      Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Set.Icc t₁ t₂) →
      ∀ x₁ x₂ : M, γ t₁ = x₁ → γ t₂ = x₂ →
      (F.connection t₂).aF x₂ ≥
        (F.connection t₁).aF x₁ *
          Real.exp (-b1W F γ t₁ t₂ / 2)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Set Filter Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private theorem fSf
    {J : Set ℝ} {g : ℝ → RiemannianMetric n M}
    (hg : ahF g J)
    {f : ℝ × Qa ℝ (Fin n) → M}
    {p : ℝ × Qa ℝ (Fin n)} (hJ : J ∈ 𝓝 p.1)
    (hf : Qh 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) ∞ f p)
    (v w : ℝ × Qa ℝ (Fin n)) :
    Qr ℝ ∞ (fun z => (g z.1).inner (f z)
      (mfderiv 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) f z v)
      (mfderiv 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) f z w)) p := by
  have hdom : J ×ˢ (univ : Set M) ∈ 𝓝 (p.1, f p) :=
    prod_mem_nhds hJ Filter.univ_mem
  have hfst : Qh 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × Qa ℝ (Fin n) => z.1) p :=
    contDiffAt_fst.contMDiffAt
  have d7 := (hg.contMDiffAt hdom).comp p (hfst.prodMk hf)
  have h := d7.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    (ceO hf v) (ceO hf w)
  have hh := (Bundle.contMDiffAt_totalSpace.mp h).2
  simp at hh
  convert! contMDiffAt_iff_contDiffAt.mp hh using 1
theorem ahF.zpo
    {J : Set ℝ} {g : ℝ → RiemannianMetric n M}
    (hg : ahF g J) (hJ : IsOpen J) (q : M)
    {p : ℝ × Qa ℝ (Fin n)} (ht : p.1 ∈ J)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) (a b : Fin n) :
    Qr ℝ ∞ (fun z : ℝ × Qa ℝ (Fin n) =>
      (g z.1).c7 (extChartAt (𝓡 n) q).symm z.2
        (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)) p := by
  let c := extChartAt (𝓡 n) q
  let f : ℝ × Qa ℝ (Fin n) → M := fun z => c.symm z.2
  have hf {z : ℝ × Qa ℝ (Fin n)} (hz : z.2 ∈ c.target) :
      Qh 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) ∞ f z := by
    have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hz).contMDiffAt
      (extChartAt_target_mem_nhds' hz)
    exact hc.comp z contDiffAt_snd.contMDiffAt
  apply (fSf hg (hJ.mem_nhds ht)
    (hf hp) (0, EuclideanSpace.basisFun (Fin n) ℝ a)
      (0, EuclideanSpace.basisFun (Fin n) ℝ b)).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds' hp)]
    with z hz
  have ha := dNd ((hf hz).mdifferentiableAt (by simp))
    (EuclideanSpace.basisFun (Fin n) ℝ a)
  have hb := dNd ((hf hz).mdifferentiableAt (by simp))
    (EuclideanSpace.basisFun (Fin n) ℝ b)
  rw [← ha, ← hb]
  rfl
private theorem zpp
    {E : Type*} [Qe E] [Qi ℝ E]
    {α : Type*} {l : Filter α} {fseq : α → ℝ × E → ℝ} {f : ℝ × E → ℝ}
    {t : ℝ} {x : E} (hseq : ∀ k, Qr ℝ ∞ (fseq k) (t, x))
    (hf : Qr ℝ ∞ f (t, x)) (r : ℕ)
    (h : Tendsto (fun k => iteratedFDeriv ℝ r (fseq k) (t, x)) l
      (𝓝 (iteratedFDeriv ℝ r f (t, x)))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun y => fseq k (t, y)) x) l
      (𝓝 (iteratedFDeriv ℝ r (fun y => f (t, y)) x)) := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := ℝ) (fun _ : Fin r => ContinuousLinearMap.inr ℝ ℝ E)
  have hs (F : ℝ × E → ℝ) (hF : Qr ℝ ∞ F (t, x)) :
      iteratedFDeriv ℝ r (fun y => F (t, y)) x = P (iteratedFDeriv ℝ r F (t, x)) := by
    ext v
    exact Poincare.Analysis.bPq F hF r v
  simpa only [hs _ hf, hs _ (hseq _), Function.comp_def] using
    P.continuous.continuousAt.tendsto.comp h
private theorem qkT
    {E : Type*} [Qe E] [Qi ℝ E]
    {f : ℝ × E → ℝ} {t : ℝ} {x : E}
    (hf : Qr ℝ ∞ f (t, x)) :
    deriv (fun s => f (s, x)) t =
      iteratedFDeriv ℝ 1 f (t, x) (fun _ => (1, 0)) := by
  have hs : Qs (fun s : ℝ => (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  simpa only [Function.comp_def, iteratedFDeriv_one_apply] using
    ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hs).deriv
theorem lWH
    {α : Type*} {l : Filter α} {J : Set ℝ}
    (aa1 : α → ℝ → RiemannianMetric n M) (g : ℝ → RiemannianMetric n M)
    (hseq : ∀ k, ahF (aa1 k) J) (hg : ahF g J)
    (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J) (x : M)
    (h : ∀ r : ℕ, r ≤ 2 → ∀ a b : Fin n,
      Tendsto (fun k => iteratedFDeriv ℝ r
        (fun z : ℝ × Qa ℝ (Fin n) =>
          (aa1 k z.1).c7 (extChartAt (𝓡 n) x).symm z.2
            (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b)) (t, extChartAt (𝓡 n) x x)) l
        (𝓝 (iteratedFDeriv ℝ r
          (fun z : ℝ × Qa ℝ (Fin n) =>
            (g z.1).c7 (extChartAt (𝓡 n) x).symm z.2
              (EuclideanSpace.basisFun (Fin n) ℝ a)
              (EuclideanSpace.basisFun (Fin n) ℝ b)) (t, extChartAt (𝓡 n) x x)))) :
    (∀ r : ℕ, r ≤ 2 → ∀ a b : Fin n,
      Tendsto (fun k => iteratedFDeriv ℝ r
        (fun y => (aa1 k t).c7 (extChartAt (𝓡 n) x).symm y
          (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) (extChartAt (𝓡 n) x x)) l
        (𝓝 (iteratedFDeriv ℝ r
          (fun y => (g t).c7 (extChartAt (𝓡 n) x).symm y
            (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b)) (extChartAt (𝓡 n) x x)))) ∧
    (∀ a b : Fin n,
      Tendsto (fun k => deriv (fun s => (aa1 k s).c7
        (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x)
        (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)) t) l
        (𝓝 (deriv (fun s => (g s).c7
          (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x)
          (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) t))) := by
  have hreg (G : ℝ → RiemannianMetric n M) (hG : ahF G J)
      (a b : Fin n) := hG.zpo hJ x
        (p := (t, extChartAt (𝓡 n) x x)) ht
        (mem_extChartAt_target x) a b
  constructor
  · intro r hr a b
    exact zpp (fun k => hreg (aa1 k) (hseq k) a b)
      (hreg g hg a b) r (h r hr a b)
  · intro a b
    have h' := (continuous_eval_const (fun _ : Fin 1 =>
      (1, (0 : EuclideanSpace ℝ (Fin n))))).continuousAt.tendsto.comp (h 1 (by omega) a b)
    simpa only [Function.comp_def, ← qkT (hreg g hg a b),
      ← qkT (hreg (aa1 _) (hseq _) a b)] using h'
theorem lWI
    {E : Type*} [Qe E] [Qi ℝ E]
    {α : Type*} {l : Filter α} {fseq : α → E → ℝ} {f : E → ℝ}
    {S : Set E} (r : ℕ)
    (h : ∀ K : Set E, Qo K → K ⊆ S →
      Qy (fun k y => iteratedFDeriv ℝ r (fseq k) y)
        (fun y => iteratedFDeriv ℝ r f y) l K)
    {p : E} (hp : p ∈ S) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fseq k) p) l
      (𝓝 (iteratedFDeriv ℝ r f p)) :=
  (h {p} isCompact_singleton (singleton_subset_iff.mpr hp)).tendsto_at (mem_singleton p)
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem gA5 {g : RiemannianMetric n M}
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (X Y Z W : (x : M) → Qb (𝓡 n) x)
    (hX : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    (hW : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) U)
    {x : M} (hx : x ∈ U) :
    g.inner x (D.abO X Y Z x) (W x) =
      -g.inner x (Z x) (D.abO X Y W x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hmd (A : (y : M) → Qb (𝓡 n) y)
      (hA : Qg (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U)
      {y : M} (hy : y ∈ U) :
      Qk (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% A) y :=
    (hA.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have kJ (A B : (y : M) → Qb (𝓡 n) y)
      (hB : Qg (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U) :
      mvfderiv (𝓡 n)
          (fun y => mvfderiv (𝓡 n) (fun z => g.inner z (Z z) (W z)) y (B y))
          x (A x) =
        g.inner x (D.connection (fun y => D.connection Z y (B y)) x (A x)) (W x) +
        g.inner x (D.connection Z x (B x)) (D.connection W x (A x)) +
        (g.inner x (D.connection Z x (A x)) (D.connection W x (B x)) +
          g.inner x (Z x) (D.connection (fun y => D.connection W y (B y)) x (A x))) := by
    have hBZ := D.baN hU B Z hB hZ
    have hBW := D.baN hU B W hB hW
    have heq :
        (fun y => mvfderiv (𝓡 n) (fun z => g.inner z (Z z) (W z)) y (B y))
          =ᶠ[𝓝 x] (fun y =>
            g.inner y (D.connection Z y (B y)) (W y) +
              g.inner y (Z y) (D.connection W y (B y))) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact D.cbs B Z W (hmd Z hZ hy) (hmd W hW hy)
    have hd :
        mvfderiv (𝓡 n)
            (fun y => mvfderiv (𝓡 n) (fun z => g.inner z (Z z) (W z)) y (B y)) x =
          mvfderiv (𝓡 n) (fun y =>
            g.inner y (D.connection Z y (B y)) (W y) +
              g.inner y (Z y) (D.connection W y (B y))) x := by
      apply ContinuousLinearMap.ext
      intro v
      change mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
          (fun y => mvfderiv (𝓡 n) (fun z => g.inner z (Z z) (W z)) y (B y)) x v =
        mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y =>
          g.inner y (D.connection Z y (B y)) (W y) +
            g.inner y (Z y) (D.connection W y (B y))) x v
      exact congrArg (fun L => L v) (heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)))
    have hp₁ : Qk (𝓡 n) 𝓘(ℝ, ℝ)
        (fun y => g.inner y (D.connection Z y (B y)) (W y)) x :=
      (hmd _ hBZ hx).inner_bundle (hmd W hW hx)
    have hp₂ : Qk (𝓡 n) 𝓘(ℝ, ℝ)
        (fun y => g.inner y (Z y) (D.connection W y (B y))) x :=
      (hmd Z hZ hx).inner_bundle (hmd _ hBW hx)
    rw [hd, mvfderiv_fun_add hp₁ hp₂, add_apply,
      D.cbs A _ W (hmd _ hBZ hx) (hmd W hW hx),
      D.cbs A Z _ (hmd Z hZ hx) (hmd _ hBW hx)]
  have hpair : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (Z y) (W y)) U := hZ.inner_bundle hW
  have hcomm := vOe hU hpair X Y hX hY hx
  rw [D.cbs (VectorField.mlieBracket (𝓡 n) X Y) Z W
    (hmd Z hZ hx) (hmd W hW hx), kJ X Y hY, kJ Y X hX] at hcomm
  delta aO.abO
  simp only [map_sub, sub_apply]
  linarith only [hcomm]
theorem kQe {g : RiemannianMetric n M}
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (X Y Z Z' : (x : M) → Qb (𝓡 n) x)
    (hX : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    (hZ' : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z') U)
    {x : M} (hx : x ∈ U) (dMD : Z x = Z' x) :
    D.abO X Y Z x = D.abO X Y Z' x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  change g.inner x (D.abO X Y Z x) w =
    g.inner x (D.abO X Y Z' x) w
  obtain ⟨V, hV, hw⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) w
  obtain ⟨S, hS, hSopen, hxS⟩ := mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx) hV)
  have hXS := hX.mono fun _ hy => (hS hy).1
  have hYS := hY.mono fun _ hy => (hS hy).1
  have hwS := hw.mono fun _ hy => (hS hy).2
  have hleft := gA5 D hSopen X Y Z
    (FiberBundle.extend (Qa ℝ (Fin n)) w) hXS hYS
    (hZ.mono fun _ hy => (hS hy).1) hwS hxS
  have hright := gA5 D hSopen X Y Z'
    (FiberBundle.extend (Qa ℝ (Fin n)) w) hXS hYS
    (hZ'.mono fun _ hy => (hS hy).1) hwS hxS
  rw [FiberBundle.extend_apply_self] at hleft hright
  rw [hleft, hright, dMD]
theorem bSd {g : RiemannianMetric n M}
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (X Y Z : (x : M) → Qb (𝓡 n) x)
    (hX : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    D.curvature x (X x) (Y x) (Z x) = D.abO X Y Z x := by
  obtain ⟨V, hV, hZE⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n)
      (Qa ℝ (Fin n)) (Z x)
  obtain ⟨S, hS, hSopen, hxS⟩ := mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx) hV)
  have hXS := hX.mono fun _ hy => (hS hy).1
  have hYS := hY.mono fun _ hy => (hS hy).1
  have hZS := hZ.mono fun _ hy => (hS hy).1
  have lzk := hZE.mono fun _ hy => (hS hy).2
  have hXm := (hX.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hYm := (hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hXE := FiberBundle.mdifferentiableAt_extend (𝓡 n)
    (Qa ℝ (Fin n)) (X x)
  have hYE := FiberBundle.mdifferentiableAt_extend (𝓡 n)
    (Qa ℝ (Fin n)) (Y x)
  delta aO.curvature
  trans D.abO X (FiberBundle.extend (Qa ℝ (Fin n)) (Y x))
    (FiberBundle.extend (Qa ℝ (Fin n)) (Z x)) x
  · exact (dNC D hSopen _ _ lzk hxS).pointwise
      hXE hXm (FiberBundle.extend_apply_self _ _)
  trans D.abO X Y (FiberBundle.extend (Qa ℝ (Fin n)) (Z x)) x
  · exact (goQ D hSopen _ _ lzk hxS).pointwise
      hYE hYm (FiberBundle.extend_apply_self _ _)
  exact kQe D hSopen X Y _ Z hXS hYS lzk hZS hxS
    (FiberBundle.extend_apply_self _ _)
end PoincareMT.bY.Local
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
def b4s {M : Type u}
    [Qc M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M}
    (D : aO g) (t : ℝ) : Prop :=
  0 ≤ t ∧
    (∀ x : M, -6 / (1 + 4 * t) ≤ D.aF x) ∧
    (∀ x : M, 0 < D.agn x →
      D.aF x ≥
        2 * D.agn x *
          (Real.log (D.agn x) + Real.log (1 + t) - 3))
def yU1 {M : Type u}
    [Qc M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M]
    {a b : ℝ} (F : bY 3 M (Set.Ico a b)) : Prop :=
  ∀ t ∈ Set.Ico a b, b4s (F.connection t) t
structure ibh {M : Type u}
    [Qc M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M]
    (a b : ℝ)
    (F : bY 3 M (Set.Ico a b)) : Prop where
  daK : yU1 F
  uRi :
    ∀ t ∈ Set.Ico a b, ∀ x : M, ∃ k1 k2 k3 : ℝ,
      k1 ≥ k2 ∧ k2 ≥ k3 ∧
      (F.connection t).a1j x = k3 ∧
      (F.connection t).aF x = 2 * (k1 + k2 + k3) ∧
      (F.connection t).iQ x ^ 2 =
        4 * (k1 ^ 2 + k2 ^ 2 + k3 ^ 2)
  uRj :
    ∀ R₀ : ℝ, ∀ t ∈ Set.Ico a b, ∀ x : M,
      (F.connection t).aF x ≤ R₀ →
      (F.connection t).iQ x ≤
        13 * max R₀ (Real.exp 4)
  uRk :
    Qp (fun R₀ : ℝ => 13 * max R₀ (Real.exp 4))
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem qaO
    [CompactSpace M]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (F : bY 3 M (Set.Ico a b))
    (jo : kD.{u})
    (oC : ∀ x : M,
      -6 / (1 + 4 * a) ≤ (F.connection a).aF x) :
    ∀ t ∈ Set.Ico a b, ∀ x : M,
      -6 / (1 + 4 * t) ≤ (F.connection t).aF x := by
  intro t ht x
  exact jo.oI8 M a b F ha hab oC t ht x
theorem yUh
    {a S X : ℝ} (ha : 0 ≤ a)
    (htrace : -6 / (1 + 4 * a) ≤ 2 * S)
    (hlog : 0 < X →
      2 * X * (Real.log X + Real.log (1 + a) - 3) ≤ 2 * S) :
    (S, X) ∈ Poincare.aPh.b2C a := by
  have mhw : 0 < 1 + 4 * a := by linarith
  have yU2 : -6 ≤ 2 * S * (1 + 4 * a) :=
    (div_le_iff₀ mhw).mp htrace
  have e9m : -3 / (1 + 4 * a) ≤ S := by
    apply (div_le_iff₀ mhw).2
    nlinarith [yU2]
  rw [Poincare.aPh.eyW ha]
  by_cases j8 : Poincare.aPh.cutoff a ≤ X
  · rw [Poincare.aPh.cT1, max_eq_right j8]
    rw [Poincare.aPh.bhM]
    have hX : 0 < X :=
      (Poincare.aPh.ed3 ha).trans_le j8
    nlinarith [hlog hX]
  · rw [Poincare.aPh.cT1,
      max_eq_left (le_of_not_ge j8),
      Poincare.aPh.fpN ha]
    have yU3 : 0 < 1 + a := by linarith
    have aPC : -3 / (1 + a) ≤ -3 / (1 + 4 * a) := by
      apply (div_le_div_iff₀ yU3 mhw).2
      nlinarith
    exact aPC.trans e9m
theorem yUJ
    {t lam mu nu : ℝ} (ht : 0 ≤ t) (hmu : mu ≤ lam) (hnu : nu ≤ mu)
    (wD : (lam + mu + nu, max (-nu) 0) ∈
      Poincare.aPh.b2C t)
    (hX : 0 < max (-nu) 0) :
    2 * max (-nu) 0 * (Real.log (max (-nu) 0) + Real.log (1 + t) - 3) ≤
      2 * (lam + mu + nu) := by
  have htrace : -3 / (1 + t) ≤ lam + mu + nu := wD.1
  have hmem := (Poincare.aPh.eyW ht).mp wD
  have bLc : max (-nu) 0 = -nu := by
    have hneg : 0 < -nu := by
      by_contra h
      have hz : max (-nu) 0 = 0 := max_eq_right (le_of_not_gt h)
      linarith
    exact max_eq_left hneg.le
  have hsum : -3 * max (-nu) 0 ≤ lam + mu + nu := by
    rw [bLc]
    linarith
  by_cases cQ : max (-nu) 0 ≤ 1 / (1 + t)
  · have fnP : Real.log (max (-nu) 0) + Real.log (1 + t) ≤ 0 := by
      have hden : 0 < 1 + t := by linarith
      rw [← Real.log_mul (ne_of_gt hX) hden.ne']
      exact Real.log_nonpos (mul_nonneg (le_of_lt hX) hden.le)
        ((le_div_iff₀ hden).mp cQ)
    have hprod : max (-nu) 0 *
        (Real.log (max (-nu) 0) + Real.log (1 + t) - 3) ≤
        -3 * max (-nu) 0 := by
      have xg :
          Real.log (max (-nu) 0) + Real.log (1 + t) - 3 ≤ 0 := by
        linarith
      have hprod := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hX) xg
      nlinarith [hprod]
    nlinarith
  · have fO : 1 / (1 + t) < max (-nu) 0 := lt_of_not_ge cQ
    by_cases abo : Poincare.aPh.cutoff t ≤ max (-nu) 0
    · have hlog := hmem
      rw [Poincare.aPh.cT1, max_eq_right abo,
        Poincare.aPh.bhM] at hlog
      nlinarith
    · have aAb : max (-nu) 0 ≤ Poincare.aPh.cutoff t :=
        le_of_not_ge abo
      have hconv := ConvexOn.le_max_of_mem_Icc
        (Poincare.aPh.j1u t).convexOn
        (Set.mem_Ici.mpr (by positivity))
        (Set.mem_Ici.mpr (Poincare.aPh.ed3 ht).le)
        ⟨fO.le, aAb⟩
      have hbar : Poincare.aPh.bhM t (max (-nu) 0) ≤
          -3 / (1 + t) := by
        rw [Poincare.aPh.mhn ht,
          Poincare.aPh.fpN ht, max_self] at hconv
        exact hconv
      have hlog := hbar.trans htrace
      rw [Poincare.aPh.bhM] at hlog
      nlinarith
end PoincareMT
end
section
set_option maxHeartbeats 5000000
open scoped Manifold ContDiff Bundle intervalIntegral ENNReal
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
private theorem yVJ {γ : ℝ → M}
    (hγ : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ) :
    Qp (fun s ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n)) (γ s) (jV (n := n) γ s)) := by
  let ι : ℝ → Jh (𝓘(ℝ, ℝ)) ℝ :=
    (tangentBundleModelSpaceHomeomorph (𝓘(ℝ, ℝ))).symm ∘
      (fun s : ℝ ↦ (s, (1 : ℝ)))
  have hι : Qp ι := by
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(ℝ, ℝ)) (n := ∞)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have ht : Qp (tangentMap (𝓘(ℝ, ℝ)) (𝓡 n) γ) :=
    hγ.continuous_tangentMap (by norm_num)
  have hcomp : Qp
      (fun s ↦ tangentMap (𝓘(ℝ, ℝ)) (𝓡 n) γ (ι s)) := ht.comp hι
  have heq : (fun s ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n)) (γ s) (jV (n := n) γ s)) =
      (fun s ↦ tangentMap (𝓘(ℝ, ℝ)) (𝓡 n) γ (ι s)) := by
    funext s
    simp [ι, tangentMap, jV, Bundle.TotalSpace.toProd,
      Function.comp_def] <;> rfl
  rw [heq]
  exact hcomp
private theorem yVK {J : Set ℝ} {F : bY n M J}
    {time : ℝ → ℝ} {γ : ℝ → M} {v w : ∀ s, Qb (𝓡 n) (γ s)}
    {S : Set ℝ}
    (abf : Ql γ S)
    (htime : Qp time)
    (hv : Ql (fun s ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n)) (γ s) (v s)) S)
    (hw : Ql (fun s ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n)) (γ s) (w s)) S)
    (hdom : Set.MapsTo (fun s ↦ (time s, γ s)) S (J ×ˢ Set.univ)) :
    Ql (fun s ↦ (F.metric (time s)).inner (γ s) (v s) (w s)) S := by
  let b : ℝ → M := γ
  let ψ : ∀ s, Qb (𝓡 n) (b s) →L[ℝ]
      Qb (𝓡 n) (b s) →L[ℝ] ℝ :=
    fun s ↦ (F.metric (time s)).inner (b s)
  have hpair : Ql (fun s ↦ (time s, b s)) S :=
    htime.continuousOn.prodMk abf
  have d7 : Ql (fun s ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      (E := fun x : M ↦ Qb (𝓡 n) x →L[ℝ]
        Qb (𝓡 n) x →L[ℝ] ℝ) (b s) (ψ s)) S := by
    exact F.smooth.continuousOn.comp hpair hdom
  have bdo := d7.clm_bundle_apply₂ (F₃ := ℝ)
    (E₃ := Bundle.Trivial M ℝ) hv hw
  intro s hs
  have hs' := bdo s hs
  simp only [FiberBundle.continuousWithinAt_totalSpace] at hs'
  exact hs'.2
private theorem yVL {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {γ : ℝ → M}
    (hγ : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ)
    (jo : kD.{u})
    (hmem : ∀ τ ∈ Set.Icc τ₁ τ₂, T - τ ∈ J) :
    Ql (aBX F T γ) (Set.Icc τ₁ τ₂) := by
  let S : Set ℝ := Set.Icc τ₁ τ₂
  have htime : Qp (fun s : ℝ ↦ T - s) :=
    continuous_const.sub continuous_id
  have abf : Ql γ S := hγ.continuous.continuousOn
  have abx : Ql (fun s ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n)) (γ s) (jV (n := n) γ s)) S :=
    (yVJ hγ).continuousOn
  have hdom : Set.MapsTo (fun s : ℝ ↦ (T - s, γ s)) S (J ×ˢ Set.univ) := by
    intro s hs
    exact ⟨hmem s hs, Set.mem_univ _⟩
  have hscalar : Ql
      (fun s ↦ (F.connection (T - s)).aF (γ s)) S := by
    have hsmooth := jo.azp n M J F
    have hcomp := hsmooth.continuousOn.comp
      (htime.continuousOn.prodMk abf) hdom
    convert hcomp using 1
    funext s
    rfl
  have aOh : Ql
      (fun s ↦ (F.metric (T - s)).inner (γ s)
        (jV (n := n) γ s) (jV (n := n) γ s)) S := by
    exact yVK abf htime abx abx hdom
  have hsum : Ql
      (fun s ↦ (F.connection (T - s)).aF (γ s) +
        (F.metric (T - s)).inner (γ s)
          (jV (n := n) γ s) (jV (n := n) γ s)) S :=
    hscalar.add aOh
  have yT : Ql Real.sqrt S := Real.continuous_sqrt.continuousOn
  exact (yT.mul hsum).congr (fun s hs ↦ by rfl)
theorem yVM {J : Set ℝ} [Qx M] [T3Space M]
    {F : bY n M J} {T τ₁ τ₂ : ℝ}
    (jo : kD.{u}) (hT : T ∈ J)
    (hτ₁ : 0 ≤ τ₁) (aj4 : τ₁ < τ₂)
    (hmem : ∀ τ ∈ Set.Icc τ₁ τ₂, T - τ ∈ J)
    (p₁ p₂ : M) : ∃ p : adA F T τ₁ τ₂,
      p.curve τ₁ = p₁ ∧ p.curve τ₂ = p₂ := by
  let g := F.metric T
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Jb (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hfinite : edist p₁ p₂ ≠ ⊤ := j1G g p₁ p₂
  have hlt : edist p₁ p₂ < ENNReal.ofReal ((edist p₁ p₂).toReal + 1) := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt hfinite]
    linarith
  have abf := Manifold.exists_lt_locally_constant_of_riemannianEDist_lt
    (I := 𝓡 n) (x := p₁) (y := p₂) hlt aj4
  obtain ⟨γ, hγ₁, hγ₂, aFm, caR, igp, igq⟩ := abf
  let p : adA F T τ₁ τ₂ :=
    { curve := γ
      nonnegative := hτ₁
      ordered := aj4
      bhj := hT
      agF := hmem
      continuous := by exact aFm.continuous.continuousOn
      regular := by exact aFm.contMDiffOn
      a1G := by
        have hc := yVL
          (F := F) (T := T) (τ₁ := τ₁) (τ₂ := τ₂) (γ := γ)
          aFm jo hmem
        have hcu : Ql (aBX F T γ)
            (Set.uIcc τ₁ τ₂) := by
          simpa only [Set.uIcc_of_le aj4.le] using hc
        exact hcu.intervalIntegrable }
  refine ⟨p, ?_, ?_⟩
  · exact hγ₁
  · exact hγ₂
end PoincareMT.acL
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem j1I {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : b2D F T τ₁ τ₂ p) {u : ℝ}
    (hu : u ∈ V.toaqx.afZ) :
    V.wJ (Real.sqrt τ₁) u = p.curve τ₁ := by
  rw [V.azL (Real.sqrt τ₁)
    ⟨le_rfl, Real.sqrt_le_sqrt p.ordered.le⟩ u hu, Real.sq_sqrt p.nonnegative]
  exact V.cPC u hu
theorem mhK {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : dey F T τ₁ τ₂ p) {u : ℝ}
    (hu : u ∈ V.toaqx.afZ) :
    V.wJ (Real.sqrt τ₂) u = p.curve τ₂ := by
  rw [V.azL (Real.sqrt τ₂)
    ⟨Real.sqrt_le_sqrt p.ordered.le, le_rfl⟩ u hu,
    Real.sq_sqrt (p.nonnegative.trans p.ordered.le)]
  exact V.gqv u hu
theorem mhL {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (s : ℝ) (x : M)
    (nT : ∀ u ∈ V.afZ, V.wJ s u = x) :
    atq V s = 0 := by
  exact yV2
    (Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩) nT)
theorem gzF
    {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V)
    (s : ℝ) (hs : s ∈ abF τ₁ τ₂) (x : M)
    (nT : ∀ u ∈ V.afZ, V.wJ s u = x) :
    cCU V D s hs = 0 := by
  let E := D.c1o s hs
  have hzero : (0 : ℝ) ∈ V.afZ :=
    ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have aev (u : ℝ) (hu : u ∈ V.afZ) :
      acy (n := n) (V.wJ s) V.afZ u = 0 :=
    yV1 nT hu
  have aFy (u : ℝ) (hu : u ∈ V.afZ) :
      E.extension u (V.wJ s 0) = 0 := by
    have hbase : V.wJ s u = V.wJ s 0 :=
      (nT u hu).trans (nT 0 hzero).symm
    rw [← hbase]
    exact (E.agrees u hu).trans (aev u hu)
  have iJ : (fun u ↦ E.extension u (V.wJ s 0)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ 0 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hzero) aFy
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
  have hderiv : deriv (fun u ↦ E.extension u (V.wJ s 0)) 0 = 0 := by
    rw [iJ.deriv_eq]
    simp
  change deriv (fun u ↦ E.extension u (V.wJ s 0)) 0 +
    (F.connection (T - s ^ 2)).connection (E.extension 0) (V.wJ s 0)
      (acy (n := n) (V.wJ s) V.afZ 0) = 0
  rw [hderiv, aev 0 hzero]
  simp
theorem fQm {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : dey F T τ₁ τ₂ p)
    (D : aHY V.toaqx) :
    cKx V.toaqx D = 0 := by
  have hleft := gzF V.toaqx D
    (Real.sqrt τ₁) ⟨le_rfl, Real.sqrt_le_sqrt p.ordered.le⟩ (p.curve τ₁)
    (fun _ hu ↦ j1I V.tob2D hu)
  have hright := gzF V.toaqx D
    (Real.sqrt τ₂) ⟨Real.sqrt_le_sqrt p.ordered.le, le_rfl⟩ (p.curve τ₂)
    (fun _ hu ↦ mhK V hu)
  simp only [cKx, hleft, hright, map_zero, sub_self]
end PoincareMT.acL
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem yVY {J : Set ℝ} {F : bY n M J}
    {T τ : ℝ} {p q : M} (path : adA F T 0 τ)
    (hp : path.curve 0 = p) (hq : path.curve τ = q)
    (hmin : aEx F T 0 τ path) :
    aat F T p q τ =
      ag4 F T 0 τ path.curve / (2 * Real.sqrt τ) := by
  have asM : IsLeast {L : ℝ |
      ∃ other : adA F T 0 τ,
        other.curve 0 = p ∧ other.curve τ = q ∧
          L = ag4 F T 0 τ other.curve}
      (ag4 F T 0 τ path.curve) := by
    refine ⟨⟨path, hp, hq, rfl⟩, ?_⟩
    rintro L ⟨other, hleft, hright, rfl⟩
    exact hmin other (hleft.trans hp.symm) (hright.trans hq.symm)
  simp only [aat, dif_pos path.ordered, asM.csInf_eq]
theorem yVG {J : Set ℝ} {F : bY n M J}
    {T τ : ℝ} {p q : M}
    (h : ∃ path : adA F T 0 τ,
      path.curve 0 = p ∧ path.curve τ = q ∧
        aEx F T 0 τ path) :
    ∃ path : adA F T 0 τ,
      path.curve 0 = p ∧ path.curve τ = q ∧
        aEx F T 0 τ path ∧
        aat F T p q τ =
          ag4 F T 0 τ path.curve / (2 * Real.sqrt τ) := by
  obtain ⟨path, hp, hq, hmin⟩ := h
  exact ⟨path, hp, hq, hmin, yVY path hp hq hmin⟩
def ed4 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) : a1F p where
  curve := V.ac1
  domain := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH
  acq := V.aKW.preimage (continuous_id.prodMk continuous_const)
  adn := by
    intro s hs
    exact V.aA2 ⟨hs, neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  smooth := V.azM.comp
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hs ↦ hs)
  agrees := by
    intro s hs
    exact (V.azL s hs 0
      ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩).trans (V.at_zero (s ^ 2))
theorem gL7 {T iE τ₁ τ₂ τ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : τ₂ ≤ iE) (hτ : τ ∈ Set.Icc τ₁ τ₂) :
    T - τ ∈ Set.Icc (T - iE) T :=
  ⟨sub_le_sub_left (hτ.2.trans hτ₂) T, sub_le_self T (hτ₁.trans hτ.1)⟩
theorem qbc {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ K : ℝ} (jo : kD.{u})
    (ko : Set.Icc (T - iE) T ⊆ J)
    (hτ₁ : 0 ≤ τ₁) (aj4 : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ iE)
    (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Set.Icc (T - iE) T, ∀ x : M,
      |(F.connection t).iQ x| ≤ K)
    (x : M) (v : Qb (𝓡 n) x) :
    Real.exp (-2 * (n : ℝ) * K * (τ₂ - τ₁)) *
        (F.metric (T - τ₂)).inner x v v ≤ (F.metric (T - τ₁)).inner x v v ∧
      (F.metric (T - τ₁)).inner x v v ≤
        Real.exp (2 * (n : ℝ) * K * (τ₂ - τ₁)) *
          (F.metric (T - τ₂)).inner x v v := by
  have hleft : T - τ₂ ∈ Set.Icc (T - iE) T :=
    gL7 hτ₁ hτ₂ ⟨aj4, le_rfl⟩
  have hright : T - τ₁ ∈ Set.Icc (T - iE) T :=
    gL7 hτ₁ hτ₂ ⟨le_rfl, aj4⟩
  have hdelta : T - τ₁ - (T - τ₂) = τ₂ - τ₁ := by ring
  have mK := jo.aj0 n M J F (T - τ₂) (T - τ₁) K
    (ko hleft) (ko hright) (sub_le_sub_left aj4 T) hK
    (fun t ht x ↦ (le_abs_self _).trans
      (hbound t ⟨hleft.1.trans ht.1, ht.2.trans hright.2⟩ x)) x v
  simpa only [hdelta] using mK
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle BigOperators Matrix Classical
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private theorem qca {f h : M → ℝ} {x : M}
    (heq : f =ᶠ[𝓝 x] h) : mvfderiv (𝓡 n) f x = mvfderiv (𝓡 n) h x := by
  ext W
  change mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) f x W = mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) h x W
  rw [heq.mfderiv_eq]
  rfl
private theorem iEA {ι : Type} (s : Finset ι) (f : ι → M → ℝ)
    {x : M} (hf : ∀ i ∈ s, Qk (𝓡 n) (𝓘(ℝ, ℝ)) (f i) x)
    (W : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y ↦ ∑ i ∈ s, f i y) x W =
      ∑ i ∈ s, mvfderiv (𝓡 n) (f i) x W := by
  induction s using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | @insert i s hi ih =>
    have hsum : Qk (𝓡 n) (𝓘(ℝ, ℝ)) (∑ j ∈ s, f j) x :=
      MDifferentiableAt.sum (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have yXI : (∑ j ∈ s, f j) = (fun y ↦ ∑ j ∈ s, f j y) := by
      funext y
      simp only [Finset.sum_apply]
    rw [yXI] at hsum
    simp only [Finset.sum_insert hi]
    rw [mvfderiv_fun_add (hf i (Finset.mem_insert_self _ _)) hsum]
    simp only [add_apply, ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
private theorem miP {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : M → Matrix ι ι ℝ} {x : M}
    (hG : ∀ i j, Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun y ↦ G y i j) x) :
    Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun y ↦ (G y).det) x := by
  simp only [Matrix.det_apply']
  apply ContMDiffAt.sum
  intro σ _
  apply ContMDiffAt.mul contMDiffAt_const
  exact ContMDiffAt.prod (fun i _ ↦ hG (σ i) i)
private theorem qcb {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : M → Matrix ι ι ℝ} {x : M}
    (hG : ∀ i j, Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun y ↦ G y i j) x)
    (hdet : (G x).det ≠ 0) (i j : ι) :
    Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun y ↦ (G y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  refine ((miP hG).inv₀ hdet).mul ?_
  apply miP (G := fun y ↦ (G y).updateRow j (Pi.single i 1))
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contMDiffAt_const
  · simpa only [Matrix.updateRow_ne ha] using hG a b
private theorem yXJ {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : M → Matrix ι ι ℝ} {x : M}
    (hG : ∀ i j, Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun y ↦ G y i j) x)
    (hGx : G x = 1) (i j : ι) (W : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y ↦ (G y)⁻¹ i j) x W =
      -mvfderiv (𝓡 n) (fun y ↦ G y i j) x W := by
  have hdet : (G x).det ≠ 0 := by rw [hGx, Matrix.det_one]; exact one_ne_zero
  have hGd (a b : ι) := (hG a b).mdifferentiableAt (by simp)
  have hHd (a b : ι) := (qcb hG hdet a b).mdifferentiableAt (by simp)
  have yXK : ∀ᶠ y in 𝓝 x, (G y).det ≠ 0 :=
    (miP hG).continuousAt.eventually_ne hdet
  have heq : (fun y ↦ ∑ k, G y i k * (G y)⁻¹ k j) =ᶠ[𝓝 x]
      (fun _ : M ↦ (1 : Matrix ι ι ℝ) i j) := by
    filter_upwards [yXK] with y hy
    exact congrArg (fun A : Matrix ι ι ℝ ↦ A i j)
      (Matrix.mul_nonsing_inv (G y) (isUnit_iff_ne_zero.mpr hy))
  have hd := congrArg (fun L : Qb (𝓡 n) x →L[ℝ] ℝ ↦ L W)
    (qca heq)
  rw [iEA] at hd
  · simp only [mvfderiv_fun_mul (hGd _ _) (hHd _ _),
      add_apply, smul_apply, smul_eq_mul,
      hGx, inv_one, Matrix.one_apply, mvfderiv_const, zero_apply] at hd
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hd
    linarith
  · intro k _
    exact (hGd i k).mul (hHd k j)
private theorem yXL {x : M} (v : Qb (𝓡 n) x) :
    Qg (𝓡 n) ((𝓡 n).prod (𝓘(ℝ, Qa ℝ (Fin n)))) ∞
      (T% (FiberBundle.extend (Qa ℝ (Fin n)) v))
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x).baseSet := by
  let t := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  intro y hy
  rw [t.contMDiffWithinAt_section _ hy]
  apply (contMDiffWithinAt_const (c := (t ⟨x, v⟩).2)).congr
  · intro z hz
    have h := congrArg (fun p : M × Qa ℝ (Fin n) ↦ p.2)
      (t.apply_mk_symm hz ((t ⟨x, v⟩).2))
    exact h
  · have h := congrArg (fun p : M × Qa ℝ (Fin n) ↦ p.2)
      (t.apply_mk_symm hy ((t ⟨x, v⟩).2))
    exact h
private theorem yXM {g : RiemannianMetric n M} (x y : M)
    (hy : y ∈ (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x).baseSet) :
    ∃ e : Module.Basis (Fin (Module.finrank ℝ (Qb (𝓡 n) x))) ℝ
        (Qb (𝓡 n) y),
      ∀ i, e i = FiberBundle.extend (Qa ℝ (Fin n)) (g.orthonormalBasis x i) y := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let t := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let L := (t.linearEquivAt ℝ x hx).trans (t.linearEquivAt ℝ y hy).symm
  refine ⟨(g.orthonormalBasis x).toBasis.map L, ?_⟩
  intro i
  rfl
set_option maxHeartbeats 800000 in
private theorem yXN {g : RiemannianMetric n M}
    (jo : kD.{u}) (D : aO g) (x : M) :
    let b := g.orthonormalBasis x
    let E := fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (b i)
    let G := fun y ↦ Matrix.of fun i j ↦ g.inner y (E i y) (E j y)
    D.aF =ᶠ[𝓝 x] fun y ↦
      ∑ i, ∑ j, ∑ k, ∑ l, (G y)⁻¹ i j * (G y)⁻¹ k l *
        D.jW y (E i y) (E k y) (E j y) (E l y) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  let t := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  filter_upwards [t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy
  obtain ⟨e, he⟩ := yXM (g := g) x y hy
  obtain ⟨A, hA⟩ := (jo.acO n M g D).1.1 y
  have h := yXj e (g.orthonormalBasis y) A
  simp_rw [← hA] at h
  have hG : Matrix.gram ℝ e = Matrix.of fun i j ↦ g.inner y
      (FiberBundle.extend (Qa ℝ (Fin n)) (g.orthonormalBasis x i) y)
      (FiberBundle.extend (Qa ℝ (Fin n)) (g.orthonormalBasis x j) y) := by
    ext i j
    rw [Matrix.gram_apply, he i, he j]
    rfl
  rw [hG] at h
  have hdec : (fun a b : Fin (Module.finrank ℝ (Qb (𝓡 n) x)) ↦
      Classical.propDecidable (a = b)) =
      instDecidableEqFin (Module.finrank ℝ (Qb (𝓡 n) x)) :=
    Subsingleton.elim _ _
  rw [hdec] at h
  simpa +instances only [aO.aF, aO.e4,
    aO.wX, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    he] using h
private theorem yXO {g : RiemannianMetric n M}
    (jo : kD.{u}) (D : aO g) (x : M)
    (v : Fin 4 → Qb (𝓡 n) x) :
    Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun y ↦ D.wX y
        (fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v i) y)) x := by
  let t := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  apply ((jo.acO n M g D).1.2 t.baseSet t.open_baseSet
    (fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v i))
    (fun i ↦ yXL (v i))).contMDiffAt
  exact t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
private theorem yXP {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : M → Matrix ι ι ℝ) (R : ι → ι → ι → ι → M → ℝ) {x : M}
    (hH : ∀ i j, Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun y ↦ H y i j) x)
    (hR : ∀ i k j l, Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (R i k j l) x)
    (hHx : H x = 1) (W : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y ↦ ∑ i, ∑ j, ∑ k, ∑ l,
        H y i j * H y k l * R i k j l y) x W =
      (∑ i, ∑ j, ∑ k, mvfderiv (𝓡 n) (fun y ↦ H y i j) x W * R i k j k x) +
      (∑ i, ∑ k, ∑ l, mvfderiv (𝓡 n) (fun y ↦ H y k l) x W * R i k i l x) +
      ∑ i, ∑ k, mvfderiv (𝓡 n) (R i k i k) x W := by
  let Q := fun i j k l y ↦ H y i j * H y k l * R i k j l y
  have hQ (i j k l : ι) : Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (Q i j k l) x :=
    ((hH i j).mul (hH k l)).mul (hR i k j l)
  have hS1 (i j k : ι) : Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun y ↦ ∑ l, Q i j k l y) x := ContMDiffAt.sum (fun l _ ↦ hQ i j k l)
  have hS2 (i j : ι) : Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun y ↦ ∑ k, ∑ l, Q i j k l y) x := ContMDiffAt.sum (fun k _ ↦ hS1 i j k)
  have hS3 (i : ι) : Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun y ↦ ∑ j, ∑ k, ∑ l, Q i j k l y) x := ContMDiffAt.sum (fun j _ ↦ hS2 i j)
  have hsum : mvfderiv (𝓡 n) (fun y ↦ ∑ i, ∑ j, ∑ k, ∑ l, Q i j k l y) x W =
      ∑ i, ∑ j, ∑ k, ∑ l, mvfderiv (𝓡 n) (Q i j k l) x W := by
    rw [iEA _ _ (fun i _ ↦ (hS3 i).mdifferentiableAt (by simp))]
    apply Finset.sum_congr rfl
    intro i _
    rw [iEA _ _ (fun j _ ↦ (hS2 i j).mdifferentiableAt (by simp))]
    apply Finset.sum_congr rfl
    intro j _
    rw [iEA _ _ (fun k _ ↦ (hS1 i j k).mdifferentiableAt (by simp))]
    apply Finset.sum_congr rfl
    intro k _
    exact iEA _ _ (fun l _ ↦ (hQ i j k l).mdifferentiableAt (by simp)) W
  have hterm (i j k l : ι) : mvfderiv (𝓡 n) (Q i j k l) x W =
      mvfderiv (𝓡 n) (fun y ↦ H y i j) x W * H x k l * R i k j l x +
      H x i j * mvfderiv (𝓡 n) (fun y ↦ H y k l) x W * R i k j l x +
      H x i j * H x k l * mvfderiv (𝓡 n) (R i k j l) x W := by
    dsimp only [Q]
    have hmid : Qk (𝓡 n) (𝓘(ℝ, ℝ))
        (fun y ↦ H y i j * H y k l) x :=
      ((hH i j).mul (hH k l)).mdifferentiableAt (by simp)
    erw [mvfderiv_fun_mul hmid
      ((hR i k j l).mdifferentiableAt (by simp)),
      mvfderiv_fun_mul ((hH i j).mdifferentiableAt (by simp))
        ((hH k l).mdifferentiableAt (by simp))]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  change mvfderiv (𝓡 n) (fun y ↦ ∑ i, ∑ j, ∑ k, ∑ l, Q i j k l y) x W = _
  rw [hsum]
  simp only [hterm, hHx, Matrix.one_apply, mul_ite, ite_mul,
    zero_mul, mul_zero, one_mul, mul_one, Finset.sum_add_distrib,
    Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
private theorem j17 {V : Type*} [Qe V] [Qw ℝ V]
    {ι : Type} [Fintype ι] (b : Jf ι ℝ V) {d : ℕ}
    (A : MultilinearMap ℝ (fun _ : Fin d ↦ V) ℝ) (v : Fin d → V) (k : Fin d) (w : V) :
    A (Function.update v k w) =
      ∑ j, inner ℝ (b j) w * A (Function.update v k (b j)) := by
  have h := congrArg (A.toLinearMap v k) (b.sum_repr w)
  simpa only [map_sum, map_smul, smul_eq_mul, MultilinearMap.toLinearMap_apply,
    OrthonormalBasis.repr_apply_apply] using h.symm
private theorem qcc {V : Type*} [Qe V] [Qw ℝ V]
    {ι : Type} [Fintype ι] (b : Jf ι ℝ V) (C : ι → V)
    (A : ι → ι → ℝ) (L R : ι → ℝ)
    (hL : ∀ j, (∑ i, inner ℝ (b i) (C j) * A i j) = L j)
    (hR : ∀ i, (∑ j, inner ℝ (b j) (C i) * A i j) = R i) :
    (∑ i, ∑ j, (inner ℝ (C i) (b j) + inner ℝ (b i) (C j)) * A i j) =
      ∑ i, (L i + R i) := by
  simp only [add_mul, Finset.sum_add_distrib]
  have fO : (∑ i, ∑ j, inner ℝ (C i) (b j) * A i j) = ∑ i, R i := by
    apply Finset.sum_congr rfl
    intro i _
    simpa only [real_inner_comm (C i)] using hR i
  have kJ : (∑ i, ∑ j, inner ℝ (b i) (C j) * A i j) = ∑ j, L j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ hL j
  rw [fO, kJ]
  exact add_comm _ _
private theorem yXQ {V : Type*} (u v w z q : V) :
    Function.update ![u, v, w, z] 0 q = ![q, v, w, z] := by
  funext a
  fin_cases a <;> simp
private theorem yXR {V : Type*} (u v w z q : V) :
    Function.update ![u, v, w, z] 1 q = ![u, q, w, z] := by
  funext a
  fin_cases a <;> simp
private theorem qcd {V : Type*} (u v w z q : V) :
    Function.update ![u, v, w, z] 2 q = ![u, v, q, z] := by
  funext a
  fin_cases a <;> simp
private theorem yXS {V : Type*} (u v w z q : V) :
    Function.update ![u, v, w, z] 3 q = ![u, v, w, q] := by
  funext a
  fin_cases a <;> simp
private theorem yXT {V : Type*}
    [Qe V] [Qw ℝ V]
    {ι : Type} [Fintype ι] (b : Jf ι ℝ V) (C : ι → V)
    (A : MultilinearMap ℝ (fun _ : Fin 4 ↦ V) ℝ) :
    (∑ i, ∑ j, ∑ k, (inner ℝ (C i) (b j) + inner ℝ (b i) (C j)) *
      A ![b i, b k, b j, b k]) +
    (∑ i, ∑ k, ∑ l, (inner ℝ (C k) (b l) + inner ℝ (b k) (C l)) *
      A ![b i, b k, b i, b l]) =
      ∑ i, ∑ k, (A ![C i, b k, b i, b k] + A ![b i, C k, b i, b k] +
        A ![b i, b k, C i, b k] + A ![b i, b k, b i, C k]) := by
  have aFt (v : Fin 4 → V) (k : Fin 4) (w : V) := j17 b A v k w
  have h02 (k : ι) : (∑ i, ∑ j,
      (inner ℝ (C i) (b j) + inner ℝ (b i) (C j)) * A ![b i, b k, b j, b k]) =
      ∑ i, (A ![C i, b k, b i, b k] + A ![b i, b k, C i, b k]) := by
    apply qcc b C
    · intro j
      simpa only [yXQ] using
        (aFt ![b j, b k, b j, b k] 0 (C j)).symm
    · intro i
      simpa only [qcd] using
        (aFt ![b i, b k, b i, b k] 2 (C i)).symm
  have h13 (i : ι) : (∑ k, ∑ l,
      (inner ℝ (C k) (b l) + inner ℝ (b k) (C l)) * A ![b i, b k, b i, b l]) =
      ∑ k, (A ![b i, C k, b i, b k] + A ![b i, b k, b i, C k]) := by
    apply qcc b C
    · intro l
      simpa only [yXR] using
        (aFt ![b i, b l, b i, b l] 1 (C l)).symm
    · intro k
      simpa only [yXS] using
        (aFt ![b i, b k, b i, b k] 3 (C k)).symm
  have fO : (∑ i, ∑ j, ∑ k,
      (inner ℝ (C i) (b j) + inner ℝ (b i) (C j)) * A ![b i, b k, b j, b k]) =
      ∑ i, ∑ k, (A ![C i, b k, b i, b k] + A ![b i, b k, C i, b k]) := by
    calc
      _ = ∑ i, ∑ k, ∑ j,
          (inner ℝ (C i) (b j) + inner ℝ (b i) (C j)) * A ![b i, b k, b j, b k] :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j,
          (inner ℝ (C i) (b j) + inner ℝ (b i) (C j)) * A ![b i, b k, b j, b k] :=
        Finset.sum_comm
      _ = _ := by simp_rw [h02]; rw [Finset.sum_comm]
  rw [fO]
  simp_rw [h13]
  simp only [Finset.sum_add_distrib]
  ring
set_option maxHeartbeats 1500000 in
theorem yXU {g : RiemannianMetric n M}
    (jo : kD.{u}) (D : aO g) (x : M)
    (W : Qb (𝓡 n) x) :
    let b := g.orthonormalBasis x
    mvfderiv (𝓡 n) D.aF x W =
      ∑ i, ∑ k, D.j7 D.wX x
        ![W, b i, b k, b i, b k] := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let E := fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (b i)
  let G := fun y ↦ Matrix.of fun i j ↦ g.inner y (E i y) (E j y)
  let H := fun y ↦ (G y)⁻¹
  let R := fun i k j l y ↦ D.jW y (E i y) (E k y) (E j y) (E l y)
  let C := fun i ↦ D.connection (E i) x W
  have hE (i) : Qh (𝓡 n)
      ((𝓡 n).prod (𝓘(ℝ, Qa ℝ (Fin n)))) ∞ (T% (E i)) x :=
    FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (b i)
  have hG (i j) : Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun y ↦ G y i j) x :=
    (hE i).inner_bundle (hE j)
  have hGx : G x = 1 := by
    ext i j
    change g.inner x (E i x) (E j x) = (1 : Matrix _ _ ℝ) i j
    simp only [E, FiberBundle.extend_apply_self, Matrix.one_apply]
    exact b.inner_eq_ite i j
  have hH (i j) : Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun y ↦ H y i j) x :=
    qcb hG (by rw [hGx, Matrix.det_one]; exact one_ne_zero) i j
  have hHx : H x = 1 := by simp only [H, hGx, inv_one]
  have hR (i k j l) : Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (R i k j l) x := by
    simpa only [aO.wX, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] using
      yXO jo D x ![b i, b k, b j, b l]
  have hGd (i j) : mvfderiv (𝓡 n) (fun y ↦ G y i j) x W =
      inner ℝ (C i) (b j) + inner ℝ (b i) (C j) := by
    have hh := D.a7t.mvfderiv_inner_eq
      (FiberBundle.extend (Qa ℝ (Fin n)) W)
      ((hE i).mdifferentiableAt (by simp)) ((hE j).mdifferentiableAt (by simp))
    change mvfderiv (𝓡 n) (fun y ↦ g.inner y (E i y) (E j y)) x
        (FiberBundle.extend (Qa ℝ (Fin n)) W x) =
      g.inner x (D.connection (E i) x (FiberBundle.extend (Qa ℝ (Fin n)) W x))
        (E j x) + g.inner x (E i x)
        (D.connection (E j) x (FiberBundle.extend (Qa ℝ (Fin n)) W x)) at hh
    change mvfderiv (𝓡 n) (fun y ↦ g.inner y (E i y) (E j y)) x W =
      g.inner x (C i) (b j) + g.inner x (b i) (C j)
    simpa only [E, FiberBundle.extend_apply_self] using hh
  have hHd (i j) : mvfderiv (𝓡 n) (fun y ↦ H y i j) x W =
      -(inner ℝ (C i) (b j) + inner ℝ (b i) (C j)) := by
    rw [yXJ hG hGx, hGd]
  obtain ⟨A, hA⟩ := (jo.acO n M g D).1.1 x
  have dzz (u v w z : Qb (𝓡 n) x) : D.jW x u v w z =
      A ![u, v, w, z] := by
    simpa only [aO.wX, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] using hA ![u, v, w, z]
  have hRx (i k j l) : R i k j l x = A ![b i, b k, b j, b l] := by
    simp only [R, E, FiberBundle.extend_apply_self, dzz]
  have hcov (i k) : D.j7 D.wX x
      ![W, b i, b k, b i, b k] = mvfderiv (𝓡 n) (R i k i k) x W -
      (A ![C i, b k, b i, b k] + A ![b i, C k, b i, b k] +
        A ![b i, b k, C i, b k] + A ![b i, b k, b i, C k]) := by
    simp only [aO.j7, hA, Fin.sum_univ_succ,
      Matrix.vecCons, Fin.cons_zero, Fin.cons_succ, ← Fin.cons_update, Fin.update_cons_zero]
    change mvfderiv (𝓡 n) (R i k i k) x W -
      (A ![C i, b k, b i, b k] +
        (A ![b i, C k, b i, b k] +
          (A ![b i, b k, C i, b k] + (A ![b i, b k, b i, C k] + 0)))) = _
    simp only [Matrix.vecCons]
    ring
  have hscalar := yXN jo D x
  have hder := yXP H R hH hR hHx W
  have bn1 := yXT b C A
  change mvfderiv (𝓡 n) D.aF x W =
    ∑ i, ∑ k, D.j7 D.wX x ![W, b i, b k, b i, b k]
  rw [qca hscalar, hder]
  simp only [hHd, hRx, hcov, neg_mul, Finset.sum_neg_distrib]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at bn1 ⊢
  linarith
private theorem yXV (g : RiemannianMetric n M) {d : ℕ}
    (T : r6 n M d) (x : M)
    (a : Fin d → Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
    |T x (fun i ↦ g.orthonormalBasis x (a i))| ≤ g.acp T x := by
  have hs : (T x (fun i ↦ g.orthonormalBasis x (a i))) ^ 2 ≤
      ∑ q : Fin d → Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        (T x (fun i ↦ g.orthonormalBasis x (q i))) ^ 2 :=
    Finset.single_le_sum
      (f := fun q : Fin d → Fin (Module.finrank ℝ (Qb (𝓡 n) x)) ↦
        (T x (fun i ↦ g.orthonormalBasis x (q i))) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
  simpa only [Real.sqrt_sq_eq_abs, RiemannianMetric.acp] using Real.sqrt_le_sqrt hs
private theorem yXW {g : RiemannianMetric n M}
    (D : aO g) (x : M)
    (i j k l : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
    |D.jW x (g.orthonormalBasis x i) (g.orthonormalBasis x j)
      (g.orthonormalBasis x k) (g.orthonormalBasis x l)| ≤ D.iQ x := by
  let A : Fin (Module.finrank ℝ (Qb (𝓡 n) x)) →
      Fin (Module.finrank ℝ (Qb (𝓡 n) x)) →
      Fin (Module.finrank ℝ (Qb (𝓡 n) x)) →
      Fin (Module.finrank ℝ (Qb (𝓡 n) x)) → ℝ :=
    fun a b c d ↦ D.jW x (g.orthonormalBasis x a)
    (g.orthonormalBasis x b) (g.orthonormalBasis x c) (g.orthonormalBasis x d)
  have hs : A i j k l ^ 2 ≤ ∑ a, ∑ b, ∑ c, ∑ d, A a b c d ^ 2 := by
    calc
      A i j k l ^ 2 ≤ ∑ d, A i j k d ^ 2 :=
        Finset.single_le_sum (f := fun d ↦ A i j k d ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
      _ ≤ ∑ c, ∑ d, A i j c d ^ 2 :=
        Finset.single_le_sum (f := fun c ↦ ∑ d, A i j c d ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ k)
      _ ≤ ∑ b, ∑ c, ∑ d, A i b c d ^ 2 :=
        Finset.single_le_sum (f := fun b ↦ ∑ c, ∑ d, A i b c d ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun a ↦ ∑ b, ∑ c, ∑ d, A a b c d ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs, aO.iQ, A] using
    Real.sqrt_le_sqrt hs
theorem yXX {g : RiemannianMetric n M}
    (jo : kD.{u}) (D : aO g) (x : M)
    (W : Qb (𝓡 n) x) :
    |mvfderiv (𝓡 n) D.aF x W| ≤
      (n : ℝ) ^ 3 * D.aah 1 x * Real.sqrt (g.inner x W W) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let T := D.j7 D.wX
  have hT := (jo.acO n M g D).2.2.1 4 D.wX
    (jo.acO n M g D).1
  obtain ⟨A, hA⟩ := hT.1 x
  have hAT (v : Fin 5 → Qb (𝓡 n) x) : T x v = A v := hA v
  have jU (i) : |inner ℝ (b i) W| ≤ ‖W‖ := by
    simpa only [b.norm_eq_one, one_mul] using abs_real_inner_le_norm (b i) W
  have xO (k i j) : |T x ![b k, b i, b j, b i, b j]| ≤
      D.aah 1 x := by
    have h := yXV g T x ![k, i, j, i, j]
    have he : (fun a : Fin 5 ↦ b (![k, i, j, i, j] a)) = ![b k, b i, b j, b i, b j] := by
      funext a
      fin_cases a <;> rfl
    change |T x (fun a ↦ b (![k, i, j, i, j] a))| ≤ _ at h
    rw [he] at h
    exact h
  have hexp (i j) : T x ![W, b i, b j, b i, b j] =
      ∑ k, inner ℝ (b k) W * T x ![b k, b i, b j, b i, b j] := by
    simp only [hAT]
    simpa only [Matrix.vecCons, Fin.update_cons_zero] using
      j17 b A ![W, b i, b j, b i, b j] 0 W
  rw [yXU jo D x W]
  change |∑ i, ∑ j, T x ![W, b i, b j, b i, b j]| ≤ _
  simp_rw [hexp]
  calc
    |∑ i, ∑ j, ∑ k, inner ℝ (b k) W * T x ![b k, b i, b j, b i, b j]| ≤
        ∑ i, ∑ j, ∑ k, |inner ℝ (b k) W * T x ![b k, b i, b j, b i, b j]| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
          Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        ∑ _j : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
          ∑ _k : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
            ‖W‖ * D.aah 1 x := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul (jU k) (xO k i j) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by
      have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n := finrank_euclideanSpace_fin
      have hnorm : ‖W‖ = Real.sqrt (g.inner x W W) := norm_eq_sqrt_real_inner W
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul, hnorm]
      ring
theorem yXY {g : RiemannianMetric n M}
    (jo : kD.{u}) (D : aO g) (x : M)
    (W : Qb (𝓡 n) x) :
    |D.e4 x W W| ≤ (n : ℝ) ^ 3 * D.iQ x * g.inner x W W := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  obtain ⟨A, hA⟩ := (jo.acO n M g D).1.1 x
  have dzz (u v w z : Qb (𝓡 n) x) : D.jW x u v w z =
      A ![u, v, w, z] := by
    simpa only [aO.wX, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] using hA ![u, v, w, z]
  have jU (i) : |inner ℝ (b i) W| ≤ ‖W‖ := by
    simpa only [b.norm_eq_one, one_mul] using abs_real_inner_le_norm (b i) W
  have h0 (i) : A ![W, b i, W, b i] =
      ∑ j, inner ℝ (b j) W * A ![b j, b i, W, b i] := by
    simpa only [Matrix.vecCons, Fin.update_cons_zero] using
      j17 b A ![W, b i, W, b i] 0 W
  have h2 (i j) : A ![b j, b i, W, b i] =
      ∑ k, inner ℝ (b k) W * A ![b j, b i, b k, b i] := by
    simpa only [qcd] using
      j17 b A ![b j, b i, W, b i] 2 W
  have hexp (i) : D.jW x W (b i) W (b i) =
      ∑ j, ∑ k, inner ℝ (b j) W * inner ℝ (b k) W *
        D.jW x (b j) (b i) (b k) (b i) := by
    simp_rw [dzz]
    rw [h0]
    simp only [h2, Finset.mul_sum, mul_assoc]
  change |∑ i, D.jW x W (b i) W (b i)| ≤ _
  simp_rw [hexp]
  calc
    |∑ i, ∑ j, ∑ k, inner ℝ (b j) W * inner ℝ (b k) W *
        D.jW x (b j) (b i) (b k) (b i)| ≤
        ∑ i, ∑ j, ∑ k, |inner ℝ (b j) W * inner ℝ (b k) W *
          D.jW x (b j) (b i) (b k) (b i)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
          Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        ∑ _j : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
          ∑ _k : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
            (‖W‖ * ‖W‖) * D.iQ x := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      simp only [abs_mul]
      exact mul_le_mul
        (mul_le_mul (jU j) (jU k) (abs_nonneg _) (norm_nonneg _))
        (yXW D x j i k i) (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n := finrank_euclideanSpace_fin
      have hnorm : g.inner x W W = ‖W‖ ^ 2 := real_inner_self_eq_norm_sq W
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul, hnorm]
      ring
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem dVR {I : Set ℝ} {γ : ℝ → M}
    {Y : ∀ s, Qb (𝓡 n) (γ s)}
    (E : agB I γ Y) {s : ℝ} {x : M}
    (h : (s, x) ∈ E.domain) : Jg ℝ (fun r ↦ E.extension r x) s := by
  let : Qe (Qb (𝓡 n) x) :=
    inferInstanceAs (Qe (Qa ℝ (Fin n)))
  let : Qi ℝ (Qb (𝓡 n) x) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hmap := (E.smooth _ h).contMDiffAt (E.acq.mem_nhds h)
  have sO : Qh (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun r ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) x
        (E.extension r x)) s :=
    hmap.comp s (f := fun r : ℝ ↦ (r, x)) (contMDiffAt_id.prodMk contMDiffAt_const)
  have hc : Qr ℝ ∞
      (fun r ↦ e.continuousLinearMapAt ℝ x (E.extension r x)) s := by
    simpa only [e.continuousLinearMapAt_apply_of_mem ℝ hx] using
      (Bundle.contMDiffAt_totalSpace.mp sO).2.contDiffAt
  have hi := (e.symmL ℝ x).contDiff.contDiffAt.comp s hc
  simpa only [Function.comp_def, e.symmL_continuousLinearMapAt hx] using
    hi.differentiableAt (by norm_num)
theorem deA {I : Set ℝ} {γ : ℝ → M}
    {Y : ∀ s, Qb (𝓡 n) (γ s)}
    (E : agB I γ Y) {s : ℝ} {x : M}
    (h : (s, x) ∈ E.domain) :
    Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y
        (E.extension s y)) x :=
  ((E.smooth _ h).contMDiffAt (E.acq.mem_nhds h)).comp x
    (contMDiffAt_const.prodMk contMDiffAt_id)
theorem fpS {I : Set ℝ} {γ : ℝ → M}
    {Y : ∀ s, Qb (𝓡 n) (γ s)}
    (E : agB I γ Y) {f c : ℝ → ℝ} {z : ℝ × M}
    (h : (f z.1, z.2) ∈ E.domain)
    (hf : Qr ℝ ∞ f z.1) (hc : Qr ℝ ∞ c z.1) :
    Qh ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun w : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) w.2
        (c w.1 • E.extension (f w.1) w.2)) z := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) z.2
  have hmap := ((E.smooth _ h).contMDiffAt (E.acq.mem_nhds h)).comp z
    ((hf.contMDiffAt.comp z contMDiffAt_fst).prodMk contMDiffAt_snd)
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_snd, ?_⟩
  have jU := (Bundle.contMDiffAt_totalSpace.mp hmap).2
  have hprod := (hc.contMDiffAt.comp z contMDiffAt_fst).smul jU
  apply hprod.congr_of_eventuallyEq
  have iJ : ∀ᶠ w : ℝ × M in 𝓝 z, w.2 ∈ e.baseSet :=
    continuous_snd.continuousAt (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ _))
  filter_upwards [iJ] with w hw
  change (e ⟨w.2, c w.1 • E.extension (f w.1) w.2⟩).2 =
    c w.1 • (e ⟨w.2, E.extension (f w.1) w.2⟩).2
  simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hw, map_smul]
theorem f1w {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂) {s : ℝ}
    (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    acy (n := n) (aB2 p.curve)
        (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) s =
      (2 * s) • acy (n := n) p.curve (Set.Ioo τ₁ τ₂) (s ^ 2) := by
  have hτ := (b2E p.nonnegative hs).2
  have hreg := (p.regular _ hτ).contMDiffAt (isOpen_Ioo.mem_nhds hτ)
  simp only [acy, mfderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs),
    mfderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hτ)]
  exact edJ (hreg.mdifferentiableAt one_ne_zero)
theorem miz {a b τ : ℝ} (ha : 0 ≤ a)
    (hτ : τ ∈ Set.Ioo a b) :
    0 < τ ∧ Real.sqrt τ ∈ Set.Ioo (Real.sqrt a) (Real.sqrt b) := by
  have hpos := ha.trans_lt hτ.1
  exact ⟨hpos, Real.sqrt_lt_sqrt ha hτ.1, Real.sqrt_lt_sqrt hpos.le hτ.2⟩
noncomputable def gMk {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂)
    (E : agB (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
      (aB2 p.curve)
      (acy (n := n) (aB2 p.curve)
        (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)))) :
    agB (Set.Ioo τ₁ τ₂) p.curve
      (acy (n := n) p.curve (Set.Ioo τ₁ τ₂)) where
  extension τ y := (2 * Real.sqrt τ)⁻¹ • E.extension (Real.sqrt τ) y
  domain := {z : ℝ × M | 0 < z.1 ∧ (Real.sqrt z.1, z.2) ∈ E.domain}
  acq := (isOpen_lt continuous_const continuous_fst).inter
    (E.acq.preimage ((Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd))
  arY τ hτ := by
    have hs := miz p.nonnegative hτ
    refine ⟨hs.1, ?_⟩
    simpa only [aB2, Real.sq_sqrt hs.1.le] using
      E.arY _ hs.2
  smooth z hz := by
    apply ContMDiffAt.contMDiffWithinAt
    apply fpS E
      (f := Real.sqrt) (c := fun τ ↦ (2 * Real.sqrt τ)⁻¹) hz.2
      (Real.contDiffAt_sqrt hz.1.ne')
    exact (contDiffAt_const.mul (Real.contDiffAt_sqrt hz.1.ne')).inv
      (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hz.1).ne')
  agrees τ hτ := by
    have hs := miz p.nonnegative hτ
    have hsq := Real.sq_sqrt hs.1.le
    have he := E.agrees _ hs.2
    change E.extension (Real.sqrt τ) (p.curve ((Real.sqrt τ) ^ 2)) = _ at he
    have hv := f1w p hs.2
    rw [hv, hsq] at he
    rw [he, smul_smul, inv_mul_cancel₀, one_smul]
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hs.1).ne'
theorem yW2 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂)
    (E : agB (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
      (aB2 p.curve)
      (acy (n := n) (aB2 p.curve)
        (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)))) {s : ℝ}
    (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    (4 * s ^ 2) • deriv
        (fun r ↦ (gMk p E).extension r (p.curve (s ^ 2))) (s ^ 2) =
      deriv (fun r ↦ E.extension r (p.curve (s ^ 2))) s -
        (2 : ℝ) • acy (n := n) p.curve (Set.Ioo τ₁ τ₂) (s ^ 2) := by
  let : Qe (Qb (𝓡 n) (p.curve (s ^ 2))) :=
    inferInstanceAs (Qe (Qa ℝ (Fin n)))
  let : Qi ℝ (Qb (𝓡 n) (p.curve (s ^ 2))) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
  have hpos := (b2E p.nonnegative hs).1
  have hs0 := hpos.ne'
  have yT : Qs Real.sqrt (2 * s)⁻¹ (s ^ 2) := by
    simpa only [Real.sqrt_sq hpos.le, one_div] using
      Real.hasDerivAt_sqrt (pow_ne_zero 2 hs0)
  have hinv : Qs (fun r : ℝ ↦ (2 * Real.sqrt r)⁻¹)
      (-(2 * (2 * s)⁻¹) / (2 * s) ^ 2) (s ^ 2) := by
    convert! (yT.const_mul 2).inv (by simp [Real.sqrt_sq hpos.le, hs0]) using 1
    simp only [Real.sqrt_sq hpos.le]
  have htime := dVR E (E.arY s hs)
  have he : Qs (fun r ↦ E.extension r (p.curve (s ^ 2)))
      (deriv (fun r ↦ E.extension r (p.curve (s ^ 2))) s) (Real.sqrt (s ^ 2)) := by
    simpa only [Real.sqrt_sq hpos.le, aB2] using htime.hasDerivAt
  have hd : deriv
      (fun r ↦ (2 * Real.sqrt r)⁻¹ • E.extension (Real.sqrt r) (p.curve (s ^ 2)))
      (s ^ 2) =
        (2 * s)⁻¹ • (2 * s)⁻¹ • deriv (fun r ↦ E.extension r (p.curve (s ^ 2))) s +
          (-(2 * (2 * s)⁻¹) / (2 * s) ^ 2) • E.extension s (p.curve (s ^ 2)) := by
    simpa only [Pi.smul_def', Function.comp_def, Real.sqrt_sq hpos.le] using
      (hinv.smul (he.scomp (s ^ 2) yT)).deriv
  have hagree := E.agrees s hs
  rw [f1w p hs] at hagree
  change E.extension s (p.curve (s ^ 2)) = _ at hagree
  have hc₁ : (4 * s ^ 2) * ((2 * s)⁻¹ * (2 * s)⁻¹) = 1 := by
    field_simp [hs0]
    ring
  have hc₂ : (4 * s ^ 2) * (-(2 * (2 * s)⁻¹) / (2 * s) ^ 2 * (2 * s)) = -2 := by
    field_simp [hs0]
    ring
  change (4 * s ^ 2) • deriv
    (fun r ↦ (2 * Real.sqrt r)⁻¹ • E.extension (Real.sqrt r) (p.curve (s ^ 2))) (s ^ 2) = _
  rw [hd]
  simp only [hagree, smul_add, smul_smul,
    hc₁, hc₂, one_smul, neg_smul, sub_eq_add_neg]
theorem yW3 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂)
    (E : agB (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
      (aB2 p.curve)
      (acy (n := n) (aB2 p.curve)
        (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)))) {s : ℝ}
    (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    (4 * s ^ 2) • (F.connection (T - s ^ 2)).connection
        ((gMk p E).extension (s ^ 2)) (p.curve (s ^ 2))
        (acy (n := n) p.curve (Set.Ioo τ₁ τ₂) (s ^ 2)) =
      (F.connection (T - s ^ 2)).connection (E.extension s) (p.curve (s ^ 2))
        (acy (n := n) (aB2 p.curve)
          (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) s) := by
  have hpos := (b2E p.nonnegative hs).1
  have oD := (deA E (E.arY s hs)).mdifferentiableAt
    (by norm_num)
  have hcov := (F.connection (T - s ^ 2)).connection.isCovariantDerivativeOn.smul_const
    (2 * s)⁻¹ oD
  dsimp only [aB2] at hcov
  change (4 * s ^ 2) • (F.connection (T - s ^ 2)).connection
    (fun y ↦ (2 * Real.sqrt (s ^ 2))⁻¹ • E.extension (Real.sqrt (s ^ 2)) y)
    (p.curve (s ^ 2)) _ = _
  rw [Real.sqrt_sq hpos.le, f1w p hs]
  change (4 * s ^ 2) • (F.connection (T - s ^ 2)).connection
    ((2 * s)⁻¹ • E.extension s) (p.curve (s ^ 2)) _ = _
  rw [hcov]
  simp only [smul_apply, map_smul, smul_smul]
  congr 1
  field_simp [hpos.ne']
  ring
theorem yW4 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂)
    (E : agB (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
      (aB2 p.curve)
      (acy (n := n) (aB2 p.curve)
        (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)))) {s : ℝ}
    (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    ajM F (fun r ↦ T - r ^ 2)
        (aB2 p.curve)
        (acy (n := n) (aB2 p.curve)
          (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)))
        (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) E s =
      (2 : ℝ) • acy (n := n) p.curve (Set.Ioo τ₁ τ₂) (s ^ 2) +
        (4 * s ^ 2) • ajM F (fun r ↦ T - r) p.curve
          (acy (n := n) p.curve (Set.Ioo τ₁ τ₂))
          (Set.Ioo τ₁ τ₂) (gMk p E) (s ^ 2) := by
  simp only [ajM, smul_add]
  rw [yW2 p E hs, yW3 p E hs]
  abel
theorem j11 (jo : kD.{u})
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    (c : ℝ) (v w : Qb (𝓡 n) x) :
    D.e4 x (c • v) w = c * D.e4 x v w := by
  obtain ⟨A, hA⟩ := ((jo.acO n M g D).2.1).1 x
  have heval : ∀ v w : Qb (𝓡 n) x, D.e4 x v w = A ![v, w] := by
    intro v w
    simpa only [aO.v9, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hA ![v, w]
  rw [heval, heval]
  simpa only [smul_eq_mul, Matrix.vecCons] using A.cons_smul ![w] c v
theorem yW5 (jo : kD.{u})
    {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂)
    (E : agB (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
      (aB2 p.curve)
      (acy (n := n) (aB2 p.curve)
        (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)))) {s : ℝ}
    (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (W : Qb (𝓡 n) (p.curve (s ^ 2))) :
    aUN F T (aB2 p.curve)
        (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) E s W =
      (4 * s ^ 2) * f1i F T p.curve (Set.Ioo τ₁ τ₂)
        (gMk p E) (s ^ 2) W := by
  have hs0 := (b2E p.nonnegative hs).1.ne'
  let G := (F.metric (T - s ^ 2)).inner (p.curve (s ^ 2))
  let X := acy (n := n) p.curve (Set.Ioo τ₁ τ₂) (s ^ 2)
  let A := ajM F (fun r ↦ T - r) p.curve
    (acy (n := n) p.curve (Set.Ioo τ₁ τ₂))
    (Set.Ioo τ₁ τ₂) (gMk p E) (s ^ 2)
  have d7 : G ((2 : ℝ) • X + (4 * s ^ 2) • A) W =
      2 * G X W + (4 * s ^ 2) * G A W := by
    rw [G.map_add, G.map_smul, G.map_smul]
    rfl
  unfold aUN f1i
  rw [yW4 p E hs, f1w p hs]
  rw [j11 jo]
  unfold cJL aB2
  rw [d7]
  field_simp [hs0]
  ring
theorem qbo {J : Set ℝ}
    {F : bY n M J} {T τ₁ τ₂ : ℝ} (jo : kD.{u})
    (p : adA F T τ₁ τ₂)
    (E : agB (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
      (aB2 p.curve)
      (acy (n := n) (aB2 p.curve)
        (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))))
    (heq : ∀ s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂),
      aTN F T (aB2 p.curve)
        (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) E s) :
    ccp F T τ₁ τ₂ p := by
  refine ⟨gMk p E, ?_⟩
  intro τ hτ W
  have hs := miz p.nonnegative hτ
  have hsq := Real.sq_sqrt hs.1.le
  have hr := yW5 jo p E hs.2 W
  rw [heq _ hs.2 W, hsq] at hr
  exact (mul_eq_zero.mp hr.symm).resolve_left (mul_ne_zero (by norm_num) hs.1.ne')
end PoincareMT.acL
end
end
section
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.Variation.Geometry
  (gL9)
end PoincareMT.acL
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qx M] {J : Set ℝ} {F : bY n M J}
  {T iE τ : ℝ} {p q : M}
theorem cve (hL : an6 F T iE)
    (hτ : 0 < τ) (hmax : τ ≤ iE) (c : adA F T 0 τ)
    (hc0 : c.curve 0 = p) (hcτ : c.curve τ = q) :
    aat F T p q τ ≤ ag4 F T 0 τ c.curve / (2 * Real.sqrt τ) := by
  obtain ⟨a, ha0, haτ, hmin, hvalue⟩ := hL.c0N τ hτ hmax p q
  rw [hvalue]
  exact div_le_div_of_nonneg_right
    (hmin c (hc0.trans ha0.symm) (hcτ.trans haτ.symm))
    (mul_nonneg zero_le_two (Real.sqrt_nonneg τ))
theorem mkW (hL : an6 F T iE)
    (hτ : 0 < τ) (hmax : τ ≤ iE) (c : adA F T 0 τ)
    (hc0 : c.curve 0 = p) (hcτ : c.curve τ = q)
    (hc : aEx F T 0 τ c) :
    aat F T p q τ = ag4 F T 0 τ c.curve / (2 * Real.sqrt τ) := by
  obtain ⟨a, ha0, haτ, hmin, hvalue⟩ := hL.c0N τ hτ hmax p q
  have heq : ag4 F T 0 τ a.curve = ag4 F T 0 τ c.curve :=
    le_antisymm (hmin c (hc0.trans ha0.symm) (hcτ.trans haτ.symm))
      (hc a (ha0.trans hc0.symm) (haτ.trans hcτ.symm))
  exact hvalue.trans (congrArg (fun a : ℝ ↦ a / (2 * Real.sqrt τ)) heq)
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qx M] [T3Space M] [SecondCountableTopology M]
theorem mjw {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T iE : ℝ) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (k : ℕ) (b : ℝ) (_hb : 0 ≤ b) (hbmax : b < iE) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Set.Icc 0 b, ∀ x : M,
      (F.connection (T - τ)).aah k x ≤ C := by
  obtain ⟨K, _hK, hbound⟩ := acn.2
  let K0 : ℝ := max K 1
  have hK0 : 0 < K0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let a : ℝ := T - iE
  let α : ℝ := iE * K0
  have hα : 0 < α := mul_pos aaJ hK0
  have fiX : ∀ t ∈ Set.Icc 0 iE, a + t ∈ Set.Icc (T - iE) T := by
    intro t ht
    dsimp [a]
    constructor <;> linarith [ht.1, ht.2]
  have htime : ∀ t ∈ Set.Icc 0 iE, a + t ∈ J :=
    fun t ht ↦ ko (fiX t ht)
  let G := y7A F a iE aaJ htime
  have hcomplete : mC (G.metric 0) :=
    acn.1 (a + 0) (fiX 0 ⟨le_rfl, aaJ.le⟩)
  have a1t : ∀ t ∈ Set.Icc 0 iE, ∀ x : M,
      (G.connection t).iQ x ≤ K0 := by
    intro t ht x
    exact ((le_abs_self _).trans (hbound (a + t) (fiX t ht) x)).trans (le_max_left _ _)
  have y84 : iE ≤ α / K0 := by
    dsimp [α]
    rw [mul_div_cancel_right₀ _ hK0.ne']
  obtain ⟨C0, hC0, aWf⟩ :=
    jo.bfE n k K0 α 2 hK0 hα (by norm_num)
  let δ : ℝ := iE - b
  have hδ : 0 < δ := sub_pos.mpr hbmax
  have aoK : 0 < δ ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hδ _
  refine ⟨C0 / δ ^ ((k : ℝ) / 2), div_pos hC0 aoK, ?_⟩
  intro τ hτ x
  have hx : x ∈ (G.metric 0).ball x (2 / 2) := by
    letI : MetricSpace M := btR (G.metric 0)
    change edist x x < ENNReal.ofReal (2 / 2)
    norm_num
  have ht : iE - τ ∈ Set.Ioc 0 iE := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have he := aWf M iE aaJ y84 G x
    (bri (G.metric 0) hcomplete x 2)
    (fun t ht y _hy ↦ a1t t ht y) (iE - τ) ht x hx
  have aXZ : a + (iE - τ) = T - τ := by dsimp [a]; ring
  change (F.connection (a + (iE - τ))).aah k x ≤
    C0 / (iE - τ) ^ ((k : ℝ) / 2) at he
  rw [aXZ] at he
  apply he.trans
  apply div_le_div_of_nonneg_left hC0.le aoK
  apply Real.rpow_le_rpow hδ.le
  · dsimp [δ]
    linarith [hτ.2]
  · positivity
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE τ s : ℝ}
theorem mk9 (jo : kD.{u})
    (ko : Set.Icc (T - iE) T ⊆ J) (hmax : τ ≤ iE)
    (hs : s ∈ Set.Icc 0 τ) (x : M) :
    HasDerivWithinAt (fun r ↦ (F.connection (T - r)).aF x)
      (-((F.connection (T - s)).laplacian (F.connection (T - s)).aF x +
        2 * (F.connection (T - s)).z6 x)) (Set.Icc 0 τ) s := by
  have hmap : Set.MapsTo (fun r : ℝ ↦ T - r) (Set.Icc 0 τ) J := by
    intro r hr
    exact ko ⟨sub_le_sub_left (hr.2.trans hmax) T, sub_le_self T hr.1⟩
  have ay2 := jo.ay4 n M J F (T - s) (hmap hs) x
  have lB : HasDerivWithinAt (fun r : ℝ ↦ T - r) (-1) (Set.Icc 0 τ) s := by
    simpa using ((hasDerivAt_id s).const_sub T).hasDerivWithinAt
  simpa only [Function.comp_def, mul_neg_one] using ay2.comp s lB hmap
theorem y8B (jo : kD.{u})
    (ko : Set.Icc (T - iE) T ⊆ J) {p q : M}
    (r : aZQ F T iE p q τ) (hs : s ∈ Set.Ioo 0 τ) :
    r.bI3 s =
      -((F.connection (T - s)).laplacian (F.connection (T - s)).aF
          (r.path.curve s) + 2 * (F.connection (T - s)).z6 (r.path.curve s)) := by
  have hmem : s ∈ Set.Icc 0 τ := ⟨hs.1.le, hs.2.le⟩
  have hspec := r.ijX s hs
  have wL := mk9 (F := F) jo ko r.ad4.le
    hmem (r.path.curve s)
  have hunique := (uniqueDiffOn_Icc r.ai5) s hmem
  exact (hspec.derivWithin hunique).symm.trans (wL.derivWithin hunique)
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
export PoincareMT.aaE.Variation.Geometry
  (iDM d6j qgl)
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.xT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem qfu {g : RiemannianMetric n M}
    (D : aO g) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V)
    (p : M) (γ : ℝ → M) (s : ℝ) (H : ℝ → (x : M) → Qb (𝓡 n) x)
    (hq : γ s ∈ (trivializationAt V (Qb (𝓡 n) : M → Type _) p).baseSet)
    (hH : Qk ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n))
      (fun z : ℝ × M ↦ Bundle.TotalSpace.mk' V z.2 (H z.1 z.2)) (s, γ s))
    (hγ : Qk (𝓘(ℝ, ℝ)) (𝓡 n) γ s) :
    let e := trivializationAt V (Qb (𝓡 n) : M → Type _) p
    deriv (fun t ↦ H t (γ s)) s + D.connection (H s) (γ s) (jV γ s) =
      ∑ i, (e.localFrameCoeff (𝓡 n) b i (γ s) (H s (γ s)) •
        D.connection (e.localFrame b i) (γ s) (jV γ s) +
        deriv (fun t ↦ e.localFrameCoeff (𝓡 n) b i (γ t) (H t (γ t))) s •
          e.localFrame b i (γ s)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let e := trivializationAt V (Qb (𝓡 n) : M → Type _) p
  have ag1 : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (H s)) (γ s) :=
    hH.comp (γ s) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have htime := y4L g b p (γ s) s H hq hH
  have hconn := y7f D b p (γ s) hq (H s) ag1 (jV γ s)
  dsimp only at htime hconn ⊢
  rw [htime.deriv, hconn, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hchain := gLY
    (fun z : ℝ × M ↦ e.localFrameCoeff (𝓡 n) b i z.2 (H z.1 z.2)) γ s
    (mj8 b p (γ s) s H hq hH i) hγ
  change _ = e.localFrameCoeff (𝓡 n) b i (γ s) (H s (γ s)) •
      D.connection (e.localFrame b i) (γ s) (jV γ s) +
      deriv (fun t ↦ e.localFrameCoeff (𝓡 n) b i (γ t) (H t (γ t))) s •
        e.localFrame b i (γ s)
  rw [hchain.deriv, add_smul]
  abel
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {E : Type v} [Qe E] [Qi ℝ E]
noncomputable def h6o (f : E × ℝ → M) (z : E × ℝ) : Jh (𝓡 n) M :=
  aQr (n := n) (fun s ↦ f (z.1, s)) z.2
set_option backward.isDefEq.respectTransparency false in
theorem y9P (f : E × ℝ → M) (z : E × ℝ)
    (hf : Qk (𝓘(ℝ, E × ℝ)) (𝓡 n) f z) :
    jV (n := n) (fun s ↦ f (z.1, s)) z.2 =
      (mfderiv (𝓘(ℝ, E × ℝ)) (𝓡 n) f z) (0, 1) := by
  let i : ℝ → E × ℝ := fun s ↦ (z.1, s)
  have hi : HasFDerivAt i
      ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  change (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (f ∘ i) z.2) 1 = _
  rw [mfderiv_comp z.2 (show MDifferentiableAt (𝓘(ℝ, E × ℝ)) (𝓡 n) f (i z.2) from hf)
    hi.hasMFDerivAt.mdifferentiableAt, hi.hasMFDerivAt.mfderiv]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem fd6 (f : E × ℝ → M) (U : Set (E × ℝ)) (hU : IsOpen U)
    (hf : Qg (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f U) :
    Qg (𝓘(ℝ, E × ℝ)) ((𝓡 n).prod (𝓡 n)) ∞ (h6o (n := n) f) U := by
  have oq : Qj ((𝓘(ℝ, E × ℝ)).prod (𝓘(ℝ, E × ℝ)))
      ((𝓘(ℝ, E × ℝ)).prod (𝓘(ℝ, E × ℝ))) ∞
      (fun z : (E × ℝ) × (E × ℝ) ↦
        (⟨z.1, z.2⟩ : Jh (𝓘(ℝ, E × ℝ)) (E × ℝ))) := by
    convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(ℝ, E × ℝ)) (n := ∞)) using 1
    rw [chartedSpaceSelf_prod]
    rfl
  have hs : Qj (𝓘(ℝ, E × ℝ))
      ((𝓘(ℝ, E × ℝ)).prod (𝓘(ℝ, E × ℝ))) ∞
      (fun z : E × ℝ ↦ (⟨z, (0, 1)⟩ : Jh (𝓘(ℝ, E × ℝ)) (E × ℝ))) :=
    oq.comp (contMDiff_id.prodMk contMDiff_const)
  have h := (hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).comp
    hs.contMDiffOn (fun z hz ↦ hz)
  apply h.congr
  intro z hz
  change (⟨f z, jV (n := n) (fun s ↦ f (z.1, s)) z.2⟩ : Jh (𝓡 n) M) =
    ⟨f z, (mfderivWithin (𝓘(ℝ, E × ℝ)) (𝓡 n) f U z) (0, 1)⟩
  rw [mfderivWithin_of_isOpen hU hz,
    y9P f z ((hf.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem dCA (A : apa F T iE p)
    (Z : Qb (𝓡 n) p) (s : ℝ) (hs : s ∈ Set.Ico 0 (Real.sqrt iE)) :
    Qh (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.wJ Z) s := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let E := Qb (𝓡 n) p
  have hf : Qg (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞
      (fun z ↦ A.wJ z.1 z.2) A.awH := by
    convert! A.azM using 1 <;>
      simp only [E, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hi : Qj (𝓘(ℝ, ℝ)) (𝓘(ℝ, E × ℝ)) ∞ (fun r : ℝ ↦ (Z, r)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  exact (hf.contMDiffAt (A.aKW.mem_nhds
    (A.aA2 ⟨Set.mem_univ _, hs⟩))).comp s hi.contMDiffAt
set_option backward.isDefEq.respectTransparency false in
theorem mlF (A : apa F T iE p)
    (Z : Qb (𝓡 n) p) (τ : ℝ) (hτ : 0 < τ) (hmax : τ < iE) :
    Qh (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.gamma Z) τ := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let E := Qb (𝓡 n) p
  have hf : Qg (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞
      (fun z ↦ A.gamma z.1 z.2) (Set.univ ×ˢ Set.Ioo 0 iE) := by
    convert! A.bwt using 1 <;>
      simp only [E, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hi : Qj (𝓘(ℝ, ℝ)) (𝓘(ℝ, E × ℝ)) ∞ (fun r : ℝ ↦ (Z, r)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  exact (hf.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    ⟨Set.mem_univ _, hτ, hmax⟩)).comp τ hi.contMDiffAt
set_option backward.isDefEq.respectTransparency false in
theorem ijv (A : apa F T iE p)
    (Z : Qb (𝓡 n) p) (τ : ℝ) (hτ : 0 < τ) (hmax : τ < iE) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    Qh (𝓘(ℝ, Qb (𝓡 n) p)) (𝓡 n) ∞ (fun V ↦ A.gamma V τ) Z := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let E := Qb (𝓡 n) p
  have hf : Qg (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞
      (fun z ↦ A.gamma z.1 z.2) (Set.univ ×ˢ Set.Ioo 0 iE) := by
    convert! A.bwt using 1 <;>
      simp only [E, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hi : Qj (𝓘(ℝ, E)) (𝓘(ℝ, E × ℝ)) ∞ (fun V : E ↦ (V, τ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  exact (hf.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    ⟨Set.mem_univ _, hτ, hmax⟩)).comp Z hi.contMDiffAt
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.aaE.Variation.Geometry
variable {ι : Type v}
def aJP (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ) (i : ι) (s : ℝ) : ℝ := by
  classical
  exact if hs : s ∈ I then ρ i ⟨s, hs⟩ else 0
@[simp]
theorem eXj (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ) (i : ι) (s : I) :
    aJP I ρ i s = ρ i s := by
  simp only [aJP, dif_pos s.property]
theorem gMi (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ) (i : ι) (s : I) :
    Qr ℝ ∞ (aJP I ρ i) (s : ℝ) := by
  apply ContMDiffAt.contDiffAt
  apply (contMDiffAt_subtype_iff (U := I) (x := s)).mp
  have heq : (fun t : I ↦ aJP I ρ i (t : ℝ)) = fun t ↦ ρ i t := by
    funext t
    exact eXj I ρ i t
  rw [heq]
  exact (ρ i).contMDiff.contMDiffAt
theorem ey1 (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ) (s : I) :
    ∀ᶠ t : ℝ in 𝓝 (s : ℝ), ∀ i, aJP I ρ i t ≠ 0 →
      i ∈ ρ.fintsupport s := by
  have hrel : ∀ᶠ t : I in 𝓝 s, ∀ i, aJP I ρ i (t : ℝ) ≠ 0 →
      i ∈ ρ.fintsupport s := by
    filter_upwards [ρ.eventually_finsupport_subset s] with t ht
    intro i hi
    apply ht
    apply (ρ.mem_finsupport t).mpr
    simpa only [eXj, Function.mem_support] using hi
  have hw := (eventually_nhds_subtype_iff (I : Set ℝ) s
    (fun t ↦ ∀ i, aJP I ρ i t ≠ 0 → i ∈ ρ.fintsupport s)).mp hrel
  simpa only [nhdsWithin_eq_nhds.mpr (I.isOpen.mem_nhds s.property)] using hw
theorem f1o (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ) (s : I) {S : Finset ι}
    (hS : ∀ i, aJP I ρ i (s : ℝ) ≠ 0 → i ∈ S) :
    ∑ i ∈ S, aJP I ρ i (s : ℝ) = 1 := by
  have hsub : ρ.finsupport s ⊆ S := by
    intro i hi
    apply hS
    simpa only [eXj, Function.mem_support] using
      (ρ.mem_finsupport s).mp hi
  simpa only [eXj] using ρ.sum_finsupport' s (mem_univ s) hsub
variable {M : Type u} [Qc M]
def eXk (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (D : ι → Set (ℝ × M)) : Set (I × M) :=
  (⋃ i, Prod.fst ⁻¹' tsupport (ρ i) ∩
    (fun z : I × M ↦ ((z.1 : ℝ), z.2)) ⁻¹' (D i)ᶜ)ᶜ
omit [Qc M] in
theorem gMj (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (D : ι → Set (ℝ × M)) {z : I × M} :
    z ∈ eXk I ρ D ↔
      ∀ i, z.1 ∈ tsupport (ρ i) → ((z.1 : ℝ), z.2) ∈ D i := by
  simp only [eXk, mem_compl_iff, mem_iUnion, mem_inter_iff,
    mem_preimage, not_exists, not_and, not_not]
theorem miy (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (D : ι → Set (ℝ × M)) (hD : ∀ i, IsOpen (D i)) :
    IsOpen (eXk I ρ D) := by
  have hinc : Qp (fun z : I × M ↦ ((z.1 : ℝ), z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hfinite : LocallyFinite (fun i ↦ Prod.fst ⁻¹' tsupport (ρ i) ∩
      (fun z : I × M ↦ ((z.1 : ℝ), z.2)) ⁻¹' (D i)ᶜ) :=
    ((ρ.toPartitionOfUnity.locallyFinite_tsupport).preimage_continuous continuous_fst).subset
      (fun _ ↦ inter_subset_left)
  exact (hfinite.isClosed_iUnion (fun i ↦
    ((isClosed_tsupport _).preimage continuous_fst).inter
      ((hD i).isClosed_compl.preimage hinc))).isOpen_compl
def fpR (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (D : ι → Set (ℝ × M)) : Set (ℝ × M) :=
  (fun z : I × M ↦ ((z.1 : ℝ), z.2)) '' eXk I ρ D
theorem j1Z (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (D : ι → Set (ℝ × M)) (hD : ∀ i, IsOpen (D i)) :
    IsOpen (fpR I ρ D) :=
  (I.isOpen.isOpenMap_subtype_val.prodMap IsOpenMap.id) _
    (miy I ρ D hD)
omit [Qc M] in
theorem j10 (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (D : ι → Set (ℝ × M)) (γ : ℝ → M)
    (r7 : ∀ (s : I) i, s ∈ tsupport (ρ i) → ((s : ℝ), γ s) ∈ D i) (s : I) :
    ((s : ℝ), γ s) ∈ fpR I ρ D := by
  refine ⟨(s, γ s), ?_, rfl⟩
  exact (gMj I ρ D).mpr (r7 s)
variable {n : ℕ} [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem iEs (S : Finset ι)
    (A : ι → ℝ → (x : M) → Qb (𝓡 n) x) {z : ℝ × M}
    (hA : ∀ i ∈ S, Qh ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun w : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) w.2
        (A i w.1 w.2)) z) :
    Qh ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun w : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) w.2
        (∑ i ∈ S, A i w.1 w.2)) z := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) z.2
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_snd, ?_⟩
  have hc : ∀ i ∈ S, Qh ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) ∞
      (fun w : ℝ × M ↦ (e ⟨w.2, A i w.1 w.2⟩).2) z :=
    fun i hi ↦ (Bundle.contMDiffAt_totalSpace.mp (hA i hi)).2
  apply (contMDiffAt_finsetSum hc).congr_of_eventuallyEq
  have iJ : ∀ᶠ w : ℝ × M in 𝓝 z, w.2 ∈ e.baseSet :=
    continuous_snd.continuousAt (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ _))
  filter_upwards [iJ] with w hw
  change (e ⟨w.2, ∑ i ∈ S, A i w.1 w.2⟩).2 =
    ∑ i ∈ S, (e ⟨w.2, A i w.1 w.2⟩).2
  simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hw, map_sum]
def deF (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (A : ι → ℝ → (x : M) → Qb (𝓡 n) x)
    (s : ℝ) (x : M) : Qb (𝓡 n) x :=
  ∑ᶠ i, aJP I ρ i s • A i s x
omit [Qf (𝓡 n) ∞ M] in
theorem f1v (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (A : ι → ℝ → (x : M) → Qb (𝓡 n) x)
    {s : ℝ} (x : M) {S : Finset ι}
    (hS : ∀ i, aJP I ρ i s ≠ 0 → i ∈ S) :
    deF I ρ A s x = ∑ i ∈ S, aJP I ρ i s • A i s x := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply hS
  intro hz
  exact hi (by simp only [hz, zero_smul])
omit [Qf (𝓡 n) ∞ M] in
theorem iEt (I : TopologicalSpace.Opens ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) I univ)
    (A : ι → ℝ → (x : M) → Qb (𝓡 n) x) (s : I) :
    ∀ᶠ t : ℝ in 𝓝 (s : ℝ), ∀ x : M,
      deF I ρ A t x =
        ∑ i ∈ ρ.fintsupport s, aJP I ρ i t • A i t x := by
  filter_upwards [ey1 I ρ s] with t ht
  exact fun x ↦ f1v I ρ A x ht
end PoincareMT.aaE.Variation.Geometry
end
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators Topology RealInnerProductSpace
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] {g : RiemannianMetric n M}
theorem zcn (D : aO g)
    (hR : vX D.wX) (p : M)
    (v w : Qb (𝓡 n) p) (q : M)
    (hq : q ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p).baseSet) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) p
    dGq (cKw g p q) (deN D hR p v w q) =
      D.e4 q (aO4 p q v) (aO4 p q w) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p
  let : FiniteDimensional ℝ (Qb (𝓡 n) q) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) q
  have h := qhp (j1k p q hq) (cKw g p q)
    (by intro a b; rw [gLX]; rw [← j2L p q hq]; rfl)
    (f1X D hR q (aO4 p q v) (aO4 p q w))
    (g.orthonormalBasis q)
  rw [j2L] at h
  simpa only [deN, gMG, aO.e4]
    using! h
theorem zco (D : aO g)
    (hR : vX D.wX) (p : M)
    (X v w : Qb (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ D.e4 q (aO4 p q v) (aO4 p q w)) p X =
      (∑ i, D.j7 D.wX p
        ![X, v, g.orthonormalBasis p i, w, g.orthonormalBasis p i]) +
      D.e4 p (bsW D p X v) w +
      D.e4 p v (bsW D p X w) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  have hp : e.baseSet ∈ 𝓝 p :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p)
  let G := cKw g p
  let B := deN D hR p v w
  let P := bsW D p X
  have hG := ((iDQ g p).contMDiffAt hp).mdifferentiableAt (by simp)
  have hB := ((zcp D hR p v w).contMDiffAt hp).mdifferentiableAt
    (by simp)
  let C := mvfderiv (𝓡 n) B p X -
    (B p).bilinearComp P (ContinuousLinearMap.id ℝ _) -
    (B p).bilinearComp (ContinuousLinearMap.id ℝ _) P
  have heval (f : M → Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) p →L[ℝ] ℝ)
      (hf : Qk (𝓡 n) (𝓘(ℝ, Qb (𝓡 n) p →L[ℝ]
        Qb (𝓡 n) p →L[ℝ] ℝ)) f p) (a b : Qb (𝓡 n) p) :
      mvfderiv (𝓡 n) (fun q ↦ f q a b) p X = mvfderiv (𝓡 n) f p X a b := by
    exact gMO
      ((ContinuousLinearMap.apply ℝ ℝ b).comp
        (ContinuousLinearMap.apply ℝ (Qb (𝓡 n) p →L[ℝ] ℝ) a)) f p hf X
  have hC (a b : Qb (𝓡 n) p) :
      C a b = D.j7 D.wX p ![X, v, a, w, b] +
        D.jW p (P v) a w b + D.jW p v a (P w) b := by
    dsimp only [C]
    simp only [sub_apply, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply]
    rw [← heval B hB, iFP D hR]
    simp only [B, zcq, gMG, P]
    ring
  have hunit : IsUnit (bf8 (G p)) := by
    dsimp only [G]
    rw [iFQ]
    exact isUnit_one
  have hder := qho G B p X hG hB hunit P C
    (by
      intro a b
      rw [← heval G hG, j1l D]
      simp only [G, iDP, P])
    (by
      intro a b
      dsimp only [C]
      simp only [sub_apply, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply]
      ring)
  have heq : (fun q ↦ D.e4 q (aO4 p q v) (aO4 p q w)) =ᶠ[𝓝 p]
      (fun q ↦ dGq (G q) (B q)) := by
    filter_upwards [hp] with q hq
    exact (zcn D hR p v w q hq).symm
  rw [mvfderiv, heq.mfderiv_eq]
  change mvfderiv (𝓡 n) (fun q ↦ dGq (G q) (B q)) p X = _
  rw [hder, dGq]
  dsimp only [G]
  rw [iFQ, Ring.inverse_one, one_mul,
    iFN _ (g.orthonormalBasis p)]
  simp_rw [hC, Finset.sum_add_distrib]
  rfl
theorem qhr (jo : kD.{u})
    (D : aO g) (p : M) (X v w : Qb (𝓡 n) p) :
    D.j7 D.v9 p ![X, v, w] =
      ∑ i, D.j7 D.wX p
        ![X, v, g.orthonormalBasis p i, w, g.orthonormalBasis p i] := by
  have hR := (jo.acO n M g D).1
  have m5 := (jo.acO n M g D).2.1
  have h := qhs D D.v9 m5 p X v w
  simp only [guW, aO.v9,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [zco D hR] at h
  linarith
theorem qgj (jo : kD.{u})
    (D : aO g) (p : M) (X : Qb (𝓡 n) p) :
    mvfderiv (𝓡 n) D.aF p X =
      ∑ i, ∑ j, D.j7 D.wX p
        ![X, g.orthonormalBasis p i, g.orthonormalBasis p j,
          g.orthonormalBasis p i, g.orthonormalBasis p j] := by
  have h := qhm D D.v9
    (jo.acO n M g D).2.1 p X
  simp_rw [qhr jo D] at h
  change mvfderiv (𝓡 n) D.aF p X = _ at h
  exact h
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle BigOperators RealInnerProductSpace
universe u
namespace PoincareMT.xT
theorem zcm
    {E K : Type*} [Qe E] [Qw ℝ E] [Fintype K]
    {k : ℕ} (A : MultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ)
    (b : Jf K ℝ E) (v : Fin k → E) :
    |A v| ≤ Real.sqrt (∑ a : Fin k → K, (A (fun i ↦ b (a i))) ^ 2) *
      ∏ i, ‖v i‖ := by
  classical
  have hexpand : A v = ∑ a : Fin k → K,
      (∏ i, ⟪b (a i), v i⟫) * A (fun i ↦ b (a i)) := by
    calc
      A v = A (fun i ↦ ∑ j, ⟪b j, v i⟫ • b j) := by
        congr 1
        funext i
        exact (b.sum_repr' (v i)).symm
      _ = _ := by
        rw [A.map_sum]
        simp_rw [A.map_smul_univ, smul_eq_mul]
  have hcoeff : (∑ a : Fin k → K, (∏ i, ⟪b (a i), v i⟫) ^ 2) =
      (∏ i, ‖v i‖) ^ 2 := by
    simp_rw [← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun (i : Fin k) (j : K) ↦ ⟪b j, v i⟫ ^ 2)]
    simp_rw [b.sum_sq_inner_right]
  rw [hexpand]
  calc
    _ ≤ ∑ a : Fin k → K,
        |(∏ i, ⟪b (a i), v i⟫) * A (fun i ↦ b (a i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin k → K,
        |∏ i, ⟪b (a i), v i⟫| * |A (fun i ↦ b (a i))| := by
      simp_rw [abs_mul]
    _ ≤ Real.sqrt (∑ a : Fin k → K, (∏ i, ⟪b (a i), v i⟫) ^ 2) *
        Real.sqrt (∑ a : Fin k → K, (A (fun i ↦ b (a i))) ^ 2) := by
      simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun a : Fin k → K ↦ |∏ i, ⟪b (a i), v i⟫|)
        (fun a : Fin k → K ↦ |A (fun i ↦ b (a i))|)
    _ = _ := by
      rw [hcoeff, Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ norm_nonneg (v i)), mul_comm]
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem qgi (g : RiemannianMetric n M) {k : ℕ}
    (T : r6 n M k) (hT : vX T)
    (x : M) (v : Fin k → Qb (𝓡 n) x) :
    |T x v| ≤ g.acp T x * ∏ i, g.cV x (v i) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := hT.1 x
  have hn (w : Qb (𝓡 n) x) : ‖w‖ = g.cV x w := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  have h := zcm A (g.orthonormalBasis x) v
  simpa only [RiemannianMetric.acp, ← hA, hn] using h
theorem qhq (jo : kD.{u})
    (g : RiemannianMetric n M) (D : aO g) (x : M)
    (v w : Qb (𝓡 n) x) :
    |D.e4 x v w| ≤ (n : ℝ) * D.iQ x *
      g.cV x v * g.cV x w := by
  classical
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hb (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      g.cV x (b i) = 1 := by
    change Real.sqrt ⟪b i, b i⟫ = 1
    rw [← norm_eq_sqrt_real_inner, b.norm_eq_one]
  have hnorm : g.acp D.wX x = D.iQ x :=
    jo.dA4 n M g D x
  have hterm (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      |D.jW x v (b i) w (b i)| ≤
        D.iQ x * g.cV x v * g.cV x w := by
    have h := qgi g D.wX
      (jo.acO n M g D).1 x ![v, b i, w, b i]
    simpa [aO.wX, hnorm, Fin.prod_univ_succ, hb, mul_assoc]
      using h
  have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n := by
    change Module.finrank ℝ (Qa ℝ (Fin n)) = n
    simp
  calc
    _ ≤ ∑ i, |D.jW x v (b i) w (b i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        D.iQ x * g.cV x v * g.cV x w :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    _ = _ := by simp [hdim, mul_assoc]
theorem jCN (jo : kD.{u})
    (g : RiemannianMetric n M) (D : aO g) (x : M) :
    |D.aF x| ≤ (n : ℝ) ^ 2 * D.iQ x := by
  classical
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hb (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      g.cV x (b i) = 1 := by
    change Real.sqrt ⟪b i, b i⟫ = 1
    rw [← norm_eq_sqrt_real_inner, b.norm_eq_one]
  have hterm (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      |D.e4 x (b i) (b i)| ≤ (n : ℝ) * D.iQ x := by
    simpa only [hb, mul_one] using qhq jo g D x (b i) (b i)
  have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n := by
    change Module.finrank ℝ (Qa ℝ (Fin n)) = n
    simp
  calc
    _ ≤ ∑ i, |D.e4 x (b i) (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        (n : ℝ) * D.iQ x := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = _ := by simp [hdim, pow_two, mul_assoc]
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle intervalIntegral BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
structure aKl {J : Set ℝ}
    (F : bY n M J) (T iE : ℝ) [Qx M] where
  mcL :
    ∀ p : M, ∀ τ : ℝ, 0 < τ → τ < iE →
      ∃ U : Set M, IsOpen U ∧ Dense U ∧ Set.Nonempty U ∧
        ∀ q ∈ U, Nonempty (aZQ F T iE p q τ)
  dFZ :
    ∀ p q : M, ∀ τ : ℝ,
      ∀ r : aZQ F T iE p q τ,
        deriv (fun s ↦ r.representative (q, s)) τ =
          (F.connection (T - τ)).aF q -
            r.representative (q, τ) / τ +
            bwq F T r.path.curve
              r.bI3 τ /
              (2 * τ * Real.sqrt τ) ∧
        aTL F T r.representative τ q =
          r.representative (q, τ) / τ -
            bwq F T r.path.curve
              r.bI3 τ /
              (τ * Real.sqrt τ) -
            (F.connection (T - τ)).aF q ∧
        cic F T r.representative τ q ≤
          (n : ℝ) / (2 * τ) -
            (F.connection (T - τ)).aF q -
            bwq F T r.path.curve
              r.bI3 τ /
              (2 * τ * Real.sqrt τ) ∧
        deriv (fun s ↦ r.representative (q, s)) τ +
            cic F T r.representative τ q ≤
          ((n : ℝ) / 2 - r.representative (q, τ)) / τ ∧
        deriv (fun s ↦ r.representative (q, s)) τ -
            cic F T r.representative τ q +
            aTL F T r.representative τ q -
            (F.connection (T - τ)).aF q +
            (n : ℝ) / (2 * τ) ≥ 0 ∧
        2 * cic F T r.representative τ q -
            aTL F T r.representative τ q +
            (F.connection (T - τ)).aF q +
            (r.representative (q, τ) - (n : ℝ)) / τ ≤ 0
  mjH :
    ∀ p q : M, ∀ τ : ℝ, 0 < τ → τ < iE → ∀ ε : ℝ, 0 < ε →
      ∃ B : cKD F T p q τ,
        iFe F T p q τ B ≤ ε
  euq :
    ∀ p : M, Nonempty (alj F T iE p)
  j2v :
    ∀ p : M, ∀ z : M × ℝ, z ∈ Set.univ ×ˢ Set.Ioo 0 iE →
      ∃ N : Set (M × ℝ), IsOpen N ∧ z ∈ N ∧
        N ⊆ Set.univ ×ˢ Set.Ioo 0 iE ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ N,
          ∃ B : cKD F T p w.1 w.2,
            |deriv (fun s ↦ B.representative (w.1, s)) w.2| ≤ C ∧
            aTL F T B.representative w.2 w.1 ≤ C ∧
            ∀ v : Qb (𝓡 n) w.1,
              (F.connection (T - w.2)).k8
                (fun q ↦ B.representative (q, w.2)) w.1 v v ≤
                  C * (F.metric (T - w.2)).inner w.1 v v
  qeu :
    ∀ p : M, ∀ G : alj F T iE p,
      ∀ z : M × ℝ, ∀ hz : z ∈ G.cBb,
        let r := G.cBc z hz
        cic F T r.representative z.2 z.1 =
            (n : ℝ) / (2 * z.2) - (F.connection (T - z.2)).aF z.1 -
              bwq F T r.path.curve r.bI3 z.2 /
                (2 * z.2 * Real.sqrt z.2) →
          ∀ v w : Qb (𝓡 n) z.1,
            (F.connection (T - z.2)).e4 z.1 v w +
                (F.connection (T - z.2)).k8
                  (fun q ↦ r.representative (q, z.2)) z.1 v w =
              (F.metric (T - z.2)).inner z.1 v w / (2 * z.2)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
export PoincareMT.aaE.Variation.Geometry
  (jsn j2N)
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
theorem fp0 {b s : ℝ} (T : ℝ) (hb : 0 < b)
    (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) :
    T - s ^ 2 ∈ Set.Icc (T - b) T := by
  have hprod := mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
  have yT := Real.sq_sqrt hb.le
  constructor <;> nlinarith [sq_nonneg s]
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
omit [Qf (𝓡 n) ∞ M] in
theorem qeE (T : ℝ) :
    Qj ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
      (fun z : ℝ × M ↦ (T - z.1 ^ 2, z.2)) := by
  have h : Qz ℝ ∞ (fun s : ℝ ↦ T - s ^ 2) :=
    contDiff_const.sub (contDiff_id.pow 2)
  exact (h.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
theorem j2P {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J) :
    RiemannianMetric.ahF (fun s ↦ F.metric (T - s ^ 2))
      (Set.Ioo (-Real.sqrt b) (Real.sqrt b)) := by
  exact F.smooth.comp (qeE (M := M) T).contMDiffOn
    (fun z hz ↦ ⟨ko (fp0 T hb hz.1), Set.mem_univ _⟩)
theorem eXA {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) :
    Qg ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M ↦ (F.connection (T - z.1 ^ 2)).aF z.2)
      (Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ Set.univ) := by
  exact (jo.azp n M J F).comp (qeE (M := M) T).contMDiffOn
    (fun z hz ↦ ⟨ko (fp0 T hb hz.1), Set.mem_univ _⟩)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
noncomputable def bGx (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    b2D F T 0 b (A.path Z b hb hmax) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let E := Qb (𝓡 n) p
  let k : ℝ × ℝ → E × ℝ := fun z ↦ (Z + z.2 • W, z.1)
  let U := k ⁻¹' A.awH
  have hk : Qz ℝ ∞ k :=
    (contDiff_const.add (contDiff_snd.smul contDiff_const)).prodMk contDiff_fst
  have hU : IsOpen U := A.aKW.preimage hk.continuous
  have an4 : abF 0 b ×ˢ Set.Ioo (-1 : ℝ) 1 ⊆ U := by
    intro z hz
    have hs0 : 0 ≤ z.1 := by simpa only [abF, Real.sqrt_zero] using hz.1.1
    have aJh : z.1 < Real.sqrt iE :=
      hz.1.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)
    exact A.aA2 ⟨Set.mem_univ _, hs0, aJh⟩
  have hf : Qg (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞
      (fun z ↦ A.wJ z.1 z.2) A.awH := by
    convert! A.azM using 1 <;>
      simp only [E, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hcomp := hf.comp hk.contMDiff.contMDiffOn (fun z (hz : z ∈ U) ↦ hz)
  have aek : Qg ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
      (fun z : ℝ × ℝ ↦ A.wJ (Z + z.2 • W) z.1) U := by
    convert! hcomp using 1 <;>
      simp only [E, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine {
    family := fun t u ↦ A.gamma (Z + u • W) t
    at_zero := ?_
    radius := 1
    radius_pos := zero_lt_one
    wJ := fun s u ↦ A.wJ (Z + u • W) s
    awH := U
    aKW := hU
    aA2 := an4
    azM := aek
    azL := ?_
    a1G := ?_
    cPC := ?_
  }
  · intro t
    simpa only [zero_smul, add_zero] using (congrFun (A.aFA Z b hb hmax) t).symm
  · intro s hs u _
    have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
    exact A.azL (Z + u • W) s
      ⟨hs0, hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  · intro u _
    have h := (A.path (Z + u • W) b hb hmax).a1G
    rw [A.aFA] at h
    exact h
  · intro u _
    exact (A.bfQ (Z + u • W)).trans
      ((congrFun (A.aFA Z b hb hmax) 0).trans (A.bfQ Z)).symm
@[simp] theorem afrP (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) (t u : ℝ) :
    (bGx A Z W b hb hmax).family t u = A.gamma (Z + u • W) t := rfl
@[simp] theorem qeD (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) (s u : ℝ) :
    (bGx A Z W b hb hmax).wJ s u =
      A.wJ (Z + u • W) s := rfl
@[simp] theorem jGb (A : apa F T iE p)
    (Z W : Qb (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) (u : ℝ) :
    brw (bGx A Z W b hb hmax).toaqx u =
      A.action (Z + u • W) b := rfl
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
noncomputable def cbp {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (p : M) (τ : ℝ) (q : M) : ℝ :=
  if 0 < τ then
    Real.rpow τ (-(n : ℝ) / 2) * Real.exp (-aat F T p q τ)
  else 0
noncomputable def gzz [Qm M] [Qu M] [T3Space M]
    {J : Set ℝ} (F : bY n M J) (T : ℝ) (p : M) (τ : ℝ)
    (A : Set M) : ℝ :=
  ∫ q in A, cbp F T p τ q
    ∂m7 (F.metric (T - τ))
noncomputable def bjB [Qm M] [Qu M] [T3Space M]
    {J : Set ℝ} (F : bY n M J) (T : ℝ) (p : M) (τ : ℝ) : ℝ :=
  ∫ q, cbp F T p τ q
    ∂m7 (F.metric (T - τ))
noncomputable def bFY (n : ℕ) : ℝ :=
  Real.rpow (4 * Real.pi) ((n : ℝ) / 2)
def qc1 [T3Space M] {J : Set ℝ}
    (F : bY n M J) (T iE : ℝ) (p : M) : Prop :=
  let g := F.metric T
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Jb (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  LocallyLipschitzOn (Set.univ ×ˢ Set.Ioo 0 iE)
    (fun z : M × ℝ ↦ aat F T p z.1 z.2)
noncomputable def f1J {J : Set ℝ}
    (F : bY n M J) (T : ℝ) (p : M) (τ : ℝ)
    (φ : M → ℝ) (q : M) : ℝ :=
  φ q * (deriv (fun s ↦ aat F T p q s) τ +
      aTL F T (fun z ↦ aat F T p z.1 z.2) τ q -
      (F.connection (T - τ)).aF q + (n : ℝ) / (2 * τ)) -
    aat F T p q τ * (F.connection (T - τ)).laplacian φ q
noncomputable def dVD {J : Set ℝ}
    (F : bY n M J) (T : ℝ) (p : M) (τ : ℝ)
    (φ : M → ℝ) (q : M) : ℝ :=
  φ q * (-aTL F T
      (fun z ↦ aat F T p z.1 z.2) τ q +
      (F.connection (T - τ)).aF q +
      (aat F T p q τ - (n : ℝ)) / τ) +
    2 * aat F T p q τ * (F.connection (T - τ)).laplacian φ q
structure fpl [Qm M] [Qu M] [T3Space M]
    {J : Set ℝ} (F : bY n M J) (T iE : ℝ) (p : M) where
  ahS : Set (M × ℝ)
  ahS_open : IsOpen ahS
  ahS_time : ahS ⊆ Set.univ ×ˢ Set.Ioo 0 iE
  dFY : ∀ z ∈ ahS,
    Nonempty (aZQ F T iE p z.1 z.2)
  iCj : ∀ τ : ℝ, 0 < τ → τ < iE →
    m7 (F.metric (T - τ)) {q | (q, τ) ∉ ahS} = 0
  continuous : Ql (fun z : M × ℝ ↦ aat F T p z.1 z.2)
    (Set.univ ×ˢ Set.Ioo 0 iE)
  jZS : qc1 F T iE p
  qc2 : ∀ z : M × ℝ, z ∈ Set.univ ×ˢ Set.Ioo 0 iE →
    ∃ U : Set (M × ℝ), IsOpen U ∧ z ∈ U ∧
      U ⊆ Set.univ ×ˢ Set.Ioo 0 iE ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ U ∩ ahS,
        |deriv (fun s ↦ aat F T p w.1 s) w.2| ≤ C ∧
        aTL F T
          (fun z ↦ aat F T p z.1 z.2) w.2 w.1 ≤ C
def j2s {J : Set ℝ} (F : bY n M J)
    (T iE : ℝ) (p : M) (A : Set (M × ℝ)) : Prop :=
  IsOpen A ∧ A ⊆ Set.univ ×ˢ Set.Ioo 0 iE ∧
    ∀ z ∈ A, ∃ r : aZQ F T iE p z.1 z.2,
      ∀ σ ∈ Set.Ioc 0 z.2, (r.path.curve σ, σ) ∈ A
def iEZ {J : Set ℝ} (F : bY n M J) (I : Set ℝ) : Prop :=
  ∃ e : Diffeomorph (𝓡 n) (𝓡 n) M (Qa ℝ (Fin n)) ∞,
    ∀ t ∈ I, ∀ q : M, ∀ v w : Qb (𝓡 n) q,
      (F.metric t).inner q v w =
        inner ℝ ((mfderiv (𝓡 n) (𝓡 n) e q) v) ((mfderiv (𝓡 n) (𝓡 n) e q) w)
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
noncomputable def aY9 (G : alj F T iE p)
    (q₀ : M) (z : Qb (𝓡 n) p × ℝ) : Qa ℝ (Fin n) :=
  extChartAt (𝓡 n) q₀ (G.gamma z.1 z.2)
set_option backward.isDefEq.respectTransparency false in
theorem eXz (G : alj F T iE p)
    (q₀ : M) (z : Qb (𝓡 n) p × ℝ)
    (hz : z ∈ univ ×ˢ Ioo 0 iE)
    (hq : G.gamma z.1 z.2 ∈ (chartAt (Qa ℝ (Fin n)) q₀).source) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    Qr ℝ ∞ (aY9 G q₀) z := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have hγ := G.bwt.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)
  have he := (contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hq).comp z hγ
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at he
  exact he.contDiffAt
set_option backward.isDefEq.respectTransparency false in
theorem f1R (G : alj F T iE p)
    (q₀ : M) (z : Qb (𝓡 n) p × ℝ)
    (hz : z ∈ univ ×ˢ Ioo 0 iE)
    (hq : G.gamma z.1 z.2 ∈ (chartAt (Qa ℝ (Fin n)) q₀).source)
    (h : Qb (𝓡 n) p) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    fderiv ℝ (aY9 G q₀) z (h, 0) =
      (trivializationAt (Qa ℝ (Fin n))
        (Qb (𝓡 n)) q₀).continuousLinearMapAt ℝ (G.gamma z.1 z.2)
        (G.toapa.aGm z.1 z.2 h) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  rw [gMv
    ((eXz G q₀ z hz hq).differentiableAt (by simp)) h]
  have hγ := G.bwt.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)
  have hs : Qk (𝓘(ℝ, Qb (𝓡 n) p)) (𝓡 n)
      (fun Z ↦ G.gamma Z z.2) z.1 :=
    (hγ.comp z.1 (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp z.1 (mdifferentiableAt_extChartAt hq) hs
  rw [mfderiv_eq_fderiv] at hc
  change fderiv ℝ ((extChartAt (𝓡 n) q₀) ∘ (fun Z ↦ G.gamma Z z.2)) z.1 h = _
  rw [hc, ← TangentBundle.continuousLinearMapAt_trivializationAt hq]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem fpW (G : alj F T iE p)
    (q₀ : M) (z : Qb (𝓡 n) p × ℝ)
    (hz : z ∈ univ ×ˢ Ioo 0 iE)
    (hq : G.gamma z.1 z.2 ∈ (chartAt (Qa ℝ (Fin n)) q₀).source) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    fderiv ℝ (aY9 G q₀) z (0, 1) =
      (trivializationAt (Qa ℝ (Fin n))
        (Qb (𝓡 n)) q₀).continuousLinearMapAt ℝ (G.gamma z.1 z.2)
        (jV (G.gamma z.1) z.2) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have hγ := G.bwt.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)
  have ht : Qk (𝓘(ℝ, ℝ)) (𝓡 n) (G.gamma z.1) z.2 :=
    (hγ.comp z.2 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp z.2 (mdifferentiableAt_extChartAt hq) ht
  rw [mfderiv_eq_fderiv] at hc
  have hd := dGk
    ((eXz G q₀ z hz hq).differentiableAt (by simp))
  rw [← hd.deriv]
  change fderiv ℝ ((extChartAt (𝓡 n) q₀) ∘ G.gamma z.1) z.2 1 = _
  rw [hc, ← TangentBundle.continuousLinearMapAt_trivializationAt hq]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem qdH (G : alj F T iE p)
    (q₀ : M) (z : Qb (𝓡 n) p × ℝ)
    (hz : z ∈ univ ×ˢ Ioo 0 iE)
    (hq : G.gamma z.1 z.2 ∈ (chartAt (Qa ℝ (Fin n)) q₀).source)
    (aqb : Function.Bijective (G.toapa.aGm z.1 z.2)) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    Function.Bijective (fun h : Qb (𝓡 n) p ↦
      fderiv ℝ (aY9 G q₀) z (h, 0)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let he := (trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n)) q₀).continuousLinearEquivAt ℝ (G.gamma z.1 z.2) hq
  have h := he.bijective.comp aqb
  simpa only [he, Bundle.Trivialization.coe_continuousLinearEquivAt_eq,
    Function.comp_def, ← f1R G q₀ z hz hq] using h
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem y2t
    (G : alj F T iE p) (x : Qa ℝ (Fin n)) {τ : ℝ}
    (hreg : (apY (F.metric T) p x, τ) ∈ G.toapa.ahS) :
    ∃ C : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
      ∀ v : Qa ℝ (Fin n),
        G.toapa.aGm (apY (F.metric T) p x) τ
          (apY (F.metric T) p (C v)) =
        apY (F.metric (T - τ))
          (G.gamma (apY (F.metric T) p x) τ) v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let β := (apY (F.metric T) p).toContinuousLinearEquiv
  let q := G.gamma (β x) τ
  let : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p
  let : FiniteDimensional ℝ (Qb (𝓡 n) q) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) q
  let D : Qb (𝓡 n) p ≃L[ℝ] Qb (𝓡 n) q :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofBijective
        (G.toapa.aGm (β x) τ).toLinearMap hreg.2)
  let δ : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) q := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric (T - τ)).toRiemannianMetric⟩
    exact (apY (F.metric (T - τ)) q).toContinuousLinearEquiv
  let C := δ.trans (D.symm.trans β.symm)
  refine ⟨C, ?_⟩
  intro v
  change D (β (C v)) = δ v
  simp only [C, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T a b iE : ℝ}
noncomputable def qdZ (p : adA F T 0 b)
    (ha : 0 < a) (hab : a < b) : adA F T a b where
  curve := p.curve
  nonnegative := ha.le
  ordered := hab
  bhj := p.bhj
  agF := fun s hs ↦ p.agF s ⟨ha.le.trans hs.1, hs.2⟩
  continuous := p.continuous.mono (Icc_subset_Icc ha.le le_rfl)
  regular := p.regular.mono (Ioo_subset_Ioo ha.le le_rfl)
  a1G := p.a1G.mono_set (by
    rw [uIcc_of_le hab.le, uIcc_of_le p.ordered.le]
    exact Icc_subset_Icc ha.le le_rfl)
omit [Qf (𝓡 n) ∞ M] in
theorem qd0 {γ : ℝ → M} {c d s : ℝ} (hs : s ∈ Ioo c d) :
    acy (n := n) γ (Ioo c d) s = jV γ s := by
  unfold acy jV
  rw [mfderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs)]
theorem y3b {p : adA F T 0 b}
    (hp : ccp F T 0 b p) (ha : 0 < a) (hab : a < b) :
    ccp F T a b (qdZ p ha hab) := by
  obtain ⟨E, hE⟩ := hp
  have hsub : Ioo a b ⊆ Ioo 0 b := Ioo_subset_Ioo ha.le le_rfl
  have abx (s : ℝ) (hs : s ∈ Ioo a b) :
      acy (n := n) p.curve (Ioo a b) s =
        acy (n := n) p.curve (Ioo 0 b) s := by
    rw [qd0 hs, qd0 (hsub hs)]
  let E' : agB (Ioo a b) p.curve
      (acy (n := n) p.curve (Ioo a b)) := {
    extension := E.extension
    domain := E.domain
    acq := E.acq
    arY := fun s hs ↦ E.arY s (hsub hs)
    smooth := E.smooth
    agrees := fun s hs ↦ (E.agrees s (hsub hs)).trans (abx s hs).symm }
  refine ⟨E', ?_⟩
  intro s hs W
  have he := hE s (hsub hs) W
  change f1i F T p.curve (Ioo a b) E' s W = 0
  dsimp only [f1i, ajM, E']
  rw [abx s hs]
  exact he
variable [Qx M]
theorem y0T (hL : an6 F T iE)
    {p q : adA F T 0 b} (hmax : b ≤ iE)
    (hp : ccp F T 0 b p) (hq : ccp F T 0 b q)
    (heq : p.curve =ᶠ[𝓝 b] q.curve) : EqOn p.curve q.curve (Icc 0 b) := by
  have iJ : {s : ℝ | p.curve s = q.curve s ∧ 0 < s} ∈ 𝓝 b :=
    heq.and (eventually_gt_nhds p.ordered)
  obtain ⟨a, hab, htail⟩ :=
    mem_nhdsLE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds iJ)
  have ha : 0 < a := (htail ⟨le_rfl, hab.le⟩).2
  obtain ⟨r, _, _, huniq⟩ := hL.qa6 a b ha hab hmax
    (qdZ p ha hab) (y3b hp ha hab)
  have hp' := huniq p (fun _ _ ↦ rfl) hp
  have hq' := huniq q (fun s hs ↦ (htail hs).1.symm) hq
  exact fun s hs ↦ (hp' s hs).trans (hq' s hs).symm
end PoincareMT.abG
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem mjS (G : alj F T iE p)
    (Z : Qb (𝓡 n) p) {b : ℝ} (hb : 0 < b) (hmax : b < iE) :
    Ql (G.toapa.action Z) (Icc 0 b) := by
  have hi := (G.path Z b hb hmax).a1G
  rw [G.aFA Z b hb hmax] at hi
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc :
    (0 : ℝ) ∈ uIcc 0 b)
  change Ql (fun s ↦ ∫ t in 0..s, aBX F T (G.gamma Z) t) (Icc 0 b)
  simpa only [uIcc_of_le hb.le] using hc
theorem y2L (G : alj F T iE p)
    (hmax : 0 < iE) (Z : Qb (𝓡 n) p) :
    Tendsto (G.toapa.action Z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨b, hb, hbmax⟩ := exists_between hmax
  have hc := mjS G Z hb hbmax 0 ⟨le_rfl, hb.le⟩
  have he : Icc (0 : ℝ) b ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with s hs hsb
    exact ⟨hs.le, hsb.le⟩
  have ht := hc.tendsto.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.2 he))
  have hzero : G.toapa.action Z 0 = 0 := by
    simp only [apa.action, ag4, intervalIntegral.integral_same]
  rwa [hzero] at ht
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem y1E (g : RiemannianMetric n M) (D : aO g) (q : M)
    (i j : Fin (Module.finrank ℝ (Qb (𝓡 n) q))) :
    |D.e4 q (g.orthonormalBasis q i) (g.orthonormalBasis q j)| ≤
      (n : ℝ) * D.iQ q := by
  have hdim : Module.finrank ℝ (Qb (𝓡 n) q) = n := by
    change Module.finrank ℝ (Qa ℝ (Fin n)) = n
    simp
  calc
    _ ≤ ∑ k, |D.jW q (g.orthonormalBasis q i) (g.orthonormalBasis q k)
        (g.orthonormalBasis q j) (g.orthonormalBasis q k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (Module.finrank ℝ (Qb (𝓡 n) q)),
        D.iQ q :=
      Finset.sum_le_sum (fun k _ ↦ gxu g D q i k j k)
    _ = (n : ℝ) * D.iQ q := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
variable {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem y1C
    (ko : Icc (T - iE) T ⊆ J) {τ K : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (q : M) (hK : (F.connection (T - τ)).iQ q ≤ K)
    (v : Qb (𝓡 n) q) :
    |2 * (F.connection (T - τ)).e4 q v v| ≤
      (2 * (n : ℝ) ^ 3 * K) * (F.metric (T - τ)).inner q v v := by
  let g := F.metric (T - τ)
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let B : Qb (𝓡 n) q →L[ℝ] Qb (𝓡 n) q →L[ℝ] ℝ :=
    fderiv ℝ (bGw F T q) (extChartAt (𝓡 n) q q, τ) (0, 1)
  have hB (u w : Qb (𝓡 n) q) :
      B u w = 2 * (F.connection (T - τ)).e4 q u w :=
    qdA ko hτ hmax q u w
  have hcoeff (i j : Fin (Module.finrank ℝ (Qb (𝓡 n) q))) :
      |B (g.orthonormalBasis q i) (g.orthonormalBasis q j)| ≤ 2 * (n : ℝ) * K := by
    rw [hB, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hr := (y1E g (F.connection (T - τ)) q i j).trans
      (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg n))
    nlinarith only [hr]
  have h := y1F (g.orthonormalBasis q) B hcoeff v
  have hdim : Module.finrank ℝ (Qb (𝓡 n) q) = n := by
    change Module.finrank ℝ (Qa ℝ (Fin n)) = n
    simp
  have hnorm : ‖v‖ ^ 2 = g.inner q v v := (real_inner_self_eq_norm_sq v).symm
  rw [hB, Fintype.card_fin, hdim, hnorm] at h
  convert h using 1
  ring
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T τ : ℝ} {q : M} {f : M × ℝ → ℝ}
theorem y1j :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric (T - τ)).toRiemannianMetric⟩
    aTL F T f τ q =
      ‖mvfderiv (𝓡 n) (fun x ↦ f (x, τ)) q‖ ^ 2 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - τ)).toRiemannianMetric⟩
  exact ((F.metric (T - τ)).orthonormalBasis q).norm_dual _ |>.symm
set_option backward.isDefEq.respectTransparency false in
theorem y1k (v : Qb (𝓡 n) q) :
    |mvfderiv (𝓡 n) (fun x ↦ f (x, τ)) q v| ≤
      Real.sqrt (aTL F T f τ q) *
        (F.metric (T - τ)).cV q v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - τ)).toRiemannianMetric⟩
  rw [y1j]
  rw [Real.sqrt_sq (norm_nonneg (mvfderiv (𝓡 n) (fun x ↦ f (x, τ)) q))]
  have h := (mvfderiv (𝓡 n) (fun x ↦ f (x, τ)) q).le_opNorm v
  have aB7 : ‖v‖ = (F.metric (T - τ)).cV q v := norm_eq_sqrt_real_inner v
  simpa only [Real.norm_eq_abs, aB7] using h
theorem qdj {C : ℝ}
    (hC : aTL F T f τ q ≤ C)
    (v : Qb (𝓡 n) q) :
    |mvfderiv (𝓡 n) (fun x ↦ f (x, τ)) q v| ≤
      Real.sqrt C * (F.metric (T - τ)).cV q v :=
  (y1k v).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hC) (Real.sqrt_nonneg _))
end PoincareMT.abG
end
section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {γ : ℝ → M}
theorem meU
    (g : RiemannianMetric n M) {f : M → ℝ} {U : Set M}
    (hf : Ql f U) {C : ℝ}
    (hsupport : ∀ q ∈ U, ∃ B : M → ℝ,
      Qk (𝓡 n) (𝓘(ℝ, ℝ)) B q ∧ B q = f q ∧
        (∀ᶠ x in 𝓝 q, f x ≤ B x) ∧ ∀ v : Qb (𝓡 n) q,
          |mvfderiv (𝓡 n) B q v| ≤ C * g.cV q v)
    (hγ : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ) {a b : ℝ} (hab : a ≤ b)
    (hγU : MapsTo γ (Icc a b) U) :
    f (γ b) - f (γ a) ≤ C * ∫ t in a..b, g.cV (γ t) (jV γ t) := by
  have h := meT (f := f ∘ γ)
    (h := fun t ↦ C * g.cV (γ t) (jV γ t)) hab
    (hf.comp hγ.continuous.continuousOn hγU)
    (continuous_const.mul (iC0 g hγ)) (fun t ht ↦ ?_)
  · simpa only [Function.comp_apply, intervalIntegral.integral_const_mul] using h
  obtain ⟨B, hB, ayF, hdom, hbound⟩ := hsupport (γ t) (hγU (Ico_subset_Icc_self ht))
  refine ⟨B ∘ γ, mvfderiv (𝓡 n) B (γ t) (jV γ t),
    meV hB (hγ.mdifferentiable one_ne_zero t), ayF,
    hγ.continuous.continuousAt hdom, ?_⟩
  exact (le_abs_self _).trans (hbound _)
theorem iC1
    (g : RiemannianMetric n M) {f : M → ℝ} {U : Set M}
    (hf : Ql f U) {C : ℝ} (hC : 0 ≤ C)
    (hsupport : ∀ q ∈ U, ∃ B : M → ℝ,
      Qk (𝓡 n) (𝓘(ℝ, ℝ)) B q ∧ B q = f q ∧
        (∀ᶠ x in 𝓝 q, f x ≤ B x) ∧ ∀ v : Qb (𝓡 n) q,
          |mvfderiv (𝓡 n) B q v| ≤ C * g.cV q v)
    (hγ : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ) {a b : ℝ} (hab : a ≤ b)
    (hγU : MapsTo γ (Icc a b) U) :
    ENNReal.ofReal (f (γ b) - f (γ a)) ≤ ENNReal.ofReal C * g.pathELength γ a b := by
  have h := ENNReal.ofReal_le_ofReal
    (meU g hf hsupport hγ hab hγU)
  rwa [ENNReal.ofReal_mul hC, ← meW g hγ hab] at h
theorem meX (g : RiemannianMetric n M)
    (hγ : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ) :
    g.pathELength (γ ∘ fun t : ℝ ↦ 1 - t) 0 1 = g.pathELength γ 0 1 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  delta RiemannianMetric.pathELength
  simpa only [sub_self, sub_zero] using
    (Manifold.pathELength_comp_of_antitoneOn (I := 𝓡 n) (M := M) (γ := γ)
      (f := fun t : ℝ ↦ 1 - t) zero_le_one
      (fun _ _ _ _ h ↦ sub_le_sub_left h 1)
      ((differentiable_const (1 : ℝ)).sub differentiable_id).differentiableOn
      (hγ.mdifferentiable one_ne_zero).mdifferentiableOn)
theorem meY
    (g : RiemannianMetric n M) {f : M → ℝ} {U : Set M}
    (hf : Ql f U) {C : ℝ} (hC : 0 ≤ C)
    (hsupport : ∀ q ∈ U, ∃ B : M → ℝ,
      Qk (𝓡 n) (𝓘(ℝ, ℝ)) B q ∧ B q = f q ∧
        (∀ᶠ x in 𝓝 q, f x ≤ B x) ∧ ∀ v : Qb (𝓡 n) q,
          |mvfderiv (𝓡 n) B q v| ≤ C * g.cV q v)
    (hγ : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ)
    (hγU : MapsTo γ (Icc 0 1) U) :
    edist (f (γ 0)) (f (γ 1)) ≤ ENNReal.ofReal C * g.pathELength γ 0 1 := by
  have yI := iC1 g hf hC hsupport hγ
    zero_le_one hγU
  have ano : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 (γ ∘ fun t : ℝ ↦ 1 - t) :=
    hγ.comp ((contMDiff_const.sub contMDiff_id) :
      Qj (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) 1 (fun t : ℝ ↦ 1 - t))
  have meZ : MapsTo (γ ∘ fun t : ℝ ↦ 1 - t) (Icc 0 1) U := by
    intro t ht
    apply hγU
    constructor <;> linarith [ht.1, ht.2]
  have wL := iC1 g hf hC hsupport ano
    zero_le_one meZ
  rw [meX g hγ] at wL
  simp only [Function.comp_apply, sub_self, sub_zero] at wL
  rw [edist_dist, Real.dist_eq, abs_eq_max_neg, ENNReal.ofReal_max, neg_sub]
  exact max_le wL yI
end PoincareMT.abG
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
variable {n : ℕ} {N : Type*} [Qc N]
  [Qd (Qa ℝ (Fin n)) N] [Qf (𝓡 n) ∞ N]
theorem zfX
    (F : ℕ → ℝ × N → ℝ) (V : ℕ → Set (ℝ × N)) (hV : ∀ k, IsOpen (V k))
    {ε : ℝ} (hε : 0 < ε) (ν : N → Qa ℝ (Fin n) → ℝ)
    (hsmooth : ∀ᶠ k in atTop,
      Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (F k) (V k) ∧
        Icc (-ε) ε ×ˢ (univ : Set N) ⊆ V k)
    (hvalue : ∀ δ > 0, ∀ᶠ k in atTop, ∀ y : N, ∀ s ∈ Icc (-ε) ε,
      |F k (s, y) - s| ≤ δ)
    (aJ1 : ∀ δ > 0, ∀ᶠ k in atTop, ∀ y : N, ∀ s ∈ Ioo (-ε) ε,
      |deriv (fun r => F k (r, y)) s - 1| ≤ δ)
    (aPC : ∀ δ > 0, ∀ᶠ k in atTop, ∀ y : N, ∀ s ∈ Ioo (-ε) ε,
      ∀ v : Qa ℝ (Fin n),
        |mvfderiv (𝓡 n) (fun z => F k (s, z)) y v| ≤ δ * ν y v) :
    ∃ u : ℕ → N → ℝ,
      (∀ᶠ k in atTop, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (u k) ∧
        (∀ y, u k y ∈ Ioo (-ε) ε ∧ F k (u k y, y) = 0) ∧
        ∀ y s, s ∈ Ioo (-ε) ε → (F k (s, y) = 0 ↔ s = u k y)) ∧
      ∀ δ > 0, ∀ᶠ k in atTop,
        (∀ y, |u k y| ≤ δ) ∧
        ∀ (y : N) (v : Qa ℝ (Fin n)),
          |mvfderiv (𝓡 n) (u k) y v| ≤ δ * ν y v := by
  classical
  let good (k : ℕ) : Prop :=
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (F k) (V k) ∧
      Icc (-ε) ε ×ˢ (univ : Set N) ⊆ V k ∧
      (∀ y : N, ∀ s ∈ Icc (-ε) ε, |F k (s, y) - s| ≤ ε / 2) ∧
      (∀ y : N, ∀ s ∈ Ioo (-ε) ε, (1 / 2 : ℝ) ≤ deriv (fun r => F k (r, y)) s) ∧
      ∀ y : N, ∀ s ∈ Ioo (-ε) ε, ∀ v : Qa ℝ (Fin n),
        |mvfderiv (𝓡 n) (fun z => F k (s, z)) y v| ≤ 1 * ν y v
  have hg : ∀ᶠ k in atTop, good k := by
    filter_upwards [hsmooth, hvalue (ε / 2) (by positivity),
      aJ1 (1 / 2) (by norm_num), aPC 1 (by norm_num)] with k hk hv hd hh
    refine ⟨hk.1, hk.2, hv, ?_, hh⟩
    intro y s hs
    have h := (abs_le.mp (hd y s hs)).1
    linarith
  let P (k : ℕ) (u : N → ℝ) : Prop :=
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ y, u y ∈ Ioo (-ε) ε ∧ F k (u y, y) = 0) ∧
      ∀ y s, s ∈ Ioo (-ε) ε → (F k (s, y) = 0 ↔ s = u y)
  have hex (k : ℕ) : ∃ u : N → ℝ, good k → P k u := by
    by_cases hk : good k
    · obtain ⟨u, hu, hr, he, _, _⟩ := qiJ
        (hV k) hk.1 hε (by linarith : ε / 2 < ε) hk.2.1 ν
        hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2
      exact ⟨u, fun _ => ⟨hu, hr, he⟩⟩
    · exact ⟨fun _ => 0, fun h => (hk h).elim⟩
  choose u hu using hex
  refine ⟨u, hg.mono (fun k hk => hu k hk), ?_⟩
  intro δ hδ
  let r := min δ (ε / 2)
  have hr : 0 < r := lt_min hδ (by positivity)
  filter_upwards [hg, hvalue r hr, aPC (δ / 2) (by positivity)] with k hk hv hh
  obtain ⟨w, _, hw, _, ju, hdiff⟩ := qiJ
    (hV k) hk.1 hε ((min_le_right δ (ε / 2)).trans_lt (by linarith)) hk.2.1 ν
    hv hk.2.2.2.1 hh
  have heq : u k = w := by
    funext y
    exact (((hu k hk).2.2 y (w y) (hw y).1).mp (hw y).2).symm
  rw [heq]
  refine ⟨fun y => (ju y).trans (min_le_left _ _), ?_⟩
  intro y v
  simpa only [show 2 * (δ / 2) = δ by ring] using hdiff y v
end Poincare.Manifold
end
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle
namespace PoincareMT.a9f
noncomputable def cvI (r x : ℝ) : ℝ := x * Real.log (x / r) - x + r
theorem qjS {r x : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hne : x ≠ r) : 0 < cvI r x := by
  have hneq : r / x ≠ 1 := by
    intro h
    exact hne ((div_eq_one_iff_eq (ne_of_gt hx)).mp h).symm
  have h := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hr hx) hneq) hx
  rw [Real.log_div (ne_of_gt hr) (ne_of_gt hx)] at h
  have heq : x * (r / x - 1) = r - x := by field_simp
  rw [heq] at h
  unfold cvI
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hr)]
  nlinarith
theorem qjT {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    0 ≤ cvI r x := by
  by_cases h : x = r
  · subst x
    simp [cvI, ne_of_gt hr]
  · exact (qjS hr hx h).le
theorem qjU {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    cvI r x = 0 ↔ x = r := by
  constructor
  · intro h
    by_contra hne
    exact (ne_of_gt (qjS hr hx hne)) h
  · rintro rfl
    simp [cvI, ne_of_gt hr]
theorem zkC {X : Type*} [Qc X]
    {R : X → ℝ} (hR : Qp R) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ x, 0 < R x) : Qp (fun x => cvI r (R x)) :=
  ((hR.mul ((hR.div_const r).log (fun x => ne_of_gt (div_pos (hpos x) hr)))).sub hR).add
    continuous_const
variable {n : ℕ} {M : Type*} [Qc M] [Qm M]
  [Qu M] [T3Space M] [CompactSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
omit [CompactSpace M] in
theorem zkk (g : RiemannianMetric n M)
    {R : M → ℝ} {r : ℝ} (hr : 0 < r) (hpos : ∀ x, 0 < R x) :
    0 ≤ ∫ x, cvI r (R x) ∂g.e6 :=
  integral_nonneg (fun x => qjT hr (hpos x))
theorem zkm (g : RiemannianMetric n M)
    {R : M → ℝ} (hR : Qp R) {r : ℝ} (hr : 0 < r)
    (hpos : ∀ x, 0 < R x) :
    (∫ x, cvI r (R x) ∂g.e6) = 0 ↔ ∀ x, R x = r := by
  let : g.e6.IsOpenPosMeasure := g.b9a
  have hc := zkC hR hr hpos
  have hi := hc.integrable_of_hasCompactSupport (μ := g.e6)
    (HasCompactSupport.of_compactSpace _)
  constructor
  · intro h
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun x => qjT hr (hpos x)) hi).mp h
    have heq := Measure.eq_of_ae_eq hae hc continuous_const
    intro x
    exact (qjU hr (hpos x)).mp (congrFun heq x)
  · intro h
    simp only [show (fun x => cvI r (R x)) = fun _ => 0 from funext
      (fun x => (qjU hr (hpos x)).mpr (h x)), integral_zero]
end PoincareMT.a9f
end
section
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology
namespace PoincareMT.bY.Splitting.MaximumPrinciple
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
def dCJ {g : ℝ → RiemannianMetric n M}
    (D : ∀ t, aO (g t)) (U : Set M)
    (J : Set ℝ) (v : M → ℝ → ℝ) : Prop :=
  ∀ x ∈ U, ∀ t ∈ J, ∀ (ψ : M → ℝ) (W : Set M),
    IsOpen W → x ∈ W → Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ W →
    ψ x = v x t → (∀ᶠ y in 𝓝 x, ψ y ≤ v y t) →
    ∃ (τ : ℝ → ℝ) (d : ℝ), Qs τ d t ∧ τ t = v x t ∧
      (∀ᶠ s in 𝓝 t, v x s ≤ τ s) ∧
      (D t).laplacian ψ x ≤ d
theorem vMb
    {D : Set M} (hD : Qo D) {g : ℝ → RiemannianMetric n M}
    (conn : ∀ t, aO (g t))
    {a b : ℝ} (hab : a < b) {u v ut : M → ℝ → ℝ}
    (hu : Ql (fun z : M × ℝ => u z.1 z.2) (D ×ˢ Icc a b))
    (hv : Ql (fun z : M × ℝ => v z.1 z.2) (D ×ˢ Icc a b))
    (hus : ∀ t ∈ Ioo a b,
      Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => u x t) (interior D))
    (hud : ∀ x ∈ interior D, ∀ t ∈ Ioo a b, Qs (u x) (ut x t) t)
    (hup : ∀ x ∈ interior D, ∀ t ∈ Ioo a b,
      ut x t ≤ (conn t).laplacian (fun y => u y t) x)
    (hvs : dCJ conn (interior D) (Ioo a b) v)
    (oC : ∀ x ∈ D, u x a ≤ v x a)
    (ahi : ∀ x ∈ D, x ∉ interior D → ∀ t ∈ Icc a b, u x t ≤ v x t) :
    ∀ x ∈ D, ∀ t ∈ Icc a b, u x t ≤ v x t := by
  have bFZ : ∀ x ∈ D, ∀ t ∈ Ico a b, u x t ≤ v x t := by
    intro x hx t ht
    by_contra hnot
    have hpos : 0 < u x t - v x t := sub_pos.mpr (lt_of_not_ge hnot)
    have htpos : a < t := by
      rcases ht.1.eq_or_lt with heq | hlt
      · exact False.elim ((not_lt_of_ge (oC x hx)) (heq ▸ lt_of_not_ge hnot))
      · exact hlt
    let ε : ℝ := (u x t - v x t) / (2 * (t - a))
    have hε : 0 < ε := div_pos hpos (mul_pos (by norm_num) (sub_pos.mpr htpos))
    let w : M × ℝ → ℝ := fun z => u z.1 z.2 - v z.1 z.2 - ε * (z.2 - a)
    have hw : Ql w (D ×ˢ Icc a t) :=
      ((hu.sub hv).mono (prod_mono_right (Icc_subset_Icc_right ht.2.le))).sub
        (by fun_prop)
    obtain ⟨z, hz, dkw⟩ := (hD.prod isCompact_Icc).exists_isMaxOn
      (show (D ×ˢ Icc a t).Nonempty from ⟨(x, t), hx, htpos.le, le_rfl⟩) hw
    have vMC : 0 < w (x, t) := by
      dsimp [w, ε]
      have htne : t - a ≠ 0 := (sub_pos.mpr htpos).ne'
      field_simp
      nlinarith
    have hwz : 0 < w z := vMC.trans_le (dkw ⟨hx, htpos.le, le_rfl⟩)
    have hzT : z.2 ∈ Icc a b := ⟨hz.2.1, hz.2.2.trans ht.2.le⟩
    have hzpos : a < z.2 := by
      by_contra hn
      have hza : z.2 = a := le_antisymm (le_of_not_gt hn) hz.2.1
      have hi := oC z.1 hz.1
      have hp : 0 < u z.1 a - v z.1 a := by simpa [w, hza] using hwz
      linarith
    have huz : v z.1 z.2 < u z.1 z.2 := by
      have := mul_nonneg hε.le (sub_nonneg.mpr hz.2.1)
      dsimp [w] at hwz
      linarith
    have hzU : z.1 ∈ interior D := by
      by_contra hn
      exact (not_lt_of_ge (ahi z.1 hz.1 hn z.2 hzT)) huz
    have hzI : z.2 ∈ Ioo a b := ⟨hzpos, hz.2.2.trans_lt ht.2⟩
    let C := u z.1 z.2 - v z.1 z.2
    let ψ : M → ℝ := fun y => u y z.2 - C
    have hψs : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ (interior D) :=
      (hus z.2 hzI).sub contMDiffOn_const
    have hψeq : ψ z.1 = v z.1 z.2 := by dsimp [ψ, C]; ring
    have ij1 : ∀ᶠ y in 𝓝 z.1, ψ y ≤ v y z.2 := by
      filter_upwards [isOpen_interior.mem_nhds hzU] with y hy
      have h := dkw (show (y, z.2) ∈ D ×ˢ Icc a t from ⟨interior_subset hy, hz.2⟩)
      dsimp [w, ψ, C] at *
      linarith
    obtain ⟨τ, d, hτd, d3Q, lx6, hψp⟩ :=
      hvs z.1 hzU z.2 hzI ψ (interior D) isOpen_interior hzU hψs hψeq ij1
    have kNE : (conn z.2).laplacian ψ z.1 =
        (conn z.2).laplacian (fun y => u y z.2) z.1 := by
      change (conn z.2).laplacian
        (fun y => u y z.2 - C) z.1 = _
      rw [aO.Dirichlet.fES (conn z.2) isOpen_interior
          (hus z.2 hzI) (show ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞
            (fun _ : M => C) (interior D) from contMDiffOn_const) hzU]
      have hconst : (conn z.2).laplacian (fun _ : M => C) z.1 = 0 := by
        simp [aO.laplacian, aO.k8,
          aO.axg, mvfderiv_const]
      rw [hconst, sub_zero]
    rw [kNE] at hψp
    have hp := hup z.1 hzU z.2 hzI
    have hd : Qs (fun s => u z.1 s - τ s - ε * (s - a))
        (ut z.1 z.2 - d - ε) z.2 := by
      convert ((hud z.1 hzU z.2 hzI).sub hτd).sub
        (((hasDerivAt_id z.2).sub_const a).const_mul ε) using 1 <;>
        first | rfl | simp
    have htm : IsLocalMaxOn (fun s => u z.1 s - τ s - ε * (s - a))
        (Icc a t) z.2 := by
      filter_upwards [self_mem_nhdsWithin, lx6.filter_mono nhdsWithin_le_nhds]
        with s hs hτs
      have h := dkw (show (z.1, s) ∈ D ×ˢ Icc a t from ⟨hz.1, hs⟩)
      dsimp [w] at h
      change u z.1 s - τ s - ε * (s - a) ≤
        u z.1 z.2 - τ z.2 - ε * (z.2 - a)
      rw [d3Q]
      linarith
    have hcone : a - z.2 ∈ posTangentConeAt (Icc a t) z.2 :=
      sub_mem_posTangentConeAt_of_segment_subset
        ((convex_Icc a t).segment_subset hz.2 ⟨le_rfl, htpos.le⟩)
    have akF := htm.hasFDerivWithinAt_nonpos hd.hasDerivWithinAt.hasFDerivWithinAt hcone
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at akF
    nlinarith
  intro x hx t ht
  have huc : Ql (u x) (Icc a b) :=
    hu.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hx, hs⟩)
  have hvc : Ql (v x) (Icc a b) :=
    hv.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hx, hs⟩)
  have h := le_on_closure (bFZ x hx)
    (show ContinuousOn (u x) (closure (Ico a b)) by simpa [closure_Ico hab.ne] using huc)
    (show ContinuousOn (v x) (closure (Ico a b)) by simpa [closure_Ico hab.ne] using hvc)
  exact h (by simpa [closure_Ico hab.ne] using ht)
end PoincareMT.bY.Splitting.MaximumPrinciple
end
end
section
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.je
variable {M : Type u} {X : Type (max u v)}
  [Qc M] [Qc X]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) X]
noncomputable def xF5
    {kind : bkU} {p : akp}
    (e : Jd (𝓡 3) (𝓡 3) M X ∞)
    (K : aRl kind p e.source) :
    aRl kind p e.target := by
  letI : Qc K.model := K.az6
  letI : Qd (Qa ℝ (Fin 3)) K.model := K.aEV
  letI : Qf (𝓡 3) ∞ K.model := K.aKT
  let L := ULift.{v} K.model
  letI : Qd (Qa ℝ (Fin 3)) L :=
    Poincare.Manifold.aMS _ K.model
  letI : Qf (𝓡 3) ∞ L := Poincare.Manifold.aTa (𝓡 3) K.model
  let d : Diffeomorph (𝓡 3) (𝓡 3) L K.model ∞ :=
    Poincare.Manifold.bdh (𝓡 3) K.model
  refine {
    model := L
    az6 := inferInstance
    aEV := inferInstance
    aKT := inferInstance
    aXi := ?_
    aZO := ?_
    forward := d.symm ∘ K.forward ∘ e.symm
    inverse := e ∘ K.inverse ∘ d
    auh := fun y => e.toPartialEquiv.map_source (K.auh (d y))
    tA := ?_
    z7 := ?_
    aa6 := ?_
    yF := ?_
  }
  · cases kind with
    | euclidean =>
      exact ((d.toHomeomorph.trans K.aXi).trans Homeomorph.ulift).trans
        Homeomorph.ulift.symm
    | bcw =>
      exact ((d.toHomeomorph.trans K.aXi).trans Homeomorph.ulift).trans
        Homeomorph.ulift.symm
  · cases kind with
    | euclidean =>
      obtain ⟨k⟩ := K.aZO
      exact ⟨d.trans k⟩
    | bcw =>
      obtain ⟨k⟩ := K.aZO
      refine ⟨{
        cover := d.symm ∘ k.cover
        image_eq := ?_
        fibers := ?_
        aHq := ?_
      }⟩
      · rw [image_comp, k.image_eq, image_univ]
        exact d.symm.surjective.range_eq
      · intro x y hx hy
        exact d.symm.injective.eq_iff.trans (k.fibers x y hx hy)
      · intro x
        exact (k.aHq x).comp (𝓡 3) L (d.symm.isLocalDiffeomorph (k.cover x))
  · intro x hx
    simp only [Function.comp_apply, d.apply_symm_apply]
    exact (congrArg (fun y => e y)
      (K.tA _ (e.toPartialEquiv.map_target hx))).trans (e.toPartialEquiv.right_inv hx)
  · intro y
    simp only [Function.comp_apply]
    exact (congrArg (fun z => d.symm (K.forward z))
      (e.toPartialEquiv.left_inv (K.auh (d y)))).trans
      ((congrArg d.symm (K.z7 (d y))).trans (d.symm_apply_apply y))
  · apply (d.symm.contMDiff.contMDiffOn (s := univ)).comp
      (K.aa6.comp e.contMDiffOn_invFun (fun _ hx => e.toPartialEquiv.map_target hx))
    exact fun _ _ => mem_univ _
  · apply e.contMDiffOn_toFun.comp
      (K.yF.comp d.contMDiff.contMDiffOn (fun _ _ => mem_univ _))
    exact fun y _ => K.auh (d y)
variable [Qf (𝓡 3) ∞ M] [Qm M] [Qu M] [T3Space M]
theorem xF6 {g : RiemannianMetric 3 M} (N : nJ g)
    (e : Qn M X)
    (hf : Qg (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : Qg (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hsource : N.carrier ⊆ e.source) :
    Nonempty (aRl N.aqJ N.puncture (e '' N.carrier)) := by
  let d : Jd (𝓡 3) (𝓡 3) M X ∞ := {
    toFun := e
    invFun := e.symm
    source := N.carrier
    target := e '' N.carrier
    open_source := N.rO
    open_target := e.isOpen_image_of_subset_source N.rO hsource
    map_source' := fun x hx => ⟨x, hx, rfl⟩
    map_target' := by
      rintro _ ⟨x, hx, rfl⟩
      simpa only [e.left_inv (hsource hx)] using hx
    left_inv' := fun x hx => e.left_inv (hsource hx)
    right_inv' := by
      rintro _ ⟨x, hx, rfl⟩
      exact e.right_inv (e.map_source (hsource hx))
    contMDiffOn_toFun := hf.mono hsource
    contMDiffOn_invFun := hi.mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact e.map_source (hsource hx))
  }
  exact ⟨xF5 d N.aIN⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.je
open nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
private noncomputable def jUv (u : ℝ) (z : e8) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  let A : V →L[ℝ] E₃ :=
    (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => (q : E₃)) z.1).comp
      (ContinuousLinearMap.fst ℝ E₂ ℝ)
  (2 * (1 - u)) • ContinuousLinearMap.bilinearComp (σ₁₃' := RingHom.id ℝ)
      (innerSL ℝ : E₃ →L[ℝ] E₃ →L[ℝ] ℝ) A A +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.snd ℝ E₂ ℝ) (ContinuousLinearMap.snd ℝ E₂ ℝ)
private theorem lZ0 (u : ℝ) (z : e8) (v w : V) :
    jUv u z v w = ada u z v w := rfl
private theorem pLi (B : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    B v v = ∑ i : Fin 3, ∑ j : Fin 3,
      B (oK i) (oK j) *
        (![v.1 0, v.1 1, v.2] i : ℝ) * (![v.1 0, v.1 1, v.2] j : ℝ) := by
  conv_lhs => rw [← lNy v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
private theorem xGT (u : ℝ) (z : e8) (v : V) :
    jUv u z v v =
      ∑ i : Fin 3, (![2 * (1 - u), 2 * (1 - u), 1] i : ℝ) *
        (![v.1 0, v.1 1, v.2] i : ℝ) ^ 2 := by
  have acN (i j : Fin 3) :
      jUv u z (oK i)
        (oK j) =
      Matrix.diagonal (![2 * (1 - u), 2 * (1 - u), 1] : Fin 3 → ℝ) i j := by
    rw [lZ0,
      ← jPP (ada u) z i j]
    change ab6 u (chartAt E₂ z.1) (chartAt E₂ z.1 z.1, z.2) i j = _
    rw [lOK]
  rw [pLi]
  simp [acN, Matrix.diagonal_apply, pow_two, mul_assoc]
private theorem xGU {u : ℝ} (hu : u < 1)
    (B : abl) (z : e8) :
    ah1 u B 0 z =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (![2 * (1 - u), 2 * (1 - u), 1] i : ℝ)⁻¹ *
        (![2 * (1 - u), 2 * (1 - u), 1] j : ℝ)⁻¹ *
          (B z (oK i) (oK j) -
            ada u z
              (oK i) (oK j)) ^ 2 := by
  simp only [ah1, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
  unfold akP
  rw [ebr hu.ne]
  have hvec : (![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] : Fin 3 → ℝ) =
      fun i => (![2 * (1 - u), 2 * (1 - u), 1] i : ℝ)⁻¹ := by
    ext i
    fin_cases i <;> norm_num
  rw [hvec, flK (ι := Fin 2) (κ := Fin 3)]
  simp only [Fin.prod_univ_two, abt,
    ab6, jPP]
  exact ((finTwoArrowEquiv (Fin 3)).sum_comp (fun p : Fin 3 × Fin 3 =>
    (![2 * (1 - u), 2 * (1 - u), 1] p.1 : ℝ)⁻¹ *
    (![2 * (1 - u), 2 * (1 - u), 1] p.2 : ℝ)⁻¹ *
      (B z (oK p.1) (oK p.2) -
        ada u z
          (oK p.1) (oK p.2)) ^ 2)).trans
    (Fintype.sum_prod_type _)
theorem xGV
    {epsilon u : ℝ} (hepsilon : 0 < epsilon) (hu : u < 1)
    {B : abl} (lZ : acF epsilon u B)
    (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (L : V →L[ℝ] V →L[ℝ] ℝ) (hL : ∀ v w, L v w = B z v w) (v : V) :
    |B z v v - ada u z v v| ≤
      epsilon * ada u z v v := by
  classical
  let D := jUv u z
  let d : Fin 3 → ℝ := ![2 * (1 - u), 2 * (1 - u), 1]
  have hd (i : Fin 3) : 0 < d i := by
    fin_cases i <;> norm_num [d] <;> linarith only [hu]
  have hsq : (∑ i : Fin 3, ∑ j : Fin 3,
      (d i)⁻¹ * (d j)⁻¹ *
        ((L - D) (oK i) (oK j)) ^ 2) ≤
      epsilon ^ 2 := by
    obtain ⟨_, bound, hbound, yJ⟩ := lZ
    have hzero := (dbl hu B (Nat.zero_le _) z).trans
      ((yJ z hz).trans hbound.le)
    rw [xGU hu] at hzero
    simpa only [d, D, sub_apply, hL, lZ0] using hzero
  have zL := puG d hd
    (fun i j => (L - D) (oK i) (oK j))
    ![v.1 0, v.1 1, v.2] hepsilon.le hsq
  rw [← pLi, ← xGT] at zL
  simpa only [D, sub_apply, hL, lZ0] using zL
theorem xGW
    {epsilon u : ℝ} (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 2) (hu : u < 1)
    {B : abl} (lZ : acF epsilon u B)
    (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (L : V →L[ℝ] V →L[ℝ] ℝ) (hL : ∀ v w, L v w = B z v w) (v : V) :
    (1 / 2 : ℝ) * ada u z v v ≤ B z v v ∧
      B z v v ≤ (3 / 2 : ℝ) * ada u z v v := by
  have zL := xGV hepsilon hu lZ z hz L hL v
  have hnonneg : 0 ≤ ada u z v v := by
    change 0 ≤ 2 * (1 - u) * inner ℝ (E := E₃) _ _ + v.2 * v.2
    exact add_nonneg (mul_nonneg (by linarith only [hu]) real_inner_self_nonneg)
      (mul_self_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right cQ hnonneg
  constructor <;> linarith only [(abs_le.mp zL).1, (abs_le.mp zL).2, hmul]
end PoincareMT.je
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
private theorem pHj (hC : kD.{u})
    {J : Set ℝ} (F : bY 3 M J) :
    Qp (fun z : J × M => (F.connection z.1.val).aF z.2) := by
  have hmap : Qp (fun z : J × M => (z.1.val, z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have h := (hC.azp 3 M J F).continuousOn.comp_continuous hmap
    (fun z => ⟨z.1.property, mem_univ z.2⟩)
  exact h
theorem lXa (hC : kD.{u})
    {J : Set ℝ} (F : bY 3 M J) {K : Set M} (hK : Qo K)
    (t : J) {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ s : J in 𝓝 t, ∀ x ∈ K,
      |(F.connection s.val).aF x -
        (F.connection t.val).aF x| < eta := by
  have hf := pHj hC F
  have hbase := hf.comp (continuous_const.prodMk continuous_snd :
    Qp (fun z : J × M => (t, z.2)))
  have hdiff := (hf.sub hbase).abs
  apply hK.eventually_forall_of_forall_eventually
  intro x _
  exact hdiff.continuousAt.eventually (Iio_mem_nhds (by
    change |(F.connection t.val).aF x -
      (F.connection t.val).aF x| < eta
    simpa only [sub_self, abs_zero] using jh))
theorem lVP (hC : kD.{u})
    {J : Set ℝ} (F : bY 3 M J) {K : Set M} (hK : Qo K) :
    Qp (fun t : J => aem (F.metric t.val) (F.connection t.val) K) := by
  have h := hK.continuous_sSup
    (f := fun (t : J) x => (F.connection t.val).aF x)
    (pHj hC F)
  simpa only [aem, image_eq_range] using h
variable [Qm M] [Qu M] [T3Space M]
theorem gHD {g : RiemannianMetric 3 M} (N : nJ g) :
    ∃ m : ℝ, 0 < m ∧ ∃ b : ℝ, 1 ≤ b ∧ b < N.aan ∧
      (∀ x ∈ N.carrier, m ≤ N.connection.aF x) ∧
      ∀ x ∈ N.carrier, ∀ y ∈ N.carrier,
        N.connection.aF y ≤ b * N.connection.aF x := by
  obtain ⟨x0, hx0⟩ := N.aA1
  have bDp : x0 ∈ N.carrier := by
    rw [N.ar6] at hx0
    have bty := interior_subset hx0
    rw [N.al8] at bty
    exact bty.1
  have hR0 := N.ahx x0 bDp
  obtain ⟨b, hb, hratio⟩ := N.aKj
  have hb1 : 1 ≤ b := by
    nlinarith [hratio x0 bDp x0 bDp]
  have hbpos : 0 < b := zero_lt_one.trans_le hb1
  refine ⟨N.connection.aF x0 / b, div_pos hR0 hbpos,
    b, hb1, hb, ?_, hratio⟩
  intro x hx
  exact (div_le_iff₀ hbpos).mpr (by
    simpa only [mul_comm] using hratio x hx x0 bDp)
theorem xuU [CompactSpace M]
    (hC : kD.{u}) {J : Set ℝ} (F : bY 3 M J)
    (t : J) (N : nJ (F.metric t.val))
    (aeS : N.connection = F.connection t.val) :
    ∃ b' : ℝ, b' < N.aan ∧
      ∀ᶠ s : J in 𝓝 t,
        (∀ x ∈ N.carrier, 0 < (F.connection s.val).aF x) ∧
        ∀ x ∈ N.carrier, ∀ y ∈ N.carrier,
          (F.connection s.val).aF y ≤
            b' * (F.connection s.val).aF x := by
  obtain ⟨m, hm, b, hb1, hbC, jG, hratio⟩ := gHD N
  rw [aeS] at jG hratio
  have hbpos : 0 < b := zero_lt_one.trans_le hb1
  have hd : 0 < N.aan - b := sub_pos.mpr hbC
  let eta := min (m / 2) ((N.aan - b) * m / (4 * (b + 1)))
  have jh : 0 < eta :=
    lt_min (half_pos hm) (div_pos (mul_pos hd hm) (by positivity))
  have dEX : eta ≤ m / 2 := min_le_left _ _
  have afd8 : (b + 1) * eta ≤ (N.aan - b) * m / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (b + 1))).mp
      (min_le_right (m / 2) ((N.aan - b) * m / (4 * (b + 1))))
    change eta * (4 * (b + 1)) ≤ (N.aan - b) * m at h
    nlinarith
  have iJ := lXa hC F isCompact_univ t jh
  refine ⟨(N.aan + b) / 2, by linarith, ?_⟩
  filter_upwards [iJ] with s hs
  have ew4 (x : M) (hx : x ∈ N.carrier) :
      m / 2 < (F.connection s.val).aF x := by
    have hdiff := (abs_lt.mp (hs x (mem_univ x))).1
    linarith [jG x hx]
  refine ⟨fun x hx => (half_pos hm).trans (ew4 x hx), ?_⟩
  intro x hx y hy
  have hdx := (abs_lt.mp (hs x (mem_univ x))).1
  have hdy := (abs_lt.mp (hs y (mem_univ y))).2
  have aJy := mul_lt_mul_of_pos_left hdx hbpos
  have bsp := mul_lt_mul_of_pos_left (ew4 x hx) (half_pos hd)
  have afd9 := hratio x hx y hy
  nlinarith
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
variable {M X : Type u} [Qc M] [Qc X]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qf (𝓡 3) ∞ M] [Qf (𝓡 3) ∞ X]
  (f : Jd (𝓡 3) (𝓡 3) M X ∞) (hsource : f.source = univ)
noncomputable def xP6
    {kind : bay} (N : bvX kind (univ : Set M)) :
    bvX kind f.target := by
  letI := N.az6
  letI := N.aEV
  letI := N.aKT
  have hf : Qj (𝓡 3) (𝓡 3) ∞ f :=
    contMDiffOn_univ.mp (hsource ▸ f.contMDiffOn_toFun)
  have hall (x : M) : x ∈ f.source := hsource.symm ▸ mem_univ x
  refine {
    model := N.model
    az6 := N.az6
    aEV := N.aEV
    aKT := N.aKT
    aXi := N.aXi
    aZO := N.aZO
    forward := f ∘ N.forward
    inverse := N.inverse ∘ f.symm
    cBp := fun y => f.map_source (hall (N.forward y))
    tA := ?_
    z7 := ?_
    aa6 := hf.comp N.aa6
    yF := N.yF.comp f.contMDiffOn_invFun
      (fun y _ => mem_univ (f.symm y))
  }
  · intro x hx
    dsimp only [Function.comp_apply]
    rw [N.tA (f.symm x) (mem_univ _)]
    exact f.toPartialEquiv.right_inv hx
  · intro y
    dsimp only [Function.comp_apply]
    change N.inverse (f.toPartialEquiv.symm (f.toPartialEquiv (N.forward y))) = y
    rw [f.toPartialEquiv.left_inv (hall (N.forward y)), N.z7 y]
noncomputable def pOx
    {kind : bay} (N : aDp kind (univ : Set M))
    (p : M) (xO : f.target = connectedComponent (f p)) :
    aDp kind f.target := by
  letI := N.model.bXs
  have hf : Qp f :=
    continuousOn_univ.mp (hsource ▸ f.contMDiffOn_toFun.continuousOn)
  have himage : f '' univ = f.target := by
    simpa only [hsource] using f.toPartialEquiv.image_source_eq_target
  let e : (univ : Set M) ≃ₜ f.target :=
    f.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource
      (hsource ▸ Subset.refl (univ : Set M)) himage
  refine {
    model := N.model
    homeomorph := e.symm.trans N.homeomorph
    connected := himage ▸ N.connected.image f hf.continuousOn
    compact := himage ▸ N.compact.image hf
    component := ⟨f p, xO⟩
    bI9 := xP6 f hsource N.bI9
    dS0 := ?_
  }
  let := N.bI9.az6
  obtain ⟨xP7, xP8⟩ := N.dS0
  exact ⟨xP7, fun x => xP8 (e.symm x)⟩
end PoincareMT.je
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xOb
    {M : Type u} [Qc M] [T3Space M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [Qx M] (g : RiemannianMetric 3 M) (y o z : M)
    (hyo : y ≠ o) (hyz : y ≠ z) :
    ∃ (c : Qn M (Qa ℝ (Fin 3))) (r eta : ℝ),
      0 < r ∧ 0 < eta ∧
      closedBall (0 : Qa ℝ (Fin 3)) r ⊆ c.target ∧
      o ∉ c.symm '' ball 0 r ∧ z ∉ c.symm '' ball 0 r ∧
      g.ball y eta ⊆ c.source ∩ c ⁻¹' ball 0 r := by
  let := g.toMetricSpace
  let c := (chartAt (Qa ℝ (Fin 3)) y).transHomeomorph
    (Homeomorph.addRight (-(chartAt (Qa ℝ (Fin 3)) y) y))
  have hyc : y ∈ c.source := mem_chart_source _ y
  have hcy : c y = 0 := by simp [c]
  have hzero : (0 : Qa ℝ (Fin 3)) ∈ c.target := hcy ▸ c.map_source hyc
  have yQ : c.symm 0 = y := by simpa only [hcy] using c.left_inv hyc
  let V : Set M := {o}ᶜ ∩ {z}ᶜ
  have hV : IsOpen V := isClosed_singleton.isOpen_compl.inter
    isClosed_singleton.isOpen_compl
  have hyV : y ∈ V := ⟨hyo, hyz⟩
  have hU : IsOpen (c.target ∩ c.symm ⁻¹' V) :=
    c.symm.continuousOn.isOpen_inter_preimage c.open_target hV
  have aO7 : (0 : Qa ℝ (Fin 3)) ∈ c.target ∩ c.symm ⁻¹' V :=
    ⟨hzero, by simpa only [mem_preimage, yQ] using hyV⟩
  obtain ⟨r, hr, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hU.mem_nhds aO7)
  have iye : IsOpen (c.source ∩ c ⁻¹' ball 0 r) :=
    c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball
  have xPp : y ∈ c.source ∩ c ⁻¹' ball 0 r :=
    ⟨hyc, by simpa only [mem_preimage, hcy, mem_ball, dist_self] using hr⟩
  obtain ⟨eta, jh, d7⟩ := Metric.mem_nhds_iff.mp (iye.mem_nhds xPp)
  refine ⟨c, r, eta, hr, jh, fun x hx => (hclosed hx).1, ?_, ?_, ?_⟩
  · rintro ⟨x, hx, hxo⟩
    exact (hclosed (ball_subset_closedBall hx)).2.1 hxo
  · rintro ⟨x, hx, hxz⟩
    exact (hclosed (ball_subset_closedBall hx)).2.2 hxz
  · simpa only [g.toMetricSpace_ball y eta] using d7
end PoincareMT.je
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
private theorem pOp
    {S A B : Set (Qa ℝ (Fin 3))} {r : ℝ} (hr : 0 < r)
    (hSr : S ⊆ ball 0 r) (hA : IsOpen A) (hB : IsOpen B)
    (hdis : Disjoint A B) (hcover : A ∪ B = Sᶜ) (hbounded : Bornology.IsBounded A) :
    A ⊆ ball 0 r := by
  have hout : {x : Qa ℝ (Fin 3) | r ≤ ‖x‖} ⊆ A ∪ B := by
    intro x hx
    rw [hcover]
    intro hxS
    have h := hSr hxS
    simp only [mem_ball, dist_zero_right] at h
    exact (not_le_of_gt h) hx
  have hpre := Poincare.Topology.jVo
    (E := EuclideanSpace ℝ (Fin 3)) (by rw [← Module.finrank_eq_rank]; simp) hr
  rcases hpre.subset_or_subset hA hB hdis hout with hleft | hright
  · have oL : (univ : Set (Qa ℝ (Fin 3))) ⊆ ball 0 r ∪ A := by
      intro x _
      by_cases hx : ‖x‖ < r
      · exact Or.inl (by simpa only [mem_ball, dist_zero_right] using hx)
      · exact Or.inr (hleft (le_of_not_gt hx))
    exact False.elim (NormedSpace.unbounded_univ ℝ (Qa ℝ (Fin 3))
      ((isBounded_ball.union hbounded).subset oL))
  · intro x hx
    simp only [mem_ball, dist_zero_right]
    by_contra h
    exact Set.disjoint_left.mp hdis hx (hright (le_of_not_gt h))
private theorem xPr
    {M : Type u} [Qc M] [T2Space M]
    (c : Qn M (Qa ℝ (Fin 3)))
    {B : Set (Qa ℝ (Fin 3))} (hcompact : Qo (closure B))
    (htarget : closure B ⊆ c.target) :
    Qo (closure (c.symm '' B)) ∧
      frontier (c.symm '' B) = c.symm '' frontier B := by
  have himage : c.symm.IsImage B (c.symm '' B) := by
    intro x hx
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact (c.symm.injOn (htarget (subset_closure hy)) hx hxy) ▸ hy
    · exact mem_image_of_mem c.symm
  have hclosure : closure (c.symm '' B) = c.symm '' closure B :=
    (image_closure_of_isCompact hcompact (c.symm.continuousOn.mono htarget)).symm
  have hsource : closure (c.symm '' B) ⊆ c.source := by
    rw [hclosure]
    rintro _ ⟨x, hx, rfl⟩
    exact c.map_target (htarget hx)
  refine ⟨?_, ?_⟩
  · rw [hclosure]
    exact hcompact.image_of_continuousOn (c.symm.continuousOn.mono htarget)
  · symm
    simpa only [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target,
      inter_eq_right.mpr (frontier_subset_closure.trans htarget),
      inter_eq_right.mpr (frontier_subset_closure.trans hsource)] using
      himage.frontier.image_eq
theorem xPs
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [Qm M] [Qu M] [T2Space M] [T3Space M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    (c : Qn M (Qa ℝ (Fin 3)))
    (w7 : N.carrier ⊆ c.source) {r : ℝ} (hr : 0 < r)
    (htarget : closedBall (0 : Qa ℝ (Fin 3)) r ⊆ c.target)
    (aaW : c '' N.lK ⊆ ball 0 r) :
    ∃ A : Set M, IsOpen A ∧ Qo (closure A) ∧
      A ⊆ c.symm '' ball 0 r ∧ frontier A = N.lK ∧
      (N.region (-N.epsilon⁻¹) 0 ⊆ A ∨ N.region 0 N.epsilon⁻¹ ⊆ A) := by
  let : Qx aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let e : axX N.epsilon ≃ₜ (c '' N.carrier) :=
    N.coordinate.trans (c.homeomorphOfImageSubsetSource w7 rfl)
  have hcenter : range (fun y : aZ =>
      (e (y, ⟨0, neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos),
        inv_pos.mpr N.epsilon_pos⟩) : Qa ℝ (Fin 3))) =
      c '' N.lK := by
    change range (fun y : aZ => c (N.coordinate
      (y, ⟨0, neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos),
        inv_pos.mpr N.epsilon_pos⟩) : M)) = _
    rw [Set.range_comp', N.fkp]
  have abH : (fun z : axX N.epsilon =>
      (e z : Qa ℝ (Fin 3))) '' {z | (z.2 : ℝ) < 0} =
      c '' N.region (-N.epsilon⁻¹) 0 := by
    change (fun z : axX N.epsilon => c (N.coordinate z : M)) '' _ = _
    rw [← image_image, N.gDr]
  have mo : (fun z : axX N.epsilon =>
      (e z : Qa ℝ (Fin 3))) '' {z | 0 < (z.2 : ℝ)} =
      c '' N.region 0 N.epsilon⁻¹ := by
    change (fun z : axX N.epsilon => c (N.coordinate z : M)) '' _ = _
    rw [← image_image, N.gDs]
  have hsep := Poincare.Topology.fkq
    (inv_pos.mpr N.epsilon_pos)
    (c.isOpen_image_of_subset_source N.rO w7) e
  dsimp only at hsep
  rw [hcenter, abH, mo] at hsep
  obtain ⟨A, B, hA, hB, _, _, hdis, hcover, hfA, hfB, hneg, hpos⟩ := hsep
  have hcompact : Qo (c '' N.lK) :=
    N.ctY.image_of_continuousOn
      (c.continuousOn.mono (N.abQ.trans w7))
  have atG : ∃ V : Set (Qa ℝ (Fin 3)),
      IsOpen V ∧ Bornology.IsBounded V ∧ V ⊆ ball 0 r ∧
      frontier V = c '' N.lK ∧
      (c '' N.region (-N.epsilon⁻¹) 0 ⊆ V ∨ c '' N.region 0 N.epsilon⁻¹ ⊆ V) := by
    rcases Poincare.Topology.ioj
      hcompact hA hB hdis hcover with ⟨hbound, _⟩ | ⟨hbound, _⟩
    · exact ⟨A, hA, hbound, pOp hr aaW hA hB hdis
        hcover hbound, hfA, Or.inl hneg⟩
    · exact ⟨B, hB, hbound, pOp hr aaW hB hA hdis.symm
        ((union_comm B A).trans hcover) hbound, hfB, Or.inr hpos⟩
  obtain ⟨V, hV, gn6, jVp, ctW, fJM⟩ := atG
  have bP9 : closure V ⊆ c.target :=
    ((closure_mono jVp).trans closure_ball_subset_closedBall).trans htarget
  obtain ⟨xPt, xPu⟩ :=
    xPr c gn6.isCompact_closure bP9
  have xPv : c.symm '' (c '' N.lK) = N.lK := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa only [c.left_inv (w7 (N.abQ hy))] using hy
    · intro hx
      exact ⟨c x, mem_image_of_mem c hx,
        c.left_inv (w7 (N.abQ hx))⟩
  refine ⟨c.symm '' V,
    c.isOpen_image_symm_of_subset_target hV (subset_closure.trans bP9),
    xPt, image_mono jVp,
    xPu.trans (by rw [ctW, xPv]), ?_⟩
  rcases fJM with l2h | g9i
  · left
    intro x hx
    exact ⟨c x, l2h (mem_image_of_mem c hx), c.left_inv (w7 hx.1)⟩
  · right
    intro x hx
    exact ⟨c x, g9i (mem_image_of_mem c hx), c.left_inv (w7 hx.1)⟩
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.je
theorem pGO
    {M : Type u} {N : Type v} [Qc M] [Qc N]
    [T3Space M] [T2Space N]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M]
    [Qd (Qa ℝ (Fin 3)) N]
    [Qf (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (e : Qn M N) (p : M)
    {R r C : ℝ} (hR : 0 < R) (hC : 0 < C) (hCr : C * r < R)
    (hcompact : Qo (closure (g.ball p R)))
    (hsource : closure (g.ball p R) ⊆ e.source)
    (hinv : ∀ y ∈ e.target, Qh (𝓡 3) (𝓡 3) 1 e.symm y)
    (hbound : ∀ y ∈ e '' closure (g.ball p R),
      ∀ v : Qb (𝓡 3) y,
        g.cV (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y v) ≤
          C * h.cV y v) :
    h.ball (e p) r ⊆ e '' g.ball p (C * r) := by
  exact RiemannianMetric.dcr
    g h e p hR hC hCr hcompact hsource hinv hbound
end PoincareMT.je
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aKp
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [Qf (𝓡 n) ∞ M] in
theorem iuW {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x) (p : ℝ) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => f x ^ p) := by
  intro x
  exact (Real.contDiffAt_rpow_const_of_ne (hpos x).ne').contMDiffAt.comp x (hf x)
theorem lVV (D : aO g) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x)
    (p : ℝ) (x : M) :
    D.gradient (fun y => f y ^ p) x = (p * f x ^ (p - 1)) • D.gradient f x := by
  simpa only [Function.comp_def, Real.deriv_rpow_const] using
    D.cx0 ((hf x).mdifferentiableAt (by simp))
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hpos x).ne')).differentiableAt
private theorem xnW (D : aO g) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x)
    (p : ℝ) (x : M) (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => f y ^ p) x v =
      p * f x ^ (p - 1) * mvfderiv (𝓡 n) f x v := by
  rw [← D.aha, lVV D hf hpos p]
  simp only [map_smul, smul_apply, smul_eq_mul, D.aha]
theorem xnX (D : aO g) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x)
    (p : ℝ) (x : M) (v w : Qb (𝓡 n) x) :
    D.k8 (fun y => f y ^ p) x v w =
      (p * f x ^ (p - 1)) * D.k8 f x v w +
        p * (p - 1) * f x ^ (p - 2) *
          mvfderiv (𝓡 n) f x v * mvfderiv (𝓡 n) f x w := by
  have aoK := iuW hf hpos p
  have aeH := iuW hf hpos (p - 1)
  have hcoef : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => p * f y ^ (p - 1)) := by
    have hc : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M => p) := contMDiff_const
    exact hc.smul aeH
  have heq : D.gradient (fun y => f y ^ p) =
      (fun y => p * f y ^ (p - 1)) • D.gradient f := by
    funext y
    exact lVV D hf hpos p y
  have hderiv : mvfderiv (𝓡 n) (fun y => p * f y ^ (p - 1)) x v =
      p * (p - 1) * f x ^ (p - 2) * mvfderiv (𝓡 n) f x v := by
    rw [mvfderiv_fun_mul mdifferentiableAt_const ((aeH x).mdifferentiableAt (by simp))]
    simp only [mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul]
    rw [xnW D hf hpos (p - 1)]
    rw [show p - 1 - 1 = p - 2 by ring]
    ring
  rw [D.aHf (aoK x), heq,
    D.connection.isCovariantDerivativeOn.leibniz
      ((D.aH7 (hf x)).mdifferentiableAt (by simp))
      ((hcoef x).mdifferentiableAt (by simp)),
    D.aHf (hf x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul, D.aha, hderiv]
theorem xnd (D : aO g) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x, 0 < f x)
    (p : ℝ) (x : M) :
    D.laplacian (fun y => f y ^ p) x =
      (p * f x ^ (p - 1)) * D.laplacian f x +
        p * (p - 1) * f x ^ (p - 2) *
          g.inner x (D.gradient f x) (D.gradient f x) := by
  unfold aO.laplacian
  simp_rw [xnX D hf hpos]
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [D.e9I]
end PoincareMT.aKp
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Analysis.Calculus
open scoped ContDiff Topology
universe u v
namespace PoincareMT.je
theorem xtG
    {E F : ℕ → Type u}
    [∀ i, Qe (E i)] [∀ i, Qi ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, Qe (F i)] [∀ i, Qi ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    {Ω : ∀ i, Set (E i)} (hΩ : ∀ i, IsOpen (Ω i))
    (f : ∀ i, ℕ → E i → F i)
    (hf : ∀ i k, Ja ℝ ∞ (f i k) (Ω i))
    (hbound : ∀ i K, Qo K → K ⊆ Ω i → ∀ m : ℕ, ∃ B : ℝ,
      ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f i k) x‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f₀ : ∀ i, E i → F i,
      (∀ i, Ja ℝ ∞ (f₀ i) (Ω i)) ∧
      ∀ i m K, Qo K → K ⊆ Ω i → Qy
        (fun k => iteratedFDeriv ℝ m (f i (σ k)))
        (iteratedFDeriv ℝ m (f₀ i)) atTop K := by
  exact dPG hΩ f hf hbound
end PoincareMT.je
end
section
open Set Filter
open scoped ContDiff Topology NNReal
universe u
namespace PoincareMT.je
open Poincare.Analysis.Calculus
theorem xsg
    {M : ℕ → Type u} [∀ k, PseudoMetricSpace (M k)]
    (U : ℕ → Set (Qa ℝ (Fin 3))) (hU : ∀ i, IsOpen (U i))
    (tau : ℕ → ℝ)
    (e : ∀ k i, U i → M k) (L : ℕ → ℝ≥0)
    (he : ∀ k i, LipschitzWith (L i) (e k i))
    (azo : ∀ i j (x : U i) (y : U j), ∃ C : ℝ,
      ∀ k, dist (e k i x) (e k j y) ≤ C)
    (f0 : ℕ → ℕ → Qa ℝ (Fin 3) →
      Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ)
    (hf0 : ∀ i k, Ja ℝ ∞ (f0 i k) (U i))
    (aYE : ∀ i K, Qo K → K ⊆ U i → ∀ m : ℕ, ∃ C : ℝ,
      ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f0 i k) x‖ ≤ C)
    (b2p : ℕ → ℕ → ℝ × Qa ℝ (Fin 3) →
      Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ)
    (c2O : ∀ i k, Ja ℝ ∞ (b2p i k) (Ioo (-tau i) 0 ×ˢ U i))
    (xsh : ∀ i K, Qo K → K ⊆ Ioo (-tau i) 0 ×ˢ U i →
      ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ p ∈ K,
        ‖iteratedFDeriv ℝ m (b2p i k) p‖ ≤ C) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      ∃ B0 : ℕ → Qa ℝ (Fin 3) →
          Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ,
        (∀ i, Ja ℝ ∞ (B0 i) (U i)) ∧
        (∀ i m K, Qo K → K ⊆ U i → Qy
          (fun k => iteratedFDeriv ℝ m (f0 i (sigma k)))
          (iteratedFDeriv ℝ m (B0 i)) atTop K) ∧
        ∃ aG6 : ℕ → ℝ × Qa ℝ (Fin 3) →
            Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ,
          (∀ i, Ja ℝ ∞ (aG6 i) (Ioo (-tau i) 0 ×ˢ U i)) ∧
          (∀ i m K, Qo K → K ⊆ Ioo (-tau i) 0 ×ˢ U i →
            Qy (fun k => iteratedFDeriv ℝ m (b2p i (sigma k)))
              (iteratedFDeriv ℝ m (aG6 i)) atTop K) ∧
          ∃ D : ∀ i j, C(U i × U j, ℝ), ∀ i j,
            TendstoLocallyUniformly
              (fun k (p : U i × U j) => dist (e (sigma k) i p.1) (e (sigma k) j p.2))
              (D i j) atTop := by
  let : ∀ i, LocallyCompactSpace (U i) := fun i => (hU i).locallyCompactSpace
  obtain ⟨aie, bb1, B0, hB0, dOP⟩ :=
    dPG hU f0 hf0 aYE
  obtain ⟨ajd, bCk, aG6, gHp, xsj⟩ :=
    dPG
      (fun i => isOpen_Ioo.prod (hU i))
      (fun i k => b2p i (aie k)) (fun i k => c2O i (aie k)) (by
        intro i K hK hKU m
        obtain ⟨C, hC⟩ := xsh i K hK hKU m
        exact ⟨C, bb1.tendsto_atTop.eventually hC⟩)
  obtain ⟨xsk, ddx, D, hD⟩ := adN.fNU
    (fun k => e (aie (ajd k))) L (fun k => he (aie (ajd k))) (by
      intro i j x y
      obtain ⟨C, hC⟩ := azo i j x y
      exact ⟨C, fun k => hC (aie (ajd k))⟩)
  let sigma := aie ∘ ajd ∘ xsk
  refine ⟨sigma, bb1.comp (bCk.comp ddx), B0, hB0, ?_,
    aG6, gHp, ?_, D, hD⟩
  · intro i m K hK hKU V hV
    exact (bCk.comp ddx).tendsto_atTop.eventually (dOP i m K hK hKU V hV)
  · intro i m K hK hKU V hV
    exact ddx.tendsto_atTop.eventually (xsj i m K hK hKU V hV)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem pFR
    {X : Type v} [Qc X] [Qd E X]
    [Qf (𝓡 3) ∞ X] (g : RiemannianMetric 3 X)
    (c : Jd (𝓡 3) (𝓡 3) X E ∞) :
    letI : Qd E (ULift.{u} X) := Poincare.Manifold.aMS E X
    letI : Qf (𝓡 3) ∞ (ULift.{u} X) := Poincare.Manifold.aTa (𝓡 3) X
    let d := Poincare.Manifold.bdh (𝓡 3) X
    let gL := g.atF d d.isLocalDiffeomorph
    let cL := d.toPartialDiffeomorph.trans c
    cL.source = ULift.down ⁻¹' c.source ∧ cL.target = c.target ∧
      (cL.symm : E → ULift.{u} X) = ULift.up ∘ c.symm ∧
      ∀ m x, x ∈ c.target →
        iteratedFDeriv ℝ m (gL.c7 cL.symm) x =
          iteratedFDeriv ℝ m (g.c7 c.symm) x := by
  let : Qd E (ULift.{u} X) := Poincare.Manifold.aMS E X
  let : Qf (𝓡 3) ∞ (ULift.{u} X) := Poincare.Manifold.aTa (𝓡 3) X
  let d := Poincare.Manifold.bdh (𝓡 3) X
  let gL := g.atF d d.isLocalDiffeomorph
  let cL := d.toPartialDiffeomorph.trans c
  have hs : cL.source = ULift.down ⁻¹' c.source := by
    change univ ∩ ULift.down ⁻¹' c.source = _
    exact univ_inter _
  have ht : cL.target = c.target := by
    change c.target ∩ c.symm ⁻¹' univ = _
    simp only [preimage_univ, inter_univ]
  have hinv : (cL.symm : E → ULift.{u} X) = ULift.up ∘ c.symm := rfl
  have heq : EqOn (gL.c7 cL.symm)
      (g.c7 c.symm) c.target := by
    intro x hx
    have hcs := c.symm.mdifferentiableAt (by simp) hx
    have hls : Qk (𝓡 3) (𝓡 3) cL.symm x :=
      (d.symm.mdifferentiable (by simp) _).comp x hcs
    have hid : d ∘ (cL.symm : E → ULift.{u} X) = (c.symm : E → X) := by
      funext y
      exact d.apply_symm_apply (c.symm y)
    have hd := mfderiv_comp x (d.mdifferentiable (by simp) _) hls
    rw [hid] at hd
    ext v w
    change g.inner (d (d.symm (c.symm x)))
      (mfderiv (𝓡 3) (𝓡 3) d (cL.symm x)
        (mfderiv (𝓡 3) (𝓡 3) cL.symm x v))
      (mfderiv (𝓡 3) (𝓡 3) d (cL.symm x)
        (mfderiv (𝓡 3) (𝓡 3) cL.symm x w)) = _
    rw [d.apply_symm_apply]
    exact congrArg₂ (fun v w => g.inner (c.symm x) v w)
      (congrArg (fun A => A v) hd.symm) (congrArg (fun A => A w) hd.symm)
  refine ⟨hs, ht, hinv, ?_⟩
  intro m x hx
  have acP : gL.c7 cL.symm =ᶠ[𝓝 x]
      g.c7 c.symm := by
    filter_upwards [c.open_target.mem_nhds hx] with y hy
    exact heq hy
  exact (acP.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds
theorem xqw
    {X : Type v} [Qc X] [Qd E X]
    [Qf (𝓡 3) ∞ X] (g : RiemannianMetric 3 X)
    {Y : ℕ → Type w} [∀ k, Qc (Y k)] [∀ k, Qd E (Y k)]
    [∀ k, Qf (𝓡 3) ∞ (Y k)] (gk : ∀ k, RiemannianMetric 3 (Y k))
    (phi : ∀ k, Jd (𝓡 3) (𝓡 3) X (Y k) ∞)
    (c : ℕ → Jd (𝓡 3) (𝓡 3) X E ∞)
    (nQ : ∀ i m K, Qo K → K ⊆ (c i).target → Qy
      (fun k => iteratedFDeriv ℝ m ((gk k).c7 (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop K) :
    letI : Qd E (ULift.{u} X) := Poincare.Manifold.aMS E X
    letI : Qf (𝓡 3) ∞ (ULift.{u} X) := Poincare.Manifold.aTa (𝓡 3) X
    let d := Poincare.Manifold.bdh (𝓡 3) X
    let gL := g.atF d d.isLocalDiffeomorph
    let ewY := fun k => d.toPartialDiffeomorph.trans (phi k)
    let cL := fun i => d.toPartialDiffeomorph.trans (c i)
    (∀ k, (ewY k).source = ULift.down ⁻¹' (phi k).source) ∧
      (∀ i k, ewY k ∘ (cL i).symm = phi k ∘ (c i).symm) ∧
      ∀ i m K, Qo K → K ⊆ (cL i).target → Qy
        (fun k => iteratedFDeriv ℝ m ((gk k).c7 (ewY k ∘ (cL i).symm)))
        (iteratedFDeriv ℝ m (gL.c7 (cL i).symm)) atTop K := by
  let : Qd E (ULift.{u} X) := Poincare.Manifold.aMS E X
  let : Qf (𝓡 3) ∞ (ULift.{u} X) := Poincare.Manifold.aTa (𝓡 3) X
  let d := Poincare.Manifold.bdh (𝓡 3) X
  let gL := g.atF d d.isLocalDiffeomorph
  let ewY := fun k => d.toPartialDiffeomorph.trans (phi k)
  let cL := fun i => d.toPartialDiffeomorph.trans (c i)
  have hsource (k : ℕ) : (ewY k).source = ULift.down ⁻¹' (phi k).source := by
    change univ ∩ ULift.down ⁻¹' (phi k).source = _
    exact univ_inter _
  have hmaps (i k : ℕ) : ewY k ∘ (cL i).symm = phi k ∘ (c i).symm := rfl
  refine ⟨hsource, hmaps, ?_⟩
  intro i m K hK hKi
  have hc := pFR.{u} g (c i)
  have hKc : K ⊆ (c i).target := hc.2.1 ▸ hKi
  change Qy
    (fun k => iteratedFDeriv ℝ m ((gk k).c7 (ewY k ∘ (cL i).symm)))
    (iteratedFDeriv ℝ m (gL.c7 (cL i).symm)) atTop K
  simp_rw [hmaps]
  exact (nQ i m K hK hKc).congr_right
    (fun x hx => (hc.2.2.2 m x (hKc hx)).symm)
theorem xqu
    {X : Type v} [Qc X] (V : ℕ → Set X)
    (hopen : ∀ k, IsOpen (V k)) (hmono : Monotone V)
    (hcompact : ∀ k, Qo (closure (V k)))
    (hcover : (⋃ k, V k) = univ) (p : X) (hp : ∀ k, p ∈ V k) :
    let VL : ℕ → Set (ULift.{u} X) := fun k => ULift.down ⁻¹' V k
    (∀ k, IsOpen (VL k)) ∧ Monotone VL ∧
      (∀ k, Qo (closure (VL k))) ∧ (⋃ k, VL k) = univ ∧
      ∀ k, ULift.up p ∈ VL k := by
  let VL : ℕ → Set (ULift.{u} X) := fun k => ULift.down ⁻¹' V k
  refine ⟨fun k => (hopen k).preimage Homeomorph.ulift.continuous, ?_, ?_, ?_, hp⟩
  · exact fun i j hij => preimage_mono (hmono hij)
  · intro k
    change Qo (closure ((Homeomorph.ulift : ULift.{u} X ≃ₜ X) ⁻¹' V k))
    rw [← Homeomorph.ulift.preimage_closure]
    exact Homeomorph.ulift.isCompact_preimage.mpr (hcompact k)
  · change (⋃ k, ULift.down ⁻¹' V k) = univ
    rw [← preimage_iUnion, hcover, preimage_univ]
end PoincareMT.je
end
section
open Bundle Set Filter Metric
open scoped Topology Manifold ContDiff NNReal
namespace PoincareMT.au6.Transport
variable {E F M N : Type*}
  [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
  [Qe F] [Qi ℝ F] [FiniteDimensional ℝ F]
  [MetricSpace M] [Qd E M] [Qf 𝓘(ℝ, E) ∞ M]
  [LocallyCompactSpace M]
  [RiemannianBundle (Qb 𝓘(ℝ, E) : M → Type _)]
  [Jb E (Qb 𝓘(ℝ, E) : M → Type _)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]
  [MetricSpace N] [Qd F N] [Qf 𝓘(ℝ, F) ∞ N]
  [RiemannianBundle (Qb 𝓘(ℝ, F) : N → Type _)]
  [Jb F (Qb 𝓘(ℝ, F) : N → Type _)]
  [IsRiemannianManifold 𝓘(ℝ, F) N]
theorem yvR
    (e : Qn M E) (h : Qn N F)
    (he : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E))
    (hh : h.MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F))
    (hes : Qg 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source)
    (hei : Qg 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target)
    (hhs : Qg 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ h h.source)
    (hhi : Qg 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ h.symm h.target)
    {f : M → N} (hf : Qp f)
    {ρ : M → ℝ} (hρ : Qj 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ)
    {U : Set M} (hU : IsOpen U) (hUe : U ⊆ e.source)
    (hfU : MapsTo f U h.source) {x : M} (hx : x ∈ U)
    {C : ℝ≥0} (hC : 1 < C) :
    ∃ (A : E ≃L[ℝ] Qb 𝓘(ℝ, E) x)
      (B : F ≃L[ℝ] Qb 𝓘(ℝ, F) (f x))
      (V : Set (Qb 𝓘(ℝ, E) x))
      (W : Set (Qb 𝓘(ℝ, F) (f x)))
      (O K : Set M) (D : ℝ≥0),
      IsOpen V ∧ IsOpen W ∧ IsOpen O ∧ Qo K ∧
      x ∈ interior K ∧ K ⊆ O ∧ O ⊆ U ∧ 0 < D ∧
      MapsTo A.symm V e.target ∧ MapsTo B.symm W h.target ∧
      MapsTo (fun y => A (e y)) O V ∧
      Je C (fun y => A (e y)) O ∧
      Je C (fun v => e.symm (A.symm v)) V ∧
      MapsTo (fun y => B (h (f y))) O W ∧
      Je C (fun z => B (h z)) (f '' O) ∧
      Je C (fun v => h.symm (B.symm v)) W ∧
      Je D ρ O := by
  let ns := bzU e he (hUe hx)
  let nt := bzU h hh (hfU hx)
  let A := (eWx e he (hUe hx)).symm
  let B := (eWx h hh (hfU hx)).symm
  have hxs : x ∈ ns.source := by
    simpa only [ns, cOO] using hUe hx
  have hxt : f x ∈ nt.source := by
    simpa only [nt, cOO] using hfU hx
  obtain ⟨r, hr, hrs, yvS, yvT⟩ :=
    dxO e he (hUe hx) hes hei C hC
  obtain ⟨s, hs, hst, yvU, yvV⟩ :=
    dxO h hh (hfU hx) hhs hhi C hC
  let V := ball (ns x) r
  let W := ball (nt (f x)) s
  have bP9 : V ⊆ ns.target := hrs
  have b87 : W ⊆ nt.target := hst
  have fHD : IsOpen (ns.symm '' V) :=
    ns.isOpen_image_symm_of_subset_target isOpen_ball bP9
  have yvW : IsOpen (nt.symm '' W) :=
    nt.isOpen_image_symm_of_subset_target isOpen_ball b87
  have c2x : x ∈ ns.symm '' V :=
    ⟨ns x, mem_ball_self hr, ns.left_inv hxs⟩
  have mbK : f x ∈ nt.symm '' W :=
    ⟨nt (f x), mem_ball_self hs, nt.left_inv hxt⟩
  obtain ⟨D, hD, Z, hZ, hρZ⟩ :=
    fEk ((hρ x).of_le (by norm_num))
  obtain ⟨Z', yvY, yvZ, mbL⟩ := _root_.mem_nhds_iff.mp hZ
  let O := U ∩ ((ns.symm '' V) ∩ (f ⁻¹' (nt.symm '' W) ∩ Z'))
  have hO : IsOpen O :=
    hU.inter (fHD.inter ((yvW.preimage hf).inter yvZ))
  have xQ : x ∈ O := ⟨hx, c2x, mbK, mbL⟩
  obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset hO xQ
  refine ⟨A, B, V, W, O, K, D, isOpen_ball, isOpen_ball, hO, hK,
    hxK, hKO, fun _ hy => hy.1, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    simpa only [ns, mbM, mem_preimage, A,
      ContinuousLinearEquiv.symm_symm] using bP9 hv
  · intro v hv
    simpa only [nt, mbM, mem_preimage, B,
      ContinuousLinearEquiv.symm_symm] using b87 hv
  · rintro y ⟨_, ⟨z, hz, rfl⟩, _⟩
    change ns (ns.symm z) ∈ V
    simpa only [ns.right_inv (bP9 hz)] using hz
  · exact yvT.mono (fun _ hy => hy.2.1)
  · exact yvS
  · intro y hy
    rcases hy.2.2.1 with ⟨z, hz, iB1⟩
    change nt (f y) ∈ W
    rw [← iB1, nt.right_inv (b87 hz)]
    exact hz
  · apply yvV.mono
    rintro z ⟨y, hy, rfl⟩
    exact hy.2.2.1
  · exact yvU
  · exact hρZ.mono (fun _ hy => yvY hy.2.2.2)
theorem yvO
    (e : Qn M E) (h : Qn N F)
    (he : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E))
    (hh : h.MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F))
    (hes : Qg 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source)
    (hei : Qg 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target)
    (hhs : Qg 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ h h.source)
    (hhi : Qg 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ h.symm h.target)
    {f : M → N} {L : ℝ≥0} (hf : LipschitzWith L f)
    {ρ : M → ℝ} (hρ : Qj 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ)
    {U S : Set M} (hU : IsOpen U) (hUe : U ⊆ e.source)
    (hfU : MapsTo f U h.source) (hS : Qo S) (hSU : S ⊆ U)
    {cu6 : E → F} (hext : ∀ y ∈ U, cu6 (e y) = h (f y))
    {C : ℝ≥0} (hC : 1 < C) :
    ∃ s : Finset S,
      ∃ (B : ∀ i : s, F ≃L[ℝ] Qb 𝓘(ℝ, F) (f i.1.1))
        (K : s → Set M)
        (W : ∀ i : s, Set (Qb 𝓘(ℝ, F) (f i.1.1)))
        (D : s → ℝ≥0) (R : ℝ),
        0 < R ∧ (∀ i, Qo (K i)) ∧ (∀ i, K i ⊆ U) ∧
        (∀ x ∈ S, ∃ i, x ∈ interior (K i)) ∧
        (∀ i, IsOpen (W i)) ∧ (∀ i, 0 < D i) ∧
        (∀ i, MapsTo (B i).symm (W i) h.target) ∧
        (∀ i, MapsTo (fun x => B i (cu6 (e x))) (K i) (W i)) ∧
        (∀ i, Je C (fun v => h.symm ((B i).symm v)) (W i)) ∧
        (∀ i, Je (D i) ρ (K i)) ∧
        (∀ i, ∀ x ∈ K i, ∀ y ∈ K i, ∀ t ∈ ball (0 : E) R,
          dist (B i (cu6 (e x - t))) (B i (cu6 (e y - t))) ≤
            (C * L * (C * C) : ℝ≥0) * dist x y) := by
  classical
  have hlocal (p : S) := yvR e h he hh
    hes hei hhs hhi hf.continuous hρ hU hUe hfU (hSU p.2) hC
  choose A B V W O K D hV hW hO hK hpK hKO hOU hD
    hA hB yv0 yv1 lpx yv2 yv3 yv4 mbH
    using hlocal
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover (fun p : S => interior (K p))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hpK ⟨x, hx⟩⟩)
  obtain ⟨R, hR, hshift⟩ := yvE e
    (fun i : s => K i.1) (fun i : s => O i.1) (fun i => hK i.1)
    (fun i => hO i.1) (fun i => hKO i.1) (fun i => (hOU i.1).trans hUe)
  refine ⟨s, (fun i => B i.1), (fun i => K i.1), (fun i => W i.1),
    (fun i => D i.1), R, hR, (fun i => hK i.1),
    (fun i => (hKO i.1).trans (hOU i.1)), ?_, (fun i => hW i.1),
    (fun i => hD i.1), (fun i => hB i.1), ?_, (fun i => yv4 i.1),
    (fun i => (mbH i.1).mono (hKO i.1)), ?_⟩
  · intro x hx
    obtain ⟨p, hps, hxp⟩ := mem_iUnion₂.mp (hs hx)
    exact ⟨⟨p, hps⟩, hxp⟩
  · intro i x hx
    change B i.1 (cu6 (e x)) ∈ W i.1
    rw [hext x (hOU i.1 (hKO i.1 hx))]
    exact yv2 i.1 (hKO i.1 hx)
  · intro i
    apply yvI e h (B i.1).toContinuousLinearMap
      hf (yv3 i.1)
    · intro t ht
      apply yvG e (A i.1) t
        ((yv1 i.1).mono (hKO i.1)) (lpx i.1)
      intro x hx
      have hxt := hshift i x hx t ht
      simpa only [e.right_inv hxt.1] using yv0 i.1 hxt.2
    · intro x hx t ht
      exact mem_image_of_mem f (hshift i x hx t ht).2
    · intro x hx t ht
      have hxt := hshift i x hx t ht
      simpa only [e.right_inv hxt.1] using hext (e.symm (e x - t)) (hOU i.1 hxt.2)
end PoincareMT.au6.Transport
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} {X : Type v} {Y : ι → Type v}
  [Qc X] [∀ i, Qc (Y i)]
  [Qd (Qa ℝ (Fin 3)) X]
  [∀ i, Qd (Qa ℝ (Fin 3)) (Y i)]
  [Qf (𝓡 3) ∞ X] [∀ i, Qf (𝓡 3) ∞ (Y i)]
instance aflI (i : Option ι) :
    Qd (Qa ℝ (Fin 3)) (Piece X Y i) := by
  cases i <;> exact inferInstance
instance aflJ (i : Option ι) : Qf (𝓡 3) ∞ (Piece X Y i) := by
  cases i <;> exact inferInstance
instance aflK [SecondCountableTopology X]
    [∀ i, SecondCountableTopology (Y i)] (i : Option ι) :
    SecondCountableTopology (Piece X Y i) := by
  cases i <;> exact inferInstance
variable (e : ∀ i, Qn X (Y i))
  (hd : Pairwise (fun i j => Disjoint (e i).source (e j).source))
  (hs : ∀ i, Qg (𝓡 3) (𝓡 3) ∞ (e i) (e i).source)
  (hi : ∀ i, Qg (𝓡 3) (𝓡 3) ∞ (e i).symm (e i).target)
omit [Qf (𝓡 3) ∞ X] [∀ i, Qf (𝓡 3) ∞ (Y i)] in
include hs hi in
theorem yfe (i j : Option ι) :
    Qg (𝓡 3) (𝓡 3) ∞ ((overlaps e hd).transition i j)
      ((overlaps e hd).transition i j).source := by
  cases i with
  | none =>
    cases j with
    | none => exact contMDiff_id.contMDiffOn
    | some j => exact hs j
  | some i =>
    cases j with
    | none => exact hi i
    | some j =>
      by_cases h : i = j
      · subst j
        simpa [overlaps, transition] using
          (contMDiff_id : Qj (𝓡 3) (𝓡 3) ∞ (id : Y i → Y i)).contMDiffOn
            (s := Set.univ)
      · change Qg (𝓡 3) (𝓡 3) ∞ (cTL e i j)
          (cTL e i j).source
        rw [foF e hd h]
        exact contMDiffOn_empty
end PoincareMT.alE.Terminal.Gluing
end
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abI
variable {F : uO.{u}}
  {C C' : l5.{u}} {a q : ℝ} {J : Set ℝ} {U : Set C.carrier}
  (d : abI F C a q J U)
  (f : Diffeomorph (𝓡 3) (𝓡 3) C'.carrier C.carrier ∞)
noncomputable def dU8 : abI F C' a q J (f ⁻¹' U) := by
  have hmaps : MapsTo f (f ⁻¹' U) U := fun _ hx => hx
  have himage (s : ℝ) (hs : s ∈ J) :
      (d.forward s hs ∘ f) '' (f ⁻¹' U) ⊆ d.forward s hs '' U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hx, rfl⟩
  refine {
    iO := d.iO
    forward := fun s hs => d.forward s hs ∘ f
    inverse := fun s hs => f.symm ∘ d.inverse s hs
    aa6 := fun s hs => (d.aa6 s hs).comp f.contMDiff.contMDiffOn hmaps
    yF := fun s hs =>
      f.symm.contMDiff.comp_contMDiffOn ((d.yF s hs).mono (himage s hs))
    tA := ?_
    z7 := ?_
    embedding := d.embedding.comp
      (Topology.IsEmbedding.id.prodMap (f.toHomeomorph.isEmbedding.restrict hmaps))
    aAZ := fun s hs x hx => d.aAZ s hs (f x) hx }
  · intro s hs x hx
    dsimp only [Function.comp_apply]
    rw [d.tA s hs hx, f.symm_apply_apply]
  · intro s hs y hy
    rcases hy with ⟨x, hx, rfl⟩
    dsimp only [Function.comp_apply]
    rw [d.tA s hs hx, f.apply_symm_apply]
theorem l5T (s : ℝ) (hs : s ∈ J) (x : C'.carrier) :
    (d.dU8 f).aaF s hs x = d.aaF s hs (f x) := rfl
theorem iy5 (hU : IsOpen U) (s : ℝ) (hs : s ∈ J)
    (x : C'.carrier) (hx : f x ∈ U) (v w : Qb (𝓡 3) x) :
    (d.dU8 f).abL s hs x v w =
      d.abL s hs (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) := by
  have hd := ((d.aa6 s hs).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hf := f.contMDiff.mdifferentiable (by simp) x
  dsimp only [abL, dU8]
  rw [mfderiv_comp x hd hf]
  rfl
end PoincareMT.abI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aDq.l9
open Poincare.l9.Realization
variable (F : uO.{u})
def dBz : mO :=
  ⟨F.interval, F.aJd, F.cAw⟩
def bdP (b : F.alS) : mO :=
  ⟨(F.box b).interval, (F.box b).flow.interval, (F.box b).flow.nontrivial⟩
def ytC (b : F.alS) (t : ℝ) (ht : t ∈ (F.box b).interval) :
    Qn (F.box b).carrier.carrier (F.slice t).carrier where
  toFun := (F.box b).forward t ht
  invFun := (F.box b).inverse t ht
  source := univ
  target := range ((F.box b).forward t ht)
  map_source' x _ := ⟨x, rfl⟩
  map_target' _ _ := mem_univ _
  left_inv' x _ := (F.box b).tA t ht x
  right_inv' := (F.box b).z7 t ht
  open_source := isOpen_univ
  open_target := ((F.box b).az5 t ht).isOpen_range
  continuousOn_toFun := ((F.box b).aa6 t ht).continuous.continuousOn
  continuousOn_invFun := ((F.box b).yF t ht).continuousOn
def dFQ := Σ b : F.alS, (F.box b).carrier.carrier
noncomputable def gKB (b : dFQ F) :
    byX 3 F.point Sigma.fst (dBz F) where
  interval := bdP F b.1
  wA := byu b.2
  wA_nonempty := ⟨chartAt (Qa ℝ (Fin 3)) b.2 b.2,
    mem_chart_target _ b.2⟩
  c0Q := (F.box b.1).bi9
  tol9 q := ⟨q.1.1, (F.box b.1).forward q.1.1 q.1.2 (aQI b.2 q.2)⟩
  cTR := (F.ctu b.1).comp
    (Topology.IsOpenEmbedding.id.prodMap (mbd b.2))
  edC _ := rfl
  metric := bTp (F.box b.1).flow.metric b.2
  dDa := dCs _ _ (F.box b.1).flow.smooth b.2
  iBS := fun t _ x _ v w => jFE _ b.2 t x v w
  gKG := fun t _ x hx v hv => p1N _ b.2 t x hx v hv
theorem ytK (b c : F.alS) (t : ℝ)
    (hb : t ∈ (F.box b).interval) (hc : t ∈ (F.box c).interval) :
    ((F.box b).interval ∩ (F.box c).interval).Nontrivial := by
  obtain ⟨U, hU, hUb⟩ := (F.box b).bi9
  obtain ⟨V, hV, hVc⟩ := (F.box c).bi9
  have htI : t ∈ F.interval := by rw [hUb] at hb; exact hb.1
  have mbe : t ∈ U ∩ V := by
    rw [hUb] at hb
    rw [hVc] at hc
    exact ⟨hb.2, hc.2⟩
  have hacc := ((exE (dBz F) t htI).inter
    ((hU.inter hV).mem_nhds mbe)).accPt
  obtain ⟨s, hs, hst⟩ := accPt_iff_nhds.mp hacc univ univ_mem
  refine ⟨s, ?_, t, ⟨hb, hc⟩, hst⟩
  rw [hUb, hVc]
  exact ⟨⟨hs.2.1, hs.2.2.1⟩, ⟨hs.2.1, hs.2.2.2⟩⟩
def ytq (b c : F.alS) (t : ℝ)
    (hb : t ∈ (F.box b).interval) (hc : t ∈ (F.box c).interval) :
    mO where
  domain := (F.box b).interval ∩ (F.box c).interval
  ordConnected := (F.box b).flow.interval.inter (F.box c).flow.interval
  nontrivial := ytK F b c t hb hc
end PoincareMT.aDq.l9
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abI
variable {F : uO.{u}} {C : l5.{u}}
  {a q : ℝ} {J J' : Set ℝ} {U U' : Set C.carrier}
  (e : abI F C a q J U) (hJ : J' ⊆ J) (hU : U' ⊆ U)
noncomputable def restrict : abI F C a q J' U' where
  iO := e.iO
  forward := fun s hs => e.forward s (hJ hs)
  inverse := fun s hs => e.inverse s (hJ hs)
  aa6 := fun s hs => (e.aa6 s (hJ hs)).mono hU
  yF := fun s hs => (e.yF s (hJ hs)).mono (image_mono hU)
  tA := fun s hs x hx => e.tA s (hJ hs) (hU hx)
  z7 := fun s hs x hx => e.z7 s (hJ hs) (image_mono hU hx)
  embedding := e.embedding.comp ((Topology.IsEmbedding.inclusion hJ).prodMap
    (Topology.IsEmbedding.inclusion hU))
  aAZ := by
    intro s hs x hx
    obtain ⟨b, y, δ, hδ, h⟩ := e.aAZ s (hJ hs) x (hU hx)
    exact ⟨b, y, δ, hδ, fun s' hs' iJ => h s' (hJ hs') iJ⟩
end PoincareMT.abI
end
section
open scoped Manifold ContDiff ENNReal Topology
universe u v
namespace PoincareMT.adY
variable {X : Type u} {Y : Type v} [Qc X] [Qc Y]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qd (Qa ℝ (Fin 3)) Y]
  [Qf (𝓡 3) ∞ X] [Qf (𝓡 3) ∞ Y] [T3Space Y]
theorem xhu (g : RiemannianMetric 3 X)
    (h : RiemannianMetric 3 Y) (gamma : ℝ → X) (z : ℝ → Y) (tip : Y)
    {a b : ℝ} (hab : a ≤ b) (hz : Ql z (Set.Icc a b))
    (ahG : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b →
      (∀ t ∈ Set.Icc c d, z t ≠ tip) →
      h.edist (z c) (z d) ≤ g.pathELength gamma c d) :
    h.edist (z a) (z b) ≤ g.pathELength gamma a b := by
  let Z : Set ℝ := Set.Icc a b ∩ z ⁻¹' {tip}
  by_cases hZ : Z.Nonempty
  · have hcompact : Qo Z := isCompact_Icc.of_isClosed_subset
      (hz.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
    obtain ⟨c, hc, hmin⟩ := hcompact.exists_isLeast hZ
    obtain ⟨d, hd, hmax⟩ := hcompact.exists_isGreatest hZ
    have hac : a ≤ c := hc.1.1
    have hcb : c ≤ b := hc.1.2
    have had : a ≤ d := hd.1.1
    have hdb : d ≤ b := hd.1.2
    have hcd : c ≤ d := hmin hd
    have pCz : z c = tip := hc.2
    have jRM : z d = tip := hd.2
    have hprefix : h.edist (z a) tip ≤ g.pathELength gamma a c := by
      by_cases lUw : a = c
      · rw [lUw, pCz, baX]
        exact bot_le
      have hbound : ∀ t ∈ Set.Ico a c,
          h.edist (z a) (z t) ≤ g.pathELength gamma a c := by
        intro t ht
        have kO : ∀ s ∈ Set.Icc a t, z s ≠ tip := by
          intro s hs heq
          have hcs : c ≤ s := hmin ⟨⟨hs.1, hs.2.trans (ht.2.le.trans hcb)⟩, heq⟩
          exact (not_lt_of_ge hcs) (hs.2.trans_lt ht.2)
        exact (ahG a t le_rfl ht.1 (ht.2.le.trans hcb) kO).trans
          (dpO g gamma le_rfl ht.2.le)
      have hcont : Ql (fun t => h.edist (z a) (z t)) (Set.Icc a c) :=
        (cnk h).comp_continuousOn
          (continuousOn_const.prodMk (hz.mono (Set.Icc_subset_Icc le_rfl hcb)))
      have hlim := le_on_closure hbound
        (by simpa only [closure_Ico lUw] using hcont) continuousOn_const
        (x := c) (by rw [closure_Ico lUw]; exact ⟨hac, le_rfl⟩)
      simpa only [pCz] using hlim
    have dbs : h.edist tip (z b) ≤ g.pathELength gamma d b := by
      by_cases lUx : d = b
      · rw [← lUx, jRM, baX]
        exact bot_le
      have hbound : ∀ t ∈ Set.Ioc d b,
          h.edist (z t) (z b) ≤ g.pathELength gamma d b := by
        intro t ht
        have kO : ∀ s ∈ Set.Icc t b, z s ≠ tip := by
          intro s hs heq
          have hsd : s ≤ d := hmax ⟨⟨had.trans (ht.1.le.trans hs.1), hs.2⟩, heq⟩
          exact (not_lt_of_ge hsd) (ht.1.trans_le hs.1)
        exact (ahG t b (had.trans ht.1.le) ht.2 le_rfl kO).trans
          (dpO g gamma ht.1.le le_rfl)
      have hcont : Ql (fun t => h.edist (z t) (z b)) (Set.Icc d b) :=
        (cnk h).comp_continuousOn
          ((hz.mono (Set.Icc_subset_Icc had le_rfl)).prodMk continuousOn_const)
      have hlim := le_on_closure hbound
        (by simpa only [closure_Ioc lUx] using hcont) continuousOn_const
        (x := d) (by rw [closure_Ioc lUx]; exact ⟨le_rfl, hdb⟩)
      simpa only [jRM] using hlim
    calc
      h.edist (z a) (z b) ≤ h.edist (z a) tip + h.edist tip (z b) :=
        cuN h _ _ _
      _ ≤ g.pathELength gamma a c + g.pathELength gamma d b := add_le_add hprefix dbs
      _ ≤ g.pathELength gamma a d + g.pathELength gamma d b :=
        add_le_add (dpO g gamma le_rfl hcd) le_rfl
      _ = g.pathELength gamma a b := iuE g gamma had hdb
  · apply ahG a b le_rfl hab le_rfl
    intro t ht heq
    exact hZ ⟨t, ht, heq⟩
theorem xhv (g : RiemannianMetric 3 X)
    (h : RiemannianMetric 3 Y) {f : X → Y} {U : Set X} (tip : Y)
    (hf : Ql f U)
    (hsmooth : ∀ x ∈ U, f x ≠ tip → Qh (𝓡 3) (𝓡 3) ∞ f x)
    (d7 : ∀ x ∈ U, f x ≠ tip → ∀ v : Qb (𝓡 3) x,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        g.inner x v v)
    {gamma : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (kN : Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Set.Icc a b))
    (hU : gamma '' Set.Icc a b ⊆ U) :
    h.edist (f (gamma a)) (f (gamma b)) ≤ g.pathELength gamma a b := by
  apply xhu g h gamma (f ∘ gamma) tip hab
    (hf.comp kN.continuousOn (Set.mapsTo_iff_image_subset.mpr hU))
  intro c d hac hcd hdb kO
  let V : Set X := U ∩ {x | f x ≠ tip}
  apply eTF g h
    (U := V) (fun x hx => hsmooth x hx.1 hx.2) (fun x hx => d7 x hx.1 hx.2)
    hcd (kN.mono (Set.Icc_subset_Icc hac hdb))
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨hU ⟨t, ⟨hac.trans ht.1, ht.2.trans hdb⟩, rfl⟩, kO t ht⟩
theorem xhw (g : RiemannianMetric 3 X)
    (h : RiemannianMetric 3 Y) {f : X → Y} {U : Set X} (tip : Y)
    (hf : Ql f U)
    (hsmooth : ∀ x ∈ U, f x ≠ tip → Qh (𝓡 3) (𝓡 3) ∞ f x)
    (d7 : ∀ x ∈ U, f x ≠ tip → ∀ v : Qb (𝓡 3) x,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        g.inner x v v) (x y : X) :
    h.edist (f x) (f y) ≤ adk g U x y := by
  apply le_sInf
  rintro L ⟨gamma, kN, hzero, hone, hU, rfl⟩
  have hle := xhv g h tip hf hsmooth d7 zero_le_one kN hU
  simpa only [hzero, hone] using hle
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open scoped ContDiff Topology BigOperators
namespace PoincareMT.adY
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem cg4
    {A B : E₃ →L[ℝ] E₃ →L[ℝ] ℝ}
    (h : ∀ i j : Fin 3,
      A (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) =
        B (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) :
    A = B := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  exact h i
noncomputable def aDs : E₃ →L[ℝ] E₂ :=
  (ContinuousLinearMap.fst ℝ E₂ ℝ).comp aqK.toContinuousLinearMap
noncomputable def ahr : E₃ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E₂ ℝ).comp aqK.toContinuousLinearMap
noncomputable def aTI : E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
  (aDs.precomp ℝ).comp
    ((innerSL ℝ).comp aDs)
theorem cuM (u v : E₃) :
    aTI u v =
      inner ℝ (aqK u).1 (aqK v).1 := rfl
theorem dcP (i j : Fin 3) :
    aTI (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j) = byM i j := by
  simp only [cuM, b1T,
    byM]
theorem bXy (i : Fin 3) :
    ahr (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      (oK i).2 := by
  change (aqK (EuclideanSpace.basisFun (Fin 3) ℝ i)).2 = _
  rw [b1T]
theorem dcO :
    aTI + ahr.smulRight ahr =
      innerSL ℝ := by
  apply cg4
  intro i j
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    dcP, bXy]
  change byM i j +
    (oK i).2 * (oK j).2 =
      inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)
  rw [(EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_ite]
  fin_cases i <;> fin_cases j <;>
    simp [byM, oK,
      EuclideanSpace.basisFun, EuclideanSpace.inner_single_left]
noncomputable def asv (p : E₃) : E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
  bv8 (aqK p) • aTI +
    ahr.smulRight ahr
theorem cmW : Qz ℝ ∞ asv :=
  ((iqK.comp aqK.contDiff).smul
    contDiff_const).add contDiff_const
theorem jN8 (theta : aZ) (s : ℝ) :
    eTE (ab6 0 (chartAt E₂ theta)) s =
      asv := by
  funext p
  apply cg4
  intro i j
  rw [bMn, lTP]
  simp only [asv, add_apply, smul_apply, smul_eq_mul,
    dcP, ContinuousLinearMap.smulRight_apply,
    bXy]
  simp [bv8]
theorem gER :
    asv 0 = (2 : ℝ) • aTI +
      ahr.smulRight ahr := by
  norm_num [asv, bv8]
theorem fTf (v : E₃) :
    ‖v‖ ^ 2 ≤ asv 0 v v := by
  have hsplit := congrArg (fun A : E₃ →L[ℝ] E₃ →L[ℝ] ℝ => A v v)
    dcO
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul] at hsplit
  change aTI v v + ahr v * ahr v =
    inner ℝ v v at hsplit
  rw [real_inner_self_eq_norm_sq] at hsplit
  have hH : 0 ≤ aTI v v := by
    rw [cuM]
    exact real_inner_self_nonneg
  rw [gER]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  linarith
theorem lTY (p v a b : E₃) :
    fderiv ℝ asv p v a b =
      (-128 / (‖(aqK p).1‖ ^ 2 + 4) ^ 3) *
        aTI p v * aTI a b := by
  have hd := (((jOa (aqK p)).comp p
    aqK.hasFDerivAt).smul_const aTI).add_const
      (ahr.smulRight ahr)
  have he := congrArg (fun A : E₃ →L[ℝ] E₃ →L[ℝ] E₃ →L[ℝ] ℝ => A v a b) hd.fderiv
  change fderiv ℝ (fun y => bv8 (aqK y) •
    aTI + ahr.smulRight ahr) p v a b = _
  simpa [asv, cuM, smul_eq_mul,
    mul_assoc] using he
theorem gEQ : fderiv ℝ asv 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  simp [lTY]
set_option maxHeartbeats 800000 in
theorem lLE (u v a b : E₃) :
    fderiv ℝ (fderiv ℝ asv) 0 u v a b =
      -2 * aTI u v * aTI a b := by
  rw [← lTT cmW.contDiffAt]
  simp only [jR2 (cmW.differentiable
    (by simp) _), lTY]
  let t : E₃ → ℝ := fun p => -128 / (‖(aqK p).1‖ ^ 2 + 4) ^ 3
  have ht : Qz ℝ ∞ t := by
    apply contDiff_const.div
      ((((contDiff_norm_sq ℝ).comp
        (contDiff_fst.comp aqK.contDiff)).add contDiff_const).pow 3)
    intro p
    exact pow_ne_zero 3 (ne_of_gt
      (show 0 < ‖(aqK p).1‖ ^ 2 + 4 by positivity))
  have hd := (((ht.differentiable (by simp) 0).hasFDerivAt.mul
    (aTI.flip v).hasFDerivAt).mul_const
      (aTI a b)).fderiv
  have he := congrArg (fun A : E₃ →L[ℝ] ℝ => A u) hd
  simpa [t, show (-128 / 4 ^ 3 : ℝ) = -2 by norm_num,
    mul_assoc, mul_left_comm, mul_comm] using he
noncomputable def amj
    (B : abl) (theta : aZ) (s : ℝ) :
    E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
  eTE (vh B (chartAt E₂ theta)) s
theorem dDw
    (B : abl) (theta : aZ) (s : ℝ) :
    (fun p => amj B theta s p - asv p) =
      aVP B theta s := by
  funext p
  apply cg4
  intro i j
  rw [← jN8 theta s]
  simp only [amj, aVP, sub_apply,
    bMn]
theorem jN9 {epsilon : ℝ}
    {B : abl} (hB : acF epsilon 0 B)
    (z : e8) (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) :
    Qr ℝ ∞ (amj B z.1 z.2) 0 := by
  have he : amj B z.1 z.2 =
      fun p => aVP B z.1 z.2 p + asv p := by
    funext p
    have h := congrFun (dDw B z.1 z.2) p
    exact sub_eq_iff_eq_add.mp h
  rw [he]
  exact (gDm hB z hz).add cmW.contDiffAt
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.adY
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "C" => n6
noncomputable def a4B (B : abl)
    (theta : aZ) (s : ℝ) (k : ℕ) (a : Fin (2 + k) → Fin 3) (p : E₃) : ℝ :=
  abt 0 (chartAt E₂ theta) B k
    (aqK p + (0, s)) a
noncomputable def bP6 (a b c : Fin 3) (p : E₃) : ℝ :=
  (-2 / (‖(aqK p).1‖ ^ 2 + 4)) *
    c2B a b c (aqK p)
theorem fmE (a b c : Fin 3) :
    Qz ℝ ∞ (bP6 a b c) := by
  unfold bP6
  apply ContDiff.mul
  · apply contDiff_const.div
      ((((contDiff_norm_sq ℝ).comp contDiff_fst).comp
        aqK.contDiff).add contDiff_const)
    intro p
    exact ne_of_gt (show 0 < ‖(aqK p).1‖ ^ 2 + 4 by positivity)
  · exact (c2B a b c).contDiff.comp
      aqK.contDiff
theorem xf9 (theta : aZ) (s : ℝ)
    (a b c : Fin 3) (p : E₃) :
    akc 0 (chartAt E₂ theta)
      (aqK p + (0, s)) a b c =
        bP6 a b c p := by
  rw [fUM]
  simp [bP6, c2B,
    ebi]
theorem jR6 (B : abl)
    (theta : aZ) (s : ℝ) (k : ℕ)
    (a : Fin (2 + (k + 1)) → Fin 3) (p : E₃) :
    a4B B theta s (k + 1) a p =
      fderiv ℝ (a4B B theta s k (fun l => a l.succ)) p
        (EuclideanSpace.basisFun (Fin 3) ℝ (a 0)) -
      ∑ l : Fin (2 + k), ∑ b : Fin 3,
        bP6 b (a 0) (a l.succ) p *
          a4B B theta s k
            (Function.update (fun m => a m.succ) l b) p := by
  simp +unfoldPartialApp only [a4B, abt,
    awk, xf9]
  congr 1
  have h := jR0
    (fun q => abt 0 (chartAt E₂ theta) B k q
      (fun l => a l.succ)) (0, s) p (EuclideanSpace.basisFun (Fin 3) ℝ (a 0))
  rw [b1T] at h
  convert! h.symm using 1
theorem pBL (B : abl)
    (theta : aZ) (s : ℝ) (k : ℕ) (a : Fin (2 + k) → Fin 3)
    (i : Fin 3) (p : E₃) :
    fderiv ℝ (a4B B theta s k a) p
        (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      a4B B theta s (k + 1) (Fin.cons i a) p +
      ∑ l : Fin (2 + k), ∑ b : Fin 3,
        bP6 b i (a l) p *
          a4B B theta s k (Function.update a l b) p := by
  rw [jR6]
  simp only [Fin.cons_zero, Fin.cons_succ]
  exact (sub_add_cancel _ _).symm
theorem lTZ {epsilon : ℝ}
    {B : abl} (hB : acF epsilon 0 B)
    (z : e8) (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹)
    (k : ℕ) (a : Fin (2 + k) → Fin 3) :
    Qr ℝ ∞ (a4B B z.1 z.2 k a) 0 := by
  induction k with
  | zero =>
      have hc := lTU hB z hz a
      have ha : Qr ℝ ∞
          (fun p : E₃ => aqK p + (0, z.2)) 0 :=
        aqK.contDiff.contDiffAt.add contDiffAt_const
      have hc' : Qr ℝ ∞
          (fun p => abt 0 (chartAt E₂ z.1) B 0 p a)
          (aqK 0 + (0, z.2)) := by
        simpa only [map_zero, zero_add] using hc
      exact hc'.comp 0 ha
  | succ k ih =>
      simp only [show a4B B z.1 z.2 (k + 1) a =
          fun p => fderiv ℝ
            (a4B B z.1 z.2 k (fun l => a l.succ)) p
            (EuclideanSpace.basisFun (Fin 3) ℝ (a 0)) -
            ∑ l : Fin (2 + k), ∑ b : Fin 3,
              bP6 b (a 0) (a l.succ) p *
                a4B B z.1 z.2 k
                  (Function.update (fun m => a m.succ) l b) p from
        funext (jR6 B z.1 z.2 k a)]
      apply ContDiffAt.sub
      · exact ((ih _).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      · apply ContDiffAt.sum
        intro l _
        apply ContDiffAt.sum
        intro b _
        exact (fmE b (a 0) (a l.succ)).contDiffAt.mul
          (ih _)
theorem xf6 {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    {B : abl} (hB : acF epsilon 0 B)
    {k : ℕ} (hk : k ≤ ⌊epsilon⁻¹⌋₊) (z : e8)
    (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) (a : Fin (2 + k) → Fin 3) :
    ‖a4B B z.1 z.2 k a 0‖ ≤
      Real.sqrt ((2 : ℝ) ^ (2 + k)) * epsilon := by
  have h := pBM hepsilon hB hk z hz a
  rw [aVm] at h
  simpa only [a4B, map_zero, zero_add, Real.norm_eq_abs] using h
theorem lT0 {F : Type*}
    [Qe F] [Qi ℝ F] {f : E₃ → ℝ} {x : E₃}
    (hf : Qr ℝ ∞ f x) (v : F) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun p => f p • v) x‖ ≤
      ‖iteratedFDeriv ℝ j f x‖ * ‖v‖ := by
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.norm_toSpanSingleton, mul_comm] using
      (ContinuousLinearMap.toSpanSingleton ℝ v).norm_iteratedFDeriv_comp_left hf
        (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
theorem cJz {F : Type*}
    [Qe F] [Qi ℝ F] {ι : Type*} [Fintype ι]
    (f : ι → E₃ → F) {x : E₃} (hf : ∀ i, Qr ℝ ∞ (f i) x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun p => ∑ i, f i p) x‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ j (f i) x‖ := by
  rw [iteratedFDeriv_fun_sum_apply
    (fun i _ => (hf i).of_le (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top))]
  exact norm_sum_le _ _
theorem xga (L : E₃ →L[ℝ] ℝ) :
    L = ∑ i : Fin 3, L (EuclideanSpace.basisFun (Fin 3) ℝ i) •
      innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  apply ContinuousLinearMap.ext
  intro v
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
theorem iqM {f : E₃ → ℝ} {x : E₃}
    (hf : Qr ℝ ∞ f x) (j : ℕ) :
    ‖iteratedFDeriv ℝ (j + 1) f x‖ ≤
      ∑ i : Fin 3, ‖iteratedFDeriv ℝ j
        (fun p => fderiv ℝ f p (EuclideanSpace.basisFun (Fin 3) ℝ i)) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  have heq : fderiv ℝ f = fun p => ∑ i : Fin 3,
      fderiv ℝ f p (EuclideanSpace.basisFun (Fin 3) ℝ i) •
        innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) :=
    funext (fun p => xga (fderiv ℝ f p))
  conv_lhs => rw [heq]
  have hi (i : Fin 3) : Qr ℝ ∞
      (fun p => fderiv ℝ f p (EuclideanSpace.basisFun (Fin 3) ℝ i)) x :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  apply (cJz _ (fun i => (hi i).smul contDiffAt_const) j).trans
  apply Finset.sum_le_sum
  intro i _
  simpa only [Pi.smul_def', innerSL_apply_norm, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one,
    mul_one] using
    lT0 (hi i)
      (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)) j
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
variable {F : uO.{u}} {C : l5.{u}}
  {a q : ℝ} {J : Set ℝ} {U : Set C.carrier}
theorem pPJ
    (d : abI F C a q J U) (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ J) {x : C.carrier} (hx : x ∈ U) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (d.forward s hs) x) := by
  have hf := (d.aa6 s hs x hx).mdifferentiableWithinAt (by simp)
  have hi := (d.yF s hs (d.forward s hs x)
    (mem_image_of_mem (d.forward s hs) hx)).mdifferentiableWithinAt (by simp)
  have hc := mfderivWithin_comp x hi hf
    (fun y hy => mem_image_of_mem (d.forward s hs) hy) (hU.uniqueMDiffOn x hx)
  have hid : mfderivWithin (𝓡 3) (𝓡 3)
      (d.inverse s hs ∘ d.forward s hs) U x =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin 3)) := by
    have heq := mfderivWithin_congr_of_mem (I := 𝓡 3) (I' := 𝓡 3)
      (f := id) (f₁ := d.inverse s hs ∘ d.forward s hs)
      (fun y hy => d.tA s hs hy) hx
    exact heq.trans (mfderivWithin_id (hU.uniqueMDiffOn x hx))
  rw [hid, mfderivWithin_eq_mfderiv (hU.uniqueMDiffOn x hx)
    (hf.mdifferentiableAt (hU.mem_nhds hx))] at hc
  have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (d.forward s hs) x) := by
    intro v w hvw
    have hv := congrArg (fun A => A v) hc
    have hw := congrArg (fun A => A w) hc
    change v = mfderivWithin (𝓡 3) (𝓡 3) (d.inverse s hs)
      (d.forward s hs '' U) (d.forward s hs x)
      (mfderiv (𝓡 3) (𝓡 3) (d.forward s hs) x v) at hv
    change w = mfderivWithin (𝓡 3) (𝓡 3) (d.inverse s hs)
      (d.forward s hs '' U) (d.forward s hs x)
      (mfderiv (𝓡 3) (𝓡 3) (d.forward s hs) x w) at hw
    rw [hvw] at hv
    exact hv.trans hw.symm
  dsimp only [TangentSpace] at hinj ⊢
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
theorem dU5
    (d : abI F C a q J U) (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ J) : IsOpen (d.forward s hs '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x, hx, rfl⟩
  rw [← Poincare.bVy
    ((d.aa6 s hs).contMDiffAt (hU.mem_nhds hx))
    (pPJ d hU s hs hx)]
  change (d.forward s hs) ⁻¹' (d.forward s hs '' U) ∈ 𝓝 x
  exact mem_of_superset (hU.mem_nhds hx) (fun z hz => mem_image_of_mem _ hz)
end PoincareMT.M32
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT.M32
theorem l4m
    {J : Set ℝ} (hJ : IsOpen J) {B B' : abl}
    (hB : ∀ z : e8, z.2 ∈ J → ∀ v w, B z v w = B' z v w)
    (s : ℝ) (c : Qn aZ (Qa ℝ (Fin 2)))
    (k : ℕ) (p : n6) (hp : p.2 ∈ J) :
    abt s c B k p =
      abt s c B' k p := by
  induction k generalizing p with
  | zero =>
      funext a
      simp only [abt, vh]
      exact congrArg (fun r : ℝ => r - ab6 s c p (a 0) (a 1))
        (hB (c.symm p.1, p.2) hp _ _)
  | succ k ih =>
      funext a
      have heq : (fun q : n6 =>
          abt s c B k q (fun i => a i.succ)) =ᶠ[𝓝 p]
          (fun q => abt s c B' k q (fun i => a i.succ)) :=
        Filter.eventuallyEq_of_mem ((hJ.preimage continuous_snd).mem_nhds hp)
          (fun q hq => congrFun (ih q hq) _)
      simp only [abt, awk, ih p hp]
      apply congrArg (fun r : ℝ => r - _)
      exact congrArg (fun L : n6 →L[ℝ] ℝ =>
        L (oK (a 0))) (heq.fderiv_eq (𝕜 := ℝ))
theorem jV9
    {J : Set ℝ} (hJ : IsOpen J) {B B' : abl}
    (hB : ∀ z : e8, z.2 ∈ J → ∀ v w, B z v w = B' z v w)
    (s : ℝ) (k : ℕ) (z : e8) (hz : z.2 ∈ J) :
    ah1 s B k z = ah1 s B' k z := by
  unfold ah1
  apply Finset.sum_congr rfl
  intro i _
  rw [l4m hJ hB s _ i _ hz]
theorem fYT
    {epsilon s : ℝ} {B B' : abl}
    (hB : ∀ z : e8, z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w, B z v w = B' z v w)
    (lZ : acF epsilon s B) : acF epsilon s B' := by
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := lZ
  refine ⟨?_, bound, hbound, ?_⟩
  · intro q a b
    apply (hsmooth q a b).congr
    intro p hp
    exact (hB _ hp.2 _ _).symm
  · intro z hz
    rw [← jV9 isOpen_Ioo hB s _ z hz]
    exact nQ z hz
private theorem l4n
    {F : uO.{u}} {t s : ℝ}
    {U : Set (F.slice t).carrier} (hU : IsOpen U)
    (f : (F.slice t).carrier → (F.slice s).carrier) (ht : s = t)
    (hf : ∀ x ∈ U, (⟨s, f x⟩ : F.point) = ⟨t, x⟩)
    {x : (F.slice t).carrier} (hx : x ∈ U)
    (v w : Qb (𝓡 3) x) :
    (F.metric s).inner (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w) =
      (F.metric t).inner x v w := by
  subst s
  have heq : f =ᶠ[𝓝 x] id := Filter.eventuallyEq_of_mem (hU.mem_nhds hx)
    (fun y hy => by simpa using (Sigma.mk.inj (hf y hy)).2)
  rw [heq.mfderiv_eq, mfderiv_id]
  exact congrArg (fun y => (F.metric t).inner y v w) heq.eq_of_nhds
section xYX
variable {F : uO.{u}} {t epsilon : ℝ}
theorem xYY (N : zS F t epsilon)
    (hzero : (0 : ℝ) ∈ Set.Ioc (-1 : ℝ) 0)
    {x : (F.slice t).carrier} (hx : x ∈ N.carrier)
    (v w : Qb (𝓡 3) x) :
    N.alC.abL 0 hzero x v w =
      N.scale⁻¹ ^ 2 * (F.metric t).inner x v w := by
  unfold abI.abL
  congr 1
  exact l4n N.rO
    (N.alC.forward 0 hzero) (by simp)
    (N.bWY hzero) hx v w
theorem xYZ (N : zS F t epsilon)
    {z : e8} (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹)
    (v w : aiK z) :
    avJ N.alC N.cO 0 z v w =
      N.scale⁻¹ ^ 2 * oP (F.metric t) N.cO z v w := by
  have hzero : (0 : ℝ) ∈ Set.Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  have hx : N.cO z ∈ N.carrier := by
    have h := (N.coordinate (z.1, ⟨z.2, hz⟩)).property
    rwa [N.cO_eq] at h
  simp only [avJ, dif_pos hzero]
  exact xYY N hzero hx _ _
theorem xY0 (N : zS F t epsilon) :
    acF epsilon 0 (fun z v w =>
      N.scale⁻¹ ^ 2 * oP (F.metric t) N.cO z v w) := by
  apply fYT (fun z hz v w => xYZ N hz v w)
  have hzero : (0 : ℝ) ∈ Set.Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := N.aj0
  exact ⟨hsmooth 0 hzero, bound, hbound, nQ 0 hzero⟩
noncomputable def atU (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) : d9 (F.metric t) where
  epsilon := epsilon
  epsilon_pos := N.epsilon_pos
  aiJ := hepsilon
  scale := N.scale
  iO := N.iO
  center := N.center
  connection := F.connection t
  aiy := N.aiy
  aye := N.bII
  carrier := N.carrier
  rO := N.rO
  coordinate := N.coordinate
  cO := N.cO
  cO_eq := N.cO_eq
  acz := N.acz
  dD := N.dD
  aa3 := fun x hx => ⟨Set.mem_univ _, N.aa3 x hx⟩
  dD_left := N.dD_left
  dD_right := by
    intro x hx
    apply Subtype.ext
    exact (N.cO_eq _).trans (N.dD_right x hx)
  afX := N.afX
  lK := N.lK
  amF := N.amF
  aay := N.aay
  abQ := N.abQ
  aj0 := ⟨xY0 N⟩
@[simp] theorem xY1 (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) : (atU N hepsilon).epsilon = epsilon := rfl
@[simp] theorem xY2 (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) : (atU N hepsilon).center = N.center := rfl
@[simp] theorem xY3 (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) : (atU N hepsilon).scale = N.scale := rfl
@[simp] theorem xY4 (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) : (atU N hepsilon).connection = F.connection t := rfl
@[simp] theorem xY5 (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) : (atU N hepsilon).carrier = N.carrier := rfl
@[simp] theorem xY6 (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) :
    (atU N hepsilon).cO = N.cO := rfl
@[simp] theorem xY7 (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) :
    (atU N hepsilon).lK = N.lK := rfl
end xYX
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
namespace aEd
theorem l4m
    {J : Set ℝ} (hJ : IsOpen J) {B B' : abl}
    (hB : ∀ z : e8, z.2 ∈ J → ∀ v w, B z v w = B' z v w)
    (s : ℝ) (c : Qn aZ (Qa ℝ (Fin 2)))
    (k : ℕ) (p : n6) (hp : p.2 ∈ J) :
    abt s c B k p =
      abt s c B' k p := by
  induction k generalizing p with
  | zero =>
      funext a
      simp only [abt, vh,
        hB (c.symm p.1, p.2) hp]
  | succ k ih =>
      funext a
      have heq : (fun q : n6 =>
          abt s c B k q (fun i => a i.succ)) =ᶠ[𝓝 p]
          (fun q => abt s c B' k q (fun i => a i.succ)) :=
        Filter.eventuallyEq_of_mem ((hJ.preimage continuous_snd).mem_nhds hp)
          (fun q hq => congrFun (ih q hq) _)
      simp only [abt, awk, ih p hp]
      apply congrArg (fun r : ℝ => r - _)
      exact congrArg (fun L : n6 →L[ℝ] ℝ =>
        L (oK (a 0))) (heq.fderiv_eq (𝕜 := ℝ))
theorem jV9
    {J : Set ℝ} (hJ : IsOpen J) {B B' : abl}
    (hB : ∀ z : e8, z.2 ∈ J → ∀ v w, B z v w = B' z v w)
    (s : ℝ) (k : ℕ) (z : e8) (hz : z.2 ∈ J) :
    ah1 s B k z = ah1 s B' k z := by
  unfold ah1
  apply Finset.sum_congr rfl
  intro i hi
  rw [l4m hJ hB s _ i _ hz]
theorem fYT
    {epsilon s : ℝ} {B B' : abl}
    (hB : ∀ z : e8, z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w, B z v w = B' z v w)
    (lZ : acF epsilon s B) : acF epsilon s B' := by
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := lZ
  refine ⟨?_, bound, hbound, ?_⟩
  · intro q a b
    apply (hsmooth q a b).congr
    intro p hp
    exact (hB _ hp.2 _ _).symm
  · intro z hz
    rw [← jV9 isOpen_Ioo hB s _ z hz]
    exact nQ z hz
end aEd
private theorem l4n
    {F : uO.{u}} {t s : ℝ}
    {U : Set (F.slice t).carrier} (hU : IsOpen U)
    (f : (F.slice t).carrier → (F.slice s).carrier)
    (ht : s = t)
    (hf : ∀ x ∈ U, (⟨s, f x⟩ : F.point) = ⟨t, x⟩)
    {x : (F.slice t).carrier} (hx : x ∈ U)
    (v w : Qb (𝓡 3) x) :
    (F.metric s).inner (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w) =
      (F.metric t).inner x v w := by
  subst s
  have heq : f =ᶠ[𝓝 x] id := Filter.eventuallyEq_of_mem (hU.mem_nhds hx)
    (fun y hy => by simpa using (Sigma.mk.inj (hf y hy)).2)
  rw [heq.mfderiv_eq, mfderiv_id]
  exact congrArg (fun y => (F.metric t).inner y v w) heq.eq_of_nhds
namespace zS
variable {F : uO.{u}} {t epsilon : ℝ}
theorem xZo (N : zS F t epsilon)
    (hzero : (0 : ℝ) ∈ Set.Ioc (-1 : ℝ) 0)
    {x : (F.slice t).carrier} (hx : x ∈ N.carrier)
    (v w : Qb (𝓡 3) x) :
    N.alC.abL 0 hzero x v w =
      N.scale⁻¹ ^ 2 * (F.metric t).inner x v w := by
  unfold abI.abL
  congr 1
  exact l4n N.rO
    (N.alC.forward 0 hzero) (by simp)
    (N.bWY hzero) hx v w
theorem l4o (N : zS F t epsilon)
    {z : e8} (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹)
    (v w : aiK z) :
    avJ N.alC N.cO 0 z v w =
      N.scale⁻¹ ^ 2 * oP (F.metric t) N.cO z v w := by
  have hzero : (0 : ℝ) ∈ Set.Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  have hx : N.cO z ∈ N.carrier := by
    have h := (N.coordinate (z.1, ⟨z.2, hz⟩)).property
    rwa [N.cO_eq] at h
  simp only [avJ, dif_pos hzero]
  exact N.xZo hzero hx _ _
theorem xZp (N : zS F t epsilon) :
    acF epsilon 0 (fun z v w =>
      N.scale⁻¹ ^ 2 * oP (F.metric t) N.cO z v w) := by
  apply aEd.fYT (fun z hz v w => N.l4o hz v w)
  have hzero : (0 : ℝ) ∈ Set.Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := N.aj0
  exact ⟨hsmooth 0 hzero, bound, hbound, nQ 0 hzero⟩
noncomputable def atU (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) : d9 (F.metric t) where
  epsilon := epsilon
  epsilon_pos := N.epsilon_pos
  aiJ := hepsilon
  scale := N.scale
  iO := N.iO
  center := N.center
  connection := F.connection t
  aiy := N.aiy
  aye := N.bII
  carrier := N.carrier
  rO := N.rO
  coordinate := N.coordinate
  cO := N.cO
  cO_eq := N.cO_eq
  acz := N.acz
  dD := N.dD
  aa3 := fun x hx => ⟨Set.mem_univ _, N.aa3 x hx⟩
  dD_left := N.dD_left
  dD_right := by
    intro x hx
    apply Subtype.ext
    exact (N.cO_eq _).trans (N.dD_right x hx)
  afX := N.afX
  lK := N.lK
  amF := N.amF
  aay := N.aay
  abQ := N.abQ
  aj0 := ⟨N.xZp⟩
@[simp] theorem xY1 (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) : (N.atU hepsilon).epsilon = epsilon := rfl
@[simp] theorem xY2 (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) : (N.atU hepsilon).center = N.center := rfl
@[simp] theorem xY3 (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) : (N.atU hepsilon).scale = N.scale := rfl
@[simp] theorem xY4 (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) :
    (N.atU hepsilon).connection = F.connection t := rfl
@[simp] theorem xY5 (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) : (N.atU hepsilon).carrier = N.carrier := rfl
@[simp] theorem xY6 (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) :
    (N.atU hepsilon).cO = N.cO := rfl
@[simp] theorem xY7 (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) :
    (N.atU hepsilon).lK = N.lK := rfl
end zS
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.abI
variable {F : uO.{u}} {b : F.alS}
  {a q : ℝ} {I : Set ℝ} {U : Set (F.box b).carrier.carrier}
  (e : abI F (F.box b).carrier a q I U)
  {T Q base cut : ℝ} (hQ : 0 < Q) (hbase : base < cut)
  (agg : Ioc base T ⊆ (F.box b).interval)
  (hold : ∀ s ∈ Ioc (-1 : ℝ) 0, T + s / Q ≤ cut → (T + s / Q - a) * q ∈ I)
include hQ in
private theorem gJq {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 0) : T + s / Q ≤ T := by
  have h := div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le
  linarith
def ddY (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) :
    (F.box b).carrier.carrier → (F.slice (T + s / Q)).carrier := by
  classical
  exact if hc : T + s / Q ≤ cut then e.cTF (T + s / Q) (hold s hs hc)
    else (F.box b).forward (T + s / Q)
      (agg ⟨hbase.trans (lt_of_not_ge hc), gJq hQ hs⟩)
def jWT (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) :
    (F.slice (T + s / Q)).carrier → (F.box b).carrier.carrier := by
  classical
  exact if hc : T + s / Q ≤ cut then e.jWR (T + s / Q) (hold s hs hc)
    else (F.box b).inverse (T + s / Q)
      (agg ⟨hbase.trans (lt_of_not_ge hc), gJq hQ hs⟩)
theorem pTN (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0)
    (hc : T + s / Q ≤ cut) :
    e.ddY hQ hbase agg hold s hs = e.cTF (T + s / Q) (hold s hs hc) := by
  simp only [ddY, dif_pos hc]
variable (adq : ∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
  (hl : base < T + s / Q) (hc : T + s / Q ≤ cut) (x : (F.box b).carrier.carrier), x ∈ U →
    e.cTF (T + s / Q) (hold s hs hc) x =
      (F.box b).forward (T + s / Q) (agg ⟨hl, gJq hQ hs⟩) x)
include adq
theorem pTO (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0)
    (hl : base < T + s / Q) (x : (F.box b).carrier.carrier) (hx : x ∈ U) :
    e.ddY hQ hbase agg hold s hs x =
      (F.box b).forward (T + s / Q) (agg ⟨hl, gJq hQ hs⟩) x := by
  classical
  unfold ddY
  split_ifs with hc
  · exact adq s hs hl hc x hx
  · rfl
theorem x54 :
    Topology.IsEmbedding (fun p : Ioc (-1 : ℝ) 0 × U =>
      (⟨T + p.1.1 / Q, e.ddY hQ hbase agg hold p.1 p.1.property p.2⟩ : F.point)) := by
  let clock : ℝ ≃ₜ ℝ := (Homeomorph.mulRight₀ Q⁻¹ (inv_ne_zero hQ.ne')).trans
    (Homeomorph.addLeft T)
  let X := Ioc (-1 : ℝ) 0 × U
  let time : X → ℝ := fun p => T + p.1.1 / Q
  let f : X → F.point := fun p =>
    ⟨time p, e.ddY hQ hbase agg hold p.1 p.1.property p.2⟩
  have htime : Qp time := continuous_const.add
    ((continuous_subtype_val.comp continuous_fst).div_const Q)
  have u7 : Topology.IsEmbedding (fun p : X => (time p, p.2)) := by
    exact (clock.isEmbedding.prodMap Topology.IsEmbedding.id).comp
      (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id)
  apply aho.x5m htime F.cf8
    (fun _ => rfl) hbase
  · let embed : {p : X | time p < cut} → {t : ℝ | (t - a) * q ∈ I} × U := fun p =>
      (⟨time p.1, hold p.1.1 p.1.1.property p.property.le⟩, p.1.2)
    have aQ8 : Topology.IsEmbedding embed := by
      apply (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id).of_comp_iff.mp
      exact u7.comp Topology.IsEmbedding.subtypeVal
    have heq : (fun p : {p : X | time p < cut} => f p) =
        (fun p : {t : ℝ | (t - a) * q ∈ I} × U =>
          (⟨p.1, e.cTF p.1 p.1.property p.2⟩ : F.point)) ∘ embed := by
      funext p
      apply congrArg (Sigma.mk (time p.1))
      exact congrFun (e.pTN hQ hbase agg hold p.1.1 p.1.1.property p.property.le) _
    change Topology.IsEmbedding (fun p : {p : X | time p < cut} => f p)
    rw [heq]
    exact e.x5S.comp aQ8
  · let embed : {p : X | base < time p} → (F.box b).interval × (F.box b).carrier.carrier :=
      fun p => (⟨time p.1, agg ⟨p.property, gJq hQ p.1.1.property⟩⟩, p.1.2)
    have aQ8 : Topology.IsEmbedding embed := by
      apply (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id).of_comp_iff.mp
      exact ((clock.isEmbedding.prodMap Topology.IsEmbedding.subtypeVal).comp
        (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id)).comp
        Topology.IsEmbedding.subtypeVal
    have heq : (fun p : {p : X | base < time p} => f p) =
        (fun p : (F.box b).interval × (F.box b).carrier.carrier =>
          (⟨p.1, (F.box b).forward p.1 p.1.property p.2⟩ : F.point)) ∘ embed := by
      funext p
      apply congrArg (Sigma.mk (time p.1))
      exact e.pTO hQ hbase agg hold adq p.1.1 p.1.1.property
        p.property p.1.2 p.1.2.property
    change Topology.IsEmbedding (fun p : {p : X | base < time p} => f p)
    rw [heq]
    exact (F.ctu b).isEmbedding.comp aQ8
theorem x55 (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0)
    (x : (F.box b).carrier.carrier) (hx : x ∈ U) :
    ∃ c, ∃ y : (F.box c).carrier.carrier, ∃ δ : ℝ, 0 < δ ∧
      ∀ s' hs', |s' - s| < δ → ∃ hc : T + s' / Q ∈ (F.box c).interval,
        e.ddY hQ hbase agg hold s' hs' x = (F.box c).forward (T + s' / Q) hc y := by
  by_cases hl : base < T + s / Q
  · refine ⟨b, x, (T + s / Q - base) * Q, mul_pos (sub_pos.mpr hl) hQ, ?_⟩
    intro s' hs' hdist
    have aar : |(T + s' / Q) - (T + s / Q)| < T + s / Q - base := by
      rw [show (T + s' / Q) - (T + s / Q) = (s' - s) / Q by ring,
        abs_div, abs_of_pos hQ]
      exact (div_lt_iff₀ hQ).mpr hdist
    have aIB : base < T + s' / Q := by
      have h := (abs_lt.mp aar).1
      linarith
    exact ⟨agg ⟨aIB, gJq hQ hs'⟩,
      e.pTO hQ hbase agg hold adq s' hs' aIB x hx⟩
  · have aBW : T + s / Q < cut := (le_of_not_gt hl).trans_lt hbase
    obtain ⟨c, y, δ, hδ, hloc⟩ :=
      e.x5T (T + s / Q) (hold s hs aBW.le) x hx
    refine ⟨c, y, min (δ * Q) ((cut - (T + s / Q)) * Q),
      lt_min (mul_pos hδ hQ) (mul_pos (sub_pos.mpr aBW) hQ), ?_⟩
    intro s' hs' hdist
    have aar : |(T + s' / Q) - (T + s / Q)| < min δ (cut - (T + s / Q)) := by
      rw [show (T + s' / Q) - (T + s / Q) = (s' - s) / Q by ring,
        abs_div, abs_of_pos hQ]
      apply lt_min
      · exact (div_lt_iff₀ hQ).mpr (hdist.trans_le (min_le_left _ _))
      · exact (div_lt_iff₀ hQ).mpr (hdist.trans_le (min_le_right _ _))
    have j8 : T + s' / Q ≤ cut := by
      have h := (abs_lt.mp (aar.trans_le (min_le_right _ _))).2
      linarith
    obtain ⟨hc, heq⟩ := hloc (T + s' / Q) (hold s' hs' j8)
      (aar.trans_le (min_le_left _ _))
    refine ⟨hc, ?_⟩
    rw [e.pTN hQ hbase agg hold s' hs' j8]
    exact heq
def jWS : abI F (F.box b).carrier T Q (Ioc (-1) 0) U := by
  classical
  refine {
    iO := hQ
    forward := e.ddY hQ hbase agg hold
    inverse := e.jWT hQ hbase agg hold
    aa6 := ?_
    yF := ?_
    tA := ?_
    z7 := ?_
    embedding := e.x54 hQ hbase agg hold adq
    aAZ := e.x55 hQ hbase agg hold adq }
  · intro s hs
    unfold ddY
    split_ifs
    · exact e.x5Q _ _
    · exact ((F.box b).aa6 _ _).contMDiffOn
  · intro s hs
    unfold ddY jWT
    split_ifs
    · exact e.x5R _ _
    · exact ((F.box b).yF _ _).mono (image_subset_range _ _)
  · intro s hs x hx
    unfold ddY jWT
    split_ifs
    · exact e.pTK _ _ hx
    · exact (F.box b).tA _ _ x
  · intro s hs y hy
    obtain ⟨x, hx, rfl⟩ := hy
    unfold ddY jWT
    split_ifs
    · rw [e.pTK _ _ hx]
    · rw [(F.box b).tA]
end PoincareMT.abI
end
end
section
set_option autoImplicit true
open scoped Manifold ContDiff
namespace PoincareMT.aO
alias dyg₉₉ := vTs
end PoincareMT.aO
namespace PoincareMT.nD.Source
theorem wNu
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) {f : M → ℝ} {q : M}
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f q) (hmin : IsLocalMin f q) :
    0 ≤ D.laplacian f q :=
  D.nSE (hf.of_le (by decide)) hmin
end PoincareMT.nD.Source
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nD
theorem wSu (P : kD.{u})
    (n k : ℕ) {K S : ℝ} (hK : 0 < K) (hS : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Type u) [Qc M]
      [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      [T3Space M] [SecondCountableTopology M] [Qx M]
      (T : ℝ), 0 < T → T ≤ S → ∀ (F : bY n M (Icc 0 T)),
      mC (F.metric 0) →
      (∀ t ∈ Icc 0 T, ∀ x : M, (F.connection t).iQ x ≤ K) →
      (∀ j ≤ k, ∀ x : M, (F.connection 0).aah j x ≤ K) →
      ∀ t ∈ Icc 0 T, ∀ x : M, (F.connection t).aah k x ≤ C := by
  obtain ⟨C, hC, hest⟩ := P.gwj n k k K (S * K) 1
    hK (mul_pos hS hK) zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ T hT hTS F hcomplete kL oC t ht x
  have htime : T ≤ S * K / K := by rwa [mul_div_cancel_right₀ S (ne_of_gt hK)]
  have hself : (F.metric 0).edist x x = 0 := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    exact Manifold.riemannianEDist_self
  have hx : x ∈ (F.metric 0).ball x (1 / 2) := by
    change (F.metric 0).edist x x < ENNReal.ofReal (1 / 2)
    rw [hself]
    norm_num
  have h := hest M T hT htime F x
    (PoincareMT.Proofs.M09.bri _ hcomplete x 1)
    kL oC t ht (Or.inr le_rfl) x hx
  simpa only [Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero, div_one] using h
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abI
theorem flH
    {F : uO.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI F C origin scale I U)
    (hU : IsOpen U) {s : ℝ} (hs : s ∈ I) {x : C.carrier} (hx : x ∈ U) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x) := by
  have hf := ((e.aa6 s hs x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hinv := (e.yF s hs (e.forward s hs x) ⟨x, hx, rfl⟩).mdifferentiableWithinAt
    (by simp)
  have hu : UniqueMDiffWithinAt (𝓡 3) U x := hU.uniqueMDiffWithinAt hx
  have hcomp := mfderivWithin_comp x hinv hf.mdifferentiableWithinAt
    (fun y hy => ⟨y, hy, rfl⟩) hu
  have hleft : ∀ y ∈ U, (e.inverse s hs ∘ e.forward s hs) y = id y :=
    e.tA s hs
  rw [mfderivWithin_congr_of_mem hleft hx, mfderivWithin_id hu,
    mfderivWithin_eq_mfderiv hu hf] at hcomp
  intro v w hvw
  have h := congrArg
    (mfderivWithin (𝓡 3) (𝓡 3) (e.inverse s hs) (e.forward s hs '' U) (e.forward s hs x)) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp] at h
  exact h
end PoincareMT.abI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
theorem wSj
    {n m : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qd (Qa ℝ (Fin n)) M]
    [Qd (Qa ℝ (Fin m)) N]
    [Qf (𝓡 n) ∞ M] [Qf (𝓡 m) ∞ N] [T3Space M]
    (g : RiemannianMetric n M) (h : RiemannianMetric m N)
    (e : Qn M N)
    (hinv : Qg (𝓡 m) (𝓡 n) 1 e.symm e.target)
    {o : M} (ho : o ∈ e.source) {r C : ℝ} (hC : 0 < C)
    (hcover : h.ball (e o) r ⊆ e.target)
    (hbound : ∀ y ∈ e.target, g.edist o (e.symm y) ≤ ENNReal.ofReal (C * r) →
      ∀ v : Qb (𝓡 m) y,
        g.cV (e.symm y) (mfderiv (𝓡 m) (𝓡 n) e.symm y v) ≤
          C * h.cV y v) :
    h.ball (e o) r ⊆ e '' (g.ball o (C * r) ∩ e.source) := by
  intro y hy
  obtain ⟨γ, hγ0, hγ1, hγ, uj, bKQ⟩ := h.cY5 (e o) y hy
  let η : ℝ → M := e.symm ∘ γ
  have hη : Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 η (Icc (0 : ℝ) 1) :=
    hinv.comp hγ (fun t ht => hcover (bKQ ht))
  have hη0 : η 0 = o := by
    change e.symm (γ 0) = o
    rw [hγ0, e.left_inv ho]
  have abK : ENNReal.ofReal C * h.pathELength γ 0 1 < ENNReal.ofReal (C * r) := by
    rw [ENNReal.ofReal_mul hC.le]
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hC).ne'
      ENNReal.ofReal_ne_top uj
  have abP := g.wSf h hη hη0 hC.le (fun t ht hdist => by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have htarget : γ t ∈ e.target := hcover (bKQ ht')
    have hi := ((hinv (γ t) htarget).contMDiffAt
      (e.open_target.mem_nhds htarget)).mdifferentiableAt (by simp)
    have hg := ((hγ t ht').contMDiffAt
      (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt (by simp)
    have hchain := mfderiv_comp_apply t hi hg (1 : ℝ)
    change g.cV (η t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (e.symm ∘ γ) t 1) ≤ _
    rw [hchain]
    exact hbound (γ t) htarget hdist _) abK
  refine ⟨e.symm y, ⟨?_, e.map_target (hcover hy)⟩, e.right_inv (hcover hy)⟩
  simpa only [η, Function.comp_apply, hγ1] using abP (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.nJ
variable {M X : Type u} [Qc M] [Qc X]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qf (𝓡 3) ∞ M]
  [Qm M] [Qu M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
  (f : Diffeomorph (𝓡 3) (𝓡 3) M X ∞)
theorem wTd :
    Nonempty (aRl N.aqJ N.puncture (f '' N.carrier)) := by
  let d : Jd (𝓡 3) (𝓡 3) M X ∞ := {
    toFun := f
    invFun := f.symm
    source := N.carrier
    target := f '' N.carrier
    open_source := N.rO
    open_target := f.toHomeomorph.isOpenMap _ N.rO
    map_source' := fun x hx => ⟨x, hx, rfl⟩
    map_target' := by
      rintro _ ⟨x, hx, rfl⟩
      simpa only [f.symm_apply_apply] using hx
    left_inv' := fun x _ => f.symm_apply_apply x
    right_inv' := fun x _ => f.apply_symm_apply x
    contMDiffOn_toFun := f.contMDiff.contMDiffOn
    contMDiffOn_invFun := f.symm.contMDiff.contMDiffOn
  }
  exact ⟨aRl.transport d N.aIN⟩
theorem wTe :
    ∀ x ∈ f '' N.aa4, ∃ U : Set X, ∃ a : X → ℝ,
      IsOpen U ∧ x ∈ U ∧ U ⊆ f '' N.carrier ∧
      (∀ y ∈ U, y ∈ f '' N.vQ ↔ a y ≤ 0) ∧ a x = 0 ∧
      Qg (𝓡 3) 𝓘(ℝ, ℝ) ∞ a U ∧
      ∃ d : Qb (𝓡 3) x, d ≠ 0 ∧ mvfderiv (𝓡 3) a x d ≠ 0 := by
  rintro _ ⟨x, hx, rfl⟩
  apply f.toHomeomorph.toOpenPartialHomeomorph.lOw
    (by simp) f.contMDiff.contMDiffOn f.symm.contMDiff.contMDiffOn
    (subset_univ _) N.rO (subset_univ _) (N.aoY hx)
  obtain ⟨U, a, hU, hxU, _, fVD, hzero, hsmooth, d, _, hd⟩ :=
    N.bdR x hx
  exact ⟨U, a, hU, hxU, fVD, hzero, hsmooth, d, hd⟩
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.d9
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem irg {x : M} (hx : x ∈ N.carrier) :
    N.cO (N.dD x) = x := by
  have h := congrArg (fun z : N.carrier => (z : M)) (N.dD_right x hx)
  rw [N.cO_eq] at h
  exact h
theorem lOt {x : M} (hx : x ∈ N.carrier)
    (v : Qb (𝓡 3) x) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (N.dD x)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v) = v := by
  have hi := ((N.afX x hx).contMDiffAt
    (N.rO.mem_nhds hx)).mdifferentiableAt (by simp)
  have hm := ((N.acz _ (N.aa3 x hx)).contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds (N.aa3 x hx))).mdifferentiableAt
      (by simp)
  have heq : N.cO ∘ N.dD =ᶠ[𝓝 x] id := by
    filter_upwards [N.rO.mem_nhds hx] with y hy
    exact N.irg hy
  have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp x hm hi, mfderiv_id] at hd
  exact congrArg (fun A : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) => A v) hd
theorem ir5 {x : M} (hx : x ∈ N.carrier)
    (v : Qb (𝓡 3) x) :
    |(mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v).2| ≤
      (2 / N.scale) * g.cV x v := by
  let z := N.dD x
  let w := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := (N.aa3 x hx).2
  have hcomp := (N.gFm hz w).1
  have hmap : N.cO z = x := N.irg hx
  have hd : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z w = v :=
    N.lOt hx v
  have hpull : oP g N.cO z w w = g.inner x v v := by
    unfold oP
    rw [hd]
    change g.inner (N.cO z) v v = _
    rw [hmap]
  have aIm : w.2 ^ 2 ≤ ada 0 z w w := by
    unfold ada
    let a : Qa ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3)
      (fun q : aZ => (q : Qa ℝ (Fin 3))) z.1 w.1
    have hpos : 0 ≤ inner ℝ a a := real_inner_self_nonneg
    nlinarith
  have hinner : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have hnorm : g.cV x v ^ 2 = g.inner x v v := Real.sq_sqrt hinner
  have fes : 0 ≤ g.cV x v := Real.sqrt_nonneg _
  have jg : 0 < N.scale := N.iO
  have ad7 : 0 ≤ (2 / N.scale) * g.cV x v := by positivity
  have hsq : |w.2| ^ 2 ≤ ((2 / N.scale) * g.cV x v) ^ 2 := by
    rw [hpull] at hcomp
    rw [sq_abs, mul_pow, hnorm]
    have heq : (2 / N.scale) ^ 2 = 4 * N.scale⁻¹ ^ 2 := by ring
    rw [heq]
    nlinarith [mul_nonneg (sq_nonneg N.scale⁻¹) hinner]
  exact (sq_le_sq₀ (abs_nonneg _) ad7).mp hsq
end PoincareMT.d9
end
section
open scoped Manifold ContDiff Bundle ENNReal
open Set
universe u
namespace PoincareMT.nD
theorem pu4 (P : kD.{u})
    (n k : ℕ) {K T : ℝ} (hK : 0 < K) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Type u) [Qc M]
      [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      (F : bY n M (Icc 0 T)),
      (∀ t ∈ Icc 0 T, ∀ x : M, (F.connection t).iQ x ≤ K) →
      (∀ j ≤ k, ∀ x : M, (F.connection 0).aah j x ≤ K) →
      ∀ t ∈ Icc 0 T, ∀ x : M, (F.connection t).aah k x ≤ C := by
  obtain ⟨C, hC, hest⟩ := P.gwj n k k K (T * K) 1
    hK (mul_pos hT hK) zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ F kL oC t ht x
  have htime : T ≤ T * K / K := by rw [mul_div_cancel_right₀ T (ne_of_gt hK)]
  have hself : (F.metric 0).edist x x = 0 := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    exact Manifold.riemannianEDist_self
  have hx : x ∈ (F.metric 0).ball x (1 / 2) := by
    change (F.metric 0).edist x x < ENNReal.ofReal (1 / 2)
    rw [hself]
    norm_num
  have h := hest M T hT htime F x isClosed_closure.isCompact
    kL oC t ht (Or.inr le_rfl) x hx
  simpa only [Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero, div_one] using h
end PoincareMT.nD
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (lyD)
end PoincareMT.Proofs.M03
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (fQZ)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
namespace PoincareMT.M08
export PoincareMT.acL (lO5)
end PoincareMT.M08
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (cnv)
end PoincareMT.Proofs.M09
end
section
set_option autoImplicit true
namespace PoincareMT.M10
export PoincareMT.abG (cS3)
end PoincareMT.M10
namespace PoincareMT.M10
export PoincareMT.abG (iq9)
end PoincareMT.M10
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M13
export PoincareMT.aDq.aXs (lM1)
end PoincareMT.Proofs.M13
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem bqQ (V : Set M) (x y : M) :
    g.edist x y ≤ adk g V x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply le_sInf
  rintro L ⟨γ, hγ, hγ0, hγ1, _, rfl⟩
  exact Manifold.riemannianEDist_le_pathELength hγ hγ0 hγ1 zero_le_one
theorem gFt {V : Set M} {x y : M}
    (hx : x ∈ V) (hy : y ∈ V) :
    adk g V x y ≤ aog g V :=
  le_sSup ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
namespace nJ
variable [Qm M] [Qu M] [T3Space M] (N : nJ g)
namespace brh
theorem a3e : N.vQ ⊆ N.carrier := by
  rw [N.al8]
  exact sdiff_subset
end brh
export brh (a3e)
theorem ebs : N.core ⊆ N.carrier := by
  rw [N.ar6]
  exact interior_subset.trans (PoincareMT.nJ.brh.a3e N)
theorem gFu {o : M} (ho : o ∈ N.carrier)
    (hnormal : N.connection.aF o = 1)
    {C : ℝ} (hC : N.aan ≤ C) {x : M} (hx : x ∈ N.carrier) :
    C⁻¹ ≤ N.connection.aF x ∧ N.connection.aF x ≤ C := by
  have hCpos : 0 < C := N.axN.trans_le hC
  obtain ⟨b, hb, hratio⟩ := N.aKj
  have j4 := hratio o ho x hx
  have jG := hratio x hx o ho
  rw [hnormal, mul_one] at j4
  rw [hnormal] at jG
  refine ⟨?_, j4.trans (hb.le.trans hC)⟩
  apply (inv_le_iff_one_le_mul₀' hCpos).mpr
  calc
    1 ≤ b * N.connection.aF x := jG
    _ ≤ C * N.connection.aF x :=
      mul_le_mul_of_nonneg_right (hb.le.trans hC) (N.ahx x hx).le
theorem lNl {o : M} (ho : o ∈ N.carrier)
    (hnormal : N.connection.aF o = 1)
    {C : ℝ} (hC : N.aan ≤ C) :
    1 ≤ aem g N.connection N.carrier ∧
      aem g N.connection N.carrier ≤ C := by
  have hb : BddAbove (Set.range
      (fun z : N.carrier => N.connection.aF z.1)) :=
    ⟨C, by rintro _ ⟨z, rfl⟩; exact (N.gFu ho hnormal hC z.2).2⟩
  constructor
  · rw [← hnormal]
    exact le_csSup hb ⟨⟨o, ho⟩, rfl⟩
  · exact csSup_le ⟨_, ⟨⟨o, ho⟩, rfl⟩⟩ (by
      rintro _ ⟨z, rfl⟩
      exact (N.gFu ho hnormal hC z.2).2)
theorem wPB {o : M} (ho : o ∈ N.carrier)
    (hnormal : N.connection.aF o = 1)
    {C : ℝ} (hC : N.aan ≤ C) : N.carrier ⊆ g.ball o C := by
  have hsup := (N.lNl ho hnormal hC).1
  have hpow : aem g N.connection N.carrier ^ (-1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hsup (by norm_num)
  intro x hx
  calc
    g.edist o x ≤ adk g N.carrier o x := bqQ _ _ _
    _ ≤ aog g N.carrier := gFt ho hx
    _ < ENNReal.ofReal (N.aan *
        aem g N.connection N.carrier ^ (-1 / 2 : ℝ)) :=
      N.aPT
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by
      calc
        _ ≤ N.aan * 1 := mul_le_mul_of_nonneg_left hpow N.axN.le
        _ ≤ C := by simpa only [mul_one] using hC)
theorem psw [Qx M]
    (hcomplete : mC g) {o : M} (ho : o ∈ N.carrier)
    (hnormal : N.connection.aF o = 1) : Qo (closure N.carrier) := by
  have hc := Proofs.M09.bri g hcomplete o N.aan
  exact hc.of_isClosed_subset isClosed_closure
    (closure_mono (N.wPB ho hnormal le_rfl))
end nJ
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ab9
variable {S : aew.{u}} {J : Set ℝ}
  (C : ab9 S J)
namespace brh
theorem aoZ {K : Set C.limit.rS.carrier}
    (hK : Qo K) : ∃ j, K ⊆ C.exhaustion.space j :=
  hK.elim_directed_cover C.exhaustion.space C.exhaustion.ak0
    (fun x _ => C.exhaustion.bDj.symm ▸ mem_univ x)
    C.exhaustion.avu.directed_le
end brh
export brh (aoZ)
local instance : Qc C.limit.carrier.carrier := C.limit.carrier.topologicalSpace
local instance : Qd (Qa ℝ (Fin 3)) C.limit.carrier.carrier :=
  C.limit.carrier.chartedSpace
local instance : Qf (𝓡 3) ∞ C.limit.carrier.carrier := C.limit.carrier.isManifold
theorem wQb
    (q : C.limit.rS.carrier) (r : ℕ) (a b : Fin 3)
    (p : ℝ × Qa ℝ (Fin 3))
    (hp : p ∈ aXr C.limit q) :
    Tendsto (fun k => iteratedFDerivWithin ℝ r
      (azQ (C.embedding k) q a b)
      (Icc (-C.exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target) p)
      atTop (𝓝 (iteratedFDerivWithin ℝ r
        (d5.ahT C.limit.carrier q
          (fun t x v w => (C.limit.flow.metric t).inner x v w) a b)
        (aXr C.limit q) p)) := by
  obtain ⟨j, hj⟩ := C.aoZ
    (isCompact_singleton (x := (extChartAt (𝓡 3) q).symm p.2))
  have hdom : {p} ⊆ {z | z ∈ aXr C.limit q ∧
      (extChartAt (𝓡 3) q).symm z.2 ∈ C.exhaustion.space j} :=
    singleton_subset_iff.mpr ⟨hp, hj (mem_singleton _)⟩
  apply Metric.tendsto_atTop.mpr
  intro epsilon hepsilon
  obtain ⟨N, _, hN⟩ := C.aWC q j r {p}
    isCompact_singleton hdom epsilon hepsilon
  refine ⟨N, fun k hk => ?_⟩
  simpa only [dist_eq_norm] using (hN k hk).2 a b p (mem_singleton p)
end PoincareMT.ab9
end
section
open Filter
universe u
namespace PoincareMT.nD
def bo4 (G : uO.{u}) (p : ℕ → G.point)
    (mo : ∀ k, 0 < G.scalar (p k))
    (aG4 : Tendsto (fun k => G.scalar (p k)) atTop atTop) :
    aew.{u} where
  flow := fun _ => G
  base := p
  aez := mo
  bts := aG4
end PoincareMT.nD
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
abbrev cZ := Qa ℝ (Fin 3)
abbrev amy := aZ × ℝ
abbrev ea8 := Qa ℝ (Fin 2) × ℝ
noncomputable def aav
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : cZ) :
    cZ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (Matrix.mulVec A.1 (EuclideanSpace.equiv (Fin 3) ℝ x))
noncomputable def cST (t : ℝ) (z : amy)
    (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) : ℝ :=
  2 * (1 - t) * inner ℝ
    (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) z.1 v.1)
    (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) z.1 w.1) +
      v.2 * w.2
def pn1
    {g : RiemannianMetric 3 cZ} (D : aO g) : Prop :=
  ∀ x : cZ, ∀ u v : Qb (𝓡 3) x,
    aO.afl g x u v →
      0 < D.oH x u v
structure ahQ (g : RiemannianMetric 3 cZ) where
  radius : ℝ
  radius_pos : 0 < radius
  vQ : Set cZ
  dD9 : vQ = {x | g.edist 0 x ≤ ENNReal.ofReal radius}
  b6I : Qo vQ
  carrier : Set cZ
  aCZ : carrier = Set.univ \ g.ball 0 radius
  coordinate : amy → cZ
  inverse : cZ → amy
  baW : coordinate '' (Set.univ ×ˢ Set.Ici (0 : ℝ)) = carrier
  aZ1 : Set.LeftInvOn inverse coordinate
    (Set.univ ×ˢ Set.Ici (0 : ℝ))
  aZ2 : Set.LeftInvOn coordinate inverse carrier
  inverse_domain : ∀ x ∈ carrier, 0 ≤ (inverse x).2
  collar : ℝ
  bm3 : 0 < collar
  av5 : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
    coordinate (Set.univ ×ˢ Set.Ioi (-collar))
  yF : Qg (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ inverse carrier
  amg : ∀ z : amy, 0 ≤ z.2 →
    ∀ v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z,
      g.inner (coordinate z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z w) =
          cST 0 z v w
structure k5 where
  metric : RiemannianMetric 3 cZ
  connection : aO metric
  complete : mC metric
  bk5 : connection.ahW
  apb : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x : cZ, ∀ u v : Qb (𝓡 3) x,
      metric.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = metric.inner x u v
  s9 : ahQ metric
  gEB : ∃ r : ℝ, 0 < r ∧
    ∀ x ∈ metric.ball 0 r, ∀ u v : Qb (𝓡 3) x,
      aO.afl metric x u v →
        connection.oH x u v = (1 / 4 : ℝ)
structure aHV (g₀ : k5) where
  bDf : ℝ
  cJv : 0 < bDf
  fUs : ∀ x : cZ,
    bDf⁻¹ ≤ g₀.connection.aF x ∧
      g₀.connection.aF x ≤ bDf
  gEf : ℝ
  jM7 : 0 < gEf
  wEH :
    m7 g₀.metric g₀.s9.vQ ≤
      ENNReal.ofReal gEf
  fUt : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : cZ, g₀.connection.aah k x ≤ C
structure ao0 (g₀ : k5) where
  lifetime : ℝ
  ayl : 0 < lifetime
  flow : bY 3 cZ (Set.Ico 0 lifetime)
  aPW : flow.metric 0 = g₀.metric
  b6J : HEq (flow.connection 0) g₀.connection
  bf1 : ∀ T₀ : ℝ, 0 ≤ T₀ → T₀ < lifetime →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc 0 T₀, ∀ x : cZ,
      |(flow.connection t).iQ x| ≤ K
structure iqc
    {g₀ : k5} (F : ao0 g₀) (T₁ : ℝ) where
  iqd : F.lifetime < T₁
  flow : bY 3 cZ (Set.Ico 0 T₁)
  aPW : flow.metric 0 = g₀.metric
  b6J : HEq (flow.connection 0) g₀.connection
  lKE : Set.EqOn flow.metric F.flow.metric (Set.Ico 0 F.lifetime)
  lKF : ∀ t : ℝ, t ∈ Set.Ico 0 F.lifetime →
    HEq (flow.connection t) (F.flow.connection t)
  bf1 : ∀ T₀ : ℝ, 0 ≤ T₀ → T₀ < T₁ →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc 0 T₀, ∀ x : cZ,
      |(flow.connection t).iQ x| ≤ K
def ao0.IsMaximal {g₀ : k5}
    (F : ao0 g₀) : Prop :=
  ∀ T₁ : ℝ, ¬ Nonempty (iqc F T₁)
structure anL (g₀ : k5) where
  base : ao0 g₀
  maximal : base.IsMaximal
def anL.metric
    {g₀ : k5} (F : anL g₀) :
    ℝ → RiemannianMetric 3 cZ := F.base.flow.metric
def anL.connection
    {g₀ : k5} (F : anL g₀) (t : ℝ) :
    aO (F.metric t) := F.base.flow.connection t
structure a4w where
  count : ℕ
  chart : Fin count → Qn aZ (Qa ℝ (Fin 2))
  fk5 : ∀ i, chart i ∈ atlas (Qa ℝ (Fin 2)) aZ
  domain : Fin count → Set (Qa ℝ (Fin 2))
  wEI : ∀ i, Qo (domain i)
  aIH : ∀ i, domain i ⊆ (chart i).target
  covers : ∀ x : aZ, ∃ i, x ∈ (chart i).source ∧
    chart i x ∈ interior (domain i)
structure ah5 (length : ℝ) (center : cZ) where
  length_pos : 0 < length
  carrier : Set cZ
  rO : IsOpen carrier
  coordinate : amy → cZ
  inverse : cZ → amy
  baW : coordinate '' (Set.univ ×ˢ Set.Ioo (-length) length) = carrier
  aZ1 : Set.LeftInvOn inverse coordinate
    (Set.univ ×ˢ Set.Ioo (-length) length)
  aZ2 : Set.LeftInvOn coordinate inverse carrier
  inverse_domain : ∀ x ∈ carrier, (inverse x).2 ∈ Set.Ioo (-length) length
  av5 : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
    coordinate (Set.univ ×ˢ Set.Ioo (-length) length)
  yF : Qg (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ inverse carrier
  brd : ∃ z : aZ, coordinate (z, 0) = center
def ah5.fUu {length : ℝ} {center : cZ}
    (N : ah5 length center) : Set cZ :=
  N.coordinate '' (Set.univ ×ˢ ({0} : Set ℝ))
def fUv (_A : a4w)
    (g : RiemannianMetric 3 cZ) (epsilon scale : ℝ)
    {x : cZ} (N : ah5 epsilon⁻¹ x) : Prop :=
  acF epsilon 0 (fun z v w =>
    scale * oP g N.coordinate z v w)
def ev1 (_A : a4w)
    (g : ℝ → RiemannianMetric 3 cZ)
    (epsilon origin scale : ℝ) (I : Set ℝ)
    {x : cZ} (N : ah5 epsilon⁻¹ x) : Prop :=
  aiP epsilon I (fun u z v w =>
    scale * oP (g (origin + u / scale)) N.coordinate z v w)
structure ev2 (A : a4w)
    (g : RiemannianMetric 3 cZ) (D : aO g)
    (epsilon : ℝ) where
  epsilon_pos : 0 < epsilon
  aiJ : epsilon < 1 / 2
  center : cZ
  ahx : 0 < D.aF center
  patch : ah5 epsilon⁻¹ center
  close : fUv A g epsilon (D.aF center) patch
structure lKD
    (A : a4w) {g₀ : k5}
    (F : anL g₀) (epsilon t₀ : ℝ) where
  epsilon_pos : 0 < epsilon
  fNC : t₀ ∈ Set.Ico 0 F.base.lifetime
  fk6 : Set cZ
  compact : Qo fk6
  patches : ∀ x : cZ, x ∉ fk6 →
    ∃ N : ah5 epsilon⁻¹ x,
      ev1 A F.metric epsilon 0 1 (Set.Icc 0 t₀) N
structure cSS
    {g₀ : k5} (F : anL g₀) where
  radius : ℝ
  radius_pos : 0 < radius
  kappa : ℝ
  aqS : 0 < kappa
  bound : ∀ t ∈ Set.Ico 0 F.base.lifetime, ∀ p : cZ,
    ∀ r : ℝ, 0 < r → r ≤ radius → r ^ 2 ≤ t →
      (∀ s ∈ Set.Ioc (t - r ^ 2) t, ∀ q ∈ (F.metric t).ball p r,
        |(F.connection s).iQ q| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (kappa * r ^ 3) ≤
        m7 (F.metric t) ((F.metric t).ball p r)
noncomputable def lKG (g : RiemannianMetric 3 cZ)
    (U : Set cZ) (x y : cZ) : ℝ≥0∞ :=
  sInf {L | ∃ gamma : ℝ → cZ,
    Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Set.Icc (0 : ℝ) 1) ∧
      gamma 0 = x ∧ gamma 1 = y ∧ gamma '' Set.Icc (0 : ℝ) 1 ⊆ U ∧
        L = g.pathELength gamma 0 1}
structure bm4 (A : a4w)
    {g₀ : k5} (F : anL g₀)
    (t epsilon C : ℝ) (x : cZ) where
  agF : t ∈ Set.Ico 0 F.base.lifetime
  epsilon_pos : 0 < epsilon
  aiJ : epsilon < 1 / 2
  an2 : 0 < C
  carrier : Set cZ
  rO : IsOpen carrier
  gEC : cZ → cZ
  fUw : cZ → cZ
  pn2 : Set.range gEC = carrier
  pn3 : Function.LeftInverse fUw gEC
  pn4 : Set.LeftInvOn gEC fUw carrier
  pn5 : Qj (𝓡 3) (𝓡 3) ∞ gEC
  pn6 : Qg (𝓡 3) (𝓡 3) ∞ fUw carrier
  j9 : ev2 A (F.metric t) (F.connection t) epsilon
  eSd : j9.patch.carrier ⊆ carrier
  vQ : Set cZ
  dD9 : vQ = carrier \ j9.patch.carrier
  b6I : Qo vQ
  eu0 : x ∈ interior vQ
  bhE : cZ → cZ
  wEJ : Qg (𝓡 3) (𝓡 3) ∞ bhE (Metric.closedBall 0 1)
  wEK : Set.InjOn bhE (Metric.closedBall 0 1)
  wEL : ∀ p ∈ Metric.closedBall (0 : cZ) 1,
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) bhE p)
  fUx : bhE '' Metric.closedBall 0 1 = vQ
  wEM : bhE '' Metric.sphere 0 1 = frontier vQ
  tZ : ev2 A (F.metric t) (F.connection t) epsilon
  aEz : tZ.patch.carrier ⊆ carrier
  aa4 : frontier vQ = tZ.patch.fUu
  ahx : ∀ y ∈ carrier, 0 < (F.connection t).aF y
  aKj : ∀ y ∈ carrier, ∀ z ∈ carrier,
    (F.connection t).aF z < C * (F.connection t).aF y
  esQ : ∀ y ∈ carrier, ∀ z ∈ carrier,
    lKG (F.metric t) carrier y z <
      ENNReal.ofReal (C * aem (F.metric t) (F.connection t)
        carrier ^ (-1 / 2 : ℝ))
  aUB : m7 (F.metric t) carrier <
    ENNReal.ofReal (C * aem (F.metric t) (F.connection t)
      carrier ^ (-3 / 2 : ℝ))
  iqe : ∀ y ∈ interior vQ, ∃ r : ℝ, 0 < r ∧
    aem (F.metric t) (F.connection t) ((F.metric t).ball y r) =
      r⁻¹ ^ 2 ∧
    closure ((F.metric t).ball y r) ⊆ carrier ∧
    Qo (closure ((F.metric t).ball y r)) ∧
    ENNReal.ofReal (C⁻¹ * r ^ 3) <
      m7 (F.metric t) ((F.metric t).ball y r)
  aND : ∀ y ∈ carrier,
    aje (F.metric t) (F.connection t) y <
      C * (F.connection t).aF y ^ (3 / 2 : ℝ)
  jNC : ∀ y ∈ carrier,
    |(F.connection t).laplacian (F.connection t).aF y +
      2 * (F.connection t).z6 y| < C * (F.connection t).aF y ^ 2
structure a6W (A : a4w)
    {g₀ : k5} (F : anL g₀)
    (t epsilon : ℝ) (x : cZ) (I : Set ℝ) where
  agF : t ∈ Set.Ico 0 F.base.lifetime
  epsilon_pos : 0 < epsilon
  aiJ : epsilon < 1 / 2
  ahx : 0 < (F.connection t).aF x
  patch : ah5 epsilon⁻¹ x
  eTu : ∀ u ∈ I,
    t + u / (F.connection t).aF x ∈ Set.Ico 0 F.base.lifetime
  close : ev1 A F.metric epsilon t
    ((F.connection t).aF x) I patch
inductive c2u (A : a4w)
    {g₀ : k5} (F : anL g₀)
    (t : ℝ) (x : cZ) (epsilon C : ℝ) : Prop
  | cap (N : bm4 A F t epsilon C x)
  | jND
      (N : a6W A F t epsilon x
        (Set.Icc (-t * (F.connection t).aF x) 0))
      (ae8x : Disjoint N.patch.carrier
        {y | g₀.metric.edist 0 y ≤ ENNReal.ofReal (g₀.s9.radius + 4)})
  | jNE
      (N : a6W A F t epsilon x (Set.Ioc (-(1 + epsilon)) 0))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace aCh
variable {E F : Type*} [Qe E] [Qi ℝ E]
  [FiniteDimensional ℝ E] [Qe F] [Qi ℝ F]
noncomputable local instance : Qe (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qi ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem jNZ
    {ι : Type*} {l : Filter ι} {fseq : ι → E → F} {f : E → F} {U : Set E}
    (h : aCh fseq f l U) {x : E} (hx : x ∈ U) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ᶠ i in l, Ja ℝ ∞ (fseq i) W := by
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_between isCompact_singleton h.isOpen
    (singleton_subset_iff.mpr hx)
  refine ⟨interior K, isOpen_interior, hxK (mem_singleton x), ?_⟩
  filter_upwards [h.bMy K hK hKU] with i hi
  exact fun y hy => (hi y (interior_subset hy)).contDiffWithinAt
theorem comp [FiniteDimensional ℝ F]
    {fseq : ℕ → E → F} {f : E → F} {aa1 : ℕ → E → E} {g : E → E} {U V : Set E}
    (hf : aCh fseq f atTop U)
    (hg : aCh aa1 g atTop V) (hgU : MapsTo g V U) :
    aCh (fun n => fseq n ∘ aa1 n) (f ∘ g) atTop V := by
  obtain ⟨hlocal, nQ⟩ :=
    Poincare.Analysis.Calculus.jN0
      hf.isOpen hg.isOpen hf.smooth hg.smooth hgU
      (fun _ hx => hf.jNZ hx)
      (fun _ hx => hg.jNZ hx) hf.aX1 hg.aX1
  refine ⟨hg.isOpen, hf.smooth.comp hg.smooth hgU, ?_, nQ⟩
  intro K hK hKV
  exact Poincare.Analysis.Calculus.b6v hK hKV
    (fun x hx => let ⟨W, hW, hxW, _, hs⟩ := hlocal x hx; ⟨W, hW, hxW, hs⟩)
theorem lLo
    {apT : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    {aseq : ℕ → E → E} {a : E → E} {U V : Set E}
    (hB : aCh apT B atTop U)
    (ha : aCh aseq a atTop V) (haU : MapsTo a V U) :
    aCh
      (fun n x => (apT n (aseq n x)).bilinearComp
        (_root_.fderiv ℝ (aseq n) x) (_root_.fderiv ℝ (aseq n) x))
      (fun x => (B (a x)).bilinearComp (_root_.fderiv ℝ a x) (_root_.fderiv ℝ a x)) atTop V := by
  obtain ⟨hlocal, nQ⟩ :=
    Poincare.Analysis.Calculus.wG0
      hB.isOpen ha.isOpen hB.smooth ha.smooth haU
      (fun _ hx => hB.jNZ hx)
      (fun _ hx => ha.jNZ hx) hB.aX1 ha.aX1
  have hbase : Ja ℝ ∞ (fun x => B (a x)) V := hB.smooth.comp ha.smooth haU
  have hd : Ja ℝ ∞ (_root_.fderiv ℝ a) V :=
    ha.smooth.fderiv_of_isOpen ha.isOpen (by simp)
  have hsmooth : Ja ℝ ∞
      (fun x => (B (a x)).bilinearComp (_root_.fderiv ℝ a x) (_root_.fderiv ℝ a x)) V := by
    have hf : Qz ℝ ∞ (fun L : E →L[ℝ] E →L[ℝ] ℝ => L.flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).contDiff
    simpa only [ContinuousLinearMap.bilinearComp, Function.comp_def] using
      hf.comp_contDiffOn ((hf.comp_contDiffOn (hbase.clm_comp hd)).clm_comp hd)
  refine ⟨ha.isOpen, hsmooth, ?_, nQ⟩
  intro K hK hKV
  exact Poincare.Analysis.Calculus.b6v hK hKV
    (fun x hx => let ⟨W, hW, hxW, _, hs⟩ := hlocal x hx; ⟨W, hW, hxW, hs⟩)
end aCh
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
universe u
section wGw
variable {E P : Type*} [Qe E] [Qi ℝ E]
  [Qe P] [Qi ℝ P]
noncomputable def ebd (F : E → E) (z : E × (P →L[ℝ] E)) :
    E × (P →L[ℝ] E) := (F z.1, (fderiv ℝ F z.1).comp z.2)
noncomputable def dpL (γ : P × ℝ → E) (z : P × ℝ) : E × (P →L[ℝ] E) :=
  (γ z, fderiv ℝ (fun p => γ (p, z.2)) z.1)
theorem ContDiffAt.ebd {F : E → E} {z : E × (P →L[ℝ] E)}
    (hF : Qr ℝ ∞ F z.1) :
    Qr ℝ ∞ (ebd F) z :=
  (hF.comp z contDiffAt_fst).prodMk
    (((hF.fderiv_right (by simp)).comp z contDiffAt_fst).clm_comp contDiffAt_snd)
theorem ContDiffAt.dpL {γ : P × ℝ → E} {z : P × ℝ}
    (hγ : Qr ℝ ∞ γ z) : Qr ℝ ∞ (dpL γ) z := by
  have kL : Qr ℝ ∞
      (fun w => (γ w, (fderiv ℝ γ w).comp (ContinuousLinearMap.inl ℝ P ℝ))) z :=
    hγ.prodMk ((hγ.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const)
  have iJ : ∀ᶠ w in 𝓝 z, Jg ℝ γ w :=
    ((hγ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)).mono
      fun _ hw => hw.differentiableAt one_ne_zero
  apply kL.congr_of_eventuallyEq
  filter_upwards [iJ] with w hw
  refine Prod.ext rfl ?_
  have hinc : HasFDerivAt (fun q : P => (q, w.2)) (ContinuousLinearMap.inl ℝ P ℝ) w.1 :=
    (hasFDerivAt_id w.1).prodMk (hasFDerivAt_const w.2 w.1)
  exact (hw.hasFDerivAt.comp w.1 hinc).fderiv
theorem poS
    {F : E → E} {γ : P × ℝ → E} {p : P} {t : ℝ}
    (hγ : Qr ℝ ∞ γ (p, t))
    (azn : ∀ᶠ q in 𝓝 p, Qs (fun s => γ (q, s)) (F (γ (q, t))) t)
    (hF : Jg ℝ F (γ (p, t))) :
    Qs (fun s => dpL γ (p, s))
      (ebd F (dpL γ (p, t))) t := by
  let J : ℝ → P →L[ℝ] E := fun s => fderiv ℝ (fun q => γ (q, s)) p
  have hJs : Qr ℝ ∞ J t :=
    (hγ.dpL.comp t (contDiffAt_const.prodMk contDiffAt_id)).snd
  have hJ : HasDerivAt J (deriv J t) t := (hJs.differentiableAt (by simp)).hasDerivAt
  have hder : deriv J t = (fderiv ℝ F (γ (p, t))).comp (J t) := by
    ext v
    have heval := hJ.clm_apply (hasDerivAt_const t v)
    have adD := (lLi hγ azn hF v).snd
    have heq := heval.unique adD
    simpa only [ContinuousLinearMap.map_zero, add_zero, ebe,
      ContinuousLinearMap.comp_apply, J] using heq
  exact azn.self_of_nhds.prodMk (hJ.congr_deriv hder)
end wGw
theorem aCh.ebd
    {E P : Type u} [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    [Qe P] [Qi ℝ P] [FiniteDimensional ℝ P]
    {ι : Type*} {l : Filter ι} {aeN : ι → E → E} {F : E → E}
    (h : aCh aeN F l univ) :
    aCh (fun i => ebd (P := P) (aeN i))
      (ebd F) l univ := by
  let X := E × (P →L[ℝ] E)
  let L := ContinuousLinearMap.fst ℝ E (P →L[ℝ] E)
  have hpair : aCh
      (fun i (z : X) => (aeN i z.1, _root_.fderiv ℝ (aeN i) z.1))
      (fun z : X => (F z.1, _root_.fderiv ℝ F z.1)) l univ := by
    simpa only [preimage_univ, Function.comp_def, X, L, ContinuousLinearMap.coe_fst'] using
      (h.prodMk h.fderiv).comp_continuousLinearMap L
  have hlin : aCh
      (fun _ : ι => (Prod.snd : X → P →L[ℝ] E)) Prod.snd l univ :=
    aCh.constant isOpen_univ contDiff_snd.contDiffOn
  let H (z : (E × (E →L[ℝ] E)) × (P →L[ℝ] E)) : X := (z.1.1, z.1.2.comp z.2)
  have hH : Qz ℝ ∞ H := by
    exact (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).clm_comp contDiff_snd)
  exact (hpair.prodMk hlin).ev6 isOpen_univ hH.contDiffOn (fun _ _ => mem_univ _)
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.rH
variable {E V : Type*} [Qe E] [Qi ℝ E]
  [FiniteDimensional ℝ E] [Qe V] [Qi ℝ V]
  [FiniteDimensional ℝ V]
theorem wML
    {U : ℕ → Set E} (hU : ∀ i, IsOpen (U i)) (f : ℕ → E → V)
    (hsmooth : ∀ i, ∀ᶠ k in atTop, Ja ℝ ∞ (f k) (U i))
    (hbound : ∀ i K, Qo K → K ⊆ U i → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (f k) x‖ ≤ B) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ b : ℕ → E → V,
      ∀ i, aCh (fun k => f (sigma k)) (b i) atTop (U i) := by
  classical
  let patched (i k : ℕ) : E → V :=
    if Ja ℝ ∞ (f k) (U i) then f k else fun _ => 0
  have wNe (i k : ℕ) : Ja ℝ ∞ (patched i k) (U i) := by
    dsimp only [patched]
    split_ifs with h
    · exact h
    · exact contDiffOn_const
  have heq (i : ℕ) : ∀ᶠ k in atTop, patched i k = f k := by
    filter_upwards [hsmooth i] with k hk
    exact if_pos hk
  have wNf (i : ℕ) (K : Set E) (hK : Qo K) (hKU : K ⊆ U i)
      (m : ℕ) : ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (patched i k) x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hbound i K hK hKU m
    refine ⟨B, ?_⟩
    filter_upwards [heq i, hB] with k hk hBk
    simpa only [hk] using hBk
  obtain ⟨sigma, oO, b, hb, nQ⟩ :=
    Poincare.Analysis.Calculus.dPG
      (E := fun _ => E) (F := fun _ => V) hU patched wNe wNf
  refine ⟨sigma, oO, b, fun i => ⟨hU i, hb i, ?_, ?_⟩⟩
  · intro K _hK hKU
    filter_upwards [oO.tendsto_atTop.eventually (hsmooth i)] with k hk
    exact fun x hx => hk.contDiffAt ((hU i).mem_nhds (hKU hx))
  · intro m K hK hKU
    apply (nQ i m K hK hKU).congr
    filter_upwards [oO.tendsto_atTop.eventually (heq i)] with k hk
    exact fun x _ => congrArg (fun g => iteratedFDeriv ℝ m g x) hk
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem wMJ
    {f : ℕ → E → V} {b c : E → V} {U W : Set E}
    (hb : aCh f b atTop U)
    (hc : aCh f c atTop W) : EqOn b c (U ∩ W) := by
  intro x hx
  exact tendsto_nhds_unique
    ((hb.fln isCompact_singleton (singleton_subset_iff.mpr hx.1)).tendsto_at
      (mem_singleton x))
    ((hc.fln isCompact_singleton (singleton_subset_iff.mpr hx.2)).tendsto_at
      (mem_singleton x))
end PoincareMT.rH
end
section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {γ : ℝ → M}
theorem meU
    (g : RiemannianMetric n M) {f : M → ℝ} {U : Set M}
    (hf : Ql f U) {C : ℝ}
    (hsupport : ∀ q ∈ U, ∃ B : M → ℝ,
      Qk (𝓡 n) (𝓘(ℝ, ℝ)) B q ∧ B q = f q ∧
        (∀ᶠ x in 𝓝 q, f x ≤ B x) ∧ ∀ v : Qb (𝓡 n) q,
          |mvfderiv (𝓡 n) B q v| ≤ C * g.cV q v)
    (hγ : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ) {a b : ℝ} (hab : a ≤ b)
    (hγU : MapsTo γ (Icc a b) U) :
    f (γ b) - f (γ a) ≤ C * ∫ t in a..b, g.cV (γ t) (jV γ t) := by
  have h := meT (f := f ∘ γ)
    (h := fun t ↦ C * g.cV (γ t) (jV γ t)) hab
    (hf.comp hγ.continuous.continuousOn hγU)
    (continuous_const.mul (iC0 g hγ)) (fun t ht ↦ ?_)
  · simpa only [Function.comp_apply, intervalIntegral.integral_const_mul] using h
  obtain ⟨B, hB, ayF, hdom, hbound⟩ := hsupport (γ t) (hγU (Ico_subset_Icc_self ht))
  refine ⟨B ∘ γ, mvfderiv (𝓡 n) B (γ t) (jV γ t),
    meV hB (hγ.mdifferentiable one_ne_zero t), ayF,
    hγ.continuous.continuousAt hdom, ?_⟩
  exact (le_abs_self _).trans (hbound _)
theorem iC1
    (g : RiemannianMetric n M) {f : M → ℝ} {U : Set M}
    (hf : Ql f U) {C : ℝ} (hC : 0 ≤ C)
    (hsupport : ∀ q ∈ U, ∃ B : M → ℝ,
      Qk (𝓡 n) (𝓘(ℝ, ℝ)) B q ∧ B q = f q ∧
        (∀ᶠ x in 𝓝 q, f x ≤ B x) ∧ ∀ v : Qb (𝓡 n) q,
          |mvfderiv (𝓡 n) B q v| ≤ C * g.cV q v)
    (hγ : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ) {a b : ℝ} (hab : a ≤ b)
    (hγU : MapsTo γ (Icc a b) U) :
    ENNReal.ofReal (f (γ b) - f (γ a)) ≤ ENNReal.ofReal C * g.pathELength γ a b := by
  have h := ENNReal.ofReal_le_ofReal
    (meU g hf hsupport hγ hab hγU)
  rwa [ENNReal.ofReal_mul hC, ← meW g hγ hab] at h
theorem meX (g : RiemannianMetric n M)
    (hγ : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ) :
    g.pathELength (γ ∘ fun t : ℝ ↦ 1 - t) 0 1 = g.pathELength γ 0 1 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  delta RiemannianMetric.pathELength
  simpa only [sub_self, sub_zero] using
    (Manifold.pathELength_comp_of_antitoneOn (I := 𝓡 n) (M := M) (γ := γ)
      (f := fun t : ℝ ↦ 1 - t) zero_le_one
      (fun _ _ _ _ h ↦ sub_le_sub_left h 1)
      ((differentiable_const (1 : ℝ)).sub differentiable_id).differentiableOn
      (hγ.mdifferentiable one_ne_zero).mdifferentiableOn)
theorem meY
    (g : RiemannianMetric n M) {f : M → ℝ} {U : Set M}
    (hf : Ql f U) {C : ℝ} (hC : 0 ≤ C)
    (hsupport : ∀ q ∈ U, ∃ B : M → ℝ,
      Qk (𝓡 n) (𝓘(ℝ, ℝ)) B q ∧ B q = f q ∧
        (∀ᶠ x in 𝓝 q, f x ≤ B x) ∧ ∀ v : Qb (𝓡 n) q,
          |mvfderiv (𝓡 n) B q v| ≤ C * g.cV q v)
    (hγ : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ)
    (hγU : MapsTo γ (Icc 0 1) U) :
    edist (f (γ 0)) (f (γ 1)) ≤ ENNReal.ofReal C * g.pathELength γ 0 1 := by
  have yI := iC1 g hf hC hsupport hγ
    zero_le_one hγU
  have ano : Qj (𝓘(ℝ, ℝ)) (𝓡 n) 1 (γ ∘ fun t : ℝ ↦ 1 - t) :=
    hγ.comp ((contMDiff_const.sub contMDiff_id) :
      Qj (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) 1 (fun t : ℝ ↦ 1 - t))
  have meZ : MapsTo (γ ∘ fun t : ℝ ↦ 1 - t) (Icc 0 1) U := by
    intro t ht
    apply hγU
    constructor <;> linarith [ht.1, ht.2]
  have wL := iC1 g hf hC hsupport ano
    zero_le_one meZ
  rw [meX g hγ] at wL
  simp only [Function.comp_apply, sub_self, sub_zero] at wL
  rw [edist_dist, Real.dist_eq, abs_eq_max_neg, ENNReal.ofReal_max, neg_sub]
  exact max_le wL yI
end PoincareMT.ahq.Measure
end
section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT
theorem tsj
    {X Y : Type*} [Qc X] [SecondCountableTopology X]
    [Qm X] [Qu X] {f : X → Y} {U : Set X}
    (hU : Qq U)
    (hlocal : ∀ x ∈ U, ∃ V ∈ 𝓝 x, InjOn f V) :
    ∃ P : ℕ → Set X, (∀ i, Qq (P i)) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      (⋃ i, P i) = U ∧ (∀ i, InjOn f (P i)) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp, by simp [Pairwise], by simp, by simp⟩
  let : Nonempty U := hne.to_subtype
  have hopen (x : U) : ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧ InjOn f V := by
    obtain ⟨W, hW, hi⟩ := hlocal x x.property
    obtain ⟨V, hVW, hVo, hxV⟩ := mem_nhds_iff.mp hW
    exact ⟨V, hVo, hxV, hi.mono hVW⟩
  choose V hVo hxV hVi using hopen
  obtain ⟨a, ha⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover
    V hVo (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let W : ℕ → Set X := fun i => V (a i) ∩ U
  have hWm (i : ℕ) : Qq (W i) := (hVo _).measurableSet.inter hU
  refine ⟨disjointed W, MeasurableSet.disjointed hWm, disjoint_disjointed W, ?_, ?_⟩
  · rw [iUnion_disjointed]
    apply Subset.antisymm
    · exact iUnion_subset fun _ => inter_subset_right
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (ha hx)
      exact mem_iUnion.mpr ⟨i, hi, hx⟩
  · intro i
    exact (hVi (a i)).mono ((disjointed_le W i).trans inter_subset_left)
theorem tsk
    {X Y : Type*} {f : X → Y} {U : Set X} (P : ℕ → Set X)
    (hcover : U ⊆ ⋃ i, P i) (hinj : ∀ i, InjOn f (P i))
    {k : ℕ} {q : Y} (y : Fin k → X) (hy : Injective y)
    (hfy : ∀ m, y m ∈ U ∧ f (y m) = q) :
    (k : ℝ≥0∞) ≤ ∑' i, (f '' P i).indicator (fun _ => (1 : ℝ≥0∞)) q := by
  classical
  have aqP : ∀ m, ∃ i, y m ∈ P i := fun m =>
    mem_iUnion.mp (hcover (hfy m).1)
  choose j hj using aqP
  have hji : Injective j := by
    intro a b hab
    apply hy
    exact hinj (j a) (hj a) (hab ▸ hj b) ((hfy a).2.trans (hfy b).2.symm)
  have hm : ∀ m, (f '' P (j m)).indicator (fun _ => (1 : ℝ≥0∞)) q = 1 := by
    intro m
    rw [indicator_of_mem (show q ∈ f '' P (j m) from ⟨y m, hj m, (hfy m).2⟩)]
  calc
    (k : ℝ≥0∞) = ∑' m : Fin k,
        (f '' P (j m)).indicator (fun _ => (1 : ℝ≥0∞)) q := by
      simp only [hm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    _ ≤ ∑' i, (f '' P i).indicator (fun _ => (1 : ℝ≥0∞)) q :=
      ENNReal.tsum_comp_le_tsum_of_injective hji _
theorem tsl
    {X Y : Type*} [Qm Y] (ν : Measure Y)
    {f : X → Y} {U : Set X} {S : Set Y} (hS : Qq S)
    (P : ℕ → Set X) (hcover : U ⊆ ⋃ i, P i)
    (hinj : ∀ i, InjOn f (P i)) (himage : ∀ i, Qq (f '' P i))
    {k : ℕ} (aHl : ∀ q ∈ S, ∃ y : Fin k → X,
      Injective y ∧ ∀ m, y m ∈ U ∧ f (y m) = q) :
    (k : ℝ≥0∞) * ν S ≤ ∑' i, ν (f '' P i) := by
  classical
  calc
    (k : ℝ≥0∞) * ν S = ∫⁻ q, S.indicator (fun _ => (k : ℝ≥0∞)) q ∂ν :=
      (lintegral_indicator_const hS _).symm
    _ ≤ ∫⁻ q, ∑' i, (f '' P i).indicator (fun _ => (1 : ℝ≥0∞)) q ∂ν := by
      apply lintegral_mono
      intro q
      by_cases hq : q ∈ S
      · rw [indicator_of_mem hq]
        obtain ⟨y, hy, hfy⟩ := aHl q hq
        exact tsk P hcover hinj y hy hfy
      · rw [indicator_of_notMem hq]
        exact zero_le
    _ = ∑' i, ∫⁻ q, (f '' P i).indicator (fun _ => (1 : ℝ≥0∞)) q ∂ν :=
      lintegral_tsum (fun i => (measurable_const.indicator (himage i)).aemeasurable)
    _ = ∑' i, ν (f '' P i) := by
      apply tsum_congr
      intro i
      simp only [lintegral_indicator_const (himage i), one_mul]
namespace RiemannianMetric
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qm M] [Qu M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem tsm
    (g : RiemannianMetric n M)
    {e : Qa ℝ (Fin n) → M}
    {U : Set (Qa ℝ (Fin n))} {S : Set M}
    (hU : Qq U) (hS : Qq S)
    (he : ∀ x ∈ U, Qk (𝓡 n) (𝓡 n) e x)
    (hlocal : ∀ x ∈ U, ∃ V ∈ 𝓝 x, InjOn e V)
    {k : ℕ} (aHl : ∀ q ∈ S, ∃ y : Fin k → Qa ℝ (Fin n),
      Injective y ∧ ∀ m, y m ∈ U ∧ e (y m) = q) :
    (k : ℝ≥0∞) * g.e6 S ≤
      ∫⁻ x in U, ENNReal.ofReal (g.zR e x) := by
  obtain ⟨P, hP, hdisj, hcover, hinj⟩ := tsj hU hlocal
  have hPU (i : ℕ) : P i ⊆ U := by
    rw [← hcover]
    exact subset_iUnion P i
  have himage (i : ℕ) : Qq (e '' P i) :=
    (hP i).image_of_continuousOn_injOn
      (fun x hx => (he x (hPU i hx)).continuousAt.continuousWithinAt) (hinj i)
  calc
    (k : ℝ≥0∞) * g.e6 S ≤ ∑' i, g.e6 (e '' P i) :=
      tsl _ hS P hcover.ge hinj himage aHl
    _ = ∑' i, ∫⁻ x in P i, ENNReal.ofReal (g.zR e x) := by
      exact tsum_congr fun i =>
        g.gqn
          (hP i) (fun x hx => he x (hPU i hx)) (hinj i)
    _ = ∫⁻ x in U, ENNReal.ofReal (g.zR e x) := by
      rw [← lintegral_iUnion hP hdisj, hcover]
theorem trD
    (g : RiemannianMetric n M)
    {e : Qa ℝ (Fin n) → M}
    {U : Set (Qa ℝ (Fin n))} {S : Set M} {C : ℝ}
    (hU : Qq U) (hS : Qq S)
    (he : ∀ x ∈ U, Qk (𝓡 n) (𝓡 n) e x)
    (hlocal : ∀ x ∈ U, ∃ V ∈ 𝓝 x, InjOn e V)
    (hC : ∀ x ∈ U, g.zR e x ≤ C)
    {k : ℕ} (aHl : ∀ q ∈ S, ∃ y : Fin k → Qa ℝ (Fin n),
      Injective y ∧ ∀ m, y m ∈ U ∧ e (y m) = q) :
    (k : ℝ≥0∞) * g.e6 S ≤ ENNReal.ofReal C * volume U := by
  refine (g.tsm
    hU hS he hlocal aHl).trans ?_
  calc
    (∫⁻ x in U, ENNReal.ofReal (g.zR e x)) ≤
        ∫⁻ _ in U, ENNReal.ofReal C :=
      setLIntegral_mono' hU fun x hx => ENNReal.ofReal_le_ofReal (hC x hx)
    _ = ENNReal.ofReal C * volume U := by simp
end RiemannianMetric
end PoincareMT
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qm M] [Qu M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem gqt (n : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : Qa ℝ (Fin n)) r) =
      ENNReal.ofReal (axf n * r ^ n) := by
  rw [Measure.addHaar_ball_of_pos volume _ hr]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [ENNReal.ofReal_mul (cF1 n),
    axf, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  exact mul_comm _ _
theorem obv
    (g : RiemannianMetric n M) (p : M) :
    Tendsto (fun r : ℝ => g.e6 (g.ball p r) /
      ENNReal.ofReal (axf n * r ^ n))
      (𝓝[>] 0) (𝓝 1) := by
  have h := Poincare.aCt.tuS
    (a := fun r : ℝ => g.e6 (g.ball p r))
    (b := fun r : ℝ => volume (Metric.ball (0 : Qa ℝ (Fin n)) r))
    (l := 𝓝[>] 0) (2 * n) ?_ (fun K hK => g.kT8 p hK)
  · apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [gqt n hr]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨(Metric.measure_ball_pos volume _ hr).ne', measure_ball_lt_top.ne⟩
theorem tuW
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun r : ℝ => g.e6 (g.ball p r) /
      ENNReal.ofReal (akE n κ r)) (𝓝[>] 0) (𝓝 1) := by
  have oq : Tendsto (fun r : ℝ => ENNReal.ofReal (akE n κ r) /
      ENNReal.ofReal (axf n * r ^ n)) (𝓝[>] 0) (𝓝 1) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tuF hn hκ)
    simp only [ENNReal.ofReal_one] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ENNReal.ofReal_div_of_pos
      (mul_pos (bzK n) (pow_pos hr n))
  have h := ENNReal.Tendsto.div (g.obv p)
    (Or.inl (by norm_num : (1 : ℝ≥0∞) ≠ 0)) oq
    (Or.inl (by norm_num : (1 : ℝ≥0∞) ≠ ⊤))
  simp only [ENNReal.div_self (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hb0 : ENNReal.ofReal (axf n * r ^ n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr
      (mul_pos (bzK n) (pow_pos hr n))).ne'
  simpa only [div_eq_mul_inv] using
    ENNReal.mul_div_mul_right (g.e6 (g.ball p r))
      (ENNReal.ofReal (akE n κ r))
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.mpr hb0)
end PoincareMT.RiemannianMetric
end
section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology Manifold ContDiff Bundle
namespace Poincare.aCt
variable {n : ℕ} {E : Type*} [Qe E] [Qi ℝ E]
  [FiniteDimensional ℝ E] [Qm E] [Qu E]
def aVz (S : Set E) (R : ℝ) : Set E :=
  S ∩ ({v | v ≠ 0} ∩ ⋂ q : ℚ,
    {v | ¬ (1 < (q : ℝ) ∧ (q : ℝ) * ‖v‖ < R ∧ (q : ℝ) • v ∈ S)})
theorem hL7 {S : Set E} {R : ℝ}
    (hS : Qq S) :
    Qq (aVz S R) := by
  rw [aVz]
  refine hS.inter ((measurableSet_singleton (0 : E)).compl.inter ?_)
  apply MeasurableSet.iInter
  intro q
  apply MeasurableSet.compl
  have hq : Qq {v : E | (1 : ℝ) < (q : ℝ)} :=
    measurableSet_lt measurable_const measurable_const
  have hnorm : Qq {v : E | (q : ℝ) * ‖v‖ < R} :=
    measurableSet_lt (measurable_const.mul measurable_norm) measurable_const
  have hsmul : Qq {v : E | (q : ℝ) • v ∈ S} :=
    hS.preimage (measurable_const_smul (q : ℝ))
  exact hq.inter (hnorm.inter hsmul)
theorem tvA {S : Set E} {R : ℝ} :
    aVz S R ⊆ S := by
  intro v hv
  exact hv.1
theorem tvB {S : Set E} {R : ℝ} :
    (0 : E) ∉ aVz S R := by
  intro h
  exact h.2.1 rfl
theorem tvC {S : Set E} {R : ℝ}
    (hS : S ⊆ Metric.ball (0 : E) R)
    (ab8 : ∀ v ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a • v ∈ S) :
    obI (aVz S R) := by
  intro u hu r₁ r₂ hr₁ hr₂ h₁ h₂
  have hcontra : ∀ {a b : ℝ}, 0 < a → 0 < b → a < b →
      a • u ∈ aVz S R → b • u ∈ aVz S R → False := by
    intro a b ha hb hab haT hbT
    obtain ⟨q, hq1, hqr⟩ := exists_rat_btwn (show (1 : ℝ) < b / a by
      exact (lt_div_iff₀ ha).2 (by simpa using hab))
    have hqpos : 0 ≤ (q : ℝ) := by linarith
    have tvD : (q : ℝ) * a < b := by
      exact (lt_div_iff₀ ha).1 (by simpa using hqr)
    have hbR : b < R := by
      have := mem_ball_zero_iff.mp (hS hbT.1)
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hb, mem_sphere_zero_iff_norm.mp hu]
        using this
    have hqR : (q : ℝ) * ‖a • u‖ < R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha,
        mem_sphere_zero_iff_norm.mp hu]
      simpa using tvD.trans hbR
    have jg : (q : ℝ) • (a • u) =
        ((q : ℝ) * a / b) • (b • u) := by
      rw [smul_smul, smul_smul]
      congr 1
      field_simp
    have eph : 0 ≤ (q : ℝ) * a / b :=
      div_nonneg (mul_nonneg hqpos ha.le) hb.le
    have jnR : (q : ℝ) * a / b ≤ 1 := by
      exact (div_le_one hb).2 (by linarith)
    have hqmem : (q : ℝ) • (a • u) ∈ S := by
      rw [jg]
      exact ab8 (b • u) hbT.1 _ eph jnR
    exact (Set.mem_iInter.mp haT.2.2 q) ⟨hq1, hqR, hqmem⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcontra hr₁ hr₂ hlt h₁ h₂
  · exact hcontra hr₂ hr₁ hgt h₂ h₁
theorem tvE
    {S : Set E} {R : ℝ} (μ : Measure E) [μ.IsAddHaarMeasure]
    (hS : Qq S)
    (bER : S ⊆ Metric.ball (0 : E) R)
    (ab8 : ∀ v ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a • v ∈ S) :
    μ (aVz S R) = 0 := by
  apply tvF μ
    (hL7 hS)
    tvB
    (tvC bER ab8)
def aC2 (d : E → ℝ≥0∞) (R : ℝ) : Set E :=
  Metric.ball (0 : E) R ∩ {v | d v = ENNReal.ofReal ‖v‖}
theorem hL6
    {d : E → ℝ≥0∞} {R : ℝ}
    (hd : Ql d (Metric.ball (0 : E) R)) :
    Qq (aC2 d R) := by
  classical
  let U : Set E := Metric.ball (0 : E) R
  let d' : E → ℝ≥0∞ := U.piecewise d 0
  have hd' : Measurable d' := by
    apply ContinuousOn.measurable_piecewise hd
    exact continuousOn_const
    exact Metric.isOpen_ball.measurableSet
  have hn : Measurable (fun v : E => ENNReal.ofReal ‖v‖) :=
    ENNReal.continuous_ofReal.measurable.comp measurable_norm
  have heq : Qq {v : E | d' v = ENNReal.ofReal ‖v‖} :=
    measurableSet_eq_fun hd' hn
  have cra : aC2 d R = U ∩ {v | d' v = ENNReal.ofReal ‖v‖} := by
    ext v
    by_cases hv : v ∈ U <;> simp [aC2, U, d', hv]
  rw [cra]
  exact Metric.isOpen_ball.measurableSet.inter heq
theorem tvG
    {M : Type*} [Qc M] [Qm M] [Qu M]
    [T3Space M] [Qd (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M)
    {R : ℝ}
    (e : Qa ℝ (Fin n) → M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    {S : Set (Qa ℝ (Fin n))}
    (hS : Qq S)
    (bER : S ⊆ Metric.ball (0 : Qa ℝ (Fin n)) R)
    (ab8 : ∀ v ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a • v ∈ S) :
    g.e6 (e '' aVz S R) = 0 := by
  apply g.obJ
    (fun x hx =>
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds
        (bER (tvA hx)))).mdifferentiableAt (by simp))
  exact tvE (volume : Measure (Qa ℝ (Fin n)))
    hS bER ab8
end Poincare.aCt
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qm M] [Qu M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
omit [Qm M] [Qu M] [T3Space M] in
theorem hIw
    (g : RiemannianMetric n M) {f : Qa ℝ (Fin n) → M}
    {x : Qa ℝ (Fin n)} (hf : Qh (𝓡 n) (𝓡 n) ∞ f x) :
    ContinuousAt (g.zR f) x := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hG : ContinuousAt (fun y => Matrix.of (fun i j : Fin n => g.inner (f y)
      (mfderiv (𝓡 n) (𝓡 n) f y (b i)) (mfderiv (𝓡 n) (𝓡 n) f y (b j)))) x := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (g.faQ hf (b i) (b j)).continuousAt
  exact Real.continuous_sqrt.continuousAt.comp
    (continuous_id.matrix_det.continuousAt.comp hG)
omit [Qm M] [Qu M] [T3Space M] in
theorem oby
    (g : RiemannianMetric n M) {f : Qa ℝ (Fin n) → M}
    {U s : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hf : Qg (𝓡 n) (𝓡 n) ∞ f U)
    (hs : Qq s) (hsU : s ⊆ U) :
    Measurable (s.indicator (fun x => ENNReal.ofReal (g.zR f x))) := by
  classical
  let ρ : Qa ℝ (Fin n) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (g.zR f x)
  have hρ : Ql ρ U := fun x hx =>
    (ENNReal.continuous_ofReal.continuousAt.comp
      (g.hIw
        (hf.contMDiffAt (hU.mem_nhds hx)))).continuousWithinAt
  have hm : Measurable (U.piecewise ρ 0) :=
    ContinuousOn.measurable_piecewise hρ continuousOn_const hU.measurableSet
  convert hm.indicator hs using 1
  ext x
  by_cases hx : x ∈ s
  · simp only [indicator_of_mem hx, piecewise_eq_of_mem _ _ _ (hsU hx)]
    rfl
  · simp only [indicator_of_notMem hx]
theorem tvJ
    (g : RiemannianMetric n M) (hn : 1 ≤ n)
    {f : Qa ℝ (Fin n) → M}
    {U s : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hf : Qg (𝓡 n) (𝓡 n) ∞ f U)
    (hs : Qq s) (hsU : s ⊆ U) (hinj : InjOn f s) (r : ℝ) :
    g.e6 (f '' (s ∩ Metric.ball 0 r)) =
      ∫⁻ θ : Metric.sphere (0 : Qa ℝ (Fin n)) 1,
        (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (n - 1)) *
          s.indicator (fun x => ENNReal.ofReal (g.zR f x))
            (t • (θ : Qa ℝ (Fin n)))) ∂volume.toSphere := by
  have : NeZero n := ⟨by omega⟩
  rw [g.gqn
    (hs.inter Metric.isOpen_ball.measurableSet)
    (fun x hx => (hf.contMDiffAt (hU.mem_nhds (hsU hx.1))).mdifferentiableAt (by simp))
    (hinj.mono inter_subset_left)]
  have aA8 := Poincare.aCt.tvx
    (volume : Measure (Qa ℝ (Fin n)))
    (g.oby hU hf hs hsU) r
  rw [lintegral_indicator hs, Measure.restrict_restrict hs] at aA8
  simpa only [finrank_euclideanSpace_fin] using aA8
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Filter
open scoped Topology BigOperators
namespace PoincareMT.RiemannianMetric
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem obC
    {J : ℝ → Matrix ι ι ℝ} {V : Matrix ι ι ℝ} {m t : ℝ}
    (hJ : ∀ i j, Qs (fun s => J s i j) (V i j) t)
    (hne : (J t).det ≠ 0) :
    Qs (fun s => |(J s).det| ^ (1 / m))
      ((V * (J t)⁻¹).trace / m * |(J t).det| ^ (1 / m)) t := by
  have hd := Poincare.Matrix.obD J V t hJ hne.isUnit
  rw [Matrix.trace_mul_comm] at hd
  have ha : Qs (fun s => |(J s).det|)
      (|(J t).det| * (V * (J t)⁻¹).trace) t := by
    convert! (hasDerivAt_abs hne).comp t hd using 1
    obtain hn | hp := hne.lt_or_gt
    · simp [hn, abs_of_neg hn]
    · simp [hp, abs_of_pos hp]
  have hp : 0 < |(J t).det| := abs_pos.mpr hne
  have heq : (|(J t).det| * (V * (J t)⁻¹).trace) * (1 / m) *
      |(J t).det| ^ (1 / m - 1) =
      (V * (J t)⁻¹).trace / m * |(J t).det| ^ (1 / m) := by
    rw [Real.rpow_sub hp, Real.rpow_one]
    field_simp
  exact heq ▸ ha.rpow_const (Or.inl hp.ne')
theorem tu8
    {J V : ℝ → Matrix ι ι ℝ} {m t h' : ℝ}
    (hJ : ∀ᶠ s in 𝓝 t, ∀ i j, Qs (fun u => J u i j) (V s i j) s)
    (hne : (J t).det ≠ 0)
    (hh : Qs (fun s => (V s * (J s)⁻¹).trace) h' t) :
    Qs (deriv (fun s => |(J s).det| ^ (1 / m)))
      ((h' / m + ((V t * (J t)⁻¹).trace / m) ^ 2) * |(J t).det| ^ (1 / m)) t := by
  have hJt := hJ.self_of_nhds
  have hd := obC (m := m) hJt hne
  have hc := (Poincare.Matrix.jnO
    (fun i j => (hJt i j).differentiableAt)).continuousAt
  have hp : ∀ᶠ s in 𝓝 t, (J s).det ≠ 0 := hc.eventually_ne hne
  have heq : deriv (fun s => |(J s).det| ^ (1 / m)) =ᶠ[𝓝 t]
      (fun s => (V s * (J s)⁻¹).trace / m * |(J s).det| ^ (1 / m)) := by
    filter_upwards [hJ, hp] with s hs hsp
    exact (obC hs hsp).deriv
  have he := ((hh.div_const m).mul hd).congr_of_eventuallyEq heq
  convert! he using 1
  ring
theorem tu9
    {J V : ℝ → Matrix ι ι ℝ} {K : Matrix ι ι ℝ} {κ t : ℝ}
    (hm : 0 < Fintype.card ι)
    (hJ : ∀ᶠ s in 𝓝 t, ∀ i j, Qs (fun u => J u i j) (V s i j) s)
    (hne : (J t).det ≠ 0)
    (hS : (V t * (J t)⁻¹).IsSymm)
    (hS' : ∀ i j, Qs (fun s => (V s * (J s)⁻¹) i j)
      ((-((V t * (J t)⁻¹) * (V t * (J t)⁻¹)) - K : Matrix ι ι ℝ) i j) t)
    (m5 : -(Fintype.card ι : ℝ) * κ ≤ K.trace) :
    deriv (deriv (fun s => |(J s).det| ^ (1 / (Fintype.card ι : ℝ)))) t ≤
      κ * |(J t).det| ^ (1 / (Fintype.card ι : ℝ)) := by
  have hh : Qs (fun s => (V s * (J s)⁻¹).trace)
      (-((V t * (J t)⁻¹) * (V t * (J t)⁻¹)) - K : Matrix ι ι ℝ).trace t := by
    have heq : (fun s => (V s * (J s)⁻¹).trace) =
        ∑ i, (fun s => (V s * (J s)⁻¹) i i) := by
      funext s
      simp only [Finset.sum_apply, Matrix.trace, Matrix.diag]
    rw [heq]
    exact HasDerivAt.sum (u := Finset.univ) (fun i _ => hS' i i)
  rw [(tu8 hJ hne hh).deriv]
  exact tuO (Nat.cast_pos.mpr hm)
    (Real.rpow_nonneg (abs_nonneg _) _)
    (tuN hm hS rfl m5) rfl
theorem tva
    {E : Type*} [Qe E] [Qw ℝ E] [Jc E]
    (b : Jf ι ℝ E)
    {J V K : ℝ → E →L[ℝ] E} {a t κ : ℝ}
    (hm : 0 < Fintype.card ι)
    (hJ : ∀ s ∈ Set.Icc 0 a, Qs J (V s) s)
    (hV : ∀ s ∈ Set.Icc 0 a, Qs V (-((K s).comp (J s))) s)
    (hK : ∀ s ∈ Set.Icc 0 a, LinearMap.IsSymmetric (K s).toLinearMap)
    (hzero : J 0 = 0) (ht : t ∈ Set.Ioo 0 a)
    (hinv : ∀ᶠ s in 𝓝 t, (J s).IsInvertible)
    (hne : (LinearMap.toMatrix b.toBasis b.toBasis (J t).toLinearMap).det ≠ 0)
    (m5 : -(Fintype.card ι : ℝ) * κ ≤
      (LinearMap.toMatrix b.toBasis b.toBasis (K t).toLinearMap).trace) :
    deriv (deriv (fun s =>
      |(LinearMap.toMatrix b.toBasis b.toBasis (J s).toLinearMap).det| ^
        (1 / (Fintype.card ι : ℝ)))) t ≤
      κ * |(LinearMap.toMatrix b.toBasis b.toBasis (J t).toLinearMap).det| ^
        (1 / (Fintype.card ι : ℝ)) := by
  have ht' : t ∈ Set.Icc 0 a := ⟨ht.1.le, ht.2.le⟩
  have hi := hinv.self_of_nhds
  apply tu9 hm (V := fun s =>
    LinearMap.toMatrix b.toBasis b.toBasis (V s).toLinearMap)
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact jnP b (hJ s ⟨hs.1.le, hs.2.le⟩)
  · exact hne
  · exact tvb b hJ hV hK hzero ht' hi
  · exact tvc b (hJ t ht') (hV t ht') hinv
  · exact m5
theorem obE
    {m : ℕ} {E : Type*} [Qe E] [Qw ℝ E] [Jc E]
    (b : Jf (Fin (m + 1)) ℝ E)
    {J V K : ℝ → E →L[ℝ] E} {a t κ : ℝ}
    (hm : 0 < m)
    (hJ : ∀ s ∈ Set.Icc 0 a, Qs J (V s) s)
    (hV : ∀ s ∈ Set.Icc 0 a, Qs V (-((K s).comp (J s))) s)
    (hK : ∀ s ∈ Set.Icc 0 a, LinearMap.IsSymmetric (K s).toLinearMap)
    (hrad : ∀ s ∈ Set.Icc 0 a, K s (b 0) = 0)
    (hzero : J 0 = 0) (ht : t ∈ Set.Ioo 0 a)
    (hne : ((LinearMap.toMatrix b.toBasis b.toBasis (J t).toLinearMap).submatrix
      Fin.succ Fin.succ).det ≠ 0)
    (m5 : -(m : ℝ) * κ ≤
      ((LinearMap.toMatrix b.toBasis b.toBasis (K t).toLinearMap).submatrix
        Fin.succ Fin.succ).trace) :
    deriv (deriv (fun s =>
      |((LinearMap.toMatrix b.toBasis b.toBasis (J s).toLinearMap).submatrix
        Fin.succ Fin.succ).det| ^ (1 / (m : ℝ)))) t ≤
      κ * |((LinearMap.toMatrix b.toBasis b.toBasis (J t).toLinearMap).submatrix
        Fin.succ Fin.succ).det| ^ (1 / (m : ℝ)) := by
  let c := EuclideanSpace.basisFun (Fin m) ℝ
  have ht' : t ∈ Set.Icc 0 a := ⟨ht.1.le, ht.2.le⟩
  have hJT (s : ℝ) (hs : s ∈ Set.Icc 0 a) := obF b (hJ s hs)
  have hVT (s : ℝ) (hs : s ∈ Set.Icc 0 a) :
      Qs (fun r => crY b (V r))
        (-((crY b (K s)).comp (crY b (J s)))) s := by
    simpa only [tvd, tve b _ _ (hrad s hs)] using
      obF b (hV s hs)
  have hd : ContinuousAt (fun s =>
      ((LinearMap.toMatrix b.toBasis b.toBasis (J s).toLinearMap).submatrix
        Fin.succ Fin.succ).det) t :=
    (Poincare.Matrix.jnO (G := fun s =>
      (LinearMap.toMatrix b.toBasis b.toBasis (J s).toLinearMap).submatrix Fin.succ Fin.succ)
      (fun i j => (jnP b (hJ t ht') i.succ j.succ).differentiableAt)).continuousAt
  have hi : ∀ᶠ s in 𝓝 t, (crY b (J s)).IsInvertible := by
    filter_upwards [hd.eventually_ne hne] with s hs
    apply tvf c.toBasis
    simpa only [c, toMatrix_transverseOperator] using hs
  simpa only [c, toMatrix_transverseOperator, Fintype.card_fin] using
    tva c
      (J := fun s => crY b (J s))
      (V := fun s => crY b (V s))
      (K := fun s => crY b (K s))
      (a := a) (t := t) (κ := κ) (by simpa using hm) hJT hVT
      (fun s hs => tvg b (K s) (hK s hs))
      (by simp [hzero]) ht hi (by simpa only [c, toMatrix_transverseOperator] using hne)
      (by simpa only [c, toMatrix_transverseOperator, Fintype.card_fin] using m5)
end PoincareMT.RiemannianMetric
end
end
section
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma kIE (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ v : Qb (𝓡 n) x,
      Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (FiberBundle.extend (Qa ℝ (Fin n)) v)) U := by
  let E := Qa ℝ (Fin n)
  let V := Qb (𝓡 n) (M := M)
  let e := trivializationAt E V x
  refine ⟨e.baseSet, e.open_baseSet,
    FiberBundle.mem_baseSet_trivializationAt E V x, ?_⟩
  intro v
  suffices h : Qg (𝓡 n) 𝓘(ℝ, E) ∞
      (fun y => (e ⟨y, FiberBundle.extend E v y⟩).2) e.baseSet by
    intro y hy
    rw [e.contMDiffWithinAt_section _ hy]
    exact h y hy
  let w : E := (e ⟨x, v⟩).2
  have h : Qg (𝓡 n) 𝓘(ℝ, E) ∞ (fun _ : M => w) e.baseSet :=
    contMDiffOn_const
  exact h.congr fun y hy => by
    change (e ⟨y, e.symm y w⟩).2 = w
    simpa using congrArg Prod.snd (e.apply_mk_symm hy w)
namespace aO
lemma aPr (D : aO g)
    {X Y : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x) :
    Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (D.aiR X Y)) x := by
  apply g.fDJ
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply bkb
  intro v
  let E := Qa ℝ (Fin n)
  let V := Qb (𝓡 n) (M := M)
  let e := trivializationAt E V x
  have hv : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y v) x := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
  have hZ := (e.contMDiffAt_symmL (IB := 𝓡 n) (n := ∞)
    (FiberBundle.mem_baseSet_trivializationAt E V x)).clm_bundle_apply hv
  have h := D.e9k hX hY hZ
  change Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
    (fun y => (ContinuousLinearMap.inCoordinates E V ℝ (fun _ : M => ℝ)
      x y x y (g.inner y (D.aiR X Y y))) v) x
  have he : trivializationAt ℝ (fun _ : M => ℝ) x = Bundle.Trivial.trivialization M ℝ := rfl
  simpa only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    he, Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply] using h
end PoincareMT.aO
end
section
noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology BigOperators
namespace Poincare.acI.Interior.Kernel
variable {V F : Type*}
  [Qe V] [Qw ℝ V] [FiniteDimensional ℝ V]
  [Qm V] [Qu V] [Nontrivial V]
  [Qe F] [Qi ℝ F]
private theorem jkj {f : ℝ → Qv V F}
    (hf : Qp f) (t : ℝ) (x : V) :
    Qp (fun s => aGC (t - s) (f s) x) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact hkZ
    (continuous_const.sub continuous_id).continuousAt hf.continuousAt x
theorem s3m {t : ℝ} (ht : 0 < t)
    (f q : ℝ → Qv V F) (hf : Qp f) (hq : Qp q)
    (x : V) :
    bu9 t (fun s => f s - q s) x = bu9 t f x - bu9 t q x := by
  simp only [goD ht, jkk]
  exact intervalIntegral.integral_sub
    ((jkj hf t x).intervalIntegrable 0 t)
    ((jkj hq t x).intervalIntegrable 0 t)
private theorem s3n {ι : Type*} (s : Finset ι) (t : ℝ)
    (f : ι → Qv V F) (x : V) :
    aGC t (∑ i ∈ s, f i) x = ∑ i ∈ s, aGC t (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aGC]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, n07, ih]
theorem s3o {ι : Type*} {t : ℝ} (ht : 0 < t) (s : Finset ι)
    (f : ι → ℝ → Qv V F) (hf : ∀ i ∈ s, Qp (f i))
    (x : V) :
    bu9 t (fun r => ∑ i ∈ s, f i r) x = ∑ i ∈ s, bu9 t (f i) x := by
  simp only [goD ht, s3n]
  exact intervalIntegral.integral_finsetSum
    (fun i hi => (jkj (hf i hi) t x).intervalIntegrable 0 t)
theorem s3p [Jc F] {G : Type*}
    [Qe G] [Qi ℝ G] [Jc G]
    {t : ℝ} (ht : 0 < t) (L : F →L[ℝ] G)
    (f : ℝ → Qv V F) (hf : Qp f) (x : V) :
    L (bu9 t f x) = bu9 t (fun s => L.compLeftContinuousBounded V (f s)) x := by
  simp only [goD ht]
  rw [← L.intervalIntegral_comp_comm
    ((jkj hf t x).intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro s _
  exact s3q L (t - s) (f s) x
end Poincare.acI.Interior.Kernel
namespace Poincare.acI.Interior
variable {V F : Type*}
  [Qe V] [Qw ℝ V] [FiniteDimensional ℝ V]
  [Qm V] [Qu V] [Nontrivial V]
  [Qe F] [Qi ℝ F] [Jc F]
omit [FiniteDimensional ℝ V] [Qm V] [Qu V] [Nontrivial V] [Jc F] in
theorem kPC {f : V × ℝ → F} (hf : Qz ℝ ∞ f) (v : V) :
    Qz ℝ ∞ (fun p => ajI f p v) :=
  (a5i hf).clm_apply contDiff_const
omit [FiniteDimensional ℝ V] [Qm V] [Qu V] [Nontrivial V] [Jc F] in
theorem kPD {f : V × ℝ → F}
    (hc : Qt f) (v : V) :
    Qt (fun p => ajI f p v) :=
  (bEQ hc).comp_left (g := fun L : V →L[ℝ] F => L v) (by simp)
theorem s3r {f : V × ℝ → F}
    (hf : Qz ℝ ∞ f) (hc : Qt f) {t : ℝ} (ht : 0 < t) (x v : V) :
    Kernel.bu9 t
      (a1r (fun p => ajI f p v)
        (kPC hf v).continuous
        (kPD hc v)) x =
      fderiv ℝ (Kernel.bu9 t (a1r f hf.continuous hc)) x v := by
  rw [(fFu hf hc ht x).fderiv]
  let L : (V →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  let du := a1r (ajI f) (a5i hf).continuous
    (bEQ hc)
  change _ = L (Kernel.bu9 t du x)
  rw [Kernel.s3p ht L du
    (goF (a5i hf) (bEQ hc))]
  congr 1
theorem s3s {ι : Type*} [Fintype ι]
    {w f : V × ℝ → F} (q : ι → V × ℝ → F) (e : ι → V)
    (hw : Qz ℝ ∞ w) (hwc : Qt w) (hzero : ∀ x, w (x, 0) = 0)
    (hf : Qz ℝ ∞ f) (hfc : Qt f)
    (hq : ∀ i, Qz ℝ ∞ (q i)) (hqc : ∀ i, Qt (q i))
    (hres : ∀ p, c8e w p = f p - ∑ i, ajI (q i) p (e i))
    {t : ℝ} (ht : 0 < t) (x : V) :
    w (x, t) = Kernel.bu9 t (a1r f hf.continuous hfc) x -
      ∑ i, fderiv ℝ (Kernel.bu9 t (a1r (q i) (hq i).continuous (hqc i))) x (e i) := by
  classical
  let P := a1r f hf.continuous hfc
  let Q := fun i => a1r (fun p => ajI (q i) p (e i))
    (kPC (hq i) (e i)).continuous
    (kPD (hqc i) (e i))
  have hQ (i) : Qp (Q i) :=
    goF (kPC (hq i) (e i))
      (kPD (hqc i) (e i))
  have hsource : a1r (c8e w) (goG hw).continuous
      (goH hwc) = fun s => P s - ∑ i, Q i s := by
    funext s
    ext y
    simpa only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.sum_apply,
      n08, P, Q] using hres (y, s)
  rw [← n09 hw hwc hzero ht x, hsource]
  rw [Kernel.s3m ht P (fun s => ∑ i, Q i s)
    (goF hf hfc) (continuous_finsetSum _ fun i _ => hQ i)]
  rw [Kernel.s3o ht Finset.univ Q (fun i _ => hQ i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact s3r (hq i) (hqc i) ht x (e i)
end Poincare.acI.Interior
end
end
section
noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology NNReal
namespace Poincare.acI.Interior.Kernel
variable {V F : Type*}
  [Qe V] [Qw ℝ V] [FiniteDimensional ℝ V]
  [Qm V] [Qu V] [Nontrivial V]
  [Qe F] [Qi ℝ F]
theorem s2R {t : ℝ} (ht : 0 < t) (v : V)
    (u : Qv V F) (x : V) :
    ‖hj8 t v u x‖ ≤ ‖v‖ * t⁻¹ * bEP V * ‖u‖ := by
  have hC2 := fbe (V := V)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [n0N ht]
  change ‖n0O t v w u x‖ ≤ _
  exact (s2S ht v w u x).trans_eq (by ring)
theorem s2T {t : ℝ} (ht : 0 < t) (v : V)
    (u : Qv V F) (x y : V) :
    ‖b4R t v u x - b4R t v u y‖ ≤
      (‖v‖ * t⁻¹ * bEP V * ‖u‖) * ‖x - y‖ := by
  exact (convex_univ : Convex ℝ (univ : Set V)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (n0P ht v u z).hasFDerivWithinAt)
    (fun z _ => s2R ht v u z) (mem_univ y) (mem_univ x)
theorem s2U {t : ℝ} (ht : 0 < t) (v : V)
    (u : Qv V F) (x y : V) :
    ‖b4R t v u x - b4R t v u y‖ ≤
      (2 * b0a V + bEP V) * ‖v‖ * ‖u‖ *
        crv t * Real.sqrt ‖x - y‖ := by
  let c := (2 * b0a V + bEP V) * ‖v‖ * ‖u‖
  let N := ‖b4R t v u x - b4R t v u y‖
  have hC1 := hj9 (V := V)
  have hC2 := fbe (V := V)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have goC : 0 ≤ dyf t := Real.rpow_nonneg ht.le _
  have n0Q : 0 ≤ crv t := Real.rpow_nonneg ht.le _
  have fO : N ≤ c * dyf t := by
    calc
      _ ≤ ‖b4R t v u x‖ + ‖b4R t v u y‖ := norm_sub_le _ _
      _ ≤ (‖v‖ * (afG t)⁻¹ * b0a V) * ‖u‖ +
          (‖v‖ * (afG t)⁻¹ * b0a V) * ‖u‖ :=
        add_le_add (kPv ht v u x) (kPv ht v u y)
      _ = (2 * b0a V) * ‖v‖ * ‖u‖ * dyf t := by
        rw [n0R ht]
        ring
      _ ≤ c * dyf t := by
        dsimp [c]
        gcongr
        exact le_add_of_nonneg_right hC2
  have kJ : N ≤ c * t⁻¹ * ‖x - y‖ := by
    calc
      _ ≤ (‖v‖ * t⁻¹ * bEP V * ‖u‖) * ‖x - y‖ :=
        s2T ht v u x y
      _ = bEP V * ‖v‖ * ‖u‖ * t⁻¹ * ‖x - y‖ := by ring
      _ ≤ c * t⁻¹ * ‖x - y‖ := by
        dsimp [c]
        gcongr
        exact le_add_of_nonneg_left (mul_nonneg (by norm_num) hC1)
  have jg : dyf t * t⁻¹ = crv t ^ 2 := by
    unfold dyf crv
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht, ← Real.rpow_mul_natCast ht.le]
    congr 1
    norm_num
  have hprod : N ^ 2 ≤ (c * dyf t) * (c * t⁻¹ * ‖x - y‖) := by
    simpa only [pow_two] using mul_le_mul fO kJ (norm_nonneg _) (mul_nonneg hc goC)
  have heq : (c * crv t * Real.sqrt ‖x - y‖) ^ 2 =
      (c * dyf t) * (c * t⁻¹ * ‖x - y‖) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _), ← jg]
    ring
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hc n0Q) (Real.sqrt_nonneg _))).mp (hprod.trans_eq heq.symm)
theorem s2V {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    (f : ℝ → Qv V F)
    (hf : ∀ s ∈ Icc (0 : ℝ) t, ‖f s‖ ≤ K)
    (v : V)
    (hmeas : ∀ x, AEStronglyMeasurable
      (fun s : ℝ => b4R (t - s) v (f s) x)
      (volume.restrict (uIoc (0 : ℝ) t))) (x y : V) :
    ‖hkX t v f x - hkX t v f y‖ ≤
      4 * (2 * b0a V + bEP V) * t ^ (1 / 4 : ℝ) *
        (K : ℝ) * ‖v‖ * Real.sqrt ‖x - y‖ := by
  let c := (2 * b0a V + bEP V) * ‖v‖ * (K : ℝ) * Real.sqrt ‖x - y‖
  have hx := n0S ht f hf v x (hmeas x)
  have hy := n0S ht f hf v y (hmeas y)
  have arJ : IntervalIntegrable (fun s => c * crv (t - s)) volume 0 t :=
    n0T.const_mul c
  unfold hkX
  rw [← intervalIntegral.integral_sub hx hy]
  calc
    _ ≤ ∫ s in (0 : ℝ)..t, ‖b4R (t - s) v (f s) x -
        b4R (t - s) v (f s) y‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.le
    _ ≤ ∫ s in (0 : ℝ)..t, c * crv (t - s) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht.le (hx.sub hy).norm arJ
      intro s hs
      have hpos : 0 < t - s := sub_pos.mpr hs.2
      have hC1 := hj9 (V := V)
      have hC2 := fbe (V := V)
      have hC : 0 ≤ 2 * b0a V + bEP V := by
        positivity
      have n0Q : 0 ≤ crv (t - s) := Real.rpow_nonneg hpos.le _
      calc
        _ ≤ (2 * b0a V + bEP V) * ‖v‖ * ‖f s‖ *
            crv (t - s) * Real.sqrt ‖x - y‖ :=
          s2U hpos v (f s) x y
        _ ≤ (2 * b0a V + bEP V) * ‖v‖ * (K : ℝ) *
            crv (t - s) * Real.sqrt ‖x - y‖ := by
          gcongr
          exact hf s ⟨hs.1.le, hs.2.le⟩
        _ = _ := by dsimp [c]; ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, s2W]
      dsimp [c]
      ring
end Poincare.acI.Interior.Kernel
namespace Poincare.acI.Interior
variable {V F : Type*}
  [Qe V] [Qw ℝ V] [FiniteDimensional ℝ V]
  [Qm V] [Qu V] [Nontrivial V]
  [Qe F] [Qi ℝ F]
theorem s2X {f : V × ℝ → F}
    (hf : Qz ℝ ∞ f) (hc : Qt f) {t : ℝ} (ht : 0 < t) (v x : V) :
    AEStronglyMeasurable
      (fun s : ℝ => Kernel.b4R (t - s) v (a1r f hf.continuous hc s) x)
      (volume.restrict (uIoc (0 : ℝ) t)) := by
  let du := a1r (ajI f) (a5i hf).continuous
    (bEQ hc)
  have hcont : Qp (fun s => Kernel.aGC (t - s) (du s) x v) :=
    (fFt (a5i hf)
      (bEQ hc) t x).clm_apply continuous_const
  apply hcont.aestronglyMeasurable.congr
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (s := uIoc (0 : ℝ) t) hne] with s hs hst
  rw [uIoc_of_le ht.le] at hs
  have hpos := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
  rw [← kPw hpos
    (a1r f hf.continuous hc s) (du s)
    (fun z => dkG (hf.differentiable (by simp)) z s) x,
    Kernel.kPx hpos]
theorem s2Y {f : V × ℝ → F}
    (hf : Qz ℝ ∞ f) (hc : Qt f) {t : ℝ} (ht : 0 < t) (x v : V) :
    fderiv ℝ (Kernel.bu9 t (a1r f hf.continuous hc)) x v =
      Kernel.hkX t v (a1r f hf.continuous hc) x := by
  let du := a1r (ajI f) (a5i hf).continuous
    (bEQ hc)
  have hcont : Qp (fun s => Kernel.aGC (t - s) (du s) x) :=
    fFt (a5i hf)
      (bEQ hc) t x
  rw [(fFu hf hc ht x).fderiv,
    goD ht]
  change (∫ s in (0 : ℝ)..t, Kernel.aGC (t - s) (du s) x) v = _
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable 0 t) v]
  unfold Kernel.hkX
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with s hst
  intro hs
  rw [uIoc_of_le ht.le] at hs
  have hpos := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
  rw [← kPw hpos
    (a1r f hf.continuous hc s) (du s)
    (fun z => dkG (hf.differentiable (by simp)) z s) x,
    Kernel.kPx hpos]
theorem s2Z {f : V × ℝ → F}
    (hf : Qz ℝ ∞ f) (hc : Qt f) {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    (hbound : ∀ s ∈ Icc (0 : ℝ) t, ∀ x, ‖f (x, s)‖ ≤ K) (x y : V) :
    ‖fderiv ℝ (Kernel.bu9 t (a1r f hf.continuous hc)) x -
      fderiv ℝ (Kernel.bu9 t (a1r f hf.continuous hc)) y‖ ≤
      4 * (2 * Kernel.b0a V + Kernel.bEP V) * t ^ (1 / 4 : ℝ) *
        (K : ℝ) * Real.sqrt ‖x - y‖ := by
  have hC1 := Kernel.hj9 (V := V)
  have hC2 := Kernel.fbe (V := V)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simp only [sub_apply, s2Y hf hc ht]
  have hnorm (s) (hs : s ∈ Icc (0 : ℝ) t) : ‖a1r f hf.continuous hc s‖ ≤ K :=
    (BoundedContinuousFunction.norm_le K.coe_nonneg).mpr (hbound s hs)
  exact (Kernel.s2V ht (a1r f hf.continuous hc)
    hnorm v (fun z => s2X hf hc ht v z) x y).trans_eq
      (by ring)
theorem s20 {T : ℝ} (_hT : 0 < T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : V × ℝ → F} (hf : Qz ℝ ∞ f)
      (hc : Qt f) {t : ℝ}, 0 < t → t ≤ T → ∀ {K : ℝ≥0},
      (∀ s ∈ Icc (0 : ℝ) t, ∀ x, ‖f (x, s)‖ ≤ K) → ∀ x y : V,
      ‖fderiv ℝ (Kernel.bu9 t (a1r f hf.continuous hc)) x -
        fderiv ℝ (Kernel.bu9 t (a1r f hf.continuous hc)) y‖ ≤
        C * (K : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  let C := max 1 (4 * (2 * Kernel.b0a V + Kernel.bEP V) * T ^ (1 / 4 : ℝ))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro f hf hc t ht htT K hbound x y
  have hC1 := Kernel.hj9 (V := V)
  have hC2 := Kernel.fbe (V := V)
  have htime : t ^ (1 / 4 : ℝ) ≤ T ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow ht.le htT (by norm_num)
  rw [← Real.sqrt_eq_rpow]
  calc
    _ ≤ 4 * (2 * Kernel.b0a V + Kernel.bEP V) * t ^ (1 / 4 : ℝ) *
        (K : ℝ) * Real.sqrt ‖x - y‖ :=
      s2Z hf hc ht hbound x y
    _ ≤ (4 * (2 * Kernel.b0a V + Kernel.bEP V) * T ^ (1 / 4 : ℝ)) *
        (K : ℝ) * Real.sqrt ‖x - y‖ := by gcongr
    _ ≤ C * (K : ℝ) * Real.sqrt ‖x - y‖ := by
      gcongr
      exact le_max_right _ _
end Poincare.acI.Interior
end
end
section
noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology NNReal
namespace Poincare.acI.Interior.Kernel
variable {V F : Type*}
  [Qe V] [Qw ℝ V] [FiniteDimensional ℝ V]
  [Qm V] [Qu V] [Nontrivial V]
  [Qe F] [Qi ℝ F] [Jc F]
theorem s21 {t : ℝ} (ht : 0 < t)
    {K : ℝ≥0} (f : ℝ → V → F)
    (hf : ∀ s ∈ Icc (0 : ℝ) t, HolderWith K (1 / 2) (f s))
    (hc : ∀ s ∈ Icc (0 : ℝ) t, Qt (f s))
    (v w : V)
    (hmeas : ∀ z, AEStronglyMeasurable
      (fun s : ℝ => bK9 (t - s) v w (f s) z)
      (volume.restrict (uIoc (0 : ℝ) t))) (x y : V) :
    IntervalIntegrable
      (fun s : ℝ => bK9 (t - s) v w (f s) x -
        bK9 (t - s) v w (f s) y) volume 0 t ∧
    ‖eJw t v w f x - eJw t v w f y‖ ≤
      4 * (2 * dNv V + dNu V) * (K : ℝ) *
        ‖v‖ * ‖w‖ * Real.sqrt ‖x - y‖ := by
  have hx := n0U ht f hf v w x (hmeas x)
  have hy := n0U ht f hf v w y (hmeas y)
  refine ⟨hx.sub hy, ?_⟩
  by_cases hxy : x = y
  · subst y
    simp
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let H := fun τ : ℝ => bK9 τ v w (f (t - τ)) x -
    bK9 τ v w (f (t - τ)) y
  have hHi : IntervalIntegrable H volume 0 t := by
    simpa only [H, sub_zero, sub_self, sub_sub_cancel] using
      ((hx.sub hy).comp_sub_left t).symm
  have hHm : AEStronglyMeasurable H (volume.restrict (Ioo 0 t)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hHi).aestronglyMeasurable
  let A := 2 * dNv V * (K : ℝ) * ‖v‖ * ‖w‖
  let B := dNu V * (K : ℝ) * ‖v‖ * ‖w‖
  have hC2 := kPy (V := V)
  have hC3 := jkh (V := V)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have tO (τ) (hτ : τ ∈ Ioo 0 t) : ‖H τ‖ ≤ A * τ ^ (-(3 / 4 : ℝ)) := by
    have hs : t - τ ∈ Icc (0 : ℝ) t := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    simpa only [H, A, neg_div] using
      s2D (hf _ hs) hτ.1 v w x y
  have atN (τ) (hτ : τ ∈ Ioo 0 t) :
      ‖H τ‖ ≤ B * ‖x - y‖ * τ ^ (-(5 / 4 : ℝ)) := by
    have hs : t - τ ∈ Icc (0 : ℝ) t := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    exact (s2C (hc _ hs) (hf _ hs)
      hτ.1 v w x y).trans_eq (by dsimp [B]; rw [neg_div]; ring)
  have hsplit := (s22 ht hd hA hB hHm tO atN).2
  have ano : (∫ τ in 0..t, H τ) =
      ∫ s in 0..t, bK9 (t - s) v w (f s) x -
        bK9 (t - s) v w (f s) y := by
    simpa only [H, sub_zero, sub_self, sub_sub_cancel] using
      (intervalIntegral.integral_comp_sub_left
        (fun s => bK9 (t - s) v w (f s) x -
          bK9 (t - s) v w (f s) y) t (a := 0) (b := t))
  unfold eJw
  rw [← intervalIntegral.integral_sub hx hy, ← ano]
  exact hsplit.trans_eq (by dsimp [A, B]; ring)
end Poincare.acI.Interior.Kernel
namespace Poincare.acI.Interior
private theorem s23 {V F : Type*}
    [Qe V] [Qe F] {f : V × ℝ → F}
    (hc : Qt f) (s : ℝ) : Qt (fun x => f (x, s)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
  intro x hx
  exact ⟨(x, s), subset_closure hx, rfl⟩
variable {V F : Type*}
  [Qe V] [Qw ℝ V] [FiniteDimensional ℝ V]
  [Qm V] [Qu V] [Nontrivial V]
  [Qe F] [Qi ℝ F] [Jc F]
omit [Jc F] in
theorem s24 {f : V × ℝ → F}
    (hf : Qz ℝ ∞ f) (hc : Qt f) {t : ℝ} (ht : 0 < t) (v w x : V) :
    AEStronglyMeasurable
      (fun s : ℝ => Kernel.bK9 (t - s) v w (fun z => f (z, s)) x)
      (volume.restrict (uIoc (0 : ℝ) t)) := by
  let u := a1r f hf.continuous hc
  let du := a1r (ajI f) (a5i hf).continuous
    (bEQ hc)
  let ddu := a1r (ajI (ajI f))
    (a5i (a5i hf)).continuous
    (bEQ (bEQ hc))
  have hcont : Qp (fun s => Kernel.aGC (t - s) (ddu s) x w v) :=
    ((fFt
      (a5i (a5i hf))
      (bEQ (bEQ hc)) t x).clm_apply
        continuous_const).clm_apply continuous_const
  apply hcont.aestronglyMeasurable.congr
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (s := uIoc (0 : ℝ) t) hne] with s hs hst
  rw [uIoc_of_le ht.le] at hs
  have hpos := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
  rw [← n0V hpos (u s) (du s) (ddu s)
    (fun y => dkG (hf.differentiable (by simp)) y s)
    (fun y => dkG
      ((a5i hf).differentiable (by simp)) y s) x,
    Kernel.n0W hpos]
  rfl
theorem s25 {f : V × ℝ → F}
    (hf : Qz ℝ ∞ f) (hc : Qt f) {t : ℝ} (ht : 0 < t) {K : ℝ≥0}
    (aru : ∀ s ∈ Icc (0 : ℝ) t, HolderWith K (1 / 2) (fun z => f (z, s)))
    (x y : V) :
    ‖fderiv ℝ (fun z => fderiv ℝ (Kernel.bu9 t (a1r f hf.continuous hc)) z) x -
      fderiv ℝ (fun z => fderiv ℝ (Kernel.bu9 t (a1r f hf.continuous hc)) z) y‖ ≤
      4 * (2 * Kernel.dNv V + Kernel.dNu V) * (K : ℝ) *
        Real.sqrt ‖x - y‖ := by
  have hC2 := Kernel.kPy (V := V)
  have hC3 := Kernel.jkh (V := V)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  simp only [sub_apply, n0X hf hc ht]
  exact (Kernel.s21 ht
    (fun s z => f (z, s)) aru (fun s _ => s23 hc s) w v
    (fun z => s24 hf hc ht w v z) x y).2.trans_eq
      (by ring)
end Poincare.acI.Interior
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
theorem tpA
    {m n : ℕ} {S Q : Type*} {M : ℕ → Type*}
    [Qc S] [T3Space S] [CompactSpace S] [Qx S]
    [Qd (Qa ℝ (Fin m)) S] [Qf (𝓡 m) ∞ S]
    [Qc Q]
    [Qd (Qa ℝ (Fin n)) Q] [Qf (𝓡 n) ∞ Q]
    [∀ k, Qc (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qf (𝓡 n) ∞ (M k)]
    (gS : RiemannianMetric m S) (g : RiemannianMetric n Q)
    (aa1 : ℕ → RiemannianMetric n Q) (gM : ∀ k, RiemannianMetric n (M k))
    {b : S → Q} (hb : Qj (𝓡 m) (𝓡 n) ∞ b)
    (tpB : ∀ x v w, gS.inner x v w = g.inner (b x)
      (mfderiv (𝓡 m) (𝓡 n) b x v) (mfderiv (𝓡 m) (𝓡 n) b x w))
    {A : ∀ k, Q → M k}
    (hA : ∀ᶠ k in atTop, Qj (𝓡 n) (𝓡 n) ∞ (A k))
    (d7 : ∀ᶠ k in atTop, ∀ q v w, (aa1 k).inner q v w =
      (gM k).inner (A k q) (mfderiv (𝓡 n) (𝓡 n) (A k) q v)
        (mfderiv (𝓡 n) (𝓡 n) (A k) q w))
    (abp : ∀ p ∈ range b,
      ∃ c : Qn Q (Qa ℝ (Fin n)),
        p ∈ c.source ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ c.symm c.target ∧
        ∀ C, Qo C → C ⊆ c.target →
          Qy (fun k => (aa1 k).c7 c.symm)
            (g.c7 c.symm) atTop C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, ∀ x y : S,
      ((gM k).edist (A k (b x)) (A k (b y))).toReal ≤ D := by
  let := gS.toMetricSpace
  obtain ⟨d, hd⟩ := Metric.isBounded_iff.mp
    (isCompact_univ : Qo (univ : Set S)).isBounded
  refine ⟨2 * (|d| + 1), by positivity, ?_⟩
  have hbound := sXM aa1 g
    (isCompact_range hb.continuous) abp
  filter_upwards [hA, d7, hbound] with k hkA hkm hkb x y
  have hdiff := hkA.comp hb
  have hle : (gM k).edist (A k (b x)) (A k (b y)) ≤
      ENNReal.ofReal 2 * gS.edist x y := by
    apply gS.bSm (gM k)
      (hdiff.of_le (by simp)) (by norm_num : (0 : ℝ) < 2)
    intro z v
    rw [mfderiv_comp z (hkA.mdifferentiable (by simp) (b z))
      (hb.mdifferentiable (by simp) z)]
    change (gM k).inner (A k (b z))
      (mfderiv (𝓡 n) (𝓡 n) (A k) (b z) (mfderiv (𝓡 m) (𝓡 n) b z v))
      (mfderiv (𝓡 n) (𝓡 n) (A k) (b z) (mfderiv (𝓡 m) (𝓡 n) b z v)) ≤ _
    rw [← hkm]
    have hh := hkb (b z) (mem_range_self z) (mfderiv (𝓡 m) (𝓡 n) b z v)
    rw [← tpB] at hh
    have hnonneg : 0 ≤ gS.inner z v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (gS.pos z v hv).le
    nlinarith
  have hre := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (gS.edist_ne_top x y)) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at hre
  have hdist : (gS.edist x y).toReal ≤ d := hd (mem_univ x) (mem_univ y)
  nlinarith [le_abs_self d]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {X M : Type*}
  [Qc X] [Qd (Qa ℝ (Fin n)) X]
  [Qf (𝓡 n) ∞ X]
  [Qc M] [T3Space M] [Qx M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private theorem tpx
    (g : RiemannianMetric n X) (aa1 : ℕ → RiemannianMetric n X)
    (gM : ℕ → RiemannianMetric n M) (A : ℕ → X → M)
    (hA : ∀ᶠ k in atTop, Qj (𝓡 n) (𝓡 n) ∞ (A k))
    (d7 : ∀ᶠ k in atTop, ∀ x v w,
      (aa1 k).inner x v w = (gM k).inner (A k x)
        (mfderiv (𝓡 n) (𝓡 n) (A k) x v) (mfderiv (𝓡 n) (𝓡 n) (A k) x w))
    (p : X) (c : Qn X (Qa ℝ (Fin n)))
    (hp : p ∈ c.source)
    (hc : IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ c.symm c.target)
    (hlim : ∀ C, Qo C → C ⊆ c.target →
      Qy (fun k => (aa1 k).c7 c.symm)
        (g.c7 c.symm) atTop C) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ ∃ D : ℝ, 0 ≤ D ∧
      ∀ᶠ k in atTop, ∀ x ∈ W, ((gM k).edist (A k x) (A k p)).toReal ≤ D := by
  let E := Qa ℝ (Fin n)
  let : Qe (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  obtain ⟨r, hr, aQe⟩ := Metric.mem_nhds_iff.mp
    (c.open_target.mem_nhds (c.map_source hp))
  let C := Metric.closedBall (c p) (r / 2)
  have hC : Qo C := isCompact_closedBall _ _
  have hCt : C ⊆ c.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans aQe
  have hcont : Ql (g.c7 c.symm) C := by
    intro x hx
    exact (g.aii (hc ⟨x, hCt hx⟩).contMDiffAt).continuousAt.continuousWithinAt
  obtain ⟨b, hb⟩ := hC.exists_bound_of_continuousOn hcont
  let B := |b| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hbound : ∀ᶠ k in atTop, ∀ x ∈ C,
      ‖(aa1 k).c7 c.symm x‖ ≤ B := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim C hC hCt) 1 zero_lt_one]
      with k hk x hx
    have he : ‖(aa1 k).c7 c.symm x - g.c7 c.symm x‖ < 1 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hk x hx
    calc
      _ ≤ ‖(aa1 k).c7 c.symm x - g.c7 c.symm x‖ +
          ‖g.c7 c.symm x‖ := norm_le_norm_sub_add _ _
      _ ≤ B := by linarith [hb x hx, le_abs_self b]
  let W := c.source ∩ c ⁻¹' Metric.ball (c p) (r / 2)
  refine ⟨W, c.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hp, Metric.mem_ball_self (by positivity)⟩,
    Real.sqrt B * (r / 2), mul_nonneg (Real.sqrt_nonneg _) (by positivity), ?_⟩
  filter_upwards [hA, d7, hbound] with k hkA hkm hkb x hx
  have hcs : Qg (𝓡 n) (𝓡 n) ∞ c.symm (Metric.ball (c p) (r / 2)) := by
    intro y hy
    exact (hc ⟨y, hCt (Metric.ball_subset_closedBall hy)⟩).contMDiffAt.contMDiffWithinAt
  have he : Qg (𝓡 n) (𝓡 n) ∞ (A k ∘ c.symm) (Metric.ball (c p) (r / 2)) :=
    hkA.comp_contMDiffOn hcs
  have j4 : ∀ y ∈ Metric.ball (c p) (r / 2), ∀ v : E,
      (gM k).c7 (A k ∘ c.symm) y v v ≤ B * ‖v‖ ^ 2 := by
    intro y hy v
    have hcy := (hc ⟨y, hCt (Metric.ball_subset_closedBall hy)⟩).contMDiffAt
    have hcoeff : (gM k).c7 (A k ∘ c.symm) y v v =
        (aa1 k).c7 c.symm y v v := by
      simp only [c7, mfderiv_comp y
        (hkA.mdifferentiable (by simp) (c.symm y)) (hcy.mdifferentiableAt (by simp)),
        ContinuousLinearMap.comp_apply, Function.comp_apply]
      exact (hkm _ _ _).symm
    rw [hcoeff]
    calc
      _ ≤ |(aa1 k).c7 c.symm y v v| := le_abs_self _
      _ ≤ ‖(aa1 k).c7 c.symm y‖ * ‖v‖ * ‖v‖ := by
        simpa only [Real.norm_eq_abs] using
          ((aa1 k).c7 c.symm y).le_opNorm₂ v v
      _ ≤ B * ‖v‖ ^ 2 := by
        simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right
          (hkb y (Metric.ball_subset_closedBall hy)) (mul_nonneg (norm_nonneg v) (norm_nonneg v))
  have hdist := (gM k).toReal_edist_le_of_pullback_upper Metric.isOpen_ball
    (convex_ball _ _) he hB.le j4 hx.2 (Metric.mem_ball_self (by positivity))
  simp only [Function.comp_apply, c.left_inv hx.1, c.left_inv hp] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hx.2).le (Real.sqrt_nonneg _))
theorem tpy
    (g : RiemannianMetric n X) (aa1 : ℕ → RiemannianMetric n X)
    (gM : ℕ → RiemannianMetric n M) (A : ℕ → X → M) (q : ℕ → M)
    {K : Set X} (hK : Qo K)
    (hA : ∀ᶠ k in atTop, Qj (𝓡 n) (𝓡 n) ∞ (A k))
    (d7 : ∀ᶠ k in atTop, ∀ x v w,
      (aa1 k).inner x v w = (gM k).inner (A k x)
        (mfderiv (𝓡 n) (𝓡 n) (A k) x v) (mfderiv (𝓡 n) (𝓡 n) (A k) x w))
    (abp : ∀ p ∈ K, ∃ c : Qn X (Qa ℝ (Fin n)),
      p ∈ c.source ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ c.symm c.target ∧
      ∀ C, Qo C → C ⊆ c.target →
        Qy (fun k => (aa1 k).c7 c.symm)
          (g.c7 c.symm) atTop C)
    {D : ℝ} (hbase : ∀ᶠ k in atTop, ∀ x ∈ K, ((gM k).edist (A k x) (q k)).toReal ≤ D) :
    ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ k in atTop, ∀ x ∈ W, ((gM k).edist (A k x) (q k)).toReal ≤ C := by
  classical
  have hlocal (p : K) : ∃ W : Set X, IsOpen W ∧ (p : X) ∈ W ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ x ∈ W,
        ((gM k).edist (A k x) (A k p)).toReal ≤ C := by
    obtain ⟨c, hpc, hc, hlim⟩ := abp p p.property
    exact tpx g aa1 gM A hA d7 p c hpc hc hlim
  choose W hW hp C hC hbound using hlocal
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' (fun p hp => W ⟨p, hp⟩)
    (fun p hpK => (hW ⟨p, hpK⟩).mem_nhds (hp ⟨p, hpK⟩))
  let U := ⋃ p ∈ s, W p
  let C₀ := ∑ p ∈ s, C p
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun p _ => hC p
  refine ⟨U, isOpen_iUnion fun p => isOpen_iUnion fun _ => hW p, hs,
    C₀ + |D| + 1, by positivity, ?_⟩
  have hall := (Filter.eventually_all_finite s.finite_toSet).mpr
    (fun p (_ : p ∈ s) => hbound p)
  filter_upwards [hall, hbase] with k hk hkb x hx
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
  have hCp : C p ≤ C₀ := Finset.single_le_sum (fun p _ => hC p) hp
  have adp := (gM k).toReal_edist_triangle (A k x) (A k p) (q k)
  linarith [hk p hp x hxp, hkb p p.property, le_abs_self D]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
universe u
def dyR {M : Type u} (θ ψ f : M → ℝ) (Q a : ℝ) : M → ℝ :=
  fun x => θ x * f x + (1 - θ x) * Q + a * (1 - ψ x)
section Topological
variable {M : Type u} [Qc M]
theorem jng {U : Set M} {θ ψ : M → ℝ}
    (hθU : tsupport θ ⊆ U)
    (bBK : ∀ y ∈ tsupport ψ, θ =ᶠ[𝓝 y] 1)
    {x : M} (hx : ψ x ≠ 0) : x ∈ U := by
  have hθx : θ x = 1 := (bBK x (subset_tsupport ψ hx)).self_of_nhds
  exact hθU (subset_tsupport θ (by simp [hθx]))
theorem kTU
    {θ ψ f : M → ℝ} {Q : ℝ}
    (bBK : ∀ y ∈ tsupport ψ, θ =ᶠ[𝓝 y] 1)
    {x : M} (hx : ψ x ≠ 0) :
    (fun y => θ y * f y + (1 - θ y) * Q) =ᶠ[𝓝 x] f := by
  filter_upwards [bBK x (subset_tsupport ψ hx)] with y hy
  change θ y = 1 at hy
  simp [hy]
theorem tpR {θ ψ f : M → ℝ} {Q a : ℝ}
    (bBK : ∀ y ∈ tsupport ψ, θ =ᶠ[𝓝 y] 1)
    {x : M} (hx : ψ x ≠ 0) :
    dyR θ ψ f Q a =ᶠ[𝓝 x] (fun y => f y + a * (1 - ψ y)) := by
  filter_upwards [kTU
    (f := f) (Q := Q) bBK hx] with y hy
  exact congrArg (fun z => z + a * (1 - ψ y)) hy
theorem n9R {θ f d : M → ℝ} {U : Set M} {Q ξ : ℝ}
    (gkw : ∀ y, 0 ≤ θ y ∧ θ y ≤ 1) (hθU : tsupport θ ⊆ U)
    (hξ : 0 ≤ ξ) (akM : ∀ y ∈ U, |f y - d y| ≤ ξ)
    {x : M} (hQ : d x ≤ Q) :
    d x - ξ ≤ θ x * f x + (1 - θ x) * Q := by
  by_cases hx : θ x = 0
  · simp only [hx, zero_mul, sub_zero, one_mul, zero_add]
    linarith
  · have hf := (abs_le.mp (akM x (hθU (subset_tsupport θ hx)))).1
    have hθ := gkw x
    have hf' := mul_le_mul_of_nonneg_left (show d x - ξ ≤ f x by linarith) hθ.1
    have hQ' := mul_le_mul_of_nonneg_left
      (show d x - ξ ≤ Q by linarith) (show 0 ≤ 1 - θ x by linarith)
    nlinarith
theorem n9S {θ ψ f d : M → ℝ} {U : Set M}
    {Q a ξ : ℝ} (hθU : tsupport θ ⊆ U)
    (bBK : ∀ y ∈ tsupport ψ, θ =ᶠ[𝓝 y] 1)
    (akM : ∀ y ∈ U, |f y - d y| ≤ ξ) {x : M} (hx : ψ x = 1) :
    dyR θ ψ f Q a x ≤ d x + ξ := by
  have aF3 : ψ x ≠ 0 := by simp [hx]
  have hxU := jng hθU bBK aF3
  have heq := (tpR
    (f := f) (Q := Q) (a := a) bBK aF3).self_of_nhds
  have hf := (abs_le.mp (akM x hxU)).2
  simp only [hx, sub_self, mul_zero, add_zero] at heq
  linarith
end Topological
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
theorem n9T {U : Set M} (hU : IsOpen U)
    {θ ψ f : M → ℝ} (hθ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ)
    (hψ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U) (hθU : tsupport θ ⊆ U)
    (Q a : ℝ) : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (dyR θ ψ f Q a) :=
  (kF0 hU hθ hf hθU Q).add
    (contMDiff_const.mul (contMDiff_const.sub hψ))
namespace aO
variable [Qf (𝓡 n) ∞ M] {g : RiemannianMetric n M}
theorem n9U (D : aO g)
    {U : Set M} (hU : IsOpen U) {θ ψ f : M → ℝ}
    (hθ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ)
    (hψ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hθU : tsupport θ ⊆ U)
    (bBK : ∀ y ∈ tsupport ψ, θ =ᶠ[𝓝 y] 1)
    {Q a L H P B : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hP : 0 ≤ P)
    {x : M} (oR : g.cV x (D.gradient f x) ≤ L)
    (agQ : ∀ v : Qb (𝓡 n) x,
      D.k8 f x v v ≤ H * g.inner x v v)
    (hH5 : ∀ v : Qb (𝓡 n) x,
      |mvfderiv (𝓡 n) ψ x v| ≤ P * g.cV x v)
    (hH6 : ∀ v : Qb (𝓡 n) x,
      |D.k8 ψ x v v| ≤ B * g.inner x v v)
    (hx : ψ x ≠ 0) :
    g.cV x (D.gradient (dyR θ ψ f Q a) x) ≤ L + a * P ∧
      ∀ v : Qb (𝓡 n) x,
        D.k8 (dyR θ ψ f Q a) x v v ≤
          (H + a * B) * g.inner x v v := by
  let F : M → ℝ := fun y => θ y * f y + (1 - θ y) * Q
  have hF : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ F :=
    kF0 hU hθ hf hθU Q
  have hFx : F =ᶠ[𝓝 x] f := kTU bBK hx
  have gqf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => a * (1 - ψ y)) :=
    contMDiff_const.mul (contMDiff_const.sub hψ)
  constructor
  · apply (D.cq9 _ x (add_nonneg hL (mul_nonneg ha hP))).mpr
    intro v
    change |mvfderiv (𝓡 n) (fun y => F y + a * (1 - ψ y)) x v| ≤ _
    rw [mvfderiv_fun_add ((hF x).mdifferentiableAt (by simp))
      ((gqf x).mdifferentiableAt (by simp)),
      add_apply, Poincare.aMc hFx,
      bsq, mvfderiv_fun_sub mdifferentiableAt_const
        ((hψ x).mdifferentiableAt (by simp))]
    simp only [mvfderiv_const, zero_sub, neg_apply, mul_neg, ← sub_eq_add_neg]
    calc
      |mvfderiv (𝓡 n) f x v - a * mvfderiv (𝓡 n) ψ x v| ≤
          |mvfderiv (𝓡 n) f x v| + a * |mvfderiv (𝓡 n) ψ x v| := by
        simpa [abs_mul, abs_of_nonneg ha] using
          abs_sub (mvfderiv (𝓡 n) f x v) (a * mvfderiv (𝓡 n) ψ x v)
      _ ≤ L * g.cV x v + a * (P * g.cV x v) :=
        add_le_add ((D.b4x f x v).trans
          (mul_le_mul_of_nonneg_right oR (Real.sqrt_nonneg _)))
          (mul_le_mul_of_nonneg_left (hH5 v) ha)
      _ = (L + a * P) * g.cV x v := by ring
  · intro v
    have hsub : (fun y => 1 - ψ y) = (fun y => 1 + (-1 : ℝ) * ψ y) := by
      funext y
      ring
    have tpS : D.k8 (fun y => 1 - ψ y) x v v = -D.k8 ψ x v v := by
      have hneg : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (-1 : ℝ) * ψ y) x :=
        contMDiffAt_const.mul (hψ x)
      rw [hsub, D.e82 hneg, D.ceg]
      ring
    change D.k8 (fun y => F y + a * (1 - ψ y)) x v v ≤ _
    rw [D.g6V hF gqf, D.dMH hFx,
      D.ceg, tpS]
    have nOb := (abs_le.mp (hH6 v)).1
    have hmul := mul_le_mul_of_nonneg_left
      (show -D.k8 ψ x v v ≤ B * g.inner x v v by linarith) ha
    nlinarith [agQ v]
theorem tpT (D : aO g)
    {U : Set M} (hU : IsOpen U) {θ ψ f : M → ℝ}
    (hθ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ)
    (hψ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hθU : tsupport θ ⊆ U)
    (bBK : ∀ y ∈ tsupport ψ, θ =ᶠ[𝓝 y] 1)
    {Q a L H P B : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (oR : ∀ y ∈ U, g.cV y (D.gradient f y) ≤ L)
    (agQ : ∀ y ∈ U, ∀ v : Qb (𝓡 n) y,
      D.k8 f y v v ≤ H * g.inner y v v)
    (hH5 : ∀ y, ∀ v : Qb (𝓡 n) y,
      |mvfderiv (𝓡 n) ψ y v| ≤ P * g.cV y v)
    (hH6 : ∀ y, ∀ v : Qb (𝓡 n) y,
      |D.k8 ψ y v v| ≤ B * g.inner y v v)
    {x : M} (hx : ψ x ≠ 0) :
    g.cV x (D.gradient (dyR θ ψ f Q a) x) ≤ L + a * P ∧
      ∀ v : Qb (𝓡 n) x,
        D.k8 (dyR θ ψ f Q a) x v v ≤
          (H + a * B) * g.inner x v v := by
  have hxU := jng hθU bBK hx
  exact D.n9U hU hθ hψ hf hθU bBK ha hL hP
    (oR x hxU) (agQ x hxU) (hH5 x) (hH6 x) hx
end aO
end PoincareMT
end
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [PreconnectedSpace M] {g : RiemannianMetric n M}
theorem tkF (D : aO g)
    (x y : M) {r ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) :
    ∃ ψ : M → ℝ, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ ∧
      (∀ z, g.cV z (D.gradient ψ z) ≤ 2 * a) ∧
      (∀ z ∈ g.ball x r, ψ z ≤ a * (r + ε)) ∧
      (∀ z ∈ g.ball y r, a * ((g.edist x y).toReal - r - ε) ≤ ψ z) := by
  obtain ⟨u, hu, he, hd⟩ := g.tkC x hε
  refine ⟨fun z => a * u z, contMDiff_const.mul hu, ?_, ?_, ?_⟩
  · intro z
    apply (D.cq9 _ z (mul_nonneg (by norm_num) ha)).mpr
    intro v
    rw [bsq, abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (hd z v) ha).trans_eq (by ring)
  · intro z hz
    have hzr : (g.edist x z).toReal < r :=
      (ENNReal.toReal_lt_of_lt_ofReal hz)
    have hez := (abs_le.mp (he z)).2
    exact mul_le_mul_of_nonneg_left (by linarith) ha
  · intro z hz
    have hzr : (g.edist y z).toReal < r :=
      ENNReal.toReal_lt_of_lt_ofReal hz
    have hdist := g.cYB x y z
    have hez := (abs_le.mp (he z)).1
    exact mul_le_mul_of_nonneg_left (by
      have := (abs_le.mp hdist).2
      linarith) ha
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [Qf (𝓡 n) ∞ M] in
lemma gpY {u : ℝ × M → ℝ} {t : ℝ} {x : M}
    (hu : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ u (t, x))
    (hpos : 0 < u (t, x)) :
    Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p => Real.log (u p)) (t, x) :=
  (Real.contDiffAt_log.mpr hpos.ne').comp_contMDiffAt hu
theorem tjP (D : aO g)
    {u : ℝ × M → ℝ} {t : ℝ}
    (hu : ∀ x, Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ u (t, x))
    (hpos : ∀ x, 0 < u (t, x))
    (alz : ∀ x, Qs (fun s => u (s, x))
      (D.laplacian (fun y => u (t, y)) x) t) (x : M) :
    Qs (fun s => Real.log (u (s, x)))
      (D.laplacian (fun y => Real.log (u (t, y))) x +
        g.inner x (D.gradient (fun y => Real.log (u (t, y))) x)
          (D.gradient (fun y => Real.log (u (t, y))) x)) t := by
  have hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (u (t, y))) :=
    fun y => (gpY (hu y) (hpos y)).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hexp := D.c7B hf Real.contDiff_exp x
  simp only [Real.deriv_exp, Function.comp_def] at hexp
  simp only [Real.exp_log (hpos _)] at hexp
  apply ((alz x).log (hpos x).ne').congr_deriv
  apply (div_eq_iff (hpos x).ne').mpr
  rw [hexp]
  ring
end PoincareMT.aO
end
