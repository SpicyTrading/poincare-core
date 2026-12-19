/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Topology.Algebra.Support
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.MeasureTheory.Measure.OpenPos
import PoincareCore.Part031
import PoincareCore.Part032
import PoincareCore.Part033
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => MDifferentiableAt
local notation:max "Qi" => NormedSpace
local notation:max "Qj" => ContMDiffAt
local notation:max "Qk" => ContDiffOn
local notation:max "Ql" => TangentBundle
local notation:max "Qm" => ContinuousOn
local notation:max "Qn" => IsContinuousRiemannianBundle
local notation:max "Qo" => ContMDiff
local notation:max "Qp" => HasDerivAt
local notation:max "Qq" => HasDerivWithinAt
local notation:max "Qr" => MeasurableSpace
local notation:max "Qs" => OpenPartialHomeomorph
local notation:max "Qt" => ContDiffAt
local notation:max "Qu" => IsCompact
local notation:max "Qv" => DifferentiableAt
local notation:max "Qw" => Continuous
local notation:max "Qx" => BorelSpace
local notation:max "Qy" => OrthonormalBasis
local notation:max "Qz" => LipschitzOnWith
local notation:max "Ja" => PseudoEMetricSpace
local notation:max "Jb" => IntervalIntegrable
local notation:max "Jc" => ContMDiffWithinAt
local notation:max "Jd" => IsLocalDiffeomorphOn
local notation:max "Je" => EMetricSpace
local notation:max "Jf" => TendstoUniformlyOn
local notation:max "Jg" => ConnectedSpace
local notation:max "Jh" => UniqueDiffOn
local notation:max "Ji" => CompleteSpace
local notation:max "Jj" => MeasurableSet
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open scoped Manifold ContDiff Bundle
open Topology
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem uUC (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    {U : Set M} (hU : IsOpen U)
    {X Y : Fin (k + 1) → (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (X i)) U)
    (hY : ∀ i, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (Y i)) U) {x : M} (hx : x ∈ U) (hXY : ∀ i, X i x = Y i x) :
    aHm D T X x =
      aHm D T Y x := by
  classical
  let : Qf (𝓡 n) 2 M := IsManifold.of_le (n := ∞)
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top))
  have dA8 (Z : Fin (k + 1) → (y : M) → Qb (𝓡 n) y)
      (hZ : ∀ j, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (Z j)) U) (i : Fin (k + 1))
      (A B : (y : M) → Qb (𝓡 n) y)
      (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% A) U)
      (hB : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% B) U) (he : A x = B x) :
      aHm D T (Function.update Z i A) x =
        aHm D T (Function.update Z i B) x := by
    let t := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let O := U ∩ t.baseSet
    have hO : IsOpen O := hU.inter t.open_baseSet
    have xQ : x ∈ O := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
    let E := t.localFrame b
    let V : Fin 2 → (y : M) → Qb (𝓡 n) y := ![A, B]
    have hV (j : Fin 2) :
        Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (V j)) O := by
      fin_cases j
      · exact hA.mono Set.inter_subset_left
      · exact hB.mono Set.inter_subset_left
    have hE (j : Fin n) :
        Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (E j)) O :=
      (t.contMDiffOn_localFrame_baseSet (n := ∞) b j).mono Set.inter_subset_right
    have hZO (j : Fin (k + 1)) := (hZ j).mono (t := O) Set.inter_subset_left
    have hUp {W : (y : M) → Qb (𝓡 n) y}
        (hW : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% W) O) (j : Fin (k + 1)) :
        Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (Function.update Z i W j)) O := by
      by_cases hji : j = i
      · subst j
        simpa only [Function.update_self] using hW
      · simpa only [Function.update_of_ne hji] using hZO j
    have cti (s : Finset (Fin n))
        (W : Fin n → (y : M) → Qb (𝓡 n) y)
        (hW : ∀ j ∈ s, Qd (𝓡 n)
          ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (W j)) O) :
        aHm D T
          (Function.update Z i (fun y ↦ ∑ j ∈ s, W j y)) x =
            ∑ j ∈ s, aHm D T (Function.update Z i (W j)) x := by
      induction s using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty, Pi.smul_def', zero_smul, zero_mul] using!
          lh5 D hT hO hZO (hZO i)
            (f := fun _ ↦ (0 : ℝ)) contMDiffOn_const i xQ
      | insert j s hj ih =>
        have hWs (l : Fin n) (hl : l ∈ s) := hW l (Finset.mem_insert_of_mem hl)
        have hs := ContMDiffOn.sum_section hWs
        have ha := oJ6 D hT hO hZO
          (hW j (Finset.mem_insert_self j s)) hs i xQ
        rw [ih hWs] at ha
        simpa only [Finset.sum_insert hj, Pi.add_def] using! ha
    let C (a : Fin 2) (j : Fin n) := fun y ↦ t.localFrameCoeff (𝓡 n) b j y (V a y)
    have hC (a : Fin 2) (j : Fin n) : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (C a j) O :=
      contMDiffOn_localFrameCoeff b hO Set.inter_subset_right (hV a) j
    have hS (a : Fin 2) :
        Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (fun y ↦ ∑ j, C a j y • E j y)) O :=
      ContMDiffOn.sum_section fun j _ ↦ (hC a j).smul_section (hE j)
    have hR (a : Fin 2) :
        aHm D T (Function.update Z i (V a)) x =
          ∑ j, C a j x *
            aHm D T (Function.update Z i (E j)) x := by
      calc
        _ = aHm D T
            (Function.update Z i (fun y ↦ ∑ j, C a j y • E j y)) x := by
          apply kVH D hT hO
            (hUp (hV a)) (hUp (hS a)) ?_ xQ
          intro j y hy
          by_cases hji : j = i
          · subst j
            simp only [Function.update_self]
            exact t.eq_sum_localFrameCoeff_smul (b := b) hy.2
          · simp only [Function.update_of_ne hji]
        _ = ∑ j, aHm D T
            (Function.update Z i (fun y ↦ C a j y • E j y)) x :=
          cti Finset.univ _ (fun j _ ↦ (hC a j).smul_section (hE j))
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          exact lh5 D hT hO hZO
            (hE j) (hC a j) i xQ
    change aHm D T (Function.update Z i (V 0)) x =
      aHm D T (Function.update Z i (V 1)) x
    rw [hR 0, hR 1]
    apply Finset.sum_congr rfl
    intro j _
    change t.localFrameCoeff (𝓡 n) b j x (A x) * _ =
      t.localFrameCoeff (𝓡 n) b j x (B x) * _
    rw [he]
  let W (s : Finset (Fin (k + 1))) (j : Fin (k + 1)) := if j ∈ s then Y j else X j
  have hW (s : Finset (Fin (k + 1))) (j : Fin (k + 1)) :
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (W s j)) U := by
    by_cases hj : j ∈ s
    · simpa only [W, if_pos hj] using hY j
    · simpa only [W, if_neg hj] using hX j
  have uUD (s : Finset (Fin (k + 1))) :
      aHm D T (W s) x =
        aHm D T X x := by
    induction s using Finset.induction_on with
    | empty => simp [W]
    | insert i s hi ih =>
      have hWi : W s i x = Y i x := by simpa only [W, if_neg hi] using hXY i
      have daN : W (insert i s) = Function.update (W s) i (Y i) := by
        funext j
        by_cases hji : j = i <;> simp [W, hji]
      rw [daN]
      have h := dA8 (W s) (hW s) i (W s i) (Y i) (hW s i) (hY i) hWi
      simp only [Function.update_eq_self] at h
      exact h.symm.trans ih
  simpa [W] using (uUD Finset.univ).symm
theorem bWh (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    {U : Set M} (hU : IsOpen U)
    {X : Fin (k + 1) → (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (X i)) U) {x : M} (hx : x ∈ U) :
    aHm D T X x =
      D.j7 T x (fun i ↦ X i x) := by
  let t := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _) x
  let O := U ∩ t.baseSet
  have hO : IsOpen O := hU.inter t.open_baseSet
  have xQ : x ∈ O := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
  let E := fun i : Fin (k + 1) ↦ FiberBundle.extend (Qa ℝ (Fin n)) (X i x)
  have hE (i : Fin (k + 1)) :
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (E i)) O :=
    (avC (X i x)).mono Set.inter_subset_right
  have h := uUC D hT hO
    (fun i ↦ (hX i).mono Set.inter_subset_left) hE xQ
    (fun _ ↦ (FiberBundle.extend_apply_self _ _).symm)
  simpa only [aHm, aO.j7,
    E, FiberBundle.extend_apply_self] using! h
theorem aBA (D : aO g) {k : ℕ}
    {T : r6 n M k} (hT : vX T) :
    vX (D.j7 T) := by
  classical
  constructor
  · intro x
    let t := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
    have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    let E := fun v : Qb (𝓡 n) x ↦ FiberBundle.extend (Qa ℝ (Fin n)) v
    have hE (v : Qb (𝓡 n) x) :
        Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (E v)) t.baseSet := avC v
    have hUp (v : Fin (k + 1) → Qb (𝓡 n) x) (i : Fin (k + 1))
        {A : (y : M) → Qb (𝓡 n) y}
        (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% A) t.baseSet) (j : Fin (k + 1)) :
        Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (Function.update (fun l ↦ E (v l)) i A j)) t.baseSet := by
      by_cases hji : j = i
      · subst j
        simpa only [Function.update_self] using hA
      · simpa only [Function.update_of_ne hji] using hE (v j)
    have aZA (v : Fin (k + 1) → Qb (𝓡 n) x) (i : Fin (k + 1))
        {A : (y : M) → Qb (𝓡 n) y}
        (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% A) t.baseSet) :
        aHm D T (Function.update (fun l ↦ E (v l)) i A) x =
          D.j7 T x (Function.update v i (A x)) := by
      rw [bWh D hT t.open_baseSet (hUp v i hA) hx]
      congr 1
      funext j
      by_cases hji : j = i <;> simp [hji, E]
    refine ⟨MultilinearMap.mk' (R := ℝ) (D.j7 T x)
      ?_ ?_, fun _ ↦ rfl⟩
    · intro v i a b
      have h := oJ6 D hT t.open_baseSet
        (fun j ↦ hE (v j)) (hE a) (hE b) i hx
      rw [aZA v i ((hE a).add_section (hE b)), aZA v i (hE a), aZA v i (hE b)] at h
      simpa only [Pi.add_apply, E, FiberBundle.extend_apply_self] using! h
    · intro v i c a
      have h := lh5 D hT t.open_baseSet
        (fun j ↦ hE (v j)) (hE a) (f := fun _ ↦ c) contMDiffOn_const i hx
      rw [aZA v i (contMDiffOn_const.smul_section (hE a)), aZA v i (hE a)] at h
      simpa only [Pi.smul_apply', E, FiberBundle.extend_apply_self, smul_eq_mul] using! h
  · intro U hU X hX
    apply (uUA D hT hU hX).congr
    intro x hx
    exact (bWh D hT hU hX hx).symm
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem lhM
    {g0 g1 : RiemannianMetric n M} (D0 : aO g0) (D1 : aO g1)
    {X Y Z : (y : M) → Qb (𝓡 n) y} {x : M}
    (hX : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% X) x)
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) x)
    (hZ : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Z) x) :
    let H : r6 n M 2 :=
      fun y v ↦ g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)
    2 * g1.inner x (D1.connection Y x (X x) - D0.connection Y x (X x)) (Z x) =
      aHm D0 H ![X, Y, Z] x +
      aHm D0 H ![Y, X, Z] x -
      aHm D0 H ![Z, X, Y] x := by
  let H : r6 n M 2 :=
    fun y v ↦ g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)
  let A (P Q : (y : M) → Qb (𝓡 n) y) :=
    D1.connection Q x (P x) - D0.connection Q x (P x)
  change 2 * g1.inner x (A X Y) (Z x) =
    aHm D0 H ![X, Y, Z] x +
    aHm D0 H ![Y, X, Z] x -
    aHm D0 H ![Z, X, Y] x
  have hsym {P Q : (y : M) → Qb (𝓡 n) y}
      (hP : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (T% P) x)
      (hQ : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (T% Q) x) : A P Q = A Q P := by
    apply sub_eq_zero.mp
    calc
      A P Q - A Q P =
          (D1.connection Q x (P x) - D1.connection P x (Q x)) -
          (D0.connection Q x (P x) - D0.connection P x (Q x)) := by
        dsimp only [A]
        abel
      _ = 0 := by rw [c0x D1 hP hQ,
        c0x D0 hP hQ, sub_self]
  have hpair (g : RiemannianMetric n M) {P Q : (y : M) → Qb (𝓡 n) y}
      (hP : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (T% P) x)
      (hQ : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (T% Q) x) :
      Qh (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ g.inner y (P y) (Q y)) x := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact hP.inner_bundle hQ
  have hC (P : (y : M) → Qb (𝓡 n) y)
      {Q R : (y : M) → Qb (𝓡 n) y}
      (hQ : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (T% Q) x)
      (hR : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (T% R) x) :
      aHm D0 H ![P, Q, R] x =
        g1.inner x (A P Q) (R x) + g1.inner x (Q x) (A P R) := by
    simp only [aHm, Fin.sum_univ_succ]
    change mvfderiv (𝓡 n)
        (fun y ↦ g1.inner y (Q y) (R y) - g0.inner y (Q y) (R y)) x (P x) -
      ((g1.inner x (D0.connection Q x (P x)) (R x) -
          g0.inner x (D0.connection Q x (P x)) (R x)) +
        ((g1.inner x (Q x) (D0.connection R x (P x)) -
          g0.inner x (Q x) (D0.connection R x (P x))) + 0)) = _
    erw [mvfderiv_sub (hpair g1 hQ hR) (hpair g0 hQ hR)]
    simp only [sub_apply]
    rw [bFF D1 P hQ hR, bFF D0 P hQ hR]
    simp only [A, map_sub, sub_apply]
    ring
  rw [hC X hY hZ, hC Y hX hZ, hC Z hX hY,
    hsym hY hX, hsym hZ hX, hsym hZ hY,
    g1.symm x (Y x) (A X Z)]
  ring
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
structure kD : Prop where
  acO :
    ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      (g : RiemannianMetric n M) (D : aO g), D.adt
  dA4 :
    ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      (g : RiemannianMetric n M) (D : aO g) (x : M),
      D.aah 0 x = D.iQ x
  azp :
    ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      (J : Set ℝ) (F : bY n M J),
      Qd ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × M ↦ (F.connection p.1).aF p.2) (J ×ˢ Set.univ)
  ay4 :
    ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      (J : Set ℝ) (F : bY n M J) (t : ℝ), t ∈ J → ∀ x : M,
      Qq (fun s ↦ (F.connection s).aF x)
        ((F.connection t).laplacian (F.connection t).aF x +
          2 * (F.connection t).z6 x) J t
  bSP :
    ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      (J : Set ℝ) (F : bY n M J) (t : ℝ), t ∈ J →
      ∀ (x : M) (v₁ v₂ v₃ v₄ : Qb (𝓡 n) x),
      Qq (fun s ↦ (F.connection s).jW x v₁ v₂ v₃ v₄)
        ((F.connection t).agS (F.connection t).wX x
          ![v₁, v₂, v₃, v₄] + (F.connection t).aMV x v₁ v₂ v₃ v₄) J t
  e4_evolution :
    ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      (J : Set ℝ) (F : bY n M J) (t : ℝ), t ∈ J →
      ∀ (x : M) (v w : Qb (𝓡 n) x),
      Qq (fun s ↦ (F.connection s).e4 x v w)
        ((F.connection t).agS (F.connection t).v9 x ![v, w] +
          (F.connection t).bhf x v w) J t
  bfE :
    ∀ (n k : ℕ) (K α r : ℝ), 0 < K → 0 < α → 0 < r →
      ∃ C : ℝ, 0 < C ∧
        ∀ (M : Type u) [Qc M]
          [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
          [T2Space M] [SecondCountableTopology M],
        ∀ (T : ℝ), 0 < T → T ≤ α / K →
        ∀ (F : bY n M (Set.Icc 0 T)) (p : M),
          Qu (closure ((F.metric 0).ball p r)) →
          (∀ t ∈ Set.Icc 0 T, ∀ x ∈ (F.metric 0).ball p r,
            (F.connection t).iQ x ≤ K) →
          ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ (F.metric 0).ball p (r / 2),
            (F.connection t).aah k x ≤ C / t ^ ((k : ℝ) / 2)
  gwj :
    ∀ (n k l : ℕ) (K α r : ℝ), 0 < K → 0 < α → 0 < r →
      ∃ C : ℝ, 0 < C ∧
        ∀ (M : Type u) [Qc M]
          [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
          [T2Space M] [SecondCountableTopology M],
        ∀ (T : ℝ), 0 < T → T ≤ α / K →
        ∀ (F : bY n M (Set.Icc 0 T)) (p : M),
          Qu (closure ((F.metric 0).ball p r)) →
          (∀ t ∈ Set.Icc 0 T, ∀ x : M, (F.connection t).iQ x ≤ K) →
          (∀ j ≤ l, ∀ x : M, (F.connection 0).aah j x ≤ K) →
          ∀ t ∈ Set.Icc 0 T, (0 < t ∨ k ≤ l) →
          ∀ x ∈ (F.metric 0).ball p (r / 2),
            (F.connection t).aah k x ≤ C / t ^ (((k - l : ℕ) : ℝ) / 2)
  aj0 :
    ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      (J : Set ℝ) (F : bY n M J) (s t K : ℝ),
      s ∈ J → t ∈ J → s ≤ t → 0 ≤ K →
      (∀ τ ∈ Set.Icc s t, ∀ x : M, (F.connection τ).iQ x ≤ K) →
      ∀ (x : M) (v : Qb (𝓡 n) x),
      Real.exp (-2 * (n : ℝ) * K * (t - s)) * (F.metric s).inner x v v ≤
          (F.metric t).inner x v v ∧
        (F.metric t).inner x v v ≤
          Real.exp (2 * (n : ℝ) * K * (t - s)) * (F.metric s).inner x v v
  uRp :
    ∀ (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M] [CompactSpace M],
      ∀ (T : ℝ), 0 < T → ∀ F : bY 3 M (Set.Icc 0 T),
      (F.connection 0).ahW →
      ∀ t ∈ Set.Icc 0 T, (F.connection t).ahW
  e4_preservation :
    ∀ (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M] [CompactSpace M],
      ∀ (T : ℝ), 0 < T → ∀ F : bY 3 M (Set.Icc 0 T),
      (F.connection 0).bKS →
      ∀ t ∈ Set.Icc 0 T, (F.connection t).bKS
  ibo :
    ∀ (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M] [Jg M],
      ∀ (T : ℝ), 0 < T → ∀ F : bY 3 M (Set.Icc 0 T),
      (∀ t ∈ Set.Icc 0 T, (F.connection t).ahW) →
      ∀ p : M, (F.connection T).aF p = 0 →
      ∀ t ∈ Set.Icc 0 T, ∀ x : M, (F.connection t).iQ x = 0
  clO :
    ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      [CompactSpace M] (a b : ℝ) (F : bY n M (Set.Ico a b)),
      a < b → 0 < n → ∀ r0 : ℝ, r0 < 0 →
      (∀ x : M, r0 ≤ (F.connection a).aF x) →
      ∀ t ∈ Set.Ico a b, ∀ x : M,
        r0 / (1 - 2 * r0 * (t - a) / (n : ℝ)) ≤ (F.connection t).aF x
  oI8 :
    ∀ (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
      [CompactSpace M] (a b : ℝ) (F : bY 3 M (Set.Ico a b)),
      0 ≤ a → a < b →
      (∀ x : M, -6 / (1 + 4 * a) ≤ (F.connection a).aF x) →
      ∀ t ∈ Set.Ico a b, ∀ x : M,
        -6 / (1 + 4 * t) ≤ (F.connection t).aF x
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qr M] [Qx M]
  [T2Space M] [T3Space M]
variable [SecondCountableTopology M]
noncomputable def bax
    {X : Type u} [Qc X]
    [Qe (Qa ℝ (Fin 3)) X] [Qf (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 M) (i : X → M) : r6 3 X 2 :=
  fun x v ↦ g.inner (i x) (mfderiv (𝓡 3) (𝓡 3) i x (v 0))
    (mfderiv (𝓡 3) (𝓡 3) i x (v 1))
noncomputable def aYV
    {X : Type u} [Qc X]
    [Qe (Qa ℝ (Fin 3)) X] [Qf (𝓡 3) ∞ X]
    (g₀ : RiemannianMetric 3 X) (D₀ : aO g₀)
    (B : r6 3 X 2) (k : ℕ) (x : X) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (g₀.acp (D₀.aaC
      (fun y v ↦ B y v - g₀.inner y (v 0) (v 1)) j) x) ^ 2
noncomputable def avJ
    {F : uO.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI F C origin scale I U)
    (coordinate : e8 → C.carrier) : ℝ → abl := by
  classical
  exact fun s ↦ if hs : s ∈ I then fun z v w ↦
    e.abL s hs (coordinate z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z w)
    else ada s
structure zS (F : uO.{u})
    (t epsilon : ℝ) where
  epsilon_pos : 0 < epsilon
  center : (F.slice t).carrier
  aiy : 0 < (F.connection t).aF center
  scale : ℝ
  iO : 0 < scale
  bII : scale = (F.connection t).aF center ^ (-1 / 2 : ℝ)
  carrier : Set (F.slice t).carrier
  rO : IsOpen carrier
  coordinate : axX epsilon ≃ₜ carrier
  cO : e8 → (F.slice t).carrier
  cO_eq : ∀ z : axX epsilon,
    coordinate z = cO (z.1, (z.2 : ℝ))
  acz :
    Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ cO
      (Set.univ ×ˢ Set.Ioo (-epsilon⁻¹) epsilon⁻¹)
  dD : (F.slice t).carrier → e8
  aa3 : ∀ x ∈ carrier,
    (dD x).2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹
  dD_left : ∀ z : axX epsilon,
    dD (coordinate z) = (z.1, (z.2 : ℝ))
  dD_right : ∀ x ∈ carrier,
    cO (dD x) = x
  afX :
    Qd (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ dD carrier
  lK : Set (F.slice t).carrier
  amF : lK =
    cO '' (Set.univ ×ˢ ({0} : Set ℝ))
  aay : center ∈ lK
  abQ : lK ⊆ carrier
  alC : abI F (F.slice t)
    t (scale⁻¹ ^ 2) (Set.Ioc (-1 : ℝ) 0) carrier
  bWY : ∀ h x, x ∈ carrier →
    alC.aaF 0 h x = (⟨t, x⟩ : F.point)
  aj0 : aiP epsilon (Set.Ioc (-1 : ℝ) 0)
    (avJ alC cO)
structure aBD (g : RiemannianMetric 3 M)
    (D : aO g) (C : ℝ) where
  an2 : 0 < C
  basepoint : M
  carrier : Set M
  arX : carrier = connectedComponent basepoint
  compact : Qu carrier
  topology :
    Nonempty (aDp bay.bFK carrier) ∨
      Nonempty (aDp bay.boG carrier)
  bPk : ∀ x ∈ carrier, ∀ v w : Qb (𝓡 3) x,
    aO.afl g x v w → 0 < D.oH x v w
  a6h : ∀ x ∈ carrier, ∀ v w : Qb (𝓡 3) x,
    aO.afl g x v w →
      C⁻¹ * aem g D carrier < D.oH x v w
  bIJ : ENNReal.ofReal
    (C⁻¹ * sSup (Set.range (fun x : carrier ↦ D.aF x.1 ^ (-1 / 2 : ℝ)))) <
      aog g carrier
  bvH : aog g carrier < ENNReal.ofReal
    (C * sInf (Set.range (fun x : carrier ↦ D.aF x.1 ^ (-1 / 2 : ℝ))))
structure amn (g : RiemannianMetric 3 M)
    (epsilon : ℝ) where
  epsilon_pos : 0 < epsilon
  basepoint : M
  carrier : Set M
  arX : carrier = connectedComponent basepoint
  compact : Qu carrier
  model : l5.{u}
  bSX : Qu (Set.univ : Set model.carrier)
  ctt : IsConnected (Set.univ : Set model.carrier)
  afY : RiemannianMetric 3 model.carrier
  aCP : aO afY
  bPl : ∀ x : model.carrier,
    ∀ v w : Qb (𝓡 3) x,
      aO.afl afY x v w →
        aCP.oH x v w = 1
  forward : model.carrier → M
  inverse : M → model.carrier
  bPm : Set.range forward = carrier
  az5 : Topology.IsOpenEmbedding forward
  aa6 : Qo (𝓡 3) (𝓡 3) ∞ forward
  yF : Qd (𝓡 3) (𝓡 3) ∞ inverse carrier
  tA : Function.LeftInverse inverse forward
  z7 : Set.LeftInvOn forward inverse carrier
  scale : ℝ
  iO : 0 < scale
  aj0 : ∃ bound : ℝ, bound < epsilon ^ 2 ∧
    ∀ x : model.carrier, aYV afY aCP
      (fun y v ↦ scale * bax g forward y v) ⌊epsilon⁻¹⌋₊ x ≤ bound
inductive aRg
    {F : uO.{u}} (t : ℝ) (x : (F.slice t).carrier)
    (epsilon C : ℝ) : Prop
  | b9 (N : zS F t epsilon) (bfG : N.center = x)
  | cap (N : nJ (F.metric t)) (aaX : N.epsilon = epsilon)
      (eOI : N.aan ≤ C) (a9U : N.connection = F.connection t)
      (lks : x ∈ N.core)
  | component (N : aBD (F.metric t) (F.connection t) C)
      (contains : x ∈ N.carrier)
  | round (N : amn (F.metric t) epsilon) (contains : x ∈ N.carrier)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
open scoped Manifold ContDiff Bundle Topology
open Set
namespace PoincareMT
theorem u4Q
    {n : ℕ} {C : Type*} [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
    {g : ℝ → RiemannianMetric n C} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J) {t : ℝ} (ht : t ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J t)
    (x : C) {a b : ℝ → Qa ℝ (Fin n)} {a' b' : Qa ℝ (Fin n)}
    (ha : Qq a a' J t) (hb : Qq b b' J t) :
    Qq (fun s => (g s).inner x (a s) (b s))
      (derivWithin (fun s => (g s).inner x (a t) (b t)) J t +
        (g t).inner x a' (b t) + (g t).inner x (a t) b') J t := by
  let B : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
    fun s => (g s).inner x
  have hB : Qk ℝ ∞ B J := by
    rw [contDiffOn_clm_apply]
    intro u
    rw [contDiffOn_clm_apply]
    intro v s hs
    exact hg.dQ6 hs x u v
  have hd := ((hB t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hv := (hd.clm_apply (hasDerivWithinAt_const t J (a t))).clm_apply
    (hasDerivWithinAt_const t J (b t))
  have heq : derivWithin (fun s => (g s).inner x (a t) (b t)) J t =
      derivWithin B J t (a t) (b t) := by
    simpa only [map_zero, add_zero, add_apply, B] using! hv.derivWithin hJ
  simpa only [add_apply, ← heq, B] using! (hd.clm_apply ha).clm_apply hb
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
structure ao8 (n : ℕ) : Prop where
  jAA : ∀ (M : Type u) [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M] (g : RiemannianMetric n M),
    Nonempty (aO g)
  oNP : ∀ (M : Type u) [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (U : Set M), IsOpen U →
    ∀ (Y : (x : M) → Qb (𝓡 n) x),
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U →
    Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
      (fun x ↦ Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        x (D.connection Y x)) U
  gxk : ∀ (M : Type u) [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g), D.adt
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.aFv
noncomputable section
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {T : ayA K} {C : Type v} [Qc C]
  [Qe (Qa ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
theorem oN2 (e : aFv F T C)
    (t : T.Point) (x : C) (v : Qb (𝓡 n) x) :
    mfderiv (𝓡 n) (gI n) (fun y => e.tol9 (t, y)) x v =
      mfderiv (gI n) (gI n) e.tol9 (t, x) (0, v) := by
  letI : Qg (Qb (𝓡 n) x) :=
    inferInstanceAs (Qg (Qa ℝ (Fin n)))
  letI : Qi ℝ (Qb (𝓡 n) x) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
  letI : Qg (Qb (𝓡∂ 1) t) :=
    inferInstanceAs (Qg (Qa ℝ (Fin 1)))
  letI : Qi ℝ (Qb (𝓡∂ 1) t) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin 1)))
  letI : Qg (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qg (ahC n))
  letI : Qi ℝ (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qi ℝ (ahC n))
  have h := mfderiv_prod_eq_add_apply (p := (t, x))
    (e.smooth.mdifferentiableAt (by simp)) (v := (0, v))
  simpa only [map_zero, zero_add] using h.symm
theorem u4Z (e : aFv F T C)
    (t : T.Point) (x : C) (v : Qb (𝓡 n) x) :
    mfderiv (gI n) 𝓘(ℝ) F.rW (e.tol9 (t, x))
      (mfderiv (𝓡 n) (gI n) (fun y => e.tol9 (t, y)) x v) = 0 := by
  have hs : Qo (𝓡 n) (gI n) ∞
      (fun y => e.tol9 (t, y)) :=
    e.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have heq : (F.rW ∘ (fun y : C => e.tol9 (t, y))) =
      fun _ => t.val := funext fun y => e.asE (t, y)
  have ht : Qo (gI n) 𝓘(ℝ) ∞ F.rW := F.bdJ
  have h := mfderiv_comp_apply (x := x)
    (ht.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)) v
  rw [heq, mfderiv_const] at h
  exact h.symm
def da3 (e : aFv F T C) (t : T.Point) (x : C) :
    Qb (𝓡 n) x →L[ℝ] F.Horizontal (e.tol9 (t, x)) :=
  (F.aou (e.tol9 (t, x))).comp
    (mfderiv (𝓡 n) (gI n) (fun y => e.tol9 (t, y)) x)
theorem lkI (e : aFv F T C)
    (t : T.Point) (x : C) (v : Qb (𝓡 n) x) :
    (e.da3 t x v).val =
      mfderiv (𝓡 n) (gI n) (fun y => e.tol9 (t, y)) x v := by
  let w : F.Horizontal (e.tol9 (t, x)) :=
    ⟨mfderiv (𝓡 n) (gI n) (fun y => e.tol9 (t, y)) x v,
      e.u4Z t x v⟩
  exact congrArg Subtype.val (F.bIL _ w)
theorem oN1 (e : aFv F T C)
    (t : T.Point) (x : C) : Function.Injective (e.da3 t x) := by
  intro v w hvw
  have h := congrArg Subtype.val hvw
  rw [e.lkI, e.lkI,
    e.oN2, e.oN2] at h
  exact congrArg Prod.snd (e.b09 (t, x) h)
def abS (e : aFv F T C) (t : T.Point) (x : C) :
    Qb (𝓡 n) x ≃L[ℝ] F.Horizontal (e.tol9 (t, x)) := by
  letI : Qg (Qb (𝓡 n) x) :=
    inferInstanceAs (Qg (Qa ℝ (Fin n)))
  letI : Qi ℝ (Qb (𝓡 n) x) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
  letI : Qg (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qg (ahC n))
  letI : Qi ℝ (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qi ℝ (ahC n))
  letI : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (Qa ℝ (Fin n)))
  letI := VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
    F.Horizontal (e.tol9 (t, x))
  exact (LinearEquiv.ofInjectiveOfFinrankEq (e.da3 t x).toLinearMap
    (e.oN1 t x)
    (VectorBundle.finrank_eq ℝ (Qa ℝ (Fin n)) F.Horizontal _).symm).toContinuousLinearEquiv
theorem u4Y (e : aFv F T C)
    (t : T.Point) (x : C) (v : Qb (𝓡 n) x) :
    (e.abS t x v).val =
      mfderiv (𝓡 n) (gI n) (fun y => e.tol9 (t, y)) x v :=
  e.lkI t x v
end
end PoincareMT.aFv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {T : ayA K} {C : Type v} [Qc C]
  [Qe (Qa ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
  {e : aFv F T C}
noncomputable def aQw (G : aX3 e)
    (V : as6 F) (t : T.Point) (x : C) : Qb (𝓡 n) x :=
  (G.abS t x).symm (V (e.tol9 (t, x)))
noncomputable def eOM (G : aX3 e)
    (V : as6 F) (t : T.Point) (x : C) : Qb (𝓡 n) x :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : C → Type _) :=
    ⟨(G.metric t.val).toRiemannianMetric⟩
  mfderiv (𝓡∂ 1) (𝓘(ℝ, Qb (𝓡 n) x))
    (fun s : T.Point ↦ aQw G V s x) t (T.apD t)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace TopologicalSpace.Opens
variable {E : Type*} [Qg E] (U : Opens E)
theorem lv1 (x y : U) : chartAt E x y = y.val := rfl
theorem bAE (x : U) : (chartAt E x).source = univ := by
  simp only [chartAt_eq, chartAt_self_eq, OpenPartialHomeomorph.subtypeRestr_source,
    OpenPartialHomeomorph.refl_source, preimage_univ]
theorem fQb (x y : U) : (chartAt E x).symm y.val = y := by
  rw [← U.lv1 x y]
  exact (chartAt E x).left_inv (by rw [U.bAE]; exact mem_univ y)
theorem dov (x : U) : (chartAt E x).target = (U : Set E) := by
  ext z
  constructor
  · intro hz
    have hval := (chartAt E x).right_inv hz
    rw [U.lv1] at hval
    exact hval ▸ ((chartAt E x).symm z).property
  · intro hz
    have hmem : (⟨z, hz⟩ : U) ∈ (chartAt E x).source := by
      rw [U.bAE]
      exact mem_univ _
    exact (chartAt E x).map_source hmem
variable [Qi ℝ E]
theorem vB8 (x y : U) :
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E x).symm y.val = ContinuousLinearMap.id ℝ E := by
  have hy : y.val ∈ (chartAt E x).target := by
    rw [U.dov]
    exact y.property
  have hs : Qh (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E x).symm y.val :=
    ((contMDiffOn_chart_symm (n := ∞) y.val hy).contMDiffAt
      ((chartAt E x).open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hi : Qh (𝓘(ℝ, E)) (𝓘(ℝ, E)) (Subtype.val : U → E)
      ((chartAt E x).symm y.val) :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have heq : (Subtype.val ∘ (chartAt E x).symm) =ᶠ[𝓝 y.val] (id : E → E) := by
    filter_upwards [(chartAt E x).open_target.mem_nhds hy] with z hz
    exact (chartAt E x).right_inv hz
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  rw [mfderiv_comp y.val hi hs, PoincareMT.Proofs.M11.cIN,
    mfderiv_id] at hd
  exact hd
end TopologicalSpace.Opens
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace TopologicalSpace.Opens
variable {E : Type*} [Qg E] (U : Opens E)
noncomputable def bCZ (x : U) (v : E) : U := by
  classical
  exact if h : x.val + v ∈ U then ⟨x.val + v, h⟩ else x
theorem dCm {x : U} {v : E} (h : x.val + v ∈ U) :
    (U.bCZ x v).val = x.val + v := by
  simp only [bCZ, dif_pos h]
theorem cIL (x : U) : U.bCZ x 0 = x := by
  apply Subtype.ext
  rw [U.dCm (by rw [add_zero]; exact x.property), add_zero]
theorem d84 : IsOpen {z : U × E | z.1.val + z.2 ∈ U} :=
  U.isOpen.preimage ((continuous_subtype_val.comp continuous_fst).add continuous_snd)
variable [Qi ℝ E]
theorem dCp :
    Qd ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) ∞
      (fun z : U × E => U.bCZ z.1 z.2) {z | z.1.val + z.2 ∈ U} := by
  have hadd : Qo ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) ∞
      (fun z : U × E => z.1.val + z.2) :=
    (contMDiff_subtype_val.comp contMDiff_fst).add contMDiff_snd
  have hval : Qd ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) ∞
      (Subtype.val ∘ fun z : U × E => U.bCZ z.1 z.2)
      {z | z.1.val + z.2 ∈ U} :=
    hadd.contMDiffOn.congr (fun _ hz => U.dCm hz)
  intro z hz
  exact (ContMDiffWithinAt.subtypeVal_comp_iff U _ _ z).mp (hval z hz)
theorem luG (x : U) (v : E) :
    Qj (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ (fun r : ℝ => U.bCZ x (r • v)) 0 := by
  have hmem : (x, (0 : ℝ) • v) ∈ {z : U × E | z.1.val + z.2 ∈ U} := by
    change x.val + (0 : ℝ) • v ∈ U
    simpa only [zero_smul, add_zero] using x.property
  have hi : Qo (𝓘(ℝ, ℝ)) ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) ∞
      (fun r : ℝ => (x, r • v)) :=
    contMDiff_const.prodMk (contDiff_id.smul contDiff_const).contMDiff
  exact ((U.dCp _ hmem).contMDiffAt
    (U.d84.mem_nhds hmem)).comp 0 hi.contMDiffAt
theorem oYz (x : U) (v : E) :
    mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (fun r : ℝ => U.bCZ x (r • v)) 0 (1 : ℝ) = v := by
  have hf := U.luG x v
  have hc : Qo (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (Subtype.val : U → E) :=
    contMDiff_subtype_val
  have hd := ((hc.mdifferentiable (by simp) _).hasMFDerivAt.comp 0
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt.hasDerivAt
  have am5 : Qp (fun r : ℝ => x.val + r • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x.val
  have hval : Qp (fun r : ℝ => (U.bCZ x (r • v)).val) v 0 := by
    apply am5.congr_of_eventuallyEq
    have iJ : {r : ℝ | x.val + r • v ∈ U} ∈ 𝓝 0 :=
      (U.isOpen.preimage (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
        (by
          change x.val + (0 : ℝ) • v ∈ U
          simpa only [zero_smul, add_zero] using x.property)
    filter_upwards [iJ] with r hr
    exact U.dCm hr
  have h := hd.unique hval
  rw [PoincareMT.Proofs.M11.cIN] at h
  change mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (fun r : ℝ => U.bCZ x (r • v)) 0
    (1 : ℝ) = v at h
  exact h
end TopologicalSpace.Opens
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace TopologicalSpace.Opens
variable {E : Type*} [Qg E] [Qi ℝ E]
theorem vBU (U : Opens E) {f : ℝ → U} {s : ℝ}
    (hf : Qh (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) f s) :
    mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) f s (1 : ℝ) = deriv (fun t => (f t).val) s := by
  have hi : Qh (𝓘(ℝ, E)) (𝓘(ℝ, E)) (Subtype.val : U → E) (f s) :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have hd := mfderiv_comp_apply s hi hf (1 : ℝ)
  rw [PoincareMT.Proofs.M11.cIN, mfderiv_eq_fderiv] at hd
  change fderiv ℝ (fun t => (f t).val) s (1 : ℝ) =
    mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) f s (1 : ℝ) at hd
  exact hd.symm
theorem oZo (U : Opens E)
    {f : ℝ → U} {J : Set ℝ} {s : ℝ}
    (hf : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) f J s)
    (hJ : UniqueDiffWithinAt ℝ J s) :
    mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) f J s (1 : ℝ) =
      derivWithin (fun t => (f t).val) J s := by
  have hi : Qh (𝓘(ℝ, E)) (𝓘(ℝ, E)) (Subtype.val : U → E) (f s) :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have hd := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp_mfderivWithin s hi hf hJ.uniqueMDiffWithinAt)
  rw [PoincareMT.Proofs.M11.cIN, mfderivWithin_eq_fderivWithin] at hd
  change fderivWithin ℝ (fun t => (f t).val) J s (1 : ℝ) =
    mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) f J s (1 : ℝ) at hd
  exact hd.symm
end TopologicalSpace.Opens
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem wrn
    (D : aO g) (V : (x : M) → Qb (𝓡 n) x) (c : ℝ)
    (hV : ∀ x, ∀ v : Qb (𝓡 n) x, D.connection V x v = c • v)
    (X Y : (x : M) → Qb (𝓡 n) x) (x : M)
    (hX : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% X) x)
    (hY : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Y) x) :
    D.abO X Y V x = 0 := by
  have hXY (Z : (y : M) → Qb (𝓡 n) y) :
      (fun y => D.connection V y (Z y)) = c • Z := funext fun y => hV y (Z y)
  rw [abO, hXY, hXY,
    D.connection.isCovariantDerivativeOn.smul_const c hY,
    D.connection.isCovariantDerivativeOn.smul_const c hX, hV]
  simp only [smul_apply]
  rw [← smul_sub, D.connection.torsion_eq_zero_iff.mp D.aTg hX hY,
    sub_self]
theorem lHZ
    (D : aO g) (hD : D.adt)
    (V : (x : M) → Qb (𝓡 n) x)
    (bhe : Qo (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V)) (c : ℝ)
    (hV : ∀ x, ∀ v : Qb (𝓡 n) x, D.connection V x v = c • v)
    (x : M) (u v : Qb (𝓡 n) x) :
    D.curvature x u v (V x) = 0 := by
  let X := FiberBundle.extend (Qa ℝ (Fin n)) u
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) v
  obtain ⟨U, hU, hX⟩ := FiberBundle.exists_contMDiffOn_extend
    (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) u
  obtain ⟨W, hW, hY⟩ := FiberBundle.exists_contMDiffOn_extend
    (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) v
  obtain ⟨S, hSsub, hSopen, hxS⟩ := mem_nhds_iff.mp (inter_mem hU hW)
  have kq := hD.2.2.2.2 S hSopen X Y V
    (hX.mono (hSsub.trans inter_subset_left))
    (hY.mono (hSsub.trans inter_subset_right)) bhe.contMDiffOn x hxS
  have hzero := D.wrn V c hV X Y x
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) u)
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) v)
  simpa only [X, Y, FiberBundle.extend_apply_self] using kq.symm.trans hzero
theorem ll6
    (D : aO g) (hD : D.adt)
    (V : (x : M) → Qb (𝓡 n) x)
    (bhe : Qo (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V)) (c : ℝ)
    (hV : ∀ x, ∀ v : Qb (𝓡 n) x, D.connection V x v = c • v)
    (x : M) (u v w : Qb (𝓡 n) x) :
    D.jW x u v w (V x) = 0 := by
  rw [jW, D.lHZ hD V bhe c hV]
  simp
end PoincareMT.aO
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X}
instance ae67 (mK : ap7 p) :
    Qr (AsymptoticCone p mK) := borel _
instance ae68 (mK : ap7 p) :
    Qx (AsymptoticCone p mK) := ⟨rfl⟩
def lIB (p : X) (L : ℝ) : Set X :=
  Set.range (fun a : ℝ≥0 × awm p => ai6 a.2 (a.1 * L))
theorem wtv
    (mK : ap7 p) [Nonempty (awm p)]
    {L : ℝ} (hL : 0 < L) :
    ∃ π : X → AsymptoticCone p mK,
      (∀ a : ℝ≥0 × awm p,
        π (ai6 a.2 (a.1 * L)) = aZY mK a) ∧
      Qz (L.toNNReal⁻¹) π (lIB p L) := by
  classical
  let e := fun a : ℝ≥0 × awm p => ai6 a.2 (a.1 * L)
  let v := aZY mK
    (0, Classical.choice (inferInstance : Nonempty (awm p)))
  let π := fun x : X => if hx : x ∈ Set.range e then
    aZY mK (Classical.choose hx) else v
  have hπ (a : ℝ≥0 × awm p) :
      π (e a) = aZY mK a := by
    have ha : e a ∈ Set.range e := ⟨a, rfl⟩
    simp only [π, dif_pos ha]
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    have h := jMs mK
      (Classical.choose ha).2 a.2 (Classical.choose ha).1 a.1 hL
    change dist _ _ ≤ dist (e (Classical.choose ha)) (e a) / L at h
    simpa only [Classical.choose_spec ha, dist_self, zero_div] using h
  refine ⟨π, hπ, LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
  rw [hπ, hπ, NNReal.coe_inv, Real.coe_toNNReal _ hL.le]
  simpa only [inv_mul_eq_div] using
    jMs mK a.2 b.2 a.1 b.1 hL
theorem wtw
    (mK : ap7 p) {L : ℝ} (hL : 0 < L)
    (π : X → AsymptoticCone p mK)
    (hπ : ∀ a : ℝ≥0 × awm p,
      π (ai6 a.2 (a.1 * L)) = aZY mK a) :
    π '' (lIB p L ∩ Metric.ball p L) =
      {z : AsymptoticCone p mK | alk mK z < 1} := by
  have hdist (r : ℝ≥0) (γ : awm p) :
      dist (ai6 γ (r * L)) p = r * L := by
    have h := cm4 γ (mul_nonneg r.coe_nonneg hL.le) le_rfl
    simpa only [b6D, sub_zero, abs_of_nonneg
      (mul_nonneg r.coe_nonneg hL.le)] using h
  ext z
  constructor
  · rintro ⟨x, ⟨⟨a, rfl⟩, hx⟩, rfl⟩
    rw [hπ]
    change a.1 < 1
    have hx' : (a.1 : ℝ) * L < L := by simpa only [Metric.mem_ball, hdist] using hx
    exact_mod_cast (mul_lt_iff_lt_one_left hL).mp hx'
  · intro hz
    obtain ⟨a, rfl⟩ := cBB mK z
    obtain ⟨γ, hγ⟩ := dTB mK a.2
    refine ⟨ai6 γ (a.1 * L), ⟨⟨(a.1, γ), rfl⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, hdist]
      change a.1 < 1 at hz
      have hz' : (a.1 : ℝ) < 1 := by exact_mod_cast hz
      nlinarith
    · rw [hπ (a.1, γ)]
      simp only [aZY, hγ, Prod.mk.eta]
theorem wtx
    [Qr X] [Qx X]
    (mK : ap7 p) [Nonempty (awm p)]
    (n : ℕ) {L : ℝ} (hL : 0 < L) :
    Measure.euclideanHausdorffMeasure n
      {z : AsymptoticCone p mK | alk mK z < 1} ≤
      (ENNReal.ofReal L)⁻¹ ^ n * Measure.euclideanHausdorffMeasure n (Metric.ball p L) := by
  obtain ⟨π, hπ, zO⟩ := wtv mK hL
  rw [← wtw mK hL π hπ]
  calc
    _ ≤ ((L.toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) ^ n *
        Measure.euclideanHausdorffMeasure n (lIB p L ∩ Metric.ball p L) :=
      Poincare.dx2.eJb
        (zO.mono inter_subset_left) n
    _ ≤ (ENNReal.ofReal L)⁻¹ ^ n * Measure.euclideanHausdorffMeasure n (Metric.ball p L) := by
      rw [ENNReal.coe_inv (by positivity : L.toNNReal ≠ 0), ENNReal.ofReal]
      gcongr
      exact inter_subset_right
end Poincare.air.alU
end
end
section
noncomputable section
open Set
open scoped Topology NNReal
namespace Poincare.air.alU
variable {X Y : Type*} [MetricSpace X] [Qc Y] {p : X}
theorem pjU (mK : ap7 p)
    (F : Qs Y (AsymptoticCone p mK)) (f : Y → ℝ)
    (aoS : ∀ x ∈ F.source,
      (alk mK (F x) : ℝ) ^ 2 / 2 = f x)
    {x : Y} (hx : x ∈ F.source) :
    alk mK (F x) = 1 ↔ f x = 1 / 2 := by
  have h := aoS x hx
  constructor
  · intro hr
    rw [hr] at h
    norm_num at h
    exact h.symm
  · intro hf
    apply NNReal.coe_injective
    change (alk mK (F x) : ℝ) = 1
    nlinarith [(alk mK (F x)).coe_nonneg]
def wsJ (mK : ap7 p)
    (F : Qs Y (AsymptoticCone p mK)) (f : Y → ℝ)
    (aoS : ∀ x ∈ F.source,
      (alk mK (F x) : ℝ) ^ 2 / 2 = f x) :
    {x : Y // x ∈ F.source ∧ f x = 1 / 2} ≃ₜ
      {z : at4 p mK // z.1 ∈ F.target} where
  toFun x := ⟨⟨F x, (pjU mK F f aoS x.2.1).mpr
    x.2.2⟩, F.map_source x.2.1⟩
  invFun z := ⟨F.symm z.1.1, F.map_target z.2, by
    apply (pjU mK F f aoS (F.map_target z.2)).mp
    rw [F.right_inv z.2]
    exact z.1.2⟩
  left_inv x := by
    apply Subtype.ext
    exact F.left_inv x.2.1
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact F.right_inv z.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact F.continuousOn.comp_continuous continuous_subtype_val (fun x => x.2.1)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact F.continuousOn_symm.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun z => z.2)
theorem wsI (mK : ap7 p)
    (F : Qs Y (AsymptoticCone p mK)) :
    IsOpen {z : at4 p mK |
      z.1 ∈ F.target} :=
  F.open_target.preimage continuous_subtype_val
end Poincare.air.alU
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {Q : Type*} [Qc Q]
    [Qe (Qa ℝ (Fin n)) Q] [Qf (𝓡 n) ∞ Q]
    {M : ℕ → Type*} [∀ k, Qc (M k)]
    [∀ k, Qe (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qf (𝓡 n) ∞ (M k)]
theorem wwD
    (g : ∀ k, RiemannianMetric n (M k)) (g₀ : RiemannianMetric n Q)
    (V : TopologicalSpace.Opens Q) (A : ∀ k, Q → M k)
    (hA : ∀ᶠ k in atTop, Jd (𝓡 n) (𝓡 n) ∞ (A k) V) :
    ∃ G : ℕ → RiemannianMetric n V,
      ∀ᶠ k in atTop,
        Qo (𝓡 n) (𝓡 n) ∞ (fun y : V => A k y) ∧
        ∀ (x : V) (v w : Qb (𝓡 n) x),
        (G k).inner x v w = (g k).inner (A k x)
          (mfderiv (𝓡 n) (𝓡 n) (fun y : V => A k y) x v)
          (mfderiv (𝓡 n) (𝓡 n) (fun y : V => A k y) x w) := by
  classical
  have hlocal {k : ℕ} (hk : Jd (𝓡 n) (𝓡 n) ∞ (A k) V) :
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (fun y : V => A k y) := by
    intro x
    exact (Poincare.auM (𝓡 n) V x).comp (𝓡 n) (M k) (hk x)
  let fallback := g₀.atF Subtype.val
    (Poincare.auM (𝓡 n) V)
  let G : ℕ → RiemannianMetric n V := fun k =>
    if hk : Jd (𝓡 n) (𝓡 n) ∞ (A k) V then
      (g k).atF (fun y : V => A k y) (hlocal hk)
    else fallback
  refine ⟨G, ?_⟩
  filter_upwards [hA] with k hk
  refine ⟨(hlocal hk).contMDiff, fun x v w => ?_⟩
  simp only [G, dif_pos hk, eod]
theorem jMA
    {N P : Type*} [Qc N] [Qc P]
    [Qe (Qa ℝ (Fin n)) N]
    [Qe (Qa ℝ (Fin n)) P]
    [Qf (𝓡 n) ∞ N] [Qf (𝓡 n) ∞ P]
    (g : RiemannianMetric n N) (h : RiemannianMetric n P) (a : P → N)
    (ha : Qo (𝓡 n) (𝓡 n) ∞ a)
    (d7 : ∀ (x : P) (v w : Qb (𝓡 n) x),
      h.inner x v w = g.inner (a x)
        (mfderiv (𝓡 n) (𝓡 n) a x v) (mfderiv (𝓡 n) (𝓡 n) a x w))
    (φ : Qa ℝ (Fin n) → P) {x : Qa ℝ (Fin n)}
    (hφ : Qj (𝓡 n) (𝓡 n) ∞ φ x) :
    h.c7 φ x = g.c7 (a ∘ φ) x := by
  have hd := mfderiv_comp x (ha.mdifferentiable (by simp) (φ x))
    (hφ.mdifferentiableAt (by simp))
  ext v w
  change h.inner (φ x) (mfderiv (𝓡 n) (𝓡 n) φ x v)
    (mfderiv (𝓡 n) (𝓡 n) φ x w) = _
  rw [d7]
  simp only [c7, hd, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.bilinearComp_apply]
  rfl
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators Topology
open Filter
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem zpq
    {E : Type*} [Qg E] [Qi ℝ E]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (B : ℝ → E →L[ℝ] E →L[ℝ] ℝ) (t : ℝ)
    (hB : ∀ i j, Qv ℝ (fun s => B s (b i) (b j)) t)
    (u v : E) :
    deriv (fun s => B s u v) t =
      ∑ i, ∑ j, (b.repr u i * b.repr v j) * deriv (fun s => B s (b i) (b j)) t := by
  classical
  have hexpand (s : ℝ) : B s u v =
      ∑ i, ∑ j, (b.repr u i * b.repr v j) * B s (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_assoc]
    rw [Finset.sum_comm]
    congr 1
    ext i
    congr 1
    ext j
    ring
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (hB i j).hasDerivAt.const_mul (b.repr u i * b.repr v j)))
  simpa only [← hexpand] using hd.deriv
theorem zpk
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {α : Type*} {l : Filter α} {J : Set ℝ}
    (aa1 : α → ℝ → RiemannianMetric n M) (g : ℝ → RiemannianMetric n M)
    (hseq : ∀ k, ahF (aa1 k) J) (hg : ahF g J)
    (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J) (x : M)
    (h : ∀ a b : Fin n,
      Tendsto (fun k => deriv (fun s => (aa1 k s).c7
        (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x)
        (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)) t) l
        (𝓝 (deriv (fun s => (g s).c7
          (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x)
          (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) t)))
    (u v : Qb (𝓡 n) x) :
    Tendsto (fun k => deriv (fun s => (aa1 k s).inner x u v) t) l
      (𝓝 (deriv (fun s => (g s).inner x u v) t)) := by
  classical
  let c := extChartAt (𝓡 n) x
  let p := c x
  have hp : c.symm p = x := c.left_inv (mem_extChartAt_source x)
  have hi : (mfderiv (𝓡 n) (𝓡 n) c.symm p).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) (mem_extChartAt_target x)
  obtain ⟨e, he⟩ := hi
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have heval (G : ℝ → RiemannianMetric n M) (s : ℝ) :
      (G s).c7 c.symm p (e.symm u) (e.symm v) =
        (G s).inner x u v := by
    change (G s).inner (c.symm p)
      (mfderiv (𝓡 n) (𝓡 n) c.symm p (e.symm u))
      (mfderiv (𝓡 n) (𝓡 n) c.symm p (e.symm v)) = _
    rw [← he]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (fun y : M => (G s).inner y u v) hp
  have hdiff (G : ℝ → RiemannianMetric n M) (hG : ahF G J)
      (a d : Fin n) :
      Qv ℝ (fun s => (G s).c7 c.symm p (b a) (b d)) t := by
    change Qv ℝ (fun s => (G s).inner (c.symm p)
      (mfderiv (𝓡 n) (𝓡 n) c.symm p (b a))
      (mfderiv (𝓡 n) (𝓡 n) c.symm p (b d))) t
    exact (hG.jn6 hJ ht _ _ _).differentiableAt
  have heq (G : ℝ → RiemannianMetric n M) (hG : ahF G J) :=
    zpq b (fun s => (G s).c7 c.symm p) t
      (hdiff G hG) (e.symm u) (e.symm v)
  simp only [heval] at heq
  simp_rw [heq _ hg, heq _ (hseq _)]
  apply tendsto_finsetSum
  intro a _
  apply tendsto_finsetSum
  intro d _
  exact (h a d).const_mul _
end PoincareMT.RiemannianMetric
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem lyD {g : RiemannianMetric n M}
    (D D' : aO g) (x : M) :
    CovariantDerivative.difference D.connection D'.connection x = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have hv := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) v
  have hdiff := IsCovariantDerivativeOn.difference_apply
    D.connection.isCovariantDerivativeOnUniv D'.connection.isCovariantDerivativeOnUniv
    (Set.mem_univ x) hv
  rw [FiberBundle.extend_apply_self] at hdiff
  change CovariantDerivative.difference D.connection D'.connection x v =
    D.connection (FiberBundle.extend (Qa ℝ (Fin n)) v) x -
      D'.connection (FiberBundle.extend (Qa ℝ (Fin n)) v) x at hdiff
  change CovariantDerivative.difference D.connection D'.connection x v = 0
  rw [hdiff, D.jHR D' _ hv, sub_self]
theorem fQZ
    {g g' : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J)
    (hg' : RiemannianMetric.ahF g' J)
    (D : (t : ℝ) → aO (g t))
    (D' : (t : ℝ) → aO (g' t)) :
    Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ]
          Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        (E := fun x : M => Qb (𝓡 n) x →L[ℝ]
          Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x)
        p.2 (CovariantDerivative.difference
          (D p.1).connection (D' p.1).connection p.2)) (J ×ˢ Set.univ) := by
  intro p hp
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p.2
  have hep : p.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p.2
  let frame (a : Qa ℝ (Fin n)) (x : M) : Qb (𝓡 n) x :=
    e.symmL ℝ x a
  have hframe (a : Qa ℝ (Fin n)) : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (frame a)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff (IB := (𝓡 n)) (n := ∞)]
    refine (contMDiffOn_const (c := a)).congr ?_
    intro x hx
    simpa [frame, Trivialization.symmL_apply _ hx] using
      congrArg Prod.snd (e.apply_mk_symm hx a)
  let C (q : ℝ × M) : Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n))
      (Qb (𝓡 n)) (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
      (fun x => Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x)
      p.2 q.2 p.2 q.2
      (CovariantDerivative.difference (D q.1).connection (D' q.1).connection q.2)
  have hbase : ∀ᶠ q in 𝓝[J ×ˢ (Set.univ : Set M)] p, q.2 ∈ e.baseSet :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hep))
  have cQ : J ×ˢ e.baseSet ∈ 𝓝[J ×ˢ (Set.univ : Set M)] p := by
    filter_upwards [self_mem_nhdsWithin, hbase] with q hq hqe
    exact ⟨hq.1, hqe⟩
  have hC : Jc (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) ∞
      C (J ×ˢ Set.univ) p := by
    apply dSw.mpr
    intro a
    apply dSw.mpr
    intro b
    have hs₁ := contMDiffOn_connection_family_apply hg D e.open_baseSet
      (frame a) (frame b) (hframe a) (hframe b)
    have hs₂ := contMDiffOn_connection_family_apply hg' D' e.open_baseSet
      (frame a) (frame b) (hframe a) (hframe b)
    have hc₁ := (Bundle.contMDiffWithinAt_totalSpace.mp
      ((hs₁ p ⟨hp.1, hep⟩).mono_of_mem_nhdsWithin cQ)).2
    have hc₂ := (Bundle.contMDiffWithinAt_totalSpace.mp
      ((hs₂ p ⟨hp.1, hep⟩).mono_of_mem_nhdsWithin cQ)).2
    apply (hc₁.sub hc₂).congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [hbase] with q hq
    dsimp [C]
    rw [inCoordinates_apply_eq₂
      (F₁ := EuclideanSpace ℝ (Fin n)) (F₂ := EuclideanSpace ℝ (Fin n))
      (F₃ := EuclideanSpace ℝ (Fin n))
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := TangentSpace (𝓡 n)) hq hq hq]
    rw [← Trivialization.symmL_apply (R := ℝ) e hq a,
      ← Trivialization.symmL_apply (R := ℝ) e hq b]
    have ha := ((hframe a).contMDiffAt
      (e.open_baseSet.mem_nhds hq)).mdifferentiableAt (by simp)
    have hdiff := IsCovariantDerivativeOn.difference_apply
      (D q.1).connection.isCovariantDerivativeOnUniv
      (D' q.1).connection.isCovariantDerivativeOnUniv (Set.mem_univ q.2) ha
    change CovariantDerivative.difference (D q.1).connection (D' q.1).connection q.2
      (frame a q.2) = (D q.1).connection (frame a) q.2 -
        (D' q.1).connection (frame a) q.2 at hdiff
    change e.linearMapAt ℝ q.2
      (CovariantDerivative.difference (D q.1).connection (D' q.1).connection q.2
        (frame a q.2) (frame b q.2)) = _
    rw [hdiff, sub_apply, map_sub]
    simp only [Trivialization.linearMapAt_apply, if_pos hq]
    rfl
  let F : ℝ × M → TotalSpace (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
      (fun x => Qb (𝓡 n) x →L[ℝ]
        Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x) :=
    fun q => TotalSpace.mk' (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) q.2
      (CovariantDerivative.difference (D q.1).connection (D' q.1).connection q.2)
  exact (contMDiffWithinAt_hom_bundle F (s := J ×ˢ Set.univ) (x₀ := p)).mpr
    ⟨contMDiffWithinAt_snd, hC⟩
end PoincareMT.bY.Local
end
section
open scoped Manifold ContDiff Bundle Topology
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem vQu
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J)
    (D : (t : ℝ) → aO (g t))
    {U : Set M} (hU : IsOpen U)
    (X Y Z W : (x : M) → Qb (𝓡 n) x)
    (hX : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    (hW : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) U) :
    Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2
        ((D p.1).abO X Y Z p.2) (W p.2)) (J ×ˢ U) := by
  let : Qf (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  have hpair
      (A B : (p : ℝ × M) → Qb (𝓡 n) p.2)
      (hA : Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (fun p => TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (A p)) (J ×ˢ U))
      (hB : Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (fun p => TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (B p)) (J ×ˢ U)) :
      Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p => (g p.1).inner p.2 (A p) (B p)) (J ×ˢ U) := by
    have hp := ContMDiffOn.clm_bundle_apply₂
      (F₁ := Qa ℝ (Fin n)) (F₂ := Qa ℝ (Fin n)) (F₃ := ℝ)
      (E₁ := fun x : M => Qb (𝓡 n) x)
      (E₂ := fun x : M => Qb (𝓡 n) x) (E₃ := fun _ : M => ℝ)
      (ψ := fun p : ℝ × M => (g p.1).inner p.2) (b := Prod.snd)
      (hg.mono (Set.prod_mono subset_rfl (subset_univ U))) hA hB
    intro p hpU
    exact (Bundle.contMDiffWithinAt_totalSpace.mp (hp p hpU)).2
  have hW' : Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (W p.2))
      (J ×ˢ U) := hW.comp contMDiffOn_snd (fun _ hp => hp.2)
  have hYZ := contMDiffOn_connection_family_apply hg D hU Z Y hZ hY
  have hXZ := contMDiffOn_connection_family_apply hg D hU Z X hZ hX
  have hXW := contMDiffOn_connection_family_apply hg D hU W X hW hX
  have hYW := contMDiffOn_connection_family_apply hg D hU W Y hW hY
  have hbr : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (VectorField.mlieBracket (𝓡 n) X Y)) U := by
    intro x hx
    exact ((hX.contMDiffAt (hU.mem_nhds hx)).mlieBracket_vectorField
      (m := ⊤) (n := ⊤) (hY.contMDiffAt (hU.mem_nhds hx)) (by simp)).contMDiffWithinAt
  have vQ0 := contMDiffOn_connection_family_apply hg D hU Z
    (VectorField.mlieBracket (𝓡 n) X Y) hZ hbr
  have hdf := eRh
    (f := fun t x => (g t).inner x ((D t).connection Z x (Y x)) (W x))
    hU (hpair _ _ hYZ hW') X hX
  have hdh := eRh
    (f := fun t x => (g t).inner x ((D t).connection Z x (X x)) (W x))
    hU (hpair _ _ hXZ hW') Y hY
  have hsum := (((hdf.sub (hpair _ _ hYZ hXW)).sub hdh).add
    (hpair _ _ hXZ hYW)).sub (hpair _ _ vQ0 hW')
  apply hsum.congr
  intro p hp
  have o4o := (hW.contMDiffAt (hU.mem_nhds hp.2)).mdifferentiableAt (by simp)
  have vQ1 := ((D p.1).baN hU Y Z hY hZ).contMDiffAt
    (hU.mem_nhds hp.2)
  have vQ2 := ((D p.1).baN hU X Z hX hZ).contMDiffAt
    (hU.mem_nhds hp.2)
  simp only [Pi.add_apply]
  rw [(D p.1).cbs X (fun x => (D p.1).connection Z x (Y x)) W
      (vQ1.mdifferentiableAt (by simp)) o4o,
    (D p.1).cbs Y (fun x => (D p.1).connection Z x (X x)) W
      (vQ2.mdifferentiableAt (by simp)) o4o]
  delta aO.abO
  simp only [map_sub, sub_apply]
  ring
end PoincareMT.bY.Local
end
section
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem o34
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (X Y Z : (x : M) → Qb (𝓡 n) x)
    (hX : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    D.abO X Y Z x +
      D.abO Y Z X x +
      D.abO Z X Y x = 0 := by
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Qf (𝓡 n) (minSmoothness ℝ 3) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (3 : ℕ∞ω))))
  let N := fun (A B : (y : M) → Qb (𝓡 n) y) y =>
    D.connection B y (A y)
  let L := VectorField.mlieBracket (𝓡 n) (M := M)
  let S := fun A : (y : M) → Qb (𝓡 n) y =>
    Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U
  have hmd (A : (y : M) → Qb (𝓡 n) y) (hA : S A)
      {y : M} (hy : y ∈ U) :
      Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% A) y :=
    (hA.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hN (A B : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) : S (N A B) :=
    D.baN hU A B hA hB
  have hL (A B : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) : S (L A B) := by
    intro y hy
    exact ((hA.contMDiffAt (hU.mem_nhds hy)).mlieBracket_vectorField
      (hB.contMDiffAt (hU.mem_nhds hy)) (m := ⊤) (n := ⊤) (by simp)).contMDiffWithinAt
  have htors (A B : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) {y : M} (hy : y ∈ U) :
      N A B y - N B A y = L A B y :=
    (D.connection.torsion_eq_zero_iff.mp D.aTg)
      (hmd A hA hy) (hmd B hB hy)
  have hc := D.connection.isCovariantDerivativeOn (s := univ)
  have hsub (A B : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (v : Qb (𝓡 n) x) :
      D.connection (A - B) x v = D.connection A x v - D.connection B x v := by
    have heq := congrArg (fun C => C v)
      (hc.add (hmd _ (hA.sub_section hB) hx) (hmd B hB hx))
    rw [sub_add_cancel] at heq
    exact eq_sub_iff_add_eq.mpr heq.symm
  have hcyc (A B C : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) :
      N A (N B C) x - N A (N C B) x - N (L B C) A x = L A (L B C) x := by
    have heq := (hc.mono (subset_univ U)).congr_of_eqOn
      (hmd _ ((hN B C hB hC).sub_section (hN C B hC hB)) hx)
      (hmd _ (hL B C hB hC) hx) (hU.mem_nhds hx)
      (fun y hy => htors B C hB hC hy)
    have happ := congrArg (fun C => C (A x)) heq
    rw [hsub _ _ (hN B C hB hC) (hN C B hC hB)] at happ
    change N A (N B C) x - N A (N C B) x = N A (L B C) x at happ
    rw [happ]
    exact htors A (L B C) hA (hL B C hB hC) hx
  have htwo : (minSmoothness ℝ 2 : ℕ∞ω) ≤ ∞ := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (ENat.LEInfty.out (m := (2 : ℕ∞ω)))
  have hj := VectorField.leibniz_identity_mlieBracket_apply (I := 𝓡 n)
    ((hX.contMDiffAt (hU.mem_nhds hx)).of_le htwo)
    ((hY.contMDiffAt (hU.mem_nhds hx)).of_le htwo)
    ((hZ.contMDiffAt (hU.mem_nhds hx)).of_le htwo)
  have hneg : L Y (-L Z X) x = -L Y (L Z X) x := by
    simpa only [neg_one_smul] using
      (VectorField.mlieBracket_const_smul_right (I := 𝓡 n)
        (V := Y) (W := L Z X) (c := (-1 : ℝ)) (hmd _ (hL Z X hZ hX) hx))
  rw [VectorField.mlieBracket_swap_apply (V := VectorField.mlieBracket (𝓡 n) X Y)
      (W := Z), VectorField.mlieBracket_swap (V := X) (W := Z)] at hj
  change L X (L Y Z) x = -L Z (L X Y) x + L Y (-L Z X) x at hj
  rw [hneg] at hj
  delta aO.abO
  change (N X (N Y Z) x - N Y (N X Z) x - N (L X Y) Z x) +
    (N Y (N Z X) x - N Z (N Y X) x - N (L Y Z) X x) +
    (N Z (N X Y) x - N X (N Z Y) x - N (L Z X) Y x) = 0
  calc
    _ = (N X (N Y Z) x - N X (N Z Y) x - N (L Y Z) X x) +
        (N Y (N Z X) x - N Y (N X Z) x - N (L Z X) Y x) +
        (N Z (N X Y) x - N Z (N Y X) x - N (L X Y) Z x) := by module
    _ = L X (L Y Z) x + L Y (L Z X) x + L Z (L X Y) x := by
      rw [hcyc X Y Z hX hY hZ, hcyc Y Z X hY hZ hX, hcyc Z X Y hZ hX hY]
    _ = 0 := by rw [hj]; module
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem jG1
    {g : RiemannianMetric n M} (D : aO g) (x₀ : M)
    (W : (y : M) → Qb (𝓡 n) y) :
    let V := Qa ℝ (Fin n)
    let e := trivializationAt V (Qb (𝓡 n)) x₀
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame b
    let theta := fun (i : Fin n) (y : M) =>
      e.localFrameCoeff (𝓡 n) b i y
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% W) e.baseSet →
    ∀ {x : M} (hx : x ∈ e.baseSet) (i l : Fin n),
      theta l x (D.connection W x (E i x)) =
        mvfderiv (𝓡 n) (fun y => theta l y (W y)) x (E i x) +
          ∑ p, theta l x (D.connection (E p) x (E i x)) *
            theta p x (W x) := by
  classical
  dsimp only
  intro hW x hx i l
  let V := (trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n)) x₀).baseSet
  let e := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n)) x₀
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame b
  let θ := e.localFrameCoeff (𝓡 n) b
  let q := fun (j : Fin n) (Y : (y : M) → Qb (𝓡 n) y) y =>
    θ j y (Y y)
  let N := fun (A B : (y : M) → Qb (𝓡 n) y) y =>
    D.connection B y (A y)
  have hV : IsOpen V := e.open_baseSet
  have hxV : x ∈ V := hx
  let S := fun Y : (y : M) → Qb (𝓡 n) y =>
    Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) V
  have hWS : S W := hW
  have hmd (Y : (y : M) → Qb (𝓡 n) y) (hY : S Y)
      {y : M} (hy : y ∈ V) :
      Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) y :=
    (hY.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)
  have hN (A B : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) : S (N A B) :=
    D.baN hV A B hA hB
  have hE (j : Fin n) : S (E j) := by
    exact (e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b j)
  have bXk (j : Fin n) {y : M} (hy : y ∈ V) :
      E j y = e.basisAt b hy j :=
    e.localFrame_apply_of_mem_baseSet b hy
  have dk2 (Y : (y : M) → Qb (𝓡 n) y) (j : Fin n)
      {y : M} (hy : y ∈ V) :
      θ j y (Y y) = (e.basisAt b hy).repr (Y y) j :=
    e.localFrameCoeff_apply_of_mem_baseSet b hy Y j
  have hq (j : Fin n) (Y : (y : M) → Qb (𝓡 n) y)
      (hY : S Y) :
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q j Y) V :=
    contMDiffOn_localFrameCoeff b hV subset_rfl hY j
  have cFY (j : Fin n) (Y : (y : M) → Qb (𝓡 n) y)
      (hY : S Y) :
      Qh (𝓡 n) 𝓘(ℝ, ℝ) (q j Y) x :=
    ((hq j Y hY).contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
  have hrec (Y : (y : M) → Qb (𝓡 n) y)
      {y : M} (hy : y ∈ V) : Y y = ∑ j, q j Y y • E j y := by
    simpa only [q, dk2 Y _ hy, bXk _ hy] using
      ((e.basisAt b hy).sum_repr (Y y)).symm
  have ikN (j k : Fin n) : θ j x (E k x) = if k = j then 1 else 0 := by
    rw [dk2 (E k) j hxV, bXk k hxV]
    exact Module.Basis.repr_self_apply _ _ _
  have hc := D.connection.isCovariantDerivativeOn (s := Set.univ)
  have cIV (Y : Fin n → (y : M) → Qb (𝓡 n) y)
      (hY : ∀ j, Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% (Y j)) x)
      (v : Qb (𝓡 n) x) :
      D.connection (fun y => ∑ j, Y j y) x v = ∑ j, D.connection (Y j) x v := by
    have aux (s : Finset (Fin n)) :
        D.connection (fun y => ∑ j ∈ s, Y j y) x v =
          ∑ j ∈ s, D.connection (Y j) x v := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change D.connection 0 x v = 0
        rw [hc.zero, zero_apply]
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        change D.connection (Y j + fun y => ∑ k ∈ s, Y k y) x v = _
        rw [hc.add (hY j) (MDifferentiableAt.sum_section fun k _ => hY k),
          add_apply, ih]
    exact aux Finset.univ
  have hNW (A Y : (y : M) → Qb (𝓡 n) y) (hY : S Y) :
      N A Y x = ∑ j, (q j Y x • N A (E j) x +
        mvfderiv (𝓡 n) (q j Y) x (A x) • E j x) := by
    have hs (j : Fin n) : Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (T% ((q j Y) • E j)) x :=
      (cFY j Y hY).smul_section (hmd _ (hE j) hxV)
    have heq := hc.congr_of_eventuallyEq (hmd Y hY hxV)
      (MDifferentiableAt.sum_section fun j _ => hs j) Filter.univ_mem
      (Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) fun y hy => hrec Y hy)
    calc
      _ = D.connection (fun y => ∑ j, q j Y y • E j y) x (A x) :=
        congrArg (fun T => T (A x)) heq
      _ = ∑ j, D.connection ((q j Y) • E j) x (A x) :=
        cIV (fun j => (q j Y) • E j) hs (A x)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [N, add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply] using
          congrArg (fun T => T (A x))
            (hc.leibniz (hmd _ (hE j) hxV) (cFY j Y hY))
  have hcoeff (A Y : (y : M) → Qb (𝓡 n) y) (hY : S Y) (j : Fin n) :
      θ j x (N A Y x) = mvfderiv (𝓡 n) (q j Y) x (A x) +
        ∑ k, q k Y x * θ j x (N A (E k) x) := by
    rw [hNW A Y hY]
    simp only [map_sum, map_add, map_smul, smul_eq_mul, ikN,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_univ j)]
    exact add_comm _ _
  simpa only [N, q, E, θ, mul_comm] using hcoeff (E i) W hWS l
end PoincareMT.bY.Local
end
section
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem o30
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (X Y Z W : (x : M) → Qb (𝓡 n) x)
    (hX : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    (hW : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) U)
    {x : M} (hx : x ∈ U) :
    let dR := fun
        (A B C E : (y : M) → Qb (𝓡 n) y) (y : M) =>
      D.connection (fun z => D.abO B C E z) y (A y) -
        D.abO
          (fun z => D.connection B z (A z)) C E y -
        D.abO B
          (fun z => D.connection C z (A z)) E y -
        D.abO B C
          (fun z => D.connection E z (A z)) y
    dR X Y Z W x + dR Y Z X W x + dR Z X Y W x = 0 := by
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Qf (𝓡 n) (minSmoothness ℝ 3) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (3 : ℕ∞ω))))
  let N := fun (A B : (y : M) → Qb (𝓡 n) y) y =>
    D.connection B y (A y)
  let L := VectorField.mlieBracket (𝓡 n) (M := M)
  let R := fun (A B C : (y : M) → Qb (𝓡 n) y) y =>
    D.abO A B C y
  let S := fun A : (y : M) → Qb (𝓡 n) y =>
    Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U
  have hmd (A : (y : M) → Qb (𝓡 n) y) (hA : S A)
      {y : M} (hy : y ∈ U) :
      Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% A) y :=
    (hA.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hN (A B : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) : S (N A B) :=
    D.baN hU A B hA hB
  have hL (A B : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) : S (L A B) := by
    intro y hy
    exact ((hA.contMDiffAt (hU.mem_nhds hy)).mlieBracket_vectorField
      (hB.contMDiffAt (hU.mem_nhds hy)) (m := ⊤) (n := ⊤) (by simp)).contMDiffWithinAt
  have htors (A B : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) : N A B x - N B A x = L A B x :=
    (D.connection.torsion_eq_zero_iff.mp D.aTg)
      (hmd A hA hx) (hmd B hB hx)
  have hc := D.connection.isCovariantDerivativeOn (s := univ)
  have hsub (A B : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (v : Qb (𝓡 n) x) :
      D.connection (A - B) x v = D.connection A x v - D.connection B x v := by
    have heq := congrArg (fun C => C v)
      (hc.add (hmd _ (hA.sub_section hB) hx) (hmd B hB hx))
    rw [sub_add_cancel] at heq
    exact eq_sub_iff_add_eq.mpr heq.symm
  have o9 (A B C E : (y : M) → Qb (𝓡 n) y)
      (hB : S B) (hC : S C) (hE : S E) :
      N A (R B C E) x = N A (N B (N C E)) x -
        N A (N C (N B E)) x - N A (N (L B C) E) x := by
    change D.connection ((N B (N C E) - N C (N B E)) - N (L B C) E)
      x (A x) = _
    rw [hsub _ _ ((hN B _ hB (hN C E hC hE)).sub_section
      (hN C _ hC (hN B E hB hE))) (hN _ E (hL B C hB hC) hE),
      hsub _ _ (hN B _ hB (hN C E hC hE)) (hN C _ hC (hN B E hB hE))]
  have htwo : (minSmoothness ℝ 2 : ℕ∞ω) ≤ ∞ := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (ENat.LEInfty.out (m := (2 : ℕ∞ω)))
  have hj := VectorField.leibniz_identity_mlieBracket_apply (I := 𝓡 n)
    ((hX.contMDiffAt (hU.mem_nhds hx)).of_le htwo)
    ((hY.contMDiffAt (hU.mem_nhds hx)).of_le htwo)
    ((hZ.contMDiffAt (hU.mem_nhds hx)).of_le htwo)
  have hneg : L Y (-L Z X) x = -L Y (L Z X) x := by
    simpa only [neg_one_smul] using
      (VectorField.mlieBracket_const_smul_right (I := 𝓡 n)
        (V := Y) (W := L Z X) (c := (-1 : ℝ)) (hmd _ (hL Z X hZ hX) hx))
  rw [VectorField.mlieBracket_swap_apply (V := VectorField.mlieBracket (𝓡 n) X Y)
      (W := Z), VectorField.mlieBracket_swap (V := X) (W := Z)] at hj
  change L X (L Y Z) x = -L Z (L X Y) x + L Y (-L Z X) x at hj
  rw [hneg] at hj
  have cHw : L X (L Y Z) x + L Y (L Z X) x + L Z (L X Y) x = 0 := by
    rw [hj]
    module
  have hcomm :
      (N X (R Y Z W) x - R Y Z (N X W) x + R X (L Y Z) W x) +
      (N Y (R Z X W) x - R Z X (N Y W) x + R Y (L Z X) W x) +
      (N Z (R X Y W) x - R X Y (N Z W) x + R Z (L X Y) W x) = 0 := by
    rw [o9 X Y Z W hY hZ hW, o9 Y Z X W hZ hX hW,
      o9 Z X Y W hX hY hW]
    calc
      _ = -D.connection W x (L X (L Y Z) x + L Y (L Z X) x + L Z (L X Y) x) := by
        dsimp only [R, aO.abO, N, L]
        simp only [map_add]
        module
      _ = 0 := by rw [cHw, map_zero, neg_zero]
  have hp (A B C : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) :
      R (N A B) C W x + R C (N B A) W x = R (L A B) C W x := by
    have hT := dNC D hU C W hW hx
    have hAB := hN A B hA hB
    have hBA := hN B A hB hA
    have hadd := hT.add (hmd _ (hAB.sub_section hBA) hx) (hmd _ hBA hx)
    rw [sub_add_cancel] at hadd
    have bZt : R (N A B - N B A) C W x =
        R (N A B) C W x - R (N B A) C W x :=
      eq_sub_iff_add_eq.mpr hadd.symm
    have heq := hT.pointwise (hmd _ (hAB.sub_section hBA) hx)
      (hmd _ (hL A B hA hB) hx) (htors A B hA hB)
    calc
      _ = R (N A B) C W x - R (N B A) C W x := by
        simp only [R, bLa D C (N B A) W x, sub_eq_add_neg]
      _ = R (N A B - N B A) C W x := bZt.symm
      _ = R (L A B) C W x := heq
  have bn1 :
      (R (N X Y) Z W x + R Y (N X Z) W x +
        R (N Y Z) X W x + R Z (N Y X) W x +
        R (N Z X) Y W x + R X (N Z Y) W x) +
      (R X (L Y Z) W x + R Y (L Z X) W x + R Z (L X Y) W x) = 0 := by
    calc
      _ = (R (N X Y) Z W x + R Z (N Y X) W x) +
          (R (N Y Z) X W x + R X (N Z Y) W x) +
          (R (N Z X) Y W x + R Y (N X Z) W x) +
          (R X (L Y Z) W x + R Y (L Z X) W x + R Z (L X Y) W x) := by module
      _ = 0 := by
        rw [hp X Y Z hX hY, hp Y Z X hY hZ, hp Z X Y hZ hX]
        dsimp only [R]
        rw [bLa D (L X Y) Z W x,
          bLa D (L Y Z) X W x,
          bLa D (L Z X) Y W x]
        module
  change (N X (R Y Z W) x - R (N X Y) Z W x - R Y (N X Z) W x -
      R Y Z (N X W) x) +
    (N Y (R Z X W) x - R (N Y Z) X W x - R Z (N Y X) W x -
      R Z X (N Y W) x) +
    (N Z (R X Y W) x - R (N Z X) Y W x - R X (N Z Y) W x -
      R X Y (N Z W) x) = 0
  calc
    _ = ((N X (R Y Z W) x - R Y Z (N X W) x + R X (L Y Z) W x) +
        (N Y (R Z X W) x - R Z X (N Y W) x + R Y (L Z X) W x) +
        (N Z (R X Y W) x - R X Y (N Z W) x + R Z (L X Y) W x)) -
        ((R (N X Y) Z W x + R Y (N X Z) W x +
          R (N Y Z) X W x + R Z (N Y X) W x +
          R (N Z X) Y W x + R X (N Z Y) W x) +
          (R X (L Y Z) W x + R Y (L Z X) W x + R Z (L X Y) W x)) := by module
    _ = 0 := by rw [hcomm, bn1, sub_self]
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace PoincareMT.jqJ
variable {P Z K : Type*}
  [Qg P] [Qi ℝ P] [FiniteDimensional ℝ P]
  [Qg Z] [Qi ℝ Z]
  [Qc K] [CompactSpace K]
theorem oiR
    (ev : ℝ → K) (hev : Qw ev) (f : P → C(K, Z))
    {p : P} {t : ℝ} {s : Set ℝ} (L : P →L[ℝ] C(K, Z)) (v : Z)
    (hf : HasFDerivAt f L p)
    (ht : Qq (fun a => f p (ev a)) v s t) :
    HasFDerivWithinAt (fun q : ℝ × P => f q.2 (ev q.1))
      ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod
        ((ContinuousMap.evalCLM ℝ (ev t)).comp L)) (s ×ˢ univ) (t, p) := by
  let ell := 𝓝[s ×ˢ univ] (t, p)
  let A : ℝ → P →L[ℝ] Z := fun a => (ContinuousMap.evalCLM ℝ (ev a)).comp L
  have hA : Qw A := continuous_clm_apply.mpr fun w => (L w).continuous.comp hev
  have hfst : Tendsto (Prod.fst : ℝ × P → ℝ) ell (𝓝[s] t) := by
    simpa only [ell, nhdsWithin_prod_eq, nhdsWithin_univ] using
      (tendsto_fst : Tendsto (Prod.fst : ℝ × P → ℝ)
        ((𝓝[s] t) ×ˢ 𝓝 p) (𝓝[s] t))
  have hsnd : Tendsto (Prod.snd : ℝ × P → P) ell (𝓝 p) := by
    simpa only [ell, nhdsWithin_prod_eq, nhdsWithin_univ] using
      (tendsto_snd : Tendsto (Prod.snd : ℝ × P → P)
        ((𝓝[s] t) ×ˢ 𝓝 p) (𝓝 p))
  have v2y : (fun q : ℝ × P => q.2 - p) =O[ell] (fun q => q - (t, p)) :=
    isBigO_of_le ell fun q => norm_snd_le (q - (t, p))
  have v2z : (fun q : ℝ × P => q.1 - t) =O[ell] (fun q => q - (t, p)) :=
    isBigO_of_le ell fun q => norm_fst_le (q - (t, p))
  have ag1 :
      (fun q : ℝ × P => (f q.2 - f p - L (q.2 - p)) (ev q.1)) =o[ell]
        (fun q => q - (t, p)) := by
    have heval :
        (fun q : ℝ × P => (f q.2 - f p - L (q.2 - p)) (ev q.1)) =O[ell]
          (fun q => f q.2 - f p - L (q.2 - p)) :=
      isBigO_of_le ell fun q => (f q.2 - f p - L (q.2 - p)).norm_coe_le_norm (ev q.1)
    exact heval.trans_isLittleO ((hf.isLittleO.comp_tendsto hsnd).trans_isBigO v2y)
  have be4 :
      (fun q : ℝ × P => (A q.1 - A t) (q.2 - p)) =o[ell]
        (fun q => q - (t, p)) := by
    apply IsLittleO.of_bound
    intro eps oQ
    have lZ : ∀ᶠ a in 𝓝 t, ‖A a - A t‖ < eps := by
      have hc := hA.continuousAt (Metric.ball_mem_nhds (A t) oQ)
      change ∀ᶠ a in 𝓝 t, A a ∈ Metric.ball (A t) eps at hc
      simpa only [Metric.mem_ball, dist_eq_norm] using hc
    filter_upwards [(hfst.mono_right nhdsWithin_le_nhds) lZ] with q hq
    exact ((A q.1 - A t).le_opNorm (q.2 - p)).trans
      (mul_le_mul hq.le (norm_snd_le (q - (t, p))) (norm_nonneg _) oQ.le)
  have htime :
      (fun q : ℝ × P => f p (ev q.1) - f p (ev t) - (q.1 - t) • v) =o[ell]
        (fun q => q - (t, p)) :=
    (ht.hasFDerivWithinAt.isLittleO.comp_tendsto hfst).trans_isBigO v2z
  apply HasFDerivWithinAt.of_isLittleO
  apply ((ag1.add be4).add htime).congr_left
  intro q
  change ((f q.2 - f p - L (q.2 - p)) (ev q.1) +
      (A q.1 - A t) (q.2 - p)) +
      (f p (ev q.1) - f p (ev t) - (q.1 - t) • v) =
    f q.2 (ev q.1) - f p (ev t) - ((q.1 - t) • v + (L (q.2 - p)) (ev t))
  simp only [A, ContinuousMap.sub_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply]
  abel
section v2A
variable [Ji Z] {T : ℝ}
def o8J (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, Z)) : C(Icc (0 : ℝ) T, Z) :=
  ⟨fun t => ∫ s in (0 : ℝ)..t, IccExtend hT f s, by
    have hc : Qw (IccExtend hT f) := f.continuous.comp continuous_projIcc
    have hv := v2B (x₀ := (0 : Z)) (T := T) hc.continuousOn
    have hcont : Qw (fun t : Icc (0 : ℝ) T =>
        dC0 (0 : Z) (IccExtend hT f) t) :=
      hv.comp_continuous continuous_subtype_val (fun t => t.2)
    exact hcont.congr (fun t => by simp only [dC0, zero_add])⟩
theorem v2C (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, Z)) :
    ‖o8J hT f‖ ≤ T * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg f))).mpr
  intro t
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (t : ℝ)) (fun s _ => f.norm_coe_le_norm (projIcc 0 T hT s))
  change ‖∫ s in (0 : ℝ)..(t : ℝ), IccExtend hT f s‖ ≤ T * ‖f‖
  calc
    _ ≤ ‖f‖ * |(t : ℝ) - 0| := hbound
    _ = (t : ℝ) * ‖f‖ := by rw [sub_zero, abs_of_nonneg t.2.1, mul_comm]
    _ ≤ T * ‖f‖ := mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg f)
def dC8 (hT : 0 ≤ T) :
    C(Icc (0 : ℝ) T, Z) →L[ℝ] C(Icc (0 : ℝ) T, Z) :=
  LinearMap.mkContinuous
    { toFun := o8J hT
      map_add' := by
        intro f g
        ext t
        exact intervalIntegral.integral_add
          ((f.continuous.comp continuous_projIcc).intervalIntegrable _ _)
          ((g.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      map_smul' := by
        intro c f
        ext t
        exact intervalIntegral.integral_smul c (IccExtend hT f) }
    T (v2C hT)
theorem oiQ (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, Z))
    (t : Icc (0 : ℝ) T) :
    dC8 hT f t = ∫ s in (0 : ℝ)..t, IccExtend hT f s := rfl
theorem oiP (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, Z)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Qq (IccExtend hT (dC8 hT f)) (f ⟨t, ht⟩)
      (Icc (0 : ℝ) T) t := by
  have hc : Qw (IccExtend hT f) := f.continuous.comp continuous_projIcc
  have hd := ilg (x₀ := (0 : Z)) hc.continuousOn ht
  have heq : EqOn (IccExtend hT (dC8 hT f))
      (dC0 (0 : Z) (IccExtend hT f)) (Icc (0 : ℝ) T) := by
    intro a ha
    rw [IccExtend_of_mem hT _ ha]
    simp only [oiQ, dC0, zero_add]
  rw [IccExtend_of_mem hT f ht] at hd
  exact hd.congr_of_mem heq ht
end v2A
section v2D
variable {d : ℕ} {A : Type*} (J : A → Type*) [∀ a, Fintype (J a)]
  {T : ℝ} (hT : 0 < T)
def euV (V : Fin d → C(K, Z)) : (Fin d → ℝ) →L[ℝ] C(K, Z) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (V i)
theorem o7J (V : Fin d → C(K, Z)) (w : Fin d → ℝ) (x : K) :
    euV V w x = ∑ i, w i • V i x := by
  simp [euV]
theorem vZX
    {Omega : Set (Fin d → ℝ)} (aoV : IsOpen Omega)
    (U : A → (Fin d → ℝ) → C(Icc (0 : ℝ) T, Z))
    (next : A → Fin d → A) (select : (a : A) → J a → A)
    (R : (a : A) → ((Fin d → ℝ) × (J a → Z)) → Z)
    (hR : ∀ a, ContDiff ℝ ∞ (R a))
    (oD : ∀ a p, p ∈ Omega → HasFDerivAt (U a)
      (euV (fun i => U (next a i) p)) p)
    (htime : ∀ a p, p ∈ Omega → ∀ t, t ∈ Icc (0 : ℝ) T →
      Qq (fun s => U a p (projIcc 0 T hT.le s))
        (R a (p, fun j => U (select a j) p (projIcc 0 T hT.le t)))
        (Icc (0 : ℝ) T) t) :
    ∀ a, Qk ℝ ∞ (fun q : ℝ × (Fin d → ℝ) =>
      U a q.2 (projIcc 0 T hT.le q.1)) (Icc (0 : ℝ) T ×ˢ Omega) := by
  let f : A → (ℝ × (Fin d → ℝ)) → Z :=
    fun a q => U a q.2 (projIcc 0 T hT.le q.1)
  let S : A → (ℝ × (Fin d → ℝ)) → Z :=
    fun a q => R a (q.2, fun j => f (select a j) q)
  let D : A → (ℝ × (Fin d → ℝ)) → (ℝ × (Fin d → ℝ)) →L[ℝ] Z :=
    fun a q => (ContinuousLinearMap.toSpanSingleton ℝ (S a q)).coprod
      ((ContinuousMap.evalCLM ℝ (projIcc 0 T hT.le q.1)).comp
        (euV (fun i => U (next a i) q.2)))
  have hdiff : ∀ a q, q ∈ Icc (0 : ℝ) T ×ˢ Omega →
      HasFDerivWithinAt (f a) (D a q) (Icc (0 : ℝ) T ×ˢ Omega) q := by
    intro a q hq
    have hd := oiR (projIcc 0 T hT.le) continuous_projIcc
      (U a) (euV (fun i => U (next a i) q.2)) (S a q)
      (oD a q.2 hq.2) (htime a q.2 hq.2 q.1 hq.1)
    exact hd.mono (prod_mono_right (subset_univ Omega))
  have hbase : ∀ a, Qm (f a) (Icc (0 : ℝ) T ×ˢ Omega) := by
    intro a
    have hu : Qm (U a) Omega :=
      fun p hp => (oD a p hp).continuousAt.continuousWithinAt
    have he : Qw (projIcc 0 T hT.le) := continuous_projIcc
    have hpair : Qm (fun q : ℝ × (Fin d → ℝ) =>
        (U a q.2, projIcc 0 T hT.le q.1)) (Icc (0 : ℝ) T ×ˢ Omega) :=
      ((hu.comp continuous_snd.continuousOn (fun q hq => hq.2)).prodMk
        (he.comp continuous_fst).continuousOn)
    exact continuous_eval.comp_continuousOn hpair
  have hs : Jh ℝ (Icc (0 : ℝ) T ×ˢ Omega) :=
    (uniqueDiffOn_Icc hT).prod aoV.uniqueDiffOn
  have hall : ∀ k : ℕ, ∀ a, Qk ℝ k (f a) (Icc (0 : ℝ) T ×ˢ Omega) := by
    intro k
    induction k with
    | zero => exact fun a => contDiffOn_zero.mpr (hbase a)
    | succ k ih =>
      intro a
      have hsource : Qk ℝ k (S a) (Icc (0 : ℝ) T ×ˢ Omega) :=
        (contDiff_infty.mp (hR a) k).comp_contDiffOn
          (contDiffOn_snd.prodMk (contDiffOn_pi.mpr (fun j => ih (select a j))))
      have hD : Qk ℝ k (D a) (Icc (0 : ℝ) T ×ˢ Omega) := by
        apply contDiffOn_clm_apply.mpr
        intro w
        have hsum : Qk ℝ k
            (fun q => ∑ i : Fin d, w.2 i • f (next a i) q) (Icc (0 : ℝ) T ×ˢ Omega) :=
          ContDiffOn.sum fun i _ => (ih (next a i)).const_smul (w.2 i)
        have l7 := (hsource.const_smul w.1).add hsum
        convert l7 using 1
        funext q
        change w.1 • S a q + euV (fun i => U (next a i) q.2)
          w.2 (projIcc 0 T hT.le q.1) = _
        rw [o7J]
      have hsucc := (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs).mpr
        ⟨by simp, D a, hD, hdiff a⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hsucc
  exact fun a => contDiffOn_infty.mpr (fun k => hall k a)
end v2D
end PoincareMT.jqJ
end
end
section
open scoped BigOperators
namespace PoincareMT.bY.Local
theorem vNE
    {X I D H A S M : Type*} [Qc X]
    [Fintype I] [Fintype D] [Fintype H] [Fintype A] [Fintype S]
    (s : Finset M) (K : M → Set X)
    (hK : ∀ a ∈ s, Qu (K a))
    (cD : M → X → I → D → ℝ)
    (cH : M → X → I → H → ℝ)
    (cA : M → X → I → A → ℝ)
    (cS : M → X → I → S → ℝ)
    (hcD : ∀ a ∈ s, ∀ i d, Qm (fun x => cD a x i d) (K a))
    (hcH : ∀ a ∈ s, ∀ i h, Qm (fun x => cH a x i h) (K a))
    (hcA : ∀ a ∈ s, ∀ i j, Qm (fun x => cA a x i j) (K a))
    (hcS : ∀ a ∈ s, ∀ i k, Qm (fun x => cS a x i k) (K a)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ s, ∀ x ∈ K a,
        (∑ i, ∑ d, (cD a x i d) ^ 2) +
          (∑ i, ∑ h, (cH a x i h) ^ 2) +
            (∑ i, ∑ j, (cA a x i j) ^ 2) +
              (∑ i, ∑ k, (cS a x i k) ^ 2) ≤ C := by
  let B := D ⊕ (H ⊕ (A ⊕ S))
  let c : M → X → I → B → ℝ := fun a x i q =>
    Sum.elim (cD a x i) (Sum.elim (cH a x i) (Sum.elim (cA a x i) (cS a x i))) q
  have hc : ∀ a ∈ s, ∀ i b, Qm (fun x => c a x i b) (K a) := by
    intro a ha i b
    cases b with
    | inl d =>
        simpa [c] using hcD a ha i d
    | inr b =>
        cases b with
        | inl h =>
            simpa [c] using hcH a ha i h
        | inr b =>
            cases b with
            | inl j =>
                simpa [c] using hcA a ha i j
            | inr k =>
                simpa [c] using hcS a ha i k
  obtain ⟨C, hC, hbound⟩ :=
    o3j s K hK c hc
  refine ⟨C, hC, ?_⟩
  intro a ha x hx
  have vNF := hbound a ha x hx
  simpa [B, c, Fintype.sum_sum_type, Finset.sum_add_distrib,
    add_assoc, add_left_comm, add_comm] using vNF
end PoincareMT.bY.Local
end
section
open scoped Manifold ContDiff Bundle Topology
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem vOe
    {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (X Y : (x : M) → Qb (𝓡 n) x)
    (hX : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    {x : M} (hx : x ∈ U) :
    mvfderiv (𝓡 n) f x (VectorField.mlieBracket (𝓡 n) X Y x) =
      mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y (Y y)) x (X x) -
        mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y (X y)) x (Y x) := by
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let e := extChartAt (𝓡 n) x
  have hex : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  have he0 : e x ∈ e.target := mem_extChartAt_target x
  have he (q : Qa ℝ (Fin n)) (hq : q ∈ e.target) :
      Qj 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) ∞ e.symm q :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).contMDiffAt
      (extChartAt_target_mem_nhds' hq)
  have hei (q : Qa ℝ (Fin n)) (hq : q ∈ e.target) :
      (mfderiv 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) e.symm q).IsInvertible := by
    simpa only [(𝓡 n).range_eq_univ, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hq)
  have b5z : mfderiv 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) e.symm (e x) =
      ContinuousLinearMap.id ℝ (Qb (𝓡 n) (e x)) := by
    simpa only [(𝓡 n).range_eq_univ, mfderivWithin_univ] using!
      (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
  have hfx := hf.contMDiffAt (hU.mem_nhds hx)
  have o3p : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (e.symm (e x)) := by
    simpa only [hex] using hfx
  let h : Qa ℝ (Fin n) → ℝ := f ∘ e.symm
  let V : Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
    fun q => VectorField.mpullback 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) e.symm X q
  let W : Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
    fun q => VectorField.mpullback 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) e.symm Y q
  have hh : Qt ℝ ∞ h (e x) := (o3p.comp (e x) (he _ he0)).contDiffAt
  have aaL (Z : (y : M) → Qb (𝓡 n) y)
      (hZ : Qd (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U) :
      Qt ℝ ∞
        (VectorField.mpullback 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) e.symm Z) (e x) := by
    have vOf : Qj (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) (e.symm (e x)) := by
      simpa only [hex] using hZ.contMDiffAt (hU.mem_nhds hx)
    exact contMDiffAt_vectorSpace_iff_contDiffAt.mp
      (vOf.mpullback_vectorField_preimage (he _ he0) (hei _ he0) (by simp))
  have hdir (Z : (y : M) → Qb (𝓡 n) y)
      (hZ : Qd (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U) :
      Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => mvfderiv (𝓡 n) f y (Z y)) x := by
    have hd := ContMDiffAt.clm_apply_of_inCoordinates (b₁ := id) (b₂ := f)
      (hfx.mfderiv_const (m := ∞) (n := ∞) (by simp))
      (hZ.contMDiffAt (hU.mem_nhds hx)) hfx
    convert (Bundle.contMDiffAt_totalSpace.mp hd).2 using 1
    funext y
    simp only [trivializationAt_model_space_apply]
    rfl
  have hU' : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    (he _ he0).continuousAt.preimage_mem_nhds (by simpa only [hex] using hU.mem_nhds hx)
  have aeF (Z : (y : M) → Qb (𝓡 n) y) :
      (fun q => fderiv ℝ h q
        (VectorField.mpullback 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) e.symm Z q))
        =ᶠ[𝓝 (e x)] (fun q => mvfderiv (𝓡 n) f (e.symm q) (Z (e.symm q))) := by
    filter_upwards [hU', extChartAt_target_mem_nhds (I := 𝓡 n) x] with q hqU hq
    have hfd := (hf.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
    rw [← mfderiv_eq_fderiv]
    change mvfderiv 𝓘(ℝ, Qa ℝ (Fin n)) (f ∘ e.symm) q _ = _
    rw [mvfderiv_comp q hfd ((he q hq).mdifferentiableAt (by simp)),
      VectorField.mpullback_apply, ContinuousLinearMap.comp_apply,
      (hei q hq).self_apply_inverse]
  have o9 (Z : (y : M) → Qb (𝓡 n) y)
      (hZ : Qd (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
      (a : Qa ℝ (Fin n)) :
      fderiv ℝ (fun q => fderiv ℝ h q
        (VectorField.mpullback 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) e.symm Z q))
        (e x) a = mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y (Z y)) x a := by
    rw [(aeF Z).fderiv_eq, ← mfderiv_eq_fderiv]
    change mvfderiv 𝓘(ℝ, Qa ℝ (Fin n))
      ((fun y => mvfderiv (𝓡 n) f y (Z y)) ∘ e.symm) (e x) a = _
    rw [mvfderiv_comp_apply_of_eq (e x) ((hdir Z hZ).mdifferentiableAt (by simp))
      ((he _ he0).mdifferentiableAt (by simp)) hex a, b5z]
    rfl
  have hval (Z : (y : M) → Qb (𝓡 n) y) :
      VectorField.mpullback 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) e.symm Z (e x) = Z x := by
    have hinv :
        ((mfderiv 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) e.symm (e x)).inverse
          (Z (e.symm (e x))) : Qa ℝ (Fin n)) = Z (e.symm (e x)) := by
      simpa only [(𝓡 n).range_eq_univ, mfderivWithin_univ] using!
        (mfderivWithin_extChartAt_symm_inverse_apply (I := 𝓡 n)
          (x := x) (Z (e.symm (e x))))
    have hvalue : (Z (e.symm (e x)) : Qa ℝ (Fin n)) = Z x :=
      congrArg (fun y => (Z y : Qa ℝ (Fin n))) hex
    exact hinv.trans hvalue
  have hdf : fderiv ℝ h (e x) = mvfderiv (𝓡 n) f x := by
    rw [← mfderiv_eq_fderiv]
    change mvfderiv 𝓘(ℝ, Qa ℝ (Fin n)) (f ∘ e.symm) (e x) = _
    rw [mvfderiv_comp (e x) (o3p.mdifferentiableAt (by simp))
      ((he _ he0).mdifferentiableAt (by simp)), b5z]
    change mvfderiv (𝓡 n) f (e.symm (e x)) = mvfderiv (𝓡 n) f x
    rw [hex]
  have hbr : VectorField.mlieBracket (𝓡 n) X Y x =
      VectorField.lieBracket ℝ V W (e x) := by
    delta VectorField.mlieBracket
    rw [VectorField.mlieBracketWithin_apply]
    simp only [(𝓡 n).range_eq_univ, Set.preimage_univ, Set.inter_univ,
      VectorField.mpullbackWithin_univ, mfderiv_extChartAt_self]
    change (ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))).inverse
      (VectorField.lieBracketWithin ℝ V W Set.univ (e x)) = _
    rw [ContinuousLinearMap.inverse_id]
    change VectorField.lieBracketWithin ℝ V W Set.univ (e x) = _
    rw [VectorField.lieBracketWithin_univ]
  have lyG := VectorField.fderiv_apply_lieBracket (V := V) (W := W) hh
    (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    ((aaL Y hY).differentiableAt (by simp))
    ((aaL X hX).differentiableAt (by simp))
  have jf5 := o9 Y hY (V (e x))
  have fDl := o9 X hX (W (e x))
  change fderiv ℝ (fun q => fderiv ℝ h q (W q)) (e x) (V (e x)) = _ at jf5
  change fderiv ℝ (fun q => fderiv ℝ h q (V q)) (e x) (W (e x)) = _ at fDl
  rw [jf5, fDl] at lyG
  have hV : V (e x) = X x := hval X
  have hW : W (e x) = Y x := hval Y
  rw [hV, hW] at lyG
  rw [hbr, ← hdf]
  exact lyG
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem c1C
    (g0 : RiemannianMetric n M)
    {J : Set ℝ} {U : Set M} (hU : IsOpen U)
    (V : ℝ → (x : M) → Qb (𝓡 n) x)
    (hV : Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n)) p.2 (V p.1 p.2)) (J ×ˢ U))
    {t : ℝ} (ht : t ∈ interior J) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g0.toRiemannianMetric⟩
    let cul := fun x => deriv (fun s => V s x) t
    (∀ x ∈ U, Qp (fun s => V s x) (cul x) t) ∧
      Qd (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (fun x => Bundle.TotalSpace.mk'
          (Qa ℝ (Fin n)) x (cul x)) U := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g0.toRiemannianMetric⟩
  let cul := fun x => deriv (fun s => V s x) t
  have hV' := hV.mono (show interior J ×ˢ U ⊆ J ×ˢ U from
    fun _ hp => ⟨interior_subset hp.1, hp.2⟩)
  have hderiv : ∀ x ∈ U, Qp (fun s => V s x) (cul x) t := by
    intro x hx
    have hAt := (hV' (t, x) ⟨ht, hx⟩).contMDiffAt
      ((isOpen_interior.prod hU).mem_nhds ⟨ht, hx⟩)
    have hi : Qj 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun s : ℝ => (s, x)) t := contMDiffAt_id.prodMk contMDiffAt_const
    have aak := hAt.comp t hi
    let e := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) x
    have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    let L := e.continuousLinearEquivAt ℝ x he
    have jU : Qt ℝ ∞ (fun s => L (V s x)) t := by
      have hc := (Bundle.contMDiffAt_totalSpace.mp aak).2.contDiffAt
      change Qt ℝ ∞ (fun s => L (V s x)) t
      exact hc
    have adD := L.symm.contDiff.contDiffAt.comp t jU
    have vNw : Qt ℝ ∞ (fun s => V s x) t := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using adD
    exact (vNw.differentiableAt (by simp)).hasDerivAt
  refine ⟨hderiv, ?_⟩
  intro x hx
  let e := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n)) x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have dQK := (hV' (t, x) ⟨ht, hx⟩).contMDiffAt
    ((isOpen_interior.prod hU).mem_nhds ⟨ht, hx⟩)
  let C : ℝ × M → Qa ℝ (Fin n) := fun q =>
    (e (Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) q.2 (V q.1 q.2))).2
  have vNx : Qj (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, Qa ℝ (Fin n)) ∞ C (t, x) := by
    have hh := (Bundle.contMDiffAt_totalSpace.mp dQK).2
    simpa only [C, e] using hh
  let S : M → ℝ → Qa ℝ (Fin n) := fun y s => C (s, y)
  have hswap : Qj ((𝓡 n).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, Qa ℝ (Fin n)) ∞ (Function.uncurry S) (x, t) :=
    vNx.comp (x, t) (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have hpartial := ContMDiffAt.mfderiv (m := ∞) (n := ∞)
    (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Qa ℝ (Fin n)))
    (M := ℝ) (M' := Qa ℝ (Fin n)) (J := 𝓡 n)
    S (fun _ : M => t) hswap contMDiffAt_const (by simp)
  erw [inTangentCoordinates_model_space (I := 𝓘(ℝ, ℝ))
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))] at hpartial
  have jGQ : Qj (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin n)) ∞
      (fun y => deriv (fun s => C (s, y)) t) x := by
    have hh := hpartial.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
    simpa only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using hh
  have vNy : Qj (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin n)) ∞
      (fun y => (e (Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y (cul y))).2) x := by
    apply jGQ.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx, e.open_baseSet.mem_nhds he] with y hyU hye
    let L := e.continuousLinearEquivAt ℝ y hye
    have hd := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hderiv y hyU)
    exact hd.deriv.symm
  exact ((Bundle.contMDiffAt_section x).mpr vNy).contMDiffWithinAt
end PoincareMT.bY.Local
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Topology ContDiff Bundle BigOperators
noncomputable section
namespace PoincareMT.k0w
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "I" => 𝓡 n
local notation "J" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 n)
def bWe {k : ℕ} (c : Fin (k + 1) → ℝ)
    (X : ℝ → (x : M) → Qb I x) (t : ℝ) (x : M) : Qb I x :=
  if 0 ≤ t then X t x else ∑ j, c j • X (csk.boO k j * t) x
theorem o4E {k : ℕ} (c : Fin (k + 1) → ℝ)
    (X : ℝ → (x : M) → Qb I x) {t : ℝ} (ht : 0 ≤ t) (x : M) :
    bWe c X t x = X t x := by
  simp only [bWe, if_pos ht]
theorem fdb {k : ℕ} (c : Fin (k + 1) → ℝ)
    (X : ℝ → (x : M) → Qb I x) {t : ℝ} (ht : t < 0) (x : M) :
    bWe c X t x =
      ∑ j, c j • X (csk.boO k j * t) x := by
  simp only [bWe, if_neg (not_le.mpr ht)]
def ikS (X : ℝ → (x : M) → Qb I x) (p : M) (q : ℝ × M) : E :=
  (trivializationAt E (Qb I) p
    (Bundle.TotalSpace.mk' E q.2 (X q.1 q.2) : Ql I M)).2
def d9B (X : ℝ → (x : M) → Qb I x) (p : M) (q : ℝ × E) : E :=
  ikS X p (q.1, (extChartAt I p).symm q.2)
theorem vRz {k : ℕ∞}
    (X : ℝ → (x : M) → Qb I x) {T : ℝ}
    (hX : Qd J (ModelWithCorners.prod I 𝓘(ℝ, E)) k
      (fun q : ℝ × M => (Bundle.TotalSpace.mk' E q.2 (X q.1 q.2) : Ql I M))
      (Ico 0 T ×ˢ univ)) (p : M) :
    Qk ℝ k (d9B X p) (Ico 0 T ×ˢ (extChartAt I p).target) := by
  let e := trivializationAt E (Qb I) p
  have hXs := hX.mono (prod_mono subset_rfl (subset_univ (extChartAt I p).source))
  have jU : Qd J 𝓘(ℝ, E) k (ikS X p)
      (Ico 0 T ×ˢ (extChartAt I p).source) := by
    refine ((e.contMDiffOn_iff ?_).mp hXs).2
    intro q hq
    rw [e.mem_source]
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hq.2
  have hinv : Qd 𝓘(ℝ, ℝ × E) J k
      (fun q : ℝ × E => (q.1, (extChartAt I p).symm q.2))
      (Ico 0 T ×ˢ (extChartAt I p).target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm p).comp contDiff_snd.contMDiff.contMDiffOn
        (fun _ hq => hq.2))
  exact (jU.comp hinv (fun _ hq => ⟨hq.1, (extChartAt I p).map_target hq.2⟩)).contDiffOn
theorem vRA {k : ℕ} (c : Fin (k + 1) → ℝ)
    (X : ℝ → (x : M) → Qb I x) (p : M) {q : ℝ × E}
    (hq : q.2 ∈ (extChartAt I p).target) :
    d9B (bWe c X) p q =
      csk.bWe c (d9B X p) q := by
  classical
  let e := trivializationAt E (Qb I) p
  have hbase : (extChartAt I p).symm q.2 ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I p).map_target hq
  by_cases ht : 0 ≤ q.1
  · rw [csk.eLL c
      (d9B X p) ⟨ht, mem_univ _⟩]
    simp only [d9B, ikS, o4E c X ht]
  · rw [csk.fdb c
      (d9B X p) (lt_of_not_ge ht)]
    simp only [d9B, ikS, fdb c X
      (lt_of_not_ge ht), csk.ojj,
      ← (trivializationAt E (TangentSpace I) p).continuousLinearMapAt_apply_of_mem
        (R := ℝ) hbase, map_sum, map_smul]
theorem vRB {k : ℕ} (c : Fin (k + 1) → ℝ)
    (X : ℝ → (x : M) → Qb I x) (p : M) {q : ℝ × M}
    (hq : q.2 ∈ (extChartAt I p).source) :
    ikS (bWe c X) p q =
      csk.bWe c (d9B X p)
        (q.1, extChartAt I p q.2) := by
  rw [← vRA c X p ((extChartAt I p).map_source hq)]
  simp only [d9B, (extChartAt I p).left_inv hq]
theorem vRC (k : ℕ) (c : Fin (k + 1) → ℝ)
    (hc : ∀ m : Fin (k + 1),
      ∑ j, c j * csk.boO k j ^ (m : ℕ) = 1)
    (X : ℝ → (x : M) → Qb I x) {T : ℝ} (hT : 0 < T)
    (hX : Qd J (ModelWithCorners.prod I 𝓘(ℝ, E)) k
      (fun q : ℝ × M => (Bundle.TotalSpace.mk' E q.2 (X q.1 q.2) : Ql I M))
      (Ico 0 T ×ˢ univ)) :
    Qd J (ModelWithCorners.prod I 𝓘(ℝ, E)) k
      (fun q : ℝ × M =>
        (Bundle.TotalSpace.mk' E q.2 (bWe c X q.1 q.2) : Ql I M))
      (Ioo (-T / ((k : ℝ) + 1)) T ×ˢ univ) := by
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_snd, ?_⟩
  have href := csk.k0n k c hc
    (d9B X q.2) hT
    (show IsOpen (extChartAt I q.2).target by simpa using (chartAt E q.2).open_target)
    (vRz X hX q.2)
  have vRD : Qt ℝ k
      (csk.bWe c (d9B X q.2))
      (q.1, extChartAt I q.2 q.2) :=
    href.contDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds hq.1)
      (extChartAt_target_mem_nhds q.2))
  have lC : Qj J 𝓘(ℝ, ℝ × E) k
      (fun z : ℝ × M => (z.1, extChartAt I q.2 z.2)) q := by
    apply (contMDiffAt_prod_module_iff _).mpr
    exact ⟨contMDiffAt_fst, contMDiffAt_extChartAt.comp q contMDiffAt_snd⟩
  have hcomp := vRD.contMDiffAt.comp q lC
  apply hcomp.congr_of_eventuallyEq
  have hsource : ∀ᶠ z : ℝ × M in 𝓝 q, z.2 ∈ (extChartAt I q.2).source :=
    continuous_snd.continuousAt.preimage_mem_nhds
      (by simpa only [extChartAt_source] using
        (chartAt E q.2).open_source.mem_nhds (mem_chart_source E q.2))
  filter_upwards [hsource] with z hz
  exact vRB c X q.2 hz
def fIx (k : ℕ) {T : ℝ} (hT : 0 < T) : ContDiffBump (T / 4) where
  rIn := T / 4
  rOut := T / 4 + T / (4 * ((k : ℝ) + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := lt_add_of_pos_right _ (by positivity)
theorem oji (k : ℕ) {T : ℝ} (hT : 0 < T) :
    tsupport (fIx k hT) ⊆ Ioo (-T / ((k : ℝ) + 1)) T := by
  intro t ht
  rw [(fIx k hT).tsupport_eq] at ht
  have hdist : |t - T / 4| ≤ T / 4 + T / (4 * ((k : ℝ) + 1)) := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, fIx] using ht
  have be0 := abs_le.mp hdist
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have cQ : T / (4 * ((k : ℝ) + 1)) < T / ((k : ℝ) + 1) := by
    have hpos : 0 < T / ((k : ℝ) + 1) := div_pos hT hk
    have heq : T / (4 * ((k : ℝ) + 1)) = (T / ((k : ℝ) + 1)) / 4 := by
      field_simp [ne_of_gt hk]
    rw [heq]
    linarith
  have j4 : T / (4 * ((k : ℝ) + 1)) ≤ T / 4 := by
    apply div_le_div_of_nonneg_left hT.le (by norm_num)
    have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  constructor
  · rw [neg_div]
    linarith
  · linarith
theorem ojk (k : ℕ) {T : ℝ} (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Icc 0 (T / 2)) : fIx k hT t = 1 := by
  apply (fIx k hT).one_of_mem_closedBall
  change dist t (T / 4) ≤ T / 4
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [ht.1, ht.2]
theorem vRE (k : ℕ)
    (X : ℝ → (x : M) → Qb I x) {T : ℝ} (hT : 0 < T)
    (hX : Qd J (ModelWithCorners.prod I 𝓘(ℝ, E)) k
      (fun q : ℝ × M => (Bundle.TotalSpace.mk' E q.2 (X q.1 q.2) : Ql I M))
      (Ico 0 T ×ˢ univ)) :
    ∃ Y : ℝ → (x : M) → Qb I x,
      Qo J (ModelWithCorners.prod I 𝓘(ℝ, E)) k
        (fun q : ℝ × M => (Bundle.TotalSpace.mk' E q.2 (Y q.1 q.2) : Ql I M)) ∧
      ∀ t ∈ Icc 0 (T / 2), ∀ x, Y t x = X t x := by
  obtain ⟨c, hc⟩ := csk.jqU k
  let β := fIx k hT
  let Y := bWe c X
  let Z : ℝ → (x : M) → Qb I x := fun t x => β t • Y t x
  have hY := vRC k c hc X hT hX
  have ahv : Qo J (ModelWithCorners.prod I 𝓘(ℝ, E)) k
      (fun q : ℝ × M => (Bundle.TotalSpace.mk' E q.2 (Z q.1 q.2) : Ql I M)) := by
    intro q
    by_cases hqβ : q.1 ∈ tsupport β
    · have htime := oji k hT hqβ
      have o4G : Qj J (ModelWithCorners.prod I 𝓘(ℝ, E)) k
          (fun z : ℝ × M => (Bundle.TotalSpace.mk' E z.2 (Y z.1 z.2) : Ql I M)) q :=
        hY.contMDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds htime) univ_mem)
      rw [Bundle.contMDiffAt_totalSpace] at o4G ⊢
      refine ⟨contMDiffAt_snd, ?_⟩
      let e := trivializationAt E (Qb I) q.2
      have hscalar : Qj J 𝓘(ℝ, ℝ) k (fun z : ℝ × M => β z.1) q :=
        β.contDiff.contMDiff.contMDiffAt.comp q contMDiffAt_fst
      have hmul := hscalar.smul o4G.2
      apply hmul.congr_of_eventuallyEq
      have hbase : ∀ᶠ z : ℝ × M in 𝓝 q, z.2 ∈ e.baseSet :=
        continuous_snd.continuousAt.preimage_mem_nhds
          (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (Qb I) q.2))
      filter_upwards [hbase] with z hz
      change (e (Bundle.TotalSpace.mk' E z.2 (β z.1 • Y z.1 z.2) : Ql I M)).2 =
        β z.1 • (e (Bundle.TotalSpace.mk' E z.2 (Y z.1 z.2) : Ql I M)).2
      simp only [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz, map_smul]
    · have hzero : Qo J (ModelWithCorners.prod I 𝓘(ℝ, E)) k
          (fun z : ℝ × M => (Bundle.TotalSpace.mk' E z.2 0 : Ql I M)) :=
        (Bundle.contMDiff_zeroSection ℝ (Qb I)).comp contMDiff_snd
      apply hzero.contMDiffAt.congr_of_eventuallyEq
      have dos : ∀ᶠ t in 𝓝 q.1, β t = 0 := notMem_tsupport_iff_eventuallyEq.mp hqβ
      filter_upwards [continuous_fst.continuousAt.eventually dos] with z hz
      simp only [Z, hz, zero_smul]
  refine ⟨Z, ahv, ?_⟩
  intro t ht x
  change β t • bWe c X t x = X t x
  rw [ojk k hT ht, one_smul, o4E c X ht.1]
theorem vRF (k : ℕ)
    (X : ℝ → (x : M) → Qb I x) {T : ℝ} (hT : 0 < T)
    (hX : Qd J (ModelWithCorners.prod I 𝓘(ℝ, E)) k
      (fun q : ℝ × M => (Bundle.TotalSpace.mk' E q.2 (X q.1 q.2) : Ql I M))
      (Ico 0 T ×ˢ univ)) :
    ∃ Y : (q : M × ℝ) → Qb I q.1,
      Qo (ModelWithCorners.prod I 𝓘(ℝ, ℝ)) (ModelWithCorners.prod I 𝓘(ℝ, E)) k
        (fun q : M × ℝ => (Bundle.TotalSpace.mk' E q.1 (Y q) : Ql I M)) ∧
      ∀ t ∈ Icc 0 (T / 2), ∀ x, Y (x, t) = X t x := by
  obtain ⟨Y, hY, hEq⟩ := vRE k X hT hX
  exact ⟨fun q => Y q.2 q.1, hY.comp (contMDiff_snd.prodMk contMDiff_fst), hEq⟩
end PoincareMT.k0w
end
end
section
noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff
universe u
namespace PoincareMT.o4W
section Calculus
variable {E : Type*} [Qg E] [Qi ℝ E] [Ji E]
theorem vSB {F f : ℝ → E} {a b t : ℝ}
    (hf : Qm f (Ico a b))
    (hF : ∀ s ∈ Ico a b, Qq F (f s) (Ico a b) s)
    (ht : t ∈ Ico a b) :
    (∫ s in a..t, f s) = F t - F a := by
  have hsub : Icc a t ⊆ Ico a b := by
    intro s hs
    exact ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hcont : Qm F (Icc a t) := by
    intro s hs
    exact (hF s (hsub hs)).continuousWithinAt.mono hsub
  have hderiv : ∀ s ∈ Ioo a t, Qp F (f s) s := by
    intro s hs
    apply (hF s ⟨hs.1.le, hs.2.trans ht.2⟩).hasDerivAt
    apply mem_of_superset (Ioo_mem_nhds hs.1 (hs.2.trans ht.2))
    intro y hy
    exact ⟨hy.1.le, hy.2⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hderiv
    ((hf.mono hsub).intervalIntegrable_of_Icc ht.1)
theorem vSC {F f : ℝ → E} {a b t : ℝ}
    (hf : Qm f (Ico a b))
    (hF : ∀ s ∈ Ico a b, Qq F (f s) (Ico a b) s)
    (ht : t ∈ Ico a b) :
    F t = F a + ∫ s in a..t, f s := by
  rw [vSB hf hF ht, add_comm, sub_add_cancel]
end Calculus
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem vSD {g₀ : RiemannianMetric n M}
    {metric : ℝ → RiemannianMetric n M} {T : ℝ}
    {source correction : ∀ (s : ℝ) (x : M),
      Qb (𝓡 n) x → Qb (𝓡 n) x → ℝ}
    (z5 : metric 0 = g₀)
    (hcont : ∀ (x : M) (u v : Qb (𝓡 n) x),
      Qm (fun s => source s x u v - correction s x u v) (Ico 0 T))
    (hderiv : ∀ s ∈ Ico 0 T, ∀ (x : M) (u v : Qb (𝓡 n) x),
      Qq (fun r => (metric r).inner x u v)
        (source s x u v - correction s x u v) (Ico 0 T) s)
    (t : ℝ) (ht : t ∈ Ico 0 T) (x : M) (u v : Qb (𝓡 n) x) :
    (metric t).inner x u v = g₀.inner x u v +
      ∫ s in (0 : ℝ)..t, source s x u v - correction s x u v := by
  have h := vSC (hcont x u v)
    (fun s hs => hderiv s hs x u v) ht
  rw [z5] at h
  exact h
end PoincareMT.o4W
namespace PoincareMT.gBf.Certificate
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [SecondCountableTopology M] [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [CompactSpace M]
def toIntegral {g₀ : RiemannianMetric n M} (C : gBf.Certificate g₀)
    (hcont : ∀ (x : M) (u v : Qb (𝓡 n) x),
      Qm (fun s => C.source s x u v - C.dCW s x u v) (Ico 0 C.T)) :
    jHN.Certificate g₀ where
  T := C.T
  hT := C.hT
  metric := C.metric
  connection := C.connection
  smooth := C.smooth
  initial := C.initial
  source := C.source
  dCW := C.dCW
  en7 := hcont
  o4X := o4W.vSD
    C.initial hcont C.ikX
  cancellation := C.cancellation
@[simp] theorem toIntegral_metric {g₀ : RiemannianMetric n M} (C : gBf.Certificate g₀)
    (hcont : ∀ (x : M) (u v : Qb (𝓡 n) x),
      Qm (fun s => C.source s x u v - C.dCW s x u v) (Ico 0 C.T)) :
    (C.toIntegral hcont).metric = C.metric := rfl
end PoincareMT.gBf.Certificate
end
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem ikM
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J)
    {U : Set M} (hU : IsOpen U)
    (V : (p : ℝ × M) → Qb (𝓡 n) p.2)
    (hV : ∀ (S : Set M), IsOpen S → S ⊆ U →
      ∀ (Y : (x : M) → Qb (𝓡 n) x),
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% Y) S →
      Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => (g p.1).inner p.2 (V p) (Y p.2)) (J ×ˢ S)) :
    Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n)) p.2 (V p)) (J ×ˢ U) := by
  intro p hp
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p.2
  have hep : p.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p.2
  let frame (a : Qa ℝ (Fin n)) (x : M) : Qb (𝓡 n) x :=
    e.symmL ℝ x a
  have hframe (a : Qa ℝ (Fin n)) : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (frame a)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff (IB := (𝓡 n)) (n := ∞)]
    refine (contMDiffOn_const (c := a)).congr ?_
    intro x hx
    simpa [frame, Trivialization.symmL_apply _ hx] using
      congrArg Prod.snd (e.apply_mk_symm hx a)
  let G (q : ℝ × M) :
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
    ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n))
      (Qb (𝓡 n)) (Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun x => Qb (𝓡 n) x →L[ℝ] ℝ) p.2 q.2 p.2 q.2
      ((g q.1).inner q.2)
  let B (q : ℝ × M) : Qa ℝ (Fin n) →L[ℝ] ℝ :=
    ((g q.1).inner q.2 (V q)).comp (e.symmL ℝ q.2)
  let C (q : ℝ × M) : Qa ℝ (Fin n) :=
    (e (Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) q.2 (V q))).2
  have hG : Jc (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) ∞
      G (J ×ˢ U) p := by
    have hg' := hg.mono (Set.prod_mono subset_rfl (subset_univ U))
    let H : ℝ × M →
        TotalSpace (Qa ℝ (Fin n) →L[ℝ]
          Qa ℝ (Fin n) →L[ℝ] ℝ)
          (fun x => Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ) :=
      fun q => TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)
    have d7 := (contMDiffWithinAt_hom_bundle H
      (s := J ×ˢ U) (x₀ := p)).mp (hg' p hp)
    simpa [G, H] using d7.2
  have apS (q : ℝ × M) (hq : q.2 ∈ e.baseSet) : (G q).IsInvertible := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(g q.1).toRiemannianMetric⟩
    rw [show G q =
        (e.continuousLinearEquivAt ℝ q.2 hq).arrowCongr
          (1 : ℝ ≃L[ℝ] ℝ) ∘L ((g q.1).inner q.2) ∘L
          (e.continuousLinearEquivAt ℝ q.2 hq).symm by
      ext a b
      dsimp [G]
      rw [inCoordinates_apply_eq₂
        (F₁ := EuclideanSpace ℝ (Fin n))
        (F₂ := EuclideanSpace ℝ (Fin n)) (F₃ := ℝ)
        (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
        (E₃ := fun _ : M => ℝ) hq hq (by simp)]
      simp [e]
      rfl]
    let : FiniteDimensional ℝ (Qb (𝓡 n) q.2) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) q.2
    have hinj : Function.Injective ((g q.1).inner q.2).toLinearMap := by
      intro a b hab
      apply ext_inner_right ℝ
      intro c
      exact congrArg (fun L : Qb (𝓡 n) q.2 →L[ℝ] ℝ => L c) hab
    have hdim : Module.finrank ℝ (Qb (𝓡 n) q.2) =
        Module.finrank ℝ (Qb (𝓡 n) q.2 →L[ℝ] ℝ) := by
      calc
        _ = Module.finrank ℝ (Module.Dual ℝ (Qb (𝓡 n) q.2)) :=
          Subspace.dual_finrank_eq.symm
        _ = _ := (LinearMap.toContinuousLinearMap :
          (Qb (𝓡 n) q.2 →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
            (Qb (𝓡 n) q.2 →L[ℝ] ℝ)).finrank_eq
    have hi : ((g q.1).inner q.2).IsInvertible :=
      ⟨(((g q.1).inner q.2).toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv,
        rfl⟩
    have ays : ((e.continuousLinearEquivAt ℝ q.2 hq).arrowCongr
        (1 : ℝ ≃L[ℝ] ℝ) : (Qb (𝓡 n) q.2 →L[ℝ] ℝ) →L[ℝ]
          (Qa ℝ (Fin n) →L[ℝ] ℝ)).IsInvertible :=
      ContinuousLinearMap.isInvertible_equiv
    have hT : ((e.continuousLinearEquivAt ℝ q.2 hq).symm :
        Qa ℝ (Fin n) →L[ℝ] Qb (𝓡 n) q.2).IsInvertible :=
      ContinuousLinearMap.isInvertible_equiv
    exact ays.comp (hi.comp hT)
  have hinv : Jc (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, (Qa ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] Qa ℝ (Fin n)) ∞
      (fun q => (G q).inverse) (J ×ˢ U) p :=
    ContMDiffAt.comp_contMDiffWithinAt p
      (apS p hep).contDiffAt_map_inverse.contMDiffAt hG
  have hbase : ∀ᶠ q in 𝓝[J ×ˢ U] p, q.2 ∈ e.baseSet :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hep))
  have cQ : J ×ˢ (U ∩ e.baseSet) ∈ 𝓝[J ×ˢ U] p := by
    filter_upwards [self_mem_nhdsWithin, hbase] with q hq hqe
    exact ⟨hq.1, hq.2, hqe⟩
  have hB : Jc (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] ℝ) ∞ B (J ×ˢ U) p := by
    apply dSw.mpr
    intro a
    have hs := hV (U ∩ e.baseSet) (hU.inter e.open_baseSet) inter_subset_left
      (frame a) ((hframe a).mono inter_subset_right)
    exact (hs p ⟨hp.1, hp.2, hep⟩).mono_of_mem_nhdsWithin cQ
  have hGC (q : ℝ × M) (hq : q.2 ∈ e.baseSet) : G q (C q) = B q := by
    ext a
    dsimp [G, B, C]
    rw [inCoordinates_apply_eq₂
      (F₁ := EuclideanSpace ℝ (Fin n))
      (F₂ := EuclideanSpace ℝ (Fin n)) (F₃ := ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun _ : M => ℝ) hq hq (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    change (g q.1).inner q.2
      (e.symm q.2 ((e (TotalSpace.mk' (Qa ℝ (Fin n)) q.2 (V q))).2))
      (e.symm q.2 a) = (g q.1).inner q.2 (V q) (e.symmL ℝ q.2 a)
    rw [e.symm_apply_apply_mk hq, Trivialization.symmL_apply _ hq]
  have hC : Jc (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, Qa ℝ (Fin n)) ∞ C (J ×ˢ U) p := by
    apply (hinv.clm_apply hB).congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [hbase] with q hq
    rw [← hGC q hq]
    symm
    exact congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) =>
      L (C q)) (apS q hq).inverse_comp_self
  exact Bundle.contMDiffWithinAt_totalSpace.mpr ⟨contMDiffWithinAt_snd, hC⟩
section vS8
set_option synthInstance.maxHeartbeats 800000
theorem o5b
    {E F : Type u} [Qg E] [Qi ℝ E]
    [Qg F] [Qi ℝ F]
    {J : Set ℝ} {U : Set E} (k : ℕ) (f : ℝ → E → F)
    (qO : ∀ q : ℕ, Qk ℝ k
      (fun p : ℝ × E => iteratedFDeriv ℝ q (f p.1) p.2) (J ×ˢ U)) :
    ∀ q : ℕ, Qk ℝ k
      (fun p : ℝ × E =>
        iteratedFDeriv ℝ q (fun x => fderiv ℝ (f p.1) x) p.2) (J ×ˢ U) := by
  intro q
  let L : (E [×(q + 1)]→L[ℝ] F) →L[ℝ] (E [×q]→L[ℝ] (E →L[ℝ] F)) :=
    (continuousMultilinearCurryRightEquiv' ℝ q E F)
      |>.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiff ℝ (k : ℕ∞ω) L :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [×(q + 1)]→L[ℝ] F)
      (F := E [×q]→L[ℝ] (E →L[ℝ] F)) L
  have h := hL.comp_contDiffOn (qO (q + 1))
  apply h.congr
  intro p _
  change _ = L (iteratedFDeriv ℝ (q + 1) (f p.1) p.2)
  rw [iteratedFDeriv_succ_eq_comp_right]
  exact ((continuousMultilinearCurryRightEquiv' ℝ q E F).apply_symm_apply _).symm
theorem o5a
    {E F G : Type u} [Qg E] [Qi ℝ E]
    [Qg F] [Qi ℝ F]
    [Qg G] [Qi ℝ G]
    {J : Set ℝ} {U : Set E} (hU : IsOpen U) (k : ℕ)
    (f : ℝ → E → F) (g : ℝ → E → G)
    (hf : ∀ t ∈ J, Qk ℝ ∞ (f t) U)
    (hg : ∀ t ∈ J, Qk ℝ ∞ (g t) U)
    (hfj : ∀ q : ℕ, Qk ℝ k
      (fun p : ℝ × E => iteratedFDeriv ℝ q (f p.1) p.2) (J ×ˢ U))
    (hgj : ∀ q : ℕ, Qk ℝ k
      (fun p : ℝ × E => iteratedFDeriv ℝ q (g p.1) p.2) (J ×ˢ U)) :
    ∀ q : ℕ, Qk ℝ k
      (fun p : ℝ × E =>
        iteratedFDeriv ℝ q (fun x => (f p.1 x, g p.1 x)) p.2) (J ×ˢ U) := by
  intro q
  let L : ((E [×q]→L[ℝ] F) × (E [×q]→L[ℝ] G)) →L[ℝ]
      (E [×q]→L[ℝ] (F × G)) :=
    (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin q => E) F G)
      |>.toContinuousLinearEquiv.toContinuousLinearMap
  have h := L.contDiff.comp_contDiffOn ((hfj q).prodMk (hgj q))
  apply h.congr
  intro p hp
  exact iteratedFDeriv_prodMk
    ((hf p.1 hp.1).contDiffAt (hU.mem_nhds hp.2))
    ((hg p.1 hp.1).contDiffAt (hU.mem_nhds hp.2))
    (show (q : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
theorem o49
    {E F G : Type u} [Qg E] [Qi ℝ E]
    [Qg F] [Qi ℝ F]
    [Qg G] [Qi ℝ G]
    {J : Set ℝ} {U : Set E} {W : Set F}
    (hU : IsOpen U) (hW : IsOpen W) (k : ℕ)
    (f : ℝ → E → F) (dQ : F → G)
    (hf : ∀ t ∈ J, Qk ℝ ∞ (f t) U)
    (aaV : Qk ℝ ∞ dQ W)
    (hmap : ∀ t ∈ J, MapsTo (f t) U W)
    (qO : ∀ q : ℕ, Qk ℝ k
      (fun p : ℝ × E => iteratedFDeriv ℝ q (f p.1) p.2) (J ×ˢ U)) :
    ∀ q : ℕ, Qk ℝ k
      (fun p : ℝ × E =>
        iteratedFDeriv ℝ q (fun x => dQ (f p.1 x)) p.2) (J ×ˢ U) := by
  intro q
  induction q generalizing F G with
  | zero =>
    let L : (E [×0]→L[ℝ] F) →L[ℝ] F :=
      (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
    have h0 : Qk ℝ k (fun p : ℝ × E => f p.1 p.2) (J ×ˢ U) :=
      L.contDiff.comp_contDiffOn (qO 0)
    have hc : Qk ℝ k (fun p : ℝ × E => dQ (f p.1 p.2)) (J ×ˢ U) :=
      (aaV.of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp h0
        (fun p hp => hmap p.1 hp.1 hp.2)
    let L' : G →L[ℝ] (E [×0]→L[ℝ] G) :=
      (continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact L'.contDiff.comp_contDiffOn hc
  | succ q ih =>
    let H : ℝ → E → F × (E →L[ℝ] F) := fun t x => (f t x, fderiv ℝ (f t) x)
    let Psi : F × (E →L[ℝ] F) → E →L[ℝ] G :=
      fun p => (fderiv ℝ dQ p.1).comp p.2
    have hd (t : ℝ) (ht : t ∈ J) : Qk ℝ ∞ (fderiv ℝ (f t)) U :=
      (hf t ht).fderiv_of_isOpen hU (by simp)
    have hH (t : ℝ) (ht : t ∈ J) : Qk ℝ ∞ (H t) U :=
      (hf t ht).prodMk (hd t ht)
    have hHj : ∀ r : ℕ, Qk ℝ k
        (fun p : ℝ × E => iteratedFDeriv ℝ r (H p.1) p.2) (J ×ˢ U) :=
      o5a hU k f (fun t => fderiv ℝ (f t)) hf hd qO
        (o5b k f qO)
    have aMq : Qk ℝ ∞ Psi (W ×ˢ (univ : Set (E →L[ℝ] F))) :=
      ((aaV.fderiv_of_isOpen hW (by simp)).comp contDiffOn_fst
        (fun p hp => hp.1)).clm_comp contDiffOn_snd
    have hQ := ih (F := F × (E →L[ℝ] F)) (G := E →L[ℝ] G)
      (W := W ×ˢ (univ : Set (E →L[ℝ] F))) (hW := hW.prod isOpen_univ)
      (f := H) (dQ := Psi) hH aMq (fun t ht x hx => ⟨hmap t ht hx, mem_univ _⟩) hHj
    let L : (E [×q]→L[ℝ] (E →L[ℝ] G)) →L[ℝ] (E [×(q + 1)]→L[ℝ] G) :=
      (continuousMultilinearCurryRightEquiv' ℝ q E G).symm
        |>.toContinuousLinearEquiv.toContinuousLinearMap
    have h := L.contDiff.comp_contDiffOn hQ
    apply h.congr
    intro p hp
    rw [iteratedFDeriv_succ_eq_comp_right]
    change L (iteratedFDeriv ℝ q (fderiv ℝ (fun x => dQ (f p.1 x))) p.2) =
      L (iteratedFDeriv ℝ q (fun x => Psi (H p.1 x)) p.2)
    apply congrArg L
    have heq : fderiv ℝ (fun x => dQ (f p.1 x)) =ᶠ[𝓝 p.2] fun x => Psi (H p.1 x) := by
      filter_upwards [hU.mem_nhds hp.2] with x hx
      exact (((aaV.contDiffAt (hW.mem_nhds (hmap p.1 hp.1 hx))).differentiableAt
        (by simp)).hasFDerivAt.comp x
          (((hf p.1 hp.1).contDiffAt (hU.mem_nhds hx)).differentiableAt
            (by simp)).hasFDerivAt).fderiv
    exact (heq.iteratedFDeriv ℝ q).eq_of_nhds
theorem vS1
    {E P Q : Type u} [Qg E] [Qi ℝ E]
    [Qg P] [Qi ℝ P] [Ji P]
    [Qg Q] [Qi ℝ Q]
    {J : Set ℝ} {U : Set E} (hU : IsOpen U) (k : ℕ)
    (A : ℝ → E → P →L[ℝ] Q)
    (hA : ∀ t ∈ J, Qk ℝ ∞ (A t) U)
    (hInv : ∀ t ∈ J, ∀ x ∈ U, (A t x).IsInvertible)
    (qO : ∀ q : ℕ, Qk ℝ k
      (fun p : ℝ × E => iteratedFDeriv ℝ q (A p.1) p.2) (J ×ˢ U)) :
    ∀ q : ℕ, Qk ℝ k
      (fun p : ℝ × E =>
        iteratedFDeriv ℝ q (fun x => (A p.1 x).inverse) p.2) (J ×ˢ U) := by
  let W : Set (P →L[ℝ] Q) := range (fun e : P ≃L[ℝ] Q => (e : P →L[ℝ] Q))
  have hW : IsOpen W := ContinuousLinearEquiv.isOpen
  have hinv : Qk ℝ ∞ (ContinuousLinearMap.inverse :
      (P →L[ℝ] Q) → (Q →L[ℝ] P)) W := by
    intro B hB
    exact (show B.IsInvertible from hB).contDiffAt_map_inverse.contDiffWithinAt
  exact o49 hU hW k A ContinuousLinearMap.inverse hA hinv
    (fun t ht x hx => hInv t ht x hx) qO
end vS8
end PoincareMT.bY.Local
end
section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
private theorem fDJ
    {Z : ℝ → (x : M) → Qb (𝓡 n) x} {t : ℝ} {x : M}
    (ht : t ∈ interior J)
    (hZ : Qj (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun y : M => Qb (𝓡 n) y →L[ℝ] ℝ)
        p.2 ((F.metric p.1).inner p.2 (Z p.1 p.2))) (t, x)) :
    Qj (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (Z p.1 p.2))
      (t, x) := by
  let E := Qa ℝ (Fin n)
  let V := Qb (𝓡 n) (M := M)
  let e := trivializationAt E V x
  let e' := trivializationAt (E →L[ℝ] ℝ) (fun y => V y →L[ℝ] ℝ) x
  let G (p : ℝ × M) := ContinuousLinearMap.inCoordinates E V (E →L[ℝ] ℝ)
    (fun y => V y →L[ℝ] ℝ) x p.2 x p.2 ((F.metric p.1).inner p.2)
  have d7 := F.smooth.contMDiffAt
    (prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) (univ_mem : univ ∈ 𝓝 x))
  have hG : Qj (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, E →L[ℝ] (E →L[ℝ] ℝ)) ∞ G (t, x) :=
    (contMDiffAt_hom_bundle _).mp d7 |>.2
  have apS (p : ℝ × M) (hy : p.2 ∈ e.baseSet) (hy' : p.2 ∈ e'.baseSet) :
      (G p).IsInvertible := by
    dsimp only [G]
    rw [ContinuousLinearMap.inCoordinates_eq hy hy']
    exact ContinuousLinearMap.isInvertible_equiv.comp
      (((F.metric p.1).akx p.2).comp ContinuousLinearMap.isInvertible_equiv)
  have hi := (apS (t, x) (FiberBundle.mem_baseSet_trivializationAt E V x)
    (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ) (fun y => V y →L[ℝ] ℝ) x)).contDiffAt_map_inverse (n := ∞)
  have akj := (hi.contMDiffAt.comp (t, x) hG).clm_apply
    (contMDiffAt_totalSpace.mp hZ).2
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_snd, akj.congr_of_eventuallyEq ?_⟩
  have hsnd : Tendsto (Prod.snd : ℝ × M → M) (𝓝 (t, x)) (𝓝 x) := continuousAt_snd
  filter_upwards [hsnd.eventually
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E V x)),
    hsnd.eventually (e'.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ) (fun y => V y →L[ℝ] ℝ) x))]
    with p hp hp'
  change (e ⟨p.2, Z p.1 p.2⟩).2 =
    (G p).inverse ((e' ⟨p.2, (F.metric p.1).inner p.2 (Z p.1 p.2)⟩).2)
  symm
  apply (apS p hp hp').inverse_apply_eq.mpr
  symm
  dsimp only [G]
  rw [ContinuousLinearMap.inCoordinates_eq hp hp']
  change (e'.continuousLinearEquivAt ℝ p.2 hp')
    ((F.metric p.1).inner p.2 ((e.continuousLinearEquivAt ℝ p.2 hp).symm
      ((e.continuousLinearEquivAt ℝ p.2 hp) (Z p.1 p.2)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl
theorem aH7
    {f : ℝ × M → ℝ} {t : ℝ} {x : M} (ht : t ∈ interior J)
    (hf : Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (t, x)) :
    Qj (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) p.2
        ((F.connection p.1).gradient (fun y => f (p.1, y)) p.2)) (t, x) := by
  apply F.fDJ (x := x)
    (Z := fun s y => (F.connection s).gradient (fun z => f (s, z)) y) ht
  have heq (p : ℝ × M) : (F.metric p.1).inner p.2
      ((F.connection p.1).gradient (fun y => f (p.1, y)) p.2) =
        mvfderiv (𝓡 n) (fun y => f (p.1, y)) p.2 := by
    ext v
    exact (F.connection p.1).aha _ _ v
  simp_rw [heq]
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_snd, ?_⟩
  have hpartial : Qj ((𝓘(ℝ, ℝ).prod (𝓡 n)).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun p : ℝ × M => fun y : M => f (p.1, y))) ((t, x), x) :=
    hf.comp ((t, x), x)
      ((contMDiffAt_fst.comp ((t, x), x) contMDiffAt_fst).prodMk contMDiffAt_snd)
  convert hpartial.mfderiv (fun p : ℝ × M => fun y : M => f (p.1, y))
    Prod.snd contMDiffAt_snd (m := ∞) (by simp) using 1
  funext p
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates, mvfderiv,
    NormedSpace.fromTangentSpace]
  rfl
theorem v5J
    {f : ℝ × M → ℝ} {t : ℝ} {x : M} (ht : t ∈ interior J)
    (hf : Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (t, x)) :
    Qj (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) p.2
        (-((F.connection p.1).gradient (fun y => f (p.1, y)) p.2))) (t, x) := by
  have h := F.aH7 ht hf
  rw [contMDiffAt_totalSpace] at h ⊢
  refine ⟨contMDiffAt_snd, h.2.neg.congr_of_eventuallyEq ?_⟩
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n) (M := M)) x
  have hsnd : Tendsto (Prod.snd : ℝ × M → M) (𝓝 (t, x)) (𝓝 x) := continuousAt_snd
  filter_upwards [hsnd.eventually (e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) (M := M)) x))] with p hp
  exact (e.linear ℝ hp).map_neg _
end PoincareMT.bY
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter Function
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem uUo (D : aO g) (x : M)
    (u v : Qb (𝓡 n) x) :
    D.bhf x u v = D.bhf x v u := by
  let b := g.orthonormalBasis x
  have lh8 :
      (∑ i, ∑ j, D.jW x v (b i) u (b j) *
        D.e4 x (b i) (b j)) =
      ∑ i, ∑ j, D.jW x u (b i) v (b j) *
        D.e4 x (b i) (b j) := by
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [cf3 D x v (b j) u (b i)]
    rw [ricci_symm D x (b j) (b i)]
  have bPh :
      (∑ i, D.e4 x v (b i) * D.e4 x (b i) u) =
      ∑ i, D.e4 x u (b i) * D.e4 x (b i) v := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ricci_symm D x v (b i), ricci_symm D x (b i) u]
    ring
  unfold aO.bhf
  simpa only [b] using congrArg₂ (fun a c : ℝ ↦ 2 * a - 2 * c) lh8.symm bPh.symm
end PoincareMT.aaH
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem qcI {x y : M} (h : x = y) (v : Qb (𝓡 n) x) :
    Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y (h ▸ v) =
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) x v := by
  cases h
  rfl
theorem yZa {x y : M} (h : x = y)
    {v : Qb (𝓡 n) x} {w : Qb (𝓡 n) y}
    (heq : Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) x v =
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y w) : v = h.symm ▸ w := by
  cases h
  exact Bundle.TotalSpace.mk_injective x heq
theorem yZb {x y : M} (h : x = y) :
    (h ▸ (0 : Qb (𝓡 n) x)) = (0 : Qb (𝓡 n) y) := by
  cases h
  rfl
variable {J : Set ℝ} {F : bY n M J} {T τ₁ τ₂ : ℝ}
  {p : adA F T τ₁ τ₂}
theorem mig {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ₂) :
    Real.sqrt τ ∈ abF τ₁ τ₂ :=
  ⟨Real.sqrt_le_sqrt hτ.1, Real.sqrt_le_sqrt hτ.2⟩
theorem deC (p : adA F T τ₁ τ₂)
    {s : ℝ} (hs : s ∈ abF τ₁ τ₂) : s ^ 2 ∈ Icc τ₁ τ₂ := by
  have hsn : 0 ≤ s := (Real.sqrt_nonneg τ₁).trans hs.1
  constructor
  · simpa only [Real.sq_sqrt p.nonnegative] using
      (sq_le_sq₀ (Real.sqrt_nonneg τ₁) hsn).mpr hs.1
  · simpa only [Real.sq_sqrt (p.nonnegative.trans p.ordered.le)] using
      (sq_le_sq₀ hsn (Real.sqrt_nonneg τ₂)).mpr hs.2
theorem iEU (R : a1F p) {τ : ℝ}
    (hτ : τ ∈ Icc τ₁ τ₂) : R.curve (Real.sqrt τ) = p.curve τ :=
  (R.agrees _ (mig hτ)).trans
    (congrArg p.curve (Real.sq_sqrt (p.nonnegative.trans hτ.1)))
def f1I (R : a1F p)
    (bDA : ∀ s, Qb (𝓡 n) (R.curve s)) (τ : ℝ) :
    Qb (𝓡 n) (p.curve τ) := by
  classical
  exact if hτ : τ ∈ Icc τ₁ τ₂ then iEU R hτ ▸ bDA (Real.sqrt τ)
    else 0
theorem yZc (R : a1F p)
    (bDA : ∀ s, Qb (𝓡 n) (R.curve s)) {τ : ℝ}
    (hτ : τ ∈ Icc τ₁ τ₂) :
    Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (p.curve τ) (f1I R bDA τ) =
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve (Real.sqrt τ))
        (bDA (Real.sqrt τ)) := by
  rw [f1I, dif_pos hτ]
  exact qcI (iEU R hτ) _
theorem yZd (R : a1F p)
    (bDA : ∀ s, Qb (𝓡 n) (R.curve s)) {s : ℝ}
    (hs : s ∈ abF τ₁ τ₂) :
    bDA s = (R.agrees s hs).symm ▸ f1I R bDA (s ^ 2) := by
  have h := yZc R bDA (deC p hs)
  rw [Real.sqrt_sq ((Real.sqrt_nonneg τ₁).trans hs.1)] at h
  exact yZa (R.agrees s hs) h.symm
theorem yY2 (R : a1F p)
    (bDA : ∀ s, Qb (𝓡 n) (R.curve s))
    (hY : bDA (Real.sqrt τ₁) = 0) : f1I R bDA τ₁ = 0 := by
  have hτ : τ₁ ∈ Icc τ₁ τ₂ := ⟨le_rfl, p.ordered.le⟩
  rw [f1I, dif_pos hτ, hY]
  exact yZb (iEU R hτ)
def yY1 (R : a1F p)
    (bDA P : ∀ s, Qb (𝓡 n) (R.curve s))
    (E : agB (abF τ₁ τ₂) R.curve bDA)
    (EP : agB (abF τ₁ τ₂) R.curve P)
    (hP : ∀ s ∈ abF τ₁ τ₂,
      ajM F (fun r ↦ T - r ^ 2) R.curve bDA
        (abF τ₁ τ₂) E s = P s) :
    bJJ R (f1I R bDA) where
  field := bDA
  agrees s hs := yZd R bDA hs
  extension := E
  bCX := {
    extension := EP.extension
    domain := EP.domain
    acq := EP.acq
    arY := EP.arY
    smooth := EP.smooth
    agrees := fun s hs ↦ (EP.agrees s hs).trans (hP s hs).symm }
theorem qcJ {R : a1F p}
    {Y : ∀ τ, Qb (𝓡 n) (p.curve τ)} (Q : bJJ R Y)
    {s : ℝ} (hs : s ∈ abF τ₁ τ₂) :
    Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (Q.field s) =
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (p.curve (s ^ 2)) (Y (s ^ 2)) := by
  rw [Q.agrees s hs]
  exact qcI (R.agrees s hs).symm _
theorem yY6 {R R' : a1F p}
    {Y Z : ∀ τ, Qb (𝓡 n) (p.curve τ)}
    (Q : bJJ R Y) (Q' : bJJ R' Z)
    (heq : ∀ s ∈ abF τ₁ τ₂,
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (Q.field s) =
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R'.curve s) (Q'.field s)) :
    ∀ τ ∈ Icc τ₁ τ₂, Y τ = Z τ := by
  intro τ hτ
  have hs := mig hτ
  have h := (qcJ Q hs).symm.trans
    ((heq (Real.sqrt τ) hs).trans (qcJ Q' hs))
  have hf := Bundle.TotalSpace.mk_injective (p.curve ((Real.sqrt τ) ^ 2)) h
  exact (congrArg (fun r : ℝ ↦ Y r = Z r)
    (Real.sq_sqrt (p.nonnegative.trans hτ.1))).mp hf
end PoincareMT.acL
end
end
section
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.acL
open Set
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Jg M] [T3Space M]
private theorem yVX
    {X : Type*} [Ja X] [Jg X] :
    ∀ x y : X, edist x y ≠ ⊤ := by
  intro x y hxy
  let U : Set X := Metric.eball x ⊤
  have hUopen : IsOpen U := by
    exact Metric.isOpen_eball
  have dVP : IsClosed U := by
    exact Metric.isClosed_eball_top
  have hxU : x ∈ U := by
    exact Metric.mem_eball_self ENNReal.zero_lt_top
  have mhJ : U = Set.univ :=
    IsClopen.eq_univ ⟨dVP, hUopen⟩ ⟨x, hxU⟩
  have hyU : y ∈ U := by
    rw [mhJ]
    exact mem_univ y
  exact (ne_of_lt (Metric.mem_eball'.mp hyU)) hxy
theorem j1G (g : RiemannianMetric n M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : Qn (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : Je M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    ∀ x y : M, edist x y ≠ ⊤ := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : Je M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  exact yVX
end PoincareMT.acL
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem drx {γ δ : ℝ → M} {I : Set ℝ}
    (h : Set.EqOn γ δ I) {s : ℝ} (hs : s ∈ I) :
    acy (n := n) γ I s = acy (n := n) δ I s := by
  unfold acy
  rw [mfderivWithin_congr_of_mem h hs]
  rfl
theorem yV1 {γ : ℝ → M} {I : Set ℝ} {x : M}
    (h : ∀ s ∈ I, γ s = x) {s : ℝ} (hs : s ∈ I) :
    acy (n := n) γ I s = 0 := by
  rw [drx h hs]
  simp only [acy, mfderivWithin_const, zero_apply]
  rfl
theorem yV2 {γ : ℝ → M} {x : M} {s : ℝ}
    (h : γ =ᶠ[𝓝 s] fun _ ↦ x) : jV (n := n) γ s = 0 := by
  unfold jV
  rw [h.mfderiv_eq, mfderiv_const]
  rfl
theorem yV3 {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {a b : ℝ} (hab : a ≤ b) {γ δ : ℝ → M}
    (h : Set.EqOn γ δ (Set.Ioo a b)) :
    ag4 F T a b γ = ag4 F T a b δ := by
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro s hs
  have iJ : γ =ᶠ[𝓝 s] δ :=
    Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) h
  have hderiv := iJ.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
  simp only [aBX, jV, hderiv, iJ.eq_of_nhds]
  congr 2
  exact congrArg (fun x : M ↦ (F.metric (T - s)).inner x
    ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) δ s) 1)
    ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) δ s) 1)) iJ.eq_of_nhds
theorem o04 {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {a b : ℝ} (hab : a ≤ b) {γ δ : ℝ → M}
    (h : Set.EqOn γ δ (Set.Icc a b)) :
    ag4 F T a b γ = ag4 F T a b δ :=
  yV3 F T hab (h.mono Set.Ioo_subset_Icc_self)
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
noncomputable def axb {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (α : ℝ → M) (s : ℝ) : ℝ :=
  2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s) +
    (1 / 2 : ℝ) * (F.metric (T - s ^ 2)).inner (α s)
      (jV (n := n) α s) (jV (n := n) α s)
noncomputable def chR {J : Set ℝ} (F : bY n M J)
    (T τ₁ τ₂ : ℝ) (α : ℝ → M) : ℝ :=
  ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, axb F T α s
theorem b2E {τ₁ τ₂ s : ℝ} (hτ₁ : 0 ≤ τ₁)
    (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    0 < s ∧ s ^ 2 ∈ Set.Ioo τ₁ τ₂ := by
  have hpos : 0 < s := (Real.sqrt_nonneg τ₁).trans_lt hs.1
  refine ⟨hpos, Real.lt_sq_of_sqrt_lt hs.1, ?_⟩
  exact (Real.lt_sqrt hpos.le).mp hs.2
theorem edJ {γ : ℝ → M} {s : ℝ}
    (hγ : Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ (s ^ 2)) :
    jV (n := n) (fun r ↦ γ (r ^ 2)) s =
      (2 * s) • jV (n := n) γ (s ^ 2) := by
  have hsq : Qp (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have mhH : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ))
      (fun r : ℝ ↦ r ^ 2) s 1 = 2 * s := by
    have hm := hsq.hasFDerivAt.hasMFDerivAt.mfderiv
    have hv := congrArg (fun L : Qb (𝓘(ℝ, ℝ)) s →L[ℝ]
        Qb (𝓘(ℝ, ℝ)) (s ^ 2) ↦ L 1) hm
    change (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r : ℝ ↦ r ^ 2) s) (1 : ℝ) =
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * s)) (1 : ℝ) at hv
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hv
  change (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (γ ∘ fun r : ℝ ↦ r ^ 2) s) 1 = _
  have hchain := mfderiv_comp_apply s (f := fun r : ℝ ↦ r ^ 2) (g := γ)
    hγ hsq.differentiableAt.mdifferentiableAt (1 : Qb (𝓘(ℝ, ℝ)) s)
  have anc : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ))
      (fun r : ℝ ↦ r ^ 2) s 1 =
      (2 * s) • (1 : Qb (𝓘(ℝ, ℝ)) s) := by
    rw [mhH]
    simp
  rw [anc, map_smul] at hchain
  simpa only [jV, Function.comp_apply] using hchain
theorem lO5 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (R : a1F p) {s : ℝ}
    (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    jV (n := n) R.curve s =
      (2 * s) • jV (n := n) p.curve (s ^ 2) := by
  have hτ := (b2E p.nonnegative hs).2
  have hbase : R.curve s = p.curve (s ^ 2) :=
    R.agrees s ⟨hs.1.le, hs.2.le⟩
  have iJ : R.curve =ᶠ[𝓝 s] fun r ↦ p.curve (r ^ 2) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
      (fun r hr ↦ R.agrees r ⟨hr.1.le, hr.2.le⟩)
  have hγ := (p.regular (s ^ 2) hτ).contMDiffAt (Ioo_mem_nhds hτ.1 hτ.2)
  have abx : jV (n := n) R.curve s =
      jV (n := n) (fun r ↦ p.curve (r ^ 2)) s := by
    unfold jV
    rw [iJ.mfderiv_eq]
    rfl
  exact abx.trans (edJ (hγ.mdifferentiableAt one_ne_zero))
theorem yVN {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (R : a1F p) {s : ℝ}
    (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    axb F T R.curve s =
      aBX F T p.curve (s ^ 2) * (2 * s) := by
  have hpos := (b2E p.nonnegative hs).1
  have hbase := R.agrees s ⟨hs.1.le, hs.2.le⟩
  have abx := lO5 R hs
  unfold axb aBX
  rw [Real.sqrt_sq hpos.le]
  rw [hbase]
  simp only [abx, map_smul, smul_apply, smul_eq_mul]
  ring
theorem gL6 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂) :
    ag4 F T τ₁ τ₂ p.curve =
      ∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
        aBX F T p.curve (s ^ 2) * (2 * s) := by
  have hle := Real.sqrt_le_sqrt p.ordered.le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := Real.sqrt τ₁) (b := Real.sqrt τ₂)
    (f := fun s : ℝ ↦ s ^ 2) (f' := fun s ↦ 2 * s)
    (g := aBX F T p.curve) (continuous_id.pow 2).continuousOn
    (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
    (fun s hs ↦ by
      rw [min_eq_left hle, max_eq_right hle] at hs
      exact mul_nonneg (by norm_num) ((Real.sqrt_nonneg τ₁).trans hs.1.le))
  simpa only [Real.sq_sqrt p.nonnegative,
    Real.sq_sqrt (p.nonnegative.trans p.ordered.le), Function.comp_def,
    ag4] using hsub.symm
theorem idj {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (R : a1F p) :
    chR F T τ₁ τ₂ R.curve = ag4 F T τ₁ τ₂ p.curve := by
  rw [gL6 p]
  exact intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_le_sqrt p.ordered.le)
    (fun _ hs ↦ yVN R hs)
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold Topology ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T a b : ℝ}
theorem fgo {γ η : ℝ → M} (hab : a ≤ b)
    (h : EqOn γ η (Icc a b)) : ag4 F T a b γ = ag4 F T a b η := by
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le hab]
  intro s hs
  have heq : γ =ᶠ[𝓝 s] η := Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2)
    (fun t ht => h (Ioo_subset_Icc_self ht))
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
  simp only [aBX, jV, hd, heq.eq_of_nhds]
  congr 2
  exact congrArg (fun x => (F.metric (T - s)).inner x
    (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) η s 1) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) η s 1))
    heq.eq_of_nhds
theorem aEx.congr {γ η : adA F T a b}
    (hmin : aEx F T a b γ)
    (h : EqOn γ.curve η.curve (Icc a b)) : aEx F T a b η := by
  have hab := γ.ordered.le
  intro q hq0 hq1
  rw [← fgo hab h]
  exact hmin q (hq0.trans (h ⟨le_rfl, hab⟩).symm)
    (hq1.trans (h ⟨hab, le_rfl⟩).symm)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
namespace PoincareMT.acL
variable {E : Type*} [Qg E] [InnerProductSpace ℝ E] [Ji E]
theorem yWa {a b : ℝ} (hab : a < b)
    (P Q : ℝ → E) (hQ : Jb Q volume a b)
    (hP : ∀ s ∈ Ioo a b, Qp P (Q s) s) :
    ∃ c : E, ∀ s ∈ Ioo a b, P s = c + ∫ r in a..s, Q r := by
  let d := (a + b) / 2
  have hd : d ∈ Ioo a b := ⟨by dsimp only [d]; linarith, by dsimp only [d]; linarith⟩
  have a1B {r s : ℝ} (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) :
      Jb Q volume r s := hQ.mono_set (by
    rw [uIcc_of_le hab.le]
    exact uIcc_subset_Icc hr hs)
  refine ⟨P d - ∫ r in a..d, Q r, ?_⟩
  intro s hs
  have hsub : uIcc d s ⊆ Ioo a b := by
    intro r hr
    exact ⟨lt_of_lt_of_le (lt_min hd.1 hs.1) hr.1,
      lt_of_le_of_lt hr.2 (max_lt hd.2 hs.2)⟩
  have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ hP r (hsub hr)) (a1B (Ioo_subset_Icc_self hd) (Ioo_subset_Icc_self hs))
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (a1B ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self hd))
    (a1B (Ioo_subset_Icc_self hd) (Ioo_subset_Icc_self hs))
  rw [avp] at hadd
  rw [← hadd]
  abel
theorem lvX {a b : ℝ} (hab : a < b)
    (u d P Q : ℝ → E)
    (hu : Qm u (Icc a b))
    (hud : ∀ s ∈ Ioo a b, Qp u (d s) s)
    (hd : MemLp d 2 (volume.restrict (Icc a b)))
    (A B : ℝ → E →L[ℝ] E)
    (hB : Qm B (Icc a b))
    (hinv : ∀ s ∈ Icc a b, ∀ v : E, B s (A s v) = v)
    (f1m : ∀ s ∈ Ioo a b, P s = A s (d s))
    (hQ : Jb Q volume a b)
    (hPd : ∀ s ∈ Ioo a b, Qp P (Q s) s) :
    ∃ (c : E) (q aGI : ℝ → E),
      (∀ s, aGI s = c + ∫ r in a..s, Q r) ∧
      (∀ s, q s = B s (aGI s)) ∧
      Qm aGI (Icc a b) ∧ Qm q (Icc a b) ∧
      EqOn aGI P (Ioo a b) ∧ EqOn q d (Ioo a b) ∧
      (∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, q r) ∧
      (∀ s ∈ Icc a b, Qq u (q s) (Icc a b) s) ∧
      Qk ℝ 1 u (Icc a b) := by
  obtain ⟨c, hc⟩ := yWa hab P Q hQ hPd
  let aGI : ℝ → E := fun s ↦ c + ∫ r in a..s, Q r
  let q : ℝ → E := fun s ↦ B s (aGI s)
  have hPc : Qm aGI (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hQ left_mem_uIcc
    rw [uIcc_of_le hab.le] at h
    exact continuousOn_const.add h
  have hqc : Qm q (Icc a b) := hB.clm_apply hPc
  have hqeq : EqOn q d (Ioo a b) := by
    intro s hs
    dsimp only [q, aGI]
    rw [← hc s hs, f1m s hs, hinv s (Ioo_subset_Icc_self hs)]
  have hdq : d =ᵐ[volume.restrict (Icc a b)] q := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hqeq hs).symm
  have anz (s : ℝ) (hs : s ∈ Icc a b) :
      u s = u a + ∫ r in a..s, q r := by
    rw [jYL hu hud hd hs]
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hs.1]
    exact ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) le_rfl)
      (hd.coeFn_toLp.trans hdq)
  obtain ⟨hderiv, hsmooth⟩ := erq hab u q hqc anz
  exact ⟨c, q, aGI, fun _ ↦ rfl, fun _ ↦ rfl, hPc, hqc,
    fun s hs ↦ (hc s hs).symm, hqeq, anz, hderiv, hsmooth⟩
theorem lvY {a b : ℝ} (hab : a < b)
    (c : E) (Q cud : ℝ → E)
    (heq : EqOn cud Q (Ioo a b)) (ii6 : Qm cud (Icc a b)) :
    ∀ s ∈ Icc a b, Qq
      (fun t ↦ c + ∫ r in a..t, Q r) (cud s) (Icc a b) s := by
  let aGI : ℝ → E := fun t ↦ c + ∫ r in a..t, Q r
  have yWb (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ r in a..s, Q r) = ∫ r in a..s, cud r := by
    apply intervalIntegral.integral_congr_Ioo_of_le hs.1
    intro r hr
    exact (heq ⟨hr.1, hr.2.trans_le hs.2⟩).symm
  have anz (s : ℝ) (hs : s ∈ Icc a b) :
      aGI s = aGI a + ∫ r in a..s, cud r := by
    simp only [aGI, intervalIntegral.integral_same, add_zero, yWb s hs]
  exact (erq hab aGI cud ii6 anz).1
end PoincareMT.acL
end
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
structure an6 {J : Set ℝ} (F : bY n M J)
    (T iE : ℝ) [Jg M] where
  lQY :
    ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ < τ₂ → τ₂ ≤ iE →
      ∀ p₁ p₂ : M, ∃ p : adA F T τ₁ τ₂,
        p.curve τ₁ = p₁ ∧ p.curve τ₂ = p₂ ∧
          aEx F T τ₁ τ₂ p
  d7X :
    ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ < τ₂ → τ₂ ≤ iE →
      ∀ p : adA F T τ₁ τ₂,
        aEx F T τ₁ τ₂ p →
        ccp F T τ₁ τ₂ p
  fNH :
    ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ < τ₂ → τ₂ ≤ iE →
      ∀ p : adA F T τ₁ τ₂,
        ccp F T τ₁ τ₂ p → Nonempty (bGh p)
  iir :
    ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ < τ₂ → τ₂ ≤ iE →
      ∀ p : adA F T τ₁ τ₂,
        ∀ V : aqx F T τ₁ τ₂ p,
          ∃ D : aHY V,
            Qp (brw V)
              (dex V + dVN V D) 0
  yVt :
    ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ < τ₂ → τ₂ ≤ iE →
      ∀ p : adA F T τ₁ τ₂,
        aEx F T τ₁ τ₂ p →
        ∀ V : dey F T τ₁ τ₂ p,
          ∃ D : aHY V.toaqx, ∃ q : ℝ,
            Qp (fun u ↦ deriv (brw V.toaqx) u) q 0 ∧
              q = by1 V.toaqx D ∧
              (q = 0 ↔ dVO F T τ₁ τ₂ p (aTj V.toaqx))
  qa6 :
    ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ < τ₂ → τ₂ ≤ iE →
      ∀ p : adA F T τ₁ τ₂,
        ccp F T τ₁ τ₂ p →
        ∃ q : adA F T 0 τ₂,
          (∀ τ ∈ Set.Icc τ₁ τ₂, q.curve τ = p.curve τ) ∧
            ccp F T 0 τ₂ q ∧
            (∀ q' : adA F T 0 τ₂,
              (∀ τ ∈ Set.Icc τ₁ τ₂, q'.curve τ = p.curve τ) →
              ccp F T 0 τ₂ q' →
              ∀ τ ∈ Set.Icc 0 τ₂, q'.curve τ = q.curve τ)
  c0N :
    ∀ τ : ℝ, 0 < τ → τ ≤ iE → ∀ p q : M,
      ∃ path : adA F T 0 τ,
        path.curve 0 = p ∧ path.curve τ = q ∧
          aEx F T 0 τ path ∧
          aat F T p q τ =
            ag4 F T 0 τ path.curve / (2 * Real.sqrt τ)
  iis :
    ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ < τ₂ → τ₂ ≤ iE →
      ∀ p : adA F T τ₁ τ₂,
        ccp F T τ₁ τ₂ p →
        ∀ V : aqx F T τ₁ τ₂ p,
          ∃ D : aHY V, ∃ q : ℝ,
            Qp (fun u ↦ deriv (brw V) u) q 0 ∧
              q = cKx V D + by1 V D
  yVu :
    ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ < τ₂ → τ₂ ≤ iE →
      ∀ p : adA F T τ₁ τ₂, ∀ R : bGh p,
        ∀ Z : Qb (𝓡 n) (p.curve τ₁),
          ∃ Y : ∀ τ, Qb (𝓡 n) (p.curve τ),
            dVO F T τ₁ τ₂ p Y ∧ f1h R Y Z ∧
            (∀ Y' : ∀ τ, Qb (𝓡 n) (p.curve τ),
              dVO F T τ₁ τ₂ p Y' → f1h R Y' Z →
              ∀ τ ∈ Set.Icc τ₁ τ₂, Y' τ = Y τ)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal NNReal
open MeasureTheory
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem jAX (g : RiemannianMetric n M) (γ : ℝ → M)
    (a b C : ℝ) (hC : 0 ≤ C)
    (oM : ∀ s ∈ Set.Icc a b, g.cV (γ s) (jV γ s) ≤ C) :
    g.pathELength γ a b ≤ ENNReal.ofReal (C * (b - a)) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.pathELength (𝓡 n) γ a b ≤ _
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  calc
    _ ≤ ∫⁻ _ in Set.Icc a b, ENNReal.ofReal C := by
      apply setLIntegral_mono measurable_const
      intro s hs
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      rw [norm_eq_sqrt_real_inner]
      exact oM s hs
    _ = _ := by rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hC]
theorem y9t (g : RiemannianMetric n M) (γ : ℝ → M)
    (a b C : ℝ) (hab : a ≤ b) (hC : 0 ≤ C)
    (hγ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Set.Icc a b))
    (oM : ∀ s ∈ Set.Icc a b, g.cV (γ s) (jV γ s) ≤ C) :
    g.edist (γ a) (γ b) ≤ ENNReal.ofReal (C * (b - a)) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab).trans
    (jAX g γ a b C hC oM)
theorem jQO [T3Space M] [Jg M]
    (g : RiemannianMetric n M) (γ : ℝ → M) (a b C : ℝ) (hab : a ≤ b) (hC : 0 ≤ C)
    (hγ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Set.Icc a b))
    (oM : ∀ s ∈ Set.Icc a b, g.cV (γ s) (jV γ s) ≤ C) :
    letI : MetricSpace M := btR g
    dist (γ a) (γ b) ≤ C * (b - a) := by
  letI : MetricSpace M := btR g
  have h := y9t g γ a b C hab hC hγ oM
  rw [← ebu, edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sub_nonneg.mpr hab))).mp h
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle intervalIntegral BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
noncomputable def c1z {J : Set ℝ}
    (F : bY n M J) (T : ℝ) (γ : ℝ → M)
    (azY : ℝ → ℝ) (τ : ℝ) : ℝ :=
  -azY τ -
    (F.connection (T - τ)).aF (γ τ) / τ -
    2 * (mvfderiv (𝓡 n)
      (fun y ↦ (F.connection (T - τ)).aF y) (γ τ))
      (jV (n := n) γ τ) +
    2 * (F.connection (T - τ)).e4 (γ τ)
      (jV (n := n) γ τ) (jV (n := n) γ τ)
noncomputable def bwq {J : Set ℝ}
    (F : bY n M J) (T : ℝ) (γ : ℝ → M)
    (azY : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ s in 0..τ, s * Real.sqrt s * c1z F T γ azY s
noncomputable def aTL {J : Set ℝ}
    (F : bY n M J) (T : ℝ) (representative : M × ℝ → ℝ)
    (τ : ℝ) (q : M) : ℝ :=
  let b := (F.metric (T - τ)).orthonormalBasis q
  ∑ i, (mvfderiv (𝓡 n)
    (fun x ↦ representative (x, τ)) q (b i)) ^ 2
noncomputable def cic {J : Set ℝ}
    (F : bY n M J) (T : ℝ) (representative : M × ℝ → ℝ)
    (τ : ℝ) (q : M) : ℝ :=
  (F.connection (T - τ)).laplacian (fun x ↦ representative (x, τ)) q
structure aZQ {J : Set ℝ} (F : bY n M J)
    (T iE : ℝ) (p q : M) (τ : ℝ) where
  ai5 : 0 < τ
  ad4 : τ < iE
  path : adA F T 0 τ
  fiH : path.curve 0 = p
  fiI : path.curve τ = q
  minimizing : aEx F T 0 τ path
  ijW :
    aat F T p q τ =
      ag4 F T 0 τ path.curve / (2 * Real.sqrt τ)
  ijV :
    ∀ q' : adA F T 0 τ,
      q'.curve 0 = p → q'.curve τ = q →
      aEx F T 0 τ q' →
        Set.EqOn q'.curve path.curve (Set.Icc 0 τ)
  neighborhood : Set (M × ℝ)
  a5x : IsOpen neighborhood
  aCc : (q, τ) ∈ neighborhood
  representative : M × ℝ → ℝ
  cbo : ∀ z ∈ neighborhood,
    representative z = aat F T p z.1 z.2
  eQ7 :
    Qj ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞
      representative (q, τ)
  eQ8 :
    Qd (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun x ↦ representative (x, τ))
      {x | (x, τ) ∈ neighborhood}
  dSj :
    Qj (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun x ↦ representative (x, τ)) q
  fUl_derivative : ∃ d : ℝ,
    Qp (fun s ↦ representative (q, s)) d τ
  bI3 : ℝ → ℝ
  ijX :
    ∀ s, s ∈ Set.Ioo 0 τ →
      Qq
        (fun r ↦ (F.connection (T - r)).aF (path.curve s))
        (bI3 s) (Set.Icc 0 τ) s
  jGx :
    Jb
      (fun s ↦ s * Real.sqrt s * c1z F T path.curve
        bI3 s) MeasureTheory.volume 0 τ
structure cKD {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (p q : M) (τ : ℝ) where
  neighborhood : Set (M × ℝ)
  a5x : IsOpen neighborhood
  aCc : (q, τ) ∈ neighborhood
  representative : M × ℝ → ℝ
  touches : representative (q, τ) = aat F T p q τ
  dominates : ∀ z ∈ neighborhood,
    aat F T p z.1 z.2 ≤ representative z
  eQ7 :
    Qj ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞
      representative (q, τ)
  eQ8 :
    Qd (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun x ↦ representative (x, τ))
      {x | (x, τ) ∈ neighborhood}
  dSj :
    Qj (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun x ↦ representative (x, τ)) q
  fUl_derivative : ∃ d : ℝ,
    Qp (fun s ↦ representative (q, s)) d τ
noncomputable def iFe {J : Set ℝ}
    (F : bY n M J) (T : ℝ) (p q : M) (τ : ℝ)
    (B : cKD F T p q τ) : ℝ :=
  deriv (fun s ↦ B.representative (q, s)) τ +
    cic F T B.representative τ q -
      ((n : ℝ) / 2 - B.representative (q, τ)) / τ
structure apa {J : Set ℝ} (F : bY n M J)
    (T iE : ℝ) (p : M) where
  gamma : Qb (𝓡 n) p → ℝ → M
  bfQ : ∀ Z, gamma Z 0 = p
  path : ∀ (_Z : Qb (𝓡 n) p) b, 0 < b → b < iE → adA F T 0 b
  aFA : ∀ Z b (hb : 0 < b) (hmax : b < iE),
    (path Z b hb hmax).curve = gamma Z
  cKE : ∀ Z b (hb : 0 < b) (hmax : b < iE),
    bGh (path Z b hb hmax)
  wJ : Qb (𝓡 n) p → ℝ → M
  awH : Set (Qb (𝓡 n) p × ℝ)
  aKW : IsOpen awH
  aA2 :
    Set.univ ×ˢ Set.Ico 0 (Real.sqrt iE) ⊆ awH
  azM :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    Qd ((𝓘(ℝ, Qb (𝓡 n) p)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
      (fun z ↦ wJ z.1 z.2) awH
  azL : ∀ Z s, s ∈ Set.Ico 0 (Real.sqrt iE) →
    wJ Z s = gamma Z (s ^ 2)
  bFX : ∀ Z, wJ Z 0 = p
  doj : ∀ Z,
    (bFX Z) ▸ jV (wJ Z) 0 = (2 : ℝ) • Z
  bwt :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    Qd ((𝓘(ℝ, Qb (𝓡 n) p)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
      (fun z ↦ gamma z.1 z.2) (Set.univ ×ˢ Set.Ioo 0 iE)
noncomputable def apa.action {J : Set ℝ} {F : bY n M J}
    {T iE : ℝ} {p : M} (E : apa F T iE p)
    (Z : Qb (𝓡 n) p) (τ : ℝ) : ℝ :=
  ag4 F T 0 τ (E.gamma Z)
noncomputable def apa.aGm {J : Set ℝ}
    {F : bY n M J} {T iE : ℝ} {p : M}
    (E : apa F T iE p)
    (Z : Qb (𝓡 n) p) (τ : ℝ) :
    Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) (E.gamma Z τ) :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  mfderiv (𝓘(ℝ, Qb (𝓡 n) p)) (𝓡 n) (fun V ↦ E.gamma V τ) Z
def apa.dCG {J : Set ℝ} {F : bY n M J}
    {T iE : ℝ} {p : M} (E : apa F T iE p)
    (Z : Qb (𝓡 n) p) (τ : ℝ) : Prop :=
  ∃ (hτ : 0 < τ) (hmax : τ < iE),
    aEx F T 0 τ (E.path Z τ hτ hmax) ∧
    ∀ q : adA F T 0 τ,
      q.curve 0 = p → q.curve τ = E.gamma Z τ →
      aEx F T 0 τ q →
        Set.EqOn q.curve (E.gamma Z) (Set.Icc 0 τ)
def apa.ahS {J : Set ℝ} {F : bY n M J}
    {T iE : ℝ} {p : M} (E : apa F T iE p) :
    Set (Qb (𝓡 n) p × ℝ) :=
  {z | E.dCG z.1 z.2 ∧
    Function.Bijective (E.aGm z.1 z.2)}
def apa.lxO {J : Set ℝ} {F : bY n M J}
    {T iE : ℝ} {p : M} (E : apa F T iE p) :
    Set (Qb (𝓡 n) p × ℝ) :=
  {z | 0 < z.2 ∧ z.2 < iE ∧
    Function.Bijective (E.aGm z.1 z.2) ∧
    ∃ N : Set (Qb (𝓡 n) p),
      IsOpen N ∧ z.1 ∈ N ∧ ∀ Z ∈ N, E.dCG Z z.2}
structure alj {J : Set ℝ} (F : bY n M J)
    (T iE : ℝ) (p : M) extends apa F T iE p where
  cSo :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    Qk ℝ ∞
      (fun z : Qb (𝓡 n) p × ℝ ↦ toapa.action z.1 z.2)
      (Set.univ ×ˢ Set.Ioo 0 iE)
  iCt :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    ∀ Z τ, 0 < τ → τ < iE → ∀ W : Qb (𝓡 n) p,
      fderiv ℝ (fun V ↦ toapa.action V τ) Z W =
        2 * Real.sqrt τ * (F.metric (T - τ)).inner (gamma Z τ)
          (jV (gamma Z) τ) (toapa.aGm Z τ W)
  d8X :
    ∀ Z τ, 0 < τ → τ < iE →
      Qp (fun s ↦ toapa.action Z s)
        (aBX F T (gamma Z) τ) τ
  y4y :
    ∀ (Z W : Qb (𝓡 n) p) b (hb : 0 < b) (hmax : b < iE),
      ∃ Y : ∀ τ, Qb (𝓡 n) ((path Z b hb hmax).curve τ),
        dVO F T 0 b (path Z b hb hmax) Y ∧
        f1h (cKE Z b hb hmax) Y
          (((congrFun (aFA Z b hb hmax) 0).trans (bfQ Z)).symm ▸
            ((2 : ℝ) • W)) ∧
        ∀ τ ∈ Set.Icc 0 b,
          ((congrFun (aFA Z b hb hmax) τ) ▸ Y τ : Qb (𝓡 n) (gamma Z τ)) =
            toapa.aGm Z τ W
  fQP :
    ∀ τ (_hτ : 0 < τ) (_hmax : τ < iE), ∀ q : adA F T 0 τ,
      q.curve 0 = p → aEx F T 0 τ q →
        ∃! Z : Qb (𝓡 n) p, Set.EqOn q.curve (gamma Z) (Set.Icc 0 τ)
  qc3 :
    ∀ Q : Set (M × ℝ), Qu Q → Q ⊆ Set.univ ×ˢ Set.Ioo 0 iE →
      ∃ A : ℝ, 0 ≤ A ∧
        ∀ Z τ (hτ : 0 < τ) (hmax : τ < iE),
          (gamma Z τ, τ) ∈ Q →
          aEx F T 0 τ (path Z τ hτ hmax) →
            (F.metric T).cV p Z ≤ A
  aJi : Qs (Qb (𝓡 n) p × ℝ) (M × ℝ)
  cuh : aJi.source = toapa.ahS
  cgM : ∀ z, aJi z = (gamma z.1 z.2, z.2)
  qdI :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    Qd ((𝓘(ℝ, Qb (𝓡 n) p)).prod (𝓘(ℝ, ℝ)))
      ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞ aJi aJi.source
  qdK :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    Qd ((𝓡 n).prod (𝓘(ℝ, ℝ)))
      ((𝓘(ℝ, Qb (𝓡 n) p)).prod (𝓘(ℝ, ℝ))) ∞
      aJi.symm aJi.target
  qd4 : aJi.target ⊆ Set.univ ×ˢ Set.Ioo 0 iE
  fQO :
    ∀ z ∈ aJi.target, (aJi.symm z).2 = z.2
  o13 :
    toapa.ahS = toapa.lxO
  cBc : ∀ z ∈ aJi.target,
    aZQ F T iE p z.1 z.2
  y4z : ∀ z (hz : z ∈ aJi.target),
    Set.EqOn (cBc z hz).path.curve
      (gamma (aJi.symm z).1) (Set.Icc 0 z.2)
  y4A : ∀ z (hz : z ∈ aJi.target),
    (cBc z hz).neighborhood ⊆ aJi.target
  p4T : ∀ z (hz : z ∈ aJi.target),
    (cBc z hz).representative =
      fun w ↦ toapa.action (aJi.symm w).1 w.2 /
        (2 * Real.sqrt w.2)
  fpq :
    ∀ Z τ₂, (Z, τ₂) ∈ toapa.ahS →
      ∀ τ₁, 0 < τ₁ → τ₁ ≤ τ₂ →
        (Z, τ₁) ∈ toapa.ahS
  qei :
    ∀ A : ℝ, 0 ≤ A → ∃ δ : ℝ, 0 < δ ∧ δ < iE ∧
      ∀ Z : Qb (𝓡 n) p, (F.metric T).cV p Z ≤ A →
        ∀ τ, 0 < τ → τ < δ → (Z, τ) ∈ toapa.ahS
def alj.cBb {J : Set ℝ} {F : bY n M J}
    {T iE : ℝ} {p : M} (G : alj F T iE p) : Set (M × ℝ) :=
  G.aJi.target
end PoincareMT
end
section
open scoped ContDiff Topology
open Set Metric
namespace PoincareMT.xT
variable {E : Type*} [Qg E] [Qi ℝ E]
  [FiniteDimensional ℝ E]
theorem y56 (U : Set ℝ) (hU : IsOpen U)
    (A : ℝ → E →L[ℝ] E) (hA : Qk ℝ ∞ A U) (s0 : ℝ) (hs0 : s0 ∈ U) :
    ∃ (W : Set ℝ) (d : ℝ), IsOpen W ∧ s0 ∈ W ∧ W ⊆ U ∧ 0 < d ∧
      ∀ t0 ∈ W, ∀ v : E, ∃ f : ℝ → E,
        Set.Ioo (t0 - d) (t0 + d) ⊆ U ∧ f t0 = v ∧
        Qk ℝ ∞ f (Set.Ioo (t0 - d) (t0 + d)) ∧
        ∀ t ∈ Set.Ioo (t0 - d) (t0 + d), Qp f (A t (f t)) t := by
  let S : Set (ℝ × E) := U ×ˢ Set.univ
  let B : ℝ × E → E := fun z ↦ A z.1 z.2
  have hB : Qk ℝ ∞ B S :=
    (hA.comp contDiffOn_fst (fun z hz ↦ hz.1)).clm_apply contDiffOn_snd
  obtain ⟨beta, V, d, hV, hstart, hVS, hd, aam, oC, azn⟩ :=
    h4V S (hU.prod isOpen_univ) B hB (s0, 0)
      ⟨hs0, Set.mem_univ _⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV (s0, 0) hstart
  let W := Metric.ball s0 (r / 2)
  have hzV (t0 : ℝ) (ht0 : t0 ∈ W) (w : E) (hw : ‖w‖ < r) : (t0, w) ∈ V := by
    apply hrV
    change dist (t0, w) (s0, (0 : E)) < r
    rw [Prod.dist_eq, dist_zero_right]
    have ht : dist t0 s0 < r / 2 := ht0
    exact max_lt (by linarith) hw
  refine ⟨W, d, isOpen_ball, mem_ball_self (by positivity), ?_, hd, ?_⟩
  · intro t0 ht0
    exact (hVS (hzV t0 ht0 0 (by simpa only [norm_zero] using hr))).1
  · intro t0 ht0 v
    let c := (r / 2) / (‖v‖ + 1)
    have hden : 0 < ‖v‖ + 1 := by positivity
    have hc : 0 < c := by dsimp [c]; positivity
    have jVW : c * (‖v‖ + 1) = r / 2 := div_mul_cancel₀ _ hden.ne'
    have cQ : ‖c • v‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      nlinarith
    have j3m := hzV t0 ht0 (c • v) cQ
    let f : ℝ → E := fun t ↦ c⁻¹ • beta ((t0, c • v), t - t0)
    have hshift (t : ℝ) (ht : t ∈ Set.Ioo (t0 - d) (t0 + d)) :
        t - t0 ∈ Set.Ioo (-d) d := by constructor <;> linarith [ht.1, ht.2]
    have htime : ∀ t ∈ Set.Ioo (t0 - d) (t0 + d), t ∈ U := by
      intro t ht
      have h := (azn (t0, c • v) j3m (t - t0) (hshift t ht)).1.1
      simpa only [add_sub_cancel] using h
    have hmap : Set.MapsTo (fun t : ℝ ↦ ((t0, c • v), t - t0))
        (Set.Ioo (t0 - d) (t0 + d)) (V ×ˢ Set.Ioo (-d) d) :=
      fun t ht ↦ ⟨j3m, hshift t ht⟩
    have hcomp : Qk ℝ ∞ (fun t : ℝ ↦ beta ((t0, c • v), t - t0))
        (Set.Ioo (t0 - d) (t0 + d)) :=
      aam.comp (contDiff_const.prodMk (contDiff_id.sub contDiff_const)).contDiffOn hmap
    refine ⟨f, htime, ?_, contDiffOn_const.smul hcomp, ?_⟩
    · dsimp only [f]
      rw [sub_self, oC (t0, c • v) j3m, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    · intro t ht
      have h := (azn (t0, c • v) j3m (t - t0) (hshift t ht)).2
      have h' := (h.scomp t ((hasDerivAt_id t).sub_const t0)).const_smul c⁻¹
      simpa only [Function.comp_def, id_eq, one_smul, B, add_sub_cancel, f,
        map_smul, Pi.smul_def] using h'
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.xT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem cnv (γ : ℝ → M) (I : Set ℝ) (s : ℝ)
    (hI : UniqueDiffWithinAt ℝ I s)
    (hγ : Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ s) :
    acy (n := n) γ I s = jV (n := n) γ s :=
  congrArg (fun L : ℝ →L[ℝ] Qb (𝓡 n) (γ s) ↦ L 1)
    (mfderivWithin_eq_mfderiv hI.uniqueMDiffWithinAt hγ)
def eXI (γ : ℝ → M) (I K : Set ℝ) (hKI : K ⊆ I)
    (hI : Jh ℝ I) (hK : Jh ℝ K)
    (hγ : ∀ s ∈ I, Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ s)
    (E : agB (n := n) I γ (acy (n := n) γ I)) :
    agB (n := n) K γ (acy (n := n) γ K) where
  extension := E.extension
  domain := E.domain
  acq := E.acq
  arY := fun s hs ↦ E.arY s (hKI hs)
  smooth := E.smooth
  agrees := by
    intro s hs
    rw [E.agrees s (hKI hs),
      cnv γ I s (hI s (hKI hs)) (hγ s (hKI hs)),
      cnv γ K s (hK s hs) (hγ s (hKI hs))]
theorem qfP {J : Set ℝ} (F : bY n M J)
    (time : ℝ → ℝ) (γ : ℝ → M) (I K : Set ℝ) (hKI : K ⊆ I)
    (hI : Jh ℝ I) (hK : Jh ℝ K)
    (hγ : ∀ s ∈ I, Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ s)
    (E : agB (n := n) I γ (acy (n := n) γ I))
    (s : ℝ) (hs : s ∈ K) :
    ajM F time γ (acy (n := n) γ K) K
      (eXI γ I K hKI hI hK hγ E) s =
      ajM F time γ (acy (n := n) γ I) I E s := by
  change deriv (fun r ↦ E.extension r (γ s)) s +
    (F.connection (time s)).connection (E.extension s) (γ s) (acy γ K s) =
    deriv (fun r ↦ E.extension r (γ s)) s +
    (F.connection (time s)).connection (E.extension s) (γ s) (acy γ I s)
  rw [cnv γ I s (hI s (hKI hs)) (hγ s (hKI hs)),
    cnv γ K s (hK s hs) (hγ s (hKI hs))]
theorem iFA {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (I K : Set ℝ) (hKI : K ⊆ I)
    (hI : Jh ℝ I) (hK : Jh ℝ K)
    (hγ : ∀ s ∈ I, Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ s)
    (E : agB (n := n) I γ (acy (n := n) γ I))
    (s : ℝ) (hs : s ∈ K) (heq : aTN F T γ I E s) :
    aTN F T γ K
      (eXI γ I K hKI hI hK hγ E) s := by
  intro W
  unfold aUN
  rw [qfP F (fun r ↦ T - r ^ 2) γ I K hKI hI hK hγ E s hs,
    cnv γ K s (hK s hs) (hγ s (hKI hs))]
  have h := heq W
  unfold aUN at h
  rwa [cnv γ I s (hI s (hKI hs)) (hγ s (hKI hs))] at h
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
noncomputable def aQr (γ : ℝ → M) (s : ℝ) : Ql (𝓡 n) M :=
  ⟨γ s, jV γ s⟩
set_option backward.isDefEq.respectTransparency false in
theorem f16 (γ : ℝ → M) (I : Set ℝ) (hI : IsOpen I)
    (hγ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ I) :
    Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞ (aQr (n := n) γ) I := by
  have oq : Qo ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
      ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) ∞
      (fun q : ℝ × ℝ ↦ (⟨q.1, q.2⟩ : Ql (𝓘(ℝ, ℝ)) ℝ)) := by
    convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(ℝ, ℝ)) (n := ∞)) using 1
    rw [chartedSpaceSelf_prod]
    rfl
  have ht : Qo (𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) ∞
      (fun s : ℝ ↦ (⟨s, 1⟩ : Ql (𝓘(ℝ, ℝ)) ℝ)) :=
    oq.comp (contMDiff_id.prodMk contMDiff_const)
  have h := (hγ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hI.uniqueMDiffOn).comp
    ht.contMDiffOn (fun s hs ↦ hs)
  apply h.congr
  intro s hs
  change Bundle.TotalSpace.mk' V (γ s) ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ s) 1) =
    Bundle.TotalSpace.mk' V (γ s) ((mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) γ I s) 1)
  rw [mfderivWithin_of_isOpen hI hs]
theorem h5a [T2Space M] : T2Space (Ql (𝓡 n) M) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hxy
  by_cases hbase : x.proj = y.proj
  · let e := trivializationAt V (Qb (𝓡 n) : M → Type _) x.proj
    have hx : x ∈ e.source := e.mem_source.mpr
      (FiberBundle.mem_baseSet_trivializationAt' x.proj)
    have hy : y ∈ e.source := by
      apply e.mem_source.mpr
      rw [← hbase]
      exact FiberBundle.mem_baseSet_trivializationAt' x.proj
    have hne : e x ≠ e y := fun h ↦ hxy (e.toOpenPartialHomeomorph.injOn hx hy h)
    exact (e.toOpenPartialHomeomorph.continuousAt hx).disjoint
      (disjoint_nhds_nhds.mpr hne) (e.toOpenPartialHomeomorph.continuousAt hy)
  · exact (FiberBundle.continuous_proj V (Qb (𝓡 n))).continuousAt.disjoint
      (disjoint_nhds_nhds.mpr hbase)
      (FiberBundle.continuous_proj V (Qb (𝓡 n))).continuousAt
theorem mlf {γ δ : ℝ → M} {s : ℝ} (h : γ =ᶠ[𝓝 s] δ) :
    aQr (n := n) γ =ᶠ[𝓝 s] aQr (n := n) δ := by
  filter_upwards [eventually_eventuallyEq_nhds.2 h] with t ht
  apply Bundle.TotalSpace.ext ht.self_of_nhds
  exact heq_of_eq (congrArg (fun L : ℝ →L[ℝ] V ↦ L 1)
    (ht.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)))
end PoincareMT.xT
end
section
open scoped Manifold ContDiff
namespace PoincareMT.xT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {W : Type*} [Qg W] [Qi ℝ W]
set_option backward.isDefEq.respectTransparency false in
theorem gLY (f : ℝ × M → W) (γ : ℝ → M) (s : ℝ)
    (hf : Qh ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, W)) f (s, γ s))
    (hγ : Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ s) :
    Qp (fun t ↦ f (t, γ t))
      (deriv (fun t ↦ f (t, γ s)) s +
        mvfderiv (𝓡 n) (fun x ↦ f (s, x)) (γ s) (jV γ s)) s := by
  have r7 := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s).prodMk hγ.hasMFDerivAt
  have hcomp := (hf.hasMFDerivAt.comp s r7).hasFDerivAt.hasDerivAt
  have hsplit := mfderiv_prod_eq_add_apply
    (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n) (I'' := 𝓘(ℝ, W))
    (v := (1, jV γ s)) hf
  have htime : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, W)) (fun t ↦ f (t, γ s)) s 1 =
      deriv (fun t ↦ f (t, γ s)) s := by
    exact (congrArg (fun L : ℝ →L[ℝ] W ↦ L 1)
      (mfderiv_eq_fderiv (f := fun t ↦ f (t, γ s)) (x := s))).trans
        fderiv_apply_one_eq_deriv
  have hvalue : mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, W)) f (s, γ s)
      (1, jV γ s) =
      deriv (fun t ↦ f (t, γ s)) s +
        mvfderiv (𝓡 n) (fun x ↦ f (s, x)) (γ s) (jV γ s) := by
    exact hsplit.trans (congrArg (· +
      mvfderiv (𝓡 n) (fun x ↦ f (s, x)) (γ s) (jV γ s)) htime)
  convert! hcomp using 1
  exact hvalue.symm
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem dVR {I : Set ℝ} {γ : ℝ → M}
    {Y : ∀ s, Qb (𝓡 n) (γ s)}
    (E : agB I γ Y) {s : ℝ} {x : M}
    (h : (s, x) ∈ E.domain) : Qv ℝ (fun r ↦ E.extension r x) s := by
  let : Qg (Qb (𝓡 n) x) :=
    inferInstanceAs (Qg (Qa ℝ (Fin n)))
  let : Qi ℝ (Qb (𝓡 n) x) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hmap := (E.smooth _ h).contMDiffAt (E.acq.mem_nhds h)
  have sO : Qj (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun r ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) x
        (E.extension r x)) s :=
    hmap.comp s (f := fun r : ℝ ↦ (r, x)) (contMDiffAt_id.prodMk contMDiffAt_const)
  have hc : Qt ℝ ∞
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
    Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y
        (E.extension s y)) x :=
  ((E.smooth _ h).contMDiffAt (E.acq.mem_nhds h)).comp x
    (contMDiffAt_const.prodMk contMDiffAt_id)
theorem fpS {I : Set ℝ} {γ : ℝ → M}
    {Y : ∀ s, Qb (𝓡 n) (γ s)}
    (E : agB I γ Y) {f c : ℝ → ℝ} {z : ℝ × M}
    (h : (f z.1, z.2) ∈ E.domain)
    (hf : Qt ℝ ∞ f z.1) (hc : Qt ℝ ∞ c z.1) :
    Qj ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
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
end PoincareMT.aaE.Variation.Geometry
end
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
noncomputable def gL9
    {I U : Set ℝ} {γ : ℝ → M}
    {Y : ∀ s, Qb (𝓡 n) (γ s)}
    (e : Bundle.Trivialization (Qa ℝ (Fin n))
      (Bundle.TotalSpace.proj : Bundle.TotalSpace (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) → M))
    [MemTrivializationAtlas e]
    (y : ℝ → Qa ℝ (Fin n)) (hU : IsOpen U) (hIU : I ⊆ U)
    (hγ : ∀ s ∈ I, γ s ∈ e.baseSet)
    (hy : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ y U)
    (hY : ∀ s ∈ I, e.symm (γ s) (y s) = Y s) :
    agB I γ Y where
  extension s x := e.symm x (y s)
  domain := U ×ˢ e.baseSet
  acq := hU.prod e.open_baseSet
  arY s hs := ⟨hIU hs, hγ s hs⟩
  smooth := by
    have hmap : Qd ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
        (fun z : ℝ × M ↦ (z.2, y z.1)) (U ×ˢ e.baseSet) :=
      contMDiffOn_snd.prodMk (hy.comp contMDiffOn_fst (fun _ hz ↦ hz.1))
    exact (e.contMDiffOn_symm.comp hmap
      (fun _ hz ↦ e.mem_target.mpr hz.2)).congr
        (fun z hz ↦ e.mk_symm hz.2 (y z.1))
  agrees := hY
end PoincareMT.aaE.Variation.Geometry
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "P" => ModelWithCorners.prod (𝓘(ℝ, ℝ)) (𝓡 n)
set_option backward.isDefEq.respectTransparency false in
theorem jsn
    (X : ℝ → (x : M) → Qb (𝓡 n) x) (D : Set (ℝ × M))
    (hX : Qd P ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × M ↦ (⟨z.2, X z.1 z.2⟩ : Ql (𝓡 n) M)) D) :
    Qd P ((P).prod (𝓘(ℝ, ℝ × V))) ∞
      (fun z : ℝ × M ↦ (⟨z, (0, X z.1 z.2)⟩ : Ql P (ℝ × M))) D := by
  have htime : Qo P ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) ∞
      (fun z : ℝ × M ↦ (⟨z.1, (0 : ℝ)⟩ : Ql (𝓘(ℝ, ℝ)) ℝ)) :=
    (Bundle.contMDiff_zeroSection (IB := 𝓘(ℝ, ℝ)) (F := ℝ) (𝕜 := ℝ)
      (E := (Qb (𝓘(ℝ, ℝ)) : ℝ → Type _))).comp contMDiff_fst
  exact contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn
    (htime.contMDiffOn.prodMk hX)
set_option backward.isDefEq.respectTransparency false in
theorem j2N {ι : Type*} [Fintype ι]
    (ρ : ι → ℝ → ℝ) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i))
    (U : ι → Set ℝ) (O : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hO : ∀ i, IsOpen (O i))
    (X : ι → ℝ → (x : M) → Qb (𝓡 n) x)
    (hX : ∀ i, Qd P ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × M ↦ (⟨z.2, X i z.1 z.2⟩ : Ql (𝓡 n) M)) (U i ×ˢ O i)) :
    Qd P ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × M ↦
        (⟨z.2, ∑ i, ρ i z.1 • X i z.1 z.2⟩ : Ql (𝓡 n) M))
      (⋂ i, ((tsupport (ρ i))ᶜ ×ˢ Set.univ) ∪ (U i ×ˢ O i)) := by
  classical
  let D : Set (ℝ × M) := ⋂ i, ((tsupport (ρ i))ᶜ ×ˢ Set.univ) ∪ (U i ×ˢ O i)
  let A : ι → (z : ℝ × M) → Qb P z := fun i z ↦ (0, X i z.1 z.2)
  have hAi (i : ι) : Qd P ((P).prod (𝓘(ℝ, ℝ × V))) ∞
      (fun z : ℝ × M ↦ (⟨z, ρ i z.1 • A i z⟩ : Ql P (ℝ × M))) D := by
    intro z hz
    have hz' := Set.mem_iInter.mp hz i
    rcases hz' with hz0 | hzU
    · have hN : IsOpen ((tsupport (ρ i))ᶜ ×ˢ (Set.univ : Set M)) :=
        (isClosed_tsupport (ρ i)).isOpen_compl.prod isOpen_univ
      apply (Bundle.contMDiffAt_zeroSection (IB := P) (F := ℝ × V)
        (E := Qb P) (n := ∞) (x := z)).congr_of_eventuallyEq
          (f₁ := fun w : ℝ × M ↦ (⟨w, ρ i w.1 • A i w⟩ : Ql P (ℝ × M))) ?_
        |>.contMDiffWithinAt
      filter_upwards [hN.mem_nhds hz0] with w hw
      have hzero : ρ i w.1 = 0 := by
        by_contra hn
        exact hw.1 (subset_tsupport (ρ i) (Function.mem_support.mpr hn))
      simp [hzero, Bundle.zeroSection]
    · have hs := ((hρ i).contMDiff.comp contMDiff_fst).contMDiffOn.smul_section
        (jsn (X i) (U i ×ˢ O i) (hX i))
      exact (hs.contMDiffAt ((hU i).prod (hO i) |>.mem_nhds hzU)).contMDiffWithinAt
  have hsum : Qd P ((P).prod (𝓘(ℝ, ℝ × V))) ∞
      (fun z : ℝ × M ↦
        (⟨z, ∑ i, ρ i z.1 • A i z⟩ : Ql P (ℝ × M))) D :=
    ContMDiffOn.sum_section (fun i _ ↦ hAi i)
  have r8 : Qo ((P).prod (𝓘(ℝ, ℝ × V))) ((𝓡 n).prod (𝓡 n)) ∞
      (tangentMap P (𝓡 n) (@Prod.snd ℝ M)) :=
    (contMDiff_snd (n := ∞)).contMDiff_tangentMap (by simp)
  have h := r8.comp_contMDiffOn hsum
  apply h.congr
  intro z hz
  change (⟨z.2, ∑ i, ρ i z.1 • X i z.1 z.2⟩ : Ql (𝓡 n) M) =
    tangentMap P (𝓡 n) (@Prod.snd ℝ M) ⟨z, ∑ i, ρ i z.1 • A i z⟩
  rw [tangentMap_prodSnd]
  apply congrArg (fun v : Qb (𝓡 n) z.2 ↦
    (⟨z.2, v⟩ : Ql (𝓡 n) M))
  change (∑ i, ρ i z.1 • X i z.1 z.2) = (∑ i, ρ i z.1 • A i z).2
  calc
    _ = ∑ i, (ContinuousLinearMap.snd ℝ ℝ V) (ρ i z.1 • A i z) := rfl
    _ = _ := (map_sum (ContinuousLinearMap.snd ℝ ℝ V) _ _).symm
end PoincareMT.aaE.Variation.Geometry
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe uV vV
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type uV} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem drB {E : Type vV}
    [Qg E] [Qi ℝ E] {U : Set E} (hU : IsOpen U)
    (α : E → M) (hα : Qd (𝓘(ℝ, E)) (𝓡 n) ∞ α U) (v : E) :
    Qd (𝓘(ℝ, E)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
        (mfderiv (𝓘(ℝ, E)) (𝓡 n) α s v)) U := by
  have hv : Qo (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun s : E ↦ (⟨s, v⟩ : Ql (𝓘(ℝ, E)) E)) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    exact contDiff_const
  have aks := hα.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hcomp := aks.comp hv.contMDiffOn (fun s hs ↦ hs)
  apply hcomp.congr
  intro s hs
  change Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
      (mfderiv (𝓘(ℝ, E)) (𝓡 n) α s v) =
    Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
      (mfderivWithin (𝓘(ℝ, E)) (𝓡 n) α U s v)
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hs)]
theorem iEf {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (H : ℝ × ℝ → M)
    (hH : Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ H W)
    (v : ℝ × ℝ) :
    Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (H z)
        (mfderiv ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) H z v)) W := by
  have hH' : Qd (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ H W := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hH
  have h := drB hW H hH' v
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  exact h
omit [Qf (𝓡 n) ∞ M] in
theorem mib (H : ℝ × ℝ → M) {z : ℝ × ℝ}
    (hH : Qh ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) H z) :
    jV (n := n) (fun r ↦ H (r, z.2)) z.1 =
      mfderiv ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) H z (1, 0) := by
  have hchain := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ))
    (I' := (𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (I'' := 𝓡 n)
    (f := fun r : ℝ ↦ (r, z.2)) (g := H) z.1 hH
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const) (1 : ℝ)
  rw [mfderiv_prod_left] at hchain
  exact hchain
omit [Qf (𝓡 n) ∞ M] in
theorem j1s (H : ℝ × ℝ → M) {z : ℝ × ℝ}
    (hH : Qh ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) H z) :
    jV (n := n) (fun r ↦ H (z.1, r)) z.2 =
      mfderiv ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) H z (0, 1) := by
  have hchain := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ))
    (I' := (𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (I'' := 𝓡 n)
    (f := fun r : ℝ ↦ (z.1, r)) (g := H) z.2 hH
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (1 : ℝ)
  rw [mfderiv_prod_right] at hchain
  exact hchain
theorem j1p {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (H : ℝ × ℝ → M)
    (hH : Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ H W) :
    Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (H z)
        (jV (n := n) (fun r ↦ H (r, z.2)) z.1)) W := by
  apply (iEf hW H hH (1, 0)).congr
  intro z hz
  exact congrArg (fun w : Qb (𝓡 n) (H z) ↦
    Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (H z) w)
      (mib H
        (((hH z hz).contMDiffAt (hW.mem_nhds hz)).mdifferentiableAt (by simp)))
theorem j1q {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (H : ℝ × ℝ → M)
    (hH : Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ H W) :
    Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (H z)
        (jV (n := n) (fun r ↦ H (z.1, r)) z.2)) W := by
  apply (iEf hW H hH (0, 1)).congr
  intro z hz
  exact congrArg (fun w : Qb (𝓡 n) (H z) ↦
    Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (H z) w)
      (j1s H
        (((hH z hz).contMDiffAt (hW.mem_nhds hz)).mdifferentiableAt (by simp)))
theorem iEe {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) :
    Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (V.ac1 s)
        (atq V s)) ((fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH) := by
  exact (j1q V.aKW
    (fun z ↦ V.wJ z.1 z.2) V.azM).comp
      (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun s hs ↦ hs)
end PoincareMT.aaE.Variation.Geometry
end
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem iDM {γ δ : ℝ → M} {t : ℝ}
    (heq : γ =ᶠ[nhds t] δ) :
    (jV (n := n) γ t : Qa ℝ (Fin n)) = jV (n := n) δ t := by
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
  exact congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) ↦ L 1) hd
set_option backward.isDefEq.respectTransparency false in
theorem d6j {E : Type v}
    [Qg E] [Qi ℝ E] (f : E → M) (Z W : E)
    (hf : Qh (𝓘(ℝ, E)) (𝓡 n) f Z) :
    (jV (n := n) (fun r : ℝ ↦ f (Z + r • W)) 0 : Qa ℝ (Fin n)) =
      mfderiv (𝓘(ℝ, E)) (𝓡 n) f Z W := by
  have w8 : Qp (fun r : ℝ ↦ Z + r • W) W 0 := by
    have hsmul : Qp (fun r : ℝ ↦ r • W) W 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const W
    exact hsmul.const_add Z
  have hvalue : (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) (fun r : ℝ ↦ Z + r • W) 0) 1 = W := by
    exact (congrArg (fun L : ℝ →L[ℝ] E ↦ L 1)
      (mfderiv_eq_fderiv (f := fun r : ℝ ↦ Z + r • W) (x := 0))).trans
      ((congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) w8.hasFDerivAt.fderiv).trans
        (ContinuousLinearMap.toSpanSingleton_apply_one ℝ W))
  have hf' : Qh (𝓘(ℝ, E)) (𝓡 n) f (Z + (0 : ℝ) • W) := by
    simpa only [zero_smul, add_zero] using hf
  have hcomp := congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) ↦ L 1)
    (mfderiv_comp (f := fun r : ℝ ↦ Z + r • W) (g := f)
      0 hf' w8.hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
  have akj := hcomp.trans (congrArg
    (fun v : E ↦ mfderiv (𝓘(ℝ, E)) (𝓡 n) f (Z + (0 : ℝ) • W) v) hvalue)
  have hpoint := congrArg (fun L : E →L[ℝ] Qa ℝ (Fin n) ↦ L W)
    (mfderiv_congr_point (I := 𝓘(ℝ, E)) (I' := 𝓡 n) (f := f)
      (show Z + (0 : ℝ) • W = Z by simp))
  exact akj.trans hpoint
set_option backward.isDefEq.respectTransparency false in
theorem qgl (α : ℝ → M) (s : ℝ)
    (hα : Qh (𝓘(ℝ, ℝ)) (𝓡 n) α (s ^ 2)) :
    jV (n := n) (fun r ↦ α (r ^ 2)) s =
      (2 * s) • jV (n := n) α (s ^ 2) := by
  have hsq : Qp (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hvalue : (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r : ℝ ↦ r ^ 2) s) 1 = 2 * s := by
    exact (congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      (mfderiv_eq_fderiv (f := fun r : ℝ ↦ r ^ 2) (x := s))).trans
      ((congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hsq.hasFDerivAt.fderiv).trans
        (ContinuousLinearMap.toSpanSingleton_apply_one ℝ (2 * s)))
  let L : ℝ →L[ℝ] Qb (𝓡 n) (α (s ^ 2)) :=
    mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) α (s ^ 2)
  have hcomp := congrArg (fun A : ℝ →L[ℝ] Qb (𝓡 n) (α (s ^ 2)) ↦ A 1)
    (mfderiv_comp (f := fun r : ℝ ↦ r ^ 2) (g := α)
      s hα hsq.hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
  have hlin : L (2 * s) = (2 * s) • L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul (2 * s) (1 : ℝ)
  exact hcomp.trans ((congrArg L hvalue).trans hlin)
end PoincareMT.aaE.Variation.Geometry
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.aun
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem dGe {I : Set ℝ} (x : M) (α : ℝ → M)
    (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α I)
    (hsrc : MapsTo α I (chartAt (Qa ℝ (Fin n)) x).source) :
    Qk ℝ ∞ ((extChartAt (𝓡 n) x) ∘ α) I := by
  apply ContMDiffOn.contDiffOn
  apply (contMDiffOn_extChartAt (I := 𝓡 n) (x := x)).comp hα
  intro r hr
  simpa only [mem_preimage, extChartAt_source] using hsrc hr
theorem iD7 {a b : ℝ} (hab : a < b)
    (x : M) (α : ℝ → M) (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α (Icc a b))
    (hsrc : MapsTo α (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source) :
    ∃ (β : ℝ → M) (U : Set ℝ), IsOpen U ∧ Icc a b ⊆ U ∧
      Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β U ∧ EqOn β α (Icc a b) := by
  let e := extChartAt (𝓡 n) x
  have hu : Qk ℝ ∞ (e ∘ α) (Icc a b) := dGe x α hα hsrc
  obtain ⟨v, hv, hvα⟩ := fic hab (e ∘ α) hu
  let U := v ⁻¹' e.target
  have hU : IsOpen U := (isOpen_extChartAt_target (I := 𝓡 n) x).preimage hv.continuous
  have aG9 : MapsTo α (Icc a b) e.source := by simpa only [e, extChartAt_source] using hsrc
  have hsub : Icc a b ⊆ U := by
    intro s hs
    change v s ∈ e.target
    rw [hvα hs]
    exact e.map_source (aG9 hs)
  refine ⟨e.symm ∘ v, U, hU, hsub, ?_, ?_⟩
  · exact (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).comp hv.contMDiff.contMDiffOn
      (fun s hs ↦ hs)
  · intro s hs
    change e.symm (v s) = α s
    rw [hvα hs]
    exact e.left_inv (aG9 hs)
theorem j1O {a b : ℝ} (hab : a < b) (α : ℝ → M)
    (hα : Qm α (Icc a b)) :
    ∃ c d : ℝ, a < c ∧ c < b ∧ a < d ∧ d < b ∧
      MapsTo α (Icc a c) (chartAt (Qa ℝ (Fin n)) (α a)).source ∧
      MapsTo α (Icc d b) (chartAt (Qa ℝ (Fin n)) (α b)).source := by
  let f : Icc a b → M := fun s ↦ α s
  have hf : Qw f := continuousOn_iff_continuous_domRestrict.mp hα
  let γ := f ∘ projIcc a b hab.le
  have hγ : Qw γ := hf.comp continuous_projIcc
  have hγα : EqOn γ α (Icc a b) := by
    intro s hs
    simp only [γ, Function.comp_apply, projIcc_of_mem hab.le hs, f]
  have hleft : γ ⁻¹' (chartAt (Qa ℝ (Fin n)) (α a)).source ∈ 𝓝 a := by
    apply hγ.continuousAt.preimage_mem_nhds
    apply (chartAt (Qa ℝ (Fin n)) (α a)).open_source.mem_nhds
    rw [hγα ⟨le_rfl, hab.le⟩]
    exact mem_chart_source _ _
  have hright : γ ⁻¹' (chartAt (Qa ℝ (Fin n)) (α b)).source ∈ 𝓝 b := by
    apply hγ.continuousAt.preimage_mem_nhds
    apply (chartAt (Qa ℝ (Fin n)) (α b)).open_source.mem_nhds
    rw [hγα ⟨hab.le, le_rfl⟩]
    exact mem_chart_source _ _
  obtain ⟨l, r, ⟨hla, har⟩, hL⟩ := mem_nhds_iff_exists_Ioo_subset.mp hleft
  obtain ⟨l', r', ⟨hlb, hbr⟩, hR⟩ := mem_nhds_iff_exists_Ioo_subset.mp hright
  obtain ⟨c, hac, hcm⟩ := exists_between (lt_min hab har)
  obtain ⟨d, hmd, hdb⟩ := exists_between (max_lt hab hlb)
  have hcb := hcm.trans_le (min_le_left b r)
  have had := (le_max_left a l').trans_lt hmd
  refine ⟨c, d, hac, hcb, had, hdb, ?_, ?_⟩
  · intro s hs
    have h := hL ⟨hla.trans_le hs.1, hs.2.trans_lt (hcm.trans_le (min_le_right b r))⟩
    change γ s ∈ (chartAt (Qa ℝ (Fin n)) (α a)).source at h
    rwa [hγα ⟨hs.1, hs.2.trans hcb.le⟩] at h
  · intro s hs
    have h := hR ⟨((le_max_right a l').trans_lt hmd).trans_le hs.1, hs.2.trans_lt hbr⟩
    change γ s ∈ (chartAt (Qa ℝ (Fin n)) (α b)).source at h
    rwa [hγα ⟨had.le.trans hs.1, hs.2⟩] at h
set_option maxHeartbeats 800000 in
theorem j1P {a b : ℝ} (hab : a < b)
    (α : ℝ → M) (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α (Icc a b)) :
    ∃ (β : ℝ → M) (U : Set ℝ), IsOpen U ∧ Icc a b ⊆ U ∧
      Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β U ∧ EqOn β α (Icc a b) := by
  classical
  obtain ⟨c, d, hac, hcb, had, hdb, mhW, mhX⟩ :=
    j1O (n := n) hab α hα.continuousOn
  obtain ⟨L, UL, hUL, cqG, hL, iD9⟩ := iD7 hac (α a) α
    (hα.mono (Icc_subset_Icc le_rfl hcb.le)) mhW
  obtain ⟨R, UR, hUR, bZt, hR, iEa⟩ := iD7 hdb (α b) α
    (hα.mono (Icc_subset_Icc had.le le_rfl)) mhX
  let β : ℝ → M := fun s ↦ if s ≤ a then L s else if b ≤ s then R s else α s
  let U := ((Iio c ∩ UL) ∪ Ioo a b) ∪ (Ioi d ∩ UR)
  have hβL : EqOn β L (Iio c) := by
    intro s hs
    dsimp only [β]
    split_ifs with hsa hbs
    · rfl
    · exact False.elim ((lt_of_lt_of_le hs hcb.le).not_ge hbs)
    · exact (iD9 ⟨(lt_of_not_ge hsa).le, hs.le⟩).symm
  have hβR : EqOn β R (Ioi d) := by
    intro s hs
    have has : a < s := had.trans hs
    dsimp only [β]
    rw [if_neg has.not_ge]
    split_ifs with hbs
    · rfl
    · exact (iEa ⟨hs.le, (lt_of_not_ge hbs).le⟩).symm
  have hβα : EqOn β α (Ioo a b) := by
    intro s hs
    simp only [β, if_neg hs.1.not_ge, if_neg hs.2.not_ge]
  refine ⟨β, U, ((isOpen_Iio.inter hUL).union isOpen_Ioo).union
    (isOpen_Ioi.inter hUR), ?_, ?_, ?_⟩
  · intro s hs
    rcases eq_or_lt_of_le hs.1 with hsa | has
    · subst s
      exact Or.inl (Or.inl ⟨hac, cqG ⟨le_rfl, hac.le⟩⟩)
    · rcases eq_or_lt_of_le hs.2 with hsb | hsb
      · subst s
        exact Or.inr ⟨hdb, bZt ⟨hdb.le, le_rfl⟩⟩
      · exact Or.inl (Or.inr ⟨has, hsb⟩)
  · intro s hs
    rcases hs with (hs | hs) | hs
    · exact (((hL s hs.2).contMDiffAt (hUL.mem_nhds hs.2)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Iio.mem_nhds hs.1) hβL)).contMDiffWithinAt
    · exact (((hα s (Ioo_subset_Icc_self hs)).contMDiffAt (Icc_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) hβα)).contMDiffWithinAt
    · exact (((hR s hs.2).contMDiffAt (hUR.mem_nhds hs.2)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs.1) hβR)).contMDiffWithinAt
  · intro s hs
    rcases eq_or_lt_of_le hs.1 with hsa | has
    · subst s
      exact (hβL hac).trans (iD9 ⟨le_rfl, hac.le⟩)
    · rcases eq_or_lt_of_le hs.2 with hsb | hsb
      · subst s
        exact (hβR hdb).trans (iEa ⟨hdb.le, le_rfl⟩)
      · exact hβα ⟨has, hsb⟩
end PoincareMT.aaE.aun
end
section
open Set Filter Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaE.aun
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem mje (m : ℕ) (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (γ : ℝ → M) (f : Fin m → ℝ → M)
    (hf : ∀ i, Qo (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (f i))
    (hleft : ∀ i s, s ≤ t i.castSucc → f i s = γ (t i.castSucc))
    (hright : ∀ i s, t i.succ ≤ s → f i s = γ (t i.succ))
    (f0g : ∀ i, f i =ᶠ[𝓝 (t i.castSucc)] fun _ ↦ γ (t i.castSucc))
    (gKn : ∀ i, f i =ᶠ[𝓝 (t i.succ)] fun _ ↦ γ (t i.succ)) :
    ∃ g : ℝ → M, Qo (𝓘(ℝ, ℝ)) (𝓡 n) ∞ g ∧
      (∀ i, EqOn g (f i) (Icc (t i.castSucc) (t i.succ))) ∧
      (∀ s, s ≤ t 0 → g s = γ (t 0)) ∧
      (∀ s, t (Fin.last m) ≤ s → g s = γ (t (Fin.last m))) ∧
      (g =ᶠ[𝓝 (t 0)] fun _ ↦ γ (t 0)) ∧
      (g =ᶠ[𝓝 (t (Fin.last m))] fun _ ↦ γ (t (Fin.last m))) := by
  classical
  induction m with
  | zero =>
    refine ⟨fun _ ↦ γ (t 0), contMDiff_const, ?_, fun _ _ ↦ rfl,
      fun _ _ ↦ rfl, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    let t₀ : Fin (m + 1) → ℝ := fun i ↦ t i.castSucc
    let f₀ : Fin m → ℝ → M := fun i ↦ f i.castSucc
    have ht₀ : Monotone t₀ := fun _ _ hij ↦ ht hij
    obtain ⟨g₀, hg₀, zb4, iFK, iFL, zb5, qhe⟩ :=
      ih t₀ ht₀ f₀ (fun i ↦ hf i.castSucc)
        (fun i ↦ hleft i.castSucc) (fun i ↦ hright i.castSucc)
        (fun i ↦ f0g i.castSucc) (fun i ↦ gKn i.castSucc)
    let c := t (Fin.last m).castSucc
    let d := t (Fin.last (m + 1))
    let f₁ := f (Fin.last m)
    let g := (Iic c).piecewise g₀ f₁
    have hac : t 0 ≤ c := ht (Fin.zero_le _)
    have hcd : c ≤ d := ht (Fin.castSucc_le_succ (Fin.last m))
    have hfg : g₀ =ᶠ[𝓝 c] f₁ := qhe.trans (f0g (Fin.last m)).symm
    have hg : Qo (𝓘(ℝ, ℝ)) (𝓡 n) ∞ g :=
      hg₀.piecewise_Iic (hf (Fin.last m)) hfg
    have j3y (s : ℝ) (hs : s ≤ c) : g s = g₀ s :=
      piecewise_eq_of_mem (Iic c) g₀ f₁ hs
    have mmd (s : ℝ) (hs : c ≤ s) : g s = f₁ s := by
      by_cases hsc : s ≤ c
      · have iEW : s = c := le_antisymm hsc hs
        rw [iEW, j3y c le_rfl, iFL c le_rfl]
        exact (hleft (Fin.last m) c le_rfl).symm
      · exact piecewise_eq_of_notMem (Iic c) g₀ f₁ hsc
    have hgc : g =ᶠ[𝓝 c] fun _ ↦ γ c := by
      filter_upwards [qhe, f0g (Fin.last m)] with s h₀ h₁
      simp only [g, piecewise]
      split_ifs <;> assumption
    refine ⟨g, hg, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · intro s hs
        exact mmd s hs.1
      · intro s hs
        have hs' : s ≤ c := hs.2.trans (ht (show j.castSucc.succ ≤
          (Fin.last m).castSucc from by simp only [Fin.succ_castSucc]; exact
          Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j.succ)))
        rw [j3y s hs']
        exact zb4 j hs
    · intro s hs
      exact (j3y s (hs.trans hac)).trans (iFK s hs)
    · intro s hs
      exact (mmd s (hcd.trans hs)).trans (hright (Fin.last m) s hs)
    · rcases hac.lt_or_eq with hac | hac
      · filter_upwards [zb5, Iio_mem_nhds hac] with s hs hsc
        exact (j3y s hsc.le).trans hs
      · simpa only [hac] using hgc
    · rcases hcd.lt_or_eq with hcd | hcd
      · filter_upwards [gKn (Fin.last m), Ioi_mem_nhds hcd] with s hs hsc
        exact (mmd s hsc.le).trans hs
      · simpa only [hcd] using hgc
open MeasureTheory
open scoped intervalIntegral
theorem dd7 {m : ℕ} (t : Fin (m + 1) → ℝ) (f : ℝ → ℝ)
    (hf : ∀ i : Fin m, Jb f volume (t i.castSucc) (t i.succ)) :
    Jb f volume (t 0) (t (Fin.last m)) ∧
      (∑ i : Fin m, ∫ s in t i.castSucc..t i.succ, f s) =
        ∫ s in t 0..t (Fin.last m), f s := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hint, heq⟩ := ih (fun i ↦ t i.castSucc) (fun i ↦ hf i.castSucc)
    refine ⟨hint.trans (hf (Fin.last m)), ?_⟩
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin m, ∫ s in t i.castSucc.castSucc..t i.castSucc.succ, f s) =
      ∫ s in t 0..t (Fin.last m).castSucc, f s at heq
    rw [heq]
    exact intervalIntegral.integral_add_adjacent_intervals hint (hf (Fin.last m))
end PoincareMT.aaE.aun
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] {g : RiemannianMetric n M}
noncomputable def f1X (D : aO g)
    (hR : vX D.wX) (q : M)
    (v w : Qb (𝓡 n) q) :
    Qb (𝓡 n) q →L[ℝ] Qb (𝓡 n) q →L[ℝ] ℝ := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qb (𝓡 n) q) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) q
  exact fpL (((hR.1 q).choose.curryLeft v).curryMid 1 w)
theorem gMG (D : aO g)
    (hR : vX D.wX) (q : M)
    (v w a b : Qb (𝓡 n) q) :
    f1X D hR q v w a b = D.jW q v a w b := by
  simp only [f1X, iFO]
  change (hR.1 q).choose (Fin.cons v ((1 : Fin 3).insertNth w ![a, b])) = _
  rw [← (hR.1 q).choose_spec]
  rfl
noncomputable def deN (D : aO g)
    (hR : vX D.wX) (p : M)
    (v w : Qb (𝓡 n) p) (q : M) :
    Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) p →L[ℝ] ℝ := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (f1X D hR q (aO4 p q v) (aO4 p q w)).bilinearComp
    (aO4 p q) (aO4 p q)
theorem iFR (D : aO g)
    (hR : vX D.wX) (p : M)
    (v w : Qb (𝓡 n) p) (q : M) (a b : Qb (𝓡 n) p) :
    deN D hR p v w q a b =
      D.jW q (aO4 p q v) (aO4 p q a)
        (aO4 p q w) (aO4 p q b) :=
  gMG D hR q _ _ _ _
theorem zcq (D : aO g)
    (hR : vX D.wX) (p : M)
    (v w : Qb (𝓡 n) p) :
    deN D hR p v w p = f1X D hR p v w := by
  ext a b
  simp only [iFR, gMG, fII,
    ContinuousLinearMap.id_apply]
theorem zcp (D : aO g)
    (hR : vX D.wX) (p : M)
    (v w : Qb (𝓡 n) p) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    Qd (𝓡 n) (𝓘(ℝ, Qb (𝓡 n) p →L[ℝ]
      Qb (𝓡 n) p →L[ℝ] ℝ)) ∞ (deN D hR p v w)
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p
  apply gLV.mpr
  intro a b
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  have h := hR.2 e.baseSet e.open_baseSet
    (fun i q ↦ aO4 p q (![v, a, w, b] i)) (fun i ↦ eLR p _)
  simpa [iFR, aO.wX, e] using h
theorem iFP (D : aO g)
    (hR : vX D.wX) (p : M)
    (X v w a b : Qb (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ deN D hR p v w q a b) p X =
      D.j7 D.wX p ![X, v, a, w, b] +
        D.jW p (bsW D p X v) a w b +
        D.jW p v (bsW D p X a) w b +
        D.jW p v a (bsW D p X w) b +
        D.jW p v a w (bsW D p X b) := by
  have h := jrb D D.wX p X ![v, a, w, b]
  have hzero (z : Qb (𝓡 n) p) :
      Function.update ![v, a, w, b] (0 : Fin 4) z = ![z, a, w, b] := by
    funext i
    fin_cases i <;> simp
  have hone (z : Qb (𝓡 n) p) :
      Function.update ![v, a, w, b] (1 : Fin 4) z = ![v, z, w, b] := by
    funext i
    fin_cases i <;> simp
  have htwo (z : Qb (𝓡 n) p) :
      Function.update ![v, a, w, b] (2 : Fin 4) z = ![v, a, z, b] := by
    funext i
    fin_cases i <;> simp
  have aGy (z : Qb (𝓡 n) p) :
      Function.update ![v, a, w, b] (3 : Fin 4) z = ![v, a, w, z] := by
    funext i
    fin_cases i <;> simp
  simpa [iFR, Fin.sum_univ_succ, hzero, hone, htwo, aGy,
    aO.wX, add_assoc] using h
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators Topology RealInnerProductSpace
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
noncomputable def iFS (g : RiemannianMetric n M)
    (T : r6 n M 2) (q : M) : ℝ :=
  ∑ i, T q ![g.orthonormalBasis q i, g.orthonormalBasis q i]
theorem qhu (g : RiemannianMetric n M)
    (T : r6 n M 2) (hT : vX T)
    (p q : M)
    (hq : q ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p).baseSet) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) p
    iFS g T q =
      dGq (cKw g p q) (d6G g T hT p q) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p
  letI : FiniteDimensional ℝ (Qb (𝓡 n) q) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) q
  have h := qhp (j1k p q hq) (cKw g p q)
    (by intro v w; rw [gLX]; rw [← j2L p q hq]; rfl)
    (dCn g T hT q) (g.orthonormalBasis q)
  rw [j2L] at h
  simpa only [iFS, d82, d6G] using! h.symm
theorem iFQ (g : RiemannianMetric n M) (p : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) p
    bf8 (cKw g p p) =
      (1 : Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) p) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [eXM, iDP]
  rfl
theorem jAW (g : RiemannianMetric n M)
    (T : r6 n M 2) (hT : vX T) :
    Qo (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (iFS g T) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro p
  letI : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  have hp : e.baseSet ∈ 𝓝 p :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p)
  have hG := (iDQ g p).contMDiffAt hp
  have hB := (jv4 g T hT p).contMDiffAt hp
  have hunit : IsUnit (bf8 (cKw g p p)) := by
    rw [iFQ]
    exact isUnit_one
  have h := (zcj _ _ hunit).contMDiffAt.comp p (hG.prodMk_space hB)
  apply h.congr_of_eventuallyEq
  filter_upwards [hp] with q hq
  exact qhu g T hT p q hq
theorem qhm {g : RiemannianMetric n M}
    (D : aO g) (T : r6 n M 2)
    (hT : vX T) (p : M) (X : Qb (𝓡 n) p) :
    mvfderiv (𝓡 n) (iFS g T) p X =
      ∑ i, D.j7 T p ![X, g.orthonormalBasis p i,
        g.orthonormalBasis p i] := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  have hp : e.baseSet ∈ 𝓝 p :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p)
  let G := cKw g p
  let B := d6G g T hT p
  let P := bsW D p X
  have hG := ((iDQ g p).contMDiffAt hp).mdifferentiableAt (by simp)
  have hB := ((jv4 g T hT p).contMDiffAt hp).mdifferentiableAt (by simp)
  let C := mvfderiv (𝓡 n) B p X -
    (B p).bilinearComp P (ContinuousLinearMap.id ℝ _) -
    (B p).bilinearComp (ContinuousLinearMap.id ℝ _) P
  have heval (f : M → Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) p →L[ℝ] ℝ)
      (hf : Qh (𝓡 n) (𝓘(ℝ, Qb (𝓡 n) p →L[ℝ]
        Qb (𝓡 n) p →L[ℝ] ℝ)) f p) (v w : Qb (𝓡 n) p) :
      mvfderiv (𝓡 n) (fun q ↦ f q v w) p X = mvfderiv (𝓡 n) f p X v w := by
    exact gMO
      ((ContinuousLinearMap.apply ℝ ℝ w).comp
        (ContinuousLinearMap.apply ℝ (Qb (𝓡 n) p →L[ℝ] ℝ) v)) f p hf X
  have hC (v w : Qb (𝓡 n) p) :
      C v w = D.j7 T p ![X, v, w] := by
    dsimp only [C]
    simp only [sub_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.id_apply]
    rw [← heval B hB, qhs D T hT]
    simp only [B, zcs, d82, P]
    ring
  have hunit : IsUnit (bf8 (G p)) := by
    dsimp only [G]
    rw [iFQ]
    exact isUnit_one
  have hder := qho G B p X hG hB hunit P C
    (by
      intro v w
      rw [← heval G hG, j1l D]
      simp only [G, iDP, P])
    (by
      intro v w
      dsimp only [C]
      simp only [sub_apply, ContinuousLinearMap.bilinearComp_apply,
        ContinuousLinearMap.id_apply]
      ring)
  have heq : iFS g T =ᶠ[𝓝 p] (fun q ↦ dGq (G q) (B q)) := by
    filter_upwards [hp] with q hq
    exact qhu g T hT p q hq
  rw [mvfderiv, heq.mfderiv_eq]
  change mvfderiv (𝓡 n) (fun q ↦ dGq (G q) (B q)) p X = _
  rw [hder, dGq]
  dsimp only [G]
  rw [iFQ, Ring.inverse_one, one_mul,
    iFN _ (g.orthonormalBasis p)]
  exact Finset.sum_congr rfl fun i _ ↦ hC _ _
end PoincareMT.xT
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {γ : ℝ → M} {s : ℝ}
omit [Qf (𝓡 n) ∞ M] in
theorem meV {f : M → ℝ}
    (hf : Qh (𝓡 n) (𝓘(ℝ, ℝ)) f (γ s))
    (hγ : Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ s) :
    Qp (f ∘ γ) (mvfderiv (𝓡 n) f (γ s) (jV γ s)) s := by
  apply (hf.comp s hγ).differentiableAt.hasDerivAt.congr_deriv
  change (fderiv ℝ (f ∘ γ) s) 1 = _
  rw [← mfderiv_eq_fderiv, mfderiv_comp s hf hγ]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem iC0 (g : RiemannianMetric n M)
    (hγ : Qo (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ) :
    Qw (fun t ↦ g.cV (γ t) (jV γ t)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  have adi : Qw
      (fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : Ql (𝓘(ℝ, ℝ)) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph (𝓘(ℝ, ℝ))).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hv : Qw (fun t ↦
      (⟨γ t, jV γ t⟩ : Ql (𝓡 n) M)) :=
    (hγ.continuous_tangentMap le_rfl).comp adi
  exact Real.continuous_sqrt.comp (hv.inner_bundle hv)
set_option backward.isDefEq.respectTransparency false in
theorem meW (g : RiemannianMetric n M)
    (hγ : Qo (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ) {a b : ℝ} (hab : a ≤ b) :
    g.pathELength γ a b =
      ENNReal.ofReal (∫ t in a..b, g.cV (γ t) (jV γ t)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have oM := iC0 g hγ
  have hi := oM.continuousOn.integrableOn_compact
    (μ := volume) (K := Set.Icc a b) isCompact_Icc
  delta RiemannianMetric.pathELength
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    (fun _ ↦ Real.sqrt_nonneg _))]
  apply lintegral_congr
  intro t
  rw [← ofReal_norm]
  congr 1
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
set_option maxHeartbeats 800000 in
theorem gxu (g : RiemannianMetric n M)
    (D : aO g) (q : M)
    (i j k l : Fin (Module.finrank ℝ (Qb (𝓡 n) q))) :
    |D.jW q (g.orthonormalBasis q i) (g.orthonormalBasis q j)
      (g.orthonormalBasis q k) (g.orthonormalBasis q l)| ≤ D.iQ q := by
  let N := Fin (Module.finrank ℝ (Qb (𝓡 n) q))
  let a : N → N → N → N → ℝ := fun i j k l ↦
    D.jW q (g.orthonormalBasis q i)
    (g.orthonormalBasis q j) (g.orthonormalBasis q k) (g.orthonormalBasis q l)
  change |a i j k l| ≤ Real.sqrt (∑ i, ∑ j, ∑ k, ∑ l, a i j k l ^ 2)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  calc
    a i j k l ^ 2 ≤ ∑ l, a i j k l ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
    _ ≤ ∑ k, ∑ l, a i j k l ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
        (Finset.mem_univ k)
    _ ≤ ∑ j, ∑ k, ∑ l, a i j k l ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦
        Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, a i j k l ^ 2 :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦
        Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))))
        (Finset.mem_univ i)
theorem cS3 (g : RiemannianMetric n M)
    (D : aO g) (q : M) :
    |D.aF q| ≤ (n : ℝ) ^ 2 * D.iQ q := by
  have hdim : Module.finrank ℝ (Qb (𝓡 n) q) = n := by
    change Module.finrank ℝ (Qa ℝ (Fin n)) = n
    simp
  calc
    |D.aF q| ≤ ∑ i, |D.e4 q (g.orthonormalBasis q i)
        (g.orthonormalBasis q i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |D.jW q (g.orthonormalBasis q i)
        (g.orthonormalBasis q j) (g.orthonormalBasis q i)
        (g.orthonormalBasis q j)| :=
      Finset.sum_le_sum (fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qb (𝓡 n) q)),
        ∑ _j : Fin (Module.finrank ℝ (Qb (𝓡 n) q)), D.iQ q :=
      Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦
        gxu g D q i j i j))
    _ = (n : ℝ) ^ 2 * D.iQ q := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
      ring
theorem iq9 {J I : Set ℝ} (F : bY n M J)
    [T3Space M] (acn : azg F I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, ∀ q : M, |(F.connection t).aF q| ≤ C := by
  obtain ⟨K, hK, hbound⟩ := acn.2
  refine ⟨(n : ℝ) ^ 2 * K, mul_nonneg (sq_nonneg _) hK, ?_⟩
  intro t ht q
  exact (cS3 (F.metric t) (F.connection t) q).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbound t ht q)) (sq_nonneg _))
end PoincareMT.abG
end
section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT.abG
variable {E : Type*} [Qg E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Qr E] [Qx E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
noncomputable local instance afrJ :
    Qg (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afrK :
    Qi ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem y3q {ι : Type*} [Fintype ι]
    (b : Qy ι ℝ E) {B : E → E →L[ℝ] E →L[ℝ] ℝ} {ρ u H ψ : E → ℝ}
    {x₀ : E} {r K S : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hu : Qm u (ball x₀ (4 * r)))
    (aUd : ConcaveOn ℝ (ball x₀ (4 * r)) (fun x ↦ u x - cT7 K x))
    (hB : Qk ℝ 1 B (ball x₀ r)) (hρ : Qk ℝ 1 ρ (ball x₀ r))
    (hi : ∀ x ∈ ball x₀ r, (B x).IsInvertible)
    (hsym : ∀ x ∈ ball x₀ r, ∀ v w, B x v w = B x w v)
    (hframe : ∀ x ∈ ball x₀ r, ∃ C : E ≃L[ℝ] E, ∀ v w, B x (C v) (C w) = inner ℝ v w)
    (hcoeff : ∀ x ∈ ball x₀ r, ‖fderiv ℝ B x‖ ≤ S ∧ ‖(B x).inverse‖ ≤ S ∧
      0 ≤ ρ x ∧ ρ x ≤ S ∧ ‖fderiv ℝ ρ x‖ ≤ S)
    (l7 : ∀ᵐ x ∂μ, x ∈ ball x₀ r → Qt ℝ 2 u x ∧
      LinearMap.trace ℝ E (fderiv ℝ (bko B ρ u) x).toLinearMap ≤ H x)
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ ball x₀ r)
    (hpos : ∀ x, 0 ≤ ψ x) (hH : Integrable (fun x ↦ ψ x * H x) μ) :
    Integrable (fun x ↦ u x * LinearMap.trace ℝ E
      (fderiv ℝ (bko B ρ ψ) x).toLinearMap) μ ∧
    (∫ x, u x * LinearMap.trace ℝ E
      (fderiv ℝ (bko B ρ ψ) x).toLinearMap ∂μ) ≤ ∫ x, ψ x * H x ∂μ := by
  obtain ⟨f, ε, G, hG, hε, _, hf, zL, oR, agQ, qO⟩ :=
    y1Z (μ := μ) hr hK hu aUd
  have hf2 (j : ℕ) : ContDiff ℝ 2 (f j) := (hf j).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
  have cQ : ball x₀ r ⊆ ball x₀ (4 * r) := ball_subset_ball (by linarith)
  have af3 := y3s (μ := μ) b isOpen_ball hB hρ hi
    (hu.mono cQ) hψ hc hs
  have alh (j : ℕ) := y1O (μ := μ) b isOpen_ball hB hρ hi hsym
    (hf2 j).contDiffOn hψ hc hs
  let v := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ (bko B ρ ψ) x).toLinearMap
  let a := fun j x ↦ ψ x * LinearMap.trace ℝ E
    (fderiv ℝ (bko B ρ (f j)) x).toLinearMap
  let C := S * (Fintype.card ι : ℝ) * (K + S * S * G) * S + S * S * G
  have hsup : tsupport v ⊆ tsupport ψ :=
    (mjW _).trans (gMw B ρ ψ)
  have hint : Tendsto (fun j ↦ ∫ x, a j x ∂μ) atTop (𝓝 (∫ x, u x * v x ∂μ)) := by
    have ht := y1T af3.1 af3.2
      (fun j ↦ (alh j).1) hε
      (fun j x hx ↦ zL j x (hs (hsup (subset_tsupport v hx))))
    simpa only [(alh _).2.2] using ht
  refine ⟨af3.2, y1U
    (fun j ↦ (alh j).2.1) hH
    ((hψ.continuous.integrable_of_hasCompactSupport hc).mul_const C) ?_ ?_ hint⟩
  · intro j
    exact Eventually.of_forall (fun x ↦ by
      by_cases hx : x ∈ tsupport ψ
      · have hxU := hs hx
        obtain ⟨A, hA⟩ := hframe x hxU
        obtain ⟨hDB, hI, hρ0, hρS, hdρ⟩ := hcoeff x hxU
        have hbound := y3t b
          (hB.contDiffAt (isOpen_ball.mem_nhds hxU))
          ((hρ.contDiffAt (isOpen_ball.mem_nhds hxU)).differentiableAt one_ne_zero)
          (hf2 j).contDiffAt (hi x hxU) A hA hK hS hS hG hS hS
          hDB hI (oR j x hxU) hρ0 hρS hdρ (agQ j x hxU)
        exact mul_le_mul_of_nonneg_left hbound (hpos x)
      · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, le_refl])
  · filter_upwards [l7] with x hx
    by_cases hxs : x ∈ tsupport ψ
    · have hxU := hs hxs
      obtain ⟨hux, y3u⟩ := hx hxU
      obtain ⟨A, hA⟩ := hframe x hxU
      have hlim := y3v b
        (hB.contDiffAt (isOpen_ball.mem_nhds hxU))
        ((hρ.contDiffAt (isOpen_ball.mem_nhds hxU)).differentiableAt one_ne_zero)
        hux (fun j ↦ (hf2 j).contDiffAt) (hi x hxU) A hA
        (qO x hxU hux).1 (qO x hxU hux).2
      exact ⟨_, tendsto_const_nhds.mul hlim,
        mul_le_mul_of_nonneg_left y3u (hpos x)⟩
    · refine ⟨0, ?_, ?_⟩ <;>
        simp only [image_eq_zero_of_notMem_tsupport hxs, zero_mul, le_refl,
          tendsto_const_nhds]
end PoincareMT.abG
end
section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M] [T3Space M]
  [Qr M] [Qx M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
omit [T3Space M] [Qr M] [Qx M] in
theorem cJj (g : RiemannianMetric n M)
    (c : ℝ) (hc : 0 < c) (x : M) (r : ℝ) :
    (ac3 g c hc).ball x r = g.ball x (r / Real.sqrt c) := by
  have yT : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hne : ENNReal.ofReal (Real.sqrt c) ≠ 0 := (ENNReal.ofReal_pos.mpr yT).ne'
  ext y
  simp only [RiemannianMetric.ball, Set.mem_ofPred_eq, beT,
    ENNReal.ofReal_div_of_pos yT]
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
variable {n : ℕ} {N : Type*} [Qc N]
  [Qe (Qa ℝ (Fin n)) N] [Qf (𝓡 n) ∞ N]
  {F : ℝ × N → ℝ} {V : Set (ℝ × N)}
theorem zf4
    (hF : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F V)
    {ε : ℝ} (hε : 0 < ε) (abC : Icc (-ε) ε ×ˢ (univ : Set N) ⊆ V)
    (hpos : ∀ y : N, ∀ s ∈ Ioo (-ε) ε, 0 < deriv (fun r => F (r, y)) s)
    (hleft : ∀ y : N, F (-ε, y) < 0) (hright : ∀ y : N, 0 < F (ε, y)) :
    ∃ u : N → ℝ, Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ y, u y ∈ Ioo (-ε) ε ∧ F (u y, y) = 0) ∧
      ∀ y s, s ∈ Ioo (-ε) ε → (F (s, y) = 0 ↔ s = u y) := by
  have hcont (y : N) : Qm (fun s : ℝ => F (s, y)) (Icc (-ε) ε) := by
    apply hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    intro s hs
    exact abC ⟨hs, mem_univ y⟩
  have hmono (y : N) : StrictMonoOn (fun s => F (s, y)) (Icc (-ε) ε) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont y)
    simpa only [interior_Icc] using hpos y
  have hex (y : N) : ∃ s ∈ Ioo (-ε) ε, F (s, y) = 0 := by
    obtain ⟨s, hs, hz⟩ := intermediate_value_Icc (by linarith : -ε ≤ ε)
      (hcont y) ⟨(hleft y).le, (hright y).le⟩
    change F (s, y) = 0 at hz
    refine ⟨s, ⟨?_, ?_⟩, hz⟩
    · exact lt_of_le_of_ne hs.1 (by intro he; have := hleft y; rw [he, hz] at this; exact this.false)
    · exact lt_of_le_of_ne hs.2 (by intro he; have := hright y; rw [← he, hz] at this; exact this.false)
  choose u hu hz using hex
  refine ⟨u, ?_, fun y => ⟨hu y, hz y⟩, ?_⟩
  · intro y
    apply zf3 isOpen_Ioo isOpen_univ
      (hF.mono (fun p hp => abC ⟨Ioo_subset_Icc_self hp.1, hp.2⟩))
      (σ := u) (v := deriv (fun r => F (r, y)) (u y))
      (fun z _ => ⟨hu z, hz z⟩)
      (fun z _ => (hmono z).injOn.mono Ioo_subset_Icc_self) (mem_univ y)
      (hpos y _ (hu y)).ne'
    exact (differentiableAt_of_deriv_ne_zero (hpos y _ (hu y)).ne').hasDerivAt
  · intro y s hs
    constructor
    · intro hzero
      exact (hmono y).injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self (hu y))
        (hzero.trans (hz y).symm)
    · rintro rfl
      exact hz y
omit [Qf (𝓡 n) ∞ N] in
theorem zf5
    (hV : IsOpen V)
    (hF : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F V)
    {u : N → ℝ} (hu : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hmem : ∀ y, (u y, y) ∈ V) (hzero : ∀ y, F (u y, y) = 0)
    (y : N) (hne : deriv (fun r => F (r, y)) (u y) ≠ 0)
    (v : Qa ℝ (Fin n)) :
    mvfderiv (𝓡 n) u y v =
      -(mvfderiv (𝓡 n) (fun z => F (u y, z)) y v) /
        deriv (fun r => F (r, y)) (u y) := by
  have hdF := (hF.contMDiffAt (hV.mem_nhds (hmem y))).mdifferentiableAt (by simp)
  have hdu := (hu y).mdifferentiableAt (by simp)
  have hd := mvfderiv_comp (f := fun z => (u z, z)) (g := F) y hdF
    (hdu.prodMk mdifferentiableAt_id)
  change mvfderiv (𝓡 n) (fun z => F (u z, z)) y = _ at hd
  have hconst : (fun z => F (u z, z)) = fun _ => (0 : ℝ) := funext hzero
  rw [hconst, mvfderiv_const] at hd
  have hv := congrArg (fun L => L v) hd
  have hg := mfderiv_prodMk hdu mdifferentiableAt_id
  simp only [id_eq] at hg
  rw [hg, mfderiv_id] at hv
  change (0 : ℝ) = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) F (u y, y)
    (mvfderiv (𝓡 n) u y v, v) at hv
  rw [mfderiv_prod_eq_add_apply hdF, mfderiv_eq_fderiv] at hv
  change 0 = fderiv ℝ (fun r => F (r, y)) (u y) (mvfderiv (𝓡 n) u y v) +
    mvfderiv (𝓡 n) (fun z => F (u y, z)) y v at hv
  rw [fderiv_eq_deriv_mul] at hv
  apply (eq_div_iff hne).mpr
  linarith
theorem qiJ
    (hV : IsOpen V)
    (hF : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F V)
    {ε δ η : ℝ} (hε : 0 < ε) (hδ : δ < ε)
    (abC : Icc (-ε) ε ×ˢ (univ : Set N) ⊆ V)
    (ν : N → Qa ℝ (Fin n) → ℝ)
    (hvalue : ∀ y : N, ∀ s ∈ Icc (-ε) ε, |F (s, y) - s| ≤ δ)
    (aJ1 : ∀ y : N, ∀ s ∈ Ioo (-ε) ε,
      (1 / 2 : ℝ) ≤ deriv (fun r => F (r, y)) s)
    (aPC : ∀ y : N, ∀ s ∈ Ioo (-ε) ε, ∀ v : Qa ℝ (Fin n),
      |mvfderiv (𝓡 n) (fun z => F (s, z)) y v| ≤ η * ν y v) :
    ∃ u : N → ℝ, Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ y, u y ∈ Ioo (-ε) ε ∧ F (u y, y) = 0) ∧
      (∀ y s, s ∈ Ioo (-ε) ε → (F (s, y) = 0 ↔ s = u y)) ∧
      (∀ y, |u y| ≤ δ) ∧
      ∀ (y : N) (v : Qa ℝ (Fin n)),
        |mvfderiv (𝓡 n) u y v| ≤ (2 * η) * ν y v := by
  have hleft (y : N) : F (-ε, y) < 0 := by
    have h := (abs_le.mp (hvalue y (-ε) ⟨le_rfl, by linarith⟩)).2
    linarith
  have hright (y : N) : 0 < F (ε, y) := by
    have h := (abs_le.mp (hvalue y ε ⟨by linarith, le_rfl⟩)).1
    linarith
  obtain ⟨u, hu, hroot, huniq⟩ := zf4 hF hε abC
    (fun y s hs => lt_of_lt_of_le (by norm_num) (aJ1 y s hs)) hleft hright
  refine ⟨u, hu, hroot, huniq, ?_, ?_⟩
  · intro y
    simpa only [(hroot y).2, zero_sub, abs_neg] using
      hvalue y (u y) (Ioo_subset_Icc_self (hroot y).1)
  · intro y v
    have hden := aJ1 y (u y) (hroot y).1
    have hp : 0 < deriv (fun r => F (r, y)) (u y) := by linarith
    rw [zf5 hV hF hu
      (fun z => abC ⟨Ioo_subset_Icc_self (hroot z).1, mem_univ z⟩)
      (fun z => (hroot z).2) y hp.ne' v, abs_div, abs_neg, abs_of_pos hp]
    have h := (div_le_div_of_nonneg_left (abs_nonneg
      (mvfderiv (𝓡 n) (fun z => F (u y, z)) y v))
      (by norm_num : (0 : ℝ) < 1 / 2) hden).trans
      (div_le_div_of_nonneg_right (aPC y (u y) (hroot y).1 v)
        (by norm_num : (0 : ℝ) ≤ 1 / 2))
    calc
      _ ≤ η * ν y v / (1 / 2) := h
      _ = (2 * η) * ν y v := by ring
end Poincare.Manifold
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n m : ℕ} {N L M : Type*}
  [Qc N] [Qc L] [Qc M]
  [Qe (Qa ℝ (Fin n)) N]
  [Qe (Qa ℝ (Fin m)) L]
  [Qe (Qa ℝ (Fin m)) M]
  [Qf (𝓡 n) ∞ N] [Qf (𝓡 m) ∞ L] [Qf (𝓡 m) ∞ M]
theorem zfZ
    (h : RiemannianMetric n N) (g : RiemannianMetric m L)
    (e : (N × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 m⟯ L)
    (ad7 : ∀ (z : N × ℝ) (v w : Qb ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
      g.inner (e z) (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 m) e z v)
        (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 m) e z w) = h.inner z.1 v.1 w.1 + v.2 * w.2)
    {u : N → ℝ} (hu : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (y : N) (v : Qb (𝓡 n) y) :
    g.inner (e (y, u y))
      (mfderiv (𝓡 n) (𝓡 m) (fun z => e (z, u z)) y v)
      (mfderiv (𝓡 n) (𝓡 m) (fun z => e (z, u z)) y v) =
        h.inner y v v + (mvfderiv (𝓡 n) u y v) ^ 2 := by
  have hj := mdifferentiableAt_id.prodMk (hu.mdifferentiable (by simp) y)
  have hcomp := mfderiv_comp y (e.contMDiff.mdifferentiable (by simp) (y, u y)) hj
  change mfderiv (𝓡 n) (𝓡 m) (fun z => e (z, u z)) y = _ at hcomp
  rw [hcomp]
  change g.inner _
    (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 m) e (y, u y) _)
    (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 m) e (y, u y) _) = _
  rw [ad7, mfderiv_prodMk mdifferentiableAt_id (hu.mdifferentiable (by simp) y), mfderiv_id]
  change h.inner y v v + mvfderiv (𝓡 n) u y v * mvfderiv (𝓡 n) u y v = _
  ring
theorem zf0
    (h : RiemannianMetric n N) (gk : RiemannianMetric n N)
    {u : N → ℝ} {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (aEL : ∀ (y : N) (v : Qb (𝓡 n) y),
      |gk.inner y v v - (h.inner y v v + (mvfderiv (𝓡 n) u y v) ^ 2)| ≤
        ε * (h.inner y v v + (mvfderiv (𝓡 n) u y v) ^ 2))
    (hu : ∀ (y : N) (v : Qb (𝓡 n) y),
      |mvfderiv (𝓡 n) u y v| ≤ η * h.cV y v)
    (y : N) (v : Qb (𝓡 n) y) :
    |gk.inner y v v - h.inner y v v| ≤ (ε * (1 + η ^ 2) + η ^ 2) * h.inner y v v := by
  have hn : 0 ≤ h.inner y v v := by
    by_cases hz : v = 0
    · simp [hz]
    · exact (h.pos y v hz).le
  have hsq : (mvfderiv (𝓡 n) u y v) ^ 2 ≤ η ^ 2 * h.inner y v v := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hη (Real.sqrt_nonneg _))).mpr (hu y v)
    simpa only [sq_abs, mul_pow, cV, Real.sq_sqrt hn] using hh
  calc
    _ = |(gk.inner y v v - (h.inner y v v + (mvfderiv (𝓡 n) u y v) ^ 2)) +
        (mvfderiv (𝓡 n) u y v) ^ 2| := by congr 1; ring
    _ ≤ |gk.inner y v v - (h.inner y v v + (mvfderiv (𝓡 n) u y v) ^ 2)| +
        |(mvfderiv (𝓡 n) u y v) ^ 2| := abs_add_le _ _
    _ ≤ ε * (h.inner y v v + (mvfderiv (𝓡 n) u y v) ^ 2) +
        (mvfderiv (𝓡 n) u y v) ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg (mvfderiv (𝓡 n) u y v))]
      exact add_le_add (aEL y v) le_rfl
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsq hε]
end PoincareMT.RiemannianMetric
namespace PoincareMT.RiemannianMetric
variable {N : Type*} [Qc N] [T3Space N]
  [Qr N] [Qx N] [CompactSpace N]
  [Qe (Qa ℝ (Fin 2)) N] [Qf (𝓡 2) ∞ N]
theorem zf1
    (h : RiemannianMetric 2 N) (aa1 : ℕ → RiemannianMetric 2 N)
    (u : ℕ → N → ℝ)
    (aEL : ∀ ε > 0, ∀ᶠ k in atTop, ∀ (y : N) (v : Qb (𝓡 2) y),
      |(aa1 k).inner y v v - (h.inner y v v + (mvfderiv (𝓡 2) (u k) y v) ^ 2)| ≤
        ε * (h.inner y v v + (mvfderiv (𝓡 2) (u k) y v) ^ 2))
    (hdu : ∀ η > 0, ∀ᶠ k in atTop, ∀ (y : N) (v : Qb (𝓡 2) y),
      |mvfderiv (𝓡 2) (u k) y v| ≤ η * h.cV y v) :
    Tendsto (fun k => (aa1 k).e6.real univ) atTop
      (𝓝 (h.e6.real univ)) := by
  apply zfg aa1 h
  intro δ hδ
  let ρ := min 1 (δ / 3)
  have hρ : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρδ : 3 * ρ ≤ δ := by
    have h := min_le_right 1 (δ / 3)
    dsimp only [ρ]
    linarith
  have hconstant : ρ * (1 + ρ ^ 2) + ρ ^ 2 ≤ δ := by
    have hs : ρ ^ 2 ≤ 1 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hs hρ.le
    nlinarith
  filter_upwards [aEL ρ hρ, hdu ρ hρ] with k hk hu
  intro y v
  have hn : 0 ≤ h.inner y v v := by
    by_cases hz : v = 0
    · simp [hz]
    · exact (h.pos y v hz).le
  exact (h.zf0 (aa1 k) hρ.le hρ.le hk hu y v).trans
    (mul_le_mul_of_nonneg_right hconstant hn)
end PoincareMT.RiemannianMetric
end
end
section
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.Proofs.je
theorem lXF
    {epsilon : ℝ} (_hepsilon : 0 < epsilon) {I : Set ℝ}
    (hI : ∀ u ∈ I, u ≤ 0) (D : ℝ → abl)
    (hD : aiP epsilon I D) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ B : ℝ → abl,
      (∀ u ∈ I, akJ epsilon (B u)) →
      (∀ u ∈ I, ∀ z : e8,
        z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
        ∀ k ≤ Nat.floor epsilon⁻¹, ∀ a : Fin (2 + k) → Fin 3,
          |abt u (chartAt (Qa ℝ (Fin 2)) z.1)
              (B u) k (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a -
            abt u (chartAt (Qa ℝ (Fin 2)) z.1)
              (D u) k (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a| ≤ eta) →
      aiP epsilon I B := by
  obtain ⟨_, b, hb, hbound⟩ := hD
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
  let W : ℝ := ∑ k ∈ Finset.range (Nat.floor epsilon⁻¹ + 1), ((3 : ℝ) ^ (2 + k)) ^ 2
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let A := (1 + theta⁻¹) * W
  have hA : 0 ≤ A := mul_nonneg (by positivity) hW
  let gamma := epsilon ^ 2 - (1 + theta) * b
  have kN : 0 < gamma := sub_pos.mpr hbase
  let eta := min 1 (gamma / (2 * (A + 1)))
  have jh : 0 < eta := lt_min zero_lt_one (div_pos kN (by positivity))
  have a0o : eta ≤ 1 := min_le_left _ _
  have cQ : (A + 1) * eta ≤ gamma / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (A + 1))).mp
      (min_le_right (1 : ℝ) (gamma / (2 * (A + 1))))
    change eta * (2 * (A + 1)) ≤ gamma at h
    nlinarith
  have ivV : eta ^ 2 ≤ eta := by nlinarith
  have lXE : A * eta ^ 2 ≤ gamma / 2 := by
    calc
      _ ≤ A * eta := mul_le_mul_of_nonneg_left ivV hA
      _ ≤ (A + 1) * eta := mul_le_mul_of_nonneg_right (by linarith) jh.le
      _ ≤ _ := cQ
  refine ⟨eta, jh, ?_⟩
  intro B hs nQ
  refine ⟨hs, (1 + theta) * b + A * eta ^ 2, ?_, ?_⟩
  · dsimp only [gamma] at lXE
    nlinarith
  · intro u hu z hz
    apply (jSZ (hI u hu)
      (B u) (D u) (Nat.floor epsilon⁻¹) z lX (nQ u hu z hz)).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hbound u hu z hz) (by positivity)) le_rfl
end PoincareMT.Proofs.je
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
variable {M X : Type u} [Qc M] [Qc X]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qe (Qa ℝ (Fin 3)) X]
  [Qf (𝓡 3) ∞ M] [Qf (𝓡 3) ∞ X]
  (f : Diffeomorph (𝓡 3) (𝓡 3) M X ∞)
omit [Qf (𝓡 3) ∞ M] [Qf (𝓡 3) ∞ X] in
theorem lVq (x : M) :
    f '' connectedComponent x = connectedComponent (f x) := by
  apply (f.continuous.image_connectedComponent_subset x).antisymm
  intro y hy
  refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
  have h := f.symm.continuous.image_connectedComponent_subset (f x) ⟨y, hy, rfl⟩
  simpa only [f.symm_apply_apply] using h
noncomputable def xly
    {kind : bay} {U : Set M} (N : bvX kind U) :
    bvX kind (f '' U) := by
  letI := N.az6
  letI := N.aEV
  letI := N.aKT
  refine {
    model := N.model
    az6 := N.az6
    aEV := N.aEV
    aKT := N.aKT
    aXi := N.aXi
    aZO := N.aZO
    forward := f ∘ N.forward
    inverse := N.inverse ∘ f.symm
    cBp := fun y => ⟨N.forward y, N.cBp y, rfl⟩
    tA := ?_
    z7 := ?_
    aa6 := f.contMDiff.comp N.aa6
    yF := N.yF.comp f.symm.contMDiff.contMDiffOn ?_
  }
  · rintro _ ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, f.symm_apply_apply, N.tA x hx]
  · intro y
    simp only [Function.comp_apply, f.symm_apply_apply, N.z7 y]
  · rintro _ ⟨x, hx, rfl⟩
    change f.symm (f x) ∈ U
    rw [f.symm_apply_apply]
    exact hx
noncomputable def pEf
    {kind : bay} {U : Set M} (N : aDp kind U) :
    aDp kind (f '' U) := by
  letI := N.model.bXs
  refine {
    model := N.model
    homeomorph := (f.toHomeomorph.image U).symm.trans N.homeomorph
    connected := N.connected.image f f.continuous.continuousOn
    compact := N.compact.image f.continuous
    component := ?_
    bI9 := xly f N.bI9
    dS0 := ?_
  }
  · obtain ⟨x, hx⟩ := N.component
    exact ⟨f x, hx ▸ lVq f x⟩
  · let := N.bI9.az6
    obtain ⟨e, he⟩ := N.dS0
    exact ⟨e, fun x => he ((f.toHomeomorph.image U).symm x)⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT.Proofs.je
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J K : Set ℝ} {F : bY n M J} {G : bY n M K}
  {T U d sigma : ℝ}
omit [Qf (𝓡 n) ∞ M] in
private theorem xJv {gamma : ℝ → M} {s : ℝ}
    (kN : Qh (𝓘(ℝ, ℝ)) (𝓡 n) gamma (d * s)) :
    jV (n := n) (fun r => gamma (d * r)) s =
      d • jV (n := n) gamma (d * s) := by
  have hd : Qp (fun r : ℝ => d * r) d s := by
    simpa using (hasDerivAt_id s).const_mul d
  have hvalue : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r : ℝ => d * r) s 1 = d := by
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ d
  have hchain := mfderiv_comp_apply s (f := fun r : ℝ => d * r) (g := gamma)
    kN hd.differentiableAt.mdifferentiableAt (1 : Qb (𝓘(ℝ, ℝ)) s)
  have anc : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r : ℝ => d * r) s 1 =
      d • (1 : TangentSpace (𝓘(ℝ, ℝ)) s) := by rw [hvalue]; simp
  rw [anc, map_smul] at hchain
  change (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (gamma ∘ fun r : ℝ => d * r) s) 1 = _
  simpa only [jV, Function.comp_apply] using hchain
private theorem pMr (hd : 0 < d)
    (d7 : ∀ s ∈ Icc (0 : ℝ) sigma, ∀ x (v w : Qb (𝓡 n) x),
      (G.metric (U - s)).inner x v w = d⁻¹ * (F.metric (T - d * s)).inner x v w)
    (hscalar : ∀ s ∈ Icc (0 : ℝ) sigma, ∀ x,
      (G.connection (U - s)).aF x =
        d * (F.connection (T - d * s)).aF x)
    {gamma : ℝ → M} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) sigma)
    (kN : Qh (𝓘(ℝ, ℝ)) (𝓡 n) gamma (d * s)) :
    aBX G U (fun r => gamma (d * r)) s =
      Real.sqrt d * aBX F T gamma (d * s) := by
  rw [aBX, xJv kN,
    hscalar s hs, d7 s hs]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [aBX, Real.sqrt_mul hd.le]
  have yT := Real.sq_sqrt hd.le
  field_simp
  rw [yT]
  ring
noncomputable def l0N (hd : 0 < d) (oO : 0 < sigma)
    (ko : Icc (U - sigma) U ⊆ K)
    (d7 : ∀ s ∈ Icc (0 : ℝ) sigma, ∀ x (v w : Qb (𝓡 n) x),
      (G.metric (U - s)).inner x v w = d⁻¹ * (F.metric (T - d * s)).inner x v w)
    (hscalar : ∀ s ∈ Icc (0 : ℝ) sigma, ∀ x,
      (G.connection (U - s)).aF x =
        d * (F.connection (T - d * s)).aF x)
    (p : adA F T 0 (d * sigma)) : adA G U 0 sigma where
  curve := fun s => p.curve (d * s)
  nonnegative := le_rfl
  ordered := oO
  bhj := ko ⟨by linarith, le_rfl⟩
  agF := fun s hs => ko ⟨by linarith [hs.2], by linarith [hs.1]⟩
  continuous := p.continuous.comp (continuous_const.mul continuous_id).continuousOn
    (fun s hs => ⟨mul_nonneg hd.le hs.1, mul_le_mul_of_nonneg_left hs.2 hd.le⟩)
  regular := p.regular.comp (contMDiff_const.mul contMDiff_id).contMDiffOn
    (fun s hs => ⟨mul_pos hd hs.1, mul_lt_mul_of_pos_left hs.2 hd⟩)
  a1G := by
    have hi := (p.a1G.comp_mul_left (c := d)).const_mul (Real.sqrt d)
    simp only [zero_div, mul_div_cancel_left₀ sigma hd.ne'] at hi
    apply hi.congr_uIoo
    intro s hs
    rw [uIoo_of_le oO.le] at hs
    have hs' : d * s ∈ Ioo (0 : ℝ) (d * sigma) :=
      ⟨mul_pos hd hs.1, mul_lt_mul_of_pos_left hs.2 hd⟩
    exact (pMr hd d7 hscalar ⟨hs.1.le, hs.2.le⟩
      ((p.regular.contMDiffAt (isOpen_Ioo.mem_nhds hs')).mdifferentiableAt one_ne_zero)).symm
theorem xJw (hd : 0 < d) (oO : 0 < sigma)
    (ko : Icc (U - sigma) U ⊆ K)
    (d7 : ∀ s ∈ Icc (0 : ℝ) sigma, ∀ x (v w : Qb (𝓡 n) x),
      (G.metric (U - s)).inner x v w = d⁻¹ * (F.metric (T - d * s)).inner x v w)
    (hscalar : ∀ s ∈ Icc (0 : ℝ) sigma, ∀ x,
      (G.connection (U - s)).aF x =
        d * (F.connection (T - d * s)).aF x)
    (p : adA F T 0 (d * sigma)) :
    ag4 G U 0 sigma
        (l0N hd oO ko d7 hscalar p).curve =
      ag4 F T 0 (d * sigma) p.curve / Real.sqrt d := by
  change (∫ s in 0..sigma, aBX G U (fun r => p.curve (d * r)) s) = _
  have heq : (∫ s in 0..sigma, aBX G U (fun r => p.curve (d * r)) s) =
      ∫ s in 0..sigma, Real.sqrt d * aBX F T p.curve (d * s) := by
    apply intervalIntegral.integral_congr_Ioo_of_le oO.le
    intro s hs
    have hs' : d * s ∈ Ioo (0 : ℝ) (d * sigma) :=
      ⟨mul_pos hd hs.1, mul_lt_mul_of_pos_left hs.2 hd⟩
    exact pMr hd d7 hscalar ⟨hs.1.le, hs.2.le⟩
      ((p.regular.contMDiffAt (isOpen_Ioo.mem_nhds hs')).mdifferentiableAt one_ne_zero)
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ hd.ne', mul_zero]
  change Real.sqrt d * (d⁻¹ * ag4 F T 0 (d * sigma) p.curve) = _
  have yT := Real.sq_sqrt hd.le
  have hpos := Real.sqrt_pos.mpr hd
  field_simp
  rw [yT]
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.je
open nD PoincareMT.Proofs.je
theorem xoh
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ D : abl,
      acF epsilon 0 D → ∀ B : abl,
      akJ (2 * epsilon) B →
      (∀ z : e8, z.2 ∈ Ioo (-(2 * epsilon)⁻¹) (2 * epsilon)⁻¹ →
        ∀ k ≤ Nat.floor (2 * epsilon)⁻¹, ∀ a : Fin (2 + k) → Fin 3,
          |abt 0 (chartAt (Qa ℝ (Fin 2)) z.1) B k
              (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a -
            abt 0 (chartAt (Qa ℝ (Fin 2)) z.1) D k
              (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a| ≤ eta) →
      acF (2 * epsilon) 0 B := by
  let m := Nat.floor (2 * epsilon)⁻¹
  let S := ∑ k ∈ Finset.range (m + 1), ((3 : ℝ) ^ (2 + k)) ^ 2
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  let eta := min 1 (epsilon ^ 2 / (4 * (S + 1)))
  have jh : 0 < eta := lt_min zero_lt_one (div_pos (sq_pos_of_pos hepsilon) (by positivity))
  have a0o : eta ≤ 1 := min_le_left _ _
  have cQ : 4 * (S + 1) * eta ≤ epsilon ^ 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * (S + 1))).mp
      (min_le_right (1 : ℝ) (epsilon ^ 2 / (4 * (S + 1))))
    nlinarith only [hh]
  have htail : 2 * S * eta ^ 2 ≤ epsilon ^ 2 := by
    have he2 : eta ^ 2 ≤ eta := by nlinarith only [jh.le, a0o]
    have hs := mul_le_mul_of_nonneg_left he2 hS
    nlinarith only [hs, cQ, jh.le]
  refine ⟨eta, jh, ?_⟩
  intro D hD B hB nQ
  obtain ⟨_, b, hb, hbound⟩ := hD
  have hinv : (2 * epsilon)⁻¹ ≤ epsilon⁻¹ :=
    inv_anti₀ hepsilon (by linarith)
  refine ⟨hB, 3 * epsilon ^ 2, by nlinarith only [sq_pos_of_pos hepsilon], ?_⟩
  intro z hz
  have a9M : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    ⟨(neg_le_neg hinv).trans_lt hz.1, hz.2.trans_le hinv⟩
  have hold : ah1 0 D m z ≤ epsilon ^ 2 :=
    ((dbl zero_lt_one D
      (Nat.floor_mono hinv) z).trans (hbound z a9M)).trans hb.le
  have h := jSZ (u := 0) le_rfl B D m z
    (theta := 1) zero_lt_one (nQ z hz)
  norm_num only [one_div, inv_one] at h
  change ah1 0 B m z ≤ 2 * ah1 0 D m z +
    2 * S * eta ^ 2 at h
  exact h.trans (by linarith only [hold, htail])
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.je
theorem xrk
    {n : ℕ} {Q : Type u} [Qc Q] [T3Space Q]
    [Qe (Qa ℝ (Fin n)) Q] [Qf (𝓡 n) ∞ Q]
    (g : RiemannianMetric n Q) (hg : mC g) :
    letI : Qe (Qa ℝ (Fin n)) (ULift.{v} Q) :=
      Poincare.Manifold.aMS _ Q
    letI : Qf (𝓡 n) ∞ (ULift.{v} Q) :=
      Poincare.Manifold.aTa (𝓡 n) Q
    let d := Poincare.Manifold.bdh (𝓡 n) Q
    let gL := g.atF d d.isLocalDiffeomorph
    mC gL ∧ ∀ (x y : ULift.{v} Q), gL.edist x y = g.edist x.down y.down := by
  let : Qe (Qa ℝ (Fin n)) (ULift.{v} Q) :=
    Poincare.Manifold.aMS _ Q
  let : Qf (𝓡 n) ∞ (ULift.{v} Q) :=
    Poincare.Manifold.aTa (𝓡 n) Q
  let d := Poincare.Manifold.bdh (𝓡 n) Q
  let gL := g.atF d d.isLocalDiffeomorph
  refine ⟨(RiemannianMetric.g6m gL g d
    (fun _ _ _ => rfl)).mpr hg, ?_⟩
  intro x y
  exact RiemannianMetric.cN0 gL g d (fun _ _ _ => rfl) x y
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
def ew0 (rho : ℝ) : Set (aYc rho) :=
  (Subtype.val : aYc rho → E) ⁻¹' closedBall 0 (rho / 4)
theorem xs9 {rho : ℝ} (jD : 0 < rho) :
    Qu (ew0 rho) := by
  have hsub : closedBall (0 : E) (rho / 4) ⊆ ball 0 (rho / 2) :=
    closedBall_subset_ball (by linarith)
  have he := (aYc rho).isOpen.isOpenEmbedding_subtypeVal.isEmbedding
  exact he.isInducing.isCompact_preimage' (isCompact_closedBall (0 : E) (rho / 4))
      (fun x hx => ⟨⟨x, hsub hx⟩, rfl⟩)
theorem pF4
    {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    {rho : ℕ → ℝ} {N : ℕ → ℕ} (jD : ∀ j, 0 < rho j)
    (e : ∀ k j, j ≤ k → Fin (N j + 1) → aYc (rho j) → M k)
    (point : ∀ k, M k)
    (hzero : ∀ k, e k 0 (Nat.zero_le k) 0 (bDq (jD 0)) = point k)
    (A : ℕ → ℝ) (hA : ∀ R : ℝ, 0 < R → ∃ j, R ≤ A j)
    (hcover : ∀ k j hjk,
      ball (point k) (A j) ⊆ ⋃ i, e k j hjk i '' ew0 (rho j)) :
    let label := b2o N
    let U := fun n => aYc (rho (label n).1)
    let total := fun k n => btV jD e k (label n).1 (label n).2
    (∀ k, total k 0 (bDq (jD (label 0).1)) = point k) ∧
      ∀ R : ℝ, 0 < R → ∃ s : Finset ℕ, ∃ K : ∀ n, Set (U n),
        (∀ n, K n = ew0 (rho (label n).1)) ∧
        (∀ n ∈ s, Qu (K n)) ∧
          ∀ᶠ k in atTop, ball (point k) R ⊆ ⋃ n ∈ s, total k n '' K n := by
  classical
  let label := b2o N
  let U := fun n => aYc (rho (label n).1)
  let total := fun k n => btV jD e k (label n).1 (label n).2
  constructor
  · intro k
    have hz := congrArg (fun q : Σ j, Fin (N j + 1) =>
      btV jD e k q.1 q.2 (bDq (jD q.1)))
        (xsv N)
    apply hz.trans
    rw [ech jD e (Nat.zero_le k)]
    exact hzero k
  · intro R hR
    obtain ⟨j, hj⟩ := hA R hR
    let s : Finset ℕ := Finset.univ.image (fun i : Fin (N j + 1) => Nat.pair j i.val)
    let K : ∀ n, Set (U n) := fun n => ew0 (rho (label n).1)
    refine ⟨s, K, fun _ => rfl,
      fun n _ => xs9 (jD (label n).1), ?_⟩
    filter_upwards [eventually_ge_atTop j] with k hjk y hy
    obtain ⟨i, x, hx, hxy⟩ := mem_iUnion.mp (hcover k j hjk (ball_subset_ball hj hy))
    refine mem_iUnion.mpr ⟨Nat.pair j i.val, mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · have heq := congrArg (fun q : Σ j, Fin (N j + 1) =>
        btV jD e k q.1 q.2 '' ew0 (rho q.1))
          (jTm N j i)
      apply heq.symm.subset
      rw [ech jD e hjk]
      exact ⟨x, hx, hxy⟩
end PoincareMT.je
end
section
open Bundle Set Filter Metric
open scoped Topology Manifold ContDiff ENNReal NNReal
universe uE uH uM uF
namespace PoincareMT.au6.Transport
variable {E : Type uE} [Qg E] [Qi ℝ E]
  {H : Type uH} [Qc H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [Je M] [Qe H M] [Qf I 1 M]
  [RiemannianBundle (Qb I : M → Type uE)]
  [Qn E (Qb I : M → Type uE)]
  [IsRiemannianManifold I M]
  {F : Type uF} [Qg F] [InnerProductSpace ℝ F]
theorem fEk
    {f : M → F} {x : M} (hf : Qj I 𝓘(ℝ, F) 1 f x) :
    ∃ A : ℝ≥0, 0 < A ∧ ∃ U ∈ 𝓝 x, Qz A f U := by
  letI : Qn F (Qb 𝓘(ℝ, F) : F → Type uF) :=
    ⟨⟨(riemannianMetricVectorSpace F).inner,
      (riemannianMetricVectorSpace F).contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let A : ℝ≥0 := ⟨‖mfderiv I 𝓘(ℝ, F) f x‖ + 1, by positivity⟩
  have hA : 0 < A := by
    change 0 < ‖mfderiv I 𝓘(ℝ, F) f x‖ + 1
    positivity
  have hbound : ∀ᶠ y in 𝓝 x, ‖mfderiv I 𝓘(ℝ, F) f y‖ < (A : ℝ) :=
    gne hf (by change _ < _ + 1; linarith)
  obtain ⟨V, hV, hfV⟩ :=
    (contMDiffAt_iff_contMDiffOn_nhds (n := 1) (by norm_num)).mp hf
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp (inter_mem hV hbound)
  obtain ⟨r, hr, hrU⟩ := EMetric.mem_nhds_iff.mp (hUopen.mem_nhds hxU)
  obtain ⟨δ, hδ, hδr⟩ :=
    ENNReal.exists_nnreal_pos_mul_lt (a := (3 : ℝ≥0∞)) (by norm_num) hr.ne'
  have a4A : eball x (3 * (δ : ℝ≥0∞)) ⊆ U := by
    apply (eball_subset_eball ?_).trans hrU
    simpa only [mul_comm] using hδr.le
  have zO : Qz A f (eball x δ) := by
    apply kJO hUopen
      (hfV.mono (fun y hy => (hUsub hy).1)) A hA ?_ x δ hδ a4A
    intro y hy
    exact jtd (hUsub hy).2.le
  refine ⟨A, hA, eball x δ, eball_mem_nhds x ?_, zO⟩
  exact_mod_cast hδ
end PoincareMT.au6.Transport
end
section
noncomputable section
open Bundle Filter Set
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace PoincareMT.au6.Transport
variable {E H M F : Type*}
  [Qg E] [Qi ℝ E] [Qc H]
  {I : ModelWithCorners ℝ E H}
  [Je M] [Qe H M] [Qf I ∞ M]
  [RiemannianBundle (Qb I : M → Type _)]
  [Qn E (Qb I : M → Type _)]
  [IsRiemannianManifold I M]
  [Qg F] [Qi ℝ F]
theorem dxO
    (e : Qs M F) (he : e.MDifferentiable I 𝓘(ℝ, F))
    {x : M} (hx : x ∈ e.source)
    (hs : Qd I 𝓘(ℝ, F) ∞ e e.source)
    (hi : Qd 𝓘(ℝ, F) I ∞ e.symm e.target)
    (C : ℝ≥0) (hC : 1 < C) :
    let n := bzU e he hx
    ∃ R : ℝ, 0 < R ∧ Metric.ball (n x) R ⊆ n.target ∧
      Qz C n.symm (Metric.ball (n x) R) ∧
      Qz C n (n.symm '' Metric.ball (n x) R) := by
  let n := bzU e he hx
  have hsource : x ∈ n.source := by
    simpa only [n, cOO] using hx
  have hf : Qd I 𝓘(ℝ, Qb I x) 1 n n.source :=
    (dxN e he hx hs).of_le (by norm_num)
  have hg : Qd 𝓘(ℝ, Qb I x) I 1 n.symm n.target :=
    (lkh e he hx hi).of_le (by norm_num)
  obtain ⟨yI, yQ⟩ :=
    ywC e he hx hs hi
      (C := (C : ℝ)) (by exact_mod_cast hC)
  have ko : {y | y ∈ n.source ∧
      ‖mfderiv I 𝓘(ℝ, Qb I x) n y‖ < (C : ℝ)} ∈ 𝓝 x :=
    inter_mem (n.open_source.mem_nhds hsource) yI
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp ko
  obtain ⟨r, hrpos, hrU⟩ := EMetric.mem_nhds_iff.mp (hUopen.mem_nhds hxU)
  obtain ⟨d, akF, aZL⟩ :=
    ENNReal.exists_nnreal_pos_mul_lt (a := (3 : ℝ≥0∞)) (by norm_num) hrpos.ne'
  have hdU : Metric.eball x (3 * (d : ℝ≥0∞)) ⊆ U :=
    (Metric.eball_subset_eball (by simpa only [mul_comm] using aZL.le)).trans hrU
  have ywD : Qz C n (Metric.eball x d) := by
    apply kJO hUopen
      (hf.mono (fun y hy => (hUsub hy).1)) C (zero_lt_one.trans hC) _ x d akF hdU
    intro y hy
    exact jtd (hUsub hy).2.le
  have aqe : n.symm ⁻¹' Metric.eball x d ∈ 𝓝 (n x) := by
    apply (n.continuousAt_symm (n.map_source hsource)).preimage_mem_nhds
    rw [n.left_inv hsource]
    exact Metric.eball_mem_nhds x (by exact_mod_cast akF)
  have ywE : {z | z ∈ n.target ∧
      ‖mfderiv 𝓘(ℝ, Qb I x) I n.symm z‖ < (C : ℝ) ∧
      n.symm z ∈ Metric.eball x d} ∈ 𝓝 (n x) := by
    filter_upwards [n.open_target.mem_nhds (n.map_source hsource),
      yQ, aqe] with z hz iaR kUu
    exact ⟨hz, iaR, kUu⟩
  obtain ⟨R, aja, mbP⟩ := Metric.mem_nhds_iff.mp ywE
  have htarget : Metric.ball (n x) R ⊆ n.target := fun z hz => (mbP hz).1
  refine ⟨R, aja, htarget, ?_, ?_⟩
  · intro a ha b hb
    rw [IsRiemannianManifold.out (I := I)]
    apply nRc n.open_target hg
      (convex_ball _ _) htarget C _ ha hb
    intro z hz
    exact ywF (mbP hz).2.1.le
  · apply ywD.mono
    rintro y ⟨z, hz, rfl⟩
    exact (mbP hz).2.2
end PoincareMT.au6.Transport
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {P : ι → Type v}
  [∀ i, Qc (P i)]
  [∀ i, Qe (Qa ℝ (Fin 3)) (P i)]
  [∀ i, Qf (𝓡 3) ∞ (P i)]
  [∀ i, SecondCountableTopology (P i)]
  (O : Poincare.Gluing.avO P)
  (hs : ∀ i j, Qd (𝓡 3) (𝓡 3) ∞
    (O.transition i j) (O.transition i j).source)
  (hc : ∀ i j, IsClosed {q : P i × P j | O.Rel ⟨i, q.1⟩ ⟨j, q.2⟩})
  (g : ∀ i, RiemannianMetric 3 (P i))
  (hg : ∀ i j (x : P i), x ∈ (O.transition i j).source →
    ∀ a b : Qb (𝓡 3) x,
      (g i).inner x a b = (g j).inner (O.transition i j x)
        (mfderiv (𝓡 3) (𝓡 3) (O.transition i j) x a)
        (mfderiv (𝓡 3) (𝓡 3) (O.transition i j) x b))
def metric : RiemannianMetric 3 (carrier O hs hc).carrier := by
  letI := chartedSpace O
  letI := isManifold O hs
  exact Classical.choose (O.jjg g
    (jX0 O hs hc) hs hg)
theorem pXF (i : ι) (x : P i) (a b : Qb (𝓡 3) x) :
    letI := chartedSpace O
    (g i).inner x a b = (metric O hs hc g hg).inner (O.include i x)
      (mfderiv (𝓡 3) (𝓡 3) (O.include i) x a)
      (mfderiv (𝓡 3) (𝓡 3) (O.include i) x b) := by
  let := chartedSpace O
  let := isManifold O hs
  exact (Classical.choose_spec (O.jjg g
    (jX0 O hs hc) hs hg)).1 i x a b
end PoincareMT.alE.Terminal.Gluing
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.dD2
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
noncomputable def lJE {J K : Set ℝ} (F : bY n M J)
    (hJK : J = K) : bY n M K := hJK ▸ F
@[simp] theorem wBh {J K : Set ℝ} (F : bY n M J)
    (hJK : J = K) (t : ℝ) : (lJE F hJK).metric t = F.metric t := by
  subst K
  rfl
@[simp] theorem wBi {J K : Set ℝ}
    (F : bY n M J) (hJK : J = K) (t : ℝ) (x : M) :
    ((lJE F hJK).connection t).iQ x =
      (F.connection t).iQ x := by
  subst K
  rfl
theorem wBj (g0 : RiemannianMetric n M)
    (hA : ¬ BddAbove (c2o g0)) : c2p g0 = Ici 0 := by
  ext t
  constructor
  · exact fun ht => ht.1
  · intro ht
    obtain ⟨T, hT, htT⟩ := not_bddAbove_iff.mp hA t
    exact ⟨ht, T, hT, htT⟩
theorem pmF (h03 : a6O n M)
    (g0 : RiemannianMetric n M) (hA : BddAbove (c2o g0)) :
    0 < sSup (c2o g0) := by
  obtain ⟨T, hT⟩ := jM0 h03 g0
  exact hT.1.trans_le (le_csSup hA hT)
theorem pmG (h03 : a6O n M)
    (g0 : RiemannianMetric n M) (hA : BddAbove (c2o g0)) :
    c2p g0 = Ico 0 (sSup (c2o g0)) := by
  ext t
  constructor
  · rintro ⟨ht, T, hT, htT⟩
    exact ⟨ht, htT.trans_le (le_csSup hA hT)⟩
  · intro ht
    obtain ⟨T, hT, htT⟩ :=
      exists_lt_of_lt_csSup (jM0 h03 g0) ht.2
    exact ⟨ht.1, T, hT, htT⟩
theorem wBk (h03 : a6O n M)
    (g0 : RiemannianMetric n M) (hA : BddAbove (c2o g0)) :
    ∀ L s : ℝ, s < sSup (c2o g0) →
      ∃ t ∈ Ioo (max 0 s) (sSup (c2o g0)), ∃ x : M,
        L < ((jM1 h03 g0).connection t).iQ x := by
  intro L s hs
  by_contra h
  push Not at h
  let T := sSup (c2o g0)
  have hT : 0 < T := pmF h03 g0 hA
  obtain ⟨a, ha, haT⟩ := exists_between (max_lt hT hs)
  have ha0 : 0 < a := (le_max_left 0 s).trans_lt ha
  let F := lJE (jM1 h03 g0) (pmG h03 g0 hA)
  have hbound : ∀ t ∈ Ico a T, ∀ x : M, (F.connection t).iQ x ≤ L := by
    intro t ht x
    simpa only [F, wBi] using
      h t ⟨ha.trans_le ht.1, ht.2⟩ x
  obtain ⟨δ, hδT, R, hR⟩ := h03.2.2 (T - a) (sub_pos.mpr haT)
    (tail F ha0.le haT) ⟨L, wBl F ha0.le haT hbound⟩
  have hδ : 0 < δ := (sub_pos.mpr haT).trans hδT
  have hTB : T < a + δ := by linarith
  let G := restart R hδ a
  have d7 : EqOn F.metric G.metric (Ico a T) := by
    intro t ht
    have htime : t - a ∈ Ico 0 (T - a) := ⟨sub_nonneg.mpr ht.1, sub_lt_sub_right ht.2 a⟩
    have lB : a + (t - a) = t := by linarith
    simpa only [wBm, G, pmH, lB] using hR htime
  obtain ⟨c, hac, hcT⟩ := exists_between haT
  let extended := lJF F G c ha0 ⟨hac, hcT⟩ hTB d7
  have z5 : extended.metric 0 = g0 := by
    rw [show extended.metric 0 = F.metric 0 from
      wBn F G c ha0 ⟨hac, hcT⟩ hTB d7]
    exact (wBh _ _ 0).trans (pmI h03 g0)
  have bMt : a + δ ∈ c2o g0 :=
    ⟨hT.trans hTB, extended, z5⟩
  exact (not_le_of_gt hTB) (le_csSup hA bMt)
theorem wBo (h03 : a6O n M)
    (g0 : RiemannianMetric n M) :
    ∃ (J : Set ℝ) (F : bY n M J),
      IsLeast J 0 ∧ F.metric 0 = g0 ∧
        (J = Ici 0 ∨ ∃ T : ℝ, 0 < T ∧ J = Ico 0 T ∧
          ∀ L s : ℝ, s < T → ∃ t ∈ Ioo (max 0 s) T, ∃ x : M,
            L < (F.connection t).iQ x) := by
  refine ⟨c2p g0, jM1 h03 g0,
    pmJ h03 g0, pmI h03 g0, ?_⟩
  by_cases hA : BddAbove (c2o g0)
  · exact Or.inr ⟨sSup (c2o g0), pmF h03 g0 hA,
      pmG h03 g0 hA, wBk h03 g0 hA⟩
  · exact Or.inl (wBj g0 hA)
end PoincareMT.dD2
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
namespace M48
theorem preimage_connectedComponent {X Y : Type u}
    [Qc X] [Qc Y] (e : X ≃ₜ Y) (y : Y) :
    e ⁻¹' connectedComponent y = connectedComponent (e.symm y) := by
  simpa only [connectedComponentIn_univ, e.image_symm, preimage_univ] using
    e.symm.image_connectedComponentIn (s := univ) (x := y) (mem_univ y)
end M48
variable {M N : Type u}
  [Qc M] [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [T3Space M] [Qr M] [Qx M]
  [Qc N] [Qe (Qa ℝ (Fin 3)) N]
  [Qf (𝓡 3) ∞ N] [T3Space N] [Qr N] [Qx N]
  (e : Diffeomorph (𝓡 3) (𝓡 3) M N ∞)
noncomputable def aRl.boV {kind : bkU}
    {p : akp} {U : Set N} (K : aRl kind p U) :
    aRl kind p (e ⁻¹' U) where
  model := K.model
  az6 := K.az6
  aEV := K.aEV
  aKT := K.aKT
  aXi := K.aXi
  aZO := K.aZO
  forward := K.forward ∘ e
  inverse := e.symm ∘ K.inverse
  auh := fun y => by simpa using K.auh y
  tA := fun x hx => by
    dsimp only [Function.comp_apply]
    rw [K.tA (e x) hx, e.symm_apply_apply]
  z7 := fun y => by
    dsimp only [Function.comp_apply]
    rw [e.apply_symm_apply, K.z7]
  aa6 := by
    let := K.az6
    let := K.aEV
    exact K.aa6.comp e.contMDiff.contMDiffOn (fun _ hx => hx)
  yF := by
    let := K.az6
    let := K.aEV
    exact e.symm.contMDiff.comp_contMDiffOn K.yF
noncomputable def bvX.boV {kind : bay}
    {U : Set N} (K : bvX kind U) :
    bvX kind (e ⁻¹' U) where
  model := K.model
  az6 := K.az6
  aEV := K.aEV
  aKT := K.aKT
  aXi := K.aXi
  aZO := K.aZO
  forward := e.symm ∘ K.forward
  inverse := K.inverse ∘ e
  cBp := fun y => by simpa using K.cBp y
  tA := fun x hx => by
    dsimp only [Function.comp_apply]
    rw [K.tA (e x) hx, e.symm_apply_apply]
  z7 := fun y => by
    dsimp only [Function.comp_apply]
    rw [e.apply_symm_apply, K.z7]
  aa6 := by
    let := K.az6
    let := K.aEV
    exact e.symm.contMDiff.comp K.aa6
  yF := by
    let := K.az6
    let := K.aEV
    exact K.yF.comp e.contMDiff.contMDiffOn (fun _ hx => hx)
noncomputable def aDp.boV {kind : bay}
    {U : Set N} (K : aDp kind U) :
    aDp kind (e ⁻¹' U) where
  model := K.model
  homeomorph := by
    letI := K.model.bXs
    exact (e.toHomeomorph.sets rfl).trans K.homeomorph
  connected := e.toHomeomorph.isConnected_preimage.mpr K.connected
  compact := e.toHomeomorph.isCompact_preimage.mpr K.compact
  component := by
    obtain ⟨x, hx⟩ := K.component
    exact ⟨e.symm x, by rw [hx]; exact M48.preimage_connectedComponent e.toHomeomorph x⟩
  bI9 := K.bI9.boV e
  dS0 := by
    obtain ⟨f, hf⟩ := K.dS0
    exact ⟨f, fun x => hf ⟨e x, x.property⟩⟩
end PoincareMT
end
section
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.aDq.aXs
variable {M : Type u} {N : Type v}
  [Qc M] [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [T3Space M] [Qr M] [Qx M]
  [Qc N] [Qe (Qa ℝ (Fin 3)) N]
  [Qf (𝓡 3) ∞ N] [T3Space N] [Qr N] [Qx N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
  {f : Diffeomorph (𝓡 3) (𝓡 3) M N ∞}
theorem yr1 (H : aI5 g h f 1)
    (hm : ame g h f 1) (D : aO g) (D' : aO h)
    (x : M) : D'.a1j (f x) = D.a1j x := by
  let e := f.mfderivToContinuousLinearEquiv (by simp) x
  have jY4 (u : Qb (𝓡 3) x) : e u = mfderiv (𝓡 3) (𝓡 3) f x u :=
    congrArg (fun A => A u) (Diffeomorph.mfderivToContinuousLinearEquiv_coe f (by simp))
  have he (u v : Qb (𝓡 3) x) : h.inner (f x) (e u) (e v) = g.inner x u v := by
    simpa only [jY4, one_mul] using hm x u v
  have horth (u v : Qb (𝓡 3) x) :
      aO.afl h (f x) (e u) (e v) ↔
        aO.afl g x u v := by
    simp only [aO.afl, he]
  have kq (u v : Qb (𝓡 3) x) :
      D'.jW (f x) (e u) (e v) (e u) (e v) = D.jW x u v u v := by
    simpa only [jY4, one_mul] using
      H.dNA D D' x u v u v
  unfold aO.a1j
  congr 1
  ext k
  constructor
  · rintro ⟨u, v, huv, hk⟩
    refine ⟨e.symm u, e.symm v, ?_, ?_⟩
    · exact (horth _ _).mp (by simpa only [e.apply_symm_apply] using huv)
    · exact hk.trans (by simpa only [e.apply_symm_apply] using kq (e.symm u) (e.symm v))
  · rintro ⟨u, v, huv, hk⟩
    exact ⟨e u, e v, (horth u v).mpr huv, hk.trans (kq u v).symm⟩
theorem lM1 (H : aI5 g h f 1)
    (hm : ame g h f 1) (D : aO g) (D' : aO h)
    (x : M) : D'.agn (f x) = D.agn x := by
  simp only [aO.agn, yr1 H hm D D' x]
end PoincareMT.aDq.aXs
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
structure cnA : Prop where
  acO :
    ∀ (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
      (g : RiemannianMetric 3 M) (D : aO g), D.adt
  azp :
    ∀ (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J),
      Qd ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × M ↦ (F.connection p.1).aF p.2) (J ×ˢ Set.univ)
  ay4 :
    ∀ (M : Type u) [Qc M]
      [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
      (J : Set ℝ) (F : bY 3 M J) (t : ℝ), t ∈ J → ∀ x : M,
      Qq (fun s ↦ (F.connection s).aF x)
        ((F.connection t).laplacian (F.connection t).aF x +
          2 * (F.connection t).z6 x) J t
def lW9 : Prop :=
  ∀ K a : ℝ, 0 < K → 0 < a →
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      ∀ (M : Type u) [Qc M]
        [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        [T2Space M] [SecondCountableTopology M],
      ∀ T : ℝ, 0 < T →
      ∀ (F : bY 3 M (Set.Icc 0 T)) (p : M),
        Qu (closure ((F.metric 0).ball p a)) →
        (∀ t ∈ Set.Icc 0 T, ∀ x ∈ (F.metric 0).ball p a,
          (F.connection t).iQ x ≤ K) →
        (∀ t ∈ Set.Icc 0 T, ∀ x ∈ (F.metric 0).ball p a,
          -1 ≤ (F.connection t).aF x) →
        (∀ x ∈ (F.metric 0).ball p a,
          3 / 4 ≤ (F.connection 0).aF x) →
        ∀ t ∈ Set.Icc 0 (min T tau), 1 / 4 ≤ (F.connection t).aF p
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open scoped ContDiff Topology BigOperators
namespace PoincareMT.adY
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "C" => n6
noncomputable def eTE
    (c : C → Fin 3 → Fin 3 → ℝ) (s : ℝ) (p : E₃) : E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
  ∑ i, ∑ j, c (aqK p + (0, s)) i j •
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)).smulRight
      (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ j))
theorem bMn
    (c : C → Fin 3 → Fin 3 → ℝ) (s : ℝ) (p : E₃) (i j : Fin 3) :
    eTE c s p (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j) =
        c (aqK p + (0, s)) i j := by
  classical
  simp only [eTE, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul,
    (EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_ite]
  simp
theorem fTd
    (c : C → Fin 3 → Fin 3 → ℝ) (s : ℝ)
    (hc : ∀ i j, Qt ℝ ∞ (fun p => c p i j) (0, s)) :
    Qt ℝ ∞ (eTE c s) 0 := by
  unfold eTE
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  have ha : Qt ℝ ∞ (fun p : E₃ => aqK p + (0, s)) 0 :=
    aqK.contDiff.contDiffAt.add contDiffAt_const
  have hcomp : Qt ℝ ∞
      (fun p : E₃ => c (aqK p + (0, s)) i j) 0 := by
    have hc' : Qt ℝ ∞ (fun p => c p i j)
        (aqK 0 + (0, s)) := by
      simpa only [map_zero, zero_add] using hc i j
    exact hc'.comp 0 ha
  exact hcomp.smul contDiffAt_const
theorem jR2
    {F : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ} {x : E₃}
    (hF : Qv ℝ F x) (v a b : E₃) :
    fderiv ℝ (fun y => F y a b) x v = fderiv ℝ F x v a b := by
  rw [fderiv_clm_apply (hF.clm_apply (differentiableAt_const a)) (differentiableAt_const b),
    fderiv_clm_apply hF (differentiableAt_const a)]
  simp
theorem lTT
    {F : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ} {x : E₃}
    (hF : Qt ℝ ∞ F x) (w v a b : E₃) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => F z a b) y v) x w =
      fderiv ℝ (fderiv ℝ F) x w v a b := by
  have he : (fun y => fderiv ℝ (fun z => F z a b) y v) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ F y v a b) := by
    filter_upwards [(hF.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy
    exact jR2 (hy.differentiableAt (by simp)) v a b
  rw [he.fderiv_eq]
  have hd : Qv ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply
      ((hd.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const a))
      (differentiableAt_const b),
    fderiv_clm_apply (hd.clm_apply (differentiableAt_const v)) (differentiableAt_const a),
    fderiv_clm_apply hd (differentiableAt_const v)]
  simp
noncomputable def aVP
    (B : abl) (theta : aZ) (s : ℝ) :
    E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
  eTE (fun p i j =>
    vh B (chartAt E₂ theta) p i j -
      ab6 0 (chartAt E₂ theta) p i j) s
theorem gDm {epsilon : ℝ}
    {B : abl} (hB : acF epsilon 0 B)
    (z : e8) (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) :
    Qt ℝ ∞ (aVP B z.1 z.2) 0 := by
  apply fTd
  intro i j
  exact lTU hB z hz ![i, j]
theorem in8 {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {B : abl} (hB : acF epsilon 0 B)
    (horder : 2 ≤ ⌊epsilon⁻¹⌋₊) (z : e8)
    (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ‖aVP B z.1 z.2 0‖ ≤ 18 * epsilon ∧
      ‖fderiv ℝ (aVP B z.1 z.2) 0‖ ≤ 81 * epsilon ∧
      ‖fderiv ℝ (fderiv ℝ (aVP B z.1 z.2)) 0‖ ≤ 810 * epsilon := by
  let F := aVP B z.1 z.2
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hF : Qt ℝ ∞ F 0 := gDm hB z hz
  have h0 (i j : Fin 3) : ‖F 0 (e i) (e j)‖ ≤ 2 * epsilon := by
    have h := lTV hepsilon hB z hz i j
    rw [aVm] at h
    simpa only [F, e, aVP, bMn,
      map_zero, zero_add, Real.norm_eq_abs] using h
  have h1 (i a b : Fin 3) : ‖fderiv ℝ F 0 (e i) (e a) (e b)‖ ≤ 3 * epsilon := by
    rw [← jR2 (hF.differentiableAt (by simp))]
    simp only [F, e, aVP, bMn]
    rw [jR0 (fun p =>
        vh B (chartAt E₂ z.1) p a b -
          ab6 0 (chartAt E₂ z.1) p a b),
      map_zero, zero_add, b1T,
      Real.norm_eq_abs]
    exact xfz hepsilon.le hB
      (le_trans (by omega) horder) z hz i a b
  have h2 (k i a b : Fin 3) :
      ‖fderiv ℝ (fderiv ℝ F) 0 (e k) (e i) (e a) (e b)‖ ≤ 10 * epsilon := by
    rw [← lTT hF]
    simp only [F, e, aVP, bMn]
    rw [xfx (fun p =>
        vh B (chartAt E₂ z.1) p a b -
          ab6 0 (chartAt E₂ z.1) p a b), map_zero, zero_add,
      b1T, b1T, Real.norm_eq_abs]
    exact xfA hepsilon.le hB horder z hz k i a b
  refine ⟨?_, ?_, ?_⟩
  · calc
      ‖F 0‖ ≤ 9 * (2 * epsilon) := jOb _ (by positivity) h0
      _ = 18 * epsilon := by ring
  · calc
      ‖fderiv ℝ F 0‖ ≤ 27 * (3 * epsilon) :=
        pBA _ (by positivity) h1
      _ = 81 * epsilon := by ring
  · calc
      ‖fderiv ℝ (fderiv ℝ F) 0‖ ≤ 81 * (10 * epsilon) :=
        xfy _ (by positivity) h2
      _ = 810 * epsilon := by ring
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
open MeasureTheory
universe u v
namespace PoincareMT.adY
variable {X : Type u} {Y : Type v} [Qc X] [Qc Y]
  [Qe (Qa ℝ (Fin 3)) X]
  [Qe (Qa ℝ (Fin 3)) Y]
  [Qf (𝓡 3) ∞ X] [Qf (𝓡 3) ∞ Y]
theorem dpO (g : RiemannianMetric 3 X) (gamma : ℝ → X)
    {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    g.pathELength gamma c d ≤ g.pathELength gamma a b := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.pathELength_mono hac hdb
theorem iuE (g : RiemannianMetric 3 X) (gamma : ℝ → X)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    g.pathELength gamma a b + g.pathELength gamma b c = g.pathELength gamma a c := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.pathELength_add hab hbc
theorem fmL (g : RiemannianMetric 3 X) {gamma : ℝ → X}
    {a b : ℝ} (hab : a ≤ b)
    (kN : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Set.Icc a b)) :
    g.edist (gamma a) (gamma b) ≤ g.pathELength gamma a b := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_le_pathELength kN rfl rfl hab
theorem baX (g : RiemannianMetric 3 X) (x : X) : g.edist x x = 0 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_self
theorem cuN (g : RiemannianMetric 3 X) (x y z : X) :
    g.edist x z ≤ g.edist x y + g.edist y z := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_triangle
theorem cnk [RegularSpace X] (g : RiemannianMetric 3 X) :
    Qw (fun z : X × X => g.edist z.1 z.2) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : X → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Ja X := PseudoEMetricSpace.ofRiemannianMetric (𝓡 3) X
  exact continuous_fst.edist continuous_snd
set_option backward.isDefEq.respectTransparency false in
theorem pDN (g : RiemannianMetric 3 X)
    (h : RiemannianMetric 3 Y) {f : X → Y} {U : Set X}
    (hf : ∀ x ∈ U, Qj (𝓡 3) (𝓡 3) ∞ f x)
    (d7 : ∀ x ∈ U, ∀ v : Qb (𝓡 3) x,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        g.inner x v v)
    {gamma : ℝ → X} {a b : ℝ}
    (kN : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Set.Icc a b))
    (hU : gamma '' Set.Icc a b ⊆ U) :
    h.pathELength (f ∘ gamma) a b ≤ g.pathELength gamma a b := by
  rw [jSI, jSI]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  have ht' : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hx := hU ⟨t, ht', rfl⟩
  have dmM := ((kN t ht').contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
    (by simp)
  have cmI := (hf (gamma t) hx).mdifferentiableAt (by simp)
  change ENNReal.ofReal (Real.sqrt (h.inner (f (gamma t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ gamma) t 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ gamma) t 1))) ≤
    ENNReal.ofReal (Real.sqrt (g.inner (gamma t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma t 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma t 1)))
  rw [mfderiv_comp t cmI dmM]
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  exact d7 (gamma t) hx _
theorem eTF (g : RiemannianMetric 3 X)
    (h : RiemannianMetric 3 Y) {f : X → Y} {U : Set X}
    (hf : ∀ x ∈ U, Qj (𝓡 3) (𝓡 3) ∞ f x)
    (d7 : ∀ x ∈ U, ∀ v : Qb (𝓡 3) x,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        g.inner x v v)
    {gamma : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (kN : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Set.Icc a b))
    (hU : gamma '' Set.Icc a b ⊆ U) :
    h.edist (f (gamma a)) (f (gamma b)) ≤ g.pathELength gamma a b := by
  have hc : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 (f ∘ gamma) (Set.Icc a b) := by
    intro t ht
    exact ((hf (gamma t) (hU ⟨t, ht, rfl⟩)).of_le (by simp)).comp_contMDiffWithinAt t
      (kN t ht)
  exact (fmL h hab hc).trans
    (pDN g h hf d7 kN hU)
end PoincareMT.adY
end
section
open Set Filter
open scoped Topology
universe u v w
namespace PoincareMT.M32
theorem pPT
    {X : Type u} {E : Type v} {I : Type w}
    [Qc X] [Qg E] [Qi ℝ E]
    [FiniteDimensional ℝ E]
    {K : Set X} (hK : Qu K) {l : Filter I}
    {g : X → E →L[ℝ] E →L[ℝ] ℝ}
    {A : I → X → E →L[ℝ] E →L[ℝ] ℝ}
    {B : X → E →L[ℝ] E →L[ℝ] ℝ}
    (hg : Qm g K)
    (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < g x v v)
    (hconv : Jf A B l K) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ i in l, ∀ x ∈ K, ∀ v : E,
      |A i x v v - B x v v| ≤ epsilon * g x v v := by
  let : Qg (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  obtain ⟨c, hc, hbound⟩ := b4G hK hg hpos
  filter_upwards [(Metric.tendstoUniformlyOn_iff
    (α := E →L[ℝ] E →L[ℝ] ℝ)).mp hconv (epsilon * c) (mul_pos hepsilon hc)]
    with i hi x hx v
  have hd : ‖A i x - B x‖ < epsilon * c := by
    simpa only [dist_eq_norm, norm_sub_rev] using hi x hx
  have hb := (A i x - B x).le_opNorm₂ v v
  calc
    |A i x v v - B x v v| ≤ ‖A i x - B x‖ * ‖v‖ ^ 2 := by
      simpa only [sub_apply, Real.norm_eq_abs, pow_two, mul_assoc] using hb
    _ ≤ (epsilon * c) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hd.le (sq_nonneg ‖v‖)
    _ = epsilon * (c * ‖v‖ ^ 2) := by ring
    _ ≤ epsilon * g x v v := mul_le_mul_of_nonneg_left (hbound x hx v) hepsilon.le
end PoincareMT.M32
end
section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.M32
set_option backward.isDefEq.respectTransparency false in
theorem l3a
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J)
    {V : Set (Qa ℝ (Fin n))} (hV : IsOpen V)
    {φ : Qa ℝ (Fin n) → M}
    (hφ : Qd (𝓡 n) (𝓡 n) ∞ φ V)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {K : Set ℝ} (hK : MapsTo τ K J) :
    Qk ℝ ∞
      (fun z : ℝ × Qa ℝ (Fin n) =>
        (g (τ z.1)).c7 φ z.2) (K ×ˢ V) := by
  intro z hz
  have hf := (hφ z.2 hz.2).contMDiffAt (hV.mem_nhds hz.2)
  have hs := Poincare.Gluing.dOx hg hf (hK hz.1)
  have hc := ((contMDiffWithinAt_hom_bundle _).mp hs).2
  simp only [RiemannianMetric.dNh
    (n := n) (M := EuclideanSpace ℝ (Fin n)) (fun _ _ => rfl)] at hc
  have hid : Jc 𝓘(ℝ, ℝ × Qa ℝ (Fin n))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (p.1, p.2))
      (J ×ˢ univ) (τ z.1, z.2) :=
    contDiffWithinAt_fst.contMDiffWithinAt.prodMk contDiffWithinAt_snd.contMDiffWithinAt
  have hbase : ContDiffWithinAt ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (g p.1).c7 φ p.2)
      (J ×ˢ univ) (τ z.1, z.2) := by
    convert! (hc.comp (τ z.1, z.2) hid (fun _ hp => hp)).contDiffWithinAt using 1
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × Qa ℝ (Fin n) => (τ p.1, p.2)) :=
    (hτ.comp contDiff_fst).prodMk contDiff_snd
  exact hbase.comp (f := fun p : ℝ × Qa ℝ (Fin n) => (τ p.1, p.2)) z
    hmap.contDiffWithinAt
    (fun _ hp => ⟨hK hp.1, mem_univ _⟩)
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem x2V {U : TopologicalSpace.Opens M}
    (g : RiemannianMetric n M) (gU : RiemannianMetric n U)
    (hinner : ∀ (x : U) (v w : Qb (𝓡 n) x),
      gU.inner x v w = g.inner x
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w))
    (γ : ℝ → U) {a b : ℝ}
    (hγ : ∀ t ∈ Icc a b, Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 γ t) :
    gU.pathELength γ a b = g.pathELength (Subtype.val ∘ γ) a b := by
  rw [aUb, aUb]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [mfderiv_comp t ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero (γ t))
    ((hγ t ht).mdifferentiableAt one_ne_zero)]
  change ENNReal.ofReal (Real.sqrt (gU.inner (γ t) _ _)) =
    ENNReal.ofReal (Real.sqrt (g.inner (γ t : M) _ _))
  rw [hinner]
  rfl
theorem x2G {U : TopologicalSpace.Opens M}
    (g : RiemannianMetric n M) (gU : RiemannianMetric n U)
    (hinner : ∀ (x : U) (v w : Qb (𝓡 n) x),
      gU.inner x v w = g.inner x
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w))
    (p : U) (r : ℝ) (hball : g.ball p r ⊆ U) :
    gU.ball p r = Subtype.val ⁻¹' g.ball (p : M) r := by
  classical
  ext q
  constructor
  · intro hq
    exact (gU.cN9 g contMDiff_subtype_val hinner p q).trans_lt hq
  · intro hq
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    obtain ⟨γ, h0, h1, hγ, hlen, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hq zero_lt_one
    have bKQ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ g.ball (p : M) r := by
      intro t ht
      exact ((Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn h0 rfl ht.1).trans
        (Manifold.pathELength_mono le_rfl ht.2)).trans_lt hlen
    let γU : ℝ → U := fun t => if ht : γ t ∈ U then ⟨γ t, ht⟩ else p
    have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        (Subtype.val ∘ γU) =ᶠ[𝓝 t] γ := by
      have hmem := (hγ.continuous.tendsto t).eventually
        (U.isOpen.mem_nhds (hball (bKQ t ht)))
      filter_upwards [hmem] with s hs
      change γ s ∈ U at hs
      simp only [Function.comp_apply, γU, dif_pos hs]
    have hγU : ∀ t ∈ Icc (0 : ℝ) 1,
        Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 γU t := by
      intro t ht
      apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
        (P := ContDiffWithinAtProp 𝓘(ℝ, ℝ) (𝓡 n) 1) γU univ t).mp
      exact (hγ t).congr_of_eventuallyEq (heq t ht)
    have h0U : γU 0 = p := by
      apply Subtype.ext
      exact ((heq 0 (by simp)).eq_of_nhds).trans h0
    have h1U : γU 1 = q := by
      apply Subtype.ext
      exact ((heq 1 (by simp)).eq_of_nhds).trans h1
    have uj : gU.pathELength γU 0 1 = g.pathELength γ 0 1 := by
      rw [g.x2V gU hinner γU hγU]
      exact Manifold.pathELength_congr (fun t ht => (heq t ht).eq_of_nhds)
    have hdist : gU.edist p q ≤ gU.pathELength γU 0 1 := by
      let : Bundle.RiemannianBundle (Qb (𝓡 n) : U → Type _) :=
        ⟨gU.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_le_pathELength
        (fun t ht => (hγU t ht).contMDiffWithinAt) h0U h1U zero_le_one
    exact hdist.trans_lt (uj.trans_lt hlen)
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.uO
def izM (F : uO.{u}) {s t : ℝ} (h : s = t) :
    Diffeomorph (𝓡 3) (𝓡 3) (F.slice s).carrier (F.slice t).carrier ∞ := by
  subst t
  exact Diffeomorph.refl (𝓡 3) (F.slice s).carrier ∞
theorem x5P (F : uO.{u})
    {s t : ℝ} (h : s = t) (x : (F.slice s).carrier) :
    (⟨t, F.izM h x⟩ : F.point) = ⟨s, x⟩ := by
  subst t
  rfl
end PoincareMT.uO
namespace PoincareMT.abI
variable {F : uO.{u}} {C : l5.{u}}
  {a q : ℝ} {I : Set ℝ} {U : Set C.carrier}
  (e : abI F C a q I U)
include e in
theorem eVY (t : ℝ) : a + ((t - a) * q) / q = t := by
  rw [mul_div_cancel_right₀ _ e.iO.ne']
  ring
def cTF (t : ℝ) (ht : (t - a) * q ∈ I) : C.carrier → (F.slice t).carrier :=
  F.izM (e.eVY t) ∘ e.forward ((t - a) * q) ht
def jWR (t : ℝ) (ht : (t - a) * q ∈ I) : (F.slice t).carrier → C.carrier :=
  e.inverse ((t - a) * q) ht ∘ (F.izM (e.eVY t)).symm
theorem jWQ (t : ℝ) (ht : (t - a) * q ∈ I) (x : C.carrier) :
    (⟨t, e.cTF t ht x⟩ : F.point) = e.aaF ((t - a) * q) ht x :=
  F.x5P (e.eVY t) _
theorem x5Q (t : ℝ) (ht : (t - a) * q ∈ I) :
    Qd (𝓡 3) (𝓡 3) ∞ (e.cTF t ht) U :=
  (F.izM (e.eVY t)).contMDiff.comp_contMDiffOn
    (e.aa6 _ ht)
theorem x5R (t : ℝ) (ht : (t - a) * q ∈ I) :
    Qd (𝓡 3) (𝓡 3) ∞ (e.jWR t ht) (e.cTF t ht '' U) := by
  apply (e.yF _ ht).comp
    (F.izM (e.eVY t)).symm.contMDiff.contMDiffOn
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, hx, by simp [cTF]⟩
theorem pTK (t : ℝ) (ht : (t - a) * q ∈ I)
    {x : C.carrier} (hx : x ∈ U) :
    e.jWR t ht (e.cTF t ht x) = x := by
  simp only [jWR, cTF, Function.comp_apply,
    Diffeomorph.symm_apply_apply, e.tA _ ht hx]
theorem x5S :
    Topology.IsEmbedding (fun p : {t : ℝ | (t - a) * q ∈ I} × U =>
      (⟨p.1, e.cTF p.1 p.1.property p.2⟩ : F.point)) := by
  let clock : ℝ ≃ₜ ℝ := (Homeomorph.addRight (-a)).trans
    (Homeomorph.mulRight₀ q e.iO.ne')
  have lB : MapsTo clock {t : ℝ | (t - a) * q ∈ I} I := by
    intro t ht
    simpa only [clock, Homeomorph.trans_apply, Homeomorph.coe_addRight,
      Homeomorph.coe_mulRight₀, sub_eq_add_neg, mem_ofPred_eq] using ht
  have heq : (fun p : {t : ℝ | (t - a) * q ∈ I} × U =>
      (⟨p.1, e.cTF p.1 p.1.property p.2⟩ : F.point)) =
      (fun p : I × U => e.aaF p.1 p.1.property p.2) ∘
        Prod.map lB.restrict id := by
    funext p
    exact e.jWQ _ _ _
  rw [heq]
  exact e.embedding.comp ((clock.isEmbedding.restrict lB).prodMap Topology.IsEmbedding.id)
theorem x5T (t : ℝ) (ht : (t - a) * q ∈ I)
    (x : C.carrier) (hx : x ∈ U) :
    ∃ b, ∃ y : (F.box b).carrier.carrier, ∃ δ : ℝ, 0 < δ ∧
      ∀ s hs, |s - t| < δ → ∃ hb : s ∈ (F.box b).interval,
        e.cTF s hs x = (F.box b).forward s hb y := by
  obtain ⟨b, y, δ, hδ, hloc⟩ := e.aAZ ((t - a) * q) ht x hx
  refine ⟨b, y, δ / q, div_pos hδ e.iO, ?_⟩
  intro s hs hst
  have hdist : |(s - a) * q - (t - a) * q| < δ := by
    rw [show (s - a) * q - (t - a) * q = (s - t) * q by ring,
      abs_mul, abs_of_pos e.iO]
    exact (lt_div_iff₀ e.iO).mp hst
  obtain ⟨hb, heq⟩ := hloc ((s - a) * q) hs hdist
  have hb' : s ∈ (F.box b).interval := e.eVY s ▸ hb
  refine ⟨hb', ?_⟩
  have hpoint := e.jWQ s hs x
  change (⟨s, e.cTF s hs x⟩ : F.point) =
    ⟨a + ((s - a) * q) / q, e.forward ((s - a) * q) hs x⟩ at hpoint
  rw [heq] at hpoint
  have agg (v w : ℝ) (hv : v ∈ (F.box b).interval) (hw : w ∈ (F.box b).interval)
      (hvw : v = w) : (⟨v, (F.box b).forward v hv y⟩ : F.point) =
      ⟨w, (F.box b).forward w hw y⟩ := by
    subst w
    rfl
  exact eq_of_heq (Sigma.mk.inj_iff.mp
    (hpoint.trans (agg _ s hb hb' (e.eVY s)))).2
end PoincareMT.abI
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abI
variable {F : uO.{u}} {C C' : l5.{u}}
  {a q : ℝ} {I : Set ℝ} {U : Set C.carrier}
  (e : abI F C a q I U)
  (f : C'.carrier → C.carrier) (g : C.carrier → C'.carrier)
  (hf : Topology.IsEmbedding f) (buX : Qo (𝓡 3) (𝓡 3) ∞ f)
  (bR6 : Qd (𝓡 3) (𝓡 3) ∞ g (range f))
  (hleft : Function.LeftInverse g f)
noncomputable def x5r :
    abI F C' a q I (f ⁻¹' U) := by
  have hmaps : MapsTo f (f ⁻¹' U) U := fun _ hx => hx
  have himage (s : ℝ) (hs : s ∈ I) :
      (e.forward s hs ∘ f) '' (f ⁻¹' U) ⊆ e.forward s hs '' U := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨f x, hx, rfl⟩
  refine {
    iO := e.iO
    forward := fun s hs => e.forward s hs ∘ f
    inverse := fun s hs => g ∘ e.inverse s hs
    aa6 := fun s hs => (e.aa6 s hs).comp buX.contMDiffOn hmaps
    yF := ?_
    tA := ?_
    z7 := ?_
    embedding := e.embedding.comp
      (Topology.IsEmbedding.id.prodMap (hf.restrict hmaps))
    aAZ := fun s hs x hx => e.aAZ s hs (f x) hx }
  · intro s hs
    apply bR6.comp ((e.yF s hs).mono (himage s hs))
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, (e.tA s hs hx).symm⟩
  · intro s hs x hx
    dsimp only [Function.comp_apply]
    rw [e.tA s hs hx, hleft]
  · intro s hs y hy
    obtain ⟨x, hx, rfl⟩ := hy
    dsimp only [Function.comp_apply]
    rw [e.tA s hs hx, hleft]
end PoincareMT.abI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.aho
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem x06
    (g : ℝ → RiemannianMetric n M) (J : Set ℝ)
    (hsmooth : ∀ t ∈ J, ∀ q : M,
      ContDiffWithinAt ℝ ∞
        (fun p : ℝ × Qa ℝ (Fin n) =>
          (g p.1).c7 (extChartAt (𝓡 n) q).symm p.2)
        (J ×ˢ univ) (t, extChartAt (𝓡 n) q q)) :
    RiemannianMetric.ahF g J := by
  intro p hp
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  have lC : Qj (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, ℝ × Qa ℝ (Fin n)) ∞
      (fun y : ℝ × M => (y.1, extChartAt (𝓡 n) p.2 y.2)) p :=
    contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt (I := 𝓡 n) (n := ∞) (x := p.2)).comp p contMDiffAt_snd)
  have hc := (hsmooth p.1 hp.1 p.2).contMDiffWithinAt.comp p
    (lC.contMDiffWithinAt (s := J ×ˢ univ))
    (show MapsTo (fun y : ℝ × M => (y.1, extChartAt (𝓡 n) p.2 y.2))
      (J ×ˢ univ) (J ×ˢ univ) from fun _ hy => ⟨hy.1, mem_univ _⟩)
  apply hc.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (continuous_snd.isOpen_preimage _ (isOpen_extChartAt_source (I := 𝓡 n) p.2) |>.mem_nhds
        (mem_extChartAt_source (I := 𝓡 n) p.2))] with y hy
    exact l40 (fun x => (g y.1).inner x) p.2 y.2 hy
  · exact l40 (fun x => (g p.1).inner x) p.2 p.2
      (mem_extChartAt_source p.2)
end PoincareMT.aho
end
section
open Set
open scoped BigOperators
theorem LinearMap.jPD
    {E F : Type*} [Qg E] [Qi ℝ E]
    [AddCommMonoid F] [Module ℝ F] {d : ℕ}
    (L : E →ₗ[ℝ] F) (q : E ≃L[ℝ] Qa ℝ (Fin d)) (x : E) :
    L x = ∑ i : Fin d, q x i • L (q.symm (EuclideanSpace.single i 1)) := by
  let b := PiLp.basisFun 2 ℝ (Fin d)
  have hv : q x = ∑ i : Fin d, q x i • EuclideanSpace.single i 1 := by
    simpa [b, PiLp.basisFun_repr, PiLp.basisFun_apply] using (b.sum_repr (q x)).symm
  have hx : x = ∑ i : Fin d, q x i • q.symm (EuclideanSpace.single i 1) := by
    calc
      x = q.symm (q x) := (q.symm_apply_apply x).symm
      _ = q.symm (∑ i : Fin d, q x i • EuclideanSpace.single i 1) := congrArg q.symm hv
      _ = _ := by simp only [map_sum, map_smul]
  calc
    L x = L (∑ i : Fin d, q x i • q.symm (EuclideanSpace.single i 1)) := congrArg L hx
    _ = _ := by simp only [map_sum, map_smul]
theorem lNM
    {X I H A S : Type*} [Qc X] [Fintype I]
    [Qg H] [Qi ℝ H]
    [Qg A] [Qi ℝ A]
    [Qg S] [Qi ℝ S]
    {dH dA dS : ℕ} {K : Set X} (hK : Qu K)
    (qH : H ≃L[ℝ] Qa ℝ (Fin dH))
    (qA : A ≃L[ℝ] Qa ℝ (Fin dA))
    (qS : S ≃L[ℝ] Qa ℝ (Fin dS))
    (LH : X → H →ₗ[ℝ] (I → ℝ)) (LA : X → A →ₗ[ℝ] (I → ℝ))
    (LS : X → S →ₗ[ℝ] (I → ℝ))
    (hLH : ∀ h i, Qm (fun p => LH p h i) K)
    (hLA : ∀ a i, Qm (fun p => LA p a i) K)
    (hLS : ∀ s i, Qm (fun p => LS p s i) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ h a s,
      let density := (∑ j, qH h j ^ 2) + (∑ j, qA a j ^ 2) + (∑ j, qS s j ^ 2)
      (∑ i, (LH p h i + LA p a i + LS p s i) ^ 2) ≤ C * density ∧
      ∀ ε : ℝ, 0 < ε → ∀ alpha : I → ℝ,
        (∑ i, 2 * alpha i * (LH p h i + LA p a i + LS p s i)) ≤
          ε * density + (C / ε) * ∑ i, alpha i ^ 2 := by
  classical
  let c : X → I → (Fin dH ⊕ (Fin dA ⊕ Fin dS)) → ℝ := fun p i =>
    Sum.elim (fun j => LH p (qH.symm (EuclideanSpace.single j 1)) i)
      (Sum.elim (fun j => LA p (qA.symm (EuclideanSpace.single j 1)) i)
        (fun j => LS p (qS.symm (EuclideanSpace.single j 1)) i))
  have hc (i : I) (j : Fin dH ⊕ (Fin dA ⊕ Fin dS)) :
      Qm (fun p => c p i j) K := by
    rcases j with j | j | j
    · exact hLH _ i
    · exact hLA _ i
    · exact hLS _ i
  obtain ⟨C, hC, hbound⟩ := PoincareMT.Proofs.M03.ika hK c hc
  refine ⟨C, hC, fun p hp h a s => ?_⟩
  let values : Fin dH ⊕ (Fin dA ⊕ Fin dS) → ℝ :=
    Sum.elim (fun j => qH h j) (Sum.elim (fun j => qA a j) (fun j => qS s j))
  have ae5 : (∑ j, values j ^ 2) =
      (∑ j, qH h j ^ 2) + (∑ j, qA a j ^ 2) + (∑ j, qS s j ^ 2) := by
    simp only [values, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]
  have azW (i : I) : LH p h i + LA p a i + LS p s i = ∑ j, c p i j * values j := by
    have hh := ((LinearMap.proj i).comp (LH p)).jPD qH h
    have ha := ((LinearMap.proj i).comp (LA p)).jPD qA a
    have hs := ((LinearMap.proj i).comp (LS p)).jPD qS s
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul] at hh ha hs
    rw [hh, ha, hs]
    simp only [c, values, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      add_assoc, mul_comm]
  constructor
  · have hsq := (PoincareMT.Proofs.M03.ikb (c p) values).trans
      (mul_le_mul_of_nonneg_right (hbound p hp) (by positivity))
    simpa only [← azW, ae5] using hsq
  · intro ε hε alpha
    have hpair := PoincareMT.Proofs.M03.ikc
      (c p) alpha values hε (hbound p hp) hC
    simpa only [← azW, ae5] using hpair
theorem pt6
    {X I B : Type*} [Qc X] [Fintype I] [Fintype B]
    {K : Set X} (hK : Qu K) (L : X → (B → ℝ) →ₗ[ℝ] (I → ℝ))
    (hL : ∀ v i, Qm (fun p => L p v i) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ v : B → ℝ,
      (∑ i, L p v i ^ 2) ≤ C * (∑ b, v b ^ 2) ∧
      ∀ ε : ℝ, 0 < ε → ∀ alpha : I → ℝ,
        (∑ i, 2 * alpha i * L p v i) ≤
          ε * (∑ b, v b ^ 2) + (C / ε) * ∑ i, alpha i ^ 2 := by
  classical
  let c : X → I → B → ℝ := fun p i b => L p (Pi.single b 1) i
  obtain ⟨C, hC, hbound⟩ := PoincareMT.Proofs.M03.ika
    hK c (fun i b => hL (Pi.single b 1) i)
  refine ⟨C, hC, fun p hp v => ?_⟩
  have hv : v = ∑ b : B, v b • Pi.single b (1 : ℝ) := by
    ext b
    simp [Pi.single_apply]
  have azW (i : I) : L p v i = ∑ b, c p i b * v b := by
    calc
      L p v i = L p (∑ b : B, v b • Pi.single b (1 : ℝ)) i := congrArg (fun w => L p w i) hv
      _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, c, mul_comm]
  constructor
  · have hsq := (PoincareMT.Proofs.M03.ikb (c p) v).trans
      (mul_le_mul_of_nonneg_right (hbound p hp) (by positivity))
    simpa only [← azW] using hsq
  · intro ε hε alpha
    have hpair := PoincareMT.Proofs.M03.ikc
      (c p) alpha v hε (hbound p hp) hC
    simpa only [← azW] using hpair
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
theorem wSf
    {n m : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin m)) N]
    [Qf (𝓡 n) ∞ M] [Qf (𝓡 m) ∞ N] [T3Space M]
    (g : RiemannianMetric n M) (h : RiemannianMetric m N)
    {η : ℝ → M} {γ : ℝ → N} {o : M} {R C : ℝ}
    (hη : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 η (Icc (0 : ℝ) 1))
    (hη0 : η 0 = o) (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, g.edist o (η t) ≤ ENNReal.ofReal R →
      g.cV (η t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) η t 1) ≤
        C * h.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 m) γ t 1))
    (hlen : ENNReal.ofReal C * h.pathELength γ 0 1 < ENNReal.ofReal R) :
    MapsTo η (Icc (0 : ℝ) 1) (g.ball o R) := by
  let : Ja M := g.btQ
  have hd : Qm (fun t => g.edist o (η t)) (Icc (0 : ℝ) 1) :=
    continuous_edist.comp_continuousOn (continuousOn_const.prodMk hη.continuousOn)
  intro t ht
  by_contra hnot
  have hge : ENNReal.ofReal R ≤ g.edist o (η t) := le_of_not_gt hnot
  have ha : g.edist o (η 0) ≤ ENNReal.ofReal R := by
    rw [hη0]
    change g.btQ.edist o o ≤ _
    rw [g.btQ.edist_self]
    exact bot_le
  obtain ⟨s, hs, oW, aeP⟩ :=
    (hd.mono (Icc_subset_Icc_right ht.2)).pt9 ht.1 ha hge
  have uj : g.pathELength η 0 s ≤ ENNReal.ofReal C * h.pathELength γ 0 s := by
    apply g.irY h η γ 0 s hC
    intro u hu
    exact hbound u ⟨hu.1, hu.2.trans_le (hs.2.trans ht.2)⟩
      (aeP u ⟨hu.1.le, hu.2⟩).le
  have hmono : h.pathELength γ 0 s ≤ h.pathELength γ 0 1 := by
    let : Bundle.RiemannianBundle (Qb (𝓡 m) : N → Type _) :=
      ⟨h.toRiemannianMetric⟩
    exact Manifold.pathELength_mono le_rfl (hs.2.trans ht.2)
  have hdist := g.crT
    (hη.mono (Icc_subset_Icc_right (hs.2.trans ht.2))) ⟨hs.1, le_rfl⟩
  rw [hη0, oW] at hdist
  exact (not_lt_of_ge (hdist.trans (uj.trans (mul_le_mul' le_rfl hmono)))) hlen
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
section wTX
variable {n m : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin n)) M]
  [Qe (Qa ℝ (Fin m)) N]
  [Qf (𝓡 n) ∞ M] [Qf (𝓡 m) ∞ N]
theorem ir8
    (g : RiemannianMetric n M) (h : RiemannianMetric m N)
    (f : M → N) {U : Set M} (hf : ∀ x ∈ U, Qj (𝓡 n) (𝓡 m) 1 f x)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ U, ∀ v : Qb (𝓡 n) x,
      h.cV (f x) (mfderiv (𝓡 n) (𝓡 m) f x v) ≤ C * g.cV x v)
    (γ : ℝ → M) (a b : ℝ)
    (hγ : Qd 𝓘(ℝ) (𝓡 n) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U) :
    h.pathELength (f ∘ γ) a b ≤ ENNReal.ofReal C * g.pathELength γ a b := by
  apply h.irY g (f ∘ γ) γ a b hC
  intro t ht
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hfd := (hf (γ t) (hγU ht')).mdifferentiableAt (by simp)
  have hγd := ((hγ t ht').contMDiffAt
    (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt (by simp)
  have hd : mfderiv 𝓘(ℝ) (𝓡 m) (f ∘ γ) t 1 =
      mfderiv (𝓡 n) (𝓡 m) f (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) :=
    mfderiv_comp_apply t hfd hγd 1
  change h.cV (f (γ t)) _ ≤ _
  rw [hd]
  exact hbound (γ t) (hγU ht') _
theorem wTY
    (g : RiemannianMetric n M) (h : RiemannianMetric m N)
    (f : M → N) (U : Set M) (hf : ∀ x ∈ U, Qj (𝓡 n) (𝓡 m) 1 f x)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ U, ∀ v : Qb (𝓡 n) x,
      h.cV (f x) (mfderiv (𝓡 n) (𝓡 m) f x v) ≤ C * g.cV x v)
    (x y : M) :
    sInf {L | ∃ η : ℝ → N, Qd 𝓘(ℝ) (𝓡 m) 1 η (Icc (0 : ℝ) 1) ∧
      η 0 = f x ∧ η 1 = f y ∧ η '' Icc (0 : ℝ) 1 ⊆ f '' U ∧
        L = h.pathELength η 0 1} ≤
      ENNReal.ofReal C * sInf {L | ∃ γ : ℝ → M,
        Qd 𝓘(ℝ) (𝓡 n) 1 γ (Icc (0 : ℝ) 1) ∧
          γ 0 = x ∧ γ 1 = y ∧ γ '' Icc (0 : ℝ) 1 ⊆ U ∧
            L = g.pathELength γ 0 1} := by
  have hc0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  apply (ENNReal.inv_mul_le_iff hc0 ENNReal.ofReal_ne_top).mp
  apply le_sInf
  rintro L ⟨γ, hγ, hγ0, hγ1, hγU, rfl⟩
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) U := fun t ht => hγU ⟨t, ht, rfl⟩
  have hη : Qd 𝓘(ℝ) (𝓡 m) 1 (f ∘ γ) (Icc (0 : ℝ) 1) :=
    (show ContMDiffOn (𝓡 n) (𝓡 m) 1 f U from
      fun z hz => (hf z hz).contMDiffWithinAt).comp hγ hmaps
  have hηU : (f ∘ γ) '' Icc (0 : ℝ) 1 ⊆ f '' U := by
    rintro z ⟨t, ht, rfl⟩
    exact ⟨γ t, hmaps ht, rfl⟩
  have abf := g.ir8 h f hf hC.le hbound
    γ 0 1 hγ hmaps
  have hi : sInf {L | ∃ η : ℝ → N,
      Qd 𝓘(ℝ) (𝓡 m) 1 η (Icc (0 : ℝ) 1) ∧
        η 0 = f x ∧ η 1 = f y ∧ η '' Icc (0 : ℝ) 1 ⊆ f '' U ∧
          L = h.pathELength η 0 1} ≤ h.pathELength (f ∘ γ) 0 1 :=
    sInf_le ⟨f ∘ γ, hη, by simp only [Function.comp_apply, hγ0],
      by simp only [Function.comp_apply, hγ1], hηU, rfl⟩
  exact (mul_le_mul_right (hi.trans abf) (ENNReal.ofReal C)⁻¹).trans_eq
    (ENNReal.inv_mul_cancel_left hc0 ENNReal.ofReal_ne_top)
end wTX
section wTZ
variable {M N : Type*} [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qe (Qa ℝ (Fin 3)) N]
  [Qf (𝓡 3) ∞ M] [Qf (𝓡 3) ∞ N]
theorem lOL
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (f : M → N) (U : Set M) (hf : ∀ x ∈ U, Qj (𝓡 3) (𝓡 3) 1 f x)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ U, ∀ v : Qb (𝓡 3) x,
      h.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ C * g.cV x v)
    (x y : M) :
    adk h (f '' U) (f x) (f y) ≤ ENNReal.ofReal C * adk g U x y :=
  g.wTY h f U hf hC hbound x y
theorem lOO
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (f : M → N) (U : Set M) (hf : ∀ x ∈ U, Qj (𝓡 3) (𝓡 3) 1 f x)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ U, ∀ v : Qb (𝓡 3) x,
      h.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ C * g.cV x v) :
    aog h (f '' U) ≤ ENNReal.ofReal C * aog g U := by
  apply sSup_le
  rintro L ⟨p, rfl⟩
  obtain ⟨x, hx, hfx⟩ := p.1.property
  obtain ⟨y, hy, hfy⟩ := p.2.property
  change adk h (f '' U) p.1.val p.2.val ≤ _
  rw [← hfx, ← hfy]
  have hsource : adk g U x y ≤ aog g U :=
    le_iSup_of_le (⟨x, hx⟩, ⟨y, hy⟩) le_rfl
  exact (g.lOL h f U hf hC hbound x y).trans
    (mul_le_mul_right hsource (ENNReal.ofReal C))
theorem gFR
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (f : M → N) {U : Set M} (hU : IsOpen U)
    (hf : Qd (𝓡 3) (𝓡 3) 1 f U) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ U, ∀ v : Qb (𝓡 3) x,
      h.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ C * g.cV x v) :
    aog h (f '' U) ≤ ENNReal.ofReal C * aog g U :=
  g.lOO h f U
    (fun x hx => (hf x hx).contMDiffAt (hU.mem_nhds hx)) hC hbound
end wTZ
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.acF
theorem congr_cylinder {epsilon u : ℝ} {B D : abl}
    (hB : acF epsilon u B)
    (hBD : ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w : aiK z, B z v w = D z v w) :
    acF epsilon u D := by
  obtain ⟨hs, b, hb, hbound⟩ := hB
  refine ⟨hs.congr_cylinder hBD, b, hb, ?_⟩
  intro z hz
  rw [← nD.lNm hBD u _ hz]
  exact hbound z hz
end PoincareMT.acF
namespace PoincareMT.d9
variable {M X : Type*} [Qc M] [Qc X]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qe (Qa ℝ (Fin 3)) X]
  [Qf (𝓡 3) ∞ M] [Qf (𝓡 3) ∞ X]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
theorem wSY (N : d9 g)
    (f : Diffeomorph (𝓡 3) (𝓡 3) M X ∞) (hf : ame g h f 1) :
    acF N.epsilon 0 (fun z v w => N.scale⁻¹ ^ 2 *
      oP h (f ∘ N.cO) z v w) := by
  apply N.aj0.close.congr_cylinder
  intro z hz v w
  have hNd := ((N.acz z ⟨mem_univ _, hz⟩).contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp z (f.mdifferentiable (by simp) _) hNd
  congr 1
  simp only [oP, hchain, ContinuousLinearMap.comp_apply, Function.comp_apply]
  simpa only [one_mul] using (hf (N.cO z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z w)).symm
end PoincareMT.d9
end
section
namespace PoincareMT.nD
noncomputable def ebB (C : ℝ) : ℝ :=
  (2 * C) ^ 2 + 4 * C * (2 * C) ^ (1 / 2 : ℝ) +
    8 * C * (2 * C) ^ (3 / 2 : ℝ) +
    (C * C ^ (3 / 2 : ℝ) + 1) * (2 * C) ^ (3 / 2 : ℝ) +
    (C * C ^ 2 + 1) * (2 * C) ^ 2 + 1
theorem pui {C : ℝ} (hC : 0 ≤ C) :
    (2 * C) ^ 2 < ebB C ∧
    4 * C * (2 * C) ^ (1 / 2 : ℝ) < ebB C ∧
    8 * C * (2 * C) ^ (3 / 2 : ℝ) < ebB C ∧
    (C * C ^ (3 / 2 : ℝ) + 1) * (2 * C) ^ (3 / 2 : ℝ) < ebB C ∧
    (C * C ^ 2 + 1) * (2 * C) ^ 2 < ebB C := by
  have h1 : 0 ≤ (2 * C) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 4 * C * (2 * C) ^ (1 / 2 : ℝ) := by positivity
  have h3 : 0 ≤ 8 * C * (2 * C) ^ (3 / 2 : ℝ) := by positivity
  have h4 : 0 ≤ (C * C ^ (3 / 2 : ℝ) + 1) * (2 * C) ^ (3 / 2 : ℝ) := by positivity
  have h5 : 0 ≤ (C * C ^ 2 + 1) * (2 * C) ^ 2 := by positivity
  unfold ebB
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
theorem puj {C : ℝ} (hC : 0 ≤ C) :
    0 < ebB C :=
  (sq_nonneg (2 * C)).trans_lt (pui hC).1
noncomputable def dEq (C beta : ℝ) : ℝ :=
  ebB C + beta⁻¹ + 1
theorem psH {C beta : ℝ} (hC : 0 ≤ C) (aam : 0 < beta) :
    0 < dEq C beta ∧
    ebB C < dEq C beta ∧
    (dEq C beta)⁻¹ < beta := by
  have hB := puj hC
  have hi := inv_pos.mpr aam
  have hK : 0 < dEq C beta := by
    unfold dEq
    positivity
  have hBK : ebB C < dEq C beta := by
    unfold dEq
    linarith
  have hiK : beta⁻¹ < dEq C beta := by
    unfold dEq
    linarith
  refine ⟨hK, hBK, ?_⟩
  simpa only [inv_inv] using (inv_lt_inv₀ hK hi).mpr hiK
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M] [T3Space M]
theorem lOo
    (g : RiemannianMetric n M) (o : M) {r s : ℝ} (hs : 0 < s) (hrs : r < s) :
    closure (g.ball o r) ⊆ g.ball o s := by
  let : Ja M := g.btQ
  have hcl : closure (g.ball o r) ⊆ {x | g.edist o x ≤ ENNReal.ofReal r} := by
    apply closure_minimal
    · intro x hx
      exact (show g.edist o x < ENNReal.ofReal r from hx).le
    · exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  intro x hx
  exact (hcl hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hs).mpr hrs)
theorem wSv
    (g : RiemannianMetric n M) {Y V : Set M} (hY : IsClosed Y) (hYV : Y ⊆ V)
    {o : M} (ho : o ∈ Y) {R : M → ℝ} {mu L r : ℝ}
    (hmu : 0 < mu) (hL : 0 < L) (o8 : 1 < mu * L ^ 2)
    (fq : ∀ x ∈ frontier Y, mu ≤ R x)
    (avZ : ∀ s : ℝ, s < L → g.ball o s ⊆ V)
    (hr : 0 < r) (hbounded : BddAbove (R '' g.ball o r))
    (aiA : sSup (R '' g.ball o r) = r⁻¹ ^ 2) :
    closure (g.ball o r) ⊆ V := by
  by_cases lP : g.ball o r ⊆ Y
  · exact (closure_minimal lP hY).trans hYV
  obtain ⟨z, hz, hzY⟩ := Set.not_subset.mp lP
  obtain ⟨γ, hγ0, hγ1, hγ, _, bKQ⟩ := g.cY5 o z hz
  have hconn : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ.continuousOn
  obtain ⟨w, hw, chA⟩ := hconn.wSw hY
    (mem_image_of_mem γ (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
    (hγ0.symm ▸ ho)
    (mem_image_of_mem γ (show (1 : ℝ) ∈ Icc 0 1 by norm_num))
    (hγ1.symm ▸ hzY)
  have hwball : w ∈ g.ball o r := by
    obtain ⟨t, ht, rfl⟩ := hw
    exact bKQ ht
  have wSx : mu ≤ r⁻¹ ^ 2 := (fq w chA).trans
    ((le_csSup hbounded (mem_image_of_mem R hwball)).trans_eq aiA)
  have ad7 : mu * r ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right wSx (sq_nonneg r)
    have heq : r⁻¹ ^ 2 * r ^ 2 = 1 := by field_simp
    exact h.trans_eq heq
  have hrL : r < L := by
    by_contra hnot
    have hsq : L ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hL.le hr.le).mpr (le_of_not_gt hnot)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hsq hmu.le).trans ad7)) o8
  obtain ⟨s, hrs, hsL⟩ := exists_between hrL
  exact (g.lOo o (hr.trans hrs) hrs).trans (avZ s hsL)
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff BigOperators
universe u
namespace PoincareMT.nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
noncomputable def ir9 (z : e8) : V →L[ℝ] V →L[ℝ] ℝ :=
  let A : V →L[ℝ] E₃ :=
    (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => (q : E₃)) z.1).comp
      (ContinuousLinearMap.fst ℝ E₂ ℝ)
  (2 * (1 - (0 : ℝ))) • ContinuousLinearMap.bilinearComp (σ₁₃' := RingHom.id ℝ)
      (innerSL ℝ : E₃ →L[ℝ] E₃ →L[ℝ] ℝ) A A +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.snd ℝ E₂ ℝ) (ContinuousLinearMap.snd ℝ E₂ ℝ)
theorem lOI (z : e8) (v w : V) :
    ir9 z v w = ada 0 z v w := rfl
private theorem puE (B : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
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
theorem lOJ (z : e8) (v : V) :
    ir9 z v v =
      ∑ i : Fin 3, (![2, 2, 1] i : ℝ) * (![v.1 0, v.1 1, v.2] i : ℝ) ^ 2 := by
  have acN (i j : Fin 3) :
      ir9 z (oK i)
        (oK j) = Matrix.diagonal (![2, 2, 1] : Fin 3 → ℝ) i j := by
    rw [lOI,
      ← jPP (ada 0) z i j]
    change ab6 0 (chartAt E₂ z.1) (chartAt E₂ z.1 z.1, z.2) i j = _
    rw [lOK]
    norm_num
  rw [puE]
  simp [acN, Matrix.diagonal_apply, pow_two, mul_assoc]
end PoincareMT.nD
namespace PoincareMT.d9
open nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem puF {z : e8}
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v : aiK z) :
    |N.scale⁻¹ ^ 2 * oP g N.cO z v v -
        ada 0 z v v| ≤
      N.epsilon * ada 0 z v v := by
  classical
  let L : n6 →L[ℝ] Qa ℝ (Fin 3) := by
    convert! mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z using 1
  let gB : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ := by
    convert! g.inner (N.cO z) using 1
  let B : n6 →L[ℝ] n6 →L[ℝ] ℝ :=
    (N.scale⁻¹ ^ 2) • gB.bilinearComp L L
  let D := ir9 z
  let Bt : abl := fun w a b =>
    N.scale⁻¹ ^ 2 * oP g N.cO w a b
  have hd (i : Fin 3) : 0 < (![2, 2, 1] i : ℝ) := by fin_cases i <;> norm_num
  have hsq : (∑ i : Fin 3, ∑ j : Fin 3,
      (![2, 2, 1] i : ℝ)⁻¹ * (![2, 2, 1] j : ℝ)⁻¹ *
        ((B - D) (oK i) (oK j)) ^ 2) ≤
      N.epsilon ^ 2 := by
    have hzero := wTw Bt z
    change ah1 0 Bt 0 z =
      (∑ i : Fin 3, ∑ j : Fin 3,
        (![2, 2, 1] i : ℝ)⁻¹ * (![2, 2, 1] j : ℝ)⁻¹ *
          ((B - D) (oK i) (oK j)) ^ 2)
        at hzero
    rw [← hzero]
    obtain ⟨_, b, hb, hbound⟩ := N.aj0.close
    exact (dbl (by norm_num : (0 : ℝ) < 1)
      Bt (Nat.zero_le _) z).trans ((hbound z hz).trans hb.le)
  have zL := puG ![2, 2, 1] hd
    (fun i j => (B - D) (oK i) (oK j))
    ![v.1 0, v.1 1, v.2] N.epsilon_pos.le hsq
  rw [← puE, ← lOJ] at zL
  exact zL
theorem gFm {z : e8}
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v : aiK z) :
    (1 / 2 : ℝ) * ada 0 z v v ≤
        N.scale⁻¹ ^ 2 * oP g N.cO z v v ∧
      N.scale⁻¹ ^ 2 * oP g N.cO z v v ≤
        2 * ada 0 z v v := by
  have zL := N.puF hz v
  have hD : 0 ≤ ada 0 z v v := by
    rw [← lOI]
    rw [lOJ]
    apply Finset.sum_nonneg
    intro i _
    have hi : 0 ≤ (![2, 2, 1] i : ℝ) := by fin_cases i <;> norm_num
    exact mul_nonneg hi (sq_nonneg _)
  have cQ := mul_le_mul_of_nonneg_right N.aiJ.le hD
  constructor <;> nlinarith [(abs_le.mp zL).1, (abs_le.mp zL).2]
end PoincareMT.d9
end
section
open scoped Manifold ContDiff Bundle
open Set
namespace PoincareMT.RiemannianMetric
set_option backward.isDefEq.respectTransparency false in
theorem ahF.eTW
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : ahF g J) {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {f : Qa ℝ (Fin n) → M} (hf : Qd (𝓡 n) (𝓡 n) ∞ f U) :
    Qk ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (g p.1).c7 f p.2)
      (J ×ˢ U) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hs := Poincare.Gluing.dOx hg
    (hf.contMDiffAt (hU.mem_nhds hx)) ht
  have hc := ((contMDiffWithinAt_hom_bundle _).mp hs).2
  simp only [dNh
    (n := n) (M := EuclideanSpace ℝ (Fin n)) (fun _ _ => rfl)] at hc
  have hid : Qj 𝓘(ℝ, ℝ × Qa ℝ (Fin n))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (p.1, p.2)) (t, x) :=
    contDiffAt_fst.contMDiffAt.prodMk contDiffAt_snd.contMDiffAt
  have hmaps : MapsTo (fun p : ℝ × Qa ℝ (Fin n) => (p.1, p.2))
      (J ×ˢ U) (J ×ˢ univ) := fun _ hp => ⟨hp.1, mem_univ _⟩
  convert! (hc.comp (t, x) hid.contMDiffWithinAt hmaps).contDiffWithinAt using 1
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT
theorem dEm
    {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g) (x : M) :
    aje g D x = g.cV x (D.gradient D.aF x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let L := innerSL ℝ (D.gradient D.aF x)
  have heq : Set.range (fun v : {v : Qb (𝓡 3) x // g.inner x v v = 1} =>
      |mvfderiv (𝓡 3) D.aF x v.val|) =
      (fun v => ‖L v‖) '' Metric.sphere 0 1 := by
    ext r
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      refine ⟨v, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm]
        change Real.sqrt (g.inner x v v) = 1
        rw [hv, Real.sqrt_one]
      · change ‖g.inner x (D.gradient D.aF x) v‖ = _
        rw [Real.norm_eq_abs, D.aha]
    · rintro ⟨v, hv, rfl⟩
      have hunit : g.inner x v v = 1 := by
        change inner ℝ v v = 1
        rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hv]
        norm_num
      refine ⟨⟨v, hunit⟩, ?_⟩
      change _ = ‖g.inner x (D.gradient D.aF x) v‖
      rw [Real.norm_eq_abs, D.aha]
  change sSup _ = _
  rw [heq, L.sSup_sphere_eq_norm, innerSL_apply_norm]
  rfl
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n m : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin n)) M]
  [Qe (Qa ℝ (Fin m)) N]
  [Qf (𝓡 n) ∞ M] [Qf (𝓡 m) ∞ N] [T3Space M]
theorem wT7
    (g : RiemannianMetric n M) (h : RiemannianMetric m N) (f : M → N)
    (o : M) {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hf : Qd (𝓡 n) (𝓡 m) 1 f (g.ball o (3 * r)))
    (hbound : ∀ z ∈ g.ball o (3 * r), ∀ v : Qb (𝓡 n) z,
      h.cV (f z) (mfderiv (𝓡 n) (𝓡 m) f z v) ≤ C * g.cV z v)
    {x y : M} (hx : x ∈ g.ball o r) (hy : y ∈ g.ball o r) :
    h.edist (f x) (f y) ≤ ENNReal.ofReal C * g.edist x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Ja M := g.btQ
  have hopen : IsOpen (g.ball o (3 * r)) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hxy : g.edist x y < ENNReal.ofReal (2 * r) := by
    calc
      _ ≤ g.edist x o + g.edist o y := Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal r + ENNReal.ofReal r := ENNReal.add_lt_add
        (by
          change g.btQ.edist x o < _
          rw [g.btQ.edist_comm]
          exact hx) hy
      _ = _ := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
  have hdiv : h.edist (f x) (f y) / ENNReal.ofReal C ≤ g.edist x y := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt (lt_min hb hxy)
    have bKQ : MapsTo γ (Icc (0 : ℝ) 1) (g.ball o (3 * r)) := by
      intro u hu
      have hd := g.crT hγ hu
      rw [hγ0] at hd
      have hxu := hd.trans_lt (hlen.trans_le (min_le_right _ _))
      calc
        g.edist o (γ u) ≤ g.edist o x + g.edist x (γ u) :=
          Manifold.riemannianEDist_triangle
        _ < ENNReal.ofReal r + ENNReal.ofReal (2 * r) := ENNReal.add_lt_add hx hxu
        _ = ENNReal.ofReal (3 * r) := by
          rw [← ENNReal.ofReal_add hr.le (by positivity)]; congr 1; ring
    have hη : Qd (𝓘(ℝ, ℝ)) (𝓡 m) 1 (f ∘ γ) (Icc (0 : ℝ) 1) :=
      hf.comp hγ bKQ
    have uj : h.pathELength (f ∘ γ) 0 1 ≤ ENNReal.ofReal C * g.pathELength γ 0 1 := by
      apply h.irY g (f ∘ γ) γ 0 1 hC.le
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
      have hfd := ((hf (γ u) (bKQ hu')).contMDiffAt
        (hopen.mem_nhds (bKQ hu'))).mdifferentiableAt (by simp)
      have hγd := ((hγ u hu').contMDiffAt
        (Icc_mem_nhds hu.1 hu.2)).mdifferentiableAt (by simp)
      rw [mfderiv_comp_apply u hfd hγd (1 : ℝ)]
      exact hbound (γ u) (bKQ hu') _
    have hdist : h.edist (f x) (f y) ≤ h.pathELength (f ∘ γ) 0 1 := by
      simpa only [Function.comp_apply, hγ0, hγ1] using
        h.crT hη (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top).mpr
    exact (hdist.trans uj).trans (by
      rw [mul_comm b]
      exact mul_le_mul' le_rfl (hlen.le.trans (min_le_left _ _)))
  simpa only [mul_comm] using (ENNReal.div_le_iff
    (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top).mp hdiv
theorem wR0
    (g : RiemannianMetric n M) (h : RiemannianMetric m N) (f : M → N)
    {U : Set M} (hU : IsOpen U) (hf : Qd (𝓡 n) (𝓡 m) 1 f U)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ z ∈ U, ∀ v : Qb (𝓡 n) z,
      h.cV (f z) (mfderiv (𝓡 n) (𝓡 m) f z v) ≤ C * g.cV z v)
    {x : M} (hx : x ∈ U) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ y ∈ V, ∀ z ∈ V, h.edist (f y) (f z) ≤ ENNReal.ofReal C * g.edist y z := by
  let : Ja M := g.btQ
  obtain ⟨ε, hε, hεU⟩ := EMetric.mem_nhds_iff.mp (hU.mem_nhds hx)
  obtain ⟨d, _, hd, hdε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have akF : 0 < d := ENNReal.ofReal_pos.mp hd
  have hr : 0 < d / 3 := div_pos akF (by norm_num)
  have abo : g.ball x (3 * (d / 3)) ⊆ U := by
    intro y hy
    apply hεU
    change g.btQ.edist y x < ε
    rw [g.btQ.edist_comm]
    have heq : 3 * (d / 3) = d := by ring
    have hy' : g.edist x y < ENNReal.ofReal d := by
      rw [heq] at hy
      exact hy
    exact hy'.trans hdε
  have cQ : g.ball x (d / 3) ⊆ g.ball x (3 * (d / 3)) := by
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  refine ⟨g.ball x (d / 3),
    isOpen_lt (continuous_const.edist continuous_id) continuous_const, ?_,
    cQ.trans abo, ?_⟩
  · change g.btQ.edist x x < ENNReal.ofReal (d / 3)
    rw [g.btQ.edist_self]
    exact ENNReal.ofReal_pos.mpr hr
  · intro y hy z hz
    exact g.wT7 h f x hr hC
      (hf.mono abo) (fun w hw => hbound w (abo hw)) hy hz
end PoincareMT.RiemannianMetric
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (bri)
end PoincareMT.Proofs.M09
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (btR)
end PoincareMT.Proofs.M09
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (ebu)
end PoincareMT.Proofs.M09
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (fVd)
end PoincareMT.Proofs.M09
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (gFw)
end PoincareMT.Proofs.M09
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aRl
variable {M N : Type u} [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qe (Qa ℝ (Fin 3)) N]
  {kind : bkU} {p : akp}
noncomputable def transport
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞)
    (K : aRl kind p e.source) :
    aRl kind p e.target where
  model := K.model
  az6 := K.az6
  aEV := K.aEV
  aKT := K.aKT
  aXi := K.aXi
  aZO := K.aZO
  forward := K.forward ∘ e.symm
  inverse := e ∘ K.inverse
  auh := fun y => e.toPartialEquiv.map_source (K.auh y)
  tA := by
    intro x hx
    exact (congrArg (fun y => e y)
      (K.tA _ (e.toPartialEquiv.map_target hx))).trans
      (e.toPartialEquiv.right_inv hx)
  z7 := by
    intro y
    exact (congrArg K.forward (e.toPartialEquiv.left_inv (K.auh y))).trans
      (K.z7 y)
  aa6 := by
    let : Qc K.model := K.az6
    let : Qe (Qa ℝ (Fin 3)) K.model := K.aEV
    let : Qf (𝓡 3) ∞ K.model := K.aKT
    exact K.aa6.comp e.contMDiffOn_invFun
      (fun _ hx => e.toPartialEquiv.map_target hx)
  yF := by
    let : Qc K.model := K.az6
    let : Qe (Qa ℝ (Fin 3)) K.model := K.aEV
    let : Qf (𝓡 3) ∞ K.model := K.aKT
    exact e.contMDiffOn_toFun.comp K.yF (fun y _ => K.auh y)
end PoincareMT.aRl
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g g' : RiemannianMetric 3 M}
noncomputable def iro (h : g = g') (N : d9 g) : d9 g' :=
  h ▸ N
theorem psc (h : g = g') (N : d9 g) :
    (N.iro h).epsilon = N.epsilon ∧
    (N.iro h).center = N.center ∧
    (N.iro h).cO = N.cO := by
  subst g'
  exact ⟨rfl, rfl, rfl⟩
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
universe u
structure aCh
    {E F ι : Type*} [Qg E] [Qi ℝ E]
    [Qg F] [Qi ℝ F]
    (fseq : ι → E → F) (f : E → F) (l : Filter ι) (U : Set E) : Prop where
  isOpen : IsOpen U
  smooth : Qk ℝ ∞ f U
  bMy : ∀ K : Set E, Qu K → K ⊆ U →
    ∀ᶠ i in l, ∀ x ∈ K, Qt ℝ ∞ (fseq i) x
  aX1 : ∀ (j : ℕ) (K : Set E), Qu K → K ⊆ U →
    Jf (fun i => iteratedFDeriv ℝ j (fseq i)) (iteratedFDeriv ℝ j f) l K
namespace aCh
variable {E F G ι : Type*} [Qg E] [Qi ℝ E]
  [Qg F] [Qi ℝ F]
  [Qg G] [Qi ℝ G]
  {l : Filter ι} {U : Set E} {fseq : ι → E → F} {f : E → F}
theorem fln (h : aCh fseq f l U)
    {K : Set E} (hK : Qu K) (hKU : K ⊆ U) : Jf fseq f l K :=
  lLj (h.aX1 0 K hK hKU)
theorem mono (h : aCh fseq f l U)
    {V : Set E} (hV : IsOpen V) (hVU : V ⊆ U) :
    aCh fseq f l V where
  isOpen := hV
  smooth := h.smooth.mono hVU
  bMy K hK hKV := h.bMy K hK (hKV.trans hVU)
  aX1 j K hK hKV := h.aX1 j K hK (hKV.trans hVU)
theorem congr (h : aCh fseq f l U)
    {aa1 : ι → E → F} {g : E → F}
    (hseq : ∀ i, EqOn (aa1 i) (fseq i) U) (oq : EqOn g f U) :
    aCh aa1 g l U where
  isOpen := h.isOpen
  smooth := h.smooth.congr oq
  bMy K hK hKU := by
    filter_upwards [h.bMy K hK hKU] with i hi
    intro x hx
    exact (hi x hx).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds (hKU hx)) (hseq i))
  aX1 j K hK hKU := by
    apply ((h.aX1 j K hK hKU).congr ?_).congr_right ?_
    · refine Eventually.of_forall fun i x hx => ?_
      have heq := Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds (hKU hx)) (hseq i)
      exact (heq.iteratedFDeriv ℝ j).self_of_nhds.symm
    · intro x hx
      have heq := Filter.eventuallyEq_of_mem (h.isOpen.mem_nhds (hKU hx)) oq
      exact (heq.iteratedFDeriv ℝ j).self_of_nhds.symm
theorem fderiv (h : aCh fseq f l U) :
    aCh (fun i => _root_.fderiv ℝ (fseq i)) (_root_.fderiv ℝ f) l U where
  isOpen := h.isOpen
  smooth := h.smooth.fderiv_of_isOpen h.isOpen (by simp)
  bMy K hK hKU := (h.bMy K hK hKU).mono
    fun i hi x hx => (hi x hx).fderiv_right (m := ∞) (by simp)
  aX1 j K hK hKU := lLl (h.aX1 (j + 1) K hK hKU)
theorem prodMk (hf : aCh fseq f l U)
    {aa1 : ι → E → G} {g : E → G} (hg : aCh aa1 g l U) :
    aCh (fun i x => (fseq i x, aa1 i x)) (fun x => (f x, g x)) l U where
  isOpen := hf.isOpen
  smooth := hf.smooth.prodMk hg.smooth
  bMy K hK hKU := by
    filter_upwards [hf.bMy K hK hKU, hg.bMy K hK hKU] with i hi hgi
    exact fun x hx => (hi x hx).prodMk (hgi x hx)
  aX1 j K hK hKU := poT j
    (fun x hx => hf.smooth.contDiffAt (hf.isOpen.mem_nhds (hKU hx)))
    (fun x hx => hg.smooth.contDiffAt (hg.isOpen.mem_nhds (hKU hx)))
    (hf.bMy K hK hKU) (hg.bMy K hK hKU)
    (hf.aX1 j K hK hKU) (hg.aX1 j K hK hKU)
theorem constant (hU : IsOpen U) (hf : Qk ℝ ∞ f U) :
    aCh (fun _ : ι => f) f l U where
  isOpen := hU
  smooth := hf
  bMy K _ hKU := Eventually.of_forall
    (fun _ x hx => hf.contDiffAt (hU.mem_nhds (hKU hx)))
  aX1 _ _ _ _ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro epsilon hepsilon
    exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hepsilon
theorem wGQ {a : ι → F} {b : F} (hab : Tendsto a l (𝓝 b)) (hU : IsOpen U) :
    aCh (fun i => fun _ : E => a i) (fun _ => b) l U where
  isOpen := hU
  smooth := contDiffOn_const
  bMy _ _ _ := Eventually.of_forall fun _ _ _ => contDiffAt_const
  aX1 j K _ _ := by
    cases j with
    | zero =>
      have hc := (continuousMultilinearCurryFin0 ℝ E F).symm.isometry.uniformContinuous
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
        hc.comp_tendstoUniformlyOn (hab.tendstoUniformlyOn_const K)
    | succ j =>
      simp only [iteratedFDeriv_succ_const]
      exact tendsto_const_nhds.tendstoUniformlyOn_const K
theorem comp_continuousLinearMap (h : aCh fseq f l U)
    (L : G →L[ℝ] E) :
    aCh (fun i => fseq i ∘ L) (f ∘ L) l (L ⁻¹' U) where
  isOpen := h.isOpen.preimage L.continuous
  smooth := h.smooth.comp_continuousLinearMap L
  bMy K hK hKU := by
    filter_upwards [h.bMy (L '' K) (hK.image L.continuous)
      (image_subset_iff.mpr hKU)] with i hi
    exact fun x hx => (hi (L x) (mem_image_of_mem L hx)).comp x L.contDiff.contDiffAt
  aX1 j K hK hKU := by
    have hconv := ((h.aX1 j (L '' K) (hK.image L.continuous)
      (image_subset_iff.mpr hKU)).comp L).mono (subset_preimage_image L K)
    have yA := (ContinuousMultilinearMap.compContinuousLinearMapL
      (F := F) (fun _ : Fin j => L)).uniformContinuous.comp_tendstoUniformlyOn hconv
    apply (yA.congr ?_).congr_right ?_
    · filter_upwards [h.bMy (L '' K) (hK.image L.continuous)
        (image_subset_iff.mpr hKU)] with i hi
      intro x hx
      exact (Poincare.Analysis.Calculus.dyJ L
        (hi (L x) (mem_image_of_mem L hx)) j).symm
    · intro x hx
      exact (Poincare.Analysis.Calculus.dyJ L
        (h.smooth.contDiffAt (h.isOpen.mem_nhds (hKU hx))) j).symm
end aCh
theorem aCh.ev6
    {E F G : Type u} [Qg E] [Qi ℝ E] [FiniteDimensional ℝ E]
    [Qg F] [Qi ℝ F] [FiniteDimensional ℝ F]
    [Qg G] [Qi ℝ G]
    {ι : Type*} {l : Filter ι} {U : Set E} {V : Set F}
    {fseq : ι → E → F} {f : E → F} {g : F → G}
    (h : aCh fseq f l U)
    (hV : IsOpen V) (hg : Qk ℝ ∞ g V) (hfV : MapsTo f U V) :
    aCh (fun i => g ∘ fseq i) (g ∘ f) l U where
  isOpen := h.isOpen
  smooth := hg.comp h.smooth hfV
  bMy K hK hKU := by
    have aSS := (h.fln hK hKU).lLm
      (hK.image_of_continuousOn (h.smooth.continuousOn.mono hKU)) hV (fun x hx => hfV (hKU hx))
    filter_upwards [h.bMy K hK hKU, aSS] with i hi him
    exact fun x hx => (hg.contDiffAt (hV.mem_nhds (him hx))).comp x (hi x hx)
  aX1 j K hK hKU := wGy j hK hV
    (fun x hx => h.smooth.contDiffAt (h.isOpen.mem_nhds (hKU hx))) hg
    (fun x hx => hfV (hKU hx)) (h.bMy K hK hKU)
    (fun m _ => h.aX1 m K hK hKU)
theorem Filter.Tendsto.wGR
    {E F : Type u} [Qg E] [Qi ℝ E] [FiniteDimensional ℝ E]
    [Qg F] [Qi ℝ F] [FiniteDimensional ℝ F]
    {ι : Type*} {l : Filter ι} {chu : ι → E →L[ℝ] F} {L : E →L[ℝ] F}
    (h : Tendsto chu l (𝓝 L)) :
    aCh (fun i x => chu i x) (fun x => L x) l univ := by
  have hc : aCh (fun i => fun _ : E => chu i)
      (fun _ => L) l univ :=
    aCh.wGQ h isOpen_univ
  have hi : aCh (fun _ : ι => (id : E → E)) id l univ :=
    aCh.constant isOpen_univ contDiff_id.contDiffOn
  have heval : ContDiff ℝ ∞ (fun z : (E →L[ℝ] F) × E => z.1 z.2) :=
    contDiff_fst.clm_apply contDiff_snd
  exact (hc.prodMk hi).ev6 isOpen_univ heval.contDiffOn (fun _ _ => mem_univ _)
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem bdY {J : Set ℝ}
    (F : bY n M J) {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qd (𝓡 n) (𝓡 n) ∞ e U) :
    Qk ℝ ∞ (fun z : ℝ × Qa ℝ (Fin n) =>
      (F.metric z.1).c7 e z.2) (J ×ˢ U) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hs := Poincare.Gluing.dOx F.smooth
    (he.contMDiffAt (hU.mem_nhds hx)) ht
  have hc := ((contMDiffWithinAt_hom_bundle _).mp hs).2
  simp only [RiemannianMetric.dNh
    (n := n) (M := EuclideanSpace ℝ (Fin n)) (fun _ _ => rfl)] at hc
  have hid : Qj 𝓘(ℝ, ℝ × Qa ℝ (Fin n))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (p.1, p.2)) (t, x) :=
    contDiffAt_fst.contMDiffAt.prodMk contDiffAt_snd.contMDiffAt
  have hmap : MapsTo (fun p : ℝ × Qa ℝ (Fin n) => (p.1, p.2))
      (J ×ˢ U) (J ×ˢ univ) := fun _ hp => ⟨hp.1, mem_univ _⟩
  convert! (hc.comp (t, x) hid.contMDiffWithinAt hmap).contDiffWithinAt using 1
theorem lMp {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b)) {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qd (𝓡 n) (𝓡 n) ∞ e U) (m : ℕ) :
    Qm (fun z : ℝ × Qa ℝ (Fin n) =>
      iteratedFDeriv ℝ m ((F.metric z.1).c7 e) z.2) (Icc a b ×ˢ U) :=
  (cSA (bdY F hU he)
    (uniqueDiffOn_Icc hab) hU m).continuousOn
theorem fUW {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b)) {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qd (𝓡 n) (𝓡 n) ∞ e U)
    (m : ℕ) {x : Qa ℝ (Fin n)} (hx : x ∈ U) :
    Qk ℝ ∞ (fun t => iteratedFDeriv ℝ m ((F.metric t).c7 e) x)
      (Icc a b) :=
  wGG (bdY F hU he)
    (uniqueDiffOn_Icc hab) hU m hx
end PoincareMT.rH
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {γ : ℝ → M} {s : ℝ}
omit [Qf (𝓡 n) ∞ M] in
theorem meV {f : M → ℝ}
    (hf : Qh (𝓡 n) (𝓘(ℝ, ℝ)) f (γ s))
    (hγ : Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ s) :
    Qp (f ∘ γ) (mvfderiv (𝓡 n) f (γ s) (jV γ s)) s := by
  apply (hf.comp s hγ).differentiableAt.hasDerivAt.congr_deriv
  change (fderiv ℝ (f ∘ γ) s) 1 = _
  rw [← mfderiv_eq_fderiv, mfderiv_comp s hf hγ]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem iC0 (g : RiemannianMetric n M)
    (hγ : Qo (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ) :
    Qw (fun t ↦ g.cV (γ t) (jV γ t)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  have adi : Qw
      (fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : Ql (𝓘(ℝ, ℝ)) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph (𝓘(ℝ, ℝ))).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hv : Qw (fun t ↦
      (⟨γ t, jV γ t⟩ : Ql (𝓡 n) M)) :=
    (hγ.continuous_tangentMap le_rfl).comp adi
  exact Real.continuous_sqrt.comp (hv.inner_bundle hv)
set_option backward.isDefEq.respectTransparency false in
theorem meW (g : RiemannianMetric n M)
    (hγ : Qo (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ) {a b : ℝ} (hab : a ≤ b) :
    g.pathELength γ a b =
      ENNReal.ofReal (∫ t in a..b, g.cV (γ t) (jV γ t)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have oM := iC0 g hγ
  have hi := oM.continuousOn.integrableOn_compact
    (μ := volume) (K := Set.Icc a b) isCompact_Icc
  delta RiemannianMetric.pathELength
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    (fun _ ↦ Real.sqrt_nonneg _))]
  apply lintegral_congr
  intro t
  rw [← ofReal_norm]
  congr 1
end PoincareMT.ahq.Measure
end
section
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace PoincareMT.ahq
def gLp (p : Qa ℝ (Fin 2)) (r t : ℝ) :
    Set (Qa ℝ (Fin 3)) :=
  {x | x 0 ∈ Ioo (p 0 - r / 2) (p 0 + r / 2) ∧
    x 1 ∈ Ioo (p 1 - r / 2) (p 1 + r / 2) ∧ x 2 ∈ Ioo 0 t}
theorem yKI (p : Qa ℝ (Fin 2)) (r t : ℝ) :
    IsOpen (gLp p r t) := by
  exact (isOpen_Ioo.preimage (by fun_prop : Continuous
    (fun x : Qa ℝ (Fin 3) => x 0))).inter
      ((isOpen_Ioo.preimage (by fun_prop : Continuous
        (fun x : Qa ℝ (Fin 3) => x 1))).inter
          (isOpen_Ioo.preimage (by fun_prop : Continuous
            (fun x : Qa ℝ (Fin 3) => x 2))))
theorem yKJ (p : Qa ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    volume (gLp p r t) = ENNReal.ofReal (r ^ 2 * t) := by
  let a : Fin 3 → ℝ := ![p 0 - r / 2, p 1 - r / 2, 0]
  let b : Fin 3 → ℝ := ![p 0 + r / 2, p 1 + r / 2, t]
  have hset : gLp p r t =
      {x : Qa ℝ (Fin 3) | ∀ i, x i ∈ Ioo (a i) (b i)} := by
    ext x
    simp [gLp, a, b, Fin.forall_fin_succ]
  rw [hset, EuclideanSpace.yJ1]
  have h0 : b 0 - a 0 = r := by dsimp [a, b]; ring
  have h1 : b 1 - a 1 = r := by dsimp [a, b]; ring
  have h2 : b 2 - a 2 = t := by simp [a, b]
  rw [Fin.prod_univ_three, h0, h1, h2, ← ENNReal.ofReal_mul hr,
    ← ENNReal.ofReal_mul (mul_nonneg hr hr)]
  congr 1
  ring
theorem yKK (p : Qa ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    gLp p r t ⊆ wP ⁻¹'
      (Metric.ball p r ×ˢ Ioo 0 t) := by
  intro x hx
  rcases hx with ⟨h0, h1, h2⟩
  have hsq0 : (x 0 - p 0) ^ 2 < (r / 2) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr h0.1) (sub_pos.mpr h0.2)]
  have nSg : (x 1 - p 1) ^ 2 < (r / 2) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr h1.1) (sub_pos.mpr h1.2)]
  have hnorm : ‖(wP x).1 - p‖ ^ 2 =
      (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, iCX]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg ((wP x).1 - p)]
  · simpa only [iCX] using h2
end PoincareMT.ahq
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [PreconnectedSpace M]
@[reducible] def toMetricSpace (g : RiemannianMetric n M) : MetricSpace M := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Je M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  exact EMetricSpace.toMetricSpace g.edist_ne_top
@[simp] theorem toMetricSpace_dist (g : RiemannianMetric n M) (x y : M) :
    @dist M g.toMetricSpace.toPseudoMetricSpace.toDist x y = (g.edist x y).toReal := rfl
@[simp] theorem toMetricSpace_edist (g : RiemannianMetric n M) (x y : M) :
    @EDist.edist M g.toMetricSpace.toPseudoMetricSpace.toEDist x y = g.edist x y := rfl
theorem joq (g : RiemannianMetric n M)
    (hcomplete : mC g) :
    letI := g.toMetricSpace
    Ji M := hcomplete
theorem toMetricSpace_ball (g : RiemannianMetric n M) (p : M) (r : ℝ) :
    letI := g.toMetricSpace
    Metric.ball p r = g.ball p r := by
  let := g.toMetricSpace
  ext q
  rw [Metric.mem_ball, dist_comm, toMetricSpace_dist]
  change (g.edist p q).toReal < r ↔ g.edist p q < ENNReal.ofReal r
  rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (g.edist_ne_top p q)]
theorem toMetricSpace_closedBall (g : RiemannianMetric n M) (p : M)
    {r : ℝ} (hr : 0 ≤ r) :
    letI := g.toMetricSpace
    Metric.closedBall p r = {q | g.edist p q ≤ ENNReal.ofReal r} := by
  let := g.toMetricSpace
  ext q
  rw [Metric.mem_closedBall, dist_comm, toMetricSpace_dist]
  change (g.edist p q).toReal ≤ r ↔ g.edist p q ≤ ENNReal.ofReal r
  rw [← ENNReal.ofReal_le_ofReal_iff hr,
    ENNReal.ofReal_toReal (g.edist_ne_top p q)]
theorem a0j (g : RiemannianMetric n M)
    (hcomplete : mC g) :
    letI := g.toMetricSpace
    ProperSpace M := by
  let := g.toMetricSpace
  constructor
  intro p r
  by_cases hr : 0 ≤ r
  · rw [g.toMetricSpace_closedBall p hr]
    exact g.aEl hcomplete p r
  · rw [Metric.closedBall_eq_empty.mpr (lt_of_not_ge hr)]
    exact isCompact_empty
theorem hN5 (g : RiemannianMetric n M)
    (x y : M) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    letI := g.toMetricSpace
    r < dist x y → ∃ z, dist x z = r ∧ dist z y < dist x y - r + ε := by
  let := g.toMetricSpace
  intro hry
  obtain ⟨z, hz, _, hzy⟩ :=
    g.g93 x y (g.edist_ne_top x y) hr hε hry
  refine ⟨z, ?_, hzy⟩
  rw [toMetricSpace_dist, hz, ENNReal.toReal_ofReal hr.le]
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem nQY (D : aO g) {f h : M → ℝ} {x : M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (hh : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ h x)
    (u v : Qb (𝓡 n) x) :
    D.k8 (fun y => f y * h y) x u v =
      f x * D.k8 h x u v + h x * D.k8 f x u v +
      mvfderiv (𝓡 n) f x u * mvfderiv (𝓡 n) h x v +
      mvfderiv (𝓡 n) h x u * mvfderiv (𝓡 n) f x v := by
  have hfx := hf.mdifferentiableAt (by simp)
  have hhx := hh.mdifferentiableAt (by simp)
  have hgf := (D.aH7 hf).mdifferentiableAt (by simp)
  have hgh := (D.aH7 hh).mdifferentiableAt (by simp)
  have hfh : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => f y * h y) x := hf.smul hh
  have hfn := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
  have hhn := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hh.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
  have heq : D.gradient (fun y => f y * h y) =ᶠ[𝓝 x]
      f • D.gradient h + h • D.gradient f := by
    filter_upwards [hfn, hhn] with y hfy hhy
    exact D.biq (hfy.mdifferentiableAt (by simp))
      (hhy.mdifferentiableAt (by simp))
  have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((D.aH7 hfh).mdifferentiableAt (by simp))
    (mdifferentiableAt_add_section (hfx.smul_section hgh) (hhx.smul_section hgf))
    (by simp) heq
  rw [D.aHf hfh,
    D.aHf hf,
    D.aHf hh, congrArg (fun L => L u) hc,
    D.connection.isCovariantDerivativeOn.add (hfx.smul_section hgh)
      (hhx.smul_section hgf),
    D.connection.isCovariantDerivativeOn.leibniz hgh hfx,
    D.connection.isCovariantDerivativeOn.leibniz hgf hhx]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul, D.aha]
  ring
theorem e82 (D : aO g) {f : M → ℝ} {x : M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) (c : ℝ)
    (u v : Qb (𝓡 n) x) :
    D.k8 (fun y => c + f y) x u v = D.k8 f x u v := by
  have iJ := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hf.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞))
  have hd : ∀ᶠ y in 𝓝 x,
      mvfderiv (𝓡 n) (fun z => c + f z) y = mvfderiv (𝓡 n) f y := by
    filter_upwards [iJ] with y hy
    rw [mvfderiv_fun_add mdifferentiableAt_const (hy.mdifferentiableAt (by simp)),
      mvfderiv_const, zero_add]
  unfold k8 axg
  have heq : (fun y => mvfderiv (𝓡 n) (fun z => c + f z) y
      (FiberBundle.extend (Qa ℝ (Fin n)) v y)) =ᶠ[𝓝 x]
      (fun y => mvfderiv (𝓡 n) f y
        (FiberBundle.extend (Qa ℝ (Fin n)) v y)) := by
    filter_upwards [hd] with y hy
    rw [hy]
  rw [Poincare.aMc heq, hd.self_of_nhds]
end PoincareMT.aO
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
namespace PoincareMT.RiemannianMetric
set_option backward.isDefEq.respectTransparency false in
theorem kT8
    {n : ℕ} {M : Type*} [Qc M]
    [Qr M] [Qx M] [T3Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M) {K : ℝ≥0} (hK : 1 < K) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      g.e6 (g.ball p r) ≤ (K : ℝ≥0∞) ^ (2 * n) *
        volume (Metric.ball (0 : Qa ℝ (Fin n)) r) ∧
      volume (Metric.ball (0 : Qa ℝ (Fin n)) r) ≤
        (K : ℝ≥0∞) ^ (2 * n) * g.e6 (g.ball p r) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Je M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let E := Qa ℝ (Fin n)
  let e : Qs E M := (chartAt E p).symm
  let x : E := (chartAt E p) p
  have hx : x ∈ e.source := (chartAt E p).map_source (mem_chart_source E p)
  have hex : e x = p := (chartAt E p).left_inv (mem_chart_source E p)
  have he : Qd (𝓡 n) (𝓡 n) ∞ e e.source := by
    simpa [e, E, extChartAt, OpenPartialHomeomorph.extend_coe_symm,
      OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm] using
      (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p)
  have hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target := by
    simpa [e, E, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_source] using
      (contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := p))
  have bZS : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  obtain ⟨A, hA, _⟩ := g.dlk (bZS.mfderiv_injective hx)
  obtain ⟨U, hU, hxU, hUe, hcomp⟩ :=
    g.fb5 e he hei hx A hK
      (g.eKt
        (he.contMDiffAt (e.open_source.mem_nhds hx)) A hA hK)
  have hKpos : 0 < (K : ℝ) := lt_trans zero_lt_one hK
  have obw : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hKpos.ne'
  have aeZU : 1 < (K : ℝ) := hK
  have hV : e '' U ∈ 𝓝 p := by
    rw [← hex]
    exact e.image_mem_nhds hx (hU.mem_nhds hxU)
  obtain ⟨ε, hε, hεV⟩ := EMetric.mem_nhds_iff.mp hV
  have hAU : A.symm ⁻¹' U ∈ 𝓝 (A x) := by
    apply A.symm.continuous.continuousAt.preimage_mem_nhds
    simpa only [A.symm_apply_apply] using hU.mem_nhds hxU
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hAU
  have kUS : ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal r < ε :=
    (ENNReal.continuous_ofReal.continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))).filter_mono nhdsWithin_le_nhds
  have eKH : ∀ᶠ r : ℝ in 𝓝[>] 0, (K : ℝ) * r < δ :=
    ((continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))).filter_mono nhdsWithin_le_nhds
  filter_upwards [kUS, eKH, self_mem_nhdsWithin] with r hrM hrE hr
  have hrpos : 0 < r := hr
  have eKJ : g.ball p r ⊆ e '' U := by
    intro y hy
    apply hεV
    change g.edist y p < ε
    have h := (show g.edist p y < ENNReal.ofReal r from hy).trans hrM
    simpa only [edist, Manifold.riemannianEDist_comm] using h
  have hKr : 0 < (K : ℝ) * r := mul_pos hKpos hrpos
  have abo : ∀ y ∈ Metric.ball (A x) ((K : ℝ) * r), A.symm y ∈ U := by
    intro y hy
    exact hδU (Metric.ball_subset_ball hrE.le hy)
  let f : E → M := e ∘ A.symm
  let ψ : M → E := A ∘ e.symm
  have tuX : Qz K f (Metric.ball (A x) ((K : ℝ) * r)) := by
    intro z hz w hw
    change g.edist (f z) (f w) ≤ (K : ℝ≥0∞) * EDist.edist z w
    simpa only [f, Function.comp_apply, A.apply_symm_apply, edist] using
      (hcomp (A.symm z) (abo z hz) (A.symm w) (abo w hw)).1
  have tuY : Qz K ψ (g.ball p r) := by
    intro y hy z hz
    change EDist.edist (ψ y) (ψ z) ≤ (K : ℝ≥0∞) * g.edist y z
    obtain ⟨v, hv, rfl⟩ := eKJ hy
    obtain ⟨w, hw, rfl⟩ := eKJ hz
    simpa only [ψ, Function.comp_apply, e.left_inv (hUe hv), e.left_inv (hUe hw),
      edist] using
      (hcomp v hv w hw).2
  have hcover : g.ball p r ⊆ f '' Metric.ball (A x) ((K : ℝ) * r) := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := eKJ hy
    refine ⟨A v, ?_, by simp [f]⟩
    apply edist_lt_ofReal.mp
    calc
      EDist.edist (A v) (A x) ≤ (K : ℝ≥0∞) * g.edist (e v) (e x) :=
        (hcomp v hv x hxU).2
      _ < (K : ℝ≥0∞) * ENNReal.ofReal r := by
        apply ENNReal.mul_lt_mul_right obw ENNReal.coe_ne_top
        simpa only [hex, edist, Manifold.riemannianEDist_comm] using
          (show g.edist p (e v) < ENNReal.ofReal r from hy)
      _ = ENNReal.ofReal ((K : ℝ) * r) := by
        rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have obx : r / (K : ℝ) ≤ (K : ℝ) * r := by
    apply (div_le_iff₀ hKpos).mpr
    nlinarith [mul_nonneg hrpos.le (sq_nonneg ((K : ℝ) - 1))]
  have asK : Metric.ball (A x) (r / (K : ℝ)) ⊆ ψ '' g.ball p r := by
    intro z hz
    have hzU : A.symm z ∈ U := abo z (Metric.ball_subset_ball obx hz)
    refine ⟨f z, ?_, ?_⟩
    · change g.edist p (e (A.symm z)) < ENNReal.ofReal r
      rw [← hex]
      calc
        g.edist (e x) (e (A.symm z)) ≤
            (K : ℝ≥0∞) * EDist.edist (A x) z := by
          simpa only [A.apply_symm_apply] using (hcomp x hxU (A.symm z) hzU).1
        _ < (K : ℝ≥0∞) * ENNReal.ofReal (r / (K : ℝ)) := by
          apply ENNReal.mul_lt_mul_right obw ENNReal.coe_ne_top
          exact edist_lt_ofReal.mpr (by simpa only [dist_comm] using
            (show                        dist z (A x) < r / (K : ℝ) from hz))
        _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
            mul_div_cancel₀ r hKpos.ne']
    · simp only [ψ, f, Function.comp_apply, e.left_inv (hUe hzU), A.apply_symm_apply]
  have j4 : g.e6 (g.ball p r) ≤
      (K : ℝ≥0∞) ^ n * volume (Metric.ball (A x) ((K : ℝ) * r)) := by
    change Measure.euclideanHausdorffMeasure n (g.ball p r) ≤ _
    apply (measure_mono hcover).trans
    simpa only [E, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
      Poincare.dx2.eJb tuX n
  have jG : volume (Metric.ball (A x) (r / (K : ℝ))) ≤
      (K : ℝ≥0∞) ^ n * g.e6 (g.ball p r) := by
    change _ ≤ (K : ℝ≥0∞) ^ n * Measure.euclideanHausdorffMeasure n (g.ball p r)
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact (measure_mono asK).trans
      (Poincare.dx2.eJb tuY n)
  have jg (s : ℝ) : volume (Metric.ball (A x) ((K : ℝ) * s)) =
      (K : ℝ≥0∞) ^ n * volume (Metric.ball (0 : E) s) := by
    simpa only [E, finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_pow K.coe_nonneg,
      ENNReal.ofReal_coe_nnreal] using
      Measure.addHaar_ball_mul_of_pos (volume : Measure E) (A x) hKpos s
  constructor
  · rw [jg, ← mul_assoc, ← pow_add, ← two_mul] at j4
    exact j4
  · have abK := mul_le_mul_of_nonneg_left jG (show 0 ≤ (K : ℝ≥0∞) ^ n from zero_le)
    rw [Measure.addHaar_ball_center (volume : Measure E) (A x)] at abK
    have heq : (K : ℝ≥0∞) ^ n * volume (Metric.ball (0 : E) (r / (K : ℝ))) =
        volume (Metric.ball (0 : E) r) := by
      rw [← jg, mul_div_cancel₀ r hKpos.ne',
        Measure.addHaar_ball_center (volume : Measure E) (A x)]
    rwa [heq, ← mul_assoc, ← pow_add, ← two_mul] at abK
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace PoincareMT.RiemannianMetric
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qr M] [Qx M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private theorem tv7
    (g : RiemannianMetric n M)
    (e : Qs (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {f : Qa ℝ (Fin n) → M}
    {s : Set (Qa ℝ (Fin n))} (hs : Jj s)
    (hf : ∀ x ∈ s, Qh (𝓡 n) (𝓡 n) f x)
    (hinj : InjOn f s) (hfs : f '' s ⊆ e.target) :
    g.e6 (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (g.zR f x) := by
  let F : Qa ℝ (Fin n) → Qa ℝ (Fin n) := e.symm ∘ f
  have hFx (x) (hx : x ∈ s) : F x ∈ e.source :=
    e.map_target (hfs ⟨x, hx, rfl⟩)
  have hFd (x) (hx : x ∈ s) : Qv ℝ F x := by
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((hei.contMDiffAt (e.open_target.mem_nhds (hfs ⟨x, hx, rfl⟩))).mdifferentiableAt
        (by simp)).comp x (hf x hx))
  have hFi : InjOn F s := by
    intro x hx y hy hxy
    apply hinj hx hy
    exact e.symm.injOn (hfs ⟨x, hx, rfl⟩) (hfs ⟨y, hy, rfl⟩) hxy
  have hFm : Jj (F '' s) :=
    hs.image_of_continuousOn_injOn (fun x hx => (hFd x hx).continuousAt.continuousWithinAt) hFi
  have himage : e '' (F '' s) = f '' s := by
    rw [← image_comp]
    exact image_congr fun x hx => e.right_inv (hfs ⟨x, hx, rfl⟩)
  rw [← himage, g.cYg e he hei
    hFm (by rintro _ ⟨x, hx, rfl⟩; exact hFx x hx)]
  have apo := g.obL hs
    (fun x hx => (he.contMDiffAt (e.open_source.mem_nhds (hFx x hx))).mdifferentiableAt
      (by simp)) hFd hFi (fun _ => 1)
  simp only [mul_one] at apo
  rw [apo]
  apply setLIntegral_congr_fun hs
  intro x hx
  have hloc : e ∘ F =ᶠ[𝓝 x] f := by
    filter_upwards [(hf x hx).continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (hfs ⟨x, hx, rfl⟩))] with y hy
    exact e.right_inv hy
  simp only [zR, hloc.mfderiv_eq]
  rw [hloc.eq_of_nhds]
theorem gqn
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M}
    {s : Set (Qa ℝ (Fin n))} (hs : Jj s)
    (hf : ∀ x ∈ s, Qh (𝓡 n) (𝓡 n) f x)
    (hinj : InjOn f s) :
    g.e6 (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (g.zR f x) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let : Nonempty s := hne.to_subtype
  have hlocal (x : s) : ∃ U : Set (Qa ℝ (Fin n)),
      IsOpen U ∧ (x : Qa ℝ (Fin n)) ∈ U ∧
        f '' U ⊆ (chartAt (Qa ℝ (Fin n)) (f x)).source := by
    have hN := (hf x x.property).continuousAt.preimage_mem_nhds
      ((chartAt (Qa ℝ (Fin n)) (f x)).open_source.mem_nhds
        (mem_chart_source _ (f x)))
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp hN
    exact ⟨U, hUopen, hxU, image_subset_iff.mpr hUsub⟩
  choose U hUopen hxU hU using hlocal
  obtain ⟨a, ha⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover
    U hUopen (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  let V : ℕ → Set (Qa ℝ (Fin n)) := fun i => U (a i) ∩ s
  let D := disjointed V
  have hVm (i : ℕ) : Jj (V i) := (hUopen _).measurableSet.inter hs
  have hDm (i : ℕ) : Jj (D i) := MeasurableSet.disjointed hVm i
  have aBz (i : ℕ) : D i ⊆ s := (disjointed_le V i).trans inter_subset_right
  have hcover : (⋃ i, D i) = s := by
    rw [iUnion_disjointed]
    apply Subset.antisymm
    · exact iUnion_subset fun _ => inter_subset_right
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (ha hx)
      exact mem_iUnion.mpr ⟨i, hi, hx⟩
  have tv8 (i : ℕ) : Jj (f '' D i) :=
    (hDm i).image_of_continuousOn_injOn
      (fun x hx => (hf x (aBz i hx)).continuousAt.continuousWithinAt)
      (hinj.mono (aBz i))
  have hdisj : Pairwise (fun i j => Disjoint (f '' D i) (f '' D j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
    have hxz := hinj (aBz i hx) (aBz j hz) (hxy.trans hzy.symm)
    exact Set.disjoint_left.mp (disjoint_disjointed V hij) hx (hxz.symm ▸ hz)
  have tv9 (i : ℕ) : g.e6 (f '' D i) =
      ∫⁻ x in D i, ENNReal.ofReal (g.zR f x) := by
    apply g.tv7
      (chartAt (Qa ℝ (Fin n)) (f (a i))).symm
      (by simpa [extChartAt_target] using
        (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (f (a i))))
      (contMDiffOn_extChartAt (I := 𝓡 n) (x := f (a i)))
      (hDm i) (fun x hx => hf x (aBz i hx)) (hinj.mono (aBz i))
    exact (image_mono ((disjointed_le V i).trans inter_subset_left)).trans (hU (a i))
  calc
    g.e6 (f '' s) = ∑' i, g.e6 (f '' D i) := by
      rw [← hcover, image_iUnion, measure_iUnion hdisj tv8]
    _ = ∑' i, ∫⁻ x in D i, ENNReal.ofReal (g.zR f x) := by
      simp_rw [tv9]
    _ = ∫⁻ x in s, ENNReal.ofReal (g.zR f x) := by
      rw [← lintegral_iUnion hDm (disjoint_disjointed V), hcover]
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qr M] [Qx M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem tvX
    (g : RiemannianMetric n M)
    (e : Qs (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {s : Set (Qa ℝ (Fin n))} (hs : s ⊆ e.source)
    (aag : volume s = 0) : g.e6 (e '' s) = 0 := by
  obtain ⟨t, hst, ht, ht0⟩ := exists_measurable_superset_of_null aag
  apply measure_mono_null (image_mono (subset_inter hst hs))
  rw [g.cYg e he hei
    (ht.inter e.open_source.measurableSet) inter_subset_right]
  exact setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_left ht0)
theorem obJ
    (g : RiemannianMetric n M) {f : Qa ℝ (Fin n) → M}
    {s : Set (Qa ℝ (Fin n))}
    (hf : ∀ x ∈ s, Qh (𝓡 n) (𝓡 n) f x)
    (aag : volume s = 0) : g.e6 (f '' s) = 0 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let : Nonempty s := hne.to_subtype
  have hlocal (x : s) : ∃ U : Set (Qa ℝ (Fin n)),
      IsOpen U ∧ (x : Qa ℝ (Fin n)) ∈ U ∧
      f '' U ⊆ (extChartAt (𝓡 n) (f x)).source := by
    have hN := (hf x x.property).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) (f x)).mem_nhds
        (mem_extChartAt_source (I := 𝓡 n) (f x)))
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp hN
    exact ⟨U, hUopen, hxU, image_subset_iff.mpr hUsub⟩
  choose U hUopen hxU hU using hlocal
  obtain ⟨a, ha⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover
    U hUopen (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have hcover : f '' s ⊆ ⋃ i : ℕ, f '' (s ∩ U (a i)) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ha hx)
    exact mem_iUnion.mpr ⟨i, x, ⟨hx, hi⟩, rfl⟩
  apply measure_mono_null hcover
  apply measure_iUnion_null
  intro i
  let c := extChartAt (𝓡 n) (f (a i))
  have hc : f '' (s ∩ U (a i)) ⊆ c.source :=
    (image_mono inter_subset_right).trans (hU (a i))
  have jU : volume ((c ∘ f) '' (s ∩ U (a i))) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    · intro x hx
      exact (mdifferentiableAt_iff_differentiableAt.mp
        (((contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := f (a i))).contMDiffAt
          (by simpa only [extChartAt_source] using
            ((isOpen_extChartAt_source (I := 𝓡 n) (f (a i))).mem_nhds
              (hc ⟨x, hx, rfl⟩)))).mdifferentiableAt (by simp) |>.comp x
          (hf x hx.1))).differentiableWithinAt
    · exact measure_mono_null inter_subset_left aag
  have hsource : (c ∘ f) '' (s ∩ U (a i)) ⊆ c.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact c.map_source (hc ⟨x, hx, rfl⟩)
  have lC := g.tvX
    (chartAt (Qa ℝ (Fin n)) (f (a i))).symm
    (by simpa [extChartAt_target] using
      (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (f (a i))))
    (contMDiffOn_extChartAt (I := 𝓡 n) (x := f (a i)))
    (by simpa [c, extChartAt_target] using hsource) jU
  convert lC using 1
  rw [← image_comp]
  congr 1
  apply image_congr
  intro x hx
  exact (c.left_inv (hc ⟨x, hx, rfl⟩)).symm
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Filter
open scoped Topology Matrix.Norms.Elementwise
namespace PoincareMT.RiemannianMetric
variable {m : ℕ} {E : Type*} [Qg E] [InnerProductSpace ℝ E]
def crY (b : Qy (Fin (m + 1)) ℝ E) (A : E →L[ℝ] E) :
    Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin m) :=
  (Matrix.toEuclideanLin ((LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap).submatrix
    Fin.succ Fin.succ)).toContinuousLinearMap
@[simp] theorem toMatrix_transverseOperator
    (b : Qy (Fin (m + 1)) ℝ E) (A : E →L[ℝ] E) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (crY b A).toLinearMap =
      (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap).submatrix Fin.succ Fin.succ := by
  simp [crY, Matrix.toEuclideanLin_eq_toLin_orthonormal]
theorem tve
    (b : Qy (Fin (m + 1)) ℝ E) (A B : E →L[ℝ] E)
    (hrad : A (b 0) = 0) :
    crY b (A.comp B) = (crY b A).comp (crY b B) := by
  apply ContinuousLinearMap.coe_injective
  apply (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis).injective
  simp only [ContinuousLinearMap.toLinearMap_comp,
    LinearMap.toMatrix_comp (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis,
    toMatrix_transverseOperator]
  rw [LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [LinearMap.toMatrix_apply, hrad]
@[simp] theorem aeZV
    (b : Qy (Fin (m + 1)) ℝ E) : crY b 0 = 0 := by
  simp [crY, Matrix.submatrix_zero]
@[simp] theorem tvd
    (b : Qy (Fin (m + 1)) ℝ E) (A : E →L[ℝ] E) :
    crY b (-A) = -crY b A := by
  simp [crY, Matrix.submatrix_neg]
theorem obF
    (b : Qy (Fin (m + 1)) ℝ E)
    {A : ℝ → E →L[ℝ] E} {A' : E →L[ℝ] E} {t : ℝ} (hA : Qp A A' t) :
    Qp (fun s => crY b (A s)) (crY b A') t := by
  let C : Matrix (Fin m) (Fin m) ℝ ≃L[ℝ]
      (Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin m)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have hd : Qp
      (fun s => (LinearMap.toMatrix b.toBasis b.toBasis (A s).toLinearMap).submatrix
        Fin.succ Fin.succ)
      ((LinearMap.toMatrix b.toBasis b.toBasis A'.toLinearMap).submatrix Fin.succ Fin.succ) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      jnP b hA i.succ j.succ
  exact C.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
theorem tvg
    (b : Qy (Fin (m + 1)) ℝ E) (A : E →L[ℝ] E)
    (hA : LinearMap.IsSymmetric A.toLinearMap) :
    LinearMap.IsSymmetric (crY b A).toLinearMap := by
  apply (LinearMap.isHermitian_toMatrix_iff (EuclideanSpace.basisFun (Fin m) ℝ)).mp
  rw [toMatrix_transverseOperator, Matrix.isHermitian_iff_isSymm]
  exact tvn b A hA
theorem tvf
    {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Qg F] [Qi ℝ F] [FiniteDimensional ℝ F]
    (b : Module.Basis ι ℝ F) (A : F →L[ℝ] F)
    (hA : (LinearMap.toMatrix b b A.toLinearMap).det ≠ 0) : A.IsInvertible := by
  let B := LinearMap.toMatrix b b A.toLinearMap
  let e := Matrix.toLinOfInv b b (Matrix.mul_nonsing_inv B hA.isUnit)
    (Matrix.nonsing_inv_mul B hA.isUnit)
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.coe_injective
  exact Matrix.toLin_toMatrix b b A.toLinearMap
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private theorem kOk
    (aa1 : ℕ → RiemannianMetric n M) (g : RiemannianMetric n M)
    (p : M) (c : Qs M (Qa ℝ (Fin n)))
    (hp : p ∈ c.source)
    (hc : Jd (𝓡 n) (𝓡 n) ∞ c.symm c.target)
    (d7 : ∀ C, Qu C → C ⊆ c.target →
      Jf (fun k => (aa1 k).c7 c.symm)
        (g.c7 c.symm) atTop C) :
    ∃ N ∈ 𝓝 p, ∀ᶠ k in atTop, ∀ q ∈ N, ∀ v : Qb (𝓡 n) q,
      (aa1 k).inner q v v ≤ 2 * g.inner q v v := by
  let E := Qa ℝ (Fin n)
  let : Qg (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have hi (x : E) (hx : x ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm x).IsInvertible :=
    ⟨(hc ⟨x, hx⟩).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  obtain ⟨r, hr, aQe⟩ := Metric.mem_nhds_iff.mp
    (c.open_target.mem_nhds (c.map_source hp))
  let C := Metric.closedBall (c p) (r / 2)
  have hC : Qu C := isCompact_closedBall _ _
  have hCt : C ⊆ c.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans aQe
  have hcont : Qm (g.c7 c.symm) C := by
    intro x hx
    exact (g.aii
      (hc ⟨x, hCt hx⟩).contMDiffAt).continuousAt.continuousWithinAt
  have hpos : ∀ x ∈ C, ∀ v : E, v ≠ 0 →
      0 < g.c7 c.symm x v v := by
    intro x hx v hv
    apply g.pos
    intro hz
    apply hv
    apply (hi x (hCt hx)).injective
    rw [map_zero]
    exact hz
  obtain ⟨a, ha, jG⟩ := b4G hC hcont hpos
  have hconv := (Metric.tendstoUniformlyOn_iff
    (α := E →L[ℝ] E →L[ℝ] ℝ)).mp (d7 C hC hCt) a ha
  let N := c.source ∩ c ⁻¹' Metric.ball (c p) (r / 2)
  have hN : N ∈ 𝓝 p := inter_mem (c.open_source.mem_nhds hp)
    ((c.continuousOn.continuousAt (c.open_source.mem_nhds hp)).preimage_mem_nhds
      (Metric.ball_mem_nhds (c p) (by positivity)))
  refine ⟨N, hN, ?_⟩
  filter_upwards [hconv] with k hk q hq v
  have hqc : c q ∈ C := Metric.ball_subset_closedBall hq.2
  have hqi := hi (c q) (hCt hqc)
  let w : E := (mfderiv (𝓡 n) (𝓡 n) c.symm (c q)).inverse v
  have zL : |(aa1 k).c7 c.symm (c q) w w -
      g.c7 c.symm (c q) w w| ≤
        a * ‖w‖ ^ 2 := by
    have hd : ‖(aa1 k).c7 c.symm (c q) -
        g.c7 c.symm (c q)‖ ≤ a := by
      simpa only [dist_eq_norm, norm_sub_rev] using (hk (c q) hqc).le
    calc
      _ ≤ ‖(aa1 k).c7 c.symm (c q) -
          g.c7 c.symm (c q)‖ * ‖w‖ * ‖w‖ := by
        simpa only [sub_apply, Real.norm_eq_abs] using
          ((aa1 k).c7 c.symm (c q) -
            g.c7 c.symm (c q)).le_opNorm₂ w w
      _ ≤ a * ‖w‖ ^ 2 := by
        simpa only [pow_two, mul_assoc] using
          mul_le_mul_of_nonneg_right hd (mul_nonneg (norm_nonneg w) (norm_nonneg w))
  have hbound : (aa1 k).c7 c.symm (c q) w w ≤
      2 * g.c7 c.symm (c q) w w := by
    have hh := (abs_le.mp zL).2
    linarith [jG (c q) hqc w]
  change (aa1 k).inner (c.symm (c q))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c q) w)
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c q) w) ≤
    2 * g.inner (c.symm (c q))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c q) w)
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c q) w) at hbound
  have aeF := congrArg (fun z : M =>
    (aa1 k).inner z v v ≤ 2 * g.inner z v v) (c.left_inv hq.1)
  apply aeF.mp
  simpa only [w, hqi.self_apply_inverse] using hbound
theorem sXM
    (aa1 : ℕ → RiemannianMetric n M) (g : RiemannianMetric n M)
    {K : Set M} (hK : Qu K)
    (abp : ∀ p ∈ K,
      ∃ c : Qs M (Qa ℝ (Fin n)),
        p ∈ c.source ∧ Jd (𝓡 n) (𝓡 n) ∞ c.symm c.target ∧
        ∀ C, Qu C → C ⊆ c.target →
          Jf (fun k => (aa1 k).c7 c.symm)
            (g.c7 c.symm) atTop C) :
    ∀ᶠ k in atTop, ∀ q ∈ K, ∀ v : Qb (𝓡 n) q,
      (aa1 k).inner q v v ≤ 2 * g.inner q v v := by
  classical
  have hlocal (p : M) (hp : p ∈ K) : ∃ N ∈ 𝓝 p,
      ∀ᶠ k in atTop, ∀ q ∈ N, ∀ v : Qb (𝓡 n) q,
        (aa1 k).inner q v v ≤ 2 * g.inner q v v := by
    obtain ⟨c, hpc, hc, hm⟩ := abp p hp
    exact kOk aa1 g p c hpc hc hm
  choose N hN hbound using hlocal
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' N hN
  have hall := (Filter.eventually_all_finite s.finite_toSet).mpr
    (fun (p : K) (_ : p ∈ s) => hbound p p.property)
  filter_upwards [hall] with k hk q hq v
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp (hs hq)
  exact hk p hp q hqp v
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff BigOperators Bundle
namespace PoincareMT.atf
variable {n : ℕ}
def aMl (U : Fin n → Qa ℝ (Fin n) → ℝ) :
    Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
  fun x => WithLp.toLp 2 (fun i => U i x)
@[simp] theorem s04 (U : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Qa ℝ (Fin n)) (i : Fin n) : aMl U x i = U i x := rfl
theorem s05 {U : Fin n → Qa ℝ (Fin n) → ℝ}
    {s : Set (Qa ℝ (Fin n))} (hU : ∀ i, Qk ℝ ∞ (U i) s) :
    Qk ℝ ∞ (aMl U) s :=
  (contDiffOn_piLp 2).mpr hU
theorem s06 {U : Fin n → Qa ℝ (Fin n) → ℝ}
    {x : Qa ℝ (Fin n)} (hU : ∀ i, Qv ℝ (U i) x) :
    Qv ℝ (aMl U) x :=
  (differentiableAt_piLp 2).mpr hU
theorem s07 {U : Fin n → Qa ℝ (Fin n) → ℝ}
    {x : Qa ℝ (Fin n)} (hU : ∀ i, Qv ℝ (U i) x)
    (v : Qa ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ (aMl U) x v) i = fderiv ℝ (U i) x v := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
    (s06 hU).hasFDerivAt
  have hrow : fderiv ℝ (U i) x =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (aMl U) x) :=
    h.fderiv
  exact (congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] ℝ => A v) hrow).symm
theorem s08
    (A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ (i : Fin n) (v : Qa ℝ (Fin n)), |A v i| ≤ ε * ‖v‖) :
    ‖A‖ ≤ Real.sqrt n * ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (sq_le_sq₀ (norm_nonneg (A v)) (by positivity : 0 ≤ Real.sqrt n * ε * ‖v‖)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin n, (ε * ‖v‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hε (norm_nonneg v))).mpr (hA i v)
    _ = (Real.sqrt n * ε * ‖v‖) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
theorem s09
    {U : Fin n → Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin n)}
    (hU : ∀ i, Qv ℝ (U i) x) {ε : ℝ} (hε : 0 ≤ ε)
    (yJ : ∀ i, ‖fderiv ℝ (U i) x - EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ ε) :
    ‖fderiv ℝ (aMl U) x - ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))‖ ≤
      Real.sqrt n * ε := by
  apply s08 _ hε
  intro i v
  have heq : ((fderiv ℝ (aMl U) x -
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))) v) i =
      (fderiv ℝ (U i) x - EuclideanSpace.proj (𝕜 := ℝ) i) v := by
    change (fderiv ℝ (aMl U) x v) i - v i = fderiv ℝ (U i) x v - v i
    rw [s07 hU]
  rw [heq]
  exact ((fderiv ℝ (U i) x - EuclideanSpace.proj (𝕜 := ℝ) i).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (yJ i) (norm_nonneg v))
end PoincareMT.atf
end
end
section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
open Poincare.Analysis.Calculus
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {E E' : Type*}
  [Qg E] [Qi ℝ E]
  [Qg E'] [Qi ℝ E']
noncomputable def bCb (L : E' ≃L[ℝ] E) :
    (E →L[ℝ] E →L[ℝ] ℝ) ≃L[ℝ] (E' →L[ℝ] E' →L[ℝ] ℝ) :=
  L.symm.arrowCongr (L.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
@[simp] theorem dkD
    (L : E' ≃L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E') :
    bCb L B v w = B (L v) (L w) := rfl
theorem sZV (L : E' ≃L[ℝ] E) :
    ‖(bCb L).toContinuousLinearMap‖ ≤ ‖L.toContinuousLinearMap‖ ^ 2 := by
  apply (bCb L).toContinuousLinearMap.opNorm_le_bound (sq_nonneg _)
  intro B
  apply (bCb L B).opNorm_le_bound₂ (by positivity)
  intro v w
  simp only [dkD]
  calc
    ‖B (L v) (L w)‖ ≤ ‖B‖ * ‖L v‖ * ‖L w‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (‖L.toContinuousLinearMap‖ * ‖v‖) *
        (‖L.toContinuousLinearMap‖ * ‖w‖) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (L.toContinuousLinearMap.le_opNorm v) (norm_nonneg _)
      · exact L.toContinuousLinearMap.le_opNorm w
      · exact norm_nonneg _
      · positivity
    _ = _ := by ring
theorem kOP
    (L : E' ≃L[ℝ] E) (B : E → E →L[ℝ] E →L[ℝ] ℝ) (m : ℕ) (x : E') :
    iteratedFDeriv ℝ m (fun y => bCb L (B (L y))) x =
      (bCb L).toContinuousLinearMap.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ m B (L x)).compContinuousLinearMap
          (fun _ => L.toContinuousLinearMap)) := by
  change iteratedFDeriv ℝ m ((bCb L) ∘ (B ∘ L)) x = _
  rw [ContinuousLinearEquiv.iteratedFDeriv_comp_left,
    hhY]
private theorem nZA
    (L : E' ≃L[ℝ] E) (m : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) (E →L[ℝ] E →L[ℝ] ℝ)) :
    ‖(bCb L).toContinuousLinearMap.compContinuousMultilinearMap
      (T.compContinuousLinearMap (fun _ => L.toContinuousLinearMap))‖ ≤
      ‖L.toContinuousLinearMap‖ ^ (m + 2) * ‖T‖ := by
  calc
    _ ≤ ‖(bCb L).toContinuousLinearMap‖ *
        ‖T.compContinuousLinearMap (fun _ => L.toContinuousLinearMap)‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ ‖L.toContinuousLinearMap‖ ^ 2 *
        (‖T‖ * ‖L.toContinuousLinearMap‖ ^ m) := by
      apply mul_le_mul (sZV L)
      · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          T.norm_compContinuousLinearMap_le (fun _ : Fin m => L.toContinuousLinearMap)
      · exact norm_nonneg _
      · positivity
    _ = _ := by rw [pow_add]; ring
theorem sZW
    (L : E' ≃L[ℝ] E) (B : E → E →L[ℝ] E →L[ℝ] ℝ) (m : ℕ) (x : E') :
    ‖iteratedFDeriv ℝ m (fun y => bCb L (B (L y))) x‖ ≤
      ‖L.toContinuousLinearMap‖ ^ (m + 2) * ‖iteratedFDeriv ℝ m B (L x)‖ := by
  rw [kOP]
  exact nZA L m _
theorem sZX
    (L : E' ≃L[ℝ] E) (B C : E → E →L[ℝ] E →L[ℝ] ℝ) (m : ℕ) (x : E') :
    ‖iteratedFDeriv ℝ m (fun y => bCb L (B (L y))) x -
      iteratedFDeriv ℝ m (fun y => bCb L (C (L y))) x‖ ≤
      ‖L.toContinuousLinearMap‖ ^ (m + 2) *
        ‖iteratedFDeriv ℝ m B (L x) - iteratedFDeriv ℝ m C (L x)‖ := by
  rw [kOP,
    kOP]
  have heq :
      (bCb L).toContinuousLinearMap.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ m B (L x)).compContinuousLinearMap (fun _ => L.toContinuousLinearMap)) -
      (bCb L).toContinuousLinearMap.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ m C (L x)).compContinuousLinearMap (fun _ => L.toContinuousLinearMap)) =
      (bCb L).toContinuousLinearMap.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ m B (L x) - iteratedFDeriv ℝ m C (L x)).compContinuousLinearMap
          (fun _ => L.toContinuousLinearMap)) := by
    ext v a b
    rfl
  rw [heq]
  exact nZA L m _
@[simp] theorem sZY
    (L : E' ≃L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    bCb L.symm (bCb L B) = B := by
  ext v w
  simp only [dkD, L.apply_symm_apply]
theorem sZZ
    (L : E' ≃L[ℝ] E) (B C : E → E →L[ℝ] E →L[ℝ] ℝ) (m : ℕ) (x : E') :
    ‖iteratedFDeriv ℝ m B (L x) - iteratedFDeriv ℝ m C (L x)‖ ≤
      ‖L.symm.toContinuousLinearMap‖ ^ (m + 2) *
        ‖iteratedFDeriv ℝ m (fun y => bCb L (B (L y))) x -
          iteratedFDeriv ℝ m (fun y => bCb L (C (L y))) x‖ := by
  have h := sZX L.symm
    (fun y => bCb L (B (L y)))
    (fun y => bCb L (C (L y))) m (L x)
  simpa only [L.symm_apply_apply, L.apply_symm_apply,
    sZY] using h
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
omit [Qf (𝓡 n) ∞ M] in
private theorem sZ0
    (L : E' ≃L[ℝ] E) (f : E → M) (x : E') :
    Qh 𝓘(ℝ, E') (𝓡 n) (f ∘ L) x ↔
      Qh 𝓘(ℝ, E) (𝓡 n) f (L x) := by
  constructor
  · intro h
    have hh := (show MDifferentiableAt 𝓘(ℝ, E') (𝓡 n) (f ∘ L) (L.symm (L x)) by simpa using h).comp
      (L x) L.symm.differentiableAt.mdifferentiableAt
    simpa only [Function.comp_def, L.symm_apply_apply, L.apply_symm_apply] using hh
  · intro h
    exact h.comp x L.differentiableAt.mdifferentiableAt
omit [Qf (𝓡 n) ∞ M] in
theorem nZB
    (L : E' ≃L[ℝ] E) (f : E → M) (x : E') :
    mfderiv 𝓘(ℝ, E') (𝓡 n) (f ∘ L) x =
      (mfderiv 𝓘(ℝ, E) (𝓡 n) f (L x)).comp L.toContinuousLinearMap := by
  by_cases hf : Qh 𝓘(ℝ, E) (𝓡 n) f (L x)
  · have h := mfderiv_comp x hf L.differentiableAt.mdifferentiableAt
    simpa only [mfderiv_eq_fderiv, L.fderiv] using h
  · have hcomp := mt (sZ0 L f x).mp hf
    rw [mfderiv_zero_of_not_mdifferentiableAt hcomp,
      mfderiv_zero_of_not_mdifferentiableAt hf, ContinuousLinearMap.zero_comp]
theorem gor
    (g : RiemannianMetric n M) (L : E' ≃L[ℝ] E) (f : E → M) :
    g.aiY (f ∘ L) =
      fun x => bCb L (g.aiY f (L x)) := by
  funext x
  ext v w
  simp only [dkD, cGz,
    nZB, ContinuousLinearMap.comp_apply,
    Function.comp_apply]
  rfl
theorem nZC
    (g : RiemannianMetric n M) (L : E' ≃L[ℝ] E) (f : E → M) (m : ℕ) (x : E') :
    ‖iteratedFDeriv ℝ m (g.aiY (f ∘ L)) x‖ ≤
      ‖L.toContinuousLinearMap‖ ^ (m + 2) *
        ‖iteratedFDeriv ℝ m (g.aiY f) (L x)‖ := by
  rw [gor]
  exact sZW L _ m x
theorem nZD
    (g h : RiemannianMetric n M) (L : E' ≃L[ℝ] E) (f : E → M) (m : ℕ) (x : E') :
    ‖iteratedFDeriv ℝ m (g.aiY f) (L x) -
      iteratedFDeriv ℝ m (h.aiY f) (L x)‖ ≤
      ‖L.symm.toContinuousLinearMap‖ ^ (m + 2) *
        ‖iteratedFDeriv ℝ m (g.aiY (f ∘ L)) x -
          iteratedFDeriv ℝ m (h.aiY (f ∘ L)) x‖ := by
  rw [gor,
    gor]
  exact sZZ L _ _ m x
omit [Qf (𝓡 n) ∞ M] in
theorem nZE
    (L : E' ≃L[ℝ] E) {f : E → M} {U : Set E} {k : ℕ∞ω}
    (hf : Qd 𝓘(ℝ, E) (𝓡 n) k f U) :
    Qd 𝓘(ℝ, E') (𝓡 n) k (f ∘ L) (L ⁻¹' U) :=
  hf.comp L.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
omit [Qf (𝓡 n) ∞ M] in
theorem nZF
    (L : E' ≃L[ℝ] E) (f : E → M) (x : E') :
    (mfderiv 𝓘(ℝ, E') (𝓡 n) (f ∘ L) x).IsInvertible ↔
      (mfderiv 𝓘(ℝ, E) (𝓡 n) f (L x)).IsInvertible := by
  rw [nZB]
  constructor
  · intro h
    have h' := h.comp (show L.symm.toContinuousLinearMap.IsInvertible from ⟨L.symm, rfl⟩)
    have heq : ((mfderiv 𝓘(ℝ, E) (𝓡 n) f (L x)).comp L.toContinuousLinearMap).comp
        L.symm.toContinuousLinearMap = mfderiv 𝓘(ℝ, E) (𝓡 n) f (L x) := by
      ext v
      change (mfderiv 𝓘(ℝ, E) (𝓡 n) f (L x)) (L (L.symm v)) = _
      rw [L.apply_symm_apply]
      rfl
    rw [heq] at h'
    exact h'
  · intro h
    exact h.comp ⟨L, rfl⟩
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
theorem nRf
    {n m : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin m)) N]
    [Qf (𝓡 n) ∞ M] [Qf (𝓡 m) ∞ N]
    [T3Space M] [T3Space N]
    (gM : RiemannianMetric n M) (gN : RiemannianMetric m N) {F : M → N}
    (hF : Qo (𝓡 n) (𝓡 m) ∞ F) (hcover : IsCoveringMap F)
    (hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      gM.inner x v w = gN.inner (F x)
        (mfderiv (𝓡 n) (𝓡 m) F x v) (mfderiv (𝓡 n) (𝓡 m) F x w))
    (hc : mC gN) : mC gM := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨gM.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨gM.inner, gM.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Je M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Bundle.RiemannianBundle (Qb (𝓡 m) : N → Type _) :=
    ⟨gN.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin m))
      (Qb (𝓡 m) : N → Type _) :=
    ⟨⟨gN.inner, gN.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Je N := EMetricSpace.ofRiemannianMetric (𝓡 m) N
  let : Ji N := hc
  have zO : LipschitzWith 1 F := by
    intro x y
    change gN.edist (F x) (F y) ≤ (1 : ℝ≥0∞) * gM.edist x y
    simpa only [one_mul] using cN9 gM gN hF hinner x y
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (zO.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨hd, U, hyU, hU, _, H, hH⟩ := hcover y
  let : DiscreteTopology (F ⁻¹' {y}) := hd
  obtain ⟨r, hr, hrU⟩ := EMetric.mem_nhds_iff.mp (hU.mem_nhds hyU)
  have hr2 : 0 < r / 2 := ENNReal.half_pos hr.ne'
  obtain ⟨a, ha⟩ := (EMetric.cauchySeq_iff.mp hu) (r / 2) hr2
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    (hy.eventually (Metric.eball_mem_nhds y hr2))
  let k := max a b
  have hbase (j : ℕ) : F (u (j + k)) ∈ U := by
    apply hrU
    exact (hb _ (le_trans (le_max_right a b) (Nat.le_add_left k j))).trans_le
      ENNReal.half_le_self
  let v (j : ℕ) : F ⁻¹' U := ⟨u (j + k), hbase j⟩
  have aer (j : ℕ) : (H (v j)).2 = (H (v 0)).2 := by
    have lZ : gM.edist (u k) (u (j + k)) < r / 2 :=
      ha k (le_max_left a b) (j + k)
        (le_trans (le_max_left a b) (Nat.le_add_left k j))
    obtain ⟨γ, h0, h1, hγ, hlen, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt lZ zero_lt_one
    have b8U (t : Set.Icc (0 : ℝ) 1) : F (γ t) ∈ U := by
      apply hrU
      have hdist : EDist.edist (u k) (γ t) < r / 2 :=
        (Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn h0 rfl t.2.1).trans_lt
          ((Manifold.pathELength_mono le_rfl t.2.2).trans_lt hlen)
      have hmap : EDist.edist (F (γ t)) (F (u k)) < r / 2 := by
        have hle := zO (γ t) (u k)
        simp only [ENNReal.coe_one, one_mul] at hle
        exact hle.trans_lt (by simpa [edist_comm] using hdist)
      exact (edist_triangle _ (F (u k)) y).trans_lt
        ((ENNReal.add_lt_add hmap (hb k (le_max_right a b))).trans_eq
          (ENNReal.add_halves r))
    let Γ (t : Set.Icc (0 : ℝ) 1) : F ⁻¹' U := ⟨γ t, b8U t⟩
    have hΓ : Qw Γ :=
      (hγ.continuous.comp continuous_subtype_val).subtype_mk b8U
    have hconst : (H (Γ ⟨1, by simp⟩)).2 = (H (Γ ⟨0, by simp⟩)).2 :=
      (inferInstance                                     : PreconnectedSpace (Set.Icc (0 : ℝ) 1)).constant
        (continuous_snd.comp (H.continuous.comp hΓ))
    have hΓ0 : Γ ⟨0, by simp⟩ = v 0 := by
      apply Subtype.ext
      simpa [Γ, v] using h0
    have hΓ1 : Γ ⟨1, by simp⟩ = v j := by
      apply Subtype.ext
      exact h1
    simpa only [hΓ0, hΓ1] using hconst
  let z : U × (F ⁻¹' {y}) := (⟨y, hyU⟩, (H (v 0)).2)
  have d3h : Tendsto (fun j => (H (v j)).1) atTop (𝓝 z.1) := by
    apply tendsto_subtype_rng.mpr
    have hshift := hy.comp (tendsto_add_atTop_nat k)
    simpa only [Function.comp_def, hH, v, z] using hshift
  have hv : Tendsto (fun j => H (v j)) atTop (𝓝 z) := by
    apply d3h.prodMk_nhds
    exact tendsto_const_nhds.congr (fun j => (aer j).symm)
  have hlim : Tendsto (fun j => u (j + k)) atTop (𝓝 (H.symm z).1) := by
    have := (continuous_subtype_val.continuousAt.tendsto.comp
      (H.symm.continuous.continuousAt.tendsto.comp hv))
    simpa only [Function.comp_def, H.symm_apply_apply, v] using this
  exact ⟨(H.symm z).1, (tendsto_add_atTop_iff_nat k).mp hlim⟩
theorem sFG
    {n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin n)) N]
    [Qf (𝓡 n) ∞ M] [Qf (𝓡 n) ∞ N]
    [T3Space M] [T3Space N]
    (g : RiemannianMetric n N) (F : M → N)
    (hF : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ F)
    (hcover : IsCoveringMap F) (hc : mC g) :
    mC (g.atF F hF) :=
  nRf _ g hF.contMDiff hcover (fun _ _ _ => rfl) hc
end PoincareMT.RiemannianMetric
end
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M] [Jg M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem kHd (g : RiemannianMetric n M)
    (hc : mC g) (p : M) (a b : ℝ) :
    Qu {y : M | a ≤ (g.edist p y).toReal ∧ (g.edist p y).toReal ≤ b} := by
  apply (g.aEl hc p b).of_isClosed_subset
  · exact (isClosed_le continuous_const (g.aSv p)).inter
      (isClosed_le (g.aSv p) continuous_const)
  · intro y hy
    exact (ENNReal.ofReal_toReal (g.edist_ne_top p y)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hy.2)
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.RiemannianMetric
theorem b9a
    {n : ℕ} {M : Type*} [Qc M]
    [Qr M] [Qx M] [T3Space M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] (g : RiemannianMetric n M) :
    Measure.IsOpenPosMeasure g.e6 := by
  constructor
  intro U hU hUne
  obtain ⟨p, hp⟩ := hUne
  let e := (chartAt (Qa ℝ (Fin n)) p).symm
  have he : Qd (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart_symm
  have hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart
  let V := e.source ∩ e ⁻¹' U
  have hV : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source hU
  have hVp : e.symm p ∈ V := by
    have hp' : p ∈ e.target := mem_chart_source _ p
    exact ⟨e.map_target hp', by simpa [e.right_inv hp'] using hp⟩
  have bB7 : 0 < volume V := hV.measure_pos volume ⟨e.symm p, hVp⟩
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ (x : Qa ℝ (Fin n)) (hx : x ∈ V) :=
    g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds hx.1)) (hD.mfderiv_injective hx.1)
  have hρc : Qm (fun x ↦ ENNReal.ofReal (g.zR e x)) V :=
    fun x hx ↦ (ENNReal.continuous_ofReal.continuousAt.comp
      (hρ x hx).1.continuousAt).continuousWithinAt
  have hi : 0 < ∫⁻ x in V, ENNReal.ofReal (g.zR e x) := by
    by_contra hn
    have hz := (lintegral_eq_zero_iff' (hρc.aemeasurable hV.measurableSet)).mp
      (le_antisymm (le_of_not_gt hn) bot_le)
    have hfalse : ∀ᵐ x ∂volume.restrict V, False := by
      filter_upwards [hz, ae_restrict_mem hV.measurableSet] with x hx hxV
      exact (ENNReal.ofReal_pos.mpr (hρ x hxV).2).ne' hx
    have : volume V = 0 := by simpa using hfalse
    exact bB7.ne' this
  have oA := g.cYg
    e he hei hV.measurableSet inter_subset_left
  apply ne_of_gt
  apply lt_of_lt_of_le (oA.symm ▸ hi)
  apply measure_mono
  rintro y ⟨x, hx, rfl⟩
  exact hx.2
attribute [instance] b9a
end PoincareMT.RiemannianMetric
end
