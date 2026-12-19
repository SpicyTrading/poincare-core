/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Set.UnionLift
import Mathlib.Geometry.Manifold.StructureGroupoid
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.LeftRightNhds
import PoincareCore.Part075
import PoincareCore.Part073
import PoincareCore.Part077
import PoincareCore.Part076
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => ContMDiffAt
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => IsManifold
local notation:max "Qi" => ContDiff
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => OpenPartialHomeomorph
local notation:max "Ql" => Diffeomorph
local notation:max "Qm" => Continuous
local notation:max "Qn" => ConnectedSpace
local notation:max "Qo" => PreAbstractSimplicialComplex
local notation:max "Qp" => ContMDiffOn
local notation:max "Qq" => ContDiffOn
local notation:max "Qr" => DecidableEq
local notation:max "Qs" => MDifferentiableAt
local notation:max "Qt" => HasDerivAt
local notation:max "Qu" => LocallyPathConnectedSpace
local notation:max "Qv" => IsCompact
local notation:max "Qw" => InnerProductSpace
local notation:max "Qx" => ContractibleSpace
local notation:max "Qy" => SimplyConnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem s2b (D : aO g)
    (x u v : Qa ℝ (Fin n)) (i : Fin n) :
    D.k8 (fun y : Qa ℝ (Fin n) => y i) x u v =
      -(D.ajw x u v) i := by
  have hq : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y : Qa ℝ (Fin n) => y i) :=
    contMDiff_iff_contDiff.mpr (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hV : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (fun y : EuclideanSpace ℝ (Fin n) => (show TangentSpace (𝓡 n) y from v))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have jU (y w : Qa ℝ (Fin n)) :
      mvfderiv (𝓡 n) (fun z : Qa ℝ (Fin n) => z i) y w = w i := by
    simp only [mvfderiv, mfderiv_eq_fderiv]
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) i) y w = w i
    rw [ContinuousLinearMap.fderiv]
    rfl
  have h := D.gmg (hq x)
    (fun _ : EuclideanSpace ℝ (Fin n) => u) ((hV x).mdifferentiableAt (by simp))
  rw [← D.aHf (hq x)] at h
  simp only [axg, jU, mvfderiv_const, zero_apply, zero_sub] at h
  exact h.symm
private theorem jkd (x : Qa ℝ (Fin n))
    {b : ℝ} (hb : 0 ≤ b)
    (j4 : ∀ v : Qa ℝ (Fin n), g.inner x v v ≤ b * ‖v‖ ^ 2)
    (v : Qa ℝ (Fin n)) : g.cV x v ≤ Real.sqrt b * ‖v‖ := by
  have h := Real.sqrt_le_sqrt (j4 v)
  simpa only [RiemannianMetric.cV, Real.sqrt_mul hb,
    Real.sqrt_sq (norm_nonneg v)] using h
private theorem n0w (x : Qa ℝ (Fin n))
    {b : ℝ} (hb : 0 ≤ b)
    (j4 : ∀ v : Qa ℝ (Fin n), g.inner x v v ≤ b * ‖v‖ ^ 2)
    (u v : Qa ℝ (Fin n)) : |g.inner x u v| ≤ b * ‖u‖ * ‖v‖ := by
  have hcs : |g.inner x u v| ≤ g.cV x u * g.cV x v := by
    let : Bundle.RiemannianBundle
        (Qc (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact abs_real_inner_le_norm (show TangentSpace (𝓡 n) x from u)
      (show TangentSpace (𝓡 n) x from v)
  calc
    _ ≤ g.cV x u * g.cV x v := hcs
    _ ≤ (Real.sqrt b * ‖u‖) * (Real.sqrt b * ‖v‖) :=
      mul_le_mul (jkd x hb j4 u)
        (jkd x hb j4 v) (Real.sqrt_nonneg _) (by positivity)
    _ = (Real.sqrt b) ^ 2 * ‖u‖ * ‖v‖ := by ring
    _ = _ := by rw [Real.sq_sqrt hb]
theorem s2c
    (D : aO g) (x : Qa ℝ (Fin n)) {b L : ℝ}
    (hb : 0 ≤ b) (hL : 0 ≤ L)
    (j4 : ∀ v : Qa ℝ (Fin n), g.inner x v v ≤ b * ‖v‖ ^ 2)
    (hH : ∀ i : Fin n, g.acp (k := 2)
      (fun y v => D.k8 (fun z : Qa ℝ (Fin n) => z i) y (v 0) (v 1)) x ≤ L)
    (u v : Qa ℝ (Fin n)) :
    ‖D.ajw x u v‖ ≤ Real.sqrt n * L * b * ‖u‖ * ‖v‖ := by
  have xO (i : Fin n) : |(D.ajw x u v) i| ≤ L * b * ‖u‖ * ‖v‖ := by
    have hq : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y : Qa ℝ (Fin n) => y i) :=
      contMDiff_iff_contDiff.mpr (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    obtain ⟨A, hA⟩ := (D.dMK hq).1 x
    have h := bSa g
      (fun y w => D.k8 (fun z : Qa ℝ (Fin n) => z i) y (w 0) (w 1))
      x A hA ![u, v]
    have heval : |D.k8 (fun z : Qa ℝ (Fin n) => z i) x u v| ≤
        g.acp (k := 2) (fun y w => D.k8
          (fun z : Qa ℝ (Fin n) => z i) y (w 0) (w 1)) x *
            g.cV x u * g.cV x v := by
      simpa [Fin.prod_univ_succ, mul_assoc] using h
    rw [D.s2b, abs_neg] at heval
    calc
      _ ≤ g.acp (k := 2) (fun y w => D.k8
          (fun z : Qa ℝ (Fin n) => z i) y (w 0) (w 1)) x *
            g.cV x u * g.cV x v := heval
      _ ≤ L * (Real.sqrt b * ‖u‖) * (Real.sqrt b * ‖v‖) := by
        gcongr
        · exact Real.sqrt_nonneg _
        · exact Real.sqrt_nonneg _
        · exact hH i
        · exact jkd x hb j4 u
        · exact jkd x hb j4 v
      _ = L * (Real.sqrt b) ^ 2 * ‖u‖ * ‖v‖ := by ring
      _ = _ := by rw [Real.sq_sqrt hb]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin n, (L * b * ‖u‖ * ‖v‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (xO i)
    _ = (Real.sqrt n * L * b * ‖u‖ * ‖v‖) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
theorem s2d
    (D : aO g) (x : Qa ℝ (Fin n)) {b L : ℝ}
    (hb : 0 ≤ b) (hL : 0 ≤ L)
    (j4 : ∀ v : Qa ℝ (Fin n), g.inner x v v ≤ b * ‖v‖ ^ 2)
    (hH : ∀ i : Fin n, g.acp (k := 2)
      (fun y v => D.k8 (fun z : Qa ℝ (Fin n) => z i) y (v 0) (v 1)) x ≤ L) :
    ‖fderiv ℝ g.jd x‖ ≤ 2 * Real.sqrt n * L * b ^ 2 := by
  have hconn := D.s2c x hb hL j4 hH
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [Real.norm_eq_abs, D.fC2]
  change |g.inner x (D.ajw x u v) w +
    g.inner x v (D.ajw x u w)| ≤ _
  calc
    _ ≤ |g.inner x (D.ajw x u v) w| +
        |g.inner x v (D.ajw x u w)| := abs_add_le _ _
    _ ≤ b * ‖D.ajw x u v‖ * ‖w‖ +
        b * ‖v‖ * ‖D.ajw x u w‖ :=
      add_le_add (n0w x hb j4 _ _) (n0w x hb j4 _ _)
    _ ≤ b * (Real.sqrt n * L * b * ‖u‖ * ‖v‖) * ‖w‖ +
        b * ‖v‖ * (Real.sqrt n * L * b * ‖u‖ * ‖w‖) := by
      gcongr
      · exact hconn u v
      · exact hconn u w
    _ = _ := by ring
end PoincareMT.aO
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT
private theorem kPO {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) :
    |∑ i, a i * b i| ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
private theorem s4V {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d : ι → ℝ) (F : ι → κ → ℝ) (T : κ → ℝ) :
    |∑ i, d i * ∑ j, F i j * T j| ≤
      Real.sqrt (∑ i, d i ^ 2) * Real.sqrt (∑ i, ∑ j, F i j ^ 2) *
        Real.sqrt (∑ j, T j ^ 2) := by
  have h := kPO
    (fun p : ι × κ => F p.1 p.2) (fun p => d p.1 * T p.2)
  have hleft : (∑ p : ι × κ, F p.1 p.2 * (d p.1 * T p.2)) =
      ∑ i, d i * ∑ j, F i j * T j := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hright : (∑ p : ι × κ, (d p.1 * T p.2) ^ 2) =
      (∑ i, d i ^ 2) * (∑ j, T j ^ 2) := by
    simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hleft, hright,
    Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  simp only [Fintype.sum_prod_type] at h
  calc
    _ ≤ _ := h
    _ = _ := by ring
universe u
variable {n : ℕ} {M : Type u} [Qd M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
namespace RiemannianMetric
theorem s30 (g : RiemannianMetric n M)
    (S T : r6 n M 2) (x : M) :
    |g.aHk S T x| ≤
      Real.sqrt (g.aHk S S x) * Real.sqrt (g.aHk T T x) := by
  let I := Fin (Module.finrank ℝ (Qc (𝓡 n) x))
  have h := kPO
    (fun p : I × I => S x ![g.orthonormalBasis x p.1, g.orthonormalBasis x p.2])
    (fun p => T x ![g.orthonormalBasis x p.1, g.orthonormalBasis x p.2])
  simpa only [Fintype.sum_prod_type, aHk, pow_two] using h
theorem s4W (g : RiemannianMetric n M)
    (F G : r6 n M 3) (x : M) :
    |g.aZr F G x| ≤
      Real.sqrt (g.aZr F F x) * Real.sqrt (g.aZr G G x) := by
  let I := Fin (Module.finrank ℝ (Qc (𝓡 n) x))
  have h := kPO
    (fun p : I × (I × I) => F x ![g.orthonormalBasis x p.1,
      g.orthonormalBasis x p.2.1, g.orthonormalBasis x p.2.2])
    (fun p => G x ![g.orthonormalBasis x p.1,
      g.orthonormalBasis x p.2.1, g.orthonormalBasis x p.2.2])
  simpa only [Fintype.sum_prod_type, aZr, pow_two] using h
end RiemannianMetric
namespace aO
theorem n1L (D : aO g)
    (φ : M → ℝ) (F : r6 n M 3)
    (T : r6 n M 2) (x : M) :
    |∑ a, mvfderiv (𝓡 n) φ x (g.orthonormalBasis x a) *
      g.b9q F T x ![g.orthonormalBasis x a]| ≤
      Real.sqrt (g.inner x (D.gradient φ x) (D.gradient φ x)) *
        Real.sqrt (g.aZr F F x) * Real.sqrt (g.aHk T T x) := by
  let I := Fin (Module.finrank ℝ (Qc (𝓡 n) x))
  have h := s4V
    (fun a : I => mvfderiv (𝓡 n) φ x (g.orthonormalBasis x a))
    (fun a (p : I × I) => F x ![g.orthonormalBasis x a,
      g.orthonormalBasis x p.1, g.orthonormalBasis x p.2])
    (fun p => T x ![g.orthonormalBasis x p.1, g.orthonormalBasis x p.2])
  rw [← D.d3p] at h
  simpa only [Fintype.sum_prod_type, RiemannianMetric.b9q,
    RiemannianMetric.aZr, RiemannianMetric.aHk,
    Matrix.cons_val_zero, pow_two] using h
end aO
end PoincareMT
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qd M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem jkz (D : aO g)
    {T : r6 n M 2} (hT : vX T) (x : M) :
    let Q := g.aHk T T
    g.inner x (D.gradient Q x) (D.gradient Q x) ≤
      4 * Q x * g.aZr (D.j7 T)
        (D.j7 T) x := by
  let Q := g.aHk T T
  let e := g.orthonormalBasis x
  have hderiv (k) : mvfderiv (𝓡 n) Q x (e k) =
      2 * ∑ i, ∑ j, D.j7 T x ![e k, e i, e j] * T x ![e i, e j] := by
    have h := D.n1G hT hT x (e k)
    simpa only [Q, RiemannianMetric.b9q, Matrix.cons_val_zero,
      ← two_mul] using h
  dsimp only
  rw [D.d3p]
  change (∑ k, (mvfderiv (𝓡 n) Q x (e k)) ^ 2) ≤ _
  simp only [RiemannianMetric.aZr]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [hderiv]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) ×
      Fin (Module.finrank ℝ (Qc (𝓡 n) x)) =>
        D.j7 T x ![e k, e p.1, e p.2])
    (fun p => T x ![e p.1, e p.2])
  simp only [Fintype.sum_prod_type] at hcs
  change (2 * ∑ i, ∑ j, D.j7 T x ![e k, e i, e j] *
    T x ![e i, e j]) ^ 2 ≤
      4 * (∑ i, ∑ j, T x ![e i, e j] * T x ![e i, e j]) *
        (∑ i, ∑ j, D.j7 T x ![e k, e i, e j] *
          D.j7 T x ![e k, e i, e j])
  simp only [← pow_two]
  nlinarith only [hcs]
theorem goJ (T : r6 n M 2)
    {ε : ℝ} (hε : 0 < ε) (x : M) :
    0 < Real.sqrt (g.aHk T T x + ε) :=
  Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (g.hk7 T x) hε)
theorem hk5 (D : aO g)
    {T : r6 n M 2} (hT : vX T)
    {ε : ℝ} (hε : 0 < ε) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => Real.sqrt (g.aHk T T x + ε)) := by
  intro x
  have hpos := Real.sqrt_pos.mp (goJ (g := g) T hε x)
  exact (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x
    ((D.eJy hT hT x).add contMDiffAt_const)
theorem s4P (D : aO g)
    {T : r6 n M 2} (hT : vX T)
    {ε : ℝ} (hε : 0 < ε) (x : M) :
    let w := fun y => Real.sqrt (g.aHk T T y + ε)
    g.inner x (D.gradient w x) (D.gradient w x) ≤
      g.aZr (D.j7 T)
        (D.j7 T) x := by
  let Q := g.aHk T T
  let w := fun y => Real.sqrt (Q y + ε)
  let A := g.aZr (D.j7 T)
    (D.j7 T) x
  have hA : 0 ≤ A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have ar3 (y : M) : 0 < w y := goJ (g := g) T hε y
  have dkF (y : M) : w y ^ 2 = Q y + ε :=
    Real.sq_sqrt (Real.sqrt_pos.mp (ar3 y)).le
  have hQ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ Q := D.eJy hT hT
  have hw : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ w := D.hk5 hT hε
  have hshift (y : M) : mvfderiv (𝓡 n) (fun z => Q z + ε) y =
      mvfderiv (𝓡 n) Q y := by
    simpa only [mvfderiv_const, add_zero] using
      mvfderiv_fun_add ((hQ y).mdifferentiableAt (by simp))
        (mdifferentiableAt_const (c := ε))
  have eJt : D.gradient (fun y => Q y + ε) x = D.gradient Q x := by
    simp only [gradient, hshift]
  have oR := D.biq ((hw x).mdifferentiableAt (by simp))
    ((hw x).mdifferentiableAt (by simp))
  change D.gradient (fun y => w y * w y) x =
    w x • D.gradient w x + w x • D.gradient w x at oR
  simp only [← pow_two, dkF, eJt] at oR
  have fFq : g.inner x (D.gradient Q x) (D.gradient Q x) =
      4 * w x ^ 2 * g.inner x (D.gradient w x) (D.gradient w x) := by
    rw [oR]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have d4c := D.jkz hT x
  change g.inner x (D.gradient Q x) (D.gradient Q x) ≤ 4 * Q x * A at d4c
  rw [fFq] at d4c
  change g.inner x (D.gradient w x) (D.gradient w x) ≤ A
  apply (mul_le_mul_iff_right₀ (show 0 < 4 * w x ^ 2 from
    mul_pos (by norm_num) (sq_pos_of_pos (ar3 x)))).mp
  nlinarith only [d4c, congrArg (fun z => 4 * z * A) (dkF x), mul_nonneg hε.le hA]
end PoincareMT.aO
end
end
section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g h : RiemannianMetric n (Qa ℝ (Fin n))}
lemma s03
    (D : aO g) (D' : aO h)
    (F : Qk (Qa ℝ (Fin n)) (Qa ℝ (Fin n)))
    (hF : Qq ℝ ∞ F F.source) (hFi : Qq ℝ ∞ F.symm F.target)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U) (hsub : U ⊆ F.target)
    (d7 : ∀ y ∈ U, h.jd y = g.c7 F.symm y)
    (ai3 : ∀ x ∈ F.source, ∀ i : Fin n,
      D.laplacian (fun z : Qa ℝ (Fin n) => F z i) x = 0)
    {x : Qa ℝ (Fin n)} (hx : x ∈ U) (i : Fin n) :
    D'.laplacian (fun y : Qa ℝ (Fin n) => y i) x = 0 := by
  have hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) F.symm y).IsInvertible := by
    filter_upwards [hU.mem_nhds hx] with y hy
    apply g.jjY
    intro v hv
    rw [← d7 y hy]
    exact h.pos y v hv
  have aMg : ∀ᶠ y in 𝓝 x, ∀ a b : Qc (𝓡 n) y,
      h.inner y a b = g.inner (F.symm y)
        (mfderiv (𝓡 n) (𝓡 n) F.symm y a) (mfderiv (𝓡 n) (𝓡 n) F.symm y b) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    intro a b
    exact congrArg (fun B => B a b) (d7 y hy)
  have s1c := (hFi.contDiffAt (F.open_target.mem_nhds (hsub hx))).contMDiffAt
  have hu : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun z : Qa ℝ (Fin n) => F z i) (F.symm x) := by
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp _
      (hF.contDiffAt (F.open_source.mem_nhds (F.map_target (hsub hx))))).contMDiffAt
  have heq : (fun z : Qa ℝ (Fin n) => z i) =ᶠ[𝓝 x]
      ((fun z : Qa ℝ (Fin n) => F z i) ∘ F.symm) := by
    filter_upwards [F.open_target.mem_nhds (hsub hx)] with y hy
    simp only [Function.comp_apply, F.right_inv hy]
  rw [D'.aUf heq,
    D'.b89 D s1c hinv aMg hu]
  exact ai3 _ (F.map_target (hsub hx)) i
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ}
lemma s02
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (F : Qk (Qa ℝ (Fin n)) (Qa ℝ (Fin n)))
    (hF : Qq ℝ ∞ F F.source)
    (lZ : ∀ x ∈ F.source,
      ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))‖ ≤ 1 / 2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ x ∈ F.source, ∀ v : Qa ℝ (Fin n),
      a * ‖v‖ ^ 2 ≤ g.inner x v v ∧ g.inner x v v ≤ b * ‖v‖ ^ 2)
    {x : Qa ℝ (Fin n)} (hx : x ∈ F.target) (v : Qa ℝ (Fin n)) :
    (4 * a / 9) * ‖v‖ ^ 2 ≤ g.c7 F.symm x v v ∧
      g.c7 F.symm x v v ≤ (4 * b) * ‖v‖ ^ 2 := by
  have h := atf.s0p F hF lZ hx v
  have hl : (4 / 9 : ℝ) * ‖v‖ ^ 2 ≤ ‖fderiv ℝ F.symm x v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖fderiv ℝ F.symm x v‖ - (2 / 3 : ℝ) * ‖v‖),
      mul_nonneg (sub_nonneg.mpr h.1) (norm_nonneg v)]
  have hu : ‖fderiv ℝ F.symm x v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2)
      (add_nonneg (norm_nonneg (fderiv ℝ F.symm x v))
        (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (norm_nonneg v)))]
  have hg := hbound (F.symm x) (F.map_target hx) (fderiv ℝ F.symm x v)
  have hval : g.c7 F.symm x v v = g.inner (F.symm x)
      (fderiv ℝ F.symm x v) (fderiv ℝ F.symm x v) := by
    change g.inner _ (mfderiv _ _ _ _ _) (mfderiv _ _ _ _ _) = _
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hval]
  constructor
  · calc
      _ = a * ((4 / 9 : ℝ) * ‖v‖ ^ 2) := by ring
      _ ≤ a * ‖fderiv ℝ F.symm x v‖ ^ 2 := mul_le_mul_of_nonneg_left hl ha
      _ ≤ _ := hg.1
  · calc
      _ ≤ b * ‖fderiv ℝ F.symm x v‖ ^ 2 := hg.2
      _ ≤ b * (4 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hu hb
      _ = _ := by ring
end PoincareMT.RiemannianMetric
namespace PoincareMT.atf
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
end PoincareMT.atf
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
lemma jjZ (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    |D.e4 x u v| ≤ (n : ℝ) * D.iQ x *
      g.cV x u * g.cV x v := by
  let : Bundle.RiemannianBundle
      (Qc (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hb (i) : g.cV x (b i) = 1 := by
    change Real.sqrt (inner ℝ (b i) (b i)) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one]
    norm_num
  have hdim : Module.finrank ℝ (Qc (𝓡 n) x) = n := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace]
    simp
  calc
    |D.e4 x u v| = |∑ i, D.jW x u (b i) v (b i)| := rfl
    _ ≤ ∑ i, |D.jW x u (b i) v (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, D.iQ x * g.cV x u * g.cV x v := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [hb, mul_one] using D.jf7 x u (b i) v (b i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
      ring
lemma sZ3 (D : aO g)
    (x : Qa ℝ (Fin n)) {b K : ℝ} (hb : 0 ≤ b)
    (j4 : ∀ v : Qa ℝ (Fin n), g.inner x v v ≤ b * ‖v‖ ^ 2)
    (kq : D.iQ x ≤ K) (u v : Qa ℝ (Fin n)) :
    |D.e4 x u v| ≤ (n : ℝ) * K * b * ‖u‖ * ‖v‖ := by
  have hN : 0 ≤ D.iQ x := Real.sqrt_nonneg _
  have hK : 0 ≤ K := hN.trans kq
  have hnu : 0 ≤ g.cV x u := Real.sqrt_nonneg _
  have hnv : 0 ≤ g.cV x v := Real.sqrt_nonneg _
  have hnorm (w : Qa ℝ (Fin n)) :
      g.cV x w ≤ Real.sqrt b * ‖w‖ := by
    have h := Real.sqrt_le_sqrt (j4 w)
    simpa only [RiemannianMetric.cV, Real.sqrt_mul hb,
      Real.sqrt_sq (norm_nonneg w)] using h
  calc
    _ ≤ (n : ℝ) * D.iQ x * g.cV x u * g.cV x v :=
      D.jjZ x u v
    _ ≤ (n : ℝ) * K * (Real.sqrt b * ‖u‖) * (Real.sqrt b * ‖v‖) := by
      gcongr <;> exact hnorm _
    _ = (n : ℝ) * K * (Real.sqrt b * Real.sqrt b) * ‖u‖ * ‖v‖ := by ring
    _ = _ := by rw [Real.mul_self_sqrt hb]
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set VectorField
namespace PoincareMT.aO
variable {n : ℕ} {M N : Type*} [Qd M] [Qd N]
  [Qg (Qa ℝ (Fin n)) M]
  [Qg (Qa ℝ (Fin n)) N]
  [Qh (𝓡 n) ∞ M] [Qh (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem nQa
    (D : aO g) (D' : aO h) {f : M → N} {x : M}
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : Qc (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {X Y Z : (y : N) → Qc (𝓡 n) y}
    (hX : Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X) (f x))
    (hY : Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) (f x))
    (hZ : Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Z) (f x)) :
    D.abO (mpullback (𝓡 n) (𝓡 n) f X)
        (mpullback (𝓡 n) (𝓡 n) f Y) (mpullback (𝓡 n) (𝓡 n) f Z) x =
      mpullback (𝓡 n) (𝓡 n) f (D'.abO X Y Z) x := by
  have : Qh (𝓡 n) (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qh (𝓡 n) 2 M)
  have : Qh (𝓡 n) (minSmoothness ℝ 2) N := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qh (𝓡 n) 2 N)
  let P := mpullback (𝓡 n) (𝓡 n) f
  have hP {W : (y : N) → Qc (𝓡 n) y}
      (hW : Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) (f x)) :
      Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (P W)) x :=
    hW.mpullback_vectorField_preimage hf hinv.self_of_nhds (by simp)
  have heq (V W : (y : N) → Qc (𝓡 n) y)
      (hW : Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) (f x)) :
      D.aiR (P V) (P W) =ᶠ[𝓝 x]
        P (D'.aiR V W) := by
    have hd := hf.continuousAt.eventually
      (bHI hW)
    have hf2 := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (2 : ℕ∞ω) ≠ ∞)).mp
      (hf.of_le (by norm_cast : (2 : ℕ∞ω) ≤ ∞))
    filter_upwards [hf2, hinv.eventually_nhds, d7.eventually_nhds, hd]
      with y hy hi hm hw
    change D.connection (P W) y (P V y) = _
    rw [D.nQb D' hy hi hm hw]
    simp only [P, mpullback_apply, hi.self_of_nhds.self_apply_inverse,
      aiR]
  have hiter (V W : (y : N) → Qc (𝓡 n) y)
      (hV : Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) (f x))
      (hW : Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) (f x))
      (v : Qc (𝓡 n) x) :
      D.connection (D.aiR (P V) (P W)) x v =
        (mfderiv (𝓡 n) (𝓡 n) f x).inverse
          (D'.connection (D'.aiR V W) (f x)
            (mfderiv (𝓡 n) (𝓡 n) f x v)) := by
    have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((D.aPr (hP hV) (hP hW)).mdifferentiableAt
        (by simp))
      ((hP (D'.aPr hV hW)).mdifferentiableAt
        (by simp)) (by simp) (heq V W hW)
    rw [congrArg (fun L => L v) hc]
    exact D.bZP D' hf hinv d7
      ((D'.aPr hV hW).mdifferentiableAt (by simp)) v
  have hbr := mpullback_mlieBracket (hX.mdifferentiableAt (by simp))
    (hY.mdifferentiableAt (by simp)) hf
      (by simp only [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  change D.connection (D.aiR (P Y) (P Z)) x (P X x) -
      D.connection (D.aiR (P X) (P Z)) x (P Y x) -
      D.connection (P Z) x (mlieBracket (𝓡 n) (P X) (P Y) x) = _
  rw [hiter Y Z hY hZ, hiter X Z hX hZ, ← hbr,
    D.bZP D' hf hinv d7
      (hZ.mdifferentiableAt (by simp))]
  simp only [P, mpullback_apply, hinv.self_of_nhds.self_apply_inverse,
    abO, map_sub]
  rfl
section kIV
variable {gE : RiemannianMetric n (Qa ℝ (Fin n))}
theorem jf4
    (D : aO gE) (D' : aO h)
    {f : Qa ℝ (Fin n) → N} {x : Qa ℝ (Fin n)}
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : Qa ℝ (Fin n),
      gE.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    (u v w : Qa ℝ (Fin n)) :
    D.curvature x u v w = (mfderiv (𝓡 n) (𝓡 n) f x).inverse
      (D'.curvature (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
        (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)) := by
  let A := mfderiv (𝓡 n) (𝓡 n) f x
  let V := fun a : Qa ℝ (Fin n) =>
    FiberBundle.extend (Qa ℝ (Fin n)) (A a)
  have hV (a : Qa ℝ (Fin n)) :
      Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (V a)) (f x) :=
    FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (A a)
  have hP (a : Qa ℝ (Fin n)) :
      ContDiffAt ℝ ∞ (mpullback (𝓡 n) (𝓡 n) f (V a)) x :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mp
      ((hV a).mpullback_vectorField_preimage hf hinv.self_of_nhds (by simp))
  have ht := D.nQa D' hf hinv d7 (hV u) (hV v) (hV w)
  rw [D.kIG (hP u) (hP v) (hP w)] at ht
  simpa only [V, A, mpullback_apply, FiberBundle.extend_apply_self,
    hinv.self_of_nhds.inverse_apply_self, curvature] using ht
theorem cqU
    (D : aO gE) (D' : aO h)
    {f : Qa ℝ (Fin n) → N} {x : Qa ℝ (Fin n)}
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : Qa ℝ (Fin n),
      gE.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    (u v w z : Qa ℝ (Fin n)) :
    D.jW x u v w z = D'.jW (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v)
      (mfderiv (𝓡 n) (𝓡 n) f x w) (mfderiv (𝓡 n) (𝓡 n) f x z) := by
  unfold jW
  rw [D.jf4 D' hf hinv d7,
    d7.self_of_nhds, hinv.self_of_nhds.self_apply_inverse]
theorem em8
    (D : aO gE) (D' : aO h)
    {f : Qa ℝ (Fin n) → N} {x : Qa ℝ (Fin n)}
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : Qa ℝ (Fin n),
      gE.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v)) :
    D.iQ x = D'.iQ (f x) := by
  obtain ⟨e, he⟩ := hinv.self_of_nhds
  obtain ⟨B, hB⟩ := D.bRY x
  symm
  apply D'.sCh D (f x) x e.symm.toLinearEquiv
    _ _ B hB
  · intro u v
    rw [d7.self_of_nhds, ← he]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.apply_symm_apply]
  · intro u v w z
    rw [D.cqU D' hf hinv d7, ← he]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.apply_symm_apply]
end kIV
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qd M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem dxl
    {V : Type*} [Qb V] [Qw ℝ V]
    (x y : V) (hxy : LinearIndependent ℝ ![x, y]) :
    ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
      (inner ℝ (a • x + b • y) (a • x + b • y) : ℝ) = 1 ∧
      (inner ℝ (c • x + d • y) (c • x + d • y) : ℝ) = 1 ∧
      (inner ℝ (a • x + b • y) (c • x + d • y) : ℝ) = 0 := by
  classical
  have hx0 : x ≠ 0 := by
    intro h
    rw [linearIndependent_fin2] at hxy
    exact hxy.2 0 (by simp [h])
  have hxx : (0 : ℝ) < inner ℝ x x := real_inner_self_pos.2 hx0
  have sCB : (inner ℝ x x : ℝ) ≠ 0 := ne_of_gt hxx
  set μ : ℝ := (inner ℝ x y : ℝ) / (inner ℝ x x : ℝ) with hμ
  set z : V := y - μ • x with hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [hz] at h
    exact ((LinearIndependent.pair_iff' hx0).mp hxy) μ (sub_eq_zero.mp h).symm
  have hzz : (0 : ℝ) < inner ℝ z z := real_inner_self_pos.2 hz0
  have hxz : (inner ℝ x z : ℝ) = 0 := by
    rw [hz, inner_sub_right, real_inner_smul_right, hμ,
      div_mul_cancel₀ _ sCB, sub_self]
  set nx : ℝ := Real.sqrt (inner ℝ x x : ℝ)
  set nz : ℝ := Real.sqrt (inner ℝ z z : ℝ)
  have aeW4 : 0 < nx := Real.sqrt_pos.2 hxx
  have aeW5 : 0 < nz := Real.sqrt_pos.2 hzz
  have sCC : nx * nx = (inner ℝ x x : ℝ) := Real.mul_self_sqrt hxx.le
  have sCD : nz * nz = (inner ℝ z z : ℝ) := Real.mul_self_sqrt hzz.le
  have hxe : (nx⁻¹ • x + (0 : ℝ) • y) = nx⁻¹ • x := by simp
  have hye : (-(nz⁻¹ * μ) • x + nz⁻¹ • y) = nz⁻¹ • z := by
    rw [hz, smul_sub, smul_smul]
    module
  refine ⟨nx⁻¹, 0, -(nz⁻¹ * μ), nz⁻¹, ?_, ?_, ?_, ?_⟩
  · have hd : nx⁻¹ * nz⁻¹ - 0 * (-(nz⁻¹ * μ)) = nx⁻¹ * nz⁻¹ := by ring
    rw [hd]
    positivity
  · rw [hxe, real_inner_smul_left, real_inner_smul_right, ← sCC]
    field_simp
  · rw [hye, real_inner_smul_left, real_inner_smul_right, ← sCD]
    field_simp
  · rw [hxe, hye, real_inner_smul_left, real_inner_smul_right, hxz]
    ring
private lemma kIW
    (D : aO g)
    {X Y Z : (x : M) → Qc (𝓡 n) x} {x : M}
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x) :
    g.inner x (D.abO X Y Z x) (Z x) = 0 := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let h : M → ℝ := fun q => g.inner q (Z q) (Z q)
  have hh : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ h x := hZ.inner_bundle hZ
  have sCE := D.aPr hX hZ
  have sCF := D.aPr hY hZ
  have heq (W : (x : M) → Qc (𝓡 n) x)
      (hW : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) x) :
      (fun q => g.inner q (D.aiR W Z q) (Z q)) =ᶠ[𝓝 x]
        (fun q => (1 / 2 : ℝ) * mvfderiv (𝓡 n) h q (W q)) := by
    filter_upwards [bHI hW,
      bHI hZ] with q hWq hZq
    have hc := D.mvfderiv_inner W hZq hZq
    dsimp [h]
    rw [g.symm q (Z q) (D.aiR W Z q)] at hc
    linarith [hc]
  have hψX : mvfderiv (𝓡 n)
      (fun q => g.inner q (D.aiR X Z q) (Z q)) x (Y x) =
      (1 / 2 : ℝ) * mvfderiv (𝓡 n) (fun q => mvfderiv (𝓡 n) h q (X q)) x (Y x) := by
    rw [Poincare.aMc (heq X hX)]
    simp only [PoincareMT.bsq]
  have hψY : mvfderiv (𝓡 n)
      (fun q => g.inner q (D.aiR Y Z q) (Z q)) x (X x) =
      (1 / 2 : ℝ) * mvfderiv (𝓡 n) (fun q => mvfderiv (𝓡 n) h q (Y q)) x (X x) := by
    rw [Poincare.aMc (heq Y hY)]
    simp only [PoincareMT.bsq]
  have hI1 := D.mvfderiv_inner Y
    (sCE.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))
  have hI2 := D.mvfderiv_inner X
    (sCF.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))
  have hcomm := Poincare.Manifold.VectorField.jed
    X Y x hh (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  have hφ := D.mvfderiv_inner (VectorField.mlieBracket (𝓡 n) X Y)
    (hZ.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))
  rw [hψX] at hI1
  rw [hψY] at hI2
  rw [hcomm] at hφ
  simp only [aiR] at hI1 hI2 hφ
  unfold abO
  change g.inner x
    (D.connection (D.aiR Y Z) x (X x) -
      D.connection (D.aiR X Z) x (Y x) -
      D.connection Z x (VectorField.mlieBracket (𝓡 n) X Y x)) (Z x) = 0
  simp only [map_sub, sub_apply]
  rw [g.symm x (Z x) (D.connection Z x (VectorField.mlieBracket (𝓡 n) X Y x))] at hφ
  rw [g.symm x (D.connection Z x (X x)) (D.connection Z x (Y x))] at hI1
  linarith
private lemma sCI
    (D : aO g)
    {X Y Z W : (x : M) → Qc (𝓡 n) x} {x : M}
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x)
    (hW : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) x) :
    D.abO X Y (Z + W) x =
      D.abO X Y Z x + D.abO X Y W x := by
  have hZW := hZ.add_section hW
  have hYZ := D.aPr hY hZ
  have hYW := D.aPr hY hW
  have sCJ := D.aPr hY hZW
  have sCK : (fun y => D.connection (Z + W) y (Y y)) =ᶠ[𝓝 x]
      (fun y => D.connection Z y (Y y)) + (fun y => D.connection W y (Y y)) := by
    filter_upwards [bHI hZ,
      bHI hW] with y hyZ hyW
    exact congrArg (fun L => L (Y y)) (D.connection.isCovariantDerivativeOn.add hyZ hyW)
  have jf5 := D.connection.isCovariantDerivativeOn.congr_of_eventuallyEq
    (sCJ.mdifferentiableAt (by simp))
    ((hYZ.add_section hYW).mdifferentiableAt (by simp)) Filter.univ_mem sCK
  have kIX : (fun y => D.connection (Z + W) y (X y)) =ᶠ[𝓝 x]
      (fun y => D.connection Z y (X y)) + (fun y => D.connection W y (X y)) := by
    filter_upwards [bHI hZ,
      bHI hW] with y hyZ hyW
    exact congrArg (fun L => L (X y)) (D.connection.isCovariantDerivativeOn.add hyZ hyW)
  have fDl := D.connection.isCovariantDerivativeOn.congr_of_eventuallyEq
    (D.aPr hX hZW |>.mdifferentiableAt (by simp))
    ((D.aPr hX hZ |>.add_section
      (D.aPr hX hW)).mdifferentiableAt (by simp))
    Filter.univ_mem kIX
  have hbr := D.connection.isCovariantDerivativeOn.add
    (hZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))
  have sCL := D.connection.isCovariantDerivativeOn.add
    (hYZ.mdifferentiableAt (by simp)) (hYW.mdifferentiableAt (by simp))
  have sCM := D.connection.isCovariantDerivativeOn.add
    (D.aPr hX hZ |>.mdifferentiableAt (by simp))
    (D.aPr hX hW |>.mdifferentiableAt (by simp))
  unfold abO
  change D.connection (D.aiR Y (Z + W)) x (X x) -
      D.connection (D.aiR X (Z + W)) x (Y x) -
      D.connection (Z + W) x (VectorField.mlieBracket (𝓡 n) X Y x) =
    (D.connection (D.aiR Y Z) x (X x) -
      D.connection (D.aiR X Z) x (Y x) -
      D.connection Z x (VectorField.mlieBracket (𝓡 n) X Y x)) +
    (D.connection (D.aiR Y W) x (X x) -
      D.connection (D.aiR X W) x (Y x) -
      D.connection W x (VectorField.mlieBracket (𝓡 n) X Y x))
  rw [congrArg (fun L => L (X x)) jf5,
    congrArg (fun L => L (Y x)) fDl,
    congrArg (fun L => L (VectorField.mlieBracket (𝓡 n) X Y x)) hbr,
    congrArg (fun L => L (X x)) sCL,
    congrArg (fun L => L (Y x)) sCM]
  simp only [ContinuousLinearMap.add_apply, LinearMap.add_apply, add_apply]
  module
private lemma sCN
    (D : aO g)
    (X Y Z : (x : M) → Qc (𝓡 n) x) (x : M) :
    D.abO X Y Z x = -D.abO Y X Z x := by
  unfold abO
  have hbr : VectorField.mlieBracket (𝓡 n) Y X x =
      -VectorField.mlieBracket (𝓡 n) X Y x := by
    simpa only [Pi.neg_apply] using
      congrArg (fun F => F x) (VectorField.mlieBracket_swap (I := 𝓡 n) (V := Y) (W := X))
  rw [hbr]
  simp only [map_neg]
  module
theorem awa
    (D : aO g) (x : M)
    (u v w z : Qc (𝓡 n) x) :
    D.jW x u v w z = -D.jW x v u w z := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  unfold jW curvature
  rw [sCN]
  change inner ℝ (-D.abO
      (FiberBundle.extend (Qa ℝ (Fin n)) v)
      (FiberBundle.extend (Qa ℝ (Fin n)) u)
      (FiberBundle.extend (Qa ℝ (Fin n)) z) x) w = _
  change inner ℝ (-D.abO
      (FiberBundle.extend (Qa ℝ (Fin n)) v)
      (FiberBundle.extend (Qa ℝ (Fin n)) u)
      (FiberBundle.extend (Qa ℝ (Fin n)) z) x) w =
    -inner ℝ (D.abO
      (FiberBundle.extend (Qa ℝ (Fin n)) v)
      (FiberBundle.extend (Qa ℝ (Fin n)) u)
      (FiberBundle.extend (Qa ℝ (Fin n)) z) x) w
  rw [inner_neg_left]
theorem gk2
    (D : aO g) (x : M)
    (u v : Qc (𝓡 n) x)
    (acN : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 = 0) :
    D.oH x u v = 0 := by
  unfold oH
  rw [acN, div_zero]
theorem ayW
    (D : aO g) (x : M)
    (u v w z : Qc (𝓡 n) x) :
    D.jW x u v w z = -D.jW x u v z w := by
  let X := FiberBundle.extend (Qa ℝ (Fin n)) u
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) v
  let Z := FiberBundle.extend (Qa ℝ (Fin n)) w
  let W := FiberBundle.extend (Qa ℝ (Fin n)) z
  have hX := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) u
  have hY := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) v
  have hZ := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) w
  have hW := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) z
  have hZW := sCI D hX hY hZ hW
  have aeW6 := kIW D hX hY hZ
  have aeW7 := kIW D hX hY hW
  have nQd := kIW D hX hY (hZ.add_section hW)
  rw [hZW] at nQd
  simp only [Pi.add_apply, map_add, add_apply, ContinuousLinearMap.add_apply] at nQd
  have mD :
      g.inner x (D.abO X Y Z x) (W x) =
        -g.inner x (D.abO X Y W x) (Z x) := by
    linarith
  have bn2 :
      g.inner x (D.abO X Y W x) (Z x) =
        -g.inner x (D.abO X Y Z x) (W x) := by
    linarith [mD]
  unfold jW curvature
  simpa [X, Y, Z, W] using bn2
theorem ceb
    (D : aO g) (x : M) (p q y r z) :
    D.jW x (p + q) y r z =
      D.jW x p y r z + D.jW x q y r z := by
  have h := congrArg (fun L => L r)
    ((D.a3N x y z).map_add p q)
  simpa only [bEt, LinearMap.add_apply] using h
theorem bnX
    (D : aO g) (x : M) (c : ℝ) (p y r z) :
    D.jW x (c • p) y r z = c * D.jW x p y r z := by
  have h := congrArg (fun L => L r)
    ((D.a3N x y z).map_smul c p)
  simpa only [bEt, LinearMap.smul_apply,
    smul_eq_mul, RingHom.id_apply] using h
theorem cx2
    (D : aO g) (x : M) (p y r z w) :
    D.jW x p y (r + w) z =
      D.jW x p y r z + D.jW x p y w z := by
  have h := (D.a3N x y z p).map_add r w
  simpa only [bEt, LinearMap.add_apply] using h
theorem bN8
    (D : aO g) (x : M) (c : ℝ) (p y r z) :
    D.jW x p y (c • r) z = c * D.jW x p y r z := by
  have h := (D.a3N x y z p).map_smul c r
  simpa only [bEt, smul_eq_mul,
    RingHom.id_apply] using h
theorem cki
    (D : aO g) (x : M) (p q y r z) :
    D.jW x p (q + y) r z =
      D.jW x p q r z + D.jW x p y r z := by
  have hpy := D.awa x p (q + y) r z
  have hq := D.awa x p q r z
  have hy := D.awa x p y r z
  have h := D.ceb x q y p r z
  rw [hpy, h, hq, hy]
  ring
theorem bxr
    (D : aO g) (x : M) (c : ℝ) (p q r z) :
    D.jW x p (c • q) r z = c * D.jW x p q r z := by
  have hp := D.awa x p (c • q) r z
  have hq := D.awa x p q r z
  have h := D.bnX x c q p r z
  rw [hp, h, hq]
  ring
theorem b8Z
    (D : aO g) (x : M) (p q r z w) :
    D.jW x p q r (z + w) =
      D.jW x p q r z + D.jW x p q r w := by
  have hz := D.ayW x p q r z
  have hw := D.ayW x p q r w
  have hzw := D.ayW x p q r (z + w)
  have h := D.cx2 x p q z r w
  rw [hzw, h, hz, hw]
  ring
theorem bst
    (D : aO g) (x : M) (c : ℝ) (p q r z) :
    D.jW x p q r (c • z) = c * D.jW x p q r z := by
  have hz := D.ayW x p q r z
  have hcz := D.ayW x p q r (c • z)
  have h := D.bN8 x c p q z r
  rw [hcz, h, hz]
  ring
theorem cec
    (D : aO g) (x : M) (p r z) :
    D.jW x p p r z = 0 := by
  have h := D.awa x p p r z
  linarith
theorem cGe
    (D : aO g) (x : M) (p q r) :
    D.jW x p q r r = 0 := by
  have h := D.ayW x p q r r
  linarith
private theorem sCO
    (D : aO g) (x : M) :
    ∃ A : MultilinearMap ℝ (fun _ : Fin 4 => Qc (𝓡 n) x) ℝ,
      ∀ v, D.jW x (v 0) (v 1) (v 2) (v 3) = A v := by
  let A : MultilinearMap ℝ (fun _ : Fin 4 => Qc (𝓡 n) x) ℝ :=
    { toFun := fun v => D.jW x (v 0) (v 1) (v 2) (v 3)
      map_update_add' := by
        classical
        intro _ v i a b
        fin_cases i
        · simpa [Function.update, Fin.ext_iff] using
            D.ceb x a b (v 1) (v 2) (v 3)
        · simpa [Function.update, Fin.ext_iff] using
            D.cki x (v 0) a b (v 2) (v 3)
        · simpa [Function.update, Fin.ext_iff] using
            D.cx2 x (v 0) (v 1) a (v 3) b
        · simpa [Function.update, Fin.ext_iff] using
            D.b8Z x (v 0) (v 1) (v 2) a b
      map_update_smul' := by
        classical
        intro _ v i c a
        fin_cases i
        · simpa [Function.update, Fin.ext_iff] using
            D.bnX x c a (v 1) (v 2) (v 3)
        · simpa [Function.update, Fin.ext_iff] using
            D.bxr x c (v 0) a (v 2) (v 3)
        · simpa [Function.update, Fin.ext_iff] using
            D.bN8 x c (v 0) (v 1) a (v 3)
        · simpa [Function.update, Fin.ext_iff] using
            D.bst x c (v 0) (v 1) (v 2) a }
  exact ⟨A, by intro v; rfl⟩
theorem jf6
    (D : aO g) (x : M)
    (hsec : ∀ u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 ≤ D.oH x u v)
    (u v : Qc (𝓡 n) x) :
    0 ≤ D.jW x u v u v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  by_cases hxy : LinearIndependent ℝ ![u, v]
  · obtain ⟨a, b, c, d, hdet, hp, hq, hpq⟩ :=
      dxl u v hxy
    have hnum : D.jW x (a • u + b • v) (c • u + d • v)
        (a • u + b • v) (c • u + d • v) =
        (a * d - b * c) ^ 2 * D.jW x u v u v := by
      simp only [ceb, cki,
        cx2, b8Z,
        bnX, bxr,
        bN8, bst,
        cec, cGe]
      rw [awa, ayW,
        D.awa x v u u v]
      ring
    have hh := hsec (a • u + b • v) (c • u + d • v) hp hq hpq
    unfold oH at hh
    change 0 ≤ D.jW x (a • u + b • v) (c • u + d • v)
      (a • u + b • v) (c • u + d • v) /
      (inner ℝ (a • u + b • v) (a • u + b • v) *
        inner ℝ (c • u + d • v) (c • u + d • v) -
        inner ℝ (a • u + b • v) (c • u + d • v) ^ 2) at hh
    rw [hp, hq, hpq, hnum] at hh
    norm_num only [one_mul, zero_pow, sub_zero, div_one] at hh
    exact nonneg_of_mul_nonneg_right hh (sq_pos_of_ne_zero hdet)
  · rw [linearIndependent_fin2] at hxy
    by_cases hv : v = 0
    · rw [hv]
      have hz := D.bxr x 0 u 0 u 0
      simpa only [zero_smul, zero_mul] using hz.ge
    · obtain ⟨c, hc⟩ : ∃ c : ℝ, c • v = u := by
        by_contra hn
        push Not at hn
        exact hxy ⟨hv, hn⟩
      rw [← hc, bnX, cec]
      simp
theorem dMz
    (D : aO g) (x : M)
    (u v : Qc (𝓡 n) x) :
    |D.oH x u v| ≤ D.iQ x := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := sCO D x
  by_cases hxy : LinearIndependent ℝ ![u, v]
  · obtain ⟨a, b, c, d, hdet, hx1, hy1, hxy0⟩ :=
      dxl u v hxy
    let p := a • u + b • v
    let q := c • u + d • v
    have hnum : D.jW x p q p q =
        (a * d - b * c) ^ 2 * D.jW x u v u v := by
      simp only [p, q, ceb, cki,
        cx2, b8Z,
        bnX, bxr,
        bN8, bst,
        cec, cGe]
      rw [awa, ayW,
        D.awa x v u u v]
      ring
    have acN : g.inner x p p * g.inner x q q - (g.inner x p q) ^ 2 =
        (a * d - b * c) ^ 2 *
          (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) := by
      change ((inner ℝ p p) * inner ℝ q q - (inner ℝ p q) ^ 2) =
        (a * d - b * c) ^ 2 *
          (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2)
      simp only [p, q, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm]
      ring
    have apo : D.oH x p q = D.oH x u v := by
      unfold oH
      rw [hnum, acN]
      field_simp [hdet]
    have hp1 : g.inner x p p = 1 := by
      change inner ℝ p p = 1
      simpa [p] using hx1
    have hq1 : g.inner x q q = 1 := by
      change inner ℝ q q = 1
      simpa [q] using hy1
    have hpq : g.inner x p q = 0 := by
      change inner ℝ p q = 0
      simpa [p, q] using hxy0
    have hsec : D.oH x p q = D.jW x p q p q := by
      unfold oH
      rw [hp1, hq1, hpq]
      simp
    have sCP : g.cV x p = 1 := by
      change Real.sqrt (g.inner x p p) = 1
      rw [hp1, Real.sqrt_one]
    have bHB : g.cV x q = 1 := by
      change Real.sqrt (g.inner x q q) = 1
      rw [hq1, Real.sqrt_one]
    have hbound := PoincareMT.aO.kIY
      D x A hA p q p q
    have aWT : |D.jW x p q p q| ≤ D.iQ x := by
      simpa [sCP, bHB] using hbound
    rw [← apo, hsec]
    exact aWT
  · rw [linearIndependent_fin2] at hxy
    have acN : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 = 0 := by
      by_cases hv : v = 0
      · simp [hv]
      · obtain ⟨k, hk⟩ : ∃ k : ℝ, k • v = u := by
          by_contra hn
          push_neg at hn
          exact (hxy ⟨hv, hn⟩).elim
        rw [← hk]
        change inner ℝ (k • v) (k • v) * inner ℝ v v -
          (inner ℝ (k • v) v) ^ 2 = 0
        simp only [real_inner_smul_left, real_inner_smul_right]
        ring
    rw [D.gk2 x u v acN]
    simp
    unfold iQ
    positivity
theorem nQe
    (D : aO g) (x : M)
    (u v : Qc (𝓡 n) x) (k : ℝ)
    (hk : D.iQ x ≤ k) :
    |D.oH x u v| ≤ max 1 k := by
  exact (D.dMz x u v).trans
    (hk.trans (le_max_right 1 k))
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qd M] [T3Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem kTV (k : ℕ) {ε a : ℝ}
    (hε : 0 < ε) (ha : 0 < a) :
    ∃ ξ δ : ℝ, 0 < ξ ∧ 0 < δ ∧ ξ + k * δ / 2 ≤ ε ∧
      2 * ξ + 2 * k * δ < a := by
  let ξ := min (ε / 2) (a / 8)
  have hξ : 0 < ξ := lt_min (half_pos hε) (by positivity)
  obtain ⟨δ, hδ, hb⟩ := exists_pos_mul_lt
    (lt_min (half_pos hε) (by positivity : 0 < a / 4)) (2 * ((k : ℝ) + 1))
  have hbε := hb.trans_le (min_le_left _ _)
  have hba := hb.trans_le (min_le_right _ _)
  have hξε : ξ ≤ ε / 2 := min_le_left _ _
  have hξa : ξ ≤ a / 8 := min_le_right _ _
  have hk : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
  refine ⟨ξ, δ, hξ, hδ, ?_, ?_⟩ <;> nlinarith
private theorem kTW (δ : ℝ) (hδ : 0 < δ) (k : ℕ)
    (b ψ : Fin (k + 1) → ℝ) {d ξ a : ℝ}
    (nW : ∃ j, b j ≤ d + ξ)
    (tW : ∀ i, ψ i = 0 → d - ξ + a ≤ b i)
    (o8 : 2 * ξ + 2 * k * δ < a)
    (i : Fin (k + 1)) (hi : ψ i = 0) :
    Poincare.bSn δ hδ k b i = 0 := by
  obtain ⟨j, hj⟩ := nW
  apply Poincare.n9V
  have hmin := Poincare.jnh δ hδ k b j
  have abo := tW i hi
  linarith
theorem tpU (D : aO g)
    {S : Set M} (hS : Qv S) {d : M → ℝ} (hd : ContinuousOn d S)
    {L : M → ℝ} {H : ℝ} (hL : ∀ x ∈ S, 0 ≤ L x)
    (hlocal : ∀ x ∈ S, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ e : ℝ, 0 < e → ∃ f : M → ℝ,
        Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U ∧
        (∀ y ∈ U, |f y - d y| ≤ e) ∧
        (∀ y ∈ U, g.cV y (D.gradient f y) ≤ L y) ∧
        ∀ y ∈ U, ∀ v : Qc (𝓡 n) y,
          D.k8 f y v v ≤ H * g.inner y v v)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ rho : M → ℝ, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho ∧
      (∀ x ∈ S, |rho x - d x| ≤ ε) ∧
      (∀ x ∈ S, g.cV x (D.gradient rho x) ≤ L x + η) ∧
      ∀ x ∈ S, ∀ v : Qc (𝓡 n) x,
        D.k8 rho x v v ≤ (H + η) * g.inner x v v := by
  classical
  by_cases hSne : S.Nonempty
  swap
  · refine ⟨fun _ => 0, contMDiff_const, ?_, ?_, ?_⟩ <;>
      intro x hx <;> exact False.elim (hSne ⟨x, hx⟩)
  choose U hU hxU akM using fun x : S => hlocal x x.property
  obtain ⟨N, c, ψ, θ, hψ, hθ, hψc, hθc, hψb, hθb, hθU, bBK, bbH⟩ :=
    nL0 (n := n) hS U hU
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have hN : 0 < N := by
    obtain ⟨x, hx⟩ := hSne
    obtain ⟨i, -⟩ := bbH x hx
    exact (Nat.zero_le i.val).trans_lt i.isLt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  choose P hP c8f using fun i =>
    g.g87 (hψ i) (hψc i)
  choose B hB a34 using fun i =>
    D.n9i (hψ i) (hψc i)
  let C := ∑ i, (P i + B i)
  have hPC (i : Fin (k + 1)) : P i ≤ C :=
    (le_add_of_nonneg_right (hB i)).trans
      (Finset.single_le_sum (fun j _ => add_nonneg (hP j) (hB j)) (Finset.mem_univ i))
  have hBC (i : Fin (k + 1)) : B i ≤ C :=
    (le_add_of_nonneg_left (hP i)).trans
      (Finset.single_le_sum (fun j _ => add_nonneg (hP j) (hB j)) (Finset.mem_univ i))
  obtain ⟨a, ha, haC⟩ := exists_pos_mul_lt hη C
  have haP (i : Fin (k + 1)) : a * P i ≤ η := by
    have h := mul_le_mul_of_nonneg_right (hPC i) ha.le
    nlinarith
  have haB (i : Fin (k + 1)) : a * B i ≤ η := by
    have h := mul_le_mul_of_nonneg_right (hBC i) ha.le
    nlinarith
  obtain ⟨ξ, δ, hξ, hδ, yJ, o8⟩ := kTV k hε ha
  choose f hf fb6 cqS hfH using fun i => akM (c i) ξ hξ
  obtain ⟨Q, hQ⟩ := hS.bddAbove_image hd
  let b : Fin (k + 1) → M → ℝ := fun i => dyR (θ i) (ψ i) (f i) Q a
  have hb (i : Fin (k + 1)) : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (b i) :=
    n9T (hU (c i)) (hθ i) (hψ i) (hf i) (hθU i) Q a
  have hbase (i : Fin (k + 1)) (x : M) (hx : x ∈ S) :
      d x - ξ ≤ θ i x * f i x + (1 - θ i x) * Q :=
    n9R (hθb i) (hθU i) hξ.le (fb6 i) (hQ ⟨x, hx, rfl⟩)
  have kTY (i : Fin (k + 1)) (x : M) (hx : x ∈ S) : d x - ξ ≤ b i x := by
    have gqf := mul_nonneg ha.le (sub_nonneg.mpr (hψb i x).2)
    dsimp only [b, dyR]
    linarith [hbase i x hx]
  have kTZ (i : Fin (k + 1)) (x : M) (hx : x ∈ S) (hi : ψ i x = 0) :
      d x - ξ + a ≤ b i x := by
    dsimp only [b, dyR]
    simp only [hi, sub_zero, mul_one]
    linarith [hbase i x hx]
  have aBT (x : M) (hx : x ∈ S) : ∃ i, b i x ≤ d x + ξ := by
    obtain ⟨i, hi⟩ := bbH x hx
    exact ⟨i, n9S (hθU i) (bBK i) (fb6 i)
      hi.self_of_nhds⟩
  let rho : M → ℝ := fun x => Poincare.bH7 δ hδ k (fun i => b i x)
  have jD : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho := fun x =>
    jnf δ hδ k b (fun i => (hb i).contMDiffAt)
  have aaD (x : M) (hx : x ∈ S) (i : Fin (k + 1))
      (hi : Poincare.bSn δ hδ k (fun i => b i x) i ≠ 0) :
      ψ i x ≠ 0 := by
    intro hzero
    exact hi (kTW δ hδ k (fun i => b i x) (fun i => ψ i x)
      (aBT x hx) (fun j hj => kTZ j x hx hj) o8 i hzero)
  have hbounds (x : M) (hx : x ∈ S) (i : Fin (k + 1))
      (hi : Poincare.bSn δ hδ k (fun i => b i x) i ≠ 0) :
      g.cV x (D.gradient (b i) x) ≤ L x + η ∧
      ∀ v : Qc (𝓡 n) x,
        D.k8 (b i) x v v ≤ (H + η) * g.inner x v v := by
    have hxU := jng (hθU i) (bBK i) (aaD x hx i hi)
    have ajQ := D.n9U (Q := Q)
      (hU (c i)) (hθ i) (hψ i) (hf i) (hθU i) (bBK i)
      ha.le (hL x hx) (hP i) (cqS i x hxU) (hfH i x hxU)
      (c8f i x) (a34 i x) (aaD x hx i hi)
    refine ⟨ajQ.1.trans (add_le_add_right (haP i) (L x)), ?_⟩
    intro v
    apply (ajQ.2 v).trans
    apply mul_le_mul_of_nonneg_right (add_le_add_right (haB i) H)
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  refine ⟨rho, jD, ?_, ?_, ?_⟩
  · intro x hx
    have jG := Poincare.n9W δ hδ k (fun i => b i x)
      (fun i => kTY i x hx)
    obtain ⟨i, hi⟩ := aBT x hx
    have j4 := (Poincare.jnh δ hδ k (fun i => b i x) i).trans hi
    have hkδ : 0 ≤ (k : ℝ) * δ / 2 := by positivity
    apply abs_le.mpr
    dsimp only [rho]
    constructor <;> linarith
  · intro x hx
    exact D.n9K δ hδ k b
      (fun i => (hb i).contMDiffAt) (add_nonneg (hL x hx) hη.le)
      (fun i hi => (hbounds x hx i hi).1)
  · intro x hx v
    exact D.n9J δ hδ k b
      (fun i => (hb i).contMDiffAt) v (fun i hi => (hbounds x hx i hi).2 v)
theorem n9O (D : aO g)
    {S : Set M} (hS : Qv S) {d : M → ℝ} (hd : ContinuousOn d S)
    {L H : ℝ} (hL : 0 ≤ L)
    (hlocal : ∀ x ∈ S, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ e : ℝ, 0 < e → ∃ f : M → ℝ,
        Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U ∧
        (∀ y ∈ U, |f y - d y| ≤ e) ∧
        (∀ y ∈ U, g.cV y (D.gradient f y) ≤ L) ∧
        ∀ y ∈ U, ∀ v : Qc (𝓡 n) y,
          D.k8 f y v v ≤ H * g.inner y v v)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ rho : M → ℝ, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho ∧
      (∀ x ∈ S, |rho x - d x| ≤ ε) ∧
      (∀ x ∈ S, g.cV x (D.gradient rho x) ≤ L + η) ∧
      ∀ x ∈ S, ∀ v : Qc (𝓡 n) x,
        D.k8 rho x v v ≤ (H + η) * g.inner x v v := by
  exact D.tpU
    (L := fun _ => L) hS hd (fun _ _ => hL) hlocal hε hη
end PoincareMT.aO
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qd M] [T2Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem tlb (D : aO g)
    {Ω : Set M} (hΩ : IsOpen Ω) {u : ℝ × M → ℝ} {t : ℝ}
    (hu : ∀ y ∈ Ω, Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ u (t, y))
    (hpos : ∀ y ∈ Ω, 0 < u (t, y))
    (alz : ∀ y ∈ Ω, Qt (fun s => u (s, y))
      (D.laplacian (fun z => u (t, z)) y) t) {x : M} (hx : x ∈ Ω) :
    ∃ v : ℝ × M → ℝ,
      (∀ y, Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ v (t, y)) ∧
      (∀ y, 0 < v (t, y)) ∧
      (∀ y, Qt (fun s => v (s, y))
        (D.laplacian (fun z => v (t, z)) y) t) ∧
      ∀ᶠ y in 𝓝 x, ∀ s, v (s, y) = u (s, y) := by
  obtain ⟨χ, _, hχΩ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
    (hΩ.mem_nhds hx)
  let U : ℝ × M → ℝ := fun p => χ p.2 * u p + (1 - χ p.2)
  have hU (y : M) : Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ U (t, y) := by
    by_cases hy : y ∈ Ω
    · have hχ : Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => χ p.2) (t, y) :=
        χ.contMDiffAt.comp (t, y) contMDiffAt_snd
      exact (hχ.mul (hu y hy)).add (contMDiffAt_const.sub hχ)
    · apply (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hχΩ h))
      filter_upwards [(continuous_snd.tendsto (t, y)).eventually hz] with p hp
      simp [U, hp]
  have dlc (y : M) : 0 < U (t, y) := by
    by_cases hy : y ∈ Ω
    · by_cases hz : χ y = 0
      · simp [U, hz]
      have hmul := mul_pos (lt_of_le_of_ne χ.nonneg (Ne.symm hz)) (hpos y hy)
      have hle : χ y ≤ 1 := χ.le_one
      dsimp only [U]
      linarith
    · have hz : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hχΩ h))
      simp [U, hz]
  have hUt : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => U (t, y)) :=
    fun y => (hU y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  let r : M → ℝ := fun y => D.laplacian (fun z => U (t, z)) y -
    deriv (fun s => U (s, y)) t
  have hr : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ r :=
    (D.bBM hUt).sub (fun y =>
      (Poincare.Manifold.cNZ (hU y)).comp y
        (contMDiffAt_const.prodMk contMDiffAt_id))
  let v : ℝ × M → ℝ := fun p => U p + (p.1 - t) * r p.2
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro y
    exact (hU y).add ((contMDiffAt_fst.sub contMDiffAt_const).mul
      ((hr y).comp (t, y) contMDiffAt_snd))
  · intro y
    simpa only [v, sub_self, zero_mul, add_zero] using dlc y
  · intro y
    have hC8 := ((hU y).comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt
    have hdU := (hC8.differentiableAt (by simp)).hasDerivAt
    have hd := hdU.add (((hasDerivAt_id t).sub_const t).mul_const (r y))
    have he : deriv (fun s => U (s, y)) t + 1 * r y =
        D.laplacian (fun z => U (t, z)) y := by dsimp only [r]; ring
    convert hd.congr_deriv he using 1 <;> first | rfl | simp [v]
  · filter_upwards [χ.eventuallyEq_one.eventually_nhds, hΩ.mem_nhds hx] with y hy hyΩ
    have hχy : χ y = 1 := Filter.EventuallyEq.eq_of_nhds hy
    have hUy : (fun s => U (s, y)) = (fun s => u (s, y)) := by
      funext s
      simp [U, hχy]
    have hUs : (fun z => U (t, z)) =ᶠ[𝓝 y] (fun z => u (t, z)) := by
      filter_upwards [hy] with z hz
      simp [U, hz]
    have hr0 : r y = 0 := by
      dsimp only [r]
      rw [D.aUf hUs, hUy, (alz y hyΩ).deriv, sub_self]
    intro s
    simp [v, hr0, congrFun hUy s]
omit [T2Space M] in
private theorem kSZ (D : aO g)
    {f h : M → ℝ} {x : M} (he : f =ᶠ[𝓝 x] h) :
    D.gradient f x = D.gradient h x := by
  unfold gradient
  rw [Poincare.aMc he]
theorem n8v (D : aO g)
    (hn : 0 < n) {k : ℝ}
    (m5 : ∀ x (v : Qc (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : Set M} (hΩ : IsOpen Ω) {u : ℝ × M → ℝ}
    (hu : Qp (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ u (Ioi 0 ×ˢ Ω))
    (hpos : ∀ t, 0 < t → ∀ x ∈ Ω, 0 < u (t, x))
    (alz : ∀ t, 0 < t → ∀ x ∈ Ω, Qt (fun s => u (s, x))
      (D.laplacian (fun y => u (t, y)) x) t) (α : ℝ) :
    let f := fun s y => Real.log (u (s, y))
    let w := fun s y => g.inner y (D.gradient (f s) y) (D.gradient (f s) y)
    let q := fun s y => α * (-D.laplacian (f s) y) + (1 - α) * w s y
    (∀ t, 0 < t → ∀ x ∈ Ω, q t x = w t x - α * deriv (fun s => f s x) t) ∧
    (∀ t, 0 < t → ∀ x ∈ Ω,
      deriv (fun s => q s x) t - D.laplacian (q t) x ≤
        2 * mvfderiv (𝓡 n) (q t) x (D.gradient (f t) x) -
          (2 / (n : ℝ)) * D.laplacian (f t) x ^ 2 + 2 * k * w t x) := by
  let f := fun s y => Real.log (u (s, y))
  let w := fun s y => g.inner y (D.gradient (f s) y) (D.gradient (f s) y)
  let q := fun s y => α * (-D.laplacian (f s) y) + (1 - α) * w s y
  change (∀ t, 0 < t → ∀ x ∈ Ω, q t x = w t x - α * deriv (fun s => f s x) t) ∧
    (∀ t, 0 < t → ∀ x ∈ Ω,
      deriv (fun s => q s x) t - D.laplacian (q t) x ≤
        2 * mvfderiv (𝓡 n) (q t) x (D.gradient (f t) x) -
          (2 / (n : ℝ)) * D.laplacian (f t) x ^ 2 + 2 * k * w t x)
  have hpoint (t : ℝ) (ht : 0 < t) (x : M) (hx : x ∈ Ω) :
      q t x = w t x - α * deriv (fun s => f s x) t ∧
      deriv (fun s => q s x) t - D.laplacian (q t) x ≤
        2 * mvfderiv (𝓡 n) (q t) x (D.gradient (f t) x) -
          (2 / (n : ℝ)) * D.laplacian (f t) x ^ 2 + 2 * k * w t x := by
    obtain ⟨v, hv, alA, tld, iJ⟩ := D.tlb hΩ
      (fun y hy => hu.contMDiffAt ((isOpen_Ioi.prod hΩ).mem_nhds ⟨ht, hy⟩))
      (hpos t ht) (alz t ht) hx
    let F := fun s y => Real.log (v (s, y))
    let W := fun s y => g.inner y (D.gradient (F s) y) (D.gradient (F s) y)
    let Q := fun s y => α * (-D.laplacian (F s) y) + (1 - α) * W s y
    have hF (s : ℝ) : F s =ᶠ[𝓝 x] f s :=
      iJ.mono fun y hy => congrArg Real.log (hy s)
    have hW : W t x = w t x := by
      dsimp only [W, w]
      rw [D.kSZ (hF t)]
    have hQ : ∀ᶠ y in 𝓝 x, ∀ s, Q s y = q s y := by
      filter_upwards [iJ.eventually_nhds] with y hy s
      have he : F s =ᶠ[𝓝 y] f s := hy.mono fun z hz => congrArg Real.log (hz s)
      dsimp only [Q, q, W, w]
      rw [D.aUf he, D.kSZ he]
    have hQt : Q t =ᶠ[𝓝 x] q t := hQ.mono fun y hy => hy t
    have cPx : (fun s => Q s x) = (fun s => q s x) :=
      funext fun s => hQ.self_of_nhds s
    have jdR : (fun s => F s x) = (fun s => f s x) :=
      funext fun s => congrArg Real.log (iJ.self_of_nhds s)
    have hlog := D.tjP hv alA tld
    have hf : ∀ y, Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p => Real.log (v p)) (t, y) :=
      fun y => gpY (hv y) (alA y)
    constructor
    · have hid : Q t x = W t x - α * deriv (fun s => F s x) t := by
        rw [(hlog x).deriv]
        dsimp only [Q, W, F]
        ring
      rwa [hQt.eq_of_nhds, hW, jdR] at hid
    · have hid := D.tju hf hlog α x
      change deriv (fun s => Q s x) t - D.laplacian (Q t) x =
        2 * mvfderiv (𝓡 n) (Q t) x (D.gradient (F t) x) -
          2 * (∑ i, ∑ j, D.k8 (F t) x
            (g.orthonormalBasis x i) (g.orthonormalBasis x j) ^ 2) -
          2 * D.e4 x (D.gradient (F t) x) (D.gradient (F t) x) at hid
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have htrace : D.laplacian (F t) x ^ 2 / (n : ℝ) ≤
          ∑ i, ∑ j, D.k8 (F t) x
            (g.orthonormalBasis x i) (g.orthonormalBasis x j) ^ 2 := by
        apply (div_le_iff₀ hn').mpr
        rw [mul_comm]
        exact D.nSv (F t) x
      have hr := m5 x (D.gradient (F t) x)
      have he : (2 / (n : ℝ)) * D.laplacian (F t) x ^ 2 =
          2 * (D.laplacian (F t) x ^ 2 / (n : ℝ)) := by ring
      have hle : deriv (fun s => Q s x) t - D.laplacian (Q t) x ≤
          2 * mvfderiv (𝓡 n) (Q t) x (D.gradient (F t) x) -
            (2 / (n : ℝ)) * D.laplacian (F t) x ^ 2 + 2 * k * W t x := by
        rw [hid, he]
        dsimp only [W]
        linarith
      rwa [cPx, D.aUf hQt,
        Poincare.aMc hQt, D.kSZ (hF t),
        D.aUf (hF t), hW] at hle
  exact ⟨fun t ht x hx => (hpoint t ht x hx).1, fun t ht x hx => (hpoint t ht x hx).2⟩
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle
open Set
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qd M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem tll (D : aO g)
    (η f : M → ℝ) (x : M) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (hη : 0 ≤ η x)
    (hg : g.inner x (D.gradient η x) (D.gradient η x) ≤ A * η x) :
    -2 * mvfderiv (𝓡 n) η x (D.gradient f x) ≤
      η x * g.inner x (D.gradient f x) (D.gradient f x) / δ + δ * A := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let w := g.inner x (D.gradient f x) (D.gradient f x)
  let d := mvfderiv (𝓡 n) η x (D.gradient f x)
  have hw : 0 ≤ w := by
    change 0 ≤ inner ℝ (D.gradient f x) (D.gradient f x)
    exact real_inner_self_nonneg
  have hd : d ^ 2 ≤ A * (η x * w) := by
    rw [show d = g.inner x (D.gradient η x) (D.gradient f x) from
      (D.aha η x (D.gradient f x)).symm]
    have h := real_inner_mul_inner_self_le (D.gradient η x) (D.gradient f x)
    change g.inner x (D.gradient η x) (D.gradient f x) *
      g.inner x (D.gradient η x) (D.gradient f x) ≤
      g.inner x (D.gradient η x) (D.gradient η x) * w at h
    nlinarith [mul_le_mul_of_nonneg_right hg hw]
  let a := η x * w / δ
  let b := δ * A
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hη hw) hδ.le
  have hb : 0 ≤ b := mul_nonneg hδ.le hA
  have hab : a * b = A * (η x * w) := by dsimp [a, b]; field_simp
  have hs : (-2 * d) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  change -2 * d ≤ a + b
  nlinarith [sq_nonneg (-2 * d - (a + b))]
theorem tlm (D : aO g)
    {η q f : M → ℝ} (hηs : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hqs : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ q) {x : M}
    (hmax : IsLocalMax (fun y => η y * q y) x)
    (hη : 0 < η x) (hq : 0 ≤ q x) {A B δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ)
    (hg : g.inner x (D.gradient η x) (D.gradient η x) ≤ A * η x)
    (hl : -B ≤ D.laplacian η x) :
    η x ^ 2 * (D.laplacian q x +
      2 * mvfderiv (𝓡 n) q x (D.gradient f x)) ≤
      (B + 2 * A + δ * A) * (η x * q x) +
        (η x * q x) * (η x * g.inner x (D.gradient f x) (D.gradient f x) / δ) := by
  have hs : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => η y * q y) := by
    simpa only [Pi.mul_def] using hηs.mul hqs
  have aqb := e9w hs hmax
  have hv (v : Qc (𝓡 n) x) :
      η x * mvfderiv (𝓡 n) q x v + q x * mvfderiv (𝓡 n) η x v = 0 := by
    have h := congrArg (fun L => L v) aqb
    rw [mvfderiv_fun_mul ((hηs x).mdifferentiableAt (by simp))
      ((hqs x).mdifferentiableAt (by simp))] at h
    simpa only [add_apply, smul_apply, smul_eq_mul, zero_apply] using h
  have mD := hv (D.gradient η x)
  rw [← D.aha, ← D.aha,
    g.symm x (D.gradient q x) (D.gradient η x)] at mD
  have bgJ := D.laplacian_nonpos_of_isLocalMax hs hmax
  rw [D.eH4 hηs hqs] at bgJ
  have aeZB := mul_nonpos_of_nonneg_of_nonpos hη.le bgJ
  have oR := mul_le_mul_of_nonneg_left hg hq
  have nW := mul_le_mul_of_nonneg_left hl (mul_nonneg hη.le hq)
  have hd := D.tll η f x hA hδ hη.le hg
  have hd' := mul_le_mul_of_nonneg_left hd (mul_nonneg hη.le hq)
  have hdf := hv (D.gradient f x)
  have hdf' := congrArg (fun z : ℝ => η x * z) hdf
  nlinarith
theorem tk8 (D : aO g)
    (hn : 0 < n) {η q f : M → ℝ}
    (hηs : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hqs : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ q) {x : M}
    (hmax : IsLocalMax (fun y => η y * q y) x)
    (hη : 0 < η x) (hη1 : η x ≤ 1) (hq : 0 ≤ q x) {A B k qt : ℝ}
    (hA : 0 ≤ A) (hk : 0 ≤ k)
    (hg : g.inner x (D.gradient η x) (D.gradient η x) ≤ A * η x)
    (hl : -B ≤ D.laplacian η x)
    (heq : q x = -2 * D.laplacian f x -
      g.inner x (D.gradient f x) (D.gradient f x))
    (aoC : qt - D.laplacian q x ≤
      2 * mvfderiv (𝓡 n) q x (D.gradient f x) -
        (2 / (n : ℝ)) * D.laplacian f x ^ 2 +
        2 * k * g.inner x (D.gradient f x) (D.gradient f x)) :
    η x ^ 2 * qt ≤ (B + ((n : ℝ) + 2) * A) * (η x * q x) -
      (η x * q x) ^ 2 / (2 * (n : ℝ)) + 2 * (n : ℝ) * k ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let w := g.inner x (D.gradient f x) (D.gradient f x)
  have hw : 0 ≤ w := by
    by_cases hv : D.gradient f x = 0
    · simp [w, hv]
    · exact (g.pos x _ hv).le
  have hd := D.tlm hηs hqs hmax hη hq
    hA hn' hg hl (f := f)
  have ht := mul_le_mul_of_nonneg_left aoC (sq_nonneg (η x))
  have kq : 2 * k * η x ^ 2 * w ≤ 2 * k * (η x * w) := by
    have boi : η x ^ 2 ≤ η x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left boi (mul_nonneg (by positivity : 0 ≤ 2 * k) hw)]
  have hid : η x ^ 2 * ((2 / (n : ℝ)) * D.laplacian f x ^ 2) =
      ((η x * q x) + η x * w) ^ 2 / (2 * (n : ℝ)) := by
    rw [heq]
    dsimp [w]
    field_simp
    ring
  have hbound : η x ^ 2 * qt ≤
      (B + ((n : ℝ) + 2) * A) * (η x * q x) +
        (η x * q x) * (η x * w / (n : ℝ)) -
        ((η x * q x) + η x * w) ^ 2 / (2 * (n : ℝ)) + 2 * k * (η x * w) := by
    dsimp only [w] at hid ⊢
    nlinarith
  have hs := sq_nonneg (η x * w - 2 * (n : ℝ) * k)
  have jg := mul_le_mul_of_nonneg_left hbound (le_of_lt (show 0 < 2 * (n : ℝ) by positivity))
  have hc : (2 * (n : ℝ)) *
      ((B + ((n : ℝ) + 2) * A) * (η x * q x) -
        (η x * q x) ^ 2 / (2 * (n : ℝ)) + 2 * (n : ℝ) * k ^ 2) -
      (2 * (n : ℝ)) * (η x ^ 2 * qt) ≥ 0 := by
    field_simp at jg ⊢
    nlinarith
  nlinarith
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace Poincare.acI.Interior
universe u
variable {E F : Type u} [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F]
theorem ti7 (L : E × ℝ →L[ℝ] F) :
    ‖L‖ ≤ ‖L.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ + ‖L (0, 1)‖ := by
  apply L.opNorm_le_bound (by positivity)
  intro p
  have heq : L p = L (p.1, 0) + p.2 • L (0, 1) := by
    rw [← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [heq]
  calc
    _ ≤ ‖L (p.1, 0)‖ + ‖p.2 • L (0, 1)‖ := norm_add_le _ _
    _ ≤ ‖L.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ * ‖p.1‖ +
        ‖p.2‖ * ‖L (0, 1)‖ := by
      rw [norm_smul]
      exact add_le_add ((L.comp (ContinuousLinearMap.inl ℝ E ℝ)).le_opNorm p.1) le_rfl
    _ ≤ (‖L.comp (ContinuousLinearMap.inl ℝ E ℝ)‖ + ‖L (0, 1)‖) * ‖p‖ := by
      rw [add_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _)
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _)
theorem ti8
    {f : E × ℝ → F} (hf : Qi ℝ ∞ f) (m : ℕ) (p : E × ℝ) :
    ‖iteratedFDeriv ℝ (m + 1) f p‖ ≤
      ‖iteratedFDeriv ℝ m (ajI f) p‖ +
        ‖iteratedFDeriv ℝ m (azY f) p‖ := by
  let S : (E × ℝ →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip
      (ContinuousLinearMap.inl ℝ E ℝ)
  let T : (E × ℝ →L[ℝ] F) →L[ℝ] F :=
    ContinuousLinearMap.apply ℝ F (0, 1)
  have hs := S.iteratedFDeriv_comp_left (x := p)
    (hf.fderiv_right (m := ∞) (by simp)).contDiffAt (i := m)
      (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
  have ht := T.iteratedFDeriv_comp_left (x := p)
    (hf.fderiv_right (m := ∞) (by simp)).contDiffAt (i := m)
      (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
  rw [← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hsp : (iteratedFDeriv ℝ m (fderiv ℝ f) p v).comp
      (ContinuousLinearMap.inl ℝ E ℝ) =
        iteratedFDeriv ℝ m (ajI f) p v := by
    exact (congrArg (fun A => A v) hs).symm
  have htm : iteratedFDeriv ℝ m (fderiv ℝ f) p v (0, 1) =
      iteratedFDeriv ℝ m (azY f) p v := by
    exact (congrArg (fun A => A v) ht).symm
  calc
    _ ≤ ‖(iteratedFDeriv ℝ m (fderiv ℝ f) p v).comp
          (ContinuousLinearMap.inl ℝ E ℝ)‖ +
        ‖iteratedFDeriv ℝ m (fderiv ℝ f) p v (0, 1)‖ :=
      ti7 _
    _ = ‖iteratedFDeriv ℝ m (ajI f) p v‖ +
        ‖iteratedFDeriv ℝ m (azY f) p v‖ := by rw [hsp, htm]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (ContinuousMultilinearMap.le_opNorm _ v)
        (ContinuousMultilinearMap.le_opNorm _ v)
theorem n73 {f : E × ℝ → F}
    (hf : Qi ℝ ∞ f) (j : ℕ) :
    Qi ℝ ∞ ((azY^[j]) f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact eKd ih
theorem ti9 {f : E × ℝ → F}
    (hf : Qi ℝ ∞ f) (j : ℕ) :
    (azY^[j]) (ajI f) =
      ajI ((azY^[j]) f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih,
      kSG (n73 hf j),
      Function.iterate_succ_apply']
theorem tja
    {f : E × ℝ → F} (hf : Qi ℝ ∞ f) (m : ℕ) (p : E × ℝ)
    {B : ℝ}
    (hbound : ∀ i j : ℕ, i + j = m →
      ‖iteratedFDeriv ℝ i (fun y => ((azY^[j]) f) (y, p.2)) p.1‖ ≤ B) :
    ‖iteratedFDeriv ℝ m f p‖ ≤ 2 ^ m * B := by
  induction m generalizing F with
  | zero => simpa using hbound 0 0 rfl
  | succ m ih =>
    have hs : ‖iteratedFDeriv ℝ m (ajI f) p‖ ≤ 2 ^ m * B := by
      apply ih (a5i hf)
      intro i j hij
      rw [ti9 hf]
      have heq : (fun y => ajI ((azY^[j]) f) (y, p.2)) =
          fderiv ℝ (fun y => ((azY^[j]) f) (y, p.2)) := by
        funext y
        exact (b4S (n73 hf j) y p.2).symm
      rw [heq, norm_iteratedFDeriv_fderiv]
      exact hbound (i + 1) j (by omega)
    have ht : ‖iteratedFDeriv ℝ m (azY f) p‖ ≤ 2 ^ m * B := by
      apply ih (eKd hf)
      intro i j hij
      rw [← Function.iterate_succ_apply]
      exact hbound i (j + 1) (by omega)
    calc
      _ ≤ ‖iteratedFDeriv ℝ m (ajI f) p‖ +
          ‖iteratedFDeriv ℝ m (azY f) p‖ :=
        ti8 hf m p
      _ ≤ 2 ^ m * B + 2 ^ m * B := add_le_add hs ht
      _ = 2 ^ (m + 1) * B := by ring
theorem tjb [FiniteDimensional ℝ E]
    {U : Set (E × ℝ)} (hU : IsOpen U) {f : E × ℝ → F}
    (hf : Qq ℝ ∞ f U) (m : ℕ) (p : E × ℝ) (hp : p ∈ U)
    {B : ℝ}
    (hbound : ∀ i j : ℕ, i + j = m →
      ‖iteratedFDeriv ℝ i (fun y => ((azY^[j]) f) (y, p.2)) p.1‖ ≤ B) :
    ‖iteratedFDeriv ℝ m f p‖ ≤ 2 ^ m * B := by
  obtain ⟨g, hg, _, hgf⟩ := cYK
    (isCompact_singleton (x := p)) hU (singleton_subset_iff.mpr hp) hf
  have he := hgf p (mem_singleton p)
  rw [← (he.iteratedFDeriv ℝ m).eq_of_nhds]
  apply tja hg m p
  intro i j hij
  have sO : (fun y => ((azY^[j]) g) (y, p.2)) =ᶠ[𝓝 p.1]
      (fun y => ((azY^[j]) f) (y, p.2)) :=
    (kSF he j).comp_tendsto
      (continuousAt_id.prodMk continuousAt_const)
  rw [(sO.iteratedFDeriv ℝ i).eq_of_nhds]
  exact hbound i j hij
end Poincare.acI.Interior
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology RealInnerProductSpace BigOperators
namespace Poincare.acI.Interior
theorem tiV
    (n : ℕ) (hn : 1 ≤ n) {r δ lam Λ H : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (aq3 : 0 < lam) (cY2 : lam ≤ Λ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : Qa ℝ (Fin n) →
          Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        (x : Qa ℝ (Fin n)) (t : ℝ),
        Qq ℝ ∞ a (Metric.ball x (2 * r)) →
        (∀ y ∈ Metric.ball x (2 * r), ∀ v w,
          inner ℝ (a y v) w = inner ℝ v (a y w)) →
        (∀ y ∈ Metric.ball x (2 * r), ∀ v,
          lam * ‖v‖ ^ 2 ≤ inner ℝ v (a y v) ∧
          inner ℝ v (a y v) ≤ Λ * ‖v‖ ^ 2) →
        (∀ y ∈ Metric.ball x (2 * r), ∀ z ∈ Metric.ball x (2 * r),
          ‖a y - a z‖ ≤ H * ‖y - z‖ ^ (1 / 2 : ℝ)) →
        ∀ (B : ℝ), 0 ≤ B →
        ∀ (f : Qa ℝ (Fin n) × ℝ → ℝ), Qi ℝ ∞ f →
          (∀ y ∈ Metric.ball x (2 * r), ∀ s ∈ Ioo (t - δ) (t + δ),
            azY f (y, s) = Kernel.a0t (a8R (a y))
              (ajI (ajI f) (y, s))) →
          (∀ y ∈ Metric.ball x (2 * r), ∀ s ∈ Ioc (t - δ) t, |f (y, s)| ≤ B) →
          |azY f (x, t)| ≤ C * B := by
  obtain ⟨C, hC, hest⟩ := Poincare.acI.n7n
    n hn hr (mul_pos hδ aq3) (mul_le_mul_of_nonneg_left cY2 hδ.le)
      (mul_nonneg hδ.le hH)
  refine ⟨(n : ℝ) ^ 2 * Λ * C, by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛ : 0 < Λ := aq3.trans_le cY2
    positivity, ?_⟩
  intro a x t ha hsym hell aru B hB f hf alz hb
  let b := fun y => δ • a (y + x)
  let u := fun p : Qa ℝ (Fin n) × ℝ =>
    f (p.1 + x, t + δ * (p.2 - 1))
  have hmem {y : Qa ℝ (Fin n)} (hy : y ∈ Metric.ball 0 (r * 2)) :
      y + x ∈ Metric.ball x (2 * r) := by
    simpa [Metric.mem_ball, dist_eq_norm, mul_comm] using hy
  have htime {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
      t + δ * (s - 1) ∈ Ioc (t - δ) t := by
    constructor
    · nlinarith [mul_pos hδ hs.1]
    · nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hs.2)]
  have aI4 {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
      t + δ * (s - 1) ∈ Ioo (t - δ) (t + δ) :=
    ⟨(htime hs).1, (htime hs).2.trans_lt (by linarith)⟩
  have hbs : Qq ℝ ∞ b (Metric.ball 0 (r * 2)) :=
    (ha.comp (contDiffOn_id.add contDiffOn_const) (fun _ hy => hmem hy)).const_smul δ
  have tiW : ∀ y ∈ Metric.ball 0 (r * 2), ∀ v w,
      inner ℝ (b y v) w = inner ℝ v (b y w) := by
    intro y hy v w
    simpa only [b, smul_apply, real_inner_smul_left, real_inner_smul_right] using
      congrArg (δ * ·) (hsym _ (hmem hy) v w)
  have hz5 : ∀ y ∈ Metric.ball 0 (r * 2), ∀ v,
      (δ * lam) * ‖v‖ ^ 2 ≤ inner ℝ v (b y v) ∧
      inner ℝ v (b y v) ≤ (δ * Λ) * ‖v‖ ^ 2 := by
    intro y hy v
    simpa only [b, smul_apply, real_inner_smul_right, mul_assoc] using
      And.intro (mul_le_mul_of_nonneg_left (hell _ (hmem hy) v).1 hδ.le)
        (mul_le_mul_of_nonneg_left (hell _ (hmem hy) v).2 hδ.le)
  have tiX : ∀ y ∈ Metric.ball 0 (r * 2), ∀ z ∈ Metric.ball 0 (r * 2),
      ‖b y - b z‖ ≤ (δ * H) * ‖y - z‖ ^ (1 / 2 : ℝ) := by
    intro y hy z hz
    dsimp only [b]
    rw [← smul_sub δ (a (y + x)) (a (z + x)), norm_smul, Real.norm_of_nonneg hδ.le]
    simpa only [
      add_sub_add_right_eq_sub, mul_assoc] using
      mul_le_mul_of_nonneg_left (aru _ (hmem hy) _ (hmem hz)) hδ.le
  have hu : Qi ℝ ∞ u :=
    hf.comp ((contDiff_fst.add contDiff_const).prodMk
      (contDiff_const.add (contDiff_const.mul (contDiff_snd.sub contDiff_const))))
  have n7W (y : Qa ℝ (Fin n)) (s : ℝ) :
      fderiv ℝ (fderiv ℝ (fun z => u (z, s))) y =
        ajI (ajI f) (y + x, t + δ * (s - 1)) := by
    have fO : fderiv ℝ (fun z => u (z, s)) =
        (fun z => fderiv ℝ (fun z => f (z, t + δ * (s - 1))) (z + x)) := by
      funext z
      exact fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => f (z, t + δ * (s - 1))) x
    rw [fO, fderiv_comp_add_right x, cY3 hf]
  have tiY : ∀ y ∈ Metric.ball 0 (r * 2), ∀ s ∈ Ioc (0 : ℝ) 1,
      Qt (fun q => u (y, q))
        (∑ i, ∑ j, inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
          (b y (EuclideanSpace.basisFun (Fin n) ℝ j)) *
          fderiv ℝ (fderiv ℝ (fun z => u (z, s))) y
            (EuclideanSpace.basisFun (Fin n) ℝ i)
            (EuclideanSpace.basisFun (Fin n) ℝ j)) s := by
    intro y hy s hs
    have hh := (c8d (hf.differentiable (by simp))
      (y + x) (t + δ * (s - 1))).scomp s
        ((((hasDerivAt_id s).sub_const 1).const_mul δ).const_add t)
    rw [alz _ (hmem hy) _ (aI4 hs)] at hh
    have akj : Qt (fun q => u (y, q))
        (δ * Kernel.a0t (a8R (a (y + x)))
          (ajI (ajI f) (y + x, t + δ * (s - 1)))) s := by
      simpa only [Function.comp_def, id_eq, mul_one, smul_eq_mul] using hh
    apply akj.congr_deriv
    rw [n7W]
    simp only [b, smul_apply, real_inner_smul_right, Kernel.a0t,
        kSC, smul_eq_mul, Finset.mul_sum]
    simp only [mul_assoc]
  have he := hest b hbs tiW hz5 tiX B hB u hu.contDiffOn tiY
    (fun y hy s hs => hb _ (hmem hy) _ (htime hs))
  rw [n7W] at he
  simp only [zero_add, sub_self, mul_zero, add_zero] at he
  have hx : x ∈ Metric.ball x (2 * r) := Metric.mem_ball_self (by positivity)
  have ht : t ∈ Ioo (t - δ) (t + δ) := by constructor <;> linarith
  rw [alz x hx t ht, ← Real.norm_eq_abs, jmC]
  apply (n7X (a x)
    (ajI (ajI f) (x, t))).trans
  have hnorm := n7Y (a x) (hsym x hx) aq3
    (aq3.le.trans cY2) (fun v => (hell x hx v).1) (fun v => (hell x hx v).2)
  calc
    (Fintype.card (Fin n) : ℝ) ^ 2 * ‖a x‖ *
        ‖ajI (ajI f) (x, t)‖ ≤
        (n : ℝ) ^ 2 * Λ * (C * B) := by
          simpa only [Fintype.card_fin] using
            mul_le_mul (mul_le_mul_of_nonneg_left hnorm (sq_nonneg (n : ℝ))) he
              (norm_nonneg (ajI (ajI f) (x, t)))
              (mul_nonneg (sq_nonneg (n : ℝ)) (aq3.le.trans cY2))
    _ = ((n : ℝ) ^ 2 * Λ * C) * B := by ring
theorem tiZ
    (n : ℕ) (hn : 1 ≤ n) {lam Λ H : ℝ}
    (aq3 : 0 < lam) (cY2 : lam ≤ Λ) (hH : 0 ≤ H) (k : ℕ) :
    ∀ (r R α β a b : ℝ), 0 ≤ r → r < R → α < a → a ≤ b → b < β →
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : Qa ℝ (Fin n) →
          Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)),
        Qq ℝ ∞ A (Metric.ball 0 R) →
        (∀ x ∈ Metric.ball 0 R, ∀ v w,
          inner ℝ (A x v) w = inner ℝ v (A x w)) →
        (∀ x ∈ Metric.ball 0 R, ∀ v,
          lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v) ∧
          inner ℝ v (A x v) ≤ Λ * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 R, ∀ y ∈ Metric.ball 0 R,
          ‖A x - A y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) →
        ∀ B : ℝ, 0 ≤ B →
        ∀ f : Qa ℝ (Fin n) × ℝ → ℝ, Qi ℝ ∞ f →
          (∀ x ∈ Metric.ball 0 R, ∀ t ∈ Ioo α β,
            azY f (x, t) = Kernel.a0t (a8R (A x))
              (ajI (ajI f) (x, t))) →
          (∀ x ∈ Metric.ball 0 R, ∀ t ∈ Ioo α β, |f (x, t)| ≤ B) →
          ∀ x ∈ Metric.closedBall 0 r, ∀ t ∈ Icc a b,
            |((azY^[k]) f) (x, t)| ≤ C * B := by
  induction k with
  | zero =>
    intro r R α β a b hr hrR hα hab hβ
    refine ⟨1, by norm_num, ?_⟩
    intro A hA hsym hell aru B hB f hf alz hb x hx t ht
    simpa only [Function.iterate_zero_apply, one_mul] using
      hb x (lt_of_le_of_lt hx hrR) t ⟨hα.trans_le ht.1, ht.2.trans_lt hβ⟩
  | succ k ih =>
    intro r R α β a b hr hrR hα hab hβ
    let r' := (r + R) / 2
    let a' := (α + a) / 2
    let b' := (b + β) / 2
    let ρ := (R - r) / 4
    let δ := min ((a - α) / 4) ((β - b) / 4)
    have hρ : 0 < ρ := by dsimp [ρ]; linarith
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδα : δ ≤ (a - α) / 4 := min_le_left _ _
    have hδβ : δ ≤ (β - b) / 4 := min_le_right _ _
    have hr' : 0 ≤ r' := by dsimp [r']; linarith
    have n7Z : r' < R := by dsimp [r']; linarith
    have hα' : α < a' := by dsimp [a']; linarith
    have hab' : a' ≤ b' := by dsimp [a', b']; linarith
    have hβ' : b' < β := by dsimp [b']; linarith
    obtain ⟨C₀, hC₀, hzero⟩ := ih r' R α β a' b' hr' n7Z hα' hab' hβ'
    obtain ⟨C₁, hC₁, hone⟩ := tiV
      n hn hρ hδ aq3 cY2 hH
    refine ⟨C₁ * C₀, mul_pos hC₁ hC₀, ?_⟩
    intro A hA hsym hell aru B hB f hf alz hb x hx t ht
    obtain ⟨hfk, ti0⟩ := n70 hf isOpen_Ioo alz k
    have ti3 := hzero A hA hsym hell aru B hB f hf alz hb
    have cQ {y : Qa ℝ (Fin n)}
        (hy : y ∈ Metric.ball x (2 * ρ)) : y ∈ Metric.closedBall 0 r' := by
      have hdist := dist_triangle y x 0
      have hxy : dist y x < 2 * ρ := hy
      have hx' : dist x 0 ≤ r := hx
      change dist y 0 ≤ r'
      dsimp only [r', ρ] at *
      linarith
    have abo {y : Qa ℝ (Fin n)}
        (hy : y ∈ Metric.ball x (2 * ρ)) : y ∈ Metric.ball 0 R :=
      lt_of_le_of_lt (cQ hy) n7Z
    have fbV {s : ℝ} (hs : s ∈ Ioc (t - δ) t) : s ∈ Icc a' b' := by
      dsimp only [a', b']
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have ti4 {s : ℝ} (hs : s ∈ Ioo (t - δ) (t + δ)) : s ∈ Ioo α β := by
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hbound := hone A x t (hA.mono (fun _ hy => abo hy))
      (fun y hy => hsym y (abo hy)) (fun y hy => hell y (abo hy))
      (fun y hy z hz => aru y (abo hy) z (abo hz))
      (C₀ * B) (mul_nonneg hC₀.le hB) ((azY^[k]) f) hfk
      (fun y hy s hs => ti0 y (abo hy) s (ti4 hs))
      (fun y hy s hs => ti3 y (cQ hy) s (fbV hs))
    simpa only [Function.iterate_succ_apply', mul_assoc] using hbound
theorem ti5
    (n : ℕ) (hn : 1 ≤ n) {lam Λ H : ℝ}
    (aq3 : 0 < lam) (cY2 : lam ≤ Λ) (hH : 0 ≤ H) (k : ℕ)
    (r R α β a b : ℝ) (hr : 0 ≤ r) (hrR : r < R)
    (hα : α < a) (hab : a ≤ b) (hβ : b < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : Qa ℝ (Fin n) →
          Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)),
        Qq ℝ ∞ A (Metric.ball 0 R) →
        (∀ x ∈ Metric.ball 0 R, ∀ v w,
          inner ℝ (A x v) w = inner ℝ v (A x w)) →
        (∀ x ∈ Metric.ball 0 R, ∀ v,
          lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v) ∧
          inner ℝ v (A x v) ≤ Λ * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 R, ∀ y ∈ Metric.ball 0 R,
          ‖A x - A y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) →
        ∀ B : ℝ, 0 ≤ B →
        ∀ f : Qa ℝ (Fin n) × ℝ → ℝ,
          Qq ℝ ∞ f (Metric.ball 0 R ×ˢ Ioo α β) →
          (∀ x ∈ Metric.ball 0 R, ∀ t ∈ Ioo α β,
            azY f (x, t) = Kernel.a0t (a8R (A x))
              (ajI (ajI f) (x, t))) →
          (∀ x ∈ Metric.ball 0 R, ∀ t ∈ Ioo α β, |f (x, t)| ≤ B) →
          ∀ x ∈ Metric.closedBall 0 r, ∀ t ∈ Icc a b,
            |((azY^[k]) f) (x, t)| ≤ C * B := by
  let R' := (r + R) / 2
  let α' := (α + a) / 2
  let β' := (b + β) / 2
  have hrR' : r < R' := by dsimp [R']; linarith
  have kSD : R' < R := by dsimp [R']; linarith
  have hαα' : α < α' := by dsimp [α']; linarith
  have n71 : α' < a := by dsimp [α']; linarith
  have n72 : b < β' := by dsimp [β']; linarith
  have hβ'β : β' < β := by dsimp [β']; linarith
  obtain ⟨C, hC, hest⟩ := tiZ
    n hn aq3 cY2 hH k r R' α' β' a b hr hrR' n71 hab n72
  refine ⟨C, hC, ?_⟩
  intro A hA hsym hell aru B hB f hf alz hb
  let K : Set (Qa ℝ (Fin n) × ℝ) :=
    Metric.closedBall 0 R' ×ˢ Icc α' β'
  have hK : Qv K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKU : K ⊆ Metric.ball 0 R ×ˢ Ioo α β := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨lt_of_le_of_lt hx kSD, hαα'.trans_le ht.1, ht.2.trans_lt hβ'β⟩
  obtain ⟨g, hg, _, hgf⟩ := cYK hK
    (Metric.isOpen_ball.prod isOpen_Ioo) hKU hf
  have cQ {x : Qa ℝ (Fin n)} (hx : x ∈ Metric.ball 0 R') :
      x ∈ Metric.ball 0 R := lt_trans hx kSD
  have fbV {t : ℝ} (ht : t ∈ Ioo α' β') : t ∈ Ioo α β :=
    ⟨hαα'.trans ht.1, ht.2.trans hβ'β⟩
  have kSE : ∀ x ∈ Metric.ball 0 R', ∀ t ∈ Ioo α' β',
      azY g (x, t) = Kernel.a0t (a8R (A x))
        (ajI (ajI g) (x, t)) := by
    intro x hx t ht
    have heq := hgf (x, t) ⟨Metric.ball_subset_closedBall hx, ht.1.le, ht.2.le⟩
    rw [(jmD heq).eq_of_nhds,
      (fbW (fbW heq)).eq_of_nhds]
    exact alz x (cQ hx) t (fbV ht)
  have hgb : ∀ x ∈ Metric.ball 0 R', ∀ t ∈ Ioo α' β', |g (x, t)| ≤ B := by
    intro x hx t ht
    rw [(hgf (x, t) ⟨Metric.ball_subset_closedBall hx, ht.1.le, ht.2.le⟩).eq_of_nhds]
    exact hb x (cQ hx) t (fbV ht)
  have hbound := hest A (hA.mono (fun _ hx => cQ hx))
    (fun x hx => hsym x (cQ hx)) (fun x hx => hell x (cQ hx))
    (fun x hx y hy => aru x (cQ hx) y (cQ hy)) B hB g hg kSE hgb
  intro x hx t ht
  have hp : (x, t) ∈ K :=
    ⟨hx.trans hrR'.le, n71.le.trans ht.1, ht.2.trans n72.le⟩
  rw [← (kSF (hgf (x, t) hp) k).eq_of_nhds]
  exact hbound x hx t ht
end Poincare.acI.Interior
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} {N : Type*}
  [Qd M] [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] [T2Space M]
  [Qd N] [Qg (Qa ℝ (Fin n)) N]
  [Qh (𝓡 n) ∞ N] [T2Space N]
theorem n2e
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Ql (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (D : aO g) (D' : aO h)
    (x : M) :
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
      ⟨h.toRiemannianMetric⟩
    ∀ A : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) →
      Fin (Module.finrank ℝ (Qc (𝓡 n) x)) → ℝ,
      d4k (crx D' (f x))
        ((g.orthonormalBasis x).map (cyQ g h f Q hQ hf x)) A =
          D.bVG x A / Q := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  intro A
  unfold d4k
  simp only [OrthonormalBasis.map_apply, eoA,
    n2f g h f Q hQ hf D D',
    ← mul_div_assoc, ← Finset.sum_div]
  rfl
theorem n2b
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Ql (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (D : aO g) (D' : aO h)
    (x : M) : D'.aaO (f x) ↔ D.aaO x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 n) (f x)) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qc (𝓡 n) : N → Type _) (f x)
  let b := (g.orthonormalBasis x).map (cyQ g h f Q hQ hf x)
  unfold aO.aaO aO.dMi
  change (∀ A : Fin (Module.finrank ℝ (Qc (𝓡 n) (f x))) →
    Fin (Module.finrank ℝ (Qc (𝓡 n) (f x))) → ℝ,
    (∀ i j, A i j = -A j i) →
      0 ≤ d4k (crx D' (f x)) (h.orthonormalBasis (f x)) A) ↔ _
  rw [s6m (crx D' (f x))
    (h.orthonormalBasis (f x)) b]
  simp only [b, n2e g h f Q hQ hf D D',
    le_div_iff₀ hQ, zero_mul]
theorem s6f
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Ql (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (D : aO g) (D' : aO h)
    (K : ℝ) (x : M) : D'.bEA (K / Q) (f x) ↔ D.bEA K x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 n) (f x)) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qc (𝓡 n) : N → Type _) (f x)
  let b := (g.orthonormalBasis x).map (cyQ g h f Q hQ hf x)
  unfold aO.bEA aO.dMi
  change (∀ A : Fin (Module.finrank ℝ (Qc (𝓡 n) (f x))) →
    Fin (Module.finrank ℝ (Qc (𝓡 n) (f x))) → ℝ,
    (∀ i j, A i j = -A j i) →
      |d4k (crx D' (f x)) (h.orthonormalBasis (f x)) A| ≤
        K / Q * ∑ i, ∑ j, (A i j) ^ 2) ↔ _
  rw [s6n (crx D' (f x))
    (h.orthonormalBasis (f x)) b (K / Q)]
  simp only [b, n2e g h f Q hQ hf D D',
    abs_div, abs_of_pos hQ, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hQ]
end PoincareMT.Homothety
end
section
open Set MeasureTheory Real Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.LoopSpace
theorem jgx :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ r ∈ Icc (0 : ℝ) 1, |deriv ay0 r| ≤ H := by
  obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (eHX.continuous_deriv (by simp)).continuousOn
  exact ⟨max H 0, le_max_right _ _, fun r hr => (hH r hr).trans (le_max_left _ _)⟩
variable {M : Type u} [Qd M]
  [Qg lQ M] [Qh (𝓡 3) ∞ M]
theorem sGi (g : RiemannianMetric 3 M)
    (C : ℝ × (M × M) → M) (p : M) (γ : yW (M := M))
    {r : ℝ} (hr : 0 < r) (t : ℝ) {A B H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hF : Qs (𝓡 2) (𝓡 3) (b85 C p γ) (r • lO t))
    (hC : Qs (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
      (ay0 r, p, qo γ t))
    (htime : g.cV (C (ay0 r, p, qo γ t))
      (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
        (ay0 r, p, qo γ t) (1, 0, 0)) ≤ A)
    (hlast : ∀ v : Qc (𝓡 3) (qo γ t),
      g.cV (C (ay0 r, p, qo γ t))
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
          (ay0 r, p, qo γ t) (0, 0, v)) ≤
            B * g.cV (qo γ t) v)
    (aDT : |deriv ay0 r| ≤ H) :
    r * bxx g (b85 C p γ) (r • lO t) ≤
      H * A * B * g.cV (qo γ t) (jV (qo γ) t) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := kJ0 g (b85 C p γ)
    (r • lO t) hr.le t
  erw [sGj C p γ hr t hF hC,
    sGk C p γ hr t hF hC,
    kJ1 C p γ hr t] at h
  let D := mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
    (ay0 r, p, qo γ t)
  change r * bxx g (b85 C p γ) (r • lO t) ≤
    ‖deriv ay0 r • D (1, 0, 0)‖ * ‖D (0, 0, jV (qo γ) t)‖ at h
  rw [norm_smul, Real.norm_eq_abs] at h
  calc
    _ ≤ (|deriv ay0 r| * ‖D (1, 0, 0)‖) *
        ‖D (0, 0, jV (qo γ) t)‖ := h
    _ ≤ (H * A) * (B * g.cV (qo γ t)
        (jV (qo γ) t)) :=
      mul_le_mul (mul_le_mul aDT htime (norm_nonneg _) hH)
        (hlast _) (norm_nonneg _) (mul_nonneg hH hA)
    _ = _ := by ring
theorem sGl (g : RiemannianMetric 3 M)
    (C : ℝ × (M × M) → M) (p : M) (γ : yW (M := M))
    (hF : Qj (𝓡 2) (𝓡 3) 1 (b85 C p γ))
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      Qf (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (s, p, qo γ t))
    {A B H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (htime : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      g.cV (C (s, p, qo γ t))
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
          (s, p, qo γ t) (1, 0, 0)) ≤ A)
    (hlast : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, ∀ v : Qc (𝓡 3) (qo γ t),
      g.cV (C (s, p, qo γ t))
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
          (s, p, qo γ t) (0, 0, v)) ≤
            B * g.cV (qo γ t) v)
    (aDT : ∀ r ∈ Icc (0 : ℝ) 1, |deriv ay0 r| ≤ H) :
    dxr g (b85 C p γ) ≤ H * A * B * ayZ g γ := by
  let F := b85 C p γ
  let S : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-π) π
  have hK : Qv K := isCompact_Icc.prod isCompact_Icc
  have hSK : S ⊆ K := prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self
  have aA8 : Qm (fun q : ℝ × ℝ =>
      q.1 * bxx g F (q.1 • lO q.2)) :=
    continuous_fst.mul ((nRz g hF).comp
      (continuous_fst.smul (aDi.continuous.comp continuous_snd)))
  have mK : Qm (fun q : ℝ × ℝ => H * A * B *
      g.cV (qo γ q.2) (jV (qo γ) q.2)) :=
    continuous_const.mul ((dxo g γ).comp continuous_snd)
  change (∫ z in n7, bxx g F z) ≤ _
  rw [e9F]
  calc
    _ ≤ ∫ q in S, H * A * B *
        g.cV (qo γ q.2) (jV (qo γ) q.2) := by
      apply setIntegral_mono_on (aA8.continuousOn.integrableOn_compact hK |>.mono_set hSK)
        (mK.continuousOn.integrableOn_compact hK |>.mono_set hSK)
        (measurableSet_Ioc.prod measurableSet_Ioo)
      intro q hq
      exact sGi g C p γ hq.1.1 q.2 hA hH
        (hF.mdifferentiableAt one_ne_zero)
        ((hC _ (d3l _) q.2).mdifferentiableAt one_ne_zero)
        (htime _ (d3l _) q.2)
        (hlast _ (d3l _) q.2) (aDT _ ⟨hq.1.1.le, hq.1.2⟩)
    _ = _ := by
      change (∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π, (fun _ : ℝ => H * A * B) q.1 *
        (fun t => g.cV (qo γ t) (jV (qo γ) t)) q.2
        ∂volume.prod volume) = _
      rw [setIntegral_prod_mul (fun _ : ℝ => H * A * B)
        (fun t => g.cV (qo γ t) (jV (qo γ) t))
        (Ioc (0 : ℝ) 1) (Ioo (-π) π), jgp]
      simp
end PoincareMT.LoopSpace
end
section
open Set MeasureTheory TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qd M]
  [MeasurableSpace M] [BorelSpace M] [T3Space M]
  [Qg (Qa ℝ (Fin (n + 1))) M]
  [Qh (𝓡 (n + 1)) ∞ M]
  (g : RiemannianMetric (n + 1) M)
  {f : M → ℝ} (hf : Qj (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (U : Opens M)
  (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
theorem ty7
    {a b : ℝ} (hab : a < b)
    (hcompact : Qv (f ⁻¹' Icc a b)) (hKU : f ⁻¹' Icc a b ⊆ U)
    {A H : M → ℝ} (hA : ContinuousOn A U) (hH : ContinuousOn H U)
    (aix : ∀ η : ℝ → ℝ, Qi ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b →
      (∫ x, η (f x) * A x ∂g.e6) =
        ∫ x, -deriv η (f x) * H x * g.cV x (g.gradient f x)
          ∂g.e6) :
    (∫ x in f ⁻¹' Icc a b, A x ∂g.e6) =
      (∫ z, H (aai f U b z) ∂g.awL hf U hreg b) -
        ∫ z, H (aai f U a z) ∂g.awL hf U hreg a := by
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin (n + 1))) M
  obtain ⟨χ, awy, b8R, bZE, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hcompact U.isOpen hKU
  let s : M → ℝ := fun x => g.cV x (g.gradient f x)
  have hNh : Qm s := g.cqP hf
  have hsne (x : M) (hx : x ∈ U) : s x ≠ 0 :=
    ((g.b8S f x).mpr (hreg x hx)).ne'
  let P : M → ℝ := fun x => χ x * (A x / s x)
  let Q : M → ℝ := fun x => χ x * H x
  have hPs : tsupport P ⊆ U := tsupport_mul_subset_left.trans bZE
  have hQs : tsupport Q ⊆ U := tsupport_mul_subset_left.trans bZE
  have hPc : HasCompactSupport P := (show HasCompactSupport (χ : M → ℝ) from b8R).mul_right
  have hQc : HasCompactSupport Q := (show HasCompactSupport (χ : M → ℝ) from b8R).mul_right
  have hP : Qm P :=
    (χ.continuous.continuousOn.mul (hA.div hNh.continuousOn hsne)).continuous_of_tsupport_subset
      U.isOpen hPs
  have hQ : Qm Q :=
    (χ.continuous.continuousOn.mul hH).continuous_of_tsupport_subset U.isOpen hQs
  have hPA (x : M) (hx : x ∈ f ⁻¹' Icc a b) : P x * s x = A x := by
    dsimp only [P]
    rw [awy hx, Pi.one_apply, one_mul, div_mul_cancel₀ _ (hsne x (hKU hx))]
  have hQH (x : M) (hx : x ∈ f ⁻¹' Icc a b) : Q x = H x := by
    dsimp only [Q]
    rw [awy hx, Pi.one_apply, one_mul]
  let p : ℝ → ℝ := fun c => ∫ z, P (aai f U c z)
    ∂g.awL hf U hreg c
  let q : ℝ → ℝ := fun c => ∫ z, Q (aai f U c z)
    ∂g.awL hf U hreg c
  have hp : Qm p := g.eHh hf U hreg hP hPc hPs
  have hq : Qm q := g.eHh hf U hreg hQ hQc hQs
  have aaj (η : ℝ → ℝ) (hη : Qi ℝ ∞ η) (hηc : HasCompactSupport η)
      (hηs : tsupport η ⊆ Ioo a b) :
      (∫ c, η c * p c) = -(∫ c, deriv η c * q c) := by
    calc
      (∫ c, η c * p c) =
          ∫ x, η (f x) * P x * s x ∂g.e6 :=
        (g.jon hf U hreg hP hPc hPs hη.continuous).symm
      _ = ∫ x, η (f x) * A x ∂g.e6 := by
        apply integral_congr_ae
        filter_upwards [] with x
        by_cases hx : x ∈ f ⁻¹' Icc a b
        · rw [mul_assoc, hPA x hx]
        · have cGc : η (f x) = 0 := image_eq_zero_of_notMem_tsupport
            (fun ht => hx (Ioo_subset_Icc_self (hηs ht)))
          rw [cGc, zero_mul, zero_mul, zero_mul]
      _ = ∫ x, -deriv η (f x) * H x * s x ∂g.e6 := aix η hη hηc hηs
      _ = ∫ x, -deriv η (f x) * Q x * s x ∂g.e6 := by
        apply integral_congr_ae
        filter_upwards [] with x
        by_cases hx : x ∈ f ⁻¹' Icc a b
        · rw [hQH x hx]
        · have ty8 : deriv η (f x) = 0 := image_eq_zero_of_notMem_tsupport
            (fun ht => hx (Ioo_subset_Icc_self (hηs (tsupport_deriv_subset ht))))
          rw [ty8, neg_zero, zero_mul, zero_mul, zero_mul, zero_mul]
      _ = ∫ c, -deriv η c * q c :=
        g.jon hf U hreg hQ hQc hQs
          (hη.continuous_deriv (by simp)).neg
      _ = -(∫ c, deriv η c * q c) := by simp only [neg_mul, integral_neg]
  have avp := Poincare.Analysis.crZ.ty9
    hab hp.continuousOn hq.continuousOn aaj
  have j6 (c : ℝ) (hc : c ∈ Icc a b) : q c =
      ∫ z, H (aai f U c z) ∂g.awL hf U hreg c := by
    apply integral_congr_ae
    filter_upwards [] with z
    apply hQH
    change f (aai f U c z) ∈ Icc a b
    rw [show f (aai f U c z) = c from z.2]
    exact hc
  calc
    (∫ x in f ⁻¹' Icc a b, A x ∂g.e6) =
        ∫ x in f ⁻¹' Icc a b, P x * s x ∂g.e6 := by
      apply setIntegral_congr_fun (isClosed_Icc.preimage hf.continuous).measurableSet
      intro x hx
      exact (hPA x hx).symm
    _ = ∫ c in Icc a b, p c := g.kG5 hf U hreg hP hPc hPs a b
    _ = ∫ c in a..b, p c := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]
    _ = q b - q a := avp
    _ = _ := by rw [j6 b (right_mem_Icc.2 hab.le), j6 a (left_mem_Icc.2 hab.le)]
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem nS5 (g : RiemannianMetric n M)
    {F : aW → M} (hF : Qj (𝓡 2) (𝓡 n) 1 F) :
    Qm (xZ g F) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have aPw (i : Fin 2) : Qm (fun z : aW =>
      (⟨F z, mfderiv (𝓡 2) (𝓡 n) F z (EuclideanSpace.basisFun (Fin 2) ℝ i)⟩ :
        TangentBundle (𝓡 n) M)) :=
    (hF.continuous_tangentMap le_rfl).comp
      ((tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp
        (continuous_id.prodMk continuous_const))
  exact continuous_pi fun i => continuous_pi fun j =>
    (aPw i).inner_bundle (aPw j)
theorem fDR (g : RiemannianMetric n M)
    {F : aW → M} (hF : Qj (𝓡 2) (𝓡 n) 1 F) :
    Qm (abV g F) :=
  (continuous_const.max (nS5 g hF).matrix_det).sqrt
theorem gmx (g : RiemannianMetric n M)
    {F : aW → M} (hF : Qj (𝓡 2) (𝓡 n) 1 F) :
    Qm (agl g F) := by
  unfold agl
  simp only [Matrix.trace_fin_two]
  have hG := nS5 g hF
  have hentry (i j : Fin 2) : Qm (fun z => xZ g F z i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hG)
  exact continuous_const.mul ((hentry 0 0).add (hentry 1 1))
theorem nS6 (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qj (𝓡 2) (𝓡 n) 1 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : aW,
      bBX g f z ≤ C * (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := sJb g f hf
  refine ⟨C, hC, ?_⟩
  intro z
  have aPw (i : Fin 2) : xZ g (f ∘ aeJ) z i i ≤
      C * (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
    have h := hbound (aeJ z)
      (mfderiv (𝓡 2) (𝓡 2) aeJ z (EuclideanSpace.basisFun (Fin 2) ℝ i))
    rw [d3w] at h
    simp only [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one,
      one_pow, mul_one] at h
    unfold xZ
    rw [mfderiv_comp z (hf.mdifferentiable (by simp) _)
      (bds.mdifferentiable (by simp) _)]
    exact h
  unfold bBX agl
  rw [Matrix.trace_fin_two]
  linarith [aPw 0, aPw 1]
theorem kK3 :
    Integrable (fun z : aW => 16 / (‖z‖ ^ 2 + 4) ^ 2) volume := by
  have hbase : Integrable (fun z : aW => ((1 : ℝ) + ‖z‖ ^ 2)⁻¹ ^ 2) volume := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := aW) (μ := volume)
      (r := 4) (by norm_num [aW])
    convert h using 1
    funext z
    norm_num [Real.rpow_neg, Real.rpow_natCast, inv_pow]
  refine (hbase.const_mul 16).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · have hc : Qm (fun z : aW => 16 / (‖z‖ ^ 2 + 4) ^ 2) := by
      exact continuous_const.div₀ (((continuous_norm.pow 2).add continuous_const).pow 2)
        (fun _ => ne_of_gt (by positivity))
    exact hc.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv, inv_pow]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hinv : (‖z‖ ^ 2 + 4)⁻¹ ≤ (1 + ‖z‖ ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    simpa only [inv_pow] using pow_le_pow_left₀ (by positivity) hinv 2
theorem eIi (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qj (𝓡 2) (𝓡 n) 1 f) :
    Integrable (bBX g f) volume := by
  obtain ⟨C, -, hbound⟩ := nS6 g f hf
  have hF := hf.comp (bds.of_le (by simp))
  apply (kK3.const_mul C).mono'
    (gmx g hF).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_of_nonneg (ckr g (f ∘ aeJ) z)]
  exact hbound z
theorem fDS (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qj (𝓡 2) (𝓡 n) 1 f) :
    Integrable (a3S g f) volume := by
  have hF := hf.comp (bds.of_le (by simp))
  apply (eIi g f hf).mono'
    (fDR g hF).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_of_nonneg (ckn g (f ∘ aeJ) z)]
  exact fDD g (f ∘ aeJ) z
end PoincareMT
end
section
open Set Metric
open scoped Topology unitInterval
noncomputable section
namespace PoincareMT.q6
theorem sLv
    {X Y : Type*} [Qd X] [Qd Y]
    (v : C(aZ, Y)) (hv : v.Nullhomotopic)
    (a b : C(X, aZ)) (S : Set X) (hab : EqOn a b S) :
    (v.comp a).HomotopicRel (v.comp b) S := by
  obtain ⟨F, hF⟩ := Proofs.M02.kLA v |>.mp hv
  let a' : C(X, lQ) := ⟨fun x => (a x).val,
    continuous_subtype_val.comp a.continuous⟩
  let b' : C(X, lQ) := ⟨fun x => (b x).val,
    continuous_subtype_val.comp b.continuous⟩
  let H := ContinuousMap.Homotopy.affine a' b'
  have hH (z : unitInterval × X) : H z ∈ closedBall (0 : lQ) 1 :=
    (convex_closedBall (0 : lQ) 1).lineMap_mem
      (sphere_subset_closedBall (a z.2).property)
      (sphere_subset_closedBall (b z.2).property) z.1.property
  refine ⟨{
    toHomotopy := {
      toFun := fun z => F ⟨H z, hH z⟩
      continuous_toFun := F.continuous.comp (H.continuous.subtype_mk hH)
      map_zero_left := ?_
      map_one_left := ?_
    }
    prop' := ?_
  }⟩
  · intro x
    exact (congrArg F (Subtype.ext (H.apply_zero x))).trans (hF (a x))
  · intro x
    exact (congrArg F (Subtype.ext (H.apply_one x))).trans (hF (b x))
  · intro t x hx
    have aap : H (t, x) = (a x).val := by
      change AffineMap.lineMap ((a x).val) ((b x).val) (t : ℝ) = _
      rw [← hab hx, AffineMap.lineMap_same_apply]
    exact (congrArg F (Subtype.ext aap)).trans (hF (a x))
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
noncomputable section
namespace PoincareMT.q6
private abbrev Plane := Qa ℝ (Fin 2)
def dkl (g : RiemannianMetric 2 Plane) (D : _root_.PoincareMT.aO g)
    (x : Plane) : Plane := D.gradient (fun y : Plane => y 0) x
def g9c (g : RiemannianMetric 2 Plane) (D : _root_.PoincareMT.aO g)
    (x : Plane) : Plane →L[ℝ] ℝ :=
  crh
    (fun y => g.zR id y * dkl g D y 0)
    (fun y => g.zR id y * dkl g D y 1) x
theorem g9d (g : RiemannianMetric 2 Plane)
    (D : _root_.PoincareMT.aO g) (x v : Plane) :
    g.inner x (dkl g D x) v = v 0 := by
  rw [dkl, D.aha]
  have hderiv : fderiv ℝ (fun y : Plane => y 0) x = EuclideanSpace.proj 0 :=
    (show Plane →L[ℝ] ℝ from EuclideanSpace.proj 0).fderiv
  simp only [mvfderiv, mfderiv_eq_fderiv, hderiv, NormedSpace.fromTangentSpace]
  rfl
theorem jh0 (g : RiemannianMetric 2 Plane)
    (D : _root_.PoincareMT.aO g) (x : Plane) : 0 < dkl g D x 0 := by
  have hne : dkl g D x ≠ 0 := by
    intro h
    have he := g9d g D x (EuclideanSpace.single 0 1)
    rw [h] at he
    norm_num [PiLp.single_apply] at he
  rw [← g9d g D x (dkl g D x)]
  exact g.pos x _ hne
theorem fEi (g : RiemannianMetric 2 Plane) (x v w : Plane) :
    g.inner x v w =
      g.inner x (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) * v 0 * w 0 +
      g.inner x (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) * (v 0 * w 1 + v 1 * w 0) +
      g.inner x (EuclideanSpace.basisFun (Fin 2) ℝ 1)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) * v 1 * w 1 := by
  have hexp (z : Plane) : z = z 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      z 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    simpa only [Fin.sum_univ_two, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      using ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.sum_repr z).symm
  conv_lhs => rw [hexp v, hexp w]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [g.symm x (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    (EuclideanSpace.basisFun (Fin 2) ℝ 0)]
  ring
theorem sOv (g : RiemannianMetric 2 Plane)
    (D : _root_.PoincareMT.aO g) (x v w : Plane) :
    g.inner x v w = (dkl g D x 0)⁻¹ *
      (v 0 * w 0 + g9c g D x v * g9c g D x w) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let a := g.inner x (e 0) (e 0)
  let b := g.inner x (e 0) (e 1)
  let c := g.inner x (e 1) (e 1)
  let p := dkl g D x
  let rho := g.zR id x
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h0 : a * p 0 + b * p 1 = 1 := by
    have h := g9d g D x (e 0)
    rw [fEi] at h
    simpa only [e, EuclideanSpace.basisFun_apply, PiLp.single_apply,
      ite_true, h10, ite_false,
      mul_one, mul_zero, add_zero, zero_add, a, b, p] using h
  have h1 : b * p 0 + c * p 1 = 0 := by
    have h := g9d g D x (e 1)
    rw [fEi] at h
    simpa only [e, EuclideanSpace.basisFun_apply, PiLp.single_apply,
      ite_true, h01, ite_false,
      mul_one, mul_zero, add_zero, zero_add, b, c, p] using h
  have jD : rho ^ 2 = a * c - b ^ 2 := by
    have eIz := (g.aFq (f := id) (x := x)
      contMDiffAt_id (by simpa using Function.injective_id)).2
    have bEJ : rho = Real.sqrt (a * c - b ^ 2) := by
      simp only [rho, RiemannianMetric.zR, mfderiv_id,
        Matrix.det_fin_two, Matrix.of_apply]
      change Real.sqrt (a * c - b * g.inner x (e 1) (e 0)) = _
      rw [g.symm x (e 1) (e 0)]
      simp only [b, pow_two]
    change 0 < rho at eIz
    rw [bEJ] at eIz ⊢
    exact Real.sq_sqrt (Real.sqrt_pos.mp eIz).le
  have hp0 : rho ^ 2 * p 0 = c := by
    rw [jD]
    linear_combination c * h0 - b * h1
  have hp1 : rho ^ 2 * p 1 = -b := by
    rw [jD]
    linear_combination a * h1 - b * h0
  have ha : a * p 0 = 1 + rho ^ 2 * (p 1) ^ 2 := by
    linear_combination h0 - p 1 * hp1
  have hb : b * p 0 = -(rho ^ 2 * p 0 * p 1) := by
    linear_combination p 0 * hp1
  have hc : c * p 0 = rho ^ 2 * (p 0) ^ 2 := by
    linear_combination -p 0 * hp0
  rw [eq_inv_mul_iff_mul_eq₀ (jh0 g D x).ne',
    fEi]
  change p 0 * (a * v 0 * w 0 + b * (v 0 * w 1 + v 1 * w 0) +
    c * v 1 * w 1) = _
  have a5f (z : Plane) : g9c g D x z =
      rho * (-(p 1) * z 0 + p 0 * z 1) := by
    simp only [g9c, crh, add_apply, smul_apply,
      smul_eq_mul, EuclideanSpace.coe_proj, rho, p]
    ring
  rw [a5f, a5f]
  linear_combination v 0 * w 0 * ha + (v 0 * w 1 + v 1 * w 0) * hb +
    v 1 * w 1 * hc
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set VectorField
namespace PoincareMT.aO
universe u
variable {n : ℕ} {M : Type u} [Qd M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem jg0
    (e : Qk (Qa ℝ (Fin n)) M)
    (he : Qp (𝓡 n) (𝓡 n) ∞ e e.source)
    (bZS : e.MDifferentiable (𝓡 n) (𝓡 n))
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) :
    ∃ (g' : RiemannianMetric n (Qa ℝ (Fin n)))
      (_D : aO g') (V : Set (Qa ℝ (Fin n))),
      IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧
        ∀ y ∈ V, g'.jd y = g.c7 e y := by
  apply RiemannianMetric.aIZ e.open_source hx
    (g.c7 e)
  · intro y hy
    exact (g.aii
      ((he y hy).contMDiffAt (e.open_source.mem_nhds hy))).contDiffWithinAt
  · intro y hy v w
    exact g.symm (e y) _ _
  · intro y hy v hv
    apply g.pos (e y)
    intro hz
    apply hv
    apply bZS.mfderiv_injective hy
    rw [map_zero]
    convert! hz using 1
theorem e9Q
    (D : aO g)
    (e : Qk (Qa ℝ (Fin n)) M)
    (he : Qp (𝓡 n) (𝓡 n) ∞ e e.source)
    (he' : Qp (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {u : M → ℝ} {x : Qa ℝ (Fin n)}
    (hx : x ∈ e.source)
    (hu : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ u (e x)) :
    g.zR e x * D.laplacian u (e x) =
      ∑ i, fderiv ℝ (fun y => g.zR e y *
        WithLp.ofLp (mpullback (𝓡 n) (𝓡 n) e (D.gradient u) y) i) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have bZS : e.MDifferentiable (𝓡 n) (𝓡 n) := ⟨
    fun y hy => (he y hy).mdifferentiableWithinAt (by simp),
    fun y hy => (he' y hy).mdifferentiableWithinAt (by simp)⟩
  obtain ⟨g', D', V, hVo, hxV, _, hcoeff⟩ :=
    jg0 (g := g) e he bZS hx
  have hef := (he x hx).contMDiffAt (e.open_source.mem_nhds hx)
  have hi (y : Qa ℝ (Fin n)) (hy : y ∈ e.source) :
      (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible := ⟨bZS.mfderiv hy, rfl⟩
  have hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact hi y hy
  have d7 : ∀ᶠ y in 𝓝 x, ∀ a b : Qc (𝓡 n) y,
      g'.inner y a b = g.inner (e y)
        (mfderiv (𝓡 n) (𝓡 n) e y a) (mfderiv (𝓡 n) (𝓡 n) e y b) := by
    filter_upwards [hVo.mem_nhds hxV] with y hy
    have hc := hcoeff y hy
    intro a b
    rw [show g'.inner y a b = g'.jd y a b by rfl, hc]
    rfl
  have oR : D'.gradient (u ∘ e) =ᶠ[𝓝 x]
      mpullback (𝓡 n) (𝓡 n) e (D.gradient u) := by
    have hu1 := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
      (hu.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞))
    filter_upwards [e.open_source.mem_nhds hx, hef.continuousAt.eventually hu1, d7]
      with y hye huy hmy
    exact D'.cX1 D (bZS.mdifferentiableAt hye)
      (huy.mdifferentiableAt (by simp)) (hi y hye) hmy
  have ab7 := D'.b89 D hef hinv d7 hu
  have hden : g'.zR id =ᶠ[𝓝 x] g.zR e := by
    filter_upwards [d7] with y hy
    unfold RiemannianMetric.zR
    simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply]
    congr 2
    ext i j
    exact hy _ _
  rw [← hden.self_of_nhds, ← ab7,
    D'.jgM
      (contMDiffAt_iff_contDiffAt.mp (hu.comp x hef))]
  apply Finset.sum_congr rfl
  intro i _
  have aqc : (fun y => g'.zR id y *
      WithLp.ofLp (D'.gradient (u ∘ e) y) i) =ᶠ[𝓝 x]
      (fun y => g.zR e y *
        WithLp.ofLp (mpullback (𝓡 n) (𝓡 n) e (D.gradient u) y) i) := by
    filter_upwards [hden, oR] with y hyd hyg
    rw [hyd, hyg]
  exact congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ =>
    L (EuclideanSpace.basisFun (Fin n) ℝ i)) aqc.fderiv_eq
theorem nSG
    (D : aO g)
    (e : Qk (Qa ℝ (Fin n)) M)
    (he : Qp (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qp (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {f : M → ℝ} {x : Qa ℝ (Fin n)}
    (hx : x ∈ e.source) (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (e x)) :
    ContDiffAt ℝ ∞ (mpullback (𝓡 n) (𝓡 n) e (D.gradient f)) x := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have h := (D.aH7 hf).mpullback_vectorField_preimage
    (he.contMDiffAt (e.open_source.mem_nhds hx))
    (show (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible from ⟨hD.mfderiv hx, rfl⟩)
    (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  exact contMDiffAt_iff_contDiffAt.mp (by
    simpa using (Bundle.contMDiffAt_totalSpace.mp h).2)
theorem nSH
    (D : aO g)
    (e : Qk (Qa ℝ (Fin n)) M)
    (he : Qp (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qp (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {f : M → ℝ} {x : Qa ℝ (Fin n)}
    (hx : x ∈ e.source) (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (e x))
    (i : Fin n) :
    ContDiffAt ℝ ∞ (fun y => g.zR e y *
      WithLp.ofLp (mpullback (𝓡 n) (𝓡 n) e (D.gradient f) y) i) x := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ := (g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (hD.mfderiv_injective hx)).1
  have jU : ContDiffAt ℝ ∞
      (fun y => WithLp.ofLp
        (mpullback (𝓡 n) (𝓡 n) e (D.gradient f) y) i) x := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x
      (D.nSG e he hei hx hf)
  exact hρ.mul jU
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter VectorField
namespace PoincareMT.aO
universe u v
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qd M] [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
  [Qd N] [Qg (Qa ℝ (Fin n)) N]
  [Qh (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
  {f : M → N} {x : M} {u : N → ℝ}
theorem cx3
    (D : aO g) (D' : aO h)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b : Qc (𝓡 n) y,
      g.inner y a b = h.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b))
    (hu : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ u (f x))
    (v w : Qc (𝓡 n) x) :
    D.k8 (u ∘ f) x v w = D'.k8 u (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) := by
  have hf1 := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hf.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞))
  have hu1 := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hu.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞))
  have oR : D.gradient (u ∘ f) =ᶠ[𝓝 x]
      mpullback (𝓡 n) (𝓡 n) f (D'.gradient u) := by
    filter_upwards [hf1, hf.continuousAt.eventually hu1, hinv, d7]
      with y hfy huy hiy hmy
    exact D.cX1 D' (hfy.mdifferentiableAt (by simp))
      (huy.mdifferentiableAt (by simp)) hiy hmy
  have hsource := (D.aH7 (hu.comp x hf)).mdifferentiableAt (by simp)
  have hpull : Qs (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% (mpullback (𝓡 n) (𝓡 n) f (D'.gradient u))) x := by
    apply hsource.congr_of_eventuallyEq
    filter_upwards [oR] with y hy
    simp only [← hy]
  have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hsource hpull (by simp) oR
  rw [D.aHf (hu.comp x hf),
    D'.aHf hu, congrArg (fun L ↦ L v) hc,
    D.bZP D' hf hinv d7
      ((D'.aH7 hu).mdifferentiableAt (by simp)),
    d7.self_of_nhds]
  simp only [hinv.self_of_nhds.self_apply_inverse]
theorem kKG
    (D : aO g) (D' : aO h)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b : Qc (𝓡 n) y,
      g.inner y a b = h.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b))
    (hu : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ u (f x))
    {C : ℝ}
    (hbound : ∀ v w : Qc (𝓡 n) x,
      |D.k8 (u ∘ f) x v w| ≤ C * g.cV x v * g.cV x w)
    (v w : Qc (𝓡 n) (f x)) :
    |D'.k8 u (f x) v w| ≤ C * h.cV (f x) v * h.cV (f x) w := by
  have hnorm (a : Qc (𝓡 n) (f x)) :
      g.cV x ((mfderiv (𝓡 n) (𝓡 n) f x).inverse a) =
        h.cV (f x) a := by
    unfold RiemannianMetric.cV
    rw [d7.self_of_nhds]
    simp only [hinv.self_of_nhds.self_apply_inverse]
  have hb := hbound ((mfderiv (𝓡 n) (𝓡 n) f x).inverse v)
    ((mfderiv (𝓡 n) (𝓡 n) f x).inverse w)
  rw [D.cx3 D' hf hinv d7 hu] at hb
  simpa only [hinv.self_of_nhds.self_apply_inverse, hnorm] using hb
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Manifold Bundle Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M N : Type*} [Qd M] [Qd N]
  [Qg (Qa ℝ (Fin n)) M]
  [Qg (Qa ℝ (Fin n)) N]
  [Qh (𝓡 n) ∞ M] [Qh (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
  {f : M → N} {U : Set M}
private theorem nPS
    (hU : IsOpen U) (hf : Qp (𝓡 n) (𝓡 n) ∞ f U)
    (p : M) (r : N) {x : Qa ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) p).target)
    (hxU : (extChartAt (𝓡 n) p).symm x ∈ U)
    (hr : f ((extChartAt (𝓡 n) p).symm x) ∈ (extChartAt (𝓡 n) r).source) :
    ContDiffAt ℝ ∞ (fun y => extChartAt (𝓡 n) r
      (f ((extChartAt (𝓡 n) p).symm y))) x := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hr)).comp x
    (((hf _ hxU).contMDiffAt (hU.mem_nhds hxU)).comp x
      ((contMDiffOn_extChartAt_symm p).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hx)))
private theorem sBM
    (hU : IsOpen U) (hf : Qp (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ a b : Qc (𝓡 n) y,
      g.inner y a b = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y a)
        (mfderiv (𝓡 n) (𝓡 n) f y b))
    (p : M) (r : N) {x : Qa ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) p).target)
    (hxU : (extChartAt (𝓡 n) p).symm x ∈ U)
    (hr : f ((extChartAt (𝓡 n) p).symm x) ∈ (extChartAt (𝓡 n) r).source)
    (u v : Qa ℝ (Fin n)) :
    let F := fun y => extChartAt (𝓡 n) r (f ((extChartAt (𝓡 n) p).symm y))
    g.c7 (extChartAt (𝓡 n) p).symm x u v =
      h.c7 (extChartAt (𝓡 n) r).symm (F x)
        (fderiv ℝ F x u) (fderiv ℝ F x v) := by
  let c := extChartAt (𝓡 n) p
  let d := extChartAt (𝓡 n) r
  let F := fun y => d (f (c.symm y))
  have hc := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hx)
  have hfx := (hf _ hxU).contMDiffAt (hU.mem_nhds hxU)
  have hF := nPS hU hf p r hx hxU hr
  have hd := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) r).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) r).mem_nhds (d.map_source hr))
  have heq : (d.symm ∘ F) =ᶠ[𝓝 x] (f ∘ c.symm) := by
    filter_upwards [(hfx.continuousAt.comp hc.continuousAt).preimage_mem_nhds
      ((isOpen_extChartAt_source r).mem_nhds hr)] with y hy
    exact d.left_inv hy
  have hderiv := mfderiv_comp x (hd.mdifferentiableAt (by simp))
    (hF.differentiableAt (by simp)).mdifferentiableAt
  rw [heq.mfderiv_eq,
    mfderiv_comp x (hfx.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at hderiv
  have he (a : Qa ℝ (Fin n)) :
      mfderiv (𝓡 n) (𝓡 n) f (c.symm x) (mfderiv (𝓡 n) (𝓡 n) c.symm x a) =
        mfderiv (𝓡 n) (𝓡 n) d.symm (F x) (fderiv ℝ F x a) :=
    congrArg (fun L => L a) hderiv
  change g.inner (c.symm x) (mfderiv (𝓡 n) (𝓡 n) c.symm x u)
      (mfderiv (𝓡 n) (𝓡 n) c.symm x v) =
    h.inner (d.symm (F x)) (mfderiv (𝓡 n) (𝓡 n) d.symm (F x) (fderiv ℝ F x u))
      (mfderiv (𝓡 n) (𝓡 n) d.symm (F x) (fderiv ℝ F x v))
  rw [d7 _ hxU, he, he]
  have hpoint : d.symm (F x) = f (c.symm x) := heq.self_of_nhds
  exact congrArg (fun a : N => h.inner a
    (mfderiv (𝓡 n) (𝓡 n) d.symm (F x) (fderiv ℝ F x u))
    (mfderiv (𝓡 n) (𝓡 n) d.symm (F x) (fderiv ℝ F x v))) hpoint.symm
private theorem sBN
    (hU : IsOpen U) (hf : Qp (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ a b : Qc (𝓡 n) y,
      g.inner y a b = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y a)
        (mfderiv (𝓡 n) (𝓡 n) f y b))
    (p : M) (r : N) {q w : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (htp : q t ∈ (extChartAt (𝓡 n) p).target)
    (htU : (extChartAt (𝓡 n) p).symm (q t) ∈ U)
    (htr : f ((extChartAt (𝓡 n) p).symm (q t)) ∈ (extChartAt (𝓡 n) r).source)
    (hq : Qt q (w t) t)
    (hw : Qt w
      (-ajp (g.c7 (extChartAt (𝓡 n) p).symm)
        (q t) (w t) (w t)) t) :
    let F := fun y => extChartAt (𝓡 n) r (f ((extChartAt (𝓡 n) p).symm y))
    Qt (fun s => F (q s)) (fderiv ℝ F (q t) (w t)) t ∧
      Qt (fun s => fderiv ℝ F (q s) (w s))
        (-ajp (h.c7 (extChartAt (𝓡 n) r).symm)
          (F (q t)) (fderiv ℝ F (q t) (w t)) (fderiv ℝ F (q t) (w t))) t := by
  let F := fun y => extChartAt (𝓡 n) r (f ((extChartAt (𝓡 n) p).symm y))
  have hp := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds htp)
  have hfp := (hf _ htU).contMDiffAt (hU.mem_nhds htU)
  have hm : ∀ᶠ y in 𝓝 (q t), ∀ u v,
      g.c7 (extChartAt (𝓡 n) p).symm y u v =
        h.c7 (extChartAt (𝓡 n) r).symm (F y)
          (fderiv ℝ F y u) (fderiv ℝ F y v) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds htp,
      hp.continuousAt.preimage_mem_nhds (hU.mem_nhds htU),
      (hfp.continuousAt.comp hp.continuousAt).preimage_mem_nhds
        ((isOpen_extChartAt_source r).mem_nhds htr)] with y hyp hyU hyr u v
    exact sBM hU hf d7 p r hyp hyU hyr u v
  have hinv := g.aDh p htp
  have hsurj : Function.Surjective (fderiv ℝ F (q t)) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
    intro u v huv
    apply hinv.injective
    ext z
    change fderiv ℝ F (q t) u = fderiv ℝ F (q t) v at huv
    rw [hm.self_of_nhds u z, hm.self_of_nhds v z, huv]
  have fDg := (extChartAt (𝓡 n) r).map_source htr
  exact jfM
    (B := g.c7 (extChartAt (𝓡 n) p).symm)
    (C := h.c7 (extChartAt (𝓡 n) r).symm)
    (f := F) (q := q) (w := w) (t := t)
    (((g.apf p _ htp).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds htp)).differentiableAt (by simp))
    (((h.apf r _ fDg).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) r).mem_nhds fDg)).differentiableAt (by simp))
    hinv (h.aDh r fDg) (fun u v => h.symm _ _ _)
    (nPS hU hf p r htp htU htr) hsurj hm hq hw
theorem og.gly
    (hU : IsOpen U) (hf : Qp (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ a b : Qc (𝓡 n) y,
      g.inner y a b = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y a)
        (mfderiv (𝓡 n) (𝓡 n) f y b))
    {γ : ℝ → M} {I : Set ℝ} (hγ : g.og γ I)
    (hγU : MapsTo γ I U) : h.og (f ∘ γ) I := by
  intro t ht
  obtain ⟨p, q, w, hlocal⟩ := hγ t ht
  let r := f (γ t)
  let F := fun y => extChartAt (𝓡 n) r (f ((extChartAt (𝓡 n) p).symm y))
  have d25 := (hγ.contMDiffAt ht).continuousAt
  have hft := (hf _ (hγU ht)).contMDiffAt (hU.mem_nhds (hγU ht))
  have hdomain : ∀ᶠ s in 𝓝 t, γ s ∈ U :=
    d25.preimage_mem_nhds (hU.mem_nhds (hγU ht))
  have htarget : ∀ᶠ s in 𝓝 t, f (γ s) ∈ (extChartAt (𝓡 n) r).source :=
    (hft.continuousAt.comp d25).preimage_mem_nhds
      ((isOpen_extChartAt_source r).mem_nhds (mem_extChartAt_source r))
  refine ⟨r, (fun s => F (q s)), (fun s => fderiv ℝ F (q s) (w s)), ?_⟩
  filter_upwards [hlocal, hdomain, htarget] with s hs hsU hsr
  have hsU' : (extChartAt (𝓡 n) p).symm (q s) ∈ U := hs.1 ▸ hsU
  have hsr' : f ((extChartAt (𝓡 n) p).symm (q s)) ∈ (extChartAt (𝓡 n) r).source :=
    hs.1 ▸ hsr
  refine ⟨?_, (extChartAt (𝓡 n) r).map_source hsr', ?_⟩
  · change f (γ s) = (extChartAt (𝓡 n) r).symm
      (extChartAt (𝓡 n) r (f ((extChartAt (𝓡 n) p).symm (q s))))
    rw [hs.1, (extChartAt (𝓡 n) r).left_inv hsr']
  · exact sBN hU hf d7 p r
      hs.2.1 hsU' hsr' hs.2.2.1 hs.2.2.2
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qd M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma odc (D : aO g)
    {T : r6 n M 3} (hT : vX T) :
    let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective ![2, 3, 0, 4, 1, 5, 6] (by decide)
    g.ak7 (fun y z => tensorProduct D.wX T y (z ∘ σ)) =
      fun y z => T y ![D.curvature y (z 0) (z 1) (z 2), z 3, z 4] := by
  dsimp only
  funext y z
  have h := D.epn hT y ![z 2, z 3, z 4] 0 (z 0) (z 1) (z 2)
  have hu (w : Qc (𝓡 n) y) : Function.update ![z 2, z 3, z 4] 0 w =
      ![w, z 3, z 4] := by ext i; fin_cases i <;> simp
  simp only [hu] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective ![2, 3, 0, 4, 1, 5, 6] (by decide)
  have hz : (Fin.cons (g.orthonormalBasis y i)
      (Fin.cons (g.orthonormalBasis y i) z)) ∘ σ =
      ![z 0, z 1, g.orthonormalBasis y i, z 2, g.orthonormalBasis y i, z 3, z 4] := by
    ext j; fin_cases j <;> rfl
  change tensorProduct D.wX T y
    ((Fin.cons (g.orthonormalBasis y i) (Fin.cons (g.orthonormalBasis y i) z)) ∘ σ) = _
  rw [hz]
  change D.jW y (z 0) (z 1) (g.orthonormalBasis y i) (z 2) *
    T y (fun j => ![z 0, z 1, g.orthonormalBasis y i, z 2,
      g.orthonormalBasis y i, z 3, z 4] (Fin.natAdd 4 j)) = _
  congr 1
  congr 1
  ext j; fin_cases j <;> rfl
lemma jow
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T) :
    vX (fun y (z : Fin 5 → Qc (𝓡 n) y) =>
      T y ![D.curvature y (z 0) (z 1) (z 2), z 3, z 4]) := by
  rw [← D.odc hT]
  exact ((bHX hD.1 hT).perm _).ak7
lemma kVN
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T)
    (x : M) (p a b c d e : Qc (𝓡 n) x) :
    D.j7 (fun y z =>
        T y ![D.curvature y (z 0) (z 1) (z 2), z 3, z 4]) x ![p, a, b, c, d, e] =
      ∑ i, (D.j7 D.wX x
          ![p, a, b, g.orthonormalBasis x i, c] * T x ![g.orthonormalBasis x i, d, e] +
        D.jW x a b (g.orthonormalBasis x i) c *
          D.j7 T x ![p, g.orthonormalBasis x i, d, e]) := by
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective ![2, 3, 0, 4, 1, 5, 6] (by decide)
  have hP := bHX hD.1 hT
  rw [← D.odc hT]
  have htrace := D.cq1 (hP.perm σ) x p ![a, b, c, d, e]
  simp only [Matrix.Fin.cons_vecCons] at htrace
  rw [htrace]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.bpY]
  have heq : Fin.cons p (fun j : Fin 7 =>
      ![p, g.orthonormalBasis x i, g.orthonormalBasis x i, a, b, c, d, e]
        (σ j).succ) = ![p, a, b, g.orthonormalBasis x i, c, g.orthonormalBasis x i, d, e] := by
    ext j; fin_cases j <;> rfl
  change D.j7 (tensorProduct D.wX T) x
    (Fin.cons p (fun j =>
      ![p, g.orthonormalBasis x i, g.orthonormalBasis x i, a, b, c, d, e] (σ j).succ)) = _
  rw [heq]
  have hp := D.cO7 hD.1 hT x p
    ![a, b, g.orthonormalBasis x i, c, g.orthonormalBasis x i, d, e]
  simp only [Matrix.Fin.cons_vecCons] at hp
  rw [hp]
  congr 1
  · congr 1
    congr 1
    ext j; fin_cases j <;> rfl
  · congr 1
    congr 1
    ext j; fin_cases j <;> rfl
private lemma odf (D : aO g)
    (T : r6 n M 3) :
    (fun y (z : Fin 5 → Qc (𝓡 n) y) =>
      T y ![z 2, D.curvature y (z 0) (z 1) (z 3), z 4]) =
      fun y z => (fun w : Fin 5 → Qc (𝓡 n) y =>
        T y (![D.curvature y (w 0) (w 1) (w 2), w 3, w 4] ∘ Equiv.swap 0 1))
          (z ∘ Equiv.swap 2 3) := by
  funext y z
  congr 1
  ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
lemma odg
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T) :
    vX (fun y (z : Fin 5 → Qc (𝓡 n) y) =>
      T y ![z 2, D.curvature y (z 0) (z 1) (z 3), z 4]) := by
  rw [D.odf T]
  exact (D.jow hD
    (hT.perm (Equiv.swap 0 1))).perm (Equiv.swap 2 3)
lemma tzZ
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T)
    (x : M) (p a b c d e : Qc (𝓡 n) x) :
    D.j7 (fun y z =>
        T y ![z 2, D.curvature y (z 0) (z 1) (z 3), z 4]) x ![p, a, b, c, d, e] =
      ∑ i, (D.j7 D.wX x
          ![p, a, b, g.orthonormalBasis x i, d] * T x ![c, g.orthonormalBasis x i, e] +
        D.jW x a b (g.orthonormalBasis x i) d *
          D.j7 T x ![p, c, g.orthonormalBasis x i, e]) := by
  let U : r6 n M 3 := fun y z => T y (z ∘ Equiv.swap 0 1)
  let L : r6 n M 5 := fun y z =>
    U y ![D.curvature y (z 0) (z 1) (z 2), z 3, z 4]
  rw [D.odf T]
  change D.j7 (fun y z => L y (z ∘ Equiv.swap 2 3)) x
    ![p, a, b, c, d, e] = _
  rw [D.bpY]
  have hs : Fin.cons p (fun i : Fin 5 => ![p, a, b, c, d, e] ((Equiv.swap 2 3 i).succ)) =
      ![p, a, b, d, c, e] := by
    ext i; fin_cases i <;> simp [Equiv.swap_apply_def] <;> rfl
  change D.j7 L x
    (Fin.cons p (fun i => ![p, a, b, c, d, e] ((Equiv.swap 2 3 i).succ))) = _
  rw [hs]
  change D.j7
    (fun y z => U y ![D.curvature y (z 0) (z 1) (z 2), z 3, z 4]) x ![p, a, b, d, c, e] = _
  rw [D.kVN hD (hT.perm (Equiv.swap 0 1))]
  apply Finset.sum_congr rfl
  intro i _
  have hU : U x ![g.orthonormalBasis x i, c, e] = T x ![c, g.orthonormalBasis x i, e] := by
    change T x (![g.orthonormalBasis x i, c, e] ∘ Equiv.swap 0 1) = _
    congr 1
    ext j; fin_cases j <;> simp [Equiv.swap_apply_def]
  have hDU : D.j7 U x ![p, g.orthonormalBasis x i, c, e] =
      D.j7 T x ![p, c, g.orthonormalBasis x i, e] := by
    rw [show U = (fun y z => T y (z ∘ Equiv.swap 0 1)) from rfl,
      D.bpY]
    congr 1
    ext j; fin_cases j <;> simp [Equiv.swap_apply_def] <;> rfl
  change _ * U x ![g.orthonormalBasis x i, c, e] +
    _ * D.j7 U x ![p, g.orthonormalBasis x i, c, e] = _
  rw [hU, hDU]
private lemma odh (D : aO g)
    (T : r6 n M 3) :
    (fun y (z : Fin 5 → Qc (𝓡 n) y) =>
      T y ![z 2, z 3, D.curvature y (z 0) (z 1) (z 4)]) =
      fun y z => (fun w : Fin 5 → Qc (𝓡 n) y =>
        T y (![D.curvature y (w 0) (w 1) (w 2), w 3, w 4] ∘ Equiv.swap 0 2))
          (z ∘ Equiv.swap 2 4) := by
  funext y z
  congr 1
  ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
lemma tz0
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T) :
    vX (fun y (z : Fin 5 → Qc (𝓡 n) y) =>
      T y ![z 2, z 3, D.curvature y (z 0) (z 1) (z 4)]) := by
  rw [D.odh T]
  exact (D.jow hD
    (hT.perm (Equiv.swap 0 2))).perm (Equiv.swap 2 4)
lemma tz1
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T)
    (x : M) (p a b c d e : Qc (𝓡 n) x) :
    D.j7 (fun y z =>
        T y ![z 2, z 3, D.curvature y (z 0) (z 1) (z 4)]) x ![p, a, b, c, d, e] =
      ∑ i, (D.j7 D.wX x
          ![p, a, b, g.orthonormalBasis x i, e] * T x ![c, d, g.orthonormalBasis x i] +
        D.jW x a b (g.orthonormalBasis x i) e *
          D.j7 T x ![p, c, d, g.orthonormalBasis x i]) := by
  let U : r6 n M 3 := fun y z => T y (z ∘ Equiv.swap 0 2)
  let L : r6 n M 5 := fun y z =>
    U y ![D.curvature y (z 0) (z 1) (z 2), z 3, z 4]
  rw [D.odh T]
  change D.j7 (fun y z => L y (z ∘ Equiv.swap 2 4)) x
    ![p, a, b, c, d, e] = _
  rw [D.bpY]
  have hs : Fin.cons p (fun i : Fin 5 => ![p, a, b, c, d, e] ((Equiv.swap 2 4 i).succ)) =
      ![p, a, b, e, d, c] := by
    ext i; fin_cases i <;> simp [Equiv.swap_apply_def] <;> rfl
  change D.j7 L x
    (Fin.cons p (fun i => ![p, a, b, c, d, e] ((Equiv.swap 2 4 i).succ))) = _
  rw [hs]
  change D.j7
    (fun y z => U y ![D.curvature y (z 0) (z 1) (z 2), z 3, z 4]) x ![p, a, b, e, d, c] = _
  rw [D.kVN hD (hT.perm (Equiv.swap 0 2))]
  apply Finset.sum_congr rfl
  intro i _
  have hU : U x ![g.orthonormalBasis x i, d, c] = T x ![c, d, g.orthonormalBasis x i] := by
    change T x (![g.orthonormalBasis x i, d, c] ∘ Equiv.swap 0 2) = _
    congr 1
    ext j; fin_cases j <;> simp [Equiv.swap_apply_def]
  have hDU : D.j7 U x ![p, g.orthonormalBasis x i, d, c] =
      D.j7 T x ![p, c, d, g.orthonormalBasis x i] := by
    rw [show U = (fun y z => T y (z ∘ Equiv.swap 0 2)) from rfl,
      D.bpY]
    congr 1
    ext j; fin_cases j <;> simp [Equiv.swap_apply_def] <;> rfl
  change _ * U x ![g.orthonormalBasis x i, d, c] +
    _ * D.j7 U x ![p, g.orthonormalBasis x i, d, c] = _
  rw [hU, hDU]
lemma tz2
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T)
    (x : M) (p a b c d e : Qc (𝓡 n) x) :
    D.j7 (fun y z =>
        D.c8S T y (z 0) (z 1) ![z 2, z 3, z 4]) x ![p, a, b, c, d, e] =
      ∑ i, (D.j7 D.wX x
          ![p, a, b, g.orthonormalBasis x i, c] * T x ![g.orthonormalBasis x i, d, e] +
        D.jW x a b (g.orthonormalBasis x i) c *
          D.j7 T x ![p, g.orthonormalBasis x i, d, e] +
        D.j7 D.wX x
          ![p, a, b, g.orthonormalBasis x i, d] * T x ![c, g.orthonormalBasis x i, e] +
        D.jW x a b (g.orthonormalBasis x i) d *
          D.j7 T x ![p, c, g.orthonormalBasis x i, e] +
        D.j7 D.wX x
          ![p, a, b, g.orthonormalBasis x i, e] * T x ![c, d, g.orthonormalBasis x i] +
        D.jW x a b (g.orthonormalBasis x i) e *
          D.j7 T x ![p, c, d, g.orthonormalBasis x i]) := by
  simp_rw [D.ocT]
  rw [D.crw
    ((D.jow hD hT).add
      (D.odg hD hT))
    (D.tz0 hD hT)]
  rw [D.crw
    (D.jow hD hT)
    (D.odg hD hT)]
  dsimp only
  rw [D.kVN hD hT,
    D.tzZ hD hT,
    D.tz1 hD hT]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qd M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma tzO
    (D : aO g) (hD : D.adt)
    {T : r6 n M 2} (hT : vX T)
    (x : M) (a b c : Qc (𝓡 n) x) :
    let e := g.orthonormalBasis x
    let S : r6 n M 4 := fun y z =>
      T y ![D.curvature y (z 0) (z 1) (z 2), z 3] +
        T y ![z 2, D.curvature y (z 0) (z 1) (z 3)]
    D.j7 (D.agS T) x ![a, b, c] -
        D.agS (D.j7 T) x ![a, b, c] =
      -∑ i, (D.j7 T x ![D.curvature x a (e i) (e i), b, c] +
        D.j7 T x ![e i, D.curvature x a (e i) b, c] +
        D.j7 T x ![e i, b, D.curvature x a (e i) c] +
        D.j7 S x ![e i, a, e i, b, c]) := by
  let S : r6 n M 4 := fun y z =>
    T y ![D.curvature y (z 0) (z 1) (z 2), z 3] +
      T y ![z 2, D.curvature y (z 0) (z 1) (z 3)]
  let A := D.j7 T
  let B := D.j7 A
  have hA := hD.2.2.1 _ _ hT
  have hB := hD.2.2.1 _ _ hA
  have hperm (y : M) (z : Fin 4 → Qc (𝓡 n) y) :
      z ∘ Equiv.swap 0 1 = ![z 1, z 0, z 2, z 3] := by
    ext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  have hS : S = fun y z => B y (z ∘ Equiv.swap 0 1) - B y z := by
    funext y z
    have h := D.kPF hT y (z 0) (z 1) (z 2) (z 3)
    have hz : ![z 0, z 1, z 2, z 3] = z := by ext i; fin_cases i <;> rfl
    simp only [S, hperm]
    dsimp only [B, A]
    rw [hz] at h
    linarith only [h]
  have hDS (d p q r s : Qc (𝓡 n) x) :
      D.j7 S x ![d, p, q, r, s] =
        D.j7 B x ![d, q, p, r, s] -
          D.j7 B x ![d, p, q, r, s] := by
    rw [hS, D.cYN (hB.perm (Equiv.swap 0 1)) hB]
    dsimp only
    rw [D.bpY]
    congr 2
    ext i
    fin_cases i <;> simp [Equiv.swap_apply_def] <;> rfl
  have hpoint (d : Qc (𝓡 n) x) :
      D.j7 B x ![a, d, d, b, c] -
        D.j7 B x ![d, d, a, b, c] =
      -(A x ![D.curvature x a d d, b, c] + A x ![d, D.curvature x a d b, c] +
        A x ![d, b, D.curvature x a d c] + D.j7 S x ![d, a, d, b, c]) := by
    have h := D.d40 hA x a d ![d, b, c]
    change D.j7 B x (Fin.cons a (Fin.cons d ![d, b, c])) -
      D.j7 B x (Fin.cons d (Fin.cons a ![d, b, c])) =
      -D.c8S A x a d ![d, b, c] at h
    rw [D.tzt] at h
    simp only [Matrix.Fin.cons_vecCons] at h
    rw [hDS]
    linarith only [h]
  dsimp only
  have htrace := D.jos hD hT x a ![b, c]
  simp only [Matrix.Fin.cons_vecCons] at htrace
  rw [htrace]
  simp only [agS, aaC,
    Matrix.Fin.cons_vecCons, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => hpoint _)
lemma tzP
    (D : aO g) (hD : D.adt)
    {T : r6 n M 2} (hT : vX T)
    (x : M) (a b c : Qc (𝓡 n) x) :
    let e := g.orthonormalBasis x
    D.j7 (D.agS T) x ![a, b, c] -
        D.agS (D.j7 T) x ![a, b, c] =
      2 * (∑ i, ∑ j, D.jW x a (e i) b (e j) *
        D.j7 T x ![e i, e j, c]) +
      2 * (∑ i, ∑ j, D.jW x a (e i) c (e j) *
        D.j7 T x ![e i, b, e j]) -
      (∑ i, D.e4 x a (e i) * D.j7 T x ![e i, b, c]) +
      (∑ j, (D.j7 D.v9 x ![e j, a, b] -
        D.j7 D.v9 x ![b, a, e j]) * T x ![e j, c]) +
      (∑ j, (D.j7 D.v9 x ![e j, a, c] -
        D.j7 D.v9 x ![c, a, e j]) * T x ![b, e j]) := by
  let e := g.orthonormalBasis x
  let A := D.j7 T
  have hA := hD.2.2.1 _ _ hT
  have hleft (i : Fin (Module.finrank ℝ (Qc (𝓡 n) x))) :
      A x ![e i, D.curvature x a (e i) b, c] =
        ∑ j, D.jW x a (e i) (e j) b * A x ![e i, e j, c] := by
    have h := D.epn hA x ![e i, b, c] 1 a (e i) b
    have hu (w : Qc (𝓡 n) x) :
        Function.update ![e i, b, c] 1 w = ![e i, w, c] := by
      ext q
      fin_cases q <;> simp
    simpa only [hu] using h
  have hright (i : Fin (Module.finrank ℝ (Qc (𝓡 n) x))) :
      A x ![e i, b, D.curvature x a (e i) c] =
        ∑ j, D.jW x a (e i) (e j) c * A x ![e i, b, e j] := by
    have h := D.epn hA x ![e i, b, c] 2 a (e i) c
    have hu (w : Qc (𝓡 n) x) :
        Function.update ![e i, b, c] 2 w = ![e i, b, w] := by
      ext q
      fin_cases q <;> simp
    simpa only [hu] using h
  have awc := D.oc4 hA x a ![b, c]
  simp only [Matrix.Fin.cons_vecCons] at awc
  have hdiv (s : Qc (𝓡 n) x) (f : Fin (Module.finrank ℝ (Qc (𝓡 n) x)) → ℝ) :
      (∑ i, ∑ j, D.j7 D.wX x
          ![e i, a, e i, e j, s] * f j) =
        ∑ j, (D.j7 D.v9 x ![s, a, e j] -
          D.j7 D.v9 x ![e j, a, s]) * f j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    congr 1
    exact D.jou hD x a s (e j)
  have z8 := D.tzO hD hT x a b c
  dsimp only at z8 ⊢
  simp_rw [D.tzQ hD hT] at z8
  change _ = -∑ i, (A x ![D.curvature x a (e i) (e i), b, c] +
    A x ![e i, D.curvature x a (e i) b, c] + A x ![e i, b, D.curvature x a (e i) c] +
    ∑ j, (D.j7 D.wX x ![e i, a, e i, e j, b] *
      T x ![e j, c] + D.jW x a (e i) (e j) b * A x ![e i, e j, c] +
      D.j7 D.wX x ![e i, a, e i, e j, c] *
      T x ![b, e j] + D.jW x a (e i) (e j) c * A x ![e i, b, e j])) at z8
  simp_rw [hleft, hright] at z8
  simp only [Finset.sum_add_distrib] at z8
  rw [awc, hdiv b (fun j => T x ![e j, c]), hdiv c (fun j => T x ![b, e j])] at z8
  have bgF (i j : Fin (Module.finrank ℝ (Qc (𝓡 n) x)))
      (s : Qc (𝓡 n) x) :
      D.jW x a (e i) (e j) s = -D.jW x a (e i) s (e j) :=
    (hD.2.2.2.1 x a (e i) (e j) s).1
  simp_rw [bgF] at z8
  simp only [neg_mul, Finset.sum_neg_distrib, sub_mul, Finset.sum_sub_distrib] at z8 ⊢
  change _ = _ at z8
  dsimp only [A, e] at z8
  linarith only [z8]
end PoincareMT.aO
end
section
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Riemannian.aVo
variable {E F : Type*}
  [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qe ℝ F] [CompleteSpace F]
def coefficient (Γ : E → E →L[ℝ] F →L[ℝ] F) (x : E) (t : ℝ) : F →L[ℝ] F :=
  -(Γ (t • x) x)
def solution (Γ : E → E →L[ℝ] F →L[ℝ] F) (v : F) : E → ℝ → F :=
  ODE.aOT.ayJ (coefficient Γ) (-2) 2 0 (fun _ => v)
def field (Γ : E → E →L[ℝ] F →L[ℝ] F) (v : F) (x : E) : F :=
  solution Γ v x 1
omit [FiniteDimensional ℝ E] [CompleteSpace F] in
lemma kVW {Γ : E → E →L[ℝ] F →L[ℝ] F}
    (hΓ : Qi ℝ ∞ Γ) : Qi ℝ ∞ (Function.uncurry (coefficient Γ)) := by
  exact ((hΓ.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst).neg
omit [FiniteDimensional ℝ E] [CompleteSpace F] in
@[simp] lemma tAp (Γ : E → E →L[ℝ] F →L[ℝ] F) (v : F) (x : E) :
    solution Γ v x 0 = v := by
  exact ODE.aOT.epp _ _ _ _ _ _
omit [FiniteDimensional ℝ E] in
lemma hOj {Γ : E → E →L[ℝ] F →L[ℝ] F}
    (hΓ : Qi ℝ ∞ Γ) (v : F) (x : E) {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    Qt (solution Γ v x) (-(Γ (t • x) x (solution Γ v x t))) t := by
  exact ODE.aOT.eK0 (by norm_num)
    (U := univ) (kVW hΓ).continuous.continuousOn (mem_univ x) ht
lemma kP8 {Γ : E → E →L[ℝ] F →L[ℝ] F}
    (hΓ : Qi ℝ ∞ Γ) (v : F) :
    Qq ℝ ∞ (Function.uncurry (solution Γ v)) (univ ×ˢ Ioo (-2 : ℝ) 2) := by
  exact ODE.aOT.kVX (by norm_num) isOpen_univ
    (kVW hΓ).contDiffOn contDiffOn_const
lemma dNl {Γ : E → E →L[ℝ] F →L[ℝ] F}
    (hΓ : Qi ℝ ∞ Γ) (v : F) : Qi ℝ ∞ (field Γ v) := by
  have harg : Qi ℝ ∞ (fun x : E => (x, (1 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have hcomp := (kP8 hΓ v).comp (s := (univ : Set E)) harg.contDiffOn
    (show MapsTo (fun x : E => (x, (1 : ℝ))) univ (univ ×ˢ Ioo (-2 : ℝ) 2)
      from fun _ _ => ⟨trivial, by norm_num⟩)
  exact contDiffOn_univ.mp hcomp
omit [FiniteDimensional ℝ E] in
lemma tAq {Γ : E → E →L[ℝ] F →L[ℝ] F}
    (hΓ : Qi ℝ ∞ Γ) (v : F) (x : E) {s : ℝ} (hs : |s| ≤ 1)
    {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    solution Γ v (s • x) t = solution Γ v x (s * t) := by
  have htime {r : ℝ} (hr : r ∈ Ioo (-2 : ℝ) 2) : s * r ∈ Ioo (-2 : ℝ) 2 := by
    apply abs_lt.mp
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs (abs_nonneg r))
      (by simpa using (abs_lt.mpr hr : |r| < 2))
  apply ODE.aOT.fa9 (A := coefficient Γ (s • x))
    (a := (-2 : ℝ)) (b := 2) (h₀ := 0)
    (Z₁ := solution Γ v (s • x)) (Z₂ := fun r => solution Γ v x (s * r))
    (by norm_num) _ _ _ _ ht
  · exact ((kVW hΓ).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  · intro r hr
    exact hOj hΓ v (s • x) hr
  · intro r hr
    have h := (hOj hΓ v x (htime hr)).scomp r
      ((hasDerivAt_id r).const_mul s)
    simpa only [coefficient, Function.comp_def, id_eq, neg_apply, map_smul,
      smul_apply, smul_neg, smul_smul, mul_comm, mul_one] using h
  · simp
omit [FiniteDimensional ℝ E] in
lemma kVY {Γ : E → E →L[ℝ] F →L[ℝ] F}
    (hΓ : Qi ℝ ∞ Γ) (v : F) (x : E) {s : ℝ} (hs : |s| ≤ 1) :
    field Γ v (s • x) = solution Γ v x s := by
  simpa only [field, mul_one] using tAq hΓ v x hs (t := 1) (by norm_num)
def awb (Γ : E → E →L[ℝ] F →L[ℝ] F) (Y : E → F)
    (x u : E) : F := fderiv ℝ Y x u + Γ x u (Y x)
omit [FiniteDimensional ℝ E] in
@[simp] lemma goh {Γ : E → E →L[ℝ] F →L[ℝ] F}
    (hΓ : Qi ℝ ∞ Γ) (v : F) : field Γ v 0 = v := by
  simpa using kVY hΓ v (0 : E) (s := 0) (by norm_num)
lemma kVZ {Γ : E → E →L[ℝ] F →L[ℝ] F}
    (hΓ : Qi ℝ ∞ Γ) (v : F) (u : E) {s : ℝ} (hs : |s| < 1) :
    awb Γ (field Γ v) (s • u) u = 0 := by
  have heq : (fun t : ℝ => field Γ v (t • u)) =ᶠ[𝓝 s] solution Γ v u := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hs)] with t ht
    exact kVY hΓ v u (abs_lt.mpr ht).le
  have aak := ((dNl hΓ v).differentiable (by simp)).differentiableAt
    |>.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).smul_const u)
  have adR := hOj hΓ v u
    (show s ∈ Ioo (-2 : ℝ) 2 from ⟨by linarith [(abs_lt.mp hs).1],
      by linarith [(abs_lt.mp hs).2]⟩)
  have hder := aak.unique (adR.congr_of_eventuallyEq heq)
  simp only [id_eq, one_smul] at hder
  change fderiv ℝ (field Γ v) (s • u) u =
    -(Γ (s • u) u (solution Γ v u s)) at hder
  rw [← kVY hΓ v u hs.le] at hder
  exact eq_neg_iff_add_eq_zero.mp hder
lemma kV0 {Γ : E → E →L[ℝ] F →L[ℝ] F}
    (hΓ : Qi ℝ ∞ Γ) (v : F) (u : E) :
    awb Γ (field Γ v) 0 u = 0 := by
  simpa using kVZ hΓ v u (s := 0) (by norm_num)
omit [FiniteDimensional ℝ E] [CompleteSpace F] in
lemma tAr (Γ : E → E →L[ℝ] F →L[ℝ] F)
    (Y : E → F) (x u : E) (c : ℝ) :
    awb Γ Y x (c • u) = c • awb Γ Y x u := by
  simp only [awb, map_smul, smul_apply, smul_add]
lemma fFc {Γ : E → E →L[ℝ] F →L[ℝ] F}
    (hΓ : Qi ℝ ∞ Γ) (v : F) (u : E) (s : ℝ) :
    awb Γ (field Γ v) (s • u) u = 0 := by
  by_cases hs : s = 0
  · simpa only [hs, zero_smul] using kV0 hΓ v u
  have h := kVZ hΓ v ((2 * s) • u)
    (s := 1 / 2) (by norm_num)
  have heq : (1 / 2 : ℝ) • ((2 * s) • u) = s • u := by
    rw [smul_smul]
    congr 1
    ring
  rw [heq, tAr] at h
  exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hs)
omit [FiniteDimensional ℝ E] [CompleteSpace F] in
lemma tAs {Γ : E → E →L[ℝ] F →L[ℝ] F} {Y : E → F}
    (hΓ : Qi ℝ ∞ Γ) (hY : Qi ℝ ∞ Y) (u : E) :
    Qi ℝ ∞ (fun x => awb Γ Y x u) := by
  exact ((hY.fderiv_right (by simp)).clm_apply contDiff_const).add
    ((hΓ.clm_apply contDiff_const).clm_apply hY)
lemma tAt {Γ : E → E →L[ℝ] F →L[ℝ] F}
    (hΓ : Qi ℝ ∞ Γ) (v : F) (u : E) :
    awb Γ (fun x => awb Γ (field Γ v) x u) 0 u = 0 := by
  let Y : E → F := fun x => awb Γ (field Γ v) x u
  have hY : Qi ℝ ∞ Y := tAs hΓ (dNl hΓ v) u
  have heq : (fun t : ℝ => Y (t • u)) =ᶠ[𝓝 0] fun _ => (0 : F) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)]
      with t ht
    exact kVZ hΓ v u (abs_lt.mpr ht)
  have aak := hY.differentiable (by simp) |>.differentiableAt
    |>.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const u)
  have hz := aak.unique ((hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq heq)
  have hder : fderiv ℝ Y 0 u = 0 := by simpa using hz
  change fderiv ℝ Y 0 u + Γ 0 u (Y 0) = 0
  rw [hder, show Y 0 = 0 from kV0 hΓ v u, map_zero, add_zero]
end Poincare.Riemannian.aVo
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Set
universe u v
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qd X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
section Gauge
variable {K : mO} {T : ayA K}
  {C : Type v} [Qd C]
  [Qg (Qa ℝ (Fin n)) C] [Qh (𝓡 n) ∞ C]
  {e : aFv F T C}
private theorem zrY
    (G : aX3 e)
    {V W : as6 F} {O : Set F.Point} (hO : IsOpen O)
    (hV : aBV F V O)
    (hW : aBV F W O)
    (t : T.Point) (x : C) (hp : e.tol9 (t, x) ∈ O) :
    (G.abS t x).symm
      (F.aou (e.tol9 (t, x))
        (VectorField.mlieBracket (gI n)
          (a84 F V) (a84 F W)
          (e.tol9 (t, x)))) =
      VectorField.mlieBracket (𝓡 n)
        (aQw G V t) (aQw G W t) x := by
  let : Qg (EuclideanHalfSpace 1) T.Point := T.chartedSpace
  let : Qh (𝓡∂ 1) ∞ T.Point := T.isManifold
  let : Qh (gI n) (minSmoothness ℝ 2) (T.Point × C) := by
    simp only [minSmoothness_of_isRCLikeNormedField, gI]
    infer_instance
  let : Qh (gI n) (minSmoothness ℝ 2) F.Point := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hb := VectorField.mpullback_mlieBracket
    ((hV.eOQ.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hW.eOQ.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp))
    (e.smooth (t, x))
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  rw [jAD e G V,
    jAD e G W, VectorField.mpullback_apply] at hb
  let B := F.aou (e.tol9 (t, x))
    (VectorField.mlieBracket (gI n)
      (a84 F V) (a84 F W)
      (e.tol9 (t, x)))
  have hB : B.val = VectorField.mlieBracket (gI n)
      (a84 F V) (a84 F W)
      (e.tol9 (t, x)) := by
    exact congrArg Subtype.val (F.bIL _
      ⟨_, zrJ hO hV hW hp⟩)
  have hs := ic7 e G t x ((G.abS t x).symm B)
  rw [ContinuousLinearEquiv.apply_symm_apply, hB] at hs
  rw [← hs, (fgf e (t, x)).inverse_apply_self] at hb
  have hprod := Poincare.Manifold.VectorField.nMh
    (fun _ : T.Point => 0) (aQw G V) (aQw G W)
    (t, x) (jAE e G V O hO hV (t, x) hp)
    (jAE e G W O hO hW (t, x) hp)
  exact (congrArg Prod.snd hb).trans (by simpa only [map_zero, zero_add] using hprod)
private theorem zrZ
    (D : arj F S) (G : aX3 e)
    (c : a82 G.metric)
    {V W : as6 F} {O : Set F.Point} (hO : IsOpen O)
    (hV : aBV F V O)
    (hW : aBV F W O)
    (t : T.Point) (x : C) (hp : e.tol9 (t, x) ∈ O) :
    aUw D W (e.tol9 (t, x)) (V (e.tol9 (t, x))) -
        aUw D V (e.tol9 (t, x)) (W (e.tol9 (t, x))) =
      F.aou (e.tol9 (t, x))
        (VectorField.mlieBracket (gI n)
          (a84 F V) (a84 F W)
          (e.tol9 (t, x))) := by
  have hs := jAx D e G c
  have hVW := hs.ic1 W O hO hW t x hp
    (aQw G V t x)
  have hWV := hs.ic1 V O hO hV t x hp
    (aQw G W t x)
  simp only [aQw, ContinuousLinearEquiv.apply_symm_apply] at hVW hWV
  have hVt := (gxl e G V O hO hV (t, x) hp).comp x
    (contMDiffAt_const.prodMk contMDiffAt_id)
  have hWt := (gxl e G W O hO hW (t, x) hp).comp x
    (contMDiffAt_const.prodMk contMDiffAt_id)
  have htors := (c t.val).cqV
    (hVt.mdifferentiableAt (by simp)) (hWt.mdifferentiableAt (by simp))
  rw [hVW, hWV, ← map_sub]
  apply (G.abS t x).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply, zrY G hO hV hW t x hp]
  exact htors
end Gauge
theorem jFI
    (v8 : ao8.{0} n)
    (D : arj F S) {T : a83}
    (cover : b08 F T)
    {V W : as6 F} {O : Set F.Point} (hO : IsOpen O)
    (hV : aBV F V O)
    (hW : aBV F W O) {p : F.Point} (hp : p ∈ O) :
    aUw D W p (V p) - aUw D V p (W p) =
      F.aou p (VectorField.mlieBracket (gI n)
        (a84 F V) (a84 F W) p) := by
  obtain ⟨b, q, rfl⟩ := cover.covers p
  obtain ⟨c⟩ := v8.jAz
    (cover.metric b).toaX3
  exact zrZ D
    (cover.metric b).toaX3 c hO hV hW q.1 q.2 hp
theorem zrf
    (v8 : ao8.{0} n)
    (D : arj F S) {T : a83}
    (cover : b08 F T)
    {V W Z : as6 F} {O : Set F.Point} (hO : IsOpen O)
    (hV : aBV F V O)
    (hW : aBV F W O)
    (hZ : aBV F Z O) {p : F.Point} (hp : p ∈ O) :
    2 * F.q8.inner p (aUw D W p (V p)) (Z p) =
      mvfderiv (gI n) (fun q => F.q8.inner q (W q) (Z q)) p (V p).val +
      mvfderiv (gI n) (fun q => F.q8.inner q (Z q) (V q)) p (W p).val -
      mvfderiv (gI n) (fun q => F.q8.inner q (V q) (W q)) p (Z p).val +
      F.q8.inner p (F.aou p
        (VectorField.mlieBracket (gI n)
          (a84 F V) (a84 F W) p)) (Z p) -
      F.q8.inner p (F.aou p
        (VectorField.mlieBracket (gI n)
          (a84 F W) (a84 F Z) p)) (V p) +
      F.q8.inner p (F.aou p
        (VectorField.mlieBracket (gI n)
          (a84 F Z) (a84 F V) p)) (W p) := by
  have hv := (hV.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)
  have hw := (hW.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)
  have hz := (hZ.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)
  rw [j4R D hw hz,
    j4R D hz hv,
    j4R D hv hw,
    ← jFI v8 D cover hO hV hW hp,
    ← jFI v8 D cover hO hW hZ hp,
    ← jFI v8 D cover hO hZ hV hp]
  simp only [map_sub, sub_apply]
  rw [F.q8.symm p (W p), F.q8.symm p (Z p),
    F.q8.symm p (V p)]
  ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qd X]
theorem ezl (A : apE n X) (b : A.alS) :
    letI := aAo (A.box b).interval
    letI := aHZ A
    Qp (gI n) (gI n) ∞
      (arN (A.box b)).symm (arN (A.box b)).target :=
  j4C (fun b ↦ arN (A.box b))
    (bUv A) (ezm A) b
theorem mnP (A : apE n X) (b : A.alS)
    (p : X) (hp : p ∈ (arN (A.box b)).target) (v : ahC n) :
    letI := aAo (A.box b).interval
    letI := aHZ A
    (drL A b ((arN (A.box b)).symm p)).symm v =
      mfderiv (gI n) (gI n) (arN (A.box b)).symm p v := by
  let := aAo (A.box b).interval
  let := aHZ A
  let q := (arN (A.box b)).symm p
  have hinv := (ezl A b).contMDiffAt
    ((arN (A.box b)).open_target.mem_nhds hp)
  have heq : (A.box b).tol9 ∘ (arN (A.box b)).symm =ᶠ[𝓝 p] id := by
    filter_upwards [(arN (A.box b)).open_target.mem_nhds hp] with x hx
    exact drM (A.box b) hx
  have hchain := mfderiv_comp_apply p
    (((deP A b).contMDiff q).mdifferentiableAt (by simp))
    (hinv.mdifferentiableAt (by simp)) v
  have ae5 := congrArg
    (fun L : ahC n →L[ℝ] ahC n ↦ L v)
    (heq.mfderiv_eq (I := gI n) (I' := gI n))
  apply (drL A b q).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have hid : mfderiv (gI n) (gI n) (id : X → X) p v = v := by
    rw [mfderiv_id]
    rfl
  exact (hchain.symm.trans (ae5.trans hid)).symm
theorem zpU (A : apE n X) (b c : A.alS)
    (q : aYg (A.box b))
    (hq : (A.box b).tol9 q ∈ (arN (A.box c)).target)
    (v : ahC n) :
    letI := aAo (A.box b).interval
    letI := aAo (A.box c).interval
    mfderiv (gI n) (gI n)
        ((arN (A.box c)).symm ∘ (A.box b).tol9) q v =
      (drL A c ((arN (A.box c)).symm ((A.box b).tol9 q))).symm
        (drL A b q v) := by
  let := aAo (A.box b).interval
  let := aAo (A.box c).interval
  let := aHZ A
  have hinv := (ezl A c).contMDiffAt
    ((arN (A.box c)).open_target.mem_nhds hq)
  have hchain := mfderiv_comp_apply q (hinv.mdifferentiableAt (by simp))
    (((deP A b).contMDiff q).mdifferentiableAt (by simp)) v
  exact hchain.trans (mnP A c ((A.box b).tol9 q) hq
    (drL A b q v)).symm
theorem zpV (A : apE n X) (b c : A.alS)
    (p : X) (hb : p ∈ (arN (A.box b)).target)
    (hc : p ∈ (arN (A.box c)).target) (v : Qa ℝ (Fin n)) :
    letI := aAo (A.box b).interval
    letI := aAo (A.box c).interval
    (bQq A c p hc).symm (bQq A b p hb v) =
      (mfderiv (gI n) (gI n)
        ((arN (A.box c)).symm ∘ (A.box b).tol9)
          ((arN (A.box b)).symm p) (0, v)).2 := by
  let := aAo (A.box b).interval
  let := aAo (A.box c).interval
  have hright := drM (A.box b) hb
  have hq : (A.box b).tol9 ((arN (A.box b)).symm p) ∈
      (arN (A.box c)).target := hright.symm ▸ hc
  rw [qli, iGm,
    zpU A b c _ hq, hright]
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qd X]
noncomputable def ezn (A : apE n X) (b : A.alS)
    (t : ℝ) (ht : t ∈ (A.box b).interval.domain) (x : (A.box b).wA) :
    Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n) :=
  letI := bhP A t
  (iGk A b t ht).mfderivToContinuousLinearEquiv (by simp) x
theorem qlL (A : apE n X) (b : A.alS)
    (t : ℝ) (ht : t ∈ (A.box b).interval.domain) (x : (A.box b).wA)
    (v : Qa ℝ (Fin n)) :
    letI := aHZ A
    letI := bhP A t
    mfderiv (𝓡 n) (gI n) (Subtype.val : bes A.time t → X)
      (cKJ (A.box b) t ht x) (ezn A b t ht x v) =
      drL A b (⟨t, ht⟩, x) (0, v) := by
  let := aAo (A.box b).interval
  let := aHZ A
  let := bhP A t
  have nT : Qj (𝓡 n) (gI n) ∞
      (fun y : (A.box b).wA ↦ ((⟨t, ht⟩ : (A.box b).interval.domain), y)) :=
    contMDiff_const.prodMk contMDiff_id
  have h₁ := mfderiv_comp_apply x
    ((fqs A t (cKJ (A.box b) t ht x)).mdifferentiableAt (by simp))
    (((iGk A b t ht).contMDiff x).mdifferentiableAt (by simp)) v
  have h₂ := mfderiv_comp_apply x
    (((deP A b).contMDiff (⟨t, ht⟩, x)).mdifferentiableAt (by simp))
    ((nT x).mdifferentiableAt (by simp)) v
  rw [mfderiv_prod_right] at h₂
  exact h₁.symm.trans h₂
noncomputable def qlN (A : apE n X)
    (b : A.alS) (t : ℝ) (ht : t ∈ (A.box b).interval.domain)
    (p : bes A.time t) (hp : p ∈ (bMW (A.box b) t ht).target) :
    Qa ℝ (Fin n) ≃L[ℝ] bDE A p.val :=
  let x := (bMW (A.box b) t ht).symm p
  (ezn A b t ht x).symm.trans
    (bQq A b p.val (by
      rw [iGr] at hp
      exact hp))
theorem zqZ (A : apE n X)
    (b : A.alS) (t : ℝ) (ht : t ∈ (A.box b).interval.domain)
    (p : bes A.time t) (hp : p ∈ (bMW (A.box b) t ht).target)
    (v : Qa ℝ (Fin n)) :
    letI := aHZ A
    letI := bhP A t
    (qlN A b t ht p hp v).val =
      mfderiv (𝓡 n) (gI n) (Subtype.val : bes A.time t → X) p v := by
  let := aHZ A
  let := bhP A t
  let x := (bMW (A.box b) t ht).symm p
  have hpoint : cKJ (A.box b) t ht x = p :=
    (bMW (A.box b) t ht).right_inv hp
  have aae : (arN (A.box b)).symm p.val = (⟨t, ht⟩, x) := by
    have hval := congrArg Subtype.val hpoint
    exact (congrArg (arN (A.box b)).symm hval).symm.trans
      (f2o (A.box b) (⟨t, ht⟩, x))
  have h := qlL A b t ht x
    ((ezn A b t ht x).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply, hpoint] at h
  have hb : p.val ∈ (arN (A.box b)).target := by
    rw [iGr] at hp
    exact hp
  change (bQq A b p.val hb
    ((ezn A b t ht x).symm v)).val = _
  rw [iGm, aae]
  exact h.symm
noncomputable def c3F (A : apE n X) (t : ℝ)
    (p : bes A.time t) :
    Qa ℝ (Fin n) ≃L[ℝ] bDE A p.val :=
  let b := (ezo A t p).choose
  qlN A b.val t b.property p (ezo A t p).choose_spec
theorem gNn (A : apE n X) (t : ℝ)
    (p : bes A.time t) (v : Qa ℝ (Fin n)) :
    letI := aHZ A
    letI := bhP A t
    (c3F A t p v).val =
      mfderiv (𝓡 n) (gI n) (Subtype.val : bes A.time t → X) p v :=
  zqZ A _ t _ p (ezo A t p).choose_spec v
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u v
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qd X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
  {P : bJN R Q hQ a}
theorem moz
    (T : gNo R.oZ Q hQ a)
    (K L : mO) (h : L.domain ⊆ K.domain)
    (s : (R.oZ.interval (alD Q hQ a L)).Point) :
    (T.diffeomorph K).symm (aGP _ _
      (cRX Q hQ a L K h) s) =
        aGP _ _ h ((T.diffeomorph L).symm s) := by
  apply Subtype.ext
  simp only [T.inverse_eq]
  rfl
theorem qmK
    (T : gNo R.oZ Q hQ a)
    (K L : mO) (h : L.domain ⊆ K.domain)
    (s : (R.oZ.interval L).Point) :
    T.diffeomorph K (aGP _ _ h s) =
      aGP _ _ (cRX Q hQ a L K h)
        (T.diffeomorph L s) := by
  apply Subtype.ext
  simp only [T.ew2]
  rfl
theorem zto (D : cvL.{u, v} P)
    (K : mO)
    (e : bwn R.e9 (R.oZ.interval K)) :
    Set.range (D.cUh K e).curve = Set.range e.curve := by
  have h : (D.cUh K e).curve = e.curve ∘ (P.bQr.diffeomorph K).symm :=
    funext (D.iGt K e)
  rw [h]
  exact (P.bQr.diffeomorph K).symm.surjective.range_comp e.curve
theorem qmO (D : cvL.{u, v} P)
    (C : Type v) [Qd C] (K : mO)
    (e : a7V R.e9 (R.oZ.interval K) C) :
    Set.range (D.b7i C K e).tol9 = Set.range e.tol9 := by
  ext p
  constructor
  · rintro ⟨⟨t, x⟩, rfl⟩
    exact ⟨((P.bQr.diffeomorph K).symm t, x),
      (D.eex C K e t x).symm⟩
  · rintro ⟨⟨t, x⟩, rfl⟩
    refine ⟨(P.bQr.diffeomorph K t, x), ?_⟩
    rw [D.eex, Diffeomorph.symm_apply_apply]
theorem ztp (D : cvL.{u, v} P)
    (C : Type v) [Qd C]
    [Qg (Qa ℝ (Fin n)) C] [Qh (𝓡 n) ∞ C]
    (K : mO)
    (e : auf R.e9 (R.oZ.interval K) C) :
    Set.range (D.ccz C K e).tol9 = Set.range e.tol9 := by
  have h := qmO D C K e.toa7V
  rw [← D.mog] at h
  exact h
theorem qmP (D : cvL.{u, v} P)
    (C : Type v) [Qd C] (K : mO)
    (e : a7V R.e9 (R.oZ.interval K) C)
    (t : (R.oZ.interval K).Point) (source : C → R.e9.Point) :
    (D.b7i C K e).cvJ (P.bQr.diffeomorph K t) source ↔
      e.cvJ t source := by
  unfold a7V.cvJ
  simp only [D.eex, Diffeomorph.symm_apply_apply]
theorem ztq (D : cvL.{u, v} P)
    (C : Type v) [Qd C]
    [Qg (Qa ℝ (Fin n)) C] [Qh (𝓡 n) ∞ C]
    (K : mO)
    (e : auf R.e9 (R.oZ.interval K) C)
    (t : (R.oZ.interval K).Point) (source : C → R.e9.Point) :
    (D.ccz C K e).toa7V.cvJ
        (P.bQr.diffeomorph K t) source ↔
      e.toa7V.cvJ t source := by
  rw [D.mog]
  exact qmP D C K e.toa7V t source
theorem qmJ (D : cvL.{u, v} P)
    (K L : mO) (h : L.domain ⊆ K.domain)
    (e : bwn R.e9 (R.oZ.interval K))
    (r : bwn R.e9 (R.oZ.interval L))
    (hr : ∀ t, r.curve t = e.curve (aGP _ _ h t))
    (s : (R.oZ.interval (alD Q hQ a L)).Point) :
    (D.cUh L r).curve s = (D.cUh K e).curve
      (aGP _ _ (cRX Q hQ a L K h) s) := by
  rw [D.iGt, D.iGt, hr, moz]
theorem qmL (D : cvL.{u, v} P)
    (C : Type v) [Qd C] (K L : mO) (h : L.domain ⊆ K.domain)
    (e : a7V R.e9 (R.oZ.interval K) C)
    (r : a7V R.e9 (R.oZ.interval L) C)
    (hr : ∀ t x, r.tol9 (t, x) = e.tol9 (aGP _ _ h t, x))
    (s : (R.oZ.interval (alD Q hQ a L)).Point) (x : C) :
    (D.b7i C L r).tol9 (s, x) = (D.b7i C K e).tol9
      (aGP _ _ (cRX Q hQ a L K h) s, x) := by
  rw [D.eex, D.eex, hr, moz]
theorem qmQ (D : cvL.{u, v} P)
    (C : Type v) [Qd C]
    [Qg (Qa ℝ (Fin n)) C] [Qh (𝓡 n) ∞ C]
    (K L : mO) (h : L.domain ⊆ K.domain)
    (e : auf R.e9 (R.oZ.interval K) C)
    (r : auf R.e9 (R.oZ.interval L) C)
    (hr : ∀ t x, r.tol9 (t, x) = e.tol9 (aGP _ _ h t, x))
    (s : (R.oZ.interval (alD Q hQ a L)).Point) (x : C) :
    (D.ccz C L r).tol9 (s, x) = (D.ccz C K e).tol9
      (aGP _ _ (cRX Q hQ a L K h) s, x) := by
  rw [D.iGu, D.iGu, hr, moz]
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u v
open PoincareMT.Homothety
namespace PoincareMT.aNR
theorem zte {n : ℕ} {X : Type u} [Qd X]
    {time : X → ℝ} {I K : mO}
    {S : ald n X time I} {T : ayA K}
    {C : Type v} [Qd C]
    [Qg (Qa ℝ (Fin n)) C] [Qh (𝓡 n) ∞ C]
    {e : auf S T C} (g h : aPa e)
    (t : T.Point) (x : C) (v w : Qc (𝓡 n) x) :
    (g.metric t.val).inner x v w = (h.metric t.val).inner x v w := by
  have ht : g.abS t x = h.abS t x := by
    apply ContinuousLinearEquiv.ext
    funext z
    apply Subtype.ext
    rw [g.abS_eq, h.abS_eq]
  rw [g.ahN, h.ahN, ht]
variable {n : ℕ} {X : Type u} [Qd X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
theorem ztf
    (C : Type v) [Qd C]
    [Qg (Qa ℝ (Fin n)) C] [Qh (𝓡 n) ∞ C]
    (K : mO)
    (e : auf R.e9 (R.oZ.interval K) C)
    (g : aPa e)
    (h : aPa ((f2r R Q hQ a).ccz C K e))
    (s : (R.oZ.interval (alD Q hQ a K)).Point)
    (x : C) (v w : Qc (𝓡 n) x) :
    (h.metric s.val).inner x v w =
      Q * (g.metric (am6 Q a s.val)).inner x v w := by
  exact zte h
    (j4X (R := R) (Q := Q) (hQ := hQ) (a := a) K e g) s x v w
theorem ztg
    (H : dGw.{u, v} R.e9 R.oZ)
    (C : Type v) [Qd C]
    [Qg (Qa ℝ (Fin n)) C] [Qh (𝓡 n) ∞ C]
    (K : mO)
    (e : auf R.e9 (R.oZ.interval K) C) :
    Nonempty (aPa ((f2r R Q hQ a).ccz C K e)) := by
  obtain ⟨g⟩ := H.d7P C K e
  exact ⟨j4X K e g⟩
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qd X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
structure moa (P : bJN R Q hQ a) : Prop where
  zr4 : Nonempty (arj R.e9 R.slices)
  zr5 : Nonempty
    (arj P.realization.e9 P.realization.slices)
  zr6 : ∀ D : arj R.e9 R.slices,
    dnn D
  zr7 : ∀ D : arj
    P.realization.e9 P.realization.slices, dnn D
  dde : ∀ t : ℝ,
    aI5 (R.slices t).abN
      (P.realization.slices (afw Q a t)).abN
      (P.ag2 t) Q
  zr8 : Nonempty (qma P)
  zr9 : ∀ (V : as6 R.e9) (U : Set R.e9.Point),
    aBV P.realization.e9 (deR P V) U ↔
      aBV R.e9 V U
  lie_eq : ∀ (p : R.e9.Point) (v w : R.e9.Horizontal p),
    byf P.realization.e9 p
      (P.horizontal p v) (P.horizontal p w) =
      byf R.e9 p v w
  dNA : ∀ (D : arj R.e9 R.slices)
    (D' : arj P.realization.e9 P.realization.slices)
    (p : R.e9.Point) (v w z q : R.e9.Horizontal p),
    byg D' p (P.horizontal p v) (P.horizontal p w)
      (P.horizontal p z) (P.horizontal p q) = Q * byg D p v w z q
  b86 : ∀ (D : arj R.e9 R.slices)
    (D' : arj P.realization.e9 P.realization.slices)
    (p : R.e9.Point) (v w : R.e9.Horizontal p),
    arB D' p (P.horizontal p v) (P.horizontal p w) = arB D p v w
  scalar_eq : ∀ (D : arj R.e9 R.slices)
    (D' : arj P.realization.e9 P.realization.slices)
    (p : R.e9.Point), afA D' p = afA D p / Q
  norm_eq : ∀ (D : arj R.e9 R.slices)
    (D' : arj P.realization.e9 P.realization.slices)
    (p : R.e9.Point), bfH D' p = bfH D p / Q
  zsa : ∀ (D : arj R.e9 R.slices)
    (D' : arj P.realization.e9 P.realization.slices)
    (p : R.e9.Point), cKL D' p = cKL D p / Q ^ 2
  equation_iff : ∀ (D : arj R.e9 R.slices)
    (D' : arj P.realization.e9 P.realization.slices),
    a0G D' ↔ a0G D
  zsb : ∀ (U : Set R.e9.Point), IsOpen U →
    ∀ V : as6 R.e9, aBV R.e9 V U →
      ∀ p ∈ U, bqL P.realization.e9 (deR P V) p =
        (1 / Q : ℝ) • P.horizontal p (bqL R.e9 V p)
  zsc : ∀ (D : arj R.e9 R.slices)
    (D' : arj P.realization.e9 P.realization.slices)
    (U : Set R.e9.Point), IsOpen U →
    ∀ V : as6 R.e9, aBV R.e9 V U →
      ∀ p ∈ U, ∀ v : R.e9.Horizontal p,
        aUw D' (deR P V) p (P.horizontal p v) =
          P.horizontal p (aUw D V p v)
  idw : ∀ (D : arj R.e9 R.slices)
    (D' : arj P.realization.e9 P.realization.slices)
    (U : Set R.e9.Point), IsOpen U →
    ∀ V : as6 R.e9, aBV R.e9 V U →
      ∀ p ∈ U, ∀ Z : Qc (gI n) p,
        aYW D' (deR P V) p Z =
          P.horizontal p (aYW D V p Z)
  ccl : ∀ (γ : ℝ → R.e9.Point) (J : Set ℝ) (T : ℝ),
    (∀ τ ∈ J, R.e9.rW (γ τ) = T - τ) →
    ∀ s : ℝ, s / Q ∈ J →
      P.realization.e9.rW (ccx Q γ s) = afw Q a T - s
  zsd : ∀ (γ : ℝ → R.e9.Point) (s : ℝ),
    Qs 𝓘(ℝ) (gI n) γ (s / Q) →
    (show ahC n from
      mfderiv 𝓘(ℝ) (gI n)
        (show ℝ → P.realization.e9.Point from ccx Q γ) s
        (show TangentSpace 𝓘(ℝ) s from (1 : ℝ))) =
      (1 / Q : ℝ) • (mfderiv 𝓘(ℝ) (gI n) γ (s / Q)
        (show TangentSpace 𝓘(ℝ) (s / Q) from (1 : ℝ)))
  mob : ∀ (γ : ℝ → R.e9.Point) (τ : ℝ),
    Qs 𝓘(ℝ) (gI n) γ τ →
    Qt (fun s ↦ R.e9.rW (γ s)) (-1) τ →
    (cUg R.e9 γ τ).val =
      mfderiv 𝓘(ℝ) (gI n) γ τ (show TangentSpace 𝓘(ℝ) τ from (1 : ℝ)) +
        R.e9.ajt (γ τ)
  moc : ∀ (γ : ℝ → R.e9.Point) (s : ℝ),
    Qs 𝓘(ℝ) (gI n) γ (s / Q) →
    cUg P.realization.e9 (ccx Q γ) s =
      (1 / Q : ℝ) • P.horizontal (γ (s / Q)) (cUg R.e9 γ (s / Q))
  moe : ∀ (γ : ℝ → R.e9.Point) (s : ℝ),
    Qs 𝓘(ℝ) (gI n) γ (s / Q) →
    P.realization.e9.q8.inner (γ (s / Q))
      (cUg P.realization.e9 (ccx Q γ) s)
      (cUg P.realization.e9 (ccx Q γ) s) =
      R.e9.q8.inner (γ (s / Q))
        (cUg R.e9 γ (s / Q))
        (cUg R.e9 γ (s / Q)) / Q
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
structure qnj {n : ℕ}
    (pieces : Fin n → l5.{u})
    (C : l5.{u}) where
  assembly : aAG pieces C
  j46 : Nonempty C.carrier
  iGF : IsConnected (Set.univ : Set C.carrier)
  iGB : ∀ i, Nonempty
    (Ql (𝓡 3) (𝓡 3) (pieces i).carrier aBi ∞)
structure moN (C : l5.{u}) where
  reduction : Nonempty
    (Ql (𝓡 3) (𝓡 3) C.carrier aBi ∞)
end PoincareMT
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
private theorem j42 {X : Type*}
    {A B : l5.{u}}
    (d : Ql (𝓡 3) (𝓡 3) A.carrier B.carrier ∞)
    (f : X → A.carrier) (U : Set X) :
    (d ∘ f) '' U = d.symm ⁻¹' (f '' U) := by
  rw [Set.image_comp, d.image_eq_preimage_symm]
noncomputable def ak4.cUj
    {A B C : l5.{u}}
    {U : Set A.carrier} {V : Set B.carrier}
    (E : ak4 A B U V)
    (d : Ql (𝓡 3) (𝓡 3) B.carrier C.carrier ∞) :
    ak4 A C U (d.symm ⁻¹' V) where
  map := d ∘ E.map
  inverse := E.inverse ∘ d.symm
  aoi := by
    rw [Set.image_comp, E.aoi, d.image_eq_preimage_symm]
  axZ := by
    rw [Set.image_comp, ← d.image_eq_preimage_symm,
      d.symm_image_image, E.axZ]
  tA := by
    intro x hx
    simpa only [Function.comp_apply, Diffeomorph.symm_apply_apply] using
      E.tA hx
  z7 := by
    intro x hx
    change d (E.map (E.inverse (d.symm x))) = x
    rw [E.z7 hx, d.apply_symm_apply]
  agA := d.contMDiff.comp_contMDiffOn E.agA
  yF := E.yF.comp d.symm.contMDiff.contMDiffOn
    (fun _ hx => hx)
noncomputable def aAF.cUj
    {n : ℕ} {pieces : Fin n → l5.{u}}
    {A B : l5.{u}}
    (S : aAF pieces A)
    (d : Ql (𝓡 3) (𝓡 3) A.carrier B.carrier ∞) :
    aAF pieces B where
  region := fun i => d.symm ⁻¹' S.region i
  aKS := fun i => (S.aKS i).preimage d.symm.continuous
  by2 := fun i => (S.by2 i).preimage d.symm.continuous
  identify := fun i => (S.identify i).cUj d
  pairwise_disjoint := fun i j hij => (S.pairwise_disjoint i j hij).preimage d.symm
  cover := by
    rw [← Set.preimage_iUnion, S.cover, Set.preimage_univ]
noncomputable def a66.cUj
    {A B C D : l5.{u}}
    (S : a66 A B C)
    (d : Ql (𝓡 3) (𝓡 3) C.carrier D.carrier ∞) :
    a66 A B D where
  aP1 := S.aP1
  aYi := S.aYi
  ayh := d.symm ⁻¹' S.ayh
  aGn := d.symm ⁻¹' S.aGn
  bC6 := S.bC6.preimage d.symm.continuous
  bAM := S.bAM.preimage d.symm.continuous
  bet := S.bet.cUj d
  bbe := S.bbe.cUj d
  b2H := S.b2H.preimage d.symm
  bMX := S.bMX
  collar := d ∘ S.collar
  bYe := S.bYe ∘ d.symm
  b7j := d.contMDiff.comp_contMDiffOn S.b7j
  b7k := by
    rw [j42]
    exact S.b7k.comp d.symm.contMDiff.contMDiffOn
      (fun _ hx => hx)
  cC8 := by
    intro x hx
    simpa only [Function.comp_apply, Diffeomorph.symm_apply_apply] using
      S.cC8 hx
  drP := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, Diffeomorph.symm_apply_apply]
    rw [S.drP (Set.mem_image_of_mem S.collar hx)]
  bMk := by
    rw [j42]
    exact S.bMk.preimage d.symm.continuous
  cKM := by
    intro z s hs
    exact congrArg d (S.cKM z s hs)
  deS := by
    intro z s hs
    exact congrArg d (S.deS z s hs)
  b2I := by
    rw [j42, ← Set.preimage_union]
    exact S.b2I.preimage d.symm
  cover := by
    rw [j42, ← Set.preimage_union, ← Set.preimage_union,
      S.cover, Set.preimage_univ]
theorem bhQ.cUj
    {A B C : l5.{u}}
    (h : bhQ A B)
    (d : Ql (𝓡 3) (𝓡 3) B.carrier C.carrier ∞) :
    bhQ A C := by
  rcases h with ⟨P, Q, hUnion, ⟨S⟩⟩
  exact ⟨P, Q, hUnion, ⟨S.cUj d⟩⟩
theorem aAG.zua
    {n : ℕ} {pieces : Fin n → l5.{u}}
    {A B : l5.{u}}
    (S : aAG pieces A)
    (d : Ql (𝓡 3) (𝓡 3) A.carrier B.carrier ∞) :
    Nonempty (aAG pieces B) := by
  rcases S with ⟨initial, disjointUnion, operations⟩
  rcases operations.cases_tail with h | ⟨C, zub, zuc⟩
  · subst A
    exact ⟨{
      initial := B
      disjoint_union := disjointUnion.cUj d
      operations := Relation.ReflTransGen.refl }⟩
  · exact ⟨{
      initial := initial
      disjoint_union := disjointUnion
      operations := zub.tail (zuc.cUj d) }⟩
noncomputable def aAG.cUj
    {n : ℕ} {pieces : Fin n → l5.{u}}
    {A B : l5.{u}}
    (S : aAG pieces A)
    (d : Ql (𝓡 3) (𝓡 3) A.carrier B.carrier ∞) :
    aAG pieces B :=
  Classical.choice (S.zua d)
noncomputable def a8b.eX6
    {A A' B : l5.{u}}
    (S : a8b A B)
    (d : Ql (𝓡 3) (𝓡 3) A.carrier A'.carrier ∞) :
    a8b A' B where
  a4D := S.a4D
  piece := S.piece
  dQu := S.dQu
  dGD := S.dGD
  kind := S.kind
  bA8 := S.bA8
  awG := S.awG
  c3e := S.c3e
  ede := S.ede
  fqy := S.fqy
  bundles := S.bundles
  fqz := S.fqz
  reconstruction := S.reconstruction.cUj d
@[simp] theorem a8b.afue
    {A A' B : l5.{u}}
    (S : a8b A B)
    (d : Ql (𝓡 3) (𝓡 3) A.carrier A'.carrier ∞) :
    (S.eX6 d).a4D = S.a4D := rfl
@[simp] theorem a8b.afuf
    {A A' B : l5.{u}}
    (S : a8b A B)
    (d : Ql (𝓡 3) (𝓡 3) A.carrier A'.carrier ∞) :
    (S.eX6 d).piece = S.piece := rfl
@[simp] theorem a8b.afug
    {A A' B : l5.{u}}
    (S : a8b A B)
    (d : Ql (𝓡 3) (𝓡 3) A.carrier A'.carrier ∞) :
    (S.eX6 d).kind = S.kind := rfl
@[simp] theorem a8b.afuh
    {A A' B : l5.{u}}
    (S : a8b A B)
    (d : Ql (𝓡 3) (𝓡 3) A.carrier A'.carrier ∞) :
    (S.eX6 d).bA8 = S.bA8 := rfl
@[simp] theorem a8b.afui
    {A A' B : l5.{u}}
    (S : a8b A B)
    (d : Ql (𝓡 3) (𝓡 3) A.carrier A'.carrier ∞) :
    (S.eX6 d).awG = S.awG := rfl
end PoincareMT
end
section
noncomputable section
open CategoryTheory
open Poincare.Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Topology.a41
variable {M : Type u} [Qd M]
  [Qg (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  (S : dFB (M := M))
def kwe : ayQ (Set.range S.sphere) 2 ≃ₗ[Int] Int :=
  (mxs S.fZy.isEmbedding.toHomeomorph.symm 2).trans
    (gEW.toLinearEquiv.trans ULift.moduleEquiv)
def gfK : ayQ (Set.range S.sphere) 2 :=
  (kwe S).symm 1
theorem ac58 : ¬ Even (gfK S) := by
  intro h
  apply Int.not_even_one
  have he : (kwe S).toAddEquiv (gfK S) = 1 :=
    (kwe S).apply_symm_apply 1
  rw [← he]
  exact ((kwe S).toAddEquiv.ekB _).mpr h
theorem ac59 (x : Set.range S.sphere) :
    Qx ({x}ᶜ : Set (Set.range S.sphere)) := by
  let e := S.fZy.isEmbedding.toHomeomorph.symm
  let ep : ({x}ᶜ : Set (Set.range S.sphere)) ≃ₜ ({e x}ᶜ : Set aZ) :=
    e.subtype (fun y => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, e.injective.eq_iff])
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  obtain ⟨p, _⟩ := i5c 2 (e x)
  exact (ep.trans p).contractibleSpace
theorem ac6a (x : Set.range S.sphere) :
    IsIso (a9o ({x}ᶜ : Set (Set.range S.sphere)) 2) := by
  let := ac59 S x
  exact nmT _ 1
theorem ac6b (x : Set.range S.sphere) :
    ¬ Even (a9o ({x}ᶜ : Set (Set.range S.sphere)) 2
      (gfK S)) := by
  let := ac6a S x
  let e := (asIso (a9o ({x}ᶜ : Set (Set.range S.sphere)) 2)).toLinearEquiv
  intro h
  exact ac58 S (e.toAddEquiv.ekB _ |>.mp h)
end PoincareMT.Topology.a41
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex
open Poincare.Topology
universe u
namespace PoincareMT.Topology.a41
theorem ac6m
    {E : Type u} [Qb E] [Qe ℝ E]
    (K : Set (E × ℝ)) (hK : Qv K) (hconv : Convex ℝ K)
    (c : ℝ) (hc : 0 < c) (hp : ((0 : E), c) ∈ K) (hm : ((0 : E), -c) ∈ K) (n : Nat)
    (ep : aiG ({((0 : E), c)} : Set (E × ℝ)) (n + 1) ≃+ ℤ)
    (em : aiG ({((0 : E), -c)} : Set (E × ℝ)) (n + 1) ≃+ ℤ)
    (a : a2o ({y : E × ℝ | y.2 = 0} ∪ Kᶜ) (n + 1))
    (ha : let b := homologyMap (aAK
          (fzx K c hc hp hm)) (n + 1) a
      Even (ahH
        (Set.subset_union_left : ({((0 : E), c)} : Set (E × ℝ)) ⊆ {(0, c)} ∪ {(0, -c)})
          (n + 1) b) ↔
      Even (ahH
        (Set.subset_union_right : ({((0 : E), -c)} : Set (E × ℝ)) ⊆ {(0, c)} ∪ {(0, -c)})
          (n + 1) b)) :
    Even (cNf ({y : E × ℝ | y.2 = 0} ∪ Kᶜ) Kᶜ
      Set.subset_union_right n a) := by
  let A : Set (E × ℝ) := {y | y.2 = 0} ∪ Kᶜ
  let f := homologyMap (aAK
    (Set.subset_union_right : Kᶜ ⊆ A)) (n + 1)
  let F := homologyMap (aAK
    (fzx K c hc hp hm)) (n + 1)
  let rp := ahH
    (Set.subset_union_left : ({((0 : E), c)} : Set (E × ℝ)) ⊆ {(0, c)} ∪ {(0, -c)}) (n + 1)
  let rm := ahH
    (Set.subset_union_right : ({((0 : E), -c)} : Set (E × ℝ)) ⊆ {(0, c)} ∪ {(0, -c)}) (n + 1)
  let kp := ahH (Set.singleton_subset_iff.mpr hp) (n + 1)
  let km := ahH (Set.singleton_subset_iff.mpr hm) (n + 1)
  let δ := cNf A Kᶜ Set.subset_union_right n
  let p := ep.toAddMonoidHom.comp (F ≫ rp).hom.toAddMonoidHom
  let q := em.toAddMonoidHom.comp (F ≫ rm).hom.toAddMonoidHom
  have hxy : ((0 : E), c) ≠ (0, -c) := by
    intro h
    have he := congrArg Prod.snd h
    linarith
  let : IsIso F := ac6h K hK hconv c hc hp hm (n + 1)
  have hpair : Function.Bijective (fun z => (p z, q z)) :=
    (ep.prodCongr em).bijective.comp
      ((ac6i (0, c) (0, -c) hxy (n + 1)).comp
        (asIso F).toLinearEquiv.bijective)
  have hkp : f ≫ F ≫ rp = kp := by
    change homologyMap (aAK _) (n + 1) ≫
      homologyMap (aAK _) (n + 1) ≫
      homologyMap (aAK _) (n + 1) =
      homologyMap (aAK _) (n + 1)
    simp only [← homologyMap_comp, g0K]
  have hkm : f ≫ F ≫ rm = km := by
    change homologyMap (aAK _) (n + 1) ≫
      homologyMap (aAK _) (n + 1) ≫
      homologyMap (aAK _) (n + 1) =
      homologyMap (aAK _) (n + 1)
    simp only [← homologyMap_comp, g0K]
  let : IsIso kp := i5e
    K hK hconv (0, c) hp (n + 1)
  let : IsIso km := i5e
    K hK hconv (0, -c) hm (n + 1)
  have hpf : p.comp f.hom.toAddMonoidHom = ep.toAddMonoidHom.comp kp.hom.toAddMonoidHom := by
    ext d
    exact congrArg ep (congrArg (fun g => g d) hkp)
  have hqf : q.comp f.hom.toAddMonoidHom = em.toAddMonoidHom.comp km.hom.toAddMonoidHom := by
    ext d
    exact congrArg em (congrArg (fun g => g d) hkm)
  have ac6u : Function.Bijective (p.comp f.hom.toAddMonoidHom) := by
    rw [hpf]
    exact ep.bijective.comp (asIso kp).toLinearEquiv.bijective
  have ac6v : Function.Bijective (q.comp f.hom.toAddMonoidHom) := by
    rw [hqf]
    exact em.bijective.comp (asIso km).toLinearEquiv.bijective
  have hfδ : f ≫ δ = 0 :=
    (ekC Kᶜ A Set.subset_union_right).comp_δ
      (n + 1) n rfl
  have hδf : δ.hom.toAddMonoidHom.comp f.hom.toAddMonoidHom = 0 := by
    ext d
    exact congrArg (fun g => g d) hfδ
  have hpar : Even (p a) ↔ Even (q a) :=
    ((ep.ekB _).trans ha).trans (em.ekB _).symm
  exact AddMonoidHom.ac6s f.hom.toAddMonoidHom p q
    δ.hom.toAddMonoidHom hpair ac6u ac6v hδf a hpar
end PoincareMT.Topology.a41
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex Topology
open Poincare.Topology
universe u
namespace PoincareMT.Topology.a41
variable {X Y : Type u} [Qd X] [Qd Y]
theorem ac6A
    (f : C(X, Y)) (hf : IsOpenEmbedding f) {A : Set X} {B : Set Y}
    (hAB : ∀ x, x ∈ A ↔ f x ∈ B)
    (hcover : interior B ∪ Set.range f = Set.univ) (n : Nat) :
    IsIso (homologyMap (aqg f (fun x hx => (hAB x).mp hx)) n) := by
  let e := hf.isEmbedding.toHomeomorph
  let B' : Set (Set.range f) := (Subtype.val : Set.range f → Y) ⁻¹' B
  let E := eWt e A B' hAB
  have hE : agk A ≫ E.hom =
      aju.map (TopCat.ofHom (e : C(X, Set.range f))) ≫
        agk B' := gKM e A B' hAB
  have hfπ : agk A ≫
      aqg f (fun x hx => (hAB x).mp hx) =
        aju.map (TopCat.ofHom f) ≫ agk B :=
    bjA f (fun x hx => (hAB x).mp hx)
  have xg : E.hom ≫ bbD B (Set.range f) =
      aqg f (fun x hx => (hAB x).mp hx) := by
    apply (cancel_epi (agk A)).mp
    rw [← Category.assoc, hE, Category.assoc,
      bRv B (Set.range f), hfπ]
    simp only [ahU, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
    rfl
  let : IsIso (homologyMap (bbD B (Set.range f)) n) :=
    ac6B B (Set.range f) hf.isOpen_range hcover n
  rw [← xg, homologyMap_comp]
  infer_instance
theorem i5b
    (f : C(X, Y)) (hf : IsOpenEmbedding f) {A : Set X} {B K : Set Y}
    (hAB : ∀ x, x ∈ A ↔ f x ∈ B) (hK : IsClosed K)
    (hKr : K ⊆ Set.range f) (hKB : Kᶜ ⊆ B) (n : Nat) :
    IsIso (homologyMap (aqg f (fun x hx => (hAB x).mp hx)) n) := by
  apply ac6A f hf hAB _ n
  apply Set.eq_univ_iff_forall.mpr
  intro y
  by_cases hy : y ∈ K
  · exact Or.inr (hKr hy)
  · exact Or.inl ((interior_maximal hKB hK.isOpen_compl) hy)
end PoincareMT.Topology.a41
end
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qd M]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem pWI
    (C D : nJ g) (e f : M ≃ₜ M)
    (ewN : e '' C.carrier = C.carrier)
    (dal : f '' D.carrier = D.carrier)
    (fq : e '' C.aa4 = f '' D.aa4) :
    e '' C.vQ = f '' D.vQ ∨
      (C.carrier ∪ D.carrier = connectedComponent C.tZ.center ∧
        Qv (C.carrier ∪ D.carrier)) := by
  let h := f.trans e.symm
  have wL (S : Set M) : e '' (h '' S) = f '' S := by
    simp only [image_image, h, Homeomorph.trans_apply, e.apply_symm_apply]
  have bFu : h '' D.aa4 = C.aa4 := by
    apply e.injective.image_injective
    rw [wL]
    exact fq.symm
  have hcenter : e C.tZ.center ∈ C.carrier := by
    rw [← ewN]
    apply mem_image_of_mem
    apply C.aoY
    rw [C.ar5]
    exact C.tZ.aay
  have xO : e '' connectedComponent C.tZ.center =
      connectedComponent C.tZ.center := by
    have hi := e.image_connectedComponentIn (s := univ)
      (x := C.tZ.center) (mem_univ _)
    simp only [image_univ, e.surjective.range_eq, connectedComponentIn_univ] at hi
    exact hi.trans (connectedComponent_eq (C.dd5 hcenter)).symm
  rcases C.adsC D h bFu with
    aap | hext
  · left
    have hclosed : h '' D.vQ = C.vQ := by
      rw [← D.dKV, h.image_closure, aap,
        C.dKV]
    rw [← hclosed, wL]
  · right
    have hclosed : C.vQ ∪ h '' D.vQ =
        connectedComponent C.tZ.center := by
      rw [← D.dKV, h.image_closure, hext]
      exact C.ggU
    have cTi : e '' C.vQ ∪ f '' D.vQ =
        connectedComponent C.tZ.center := by
      have hi := congrArg (fun S : Set M => e '' S) hclosed
      rwa [image_union, wL, xO] at hi
    have hD : D.carrier ⊆ connectedComponent C.tZ.center := by
      have hi : e '' (h '' D.carrier) ⊆ e '' connectedComponent C.tZ.center :=
        image_mono (C.rWu D h bFu)
      rwa [wL, dal, xO] at hi
    have hunion : C.carrier ∪ D.carrier = connectedComponent C.tZ.center := by
      apply Subset.antisymm (union_subset C.dd5 hD)
      rw [← cTi, ← ewN, ← dal]
      exact union_subset_union (image_mono C.a3e)
        (image_mono D.a3e)
    refine ⟨hunion, ?_⟩
    rw [hunion, ← cTi]
    exact (C.aCB.image e.continuous).union
      (D.aCB.image f.continuous)
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qd M]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem pWG (C D : nJ g)
    (fq : D.aa4 ⊆ C.carrier)
    (kS : (frontier C.carrier ∩ D.vQ).Nonempty) :
    C.carrier ∪ D.carrier = connectedComponent C.tZ.center ∧
      Qv (C.carrier ∪ D.carrier) := by
  rcases C.rWt D fq with lU | ⟨hc, abY⟩
  · obtain ⟨x, hx, hxD⟩ := kS
    exact False.elim ((C.rO.frontier_eq ▸ hx).2 (lU hxD))
  · have hcenter : D.tZ.center ∈ C.carrier := by
      apply fq
      rw [D.ar5]
      exact D.tZ.aay
    have xO : connectedComponent D.tZ.center =
        connectedComponent C.tZ.center :=
      (connectedComponent_eq (C.dd5 hcenter)).symm
    have hunion : C.carrier ∪ D.carrier = connectedComponent C.tZ.center := by
      apply Subset.antisymm
      · apply union_subset C.dd5
        rw [← xO]
        exact D.dd5
      · rw [← xO, ← D.ggU]
        exact union_subset (D.a3e.trans subset_union_right)
          (abY.trans subset_union_left)
    refine ⟨hunion, ?_⟩
    rw [hunion, ← xO, ← D.ggU]
    exact D.aCB.union hc
end PoincareMT.nJ
end
section
open Poincare.Manifold.kG.Plane
open Set Function
open scoped ContDiff
namespace PoincareMT.M25.abJ
variable {n : ℕ}
noncomputable def cdO (ρ : ℝ → ℝ)
    (p : Polygon (ℝ × ℝ) (n + 2)) : ℝ → ℝ × ℝ :=
  aFU ρ (bid p)
private theorem nr4 (p : Polygon (ℝ × ℝ) (n + 2))
    (hp : ∀ k, p k = ((k.val : ℝ), 0)) (j : ℤ) :
    bid p j = ((j : ℝ), 0) := by
  by_cases hj : 0 ≤ j ∧ j ≤ (n + 1 : ℕ)
  · let k : Fin (n + 2) := ⟨j.toNat, (Int.toNat_lt hj.1).mpr (by omega)⟩
    have hk : (k.val : ℤ) = j := Int.toNat_of_nonneg hj.1
    rw [← hk, g1q, hp]
    simp only [Int.cast_natCast]
  · exact if_neg hj
theorem adlT (ρ : ℝ → ℝ)
    (p : Polygon (ℝ × ℝ) (n + 2))
    (hp : ∀ k, p k = ((k.val : ℝ), 0)) (u : ℝ) :
    cdO ρ p u = (u, 0) := by
  let j : ℤ := ⌊u + 1 / 2⌋
  change aIp ρ (bid p j)
    (bid p j - bid p (j - 1))
    (bid p (j + 1) - bid p j) (u - j) = _
  rw [nr4 p hp j, nr4 p hp (j - 1),
    nr4 p hp (j + 1), aIp]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_one]
  ext <;> dsimp <;> ring
theorem adlU (ρ : ℝ → ℝ)
    (p : Polygon (ℝ × ℝ) (n + 2)) (hp : ∀ k, (p k).2 = 0) (u : ℝ) :
    (cdO ρ p u).2 = 0 := by
  have hP (j : ℤ) : (bid p j).2 = 0 := by
    by_cases hj : 0 ≤ j ∧ j ≤ (n + 1 : ℕ)
    · simpa only [bid, if_pos hj] using hp (aFV (n + 2) j)
    · simp only [bid, if_neg hj]
  simp only [cdO, aFU, aIp,
    Prod.snd_add, Prod.smul_snd, Prod.snd_sub, hP, sub_self, smul_zero, add_zero]
theorem adlV (ρ : ℝ → ℝ)
    (p : Polygon (ℝ × ℝ) (n + 2)) (u : ℝ) (hu : (n + 6 : ℕ) ≤ |u|) :
    cdO ρ p u = (u, 0) := by
  let j : ℤ := ⌊u + 1 / 2⌋
  have hlo : (j : ℝ) ≤ u + 1 / 2 := Int.floor_le _
  have hhi : u + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hcase : j + 1 < 0 ∨ (n + 1 : ℕ) < j - 1 := by
    by_cases hu0 : 0 ≤ u
    · right
      rw [abs_of_nonneg hu0] at hu
      have hj : ((n + 1 : ℕ) : ℝ) < (j : ℝ) - 1 := by
        push_cast at hu ⊢
        linarith
      exact_mod_cast hj
    · left
      rw [abs_of_neg (lt_of_not_ge hu0)] at hu
      have hj : (j : ℝ) + 1 < 0 := by
        push_cast at hu
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact_mod_cast hj
  have hP (k : ℤ) (hk : j - 1 ≤ k ∧ k ≤ j + 1) :
      bid p k = ((k : ℝ), 0) := by
    have hnot : ¬ (0 ≤ k ∧ k ≤ (n + 1 : ℕ)) := by
      rcases hcase with hcase | hcase <;> omega
    exact if_neg hnot
  change aIp ρ (bid p j)
    (bid p j - bid p (j - 1))
    (bid p (j + 1) - bid p j) (u - j) = _
  rw [hP j (by omega), hP (j - 1) (by omega), hP (j + 1) (by omega), aIp]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_one]
  ext <;> dsimp <;> ring
private theorem adlW (P : ℤ → ℝ × ℝ)
    {ρ : ℝ → ℝ} {δ B : ℝ} (hδ : 0 < δ)
    (hbound : ∀ u, |u| ≤ ρ u ∧ ρ u ≤ |u| + δ)
    (hB : ∀ j : ℤ, ‖(P (j + 1) - P j) - (P j - P (j - 1))‖ ≤ B) (t : ℝ) :
    dist (aFU ρ P t) (aFU abs P t) ≤ δ / 2 * B := by
  let j : ℤ := ⌊t + 1 / 2⌋
  let u : ℝ := t - j
  have heq : aIp ρ (P j) (P j - P (j - 1)) (P (j + 1) - P j) u -
      aIp abs (P j) (P j - P (j - 1)) (P (j + 1) - P j) u =
        ((ρ u - |u|) / 2) • ((P (j + 1) - P j) - (P j - P (j - 1))) := by
    dsimp only [aIp]
    module
  have hnonneg : 0 ≤ (ρ u - |u|) / 2 := by linarith [(hbound u).1]
  have hle : (ρ u - |u|) / 2 ≤ δ / 2 := by linarith [(hbound u).2]
  change dist (aIp ρ _ _ _ u) (aIp abs _ _ _ u) ≤ _
  rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact mul_le_mul hle (hB j) (norm_nonneg _) (by linarith)
theorem adlX
    {K : Set (ℝ × ℝ)} (hK : Qv K)
    (p : (ℝ × ℝ) → Polygon (ℝ × ℝ) (n + 2))
    (hp : ∀ k, Qi ℝ ∞ (fun z => p z k))
    (adX : ∀ z ∈ K, aq8 (p z) ∧ p z 0 = (0, 0) ∧
      p z (Fin.last (n + 1)) = (((n + 1 : ℕ) : ℝ), 0) ∧
      ∀ k, k ≠ 0 → k ≠ Fin.last (n + 1) →
        0 < (p z k).1 ∧ (p z k).1 < (n + 1 : ℕ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∃ ρ : ℝ → ℝ,
      Qi ℝ ∞ ρ ∧ (∀ u, δ ≤ |u| → ρ u = |u|) ∧
      (∀ u, |u| ≤ ρ u ∧ ρ u ≤ |u| + δ) ∧ (∀ u, |deriv ρ u| ≤ 1) ∧
      Qi ℝ ∞ (fun x : (ℝ × ℝ) × ℝ => cdO ρ (p x.1) x.2) ∧
      (∀ z ∈ K, Injective (cdO ρ (p z))) ∧
      (∀ z ∈ K, ∀ u, fderiv ℝ (cdO ρ (p z)) u 1 ≠ 0) ∧
      (∀ z, ∀ u : ℝ, (n + 6 : ℕ) ≤ |u| → cdO ρ (p z) u = (u, 0)) ∧
      (∀ z ∈ K, ∀ u, dist (cdO ρ (p z) u)
        (cqk (p z) u) < ε) ∧
      (∀ z, (∀ k, p z k = ((k.val : ℝ), 0)) →
        ∀ u, cdO ρ (p z) u = (u, 0)) ∧
      ∀ z, (∀ k, (p z k).2 = 0) → ∀ u, (cdO ρ (p z) u).2 = 0 := by
  let P : (ℝ × ℝ) → ℤ → ℝ × ℝ := fun z => bid (p z)
  let Q : (ℝ × ℝ) → ℤ → ℝ × ℝ := fun z j =>
    (P z (j + 1) - P z j) - (P z j - P z (j - 1))
  have hP (j : ℤ) : Qi ℝ ∞ (fun z => P z j) := adkU hp j
  have hQ (j : ℤ) : Qm (fun z => Q z j) :=
    (((hP (j + 1)).sub (hP j)).sub ((hP j).sub (hP (j - 1)))).continuous
  have hsum : Qm (fun z => ∑ k : Fin (n + 2), ‖Q z (k.val : ℤ)‖) :=
    continuous_finsetSum _ (fun k _ => (hQ (k.val : ℤ)).norm)
  obtain ⟨b, hb⟩ := hK.bddAbove_image hsum.continuousOn
  let B : ℝ := max b 0 + 1
  have am1 : 0 < B := by dsimp only [B]; positivity
  have hB (z : ℝ × ℝ) (hz : z ∈ K) (j : ℤ) : ‖Q z j‖ ≤ B := by
    by_cases hj : 0 ≤ j ∧ j ≤ (n + 1 : ℕ)
    · let k : Fin (n + 2) := ⟨j.toNat, (Int.toNat_lt hj.1).mpr (by omega)⟩
      have hk : (k.val : ℤ) = j := Int.toNat_of_nonneg hj.1
      calc
        ‖Q z j‖ = ‖Q z (k.val : ℤ)‖ := by rw [hk]
        _ ≤ ∑ l : Fin (n + 2), ‖Q z (l.val : ℤ)‖ :=
          Finset.single_le_sum (fun l _ => norm_nonneg (Q z (l.val : ℤ))) (Finset.mem_univ k)
        _ ≤ b := hb ⟨z, hz, rfl⟩
        _ ≤ B := by dsimp only [B]; linarith [le_max_left b 0]
    · have hzero : Q z j = 0 := adk0 (p z)
        (adX z hz).2.1 (adX z hz).2.2.1 (by omega)
      rw [hzero, norm_zero]
      exact am1.le
  have c3W (z : ℝ × ℝ) (hz : z ∈ K) : Injective (cqk (p z)) := by
    obtain ⟨bFs, h0, hN, aa9⟩ := adX z hz
    apply adkY (p z) bFs h0 hN
    intro k
    by_cases hk0 : k = 0
    · rw [hk0, h0]
      exact ⟨le_rfl, by positivity⟩
    · by_cases hkN : k = Fin.last (n + 1)
      · rw [hkN, hN]
        exact ⟨by positivity, le_rfl⟩
      · exact ⟨(aa9 k hk0 hkN).1.le, (aa9 k hk0 hkN).2.le⟩
  have adlY (z : ℝ × ℝ) (hz : z ∈ K) (u : ℝ) (hu : (n + 2 : ℕ) ≤ |u|) :
      cqk (p z) u = (u, 0) := by
    by_cases hu0 : u ≤ 0
    · exact rUe (p z) (adX z hz).2.1 hu0
    · apply rUf (p z) (adX z hz).2.2.1
      rw [abs_of_nonneg (le_of_not_ge hu0)] at hu
      push_cast at hu ⊢
      linarith
  obtain ⟨η, hη, aBd⟩ := adkK hK
    (R := ((n + 2 : ℕ) : ℝ)) (r := 1 / 4) (by positivity) (by norm_num)
    (fun z => cqk (p z))
    (adkV (fun k => (hp k).continuous)).continuousOn c3W adlY
  obtain ⟨δ, hδ, hd⟩ := exists_between
    (show 0 < min (1 / 4 : ℝ) (min ε η / (2 * B)) by positivity)
  have bOb : δ < 1 / 4 := hd.trans_le (min_le_left _ _)
  have zL : 2 * δ * B < min ε η := by
    have h := (lt_div_iff₀ (show 0 < 2 * B by positivity)).mp
      (hd.trans_le (min_le_right _ _))
    nlinarith
  obtain ⟨ρ, hρ, _, _, htail, hbound, hder⟩ := moZ hδ
  let data (z : ℝ × ℝ) (hz : z ∈ K) : i68 ρ (fun _ => P z) :=
    { δ := δ
      avI := hδ
      i69 := bOb
      rUz := htail
      rUA := hbound
      kxZ := hρ
      nr5 := hder
      adlZ := fun _ => contDiff_const
      nr6 := fun _ j =>
        adkZ (P z) (c3W z hz) j
      gxy := ((n + 2 : ℕ) : ℝ)
      adl0 := by positivity
      adl1 := by
        intro _ j hj
        have hnot : ¬ (0 ≤ j ∧ j ≤ (n + 1 : ℕ)) := by
          rintro ⟨hj0, hjN⟩
          have nr7 : 0 ≤ (j : ℝ) := by exact_mod_cast hj0
          have m8v : (j : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hjN
          rw [abs_of_nonneg nr7] at hj
          push_cast at hj m8v
          linarith
        exact if_neg hnot }
  have lZ (z : ℝ × ℝ) (hz : z ∈ K) (u : ℝ) :
      dist (cdO ρ (p z) u) (cqk (p z) u) < min ε η := by
    calc
      dist (cdO ρ (p z) u) (cqk (p z) u) ≤ δ / 2 * B :=
        adlW (P z) hδ hbound (hB z hz) u
      _ ≤ 2 * δ * B := by nlinarith
      _ < min ε η := zL
  have hlocal (z : ℝ × ℝ) (hz : z ∈ K) : ∀ s t : ℝ, |s - t| < 1 / 4 →
      cdO ρ (p z) s = cdO ρ (p z) t → s = t := by
    simpa only [cdO, ggO, P] using
      adl2 (data z hz) 0
  refine ⟨δ, hδ, bOb, ρ, hρ, htail, hbound, hder, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact gNE hδ (by linarith) htail hbound hρ hP
  · exact aBd (fun z => cdO ρ (p z))
      (fun z hz u => (lZ z hz u).trans_le (min_le_right _ _)) hlocal
  · intro z hz u
    have hreg := adl3 (data z hz) 0 u
    exact hreg
  · exact fun z u hu => adlV ρ (p z) u hu
  · intro z hz u
    exact (lZ z hz u).trans_le (min_le_left _ _)
  · exact fun z aIG u => adlT ρ (p z) aIG u
  · exact fun z mJ u => adlU ρ (p z) mJ u
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Metric Topology
namespace PoincareMT.M25.abJ
private noncomputable def nsL : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun x := (min x.1 x.2, x.1 - x.2)
  invFun x := (x.1 + max x.2 0, x.1 + max (-x.2) 0)
  left_inv x := by
    rcases le_total x.1 x.2 with h | h
    · apply Prod.ext
      · change min x.1 x.2 + max (x.1 - x.2) 0 = x.1
        rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
      · change min x.1 x.2 + max (-(x.1 - x.2)) 0 = x.2
        rw [min_eq_left h, max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr h))]
        ring
    · apply Prod.ext
      · change min x.1 x.2 + max (x.1 - x.2) 0 = x.1
        rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
        ring
      · change min x.1 x.2 + max (-(x.1 - x.2)) 0 = x.2
        rw [min_eq_right h, max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr h)), add_zero]
  right_inv x := by
    by_cases h : 0 ≤ x.2
    · apply Prod.ext
      · change min (x.1 + max x.2 0) (x.1 + max (-x.2) 0) = x.1
        rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
        exact min_eq_right (by linarith)
      · change x.1 + max x.2 0 - (x.1 + max (-x.2) 0) = x.2
        rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        ring
    · have h' : x.2 ≤ 0 := le_of_not_ge h
      apply Prod.ext
      · change min (x.1 + max x.2 0) (x.1 + max (-x.2) 0) = x.1
        rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h'), add_zero]
        exact min_eq_left (by linarith)
      · change x.1 + max x.2 0 - (x.1 + max (-x.2) 0) = x.2
        rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
        ring
  continuous_toFun := (continuous_fst.min continuous_snd).prodMk
    (continuous_fst.sub continuous_snd)
  continuous_invFun := (continuous_fst.add (continuous_snd.max continuous_const)).prodMk
    (continuous_fst.add (continuous_snd.neg.max continuous_const))
private theorem kym (t : ℝ) (ht : 0 ≤ t) (x : ℝ × ℝ) :
    nsL (t • x) = t • nsL x := by
  apply Prod.ext
  · change min (t * x.1) (t * x.2) = t * min x.1 x.2
    rcases le_total x.1 x.2 with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h ht)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h ht)]
  · change t * x.1 - t * x.2 = t * (x.1 - x.2)
    ring
theorem adpe (u v : ℝ × ℝ)
    (hu : 0 < u.1 ∧ 0 < u.2) (hv : v.1 < 0 ∨ v.2 < 0) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), h 0 = 0 ∧
      (∀ x : ℝ × ℝ, (h x).1 = min x.1 x.2) ∧
      (∀ t : ℝ, 0 ≤ t → h (t, 0) = (0, t) ∧ h (0, t) = (0, -t) ∧
        h (t • v) = (t * min v.1 v.2, 0) ∧ h (t • u) = (t * min u.1 u.2, 0)) ∧
      (∀ x : ℝ × ℝ, x ∈ segment ℝ 0 v ∪ segment ℝ 0 u ↔
        min v.1 v.2 ≤ (h x).1 ∧ (h x).1 ≤ min u.1 u.2 ∧ (h x).2 = 0) ∧
      (∀ x : ℝ × ℝ, x ∈ by5 ↔
        (h x).1 = 0 ∧ -1 ≤ (h x).2 ∧ (h x).2 ≤ 1) := by
  let R := nsL
  have hmu : (R v).1 < 0 := min_lt_iff.mpr hv
  have hnu : 0 < (R u).1 := lt_min hu.1 hu.2
  let h := R.trans (mpq (coc (R v) (R u))
    (qoM (R v) (R u)))
  have oA (x : ℝ × ℝ) :
      h x = (min x.1 x.2, x.1 - x.2 - coc (R v) (R u) (min x.1 x.2)) := rfl
  have hzero : h 0 = 0 := by rw [oA]; simp [coc]
  have adpf (t : ℝ) (ht : 0 ≤ t) : h (t • v) = (t * min v.1 v.2, 0) := by
    change ((R (t • v)).1, (R (t • v)).2 -
      coc (R v) (R u) (R (t • v)).1) = (t * (R v).1, 0)
    rw [kym t ht]
    dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [coc, if_pos (mul_nonpos_of_nonneg_of_nonpos ht hmu.le)]
    apply Prod.ext
    · rfl
    · change t * (R v).2 - (R v).2 / (R v).1 * (t * (R v).1) = 0
      apply sub_eq_zero.mpr
      field_simp [hmu.ne]
  have adpg (t : ℝ) (ht : 0 ≤ t) : h (t • u) = (t * min u.1 u.2, 0) := by
    by_cases ht0 : t = 0
    · subst t
      rw [zero_smul, zero_mul, oA]
      simp [coc]
    have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    change ((R (t • u)).1, (R (t • u)).2 -
      coc (R v) (R u) (R (t • u)).1) = (t * (R u).1, 0)
    rw [kym t ht]
    dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [coc, if_neg (not_le.mpr (mul_pos htpos hnu))]
    apply Prod.ext
    · rfl
    · change t * (R u).2 - (R u).2 / (R u).1 * (t * (R u).1) = 0
      apply sub_eq_zero.mpr
      field_simp [hnu.ne']
  have acW (z x : ℝ × ℝ) : x ∈ segment ℝ 0 z ↔ R x ∈ segment ℝ 0 (R z) := by
    rw [segment_eq_image, segment_eq_image]
    constructor
    · rintro ⟨t, ht, heq⟩
      refine ⟨t, ht, ?_⟩
      simp only [smul_zero, zero_add] at heq ⊢
      rw [← kym t ht.1, heq]
    · rintro ⟨t, ht, heq⟩
      refine ⟨t, ht, ?_⟩
      simp only [smul_zero, zero_add] at heq ⊢
      apply R.injective
      rw [kym t ht.1]
      exact heq
  refine ⟨h, hzero, fun _ => rfl, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, ?_, adpf t ht, adpg t ht⟩
    · simp [oA, min_eq_right ht, coc]
    · simp [oA, min_eq_left ht, coc]
  · intro x
    rw [mem_union, acW v x, acW u x, ← mem_union,
      qoP hmu hnu]
    change (R v).1 ≤ (R x).1 ∧ (R x).1 ≤ (R u).1 ∧
      (R x).2 = coc (R v) (R u) (R x).1 ↔
        (R v).1 ≤ (R x).1 ∧ (R x).1 ≤ (R u).1 ∧
          (R x).2 - coc (R v) (R u) (R x).1 = 0
    rw [sub_eq_zero]
  · intro x
    rw [b7q]
    have hfst : (h x).1 = min x.1 x.2 := rfl
    have hsnd (hm : min x.1 x.2 = 0) : (h x).2 = x.1 - x.2 := by
      rw [oA]
      change x.1 - x.2 - coc (R v) (R u) (min x.1 x.2) = x.1 - x.2
      rw [hm]
      simp [coc]
    rw [hfst]
    constructor
    · rintro (⟨hx0, hx1, hy⟩ | ⟨hx, hy0, hy1⟩)
      · have hm : min x.1 x.2 = 0 := by rw [hy, min_eq_right hx0]
        refine ⟨hm, ?_, ?_⟩ <;> rw [hsnd hm, hy] <;> linarith
      · have hm : min x.1 x.2 = 0 := by rw [hx, min_eq_left hy0]
        refine ⟨hm, ?_, ?_⟩ <;> rw [hsnd hm, hx] <;> linarith
    · rintro ⟨hm, hlo, hhi⟩
      rw [hsnd hm] at hlo hhi
      rcases le_total x.1 x.2 with hle | hle
      · rw [min_eq_left hle] at hm
        exact Or.inr ⟨hm, by linarith, by linarith⟩
      · rw [min_eq_right hle] at hm
        exact Or.inl ⟨by linarith, by linarith, hm⟩
private theorem adph (J : (ℝ × ℝ) →ᵃ[ℝ] ℝ)
    (v : ℝ × ℝ) (hv : J v < J 0) (ha : J 0 ≤ J (1, 0)) (hb : J 0 ≤ J (0, 1)) :
    v.1 < 0 ∨ v.2 < 0 := by
  have hlin (x : ℝ × ℝ) : J.linear x = J x - J 0 := congrFun J.decomp' x
  have aae : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  have hexp : J v - J 0 = v.1 * (J (1, 0) - J 0) + v.2 * (J (0, 1) - J 0) := by
    rw [← hlin v]
    conv_lhs => rw [aae, map_add, map_smul, map_smul]
    rw [hlin (1, 0), hlin (0, 1)]
    rfl
  by_contra! h
  have fO := mul_nonneg h.1 (sub_nonneg.mpr ha)
  have kJ := mul_nonneg h.2 (sub_nonneg.mpr hb)
  linarith
private theorem rVB {X : Type*} [Qd X]
    (e : X ≃ₜ (ℝ × ℝ)) (C : Set X) (r : ℝ) (hr : 0 < r)
    (mJ : ∀ x ∈ e ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r), x ∈ C ↔ (e x).2 = 0) :
    let W := e ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r)
    let A := e ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) 0)
    let B := e ⁻¹' (Ioo (-r) r ×ˢ Ioo 0 r)
    IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧ A ∪ B = W \ C ∧
      C ∩ W ⊆ closure A ∧ C ∩ W ⊆ closure B := by
  let R : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) r
  let A0 : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) 0
  let B0 : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo 0 r
  have hneg : -r < 0 := neg_neg_of_pos hr
  have oT : -r < r := hneg.trans hr
  have hAR : A0 ⊆ R := fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans hr⟩
  have hBR : B0 ⊆ R := fun _ hx => ⟨hx.1, hneg.trans hx.2.1, hx.2.2⟩
  refine ⟨e.isConnected_preimage.mpr ((isConnected_Ioo oT).prod (isConnected_Ioo hneg)),
    e.isConnected_preimage.mpr ((isConnected_Ioo oT).prod (isConnected_Ioo hr)),
    ?_, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro x hxA hxB
    exact (not_lt_of_ge hxA.2.2.le) hxB.2.1
  · apply subset_antisymm
    · rintro x (hx | hx)
      · exact ⟨hAR hx, fun hxC => hx.2.2.ne ((mJ x (hAR hx)).mp hxC)⟩
      · exact ⟨hBR hx, fun hxC => hx.2.1.ne' ((mJ x (hBR hx)).mp hxC)⟩
    · rintro x ⟨hx, hxC⟩
      have hn : (e x).2 ≠ 0 := fun hh => hxC ((mJ x hx).mpr hh)
      rcases hn.lt_or_gt with hn | hp
      · exact Or.inl ⟨hx.1, hx.2.1, hn⟩
      · exact Or.inr ⟨hx.1, hp, hx.2.2⟩
  · rintro x ⟨hxC, hxR⟩
    rw [← e.preimage_closure]
    change e x ∈ closure A0
    rw [closure_prod_eq, closure_Ioo oT.ne, closure_Ioo hneg.ne]
    exact ⟨⟨hxR.1.1.le, hxR.1.2.le⟩, by
      rw [(mJ x hxR).mp hxC]
      exact ⟨hneg.le, le_rfl⟩⟩
  · rintro x ⟨hxC, hxR⟩
    rw [← e.preimage_closure]
    change e x ∈ closure B0
    rw [closure_prod_eq, closure_Ioo oT.ne, closure_Ioo hr.ne]
    exact ⟨⟨hxR.1.1.le, hxR.1.2.le⟩, by
      rw [(mJ x hxR).mp hxC]
      exact ⟨le_rfl, hr.le⟩⟩
variable {E : Type*} [Qb E] [Qe ℝ E] {n : ℕ}
  {p : Polygon E (n + 2)}
theorem rVg
    (hp : aq8 p) (k l j : Fin (n + 2))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1))
    (f : E ≃ᴬ[ℝ] (ℝ × ℝ)) (H : E →ᵃ[ℝ] ℝ)
    (hfk : f (p k) = (0, 0))
    (hfp : f (p ((finRotate (n + 2)).symm k)) = (1, 0))
    (hfs : f (p (finRotate (n + 2) k)) = (0, 1))
    (hpos : 0 < (f (p j)).1 ∧ 0 < (f (p j)).2)
    (hHl : H (p l) < H (p k))
    (hHa : H (p k) ≤ H (p ((finRotate (n + 2)).symm k)))
    (hHb : H (p k) ≤ H (p (finRotate (n + 2) k)))
    (C U V : Set E) (hU : IsOpen U) (hkU : p k ∈ U)
    (hC : ∀ x ∈ U, x ∈ C ↔ x ∈ segment ℝ (p k) (p l) ∪ segment ℝ (p k) (p j))
    (hV : IsOpen V) (hkV : p k ∈ V) :
    let a := p ((finRotate (n + 2)).symm k)
    let b := p (finRotate (n + 2) k)
    let mu := min (f (p l)).1 (f (p l)).2
    let nu := min (f (p j)).1 (f (p j)).2
    ∃ e : E ≃ₜ (ℝ × ℝ), ∃ r eps : ℝ,
      let W := e ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r)
      let Cm := e ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) 0)
      let Cp := e ⁻¹' (Ioo (-r) r ×ˢ Ioo 0 r)
      let Gm := e ⁻¹' (Ioo (-r) 0 ×ˢ Ioo (-r) r)
      let Gp := e ⁻¹' (Ioo 0 r ×ˢ Ioo (-r) r)
      mu < 0 ∧ 0 < nu ∧ e (p k) = 0 ∧
      0 < r ∧ r < 1 ∧ r < -mu ∧ r < nu ∧ 0 < eps ∧ eps < 1 ∧
      IsOpen W ∧ p k ∈ W ∧ W ⊆ U ∩ V ∧
      (∀ x ∈ W, (x ∈ C ↔ (e x).2 = 0) ∧
        (x ∈ aul p ↔ (e x).1 = 0)) ∧
      IsConnected Cm ∧ IsConnected Cp ∧ Disjoint Cm Cp ∧ Cm ∪ Cp = W \ C ∧
      C ∩ W ⊆ closure Cm ∧ C ∩ W ⊆ closure Cp ∧
      IsConnected Gm ∧ IsConnected Gp ∧ Disjoint Gm Gp ∧
      Gm ∪ Gp = W \ aul p ∧
      aul p ∩ W ⊆ closure Gm ∧
      aul p ∩ W ⊆ closure Gp ∧
      (∀ t : ℝ, 0 ≤ t →
        e (AffineMap.lineMap (p k) a t) = (0, t) ∧
        e (AffineMap.lineMap (p k) b t) = (0, -t) ∧
        e (AffineMap.lineMap (p k) (p l) t) = (t * mu, 0) ∧
        e (AffineMap.lineMap (p k) (p j) t) = (t * nu, 0)) ∧
      (∀ t ∈ Ioo 0 eps,
        AffineMap.lineMap (p k) a t ∈ Cp ∧ AffineMap.lineMap (p k) b t ∈ Cm ∧
        AffineMap.lineMap (p k) (p l) t ∈ Gm ∧
        AffineMap.lineMap (p k) (p j) t ∈ Gp) := by
  let a := p ((finRotate (n + 2)).symm k)
  let b := p (finRotate (n + 2) k)
  let mu := min (f (p l)).1 (f (p l)).2
  let nu := min (f (p j)).1 (f (p j)).2
  let J : (ℝ × ℝ) →ᵃ[ℝ] ℝ := H.comp f.symm.toAffineEquiv.toAffineMap
  have hJ (x : E) : J (f x) = H x := by
    change H (f.symm (f x)) = H x
    rw [f.symm_apply_apply]
  have hJ0 : J 0 = H (p k) := by
    change J (0, 0) = H (p k)
    rw [← hfk, hJ]
  have hJa : J (1, 0) = H a := by simpa only [a, hfp] using hJ a
  have hJb : J (0, 1) = H b := by simpa only [b, hfs] using hJ b
  have ceM : (f (p l)).1 < 0 ∨ (f (p l)).2 < 0 :=
    adph J (f (p l))
      (by rw [hJ, hJ0]; exact hHl) (by rw [hJ0, hJa]; exact hHa)
      (by rw [hJ0, hJb]; exact hHb)
  have hmu : mu < 0 := min_lt_iff.mpr ceM
  have hnu : 0 < nu := lt_min hpos.1 hpos.2
  obtain ⟨h, hzero, _, bAh, haux, aij⟩ :=
    adpe (f (p j)) (f (p l)) hpos ceM
  let e := f.toHomeomorph.trans h
  have he0 : e (p k) = 0 := by
    change h (f (p k)) = 0
    rw [hfk]
    exact hzero
  have w8 (z : E) (t : ℝ) : f (AffineMap.lineMap (p k) z t) = t • f z := by
    have hh := f.toAffineEquiv.toAffineMap.apply_lineMap (p k) z t
    change f (AffineMap.lineMap (p k) z t) = AffineMap.lineMap (f (p k)) (f z) t at hh
    rw [hh, hfk]
    simp [AffineMap.lineMap_apply_module]
  have rVC (t : ℝ) (ht : 0 ≤ t) :
      e (AffineMap.lineMap (p k) a t) = (0, t) ∧
      e (AffineMap.lineMap (p k) b t) = (0, -t) ∧
      e (AffineMap.lineMap (p k) (p l) t) = (t * mu, 0) ∧
      e (AffineMap.lineMap (p k) (p j) t) = (t * nu, 0) := by
    change h (f (AffineMap.lineMap (p k) a t)) = (0, t) ∧
      h (f (AffineMap.lineMap (p k) b t)) = (0, -t) ∧
      h (f (AffineMap.lineMap (p k) (p l) t)) = (t * mu, 0) ∧
      h (f (AffineMap.lineMap (p k) (p j) t)) = (t * nu, 0)
    have hfa : f a = (1, 0) := hfp
    have hfb : f b = (0, 1) := hfs
    simp only [w8, hfa, hfb, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
    exact bAh t ht
  have adx (z x : E) : x ∈ segment ℝ (p k) z ↔ f x ∈ segment ℝ 0 (f z) := by
    have him : f '' segment ℝ (p k) z = segment ℝ (f (p k)) (f z) :=
      image_segment ℝ f.toAffineEquiv.toAffineMap _ _
    have hfzero : f (p k) = 0 := hfk
    rw [hfzero] at him
    rw [← him]
    exact ⟨fun hx => mem_image_of_mem f hx, fun ⟨y, hy, heq⟩ => f.injective heq ▸ hy⟩
  obtain ⟨ei, ej, hik, hjk, hip, hjs, _⟩ := b8o k hk0 hkl
  have hei : p.edgeSet ℝ ei.castSucc = segment ℝ (p k) a := by
    rw [aCK, hip, hik, segment_symm]
  have hej : p.edgeSet ℝ ej.castSucc = segment ℝ (p k) b := by
    rw [aCK, hjk, hjs]
  obtain ⟨UG, hUG, hkUG, kni⟩ := gOj
    (fun i : Fin (n + 1) => p.edgeSet ℝ i.castSucc)
    (fun i => (eYH p i.castSucc).isClosed) {ei, ej} (p k) (by
      intro i hi
      rcases (hp.aVV k i).mp hi with hi | hi
      · right
        apply Fin.ext
        have hh := congrArg (fun x : Fin (n + 2) => x.val) (hi.symm.trans hjk.symm)
        exact hh
      · left
        apply Fin.ext
        have hh := congrArg Fin.val (hi.symm.trans hik.symm)
        simpa only [Fin.val_succ, Nat.add_right_cancel_iff] using hh)
  have clx (x : E) (hx : x ∈ UG) : x ∈ aul p ↔ f x ∈ by5 := by
    have hfa : f a = (1, 0) := hfp
    have hfb : f b = (0, 1) := hfs
    constructor
    · intro hxG
      obtain ⟨i, hi, hxi⟩ := (kni x hx).mp hxG
      rcases hi with rfl | rfl
      · exact Or.inl (hfa ▸ (adx a x).mp (hei ▸ hxi))
      · exact Or.inr (hfb ▸ (adx b x).mp (hej ▸ hxi))
    · intro hxG
      apply (kni x hx).mpr
      rcases hxG with hxG | hxG
      · exact ⟨ei, Or.inl rfl, hei.symm ▸ (adx a x).mpr (hfa.symm ▸ hxG)⟩
      · exact ⟨ej, Or.inr rfl, hej.symm ▸ (adx b x).mpr (hfb.symm ▸ hxG)⟩
  let Omega := (U ∩ UG) ∩ V
  obtain ⟨rho, jD, hball⟩ := Metric.isOpen_iff.mp
    (e.isOpenMap Omega ((hU.inter hUG).inter hV)) (e (p k))
    (mem_image_of_mem e ⟨⟨hkU, hkUG⟩, hkV⟩)
  let m0 := min rho (min 1 (min (-mu) nu))
  have hm0 : 0 < m0 := lt_min jD (lt_min (by norm_num) (lt_min (neg_pos.mpr hmu) hnu))
  let r := m0 / 2
  have hr : 0 < r := div_pos hm0 (by norm_num)
  have hrm : r < m0 := by dsimp [r]; linarith
  have a2A : r < rho := hrm.trans_le (min_le_left _ _)
  have hr1 : r < 1 := hrm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrmu : r < -mu := hrm.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have rVD : r < nu := hrm.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let W := e ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r)
  let Cm := e ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) 0)
  let Cp := e ⁻¹' (Ioo (-r) r ×ˢ Ioo 0 r)
  let Gm := e ⁻¹' (Ioo (-r) 0 ×ˢ Ioo (-r) r)
  let Gp := e ⁻¹' (Ioo 0 r ×ˢ Ioo (-r) r)
  have dWb : (Ioo (-r) r ×ˢ Ioo (-r) r : Set (ℝ × ℝ)) = ball 0 r := by
    change _ = ball ((0 : ℝ), 0) r
    rw [← ball_prod_same, Real.ball_zero_eq_Ioo]
  have hWO : W ⊆ Omega := by
    intro x hx
    have hxr : e x ∈ ball 0 r := dWb ▸ hx
    have hxr' : e x ∈ ball (e (p k)) rho := by
      rw [he0]
      exact ball_subset_ball a2A.le hxr
    obtain ⟨z, hz, heq⟩ := hball hxr'
    exact e.injective heq ▸ hz
  have hW : IsOpen W := (isOpen_Ioo.prod isOpen_Ioo).preimage e.continuous
  have hkW : p k ∈ W := by
    change e (p k) ∈ Ioo (-r) r ×ˢ Ioo (-r) r
    rw [he0]
    exact ⟨⟨neg_neg_of_pos hr, hr⟩, neg_neg_of_pos hr, hr⟩
  have kcw (x : E) (hx : x ∈ W) : x ∈ C ↔ (e x).2 = 0 := by
    have hlo : mu ≤ (e x).1 := by have hh := hx.1.1; linarith
    have hhi : (e x).1 ≤ nu := hx.1.2.le.trans rVD.le
    rw [hC x (hWO hx).1.1, mem_union, adx (p l) x, adx (p j) x,
      ← mem_union, haux (f x)]
    exact ⟨fun hh => hh.2.2, fun hh => ⟨hlo, hhi, hh⟩⟩
  have gUo (x : E) (hx : x ∈ W) :
      x ∈ aul p ↔ (e x).1 = 0 := by
    have hlo : -1 ≤ (e x).2 := by have hh := hx.2.1; linarith
    have hhi : (e x).2 ≤ 1 := hx.2.2.le.trans hr1.le
    rw [clx x (hWO hx).1.2, aij (f x)]
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, hlo, hhi⟩⟩
  obtain ⟨hCm, hCp, hCd, hCu, hClm, hClp⟩ := rVB e C r hr kcw
  let es := e.trans (Homeomorph.prodComm ℝ ℝ)
  have hWs : es ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r) = W := by
    ext x
    change ((e x).2 ∈ Ioo (-r) r ∧ (e x).1 ∈ Ioo (-r) r) ↔
      ((e x).1 ∈ Ioo (-r) r ∧ (e x).2 ∈ Ioo (-r) r)
    exact and_comm
  have hGms : es ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) 0) = Gm := by
    ext x
    change ((e x).2 ∈ Ioo (-r) r ∧ (e x).1 ∈ Ioo (-r) 0) ↔
      ((e x).1 ∈ Ioo (-r) 0 ∧ (e x).2 ∈ Ioo (-r) r)
    exact and_comm
  have hGps : es ⁻¹' (Ioo (-r) r ×ˢ Ioo 0 r) = Gp := by
    ext x
    change ((e x).2 ∈ Ioo (-r) r ∧ (e x).1 ∈ Ioo 0 r) ↔
      ((e x).1 ∈ Ioo 0 r ∧ (e x).2 ∈ Ioo (-r) r)
    exact and_comm
  have bCT := rVB es (aul p) r hr
    (fun x hx => gUo x (hWs ▸ hx))
  dsimp only at bCT
  rw [hWs, hGms, hGps] at bCT
  obtain ⟨hGm, hGp, hGd, hGu, hGlm, hGlp⟩ := bCT
  let D := 1 + |mu| + nu
  have hD : 1 < D := by dsimp [D]; linarith [abs_nonneg mu]
  have aNG : 0 < D := lt_trans (by norm_num) hD
  have hden : 0 < 2 * D := mul_pos (by norm_num) aNG
  let eps := r / (2 * D)
  have oQ : 0 < eps := div_pos hr hden
  have bxZ : eps < r / 2 := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith [mul_pos hr (sub_pos.mpr hD)]
  have cHe : eps < 1 := bxZ.trans (by linarith)
  refine ⟨e, r, eps, hmu, hnu, he0, hr, hr1, hrmu, rVD, oQ, cHe,
    hW, hkW, fun x hx => ⟨(hWO hx).1.1, (hWO hx).2⟩,
    fun x hx => ⟨kcw x hx, gUo x hx⟩,
    hCm, hCp, hCd, hCu, hClm, hClp, hGm, hGp, hGd, hGu, hGlm, hGlp, rVC, ?_⟩
  intro t ht
  have htr : t < r := ht.2.trans (bxZ.trans (by linarith))
  have htD : t * (2 * D) < r := (lt_div_iff₀ hden).mp ht.2
  have hmuD : |mu| < 2 * D := by dsimp [D]; linarith [abs_nonneg mu]
  have hnuD : nu < 2 * D := by dsimp [D]; linarith [abs_nonneg mu]
  have hmut : |mu| * t < r := by
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left hmuD ht.1).trans htD
  have hnut : nu * t < r := by
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left hnuD ht.1).trans htD
  have adpu : -r < t * mu := by rw [abs_of_neg hmu] at hmut; nlinarith
  have adpv : t * mu < 0 := mul_neg_of_pos_of_neg ht.1 hmu
  have adpw : 0 < t * nu := mul_pos ht.1 hnu
  have adpx : t * nu < r := by rwa [mul_comm]
  obtain ⟨ha, hb, hl, hj⟩ := rVC t ht.1.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · change e (AffineMap.lineMap (p k) a t) ∈ Ioo (-r) r ×ˢ Ioo 0 r
    rw [ha]
    exact ⟨⟨neg_neg_of_pos hr, hr⟩, ht.1, htr⟩
  · change e (AffineMap.lineMap (p k) b t) ∈ Ioo (-r) r ×ˢ Ioo (-r) 0
    rw [hb]
    exact ⟨⟨neg_neg_of_pos hr, hr⟩, neg_lt_neg htr, neg_neg_of_pos ht.1⟩
  · change e (AffineMap.lineMap (p k) (p l) t) ∈ Ioo (-r) 0 ×ˢ Ioo (-r) r
    rw [hl]
    exact ⟨⟨adpu, adpv⟩, neg_neg_of_pos hr, hr⟩
  · change e (AffineMap.lineMap (p k) (p j) t) ∈ Ioo 0 r ×ˢ Ioo (-r) r
    rw [hj]
    exact ⟨⟨adpw, adpx⟩, neg_neg_of_pos hr, hr⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {n : ℕ}
def bKw {E : Type*} (p : Polygon E (n + 3)) (k : Fin (n + 3)) :
    Polygon E (n + 2) := ⟨fun j => p (k.succAbove j)⟩
theorem kx6 {E : Type*} (p : Polygon E (n + 3))
    (k : Fin (n + 3)) (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 2)) :
    bKw p k 0 = p 0 ∧
      bKw p k (Fin.last (n + 1)) = p (Fin.last (n + 2)) := by
  change p (k.succAbove 0) = p 0 ∧
    p (k.succAbove (Fin.last (n + 1))) = p (Fin.last (n + 2))
  rw [Fin.succAbove_ne_zero_zero hk0, Fin.succAbove_ne_last_last hkl]
  exact ⟨rfl, rfl⟩
private theorem eFo (k : Fin (n + 3)) (j : Fin (n + 2)) :
    (k.succAbove j).val = if j.val < k.val then j.val else j.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl
private theorem rVd (k : Fin (n + 3))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 2)) :
    ∃ r : Fin (n + 1), r.val + 1 = k.val ∧
      k.succAbove r.castSucc = (finRotate (n + 3)).symm k ∧
      k.succAbove r.succ = finRotate (n + 3) k := by
  have hkpos : 0 < k.val := Fin.pos_iff_ne_zero.mpr hk0
  have eoE : k.val < n + 2 := Fin.lt_last_iff_ne_last.mpr hkl
  obtain ⟨a, b, hak, hbk, hap, hbs, _⟩ := b8o k hk0 hkl
  have ha := congrArg Fin.val hak
  have hb := congrArg Fin.val hbk
  simp only [Fin.val_succ, Fin.val_castSucc] at ha hb
  let r : Fin (n + 1) := ⟨k.val - 1, by omega⟩
  have hr : r.val + 1 = k.val := by dsimp [r]; omega
  refine ⟨r, hr, ?_, ?_⟩
  · rw [← hap]
    apply Fin.ext
    simp only [eFo, Fin.val_castSucc]
    split_ifs <;> omega
  · rw [← hbs]
    apply Fin.ext
    simp only [eFo, Fin.val_succ]
    split_ifs <;> omega
private theorem rVe (k : Fin (n + 3)) (i : Fin (n + 1))
    (hi : i.val + 1 ≠ k.val) :
    ∃ j : Fin (n + 2), k.succAbove i.castSucc = j.castSucc ∧
      k.succAbove i.succ = j.succ := by
  by_cases h : i.val + 1 < k.val
  · let j : Fin (n + 2) := ⟨i.val, by omega⟩
    refine ⟨j, ?_, ?_⟩ <;> apply Fin.ext
    · simp only [eFo, Fin.val_castSucc]
      change (if i.val < k.val then i.val else i.val + 1) = i.val
      rw [if_pos (by omega)]
    · simp only [eFo, Fin.val_succ]
      change (if i.val + 1 < k.val then i.val + 1 else i.val + 1 + 1) = i.val + 1
      rw [if_pos h]
  · let j : Fin (n + 2) := ⟨i.val + 1, by omega⟩
    refine ⟨j, ?_, ?_⟩ <;> apply Fin.ext
    · simp only [eFo, Fin.val_castSucc]
      change (if i.val < k.val then i.val else i.val + 1) = i.val + 1
      rw [if_neg (by omega)]
    · simp only [eFo, Fin.val_succ]
      change (if i.val + 1 < k.val then i.val + 1 else i.val + 1 + 1) = i.val + 1 + 1
      rw [if_neg h]
private theorem adoz (k : Fin (n + 3))
    (hkl : k ≠ Fin.last (n + 2)) (j : Fin (n + 2))
    (hjk : j.castSucc ≠ k) (hjs : j.succ ≠ k) :
    ∃ i : Fin (n + 1), k.succAbove i.castSucc = j.castSucc ∧
      k.succAbove i.succ = j.succ := by
  have eoE : k.val < n + 2 := Fin.lt_last_iff_ne_last.mpr hkl
  have hj0 : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  have hj1 : j.val + 1 ≠ k.val := fun h => hjs (Fin.ext h)
  by_cases h : j.val < k.val
  · let i : Fin (n + 1) := ⟨j.val, by omega⟩
    refine ⟨i, ?_, ?_⟩ <;> apply Fin.ext
    · simp only [eFo, Fin.val_castSucc]
      change (if j.val < k.val then j.val else j.val + 1) = j.val
      rw [if_pos h]
    · simp only [eFo, Fin.val_succ]
      change (if j.val + 1 < k.val then j.val + 1 else j.val + 1 + 1) = j.val + 1
      rw [if_pos (by omega)]
  · have hpos : 0 < j.val := by omega
    let i : Fin (n + 1) := ⟨j.val - 1, by omega⟩
    refine ⟨i, ?_, ?_⟩ <;> apply Fin.ext
    · simp only [eFo, Fin.val_castSucc]
      change (if j.val - 1 < k.val then j.val - 1 else j.val - 1 + 1) = j.val
      rw [if_neg (by omega)]
      omega
    · simp only [eFo, Fin.val_succ]
      change (if j.val - 1 + 1 < k.val then j.val - 1 + 1 else
        j.val - 1 + 1 + 1) = j.val + 1
      rw [if_neg (by omega)]
      omega
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem rUT (p : Polygon E (n + 2))
    (k : Fin (n + 2)) (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1))
    (aQu : p k ∈ segment ℝ (p ((finRotate (n + 2)).symm k))
      (p (finRotate (n + 2) k))) : bde p k := by
  refine ⟨hk0, hkl, subset_antisymm ?_
    (e6A p k hk0 hkl)⟩
  have hT : aBo p k ⊆
      segment ℝ (p ((finRotate (n + 2)).symm k)) (p (finRotate (n + 2) k)) := by
    apply convexHull_min _ (convex_segment (𝕜 := ℝ) _ _)
    rintro z (hz | hz | hz)
    · exact hz.symm ▸ aQu
    · exact hz.symm ▸ left_mem_segment ℝ _ _
    · exact hz.symm ▸ right_mem_segment ℝ _ _
  rintro z ⟨hz, _⟩
  exact (gOk aQu).1.symm ▸ hT hz
theorem rUW (p : Polygon E (n + 3)) (k : Fin (n + 3))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 2))
    (aQu : p k ∈ segment ℝ (p ((finRotate (n + 3)).symm k))
      (p (finRotate (n + 3) k))) :
    aul (bKw p k) = aul p := by
  obtain ⟨r, hr, hrp, hrs⟩ := rVd k hk0 hkl
  obtain ⟨a, b, hak, hbk, hap, hbs, _⟩ := b8o k hk0 hkl
  have dXy : (bKw p k).edgeSet ℝ r.castSucc =
      p.edgeSet ℝ a.castSucc ∪ p.edgeSet ℝ b.castSucc := by
    rw [aCK, aCK, aCK]
    change segment ℝ (p (k.succAbove r.castSucc)) (p (k.succAbove r.succ)) = _
    rw [hrp, hrs, hap, hak, hbk, hbs,
      segment_symm ℝ (p ((finRotate (n + 3)).symm k)) (p k)]
    exact (gOk aQu).1.symm
  have heq (i : Fin (n + 1)) (j : Fin (n + 2))
      (h0 : k.succAbove i.castSucc = j.castSucc) (h1 : k.succAbove i.succ = j.succ) :
      (bKw p k).edgeSet ℝ i.castSucc = p.edgeSet ℝ j.castSucc := by
    rw [aCK, aCK]
    change segment ℝ (p (k.succAbove i.castSucc)) (p (k.succAbove i.succ)) = _
    rw [h0, h1]
  apply subset_antisymm
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    by_cases hir : i = r
    · rw [hir, dXy] at hi
      exact hi.elim (fun h => b30 p a h)
        (fun h => b30 p b h)
    · have hi' : i.val + 1 ≠ k.val := fun h => hir (Fin.ext (by omega))
      obtain ⟨j, hj0, hj1⟩ := rVe k i hi'
      exact b30 p j (heq i j hj0 hj1 ▸ hi)
  · intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    by_cases hja : j = a
    · apply b30 (bKw p k) r
      rw [dXy]
      exact Or.inl (hja ▸ hj)
    · by_cases hjb : j = b
      · apply b30 (bKw p k) r
        rw [dXy]
        exact Or.inr (hjb ▸ hj)
      · have hjk : j.castSucc ≠ k := by
          intro h
          exact hjb (Fin.castSucc_injective _ (h.trans hbk.symm))
        have hjs : j.succ ≠ k := by
          intro h
          exact hja (Fin.succ_injective _ (h.trans hak.symm))
        obtain ⟨i, hi0, hi1⟩ := adoz k hkl j hjk hjs
        exact b30 (bKw p k) i
          ((heq i j hi0 hi1).symm ▸ hj)
theorem aq8.kx7 {p : Polygon E (n + 3)}
    (hp : aq8 p) (k : Fin (n + 3))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 2))
    (aQu : p k ∈ segment ℝ (p ((finRotate (n + 3)).symm k))
      (p (finRotate (n + 3) k))) :
    aq8 (bKw p k) := by
  obtain ⟨r, hr, hrp, hrs⟩ := rVd k hk0 hkl
  have had := rUT p k hk0 hkl aQu
  have hDT : segment ℝ (p ((finRotate (n + 3)).symm k)) (p (finRotate (n + 3) k)) ⊆
      aBo p k := segment_subset_convexHull (by simp) (by simp)
  have aqU (i : Fin (n + 1)) (hir : i ≠ r) :
      ∃ j : Fin (n + 2), k.succAbove i.castSucc = j.castSucc ∧
        k.succAbove i.succ = j.succ :=
    rVe k i (fun h => hir (Fin.ext (by omega)))
  have lZ (i : Fin (n + 1)) (hir : i ≠ r) :
      (bKw p k).edgeSet ℝ r.castSucc ∩
        (bKw p k).edgeSet ℝ i.castSucc ⊆
      {(bKw p k) r.castSucc, (bKw p k) r.succ} ∩
        {(bKw p k) i.castSucc, (bKw p k) i.succ} := by
    obtain ⟨j, hj0, hj1⟩ := aqU i hir
    rw [aCK, aCK]
    change segment ℝ (p (k.succAbove r.castSucc)) (p (k.succAbove r.succ)) ∩
        segment ℝ (p (k.succAbove i.castSucc)) (p (k.succAbove i.succ)) ⊆
      {p (k.succAbove r.castSucc), p (k.succAbove r.succ)} ∩
        {p (k.succAbove i.castSucc), p (k.succAbove i.succ)}
    rw [hrp, hrs, hj0, hj1, ← aCK p j]
    have hjk : j.castSucc ≠ k := hj0 ▸ Fin.succAbove_ne k i.castSucc
    have hjs : j.succ ≠ k := hj1 ▸ Fin.succAbove_ne k i.succ
    intro z hz
    exact hp.ee0 k had j hjk hjs ⟨hDT hz.1, hz.2⟩
  refine ⟨hp.aTP.comp Fin.succAbove_right_injective, ?_⟩
  intro i j hij
  by_cases hir : i = r
  · subst i
    exact lZ j hij.symm
  · by_cases hjr : j = r
    · subst j
      intro z hz
      have hh := lZ i hir ⟨hz.2, hz.1⟩
      exact ⟨hh.2, hh.1⟩
    · obtain ⟨a, ha0, ha1⟩ := aqU i hir
      obtain ⟨b, hb0, hb1⟩ := aqU j hjr
      have hab : a ≠ b := by
        intro heq
        apply hij
        apply Fin.castSucc_injective (n + 1)
        apply Fin.succAbove_right_injective (p := k)
        rw [ha0, hb0, heq]
      rw [aCK, aCK]
      change segment ℝ (p (k.succAbove i.castSucc)) (p (k.succAbove i.succ)) ∩
          segment ℝ (p (k.succAbove j.castSucc)) (p (k.succAbove j.succ)) ⊆
        {p (k.succAbove i.castSucc), p (k.succAbove i.succ)} ∩
          {p (k.succAbove j.castSucc), p (k.succAbove j.succ)}
      rw [ha0, ha1, hb0, hb1, ← aCK p a,
        ← aCK p b]
      exact hp.bt3 a b hab
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem aq8.adnU {n : ℕ}
    {p : Polygon E (n + 2)} (hp : aq8 p)
    (hdim : Module.finrank ℝ E = 2) (a b : Fin (n + 2)) (hab : a ≠ b)
    (ha0 : a ≠ 0) (hal : a ≠ Fin.last (n + 1))
    (hb0 : b ≠ 0) (hbl : b ≠ Fin.last (n + 1))
    {k : ℕ} (hk : k + 1 = Nat.dist a.val b.val) (q : Polygon E (k + 2))
    (aeu : ∀ j : Fin (k + 2), q j = anj p
      (if a < b then (a.val : ℝ) + j.val else (a.val : ℝ) - j.val))
    (lZ : Disjoint (openSegment ℝ (p a) (p b)) (aul p))
    (h0 : p 0 ∈ aHy q)
    (hl : p (Fin.last (n + 1)) ∈ aHy q) :
    amq q ∧
      aul q = anj p ''
        Icc (min (a.val : ℝ) (b.val : ℝ)) (max (a.val : ℝ) (b.val : ℝ)) ∧
      q.boundary ℝ = anj p ''
        Icc (min (a.val : ℝ) (b.val : ℝ)) (max (a.val : ℝ) (b.val : ℝ)) ∪
          segment ℝ (p a) (p b) ∧
      anj p '' Ico 0 (min (a.val : ℝ) (b.val : ℝ)) ⊆
        aHy q ∧
      anj p '' Ioc (max (a.val : ℝ) (b.val : ℝ)) (n + 1 : ℕ) ⊆
        aHy q ∧
      aul p ∩ closure (awZ q) = aul q := by
  obtain ⟨k', q', hk', hq', fO, hlast, iUC, _, bFu, _⟩ :=
    hp.nso a b hab
  have hkk : k' = k := by omega
  subst k'
  have heq : q' = q := by
    cases q' with
    | mk v =>
      cases q with
      | mk w =>
        congr 1
        funext j
        exact (iUC j).trans (aeu j).symm
  subst q'
  let l : ℝ := min (a.val : ℝ) (b.val : ℝ)
  let u : ℝ := max (a.val : ℝ) (b.val : ℝ)
  let T := anj p '' Icc l u
  have haR : (a.val : ℝ) < (n + 1 : ℕ) := by
    exact_mod_cast Fin.lt_last_iff_ne_last.mpr hal
  have hbR : (b.val : ℝ) < (n + 1 : ℕ) := by
    exact_mod_cast Fin.lt_last_iff_ne_last.mpr hbl
  have dBJ : 0 < (a.val : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => ha0 (Fin.ext h))
  have iDj : 0 < (b.val : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hb0 (Fin.ext h))
  have nsp : 0 < l := lt_min dBJ iDj
  have huN : u < (n + 1 : ℕ) := max_lt haR hbR
  have hlu : l ≤ u := min_le_max
  have ahM : Icc l u ⊆ Icc (0 : ℝ) (n + 1 : ℕ) := by
    intro t ht
    exact ⟨nsp.le.trans ht.1, ht.2.trans huN.le⟩
  have bfc : T ⊆ aul p := by
    rw [← ggM p]
    exact image_mono ahM
  have eIH : Disjoint (openSegment ℝ (q (Fin.last (k + 1))) (q 0))
      (aul q) := by
    rw [hlast, fO, openSegment_symm, bFu]
    exact lZ.mono_right bfc
  obtain ⟨_, hq, hclosed⟩ := hq'.adnV eIH
  have fq : q.boundary ℝ = T ∪ segment ℝ (p a) (p b) := by
    rw [hclosed, bFu, hlast, fO, segment_symm]
  have hpa : p a ∈ T :=
    ⟨a.val, ⟨min_le_left _ _, le_max_left _ _⟩, bsb p a⟩
  have hpb : p b ∈ T :=
    ⟨b.val, ⟨min_le_right _ _, le_max_right _ _⟩, bsb p b⟩
  have htail (S : Set ℝ) (hS : S ⊆ Icc (0 : ℝ) (n + 1 : ℕ))
      (hnot : ∀ t ∈ S, t ∉ Icc l u) :
      anj p '' S ⊆ (q.boundary ℝ)ᶜ := by
    rintro x ⟨t, ht, rfl⟩ hx
    have htG : anj p t ∈ aul p := by
      rw [← ggM p]
      exact ⟨t, hS ht, rfl⟩
    have htT : anj p t ∉ T := by
      rintro ⟨s, hs, hst⟩
      have heq := hp.dGH (ahM hs) (hS ht) hst
      exact hnot t ht (heq ▸ hs)
    rw [fq] at hx
    rcases hx with hx | hx
    · exact htT hx
    · rw [← insert_endpoints_openSegment] at hx
      rcases hx with ha | hb | hopen
      · exact htT (ha.symm ▸ hpa)
      · exact htT (hb.symm ▸ hpb)
      · exact Set.disjoint_left.mp lZ hopen htG
  have adnW : Ico (0 : ℝ) l ⊆ Icc (0 : ℝ) (n + 1 : ℕ) := by
    intro t ht
    exact ⟨ht.1, ht.2.le.trans (hlu.trans huN.le)⟩
  have adnX : Ioc u (n + 1 : ℕ) ⊆ Icc (0 : ℝ) (n + 1 : ℕ) := by
    intro t ht
    exact ⟨nsp.le.trans (hlu.trans ht.1.le), ht.2⟩
  have ld1 := htail (Ico 0 l) adnW (by
    intro t ht htu
    exact (not_lt_of_ge htu.1) ht.2)
  have ld2 := htail (Ioc u (n + 1 : ℕ)) adnX (by
    intro t ht htu
    exact (not_lt_of_ge htu.2) ht.1)
  have hcont : Qm (anj p) := by
    have h : Qm (fun x : Unit × ℝ => anj p x.2) :=
      f2H (p := fun _ : Unit => p) (fun _ => continuous_const)
    exact h.comp (show Continuous (fun t : ℝ => ((), t)) from
      continuous_const.prodMk continuous_id)
  obtain ⟨hI, hO, _, _, hdis, hcover, _⟩ := hq.cK2 hdim
  have hz : anj p 0 = p 0 := by
    simpa only [Fin.val_zero, Nat.cast_zero] using bsb p 0
  have hN : anj p (n + 1 : ℕ) = p (Fin.last (n + 1)) :=
    bsb p (Fin.last (n + 1))
  have hleft : anj p '' Ico 0 l ⊆ aHy q := by
    apply (isPreconnected_Ico.image _ hcont.continuousOn).subset_right_of_subset_union
      hI hO hdis (by rw [hcover]; exact ld1)
    exact ⟨p 0, ⟨0, ⟨le_rfl, nsp⟩, hz⟩, h0⟩
  have hright : anj p '' Ioc u (n + 1 : ℕ) ⊆
      aHy q := by
    apply (isPreconnected_Ioc.image _ hcont.continuousOn).subset_right_of_subset_union
      hI hO hdis (by rw [hcover]; exact ld2)
    exact ⟨p (Fin.last (n + 1)), ⟨(n + 1 : ℕ), ⟨huN, le_rfl⟩, hN⟩, hl⟩
  refine ⟨hq, bFu, fq, hleft, hright, ?_⟩
  rw [bFu]
  apply subset_antisymm
  · rintro x ⟨hxG, hxI⟩
    rw [← ggM p] at hxG
    obtain ⟨t, ht, rfl⟩ := hxG
    by_cases htl : t < l
    · have hh := hleft ⟨t, ⟨ht.1, htl⟩, rfl⟩
      rw [hq.j6Z hdim] at hh
      exact (hh hxI).elim
    · by_cases htu : u < t
      · have hh := hright ⟨t, ⟨htu, ht.2⟩, rfl⟩
        rw [hq.j6Z hdim] at hh
        exact (hh hxI).elim
      · exact ⟨t, ⟨le_of_not_gt htl, le_of_not_gt htu⟩, rfl⟩
  · intro x hx
    refine ⟨bfc hx, ?_⟩
    rw [hq.frf hdim, fq]
    exact Or.inr (Or.inl hx)
theorem aq8.rU1 {n : ℕ}
    {p : Polygon E (n + 2)} (hp : aq8 p)
    (hdim : Module.finrank ℝ E = 2) (a b : Fin (n + 2)) (hab : a ≠ b)
    (ha0 : a ≠ 0) (hal : a ≠ Fin.last (n + 1))
    (hb0 : b ≠ 0) (hbl : b ≠ Fin.last (n + 1))
    {k : ℕ} (hk : k + 1 = Nat.dist a.val b.val) (q : Polygon E (k + 2))
    (aeu : ∀ j : Fin (k + 2), q j = anj p
      (if a < b then (a.val : ℝ) + j.val else (a.val : ℝ) - j.val))
    (lZ : Disjoint (openSegment ℝ (p a) (p b)) (aul p))
    (h0 : p 0 ∈ aHy q)
    (hl : p (Fin.last (n + 1)) ∈ aHy q) :
    ∃ i : Fin (n + 2), min a.val b.val < i.val ∧ i.val < max a.val b.val ∧
      bde p i ∧
      aBo p i ⊆ closure (awZ q) := by
  obtain ⟨hq, _, _, _, _, kS⟩ := hp.adnU hdim a b hab
    ha0 hal hb0 hbl hk q aeu lZ h0 hl
  have hinc (h : a < b) : a.val + (k + 1) = b.val := by
    rw [Nat.dist_eq_sub_of_le (show a.val ≤ b.val from h.le)] at hk
    omega
  have hdec (h : ¬ a < b) : b.val + (k + 1) = a.val := by
    rw [Nat.dist_eq_sub_of_le_right (show b.val ≤ a.val from le_of_not_gt h)] at hk
    omega
  let f : Fin (k + 2) → Fin (n + 2) := fun j =>
    ⟨if a < b then a.val + j.val else a.val - j.val, by
      split_ifs with h
      · have := hinc h
        omega
      · have := hdec h
        omega⟩
  have hqf (j : Fin (k + 2)) : q j = p (f j) := by
    rw [aeu j, ← bsb p (f j)]
    congr 1
    by_cases h : a < b
    · simp only [f, if_pos h, Nat.cast_add]
    · have hj : j.val ≤ a.val := by have := hdec h; omega
      simp only [f, if_neg h, Nat.cast_sub hj]
  have hinner (j : Fin (k + 2)) (hj0 : j ≠ 0) (hjl : j ≠ Fin.last (k + 1)) :
      min a.val b.val < (f j).val ∧ (f j).val < max a.val b.val ∧
      f j ≠ 0 ∧ f j ≠ Fin.last (n + 1) ∧
      aBo q j = aBo p (f j) ∧
      segment ℝ (q j) (q ((finRotate (k + 2)).symm j)) ∪
          segment ℝ (q j) (q (finRotate (k + 2) j)) =
        segment ℝ (p (f j)) (p ((finRotate (n + 2)).symm (f j))) ∪
          segment ℝ (p (f j)) (p (finRotate (n + 2) (f j))) := by
    have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
    have hjlt : j.val < k + 1 := Fin.lt_last_iff_ne_last.mpr hjl
    have aAb : min a.val b.val < (f j).val ∧ (f j).val < max a.val b.val := by
      by_cases h : a < b
      · have := hinc h
        simp only [f, if_pos h]
        constructor <;> omega
      · have hba : b.val ≤ a.val := le_of_not_gt h
        have := hdec h
        simp only [f, if_neg h, min_eq_right hba, max_eq_left hba]
        constructor <;> omega
    have hi0 : f j ≠ 0 := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_zero] at hv
      omega
    have hil : f j ≠ Fin.last (n + 1) := by
      have ha : a.val < n + 1 := Fin.lt_last_iff_ne_last.mpr hal
      have hb : b.val < n + 1 := Fin.lt_last_iff_ne_last.mpr hbl
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_last] at hv
      have := max_lt ha hb
      omega
    have hjp := coe_finRotate_symm_of_ne_zero hj0
    have hjs := coe_finRotate_of_ne_last hjl
    have hip := coe_finRotate_symm_of_ne_zero hi0
    have his := coe_finRotate_of_ne_last hil
    by_cases h : a < b
    · have hpred : f ((finRotate (k + 2)).symm j) =
          (finRotate (n + 2)).symm (f j) := by
        apply Fin.ext
        rw [hip]
        simp only [f, if_pos h, hjp]
        omega
      have hsucc : f (finRotate (k + 2) j) = finRotate (n + 2) (f j) := by
        apply Fin.ext
        rw [his]
        simp only [f, if_pos h, hjs]
        omega
      refine ⟨aAb.1, aAb.2, hi0, hil, ?_, ?_⟩
      · simp only [aBo, hqf, hpred, hsucc]
      · simp only [hqf, hpred, hsucc]
    · have hpred : f ((finRotate (k + 2)).symm j) = finRotate (n + 2) (f j) := by
        apply Fin.ext
        rw [his]
        simp only [f, if_neg h, hjp]
        have := hdec h
        omega
      have hsucc : f (finRotate (k + 2) j) = (finRotate (n + 2)).symm (f j) := by
        apply Fin.ext
        rw [hip]
        simp only [f, if_neg h, hjs]
        have := hdec h
        omega
      refine ⟨aAb.1, aAb.2, hi0, hil, ?_, ?_⟩
      · simp only [aBo, hqf, hpred, hsucc]
        congr 1
        rw [pair_comm]
      · simp only [hqf, hpred, hsucc]
        exact union_comm _ _
  by_cases abo : 3 < k + 2
  · obtain ⟨j, hjl, hj0, had, hT⟩ :=
      hq.qn2 hdim abo (Fin.last (k + 1))
    rw [finRotate_last] at hj0
    obtain ⟨hlo, hhi, hi0, hil, hTeq, nsq⟩ := hinner j hj0 hjl
    have hT' : aBo p (f j) ⊆ closure (awZ q) := hTeq ▸ hT
    refine ⟨f j, hlo, hhi, ⟨hi0, hil, ?_⟩, hT'⟩
    apply subset_antisymm _ (e6A p _ hi0 hil)
    rintro x ⟨hxT, hxG⟩
    have cVE : x ∈ aul q := kS ▸ ⟨hxG, hT' hxT⟩
    obtain ⟨e, he⟩ := mem_iUnion.mp cVE
    have hxq : x ∈ aBo q j ∩ q.boundary ℝ :=
      ⟨hTeq.symm ▸ hxT, bGN q e.castSucc he⟩
    rw [had, nsq] at hxq
    exact hxq
  · have djw : k = 1 := by have := hq.three_le; omega
    subst k
    obtain ⟨hlo, hhi, hi0, hil, hTeq, nsq⟩ :=
      hinner (1 : Fin 3) (by decide) (by decide)
    have hpred : (finRotate 3).symm (1 : Fin 3) = 0 := by decide
    have hsucc : finRotate 3 (1 : Fin 3) = 2 := by decide
    have hrange : range q = {q 1, q 0, q 2} := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        fin_cases j <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
    have hqt : aBo q (1 : Fin 3) = closure (awZ q) := by
      rw [hq.msv hdim, hrange]
      simp only [aBo, hpred, hsucc]
    have cYQ : aul q =
        segment ℝ (q 1) (q ((finRotate 3).symm 1)) ∪
          segment ℝ (q 1) (q (finRotate 3 1)) := by
      rw [hpred, hsucc]
      apply subset_antisymm
      · rintro x hx
        obtain ⟨e, he⟩ := mem_iUnion.mp hx
        fin_cases e
        · left
          rw [aCK] at he
          exact (segment_symm ℝ (q 0) (q 1)) ▸ he
        · right
          rw [aCK] at he
          exact he
      · rintro x (hx | hx)
        · apply b30 q (0 : Fin 2)
          rw [aCK, segment_symm]
          exact hx
        · apply b30 q (1 : Fin 2)
          rw [aCK]
          exact hx
    have hTi : aBo p (f 1) = closure (awZ q) :=
      hTeq.symm.trans hqt
    refine ⟨f 1, hlo, hhi, ⟨hi0, hil, ?_⟩, hTi.le⟩
    rw [hTi, inter_comm, kS, cYQ, nsq]
end PoincareMT.M25.abJ
end
section
set_option autoImplicit true
open Poincare.Manifold.kG.Plane
local macro "hr.opposite_local_rays_regions" : term =>
  `($(Lean.mkIdent `PoincareMT.M25.abJ.amq.opposite_local_rays_regions) $(Lean.mkIdent `hr))
set_option autoImplicit false
open Set
namespace PoincareMT.M25.abJ
def aEI {n m : ℕ} (c : Fin m ↪ Fin (n + 2))
    (σ : Fin m ≃ Fin m) (j : Fin (m + 1)) : Set ℝ :=
  (if hj : 0 < j.val then Ioi ((c (σ ⟨j.val - 1, by omega⟩)).val : ℝ) else Ici 0) ∩
  (if hj : j.val < m then Iio ((c (σ ⟨j.val, hj⟩)).val : ℝ) else Iic (n + 1 : ℕ))
private theorem nsx {n m : ℕ}
    (c : Fin m ↪ Fin (n + 2)) :
    ∃ σ : Fin m ≃ Fin m, StrictMono (fun j => (c (σ j)).val) := by
  classical
  let U : Finset (Fin (n + 2)) := Finset.univ.image c
  have hcard : U.card = m := by
    simp only [U, Finset.card_image_of_injective _ c.injective,
      Finset.card_univ, Fintype.card_fin]
  let f : Fin m → U := fun i => ⟨c i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact c.injective (congrArg Subtype.val hij)
    · intro x
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩
  let e : Fin m ≃ U := Equiv.ofBijective f hf
  let σ := (U.orderIsoOfFin hcard).toEquiv.trans e.symm
  have heq (j : Fin m) : c (σ j) = U.orderEmbOfFin hcard j := by
    change (e (e.symm (U.orderIsoOfFin hcard j))).val = _
    rw [e.apply_symm_apply]
    rfl
  refine ⟨σ, ?_⟩
  intro i j hij
  change (c (σ i)).val < (c (σ j)).val
  rw [heq, heq]
  exact (U.orderEmbOfFin hcard).strictMono hij
private theorem kye {n m : ℕ} (hm : 0 < m)
    (c : Fin m ↪ Fin (n + 2)) (σ : Fin m ≃ Fin m)
    (hσ : StrictMono (fun j => (c (σ j)).val))
    (hint : ∀ i, 0 < (c i).val ∧ (c i).val < n + 1) :
    (∀ j : Fin (m + 1), (aEI c σ j).Nonempty ∧
      IsPreconnected (aEI c σ j) ∧
      aEI c σ j ⊆ Icc (0 : ℝ) (n + 1 : ℕ) ∧
      ∀ t ∈ aEI c σ j, ∀ i : Fin m, t ≠ ((c i).val : ℝ)) ∧
    (0 : ℝ) ∈ aEI c σ 0 ∧
    ((n + 1 : ℕ) : ℝ) ∈ aEI c σ (Fin.last m) ∧
    (∀ j : Fin m, ∀ u ∈ Ioo (0 : ℝ) 1,
      (c (σ j)).val - u ∈ aEI c σ j.castSucc ∧
      (c (σ j)).val + u ∈ aEI c σ j.succ) := by
  let T : Fin m → ℝ := fun j => (c (σ j)).val
  have hT (j : Fin m) : 0 < T j ∧ T j < (n + 1 : ℕ) := by
    dsimp only [T]
    exact_mod_cast hint (σ j)
  have ccm : StrictMono T := by
    intro i j hij
    dsimp only [T]
    exact_mod_cast hσ hij
  have hstep {i j : Fin m} (hij : i < j) : T i + 1 ≤ T j := by
    dsimp only [T]
    exact_mod_cast (show (c (σ i)).val + 1 ≤ (c (σ j)).val from hσ hij)
  have fO : (0 : ℝ) ∈ aEI c σ 0 := by
    simpa [aEI, hm, T] using (hT ⟨0, hm⟩).1
  have hlast : ((n + 1 : ℕ) : ℝ) ∈ aEI c σ (Fin.last m) := by
    simpa only [aEI, Fin.val_last, dif_pos hm, lt_self_iff_false,
      dite_false, mem_inter_iff, mem_Ioi, mem_Iic, le_refl, and_true] using
      (hT ⟨m - 1, by omega⟩).2
  have bE4 (j : Fin m) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      T j - u ∈ aEI c σ j.castSucc ∧
      T j + u ∈ aEI c σ j.succ := by
    constructor
    · simp only [aEI, Fin.val_castSucc, dif_pos j.isLt]
      change T j - u ∈ (if hj : 0 < j.val then
        Ioi (T ⟨j.val - 1, by omega⟩) else Ici 0) ∩ Iio (T j)
      refine ⟨?_, by change T j - u < T j; linarith [hu.1]⟩
      by_cases hj : 0 < j.val
      · rw [dif_pos hj]
        have := hstep (i := ⟨j.val - 1, by omega⟩) (j := j)
          (by change j.val - 1 < j.val; omega)
        change T ⟨j.val - 1, by omega⟩ < T j - u
        linarith [hu.2]
      · rw [dif_neg hj]
        have hjT : (1 : ℝ) ≤ T j := by
          dsimp only [T]
          exact_mod_cast (hint (σ j)).1
        change 0 ≤ T j - u
        linarith [hu.2]
    · change T j + u ∈ Ioi (T j) ∩ (if hj : j.val + 1 < m then
        Iio (T ⟨j.val + 1, hj⟩) else Iic (n + 1 : ℕ))
      refine ⟨by change T j < T j + u; linarith [hu.1], ?_⟩
      by_cases hj : j.val + 1 < m
      · rw [dif_pos hj]
        have := hstep (i := j) (j := ⟨j.val + 1, hj⟩)
          (by change j.val < j.val + 1; omega)
        change T j + u < T ⟨j.val + 1, hj⟩
        linarith [hu.2]
      · rw [dif_neg hj]
        have hjT : T j + 1 ≤ (n + 1 : ℕ) := by
          dsimp only [T]
          exact_mod_cast (show (c (σ j)).val + 1 ≤ n + 1 from (hint (σ j)).2)
        change T j + u ≤ (n + 1 : ℕ)
        linarith [hu.2]
  refine ⟨?_, fO, hlast, bE4⟩
  intro j
  have hne : (aEI c σ j).Nonempty := by
    by_cases hj0 : j.val = 0
    · have heq : j = 0 := Fin.ext hj0
      exact ⟨0, heq.symm ▸ fO⟩
    · by_cases hjm : j.val = m
      · have heq : j = Fin.last m := Fin.ext hjm
        exact ⟨(n + 1 : ℕ), heq.symm ▸ hlast⟩
      · have hj : j.val < m := by omega
        have hjpos : 0 < j.val := by omega
        let a : Fin m := ⟨j.val - 1, by omega⟩
        let b : Fin m := ⟨j.val, hj⟩
        have hab : T a < T b := ccm (by change j.val - 1 < j.val; omega)
        refine ⟨(T a + T b) / 2, ?_⟩
        simp only [aEI, dif_pos hjpos, dif_pos hj, mem_inter_iff,
          mem_Ioi, mem_Iio]
        change T a < (T a + T b) / 2 ∧ (T a + T b) / 2 < T b
        constructor <;> linarith
  have hpre : IsPreconnected (aEI c σ j) := by
    unfold aEI
    split_ifs
    · exact isPreconnected_Ioo
    · exact isPreconnected_Ioc
    · exact isPreconnected_Ico
    · exact isPreconnected_Icc
  have hbound : aEI c σ j ⊆ Icc (0 : ℝ) (n + 1 : ℕ) := by
    intro x hx
    unfold aEI at hx
    constructor
    · by_cases hj : 0 < j.val
      · rw [dif_pos hj] at hx
        exact (hT _).1.le.trans hx.1.le
      · rw [dif_neg hj] at hx
        exact hx.1
    · by_cases hj : j.val < m
      · rw [dif_pos hj] at hx
        exact hx.2.le.trans (hT _).2.le
      · rw [dif_neg hj] at hx
        exact hx.2
  refine ⟨hne, hpre, hbound, ?_⟩
  intro x hx i hxi
  have dac : x = T (σ.symm i) := by simpa only [T, Equiv.apply_symm_apply] using hxi
  unfold aEI at hx
  by_cases hi : (σ.symm i).val < j.val
  · have hj : 0 < j.val := by omega
    rw [dif_pos hj] at hx
    have hle : T (σ.symm i) ≤ T ⟨j.val - 1, by omega⟩ :=
      ccm.monotone                              (by change (σ.symm i).val ≤ j.val - 1; omega)
    exact (not_lt_of_ge hle) (dac ▸ hx.1)
  · have hj : j.val < m := by have := (σ.symm i).isLt; omega
    rw [dif_pos hj] at hx
    have hle : T ⟨j.val, hj⟩ ≤ T (σ.symm i) :=
      ccm.monotone (by change j.val ≤ (σ.symm i).val; omega)
    exact (not_lt_of_ge hle) (dac ▸ hx.2)
variable {E : Type*} [Qb E] [Qe ℝ E]
private theorem i7k {n : ℕ} (p : Polygon E (n + 2))
    (k : Fin (n + 2)) (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    anj p ((k.val : ℝ) - u) =
        AffineMap.lineMap (p k) (p ((finRotate (n + 2)).symm k)) u ∧
    anj p ((k.val : ℝ) + u) =
        AffineMap.lineMap (p k) (p (finRotate (n + 2) k)) u := by
  obtain ⟨i, j, hik, hjk, hip, hjs, _⟩ := b8o k hk0 hkl
  have u6 (a : Fin (n + 1)) {t : ℝ}
      (ht : t ∈ Icc (a.val : ℝ) ((a.val : ℝ) + 1)) :
      anj p t = AffineMap.lineMap (p a.castSucc) (p a.succ)
        (t - a.val) := by
    have ha : aFV (n + 2) (a.val : ℤ) = a.castSucc :=
      cKO a.castSucc
    have hnext : finRotate (n + 2) a.castSucc = a.succ := finRotate_of_lt a.isLt
    simpa only [ha, Int.cast_natCast, Polygon.edgePath, hnext] using
      drT p (a.val : ℤ) (by simpa only [Int.cast_natCast] using ht)
  have hi : (k.val : ℝ) = (i.val : ℝ) + 1 := by
    have hv := congrArg Fin.val hik
    simp only [Fin.val_succ] at hv
    exact_mod_cast hv.symm
  have hj : (k.val : ℝ) = (j.val : ℝ) := by
    exact_mod_cast (congrArg Fin.val hjk).symm
  constructor
  · rw [u6 i (by rw [hi]; constructor <;> linarith [hu.1, hu.2]), hik, hip]
    rw [show (k.val : ℝ) - u - i.val = 1 - u by rw [hi]; ring,
      AffineMap.lineMap_apply_one_sub]
  · rw [u6 j (by rw [hj]; constructor <;> linarith [hu.1, hu.2]), hjk, hjs]
    congr 1
    rw [hj]
    ring
variable [FiniteDimensional ℝ E]
theorem aq8.adoa {n m : ℕ}
    {p : Polygon E (n + 2)} {r : Polygon E m}
    (hp : aq8 p) (hr : amq r)
    (hdim : Module.finrank ℝ E = 2) (c : Fin m ↪ Fin (n + 2))
    (hc : ∀ i, r i = p (c i))
    (hint : ∀ i, c i ≠ 0 ∧ c i ≠ Fin.last (n + 1))
    (kS : r.boundary ℝ ∩ aul p = range r)
    (fO : p 0 ∈ aHy r)
    (hlast : p (Fin.last (n + 1)) ∈ aHy r)
    (mD : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∃ W A B : Set E,
      IsOpen W ∧ r i ∈ W ∧ IsPreconnected A ∧ IsPreconnected B ∧
      A ∪ B = W \ r.boundary ℝ ∧
      (∀ u ∈ Ioo 0 ε, AffineMap.lineMap (r i)
        (p ((finRotate (n + 2)).symm (c i))) u ∈ A) ∧
      (∀ u ∈ Ioo 0 ε, AffineMap.lineMap (r i)
        (p (finRotate (n + 2) (c i))) u ∈ B)) :
    ∃ σ : Fin m ≃ Fin m,
      StrictMono (fun j => (c (σ j)).val) ∧ Even m ∧ 4 ≤ m ∧
      (∀ t ∈ Icc (0 : ℝ) (n + 1 : ℕ), anj p t ∈ r.boundary ℝ ↔
        ∃ i : Fin m, t = ((c i).val : ℝ)) ∧
      (∀ i, 0 < (c i).val ∧ (c i).val < n + 1) ∧
      (∀ i j : Fin m, i < j → (c (σ i)).val + 1 ≤ (c (σ j)).val) ∧
      (∀ j : Fin (m + 1), (aEI c σ j).Nonempty ∧
        IsPreconnected (aEI c σ j) ∧
        aEI c σ j ⊆ Icc (0 : ℝ) (n + 1 : ℕ) ∧
        (∀ t ∈ aEI c σ j, ∀ i : Fin m, t ≠ ((c i).val : ℝ)) ∧
        (Even j.val → anj p '' aEI c σ j ⊆
          aHy r) ∧
        (¬ Even j.val → anj p '' aEI c σ j ⊆
          awZ r)) ∧
      (0 : ℝ) ∈ aEI c σ 0 ∧
      ((n + 1 : ℕ) : ℝ) ∈ aEI c σ (Fin.last m) ∧
      (∀ j : Fin m, ∀ u ∈ Ioo (0 : ℝ) 1,
        (c (σ j)).val - u ∈ aEI c σ j.castSucc ∧
        (c (σ j)).val + u ∈ aEI c σ j.succ) := by
  have hm3 := hr.three_le
  have hm : 0 < m := by omega
  have hindex (i : Fin (n + 2)) : (i.val : ℝ) ∈ Icc (0 : ℝ) (n + 1 : ℕ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast (show i.val ≤ n + 1 from by omega)⟩
  have g1v (i : Fin m) : 0 < (c i).val ∧ (c i).val < n + 1 := by
    refine ⟨Nat.pos_of_ne_zero (fun h => (hint i).1 (Fin.ext h)), ?_⟩
    exact Fin.lt_last_iff_ne_last.mpr (hint i).2
  have avE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (n + 1 : ℕ)) :
      anj p t ∈ r.boundary ℝ ↔
        ∃ i : Fin m, t = ((c i).val : ℝ) := by
    constructor
    · intro htr
      have htp : anj p t ∈ aul p :=
        ggM p ▸ ⟨t, ht, rfl⟩
      obtain ⟨i, hi⟩ := (show anj p t ∈ range r from
        kS ▸ ⟨htr, htp⟩)
      exact ⟨i, hp.dGH ht (hindex (c i))
        (hi.symm.trans ((hc i).trans (bsb p (c i)).symm))⟩
    · rintro ⟨i, rfl⟩
      rw [bsb, ← hc i]
      exact cDn r i
  obtain ⟨σ, hσ⟩ := nsx c
  obtain ⟨hg, hg0, hgm, bE4⟩ := kye hm c σ hσ g1v
  have hΓ : Qm (anj p) := by
    exact (f2H (p := fun _ : Unit => p)
      (fun _ => continuous_const)).comp
      ((continuous_const : Qm (fun _ : ℝ => ())).prodMk continuous_id)
  obtain ⟨hI, hO, _, _, hdis, hcover, _⟩ := hr.cK2 hdim
  have rU7 (j : Fin (m + 1)) :
      anj p '' aEI c σ j ⊆
        awZ r ∪ aHy r := by
    rw [hcover]
    rintro _ ⟨t, ht, rfl⟩ htr
    obtain ⟨i, hi⟩ := (avE t ((hg j).2.2.1 ht)).mp htr
    exact (hg j).2.2.2 t ht i hi
  have adob (j : Fin (m + 1)) {x : E}
      (hx : x ∈ anj p '' aEI c σ j)
      (hxI : x ∈ awZ r) :
      anj p '' aEI c σ j ⊆ awZ r :=
    ((hg j).2.1.image _ hΓ.continuousOn).subset_left_of_subset_union
      hI hO hdis (rU7 j) ⟨x, hx, hxI⟩
  have rU8 (j : Fin (m + 1)) {x : E}
      (hx : x ∈ anj p '' aEI c σ j)
      (xQ : x ∈ aHy r) :
      anj p '' aEI c σ j ⊆ aHy r :=
    ((hg j).2.1.image _ hΓ.continuousOn).subset_right_of_subset_union
      hI hO hdis (rU7 j) ⟨x, hx, xQ⟩
  have hΓ0 : anj p 0 = p 0 := by
    simpa only [Fin.val_zero, Nat.cast_zero] using bsb p 0
  have hΓN : anj p (n + 1 : ℕ) = p (Fin.last (n + 1)) := by
    simpa only [Fin.val_last] using bsb p (Fin.last (n + 1))
  have hstart : anj p '' aEI c σ 0 ⊆
      aHy r := rU8 0 ⟨0, hg0, rfl⟩ (hΓ0.symm ▸ fO)
  have adod (j : Fin m) :
      (anj p '' aEI c σ j.castSucc ⊆ aHy r →
        anj p '' aEI c σ j.succ ⊆ awZ r) ∧
      (anj p '' aEI c σ j.castSucc ⊆ awZ r →
        anj p '' aEI c σ j.succ ⊆ aHy r) := by
    obtain ⟨ε, hε, W, A, B, hW, hqW, hA, hB, hlocal, hleft, hright⟩ := mD (σ j)
    have adoe := hr.opposite_local_rays_regions hdim (r (σ j))
      (p ((finRotate (n + 2)).symm (c (σ j)))) (p (finRotate (n + 2) (c (σ j))))
      ε W A B (cDn r (σ j)) hε hW hqW hA hB hlocal hleft hright
    let u := min ε 1 / 2
    have hu0 : 0 < u := div_pos (lt_min hε zero_lt_one) (by norm_num)
    have huε : u < ε := by
      have := min_le_left ε (1 : ℝ)
      dsimp only [u] at hu0 ⊢
      linarith
    have hu1 : u < 1 := by
      have := min_le_right ε (1 : ℝ)
      dsimp only [u] at hu0 ⊢
      linarith
    have ae5 := i7k p (c (σ j)) (hint (σ j)).1
      (hint (σ j)).2 ⟨hu0.le, hu1.le⟩
    rw [← hc (σ j)] at ae5
    have hL : anj p ((c (σ j)).val - u) ∈
        anj p '' aEI c σ j.castSucc :=
      ⟨(c (σ j)).val - u, (bE4 j u ⟨hu0, hu1⟩).1, rfl⟩
    have hR : anj p ((c (σ j)).val + u) ∈
        anj p '' aEI c σ j.succ :=
      ⟨(c (σ j)).val + u, (bE4 j u ⟨hu0, hu1⟩).2, rfl⟩
    have aMn :
        (anj p ((c (σ j)).val - u) ∈ awZ r ∧
          anj p ((c (σ j)).val + u) ∈ aHy r) ∨
        (anj p ((c (σ j)).val - u) ∈ aHy r ∧
          anj p ((c (σ j)).val + u) ∈ awZ r) := by
      rw [ae5.1, ae5.2]
      rcases adoe with hi | ho
      · exact Or.inl ⟨hi.1 u ⟨hu0, huε⟩, hi.2 u ⟨hu0, huε⟩⟩
      · exact Or.inr ⟨ho.1 u ⟨hu0, huε⟩, ho.2 u ⟨hu0, huε⟩⟩
    rcases aMn with hreg | hreg
    · exact ⟨fun hh => (Set.disjoint_left.mp hdis hreg.1 (hh hL)).elim,
        fun _ => rU8 j.succ hR hreg.2⟩
    · exact ⟨fun _ => adob j.succ hR hreg.2,
        fun hh => (Set.disjoint_left.mp hdis (hh hL) hreg.1).elim⟩
  have ae0 : ∀ a : ℕ, ∀ ha : a ≤ m,
      (Even a → anj p '' aEI c σ ⟨a, by omega⟩ ⊆
        aHy r) ∧
      (¬ Even a → anj p '' aEI c σ ⟨a, by omega⟩ ⊆
        awZ r) := by
    intro a
    induction a with
    | zero =>
        intro ha
        exact ⟨fun _ => hstart, fun hh => (hh ⟨0, rfl⟩).elim⟩
    | succ a ih =>
        intro ha
        have ham : a < m := by omega
        have aeH := ih (by omega)
        have hnext := adod ⟨a, ham⟩
        constructor
        · intro he
          exact hnext.2 (aeH.2 (Nat.even_add_one.mp he))
        · intro hne
          have he : Even a := by
            by_contra hh
            exact hne (Nat.even_add_one.mpr hh)
          exact hnext.1 (aeH.1 he)
  have heven : Even m := by
    by_contra hodd
    exact Set.disjoint_left.mp hdis
      ((ae0 m le_rfl).2 hodd ⟨(n + 1 : ℕ), hgm, rfl⟩) (hΓN.symm ▸ hlast)
  have aCV : 4 ≤ m := by
    have := Nat.even_iff.mp heven
    omega
  refine ⟨σ, hσ, heven, aCV, avE, g1v, ?_, ?_, hg0, hgm, bE4⟩
  · intro i j hij
    exact hσ hij
  · intro j
    exact ⟨(hg j).1, (hg j).2.1, (hg j).2.2.1, (hg j).2.2.2,
      (ae0 j.val (by omega)).1, (ae0 j.val (by omega)).2⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Filter
open scoped Topology
namespace PoincareMT.M25.abJ
variable {E Z : Type*} [Qb E] [Qe ℝ E]
  [Qd Z] {n : ℕ} {p : Z → Polygon E (n + 2)} {z0 : Z}
theorem aq8.rUC
    (hp : aq8 (p z0)) (k : Fin (n + 2))
    (had : bde (p z0) k)
    (hc : ∀ i, ContinuousAt (fun z => p z i) z0) :
    ∀ᶠ z in 𝓝 z0, bde (p z) k := by
  classical
  let a := (finRotate (n + 2)).symm k
  let b := finRotate (n + 2) k
  let arms (z : Z) := segment ℝ (p z k) (p z a) ∪ segment ℝ (p z k) (p z b)
  obtain ⟨i, j, hik, hjk, hip, hjs, _⟩ :=
    b8o k had.1 had.2.1
  have ha : i.castSucc = a := hip
  have hb : j.succ = b := hjs
  have hav : a.val + 1 = k.val := by rw [← ha, ← hik]; rfl
  have hbv : b.val = k.val + 1 := by rw [← hb, ← hjk]; rfl
  have hak : a ≠ k := by intro h; have hh := congrArg Fin.val h; omega
  have hbk : b ≠ k := by intro h; have hh := congrArg Fin.val h; omega
  have hab : a ≠ b := by intro h; have hh := congrArg Fin.val h; omega
  have ado4 : p z0 a ∉ segment ℝ (p z0 k) (p z0 b) := by
    intro h
    have he : p z0 a ∈ (p z0).edgeSet ℝ j.castSucc := by
      rw [aCK, hjk, hb]
      exact h
    have hh := (hp.aVV a j).mp he
    rw [hjk, hb] at hh
    exact hh.elim hak hab
  have ado5 : p z0 b ∉ segment ℝ (p z0 k) (p z0 a) := by
    intro h
    have he : p z0 b ∈ (p z0).edgeSet ℝ i.castSucc := by
      rw [aCK, ha, hik, segment_symm]
      exact h
    have hh := (hp.aVV b i).mp he
    rw [ha, hik] at hh
    exact hh.elim (Ne.symm hab) hbk
  have aph (s t o : Fin (n + 2))
      (horder : (s = a ∧ t = b) ∨ (s = b ∧ t = a)) (hso : s ≠ o)
      (kS : aBo (p z0) k ∩
        segment ℝ (p z0 s) (p z0 o) ⊆ {p z0 s}) :
      ∀ᶠ z in 𝓝 z0, aBo (p z) k ∩
        segment ℝ (p z s) (p z o) ⊆ arms z := by
    have htri (z : Z) : convexHull ℝ {p z s, p z k, p z t} =
        aBo (p z) k := by
      change convexHull ℝ {p z s, p z k, p z t} = convexHull ℝ {p z k, p z a, p z b}
      congr 1
      rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        ext x <;> simp only [mem_insert_iff, mem_singleton_iff] <;> tauto
    have hpoint : p z0 s ∉ segment ℝ (p z0 k) (p z0 t) := by
      rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ado4
      · exact ado5
    have hh := adnk
      (hc s) (hc k) (hc t) (hc o) hpoint
      (fun h => hso (hp.aTP h)) (by rw [htri]; exact kS)
    filter_upwards [hh] with z hz
    intro x hx
    have hxs : x = p z s := hz (by rw [htri]; exact hx)
    rw [hxs]
    rcases horder with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl (right_mem_segment ℝ _ _)
    · exact Or.inr (right_mem_segment ℝ _ _)
  have ae3 (l : Fin (n + 1)) :
      ∀ᶠ z in 𝓝 z0, aBo (p z) k ∩
        (p z).edgeSet ℝ l.castSucc ⊆ arms z := by
    by_cases hlk : l.castSucc = k
    · have hlj : l = j := by
        have hh := congrArg Fin.val (hlk.trans hjk.symm)
        exact Fin.ext hh
      filter_upwards [] with z
      intro x hx
      apply Or.inr
      have hh := hx.2
      rw [hlj, aCK, hjk, hb] at hh
      exact hh
    by_cases hls : l.succ = k
    · have hli : l = i := by
        apply Fin.ext
        have hh := congrArg Fin.val (hls.trans hik.symm)
        simpa only [Fin.val_succ, Nat.add_right_cancel_iff] using hh
      filter_upwards [] with z
      intro x hx
      apply Or.inl
      have hh := hx.2
      rw [hli, aCK, ha, hik, segment_symm] at hh
      exact hh
    have kS := hp.ee0 k had l hlk hls
    change aBo (p z0) k ∩ (p z0).edgeSet ℝ l.castSucc ⊆
      {p z0 a, p z0 b} ∩ {p z0 l.castSucc, p z0 l.succ} at kS
    have rP : l.castSucc ≠ l.succ := by
      intro h
      have hh := congrArg Fin.val h
      change l.val = l.val + 1 at hh
      omega
    have ado6 : ¬ (l.castSucc = a ∧ l.succ = b) := by
      rintro ⟨hu, hv⟩
      have huu := congrArg Fin.val hu
      have hvv := congrArg Fin.val hv
      change l.val = a.val at huu
      change l.val + 1 = b.val at hvv
      omega
    have ado7 : ¬ (l.castSucc = b ∧ l.succ = a) := by
      rintro ⟨hu, hv⟩
      have huu := congrArg Fin.val hu
      have hvv := congrArg Fin.val hv
      change l.val = b.val at huu
      change l.val + 1 = a.val at hvv
      omega
    by_cases hua : l.castSucc = a
    · have hvb : l.succ ≠ b := fun h => ado6 ⟨hua, h⟩
      have hh := aph a b l.succ (Or.inl ⟨rfl, rfl⟩)
        (fun h => rP (hua.trans h)) (by
          intro x hx
          have hh := kS ⟨hx.1, by
            rw [aCK, hua]
            exact hx.2⟩
          rcases hh.1 with hxa | hxb
          · exact hxa
          · rcases hh.2 with hxu | hxv
            · exact hxu.trans (congrArg (p z0) hua)
            · exact (hvb (hp.aTP (hxv.symm.trans hxb))).elim)
      filter_upwards [hh] with z hz
      rw [aCK, hua]
      exact hz
    by_cases hva : l.succ = a
    · have hub : l.castSucc ≠ b := fun h => ado7 ⟨h, hva⟩
      have hh := aph a b l.castSucc (Or.inl ⟨rfl, rfl⟩)
        (fun h => rP (hva.trans h).symm) (by
          intro x hx
          have hh := kS ⟨hx.1, by
            rw [aCK, hva, segment_symm]
            exact hx.2⟩
          rcases hh.1 with hxa | hxb
          · exact hxa
          · rcases hh.2 with hxu | hxv
            · exact (hub (hp.aTP (hxu.symm.trans hxb))).elim
            · exact hxv.trans (congrArg (p z0) hva))
      filter_upwards [hh] with z hz
      rw [aCK, hva, segment_symm]
      exact hz
    by_cases hub : l.castSucc = b
    · have hh := aph b a l.succ (Or.inr ⟨rfl, rfl⟩)
        (fun h => rP (hub.trans h)) (by
          intro x hx
          have hh := kS ⟨hx.1, by
            rw [aCK, hub]
            exact hx.2⟩
          rcases hh.1 with hxa | hxb
          · rcases hh.2 with hxu | hxv
            · exact hxu.trans (congrArg (p z0) hub)
            · exact (hva (hp.aTP (hxv.symm.trans hxa))).elim
          · exact hxb)
      filter_upwards [hh] with z hz
      rw [aCK, hub]
      exact hz
    by_cases hvb : l.succ = b
    · have hh := aph b a l.castSucc (Or.inr ⟨rfl, rfl⟩)
        (fun h => rP (hvb.trans h).symm) (by
          intro x hx
          have hh := kS ⟨hx.1, by
            rw [aCK, hvb, segment_symm]
            exact hx.2⟩
          rcases hh.1 with hxa | hxb
          · rcases hh.2 with hxu | hxv
            · exact (hua (hp.aTP (hxu.symm.trans hxa))).elim
            · exact hxv.trans (congrArg (p z0) hvb)
          · exact hxb)
      filter_upwards [hh] with z hz
      rw [aCK, hvb, segment_symm]
      exact hz
    have hdis : Disjoint (aBo (p z0) k)
        (segment ℝ (p z0 l.castSucc) (p z0 l.succ)) := by
      apply Set.disjoint_left.mpr
      intro x hxT hxS
      have hh := kS ⟨hxT, by rw [aCK]; exact hxS⟩
      rcases hh.1 with hxa | hxb <;> rcases hh.2 with hxu | hxv
      · exact hua (hp.aTP (hxu.symm.trans hxa))
      · exact hva (hp.aTP (hxv.symm.trans hxa))
      · exact hub (hp.aTP (hxu.symm.trans hxb))
      · exact hvb (hp.aTP (hxv.symm.trans hxb))
    have hh := adni
      (hc k) (hc a) (hc b) (hc l.castSucc) (hc l.succ) hdis
    filter_upwards [hh] with z hz
    intro x hx
    exact (Set.disjoint_left.mp hz hx.1
      (by simpa only [aCK] using hx.2)).elim
  filter_upwards [Filter.eventually_all.mpr ae3] with z hz
  refine ⟨had.1, had.2.1, subset_antisymm ?_
    (e6A (p z) k had.1 had.2.1)⟩
  intro x hx
  obtain ⟨l, hl⟩ := mem_iUnion.mp hx.2
  exact hz l ⟨hx.1, hl⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem aq8.rVp {n k : ℕ}
    {p : Polygon E (n + 2)} (hp : aq8 p) (hk : 2 ≤ k)
    (c : Fin (k + 1) ↪ Fin (n + 2))
    (hint : ∀ i, c i ≠ 0 ∧ c i ≠ Fin.last (n + 1))
    (hadj : c (Fin.last k) = (finRotate (n + 2)).symm (c 0) ∨
      c (Fin.last k) = finRotate (n + 2) (c 0))
    (diy : (if c (Fin.last k) = (finRotate (n + 2)).symm (c 0)
      then finRotate (n + 2) (c 0) else (finRotate (n + 2)).symm (c 0)) ∉ range c)
    (cdN : ∀ j : Fin k,
      Disjoint (openSegment ℝ (p (c j.castSucc)) (p (c j.succ))) (aul p))
    (hinc : ∀ i j : Fin k, i ≠ j →
      segment ℝ (p (c i.castSucc)) (p (c i.succ)) ∩
          segment ℝ (p (c j.castSucc)) (p (c j.succ)) =
        {p (c i.castSucc), p (c i.succ)} ∩ {p (c j.castSucc), p (c j.succ)}) :
    let r : Polygon E (k + 1) := ⟨fun i => p (c i)⟩
    let σ := segment ℝ (p (c (Fin.last k))) (p (c 0))
    amq r ∧
      (∀ j : Fin k, r.edgeSet ℝ j.castSucc =
        segment ℝ (p (c j.castSucc)) (p (c j.succ))) ∧
      r.edgeSet ℝ (Fin.last k) = σ ∧
      r.boundary ℝ = (⋃ j : Fin k, segment ℝ (p (c j.castSucc)) (p (c j.succ))) ∪ σ ∧
      r.boundary ℝ ∩ aul p = range r ∪ σ ∧
      p (if c (Fin.last k) = (finRotate (n + 2)).symm (c 0)
        then finRotate (n + 2) (c 0) else (finRotate (n + 2)).symm (c 0)) ∉
          r.boundary ℝ := by
  classical
  let r : Polygon E (k + 1) := ⟨fun i => p (c i)⟩
  let u := c 0
  let v := c (Fin.last k)
  let w := if v = (finRotate (n + 2)).symm u
    then finRotate (n + 2) u else (finRotate (n + 2)).symm u
  let σ := segment ℝ (p v) (p u)
  have hr (i : Fin (k + 1)) : r i = p (c i) := rfl
  have hnext (j : Fin k) : finRotate (k + 1) j.castSucc = j.succ :=
    finRotate_of_lt j.isLt
  have u6 (j : Fin k) : r.edgeSet ℝ j.castSucc =
      segment ℝ (p (c j.castSucc)) (p (c j.succ)) := by
    rw [aRu, hnext, hr, hr]
  have hlast : r.edgeSet ℝ (Fin.last k) = σ := by
    rw [aRu, finRotate_last]
  have ado0 : ∃ e : Fin (n + 1), σ = p.edgeSet ℝ e.castSucc ∧
      ((e.castSucc = u ∧ e.succ = v) ∨ (e.castSucc = v ∧ e.succ = u)) := by
    obtain ⟨a, b, hau, hbu, hap, hbs, _⟩ :=
      b8o u (hint 0).1 (hint 0).2
    rcases hadj with h | h
    · change v = (finRotate (n + 2)).symm u at h
      refine ⟨a, ?_, Or.inr ⟨hap.trans h.symm, hau⟩⟩
      change segment ℝ (p v) (p u) = _
      rw [aCK, hap, hau, ← h]
    · change v = finRotate (n + 2) u at h
      refine ⟨b, ?_, Or.inl ⟨hbu, hbs.trans h.symm⟩⟩
      change segment ℝ (p v) (p u) = _
      rw [aCK, hbu, hbs, ← h]
      exact segment_symm ℝ _ _
  obtain ⟨e, jmV, he⟩ := ado0
  have hσG : σ ⊆ aul p := by
    rw [jmV]
    exact b30 p e
  have rVr (i : Fin (n + 2)) (hi : p i ∈ σ) : i = u ∨ i = v := by
    rw [jmV] at hi
    have hh := (hp.aVV i e).mp hi
    rcases he with ⟨he0, he1⟩ | ⟨he0, he1⟩
    · simpa only [he0, he1] using hh
    · simpa only [he0, he1, or_comm] using hh
  have rVs (j : Fin k) {x : E} (hx : x ∈ r.edgeSet ℝ j.castSucc)
      (hxG : x ∈ aul p) : x ∈ ({r j.castSucc, r j.succ} : Set E) := by
    rw [u6, ← insert_endpoints_openSegment] at hx
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr hx
    · exact (Set.disjoint_left.mp (cdN j) hx hxG).elim
  have rVt (j : Fin (k + 1)) (hj : r j ∈ σ) :
      r j ∈ ({r (Fin.last k), r 0} : Set E) := by
    rcases rVr (c j) hj with h | h
    · exact Or.inr (congrArg p h)
    · exact Or.inl (congrArg p h)
  have aIE (j : Fin k) :
      r.edgeSet ℝ (Fin.last k) ∩ r.edgeSet ℝ j.castSucc ⊆
        {r (Fin.last k), r 0} ∩ {r j.castSucc, r j.succ} := by
    rintro x ⟨fth, hxj⟩
    have hxσ : x ∈ σ := hlast ▸ fth
    have b29 := rVs j hxj (hσG hxσ)
    refine ⟨?_, b29⟩
    rcases b29 with rfl | rfl
    · exact rVt _ hxσ
    · exact rVt _ hxσ
  have bFs : amq r := by
    refine ⟨by omega, hp.aTP.comp c.injective, ?_⟩
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · intro hne
        exact (hne rfl).elim
      · intro _
        simpa only [finRotate_last, hnext] using aIE b
    · refine Fin.lastCases ?_ (fun b => ?_) j
      · intro _ x hx
        have hh := aIE a ⟨hx.2, hx.1⟩
        simpa only [finRotate_last, hnext, mem_inter_iff] using And.intro hh.2 hh.1
      · intro hne
        rw [u6, u6]
        simpa only [hr, hnext] using
          (hinc a b (fun h => hne (congrArg (fun j : Fin k => j.castSucc) h))).le
  have fq : r.boundary ℝ =
      (⋃ j : Fin k, segment ℝ (p (c j.castSucc)) (p (c j.succ))) ∪ σ := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := (cK0 r x).mp hx
      revert hi
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hi
        exact Or.inr (hlast ▸ hi)
      · intro hi
        exact Or.inl (mem_iUnion.mpr ⟨j, u6 j ▸ hi⟩)
    · rintro x (hx | hx)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact bGN r j.castSucc ((u6 j).symm ▸ hj)
      · exact bGN r (Fin.last k) (hlast.symm ▸ hx)
  have kS : r.boundary ℝ ∩ aul p = range r ∪ σ := by
    apply subset_antisymm
    · rintro x ⟨hxC, hxG⟩
      rw [fq] at hxC
      rcases hxC with hx | hx
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        rcases rVs j ((u6 j).symm ▸ hj) hxG with rfl | rfl
        · exact Or.inl ⟨j.castSucc, rfl⟩
        · exact Or.inl ⟨j.succ, rfl⟩
      · exact Or.inr hx
    · rintro x (⟨j, rfl⟩ | hx)
      · exact ⟨cDn r j, e6B p (c j)⟩
      · exact ⟨bGN r (Fin.last k) (hlast.symm ▸ hx), hσG hx⟩
  refine ⟨bFs, u6, hlast, fq, kS, ?_⟩
  change p w ∉ r.boundary ℝ
  intro hwC
  have fzk : p w ∈ range r ∪ σ :=
    kS ▸ ⟨hwC, e6B p w⟩
  rcases fzk with ⟨j, hj⟩ | hwσ
  · exact diy ⟨j, hp.aTP hj⟩
  · rcases rVr w hwσ with hw | hw
    · exact diy ⟨0, hw.symm⟩
    · exact diy ⟨Fin.last k, hw.symm⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qb E] [Qe ℝ E] {n : ℕ}
  {p : Polygon E (n + 2)}
theorem aq8.j6V
    (hp : aq8 p) (k : Fin (n + 2))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1)) (f : E ≃ᴬ[ℝ] (ℝ × ℝ))
    (hfk : f (p k) = (0, 0))
    (hfp : f (p ((finRotate (n + 2)).symm k)) = (1, 0))
    (hfs : f (p (finRotate (n + 2) k)) = (0, 1))
    (i : Fin (n + 1)) (hik : i.castSucc ≠ k) (his : i.succ ≠ k) :
    segment ℝ (f (p i.castSucc)) (f (p i.succ)) ∩ by5 ⊆
      {(1, 0), (0, 1)} := by
  obtain ⟨a, b, hak, hbk, hap, hbs, _⟩ := b8o k hk0 hkl
  have himage (x y : E) : f '' segment ℝ x y = segment ℝ (f x) (f y) :=
    image_segment ℝ f.toAffineEquiv.toAffineMap x y
  have wL (x y w : E) (hw : f w ∈ segment ℝ (f x) (f y)) :
      w ∈ segment ℝ x y := by
    rw [← himage] at hw
    obtain ⟨v, hv, heq⟩ := hw
    exact f.injective heq ▸ hv
  rintro z ⟨hz, hzC⟩
  rw [← himage] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hwi : w ∈ p.edgeSet ℝ i.castSucc := by
    rw [aCK]
    exact hw
  have hwk : w ≠ p k := by
    intro heq
    rw [heq] at hwi
    exact ((hp.aVV k i).mp hwi).elim
      (fun h => hik h.symm) (fun h => his h.symm)
  rcases hzC with hzC | hzC
  · rw [← hfk, ← hfp] at hzC
    have hwa : w ∈ p.edgeSet ℝ a.castSucc := by
      rw [aCK, hap, hak, segment_symm]
      exact wL _ _ _ hzC
    have hia : i ≠ a := fun h => his (h ▸ hak)
    have hh := (hp.bt3 i a hia ⟨hwi, hwa⟩).2
    rw [hap, hak] at hh
    exact Or.inl (by rw [hh.resolve_right hwk, hfp])
  · rw [← hfk, ← hfs] at hzC
    have hwb : w ∈ p.edgeSet ℝ b.castSucc := by
      rw [aCK, hbk, hbs]
      exact wL _ _ _ hzC
    have hib : i ≠ b := fun h => hik (h ▸ hbk)
    have hh := (hp.bt3 i b hib ⟨hwi, hwb⟩).2
    rw [hbk, hbs] at hh
    right
    change f w = (0, 1)
    rw [hh.resolve_left hwk, hfs]
theorem aq8.eYN
    (hp : aq8 p) (k : Fin (n + 2))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1)) (f : E ≃ᴬ[ℝ] (ℝ × ℝ))
    (hfk : f (p k) = (0, 0))
    (hfp : f (p ((finRotate (n + 2)).symm k)) = (1, 0))
    (hfs : f (p (finRotate (n + 2) k)) = (0, 1))
    (j : Fin (n + 2)) (hjk : j ≠ k) (hjp : j ≠ (finRotate (n + 2)).symm k)
    (hjs : j ≠ finRotate (n + 2) k) (hjT : f (p j) ∈ aFX) :
    0 < (f (p j)).1 ∧ 0 < (f (p j)).2 := by
  obtain ⟨a, b, hak, hbk, hap, hbs, _⟩ := b8o k hk0 hkl
  have wL (x y : E) (h : f (p j) ∈ segment ℝ (f x) (f y)) :
      p j ∈ segment ℝ x y := by
    have him := image_segment ℝ f.toAffineEquiv.toAffineMap x y
    change f '' segment ℝ x y = segment ℝ (f x) (f y) at him
    rw [← him] at h
    obtain ⟨w, hw, heq⟩ := h
    exact f.injective heq ▸ hw
  have hjC : f (p j) ∉ by5 := by
    rintro (h | h)
    · rw [← hfk, ← hfp] at h
      have f3x : p j ∈ p.edgeSet ℝ a.castSucc := by
        rw [aCK, hap, hak, segment_symm]
        exact wL _ _ h
      have hh := (hp.aVV j a).mp f3x
      rw [hap, hak] at hh
      exact hh.elim hjp hjk
    · rw [← hfk, ← hfs] at h
      have f3x : p j ∈ p.edgeSet ℝ b.castSucc := by
        rw [aCK, hbk, hbs]
        exact wL _ _ h
      have hh := (hp.aVV j b).mp f3x
      rw [hbk, hbs] at hh
      exact hh.elim hjk hjs
  constructor
  · by_contra! h
    have heq : (f (p j)).1 = 0 := le_antisymm h hjT.1
    exact hjC ((b7q _).mpr
      (Or.inr ⟨heq, hjT.2.1, by linarith [hjT.2.2]⟩))
  · by_contra! h
    have heq : (f (p j)).2 = 0 := le_antisymm h hjT.2.1
    exact hjC ((b7q _).mpr
      (Or.inl ⟨hjT.1, by linarith [hjT.2.2], heq⟩))
theorem aq8.nsu
    (hp : aq8 p) (k : Fin (n + 2))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1)) (f : E ≃ᴬ[ℝ] (ℝ × ℝ))
    (hfk : f (p k) = (0, 0))
    (hfp : f (p ((finRotate (n + 2)).symm k)) = (1, 0))
    (hfs : f (p (finRotate (n + 2) k)) = (0, 1))
    {d : ℝ} (_hd : 0 < d) (hd1 : d ≤ 1)
    (hmin : ∀ j, j ≠ k → j ≠ (finRotate (n + 2)).symm k →
      j ≠ finRotate (n + 2) k → f (p j) ∈ aFX →
        d ≤ (f (p j)).1 + (f (p j)).2) :
    Disjoint {w : ℝ × ℝ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 + w.2 < d}
      (f '' aul p) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨hwx, hwy, hwH⟩ ⟨z, hzB, rfl⟩
  have hwT : f z ∈ interior aFX := by
    rw [coj]
    exact ⟨hwx, hwy, hwH.trans_le hd1⟩
  have hwC : f z ∉ by5 := by
    intro h
    rcases (b7q _).mp h with h | h
    · exact hwy.ne' h.2.2
    · exact hwx.ne' h.1
  obtain ⟨i, hi⟩ := mem_iUnion.mp hzB
  have himage : f '' p.edgeSet ℝ i.castSucc =
      segment ℝ (f (p i.castSucc)) (f (p i.succ)) := by
    rw [aCK]
    exact image_segment ℝ f.toAffineEquiv.toAffineMap _ _
  have hzi := himage ▸ mem_image_of_mem f hi
  have hik : i.castSucc ≠ k := by
    intro heq
    have hnext : i.succ = finRotate (n + 2) k := by
      have alH : finRotate (n + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
      rw [← heq, alH]
    rw [heq, hnext, hfk, hfs] at hzi
    exact hwC (Or.inr hzi)
  have his : i.succ ≠ k := by
    intro heq
    have aeH : i.castSucc = (finRotate (n + 2)).symm k := by
      apply (finRotate (n + 2)).injective
      have alH : finRotate (n + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
      rw [alH, heq, Equiv.apply_symm_apply]
    rw [aeH, heq, hfp, hfk, segment_symm] at hzi
    exact hwC (Or.inl hzi)
  obtain ⟨c, hc, hcT, hcH⟩ := iIk hzi hwT
    (hp.j6V k hk0 hkl f hfk hfp hfs i hik his)
  obtain ⟨l, hcl⟩ : ∃ l : Fin (n + 2), c = f (p l) := by
    rcases hc with hc | hc
    · exact ⟨i.castSucc, hc⟩
    · exact ⟨i.succ, hc⟩
  rw [hcl] at hcT hcH
  have aae := hcT
  rw [coj] at aae
  have hlk : l ≠ k := by
    intro heq
    rw [heq, hfk] at aae
    exact (lt_irrefl 0) aae.1
  have hlp : l ≠ (finRotate (n + 2)).symm k := by
    intro heq
    rw [heq, hfp] at aae
    exact (lt_irrefl 0) aae.2.1
  have hls : l ≠ finRotate (n + 2) k := by
    intro heq
    rw [heq, hfs] at aae
    exact (lt_irrefl 0) aae.1
  exact (not_lt_of_ge (hmin l hlk hlp hls (interior_subset hcT))) (hcH.trans_lt hwH)
theorem aq8.kyd
    (hp : aq8 p) (k : Fin (n + 2))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1)) (f : E ≃ᴬ[ℝ] (ℝ × ℝ))
    (hfk : f (p k) = (0, 0))
    (hfp : f (p ((finRotate (n + 2)).symm k)) = (1, 0))
    (hfs : f (p (finRotate (n + 2) k)) = (0, 1))
    (j : Fin (n + 2)) (hjk : j ≠ k) (hjp : j ≠ (finRotate (n + 2)).symm k)
    (hjs : j ≠ finRotate (n + 2) k) (hjT : f (p j) ∈ aFX)
    (hmin : ∀ l, l ≠ k → l ≠ (finRotate (n + 2)).symm k →
      l ≠ finRotate (n + 2) k → f (p l) ∈ aFX →
        (f (p j)).1 + (f (p j)).2 ≤ (f (p l)).1 + (f (p l)).2) :
    Disjoint (openSegment ℝ (p k) (p j)) (aul p) := by
  have hpos := hp.eYN k hk0 hkl f hfk hfp hfs j hjk hjp hjs hjT
  have hdis := hp.nsu k hk0 hkl f hfk hfp hfs
    (add_pos hpos.1 hpos.2) hjT.2.2 hmin
  apply Set.disjoint_left.mpr
  intro z hz hzB
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have hfz : f (AffineMap.lineMap (p k) (p j) t) =
      (t * (f (p j)).1, t * (f (p j)).2) := by
    have h := f.toAffineEquiv.toAffineMap.apply_lineMap (p k) (p j) t
    change f (AffineMap.lineMap (p k) (p j) t) =
      AffineMap.lineMap (f (p k)) (f (p j)) t at h
    rw [h, hfk]
    ext <;> simp [AffineMap.lineMap_apply_module]
  apply Set.disjoint_left.mp hdis _ (mem_image_of_mem f hzB)
  rw [hfz]
  refine ⟨mul_pos ht.1 hpos.1, mul_pos ht.1 hpos.2, ?_⟩
  dsimp only
  nlinarith [mul_pos (sub_pos.mpr ht.2) (add_pos hpos.1 hpos.2)]
theorem aq8.adpy
    (hp : aq8 p) (k : Fin (n + 2))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1)) (f : E ≃ᴬ[ℝ] (ℝ × ℝ))
    (hfk : f (p k) = (0, 0))
    (hfp : f (p ((finRotate (n + 2)).symm k)) = (1, 0))
    (hfs : f (p (finRotate (n + 2) k)) = (0, 1))
    (hempty : ∀ j, f (p j) ∈ aFX →
      j = k ∨ j = (finRotate (n + 2)).symm k ∨ j = finRotate (n + 2) k) :
    aFX ∩ (f '' aul p) = by5 := by
  obtain ⟨a, b, hak, hbk, hap, hbs, _⟩ := b8o k hk0 hkl
  have himage (i : Fin (n + 1)) : f '' p.edgeSet ℝ i.castSucc =
      segment ℝ (f (p i.castSucc)) (f (p i.succ)) := by
    rw [aCK]
    exact image_segment ℝ f.toAffineEquiv.toAffineMap _ _
  have hpred : f '' p.edgeSet ℝ a.castSucc = segment ℝ (0, 0) (1, 0) := by
    rw [himage, hap, hak, hfp, hfk, segment_symm]
  have hsucc : f '' p.edgeSet ℝ b.castSucc = segment ℝ (0, 0) (0, 1) := by
    rw [himage, hbk, hbs, hfk, hfs]
  have nW := hp.nsu k hk0 hkl f hfk hfp hfs
    zero_lt_one le_rfl (fun j hjk hjp hjs hjT =>
      ((hempty j hjT).elim hjk (fun h => h.elim hjp hjs)).elim)
  have hdis : Disjoint (interior aFX) (f '' aul p) := by
    simpa only [coj] using nW
  apply subset_antisymm
  · intro w hw
    by_contra hwC
    have hx : 0 < w.1 := by
      by_contra! h
      have heq : w.1 = 0 := le_antisymm h hw.1.1
      exact hwC ((b7q w).mpr
        (Or.inr ⟨heq, hw.1.2.1, by linarith [hw.1.2.2]⟩))
    have hy : 0 < w.2 := by
      by_contra! h
      have heq : w.2 = 0 := le_antisymm h hw.1.2.1
      exact hwC ((b7q w).mpr
        (Or.inl ⟨hw.1.1, by linarith [hw.1.2.2], heq⟩))
    have hH : w.1 + w.2 = 1 := by
      apply le_antisymm hw.1.2.2
      by_contra! h
      exact Set.disjoint_left.mp hdis
        (by rw [coj]; exact ⟨hx, hy, h⟩) hw.2
    obtain ⟨z, hzB, hzw⟩ := hw.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzB
    have hwi : w ∈ segment ℝ (f (p i.castSucc)) (f (p i.succ)) := by
      rw [← himage]
      exact ⟨z, hi, hzw⟩
    have hik : i.castSucc ≠ k := by
      intro heq
      have hnext : i.succ = finRotate (n + 2) k := by
        have alH : finRotate (n + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
        rw [← heq, alH]
      rw [heq, hnext, hfk, hfs] at hwi
      exact hwC (Or.inr hwi)
    have his : i.succ ≠ k := by
      intro heq
      have aeH : i.castSucc = (finRotate (n + 2)).symm k := by
        apply (finRotate (n + 2)).injective
        have alH : finRotate (n + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
        rw [alH, heq, Equiv.apply_symm_apply]
      rw [aeH, heq, hfp, hfk, segment_symm] at hwi
      exact hwC (Or.inl hwi)
    have msF : p k ∉ p.edgeSet ℝ i.castSucc := by
      intro h
      exact ((hp.aVV k i).mp h).elim
        (fun hh => hik hh.symm) (fun hh => his hh.symm)
    have cUu : segment ℝ (f (p i.castSucc)) (f (p i.succ)) ⊆
        f '' aul p := by
      rw [← himage]
      exact image_mono (b30 p i)
    have msG := hdis.symm.mono_left cUu
    have j6 : ∀ c ∈ ({f (p i.castSucc), f (p i.succ)} : Set (ℝ × ℝ)),
        c ∈ aFX → c ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
      intro c hc hcT
      obtain ⟨l, hl, hcl⟩ : ∃ l : Fin (n + 2),
          p l ∈ p.edgeSet ℝ i.castSucc ∧ c = f (p l) := by
        rcases hc with hc | hc
        · refine ⟨i.castSucc, ?_, hc⟩
          rw [aCK]
          exact left_mem_segment ℝ _ _
        · refine ⟨i.succ, ?_, hc⟩
          rw [aCK]
          exact right_mem_segment ℝ _ _
      rw [hcl] at hcT ⊢
      rcases hempty l hcT with rfl | rfl | rfl
      · exact (msF hl).elim
      · exact Or.inl hfp
      · exact Or.inr hfs
    have hinc : segment ℝ (f (p i.castSucc)) (f (p i.succ)) ∩ {(1, 0), (0, 1)} ⊆
        {f (p i.castSucc), f (p i.succ)} := by
      intro c hc
      obtain ⟨l, hcl⟩ : ∃ l : Fin (n + 2), c = f (p l) := by
        rcases hc.2 with hc | hc
        · exact ⟨(finRotate (n + 2)).symm k, hc.trans hfp.symm⟩
        · exact ⟨finRotate (n + 2) k, hc.trans hfs.symm⟩
      have hl : p l ∈ p.edgeSet ℝ i.castSucc := by
        have hmem := hc.1
        rw [hcl, ← himage] at hmem
        obtain ⟨v, hv, heq⟩ := hmem
        exact f.injective heq ▸ hv
      rcases (hp.aVV l i).mp hl with heq | heq
      · exact Or.inl (by rw [hcl, heq])
      · right
        change c = f (p i.succ)
        rw [hcl, heq]
    have o8 : ((finRotate (n + 2)).symm k).val + 2 =
        (finRotate (n + 2) k).val := by
      have h1 := congrArg Fin.val hak
      have h2 := congrArg Fin.val hbk
      have h3 := congrArg Fin.val hap
      have h4 := congrArg Fin.val hbs
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2 h3 h4
      omega
    rcases qsH hwi ⟨hx, hy⟩ hH msG j6 hinc with
      ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h1 := congrArg Fin.val (hp.aTP (f.injective (ha.trans hfp.symm)))
      have h2 := congrArg Fin.val (hp.aTP (f.injective (hb.trans hfs.symm)))
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    · have h1 := congrArg Fin.val (hp.aTP (f.injective (ha.trans hfs.symm)))
      have h2 := congrArg Fin.val (hp.aTP (f.injective (hb.trans hfp.symm)))
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
  · intro w hw
    refine ⟨?_, ?_⟩
    · rcases (b7q w).mp hw with h | h
      · exact ⟨h.1, by linarith [h.2.2], by linarith [h.2.1, h.2.2]⟩
      · exact ⟨by linarith [h.1], h.2.1, by linarith [h.1, h.2.2]⟩
    · rcases hw with hw | hw
      · exact image_mono (b30 p a) (hpred.symm ▸ hw)
      · exact image_mono (b30 p b) (hsucc.symm ▸ hw)
theorem aq8.adoC
    (hp : aq8 p) (k : Fin (n + 2))
    (hk0 : k ≠ 0) (hkl : k ≠ Fin.last (n + 1)) (f : E ≃ᴬ[ℝ] (ℝ × ℝ))
    (hfk : f (p k) = (0, 0))
    (hfp : f (p ((finRotate (n + 2)).symm k)) = (1, 0))
    (hfs : f (p (finRotate (n + 2) k)) = (0, 1))
    (hnot : ¬ bde p k) :
    ∃ j : Fin (n + 2), j ≠ k ∧ j ≠ (finRotate (n + 2)).symm k ∧
      j ≠ finRotate (n + 2) k ∧ f (p j) ∈ aFX ∧
      0 < (f (p j)).1 ∧ 0 < (f (p j)).2 ∧
      (∀ l, l ≠ k → l ≠ (finRotate (n + 2)).symm k →
        l ≠ finRotate (n + 2) k → f (p l) ∈ aFX →
          (f (p j)).1 + (f (p j)).2 ≤ (f (p l)).1 + (f (p l)).2) ∧
      Disjoint (openSegment ℝ (p k) (p j)) (aul p) := by
  classical
  have hnorm : f '' aBo p k = aFX := by
    have him := f.toAffineEquiv.toAffineMap.image_convexHull
      {p k, p ((finRotate (n + 2)).symm k), p (finRotate (n + 2) k)}
    change f '' aBo p k =
      convexHull ℝ (f '' {p k, p ((finRotate (n + 2)).symm k),
        p (finRotate (n + 2) k)}) at him
    rw [him, image_insert_eq, image_insert_eq, image_singleton, hfk, hfp, hfs,
      ← f3y]
  let S := Finset.univ.filter fun l => l ≠ k ∧ l ≠ (finRotate (n + 2)).symm k ∧
    l ≠ finRotate (n + 2) k ∧ f (p l) ∈ aFX
  have hS (l : Fin (n + 2)) : l ∈ S ↔ l ≠ k ∧ l ≠ (finRotate (n + 2)).symm k ∧
      l ≠ finRotate (n + 2) k ∧ f (p l) ∈ aFX := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hSne : S.Nonempty := by
    by_contra hem
    have hempty (j : Fin (n + 2)) (hj : f (p j) ∈ aFX) :
        j = k ∨ j = (finRotate (n + 2)).symm k ∨ j = finRotate (n + 2) k := by
      by_contra hn
      push Not at hn
      exact hem ⟨j, (hS j).mpr ⟨hn.1, hn.2.1, hn.2.2, hj⟩⟩
    have hinc := hp.adpy
      k hk0 hkl f hfk hfp hfs hempty
    apply hnot
    refine ⟨hk0, hkl, subset_antisymm ?_
      (e6A p k hk0 hkl)⟩
    rintro z ⟨hzT, hzB⟩
    have hfz : f z ∈ by5 := hinc ▸
      (show f z ∈ aFX ∩ (f '' aul p) from
        ⟨hnorm ▸ mem_image_of_mem f hzT, mem_image_of_mem f hzB⟩)
    have wL (x : E) (hx : f z ∈ segment ℝ (f (p k)) (f x)) :
        z ∈ segment ℝ (p k) x := by
      have him := image_segment ℝ f.toAffineEquiv.toAffineMap (p k) x
      change f '' segment ℝ (p k) x = segment ℝ (f (p k)) (f x) at him
      rw [← him] at hx
      obtain ⟨w, hw, heq⟩ := hx
      exact f.injective heq ▸ hw
    rcases hfz with h | h
    · exact Or.inl (wL _ (by rwa [hfk, hfp]))
    · exact Or.inr (wL _ (by rwa [hfk, hfs]))
  obtain ⟨j, hjS, fTV⟩ := S.exists_min_image (fun l => (f (p l)).1 + (f (p l)).2) hSne
  obtain ⟨hjk, hjp, hjs, hjT⟩ := (hS j).mp hjS
  have hpos := hp.eYN k hk0 hkl f hfk hfp hfs j hjk hjp hjs hjT
  have hmin : ∀ l, l ≠ k → l ≠ (finRotate (n + 2)).symm k →
      l ≠ finRotate (n + 2) k → f (p l) ∈ aFX →
        (f (p j)).1 + (f (p j)).2 ≤ (f (p l)).1 + (f (p l)).2 :=
    fun l hlk hlp hls hlT => fTV l ((hS l).mpr ⟨hlk, hlp, hls, hlT⟩)
  exact ⟨j, hjk, hjp, hjs, hjT, hpos.1, hpos.2, hmin,
    hp.kyd
      k hk0 hkl f hfk hfp hfs j hjk hjp hjs hjT hmin⟩
end PoincareMT.M25.abJ
end
section
open Set Metric Filter
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qb E] [Qw ℝ E]
variable [FiniteDimensional ℝ E]
theorem adq0 (B : cxA E E)
    (R : Qk E E)
    (hR : Qq ℝ ∞ R R.source) (hRi : Qq ℝ ∞ R.symm R.target)
    (hS : sphere (0 : E) 1 ⊆ R.source)
    (fq : ∀ x ∈ sphere (0 : E) 1, R x = B.chart x)
    (hout : ∀ x ∈ R.source, 1 < ‖x‖ → R x ∉ B.cdP) :
    ∃ C : cxA E E,
      C.inside = B.inside ∧ C.cdP = B.cdP ∧ C.boundary = B.boundary ∧
      ∀ᶠ x in 𝓝ˢ (sphere (0 : E) 1), C.chart x = R x := by
  let T := R.trans B.chart.symm
  have hTS : sphere (0 : E) 1 ⊆ T.source := by
    intro x hx
    refine ⟨hS hx, ?_⟩
    change R x ∈ B.chart.target
    rw [fq x hx]
    exact B.chart.map_source (B.b2K (sphere_subset_closedBall hx))
  have hT : Qq ℝ ∞ T T.source :=
    B.ce9.comp (hR.mono inter_subset_left) (fun _ hx => hx.2)
  have hTi : Qq ℝ ∞ T.symm T.target :=
    hRi.comp (B.smooth.mono inter_subset_left) (fun _ hx => hx.2)
  have hfix (x : E) (hx : x ∈ sphere (0 : E) 1) : T x = x := by
    change B.chart.symm (R x) = x
    rw [fq x hx]
    exact B.chart.left_inv (B.b2K (sphere_subset_closedBall hx))
  have adrk (x : E) (hx : x ∈ sphere (0 : E) 1) :
      ∀ᶠ y in 𝓝 x, 1 ≤ ‖y‖ → 1 ≤ ‖T y‖ := by
    filter_upwards [T.open_source.mem_nhds (hTS hx)] with y hy hnorm
    rcases eq_or_lt_of_le hnorm with heq | hlt
    · rw [hfix y (mem_sphere_zero_iff_norm.mpr heq.symm), heq]
    · by_contra h
      apply hout y hy.1 hlt
      refine ⟨T y, mem_closedBall_zero_iff.mpr (le_of_lt (lt_of_not_ge h)), ?_⟩
      exact B.chart.right_inv hy.2
  obtain ⟨F, hFS, hFT, bpQ, csS, _⟩ :=
    rSp T hT hTi hTS hfix adrk
  let C : cxA E E := {
    chart := F.toHomeomorph.toOpenPartialHomeomorph.trans B.chart
    b2K := by
      intro x hx
      exact ⟨mem_univ _, B.b2K (csS ▸ mem_image_of_mem F hx)⟩
    smooth := B.smooth.comp F.contDiff.contDiffOn (fun _ hx => hx.2)
    ce9 := F.symm.contDiff.comp_contDiffOn
      (B.ce9.mono inter_subset_left) }
  have lU : C.inside = B.inside := by
    change (B.chart ∘ F) '' ball 0 1 = B.chart '' ball 0 1
    rw [image_comp, bpQ]
  have hclosed : C.cdP = B.cdP := by
    change (B.chart ∘ F) '' closedBall 0 1 = B.chart '' closedBall 0 1
    rw [image_comp, csS]
  have hbd : C.boundary = B.boundary := by
    apply image_congr
    intro x hx
    change B.chart (F x) = B.chart x
    rw [hFS x hx]
  refine ⟨C, lU, hclosed, hbd, ?_⟩
  filter_upwards [hFT, T.open_source.mem_nhdsSet.mpr hTS] with x hx hxs
  change B.chart (F x) = R x
  rw [hx]
  exact B.chart.right_inv hxs.2
end PoincareMT.M25.abJ
end
section
noncomputable section
open Set Metric
open scoped Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qa Real (Fin 2)
def bng (a b : Fin 2 → Real) (k : Fin 2 × Fin 2) : Real :=
  if k.2 = 0 then a k.1 else b k.1
@[simp] theorem afvs (a b : Fin 2 → Real) (i : Fin 2) :
    bng a b (i, 0) = a i := rfl
@[simp] theorem afvt (a b : Fin 2 → Real) (i : Fin 2) :
    bng a b (i, 1) = b i := rfl
theorem zLO {M : Type*} [Qd M]
    (e : Qk E2 M) (r : Real)
    (F : Fin 2 → Qk (Real × Real) M)
    (a b : Fin 2 → Real) (hab : ∀ i, a i < b i)
    (hsource : ∀ i, Icc (a i) (b i) ×ˢ ({0} : Set Real) ⊆ (F i).source)
    (hdisjoint : Pairwise (fun i j => Disjoint (F i).target (F j).target))
    (rP : ∀ i, range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
      (F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real))) =
        {F i (a i, 0), F i (b i, 0)}) :
    ∃ L : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2),
      ∀ k, F k.1 (bng a b k, 0) = e (contact r (L k)) := by
  classical
  have hep (k : Fin 2 × Fin 2) : bng a b k ∈ Icc (a k.1) (b k.1) := by
    unfold bng
    split_ifs <;> exact ⟨by linarith [hab k.1], by linarith [hab k.1]⟩
  have hmem (k : Fin 2 × Fin 2) :
      F k.1 (bng a b k, 0) ∈ range (fun j => e (contact r j)) := by
    have hx : F k.1 (bng a b k, 0) ∈
        ({F k.1 (a k.1, 0), F k.1 (b k.1, 0)} : Set M) := by
      unfold bng
      split_ifs <;> simp
    exact ((rP k.1).superset hx).1
  choose L hL using hmem
  have hLi : Function.Injective L := by
    intro k l hkl
    have heq : F k.1 (bng a b k, 0) = F l.1 (bng a b l, 0) :=
      (hL k).symm.trans ((congrArg (fun j => e (contact r j)) hkl).trans (hL l))
    have hks : (bng a b k, 0) ∈ (F k.1).source :=
      hsource k.1 ⟨hep k, rfl⟩
    have hls : (bng a b l, 0) ∈ (F l.1).source :=
      hsource l.1 ⟨hep l, rfl⟩
    have fO : k.1 = l.1 := by
      by_contra hn
      exact disjoint_left.mp (hdisjoint hn) ((F k.1).map_source hks)
        (heq ▸ (F l.1).map_source hls)
    rcases k with ⟨i, j⟩
    rcases l with ⟨i', j'⟩
    dsimp only at fO
    subst i'
    have u7 := congrArg Prod.fst ((F i).injOn hks hls heq)
    have kJ : j = j' := by
      have hi := hab i
      fin_cases j <;> fin_cases j' <;>
        norm_num [bng] at u7 ⊢ <;>
        first | rfl | (exfalso; linarith)
    exact Prod.ext rfl kJ
  refine ⟨Equiv.ofBijective L ((Fintype.bijective_iff_injective_and_card L).mpr ⟨hLi, rfl⟩), ?_⟩
  intro k
  exact (hL k).symm
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
open Set Metric
open scoped Topology
namespace Poincare.Manifold.kG.ahp
theorem zLU {M : Type*} [Qd M]
    {U : Set M} (hU : IsOpen U) {a A m B b : Real}
    (haA : a < A) (hAm : A < m) (hmB : m < B) (hBb : B < b)
    {γ : Real → M} (hγ : ContinuousOn γ (Icc a b))
    (ha : γ a ∈ U) (hb : γ b ∈ U) (hm : γ m ∉ closure U)
    (hA : γ A ∉ U) (hB : γ B ∉ U)
    (fq : ∀ s ∈ Icc a b, γ s ∈ frontier U → s = A ∨ s = B)
    {s : Real} (hs : s ∈ Icc a b) :
    γ s ∉ U ↔ s ∈ Icc A B := by
  have hAB : A < B := hAm.trans hmB
  have hleft : γ '' Ico a A ⊆ U := by
    have hsub : Ico a A ⊆ Icc a b :=
      fun x hx => ⟨hx.1, hx.2.le.trans (hAB.trans hBb).le⟩
    have hc : IsPreconnected (γ '' Ico a A) :=
      isPreconnected_Ico.image γ (hγ.mono hsub)
    have hd : Disjoint (γ '' Ico a A) (frontier U) := by
      apply disjoint_left.mpr
      rintro x ⟨u, hu, rfl⟩ hx
      rcases fq u (hsub hu) hx with he | he <;> subst u <;> linarith [hu.2]
    have hm' : (γ '' Ico a A ∩ interior U).Nonempty :=
      ⟨γ a, ⟨a, ⟨le_rfl, haA⟩, rfl⟩, hU.interior_eq.symm ▸ ha⟩
    exact (Poincare.Topology.beV hc hd hm').trans
      interior_subset
  have hright : γ '' Ioc B b ⊆ U := by
    have hsub : Ioc B b ⊆ Icc a b :=
      fun x hx => ⟨(haA.trans hAB).le.trans hx.1.le, hx.2⟩
    have hc : IsPreconnected (γ '' Ioc B b) :=
      isPreconnected_Ioc.image γ (hγ.mono hsub)
    have hd : Disjoint (γ '' Ioc B b) (frontier U) := by
      apply disjoint_left.mpr
      rintro x ⟨u, hu, rfl⟩ hx
      rcases fq u (hsub hu) hx with he | he <;> subst u <;> linarith [hu.1]
    have hm' : (γ '' Ioc B b ∩ interior U).Nonempty :=
      ⟨γ b, ⟨b, ⟨hBb, le_rfl⟩, rfl⟩, hU.interior_eq.symm ▸ hb⟩
    exact (Poincare.Topology.beV hc hd hm').trans
      interior_subset
  have agG : γ '' Ioo A B ⊆ Uᶜ := by
    have hsub : Ioo A B ⊆ Icc a b :=
      fun x hx => ⟨haA.le.trans hx.1.le, hx.2.le.trans hBb.le⟩
    have hc : IsPreconnected (γ '' Ioo A B) :=
      isPreconnected_Ioo.image γ (hγ.mono hsub)
    have hd : Disjoint (γ '' Ioo A B) (frontier Uᶜ) := by
      rw [frontier_compl]
      apply disjoint_left.mpr
      rintro x ⟨u, hu, rfl⟩ hx
      rcases fq u (hsub hu) hx with he | he <;> subst u <;> linarith [hu.1, hu.2]
    have hm' : (γ '' Ioo A B ∩ interior Uᶜ).Nonempty := by
      refine ⟨γ m, ⟨m, ⟨hAm, hmB⟩, rfl⟩, ?_⟩
      rwa [interior_compl]
    exact (Poincare.Topology.beV hc hd hm').trans
      interior_subset
  constructor
  · intro hout
    constructor
    · by_contra hnot
      exact hout (hleft ⟨s, ⟨hs.1, lt_of_not_ge hnot⟩, rfl⟩)
    · by_contra hnot
      exact hout (hright ⟨s, ⟨lt_of_not_ge hnot, hs.2⟩, rfl⟩)
  · intro hmid
    rcases eq_or_lt_of_le hmid.1 with he | he
    · exact he ▸ hA
    rcases eq_or_lt_of_le hmid.2 with he' | he'
    · exact he' ▸ hB
    exact agG ⟨s, ⟨he, he'⟩, rfl⟩
end Poincare.Manifold.kG.ahp
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem qog {ρ : ℝ → ℝ} (P : ℤ → E) {δ : ℝ}
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) (hρ : Differentiable ℝ ρ)
    (i : ℤ) {t : ℝ} (ht : t ∈ Ioo ((i : ℝ) - 1 + δ) ((i : ℝ) + 1 - δ)) :
    deriv (aFU ρ P) t =
      deriv (aIp ρ (P i) (P i - P (i - 1)) (P (i + 1) - P i)) (t - i) := by
  have hΓ := ezr (P i) (P i - P (i - 1))
    (P (i + 1) - P i) (hρ (t - i))
  have hd := (hΓ.congr_deriv hΓ.deriv.symm).scomp t ((hasDerivAt_id t).sub_const (i : ℝ))
  simp only [Function.comp_def, one_smul, id_eq] at hd
  apply (hd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact cKN P hδ aqE htail hbound i hs
theorem qos {ρ h : ℝ → ℝ} (p u v : E)
    (hρ : Differentiable ℝ ρ) (hder : ∀ s, |deriv ρ s| ≤ 1)
    (ℓ : E →L[ℝ] ℝ) (hu : 0 < ℓ u) (hv : 0 < ℓ v) {t : ℝ}
    (hh : DifferentiableAt ℝ h t) (hpos : 0 < deriv h t) :
    0 < ℓ (deriv (fun s => aIp ρ p u v (h s)) t) := by
  have hΓ := ezr p u v (hρ (h t))
  have hd := (hΓ.congr_deriv hΓ.deriv.symm).scomp t hh.hasDerivAt
  simp only [Function.comp_def] at hd
  rw [hd.deriv, map_smul, smul_eq_mul]
  exact mul_pos hpos ((gNG p u v hρ hder ℓ hu hv).1 (h t))
theorem amq.zvU
    [FiniteDimensional ℝ E] {N : ℕ} [NeZero N] {p : Polygon E N}
    (hp : amq p) (i : ℤ) :
    ∃ ℓ : E →L[ℝ] ℝ,
      0 < ℓ (p (aFV N i) - p (aFV N (i - 1))) ∧
      0 < ℓ (p (aFV N (i + 1)) - p (aFV N i)) := by
  obtain ⟨ℓ, hl, hr⟩ := hp.qnH (aFV N i)
  have aeH : aFV N (i - 1) =
      (finRotate N).symm (aFV N i) := by
    apply (finRotate N).injective
    rw [← eYc, sub_add_cancel, Equiv.apply_symm_apply]
  exact ⟨ℓ, by simpa only [aeH] using hl,
    by simpa only [eYc] using hr⟩
theorem zvG
    [FiniteDimensional ℝ E] {n : ℕ} {p : Polygon E (n + 4)} (hp : amq p)
    (hmid : p (Fin.last (n + 3)) =
      midpoint ℝ (p (Fin.last (n + 2)).castSucc) (p 0))
    {ρ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (aqC : δ < 1 / 8)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    (hρ : Qi ℝ ∞ ρ) (hder : ∀ s, |deriv ρ s| ≤ 1)
    (i : ℤ) (hi : 0 ≤ i) (hin : i < n + 4) :
    ∃ ℓ : E →L[ℝ] ℝ, ∀ t : ℝ, |t - (i : ℝ)| < 3 / 4 →
      0 < ℓ (deriv (aL6 ρ p) t) ∧
      0 < ℓ (deriv (fun s => aL6 ρ
        (cvN p (Fin.last (n + 3))) (aQK ρ (n + 4) s)) t) := by
  have kF : δ < 1 / 2 := by linarith
  have hdiff := hρ.differentiable (by simp)
  have lB := j5p (n + 4) hδ kF htail hbound hρ
  have qot (t : ℝ) : 0 < deriv (aQK ρ (n + 4)) t := by
    linarith [(qou (N := n + 4) (by omega)
      hδ kF htail hbound hdiff hder t).1]
  obtain ⟨ℓ, hu, hv⟩ := hp.zvU i
  have deW (t : ℝ) (ht : |t - (i : ℝ)| < 3 / 4) :
      0 < ℓ (deriv (aL6 ρ p) t) := by
    have ht' : t ∈ Ioo ((i : ℝ) - 1 + δ) ((i : ℝ) + 1 - δ) := by
      constructor <;> linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
    rw [aL6, qog _ hδ kF htail hbound hdiff i ht']
    exact (gNG _ _ _ hdiff hder ℓ hu hv).1 (t - i)
  refine ⟨ℓ, fun t ht => ⟨deW t ht, ?_⟩⟩
  have ko : ∀ᶠ s : ℝ in 𝓝 t, |s - (i : ℝ)| < 3 / 4 :=
    (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds ht
  by_cases hi0 : i = 0
  · subst i
    simp only [mpk, zero_sub, zero_add, qom,
      qon (show 1 < n + 4 by omega)] at hu hv
    have heq : (fun s => aL6 ρ
        (cvN p (Fin.last (n + 3))) (aQK ρ (n + 4) s)) =ᶠ[𝓝 t]
        fun s => aIp ρ (p 0) ((2 : ℝ) • (p 0 - p (Fin.last (n + 3))))
          (p ⟨1, by omega⟩ - p 0) (aQK ρ (n + 4) s) := by
      filter_upwards [ko] with s hs
      exact zvM p hmid hδ aqC htail hbound (by simpa using hs)
    rw [heq.deriv_eq]
    exact qos _ _ _ hdiff hder ℓ
      (by simpa only [map_smul, smul_eq_mul] using mul_pos (by norm_num : (0 : ℝ) < 2) hu)
      hv (lB.differentiable (by simp) t) (qot t)
  · by_cases c0s : i = n + 3
    · have heq : (fun s => aL6 ρ
          (cvN p (Fin.last (n + 3))) (aQK ρ (n + 4) s)) =ᶠ[𝓝 t]
          aL6 ρ p := by
        filter_upwards [ko] with s hs
        apply zvO p hmid hδ aqC htail hbound
        simpa only [c0s, Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using hs
      rw [heq.deriv_eq]
      exact deW t ht
    · by_cases afun : i = n + 2
      · subst i
        have hidx : aFV (n + 4) ((n : ℤ) + 2) = (Fin.last (n + 2)).castSucc := by
          simpa only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_ofNat] using
            cKO (Fin.last (n + 2)).castSucc
        have aeH : aFV (n + 4) ((n : ℤ) + 2 - 1) =
            (Fin.last (n + 1)).castSucc.castSucc := by
          rw [show (n : ℤ) + 2 - 1 = n + 1 by omega]
          simpa only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one] using
            cKO (Fin.last (n + 1)).castSucc.castSucc
        have hnext : aFV (n + 4) ((n : ℤ) + 2 + 1) = Fin.last (n + 3) := by
          rw [show (n : ℤ) + 2 + 1 = n + 3 by omega]
          simpa only [Fin.val_last, Nat.cast_add, Nat.cast_ofNat] using
            cKO (Fin.last (n + 3))
        rw [hidx, aeH] at hu
        rw [hidx, hnext] at hv
        have heq : (fun s => aL6 ρ
            (cvN p (Fin.last (n + 3))) (aQK ρ (n + 4) s)) =ᶠ[𝓝 t]
            fun s => aIp ρ (p (Fin.last (n + 2)).castSucc)
              (p (Fin.last (n + 2)).castSucc - p (Fin.last (n + 1)).castSucc.castSucc)
              ((2 : ℝ) • (p (Fin.last (n + 3)) - p (Fin.last (n + 2)).castSucc))
              (aQK ρ (n + 4) s - ((n : ℝ) + 2)) := by
          filter_upwards [ko] with s hs
          apply zvS p hmid hδ aqC htail hbound
          simpa only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using hs
        rw [heq.deriv_eq]
        apply qos _ _ _ hdiff hder ℓ hu
          (by simpa only [map_smul, smul_eq_mul] using mul_pos (by norm_num : (0 : ℝ) < 2) hv)
          ((lB.differentiable (by simp) t).sub_const _)
        simpa only [deriv_sub_const] using qot t
      · have heq : (fun s => aL6 ρ
            (cvN p (Fin.last (n + 3))) (aQK ρ (n + 4) s)) =ᶠ[𝓝 t]
            aL6 ρ p := by
          filter_upwards [ko] with s hs
          apply zvK p hδ kF htail hbound
            (show 1 ≤ i by omega) (show i < n + 2 by omega)
          constructor <;> linarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2]
        rw [heq.deriv_eq]
        exact deW t ht
end Poincare.Manifold.kG.Plane
end
section
open Set bnj
namespace AbstractSimplicialComplex
variable {ι : Type*} [Fintype ι] [Qr ι] (A : AbstractSimplicialComplex ι)
noncomputable def gbL {u v : ι} (h : A.pZ.Adj u v) :
    Path (A.toPreAbstractSimplicialComplex.cWh u (A.singleton_mem u))
      (A.toPreAbstractSimplicialComplex.cWh v (A.singleton_mem v)) :=
  Path.cU9 _ _ _ ((e1c {u, v}).segment_subset
    (dHJ (by simp))
    (dHJ (by simp)) |>.trans
      (A.toPreAbstractSimplicialComplex.efV h.2))
theorem abDR {u v : ι} (h : A.pZ.Adj u v)
    (t : unitInterval) : (A.gbL h t).val ∈ aSo {u, v} :=
  Path.f6S (e1c {u, v}) _ _ _
    (dHJ (by simp)) (dHJ (by simp)) t
theorem abDP
    (c : A.toPreAbstractSimplicialComplex.aAa)
    {u v : ι} (h : A.pZ.Adj u v) (b : ZMod 2) :
    ∃ L : Path
      ((c.bundle.localTriv u).toOpenPartialHomeomorph.symm
        (A.toPreAbstractSimplicialComplex.cWh u (A.singleton_mem u), b))
      ((c.bundle.localTriv v).toOpenPartialHomeomorph.symm
        (A.toPreAbstractSimplicialComplex.cWh v (A.singleton_mem v),
          b + c.value u v)),
      ∀ t, c.bundle.proj (L t) = A.gbL h t := by
  exact c.mIj h.2 (by simp) (by simp) b
    (A.gbL h) (A.abDR h)
end AbstractSimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem kl3
    (A : SimplicialComplex ℝ E) {F : E → E} {h : E → ℝ}
    (hF : K.aaB.n9 F)
    (akf : ∀ s : K.faces, F (s.val.centroid ℝ id) = s.val.br3 A.vertices)
    (hh : K.n9 h)
    (ae5 : ∀ v ∈ K.vertices,
      (v ∈ A.vertices → h v = 1) ∧ (v ∉ A.vertices → h v = 0)) :
    F '' (K.ai9 A).space =
      K.space ∩ {x | (1 / 2 : ℝ) ≤ h x} := by
  classical
  let c : K.faces → E := fun s => s.val.centroid ℝ id
  let d : K.faces → E := fun s => s.val.br3 A.vertices
  let D := K.aK3 d (K.eD3 A.vertices)
  let N := D.ayT {x | (1 / 2 : ℝ) ≤ h x}
  have rfe (s : K.faces) (v : E) (hv : v ∈ s.val) :
      (v ∈ A.vertices → h v = 1) ∧ (v ∉ A.vertices → h v = 0) :=
    ae5 v (K.down_closed s.property (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v))
  have rff (a : Finset K.faces) (ha : a.Nonempty)
      (hchain : ∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) :
      F '' convexHull ℝ (a.image c : Set E) = convexHull ℝ (a.image d : Set E) := by
    have n8 : a.image c ∈ K.aaB.faces :=
      (K.dhs _).mpr ⟨a, ha, hchain, rfl⟩
    have himage : F '' (a.image c : Set E) = (a.image d : Set E) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_image.mpr ⟨s, hs, (akf s).symm⟩
      · intro hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨c s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, akf s⟩
    rw [hF.image_convexHull n8, himage]
  have hN : N.space = K.space ∩ {x | (1 / 2 : ℝ) ≤ h x} :=
    hh.abxY A.vertices ae5
  rw [← hN]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy
    obtain ⟨a, ha, hchain, rfl⟩ := (K.dhs t).mp ht.1
    have ae0 (s : K.faces) (hs : s ∈ a) : ∃ v ∈ s.val, v ∈ A.vertices := by
      obtain ⟨u, hu, huA, huc⟩ := ht.2 (c s) (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
      have hus : (⟨u, hu⟩ : K.faces) = s := K.aGt huc
      have hval : u = s.val := congrArg Subtype.val hus
      simpa only [hval] using huA
    have ana : a.image d ∈ N.faces := by
      refine ⟨(K.bwX d (K.eD3 A.vertices) _).mpr
        ⟨a, ha, hchain, rfl⟩, ?_⟩
      intro z hz
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      exact (hh.kl4 s.property A.vertices (rfe s)).mpr
        (ae0 s hs)
    exact N.convexHull_subset_space ana
      ((rff a ha hchain).subset ⟨y, hyt, rfl⟩)
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha, hchain, rfl⟩ :=
      (K.bwX d (K.eD3 A.vertices) t).mp ht.1
    have ae0 (s : K.faces) (hs : s ∈ a) : ∃ v ∈ s.val, v ∈ A.vertices := by
      apply (hh.kl4 s.property A.vertices (rfe s)).mp
      exact ht.2 (d s) (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
    have ana : a.image c ∈ (K.ai9 A).faces := by
      refine ⟨(K.dhs _).mpr ⟨a, ha, hchain, rfl⟩, ?_⟩
      intro z hz
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨s.val, s.property, ae0 s hs, rfl⟩
    obtain ⟨y, hy, hyx⟩ := (rff a ha hchain).superset hxt
    exact ⟨y, (K.ai9 A).convexHull_subset_space ana hy, hyx⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
theorem fF.mXt
    {E F : Type*} [Qb E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
    {f : E → F} {S C : Set E} (hf : fF f S) (hCS : C ⊆ S)
    (T : Finset (AffineSubspace ℝ E)) {d : ℕ}
    (hd : ∀ A ∈ T, Module.finrank ℝ A.direction ≤ d)
    (hcover : ∀ x ∈ C, ∃ A ∈ T, x ∈ A) :
    ∃ U : Finset (AffineSubspace ℝ F),
      (∀ B ∈ U, Module.finrank ℝ B.direction ≤ d) ∧
      ∀ y ∈ f '' C, ∃ B ∈ U, y ∈ B := by
  classical
  obtain ⟨K, hK, rfl, q7⟩ := hf
  let : Finite K.faces := hK.to_subtype
  choose a ha using fun s : K.faces => q7 s.val s.property
  let cover (p : K.faces × T) : AffineSubspace ℝ F :=
    p.2.val.map (a p.1).toAffineMap
  let U := (finite_range cover).toFinset
  refine ⟨U, ?_, ?_⟩
  · intro B hB
    obtain ⟨p, rfl⟩ := (finite_range cover).mem_toFinset.mp hB
    change Module.finrank ℝ (p.2.val.map (a p.1).toAffineMap).direction ≤ d
    rw [AffineSubspace.map_direction]
    exact (Submodule.finrank_map_le _ _).trans (hd p.2.val p.2.property)
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp (hCS hx)
    obtain ⟨A, hAT, hxA⟩ := hcover x hx
    let p : K.faces × T := (⟨s, hs⟩, ⟨A, hAT⟩)
    refine ⟨cover p, (finite_range cover).mem_toFinset.mpr ⟨p, rfl⟩, ?_⟩
    change f x ∈ A.map (a ⟨s, hs⟩).toAffineMap
    rw [ha ⟨s, hs⟩ hxs]
    exact mem_image_of_mem (a ⟨s, hs⟩).toAffineMap hxA
end Geometry
end
section
universe u v w
open Set
namespace PreAbstractSimplicialComplex.aAa
variable {X : Type u} [Qd X] [T2Space X] [Qn X]
  {ι : Type v} [Fintype ι] {A : Qo ι}
  {Z : Type w} [Qd Z]
theorem abaB
    (c : A.aAa) (agu : ∀ i : ι, {i} ∈ A.faces)
    {N D : Set X} (hDN : D ⊆ N)
    {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r D)
    (hr : ∀ x, r x ∈ D)
    {s : C(N, N)}
    (K : (ContinuousMap.id N).HomotopyRel s (Subtype.val ⁻¹' D))
    (hs : ∀ n, (s n : X) ∈ D)
    (B : A.asf ≃ₜ N)
    (γ : C(Z, X)) (hγ : ∀ z, γ z ∈ D)
    (a : ι → ZMod 2)
    (ha : ∀ z i j,
      B.symm ⟨γ z, hDN (hγ z)⟩ ∈ A.bEf i →
      B.symm ⟨γ z, hDN (hγ z)⟩ ∈ A.bEf j →
      c.value i j = a i + a j)
    (yP : ∀ (Y : Type (max u v)) [Qd Y]
      [T2Space Y] [Qn Y] (p : Y → X),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
      ∀ lift : C(Z, Y), (∀ z, p (lift z) = γ z) → False) :
    c.IsCoboundary := by
  classical
  let f : C(X, N) := ⟨fun x => ⟨r x, hDN (hr x)⟩, r.continuous.subtype_mk _⟩
  have hfix (x : X) (hx : x ∈ D) : r x = x := by
    rw [← H.toHomotopy.apply_one x]
    exact H.eq_fst 1 hx
  have bFy : range f = Subtype.val ⁻¹' D := by
    ext n
    constructor
    · rintro ⟨x, rfl⟩
      exact hr x
    · intro hn
      exact ⟨n, Subtype.ext (hfix n hn)⟩
  have dfw : range s = Subtype.val ⁻¹' D := by
    ext n
    constructor
    · rintro ⟨x, rfl⟩
      exact hs x
    · intro hn
      refine ⟨n, ?_⟩
      rw [← K.toHomotopy.apply_one n]
      exact K.eq_fst 1 hn
  let : Qn N := K.toHomotopy.iQ8
    ((dfw.trans bFy.symm).symm ▸ isConnected_range f.continuous)
  let : Qn A.asf := B.connectedSpace_iff.mpr inferInstance
  by_contra hc
  let : Qn c.bundle.TotalSpace := c.iQ9 agu hc
  let p : c.bundle.TotalSpace → N := fun q => B (c.bundle.proj q)
  have hp : IsCoveringMap p := c.isCoveringMap.homeomorph_comp B
  have htwo (n : N) : (p ⁻¹' {n}).ncard = 2 := by
    have heq : p ⁻¹' {n} = c.bundle.proj ⁻¹' {B.symm n} := by
      ext q
      change B (c.bundle.proj q) = n ↔ c.bundle.proj q = B.symm n
      exact B.toEquiv.eq_symm_apply.symm
    rw [heq]
    exact c.iRa _
  obtain ⟨hq, hconn, gPb⟩ :=
    hp.mP5 hDN H hr K hs htwo
  let : Qn (cpC.Total p f) := hconn
  let δ : C(Z, A.asf) :=
    ⟨fun z => B.symm ⟨γ z, hDN (hγ z)⟩,
      B.symm.continuous.comp (γ.continuous.subtype_mk _)⟩
  obtain ⟨q, hqγ⟩ := c.abaF δ a ha
  have lV (z : Z) : f (γ z) = p (q z) := by
    change f (γ z) = B (c.bundle.proj (q z))
    rw [hqγ]
    change f (γ z) = B (B.symm ⟨γ z, hDN (hγ z)⟩)
    rw [B.apply_symm_apply]
    exact Subtype.ext (hfix (γ z) (hγ z))
  let lift : C(Z, cpC.Total p f) :=
    ⟨fun z => ⟨(γ z, q z), lV z⟩,
      (γ.continuous.prodMk q.continuous).subtype_mk _⟩
  exact yP (cpC.Total p f) (cpC.proj p f)
    hq gPb lift (fun _ => rfl)
end PreAbstractSimplicialComplex.aAa
end
section
namespace PreAbstractSimplicialComplex.aAa
variable {ι : Type*} [Fintype ι] {A : Qo ι}
private theorem q08 [Nonempty A.asf]
    (c : A.aAa) : ¬Function.Injective c.bundle.proj := by
  classical
  intro hinj
  let q : A.asf := Classical.arbitrary _
  have heq : (⟨q, (0 : ZMod 2)⟩ : c.bundle.TotalSpace) = ⟨q, (1 : ZMod 2)⟩ := hinj rfl
  have hzero : (0 : ZMod 2) = 1 :=
    congrArg (fun z : c.bundle.TotalSpace => (z.2 : ZMod 2)) heq
  exact zero_ne_one hzero
theorem aa2h [Qx A.asf]
    (c : A.aAa) (agu : ∀ i : ι, {i} ∈ A.faces) :
    c.IsCoboundary := by
  classical
  by_contra hc
  let : Qn c.bundle.TotalSpace := c.iQ9 agu hc
  obtain ⟨s, hs⟩ := c.isCoveringMap.aa2i
    (fun q => ⟨⟨q, (0 : ZMod 2)⟩, rfl⟩)
  exact c.q08
    (c.isCoveringMap.mEt s hs (Classical.arbitrary _))
theorem aa2j
    [Qy A.asf] [Qu A.asf]
    (c : A.aAa) (agu : ∀ i : ι, {i} ∈ A.faces) :
    c.IsCoboundary := by
  classical
  by_contra hc
  let : Qn c.bundle.TotalSpace := c.iQ9 agu hc
  obtain ⟨s, hs⟩ := c.isCoveringMap.aa2k
    (fun q => ⟨⟨q, (0 : ZMod 2)⟩, rfl⟩)
  exact c.q08
    (c.isCoveringMap.mEt s hs (Classical.arbitrary _))
end PreAbstractSimplicialComplex.aAa
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} [Fintype ι] (A : Qo ι)
theorem aa2l
    [Qx A.asf] (agu : ∀ i : ι, {i} ∈ A.faces) :
    LinearMap.ker (ak5 A) = LinearMap.range (apR A) := by
  apply le_antisymm
  · intro z hz
    exact f8z A z hz
      ((ci9 A z hz).aa2h agu)
  · rintro _ ⟨a, rfl⟩
    exact dgW A a
theorem aa2m
    [Qy A.asf] [Qu A.asf]
    (agu : ∀ i : ι, {i} ∈ A.faces) :
    LinearMap.ker (ak5 A) = LinearMap.range (apR A) := by
  apply le_antisymm
  · intro z hz
    exact f8z A z hz
      ((ci9 A z hz).aa2j agu)
  · rintro _ ⟨a, rfl⟩
    exact dgW A a
end PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
open PreAbstractSimplicialComplex.afK
variable {E : Type*} [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.vertices]
theorem q0W [Qx K.space] :
    LinearMap.ker (ak5 K.lJ.toPreAbstractSimplicialComplex) =
      LinearMap.range
        (apR K.lJ.toPreAbstractSimplicialComplex) := by
  let : Qx K.lJ.toPreAbstractSimplicialComplex.asf :=
    K.buq.contractibleSpace
  exact aa2l _ K.lJ.singleton_mem
theorem mPC
    [Qy K.space] [Qu K.space] :
    LinearMap.ker (ak5 K.lJ.toPreAbstractSimplicialComplex) =
      LinearMap.range
        (apR K.lJ.toPreAbstractSimplicialComplex) := by
  let : Qy
      K.lJ.toPreAbstractSimplicialComplex.asf :=
    K.buq.toHomotopyEquiv.simplyConnectedSpace
  let : Qu
      K.lJ.toPreAbstractSimplicialComplex.asf :=
    K.buq.isOpenEmbedding.locallyPathConnectedSpace
  exact aa2m _ K.lJ.singleton_mem
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem q1c (J Q : SimplicialComplex ℝ E)
    (hQJ : Q ≤ J) {v : E} (hv : v ∈ J.vertices) (hvQ : v ∉ Q.vertices) :
    ∃ f : E → ℝ, J.n9 f ∧ f v = 1 ∧
      (∀ w ∈ J.vertices, w ≠ v → f w = 0) ∧
      MapsTo f J.space (Icc 0 1) ∧ EqOn f (fun _ => 0) Q.space := by
  classical
  obtain ⟨f, hf, hfv⟩ := J.cMj
    (fun x => if x = v then (1 : ℝ) else 0)
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · simpa using hfv hv
  · intro w hw hwv
    simpa only [if_neg hwv] using hfv hw
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha⟩ := hf s hs
    rw [ha hxs]
    apply convexHull_min ?_ ((convex_Icc (0 : ℝ) 1).affine_preimage a.toAffineMap) hxs
    intro w hw
    have hwJ : w ∈ J.vertices :=
      J.down_closed hs (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
    change a w ∈ Icc (0 : ℝ) 1
    rw [← ha (subset_convexHull ℝ _ hw), hfv hwJ]
    change (if w = v then (1 : ℝ) else 0) ∈ Icc 0 1
    split_ifs <;> norm_num
  · have hfQ : Q.n9 f := fun s hs => hf s (hQJ hs)
    apply hfQ.c5b
      (Q.wY (ContinuousAffineMap.const ℝ E (0 : ℝ)))
    intro w hw
    have hwv : w ≠ v := fun h => hvQ (h ▸ hw)
    change f w = 0
    simpa only [if_neg hwv] using hfv (hQJ hw)
theorem aa2B (J Q : SimplicialComplex ℝ E)
    (hQJ : Q ≤ J) {v : E} (hv : v ∈ J.vertices) (hvQ : v ∉ Q.vertices) (u : E) :
    ∃ f : E → E, J.n9 f ∧ f v = u ∧
      (∀ w ∈ J.vertices, w ≠ v → f w = 0) ∧
      (∀ x ∈ J.space, ‖f x‖ ≤ ‖u‖) ∧ EqOn f (fun _ => 0) Q.space := by
  obtain ⟨g, hg, hgv, hgw, hgb, hgQ⟩ := J.q1c Q hQJ hv hvQ
  let f : E → E := fun x => g x • u
  have hf : J.n9 f :=
    hg.postcomp ((ContinuousLinearMap.id ℝ ℝ).smulRight u).toContinuousAffineMap
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · change g v • u = u
    rw [hgv, one_smul]
  · intro w hw hwv
    change g w • u = 0
    rw [hgw w hw hwv, zero_smul]
  · intro x hx
    change ‖g x • u‖ ≤ ‖u‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hgb hx).1]
    nlinarith [(hgb hx).2, norm_nonneg u]
  · intro x hx
    change g x • u = 0
    rw [hgQ hx, zero_smul]
end Geometry.SimplicialComplex
end
section
universe u v
open Set
namespace PreAbstractSimplicialComplex.afK
variable {X : Type u} [Qd X] [T2Space X] [Qn X]
  {ι : Type v} [Fintype ι] (A : Qo ι)
  (agu : ∀ i : ι, {i} ∈ A.faces)
  {N D : Set X} (hDN : D ⊆ N)
  {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r D)
  (hr : ∀ x, r x ∈ D)
  {s : C(N, N)}
  (K : (ContinuousMap.id N).HomotopyRel s (Subtype.val ⁻¹' D))
  (hs : ∀ n, (s n : X) ∈ D) (B : A.asf ≃ₜ N)
  (yP : ∀ (Y : Type (max u v)) [Qd Y]
    [T2Space Y] [Qn Y] (p : Y → X),
    IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False)
include agu hDN H hr K hs B yP
theorem khj :
    LinearMap.ker (ak5 A) = LinearMap.range (apR A) := by
  apply le_antisymm
  · intro z hz
    have hz' : ak5 A z = 0 := hz
    let c := ci9 A z hz'
    have hc : c.IsCoboundary := c.aa2w
      agu hDN H hr K hs B yP
    exact f8z A z hz' hc
  · rintro _ ⟨a, rfl⟩
    exact dgW A a
theorem q0G :
    LinearMap.range (ak5 A).dualMap =
      LinearMap.ker (apR A).dualMap := by
  have aa2D := khj A
    agu hDN H hr K hs B yP
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker (ak5 A), aa2D,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range (apR A)]
end PreAbstractSimplicialComplex.afK
end
section
open Set PreAbstractSimplicialComplex.afK
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*}
def bNt (A : Qo ι) : SimpleGraph (Triangle A) where
  Adj q r := q ≠ r ∧ ∃ e : Edge A, e.val ⊆ q.val ∧ e.val ⊆ r.val
  symm := ⟨by
    rintro q r ⟨hqr, e, heq, her⟩
    exact ⟨Ne.symm hqr, e, her, heq⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
end PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  [Qr E] (K : SimplicialComplex ℝ E)
theorem abgo
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (hconn : K.lJ.pZ.Preconnected)
    (abz : ∀ p ∈ K.vertices,
      (K.aaQ {p}).lJ.pZ.Preconnected) :
    (bNt K.toPreAbstractSimplicialComplex).Preconnected := by
  intro q r
  let G := bNt K.toPreAbstractSimplicialComplex
  have heq : G.Reachable q q = G.Reachable q r := by
    apply K.abgp (fun u => G.Reachable q u) hpure hconn abz
    intro e he hec u v heu hev
    by_cases huv : u = v
    · rw [huv]
    · have hadj : G.Adj u v := ⟨huv, ⟨e, he, hec⟩, heu, hev⟩
      exact propext ⟨fun h => h.trans hadj.reachable,
        fun h => h.trans hadj.reachable.symm⟩
  exact heq ▸ SimpleGraph.Reachable.refl q
theorem q1a
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (hconn : K.lJ.pZ.Connected)
    (abz : ∀ p ∈ K.vertices,
      (K.aaQ {p}).lJ.pZ.Preconnected) :
    (bNt K.toPreAbstractSimplicialComplex).Connected := by
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨t, ht, _, htc⟩ := hpure _ v.property
  let : Nonempty (Triangle K.toPreAbstractSimplicialComplex) := ⟨⟨t, ht, htc⟩⟩
  exact ⟨K.abgo hpure hconn.preconnected abz⟩
variable [FiniteDimensional ℝ E]
theorem eCF
    (hK : K.faces.Finite)
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (hconn : IsConnected K.space)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space) :
    (bNt K.toPreAbstractSimplicialComplex).Connected := by
  apply K.q1a hpure
    (K.bns hK hconn)
  intro p hp
  exact ((K.aaQ {p}).bns
    (cwM hK {p}) (abz p hp)).preconnected
end Geometry.SimplicialComplex
end
section
open PreAbstractSimplicialComplex.afK
namespace AbstractSimplicialComplex
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Qr ι]
  (K : AbstractSimplicialComplex ι) (A : AbstractSimplicialComplex κ)
local notation "KA" => K.toPreAbstractSimplicialComplex
local notation "AA" => A.toPreAbstractSimplicialComplex
theorem abqv
    (hconn : K.pZ.Connected)
    (aJE : LinearMap.ker (ak5 KA) = LinearMap.range (apR KA))
    (htop : Module.finrank (ZMod 2) (LinearMap.ker (ak5 AA).dualMap) =
      Module.finrank (ZMod 2) (LinearMap.ker (apR AA)))
    (hbound : Module.finrank (ZMod 2) (LinearMap.ker (ak5 AA).dualMap) +
        Nat.card (bgo KA) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (ak5 KA).dualMap) + 1)
    (hcount : 2 * Nat.card ι + 2 * Nat.card (Triangle KA) + Nat.card (Edge AA) =
      2 * Nat.card (Edge KA) + 2 * Nat.card (bgo KA) +
        Nat.card κ + Nat.card (Triangle AA)) :
    LinearMap.ker (ak5 AA) = LinearMap.range (apR AA) := by
  classical
  have hK := K.q7U hconn aJE
  have hK2 := (ak5 KA).dualMap.finrank_range_add_finrank_ker
  have hA0 := (apR AA).finrank_range_add_finrank_ker
  have hA1 := (ak5 AA).finrank_range_add_finrank_ker
  have hA2 := (ak5 AA).dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,
    Subspace.dual_finrank_eq, Module.finrank_pi] at hK2 hA2
  rw [Module.finrank_pi] at hA0 hA1
  rw [htop] at hA2 hbound
  have hle : LinearMap.range (apR AA) ≤ LinearMap.ker (ak5 AA) := by
    rintro z ⟨a, rfl⟩
    exact dgW AA a
  have afzW := Submodule.finrank_mono hle
  have heq : Module.finrank (ZMod 2) (LinearMap.range (apR AA)) =
      Module.finrank (ZMod 2) (LinearMap.ker (ak5 AA)) := by
    simp only [Nat.card_eq_fintype_card] at hK hcount hbound
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle heq).symm
theorem abqw
    (aJE : LinearMap.ker (ak5 AA) = LinearMap.range (apR AA)) :
    LinearMap.range (ak5 AA).dualMap =
      LinearMap.ker (apR AA).dualMap := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker (ak5 AA), aJE,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range (apR AA)]
end AbstractSimplicialComplex
end
section
open Set
open scoped BigOperators
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} [Fintype ι] (A : Qo ι)
open Classical in
noncomputable def cED (t : Triangle A) : Finset (bgo A) :=
  Finset.univ.filter (fun q => t.val ⊆ q.val)
open Classical in
noncomputable def eCP :
    Module.Dual (ZMod 2) (bgo A → ZMod 2) :=
  ∑ q : bgo A, LinearMap.proj q
open Classical in
noncomputable def eCQ (B : Triangle A → Prop) :
    Module.Dual (ZMod 2) (Triangle A → ZMod 2) :=
  ∑ t ∈ Finset.univ.filter B, LinearMap.proj t
open Classical in
theorem q8K (c : bgo A → ZMod 2) :
    eCP A c = ∑ q : bgo A, c q := by
  simp [eCP]
open Classical in
theorem kkj (B : Triangle A → Prop) (c : Triangle A → ZMod 2) :
    eCQ A B c = ∑ t ∈ Finset.univ.filter B, c t := by
  simp [eCQ]
open Classical in
theorem abqz (c : Triangle A → ZMod 2) :
    (cMk A).dualMap (eCP A) c =
      ∑ t : Triangle A, (cED A t).card • c t := by
  classical
  change eCP A (cMk A c) = _
  rw [q8K]
  simp_rw [mQd]
  calc
    (∑ q : bgo A, ∑ t ∈ f8E A q, c t) =
        ∑ t : Triangle A, ∑ q ∈ cED A t, c t := by
      simp only [f8E, cED, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = _ := by simp only [Finset.sum_const]
open Classical in
theorem q1r (B : Triangle A → Prop)
    (k9 : ∀ t : Triangle A,
      (cED A t).card = if B t then 1 else 2) :
    (cMk A).dualMap (eCP A) = eCQ A B := by
  classical
  apply LinearMap.ext
  intro c
  rw [abqz, kkj, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  rw [k9 t]
  by_cases ht : B t
  · simp only [if_pos ht, one_nsmul]
  · simp only [if_neg ht]
    exact CharTwo.two_nsmul (c t)
end PreAbstractSimplicialComplex.afK
end
section
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  (K : SimplicialComplex ℝ E)
noncomputable def dZh : K.lJ.faces ≃ K.faces :=
  Equiv.ofBijective
    (fun s => ⟨s.val.map (Function.Embedding.subtype _), s.property⟩)
    ⟨fun _ _ h => Subtype.ext
      (Finset.map_injective (Function.Embedding.subtype _) (congrArg Subtype.val h)), by
      intro t
      have ht : ∃ s ∈ K.lJ.faces,
          (t.val : Set E) = Subtype.val '' (s : Set K.vertices) :=
        K.gUE.subset t.property
      obtain ⟨s, hs, he⟩ := ht
      refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
      apply Finset.coe_injective
      simpa only [Finset.coe_map, Function.Embedding.coe_subtype] using he.symm⟩
theorem q78 (s t : K.lJ.faces) :
    (K.dZh s).val ⊆ (K.dZh t).val ↔ s.val ⊆ t.val :=
  Finset.map_subset_map
noncomputable def abgN :
    K.lJ.toPreAbstractSimplicialComplex.dZj ≃g
      K.toPreAbstractSimplicialComplex.dZj where
  toEquiv := K.dZh
  map_rel_iff' := by
    intro s t
    change (K.dZh s ≠ K.dZh t ∧
      ((K.dZh s).val ⊆ (K.dZh t).val ∨
        (K.dZh t).val ⊆ (K.dZh s).val)) ↔
      s ≠ t ∧ (s.val ⊆ t.val ∨ t.val ⊆ s.val)
    rw [K.dZh.injective.ne_iff, K.q78,
      K.q78]
variable [Fintype K.faces] [Qr E]
noncomputable def cME :
    K.lJ.toPreAbstractSimplicialComplex.dZj ≃g
      K.aaB.lJ.pZ :=
  K.abgN.trans K.abgO
end Geometry.SimplicialComplex
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E Y : Type*} [Qb E] [Qe ℝ E]
  [Qr E] (K : SimplicialComplex ℝ E)
theorem q8n
    (a : bgo K.toPreAbstractSimplicialComplex → Y)
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 4)
    {s : Finset E} (hcard : s.card < 4)
    (hconn : (K.aaQ s).lJ.pZ.Preconnected)
    (hnext : ∀ v : (K.aaQ s).vertices,
      ∀ q r : bgo K.toPreAbstractSimplicialComplex,
        insert (v : E) s ⊆ q.val → insert (v : E) s ⊆ r.val → a q = a r)
    (q r : bgo K.toPreAbstractSimplicialComplex)
    (hsq : s ⊆ q.val) (hsr : s ⊆ r.val) : a q = a r := by
  classical
  have aEF (v : (K.aaQ s).vertices) :
      ∃ c : bgo K.toPreAbstractSimplicialComplex,
        insert (v : E) s ⊆ c.val := by
    have hv : insert (v : E) s ∈ K.faces := by
      simpa only [Finset.union_singleton] using v.property.2.2
    obtain ⟨t, ht, hvt, htc⟩ := hpure _ hv
    exact ⟨⟨t, ht, htc⟩, hvt⟩
  choose c hc using aEF
  have u6 {u v : (K.aaQ s).vertices}
      (huv : (K.aaQ s).lJ.pZ.Adj u v) :
      a (c u) = a (c v) := by
    have f95 : ({(u : E), (v : E)} : Finset E) ∈ (K.aaQ s).faces := by
      have hmap := huv.2
      change ({u, v} : Finset (K.aaQ s).vertices).map
        (Function.Embedding.subtype _) ∈ (K.aaQ s).faces at hmap
      simpa only [Finset.map_insert, Finset.map_singleton,
        Function.Embedding.coe_subtype] using hmap
    obtain ⟨t, ht, hst, htc⟩ := hpure _ f95.2.2
    let d : bgo K.toPreAbstractSimplicialComplex := ⟨t, ht, htc⟩
    have hu : insert (u : E) s ⊆ d.val := Finset.insert_subset_iff.mpr
      ⟨hst (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
        (Finset.subset_union_left : s ⊆ s ∪ {(u : E), (v : E)}).trans hst⟩
    have hv : insert (v : E) s ⊆ d.val := Finset.insert_subset_iff.mpr
      ⟨hst (Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))),
        (Finset.subset_union_left : s ⊆ s ∪ {(u : E), (v : E)}).trans hst⟩
    exact (hnext u (c u) d (hc u) hu).trans (hnext v d (c v) hv (hc v))
  have hconstant (u v : (K.aaQ s).vertices) : a (c u) = a (c v) := by
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (u6 h).trans ih
  have agu (t : bgo K.toPreAbstractSimplicialComplex) (hst : s ⊆ t.val) :
      ∃ v : (K.aaQ s).vertices, insert (v : E) s ⊆ t.val := by
    obtain ⟨v, hvt, hvs⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show s.card < t.val.card by rw [t.property.2]; exact hcard)
    have mXa : v ∈ (K.aaQ s).vertices := by
      refine ⟨K.down_closed t.property.1 (Finset.singleton_subset_iff.mpr hvt)
        (Finset.singleton_nonempty v), Finset.disjoint_singleton_right.mpr hvs, ?_⟩
      exact K.down_closed t.property.1
        (Finset.union_subset hst (Finset.singleton_subset_iff.mpr hvt))
        (Finset.union_nonempty.mpr (Or.inr (Finset.singleton_nonempty v)))
    exact ⟨⟨v, mXa⟩, Finset.insert_subset_iff.mpr ⟨hvt, hst⟩⟩
  obtain ⟨u, hu⟩ := agu q hsq
  obtain ⟨v, hv⟩ := agu r hsr
  exact (hnext u q (c u) hu (hc u)).trans
    ((hconstant u v).trans (hnext v (c v) r (hc v) hv))
theorem aa3e
    (a : bgo K.toPreAbstractSimplicialComplex → Y)
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 4)
    (hconn : K.lJ.pZ.Preconnected)
    (abz : ∀ s ∈ K.faces, s.card < 3 →
      (K.aaQ s).lJ.pZ.Preconnected)
    (c4U : ∀ t ∈ K.faces, t.card = 3 →
      ∀ q r : bgo K.toPreAbstractSimplicialComplex,
        t ⊆ q.val → t ⊆ r.val → a q = a r)
    (q r : bgo K.toPreAbstractSimplicialComplex) : a q = a r := by
  classical
  have u6 (s : Finset E) (hs : s ∈ K.faces) (hsc : s.card = 2)
      (q r : bgo K.toPreAbstractSimplicialComplex)
      (hsq : s ⊆ q.val) (hsr : s ⊆ r.val) : a q = a r := by
    apply K.q8n a hpure (by omega)
      (abz s hs (by omega)) _ q r hsq hsr
    intro v u w hvu hvw
    have eoV : insert (v : E) s ∈ K.faces := by
      simpa only [Finset.union_singleton] using v.property.2.2
    have hvc : (insert (v : E) s).card = 3 := by
      rw [Finset.card_insert_of_notMem (K.cwm s v.property).2, hsc]
    exact c4U _ eoV hvc u w hvu hvw
  have bHA (v : K.vertices)
      (q r : bgo K.toPreAbstractSimplicialComplex)
      (hvq : (v : E) ∈ q.val) (hvr : (v : E) ∈ r.val) : a q = a r := by
    apply K.q8n a hpure
      (s := {(v : E)}) (by simp) (abz _ v.property (by simp)) _ q r
      (Finset.singleton_subset_iff.mpr hvq) (Finset.singleton_subset_iff.mpr hvr)
    intro w u z hwu hwz
    have cEo : insert (w : E) {(v : E)} ∈ K.faces := by
      simpa only [Finset.union_singleton] using w.property.2.2
    have hwc : (insert (w : E) {(v : E)} : Finset E).card = 2 := by
      rw [Finset.card_insert_of_notMem
        (K.cwm {(v : E)} w.property).2, Finset.card_singleton]
    exact u6 _ cEo hwc u z hwu hwz
  have aEF (v : K.vertices) :
      ∃ c : bgo K.toPreAbstractSimplicialComplex, (v : E) ∈ c.val := by
    obtain ⟨t, ht, hvt, htc⟩ := hpure _ v.property
    exact ⟨⟨t, ht, htc⟩, hvt (Finset.mem_singleton_self _)⟩
  choose c hc using aEF
  have hadj {u v : K.vertices} (huv : K.lJ.pZ.Adj u v) :
      a (c u) = a (c v) := by
    have f95 : ({(u : E), (v : E)} : Finset E) ∈ K.faces := by
      have hmap := huv.2
      change ({u, v} : Finset K.vertices).map
        (Function.Embedding.subtype _) ∈ K.faces at hmap
      simpa only [Finset.map_insert, Finset.map_singleton,
        Function.Embedding.coe_subtype] using hmap
    obtain ⟨t, ht, hvt, htc⟩ := hpure _ f95
    let d : bgo K.toPreAbstractSimplicialComplex := ⟨t, ht, htc⟩
    have hu : (u : E) ∈ d.val := hvt (Finset.mem_insert_self _ _)
    have hv : (v : E) ∈ d.val := hvt (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact (bHA u (c u) d (hc u) hu).trans
      (bHA v d (c v) hv (hc v))
  have hconstant (u v : K.vertices) : a (c u) = a (c v) := by
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  obtain ⟨u, hu⟩ := K.nonempty_of_mem_faces q.property.1
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces r.property.1
  have huK : u ∈ K.vertices := K.down_closed q.property.1
    (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u)
  have hvK : v ∈ K.vertices := K.down_closed r.property.1
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  exact (bHA ⟨u, huK⟩ q (c ⟨u, huK⟩) hu (hc _)).trans
    ((hconstant ⟨u, huK⟩ ⟨v, hvK⟩).trans
      (bHA ⟨v, hvK⟩ (c ⟨v, hvK⟩) r (hc _) hv))
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E] [Qr E]
  (K : SimplicialComplex ℝ E)
def iUu (C : K.lJ.pZ.ConnectedComponent) :
    (K.abX C).vertices ≃ C where
  toFun p :=
    ⟨⟨p.val, K.aqj C p.property⟩,
      (K.gTQ C
        ⟨p.val, K.aqj C p.property⟩).mp p.property⟩
  invFun p := ⟨p.val.val, (K.gTQ C p.val).mpr p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
def abgC (C : K.lJ.pZ.ConnectedComponent) :
    C.toSimpleGraph →g (K.abX C).lJ.pZ where
  toFun := (K.iUu C).symm
  map_rel' := by
    intro p q hpq
    refine ⟨?_, ?_⟩
    · intro heq
      exact hpq.1 (congrArg Subtype.val ((K.iUu C).symm.injective heq))
    · change ({(K.iUu C).symm p,
          (K.iUu C).symm q} :
          Finset (K.abX C).vertices).map
        (Function.Embedding.subtype _) ∈ (K.abX C).faces
      simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
      change ({p.val.val, q.val.val} : Finset E) ∈ (K.abX C).faces
      have n8 := hpq.2
      change ({p.val, q.val} : Finset K.vertices).map
        (Function.Embedding.subtype _) ∈ K.faces at n8
      simp only [Finset.map_insert, Finset.map_singleton,
        Function.Embedding.coe_subtype] at n8
      exact K.cc8 C
        ((K.gTQ C p.val).mpr p.property) n8
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
theorem gTN
    (C : K.lJ.pZ.ConnectedComponent) :
    (K.abX C).lJ.pZ.Connected :=
  SimpleGraph.Connected.map (K.abgC C)
    (K.iUu C).symm.surjective C.connected_toSimpleGraph
theorem bD4
    (C : K.lJ.pZ.ConnectedComponent) :
    IsPathConnected (K.abX C).space :=
  (K.abX C).f8K
    (K.gTN C)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem g0E (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {ι : Type*} [Finite ι] [Nonempty ι]
    (A : ι → E →ᵃ[ℝ] ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.aqi K ∧
      ∀ s ∈ L.faces, ∃ i, ∀ x ∈ convexHull ℝ (s : Set E), ∀ j, A i x ≤ A j x := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let H : Finset (E →ᵃ[ℝ] ℝ) :=
    Finset.univ.biUnion fun i => Finset.univ.image fun j => A i - A j
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨L, hL, hLK, _, hLH⟩ := K.bNi hK hN H
  refine ⟨L, hL, hLK, fun s hs => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image
    (fun i => A i (s.centroid ℝ id)) Finset.univ_nonempty
  refine ⟨i, fun x hx j => ?_⟩
  have hmem : A i - A j ∈ H := Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  have kH := (hLH _ hmem s hs).imp
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
  have aWL : (A i - A j) (s.centroid ℝ id) ≤ 0 :=
    sub_nonpos.mpr (hi j (Finset.mem_univ j))
  exact sub_nonpos.mp (s.fs8
    (L.nonempty_of_mem_faces hs) (A i - A j) kH aWL x hx)
theorem rHD [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {ι : Type*} [Finite ι] [Nonempty ι] (A : ι → E →ᵃ[ℝ] ℝ) {f : E → ℝ}
    (hf : ∀ x ∈ K.space, ∃ i, f x = A i x ∧ ∀ j, f x ≤ A j x) :
    fF f K.space := by
  obtain ⟨L, hL, hLK, hmin⟩ := K.g0E hK A
  refine ⟨L, hL, hLK.aaN, fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := hmin s hs
  refine ⟨⟨A i, (A i).continuous_of_finiteDimensional⟩, fun x hx => ?_⟩
  obtain ⟨j, hj, hall⟩ := hf x (hLK.aaN ▸ L.convexHull_subset_space hs hx)
  exact le_antisymm (hall i) (hj ▸ hi x hx j)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
theorem acK0 (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ) (c : ℝ)
    {ι : Type*} [Finite ι] (T : ι → Finset E)
    (hT : ∀ i, AffineIndependent ℝ ((↑) : T i → E))
    (hcover : (⋃ i, convexHull ℝ (T i : Set E) ∩ {x | A x = c}) =
      K.space ∩ {x | A x = c})
    (a : ι → E →ᴬ[ℝ] F)
    (hagree : ∀ i j x, x ∈ convexHull ℝ (T i : Set E) ∩ {x | A x = c} →
      x ∈ convexHull ℝ (T j : Set E) ∩ {x | A x = c} → a i x = a j x) :
    ∃ f : E → F, fF f (K.space ∩ {x | A x = c}) ∧
      ∀ i, EqOn f (a i) (convexHull ℝ (T i : Set E) ∩ {x | A x = c}) := by
  classical
  let B : ι → Set E := fun i => convexHull ℝ (T i : Set E) ∩ {x | A x = c}
  let g := Set.iUnionLift B (fun i x => a i x) hagree (⋃ i, B i) Subset.rfl
  let f : E → F := fun x => if hx : x ∈ ⋃ i, B i then g ⟨x, hx⟩ else 0
  have aeh (i : ι) (x : E) (hx : x ∈ B i) : f x = a i x := by
    have hxB : x ∈ ⋃ i, B i := mem_iUnion.mpr ⟨i, hx⟩
    dsimp only [f]
    rw [dif_pos hxB]
    exact Set.iUnionLift_of_mem ⟨x, hxB⟩ hx
  obtain ⟨J, hJ, a1w⟩ := K.co9 hK A c
  let N := hJ.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ J.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hJ.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  have hcov (x : E) (hx : x ∈ J.space) : ∃ i, x ∈ convexHull ℝ (T i : Set E) := by
    have hxB : x ∈ ⋃ i, B i := hcover.symm ▸ (a1w ▸ hx)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxB
    exact ⟨i, hi.1⟩
  obtain ⟨R, hR, hRJ, _, href⟩ :=
    J.i1t hJ hN T hT hcov
  have fmY := hRJ.aaN.trans a1w
  refine ⟨f, ⟨R, hR, fmY, ?_⟩, fun i x hx => aeh i x hx⟩
  intro s hs
  obtain ⟨i, hi⟩ := href s hs
  refine ⟨a i, fun x hx => ?_⟩
  have bEx : x ∈ K.space ∩ {x | A x = c} :=
    fmY ▸ R.convexHull_subset_space hs hx
  exact aeh i x ⟨hi hx, bEx.2⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable (E : Type*) [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
def ac1c : Pregroupoid E where
  property := k7
  comp hf hg _ _ _ := hg.comp hf
  id_mem := adV (ContinuousAffineMap.id ℝ E) isOpen_univ
  locality _ hf := k7.locality fun x hx => by
    obtain ⟨V, _, hxV, hV⟩ := hf x hx
    exact ⟨V, hxV, hV⟩
  congr _ hgf hf := hf.congr (fun x hx => (hgf x hx).symm)
def jz : StructureGroupoid E :=
  (ac1c E).groupoid
theorem aTW (e : Qk E E) :
    e ∈ jz E ↔
      k7 e e.source ∧ k7 e.symm e.target :=
  Iff.rfl
instance afB8 :
    ClosedUnderRestriction (jz E) where
  closedUnderRestriction := by
    intro e he s _
    change k7 e e.source ∧
      k7 e.symm e.target at he
    exact ⟨he.1.mono (e.restr s).open_source (fun _ hx => hx.1),
      he.2.mono (e.restr s).open_target (fun _ hx => hx.1)⟩
end Geometry
end
section
open Set
theorem ContinuousAffineMap.lipschitz {K E F : Type*}
    [NontriviallyNormedField K] [Qb E] [Qe K E]
    [Qb F] [Qe K F] (f : E →ᴬ[K] F) :
    LipschitzWith ‖f.contLinear‖₊ f := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  have h : f.contLinear (x - y) = f x - f y := f.contLinear_map_vsub x y
  rw [← h]
  exact f.contLinear.le_opNorm (x - y)
theorem ContinuousAffineEquiv.isBounded_image_iff {K E F : Type*}
    [NontriviallyNormedField K] [Qb E] [Qe K E]
    [Qb F] [Qe K F] (e : E ≃ᴬ[K] F) (s : Set E) :
    Bornology.IsBounded (e '' s) ↔ Bornology.IsBounded s := by
  constructor
  · intro h
    have hb := e.symm.toContinuousAffineMap.lipschitz.isBounded_image h
    simpa only [image_image, ContinuousAffineEquiv.coe_toContinuousAffineMap,
      e.symm_apply_apply, image_id'] using hb
  · exact e.toContinuousAffineMap.lipschitz.isBounded_image
namespace Polygon
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F] {n : ℕ}
private theorem ac1A (P : Polygon E n) (e : E ≃ᴬ[ℝ] F) :
    ((P.aUZ e.toAffineEquiv.toAffineMap).boundary ℝ)ᶜ =
      e '' (P.boundary ℝ)ᶜ := by
  rw [P.bYD]
  exact (e.toHomeomorph.image_compl _).symm
theorem rKO (P : Polygon E n) (e : E ≃ᴬ[ℝ] F) (x : E) :
    e x ∈ (P.aUZ e.toAffineEquiv.toAffineMap).inside ↔ x ∈ P.inside := by
  change (e x ∈ _ ∧ Bornology.IsBounded _) ↔ (x ∈ _ ∧ Bornology.IsBounded _)
  rw [ac1A, e.injective.mem_set_image]
  by_cases hx : x ∈ (P.boundary ℝ)ᶜ
  · have hc : e '' connectedComponentIn (P.boundary ℝ)ᶜ x =
        connectedComponentIn (e '' (P.boundary ℝ)ᶜ) (e x) :=
      e.toHomeomorph.image_connectedComponentIn hx
    rw [← hc, e.isBounded_image_iff]
  · simp only [hx, false_and]
theorem rMS (P : Polygon E n) (e : E ≃ᴬ[ℝ] F) :
    (P.aUZ e.toAffineEquiv.toAffineMap).inside = e '' P.inside := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [P.rKO, e.injective.mem_set_image]
theorem ac1b (P : Polygon E n) (e : E ≃ᴬ[ℝ] F) :
    closure (P.aUZ e.toAffineEquiv.toAffineMap).inside = e '' closure P.inside := by
  rw [P.rMS]
  exact (e.toHomeomorph.image_closure _).symm
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
noncomputable def m6 (s : Finset E) : SimplicialComplex ℝ E :=
  K.aaB.ayT
    {x | ∃ t ∈ K.faces, s ⊆ t ∧ t.centroid ℝ id = x}
theorem cwl (s : Finset E) :
    (K.m6 s).faces.Finite :=
  K.aaB.bUR _ K.buk
theorem bbp (s : Finset E) :
    K.m6 s ≤ K.aaB :=
  K.aaB.ciX _
theorem a04 {s t : Finset E} (hst : s ⊆ t) :
    K.m6 t ≤ K.m6 s := by
  intro u hu
  refine ⟨hu.1, ?_⟩
  intro x hx
  obtain ⟨v, hv, htv, hvx⟩ := hu.2 x hx
  exact ⟨v, hv, hst.trans htv, hvx⟩
theorem bYL [Qr E] (s t : Finset E) :
    (K.m6 s).space ∩ (K.m6 t).space =
      (K.m6 (s ∪ t)).space := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
    obtain ⟨b, hb, hxb⟩ := mem_space_iff.mp hy
    have hxi : x ∈ convexHull ℝ ((a ∩ b : Finset E) : Set E) := by
      simpa only [Finset.coe_inter] using
        K.aaB.inter_subset_convexHull ha.1 hb.1 ⟨hxa, hxb⟩
    have hne : (a ∩ b).Nonempty := by
      have h := convexHull_nonempty_iff.mp ⟨x, hxi⟩
      exact h
    refine mem_space_iff.mpr ⟨a ∩ b, ⟨?_, ?_⟩, hxi⟩
    · exact K.aaB.down_closed ha.1 Finset.inter_subset_left hne
    · intro y hy
      obtain ⟨u, hu, hsu, huy⟩ := ha.2 y (Finset.mem_inter.mp hy).1
      obtain ⟨v, hv, htv, hvy⟩ := hb.2 y (Finset.mem_inter.mp hy).2
      have huv' : (⟨u, hu⟩ : K.faces) = ⟨v, hv⟩ :=
        K.aGt (huy.trans hvy.symm)
      have huv : u = v := congrArg Subtype.val huv'
      subst v
      exact ⟨u, hu, Finset.union_subset_iff.mpr ⟨hsu, htv⟩, huy⟩
  · intro hx
    obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
    exact ⟨mem_space_iff.mpr ⟨a, K.a04
      Finset.subset_union_left ha, hxa⟩,
      mem_space_iff.mpr ⟨a, K.a04
        Finset.subset_union_right ha, hxa⟩⟩
theorem bh1
    {s : Finset E} (hs : s.Nonempty) (hsK : s ∉ K.faces) :
    (K.m6 s).space = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨t, ht, _⟩ := mem_space_iff.mp hx
  obtain ⟨v, hv⟩ := K.aaB.nonempty_of_mem_faces ht.1
  obtain ⟨u, hu, hsu, _⟩ := ht.2 v hv
  exact hsK (K.down_closed hu hsu hs)
theorem cVy
    (L : SimplicialComplex ℝ E) :
    (K.ai9 L).space =
      ⋃ v ∈ L.vertices, (K.m6 {v}).space := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha, q7, hchain, heq⟩ :=
      (K.bD8 t).mp ht.1
    obtain ⟨s, hs, hmin⟩ := a.exists_min_image Finset.card ha
    have hst (u : Finset E) (hu : u ∈ a) : s ⊆ u := by
      rcases hchain s hs u hu with hsu | hus
      · exact hsu
      · exact (Finset.eq_of_subset_of_card_le hus (hmin u hu)).symm.subset
    have hcs : s.centroid ℝ id ∈ t := by
      rw [heq]
      exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
    obtain ⟨r, hr, ⟨v, hvr, hvL⟩, hrs⟩ := ht.2 _ hcs
    have ac3L : (⟨r, hr⟩ : K.faces) = ⟨s, q7 s hs⟩ :=
      K.aGt hrs
    have mVH : r = s := congrArg Subtype.val ac3L
    subst r
    refine mem_iUnion₂.mpr ⟨v, hvL, mem_space_iff.mpr ⟨t, ⟨ht.1, ?_⟩, hxt⟩⟩
    intro y hy
    obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp (heq ▸ hy)
    exact ⟨u, q7 u hu, Finset.singleton_subset_iff.mpr (hst u hu hvr), huy⟩
  · intro hx
    obtain ⟨v, hvL, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    refine mem_space_iff.mpr ⟨t, ⟨ht.1, ?_⟩, hxt⟩
    intro y hy
    obtain ⟨s, hs, hvs, hsy⟩ := ht.2 y hy
    exact ⟨s, hs, ⟨v, hvs (Finset.mem_singleton_self v), hvL⟩, hsy⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem acWS
    {L : SimplicialComplex ℝ E} [Finite L.faces] (hLK : L ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) :
    ∃ r : E → E, (K.ai9 L).n9 r ∧
      MapsTo r (K.ai9 L).space L.space ∧ EqOn r id L.space := by
  classical
  let : Fintype L.faces := Fintype.ofFinite L.faces
  let q (s : Finset E) := s.filter (fun v => v ∈ L.vertices)
  have a7I {s : Finset E} (hs : ∃ v ∈ s, v ∈ L.vertices) : (q s).Nonempty := by
    obtain ⟨v, hv, hvL⟩ := hs
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvL⟩⟩
  have aRd {s : Finset E} (hs : s ∈ K.faces) (nZ : ∃ v ∈ s, v ∈ L.vertices) :
      q s ∈ L.faces := by
    apply kL _ (K.down_closed hs (Finset.filter_subset _ _) (a7I nZ))
    intro v hv
    exact (Finset.mem_filter.mp hv).2
  let v : E → E := fun x =>
    if hx : ∃ s : K.faces, s.val.centroid ℝ id = x then (q hx.choose.val).centroid ℝ id
    else 0
  have hv (s : K.faces) : v (s.val.centroid ℝ id) = (q s.val).centroid ℝ id := by
    dsimp only [v]
    split_ifs with hx
    · have heq : hx.choose = s := K.aGt hx.choose_spec
      rw [heq]
    · exact (hx ⟨s, rfl⟩).elim
  obtain ⟨r, hr, ac3f⟩ := K.aaB.cMj v
  have hrv (s : K.faces) : r (s.val.centroid ℝ id) = (q s.val).centroid ℝ id :=
    (ac3f ((K.cEE _).mpr
      ⟨s.val, s.property, rfl⟩)).trans (hv s)
  have hrN : (K.ai9 L).n9 r :=
    hr.cVI (fun t ht => ⟨t, ht.1, Subset.rfl⟩)
  refine ⟨r, hrN, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha, q7, hchain, heq⟩ :=
      (K.bD8 t).mp ht.1
    have nZ (s : Finset E) (hs : s ∈ a) : ∃ z ∈ s, z ∈ L.vertices := by
      have hcenter : s.centroid ℝ id ∈ t :=
        heq.symm ▸ Finset.mem_image.mpr ⟨s, hs, rfl⟩
      obtain ⟨u, hu, ac3g, hcu⟩ := ht.2 _ hcenter
      have hus : (⟨u, hu⟩ : K.faces) = ⟨s, q7 s hs⟩ := K.aGt hcu
      have hus' : u = s := congrArg Subtype.val hus
      simpa only [hus'] using ac3g
    obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
    have hqm : q m ∈ L.faces := aRd (q7 m hm) (nZ m hm)
    have himage : r '' (t : Set E) ⊆ convexHull ℝ (q m : Set E) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (heq ▸ hz)
      rw [hrv ⟨s, q7 s hs⟩]
      have hsm : s ⊆ m := by
        rcases hchain s hs m hm with h | h
        · exact h
        · exact hmax hs h
      have ac3h : q s ⊆ q m := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hsm hz'.1, hz'.2⟩
      exact convexHull_mono ac3h ((q s).centroid_mem_convexHull (a7I (nZ s hs)))
    apply L.convexHull_subset_space hqm
    apply convexHull_min himage (convex_convexHull ℝ _)
    rw [← hr.image_convexHull ht.1]
    exact mem_image_of_mem r hxt
  · have hrL : L.aaB.n9 r :=
      hr.cVI
        (fun t ht => ⟨t, L.c44 hLK ht, Subset.rfl⟩)
    have heq : EqOn r id L.aaB.space :=
      hrL.c5b
        (L.aaB.wY (ContinuousAffineMap.id ℝ E)) (by
          intro x hx
          obtain ⟨s, hs, hcs⟩ := (L.cEE x).mp hx
          have hqs : q s = s := Finset.filter_eq_self.mpr (fun z hz =>
            L.down_closed hs (Finset.singleton_subset_iff.mpr hz) (Finset.singleton_nonempty z))
          simpa only [hqs, hcs, id_eq] using hrv ⟨s, hLK hs⟩)
    rwa [L.azA.aaN] at heq
end Geometry.SimplicialComplex
end
section
open Set Metric Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem ac3b (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ D) (n : ℕ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.aqi K ∧
      (∀ s ∈ L.faces, s.card ≤ N + 1) ∧
      ∀ s ∈ L.faces, diam (convexHull ℝ (s : Set E)) ≤
        ((N : ℝ) / ((N : ℝ) + 1)) ^ n * D := by
  classical
  induction n with
  | zero => exact ⟨K, hfinite, aqi.refl K, hN, by simpa using hdiam⟩
  | succ n ih =>
    obtain ⟨L, hL, hLK, hLN, hLd⟩ := ih
    let : Fintype L.faces := hL.fintype
    refine ⟨L.aaB, L.buk,
      L.azA.trans hLK,
      L.ks9 hLN, ?_⟩
    intro s hs
    have h := L.ac3a hLN (by positivity) hLd s hs
    simpa only [pow_succ, mul_assoc, mul_left_comm] using h
theorem gRL (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.aqi K ∧
      (∀ s ∈ L.faces, s.card ≤ N + 1) ∧
      ∀ s ∈ L.faces, diam (convexHull ℝ (s : Set E)) ≤ δ := by
  let D := diam K.space
  have hD : 0 ≤ D := diam_nonneg
  have hdiam (s : Finset E) (hs : s ∈ K.faces) :
      diam (convexHull ℝ (s : Set E)) ≤ D :=
    diam_mono (K.convexHull_subset_space hs) (K.adC hfinite).isBounded
  let q : ℝ := (N : ℝ) / ((N : ℝ) + 1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlim : Tendsto (fun n : ℕ => q ^ n * D) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const D
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨L, hL, hLK, hLN, hLd⟩ := K.ac3b hfinite hN hD hdiam n
  exact ⟨L, hL, hLK, hLN, fun s hs => (hLd s hs).trans hn.le⟩
theorem fv8 [Qr E]
    (K : SimplicialComplex ℝ E) (hfinite : K.faces.Finite)
    {ι : Type*} (U : ι → Set K.space) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x : K.space, ∃ i, x ∈ U i) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.aqi K ∧
      ∀ p : E, {p} ∈ L.faces → ∃ i, ∀ x : K.space,
        (x : E) ∈ (L.ags {p}).space → x ∈ U i := by
  classical
  obtain ⟨δ, hδ, ac6⟩ := K.mHB hfinite U hU hcover
  let N := hfinite.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hfinite.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨L, hL, hLK, _, hLd⟩ := K.gRL hfinite hN hδ
  exact ⟨L, hL, hLK, ac6 L hLK hLd⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem ac29 (K : SimplicialComplex ℝ E)
    (hK : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set E)))
    {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {ι : Type*} [Finite ι] [Nonempty ι] (A : ι → E →ᵃ[ℝ] ℝ) :
    ∃ D : SimplicialComplex ℝ E,
      LocallyFinite (fun s : D.faces => convexHull ℝ (s.val : Set E)) ∧
      D.aqi K ∧ (∀ s ∈ D.faces, s.card ≤ N + 1) ∧
      ∀ s ∈ D.faces, ∃ i, ∀ x ∈ convexHull ℝ (s : Set E), ∀ j, A j x ≤ A i x := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let H : Finset (E →ᵃ[ℝ] ℝ) :=
    Finset.univ.biUnion fun i : ι => Finset.univ.image fun j : ι => A j - A i
  obtain ⟨D, hD, hDK, hDN, hDH⟩ :=
    K.rmP hK hN H
  refine ⟨D, hD, hDK, hDN, fun s hs => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image
    (fun i => A i (s.centroid ℝ id)) Finset.univ_nonempty
  refine ⟨i, fun x hx j => ?_⟩
  have hmem : A j - A i ∈ H := Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  have kH := (hDH _ hmem s hs).imp
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
  have aWL : (A j - A i) (s.centroid ℝ id) ≤ 0 :=
    sub_nonpos.mpr (hi j (Finset.mem_univ j))
  exact sub_nonpos.mp (s.fs8
    (D.nonempty_of_mem_faces hs) (A j - A i) kH aWL x hx)
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Polygon
theorem qQl {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) {q : ℝ × ℝ} (hq : q ∈ P.boundary ℝ)
    {U L R : Set (ℝ × ℝ)} (hU : IsOpen U) (hqU : q ∈ U)
    (hL : IsPreconnected L) (hR : IsPreconnected R)
    (hcover : U \ P.boundary ℝ = L ∪ R) :
    (L ⊆ P.inside ∧ R ⊆ P.outside) ∨
      (R ⊆ P.inside ∧ L ⊆ P.outside) := by
  have nk0 : L ⊆ (P.boundary ℝ)ᶜ := by
    intro x hx
    have hx' : x ∈ U \ P.boundary ℝ := hcover.symm ▸ Or.inl hx
    exact hx'.2
  have nk1 : R ⊆ (P.boundary ℝ)ᶜ := by
    intro x hx
    have hx' : x ∈ U \ P.boundary ℝ := hcover.symm ▸ Or.inr hx
    exact hx'.2
  have rJ5 := P.aP6 hP hinj
  have rJ6 := P.c4H hP hinj
  have acTH := P.aDc hP hinj
  have fft := P.iU3 hP hinj
  have hqI : q ∈ closure P.inside := frontier_subset_closure (acTH.symm ▸ hq)
  have hqO : q ∈ closure P.outside := frontier_subset_closure (fft.symm ▸ hq)
  have mJe : ((U ∩ P.inside).Nonempty) := by
    obtain ⟨x, hxU, hxI⟩ := mem_closure_iff.mp hqI U hU hqU
    exact ⟨x, hxU, hxI⟩
  obtain ⟨x, hxU, hxI⟩ := mJe
  have cIG : x ∈ L ∪ R := hcover ▸ ⟨hxU, hxI.1⟩
  have mJf : (U ∩ P.outside).Nonempty := by
    obtain ⟨y, hyU, hyO⟩ := mem_closure_iff.mp hqO U hU hqU
    exact ⟨y, hyU, hyO⟩
  obtain ⟨y, hyU, hyO⟩ := mJf
  have dWH : y ∈ L ∪ R := hcover ▸ ⟨hyU, hyO.1⟩
  have hLs := hL.subset_or_subset rJ5 rJ6 P.bjK
    (nk0.trans P.cwy.subset)
  have hRs := hR.subset_or_subset rJ5 rJ6 P.bjK
    (nk1.trans P.cwy.subset)
  rcases hLs with hLi | hLo <;> rcases hRs with hRi | hRo
  · exact False.elim (Set.disjoint_left.mp P.bjK
      (dWH.elim (fun h => hLi h) (fun h => hRi h)) hyO)
  · exact Or.inl ⟨hLi, hRo⟩
  · exact Or.inr ⟨hRi, hLo⟩
  · exact False.elim (Set.disjoint_left.mp P.bjK hxI
      (cIG.elim (fun h => hLo h) (fun h => hRo h)))
theorem acSG {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) {q : ℝ × ℝ} (hq : q ∈ P.boundary ℝ) :
    ∃ (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (δ : ℝ), 0 < δ ∧ (e q).2 = 0 ∧
      let J := Ioo ((e q).1 - δ) ((e q).1 + δ)
      let U := e ⁻¹' (J ×ˢ Ioo (-δ) δ)
      let L := e ⁻¹' (J ×ˢ Ioo (-δ) 0)
      let R := e ⁻¹' (J ×ˢ Ioo 0 δ)
      (∀ x ∈ U, x ∈ P.boundary ℝ ↔ (e x).2 = 0) ∧
        ((L ⊆ P.inside ∧ R ⊆ P.outside) ∨
          (R ⊆ P.inside ∧ L ⊆ P.outside)) := by
  obtain ⟨e, he, hlocal⟩ := P.rJ7 hP hinj hq
  have ht : ∀ᶠ y in 𝓝 (e q), e.symm y ∈ P.boundary ℝ ↔ y.2 = 0 := by
    have he' : Tendsto e.symm (𝓝 (e q)) (𝓝 q) := by
      simpa only [Homeomorph.symm_apply_apply] using e.symm.continuous.tendsto (e q)
    simpa only [Homeomorph.apply_symm_apply] using he'.eventually hlocal
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ht
  let J := Ioo ((e q).1 - δ) ((e q).1 + δ)
  let U := e ⁻¹' (J ×ˢ Ioo (-δ) δ)
  let L := e ⁻¹' (J ×ˢ Ioo (-δ) 0)
  let R := e ⁻¹' (J ×ˢ Ioo 0 δ)
  have oq (x : ℝ × ℝ) (hx : x ∈ U) :
      x ∈ P.boundary ℝ ↔ (e x).2 = 0 := by
    have hmem : e x ∈ Metric.ball (e q) δ := by
      rw [← Prod.eta (e q), ← ball_prod_same, Real.ball_eq_Ioo,
        Real.ball_eq_Ioo, he, zero_sub, zero_add]
      exact hx
    simpa only [mem_ofPred_eq, Homeomorph.symm_apply_apply] using hball hmem
  have hleft : L ⊆ U := fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans hδ⟩
  have hright : R ⊆ U := fun _ hx => ⟨hx.1, (neg_lt_zero.mpr hδ).trans hx.2.1, hx.2.2⟩
  have hqU : q ∈ U := by
    change (e q).1 ∈ J ∧ (e q).2 ∈ Ioo (-δ) δ
    rw [he]
    exact ⟨⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩, neg_lt_zero.mpr hδ, hδ⟩
  have hcover : U \ P.boundary ℝ = L ∪ R := by
    ext x
    constructor
    · rintro ⟨hxU, hxP⟩
      have hne : (e x).2 ≠ 0 := fun h => hxP ((oq x hxU).mpr h)
      rcases lt_or_gt_of_ne hne with hl | hr
      · exact Or.inl ⟨hxU.1, hxU.2.1, hl⟩
      · exact Or.inr ⟨hxU.1, hr, hxU.2.2⟩
    · rintro (hl | hr)
      · exact ⟨hleft hl, fun hx => hl.2.2.ne ((oq x (hleft hl)).mp hx)⟩
      · exact ⟨hright hr, fun hx => hr.2.1.ne' ((oq x (hright hr)).mp hx)⟩
  exact ⟨e, δ, hδ, he, oq,
    P.qQl hP hinj hq
      ((isOpen_Ioo.prod isOpen_Ioo).preimage e.continuous) hqU
      (e.isPreconnected_preimage.mpr (isPreconnected_Ioo.prod isPreconnected_Ioo))
      (e.isPreconnected_preimage.mpr (isPreconnected_Ioo.prod isPreconnected_Ioo)) hcover⟩
end Polygon
end
section
open Set
open scoped Pointwise
namespace Submodule
variable {E : Type*} [Qb E] [Qw ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def dKE (L : Submodule ℝ E) : E ≃L[ℝ] (↥(Lᗮ) × L) where
  toFun x := (Lᗮ.orthogonalProjectionOnto x, L.orthogonalProjectionOnto x)
  invFun y := (y.1 : E) + (y.2 : E)
  left_inv x := by
    change Lᗮ.starProjection x + L.starProjection x = x
    rw [add_comm, L.starProjection_add_starProjection_orthogonal]
  right_inv y := by
    apply Prod.ext
    · change Lᗮ.orthogonalProjectionOnto ((y.1 : E) + (y.2 : E)) = y.1
      rw [map_add, Lᗮ.orthogonalProjectionOnto_mem_subspace_eq_self,
        L.orthogonalProjectionOnto_orthogonal_apply_eq_zero y.2.property, add_zero]
    · change L.orthogonalProjectionOnto ((y.1 : E) + (y.2 : E)) = y.2
      rw [map_add, L.orthogonalProjectionOnto_apply_of_mem_orthogonal y.1.property,
        L.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]
  map_add' x y := by ext <;> simp only [map_add, Prod.fst_add, Prod.snd_add]
  map_smul' c x := by ext <;> simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
  continuous_toFun := Lᗮ.orthogonalProjectionOnto.continuous.prodMk
    L.orthogonalProjectionOnto.continuous
  continuous_invFun := (continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)
noncomputable def rLZ (L : Submodule ℝ E) (p : E) :
    E ≃ₜ (↥(Lᗮ) × L) where
  toFun x := L.dKE (x - p)
  invFun y := L.dKE.symm y + p
  left_inv x := by
    dsimp only
    rw [ContinuousLinearEquiv.symm_apply_apply, sub_add_cancel]
  right_inv y := by
    dsimp only
    rw [add_sub_cancel_right, ContinuousLinearEquiv.apply_symm_apply]
  continuous_toFun := L.dKE.continuous.comp (continuous_id.sub continuous_const)
  continuous_invFun := L.dKE.symm.continuous.add continuous_const
theorem rL0 (L : Submodule ℝ E) (p : E) (S : Set E) :
    L.rLZ p '' (S + (L : Set E)) =
      (L.cWN p '' S) ×ˢ (univ : Set L) := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx, l, hl, rfl⟩, rfl⟩
    refine ⟨⟨x, hx, ?_⟩, mem_univ _⟩
    change Lᗮ.orthogonalProjectionOnto (x - p) =
      Lᗮ.orthogonalProjectionOnto ((x + l) - p)
    have he : (x + l) - p = (x - p) + l := by abel
    rw [he, map_add, L.orthogonalProjectionOnto_orthogonal_apply_eq_zero hl, add_zero]
  · rintro ⟨⟨x, hx, hn⟩, _⟩
    let l : L := y.2 - L.orthogonalProjectionOnto (x - p)
    refine ⟨x + (l : E), ⟨x, hx, l, l.property, rfl⟩, ?_⟩
    apply Prod.ext
    · change Lᗮ.orthogonalProjectionOnto ((x + (l : E)) - p) = y.1
      have he : (x + (l : E)) - p = (x - p) + l := by abel
      rw [he, map_add, L.orthogonalProjectionOnto_orthogonal_apply_eq_zero l.property, add_zero]
      exact hn
    · change L.orthogonalProjectionOnto ((x + (l : E)) - p) = y.2
      have he : (x + (l : E)) - p = (x - p) + l := by abel
      rw [he, map_add, L.orthogonalProjectionOnto_mem_subspace_eq_self]
      exact add_sub_cancel _ _
end Submodule
end
section
universe w z
open Set Topology
namespace Geometry
theorem ac5G
    {U V ι : Type*} [Qb U] [Qe ℝ U]
    [Qb V] [Qe ℝ V] [Finite ι]
    (D : Set U) (hD : D.Nonempty) (C : ι → Set U)
    (hcompact : ∀ i, Qv (C i)) (hconvex : ∀ i, Convex ℝ (C i))
    (hcover : D = ⋃ i, C i)
    (F : U → V) (A : ι → U →ᴬ[ℝ] V) (hF : ∀ i, EqOn F (A i) (C i)) :
    ∃ S : Set D, S.Finite ∧
      ∀ (X : Type z) [Qd X] (q : X → V), IsLocallyInjective q →
        ∀ (E : Type w) [Qd E] [T2Space E] [Qn E]
          (p : E → X), IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
          ∀ (f : C(D, X)), (∀ u, q (f u) = F u) →
          ∀ (g : C(D, E)), (∀ u, p (g u) = f u) →
          ∀ (r : C(X, X)), (ContinuousMap.id X).HomotopyRel r (range f) →
            (∀ x, r x ∈ range f) →
            (f '' S).ncard < (g '' S).ncard ∧ (g '' S).ncard ≤ S.ncard ∧
              S.ncard - (g '' S).ncard < S.ncard - (f '' S).ncard := by
  obtain ⟨S, hS, hmarks⟩ :=
    ac2i D C hcompact hconvex hcover F A hF
  have lWJ : Qv D := by
    rw [hcover]
    exact isCompact_iUnion hcompact
  let : CompactSpace D := isCompact_iff_compactSpace.mp lWJ
  let : Nonempty D := hD.to_subtype
  refine ⟨S, hS, ?_⟩
  intro X instX q hq E instE idz mOW p hp hcard f hqf g hpg r H hr
  obtain ⟨T, hTp, _, bqc, _, a0, b0, hab0, _, _⟩ :=
    hp.ac5D hcard f g hpg H hr
  have nZ : (range g ∩ T '' range g).Nonempty :=
    ⟨g a0, mem_range_self a0, ⟨g b0, mem_range_self b0, hab0.symm⟩⟩
  have hqp : IsLocallyInjective (q ∘ p) :=
    hq.comp hp.isLocalHomeomorph.isLocallyInjective hp.continuous
  obtain ⟨a, ha, b, hb, hab, hne⟩ := hmarks E (q ∘ p) hqp g
    (fun u => (congrArg q (hpg u)).trans (hqf u)) T
    (fun e => congrArg q (hTp e)) bqc nZ
  have heq : f a = f b := (hpg a).symm.trans
    ((congrArg p hab).trans ((hTp (g b)).trans (hpg b)))
  exact Set.ac5B hS
    (fun u _ => hpg u) ha hb hne heq
theorem fF.ac5q
    {U V : Type*} [Qb U] [Qe ℝ U]
    [Qb V] [Qe ℝ V]
    {F : U → V} {D : Set U} (hF : fF F D) (hD : D.Nonempty) :
    ∃ S : Set D, S.Finite ∧
      ∀ (X : Type z) [Qd X] (q : X → V), IsLocallyInjective q →
        ∀ (E : Type w) [Qd E] [T2Space E] [Qn E]
          (p : E → X), IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
          ∀ (f : C(D, X)), (∀ u, q (f u) = F u) →
          ∀ (g : C(D, E)), (∀ u, p (g u) = f u) →
          ∀ (r : C(X, X)), (ContinuousMap.id X).HomotopyRel r (range f) →
            (∀ x, r x ∈ range f) →
            (f '' S).ncard < (g '' S).ncard ∧ (g '' S).ncard ≤ S.ncard ∧
              S.ncard - (g '' S).ncard < S.ncard - (f '' S).ncard := by
  classical
  obtain ⟨K, hK, hKD, hFK⟩ := hF
  let : Finite K.faces := hK.to_subtype
  choose A hA using fun s : K.faces => hFK s.val s.property
  have hcover : D = ⋃ s : K.faces, convexHull ℝ (s.val : Set U) := by
    rw [← hKD]
    ext x
    simp only [SimplicialComplex.mem_space_iff, mem_iUnion, Subtype.exists, exists_prop]
  exact ac5G D hD
    (fun s : K.faces => convexHull ℝ (s.val : Set U))
    (fun s => s.val.finite_toSet.isCompact_convexHull ℝ)
    (fun s => convex_convexHull ℝ (s.val : Set U)) hcover F A hA
end Geometry
end
section
open Set
open scoped Topology
namespace Geometry.SimplicialComplex
section Incidence
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
def d0U (K : SimplicialComplex 𝕜 E) (n : ℕ) (s : Finset E) : Prop :=
  ∃ t ∈ K.faces, ∃ u ∈ K.faces,
    s ⊆ t ∧ s ⊆ u ∧ t.card = n + 1 ∧ u.card = n + 1 ∧ t ≠ u
end Incidence
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem ac5s (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces,
      s ⊆ t ∧ t.card = Module.finrank ℝ E + 1)
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (nZ : (U ∩ K.space).Nonempty)
    (hpair : ∀ s ∈ K.faces, s.card = Module.finrank ℝ E →
      (convexHull ℝ (s : Set E) ∩ U).Nonempty →
        K.d0U (Module.finrank ℝ E) s) : U ⊆ K.space := by
  classical
  let S : Set (Finset E) := {s | s ∈ K.faces ∧ s.card < Module.finrank ℝ E}
  have hS : S.Finite := hfinite.subset (fun _ hs => hs.1)
  let : Finite S := hS.to_subtype
  let A : S → AffineSubspace ℝ E := fun s => affineSpan ℝ (s.val : Set E)
  have hA : ∀ s, Module.finrank ℝ (A s).direction + 1 < Module.finrank ℝ E := by
    intro s
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces s.property.1)
    have hc : s.val.card = (s.val.card - 1) + 1 := by omega
    change Module.finrank ℝ (affineSpan ℝ (s.val : Set E)).direction + 1 < _
    rw [K.bzb s.property.1 hc]
    have hslt := s.property.2
    omega
  have ac5t : (U ∩ interior K.space).Nonempty := by
    obtain ⟨x, hxU, hxK⟩ := nZ
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxK
    obtain ⟨t, ht, hst, htcard⟩ := hpure s hs
    let b := (K.indep ht).bY5 htcard
    have hnonempty : (interior (convexHull ℝ (t : Set E))).Nonempty := by
      apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      simpa [b] using b.tot
    have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono hst hxs
    have an3 : x ∈ closure (interior (convexHull ℝ (t : Set E))) := by
      rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hnonempty]
      exact subset_closure hxt
    obtain ⟨y, hyU, aB5⟩ := mem_closure_iff.mp an3 U hU hxU
    exact ⟨y, hyU, interior_mono (K.convexHull_subset_space ht) aB5⟩
  apply (K.adC hfinite).isClosed.acWP
    hU hconv ac5t A hA
  intro x hxU hxK hxA
  obtain ⟨s, hs, hxs⟩ := K.aYl hfinite hxK
  have hscard : Module.finrank ℝ E ≤ s.card := by
    by_contra h
    have cQ : s ∈ S := ⟨hs, not_le.mp h⟩
    apply hxA
    exact mem_iUnion.mpr ⟨⟨s, cQ⟩,
      convexHull_subset_affineSpan _ (intrinsicInterior_subset hxs)⟩
  obtain ⟨v, hv, hsv, hvcard⟩ := hpure s hs
  have hsle := Finset.card_le_card hsv
  by_cases ac5u : s.card = Module.finrank ℝ E + 1
  · exact K.fwq hs ac5u hxs
  · have rOp : s.card = Module.finrank ℝ E := by omega
    obtain ⟨t, ht, u, hu, hst, hsu, htcard, hucard, htu⟩ :=
      hpair s hs rOp ⟨x, intrinsicInterior_subset hxs, hxU⟩
    exact K.fte rOp ht hu htcard hucard hst hsu htu hxs
theorem rN6 (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces,
      s ⊆ t ∧ t.card = Module.finrank ℝ E + 1)
    {x : E} (hx : x ∈ K.space)
    (hpair : ∀ s ∈ K.faces, s.card = Module.finrank ℝ E →
      x ∈ convexHull ℝ (s : Set E) → K.d0U (Module.finrank ℝ E) s) :
    x ∈ interior K.space := by
  classical
  let T := hfinite.toFinset.filter (fun s => s.card = Module.finrank ℝ E ∧
    ¬K.d0U (Module.finrank ℝ E) s)
  let B : Set E := ⋃ s ∈ T, convexHull ℝ (s : Set E)
  have hB : IsClosed B :=
    (T.finite_toSet.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hxB : x ∉ B := by
    intro h
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp h
    obtain ⟨hsK, hcard, hnot⟩ := Finset.mem_filter.mp hs
    exact hnot (hpair s (hfinite.mem_toFinset.mp hsK) hcard hxs)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hB.isOpen_compl.mem_nhds hxB)
  have hcover : Metric.ball x r ⊆ K.space := by
    apply K.ac5s hfinite hpure Metric.isOpen_ball
      (convex_ball x r) ⟨x, Metric.mem_ball_self hr, hx⟩
    intro s hs hcard nZ
    by_contra hnot
    obtain ⟨y, bzl, azk⟩ := nZ
    apply hball azk
    exact mem_iUnion₂.mpr ⟨s,
      Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr hs, hcard, hnot⟩, bzl⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds x hr) hcover)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.aIv
variable {E : Type*} [Qb E] [Qe ℝ E]
def bX7 (P : aIv E) (c : ℝ) : aIv E where
  carrier := P.carrier
  height := P.height - AffineMap.const ℝ E c
  aDx := fun d => P.aDx (d + c)
  presentation d := by
    change aP9
      (P.carrier ∩ {x | P.height x - c = d}) (P.aDx (d + c))
    simpa only [sub_eq_iff_eq_add] using P.presentation (d + c)
  finite_support := by
    change ((fun d : ℝ => d + c) ⁻¹' Function.support P.aDx).Finite
    exact P.finite_support.preimage (fun _ _ _ _ h => add_right_cancel h)
@[simp] theorem njL (P : aIv E) (c : ℝ) :
    (P.bX7 c).carrier = P.carrier := rfl
@[simp] theorem koJ (P : aIv E) (c : ℝ) (x : E) :
    (P.bX7 c).height x = P.height x - c := rfl
@[simp] theorem abSy (P : aIv E) (c d : ℝ) :
    (P.bX7 c).aDx d = P.aDx (d + c) := rfl
@[simp] theorem abSz (P : aIv E) (c : ℝ) :
    (P.bX7 c).complexity = P.complexity := by
  classical
  unfold complexity
  refine Finset.sum_bij (fun d _ => d + c) ?_ ?_ ?_ ?_
  · intro d hd
    exact P.finite_support.mem_toFinset.mpr
      ((P.bX7 c).finite_support.mem_toFinset.mp hd)
  · intro d _ e _ h
    exact add_right_cancel h
  · intro d hd
    have hmem : d - c ∈ (P.bX7 c).finite_support.toFinset := by
      apply (P.bX7 c).finite_support.mem_toFinset.mpr
      change P.aDx (d - c + c) ≠ 0
      simpa only [sub_add_cancel, Function.mem_support] using P.finite_support.mem_toFinset.mp hd
    exact ⟨d - c, hmem, sub_add_cancel d c⟩
  · exact fun _ _ => rfl
end Geometry.aIv
end
section
open Set
namespace AffineMap
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem rGY (A : E →ᵃ[ℝ] ℝ)
    {v : E} (hv : A.linear v = 1) (t a : ℝ) (x : E) :
    A (x + (t * a) • v) = t * a + A x := by
  rw [add_comm x]
  change A ((t * a) • v +ᵥ x) = t * a + A x
  rw [A.map_vadd, map_smul, hv]
  change t * a * 1 + A x = t * a + A x
  rw [mul_one]
theorem acKM (A : E →ᵃ[ℝ] ℝ)
    {v x : E} (hv : A.linear v = 1) {t a : ℝ} (ht : t ≠ 0)
    (hfix : x + (t * a) • v = x) : a = 0 := by
  have h := A.rGY hv t a x
  rw [hfix] at h
  have hmul : t * a = 0 := add_right_cancel (h.symm.trans (zero_add (A x)).symm)
  exact (mul_eq_zero.mp hmul).resolve_left ht
end AffineMap
namespace Geometry
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.acKN
    {f : E → E} {g : E → ℝ} {s : Set E}
    (hf : fF f s) (A : E →ᵃ[ℝ] ℝ)
    {v : E} (hv : A.linear v = 1) {t : ℝ} (ht : t ≠ 0)
    (oA : ∀ x ∈ s, f x = x + (t * g x) • v) :
    fF g s := by
  obtain ⟨K, hK, rfl, q7⟩ := hf
  let B : E →ᴬ[ℝ] ℝ := ⟨A, A.continuous_of_finiteDimensional⟩
  refine ⟨K, hK, rfl, fun r hr => ?_⟩
  obtain ⟨L, hL⟩ := q7 r hr
  refine ⟨t⁻¹ • (B.comp L - B), fun x hx => ?_⟩
  change g x = t⁻¹ * (A (L x) - A x)
  rw [← hL hx, oA x (SimplicialComplex.convexHull_subset_space hr hx),
    A.rGY hv, add_sub_cancel_right]
  rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F]
theorem zV {K L : SimplicialComplex ℝ E} (hKL : K ≤ L) :
    K.space ⊆ L.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  exact L.convexHull_subset_space (hKL hs) hxs
variable [FiniteDimensional ℝ E] [Qr F]
  {K : SimplicialComplex ℝ E} {f : E → F}
theorem n9.rHv (hf : K.n9 f)
    (hinj : InjOn f K.space) {K₀ : SimplicialComplex ℝ E} {L₀ : SimplicialComplex ℝ F}
    (hK₀ : K₀ ≤ K)
    (q7 : L₀.faces = (fun s : Finset E => s.image f) '' K₀.faces) :
    L₀.space = f '' K₀.space ∧ L₀.vertices = f '' K₀.vertices := by
  have hf₀ : K₀.n9 f := fun s hs => hf s (hK₀ hs)
  have b2m : InjOn f K₀.space := hinj.mono (zV hK₀)
  have he : L₀ = hf₀.afc b2m := by
    ext s
    rw [q7, hf₀.aq0 b2m]
  rw [he]
  exact ⟨hf₀.akX b2m, hf₀.aTS b2m⟩
variable [Qr E]
theorem n9.rHt (hf : K.n9 f)
    (hinj : InjOn f K.space) {s : Finset E} (hs : s ∈ K.faces) :
    ((hf.afc hinj).ags (s.image f)).space =
      f '' (K.ags s).space :=
  (hf.rHv hinj (K.geg s)
    (hf.rHw hinj hs)).1
theorem n9.gVo (hf : K.n9 f)
    (hinj : InjOn f K.space) {s : Finset E} (hs : s ∈ K.faces) :
    ((hf.afc hinj).aaQ (s.image f)).space = f '' (K.aaQ s).space ∧
      ((hf.afc hinj).aaQ (s.image f)).vertices = f '' (K.aaQ s).vertices :=
  hf.rHv hinj (fun _ ht => ht.1)
    (hf.acL7 hinj hs)
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.gc9
    {f g : E → ℝ} {S : Set E} (hf : fF f S)
    (hg : fF g S) (hgn : ∀ x ∈ S, 0 ≤ g x)
    (hzero : ∀ x ∈ S, g x = 0 → f x ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, f x ≤ C * g x := by
  classical
  obtain ⟨K, hK, hKs, hKf⟩ := hf
  obtain ⟨L, hL, hLs, hLg⟩ := hg
  obtain ⟨R, hR, hRK, hRL⟩ := K.dgp L hK hL
    (hKs.trans hLs.symm)
  have hRs : R.space = S := hRK.aaN.trans hKs
  have hRf := hRK.a50 hKf
  have hRg := hRL.a50 hLg
  let V := hR.toFinset.biUnion id
  let M : ℝ := ∑ v ∈ V, max (f v / g v) 0
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  have hratio (v : E) (hv : v ∈ V) : f v / g v ≤ 1 + M := by
    have hm : max (f v / g v) 0 ≤ M :=
      Finset.single_le_sum (f := fun v => max (f v / g v) 0)
        (fun _ _ => le_max_right _ _) hv
    exact (le_max_left _ _).trans (hm.trans (by linarith))
  have crn (v : E) (hv : v ∈ V) (hvS : v ∈ S) : f v ≤ (1 + M) * g v := by
    by_cases hgv : g v = 0
    · rw [hgv, mul_zero]
      exact hzero v hvS hgv
    · exact (div_le_iff₀ (lt_of_le_of_ne (hgn v hvS) (Ne.symm hgv))).mp (hratio v hv)
  refine ⟨1 + M, by linarith, fun x hx => ?_⟩
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp (hRs.symm.subset hx)
  obtain ⟨a, ha⟩ := hRf s hs
  obtain ⟨b, hb⟩ := hRg s hs
  let A : E →ᵃ[ℝ] ℝ := a.toAffineMap - (1 + M) • b.toAffineMap
  have hA (v : E) (hv : v ∈ s) : A v ≤ 0 := by
    have hvV : v ∈ V := Finset.mem_biUnion.mpr ⟨s, hR.mem_toFinset.mpr hs, hv⟩
    have hvS : v ∈ S := hRs.subset (R.subset_space hs hv)
    have hvh := subset_convexHull ℝ (s : Set E) hv
    change a v - (1 + M) * b v ≤ 0
    rw [← ha hvh, ← hb hvh]
    exact sub_nonpos.mpr (crn v hvV hvS)
  have hxA : A x ≤ 0 := convexHull_min hA ((convex_Iic (0 : ℝ)).affine_preimage A) hxs
  change a x - (1 + M) * b x ≤ 0 at hxA
  rw [← ha hxs, ← hb hxs] at hxA
  exact sub_nonpos.mp hxA
theorem fF.rF6
    {f g : E → ℝ} {S : Set E} (hf : fF f S)
    (hg : fF g S) (hgn : ∀ x ∈ S, 0 ≤ g x)
    (hzero : ∀ x ∈ S, g x = 0 → f x ≤ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 ε, ∀ x ∈ S, 0 < g x → t * f x < g x := by
  obtain ⟨C, hC, hbound⟩ := hf.gc9 hg hgn hzero
  let ε := 1 / (C + 1)
  have hε : 0 < ε := one_div_pos.mpr (by linarith)
  have hεC : ε * C < 1 := by
    have heq : ε * C = C / (C + 1) := by dsimp [ε]; ring
    rw [heq]
    exact (div_lt_one (by linarith : 0 < C + 1)).mpr (by linarith)
  refine ⟨ε, hε, fun t ht x hx hgx => ?_⟩
  have htC : t * C < 1 :=
    (mul_le_mul_of_nonneg_right ht.2 hC.le).trans_lt hεC
  calc
    t * f x ≤ t * (C * g x) := mul_le_mul_of_nonneg_left (hbound x hx) ht.1
    _ = (t * C) * g x := (mul_assoc _ _ _).symm
    _ < 1 * g x := mul_lt_mul_of_pos_right htC hgx
    _ = g x := one_mul _
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F] [FiniteDimensional ℝ F]
theorem mHh
    {ι : Type*} [Finite ι] (T : ι → Finset F) :
    ∃ J : SimplicialComplex ℝ F, J.faces.Finite ∧
      J.space = ⋃ i, convexHull ℝ (T i : Set F) ∧
      ∀ s ∈ J.faces, ∃ i, convexHull ℝ (s : Set F) ⊆ convexHull ℝ (T i : Set F) := by
  classical
  let B : ι → Set (Finset F) := fun i =>
    {t | t ⊆ T i ∧ AffineIndependent ℝ ((↑) : t → F)}
  have hB (i : ι) : (B i).Finite := (T i).powerset.finite_toSet.subset
    (fun t ht => Finset.mem_powerset.mpr ht.1)
  let : ∀ i, Finite (B i) := fun i => (hB i).to_subtype
  obtain ⟨J, hJ, hJs, q7⟩ := dtt
    (fun p : Σ i, B i => p.2.val) (fun p => p.2.property.2)
  refine ⟨J, hJ, hJs.trans ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨p, hxp⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨p.1,
        convexHull_mono (Finset.coe_subset.mpr p.2.property.1) hxp⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      rw [convexHull_eq_union] at hxi
      simp only [mem_iUnion] at hxi
      obtain ⟨t, ht, hind, hxt⟩ := hxi
      exact mem_iUnion.mpr ⟨⟨i, ⟨t, Finset.coe_subset.mp ht, hind⟩⟩, hxt⟩
  · intro s hs
    obtain ⟨p, hsp⟩ := q7 s hs
    exact ⟨p.1, hsp.trans (convexHull_mono (Finset.coe_subset.mpr p.2.property.1))⟩
theorem n9.a9z
    {K : SimplicialComplex ℝ E} {f : E → F} (hf : K.n9 f)
    (hK : K.faces.Finite) :
    ∃ J : SimplicialComplex ℝ F, J.faces.Finite ∧ J.space = f '' K.space ∧
      ∀ t ∈ J.faces, ∃ s ∈ K.faces,
        convexHull ℝ (t : Set F) ⊆ f '' convexHull ℝ (s : Set E) ∧ t.card ≤ s.card := by
  classical
  let : Finite K.faces := hK.to_subtype
  obtain ⟨J, hJ, hJs, q7⟩ := mHh
    (fun s : K.faces => s.val.image f)
  have him (s : K.faces) :
      convexHull ℝ (s.val.image f : Set F) = f '' convexHull ℝ (s.val : Set E) := by
    rw [Finset.coe_image]
    exact (hf.image_convexHull s.property).symm
  refine ⟨J, hJ, ?_, ?_⟩
  · rw [hJs]
    ext y
    constructor
    · intro hy
      obtain ⟨s, hys⟩ := mem_iUnion.mp hy
      rw [him s] at hys
      obtain ⟨x, hx, rfl⟩ := hys
      exact mem_image_of_mem f (K.convexHull_subset_space s.property hx)
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      apply mem_iUnion.mpr
      refine ⟨⟨s, hs⟩, ?_⟩
      rw [him]
      exact mem_image_of_mem f hxs
  · intro t ht
    obtain ⟨s, hts⟩ := q7 t ht
    have hspan : (t : Set F) ⊆ affineSpan ℝ (s.val.image f : Set F) :=
      (subset_convexHull ℝ _).trans (hts.trans (convexHull_subset_affineSpan _))
    have hcard : t.card ≤ s.val.card :=
      ((J.indep ht).card_le_card_of_subset_affineSpan hspan).trans Finset.card_image_le
    exact ⟨s.val, s.property, (him s) ▸ hts, hcard⟩
end Geometry.SimplicialComplex
namespace Geometry
theorem fF.a9z
    {E F : Type*} [Qb E] [Qe ℝ E]
    [Qb F] [Qe ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {S : Set E} (hf : fF f S) :
    ∃ J : SimplicialComplex ℝ F, J.faces.Finite ∧ J.space = f '' S := by
  obtain ⟨K, hK, rfl, hfK⟩ := hf
  obtain ⟨J, hJ, hJs, _⟩ := hfK.a9z hK
  exact ⟨J, hJ, hJs⟩
end Geometry
end
section
open Set Geometry
open scoped NNReal BigOperators
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F]
theorem n9.exists_lipschitzOnWith {K : SimplicialComplex ℝ E} {f : E → F}
    (hf : K.n9 f) (hK : K.faces.Finite) (hcv : Convex ℝ K.space) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K.space := by
  classical
  let := hK.fintype
  choose a ha using fun s : K.faces => hf s.val s.property
  let L : ℝ≥0 := ∑ s : K.faces, ‖(a s).contLinear‖₊
  refine ⟨L, hcv.niT (hf.continuousOn hK)
    (fun s : K.faces => convexHull ℝ (s.val : Set E))
    (fun s => s.val.finite_toSet.isClosed_convexHull ℝ) ?_ ?_⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hxs⟩
  · intro s
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [ha s hx.2, ha s hy.2, dist_eq_norm, dist_eq_norm]
    have heq : (a s).contLinear (x - y) = a s x - a s y :=
      (a s).contLinear_map_vsub x y
    rw [← heq]
    have hL : ‖(a s).contLinear‖ ≤ (L : ℝ) := by
      have hL' : ‖(a s).contLinear‖₊ ≤ L :=
        Finset.single_le_sum (f := fun i : K.faces => ‖(a i).contLinear‖₊)
          (fun _ _ => bot_le) (Finset.mem_univ s)
      exact_mod_cast hL'
    exact ((a s).contLinear.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
end Geometry.SimplicialComplex
namespace Geometry
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F]
theorem fF.exists_lipschitzOnWith {f : E → F} {s : Set E}
    (hf : fF f s) (hcv : Convex ℝ s) :
    ∃ L : ℝ≥0, LipschitzOnWith L f s := by
  obtain ⟨K, hK, rfl, q7⟩ := hf
  exact q7.exists_lipschitzOnWith hK hcv
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem fF.cdm {f : E → ℝ} {S : Set E}
    (hf : fF f S) :
    fF (fun x => max 0 (f x)) S := by
  classical
  obtain ⟨K, hK, rfl, q7⟩ := hf
  let : Fintype K.faces := hK.fintype
  choose A hA using fun s : K.faces => q7 s.val s.property
  let H : Finset (E →ᵃ[ℝ] ℝ) := Finset.univ.image fun s : K.faces => (A s).toAffineMap
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨L, hL, hLK, _, hLH⟩ := K.bNi hK hN H
  refine ⟨L, hL, hLK.aaN, fun s hs => ?_⟩
  obtain ⟨t, ht, hst⟩ := hLK.bDU s hs
  let i : K.faces := ⟨t, ht⟩
  have hmem : (A i).toAffineMap ∈ H := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rcases hLH _ hmem s hs with atw | hnonneg
  · refine ⟨ContinuousAffineMap.const ℝ E (0 : ℝ), fun x hx => ?_⟩
    change max 0 (f x) = 0
    rw [hA i (hst hx)]
    exact max_eq_left (atw x hx)
  · refine ⟨A i, fun x hx => ?_⟩
    change max 0 (f x) = A i x
    rw [hA i (hst hx)]
    exact max_eq_right (hnonneg x hx)
end Geometry
end
section
open Set AbstractSimplicialComplex
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qw ℝ E]
  [FiniteDimensional ℝ E] [Qr E] [Qb F] [Qe ℝ F]
theorem acKr (K : SimplicialComplex ℝ E)
    (hK : AffineIndependent ℝ ((↑) : K.vertices → E)) {p : E}
    (hp : {p} ∈ K.faces) (Q : E →L[ℝ] F)
    (hQ : InjOn Q (K.ags {p}).space) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ (K.ags {p}).space,
      ∀ y ∈ (K.ags {p}).space, c * ‖x - y‖ ≤ ‖Q x - Q y‖ := by
  let L := (affineSpan ℝ (({p} : Finset E) : Set E)).direction
  have hL : L = ⊥ := by simp [L, direction_affineSpan]
  have hpA : p ∈ affineSpan ℝ (({p} : Finset E) : Set E) := by simp
  let a := L.cWN p
  have ha (x : E) : (a x : E) = x - p := by
    change Lᗮ.starProjection (x - p) = x - p
    apply Submodule.starProjection_eq_self_iff.mpr
    simp [hL]
  let S := (K.ags {p}).space
  let N := a '' S
  let R : ↥(Lᗮ) →L[ℝ] F := Q.comp Lᗮ.subtypeL
  have hlin := K.iZq hK hp hpA
  let : Finite (K.aaQ {p}).vertices :=
    finite_of_fin_dim_affineIndependent ℝ hlin.affineIndependent
  let v := K.koL hK hp hpA
  have hN : N = v.cone.space := K.m7v hK hp hpA
  have hR : InjOn R N := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    change Q (a x : E) = Q (a y : E) at he
    rw [ha, ha, map_sub, map_sub, sub_left_inj] at he
    exact congrArg a (hQ hx hy he)
  obtain ⟨c, hc, hb⟩ := v.rHl hlin R (hN ▸ hR)
  refine ⟨c, hc, fun x hx y hy => ?_⟩
  have h := hb (a x) (hN ▸ mem_image_of_mem a hx) (a y) (hN ▸ mem_image_of_mem a hy)
  have hnorm : ‖a x - a y‖ = ‖x - y‖ := by
    change ‖(a x : E) - (a y : E)‖ = ‖x - y‖
    rw [ha, ha, sub_sub_sub_cancel_right]
  have hout : R (a x) - R (a y) = Q x - Q y := by
    change Q (a x : E) - Q (a y : E) = Q x - Q y
    rw [ha, ha, map_sub, map_sub, sub_sub_sub_cancel_right]
  rwa [hnorm, hout] at h
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Submodule
variable {E : Type*} [Qb E] [Qw ℝ E]
  [FiniteDimensional ℝ E]
abbrev ktY (U : Submodule ℝ E) (S : Set E) :=
  {K : U.d0V // K.val.subspace.aHD S}
end Submodule
namespace AbstractSimplicialComplex
end AbstractSimplicialComplex
end
section
open Set Geometry
namespace bD2
def aZk (a b : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (a * q.2 + b7O a b (q.1 - q.2), q.2)
noncomputable def nkE {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := aZk a b
  invFun q := (q.2 + b7O a⁻¹ b⁻¹ (q.1 - a * q.2), q.2)
  left_inv q := by
    refine Prod.ext ?_ (by rfl)
    change q.2 + b7O a⁻¹ b⁻¹ (a * q.2 + b7O a b (q.1 - q.2) - a * q.2) = q.1
    rw [add_sub_cancel_left, rIy ha hb]
    ring
  right_inv q := by
    refine Prod.ext ?_ (by rfl)
    change a * q.2 + b7O a b (q.2 + b7O a⁻¹ b⁻¹ (q.1 - a * q.2) - q.2) = q.1
    rw [add_sub_cancel_left]
    have h := rIy (inv_pos.mpr ha) (inv_pos.mpr hb) (q.1 - a * q.2)
    simp only [inv_inv] at h
    rw [h]
    ring
  continuous_toFun :=
    ((continuous_const.mul continuous_snd).add
      ((mLF a b).comp (continuous_fst.sub continuous_snd))).prodMk continuous_snd
  continuous_invFun :=
    (continuous_snd.add ((mLF a⁻¹ b⁻¹).comp
      (continuous_fst.sub (continuous_const.mul continuous_snd)))).prodMk continuous_snd
theorem rJx {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    StrictMono (fun s => (aZk a b (s, t)).1) := by
  intro x y hxy
  change a * t + b7O a b (x - t) < a * t + b7O a b (y - t)
  linarith [qV3 ha hb (sub_lt_sub_right hxy t)]
theorem nkF (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    aZk a b (0, t) = (0, t) := by
  refine Prod.ext ?_ (by rfl)
  change a * t + b7O a b (0 - t) = 0
  rw [e1G a b (sub_nonpos.mpr ht)]
  ring
theorem nkG (a b : ℝ) {t : ℝ} (ht : t ≤ 1) :
    aZk a b (1, t) = (a * t + b * (1 - t), t) := by
  refine Prod.ext ?_ (by rfl)
  change a * t + b7O a b (1 - t) = a * t + b * (1 - t)
  rw [e1H a b (sub_nonneg.mpr ht)]
theorem acQU (a b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    aZk a b (s, 0) = (b * s, 0) := by
  refine Prod.ext ?_ (by rfl)
  change a * 0 + b7O a b (s - 0) = b * s
  rw [mul_zero, zero_add, sub_zero, e1H a b hs]
theorem acQV (a b : ℝ) {s : ℝ} (hs : s ≤ 1) :
    aZk a b (s, 1) = (a * s, 1) := by
  refine Prod.ext ?_ (by rfl)
  change a * 1 + b7O a b (s - 1) = a * s
  rw [e1G a b (sub_nonpos.mpr hs)]
  ring
theorem nkH (a b : ℝ)
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (hK : K.faces.Finite) :
    fF (aZk a b) K.space := by
  classical
  let X : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let Y : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let A := (X - Y).toAffineMap
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset (ℝ × ℝ)) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨L, hL, hLK, _, hLA⟩ :=
    K.bNi hK hN {A}
  refine ⟨L, hL, hLK.aaN, fun s hs => ?_⟩
  rcases hLA A (Finset.mem_singleton_self A) s hs with hlo | hhi
  · refine ⟨(a • X).prod Y, fun q hq => ?_⟩
    refine Prod.ext ?_ (by rfl)
    change a * q.2 + b7O a b (q.1 - q.2) = a * q.1
    have hqA : q.1 - q.2 ≤ 0 := hlo q hq
    rw [e1G a b hqA]
    ring
  · refine ⟨(a • Y + b • (X - Y)).prod Y, fun q hq => ?_⟩
    refine Prod.ext ?_ (by rfl)
    change a * q.2 + b7O a b (q.1 - q.2) = a * q.2 + b * (q.1 - q.2)
    have hqA : 0 ≤ q.1 - q.2 := hhi q hq
    rw [e1H a b hqA]
theorem acQW {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    aZk a b '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      {q : ℝ × ℝ | q.2 ∈ Icc 0 1 ∧ 0 ≤ q.1 ∧ q.1 ≤ a * q.2 + b * (1 - q.2)} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hmono := (rJx ha hb p.2).monotone
    have hlo := hmono hp.1.1
    have hhi := hmono hp.1.2
    dsimp only at hlo hhi
    rw [nkF a b hp.2.1] at hlo
    rw [nkG a b hp.2.2] at hhi
    exact ⟨hp.2, hlo, hhi⟩
  · rintro ⟨hqt, hqx, h9d⟩
    let p := (nkE ha hb).symm q
    have hpq : aZk a b p = q := (nkE ha hb).apply_symm_apply q
    have hpt : p.2 = q.2 := rfl
    have hmono := rJx ha hb p.2
    have hleft : (aZk a b (0, p.2)).1 ≤ (aZk a b (p.1, p.2)).1 := by
      rw [nkF a b (hpt ▸ hqt.1), Prod.mk.eta, hpq]
      exact hqx
    have hright : (aZk a b (p.1, p.2)).1 ≤ (aZk a b (1, p.2)).1 := by
      rw [nkG a b (hpt ▸ hqt.2), Prod.mk.eta, hpq, hpt]
      exact h9d
    exact ⟨p, ⟨⟨hmono.le_iff_le.mp hleft, hmono.le_iff_le.mp hright⟩, hpt ▸ hqt⟩, hpq⟩
end bD2
end
section
open Set Filter
open scoped Topology
namespace Polygon
variable {E : Type*} [Qb E] [Qe ℝ E] {n : ℕ}
theorem acRI (P : Polygon E n)
    (U : Fin n → Set E) (hU : ∀ i, IsOpen (U i)) (hPU : ∀ i, P i ∈ U i)
    (m : Fin n → ℝ) (hm : ∀ i, m i ∈ Ioo (0 : ℝ) 1) :
    ∃ α β : Fin n → ℝ, ∀ i,
      α i ∈ Ioo 0 (m i) ∧ β i ∈ Ioo (m i) 1 ∧
      P.atc α i ∈ U i ∧ P.atc β i ∈ U (finRotate n i) ∧
      segment ℝ (P.atc α i) (P.atc β i) =
        AffineMap.lineMap (P i) (P (finRotate n i)) '' Icc (α i) (β i) ∧
      P.atc m i ∈ segment ℝ (P.atc α i) (P.atc β i) ∧
      segment ℝ (P.atc α i) (P.atc β i) ⊆
        AffineMap.lineMap (P i) (P (finRotate n i)) '' Ioo (0 : ℝ) 1 := by
  have hleft (i : Fin n) : ∃ a ∈ Ioo 0 (m i),
      AffineMap.lineMap (P i) (P (finRotate n i)) a ∈ U i := by
    have iJ : ∀ᶠ r : ℝ in 𝓝[>] 0,
        AffineMap.lineMap (P i) (P (finRotate n i)) r ∈ U i :=
      AffineMap.lineMap_continuous.continuousWithinAt.eventually_mem
        (by simpa only [AffineMap.lineMap_apply_zero] using (hU i).mem_nhds (hPU i))
    obtain ⟨a, haU, ha⟩ := (iJ.and (Ioo_mem_nhdsGT (hm i).1)).exists
    exact ⟨a, ha, haU⟩
  have hright (i : Fin n) : ∃ b ∈ Ioo (m i) 1,
      AffineMap.lineMap (P i) (P (finRotate n i)) b ∈ U (finRotate n i) := by
    have iJ : ∀ᶠ r : ℝ in 𝓝[<] 1,
        AffineMap.lineMap (P i) (P (finRotate n i)) r ∈ U (finRotate n i) :=
      AffineMap.lineMap_continuous.continuousWithinAt.eventually_mem
        (by simpa only [AffineMap.lineMap_apply_one] using
          (hU (finRotate n i)).mem_nhds (hPU (finRotate n i)))
    obtain ⟨b, hbU, hb⟩ := (iJ.and (Ioo_mem_nhdsLT (hm i).2)).exists
    exact ⟨b, hb, hbU⟩
  choose α hα hαU using hleft
  choose β hβ hβU using hright
  refine ⟨α, β, fun i => ?_⟩
  have heq : segment ℝ (P.atc α i) (P.atc β i) =
      AffineMap.lineMap (P i) (P (finRotate n i)) '' Icc (α i) (β i) := by
    change segment ℝ (AffineMap.lineMap _ _ (α i)) (AffineMap.lineMap _ _ (β i)) = _
    rw [← image_segment ℝ, segment_eq_Icc ((hα i).2.trans (hβ i).1).le]
  refine ⟨hα i, hβ i, hαU i, hβU i, heq, ?_, ?_⟩
  · rw [heq]
    exact mem_image_of_mem _ ⟨(hα i).2.le, (hβ i).1.le⟩
  · rw [heq]
    apply image_mono
    intro r hr
    exact ⟨(hα i).1.trans_le hr.1, hr.2.trans_lt (hβ i).2⟩
end Polygon
end
section
open Set Geometry
namespace Homeomorph
variable {E F G : Type*} [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F]
  [Qb G] [Qe ℝ G]
  {s : Set E} {t : Set F} {u : Set G}
def f8 (e : s ≃ₜ t) : Prop :=
  ∃ f : E → F, fF f s ∧ ∀ x : s, (e x : F) = f x
theorem f8.symm [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {e : s ≃ₜ t} (he : e.f8) : e.symm.f8 := by
  classical
  obtain ⟨f, hf, he⟩ := he
  let g : F → E := fun y => if hy : y ∈ t then e.symm ⟨y, hy⟩ else 0
  have hg (y : t) : g y = (e.symm y : E) := by simp [g, y.property]
  have hleft : LeftInvOn g f s := by
    intro x hx
    rw [← he ⟨x, hx⟩, hg, e.symm_apply_apply]
  have himage : f '' s = t := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← he ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← he, e.apply_symm_apply]
  refine ⟨g, ?_, fun y => (hg y).symm⟩
  rw [← himage]
  exact hf.inverse hleft
theorem f8.trans [FiniteDimensional ℝ F]
    {e : s ≃ₜ t} {d : t ≃ₜ u} (he : e.f8) (hd : d.f8) :
    (e.trans d).f8 := by
  obtain ⟨f, hf, he⟩ := he
  obtain ⟨g, hg, hd⟩ := hd
  have hmap : MapsTo f s t := by
    intro x hx
    rw [← he ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  refine ⟨g ∘ f, hg.comp hf hmap, ?_⟩
  intro x
  change (d (e x) : G) = g (f x)
  rw [hd, he]
theorem cD4 {s t : Set E} (h : s = t)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hs : K.space = s) :
    (Homeomorph.setCongr h).f8 := by
  refine ⟨id, ⟨K, hK, hs, K.wY (ContinuousAffineMap.id ℝ E)⟩, ?_⟩
  exact fun _ => rfl
end Homeomorph
end
section
open Set
namespace Polygon
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem acWw {κ : Type*} [Finite κ]
    (n : κ → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    {Z : Set E} (hcover : Z = ⋃ i, (P i).boundary ℝ)
    (hdisjoint : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))) :
    ∃ S : Set (Set E), S.Finite ∧
      (∀ s ∈ S, ∃ n : ℕ, ∃ p : Polygon E (n + 3),
        Function.Injective p ∧ p.vH ∧ p.boundary ℝ = s) ∧
      S.PairwiseDisjoint id ∧ Z = ⋃ s ∈ S, s ∧ ∀ s ∈ S, s ⊆ Z := by
  let S : Set (Set E) := range (fun i => (P i).boundary ℝ)
  refine ⟨S, finite_range _, ?_, ?_, ?_, ?_⟩
  · rintro s ⟨i, rfl⟩
    exact ⟨n i, P i, (hP i).1, (hP i).2, rfl⟩
  · rintro s ⟨i, rfl⟩ t ⟨j, rfl⟩ hne
    exact hdisjoint (fun h => hne (congrArg (fun i => (P i).boundary ℝ) h))
  · rw [hcover]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨(P i).boundary ℝ, ⟨i, rfl⟩, hi⟩
    · intro hx
      obtain ⟨s, ⟨i, rfl⟩, hxs⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨i, hxs⟩
  · rintro s ⟨i, rfl⟩ x hx
    exact hcover.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)
end Polygon
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qr E]
theorem abBQ (K : SimplicialComplex ℝ E)
    {A : Finset E → E →ᵃ[ℝ] ℝ} (hA : K.cjk A)
    (hK : K.faces.Finite)
    (dJJ : ∀ e ∈ K.faces, e.card = 2 → ∃ q ∈ e, q ∉ K.cpT A)
    (k9 : ∀ e : K.bVp A,
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e.val ⊆ t}.ncard = 2)
    (iXZ : ∀ q : K.cpT A, ∃ a b u v : E,
      ({q.val, a, u} : Finset E) ∈ K.faces ∧ ({q.val, a, u} : Finset E).card = 3 ∧
      ({q.val, a, v} : Finset E) ∈ K.faces ∧ ({q.val, a, v} : Finset E).card = 3 ∧
      ({q.val, b, u} : Finset E) ∈ K.faces ∧ ({q.val, b, u} : Finset E).card = 3 ∧
      ({q.val, b, v} : Finset E) ∈ K.faces ∧ ({q.val, b, v} : Finset E).card = 3 ∧
      (∀ t ∈ K.faces, t.card = 3 → q.val ∈ t →
        t = {q.val, a, u} ∨ t = {q.val, a, v} ∨ t = {q.val, b, u} ∨ t = {q.val, b, v}) ∧
      a ≠ b ∧
      A {q.val, a, u} a ≠ 0 ∧ A {q.val, a, u} a = A {q.val, a, v} a ∧
      A {q.val, b, u} b ≠ 0 ∧ A {q.val, b, u} b = A {q.val, b, v} b ∧
      A {q.val, a, u} u < 0 ∧ 0 < A {q.val, a, v} v ∧
      A {q.val, b, u} u < 0 ∧ 0 < A {q.val, b, v} v) :
    ∃ S : Set (Set E), S.Finite ∧
      (∀ s ∈ S, ∃ n : ℕ, ∃ p : Polygon E (n + 3),
        Function.Injective p ∧ p.vH ∧ p.boundary ℝ = s) ∧
      S.PairwiseDisjoint id ∧ K.c5M A = ⋃ s ∈ S, s ∧
      (∀ s ∈ S, s ⊆ K.c5M A) ∧
      (K.c5M A ⊆ interior K.space → ∀ s ∈ S, s ⊆ interior K.space) := by
  have aeu : K.vertices.Finite := hK.preimage Finset.singleton_injective.injOn
  have aUI : (K.cpT A).Finite := aeu.subset (fun _ hq => hq.1)
  let : Finite (K.cpT A) := aUI.to_subtype
  let : Finite (K.bVp A) := (K.rLq A hK).to_subtype
  obtain ⟨n, P, hP, hcover, hdisjoint⟩ :=
    K.acWk hA hK dJJ k9 iXZ
  obtain ⟨S, hS, bYG, hpairwise, dmk, hsub⟩ :=
    Polygon.acWw n P hP hcover hdisjoint
  exact ⟨S, hS, bYG, hpairwise, dmk, hsub,
    fun h s hs => (hsub s hs).trans h⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
variable {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.vH) (hinj : Function.Injective P)
  (hnv : P.cjG)
include hP hinj hnv
theorem rKt :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ q ∈ (P.boundary ℝ)ᶜ,
      (P.aV3 q = c ↔ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q)) ∧
      (P.aV3 q = 0 ↔ ¬ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q)) := by
  obtain ⟨a, ha, b, hb, afBS, acUm, hcover⟩ :=
    P.rKu hP hinj
  have aDA := P.acUn hnv hb acUm
  have hconstant {x q : ℝ × ℝ} (hx : x ∈ (P.boundary ℝ)ᶜ)
      (hq : q ∈ connectedComponentIn (P.boundary ℝ)ᶜ x) :
      P.aV3 q = P.aV3 x :=
    P.rKv hnv isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) hq (mem_connectedComponentIn hx)
  have ae5 (q : ℝ × ℝ) (hq : q ∈ (P.boundary ℝ)ᶜ) :
      P.aV3 q = P.aV3 a ∨ P.aV3 q = 0 := by
    rcases hcover ▸ hq with hqa | hqb
    · exact Or.inl (hconstant ha hqa)
    · exact Or.inr ((hconstant hb hqb).trans aDA)
  obtain ⟨x, hx, y, hy, fpz⟩ := P.acUi hP hinj hnv
  have d6t := ae5 x hx
  have erd := ae5 y hy
  have hc : P.aV3 a = 1 ∨ P.aV3 a = -1 := by omega
  have hcne : P.aV3 a ≠ 0 := by omega
  refine ⟨P.aV3 a, hc, ?_⟩
  intro q hq
  rcases hcover ▸ hq with hqa | hqb
  · have bIj := hconstant ha hqa
    have bj8 : Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q) := by
      rwa [← connectedComponentIn_eq hqa]
    simp [bIj, bj8, hcne]
  · have bIj := (hconstant hb hqb).trans aDA
    have acUo : ¬ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q) := by
      rwa [← connectedComponentIn_eq hqb]
    simp [bIj, acUo, hcne.symm]
theorem acUp {q : ℝ × ℝ} (hq : q ∈ (P.boundary ℝ)ᶜ) :
    P.aV3 q = 0 ↔ ¬ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q) := by
  obtain ⟨_, _, h⟩ := P.rKt hP hinj hnv
  exact (h q hq).2
theorem acUq {q : ℝ × ℝ} (hq : q ∈ (P.boundary ℝ)ᶜ) :
    P.aV3 q = -1 ∨ P.aV3 q = 0 ∨ P.aV3 q = 1 := by
  classical
  obtain ⟨c, hc, h⟩ := P.rKt hP hinj hnv
  by_cases hbound : Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q)
  · have bIj := (h q hq).1.mpr hbound
    omega
  · exact Or.inr (Or.inl ((h q hq).2.mpr hbound))
end Polygon
end
section
open Set
namespace Polygon
variable {E : Type*} [Qb E] [Qe ℝ E] {n : ℕ}
theorem acUK (P : Polygon E n) {S : Set E}
    (hS : IsPreconnected S) (hsub : S ⊆ (P.boundary ℝ)ᶜ)
    (hinter : (S ∩ P.inside).Nonempty) : S ⊆ P.inside := by
  obtain ⟨x, hxS, hxi⟩ := hinter
  intro y hy
  refine ⟨hsub hy, ?_⟩
  have heq := connectedComponentIn_eq (hS.subset_connectedComponentIn hxS hsub hy)
  rw [← heq]
  exact hxi.2
theorem aaNa (P : Polygon E n) {S : Set E}
    (hS : IsPreconnected S) (hsub : S ⊆ (P.boundary ℝ)ᶜ)
    (hinter : (S ∩ P.outside).Nonempty) : S ⊆ P.outside := by
  obtain ⟨x, hxS, hxo⟩ := hinter
  intro y hy
  refine ⟨hsub hy, ?_⟩
  have heq := connectedComponentIn_eq (hS.subset_connectedComponentIn hxS hsub hy)
  rw [← heq]
  exact hxo.2
end Polygon
end
