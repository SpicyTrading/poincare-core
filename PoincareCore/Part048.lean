/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Tactic.Module
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.LocalAtTarget
import PoincareCore.Part042
import PoincareCore.Part041
import PoincareCore.Part043
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => ContMDiffAt
local notation:max "Qg" => IsManifold
local notation:max "Qh" => MDifferentiableAt
local notation:max "Qi" => OpenPartialHomeomorph
local notation:max "Qj" => NormedAddCommGroup
local notation:max "Qk" => NormedSpace
local notation:max "Ql" => HasCompactSupport
local notation:max "Qm" => IsCompact
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => ContDiff
local notation:max "Qp" => MeasurableSpace
local notation:max "Qq" => IsContinuousRiemannianBundle
local notation:max "Qr" => DecidableEq
local notation:max "Qs" => BorelSpace
local notation:max "Qt" => MultilinearMap
local notation:max "Qu" => InnerProductSpace
local notation:max "Qv" => ContinuousOn
local notation:max "Qw" => OrthonormalBasis
local notation:max "Qx" => ContDiffAt
local notation:max "Qy" => EMetricSpace
local notation:max "Qz" => HasDerivAt
local notation:max "Ja" => IsContMDiffRiemannianBundle
local notation:max "Jb" => ContinuousAt
local notation:max "Jc" => LocallyCompactSpace
local notation:max "Jd" => ContDiffOn
local notation:max "Je" => Continuous
local notation:max "Jf" => IsLocalHomeomorph
local notation:max "Jg" => ModelWithCorners
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
noncomputable def fmD (j : ℕ) : ℝ :=
  1 + ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
    ‖iteratedFDeriv ℝ j (bP6 a b c) 0‖
theorem jR4 (j : ℕ) :
    0 < fmD j := by
  unfold fmD
  positivity
theorem pBK (j : ℕ) (a b c : Fin 3) :
    ‖iteratedFDeriv ℝ j (bP6 a b c) 0‖ ≤
      fmD j := by
  have hc : ‖iteratedFDeriv ℝ j (bP6 a b c) 0‖ ≤
      ∑ c : Fin 3, ‖iteratedFDeriv ℝ j (bP6 a b c) 0‖ :=
    Finset.single_le_sum
      (f := fun c : Fin 3 => ‖iteratedFDeriv ℝ j (bP6 a b c) 0‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ c)
  have hb : (∑ c : Fin 3, ‖iteratedFDeriv ℝ j (bP6 a b c) 0‖) ≤
      ∑ b : Fin 3, ∑ c : Fin 3,
        ‖iteratedFDeriv ℝ j (bP6 a b c) 0‖ :=
    Finset.single_le_sum
      (f := fun b : Fin 3 => ∑ c : Fin 3,
        ‖iteratedFDeriv ℝ j (bP6 a b c) 0‖)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (Finset.mem_univ b)
  have ha : (∑ b : Fin 3, ∑ c : Fin 3,
        ‖iteratedFDeriv ℝ j (bP6 a b c) 0‖) ≤
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ‖iteratedFDeriv ℝ j (bP6 a b c) 0‖ :=
    Finset.single_le_sum
      (f := fun a : Fin 3 => ∑ b : Fin 3, ∑ c : Fin 3,
        ‖iteratedFDeriv ℝ j (bP6 a b c) 0‖)
      (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => norm_nonneg _))) (Finset.mem_univ a)
  exact (hc.trans (hb.trans ha)).trans (by
    unfold fmD
    linarith)
theorem xf5 (j k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {epsilon : ℝ}, 0 < epsilon →
      ∀ {B : abl}, acF epsilon 0 B →
      j + k ≤ ⌊epsilon⁻¹⌋₊ →
      ∀ z : e8,
        z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
        ∀ a : Fin (2 + k) → Fin 3,
          ‖iteratedFDeriv ℝ j
            (a4B B z.1 z.2 k a) 0‖ ≤ C * epsilon := by
  classical
  induction j using Nat.strong_induction_on generalizing k with
  | h j ih =>
      cases j with
      | zero =>
          refine ⟨Real.sqrt ((2 : ℝ) ^ (2 + k)), by positivity, ?_⟩
          intro epsilon hepsilon B hB horder z hz a
          rw [norm_iteratedFDeriv_zero]
          exact xf6 hepsilon.le hB
            (by simpa using horder) z hz a
      | succ j =>
          obtain ⟨A, hA, aUl⟩ := ih j (Nat.lt_succ_self j) (k + 1)
          choose D hD bfd using fun l : Fin (j + 1) => ih l l.isLt k
          let D0 : ℝ := 1 + ∑ l : Fin (j + 1), D l
          have hD0 : 0 < D0 := by
            dsimp [D0]
            have hsum : 0 ≤ ∑ l : Fin (j + 1), D l :=
              Finset.sum_nonneg (fun l _ => (hD l).le)
            linarith
          have fWE (l : Fin (j + 1)) : D l ≤ D0 := by
            have h := Finset.single_le_sum (fun m _ => (hD m).le) (Finset.mem_univ l)
            dsimp [D0]
            linarith
          let S : ℝ := ∑ l ∈ Finset.range (j + 1),
            (j.choose l : ℝ) * fmD l * D0
          have hS : 0 ≤ S := by
            apply Finset.sum_nonneg
            intro l _
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (jR4 l).le) hD0.le
          refine ⟨3 * (A + 3 * (2 + (k : ℝ)) * S), by positivity, ?_⟩
          intro epsilon hepsilon B hB horder z hz a
          have xO (k : ℕ) (a : Fin (2 + k) → Fin 3) :=
            lTZ hB z hz k a
          have nW (l : ℕ) (hl : l ≤ j) (a : Fin (2 + k) → Fin 3) :
              ‖iteratedFDeriv ℝ l (a4B B z.1 z.2 k a) 0‖ ≤
                D0 * epsilon := by
            let l' : Fin (j + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
            exact (bfd l' hepsilon hB (by dsimp [l']; omega) z hz a).trans
              (mul_le_mul_of_nonneg_right (fWE l') hepsilon.le)
          have ad7 (i b c : Fin 3) (a : Fin (2 + k) → Fin 3) :
              ‖iteratedFDeriv ℝ j (fun p => bP6 b i c p *
                a4B B z.1 z.2 k a p) 0‖ ≤ S * epsilon := by
            have h := Poincare.Analysis.Calculus.dDl
              (fmE b i c).contDiffAt (xO k a) j
            simp only [smul_eq_mul] at h
            apply h.trans
            calc
              _ ≤ ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) *
                  fmD l * (D0 * epsilon) := by
                apply Finset.sum_le_sum
                intro l _
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left (pBK l b i c)
                    (Nat.cast_nonneg _)
                · exact nW (j - l) (Nat.sub_le _ _) a
                · exact norm_nonneg _
                · exact mul_nonneg (Nat.cast_nonneg _)
                    (jR4 l).le
              _ = S * epsilon := by simp only [S, Finset.sum_mul, mul_assoc]
          have dSJ (i : Fin 3) :
              ‖iteratedFDeriv ℝ j (fun p =>
                fderiv ℝ (a4B B z.1 z.2 k a) p
                  (EuclideanSpace.basisFun (Fin 3) ℝ i)) 0‖ ≤
                (A + 3 * (2 + (k : ℝ)) * S) * epsilon := by
            let H (l : Fin (2 + k)) (b : Fin 3) (p : E₃) :=
              bP6 b i (a l) p *
                a4B B z.1 z.2 k (Function.update a l b) p
            have hH (l : Fin (2 + k)) (b : Fin 3) : Qx ℝ ∞ (H l b) 0 :=
              (fmE b i (a l)).contDiffAt.mul (xO k _)
            have esl : Qx ℝ ∞ (fun p => ∑ l, ∑ b, H l b p) 0 :=
              ContDiffAt.sum (fun l _ => ContDiffAt.sum (fun b _ => hH l b))
            have hsum : ‖iteratedFDeriv ℝ j (fun p => ∑ l, ∑ b, H l b p) 0‖ ≤
                3 * (2 + (k : ℝ)) * S * epsilon := by
              calc
                _ ≤ ∑ l : Fin (2 + k),
                    ‖iteratedFDeriv ℝ j (fun p => ∑ b, H l b p) 0‖ :=
                  cJz _
                    (fun l => ContDiffAt.sum (fun b _ => hH l b)) j
                _ ≤ ∑ l : Fin (2 + k), ∑ b : Fin 3,
                    ‖iteratedFDeriv ℝ j (H l b) 0‖ :=
                  Finset.sum_le_sum (fun l _ => cJz _ (hH l) j)
                _ ≤ ∑ _l : Fin (2 + k), ∑ _b : Fin 3, S * epsilon :=
                  Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun b _ =>
                    ad7 i b (a l) (Function.update a l b)))
                _ = _ := by simp; ring
            have heq : (fun p => fderiv ℝ (a4B B z.1 z.2 k a) p
                (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
                fun p => a4B B z.1 z.2 (k + 1) (Fin.cons i a) p +
                  ∑ l, ∑ b, H l b p :=
              funext (pBL B z.1 z.2 k a i)
            rw [heq, fun_iteratedFDeriv_add_apply
              ((xO (k + 1) _).of_le (by exact_mod_cast le_top))
              (esl.of_le (by exact_mod_cast le_top))]
            calc
              _ ≤ ‖iteratedFDeriv ℝ j
                  (a4B B z.1 z.2 (k + 1) (Fin.cons i a)) 0‖ +
                  ‖iteratedFDeriv ℝ j (fun p => ∑ l, ∑ b, H l b p) 0‖ := norm_add_le _ _
              _ ≤ A * epsilon + 3 * (2 + (k : ℝ)) * S * epsilon :=
                add_le_add (aUl hepsilon hB (by omega) z hz _) hsum
              _ = _ := by ring
          calc
            _ ≤ ∑ i : Fin 3, ‖iteratedFDeriv ℝ j (fun p =>
                fderiv ℝ (a4B B z.1 z.2 k a) p
                  (EuclideanSpace.basisFun (Fin 3) ℝ i)) 0‖ :=
              iqM (xO k a) j
            _ ≤ ∑ _i : Fin 3, (A + 3 * (2 + (k : ℝ)) * S) * epsilon :=
              Finset.sum_le_sum (fun i _ => dSJ i)
            _ = _ := by simp; ring
theorem jLa (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {epsilon : ℝ}, 0 < epsilon →
      ∀ {B : abl}, acF epsilon 0 B →
      m ≤ ⌊epsilon⁻¹⌋₊ →
      ∀ z : e8,
        z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
          ‖iteratedFDeriv ℝ m (aVP B z.1 z.2) 0‖ ≤ C * epsilon := by
  obtain ⟨C, hC, hbound⟩ := xf5 m 0
  refine ⟨9 * C, by positivity, ?_⟩
  intro epsilon hepsilon B hB horder z hz
  let V (i j : Fin 3) : E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)).smulRight
      (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ j))
  have hV (i j : Fin 3) : ‖V i j‖ = 1 := by
    simp [V]
  let H (i j : Fin 3) (p : E₃) :=
    a4B B z.1 z.2 0 ![i, j] p • V i j
  have hH (i j : Fin 3) : Qx ℝ ∞ (H i j) 0 :=
    (lTZ hB z hz 0 ![i, j]).smul contDiffAt_const
  have hterm (i j : Fin 3) : ‖iteratedFDeriv ℝ m (H i j) 0‖ ≤ C * epsilon := by
    have h := lT0
      (lTZ hB z hz 0 ![i, j]) (V i j) m
    rw [hV, mul_one] at h
    exact h.trans (hbound hepsilon hB (by simpa using horder) z hz _)
  have heq : aVP B z.1 z.2 = fun p => ∑ i, ∑ j, H i j p := rfl
  rw [heq]
  calc
    _ ≤ ∑ i : Fin 3, ‖iteratedFDeriv ℝ m (fun p => ∑ j, H i j p) 0‖ :=
      cJz _ (fun i => ContDiffAt.sum (fun j _ => hH i j)) m
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖iteratedFDeriv ℝ m (H i j) 0‖ :=
      Finset.sum_le_sum (fun i _ => cJz _ (hH i) m)
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, C * epsilon :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
    _ = _ := by simp; ring
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qp M] [Qs M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
structure agd where
  C₀ : ℝ
  q : ℝ
  R₀ : ℝ
  a2X : ℝ
  lTI : 0 < C₀
  xe1 : 1 < C₀
  q_pos : 0 < q
  xe2 : 1 < q
  fWB : 0 < R₀
  eb4 : 0 < a2X
  eUB : a2X < 1 / 200
  cBN : ℝ → ℝ
  iq3 : ∀ eta : ℝ, 0 < eta → 0 < cBN eta
def dpS {g : RiemannianMetric 3 M}
    (D : aO g) (t : ℝ) (U : Set M) : Prop :=
  0 ≤ t ∧
    (∀ x ∈ U, -6 / (1 + 4 * t) ≤ D.aF x) ∧
    (∀ x ∈ U, 0 < D.agn x →
      D.aF x ≥ 2 * D.agn x *
        (Real.log (D.agn x) + Real.log (1 + t) - 3))
def aUJ {g : RiemannianMetric 3 M}
    (D : aO g) (t : ℝ) : Prop :=
  dpS D t Set.univ
structure aPV (K : agd)
    (g : RiemannianMetric 3 M) where
  b9 : d9 g
  time : ℝ
  bcC : b9.epsilon ≤ K.a2X
  fgy : K.R₀ ≤ b9.connection.aF b9.center
  amQ : dpS b9.connection time b9.carrier
def gGM (g₀ : k5)
    (K : agd) : Prop :=
  100 * (4 + g₀.s9.radius) ^ 2 < K.q ∧
    ∀ s : ℝ, 0 < s → s ≤ 4 + g₀.s9.radius →
      (K.q ^ 2 / s ^ 4) * Real.exp (-K.q / s) < 1 / 100
noncomputable def bd6 {N : Type v}
    [Qc N] [Qe (Qa ℝ (Fin 3)) N]
    [Qg (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 N) (f : cZ → N)
    (a b : Fin 3) (p : cZ) : ℝ :=
  g.inner (f p)
    (mfderiv (𝓡 3) (𝓡 3) f p (EuclideanSpace.basisFun (Fin 3) ℝ a))
    (mfderiv (𝓡 3) (𝓡 3) f p (EuclideanSpace.basisFun (Fin 3) ℝ b))
noncomputable def dcU {N : Type v}
    [Qc N] [Qe (Qa ℝ (Fin 3)) N]
    [Qg (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 N) (f : cZ → N) :
    r6 3 cZ 2 :=
  fun x v => g.inner (f x)
    (mfderiv (𝓡 3) (𝓡 3) f x (v 0))
    (mfderiv (𝓡 3) (𝓡 3) f x (v 1))
structure azy (g₀ : k5)
    (S : l5.{u}) (g : RiemannianMetric 3 S.carrier)
    (tip : S.carrier) (scale eta : ℝ) where
  aIP : 0 < eta
  iO : 0 < scale
  map : cZ → S.carrier
  inverse : S.carrier → cZ
  cuI : map 0 = tip
  agA : Qd (𝓡 3) (𝓡 3) ∞ map (g₀.metric.ball 0 eta⁻¹)
  yF : Qd (𝓡 3) (𝓡 3) ∞ inverse
    (map '' g₀.metric.ball 0 eta⁻¹)
  gE3 : g.ball tip (scale * eta⁻¹) ⊆
    map '' g₀.metric.ball 0 eta⁻¹
  tA : Set.LeftInvOn inverse map (g₀.metric.ball 0 eta⁻¹)
  z7 : Set.LeftInvOn map inverse (map '' g₀.metric.ball 0 eta⁻¹)
  eRy : ∀ a b,
    Jd ℝ ∞ (bd6 g map a b)
      (g₀.metric.ball 0 eta⁻¹)
  aX1 : ∃ bound : ℝ, bound < eta ^ 2 ∧
    ∀ p ∈ g₀.metric.ball 0 eta⁻¹,
      aYV g₀.metric g₀.connection
        (fun x v => scale⁻¹ ^ 2 * dcU g map x v)
        ⌊eta⁻¹⌋₊ p ≤ bound
structure aCQ (g₀ : k5)
    {K : agd} {g : RiemannianMetric 3 M}
    (I : aPV K g) where
  xeQ : gGM g₀ K
  output : l5.{u}
  metric : RiemannianMetric 3 output.carrier
  connection : aO metric
  tip : output.carrier
  gGO : Nonempty (output.carrier ≃ₜ ULift.{u} cZ)
  collapse : M → output.carrier
  jRW : Qv collapse I.b9.carrier
  bm5 : output.carrier → M
  cCe : Qd (𝓡 3) (𝓡 3) ∞ collapse
    (I.b9.region (-I.b9.epsilon⁻¹) 1)
  b6U : Set.LeftInvOn bm5 collapse
    (I.b9.region (-I.b9.epsilon⁻¹) 1)
  eUC : Set.RightInvOn bm5 collapse
    (Set.range collapse)
  bTJ : ∀ x ∈ I.b9.region (-I.b9.epsilon⁻¹) 0 ∪ I.b9.lK,
    ∀ v w : Qb (𝓡 3) x,
      metric.inner (collapse x)
        (mfderiv (𝓡 3) (𝓡 3) collapse x v)
        (mfderiv (𝓡 3) (𝓡 3) collapse x w) = g.inner x v w
  pBn :
    ∀ x ∈ I.b9.region (-I.b9.epsilon⁻¹) 0 ∪ I.b9.lK,
      ∀ y ∈ I.b9.region (-I.b9.epsilon⁻¹) 0 ∪ I.b9.lK,
        adk metric
            (collapse '' (I.b9.region (-I.b9.epsilon⁻¹) 0 ∪
              I.b9.lK)) (collapse x) (collapse y) =
          adk g
            (I.b9.region (-I.b9.epsilon⁻¹) 0 ∪ I.b9.lK) x y
  pBo : ∀ x ∈ I.b9.carrier, ∀ y ∈ I.b9.carrier,
    metric.edist (collapse x) (collapse y) ≤
      adk g I.b9.carrier x y
  at6 : cZ → output.carrier
  ddi : output.carrier → cZ
  ius : at6 0 = tip
  c2I : Qd (𝓡 3) (𝓡 3) ∞ at6
    (g₀.metric.ball 0 (g₀.s9.radius + 5))
  dqo : Set.LeftInvOn ddi at6
    (g₀.metric.ball 0 (g₀.s9.radius + 5))
  lTL : Set.RightInvOn ddi at6
    (at6 '' g₀.metric.ball 0 (g₀.s9.radius + 5))
  cHO : Qd (𝓡 3) (𝓡 3) ∞ ddi
    (at6 '' g₀.metric.ball 0 (g₀.s9.radius + 5))
  lTM : (collapse '' I.b9.region (-I.b9.epsilon⁻¹) 0) ∪
    closure (at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)) = Set.univ
  dqp : (closure (at6 ''
    g₀.metric.ball 0 (g₀.s9.radius + 4)))ᶜ =
      collapse '' I.b9.region (-I.b9.epsilon⁻¹) 0
  bTK : collapse '' I.b9.lK =
    frontier (at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4))
  pBr : collapse '' I.b9.region 0 I.b9.epsilon⁻¹ ⊆
    closure (at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4))
  pBs : ∃ b : ℝ,
    0 < b ∧ b < I.b9.epsilon⁻¹ ∧
      ∀ x ∈ I.b9.carrier,
        b ≤ (I.b9.dD x).2 → collapse x = tip
  lTN : metric.ball tip (I.b9.scale * (g₀.s9.radius + 3)) ⊆
    at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)
  lTO : at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4) ⊆
    metric.ball tip (I.b9.scale * (g₀.s9.radius + 5))
  bPk : ∀ x ∈ at6 ''
      {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal (g₀.s9.radius + 3)},
    ∀ v w : Qb (𝓡 3) x,
      aO.afl metric x v w →
        0 < connection.oH x v w
  amQ : aUJ connection I.time
  jOw : ∀ eta : ℝ, 0 < eta →
    I.b9.epsilon ≤ K.cBN eta →
      Nonempty (azy g₀ output metric tip I.b9.scale eta)
  bPk_preserved :
    (∀ x ∈ I.b9.carrier, ∀ v w : Qb (𝓡 3) x,
      aO.afl g x v w →
        0 < I.b9.connection.oH x v w) →
    ∀ x : output.carrier, ∀ v w : Qb (𝓡 3) x,
      aO.afl metric x v w →
        0 < connection.oH x v w
  eb3 : Qd (𝓡 3) (𝓡 3) ∞ bm5
    (collapse '' I.b9.region (-I.b9.epsilon⁻¹) 1)
  jRY : at6 ''
      {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal (g₀.s9.radius + 4)} =
    closure (at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
variable {S : aew.{u}} {J : Set ℝ}
noncomputable def bQa (G : ab9 S J)
    (k : ℕ) (t : ℝ) (htk : t ∈ Icc (-G.exhaustion.time k) 0) :
    Qi G.limit.carrier.carrier
      ((S.flow (G.subsequence k)).slice
        ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))).carrier where
  toFun := (G.embedding k).forward t htk
  invFun := (G.embedding k).inverse t htk
  source := G.exhaustion.space k
  target := (G.embedding k).forward t htk '' G.exhaustion.space k
  map_source' := fun x hx => mem_image_of_mem _ hx
  map_target' := by
    rintro x ⟨y, hy, rfl⟩
    rw [(G.embedding k).tA t htk hy]
    exact hy
  left_inv' := (G.embedding k).tA t htk
  right_inv' := (G.embedding k).z7 t htk
  open_source := G.exhaustion.ak0 k
  open_target := dU5 (G.embedding k)
    (G.exhaustion.ak0 k) t htk
  continuousOn_toFun := ((G.embedding k).aa6 t htk).continuousOn
  continuousOn_invFun := ((G.embedding k).yF t htk).continuousOn
theorem jVP (G : ab9 S J)
    (k : ℕ) (t : ℝ) (htk : t ∈ Icc (-G.exhaustion.time k) 0) :
    Qd (𝓡 3) (𝓡 3) ∞ (bQa G k t htk)
        (G.exhaustion.space k) ∧
      Qd (𝓡 3) (𝓡 3) ∞ (bQa G k t htk).symm
        (bQa G k t htk).target :=
  ⟨(G.embedding k).aa6 t htk, (G.embedding k).yF t htk⟩
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
section Cylinder
variable {F : uO.{u}} {C : l5.{u}}
  {a q : ℝ} {J : Set ℝ} {U : Set C.carrier}
  (d : abI F C a q J U)
private noncomputable def bMG (hU : IsOpen U) (s : ℝ) (hs : s ∈ J) :
    Qi C.carrier (F.slice (a + s / q)).carrier where
  toFun := d.forward s hs
  invFun := d.inverse s hs
  source := U
  target := d.forward s hs '' U
  map_source' := fun x hx => mem_image_of_mem (d.forward s hs) hx
  map_target' := by
    rintro x ⟨y, hy, rfl⟩
    rw [d.tA s hs hy]
    exact hy
  left_inv' := d.tA s hs
  right_inv' := d.z7 s hs
  open_source := hU
  open_target := dU5 d hU s hs
  continuousOn_toFun := (d.aa6 s hs).continuousOn
  continuousOn_invFun := (d.yF s hs).continuousOn
private noncomputable def eVE (hU : IsOpen U) (s : ℝ) (hs : s ∈ J)
    {t : ℝ} (ht : a + s / q = t) :
    Qi C.carrier (F.slice t).carrier :=
  ht ▸ bMG d hU s hs
private theorem xTn (hU : IsOpen U) (s : ℝ) (hs : s ∈ J)
    {t : ℝ} (ht : a + s / q = t) :
    (eVE d hU s hs ht).source = U := by
  cases ht
  rfl
private theorem xTo (hU : IsOpen U) (s : ℝ) (hs : s ∈ J)
    {t : ℝ} (ht : a + s / q = t) :
    Qd (𝓡 3) (𝓡 3) ∞ (eVE d hU s hs ht) U := by
  cases ht
  exact d.aa6 s hs
private theorem xTp (hU : IsOpen U) (s : ℝ) (hs : s ∈ J)
    {t : ℝ} (ht : a + s / q = t) :
    Qd (𝓡 3) (𝓡 3) ∞ (eVE d hU s hs ht).symm
      (eVE d hU s hs ht).target := by
  cases ht
  exact d.yF s hs
private theorem xTq (hU : IsOpen U) (s : ℝ) (hs : s ∈ J)
    {t : ℝ} (ht : a + s / q = t) (x : C.carrier) :
    d.aaF s hs x = (⟨t, eVE d hU s hs ht x⟩ : F.point) := by
  cases ht
  rfl
private theorem xTr (hU : IsOpen U) (s : ℝ) (hs : s ∈ J)
    {t : ℝ} (ht : a + s / q = t) (x : C.carrier)
    (v w : Qb (𝓡 3) x) :
    d.abL s hs x v w = q *
      (F.metric t).inner (eVE d hU s hs ht x)
        (mfderiv (𝓡 3) (𝓡 3) (eVE d hU s hs ht) x v)
        (mfderiv (𝓡 3) (𝓡 3) (eVE d hU s hs ht) x w) := by
  cases ht
  rfl
end Cylinder
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {S : aew.{u}} {J : Set ℝ}
private theorem fnT (G : ab9 S J) (k : ℕ) :
    (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
  ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
noncomputable def aYe (G : ab9 S J)
    (k : ℕ) :
    Qi G.limit.rS.carrier
      ((S.flow (G.subsequence k)).slice (S.base (G.subsequence k)).1).carrier :=
  eVE (G.embedding k) (G.exhaustion.ak0 k) 0
    (fnT G k) (by simp)
@[simp] theorem eVB
    (G : ab9 S J) (k : ℕ) :
    (aYe G k).source = G.exhaustion.space k :=
  xTn (G.embedding k) (G.exhaustion.ak0 k) 0
    (fnT G k) _
theorem l3e (G : ab9 S J)
    (k : ℕ) :
    Qd (𝓡 3) (𝓡 3) ∞ (aYe G k)
      (G.exhaustion.space k) :=
  xTo (G.embedding k) (G.exhaustion.ak0 k) 0
    (fnT G k) _
theorem pPM (G : ab9 S J)
    (k : ℕ) :
    Qd (𝓡 3) (𝓡 3) ∞ (aYe G k).symm
      (aYe G k).target :=
  xTp (G.embedding k) (G.exhaustion.ak0 k) 0
    (fnT G k) _
theorem l3f (G : ab9 S J)
    (k : ℕ) :
    aYe G k G.limit.base = (S.base (G.subsequence k)).2 := by
  have h := G.ay7 k (fnT G k)
  rw [xTq (G.embedding k) (G.exhaustion.ak0 k)
    0 (fnT G k) (t := (S.base (G.subsequence k)).1) (by simp)] at h
  exact eq_of_heq (Sigma.mk.inj h).2
noncomputable def exF (G : ab9 S J)
    (k : ℕ) :
    RiemannianMetric 3
      ((S.flow (G.subsequence k)).slice (S.base (G.subsequence k)).1).carrier :=
  ac3 ((S.flow (G.subsequence k)).metric (S.base (G.subsequence k)).1)
    (S.scale (G.subsequence k)) (S.aez (G.subsequence k))
theorem pPN (G : ab9 S J)
    (k : ℕ) (r : ℝ) :
    (exF G k).ball (S.base (G.subsequence k)).2 r =
      S.aj2 (G.subsequence k) r := by
  rw [exF, cJj]
  rfl
noncomputable def gIX (G : ab9 S J)
    (k : ℕ) (x : G.limit.carrier.carrier) :
    Qb (𝓡 3) x →L[ℝ] Qb (𝓡 3) x →L[ℝ] ℝ := by
  let e := G.embedding k
  let h0 := fnT G k
  let : NormedAddCommGroup (TangentSpace (𝓡 3) x) := by unfold TangentSpace; infer_instance
  let : NormedSpace ℝ (TangentSpace (𝓡 3) x) := by unfold TangentSpace; infer_instance
  let : Qj (Qb (𝓡 3) (e.forward 0 h0 x)) := by
    unfold TangentSpace; infer_instance
  let : Qk ℝ (Qb (𝓡 3) (e.forward 0 h0 x)) := by
    unfold TangentSpace; infer_instance
  let A : Qb (𝓡 3) x →L[ℝ] Qb (𝓡 3) (e.forward 0 h0 x) :=
    mfderiv (𝓡 3) (𝓡 3) (e.forward 0 h0) x
  exact S.scale (G.subsequence k) • ContinuousLinearMap.bilinearComp
    (E := Qb (𝓡 3) (e.forward 0 h0 x))
    (F := Qb (𝓡 3) (e.forward 0 h0 x)) (G := ℝ)
    (E' := Qb (𝓡 3) x) (F' := Qb (𝓡 3) x)
    (((S.flow (G.subsequence k)).metric ((S.base (G.subsequence k)).1 +
      0 / S.scale (G.subsequence k))).inner (e.forward 0 h0 x)) A A
theorem xSG
    (G : ab9 S J) (k : ℕ) (x : G.limit.carrier.carrier)
    (v w : Qb (𝓡 3) x) :
    gIX G k x v w =
      (exF G k).inner (aYe G k x)
        (mfderiv (𝓡 3) (𝓡 3) (aYe G k) x v)
        (mfderiv (𝓡 3) (𝓡 3) (aYe G k) x w) := by
  rw [exF, a0l]
  exact xTr (G.embedding k) (G.exhaustion.ak0 k)
    0 (fnT G k) (by simp) x v w
end PoincareMT.M32
end
section
open Set
namespace PoincareMT.nD
variable {g0 : k5}
def gF6 (F : ao0 g0) (t : ℝ) :
    Σ g : RiemannianMetric 3 cZ, aO g :=
  ⟨F.flow.metric t, F.flow.connection t⟩
def eUd (F G : ao0 g0) : Prop :=
  F.lifetime ≤ G.lifetime ∧ EqOn (gF6 F) (gF6 G)
    (Ico 0 F.lifetime)
theorem wZR {F G H : ao0 g0}
    (hFG : eUd F G) (hGH : eUd G H) : eUd F H :=
  ⟨hFG.1.trans hGH.1, fun _ ht =>
    (hFG.2 ht).trans (hGH.2 ⟨ht.1, ht.2.trans_le hFG.1⟩)⟩
theorem wZS {c : Set (ao0 g0)}
    (hc : IsChain eUd c) {F G : ao0 g0}
    (hF : F ∈ c) (hG : G ∈ c) {t : ℝ}
    (htF : t ∈ Ico 0 F.lifetime) (htG : t ∈ Ico 0 G.lifetime) :
    gF6 F t = gF6 G t := by
  rcases eq_or_ne F G with rfl | hne
  · rfl
  rcases hc hF hG hne with h | h
  · exact h.2 htF
  · exact (h.2 htG).symm
def pwM {F : ao0 g0} {T : ℝ}
    (E : iqc F T) : ao0 g0 where
  lifetime := T
  ayl := F.ayl.trans E.iqd
  flow := E.flow
  aPW := E.aPW
  b6J := E.b6J
  bf1 := E.bf1
theorem wZT {F : ao0 g0} {T : ℝ}
    (E : iqc F T) :
    eUd F (pwM E) := by
  refine ⟨E.iqd.le, fun t ht => ?_⟩
  exact Sigma.mk.inj_iff.mpr
    ⟨(E.lKE ht).symm, (E.lKF t ht).symm⟩
end PoincareMT.nD
end
section
open Set
open scoped Topology
namespace PoincareMT
set_option maxHeartbeats 800000 in
theorem wNn : Nonempty a4w := by
  classical
  let E := Qa ℝ (Fin 2)
  let c := fun q : aZ => chartAt E q
  have ahJ : ∀ q : aZ, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (c q q) r ⊆ (c q).target := by
    intro q
    exact Metric.nhds_basis_closedBall.mem_iff.mp
      ((c q).open_target.mem_nhds ((c q).map_source (mem_chart_source E q)))
  choose r hr htarget using ahJ
  let U : aZ → Set aZ := fun q =>
    (c q).source ∩ (c q) ⁻¹' Metric.ball (c q q) (r q)
  have hUopen : ∀ q, IsOpen (U q) := fun q =>
    (c q).continuousOn.isOpen_inter_preimage (c q).open_source Metric.isOpen_ball
  have hcover : (univ : Set aZ) ⊆ ⋃ q, U q := by
    intro q _
    refine mem_iUnion.mpr ⟨q, ?_⟩
    change q ∈ (c q).source ∧ c q q ∈ Metric.ball (c q q) (r q)
    exact ⟨mem_chart_source E q, Metric.mem_ball_self (hr q)⟩
  obtain ⟨s, hs⟩ := (isCompact_univ : Qm (univ : Set aZ)).elim_finite_subcover
    U hUopen hcover
  let e := (Fintype.equivFin s).symm
  refine ⟨{
    count := Fintype.card s
    chart := fun i => c (e i)
    fk5 := fun i => chart_mem_atlas E (e i).val
    domain := fun i => Metric.closedBall (c (e i) (e i)) (r (e i))
    wEI := fun i => isCompact_closedBall _ _
    aIH := fun i => htarget (e i)
    covers := ?_
  }⟩
  intro x
  obtain ⟨q, hq, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  let j : s := ⟨q, hq⟩
  refine ⟨e.symm j, ?_⟩
  simpa only [Equiv.apply_symm_apply] using
    (show x ∈ (c j).source ∧ c j x ∈ interior (Metric.closedBall (c j j) (r j)) from
      ⟨hx.1, Metric.ball_subset_interior_closedBall hx.2⟩)
end PoincareMT
end
section
open Matrix
namespace PoincareMT.nD
private def eTY : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, -1, 0; 0, 0, 1]
private theorem wSg :
    eTY ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [eTY, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
private theorem wSh : eTY.det = -1 := by
  norm_num [eTY, Matrix.det_fin_three, Matrix.cons_val_two]
private theorem wSi (r : ℝ) :
    eTY *ᵥ (EuclideanSpace.single (0 : Fin 3) r).ofLp =
      (EuclideanSpace.single (0 : Fin 3) r).ofLp := by
  ext i
  fin_cases i <;> simp [eTY, Matrix.mulVec, dotProduct]
theorem lOj (x : cZ) :
    ∃ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      aav A (EuclideanSpace.single (0 : Fin 3) ‖x‖) = x := by
  let u : cZ := EuclideanSpace.single 0 ‖x‖
  have hn : ‖u‖ = ‖x‖ := by simp [u]
  let T := (ℝ ∙ (u - x))ᗮ.reflection
  have hTx : T u = x := Submodule.reflection_sub hn
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let A := LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap
  have hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ := T.toMatrix_mem_unitaryGroup b b
  have hAu : A *ᵥ u.ofLp = x.ofLp := by
    change A *ᵥ (b.toBasis.repr u) = b.toBasis.repr x
    rw [LinearMap.toMatrix_mulVec_repr]
    change (b.toBasis.repr (T u) : Fin 3 → ℝ) = b.toBasis.repr x
    rw [hTx]
  have hdet : A.det = 1 ∨ A.det = -1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).mp hA)
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    apply sq_eq_one_iff.mp
    nlinarith
  rcases hdet with hp | hn
  · refine ⟨⟨A, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hA, hp⟩⟩, ?_⟩
    apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
    exact hAu
  · have hAR : A * eTY ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      apply Matrix.mem_specialOrthogonalGroup_iff.mpr
      refine ⟨(Matrix.orthogonalGroup (Fin 3) ℝ).mul_mem hA wSg, ?_⟩
      rw [Matrix.det_mul, hn, wSh]
      norm_num
    refine ⟨⟨A * eTY, hAR⟩, ?_⟩
    apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
    change (A * eTY) *ᵥ u.ofLp = x.ofLp
    rw [← Matrix.mulVec_mulVec, wSi]
    exact hAu
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
theorem wSH
    (g : RiemannianMetric 3 M) (D : aO g) (y : M)
    {r B : ℝ} (hr : 0 < r) (hB : 0 < B)
    (hnormal : aem g D (g.ball y r) = r⁻¹ ^ 2)
    (hscalar : ∀ x ∈ g.ball y r, B⁻¹ ≤ D.aF x ∧
      D.aF x ≤ B) :
    (Real.sqrt B)⁻¹ ≤ r ∧ r ≤ Real.sqrt B := by
  have hy : y ∈ g.ball y r := by
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 3) y y < ENNReal.ofReal r
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hbdd : BddAbove (range (fun z : g.ball y r => D.aF z.1)) :=
    ⟨B, by rintro _ ⟨z, rfl⟩; exact (hscalar z.1 z.2).2⟩
  have hsup : B⁻¹ ≤ aem g D (g.ball y r) ∧
      aem g D (g.ball y r) ≤ B := by
    constructor
    · exact (hscalar y hy).1.trans (le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩)
    · exact csSup_le ⟨_, ⟨⟨y, hy⟩, rfl⟩⟩ (by
        rintro _ ⟨z, rfl⟩
        exact (hscalar z.1 z.2).2)
  rw [hnormal] at hsup
  have yT : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hinv : r⁻¹ ≤ Real.sqrt B := by
    apply (sq_le_sq₀ (inv_nonneg.mpr hr.le) yT.le).mp
    simpa only [Real.sq_sqrt hB.le] using hsup.2
  have bOk : r ^ 2 ≤ B := by
    apply (inv_le_inv₀ hB (sq_pos_of_pos hr)).mp
    simpa only [inv_pow] using hsup.1
  constructor
  · have hi := (inv_le_inv₀ yT (inv_pos.mpr hr)).mpr hinv
    simpa only [inv_inv] using hi
  · apply (sq_le_sq₀ hr.le yT.le).mp
    rwa [Real.sq_sqrt hB.le]
theorem lOs
    (g : RiemannianMetric 3 M) (D : aO g) (y : M)
    {r B : ℝ} (hr : 0 < r) (hB : 1 ≤ B)
    (hnormal : aem g D (g.ball y r) = r⁻¹ ^ 2)
    (hscalar : ∀ x ∈ g.ball y r, B⁻¹ ≤ D.aF x ∧
      D.aF x ≤ B) :
    B⁻¹ ≤ r ∧ r ≤ B := by
  have am1 : 0 < B := zero_lt_one.trans_le hB
  have hs := g.wSH D y hr am1 hnormal hscalar
  have hsB : Real.sqrt B ≤ B := Real.sqrt_le_self_iff.mpr (Or.inr hB)
  exact ⟨((inv_le_inv₀ am1 (Real.sqrt_pos.mpr am1)).mpr hsB).trans hs.1,
    hs.2.trans hsB⟩
end PoincareMT.RiemannianMetric
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qp M] [Qs M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem pum
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1)
    {C : ℝ} (hC : N.aan ≤ C) (hC1 : 1 ≤ C) {y : M} (hy : y ∈ N.core) :
    C⁻¹ ≤ N.ajj y ∧ N.ajj y ≤ C := by
  apply g.lOs N.connection y
    (N.aOC y hy) hC1 (N.a28 y hy)
  intro x hx
  exact N.gFu ho hnormal hC
    (N.aZP y hy (subset_closure hx))
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nJ
variable {M X : Type*} [Qc M] [Qc X]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qe (Qa ℝ (Fin 3)) X]
  [Qg (𝓡 3) ∞ M] [Qg (𝓡 3) ∞ X]
  [Qp M] [Qs M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem pus
    {C : ℝ} (hC1 : 1 ≤ C) (hC : N.aan ≤ C)
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1)
    {h : RiemannianMetric 3 X} (D : aO h) (f : M → X)
    {U : Set M} (hU : U ⊆ N.carrier)
    (lZ : ∀ x ∈ U,
      |D.aF (f x) - N.connection.aF x| ≤ (2 * C)⁻¹) :
    ∀ y ∈ f '' U, (2 * C)⁻¹ ≤ D.aF y ∧ D.aF y ≤ 2 * C := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hi : C⁻¹ = 2 * (2 * C)⁻¹ := by field_simp
  have hinv : (2 * C)⁻¹ ≤ C := by
    have ht : 1 ≤ 2 * C := by linarith
    have hh : (2 * C)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr ht
    exact hh.trans hC1
  rintro y ⟨x, hx, rfl⟩
  have hbounds := N.gFu ho hnormal hC (hU hx)
  have yJ := abs_sub_le_iff.mp (lZ x hx)
  constructor <;> linarith
theorem wTT
    {C : ℝ} (hC : N.aan ≤ C)
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1)
    {x : M} (hx : x ∈ N.carrier) :
    aje g N.connection x ≤ C * C ^ (3 / 2 : ℝ) := by
  obtain ⟨b, hb, awQ⟩ := N.aND
  have hs := N.gFu ho hnormal hC hx
  have hp := Real.rpow_le_rpow (N.ahx x hx).le hs.2 (by norm_num : (0 : ℝ) ≤ 3 / 2)
  calc
    _ ≤ b * N.connection.aF x ^ (3 / 2 : ℝ) := awQ x hx
    _ ≤ C * N.connection.aF x ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (hb.le.trans hC) (Real.rpow_nonneg (N.ahx x hx).le _)
    _ ≤ C * C ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hp (N.axN.trans_le hC).le
theorem wTU
    {C : ℝ} (hC : N.aan ≤ C)
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1)
    {x : M} (hx : x ∈ N.carrier) :
    |N.connection.laplacian N.connection.aF x +
      2 * N.connection.z6 x| ≤ C * C ^ 2 := by
  obtain ⟨b, hb, ay2⟩ := N.aUC
  have hs := N.gFu ho hnormal hC hx
  have hCpos := N.axN.trans_le hC
  have hp := (sq_le_sq₀ (N.ahx x hx).le hCpos.le).mpr hs.2
  calc
    _ ≤ b * N.connection.aF x ^ 2 := ay2 x hx
    _ ≤ C * N.connection.aF x ^ 2 :=
      mul_le_mul_of_nonneg_right (hb.le.trans hC) (sq_nonneg _)
    _ ≤ C * C ^ 2 := mul_le_mul_of_nonneg_left hp hCpos.le
theorem wS3
    {C : ℝ} (hC1 : 1 ≤ C) (hC : N.aan ≤ C)
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1)
    {h : RiemannianMetric 3 X} (D : aO h) (f : M → X)
    {U : Set M} (hU : U ⊆ N.carrier)
    (hscalar : ∀ y ∈ f '' U, (2 * C)⁻¹ ≤ D.aF y)
    (lZ : ∀ x ∈ U,
      |aje h D (f x) - aje g N.connection x| ≤ 1) :
    ∀ y ∈ f '' U, aje h D y ≤
      ((C * C ^ (3 / 2 : ℝ) + 1) * (2 * C) ^ (3 / 2 : ℝ)) *
        D.aF y ^ (3 / 2 : ℝ) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  rintro y ⟨x, hx, rfl⟩
  have hs := hscalar (f x) ⟨x, hx, rfl⟩
  have agR : 0 < D.aF (f x) := (inv_pos.mpr (by positivity)).trans_le hs
  have hm : 1 ≤ 2 * C * D.aF (f x) :=
    (inv_le_iff_one_le_mul₀' (by positivity : 0 < 2 * C)).mp hs
  have hp : 1 ≤ (2 * C) ^ (3 / 2 : ℝ) * D.aF (f x) ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity : 0 ≤ 2 * C) agR.le]
    exact Real.one_le_rpow hm (by norm_num)
  have hg := N.wTT hC ho hnormal (hU hx)
  have he := (abs_sub_le_iff.mp (lZ x hx)).1
  calc
    _ ≤ C * C ^ (3 / 2 : ℝ) + 1 := by linarith
    _ ≤ (C * C ^ (3 / 2 : ℝ) + 1) *
        ((2 * C) ^ (3 / 2 : ℝ) * D.aF (f x) ^ (3 / 2 : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hp
    _ = _ := by ring
theorem wS4
    {C : ℝ} (hC1 : 1 ≤ C) (hC : N.aan ≤ C)
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1)
    {h : RiemannianMetric 3 X} (D : aO h) (f : M → X)
    {U : Set M} (hU : U ⊆ N.carrier)
    (hscalar : ∀ y ∈ f '' U, (2 * C)⁻¹ ≤ D.aF y)
    (lZ : ∀ x ∈ U,
      |(D.laplacian D.aF (f x) + 2 * D.z6 (f x)) -
        (N.connection.laplacian N.connection.aF x +
          2 * N.connection.z6 x)| ≤ 1) :
    ∀ y ∈ f '' U, |D.laplacian D.aF y + 2 * D.z6 y| ≤
      ((C * C ^ 2 + 1) * (2 * C) ^ 2) * D.aF y ^ 2 := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  rintro y ⟨x, hx, rfl⟩
  have hs := hscalar (f x) ⟨x, hx, rfl⟩
  have hm : 1 ≤ 2 * C * D.aF (f x) :=
    (inv_le_iff_one_le_mul₀' (by positivity : 0 < 2 * C)).mp hs
  have hp : 1 ≤ (2 * C) ^ 2 * D.aF (f x) ^ 2 := by
    rw [← mul_pow]
    nlinarith
  have hold := N.wTU hC ho hnormal (hU hx)
  have he0 := abs_le.mp (lZ x hx)
  have puJ := abs_le.mp hold
  have he : |D.laplacian D.aF (f x) + 2 * D.z6 (f x)| ≤
      C * C ^ 2 + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ C * C ^ 2 + 1 := by linarith
    _ ≤ (C * C ^ 2 + 1) * ((2 * C) ^ 2 * D.aF (f x) ^ 2) :=
      le_mul_of_one_le_right (by positivity) hp
    _ = _ := by ring
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
theorem puu
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {γ : ℝ → M} {η : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C)
    (hη : Qd 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 η (Icc a b))
    (hbound : ∀ t ∈ Ioo a b,
      (abs : ℝ → ℝ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) η t 1) ≤
        C * g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) :
    ENNReal.ofReal |η b - η a| ≤ ENNReal.ofReal C * g.pathELength γ a b := by
  have hd : EDist.edist (η a) (η b) ≤ Manifold.pathELength 𝓘(ℝ, ℝ) η a b := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ))]
    exact Manifold.riemannianEDist_le_pathELength hη rfl rfl hab
  have hscalar : ENNReal.ofReal |η b - η a| = EDist.edist (η a) (η b) := by
    rw [edist_comm, edist_eq_enorm_sub, Real.enorm_eq_ofReal_abs]
  rw [hscalar]
  apply hd.trans
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    g.aUb, ← restrict_Ioo_eq_restrict_Icc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  rw [enorm_tangentSpace_vectorSpace, Real.enorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_le_ofReal (hbound t ht)).trans_eq (ENNReal.ofReal_mul hC)
end PoincareMT.RiemannianMetric
namespace PoincareMT.d9
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem wTW
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hmem : MapsTo γ (Icc a b) N.carrier) :
    ENNReal.ofReal |(N.dD (γ b)).2 - (N.dD (γ a)).2| ≤
      ENNReal.ofReal (2 / N.scale) * g.pathELength γ a b := by
  have hi : Qd 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) 1
      (N.dD ∘ γ) (Icc a b) :=
    (N.afX.of_le (by simp)).comp hγ hmem
  have hη : Qd 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (Prod.snd ∘ (N.dD ∘ γ)) (Icc a b) :=
    contMDiff_snd.comp_contMDiffOn hi
  apply g.puu hab (div_nonneg (by norm_num) N.iO.le) hη
  intro t ht
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hγd := ((hγ t ht').contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
    (by simp)
  have hid := ((N.afX (γ t) (hmem ht')).contMDiffAt
    (N.rO.mem_nhds (hmem ht'))).mdifferentiableAt (by simp)
  rw [mfderiv_comp_apply t mdifferentiableAt_snd (hid.comp t hγd), mfderiv_snd]
  change |(mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (N.dD ∘ γ) t 1).2| ≤ _
  rw [mfderiv_comp_apply t hid hγd]
  exact N.ir5 (hmem ht') _
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.d9
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem puI (he : N.epsilon ≤ 1 / 8)
    {z : e8} (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : aiK z) :
    (7 / 8 : ℝ) * ada 0 z v v ≤
        N.scale⁻¹ ^ 2 * oP g N.cO z v v ∧
      N.scale⁻¹ ^ 2 * oP g N.cO z v v ≤
        (9 / 8 : ℝ) * ada 0 z v v := by
  have zL := N.puF hz v
  have oq : 0 ≤ ada 0 z v v := by
    unfold ada
    let a : Qa ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3)
      (fun q : aZ => (q : Qa ℝ (Fin 3))) z.1 v.1
    have hpos : 0 ≤ inner ℝ a a := real_inner_self_nonneg
    nlinarith [sq_nonneg v.2]
  have cQ := mul_le_mul_of_nonneg_right he oq
  constructor <;> nlinarith [(abs_le.mp zL).1, (abs_le.mp zL).2]
theorem wTn (he : N.epsilon ≤ 1 / 8)
    {x : M} (hx : x ∈ N.carrier) (v : Qb (𝓡 3) x) :
    |(mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v).2| ≤
      ((5 / 4 : ℝ) / N.scale) * g.cV x v := by
  let z := N.dD x
  let w := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := (N.aa3 x hx).2
  have hcomp := (N.puI he hz w).1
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
  have ad7 : 0 ≤ ((5 / 4 : ℝ) / N.scale) * g.cV x v := by
    exact mul_nonneg (div_nonneg (by norm_num) N.iO.le) (Real.sqrt_nonneg _)
  have hsq : |w.2| ^ 2 ≤ (((5 / 4 : ℝ) / N.scale) * g.cV x v) ^ 2 := by
    rw [hpull] at hcomp
    rw [sq_abs, mul_pow, hnorm]
    have heq : ((5 / 4 : ℝ) / N.scale) ^ 2 = (25 / 16 : ℝ) * N.scale⁻¹ ^ 2 := by ring
    rw [heq]
    nlinarith [mul_nonneg (sq_nonneg N.scale⁻¹) hinner]
  exact (sq_le_sq₀ (abs_nonneg _) ad7).mp hsq
theorem wTh (he : N.epsilon ≤ 1 / 8)
    {z : e8} (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a : ℝ) :
    g.cV (N.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z (0, a)) ≤
      (5 / 4 : ℝ) * N.scale * |a| := by
  have hcomp := (N.puI he hz (0, a)).2
  have oq : ada 0 z (0, a) (0, a) = a ^ 2 := by
    rw [← nD.lOI, nD.lOJ]
    norm_num [Fin.sum_univ_succ]
  rw [oq] at hcomp
  have abK := mul_le_mul_of_nonneg_left hcomp (sq_nonneg N.scale)
  have hcancel : N.scale ^ 2 * N.scale⁻¹ ^ 2 = 1 := by
    field_simp [N.iO.ne']
  rw [← mul_assoc, hcancel, one_mul] at abK
  change Real.sqrt _ ≤ _
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) N.iO.le) (abs_nonneg a), ?_⟩
  change oP g N.cO z (0, a) (0, a) ≤ _
  rw [mul_pow, mul_pow, sq_abs]
  nlinarith [mul_nonneg (sq_nonneg N.scale) (sq_nonneg a)]
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ab9
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {S : aew.{u}} {J : Set ℝ}
  (C : ab9 S J)
local instance : Qc C.limit.carrier.carrier := C.limit.carrier.topologicalSpace
local instance : Qe (Qa ℝ (Fin 3)) C.limit.carrier.carrier :=
  C.limit.carrier.chartedSpace
local instance : Qg (𝓡 3) ∞ C.limit.carrier.carrier := C.limit.carrier.isManifold
theorem wUq
    (q : C.limit.rS.carrier) {H : Set (Qa ℝ (Fin 3))}
    (hH : Qm H) (hHt : H ⊆ (extChartAt (𝓡 3) q).target) :
    let h0 : ∀ k, 0 ∈ Icc (-C.exhaustion.time k) 0 :=
      fun k => ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
    ∀ᶠ k : ℕ in atTop,
      (extChartAt (𝓡 3) q).symm '' H ⊆ C.exhaustion.space k ∧
      ∀ y ∈ H, ∀ v : Qa ℝ (Fin 3),
        let A := mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y
        (1 / 2 : ℝ) * (C.limit.flow.metric 0).inner
            ((extChartAt (𝓡 3) q).symm y) (A v) (A v) ≤
          (C.embedding k).abL 0 (h0 k)
            ((extChartAt (𝓡 3) q).symm y) (A v) (A v) ∧
        (C.embedding k).abL 0 (h0 k)
            ((extChartAt (𝓡 3) q).symm y) (A v) (A v) ≤
          2 * (C.limit.flow.metric 0).inner
            ((extChartAt (𝓡 3) q).symm y) (A v) (A v) := by
  let E := Qa ℝ (Fin 3)
  let h0 : ∀ k, 0 ∈ Icc (-C.exhaustion.time k) 0 :=
    fun k => ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
  let c := extChartAt (𝓡 3) q
  let g := C.limit.flow.metric 0
  let B : E → E →L[ℝ] E →L[ℝ] ℝ := g.c7 c.symm
  have hpos (y : E) (hy : y ∈ H) (v : E) (hv : v ≠ 0) : 0 < B y v v := by
    have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm (hHt hy)
    apply g.pos
    intro hz
    apply hv
    apply hi.injective
    rw [map_zero]
    convert! hz using 1
  obtain ⟨a, ha, nW⟩ := bVW hH
    ((g.apf q).continuousOn.mono hHt) hpos
  have hcompact : Qm (c.symm '' H) :=
    hH.image_of_continuousOn ((continuousOn_extChartAt_symm q).mono hHt)
  obtain ⟨j, hj⟩ := C.aoZ hcompact
  have hdom : ({0} ×ˢ H) ⊆ {p | p ∈ aXr C.limit q ∧
      c.symm p.2 ∈ C.exhaustion.space j} := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    rcases mem_singleton_iff.mp ht with rfl
    exact ⟨⟨C.limit.zero_mem, hHt hy⟩, hj ⟨y, hy, rfl⟩⟩
  obtain ⟨N, hjN, hN⟩ := C.aWC q j 0 ({0} ×ˢ H)
    (isCompact_singleton.prod hH) hdom (a / 18) (by positivity)
  filter_upwards [eventually_ge_atTop N] with k hk
  refine ⟨(hj.trans (C.exhaustion.avu (hjN.trans hk))), ?_⟩
  intro y hy v
  let A := mfderiv (𝓡 3) (𝓡 3) c.symm y
  let f := (C.embedding k).forward 0 (h0 k)
  let : Qj (Qb (𝓡 3) (f (c.symm y))) := by
    unfold TangentSpace
    infer_instance
  let : Qk ℝ (Qb (𝓡 3) (f (c.symm y))) := by
    unfold TangentSpace
    infer_instance
  let D : E →L[ℝ] Qb (𝓡 3) (f (c.symm y)) :=
    (mfderiv (𝓡 3) (𝓡 3) f (c.symm y)).comp A
  let Bk : E →L[ℝ] E →L[ℝ] ℝ :=
    S.scale (C.subsequence k) •
      (((S.flow (C.subsequence k)).metric
        ((S.base (C.subsequence k)).1 + 0 / S.scale (C.subsequence k))).inner
          (f (c.symm y))).bilinearComp D D
  have hentry (i l : Fin 3) :
      ‖(Bk - B y) (PiLp.single 2 i 1) (PiLp.single 2 l 1)‖ ≤ a / 18 := by
    have he := (hN k hk).2 i l (0, y) ⟨rfl, hy⟩
    have he' : |azQ (C.embedding k) q i l (0, y) -
        C.limit.carrier.ahT q
          (fun t x u w => (C.limit.flow.metric t).inner x u w) i l (0, y)| < a / 18 := by
      simpa only [← dist_eq_norm, dist_iteratedFDerivWithin_zero, Real.dist_eq] using he
    change |(C.embedding k).abL 0 (h0 k) (c.symm y)
        (A (PiLp.single 2 i 1)) (A (PiLp.single 2 l 1)) -
      g.inner (c.symm y) (A (PiLp.single 2 i 1)) (A (PiLp.single 2 l 1))| ≤ a / 18
    simpa only [azQ, dif_pos (h0 k),
      d5.ahT, EuclideanSpace.basisFun_apply] using he'.le
  have hnorm : ‖Bk - B y‖ ≤ a / 2 := by
    have hb := (Bk - B y).eTX
      (fun i => ((Bk - B y) (PiLp.single 2 i 1)).eTX
        (hentry i))
    norm_num only [Fintype.card_fin] at hb
    convert hb using 1
    ring
  have zL : |Bk v v - B y v v| ≤ (a / 2) * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖Bk - B y‖ * ‖v‖ * ‖v‖ := by
        simpa only [sub_apply, Real.norm_eq_abs] using
          (Bk - B y).le_opNorm₂ v v
      _ ≤ (a / 2) * ‖v‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)) (norm_nonneg v)
      _ = (a / 2) * ‖v‖ ^ 2 := by ring
  change (1 / 2 : ℝ) * B y v v ≤ Bk v v ∧ Bk v v ≤ 2 * B y v v
  have cZk : a * ‖v‖ ^ 2 ≤ B y v v := nW y hy v
  have cF7 : 0 ≤ B y v v := (mul_nonneg ha.le (sq_nonneg ‖v‖)).trans cZk
  constructor <;> nlinarith [(abs_le.mp zL).1, (abs_le.mp zL).2]
end PoincareMT.ab9
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem vX.pty {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    {f : M → ℝ} (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    vX (fun x v => f x * T x v) := by
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hT.1 x
    exact ⟨f x • A, fun v => by simp only [hA, smul_apply, smul_eq_mul]⟩
  · intro U hU X hX
    exact hf.contMDiffOn.mul (hT.2 U hU X hX)
theorem vX.wRj {k : ℕ}
    {S T : r6 n M k} (hS : vX S)
    (hT : vX T) :
    vX (fun x v => S x v - T x v) := by
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hS.1 x
    obtain ⟨B, hB⟩ := hT.1 x
    exact ⟨A - B, fun v => by simp only [hA, hB, sub_apply]⟩
  · intro U hU X hX
    exact (hS.2 U hU X hX).sub (hT.2 U hU X hX)
theorem vX.ptu {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (x : M) (v : Fin k → Qb (𝓡 n) x) :
    Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => T y (fun i => FiberBundle.extend (Qa ℝ (Fin n)) (v i) y)) x := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hs := hT.2 e.baseSet e.open_baseSet _ (fun i => M04.avC (v i))
  exact hs.contMDiffAt (e.open_baseSet.mem_nhds hx)
namespace aO
variable {g : RiemannianMetric n M}
theorem wRg {k : ℕ}
    (D : aO g) {T : r6 n M k}
    (hT : vX T) {f : M → ℝ}
    (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (v : Fin (k + 1) → Qb (𝓡 n) x) :
    D.j7 (fun y w => f y * T y w) x v =
      mvfderiv (𝓡 n) f x (v 0) * T x (fun i => v i.succ) +
        f x * D.j7 T x v := by
  have hprod := mvfderiv_fun_mul ((hf x).mdifferentiableAt (by simp))
    ((hT.ptu x (fun i => v i.succ)).mdifferentiableAt (by simp))
  simp only [j7, hprod, add_apply, smul_apply, smul_eq_mul,
    FiberBundle.extend_apply_self, ← Finset.mul_sum]
  ring
theorem wRk {k : ℕ} (D : aO g)
    {S T : r6 n M k} (hS : vX S)
    (hT : vX T) (x : M) (v : Fin k → Qb (𝓡 n) x) :
    D.agS (fun y w => S y w - T y w) x v =
      D.agS S x v - D.agS T x v := by
  have hDS := M04.aBA D hS
  have hDT := M04.aBA D hT
  simp only [agS, aaC,
    D.cYN hS hT, D.cYN hDS hDT,
    Finset.sum_sub_distrib]
end aO
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
open Set Filter
namespace PoincareMT.nD
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem dUb {g g' : RiemannianMetric n M} (h : g = g')
    (D : aO g) (D' : aO g') (x : M)
    (u v : Qb (𝓡 n) x) : D.e4 x u v = D'.e4 x u v := by
  subst g'
  exact D.b86 D' x u v
theorem irR {g g' : RiemannianMetric n M} (h : g = g')
    (D : aO g) (D' : aO g') (x : M) :
    D.iQ x = D'.iQ x := by
  subst g'
  exact D.dyg₉₉ D' x
noncomputable def ptl (J : Set ℝ)
    (g : ℝ → RiemannianMetric n M) (D : (t : ℝ) → aO (g t))
    (ahM : J.OrdConnected) (hne : J.Nontrivial)
    (hloc : ∀ t ∈ J, ∃ K : Set ℝ, ∃ F : bY n M K,
      t ∈ K ∧ K ∈ 𝓝[J] t ∧ g =ᶠ[𝓝[J] t] F.metric) : bY n M J where
  metric := g
  connection := D
  interval := ahM
  nontrivial := hne
  smooth := by
    intro p hp
    obtain ⟨K, F, htK, hK, heq⟩ := hloc p.1 hp.1
    have hprod : K ×ˢ (univ : Set M) ∈ 𝓝[J ×ˢ univ] p :=
      nhdsWithin_prod hK (by simp)
    have r8 : Tendsto (fun q : ℝ × M => q.1) (𝓝[J ×ˢ univ] p) (𝓝[J] p.1) :=
      continuousWithinAt_fst.tendsto_nhdsWithin (fun _ hq => hq.1)
    have hs := (F.smooth p ⟨htK, mem_univ p.2⟩).mono_of_mem_nhdsWithin hprod
    apply hs.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [heq.comp_tendsto r8] with q hq
    change g q.1 = F.metric q.1 at hq
    rw [hq]
  equation t ht x u v := by
    obtain ⟨K, F, htK, hK, heq⟩ := hloc t ht
    have c8h : g t = F.metric t := heq.eq_of_nhdsWithin ht
    rw [dUb c8h (D t) (F.connection t)]
    have hd := (F.equation t htK x u v).mono_of_mem_nhdsWithin hK
    apply hd.congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [heq] with s hs
    exact congrArg (fun m : RiemannianMetric n M => m.inner x u v) hs
end PoincareMT.nD
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT
@[instance_reducible] noncomputable def RiemannianMetric.fVz
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    [T3Space M] (g : RiemannianMetric n M) : Qy M :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qq (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  EMetricSpace.ofRiemannianMetric (𝓡 n) M
namespace nD
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin n)) M]
  [Qe (Qa ℝ (Fin n)) N]
  [Qg (𝓡 n) ∞ M] [Qg (𝓡 n) ∞ N]
  [T3Space M] [T3Space N] [Qp M] [Qp N]
  [Qs M] [Qs N]
theorem wUf
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : M → N) {C : ℝ≥0}
    (hbound : ∀ x y, h.edist (f x) (f y) ≤ (C : ℝ≥0∞) * g.edist x y)
    (A : Set M) :
    m7 h (f '' A) ≤
      (C : ℝ≥0∞) ^ n * m7 g A := by
  let : Qy M := g.fVz
  let : Qy N := h.fVz
  have zO : LipschitzWith C f := hbound
  have hH := zO.hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity) A
  rw [ENNReal.rpow_natCast] at hH
  change aO1 n * _ ≤
    (C : ℝ≥0∞) ^ n * (aO1 n * _)
  calc
    _ ≤ aO1 n *
        ((C : ℝ≥0∞) ^ n * _) := mul_le_mul_right hH _
    _ = _ := by ac_rfl
omit [Qp M] [Qs M] in
theorem eo7 (g h : RiemannianMetric n M)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x (v : Qb (𝓡 n) x),
      h.cV x v ≤ C * g.cV x v) (x y : M) :
    h.edist x y ≤ ENNReal.ofReal C * g.edist x y := by
  by_cases hxy : g.edist x y = ⊤
  · simp [hxy, (ENNReal.ofReal_pos.mpr hC).ne']
  let r : ℝ := (g.edist x y).toReal + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hy : y ∈ g.ball x r := by
    change g.edist x y < ENNReal.ofReal r
    rw [← ENNReal.ofReal_toReal hxy]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by dsimp [r]; linarith)
  have hx : x ∈ g.ball x r := by
    change g.edist x x < ENNReal.ofReal r
    change g.btQ.edist x x < ENNReal.ofReal r
    rw [g.btQ.edist_self]
    exact ENNReal.ofReal_pos.mpr hr
  exact RiemannianMetric.fDc
    g h x r C hr hC (fun z _ v => hbound z v) hx hy
theorem lOS (g h : RiemannianMetric n M)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x (v : Qb (𝓡 n) x),
      h.cV x v ≤ C * g.cV x v) (A : Set M) :
    m7 h A ≤ ENNReal.ofReal C ^ n * m7 g A := by
  have hdist := eo7 g h hC hbound
  have h := wUf g h id
    (C := Real.toNNReal C) hdist A
  simpa only [image_id, ENNReal.ofNNReal_toNNReal] using h
end nD
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
theorem flU
    {n m : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin m)) N]
    [Qg (𝓡 n) ∞ M] [Qg (𝓡 m) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric m N)
    (e : Qi M N)
    (hf : Qd (𝓡 n) (𝓡 m) 1 e e.source)
    (hi : Qd (𝓡 m) (𝓡 n) 1 e.symm e.target)
    {y : N} (hy : y ∈ e.target) {C : ℝ}
    (hbound : ∀ w : Qb (𝓡 n) (e.symm y),
      g.cV (e.symm y) w ≤ C * h.cV (e (e.symm y))
        (mfderiv (𝓡 n) (𝓡 m) e (e.symm y) w))
    (v : Qb (𝓡 m) y) :
    g.cV (e.symm y) (mfderiv (𝓡 m) (𝓡 n) e.symm y v) ≤
      C * h.cV y v := by
  have hx := e.map_target hy
  have huf : UniqueMDiffWithinAt (𝓡 n) e.source (e.symm y) :=
    e.open_source.uniqueMDiffWithinAt hx
  have hui : UniqueMDiffWithinAt (𝓡 m) e.target y :=
    e.open_target.uniqueMDiffWithinAt hy
  have hfa := ((hf (e.symm y) hx).contMDiffAt
    (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hia := ((hi y hy).contMDiffAt
    (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcomp := mfderivWithin_comp y hfa.mdifferentiableWithinAt
    hia.mdifferentiableWithinAt (fun z hz => e.map_target hz) hui
  have hright : ∀ z ∈ e.target, (e ∘ e.symm) z = id z := fun z hz => e.right_inv hz
  rw [mfderivWithin_congr_of_mem hright hy, mfderivWithin_id hui,
    mfderivWithin_eq_mfderiv huf hfa, mfderivWithin_eq_mfderiv hui hia] at hcomp
  have hid := congrArg (fun A => A v) hcomp.symm
  have hb := hbound (mfderiv (𝓡 m) (𝓡 n) e.symm y v)
  have hv : mfderiv (𝓡 n) (𝓡 m) e (e.symm y)
      (mfderiv (𝓡 m) (𝓡 n) e.symm y v) = v := hid
  rw [hv] at hb
  have hn : h.cV (e (e.symm y)) v = h.cV y v :=
    congrArg (fun z : N => h.cV z
      (show EuclideanSpace ℝ (Fin m) from v)) (e.right_inv hy)
  exact hb.trans_eq (congrArg (fun z => C * z) hn)
theorem jPF
    {n m : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin m)) N]
    [Qg (𝓡 n) ∞ M] [Qg (𝓡 m) ∞ N] [T3Space M]
    (g : RiemannianMetric n M) (h : RiemannianMetric m N)
    (e : Qi M N)
    (hf : Qd (𝓡 n) (𝓡 m) 1 e e.source)
    (hi : Qd (𝓡 m) (𝓡 n) 1 e.symm e.target)
    {o : M} (ho : o ∈ e.source) {r C : ℝ} (hC : 0 < C)
    (hcover : h.ball (e o) r ⊆ e.target)
    (hbound : ∀ x ∈ e.source, g.edist o x ≤ ENNReal.ofReal (C * r) →
      ∀ v : Qb (𝓡 n) x,
        g.cV x v ≤ C * h.cV (e x)
          (mfderiv (𝓡 n) (𝓡 m) e x v)) :
    h.ball (e o) r ⊆ e '' (g.ball o (C * r) ∩ e.source) := by
  apply g.wSj h e hi ho hC hcover
  intro y hy hdist v
  exact g.flU h e hf hi hy
    (hbound (e.symm y) (e.map_target hy) hdist) v
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
set_option backward.isDefEq.respectTransparency false in
theorem w2r (z : amy)
    (v : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) (hv : v ≠ 0) :
    0 < cST 0 z v v := by
  have : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
  let L := mvfderiv (𝓡 2) (fun q : aZ => q.1) z.1
  have hi : Function.Injective L := injective_mvfderiv_subtypeVal_sphere z.1
  have hnorm := sq_nonneg ‖L v.1‖
  have aek := sq_nonneg v.2
  by_contra h
  change ¬0 < 2 * (1 - 0) * inner ℝ (L v.1) (L v.1) + v.2 * v.2 at h
  have hle := le_of_not_gt h
  rw [real_inner_self_eq_norm_sq] at hle
  have fO : v.1 = 0 := hi (by
    rw [map_zero]
    apply norm_eq_zero.mp
    nlinarith)
  have kJ : v.2 = 0 := by nlinarith
  exact hv (Prod.ext fO kJ)
variable {g : RiemannianMetric 3 cZ}
set_option backward.isDefEq.respectTransparency false in
theorem w2s (e : ahQ g)
    (z : amy) (hz : 0 ≤ z.2) :
    Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate z) := by
  let L := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate z
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    by_contra hne
    have hpos := w2r z v hne
    have heq := e.amg z hz v v
    change g.inner (e.coordinate z) (L v) (L v) = _ at heq
    rw [hv] at heq
    simp only [map_zero] at heq
    linarith
  have hdim : Module.finrank ℝ (Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) =
      Module.finrank ℝ (Qb (𝓡 3) (e.coordinate z)) := by
    simp [TangentSpace]
  let : FiniteDimensional ℝ (Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) := by
    unfold TangentSpace
    infer_instance
  let : FiniteDimensional ℝ (Qb (𝓡 3) (e.coordinate z)) := by
    unfold TangentSpace
    infer_instance
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩
theorem dp6 (e : ahQ g)
    {z : amy} (hz : 0 < z.2) :
    Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e.coordinate z := by
  apply e.av5.contMDiffAt
  apply (isOpen_univ.prod isOpen_Ioi).mem_nhds
  exact ⟨mem_univ _, by change -e.collar < z.2; linarith [e.bm3]⟩
theorem ebD (e : ahQ g)
    {U : Set amy} (hU : IsOpen U) (hpos : ∀ z ∈ U, 0 < z.2) :
    IsOpen (e.coordinate '' U) := by
  apply lNd
    (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (J := 𝓡 3) hU
  · intro z hz
    exact (dp6 e (hpos z hz)).contMDiffWithinAt
  · intro z hz
    exact w2s e z (hpos z hz).le
theorem gFU (e : ahQ g)
    {z : amy} (hz : 0 ≤ z.2) : e.coordinate z ∈ e.carrier := by
  rw [← e.baW]
  exact ⟨z, ⟨mem_univ _, hz⟩, rfl⟩
theorem fVO (e : ahQ g)
    {z : amy} (hz : 0 < z.2) :
    Qf (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.inverse (e.coordinate z) := by
  let U : Set amy := univ ×ˢ Ioi (0 : ℝ)
  have hU : IsOpen (e.coordinate '' U) :=
    ebD e (isOpen_univ.prod isOpen_Ioi) (fun _ h => h.2)
  have hsub : e.coordinate '' U ⊆ e.carrier := by
    rintro _ ⟨w, hw, rfl⟩
    exact gFU e hw.2.le
  exact (e.yF.mono hsub).contMDiffAt
    (hU.mem_nhds ⟨z, ⟨mem_univ _, hz⟩, rfl⟩)
set_option backward.isDefEq.respectTransparency false in
theorem lPj (e : ahQ g)
    {z : amy} (hz : 0 < z.2)
    (u : Qb (𝓡 3) (e.coordinate z)) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate z
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) u) = u := by
  have hleft : e.inverse (e.coordinate z) = z :=
    e.aZ1 ⟨mem_univ _, hz.le⟩
  let U : Set amy := univ ×ˢ Ioi (0 : ℝ)
  have hU : IsOpen (e.coordinate '' U) :=
    ebD e (isOpen_univ.prod isOpen_Ioi) (fun _ h => h.2)
  have heq : e.coordinate ∘ e.inverse =ᶠ[𝓝 (e.coordinate z)] id := by
    filter_upwards [hU.mem_nhds ⟨z, ⟨mem_univ _, hz⟩, rfl⟩] with x hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact e.aZ2 (gFU e hw.2.le)
  have hc : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e.coordinate (e.inverse (e.coordinate z)) := by
    rw [hleft]
    exact (dp6 e hz).mdifferentiableAt (by simp)
  have hi := (fVO e hz).mdifferentiableAt (by simp)
  have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp _ hc hi, mfderiv_id] at hd
  have hu := congrArg (fun L => L u) hd
  change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate
    (e.inverse (e.coordinate z))
    (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) u) = u at hu
  convert! hu using 1
  rw [hleft]
set_option backward.isDefEq.respectTransparency false in
theorem pw1 (e : ahQ g)
    {z : amy} (hz : 0 < z.2)
    (u v : Qb (𝓡 3) (e.coordinate z)) :
    g.inner (e.coordinate z) u v = cST 0 z
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) u)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) v) := by
  have h := e.amg z hz.le
    (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) u)
    (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e.inverse (e.coordinate z) v)
  simpa only [lPj e hz] using h
end PoincareMT.nD
end
section
open scoped ContDiff Topology
namespace PoincareMT.nD
noncomputable def blc (a r : ℝ) : ℝ :=
  if r = 0 then 1 else (aSj a r / r) ^ 2
noncomputable def bP2 (a r : ℝ) : ℝ :=
  if r = 0 then 1 / 12 else (1 - blc a r) / r ^ 2
theorem jQf {a r : ℝ} (ha : 0 ≤ a)
    (hapi : a ≤ Real.pi / 2) (hr : 0 ≤ r) : 0 < blc a r := by
  by_cases h : r = 0
  · simp only [blc, h, if_true]
    norm_num
  · rw [blc, if_neg h]
    exact sq_pos_of_pos (div_pos (isF ha hapi (lt_of_le_of_ne hr (Ne.symm h)))
      (lt_of_le_of_ne hr (Ne.symm h)))
theorem wXi {a r : ℝ} (ha : 0 ≤ a)
    (hapi : a ≤ Real.pi / 2) (hr : 0 ≤ r) : blc a r ≤ 1 := by
  by_cases h : r = 0
  · simp only [blc, h, if_true, le_refl]
  · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
    have hpos : 0 ≤ aSj a r / r := (div_pos (isF ha hapi hrp) hrp).le
    have hle : aSj a r / r ≤ 1 :=
      (div_le_one hrp).mpr (wXj a hr)
    rw [blc, if_neg h]
    nlinarith
theorem lPz {a r : ℝ} (ha : 0 ≤ a)
    (hapi : a ≤ Real.pi / 2) (hr : 0 ≤ r) : 0 ≤ bP2 a r := by
  by_cases h : r = 0
  · simp only [bP2, h, if_true]
    norm_num
  · rw [bP2, if_neg h]
    exact div_nonneg (sub_nonneg.mpr (wXi ha hapi hr))
      (sq_nonneg r)
noncomputable def aXt (a : ℝ) (x : cZ) :
    cZ →L[ℝ] cZ →L[ℝ] ℝ :=
  let B : cZ →L[ℝ] cZ →L[ℝ] ℝ := innerSL ℝ
  blc a ‖x‖ • B +
    bP2 a ‖x‖ • (B x).smulRight (B x)
theorem ebH (a : ℝ) (x u v : cZ) :
    aXt a x u v = blc a ‖x‖ * inner ℝ u v +
      bP2 a ‖x‖ * (inner ℝ x u * inner ℝ x v) := rfl
theorem wWR (a : ℝ) (u v : cZ) :
    aXt a 0 u v = inner ℝ u v := by
  simp only [ebH, norm_zero, blc, if_true,
    inner_zero_left, mul_zero, one_mul, add_zero]
theorem wW1 (a : ℝ) (x u v : cZ) :
    aXt a x u v = aXt a x v u := by
  rw [ebH, ebH, real_inner_comm u v,
    mul_comm (inner ℝ x u) (inner ℝ x v)]
theorem pvV {a : ℝ} (ha : 0 ≤ a) (hapi : a ≤ Real.pi / 2)
    (x v : cZ) (hv : v ≠ 0) : 0 < aXt a x v v := by
  rw [ebH]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (jQf ha hapi (norm_nonneg x))
      (real_inner_self_pos.mpr hv))
    (mul_nonneg (lPz ha hapi (norm_nonneg x))
      (mul_self_nonneg _))
theorem wWG (a : ℝ)
    (A : cZ →ₗᵢ[ℝ] cZ) (x u v : cZ) :
    aXt a (A x) (A u) (A v) = aXt a x u v := by
  simp only [ebH, A.norm_map, A.inner_map_map]
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abI
variable {F : uO.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
  (e : abI F C origin scale I U)
noncomputable def wOW {V : Set C.carrier} (hV : V ⊆ U)
    (s : ℝ) (hs : s ∈ I) : V ≃ₜ (e.forward s hs '' V) := by
  have hmem (y : e.forward s hs '' V) : e.inverse s hs y ∈ V := by
    obtain ⟨x, hx, heq⟩ := y.property
    rw [← heq, e.tA s hs (hV hx)]
    exact hx
  refine {
    toFun := fun x => ⟨e.forward s hs x, mem_image_of_mem _ x.property⟩
    invFun := fun y => ⟨e.inverse s hs y, hmem y⟩
    left_inv := fun x => Subtype.ext (e.tA s hs (hV x.property))
    right_inv := fun y => Subtype.ext
      (e.z7 s hs ((image_mono hV) y.property))
    continuous_toFun := ?_
    continuous_invFun := ?_
  }
  · exact ((e.aa6 s hs).continuousOn.comp_continuous
      continuous_subtype_val (fun x => hV x.property)).subtype_mk _
  · exact ((e.yF s hs).continuousOn.comp_continuous
      continuous_subtype_val (fun y => (image_mono hV) y.property)).subtype_mk _
namespace brh
theorem psl (hU : IsOpen U) {s : ℝ} (hs : s ∈ I)
    {x : C.carrier} (hx : x ∈ U) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x) := by
  have hfinite : FiniteDimensional ℝ (Qa ℝ (Fin 3)) :=
    Module.Finite.of_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let : FiniteDimensional ℝ (Qb (𝓡 3) x) := by
    unfold TangentSpace
    exact hfinite
  let : FiniteDimensional ℝ (Qb (𝓡 3) (e.forward s hs x)) := by
    unfold TangentSpace
    exact hfinite
  have hd : Module.finrank ℝ (Qb (𝓡 3) x) =
      Module.finrank ℝ (Qb (𝓡 3) (e.forward s hs x)) := rfl
  have hi := e.flH hU hs hx
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
end brh
export brh (psl)
namespace brh
theorem irl (hU : IsOpen U) {V : Set C.carrier}
    (hV : IsOpen V) (hVU : V ⊆ U) {s : ℝ} (hs : s ∈ I) :
    IsOpen (e.forward s hs '' V) :=
  nD.lNd hV
    ((e.aa6 s hs).mono hVU)
    (fun _ hx => e.psl hU hs (hVU hx))
end brh
export brh (irl)
noncomputable def fVa (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ I) :
    Qi C.carrier (F.slice (origin + s / scale)).carrier where
  toFun := e.forward s hs
  invFun := e.inverse s hs
  source := U
  target := e.forward s hs '' U
  map_source' := fun _ hx => mem_image_of_mem _ hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [e.tA s hs hx]
  left_inv' := e.tA s hs
  right_inv' := e.z7 s hs
  continuousOn_toFun := (e.aa6 s hs).continuousOn
  continuousOn_invFun := (e.yF s hs).continuousOn
  open_source := hU
  open_target := e.irl hU hU (Subset.refl U) hs
theorem wOX (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ I) :
    Qd (𝓡 3) (𝓡 3) ∞ (e.fVa hU s hs)
      (e.fVa hU s hs).source :=
  e.aa6 s hs
theorem wOY (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ I) :
    Qd (𝓡 3) (𝓡 3) ∞ (e.fVa hU s hs).symm
      (e.fVa hU s hs).target :=
  e.yF s hs
end PoincareMT.abI
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
variable {S : aew.{u}} {J : Set ℝ}
  (C : ab9 S J)
theorem wQg
    (hsource : ∀ k t, t ∈ (S.flow k).interval →
      Nonempty (Diffeomorph (𝓡 3) (𝓡 3)
        ((S.flow k).slice t).carrier (Qa ℝ (Fin 3)) ∞)) :
    ¬ Qm (univ : Set C.limit.rS.carrier) := by
  intro hcompact
  obtain ⟨k, hk⟩ := hcompact.elim_directed_cover C.exhaustion.space
    C.exhaustion.ak0
    (fun x _ => C.exhaustion.bDj.symm ▸ mem_univ x)
    C.exhaustion.avu.directed_le
  have hzero : 0 ∈ Icc (-C.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
  let e := C.embedding k
  have ht : (S.base (C.subsequence k)).1 + 0 / S.scale (C.subsequence k) ∈
      (S.flow (C.subsequence k)).interval :=
    ((S.flow (C.subsequence k)).aXf _).mp
      ⟨e.forward 0 hzero C.limit.base⟩
  obtain ⟨psi⟩ := hsource (C.subsequence k) _ ht
  let f := psi ∘ e.forward 0 hzero
  have he (x : C.limit.rS.carrier) :
      Qf (𝓡 3) (𝓡 3) ∞ (e.forward 0 hzero) x :=
    (e.aa6 0 hzero x (hk (mem_univ x))).contMDiffAt
      ((C.exhaustion.ak0 k).mem_nhds (hk (mem_univ x)))
  have hf : Qn (𝓡 3) (𝓡 3) ∞ f :=
    fun x => (psi.contMDiff _).comp x (he x)
  have hinj (x : C.limit.rS.carrier) :
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x) := by
    change Function.Injective (mfderiv (𝓡 3) (𝓡 3) (psi ∘ e.forward 0 hzero) x)
    rw [mfderiv_comp x (psi.mdifferentiable (by simp) _)
      ((he x).mdifferentiableAt (by simp))]
    exact (psi.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (e.flH (C.exhaustion.ak0 k) hzero (hk (mem_univ x)))
  exact wQi
    (M := C.limit.rS.carrier) C.limit.base f hf hinj hcompact
end PoincareMT.nD
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure agj (g₀ : k5) where
  atlas : a4w
  flow : anL g₀
  aNY : flow.base.lifetime = 1
  complete : ∀ t ∈ Set.Ico 0 flow.base.lifetime,
    mC (flow.metric t)
  bPk : ∀ t ∈ Set.Ioo 0 flow.base.lifetime,
    pn1 (flow.connection t)
  bk5 : ∀ t ∈ Set.Ico 0 flow.base.lifetime,
    (flow.connection t).ahW
  apb : ∀ t ∈ Set.Ico 0 flow.base.lifetime,
    ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x : cZ, ∀ u v : Qb (𝓡 3) x,
        (flow.metric t).inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) =
            (flow.metric t).inner x u v
  bf0 : aHV g₀
  asymptotic : ∀ t₀ : ℝ, t₀ ∈ Set.Ico 0 flow.base.lifetime →
    ∀ epsilon : ℝ, 0 < epsilon →
      Nonempty (lKD atlas flow epsilon t₀)
  cSE : Nonempty (cSS flow)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped ContDiff Topology
universe u
theorem wGq
    (m : ℕ) {E P : Type u}
    [Qj E] [Qk ℝ E] [FiniteDimensional ℝ E]
    [Qj P] [Qk ℝ P] [FiniteDimensional ℝ P]
    {ι : Type*} {l : Filter ι}
    {F : ι → E → E} {G : E → E} {γ : ι → P × ℝ → E} {η : P × ℝ → E}
    {U K : Set P} {I : Set ℝ} {T : ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hT : 0 ≤ T) (hTI : Icc (0 : ℝ) T ⊆ I)
    (hK : Qm K) (hKU : K ⊆ U)
    (bxM : Jd ℝ ∞ η (U ×ˢ I))
    (aFm : ∀ᶠ i in l, Jd ℝ ∞ (γ i) (U ×ˢ I))
    (flm : ∀ᶠ i in l, ∀ p ∈ U, ∀ t ∈ I,
      Qz (fun s => γ i (p, s)) (F i (γ i (p, t))) t)
    (hF : ∀ᶠ i in l, ∀ p ∈ U, ∀ t ∈ I, Qx ℝ ∞ (F i) (γ i (p, t)))
    (jNW : ∀ p ∈ U, ∀ t ∈ I,
      Qz (fun s => η (p, s)) (G (η (p, t))) t)
    (aaL : aCh F G l univ)
    (z5 : aCh (fun i p => γ i (p, 0)) (fun p => η (p, 0)) l U) :
    TendstoUniformlyOn
      (fun i (z : P × ℝ) => iteratedFDeriv ℝ m (fun p => γ i (p, z.2)) z.1)
      (fun z : P × ℝ => iteratedFDeriv ℝ m (fun p => η (p, z.2)) z.1)
      l (K ×ˢ Icc (0 : ℝ) T) := by
  induction m generalizing E with
  | zero =>
    have hconv := poR hT
      (contDiffOn_univ.mp aaL.smooth |>.of_le (by simp)) hK
      (bxM.continuousOn.mono (prod_mono hKU hTI))
      (flm.mono fun i hi p hp t ht => hi p (hKU hp) t (hTI ht))
      (fun p hp t ht => jNW p (hKU hp) t (hTI ht))
      (fun R => aaL.fln (isCompact_closedBall _ R) (subset_univ _))
      (z5.fln hK hKU)
    have hc := (continuousMultilinearCurryFin0 ℝ P E).symm.isometry.uniformContinuous
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      hc.comp_tendstoUniformlyOn hconv
  | succ m ih =>
    let X := E × (P →L[ℝ] E)
    have oq : Jd ℝ ∞ (dpL η) (U ×ˢ I) := by
      intro z hz
      exact (bxM.contDiffAt ((hU.prod hI).mem_nhds hz)).dpL.contDiffWithinAt
    have adD : ∀ᶠ i in l, Jd ℝ ∞ (dpL (γ i)) (U ×ˢ I) := by
      filter_upwards [aFm] with i hi
      intro z hz
      exact (hi.contDiffAt ((hU.prod hI).mem_nhds hz)).dpL.contDiffWithinAt
    have lLg : ∀ p ∈ U, ∀ t ∈ I,
        Qz (fun s => dpL η (p, s))
          (ebd G (dpL η (p, t))) t := by
      intro p hp t ht
      exact poS
        (bxM.contDiffAt ((hU.prod hI).mem_nhds ⟨hp, ht⟩))
        ((show ∀ᶠ q in 𝓝 p, q ∈ U from hU.mem_nhds hp).mono
          fun q hq => jNW q hq t ht)
        ((contDiffOn_univ.mp aaL.smooth).differentiable (by simp) _)
    have lLh : ∀ᶠ i in l, ∀ p ∈ U, ∀ t ∈ I,
        Qz (fun s => dpL (γ i) (p, s))
          (ebd (F i) (dpL (γ i) (p, t))) t := by
      filter_upwards [aFm, flm, hF] with i his hio hif
      intro p hp t ht
      exact poS
        (his.contDiffAt ((hU.prod hI).mem_nhds ⟨hp, ht⟩))
        ((show ∀ᶠ q in 𝓝 p, q ∈ U from hU.mem_nhds hp).mono
          fun q hq => hio q hq t ht)
        ((hif p hp t ht).differentiableAt (by simp))
    have wGr : ∀ᶠ i in l, ∀ p ∈ U, ∀ t ∈ I,
        Qx ℝ ∞ (ebd (F i)) (dpL (γ i) (p, t)) := by
      filter_upwards [hF] with i hi
      exact fun p hp t ht => (hi p hp t ht).ebd
    have hconv := ih (E := X) oq adD lLh wGr lLg
      aaL.ebd (z5.prodMk z5.fderiv)
    let L := ContinuousLinearMap.snd ℝ E (P →L[ℝ] E)
    have yA : UniformContinuous
        (fun J : P [×m]→L[ℝ] X => L.compContinuousMultilinearMap J) :=
      uniformContinuous_snd.comp
        (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin m => P)
          E (P →L[ℝ] E)).symm.isometry.uniformContinuous
    have aAt := yA.comp_tendstoUniformlyOn hconv
    have aYO : TendstoUniformlyOn
        (fun i (z : P × ℝ) => iteratedFDeriv ℝ m
          (fderiv ℝ (fun p => γ i (p, z.2))) z.1)
        (fun z : P × ℝ => iteratedFDeriv ℝ m
          (fderiv ℝ (fun p => η (p, z.2))) z.1) l (K ×ˢ Icc (0 : ℝ) T) := by
      apply (aAt.congr ?_).congr_right ?_
      · filter_upwards [adD] with i hi
        intro z hz
        have hs := (hi.contDiffAt ((hU.prod hI).mem_nhds ⟨hKU hz.1, hTI hz.2⟩)).comp
          z.1 (contDiffAt_id.prodMk contDiffAt_const)
        exact (L.iteratedFDeriv_comp_left hs (by exact_mod_cast le_top)).symm
      · intro z hz
        have hs := (oq.contDiffAt ((hU.prod hI).mem_nhds ⟨hKU hz.1, hTI hz.2⟩)).comp
          z.1 (contDiffAt_id.prodMk contDiffAt_const)
        exact (L.iteratedFDeriv_comp_left hs (by exact_mod_cast le_top)).symm
    have hc := (continuousMultilinearCurryRightEquiv' ℝ m P E).symm.isometry.uniformContinuous
    simpa only [iteratedFDeriv_succ_eq_comp_right, Function.comp_def] using
      hc.comp_tendstoUniformlyOn aYO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter Set
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ}
private lemma evo
    {E G : Type*} [Qj E] [Qk ℝ E]
    [Qj G] [Qk ℝ G] [FiniteDimensional ℝ E]
    {f : ℝ → E →L[ℝ] G} {t : ℝ}
    (hf : ∀ v, Qx ℝ ∞ (fun s => f s v) t) :
    Qx ℝ ∞ f t := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contDiffAt.comp t
    (contDiffAt_pi.mpr fun i => hf _)
lemma zph
    (F : bY n M J) {k : ℕ} {T W : ℝ → r6 n M k}
    {t : ℝ} {x : M}
    (hT : ∀ s, vX (T s))
    (hreg : ∀ (y : M) (X : Fin k → (z : M) → Qb (𝓡 n) z),
      (∀ i, Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (X i)) y) →
      Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => T p.1 p.2 (fun i => X i p.2)) (t, y))
    (hW : ∀ (y : M) (z : Fin k → Qb (𝓡 n) y),
      Qz (fun s => T s y z) (W t y z) t)
    (v : Fin k → Qb (𝓡 n) x) (i : Fin k)
    {V : ℝ → Qb (𝓡 n) x} {V' : Qb (𝓡 n) x}
    (hV : Qz V V' t) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    Qz (fun s => T s x (Function.update v i (V s)))
      (W t x (Function.update v i (V t)) + T t x (Function.update v i V')) t := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  choose B hB using fun s => (hT s).1 x
  let L : ℝ → Qb (𝓡 n) x →L[ℝ] ℝ := fun s =>
    ((B s).toLinearMap v i).toContinuousLinearMap
  have hL (s : ℝ) (q : Qb (𝓡 n) x) : L s q = T s x (Function.update v i q) :=
    (hB s _).symm
  have hLs : Qx ℝ ∞ L t := by
    apply evo
    intro q
    let X := fun j => FiberBundle.extend (Qa ℝ (Fin n)) (Function.update v i q j)
    have hX (j : Fin k) := FiberBundle.contMDiffAt_extend (𝓡 n)
      (Qa ℝ (Fin n)) (k := ∞) (Function.update v i q j)
    have h := ((hreg x X hX).comp t
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt
    simpa only [Function.comp_def, id_eq, X, FiberBundle.extend_apply_self, hL] using h
  have hLd := (hLs.differentiableAt (by simp)).hasDerivAt
  have nT := hLd.clm_apply (hasDerivAt_const t (V t))
  have hcoef : (deriv L t) (V t) = W t x (Function.update v i (V t)) := by
    simpa only [map_zero, add_zero] using nT.unique
      ((hW x (Function.update v i (V t))).congr_of_eventuallyEq
        (Eventually.of_forall fun s => hL s (V t)))
  simpa only [hL, hcoef, add_comm] using hLd.clm_apply hV
lemma jMV
    (F : bY n M J) {k : ℕ} {T W : ℝ → r6 n M k}
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (hT : ∀ s, vX (T s))
    (hreg : ∀ (y : M) (X : Fin k → (z : M) → Qb (𝓡 n) z),
      (∀ i, Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (X i)) y) →
      Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => T p.1 p.2 (fun i => X i p.2)) (t, y))
    (hW : ∀ (y : M) (z : Fin k → Qb (𝓡 n) y),
      Qz (fun s => T s y z) (W t y z) t)
    (u : Qb (𝓡 n) x) (v : Fin k → Qb (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    let A := fun z : Qb (𝓡 n) x => deriv (fun s =>
      (F.connection s).connection (FiberBundle.extend (Qa ℝ (Fin n)) z) x) t
    Qz (fun s => (F.connection s).j7 (T s) x (Fin.cons u v))
      ((F.connection t).j7 (W t) x (Fin.cons u v) -
        ∑ i, T t x (Function.update v i (A (v i) u))) t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let X := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (v i)
  have hX (i : Fin k) :=
    FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) (v i)
  have hconn (i : Fin k) :=
    ((F.dA6 ht (hX i)).differentiableAt (by simp)).hasDerivAt
  have eaO (i : Fin k) := (hconn i).clm_apply (hasDerivAt_const t u)
  simp only [map_zero, add_zero] at eaO
  have z8 := Poincare.Manifold.c64
    (hreg x X hX) (fun y => hW y (fun i => X i y)) u
  have aFt (i : Fin k) := F.zph hT hreg hW v i (eaO i)
  have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ => aFt i
  have h := z8.sub hsum
  convert h using 1 <;> try rfl
  · funext s
    simp only [aO.j7, Fin.cons_zero, Fin.cons_succ,
      Pi.sub_apply, Finset.sum_apply, X]
  · simp only [aO.j7, Fin.cons_zero, Fin.cons_succ,
      Finset.sum_add_distrib, sub_sub, X]
end PoincareMT.bY
end
section
open MeasureTheory
open scoped ENNReal
namespace PoincareMT.ahq.Measure
theorem d7Z (n : ℕ) :
    Measure.IsAddHaarMeasure
      (Measure.hausdorffMeasure (n : ℝ) : Measure (Qa ℝ (Fin n))) := by
  simpa using (inferInstance : Measure.IsAddHaarMeasure
    (Measure.hausdorffMeasure (Module.finrank ℝ (Qa ℝ (Fin n)) : ℝ) :
      Measure (Qa ℝ (Fin n))))
theorem fNM (n : ℕ) :
    0 < Measure.hausdorffMeasure (n : ℝ)
      (Metric.ball (0 : Qa ℝ (Fin n)) 1) := by
  let := d7Z n
  exact Metric.measure_ball_pos _ _ zero_lt_one
theorem eO1 (n : ℕ) :
    Measure.hausdorffMeasure (n : ℝ)
      (Metric.ball (0 : Qa ℝ (Fin n)) 1) < ∞ := by
  let := d7Z n
  exact measure_ball_lt_top
theorem edN (n : ℕ) : 0 < aO1 n :=
  ENNReal.div_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
    (eO1 n).ne
theorem euclideanVolumeCalibration_smul_hausdorff (n : ℕ) :
    aO1 n •
      (Measure.hausdorffMeasure (n : ℝ) : Measure (Qa ℝ (Fin n))) = volume := by
  let H : Measure (Qa ℝ (Fin n)) := Measure.hausdorffMeasure (n : ℝ)
  let : Measure.IsAddHaarMeasure H := d7Z n
  let c : NNReal := Measure.addHaarScalarFactor volume H
  have ePK : (volume : Measure (Qa ℝ (Fin n))) = c • H :=
    Measure.isAddLeftInvariant_eq_smul volume H
  have hball := congrArg
    (fun μ : Measure (Qa ℝ (Fin n)) ↦ μ (Metric.ball 0 1)) ePK
  have hc : aO1 n = (c : ℝ≥0∞) := by
    unfold aO1
    rw [hball]
    exact ENNReal.mul_div_cancel_right (fNM n).ne'
      (eO1 n).ne
  rw [hc]
  exact ePK.symm
end PoincareMT.ahq.Measure
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem j0A
    (g : RiemannianMetric n M) {f : M → ℝ} {U : Set M}
    (hf : Qv f U) {C : ℝ≥0}
    (hsupport : ∀ q ∈ U, ∃ B : M → ℝ,
      Qh (𝓡 n) (𝓘(ℝ, ℝ)) B q ∧ B q = f q ∧
        (∀ᶠ x in 𝓝 q, f x ≤ B x) ∧ ∀ v : Qb (𝓡 n) q,
          |mvfderiv (𝓡 n) B q v| ≤ C * g.cV q v)
    {x₀ x y : M} {r : ℝ≥0}
    (hball : ∀ q, g.edist x₀ q < (r : ℝ≥0∞) + r + r → q ∈ U)
    (hx : g.edist x₀ x < r) (hy : g.edist x₀ y < r) :
    edist (f x) (f y) ≤ (C : ℝ≥0∞) * g.edist x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hd : g.edist x y < (r : ℝ≥0∞) + r := by
    calc
      g.edist x y ≤ g.edist x x₀ + g.edist x₀ y :=
        Manifold.riemannianEDist_triangle
      _ < (r : ℝ≥0∞) + r := ENNReal.add_lt_add
        (by simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using hx) hy
  let : (𝓝[>] (g.edist x y)).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, hd⟩
  have hlim : Tendsto (fun R : ℝ≥0∞ ↦ (C : ℝ≥0∞) * R)
      (𝓝[>] (g.edist x y)) (𝓝 ((C : ℝ≥0∞) * g.edist x y)) :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hd)] with R hR a2H
  obtain ⟨γ, hγx, hγy, hγ, uj, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt
      (I := 𝓡 n) hR zero_lt_one
  have hγU : MapsTo γ (Icc 0 1) U := by
    intro t ht
    apply hball
    have hprefix : g.edist x (γ t) ≤ g.pathELength γ 0 1 :=
      (Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn hγx rfl ht.1).trans
        (Manifold.pathELength_mono le_rfl ht.2)
    calc
      g.edist x₀ (γ t) ≤ g.edist x₀ x + g.edist x (γ t) :=
        Manifold.riemannianEDist_triangle
      _ ≤ g.edist x₀ x + g.pathELength γ 0 1 := add_le_add_right hprefix _
      _ < (r : ℝ≥0∞) + (r + r) :=
        ENNReal.add_lt_add hx (uj.trans a2H)
      _ = (r : ℝ≥0∞) + r + r := (add_assoc _ _ _).symm
  have abf := meY g hf C.coe_nonneg hsupport hγ hγU
  simp only [hγx, hγy, ENNReal.ofReal_coe_nnreal] at abf
  exact abf.trans (mul_le_mul_right uj.le _)
end PoincareMT.ahq.Measure
end
section
noncomputable section
open Set
open scoped ENNReal
namespace Poincare.aCt
theorem obq
    {E : Type*} [Qj E] [Qk ℝ E]
    {S : Set E} {R : ℝ}
    (ab8 : ∀ v ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a • v ∈ S)
    {v : E} (hv : v ∈ S \ aVz S R)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    a • v ∈ S \ aVz S R := by
  refine ⟨ab8 v hv.1 a ha0.le ha1, ?_⟩
  intro hterm
  by_cases hv0 : v = 0
  · exact hterm.2.1 (by simp [hv0])
  obtain ⟨q, hq, hqR, hqS⟩ : ∃ q : ℚ, 1 < (q : ℝ) ∧ (q : ℝ) * ‖v‖ < R ∧
      (q : ℝ) • v ∈ S := by
    by_contra h
    exact hv.2 ⟨hv.1, hv0, mem_iInter.mpr (fun q hq => h ⟨q, hq⟩)⟩
  have hqa : (q : ℝ) * ‖a • v‖ < R := by
    rw [norm_smul, Real.norm_of_nonneg ha0.le]
    have hq0 : 0 ≤ (q : ℝ) := by linarith
    calc
      (q : ℝ) * (a * ‖v‖) ≤ (q : ℝ) * (1 * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha1 (norm_nonneg v)) hq0
      _ < R := by simpa only [one_mul] using hqR
  have kUR : (q : ℝ) • (a • v) ∈ S := by
    simpa only [smul_smul, mul_comm] using ab8 _ hqS a ha0.le ha1
  exact (mem_iInter.mp hterm.2.2 q) ⟨hq, hqa, kUR⟩
end Poincare.aCt
end
end
section
noncomputable section
open Set
namespace Poincare.aCt
theorem tra
    {E : Type*} [Qj E] [Qk ℝ E]
    {S : Set E} {R : ℝ} (h0 : (0 : E) ∈ S) (hS : S ⊆ Metric.ball 0 R)
    (ab8 : ∀ v ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a • v ∈ S)
    {θ : E} (hθ : ‖θ‖ = 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ R ∧
      ∀ t : ℝ, 0 < t → (t • θ ∈ S \ aVz S R ↔ t < c) := by
  let A : Set ℝ := {t | 0 ≤ t ∧ t • θ ∈ S}
  have hA0 : 0 ∈ A := ⟨le_rfl, by simpa using h0⟩
  have hAR (t : ℝ) (ht : t ∈ A) : t < R := by
    have h := mem_ball_zero_iff.mp (hS ht.2)
    simpa only [norm_smul, Real.norm_of_nonneg ht.1, hθ, mul_one] using h
  have hL9 : BddAbove A := ⟨R, fun t ht => (hAR t ht).le⟩
  refine ⟨sSup A, le_csSup hL9 hA0,
    csSup_le ⟨0, hA0⟩ (fun t ht => (hAR t ht).le), ?_⟩
  intro t ht
  have htθ : ‖t • θ‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, hθ, mul_one]
  have htne : t • θ ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [htθ, norm_zero] at this
    exact ht.ne' this
  constructor
  · intro htS
    obtain ⟨q, hq, hqR, hqS⟩ : ∃ q : ℚ, 1 < (q : ℝ) ∧
        (q : ℝ) * ‖t • θ‖ < R ∧ (q : ℝ) • (t • θ) ∈ S := by
      by_contra h
      exact htS.2 ⟨htS.1, htne, mem_iInter.mpr (fun q hq => h ⟨q, hq⟩)⟩
    have hqt : t < (q : ℝ) * t := by nlinarith
    exact hqt.trans_le (le_csSup hL9
      ⟨ht.le.trans hqt.le, by simpa only [smul_smul] using hqS⟩)
  · intro htc
    obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup ⟨0, hA0⟩ htc
    have hs0 : 0 < s := ht.trans hts
    have jg : (t / s) • (s • θ) = t • θ := by
      rw [smul_smul, div_mul_cancel₀ _ hs0.ne']
    have htS : t • θ ∈ S := jg ▸
      ab8 _ hs.2 (t / s) (div_nonneg ht.le hs0.le)
        ((div_le_one hs0).mpr hts.le)
    refine ⟨htS, ?_⟩
    intro hterm
    obtain ⟨q, hq1, tvW⟩ := exists_rat_btwn
      (show (1 : ℝ) < s / t from (lt_div_iff₀ ht).mpr (by simpa using hts))
    have hqt : (q : ℝ) * t < s := (lt_div_iff₀ ht).mp tvW
    have hq0 : 0 ≤ (q : ℝ) := by linarith
    have hqS : (q : ℝ) • (t • θ) ∈ S := by
      have h := ab8 _ hs.2 ((q : ℝ) * t / s)
        (div_nonneg (mul_nonneg hq0 ht.le) hs0.le) ((div_le_one hs0).mpr hqt.le)
      simpa only [smul_smul, div_mul_cancel₀ _ hs0.ne'] using h
    exact (mem_iInter.mp hterm.2.2 q)
      ⟨hq1, by rw [htθ]; exact hqt.trans (hAR s hs), hqS⟩
end Poincare.aCt
end
end
section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set VectorField
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g0 : RiemannianMetric n M} (D0 : aO g0) (g : RiemannianMetric n M)
private noncomputable def dNy (x : M) :
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ]
      Qb (𝓡 n) x →L[ℝ] ℝ :=
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  D0.connection.derivMetricTensor x
private theorem jkD {X Y Z : (x : M) → Qb (𝓡 n) x}
    {x : M}
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) x)
    (hZ : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Z) x) :
    dNy D0 g x (Y x) (Z x) (X x) =
      mvfderiv (𝓡 n) (fun y => g.inner y (Y y) (Z y)) x (X x) -
        g.inner x (D0.connection Y x (X x)) (Z x) -
        g.inner x (Y x) (D0.connection Z x (X x)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact D0.connection.derivMetricTensor_apply (X := X) x hY hZ
private theorem n1T (x : M) (u v w : Qb (𝓡 n) x) :
    dNy D0 g x u v w = dNy D0 g x v u w := by
  let U := FiberBundle.extend (Qa ℝ (Fin n)) u
  let V := FiberBundle.extend (Qa ℝ (Fin n)) v
  let W := FiberBundle.extend (Qa ℝ (Fin n)) w
  have hU := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) u
  have hV := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) v
  have h1 := jkD D0 g (X := W) hU hV
  have h2 := jkD D0 g (X := W) hV hU
  simp only [W, FiberBundle.extend_apply_self] at h1 h2
  rw [h1, h2]
  have heq : (fun y => g.inner y (U y) (V y)) =
      fun y => g.inner y (V y) (U y) := funext fun y => g.symm y _ _
  change mvfderiv (𝓡 n) (fun y => g.inner y (U y) (V y)) x w -
      g.inner x (D0.connection U x w) v - g.inner x u (D0.connection V x w) =
    mvfderiv (𝓡 n) (fun y => g.inner y (V y) (U y)) x w -
      g.inner x (D0.connection V x w) u - g.inner x v (D0.connection U x w)
  rw [heq, g.symm x (D0.connection U x w) v, g.symm x u (D0.connection V x w)]
  ring
private noncomputable def fFC (x : M) :
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V := Qb (𝓡 n) x
  letI : FiniteDimensional ℝ V := VectorBundle.finiteDimensional ℝ
    (Qa ℝ (Fin n)) (Qb (𝓡 n) : M → Type _) x
  let Q := dNy D0 g x
  let P := (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).toContinuousLinearMap.comp Q
  let K := (2⁻¹ : ℝ) • (P + P.flip - Q.flip)
  (ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) V (g.inner x).inverse).comp K
private theorem hl8 (x : M) (u v w : Qb (𝓡 n) x) :
    g.inner x (fFC D0 g x v u) w =
      (2⁻¹ : ℝ) * (dNy D0 g x v w u + dNy D0 g x u w v -
        dNy D0 g x u v w) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := congrArg (fun L => L w) ((g.akx x).self_apply_inverse
    ((2⁻¹ : ℝ) • ((dNy D0 g x v).flip u +
      (dNy D0 g x u).flip v - dNy D0 g x u v)))
  convert! h using 1
private theorem s47 (x : M) (u v : Qb (𝓡 n) x) :
    fFC D0 g x u v = fFC D0 g x v u := by
  apply (g.akx x).injective
  ext w
  rw [hl8, hl8, n1T D0 g x v u w]
  ring
private theorem s48 (x : M) (u v w : Qb (𝓡 n) x) :
    g.inner x (fFC D0 g x v u) w +
      g.inner x v (fFC D0 g x w u) = dNy D0 g x v w u := by
  rw [g.symm x v, hl8, hl8,
    n1T D0 g x w v u]
  ring
private noncomputable def cPa :
    CovariantDerivative (𝓡 n) (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
  D0.connection.addOneForm (fFC D0 g)
private theorem hl9
    (Y : (x : M) → Qb (𝓡 n) x) (x : M) (v : Qb (𝓡 n) x) :
    cPa D0 g Y x v = D0.connection Y x v +
      fFC D0 g x (Y x) v := rfl
private theorem s49 : (cPa D0 g).torsion = 0 := by
  apply (CovariantDerivative.torsion_eq_zero_iff _).mpr
  intro X Y x hX hY
  have h := D0.connection.torsion_eq_zero_iff.mp D0.aTg hX hY
  rw [hl9, hl9,
    s47 D0 g x (Y x) (X x)]
  simpa only [add_sub_add_right_eq_sub] using h
private theorem s5a :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    (cPa D0 g).IsMetricCompatible := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply (CovariantDerivative.isMetricCompatible_iff _).mpr
  intro x X Y Z hX hY hZ
  have h := jkD D0 g (X := X) hY hZ
  have hc := s48 D0 g x (X x) (Y x) (Z x)
  change mvfderiv (𝓡 n) (fun y => g.inner y (Y y) (Z y)) x (X x) =
    g.inner x (cPa D0 g Y x (X x)) (Z x) +
      g.inner x (Y x) (cPa D0 g Z x (X x))
  rw [hl9, hl9]
  simp only [map_add, add_apply]
  linarith
private theorem kPS
    {X Y Z : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) x) :
    Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => dNy D0 g y (Y y) (Z y) (X y)) x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hs := ((djV (hY.inner_bundle hZ) hX).sub
    ((D0.aPr hX hY).inner_bundle hZ)).sub
    (hY.inner_bundle (D0.aPr hX hZ))
  apply hs.congr_of_eventuallyEq
  filter_upwards [bHI hY,
    bHI hZ] with y hy hz
  exact jkD D0 g hy hz
private theorem s5b
    {X Y Z : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) x) :
    Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (cPa D0 g Y y (X y)) (Z y)) x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hs := ((kPS D0 g hX hY hZ).add
    (kPS D0 g hY hX hZ)).sub
      (kPS D0 g hZ hX hY)
  have hh := ((D0.aPr hX hY).inner_bundle hZ).add
    ((ContinuousLinearMap.lsmul ℝ ℝ (2⁻¹ : ℝ)).contDiff.contMDiff.contMDiffAt.comp x hs)
  convert! hh using 1
  funext y
  rw [hl9, map_add, add_apply, hl8]
  rfl
private theorem s5c
    {X Y : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) x) :
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (fun y => cPa D0 g Y y (X y))) x := by
  apply g.fDJ
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply bkb
  intro v
  let E := Qa ℝ (Fin n)
  let V := Qb (𝓡 n) (M := M)
  let e := trivializationAt E V x
  have hv : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y v) x := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
  have hZ := (e.contMDiffAt_symmL (IB := 𝓡 n) (n := ∞)
    (FiberBundle.mem_baseSet_trivializationAt E V x)).clm_bundle_apply hv
  have h := s5b D0 g hX hY hZ
  change Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
    (fun y => (ContinuousLinearMap.inCoordinates E V ℝ (fun _ : M => ℝ)
      x y x y (g.inner y (cPa D0 g Y y (X y)))) v) x
  have he : trivializationAt ℝ (fun _ : M => ℝ) x = Bundle.Trivial.trivialization M ℝ := rfl
  simpa only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    he, Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply] using h
private theorem s5d :
    CovariantDerivative.ContMDiffCovariantDerivative (cPa D0 g) ∞ := by
  constructor
  constructor
  intro Y hY
  apply contMDiffOn_univ.mpr
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply bkb
  intro v
  let E := Qa ℝ (Fin n)
  let V := Qb (𝓡 n) (M := M)
  let e := trivializationAt E V x
  have hv : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y v) x := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
  have hX := (e.contMDiffAt_symmL (IB := 𝓡 n) (n := ∞)
    (FiberBundle.mem_baseSet_trivializationAt E V x)).clm_bundle_apply hv
  have aaL := s5c D0 g hX ((contMDiffOn_univ.mp hY) x)
  have hc := (contMDiffAt_totalSpace.mp aaL).2
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E V x)]
    with y hy
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy]
noncomputable def dkL : aO g where
  connection := cPa D0 g
  smooth := s5d D0 g
  aTg := s49 D0 g
  a7t := s5a D0 g
end PoincareMT.aO
end
section
set_option maxSynthPendingDepth 5
open scoped Manifold ContDiff Topology
open Filter Set VectorField
namespace PoincareMT
variable {n : ℕ} {g : PoincareMT.RiemannianMetric n (Qa ℝ (Fin n))}
private lemma hmZ (x v : Qa ℝ (Fin n)) :
    Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y : Qa ℝ (Fin n) => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n)) y (E := Qb (𝓡 n)) v) x := by
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  simpa using (contMDiffAt_const (I := 𝓡 n) (I' := 𝓡 n) (c := v) (x := x))
namespace RiemannianMetric
def jd (g : RiemannianMetric n (Qa ℝ (Fin n))) :
    Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ := fun y => g.inner y
theorem afL (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n)) :
    Qx ℝ ∞ g.jd x := by
  apply contMDiffAt_iff_contDiffAt.mp
  apply bkb
  intro u
  apply bkb
  intro v
  have h := ((g.contMDiff x).clm_bundle_apply (hmZ x u)).clm_bundle_apply
    (hmZ x v)
  have hh := (Bundle.contMDiffAt_totalSpace.mp h).2
  simp at hh
  convert! hh using 1
end RiemannianMetric
noncomputable def asL
    {V : Type*} [Qj V] [Qk ℝ V]
    (B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) (u v : V) : V →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • (B u v + (B v).flip u - (B.flip u).flip v)
theorem s5h
    {V : Type*} [Qj V] [Qk ℝ V] (u v : V) :
    Je (fun B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ => asL B u v) := by
  have hf : Je (fun B : V →L[ℝ] V →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous
  have hf' : Je (fun B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V (V →L[ℝ] ℝ)).continuous
  unfold asL
  fun_prop
namespace aO
set_option backward.isDefEq.respectTransparency false in
theorem bZK (D : aO g)
    (x u v w : Qa ℝ (Fin n)) :
    2 * g.inner x (D.connection (fun _ : Qa ℝ (Fin n) => v) x u) w =
      fderiv ℝ (fun y : Qa ℝ (Fin n) => g.inner y v w) x u +
      fderiv ℝ (fun y : Qa ℝ (Fin n) => g.inner y w u) x v -
      fderiv ℝ (fun y : Qa ℝ (Fin n) => g.inner y u v) x w := by
  have h := D.djU
    ((hmZ x u).mdifferentiableAt (by simp))
    ((hmZ x v).mdifferentiableAt (by simp))
    ((hmZ x w).mdifferentiableAt (by simp))
  simp only [aiR, mvfderiv, mfderiv_eq_fderiv,
    mlieBracket, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin,
    fderivWithin_univ, fderiv_const_apply] at h
  simp +instances [NormedSpace.fromTangentSpace] at h
  convert! h using 2
set_option backward.isDefEq.respectTransparency false in
theorem bbL (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    D.connection (fun _ : Qa ℝ (Fin n) => v) x u =
      (g.jd x).inverse
        (asL (V := Qa ℝ (Fin n))
          (fderiv ℝ g.jd x)
          u v) := by
  symm
  have hginv : (g.jd x).IsInvertible := by
    convert! g.akx x
  apply hginv.inverse_apply_eq.mpr
  ext w
  have hd (a b c : Qa ℝ (Fin n)) :
      fderiv ℝ (fun y : Qa ℝ (Fin n) => g.inner y a b) x c =
        (fderiv ℝ g.jd x c) a b := by
    have hG := ((g.afL x).differentiableAt (by simp)).hasFDerivAt
    have h := (hG.clm_apply (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
    have hh := congrArg (fun L => L c) h.fderiv
    simp at hh
    convert! hh using 1
  have h := D.bZK x u v w
  rw [hd, hd, hd] at h
  simp only [asL, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, RiemannianMetric.jd]
  have hh := congrArg (fun a : ℝ => (2⁻¹ : ℝ) * a) h.symm
  simp only [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul] at hh
  convert! hh using 1
theorem sCm
    {ι : Type*} {l : Filter ι}
    {aa1 : ι → RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (x u v : Qa ℝ (Fin n))
    (hzero : Tendsto (fun i => (aa1 i).jd x) l
      (𝓝 (g.jd x)))
    (hone : Tendsto (fun i => fderiv ℝ (aa1 i).jd x) l
      (𝓝 (fderiv ℝ g.jd x))) :
    Tendsto (fun i => (aiq i).connection (fun _ : Qa ℝ (Fin n) => v) x u) l
      (𝓝 (D.connection (fun _ : Qa ℝ (Fin n) => v) x u)) := by
  simp_rw [bbL]
  have hginv : (g.jd x).IsInvertible := by
    convert! g.akx x
  have hi := (hginv.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp hzero
  have hc := (s5h u v).tendsto _ |>.comp hone
  exact (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (hi.prodMk_nhds hc)
end aO
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem gmf (D D' : aO g)
    {Y : (x : M) → Qb (𝓡 n) x} {x : M}
    (hY : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) x) (v : Qb (𝓡 n) x) :
    D.connection Y x v = D'.connection Y x v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  have hX := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) v
  have hZ := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) w
  have h₁ := D.djU hX hY hZ
  have h₂ := D'.djU hX hY hZ
  simp only [aiR, FiberBundle.extend_apply_self] at h₁ h₂
  change g.inner x (D.connection Y x v) w = g.inner x (D'.connection Y x v) w
  linarith
theorem n1V (D D' : aO g)
    {X Y : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (v : Qb (𝓡 n) x) :
    D.connection (D.aiR X Y) x v =
      D'.connection (D'.aiR X Y) x v := by
  have hD := D.aPr hX hY
  have hD' := D'.aPr hX hY
  have heq : D.aiR X Y =ᶠ[𝓝 x]
      D'.aiR X Y := by
    filter_upwards [bHI hY] with y hy
    exact D.gmf D' hy (X y)
  have hconn := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hD.mdifferentiableAt (by simp)) (hD'.mdifferentiableAt (by simp)) (by simp) heq
  exact (congrArg (fun L ↦ L v) hconn).trans
    (D.gmf D' (hD'.mdifferentiableAt (by simp)) v)
theorem s5x (D D' : aO g)
    {X Y Z : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x) :
    D.abO X Y Z x = D'.abO X Y Z x := by
  change D.connection (D.aiR Y Z) x (X x) -
      D.connection (D.aiR X Z) x (Y x) -
      D.connection Z x (VectorField.mlieBracket (𝓡 n) X Y x) = _
  rw [D.n1V D' hY hZ,
    D.n1V D' hX hZ,
    D.gmf D' (hZ.mdifferentiableAt (by simp))]
  rfl
theorem jkG (D D' : aO g) (x : M)
    (v w z : Qb (𝓡 n) x) :
    D.curvature x v w z = D'.curvature x v w z := by
  exact D.s5x D'
    (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) v)
    (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) w)
    (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) z)
theorem bHY (D D' : aO g) (x : M)
    (v w z u : Qb (𝓡 n) x) :
    D.jW x v w z u = D'.jW x v w z u := by
  simp only [jW, D.jkG D']
theorem dyg (D D' : aO g) (x : M) :
    D.iQ x = D'.iQ x := by
  simp only [iQ, D.bHY D']
theorem aMm (D D' : aO g) (x : M) :
    D.aF x = D'.aF x := by
  simp only [aF, e4, D.bHY D']
end PoincareMT.aO
end
section
noncomputable section
open Set
open scoped ContDiff Topology NNReal BigOperators
namespace Poincare.acI.Interior
variable {V F : Type*}
  [Qj V] [Qu ℝ V] [FiniteDimensional ℝ V]
  [Qp V] [Qs V] [Nontrivial V]
  [Qj F] [Qk ℝ F] [CompleteSpace F]
omit [CompleteSpace F] in
private theorem s3t {f : V × ℝ → F}
    (hf : Qo ℝ ∞ f) (hc : Ql f) {t : ℝ} (ht : 0 < t) :
    Differentiable ℝ (fderiv ℝ (Kernel.bu9 t (a1r f hf.continuous hc))) := by
  intro x
  have heq : fderiv ℝ (Kernel.bu9 t (a1r f hf.continuous hc)) =
      Kernel.bu9 t (a1r (ajI f)
        (a5i hf).continuous (bEQ hc)) := by
    funext y
    exact (fFu hf hc ht y).fderiv
  rw [heq]
  exact (fFu (a5i hf)
    (bEQ hc) ht x).differentiableAt
theorem s3u {ι : Type*} [Fintype ι] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (w f : V × ℝ → F) (q : ι → V × ℝ → F) (e : ι → V),
        Qo ℝ ∞ w → Ql w → (∀ x, w (x, 0) = 0) →
        Qo ℝ ∞ f → Ql f →
        (∀ i, Qo ℝ ∞ (q i)) → (∀ i, Ql (q i)) →
        (∀ i, ‖e i‖ ≤ 1) →
        (∀ p, c8e w p = f p - ∑ i, ajI (q i) p (e i)) →
        ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ K Q : ℝ≥0,
          (∀ s ∈ Icc (0 : ℝ) t, ∀ x, ‖f (x, s)‖ ≤ K) →
          (∀ i, ∀ s ∈ Icc (0 : ℝ) t, HolderWith Q (1 / 2) (fun x => q i (x, s))) →
          ∀ x y : V,
            ‖fderiv ℝ (fun z => w (z, t)) x - fderiv ℝ (fun z => w (z, t)) y‖ ≤
              C * ((K : ℝ) + Fintype.card ι * (Q : ℝ)) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨C₁, hC₁, hsource⟩ :=
    s20 (V := V) (F := F) zero_lt_one
  let C₂ := 4 * (2 * Kernel.dNv V + Kernel.dNu V)
  have hC₂ : 0 ≤ C₂ := by
    have h₂ := Kernel.kPy (V := V)
    have h₃ := Kernel.jkh (V := V)
    dsimp [C₂]
    positivity
  let C := max C₁ C₂
  have hC : 0 ≤ C := (zero_le_one.trans hC₁).trans (le_max_left _ _)
  refine ⟨C, hC₁.trans (le_max_left _ _), ?_⟩
  intro w f q e hw hwc hzero hf hfc hq hqc he hres t ht ht1 K Q hbound aru x y
  let P := Kernel.bu9 t (a1r f hf.continuous hfc)
  let U := fun i => Kernel.bu9 t (a1r (q i) (hq i).continuous (hqc i))
  have hP (z) : DifferentiableAt ℝ P z :=
    (fFu hf hfc ht z).differentiableAt
  have hU (i) : Differentiable ℝ (fderiv ℝ (U i)) :=
    s3t (hq i) (hqc i) ht
  have hrep : (fun z => w (z, t)) = fun z => P z - ∑ i, fderiv ℝ (U i) z (e i) := by
    funext z
    exact s3s q e hw hwc hzero hf hfc hq hqc hres ht z
  have hder (z) : fderiv ℝ (fun z => w (z, t)) z =
      fderiv ℝ P z - ∑ i, (fderiv ℝ (fderiv ℝ (U i)) z).flip (e i) := by
    have hi (i) : HasFDerivAt (fun z => fderiv ℝ (U i) z (e i))
        ((fderiv ℝ (fderiv ℝ (U i)) z).flip (e i)) z := by
      exact (ContinuousLinearMap.apply ℝ F (e i)).hasFDerivAt.comp z (hU i z).hasFDerivAt
    rw [hrep]
    exact ((hP z).hasFDerivAt.sub (HasFDerivAt.fun_sum (fun i _ => hi i))).fderiv
  let d := ‖x - y‖ ^ (1 / 2 : ℝ)
  have hd : 0 ≤ d := Real.rpow_nonneg (norm_nonneg _) _
  have c8f : ‖fderiv ℝ P x - fderiv ℝ P y‖ ≤ C * (K : ℝ) * d := by
    exact (hsource hf hfc ht ht1 hbound x y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) K.coe_nonneg) hd)
  have djC (i) :
      ‖fderiv ℝ (fderiv ℝ (U i)) x - fderiv ℝ (fderiv ℝ (U i)) y‖ ≤ C * (Q : ℝ) * d := by
    have hh := s25 (hq i) (hqc i) ht (aru i) x y
    rw [Real.sqrt_eq_rpow] at hh
    exact hh.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) Q.coe_nonneg) hd)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simp only [sub_apply, hder, sum_apply, ContinuousLinearMap.flip_apply]
  have heq : fderiv ℝ P x v - (∑ i, fderiv ℝ (fderiv ℝ (U i)) x v (e i)) -
      (fderiv ℝ P y v - ∑ i, fderiv ℝ (fderiv ℝ (U i)) y v (e i)) =
      (fderiv ℝ P x - fderiv ℝ P y) v -
        ∑ i, (fderiv ℝ (fderiv ℝ (U i)) x -
          fderiv ℝ (fderiv ℝ (U i)) y) v (e i) := by
    simp only [sub_apply, Finset.sum_sub_distrib]
    abel
  rw [heq]
  calc
    _ ≤ ‖(fderiv ℝ P x - fderiv ℝ P y) v‖ +
        ∑ i, ‖(fderiv ℝ (fderiv ℝ (U i)) x - fderiv ℝ (fderiv ℝ (U i)) y) v (e i)‖ :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ C * (K : ℝ) * d * ‖v‖ + ∑ _i : ι, C * (Q : ℝ) * d * ‖v‖ := by
      apply add_le_add
      · exact ((fderiv ℝ P x - fderiv ℝ P y).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right c8f (norm_nonneg _))
      · apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ (‖fderiv ℝ (fderiv ℝ (U i)) x - fderiv ℝ (fderiv ℝ (U i)) y‖ * ‖v‖) * ‖e i‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ (C * (Q : ℝ) * d * ‖v‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (djC i) (norm_nonneg _))
              (he i) (norm_nonneg _) (by positivity)
          _ = _ := mul_one _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [d]; ring
end Poincare.acI.Interior
end
end
section
noncomputable section
open Filter Set
open scoped ContDiff Topology BigOperators NNReal
namespace Poincare.acI.Interior
theorem jki : Ql (bl9 1) :=
  kPd (by norm_num) 1
private theorem n02 : Qo ℝ ∞ (deriv (bl9 1)) :=
  (contDiff_infty_iff_deriv.mp (goE 1)).2
section Lift
variable {V F : Type*} [Qj V] [Qk ℝ V]
  [Qj F] [Qk ℝ F]
def cO5 (u : V → F) (p : V × ℝ) : F := bl9 1 p.2 • u p.1
def fFv (u G : V → F) (p : V × ℝ) : F :=
  deriv (bl9 1) p.2 • u p.1 - bl9 1 p.2 • G p.1
theorem hkY {u : V → F} (hu : Qo ℝ ∞ u) :
    Qo ℝ ∞ (cO5 u) :=
  ((goE 1).comp contDiff_snd).smul (hu.comp contDiff_fst)
omit [Qk ℝ V] in
private theorem kPA {a : ℝ → ℝ} {u : V → F}
    (ha : Ql a) (hu : Ql u) :
    Ql (fun p : V × ℝ => a p.2 • u p.1) := by
  apply HasCompactSupport.of_support_subset_isCompact (hu.prod ha)
  intro p hp
  constructor
  · by_contra hx
    exact hp (by simp [image_eq_zero_of_notMem_tsupport hx])
  · by_contra ht
    exact hp (by simp [image_eq_zero_of_notMem_tsupport ht])
omit [Qk ℝ V] in
theorem n03 {u : V → F} (hu : Ql u) :
    Ql (cO5 u) :=
  kPA jki hu
theorem s3a {u G : V → F}
    (hu : Qo ℝ ∞ u) (hG : Qo ℝ ∞ G) :
    Qo ℝ ∞ (fFv u G) :=
  ((n02.comp contDiff_snd).smul (hu.comp contDiff_fst)).sub
    ((goE 1).comp contDiff_snd |>.smul (hG.comp contDiff_fst))
omit [Qk ℝ V] in
theorem s3b {u G : V → F}
    (hu : Ql u) (hG : Ql G) :
    Ql (fFv u G) :=
  (kPA jki.deriv hu).sub
    (kPA jki hG)
omit [Qj V] [Qk ℝ V] in
@[simp]
theorem s3c (u : V → F) (x : V) : cO5 u (x, 0) = 0 := by
  simp [cO5, n04 (by norm_num : (0 : ℝ) < 1)]
omit [Qj V] [Qk ℝ V] in
@[simp]
theorem s3d (u : V → F) (x : V) : cO5 u (x, 1) = u x := by
  have h := (kPB (T := 1) (s := 1)
    (by norm_num) (by norm_num) le_rfl).self_of_nhds
  simp [cO5, h]
theorem n05 {u : V → F}
    (hu : Qo ℝ ∞ u) (x : V) (s : ℝ) :
    ajI (cO5 u) (x, s) = bl9 1 s • fderiv ℝ u x := by
  rw [← b4S (hkY hu)]
  exact fderiv_const_smul ((hu.differentiable (by simp)) x) (bl9 1 s)
theorem s3e {u : V → F}
    (hu : Qo ℝ ∞ u) (x : V) (s : ℝ) :
    ajI (ajI (cO5 u)) (x, s) =
      bl9 1 s • fderiv ℝ (fderiv ℝ u) x := by
  rw [← b4S (a5i (hkY hu))]
  simp only [n05 hu]
  have hdu : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact fderiv_const_smul ((hdu.differentiable (by simp)) x)
    (bl9 1 s)
theorem s3f {u : V → F}
    (hu : Qo ℝ ∞ u) (x : V) (s : ℝ) :
    azY (cO5 u) (x, s) = deriv (bl9 1) s • u x := by
  have h := c8d ((hkY hu).differentiable (by simp)) x s
  have hd := (((goE 1).differentiable (by simp)) s).hasDerivAt.smul_const (u x)
  exact h.unique hd
omit [Qk ℝ V] in
theorem s3g {u : V → F} {K α : ℝ≥0}
    (hu : HolderWith K α u) (s : ℝ) :
    HolderWith K α (fun x => cO5 u (x, s)) := by
  have hnorm : ‖bl9 1 s‖₊ ≤ 1 := by
    change ‖bl9 1 s‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (eJx 1 s).1]
    exact (eJx 1 s).2
  have h := HolderWith.smul (bl9 1 s) hu
  apply holderOnWith_univ.mp
  exact (h.holderOnWith univ).mono_const
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hnorm (show 0 ≤ K from zero_le))
omit [Qj V] [Qk ℝ V] in
theorem s3h :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u G : V → F) (U B : ℝ), 0 ≤ U → 0 ≤ B →
      (∀ x, ‖u x‖ ≤ U) → (∀ x, ‖G x‖ ≤ B) →
      ∀ p, ‖fFv u G p‖ ≤ C * U + B := by
  obtain ⟨C, hC⟩ := jki.deriv.exists_bound_of_continuous
    n02.continuous
  refine ⟨max 0 C, le_max_left _ _, fun u G U B hU hB hu hG p => ?_⟩
  have hderiv : ‖deriv (bl9 1) p.2‖ ≤ max 0 C := (hC p.2).trans (le_max_right _ _)
  have j8 : ‖bl9 1 p.2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (eJx 1 p.2).1]
    exact (eJx 1 p.2).2
  calc
    _ ≤ ‖deriv (bl9 1) p.2 • u p.1‖ + ‖bl9 1 p.2 • G p.1‖ := norm_sub_le _ _
    _ = ‖deriv (bl9 1) p.2‖ * ‖u p.1‖ + ‖bl9 1 p.2‖ * ‖G p.1‖ := by
      rw [norm_smul, norm_smul]
    _ ≤ max 0 C * U + 1 * B := by
      gcongr
      · exact hu p.1
      · exact hG p.1
    _ = _ := by rw [one_mul]
end Lift
section Residual
variable {V F : Type*}
  [Qj V] [Qu ℝ V] [FiniteDimensional ℝ V]
  [Qj F] [Qk ℝ F]
def dNw {ι : Type*} [Fintype ι]
    (u : V → F) (Q : ι → V → F) (e : ι → V) (x : V) : F :=
  Kernel.cGD (fderiv ℝ (fderiv ℝ u) x) - ∑ i, fderiv ℝ (Q i) x (e i)
theorem s3i {ι : Type*} [Fintype ι]
    {u : V → F} {Q : ι → V → F} (e : ι → V)
    (hu : Qo ℝ ∞ u) (hQ : ∀ i, Qo ℝ ∞ (Q i)) :
    Qo ℝ ∞ (dNw u Q e) := by
  have hdu : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have n06 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ u)) := hdu.fderiv_right (by simp)
  have hdQ (i) : ContDiff ℝ ∞ (fderiv ℝ (Q i)) := (hQ i).fderiv_right (by simp)
  unfold dNw
  exact ((Kernel.cGD (V := V) (F := F)).contDiff.comp n06).sub
    (ContDiff.sum fun i _ => (hdQ i).clm_apply contDiff_const)
set_option maxHeartbeats 800000 in
theorem s3j {ι : Type*} [Fintype ι]
    {u : V → F} {Q : ι → V → F} (e : ι → V)
    (hu : Ql u) (hQ : ∀ i, Ql (Q i)) :
    Ql (dNw u Q e) := by
  unfold dNw
  have hdu : Ql (fderiv ℝ (fderiv ℝ u)) := (hu.fderiv ℝ).fderiv ℝ
  have hdQ (i) : Ql (fun x => fderiv ℝ (Q i) x (e i)) :=
    (hQ i).fderiv_apply ℝ (e i)
  have hsum : Ql (fun x => ∑ i, fderiv ℝ (Q i) x (e i)) :=
    by
      classical
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty =>
          convert (HasCompactSupport.zero : HasCompactSupport (0 : V → F)) using 1
          ext x
          simp
      | @insert i s hi ih =>
          convert (hdQ i).add ih using 1
          · rfl
          · funext x
            simp [Finset.sum_insert hi]
  apply HasCompactSupport.sub _ hsum
  exact hdu.comp_left (g := Kernel.cGD (V := V) (F := F)) (map_zero _)
theorem s3k {u : V → F} (hu : Qo ℝ ∞ u) (x : V) (s : ℝ) :
    c8e (cO5 u) (x, s) =
      deriv (bl9 1) s • u x - bl9 1 s • Kernel.cGD (fderiv ℝ (fderiv ℝ u) x) := by
  simp only [c8e, s3f hu,
    s3e hu, map_smul]
theorem s3l {ι : Type*} [Fintype ι]
    {u : V → F} {Q : ι → V → F} (e : ι → V)
    (hu : Qo ℝ ∞ u) (hQ : ∀ i, Qo ℝ ∞ (Q i)) (p : V × ℝ) :
    c8e (cO5 u) p =
      fFv u (dNw u Q e) p -
        ∑ i, ajI (cO5 (Q i)) p (e i) := by
  rcases p with ⟨x, s⟩
  rw [s3k hu]
  simp only [fFv, dNw,
    n05 (hQ _), smul_apply, smul_sub, Finset.smul_sum]
  abel
end Residual
end Poincare.acI.Interior
end
end
section
open scoped Manifold ContDiff Bundle Topology
open Bundle VectorField Filter
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma extend_add (x : M) (v w : Qb (𝓡 n) x) :
    ∀ᶠ y in 𝓝 x, FiberBundle.extend (Qa ℝ (Fin n)) (v + w) y =
      (FiberBundle.extend (Qa ℝ (Fin n)) v +
        FiberBundle.extend (Qa ℝ (Fin n)) w) y := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hlin := (e.linear ℝ hx).map_add v w
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  simp only [FiberBundle.extend, Pi.add_apply]
  change e.symm y ((e ⟨x, v + w⟩).2) =
    e.symm y ((e ⟨x, v⟩).2) + e.symm y ((e ⟨x, w⟩).2)
  rw [hlin]
  simpa only [e.symmL_apply hy] using (e.symmL ℝ y).map_add
    ((e ⟨x, v⟩).2) ((e ⟨x, w⟩).2)
private lemma extend_smul (x : M) (c : ℝ) (v : Qb (𝓡 n) x) :
    ∀ᶠ y in 𝓝 x, FiberBundle.extend (Qa ℝ (Fin n)) (c • v) y =
      (c • FiberBundle.extend (Qa ℝ (Fin n)) v) y := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hlin := (e.linear ℝ hx).map_smul c v
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  simp only [FiberBundle.extend, Pi.smul_apply]
  change e.symm y ((e ⟨x, c • v⟩).2) = c • e.symm y ((e ⟨x, v⟩).2)
  rw [hlin]
  simpa only [e.symmL_apply hy] using (e.symmL ℝ y).map_smul c ((e ⟨x, v⟩).2)
private lemma d29ₚ (D : aO g)
    (X X' Y Z : (x : M) → Qb (𝓡 n) x) (x : M)
    (hX : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% X) x)
    (hX' : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% X') x)
    (hDX : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% (fun y ↦ D.connection Z y (X y))) x)
    (g7N : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% (fun y ↦ D.connection Z y (X' y))) x) :
    D.abO (X + X') Y Z x =
      D.abO X Y Z x + D.abO X' Y Z x := by
  have heq : (fun y ↦ D.connection Z y ((X + X') y)) =
      (fun y ↦ D.connection Z y (X y)) + (fun y ↦ D.connection Z y (X' y)) := by
    funext y
    simp
  unfold abO
  rw [heq, D.connection.isCovariantDerivativeOn.add hDX g7N]
  simp only [Pi.add_apply, map_add, mlieBracket_add_left hX hX', add_apply]
  module
private lemma dMvₚ (D : aO g)
    (X Y Z : (x : M) → Qb (𝓡 n) x) (x : M) (c : ℝ)
    (hX : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% X) x)
    (hDX : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% (fun y ↦ D.connection Z y (X y))) x) :
    D.abO (c • X) Y Z x = c • D.abO X Y Z x := by
  have heq : (fun y ↦ D.connection Z y ((c • X) y)) =
      c • (fun y ↦ D.connection Z y (X y)) := by
    funext y
    simp
  unfold abO
  rw [heq, D.connection.isCovariantDerivativeOn.smul_const c hDX]
  simp only [Pi.smul_apply, map_smul, mlieBracket_const_smul_left hX,
    smul_apply]
  module
private lemma jf1 (D : aO g)
    (X X' Y Z : (x : M) → Qb (𝓡 n) x) (x : M)
    (hXX' : ∀ᶠ y in 𝓝 x, X y = X' y)
    (hDX : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% (fun y ↦ D.connection Z y (X y))) x)
    (g7N : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% (fun y ↦ D.connection Z y (X' y))) x) :
    D.abO X Y Z x = D.abO X' Y Z x := by
  have hcov := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hDX g7N Filter.univ_mem (hXX'.mono fun y hy ↦ congrArg (D.connection Z y) hy)
  have hb : mlieBracket (𝓡 n) X Y x = mlieBracket (𝓡 n) X' Y x :=
    Filter.EventuallyEq.mlieBracket_vectorField_eq hXX'
      (show Y =ᶠ[𝓝 x] Y from Filter.EventuallyEq.rfl)
  unfold abO
  rw [hXX'.self_of_nhds, hcov, hb]
private noncomputable def aeW3
    (D : aO g) (x : M) (y z : Qb (𝓡 n) x)
    (hZ : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
      (fun q ↦ Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) q
        (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) z) q)) x) :
    Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x := by
  let X := fun v : Qb (𝓡 n) x ↦
    FiberBundle.extend (Qa ℝ (Fin n)) v
  have hX (v : Qb (𝓡 n) x) := FiberBundle.contMDiffAt_extend
    (V := Qb (𝓡 n)) (k := ∞) (𝓡 n)
    (Qa ℝ (Fin n)) v
  have hDX (v) := (hZ.clm_bundle_apply (hX v)).mdifferentiableAt (by simp)
  refine { toFun := fun v ↦ D.curvature x v y z, map_add' := ?_, map_smul' := ?_ }
  · intro v w
    change D.abO (X (v + w)) (X y) (X z) x =
      D.abO (X v) (X y) (X z) x +
        D.abO (X w) (X y) (X z) x
    have hadd := (hZ.clm_bundle_apply ((hX v).add_section (hX w))).mdifferentiableAt
      (by simp)
    rw [jf1 D (X (v + w)) (X v + X w) (X y) (X z) x
      (extend_add x v w) (hDX (v + w)) hadd]
    exact d29ₚ D _ _ _ _ x
      ((hX v).mdifferentiableAt (by simp)) ((hX w).mdifferentiableAt (by simp))
      (hDX v) (hDX w)
  · intro c v
    change D.abO (X (c • v)) (X y) (X z) x =
      c • D.abO (X v) (X y) (X z) x
    have hsmul := (hZ.clm_bundle_apply ((hX v).const_smul_section (a := c))).mdifferentiableAt
      (by simp)
    rw [jf1 D (X (c • v)) (c • X v) (X y) (X z) x
      (extend_smul x c v) (hDX (c • v)) hsmul]
    exact dMvₚ D _ _ _ x c
      ((hX v).mdifferentiableAt (by simp)) (hDX v)
noncomputable def a3N
    (D : aO g) (x : M) (y z : Qb (𝓡 n) x) :
    Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x →ₗ[ℝ] ℝ := by
  let X := fun v : Qb (𝓡 n) x ↦
    FiberBundle.extend (Qa ℝ (Fin n)) v
  have hX (v : Qb (𝓡 n) x) := FiberBundle.contMDiffAt_extend
    (V := Qb (𝓡 n)) (k := ∞) (𝓡 n)
    (Qa ℝ (Fin n)) v
  have hY := hX y
  have hZ := hX z
  have hD (u : Qb (𝓡 n) x) :
      Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (T% (fun q => D.connection (X z) q (X u q))) x := by
    simpa only [aiR, X] using
      (D.aPr (hX u) hZ).mdifferentiableAt
        (by simp)
  let A : Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x :=
    { toFun := fun u ↦ D.abO (X u) (X y) (X z) x
      map_add' := by
        intro u v
        have hadd := D.aPr
          ((hX u).add_section (hX v)) hZ
        rw [jf1 D (X (u + v)) (X u + X v) (X y) (X z) x
          (extend_add x u v)
          (hD (u + v))
          (hadd.mdifferentiableAt (by simp))]
        exact d29ₚ D _ _ _ _ x
          ((hX u).mdifferentiableAt (by simp)) ((hX v).mdifferentiableAt (by simp))
          (hD u) (hD v)
      map_smul' := by
        intro c u
        have hsmul := D.aPr
          ((hX u).const_smul_section (a := c)) hZ
        rw [jf1 D (X (c • u)) (c • X u) (X y) (X z) x
          (extend_smul x c u)
          (hD (c • u))
          (hsmul.mdifferentiableAt (by simp))]
        exact dMvₚ D _ _ _ x c
          ((hX u).mdifferentiableAt (by simp))
          (hD u) }
  refine { toFun := fun u ↦ (g.inner x (A u)).toLinearMap
           map_add' := ?_
           map_smul' := ?_ }
  · intro u v
    ext w
    simp only [LinearMap.add_apply, ContinuousLinearMap.coe_coe, map_add,
      add_apply]
  · intro c u
    ext w
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, map_smul,
      smul_apply, RingHom.id_apply]
@[simp] theorem bEt
    (D : aO g) (x : M) (y z u v : Qb (𝓡 n) x) :
    D.a3N x y z u v = D.jW x u y v z := rfl
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set VectorField
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma sCt (D : aO g)
    {X Y Z W : (x : M) → Qb (𝓡 n) x} {x : M}
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x)
    (hW : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) x) :
    D.connection (D.abO Y Z W) x (X x) =
      D.connection (D.aiR Y (D.aiR Z W)) x (X x) -
      D.connection (D.aiR Z (D.aiR Y W)) x (X x) -
      D.connection (D.aiR (mlieBracket (𝓡 n) Y Z) W) x (X x) := by
  have h1 := D.aPr hY
    (D.aPr hZ hW)
  have h2 := D.aPr hZ
    (D.aPr hY hW)
  have h3 := D.aPr (cqZ hY hZ) hW
  change D.connection
    (D.aiR Y (D.aiR Z W) -
      D.aiR Z (D.aiR Y W) -
      D.aiR (mlieBracket (𝓡 n) Y Z) W) x (X x) = _
  rw [D.glD ((h1.sub_section h2) |>.mdifferentiableAt (by simp))
    (h3 |>.mdifferentiableAt (by simp)),
    D.glD (h1 |>.mdifferentiableAt (by simp))
      (h2 |>.mdifferentiableAt (by simp))]
  rfl
lemma kIN (D : aO g)
    {a A B W : (x : M) → Qb (𝓡 n) x} {x : M}
    (hA : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) x)
    (hB : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) x)
    (hW : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) x) :
    D.connection (D.aiR (D.aiR A B) W) x (a x) -
      D.connection (D.aiR (D.aiR B A) W) x (a x) -
      D.connection (D.aiR (mlieBracket (𝓡 n) A B) W) x (a x) = 0 := by
  have h1 := D.aPr
    (D.aPr hA hB) hW
  have h2 := D.aPr
    (D.aPr hB hA) hW
  have h3 := D.aPr (cqZ hA hB) hW
  have heq : D.aiR (D.aiR A B) W -
      D.aiR (D.aiR B A) W =ᶠ[𝓝 x]
      D.aiR (mlieBracket (𝓡 n) A B) W := by
    filter_upwards [bHI hA,
      bHI hB] with y hyA hyB
    have ht := D.cqV hyA hyB
    simp only [Pi.sub_apply, aiR]
    rw [← ht, map_sub]
    rfl
  have heq' := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((h1.sub_section h2).mdifferentiableAt (by simp))
    (h3.mdifferentiableAt (by simp)) (by simp) heq
  rw [D.glD (h1.mdifferentiableAt (by simp))
      (h2.mdifferentiableAt (by simp))] at heq'
  exact sub_eq_zero.mpr (congrArg (fun L => L (a x)) heq')
lemma kIO (D : aO g)
    {A B C : (x : M) → Qb (𝓡 n) x} {x : M}
    (hA : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) x)
    (hB : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) x) :
    mlieBracket (𝓡 n) (D.aiR A B) C x +
      mlieBracket (𝓡 n) C (D.aiR B A) x =
      mlieBracket (𝓡 n) (mlieBracket (𝓡 n) A B) C x := by
  have heq : ∀ᶠ y in 𝓝 x, D.aiR A B y =
      D.aiR B A y + mlieBracket (𝓡 n) A B y := by
    filter_upwards [bHI hA,
      bHI hB] with y hyA hyB
    have ht := D.cqV hyA hyB
    simpa only [Pi.add_apply] using (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)
  rw [mlieBracket_swap_apply (V := C),
    Filter.EventuallyEq.mlieBracket_vectorField_eq (I := 𝓡 n)
      (V₁ := D.aiR A B)
      (V := D.aiR B A + mlieBracket (𝓡 n) A B)
      (W₁ := C) (W := C) heq (Filter.EventuallyEq.rfl),
    mlieBracket_add_left
      ((D.aPr hB hA).mdifferentiableAt (by simp))
      ((cqZ hA hB).mdifferentiableAt (by simp))]
  abel
lemma sCu (D : aO g)
    {X Y Z : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x) :
    mlieBracket (𝓡 n) (D.aiR X Y) Z x +
      mlieBracket (𝓡 n) Y (D.aiR X Z) x +
      mlieBracket (𝓡 n) (D.aiR Y Z) X x +
      mlieBracket (𝓡 n) Z (D.aiR Y X) x +
      mlieBracket (𝓡 n) (D.aiR Z X) Y x +
      mlieBracket (𝓡 n) X (D.aiR Z Y) x = 0 := by
  have : Qg (𝓡 n) (minSmoothness ℝ 3) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qg (𝓡 n) 3 M)
  have p1 := D.kIO (C := Z) (x := x) hX hY
  have p2 := D.kIO (C := Y) (x := x) hZ hX
  have p3 := D.kIO (C := X) (x := x) hY hZ
  have hj := leibniz_identity_mlieBracket_apply (I := 𝓡 n)
    ((hX).of_le (show minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) by
      rw [minSmoothness_of_isRCLikeNormedField]; norm_cast))
    ((hY).of_le (show minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) by
      rw [minSmoothness_of_isRCLikeNormedField]; norm_cast))
    ((hZ).of_le (show minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) by
      rw [minSmoothness_of_isRCLikeNormedField]; norm_cast))
  have hn : mlieBracket (𝓡 n) Y (mlieBracket (𝓡 n) X Z) x =
      -mlieBracket (𝓡 n) Y (mlieBracket (𝓡 n) Z X) x := by
    rw [mlieBracket_swap (V := X) (W := Z)]
    rw [show -mlieBracket (𝓡 n) Z X = (-1 : ℝ) • mlieBracket (𝓡 n) Z X by simp]
    rw [mlieBracket_const_smul_right
      (cqZ hZ hX |>.mdifferentiableAt (by simp))]
    simp
  rw [hn] at hj
  rw [mlieBracket_swap_apply (V := mlieBracket (𝓡 n) X Y) (W := Z)] at p1
  rw [mlieBracket_swap_apply (V := mlieBracket (𝓡 n) Z X) (W := Y)] at p2
  rw [mlieBracket_swap_apply (V := mlieBracket (𝓡 n) Y Z) (W := X)] at p3
  rw [mlieBracket_swap_apply (V := mlieBracket (𝓡 n) X Y) (W := Z)] at hj
  linear_combination (norm := abel) p1 + p2 + p3 - hj
lemma kIP (D : aO g)
    {X Y Z W : (x : M) → Qb (𝓡 n) x} {x : M}
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x)
    (hW : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) x) :
    D.d27 X Y Z W x =
      D.connection (D.aiR Y (D.aiR Z W)) x (X x) -
      D.connection (D.aiR Z (D.aiR Y W)) x (X x) -
      D.connection (D.aiR (mlieBracket (𝓡 n) Y Z) W) x (X x) -
      (D.connection (D.aiR Z W) x (D.aiR X Y x) -
        D.connection (D.aiR (D.aiR X Y) W) x (Z x) -
        D.connection W x (mlieBracket (𝓡 n) (D.aiR X Y) Z x)) -
      (D.connection (D.aiR (D.aiR X Z) W) x (Y x) -
        D.connection (D.aiR Y W) x (D.aiR X Z x) -
        D.connection W x (mlieBracket (𝓡 n) Y (D.aiR X Z) x)) -
      (D.connection (D.aiR Z (D.aiR X W)) x (Y x) -
        D.connection (D.aiR Y (D.aiR X W)) x (Z x) -
        D.connection (D.aiR X W) x (mlieBracket (𝓡 n) Y Z x)) := by
  rw [d27, D.sCt hY hZ hW]
  rfl
theorem sCv (D : aO g)
    {X Y Z W : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x)
    (hW : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) x) :
    D.d27 X Y Z W x +
      D.d27 Y Z X W x +
      D.d27 Z X Y W x = 0 := by
  rw [D.kIP hY hZ hW,
    D.kIP hZ hX hW,
    D.kIP hX hY hW]
  have g1 := D.kIN (a := X) (x := x) hY hZ hW
  have g2 := D.kIN (a := Y) (x := x) hZ hX hW
  have g3 := D.kIN (a := Z) (x := x) hX hY hW
  have g4 := D.kIK (S := D.aiR Z W)
    (hX |>.mdifferentiableAt (by simp)) (hY |>.mdifferentiableAt (by simp))
  have g5 := D.kIK (S := D.aiR X W)
    (hY |>.mdifferentiableAt (by simp)) (hZ |>.mdifferentiableAt (by simp))
  have g6 := D.kIK (S := D.aiR Y W)
    (hZ |>.mdifferentiableAt (by simp)) (hX |>.mdifferentiableAt (by simp))
  have g7 := congrArg (D.connection W x) (D.sCu (x := x) hX hY hZ)
  simp only [map_add, map_zero] at g7
  linear_combination (norm := abel) g1 + g2 + g3 - g4 - g5 - g6 + g7
lemma nP9 (D : aO g)
    {X Y Z : (x : M) → Qb (𝓡 n) x} {x : M}
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x) :
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (D.abO X Y Z)) x :=
  ((D.aPr hX
    (D.aPr hY hZ)).sub_section
    (D.aPr hY
      (D.aPr hX hZ))).sub_section
    (D.aPr (cqZ hX hY) hZ)
lemma sCb (D : aO g)
    {X Y Z V W : (x : M) → Qb (𝓡 n) x} {x : M}
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x)
    (hV : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V) x)
    (hW : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) x) :
    g.inner x (D.d27 X Y Z W x) (V x) =
      mvfderiv (𝓡 n) (fun y => g.inner y (D.abO Y Z W y) (V y)) x (X x) -
      g.inner x (D.abO (D.aiR X Y) Z W x) (V x) -
      g.inner x (D.abO Y (D.aiR X Z) W x) (V x) -
      g.inner x (D.abO Y Z W x) (D.aiR X V x) -
      g.inner x (D.abO Y Z (D.aiR X W) x) (V x) := by
  rw [D.mvfderiv_inner X
    (D.nP9 hY hZ hW |>.mdifferentiableAt (by simp))
    (hV |>.mdifferentiableAt (by simp))]
  simp only [d27, map_sub, sub_apply,
    aiR]
  abel
theorem sCx (D : aO g)
    {X Y Z W : (x : M) → Qb (𝓡 n) x} {x : M}
    (v : Qb (𝓡 n) x)
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x)
    (hW : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) x) :
    g.inner x (D.d27 X Y Z W x) v +
      g.inner x (D.d27 Y Z X W x) v +
      g.inner x (D.d27 Z X Y W x) v = 0 := by
  have h := congrArg (fun w => g.inner x w v) (D.sCv hX hY hZ hW)
  simpa only [map_add, add_apply, map_zero, zero_apply] using h
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace Poincare.LinearAlgebra
private theorem sCS {I : Type*} [Fintype I]
    (B : I → I → ℝ) (hsym : ∀ i j, B i j = B j i)
    (hB : ∀ v : I → ℝ, 0 ≤ ∑ i, ∑ j, B i j * v i * v j) (i j : I) :
    (B i j) ^ 2 ≤ B i i * B j j := by
  classical
  have afR (t : ℝ) : 0 ≤ B i i * (t * t) + (2 * B i j) * t + B j j := by
    have h := hB (fun k => (if k = i then t else 0) + (if k = j then 1 else 0))
    simp only [mul_add, add_mul, Finset.sum_add_distrib] at h
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [← hsym i j] at h
    nlinarith
  have h := discrim_le_zero afR
  unfold discrim at h
  nlinarith
end Poincare.LinearAlgebra
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 800000 in
theorem glG
    (D : aO g) (x : M) :
    |D.aF x| ≤ (n : ℝ) * D.iQ x := by
  let I := Fin (Module.finrank ℝ (Qb (𝓡 n) x))
  let b := g.orthonormalBasis x
  let R := fun i j k l : I => D.jW x (b i) (b j) (b k) (b l)
  have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n :=
    finrank_euclideanSpace_fin
  have htrace : (∑ p : I × I, R p.1 p.2 p.1 p.2) = D.aF x := by
    simp only [Fintype.sum_prod_type]
    rfl
  have hdiag : (∑ p : I × I, (R p.1 p.2 p.1 p.2) ^ 2) ≤
      ∑ i, ∑ j, ∑ k, ∑ l, (R i j k l) ^ 2 := by
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, (R i j k l) ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i))
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun p : I × I => R p.1 p.2 p.1 p.2)
  rw [htrace] at hcs
  have hcard : ((Finset.univ : Finset (I × I)).card : ℝ) = (n : ℝ) ^ 2 := by
    simp [I, hdim, pow_two]
  rw [hcard] at hcs
  have hsq := hcs.trans (mul_le_mul_of_nonneg_left hdiag (sq_nonneg (n : ℝ)))
  have hnorm : (D.iQ x) ^ 2 =
      ∑ i, ∑ j, ∑ k, ∑ l, (R i j k l) ^ 2 := by
    change (Real.sqrt (∑ i, ∑ j, ∑ k, ∑ l, (R i j k l) ^ 2)) ^ 2 = _
    rw [Real.sq_sqrt]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))))
  have aeW9 : 0 ≤ D.iQ x := Real.sqrt_nonneg _
  have sCT : 0 ≤ (n : ℝ) * D.iQ x := by positivity
  nlinarith only [hsq, hnorm, sCT, sq_abs (D.aF x)]
theorem b82
    (D : aO g) (x : M) :
    D.aF x ≤ (n : ℝ) * D.iQ x :=
  (le_abs_self _).trans (D.glG x)
set_option maxHeartbeats 800000 in
theorem cq0
    (D : aO g) (hD : D.adt) (x : M)
    (yZ : D.aaO x) :
    D.iQ x ≤ D.aF x := by
  let I := Fin (Module.finrank ℝ (Qb (𝓡 n) x))
  let b := g.orthonormalBasis x
  let R := fun i j k l : I => D.jW x (b i) (b j) (b k) (b l)
  have hsym := hD.2.2.2.1
  have hlast : ∀ i j k l, R i j k l = -R i j l k :=
    fun i j k l => (hsym x (b i) (b j) (b k) (b l)).1
  have hpair : ∀ i j k l, R i j k l = R k l i j :=
    fun i j k l => (hsym x (b i) (b j) (b k) (b l)).2.1
  have fO : ∀ i j k l, R i j k l = -R j i k l := by
    intro i j k l
    rw [hpair i j k l, hlast k l i j, hpair k l j i]
  have afR (U : I → I → ℝ) :
      0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * U i j * U k l := by
    have h := yZ (fun i j => (U i j - U j i) / 2) (by
      unfold dMi
      intros
      ring)
    have heq := Poincare.bY.ad8.kI0 R
      (fun _ _ _ => 0) (fun _ _ => 0) U (fun _ => 0)
      fO hlast (by intros; simp)
    simp only [zero_mul, Finset.sum_const_zero, mul_zero, zero_add] at heq
    rw [← heq]
    simpa only [bVG, R, b, mul_comm, mul_left_comm,
      mul_assoc] using h
  have g7R (v : I × I → ℝ) :
      0 ≤ ∑ p, ∑ q, R p.1 p.2 q.1 q.2 * v p * v q := by
    simpa only [Fintype.sum_prod_type] using afR (fun i j => v (i, j))
  have htrace : (∑ p : I × I, R p.1 p.2 p.1 p.2) = D.aF x := by
    simp only [Fintype.sum_prod_type]
    rfl
  have hdiag (p : I × I) : 0 ≤ R p.1 p.2 p.1 p.2 := by
    have h := g7R (Pi.single p 1)
    simpa only [Pi.single_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h
  have hscalar : 0 ≤ D.aF x :=
    htrace ▸ Finset.sum_nonneg (fun p _ => hdiag p)
  have hsq : (∑ p : I × I, ∑ q : I × I, (R p.1 p.2 q.1 q.2) ^ 2) ≤
      (D.aF x) ^ 2 := by
    calc
      _ ≤ ∑ p : I × I, ∑ q : I × I,
          R p.1 p.2 p.1 p.2 * R q.1 q.2 q.1 q.2 :=
        Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ =>
          Poincare.LinearAlgebra.sCS
            (fun p q : I × I => R p.1 p.2 q.1 q.2)
            (fun p q => hpair p.1 p.2 q.1 q.2) g7R p q))
      _ = (D.aF x) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [htrace, pow_two]
  apply (Real.sqrt_le_iff).2
  refine ⟨hscalar, ?_⟩
  simpa only [Fintype.sum_prod_type] using hsq
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
theorem jnf (δ : ℝ) (hδ : 0 < δ) (k : ℕ)
    (f : Fin (k + 1) → M → ℝ) {x : M}
    (hf : ∀ i, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i) x) :
    Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => Poincare.bH7 δ hδ k (fun i => f i y)) x := by
  induction k with
  | zero => exact hf 0
  | succ k ih =>
    exact tpF δ hδ (hf 0)
      (ih (fun i => f i.succ) (fun i => hf i.succ))
theorem n9E (δ : ℝ) (hδ : 0 < δ) (k : ℕ)
    (f : Fin (k + 1) → M → ℝ) {x : M}
    (hf : ∀ i, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i) x)
    (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => Poincare.bH7 δ hδ k (fun i => f i y)) x v =
      ∑ i, Poincare.bSn δ hδ k (fun i => f i x) i *
        mvfderiv (𝓡 n) (f i) x v := by
  induction k with
  | zero => simp [Poincare.bH7, Poincare.bSn]
  | succ k ih =>
    change mvfderiv (𝓡 n)
      (fun y => Poincare.bH8 δ hδ (f 0 y)
        (Poincare.bH7 δ hδ k (fun i => f i.succ y))) x v = _
    rw [tpG δ hδ ((hf 0).mdifferentiableAt (by simp))
      ((jnf δ hδ k (fun i => f i.succ)
        (fun i => hf i.succ)).mdifferentiableAt (by simp)),
      ih (fun i => f i.succ) (fun i => hf i.succ)]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Poincare.bSn, Fin.cases_zero, Fin.cases_succ,
      Fin.tail_def]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
private theorem n9F {ι : Type*} [Fintype ι]
    (w a : ι → ℝ) {B : ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (ha : ∀ i, w i ≠ 0 → a i ≤ B) : ∑ i, w i * a i ≤ B := by
  calc
    _ ≤ ∑ i, w i * B := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hwi : w i = 0
      · simp [hwi]
      · exact mul_le_mul_of_nonneg_left (ha i hwi) (hw i)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]
private theorem tpH {ι : Type*} [Fintype ι]
    (w a : ι → ℝ) {B : ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (ha : ∀ i, w i ≠ 0 → B ≤ a i) : B ≤ ∑ i, w i * a i := by
  calc
    B = ∑ i, w i * B := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hwi : w i = 0
      · simp [hwi]
      · exact mul_le_mul_of_nonneg_left (ha i hwi) (hw i)
theorem n9G (δ : ℝ) (hδ : 0 < δ) (k : ℕ)
    (f : Fin (k + 1) → M → ℝ) {x : M}
    (hf : ∀ i, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i) x)
    (v : Qb (𝓡 n) x) {B : ℝ}
    (hB : ∀ i, Poincare.bSn δ hδ k (fun i => f i x) i ≠ 0 →
      mvfderiv (𝓡 n) (f i) x v ≤ B) :
    mvfderiv (𝓡 n) (fun y => Poincare.bH7 δ hδ k (fun i => f i y)) x v ≤ B := by
  rw [n9E δ hδ k f hf]
  exact n9F _ _ (Poincare.kTO δ hδ k _)
    (Poincare.kTP δ hδ k _) hB
theorem n9H (δ : ℝ) (hδ : 0 < δ) (k : ℕ)
    (f : Fin (k + 1) → M → ℝ) {x : M}
    (hf : ∀ i, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i) x)
    (v : Qb (𝓡 n) x) {B : ℝ}
    (hB : ∀ i, Poincare.bSn δ hδ k (fun i => f i x) i ≠ 0 →
      B ≤ mvfderiv (𝓡 n) (f i) x v) :
    B ≤ mvfderiv (𝓡 n) (fun y => Poincare.bH7 δ hδ k (fun i => f i y)) x v := by
  rw [n9E δ hδ k f hf]
  exact tpH _ _ (Poincare.kTO δ hδ k _)
    (Poincare.kTP δ hδ k _) hB
namespace aO
variable [Qg (𝓡 n) ∞ M] {g : RiemannianMetric n M}
theorem tpI (D : aO g)
    (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (f : Fin (k + 1) → M → ℝ) {x : M}
    (hf : ∀ i, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i) x)
    (v : Qb (𝓡 n) x) :
    D.k8 (fun y => Poincare.bH7 δ hδ k (fun i => f i y)) x v v ≤
      ∑ i, Poincare.bSn δ hδ k (fun i => f i x) i *
        D.k8 (f i) x v v := by
  induction k with
  | zero => simp [Poincare.bH7, Poincare.bSn]
  | succ k ih =>
    let t : M → ℝ := fun y => Poincare.bH7 δ hδ k (fun i => f i.succ y)
    have ht : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ t x :=
      jnf δ hδ k (fun i => f i.succ) (fun i => hf i.succ)
    let d := deriv (Poincare.bsJ δ hδ) (f 0 x - t x)
    have hd := abs_le.mp (Poincare.n9I δ hδ (f 0 x - t x))
    have hc := mul_nonneg
      (div_nonneg (Poincare.tpJ δ hδ (f 0 x - t x))
        (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg (mvfderiv (𝓡 n) (f 0) x v - mvfderiv (𝓡 n) t x v))
    change D.k8 (fun y => Poincare.bH8 δ hδ (f 0 y) (t y)) x v v ≤ _
    calc
      _ ≤ ((1 - d) / 2) * D.k8 (f 0) x v v +
          ((1 + d) / 2) * D.k8 t x v v := by
        rw [D.tpK δ hδ (hf 0) ht]
        dsimp only [d]
        nlinarith only [hc]
      _ ≤ ((1 - d) / 2) * D.k8 (f 0) x v v +
          ((1 + d) / 2) * (∑ i, Poincare.bSn δ hδ k
            (fun i => f i.succ x) i * D.k8 (f i.succ) x v v) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (ih (fun i => f i.succ) (fun i => hf i.succ))
          (show 0 ≤ (1 + d) / 2 by dsimp only [d]; linarith [hd.1]))
      _ = _ := by
        conv_rhs => rw [Fin.sum_univ_succ]
        simp only [Poincare.bSn, Fin.cases_zero, Fin.cases_succ,
          Fin.tail_def]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
theorem n9J (D : aO g)
    (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (f : Fin (k + 1) → M → ℝ) {x : M}
    (hf : ∀ i, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i) x)
    (v : Qb (𝓡 n) x) {H : ℝ}
    (hH : ∀ i, Poincare.bSn δ hδ k (fun i => f i x) i ≠ 0 →
      D.k8 (f i) x v v ≤ H * g.inner x v v) :
    D.k8 (fun y => Poincare.bH7 δ hδ k (fun i => f i y)) x v v ≤
      H * g.inner x v v := by
  apply (D.tpI δ hδ k f hf v).trans
  exact n9F _ _ (Poincare.kTO δ hδ k _)
    (Poincare.kTP δ hδ k _) hH
theorem n9K (D : aO g)
    (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (f : Fin (k + 1) → M → ℝ) {x : M}
    (hf : ∀ i, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i) x)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ i, Poincare.bSn δ hδ k (fun i => f i x) i ≠ 0 →
      Real.sqrt (g.inner x (D.gradient (f i) x) (D.gradient (f i) x)) ≤ L) :
    Real.sqrt (g.inner x
      (D.gradient (fun y => Poincare.bH7 δ hδ k (fun i => f i y)) x)
      (D.gradient (fun y => Poincare.bH7 δ hδ k (fun i => f i y)) x)) ≤ L := by
  apply (D.cq9 _ x hL).mpr
  intro v
  have hi (i) (hwi : Poincare.bSn δ hδ k (fun i => f i x) i ≠ 0) :=
    (D.cq9 (f i) x hL).mp (hbound i hwi) v
  apply abs_le.mpr
  exact ⟨n9H δ hδ k f hf v
      (fun i hwi => (abs_le.mp (hi i hwi)).1),
    n9G δ hδ k f hf v
      (fun i hwi => (abs_le.mp (hi i hwi)).2)⟩
end aO
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [Qg (𝓡 n) ∞ M] in
theorem n7v {ρ : M → ℝ}
    (hρ : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ) (T : ℝ) :
    Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ -(ρ p.2 ^ 2) / (16 * (2 * T - p.1)))
      (Iio (2 * T) ×ˢ univ) := by
  intro p hp
  have hden : Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M ↦ 16 * (2 * T - q.1)) p :=
    contMDiffAt_const.mul (contMDiffAt_const.sub contMDiffAt_fst)
  have hn : 16 * (2 * T - p.1) ≠ 0 := by
    have hp' : p.1 < 2 * T := hp.1
    linarith
  exact (((((hρ.comp contMDiff_snd) p).pow 2).neg).div₀ hden hn).contMDiffWithinAt
omit [Qg (𝓡 n) ∞ M] in
theorem thl {ρ : M → ℝ}
    (hρ : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ) {T b : ℝ}
    (hT : 0 < T) (hb : b ≤ T) :
    Qv (fun p : ℝ × M ↦ -(ρ p.2 ^ 2) / (16 * (2 * T - p.1)))
      (Icc 0 b ×ˢ univ) := by
  apply (n7v hρ T).continuousOn.mono
  intro p hp
  refine ⟨?_, mem_univ _⟩
  change p.1 < 2 * T
  have := hp.1.2
  linarith
theorem thk [T3Space M] [PreconnectedSpace M]
    (D : aO g) (O : M) :
    ∃ ρ : M → ℝ, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ x, (g.edist O x).toReal ≤ ρ x) ∧
      (∀ x, g.inner x (D.gradient ρ x) (D.gradient ρ x) ≤ 4) := by
  obtain ⟨u, hu, zL, oR⟩ := g.kSm O
  refine ⟨fun x ↦ u x + 1, hu.add contMDiff_const, ?_, ?_⟩
  · intro x
    have := (abs_le.mp (zL x)).1
    linarith
  · intro x
    have hg : D.gradient (fun y ↦ u y + 1) x = D.gradient u x := by
      apply (g.akx x).injective
      ext v
      simp only [D.aha]
      rw [mvfderiv_fun_add ((hu x).mdifferentiableAt (by simp)) mdifferentiableAt_const]
      simp [mvfderiv]
    rw [hg]
    have hnorm := (D.cq9 u x (by norm_num : (0 : ℝ) ≤ 2)).mpr
      (oR x)
    have hnonneg : 0 ≤ g.inner x (D.gradient u x) (D.gradient u x) := by
      by_cases h : D.gradient u x = 0
      · simp [h]
      · exact (g.pos x _ h).le
    have hsq := Real.sq_sqrt hnonneg
    change Real.sqrt _ ≤ 2 at hnorm
    nlinarith [Real.sqrt_nonneg (g.inner x (D.gradient u x) (D.gradient u x))]
theorem ths (D : aO g)
    {ρ : M → ℝ} (hρ : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ)
    (oR : ∀ x, g.inner x (D.gradient ρ x) (D.gradient ρ x) ≤ 4)
    {T t : ℝ} (ht : t < 2 * T) (x : M) :
    deriv (fun s ↦ -(ρ x ^ 2) / (16 * (2 * T - s))) t +
      g.inner x (D.gradient (fun y ↦ -(ρ y ^ 2) / (16 * (2 * T - t))) x)
        (D.gradient (fun y ↦ -(ρ y ^ 2) / (16 * (2 * T - t))) x) ≤ 0 := by
  have hd0 : 0 < 16 * (2 * T - t) := by linarith
  have hd : Qz (fun s ↦ -(ρ x ^ 2) / (16 * (2 * T - s)))
      (-(16 * ρ x ^ 2) / (16 * (2 * T - t)) ^ 2) t := by
    convert! (hasDerivAt_const t (-(ρ x ^ 2))).div
      (((hasDerivAt_const t (2 * T)).sub (hasDerivAt_id t)).const_mul 16) hd0.ne' using 1
    simp [Pi.sub_apply, id_eq]
    ring
  have hg : D.gradient (fun y ↦ -(ρ y ^ 2) / (16 * (2 * T - t))) x =
      (-(2 * ρ x) / (16 * (2 * T - t))) • D.gradient ρ x := by
    have am5 : Qz (fun z : ℝ ↦ -(z ^ 2) / (16 * (2 * T - t)))
        (-(2 * ρ x) / (16 * (2 * T - t))) (ρ x) := by
      simpa only [Pi.neg_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat,
        show (2 : ℕ) - 1 = 1 by rfl, pow_one, mul_one] using
        (((hasDerivAt_id         (ρ x)).pow 2).neg.div_const (16 * (2 * T - t)))
    simpa only [Function.comp_def, am5.deriv] using
      D.cx0 ((hρ x).mdifferentiableAt (by simp)) am5.differentiableAt
  rw [hd.deriv, hg]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (oR x) (sq_nonneg (ρ x))
  have hid : -(16 * ρ x ^ 2) / (16 * (2 * T - t)) ^ 2 +
      (-(2 * ρ x) / (16 * (2 * T - t))) *
        ((-(2 * ρ x) / (16 * (2 * T - t))) *
          g.inner x (D.gradient ρ x) (D.gradient ρ x)) =
      (4 * (ρ x ^ 2 * g.inner x (D.gradient ρ x) (D.gradient ρ x) -
        4 * ρ x ^ 2)) / (16 * (2 * T - t)) ^ 2 := by
    field_simp [hd0.ne']
    ring
  rw [hid]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
theorem thn {ρ r T t a : ℝ}
    (hr : 0 ≤ r) (hρ : r ≤ ρ) (hT : 0 < T) (ha : 0 < a)
    (dL7 : T ≤ 1 / (32 * a)) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Real.exp (-(ρ ^ 2) / (16 * (2 * T - t))) ≤ Real.exp (-a * r ^ 2) := by
  apply Real.exp_le_exp.mpr
  have hd0 : 0 < 16 * (2 * T - t) := by linarith
  have cQ : T * (32 * a) ≤ 1 := (le_div_iff₀ (by positivity)).mp dL7
  have hcoeff : a * (16 * (2 * T - t)) ≤ 1 := by nlinarith
  apply (div_le_iff₀ hd0).mpr
  have hsq : r ^ 2 ≤ ρ ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg r)
  nlinarith
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [PreconnectedSpace M]
lemma n8k (g : RiemannianMetric n M)
    (hcomplete : mC g) (p : M) {R : ℝ} (hR : 0 < R)
    {χ : ℝ → ℝ} (hzero : ∀ r, 2 ≤ r → χ r = 0) :
    Ql (fun x => χ ((g.edist p x).toReal / R)) := by
  have hball : {x | (g.edist p x).toReal ≤ 2 * R} =
      {x | g.edist p x ≤ ENNReal.ofReal (2 * R)} := by
    ext x
    exact (ENNReal.le_ofReal_iff_toReal_le (g.edist_ne_top p x) (by positivity)).symm
  apply HasCompactSupport.intro'
    (K := {x | (g.edist p x).toReal ≤ 2 * R})
    (by rw [hball]; exact g.aEl hcomplete p (2 * R))
    (isClosed_le (g.aSv p) continuous_const)
  intro x hx
  apply hzero
  exact (le_div_iff₀ hR).mpr (le_of_lt (lt_of_not_ge hx))
lemma n8l
    (g : RiemannianMetric n M) (D : aO g) (p : M)
    {χ : ℝ → ℝ} (hχ : Qo ℝ ∞ χ) (hanti : Antitone χ)
    (hone : ∀ r, r ≤ 1 → χ r = 1)
    {A B C m k R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hR : 0 < R)
    (hdA : ∀ r, deriv χ r ^ 2 ≤ A * χ r)
    (hdB : ∀ r, -B ≤ deriv (deriv χ) r) (hdC : ∀ r, -C ≤ deriv χ r)
    (hsupport : ∀ x, R ≤ (g.edist p x).toReal →
      ∃ (U : Set M) (ρ : M → ℝ), IsOpen U ∧ x ∈ U ∧
        Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ U ∧ ρ x = (g.edist p x).toReal ∧
        (∀ y ∈ U, (g.edist p y).toReal ≤ ρ y) ∧
        g.inner x (D.gradient ρ x) (D.gradient ρ x) = 1 ∧
        D.laplacian ρ x ≤ 2 * m / (g.edist p x).toReal + m * k)
    (x : M) :
    ∃ (U : Set M) (σ : M → ℝ), IsOpen U ∧ x ∈ U ∧
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ U ∧ σ x = χ ((g.edist p x).toReal / R) ∧
      (∀ y ∈ U, σ y ≤ χ ((g.edist p y).toReal / R)) ∧
      g.inner x (D.gradient σ x) (D.gradient σ x) ≤
        (A / R ^ 2) * χ ((g.edist p x).toReal / R) ∧
      -(B / R ^ 2 + C * (2 * m / R + m * k) / R) ≤ D.laplacian σ x := by
  by_cases hx : (g.edist p x).toReal < R
  · let U := {y | (g.edist p y).toReal < R}
    have he (y : M) (hy : y ∈ U) : χ ((g.edist p y).toReal / R) = 1 :=
      hone _ ((div_le_one hR).mpr hy.le)
    refine ⟨U, fun _ => 1, isOpen_lt (g.aSv p) continuous_const,
      hx, contMDiffOn_const, (he x hx).symm, fun y hy => (he y hy).ge, ?_, ?_⟩
    · simp only [aO.gradient, mvfderiv_const, map_zero, he x hx]
      positivity
    · simp only [aO.laplacian, aO.k8,
        aO.axg, mvfderiv_const, zero_apply, sub_self,
        Finset.sum_const_zero]
      exact neg_nonpos.mpr (by positivity)
  · obtain ⟨U, ρ, hU, hxU, hρ, heq, hle, hg, hl⟩ := hsupport x (le_of_not_gt hx)
    apply D.tkw hχ hanti hR (by positivity) hdA hdB hdC
      hU hxU hρ heq hle hg
    apply hl.trans
    have h : 2 * m / (g.edist p x).toReal ≤ 2 * m / R :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hm) hR (le_of_not_gt hx)
    linarith
end PoincareMT.RiemannianMetric
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.aO
private theorem tkP
    {X : Type*} [Qp X] {μ : Measure X} {A B : Set X}
    (hA : μ A < ⊤) (hB : μ B < ⊤) {F : X → X → ℝ}
    (hmeas : Measurable (fun p : X × X => F p.1 p.2))
    (hnonneg : ∀ x y, 0 ≤ F x y) (hrow : ∀ x, Integrable (F x) μ)
    (al5 : ∀ x, (∫ y, F x y ∂μ) ≤ 1) :
    IntegrableOn (fun x => ∫ y in B, F x y ∂μ) A μ := by
  let : IsFiniteMeasure (μ.restrict B) := ⟨by simpa using hB⟩
  have hm : AEStronglyMeasurable (fun x => ∫ y in B, F x y ∂μ) (μ.restrict A) :=
    hmeas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  apply (integrableOn_const hA.ne (C := (1 : ℝ))).mono' hm
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (hnonneg x))]
  exact (setIntegral_le_integral (hrow x) (Eventually.of_forall (hnonneg x))).trans
    (al5 x)
theorem tkJ
    {n : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qp M] [Qs M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (hc : mC g)
    {H : ℝ → M → M → ℝ} {C : ℝ}
    (hmeas : ∀ s, 0 < s → Measurable (fun p : M × M => H s p.1 p.2))
    (hnonneg : ∀ s, 0 < s → ∀ x y, 0 ≤ H s x y)
    (hsymm : ∀ s, 0 < s → ∀ x y, H s x y = H s y x)
    (hrow : ∀ s, 0 < s → ∀ x, Integrable (H s x) g.e6)
    (al5 : ∀ s, 0 < s → ∀ x, (∫ y, H s x y ∂g.e6) ≤ 1)
    (hB7 : ∀ a b, 0 < a → a < b → ∀ x z y,
      H a x y ≤ H b z y * Real.exp (2 * (n : ℝ) * Real.log (b / a) +
        C * (b - a) + (g.edist x z).toReal ^ 2 / (2 * (b - a))))
    {t : ℝ} (ht : 0 < t) (x y : M) :
    IntegrableOn (fun z => ∫ w in g.ball y (Real.sqrt t), H (3 * t) z w
      ∂g.e6) (g.ball x (Real.sqrt t)) g.e6 ∧
    H t x y ≤ Real.exp (2 * (n : ℝ) * Real.log 3 + 2 * C * t + 1) /
      (g.e6.real (g.ball x (Real.sqrt t)) *
        g.e6.real (g.ball y (Real.sqrt t))) *
      (∫ z in g.ball x (Real.sqrt t), ∫ w in g.ball y (Real.sqrt t),
        H (3 * t) z w ∂g.e6 ∂g.e6) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qq (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qy M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have ht2 : 0 < 2 * t := by positivity
  have ht3 : 0 < 3 * t := by positivity
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have d4L := g.cF4 hc x (Real.sqrt t)
  have dld := g.cF4 hc y (Real.sqrt t)
  have tkQ : 0 < g.e6.real (g.ball x (Real.sqrt t)) :=
    ENNReal.toReal_pos (g.d4J x hr).ne' d4L.ne
  have tkR : 0 < g.e6.real (g.ball y (Real.sqrt t)) :=
    ENNReal.toReal_pos (g.d4J y hr).ne' dld.ne
  have hball (p : M) : MeasurableSet (g.ball p (Real.sqrt t)) :=
    (isOpen_lt (continuous_const.edist continuous_id) continuous_const).measurableSet
  have hi := tkP d4L dld
    (hmeas (3 * t) ht3) (hnonneg (3 * t) ht3) (hrow (3 * t) ht3) (al5 (3 * t) ht3)
  refine ⟨hi, ?_⟩
  let E := Real.exp (2 * (n : ℝ) * Real.log 3 + 2 * C * t + 1)
  have hstep (a b : ℝ) (ha : 0 < a) (hab : a < b) (o8 : b - a = t)
      (p q v : M) (hq : q ∈ g.ball p (Real.sqrt t)) :
      H a p v ≤ H b q v * Real.exp (2 * (n : ℝ) * Real.log (b / a) +
        C * t + 1 / 2) := by
    have hdist : (g.edist p q).toReal < Real.sqrt t :=
      ENNReal.toReal_lt_of_lt_ofReal (show g.edist p q < ENNReal.ofReal (Real.sqrt t) from hq)
    have hsq : (g.edist p q).toReal ^ 2 ≤ t := by
      calc
        (g.edist p q).toReal ^ 2 ≤ (Real.sqrt t) ^ 2 := by
          gcongr
        _ = t := Real.sq_sqrt ht.le
    have hd : (g.edist p q).toReal ^ 2 / (2 * t) ≤ 1 / 2 :=
      (div_le_iff₀ (by positivity : 0 < 2 * t)).mpr (by nlinarith)
    have h := hB7 a b ha hab p q v
    rw [o8] at h
    apply h.trans (mul_le_mul_of_nonneg_left ?_ (hnonneg b (ha.trans hab) q v))
    exact Real.exp_le_exp.mpr (add_le_add_right hd _)
  have hpoint (z : M) (hz : z ∈ g.ball x (Real.sqrt t))
      (w : M) (hw : w ∈ g.ball y (Real.sqrt t)) : H t x y ≤ H (3 * t) z w * E := by
    have h1 := hstep t (2 * t) ht (by linarith) (by ring) x z y hz
    have h2 := hstep (2 * t) (3 * t) ht2 (by linarith) (by ring) y w z hw
    rw [hsymm (2 * t) ht2 y z, hsymm (3 * t) ht3 w z] at h2
    have hr1 : 2 * t / t = 2 := by field_simp
    have hr2 : 3 * t / (2 * t) = 3 / 2 := by field_simp
    rw [hr1] at h1
    rw [hr2] at h2
    have hB8 : Real.log 2 + Real.log (3 / 2) = Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have he : Real.exp (2 * (n : ℝ) * Real.log (3 / 2) + C * t + 1 / 2) *
        Real.exp (2 * (n : ℝ) * Real.log 2 + C * t + 1 / 2) = E := by
      rw [← Real.exp_add]
      congr 1
      nlinarith [hB8]
    calc
      H t x y ≤ (H (3 * t) z w *
          Real.exp (2 * (n : ℝ) * Real.log (3 / 2) + C * t + 1 / 2)) *
          Real.exp (2 * (n : ℝ) * Real.log 2 + C * t + 1 / 2) :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      _ = H (3 * t) z w * E := by rw [mul_assoc, he]
  have n8p (z : M) (hz : z ∈ g.ball x (Real.sqrt t)) :=
    setIntegral_mono_on (integrableOn_const dld.ne)
      ((hrow (3 * t) ht3 z).mul_const E).integrableOn (hball y) (hpoint z hz)
  simp only [setIntegral_const, integral_mul_const, smul_eq_mul] at n8p
  have n8q := setIntegral_mono_on (integrableOn_const d4L.ne)
    (hi.mul_const E) (hball x) n8p
  rw [setIntegral_const, integral_mul_const, smul_eq_mul] at n8q
  change H t x y ≤ E / _ * _
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos tkQ tkR)).mpr
  simpa only [mul_comm, mul_left_comm, mul_assoc] using n8q
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.RiemannianMetric
theorem tjw
    (n : ℕ) (A B c : ℝ) (hn : 0 < n) (hA : 1 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qc M] [T3Space M]
        [Qp M] [Qs M]
        [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
        [PreconnectedSpace M] (g : RiemannianMetric n M), mC g →
        (∀ x : M, ∀ r R : ℝ, 0 < r → r ≤ R →
          g.e6.real (g.ball x R) ≤ A * (R / r) ^ n * Real.exp (B * R) *
            g.e6.real (g.ball x r)) →
        ∀ H : M → M → ℝ → ℝ,
          (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : M,
            Measurable (fun y => H x y t) ∧ (∀ y, 0 ≤ H x y t) ∧
              (∀ y, H x y t ≤ A / g.e6.real (g.ball x (Real.sqrt t)) *
                Real.exp (-(g.edist x y).toReal ^ 2 / (c * t)))) →
          (∀ x t, 0 < t → t ≤ 1 →
            Integrable (fun y => (g.edist x y).toReal * H x y t) g.e6 ∧
            (∫ y, (g.edist x y).toReal * H x y t ∂g.e6) ≤ C * Real.sqrt t) ∧
          (∀ x t, 0 < t → t ≤ 1 →
            (∫ y, (g.edist x y).toReal * H x y t ∂g.e6) ≤ C) ∧
          TendstoUniformly (fun t x => ∫ y, (g.edist x y).toReal * H x y t ∂g.e6)
            (fun _ => 0) (𝓝[>] 0) ∧
          Tendsto (fun t => ⨆ x, ∫ y, (g.edist x y).toReal * H x y t ∂g.e6)
            (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    Poincare.MeasureTheory.eKe.n8a.{u} n A B c hn hA hB hc
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ g hcomplete hgrowth H hH
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qq (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qy M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : MetricSpace M := EMetricSpace.toMetricSpace (fun x y => g.edist_ne_top x y)
  have hdist (x y : M) : dist x y = (g.edist x y).toReal := rfl
  have hball (x : M) (r : ℝ) : Metric.ball x r = g.ball x r := by
    ext y
    change dist y x < r ↔ EDist.edist x y < ENNReal.ofReal r
    rw [dist_comm, edist_lt_ofReal]
  have ahJ (x : M) (r : ℝ) (hr : 0 < r) :
      0 < g.e6 (Metric.ball x r) ∧ g.e6 (Metric.ball x r) < ⊤ := by
    rw [hball]
    exact ⟨g.d4J x hr, g.cF4 hcomplete x r⟩
  have hgrowth' : ∀ x : M, ∀ r R : ℝ, 0 < r → r ≤ R →
      g.e6.real (Metric.ball x R) ≤
        A * (R / r) ^ n * Real.exp (B * R) * g.e6.real (Metric.ball x r) := by
    simpa only [hball] using hgrowth
  have hH' : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : M,
      Measurable (fun y => H x y t) ∧ (∀ y, 0 ≤ H x y t) ∧
        (∀ y, H x y t ≤ A / g.e6.real (Metric.ball x (Real.sqrt t)) *
          Real.exp (-dist x y ^ 2 / (c * t))) := by
    simpa only [hball, hdist] using hH
  have b0k (x : M) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      Integrable (fun y => (g.edist x y).toReal * H x y t) g.e6 ∧
        (∫ y, (g.edist x y).toReal * H x y t ∂g.e6) ≤ C * Real.sqrt t := by
    obtain ⟨hm, hn0, hg⟩ := hH' t ht ht1 x
    exact (hbound M g.e6 ahJ hgrowth' x t ht ht1 (fun y => H x y t) hm hn0 hg).2
  refine ⟨b0k, ?_, ?_, ?_⟩
  · intro x t ht ht1
    exact (b0k x t ht ht1).2.trans
      (mul_le_of_le_one_right hC.le (Real.sqrt_le_one.mpr ht1))
  · exact Poincare.MeasureTheory.eKe.tjO
      n A B c hn hA hB hc g.e6 ahJ hgrowth' (fun t x y => H x y t) hH'
  · have hlim : Tendsto (fun t : ℝ => C * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun t : ℝ => C * Real.sqrt t) (𝓝[>] 0) (𝓝 (C * Real.sqrt 0)))
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht1
      exact Real.iSup_nonneg fun x => integral_nonneg
        (fun y => mul_nonneg ENNReal.toReal_nonneg ((hH t ht ht1.le x).2.1 y))
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht1
      exact Real.iSup_le (fun x => (b0k x t ht ht1.le).2)
        (mul_nonneg hC.le (Real.sqrt_nonneg t))
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Filter
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma kQb (D : aO g)
    {f : M → ℝ} {x : M} (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    {Z : (y : M) → Qb (𝓡 n) y}
    (hZ : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Z) x) (a : Qb (𝓡 n) x) :
    D.k8 f x a (Z x) =
      mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y (Z y)) x a -
        mvfderiv (𝓡 n) f x (D.connection Z x a) := by
  rw [D.aHf hf]
  have h := D.gmg hf
    (FiberBundle.extend (Qa ℝ (Fin n)) a) hZ
  simpa only [axg, FiberBundle.extend_apply_self] using h.symm
theorem gmd (D : aO g)
    {f : M → ℝ} (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (a b c : Qb (𝓡 n) x) :
    D.j7 (fun y v => D.k8 f y (v 0) (v 1)) x ![a, b, c] -
      D.j7 (fun y v => D.k8 f y (v 0) (v 1)) x ![b, a, c] =
        -mvfderiv (𝓡 n) f x (D.curvature x a b c) := by
  let X := FiberBundle.extend (Qa ℝ (Fin n)) a
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) b
  let Z := FiberBundle.extend (Qa ℝ (Fin n)) c
  have hX := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) a
  have hY := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) b
  have hZ := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) c
  have hZf := djV (hf x) hZ
  have hexpand (a b : Qb (𝓡 n) x) :
      D.j7 (fun y v => D.k8 f y (v 0) (v 1)) x ![a, b, c] =
        mvfderiv (𝓡 n)
          (fun y => mvfderiv (𝓡 n) (fun z => mvfderiv (𝓡 n) f z (Z z)) y
            (FiberBundle.extend (Qa ℝ (Fin n)) b y)) x a -
        mvfderiv (𝓡 n)
          (fun y => mvfderiv (𝓡 n) f y
            (D.connection Z y (FiberBundle.extend (Qa ℝ (Fin n)) b y))) x a -
        (mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y (Z y)) x
            (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) b) x a) -
          mvfderiv (𝓡 n) f x
            (D.connection Z x
              (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) b) x a))) -
        (mvfderiv (𝓡 n)
            (fun y => mvfderiv (𝓡 n) f y
              (D.connection Z y (FiberBundle.extend (Qa ℝ (Fin n)) a y))) x b -
          mvfderiv (𝓡 n) f x
            (D.connection (D.aiR
              (FiberBundle.extend (Qa ℝ (Fin n)) a) Z) x b)) := by
    let A := FiberBundle.extend (Qa ℝ (Fin n)) a
    let B := FiberBundle.extend (Qa ℝ (Fin n)) b
    have hA := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) a
    have hB := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) b
    have hAZ := D.aPr hA hZ
    have hBZ := D.aPr hB hZ
    have heq : (fun y => D.k8 f y (B y) (Z y)) =ᶠ[𝓝 x]
        (fun y => mvfderiv (𝓡 n) (fun z => mvfderiv (𝓡 n) f z (Z z)) y (B y) -
          mvfderiv (𝓡 n) f y (D.connection Z y (B y))) := by
      filter_upwards [bHI hZ] with y hy
      exact D.kQb (hf y) hy (B y)
    have hd : mvfderiv (𝓡 n) (fun y => D.k8 f y (B y) (Z y)) x =
        mvfderiv (𝓡 n)
          (fun y => mvfderiv (𝓡 n) (fun z => mvfderiv (𝓡 n) f z (Z z)) y (B y) -
            mvfderiv (𝓡 n) f y (D.connection Z y (B y))) x := by
      unfold mvfderiv
      rw [heq.mfderiv_eq]
      congr 2
    simp only [j7, Fin.sum_univ_two, Matrix.cons_val_zero]
    change mvfderiv (𝓡 n) (fun y => D.k8 f y (B y) (Z y)) x a -
      (D.k8 f x (D.connection B x a) c +
        D.k8 f x b (D.connection Z x a)) = _
    rw [hd]
    have hsub := mvfderiv_fun_sub
      ((djV hZf hB).mdifferentiableAt (by simp))
      ((djV (hf x) hBZ).mdifferentiableAt (by simp))
    simp only [aiR] at hsub
    rw [hsub]
    have fO := D.kQb (hf x)
      (hZ.mdifferentiableAt (by simp)) (D.connection B x a)
    have kJ := D.kQb (hf x)
      (hAZ.mdifferentiableAt (by simp)) b
    simp only [aiR, FiberBundle.extend_apply_self] at fO kJ
    rw [fO, kJ]
    simp only [sub_apply, B]
    ring
  rw [hexpand a b, hexpand b a]
  have hcomm := Poincare.Manifold.VectorField.jed
    X Y x hZf (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  have htors := D.cqV
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  simp only [aiR, FiberBundle.extend_apply_self] at htors
  simp only [X, Y, FiberBundle.extend_apply_self] at hcomm
  rw [← htors, map_sub] at hcomm
  simp only [curvature, abO, FiberBundle.extend_apply_self]
  rw [← htors]
  simp only [map_sub, Z]
  unfold aiR
  linarith only [hcomm]
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem glD (D : aO g)
    (V W : (p : M) → Qb (𝓡 n) p) (x : M)
    (hV : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% V) x)
    (hW : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% W) x) :
    D.connection (V - W) x = D.connection V x - D.connection W x := by
  have hneg : D.connection (-W) x = -D.connection W x := by
    simpa only [neg_one_smul] using D.connection.isCovariantDerivativeOn.smul_const (-1 : ℝ) hW
  rw [sub_eq_add_neg, D.connection.isCovariantDerivativeOn.add hV
    (mdifferentiableAt_neg_section hW), hneg, sub_eq_add_neg]
theorem hm9 (X Y : (p : M) → Qb (𝓡 n) p) (x : M)
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x) :
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (VectorField.mlieBracket (𝓡 n) X Y)) x := by
  have : Qg (𝓡 n) (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qg (𝓡 n) 2 M)
  have : Qg (𝓡 n) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  exact hX.mlieBracket_vectorField hY
    (by simp only [minSmoothness_of_isRCLikeNormedField]; decide)
theorem s6r (X Y Z : (p : M) → Qb (𝓡 n) p) (x : M)
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x) :
    VectorField.mlieBracket (𝓡 n) X (VectorField.mlieBracket (𝓡 n) Y Z) x +
      VectorField.mlieBracket (𝓡 n) Y (VectorField.mlieBracket (𝓡 n) Z X) x +
      VectorField.mlieBracket (𝓡 n) Z (VectorField.mlieBracket (𝓡 n) X Y) x = 0 := by
  have : Qg (𝓡 n) (minSmoothness ℝ 3) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qg (𝓡 n) 3 M)
  have hJ := VectorField.leibniz_identity_mlieBracket_apply
    (hX.of_le (show minSmoothness ℝ 2 ≤ ∞ by
      simp only [minSmoothness_of_isRCLikeNormedField]; decide))
    (hY.of_le (show minSmoothness ℝ 2 ≤ ∞ by
      simp only [minSmoothness_of_isRCLikeNormedField]; decide))
    (hZ.of_le (show minSmoothness ℝ 2 ≤ ∞ by
      simp only [minSmoothness_of_isRCLikeNormedField]; decide))
  have hneg : VectorField.mlieBracket (𝓡 n) Y (-VectorField.mlieBracket (𝓡 n) X Z) x =
      -VectorField.mlieBracket (𝓡 n) Y (VectorField.mlieBracket (𝓡 n) X Z) x := by
    simpa only [neg_one_smul] using
      VectorField.mlieBracket_const_smul_right (I := 𝓡 n) (V := Y) (c := (-1 : ℝ))
        ((hm9 X Z x hX hZ).mdifferentiableAt (by simp))
  rw [VectorField.mlieBracket_swap (V := Z) (W := X), hneg,
    VectorField.mlieBracket_swap_apply (V := Z) (W := VectorField.mlieBracket (𝓡 n) X Y), hJ]
  abel
variable [T2Space M]
theorem kQc (D : aO g) (U : Set M) (hU : IsOpen U)
    (Y Z : (p : M) → Qb (𝓡 n) p)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    (x : M) (hx : x ∈ U) (u : Qb (𝓡 n) x) :
    D.connection (VectorField.mlieBracket (𝓡 n) Y Z) x u =
      D.connection (fun p ↦ D.connection Z p (Y p)) x u -
        D.connection (fun p ↦ D.connection Y p (Z p)) x u := by
  have hYZ := ((jkS g D U hU Y Z hY hZ).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hZY := ((jkS g D U hU Z Y hZ hY).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hB := (hm9 Y Z x (hY.contMDiffAt (hU.mem_nhds hx))
    (hZ.contMDiffAt (hU.mem_nhds hx))).mdifferentiableAt (by simp)
  have heq : ((fun p ↦ D.connection Z p (Y p)) - (fun p ↦ D.connection Y p (Z p)))
      =ᶠ[nhds x] VectorField.mlieBracket (𝓡 n) Y Z := by
    filter_upwards [hU.mem_nhds hx] with p hp
    exact D.connection.torsion_eq_zero_iff.mp D.aTg
      ((hY.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hZ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
  have H := D.connection.isCovariantDerivativeOn.congr_of_eventuallyEq
    (mdifferentiableAt_sub_section hYZ hZY) hB Filter.univ_mem heq
  rw [← H, glD D _ _ x hYZ hZY]
  rfl
theorem d28 (D : aO g) (U : Set M) (hU : IsOpen U)
    (X Y Z : (p : M) → Qb (𝓡 n) p)
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    (x : M) (hx : x ∈ U) :
    D.abO X Y Z x + D.abO Y Z X x +
      D.abO Z X Y x = 0 := by
  have hXx := hX.contMDiffAt (hU.mem_nhds hx)
  have hYx := hY.contMDiffAt (hU.mem_nhds hx)
  have hZx := hZ.contMDiffAt (hU.mem_nhds hx)
  have hT1 := D.connection.torsion_eq_zero_iff.mp D.aTg
    (hXx.mdifferentiableAt (by simp))
    ((hm9 Y Z x hYx hZx).mdifferentiableAt (by simp))
  have hT2 := D.connection.torsion_eq_zero_iff.mp D.aTg
    (hYx.mdifferentiableAt (by simp))
    ((hm9 Z X x hZx hXx).mdifferentiableAt (by simp))
  have hT3 := D.connection.torsion_eq_zero_iff.mp D.aTg
    (hZx.mdifferentiableAt (by simp))
    ((hm9 X Y x hXx hYx).mdifferentiableAt (by simp))
  have hJ := s6r X Y Z x hXx hYx hZx
  rw [← hT1, ← hT2, ← hT3,
    kQc D U hU Y Z hY hZ x hx,
    kQc D U hU Z X hZ hX x hx,
    kQc D U hU X Y hX hY x hx] at hJ
  convert hJ using 1
  unfold aO.abO
  abel
end PoincareMT.Homothety
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle NNReal ENNReal
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} {N : Type*}
  [Qc M] [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [T3Space M] [Qp M] [Qs M]
  [Qc N] [Qe (Qa ℝ (Fin n)) N]
  [Qg (𝓡 n) ∞ N] [T3Space N] [Qp N] [Qs N]
theorem homothety_volume_image (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (E : Set M) :
    m7 h (f '' E) =
      ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2)) * m7 g E := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : Qq (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Qq (Qa ℝ (Fin n))
      (Qb (𝓡 n) : N → Type _) :=
    ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Qy M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Qy N := EMetricSpace.ofRiemannianMetric (𝓡 n) N
  let c : ℝ≥0 := ⟨Real.sqrt Q, Real.sqrt_nonneg Q⟩
  have hc : (c : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt Q) :=
    ENNReal.ofReal_coe_nnreal.symm
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by
    rw [hc]
    exact (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hQ)).ne'
  have yI : LipschitzWith c f := by
    intro x y
    change h.edist (f x) (f y) ≤ (c : ℝ≥0∞) * g.edist x y
    rw [b0d g h f Q hQ hf, hc]
  have ano : AntilipschitzWith c⁻¹ f := by
    intro x y
    change g.edist x y ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * h.edist (f x) (f y)
    rw [b0d g h f Q hQ hf, ← hc, ENNReal.coe_inv (ENNReal.coe_ne_zero.1 hc0),
      ENNReal.inv_mul_cancel_left hc0 ENNReal.coe_ne_top]
  have aE4 : Measure.hausdorffMeasure (n : ℝ) (f '' E) =
      (c : ℝ≥0∞) ^ (n : ℝ) * Measure.hausdorffMeasure (n : ℝ) E := by
    apply le_antisymm (yI.hausdorffMeasure_image_le (Nat.cast_nonneg n) E)
    have hrev := ano.le_hausdorffMeasure_image (Nat.cast_nonneg n) E
    rw [ENNReal.coe_inv (ENNReal.coe_ne_zero.1 hc0), ENNReal.inv_rpow] at hrev
    have s55 : (c : ℝ≥0∞) ^ (n : ℝ) ≠ 0 := by
      simpa only [ENNReal.rpow_natCast] using pow_ne_zero n hc0
    have s56 : (c : ℝ≥0∞) ^ (n : ℝ) ≠ ⊤ := by
      simpa only [ENNReal.rpow_natCast] using
        (ENNReal.pow_ne_top ENNReal.coe_ne_top : (c : ℝ≥0∞) ^ n ≠ ⊤)
    calc
      (c : ℝ≥0∞) ^ (n : ℝ) * Measure.hausdorffMeasure (n : ℝ) E ≤
          (c : ℝ≥0∞) ^ (n : ℝ) *
            (((c : ℝ≥0∞) ^ (n : ℝ))⁻¹ * Measure.hausdorffMeasure (n : ℝ) (f '' E)) :=
        mul_le_mul_right hrev _
      _ = Measure.hausdorffMeasure (n : ℝ) (f '' E) :=
        ENNReal.mul_inv_cancel_left s55 s56
  have xg : (c : ℝ≥0∞) ^ (n : ℝ) = ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2)) := by
    rw [hc, ENNReal.ofReal_rpow_of_pos (Real.sqrt_pos.2 hQ),
      ← Real.rpow_div_two_eq_sqrt (n : ℝ) hQ.le, Real.rpow_eq_pow]
  change (aO1 n • Measure.hausdorffMeasure (n : ℝ)) (f '' E) =
    ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2)) *
      (aO1 n • Measure.hausdorffMeasure (n : ℝ)) E
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [aE4, xg, mul_left_comm]
theorem s57 (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) :
    m7 h = ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2)) •
      Measure.map f (m7 g) := by
  ext E hE
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply f.continuous.measurable hE]
  calc
    m7 h E = m7 h (f '' (f ⁻¹' E)) := by
      exact congrArg (m7 h)
        (Set.image_preimage_eq E (show Function.Surjective f from f.toEquiv.surjective)).symm
    _ = ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2)) * m7 g (f ⁻¹' E) :=
      homothety_volume_image g h f Q hQ hf (f ⁻¹' E)
end PoincareMT.Homothety
end
section
open Set MeasureTheory Real
open scoped Manifold ContDiff Topology
namespace PoincareMT.LoopSpace
noncomputable def bl5 : aW ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
theorem d3n : MeasurePreserving bl5 :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
theorem d3o (p : ℝ × ℝ) :
    bl5.symm (polarCoord.symm p) = p.1 • lO p.2 := by
  ext i
  fin_cases i <;> rfl
theorem gmc (f : aW → ℝ) :
    (∫ p in polarCoord.target, p.1 * f (p.1 • lO p.2)) = ∫ z, f z := by
  calc
    _ = ∫ p in polarCoord.target, p.1 • f (bl5.symm (polarCoord.symm p)) := by
      simp only [d3o, smul_eq_mul]
    _ = ∫ p : ℝ × ℝ, f (bl5.symm p) :=
      integral_comp_polarCoord_symm (fun p => f (bl5.symm p))
    _ = ∫ z, f z := d3n.symm.integral_comp' f
theorem e9F (f : aW → ℝ) :
    (∫ z in n7, f z) =
      ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π, p.1 * f (p.1 • lO p.2) := by
  classical
  let S : Set (ℝ × ℝ) := Iic (1 : ℝ) ×ˢ univ
  have hS : MeasurableSet S := measurableSet_Iic.prod MeasurableSet.univ
  have hset : S ∩ polarCoord.target = Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π := by
    ext p
    simp only [S, polarCoord_target, mem_inter_iff, mem_prod, mem_Iic, mem_univ,
      and_true, mem_Ioi, mem_Ioc, mem_Ioo]
    tauto
  rw [← integral_indicator (s := n7) Metric.isClosed_closedBall.measurableSet,
    ← gmc]
  calc
    _ = ∫ p in polarCoord.target,
        S.indicator (fun p => p.1 * f (p.1 • lO p.2)) p := by
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      have hr : 0 < p.1 := hp.1
      have hnorm : ‖p.1 • lO p.2‖ = p.1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, amC, mul_one]
      have hmem : p.1 • lO p.2 ∈ n7 ↔ p ∈ S := by
        simp only [n7, mem_closedBall_zero_iff, hnorm, S, mem_prod,
          mem_Iic, mem_univ, and_true]
      dsimp only
      by_cases h : p ∈ S
      · erw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
      · erw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h, mul_zero]
    _ = _ := by rw [integral_indicator hS, Measure.restrict_restrict hS, hset]
end PoincareMT.LoopSpace
end
section
open Set MeasureTheory Bundle Real
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.LoopSpace
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
theorem bEE (γ : yW (M := M)) :
    Function.Periodic (qo γ) acA := by
  intro t
  simp [qo, acA, Real.cos_add_two_pi, Real.sin_add_two_pi]
theorem gl2 (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) :
    Function.Periodic (fun t => g.cV (qo γ t)
      (jV (qo γ) t)) acA := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro t
  let a : ℝ → ℝ := fun s => s + acA
  have ha : Qh 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a t :=
    ((contDiff_id.add contDiff_const).contDiffAt : Qx ℝ ∞ a t).contMDiffAt.mdifferentiableAt
      (by simp)
  have hda : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a t (1 : ℝ) = 1 := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using!
      ((hasDerivAt_id t).add_const acA).deriv
  have heq : qo γ ∘ a = qo γ :=
    funext (bEE γ)
  have ht := tangentMap_comp_at (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 3)
    (f := a) (g := qo γ) (⟨t, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
    ((bn9 γ (a t)).mdifferentiableAt one_ne_zero) ha
  rw [heq] at ht
  have anc : tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a ⟨t, 1⟩ =
      (⟨t + acA, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := by
    change (⟨t + acA, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a t 1⟩ :
      TangentBundle 𝓘(ℝ, ℝ) ℝ) = _
    erw [hda]
  rw [anc] at ht
  exact (congrArg (fun v : TangentBundle (𝓡 3) M => ‖v.2‖) ht).symm
theorem jgp (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) :
    (∫ t in Ioo (-π) π, g.cV (qo γ t)
      (jV (qo γ) t)) = ayZ g γ := by
  have h := (gl2 g γ).intervalIntegral_add_eq (-π) 0
  have rP : -π + acA = π := by dsimp [acA]; ring
  rw [rP, zero_add] at h
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at h
  exact h
end PoincareMT.LoopSpace
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.LoopSpace
theorem g8k
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (hcompact : Qm (univ : Set M))
    {U : Set (M × M)} (hU : IsOpen U) (hdiag : ∀ p, (p, p) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ p q, g.edist p q < ENNReal.ofReal r → (p, q) ∈ U := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qq (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric (𝓡 n) M
  have hUnhds : U ∈ 𝓝ˢ (diagonal M) := hU.mem_nhdsSet.mpr (by
    rintro ⟨p, q⟩ hpq
    have hpq' : p = q := hpq
    subst q
    exact hdiag p)
  rw [nhdsSet_diagonal_eq_uniformity] at hUnhds
  obtain ⟨r, hr, hrU⟩ := uniformity_basis_edist_nnreal.mem_iff.mp hUnhds
  refine ⟨r, by exact_mod_cast hr, ?_⟩
  intro p q hpq
  apply hrU
  change g.edist p q < (r : ℝ≥0∞)
  simpa only [ENNReal.ofReal_coe_nnreal] using hpq
theorem nRg
    {M : Type u} [Qc M] [T2Space M]
    [Qe lQ M] [Qg (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (hcompact : Qm (univ : Set M))
    {U : Set (M × M)} (hU : IsOpen U) (hdiag : ∀ p, (p, p) ∈ U) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ γ : yW (M := M),
      ayZ g γ < ζ → ∀ z : q9, (γ dME, γ z) ∈ U := by
  obtain ⟨r, hr, hrU⟩ := g8k g hcompact hU hdiag
  refine ⟨r, hr, fun γ hγ z => hrU _ _ ?_⟩
  exact sFK g γ hr hγ z
end PoincareMT.LoopSpace
end
section
noncomputable section
open Set MeasureTheory TopologicalSpace
open Poincare.EuclideanSpace Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin (n + 1))) M]
  [Qg (𝓡 (n + 1)) ∞ M]
  (g : RiemannianMetric (n + 1) M)
  {f : M → ℝ} (hf : Qn (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (U : Opens M) (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
  (c : ℝ)
local instance aeZ5 :
    Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable (e : Qi (Qa ℝ (Fin (n + 1))) M)
  (heU : e.target ⊆ U) (hef : ∀ y ∈ e.source, f (e y) = y 0)
theorem tyF
    (z₀ : akZ f U c)
    (he : Qd (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e e.source)
    {y : Qa ℝ (Fin n)} (hy : aJs c y ∈ e.source) :
    letI := ahu hf U hreg n c
    letI := alx hf U hreg n c
    (arI hf U hreg c g).zR
      (bZs U c e heU hef z₀) y =
      g.dlA e (aJs c y) := by
  let := ahu hf U hreg n c
  let := alx hf U hreg n c
  have hs := nLw U c e heU hef z₀ hf hreg he
  have hsy := hs.contMDiffAt
    ((bZs U c e heU hef z₀).open_source.mem_nhds hy)
  change zR (Induced.aOU g (aai f U c)
    (aTb hf U hreg n c)
    (eGW hf U hreg n c))
    (bZs U c e heU hef z₀) y = _
  rw [tyG g _ _ _ (hsy.mdifferentiableAt (by simp))]
  have heq : (aai f U c ∘ bZs U c e heU hef z₀) =ᶠ[𝓝 y]
      (e ∘ aJs c) := by
    filter_upwards [((bZs U c e heU hef z₀).open_source.mem_nhds hy)] with z hz
    exact jdO U c e heU hef z₀ hz
  rw [g.tyH heq]
  exact g.tyI
    ((he.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
variable [Qp M] [Qs M] [T3Space M]
noncomputable def awL : Measure (akZ f U c) := by
  letI := ahu hf U hreg n c
  letI := alx hf U hreg n c
  exact (arI hf U hreg c g).e6
include heU hef in
theorem tyJ
    (z₀ : akZ f U c)
    (he : Qd (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e e.source)
    (hei : Qd (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e.symm e.target)
    {h : M → ℝ} (hh : Qv h e.target) :
    (∫ z in aai f U c ⁻¹' e.target,
      h (aai f U c z) ∂g.awL hf U hreg c) =
    ∫ y in aJs c ⁻¹' e.source,
      h (e (aJs c y)) * g.dlA e (aJs c y) := by
  let := ahu hf U hreg n c
  let := alx hf U hreg n c
  have hs := nLw U c e heU hef z₀ hf hreg he
  have hsi := soh U c e heU hef z₀ hf hreg hei
  have hhc : Qv (h ∘ aai f U c)
      (bZs U c e heU hef z₀).target :=
    hh.comp (continuous_subtype_val.comp continuous_subtype_val).continuousOn
      (fun _ hz => hz)
  have hc := (arI hf U hreg c g).dki
    (bZs U c e heU hef z₀) hs hsi hhc
  change (∫ z in (bZs U c e heU hef z₀).target,
      (h ∘ aai f U c) z ∂(arI hf U hreg c g).e6) = _
  rw [hc]
  apply setIntegral_congr_fun (bZs U c e heU hef z₀).open_source.measurableSet
  intro y hy
  exact congrArg₂ (fun a b : ℝ => a * b)
    (congrArg h (jdO U c e heU hef z₀ hy))
    (g.tyF hf U hreg c e heU hef z₀ he hy)
include heU hef in
theorem tyK
    (he : Qd (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e e.source)
    (hei : Qd (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e.symm e.target)
    {h : M → ℝ} (hh : Qv h e.target) :
    (∫ z in aai f U c ⁻¹' e.target,
      h (aai f U c z) ∂g.awL hf U hreg c) =
    ∫ y in aJs c ⁻¹' e.source,
      h (e (aJs c y)) * g.dlA e (aJs c y) := by
  rcases isEmpty_or_nonempty (akZ f U c) with hL | hL
  · let := hL
    have hs : aJs c ⁻¹' e.source = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hL.false ⟨⟨e (aJs c y), heU (e.map_source hy)⟩,
        by
          change f (e (aJs c y)) = c
          simpa only [kFp] using hef _ hy⟩
    simp [hs, integral_of_isEmpty]
  · obtain ⟨z₀⟩ := hL
    exact g.tyJ hf U hreg c e heU hef z₀ he hei hh
include heU hef in
theorem kVv
    (he : Qd (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e e.source)
    (hei : Qd (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e.symm e.target)
    {h : M → ℝ} (hh : Qv h e.target)
    (hs : Function.support h ⊆ e.target) :
    (∫ z, h (aai f U c z) ∂g.awL hf U hreg c) =
    ∫ y in aJs c ⁻¹' e.source,
      h (e (aJs c y)) * g.dlA e (aJs c y) := by
  rw [← g.tyK hf U hreg c e heU hef he hei hh]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  exact Function.notMem_support.mp (fun hh => hz (hs hh))
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.aEk Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
set_option maxHeartbeats 400000 in
theorem PoincareMT.RiemannianMetric.kGq
    {m k : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin ((m + 1) + k))) M]
    [Qg (𝓡 ((m + 1) + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric ((m + 1) + k) M)
    {f : M → Fin k → ℝ} {φ : M → ℝ}
    (hf : Qn (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (hφ : Qn (𝓡 ((m + 1) + k)) 𝓘(ℝ, ℝ) ∞ φ)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, Function.Surjective
      (mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin k → ℝ) f x)) :
    letI : Fact (Module.finrank ℝ (Qa ℝ (Fin ((m + 1) + k))) =
      (m + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
    letI (c : Fin k → ℝ) := ajb (m := m + 1) hf U hreg c
    letI (c : Fin k → ℝ) := akU (m := m + 1) hf U hreg c
    (∀ c : Fin k → ℝ, ∀ x : afj f U c,
      mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) (φ ∘ abe f U c) x ≠ 0) →
    let joint := fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y)
    ∃ aox : ∀ x ∈ U, Function.Surjective
        (mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) joint x),
      ∃ a3K : Qn (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ joint,
      ∀ (c : Fin k → ℝ) (t : ℝ),
        let a9L := PoincareMT.RiemannianMetric.aoz hf U hreg c g
        let b4h := φ ∘ abe f U c
        let bVC := hφ.comp (aF1 (m := m + 1) hf U hreg c)
        ∃ oW : ∀ x : afj f U c, mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) b4h x ≠ 0,
          letI : Fact (Module.finrank ℝ (Qa ℝ (Fin (m + 1))) = m + 1) :=
            ⟨finrank_euclideanSpace_fin⟩
          letI := ahu bVC ⊤ (fun x _ => oW x) m t
          letI := alx bVC ⊤ (fun x _ => oW x) m t
          let cea := PoincareMT.RiemannianMetric.arI
            bVC ⊤ (fun x _ => oW x) t a9L
          letI : Fact (Module.finrank ℝ (Qa ℝ (Fin ((m + 1) + k))) =
            m + (k + 1)) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
          letI := ajb (m := m) a3K U aox (Fin.cons t c)
          letI := akU (m := m) a3K U aox (Fin.cons t c)
          let b4i := PoincareMT.RiemannianMetric.Induced.aOU g
            (abe joint U (Fin.cons t c))
            (aF1 (m := m) a3K U aox (Fin.cons t c))
            (bRL (m := m) a3K U aox (Fin.cons t c))
          ∃ e : akZ b4h ⊤ t ≃ₘ⟮𝓡 m, 𝓡 m⟯ afj joint U (Fin.cons t c),
            e.toEquiv = jeh f φ U c t ∧
            (∀ (x : akZ b4h ⊤ t) (v w : Qb (𝓡 m) x),
              cea.inner x v w = b4i.inner (e x)
                (mfderiv (𝓡 m) (𝓡 m) e x v) (mfderiv (𝓡 m) (𝓡 m) e x w)) ∧
            ∀ x y : akZ b4h ⊤ t,
              PoincareMT.RiemannianMetric.edist b4i (e x) (e y) = cea.edist x y := by
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin ((m + 1) + k))) =
      (m + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
  let (c : Fin k → ℝ) := ajb (m := m + 1) hf U hreg c
  let (c : Fin k → ℝ) := akU (m := m + 1) hf U hreg c
  dsimp only
  intro emD
  let joint := fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y)
  have aox : ∀ x ∈ U, Function.Surjective
      (mfderiv (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) joint x) := by
    intro x hx
    exact sqp hf hφ U hreg
      (f x) ⟨⟨x, hx⟩, rfl⟩ (emD (f x) ⟨⟨x, hx⟩, rfl⟩)
  have a3K : Qn (𝓡 ((m + 1) + k)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ joint := by
    apply contMDiff_pi_space.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hφ
    · exact contMDiff_pi_space.mp hf j
  refine ⟨aox, a3K, ?_⟩
  intro c t
  let a9L := PoincareMT.RiemannianMetric.aoz hf U hreg c g
  let b4h := φ ∘ abe f U c
  let bVC := hφ.comp (aF1 (m := m + 1) hf U hreg c)
  let oW := emD c
  refine ⟨oW, ?_⟩
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu bVC ⊤ (fun x _ => oW x) m t
  let := alx bVC ⊤ (fun x _ => oW x) m t
  let cea := PoincareMT.RiemannianMetric.arI
    bVC ⊤ (fun x _ => oW x) t a9L
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin ((m + 1) + k))) =
      m + (k + 1)) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let := ajb (m := m) a3K U aox (Fin.cons t c)
  let := akU (m := m) a3K U aox (Fin.cons t c)
  let b4i := PoincareMT.RiemannianMetric.Induced.aOU g
    (abe joint U (Fin.cons t c))
    (aF1 (m := m) a3K U aox (Fin.cons t c))
    (bRL (m := m) a3K U aox (Fin.cons t c))
  let e₀ := jeh f φ U c t
  have he : Qn (𝓡 m) (𝓡 m) ∞ e₀ := by
    intro x
    apply (dwY (m := m) a3K (Fin.cons t c)
      U aox e₀ x).mpr
    exact (aF1 (m := m + 1) hf U hreg c _).comp x
      (aTb bVC ⊤ (fun x _ => oW x) m t x)
  have hei : Qn (𝓡 m) (𝓡 m) ∞ e₀.symm := by
    intro x
    apply (cxU bVC m t ⊤
      (fun x _ => oW x) e₀.symm x).mpr
    apply (dwY (m := m + 1) hf c U hreg
      (aai b4h ⊤ t ∘ e₀.symm) x).mpr
    exact aF1 (m := m) a3K U aox (Fin.cons t c) x
  let e : akZ b4h ⊤ t ≃ₘ⟮𝓡 m, 𝓡 m⟯ afj joint U (Fin.cons t c) :=
    { toEquiv := e₀, contMDiff_toFun := he, contMDiff_invFun := hei }
  have d7 : ∀ (x : akZ b4h ⊤ t) (v w : Qb (𝓡 m) x),
      cea.inner x v w = b4i.inner (e x)
        (mfderiv (𝓡 m) (𝓡 m) e x v) (mfderiv (𝓡 m) (𝓡 m) e x w) := by
    intro x v w
    have hcomp : (abe joint U (Fin.cons t c)) ∘ e =
        abe f U c ∘ aai b4h ⊤ t := rfl
    have hd : (mfderiv (𝓡 m) (𝓡 ((m + 1) + k))
        ((abe joint U (Fin.cons t c)) ∘ e) x :
          Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin ((m + 1) + k))) =
        mfderiv (𝓡 m) (𝓡 ((m + 1) + k))
          (abe f U c ∘ aai b4h ⊤ t) x := by
      rw [hcomp]
    rw [mfderiv_comp x
      ((aF1 (m := m) a3K U aox (Fin.cons t c) _).mdifferentiableAt (by simp))
      (e.contMDiff.mdifferentiable (by simp) x),
      mfderiv_comp x
        ((aF1 (m := m + 1) hf U hreg c _).mdifferentiableAt (by simp))
        ((aTb bVC ⊤ (fun x _ => oW x) m t x).mdifferentiableAt (by simp))] at hd
    have hdv := congrArg (fun A => A v) hd
    have hdw := congrArg (fun A => A w) hd
    change g.inner (abe f U c (aai b4h ⊤ t x))
      (mfderiv (𝓡 (m + 1)) (𝓡 ((m + 1) + k)) (abe f U c) _
        (mfderiv (𝓡 m) (𝓡 (m + 1)) (aai b4h ⊤ t) x v))
      (mfderiv (𝓡 (m + 1)) (𝓡 ((m + 1) + k)) (abe f U c) _
        (mfderiv (𝓡 m) (𝓡 (m + 1)) (aai b4h ⊤ t) x w)) =
      g.inner (abe joint U (Fin.cons t c) (e x))
        (mfderiv (𝓡 m) (𝓡 ((m + 1) + k)) (abe joint U (Fin.cons t c)) _
          (mfderiv (𝓡 m) (𝓡 m) e x v))
        (mfderiv (𝓡 m) (𝓡 ((m + 1) + k)) (abe joint U (Fin.cons t c)) _
          (mfderiv (𝓡 m) (𝓡 m) e x w))
    change mfderiv (𝓡 m) (𝓡 ((m + 1) + k)) (abe joint U (Fin.cons t c)) _
      (mfderiv (𝓡 m) (𝓡 m) e x v) = _ at hdv
    change mfderiv (𝓡 m) (𝓡 ((m + 1) + k)) (abe joint U (Fin.cons t c)) _
      (mfderiv (𝓡 m) (𝓡 m) e x w) = _ at hdw
    rw [hdv, hdw]
    rfl
  exact ⟨e, rfl, d7,
    PoincareMT.RiemannianMetric.dLZ cea b4i e d7⟩
end
section
open Set TopologicalSpace Function Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
theorem nX8
    {m k : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qe (Qa ℝ (Fin (m+k))) M]
    [Qg (𝓡 (m+k)) ∞ M]
    {f : M → Fin k → ℝ} (hf : Qn (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ f)
    (U : Opens M) (hreg : ∀ x ∈ U,
      Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) f x))
    (c : Fin k → ℝ) (g : RiemannianMetric (m+k) M)
    (hc : mC g) (kL : f ⁻¹' {c} ⊆ U) :
    letI : Fact (Module.finrank ℝ (Qa ℝ (Fin (m+k))) = m+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    mC (aoz hf U hreg c g) := by
  apply sW2 hf U hreg c g hc
  rw [inter_eq_right.mpr kL]
  exact isClosed_singleton.preimage hf.continuous
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {m k : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin (m+k))) M]
  [Qg (𝓡 (m+k)) ∞ M]
  {f h : M → Fin k → ℝ} {U V : Opens M} {c d : Fin k → ℝ}
  (hf : Qn (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ f)
  (hh : Qn (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ h)
  (a47 : ∀ x ∈ U, Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) f x))
  (a1f : ∀ x ∈ V, Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) h x))
  (he : ∀ x, (x ∈ U ∧ f x = c) ↔ (x ∈ V ∧ h x = d))
local instance : Fact (Module.finrank ℝ (Qa ℝ (Fin (m+k))) = m+k) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem kHq
    (g : RiemannianMetric (m+k) M) (x : afj f U c)
    (v w : Qa ℝ (Fin m)) :
    letI := ajb (m := m) hf U a47 c
    letI := ajb (m := m) hh V a1f d
    letI := akU (m := m) hf U a47 c
    letI := akU (m := m) hh V a1f d
    (aoz hf U a47 c g).inner x v w =
      (aoz hh V a1f d g).inner (eG3 he x)
        (mfderiv (𝓡 m) (𝓡 m) (eG3 he) x v)
        (mfderiv (𝓡 m) (𝓡 m) (eG3 he) x w) := by
  let := ajb (m := m) hf U a47 c
  let := ajb (m := m) hh V a1f d
  let := akU (m := m) hf U a47 c
  let := akU (m := m) hh V a1f d
  let e := eG4 (m := m) hf hh a47 a1f he
  have hcomp := mfderiv_comp x
    ((aF1 hh V a1f d (e x)).mdifferentiableAt (by simp))
    (e.contMDiff.mdifferentiable (by simp) x)
  have heq : abe h V d ∘ e = abe f U c := rfl
  rw [heq] at hcomp
  change (aoz hf U a47 c g).inner x v w =
    (aoz hh V a1f d g).inner (e x)
      (mfderiv (𝓡 m) (𝓡 m) e x v) (mfderiv (𝓡 m) (𝓡 m) e x w)
  simp only [dMc]
  rw [hcomp]
  rfl
theorem nNT
    (g : RiemannianMetric (m+k) M) (x y : afj f U c) :
    letI := ajb (m := m) hf U a47 c
    letI := ajb (m := m) hh V a1f d
    letI := akU (m := m) hf U a47 c
    letI := akU (m := m) hh V a1f d
    (aoz hh V a1f d g).edist
        (eG3 he x) (eG3 he y) =
      (aoz hf U a47 c g).edist x y := by
  let := ajb (m := m) hf U a47 c
  let := ajb (m := m) hh V a1f d
  let := akU (m := m) hf U a47 c
  let := akU (m := m) hh V a1f d
  exact dLZ
    (aoz hf U a47 c g) (aoz hh V a1f d g)
    (eG4 (m := m) hf hh a47 a1f he)
    (kHq hf hh a47 a1f he g) x y
end PoincareMT.RiemannianMetric
end
section
open Set Filter MeasureTheory Bundle
open scoped Topology Manifold ContDiff NNReal
namespace PoincareMT.q6
theorem sHh
    {E F H M : Type*} [Qj E] [Qk ℝ E]
    [FiniteDimensional ℝ E] [Qp E] [Qs E]
    [Qj F] [Qu ℝ F] [FiniteDimensional ℝ F]
    [Qc H] {I : Jg ℝ F H}
    [Qy M] [Qe H M] [Qg I ∞ M]
    [RiemannianBundle (Qb I : M → Type _)]
    [Qq F (Qb I : M → Type _)]
    [IsRiemannianManifold I M]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {f : E → M} {S : Set E} (hS : IsOpen S) {K : ℝ≥0} (hf : LipschitzOnWith K f S) :
    ∀ᵐ x ∂μ, x ∈ S → Qh 𝓘(ℝ, E) I f x := by
  apply nRR μ (HereditarilyLindelofSpace.isLindelof S)
  intro x hx
  let e := extChartAt I (f x)
  have he : Qf I 𝓘(ℝ, F) 1 e (f x) := contMDiffAt_extChartAt
  obtain ⟨A, -, V, hV, zO⟩ := M40.fEk he
  have hfc : Jb f x := (hf.continuousOn x hx).continuousAt (hS.mem_nhds hx)
  have hn : S ∩ f ⁻¹' (V ∩ (chartAt H (f x)).source) ∈ 𝓝 x :=
    inter_mem (hS.mem_nhds hx) (hfc.preimage_mem_nhds
      (inter_mem hV ((chartAt H (f x)).open_source.mem_nhds (mem_chart_source H (f x)))))
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp hn
  refine ⟨U, hUopen.mem_nhds hxU, ?_⟩
  have hcomp : LipschitzOnWith (A * K) (e ∘ f) U :=
    zO.comp (hf.mono (fun _ hy => (hUsub hy).1)) (fun _ hy => (hUsub hy).2.1)
  filter_upwards [hcomp.ae_differentiableWithinAt_of_mem (μ := μ)] with y hy hyU
  have hd := (hy hyU).differentiableAt (hUopen.mem_nhds hyU)
  apply (mdifferentiableAt_iff_target_of_mem_source (I := 𝓘(ℝ, E))
    (I' := I) (hUsub hyU).2.2).mpr
  exact ⟨(hf.continuousOn y (hUsub hyU).1).continuousAt
    (hS.mem_nhds (hUsub hyU).1), hd.mdifferentiableAt⟩
end PoincareMT.q6
end
section
open scoped BigOperators
namespace PoincareMT.q6
variable {E : Type*} [Qj E] [Qu ℝ E]
  [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ] [Qr ι]
theorem e9Y (B : LinearMap.BilinForm ℝ E)
    (b : Qw κ ℝ E) (w : ι → E)
    (hdim : Fintype.card ι = Module.finrank ℝ E) {a : ℝ} (ha : 0 < a)
    (hw : ∀ i j, inner ℝ (w i) (w j) = a * (if i = j then 1 else 0)) :
    (∑ i, B (w i) (w i)) = a * ∑ j, B (b j) (b j) := by
  let c : ℝ := (Real.sqrt a)⁻¹
  have hc : c * c = a⁻¹ := by
    dsimp [c]
    rw [← mul_inv_rev, ← pow_two, Real.sq_sqrt ha.le]
  have ho : Orthonormal ℝ (fun i => c • w i) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [real_inner_smul_left, real_inner_smul_right, hw]
    by_cases hij : i = j
    · simp only [hij, ite_true, mul_one]
      rw [← mul_assoc, hc, inv_mul_cancel₀ ha.ne']
    · simp only [hij, ite_false, mul_zero]
  let o := OrthonormalBasis.mk ho
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hdim).ge
  have jg : (∑ i, B (w i) (w i)) = a * ∑ i, B (o i) (o i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [o, OrthonormalBasis.coe_mk, map_smul, LinearMap.smul_apply, smul_eq_mul]
    calc
      _ = (a * (c * c)) * B (w i) (w i) := by rw [hc, mul_inv_cancel₀ ha.ne', one_mul]
      _ = _ := by ring
  exact jg.trans (congrArg (a * ·) (bRM B o b))
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal
namespace PoincareMT.q6
variable {E F G M : Type*}
  [Qj E] [Qk ℝ E]
  [Qj F] [Qk ℝ F]
  [Qj G] [Qk ℝ G]
  [Qy M] [Qe F M] [Qg 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (Qb 𝓘(ℝ, F) : M → Type _)]
  [Qq F (Qb 𝓘(ℝ, F) : M → Type _)]
  [IsRiemannianManifold 𝓘(ℝ, F) M]
theorem sG0 {f : E → G} {h : E → M}
    {x : E} {C : ℝ≥0} (hf : DifferentiableAt ℝ f x)
    (hbound : ∀ᶠ y in 𝓝 x, edist (h y) (h x) ≤ C * ENNReal.ofReal ‖f y - f x‖)
    {v : E} (hv : fderiv ℝ f x v = 0) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) h x v = 0 := by
  by_cases hd : Qh 𝓘(ℝ, E) 𝓘(ℝ, F) h x
  · let e := chartAt F (h x)
    have he : e.MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) := mdifferentiable_chart (h x)
    have hx : h x ∈ e.source := mem_chart_source F (h x)
    let n := M40.bzU e he hx
    have hn : h x ∈ n.source := by
      simpa only [n, M40.cOO] using hx
    have hns : Qd 𝓘(ℝ, F) 𝓘(ℝ, Qb 𝓘(ℝ, F) (h x)) ∞ n n.source :=
      M40.dxN e he hx contMDiffOn_chart
    obtain ⟨R, hR, _, _, zO⟩ := M40.dxO
      e he hx contMDiffOn_chart contMDiffOn_chart_symm 2 (by norm_num)
    have hN : n.symm '' Metric.ball (n (h x)) R ∈ 𝓝 (h x) := by
      simpa only [n.left_inv hn] using
        n.symm.image_mem_nhds (n.map_source hn) (Metric.ball_mem_nhds _ hR)
    have hb : ∀ᶠ y in 𝓝 x, ‖(n ∘ h) y - (n ∘ h) x‖ ≤
        (2 * (C : ℝ)) * ‖f y - f x‖ := by
      filter_upwards [hbound, hd.continuousAt.preimage_mem_nhds hN] with y hy hyN
      have hmul : (2 : ℝ≥0∞) * edist (h y) (h x) ≤
          2 * (C * ENNReal.ofReal ‖f y - f x‖) := by gcongr
      have a49 := (zO hyN (mem_of_mem_nhds hN)).trans hmul
      have sPc : ENNReal.ofReal ‖(n ∘ h) y - (n ∘ h) x‖ ≤
          ENNReal.ofReal ((2 * (C : ℝ)) * ‖f y - f x‖) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) C.coe_nonneg),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_coe_nnreal, mul_assoc]
        simpa only [edist_dist, dist_eq_norm, Function.comp_apply,
          ENNReal.coe_ofNat] using a49
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp sPc
    have hnd := (hns.contMDiffAt (n.open_source.mem_nhds hn)).mdifferentiableAt
      (by norm_num)
    have hchain : fderiv ℝ (n ∘ h) x v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) h x v := by
      have hc := M40.eID e he hx
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) h x v)
      rw [← mfderiv_comp_apply x hnd hd, mfderiv_eq_fderiv] at hc
      exact hc
    rw [← hchain]
    exact sPb hf hb hv
  · rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    exact zero_apply _
end PoincareMT.q6
end
section
open Complex
open scoped ContDiff
namespace PoincareMT.q6
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
noncomputable def kMb (B : E →L[ℝ] E →L[ℝ] E) (a b : E) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  -(1 / 2 : ℝ) • (fav n (B a) +
    I • fav n (B b))
theorem sOM (B : E →L[ℝ] E →L[ℝ] E) (a b : E)
    (hsym : B a b = B b a) :
    kMb B a b (cYq n a - I • cYq n b) =
      -(1 / 2 : ℝ) • cYq n (B a a + B b b) := by
  change -(1 / 2 : ℝ) •
      (fav n (B a) (cYq n a - I • cYq n b) +
        I • fav n (B b)
          (cYq n a - I • cYq n b)) = _
  simp only [map_sub, map_smul, sON,
    smul_sub, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, hsym, map_add]
  congr 1
  abel
noncomputable def kMc (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (u : ℂ → E) (z : ℂ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  kMb (Γ (u z)) (fderiv ℝ u z 1) (fderiv ℝ u z I)
theorem sOO
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : ℂ → E} {z : ℂ}
    (hΓ : Qx ℝ 1 Γ (u z)) (hu : Qx ℝ 2 u z) :
    Qx ℝ 1 (kMc Γ u) z := by
  have hG := hΓ.comp z (hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
  have hdu := hu.fderiv_right (m := 1) (by norm_num)
  have hc (d : ℂ) := (fav n).contDiff.contDiffAt.comp z
    (hG.clm_apply (hdu.clm_apply (contDiffAt_const (c := d))))
  exact ((hc 1).add ((hc I).const_smul I)).const_smul (-(1 / 2 : ℝ))
theorem sOP
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : ℂ → E} {z : ℂ}
    (hu : Qx ℝ 2 u z)
    (hsym : ∀ a b : E, Γ (u z) a b = Γ (u z) b a)
    (hτ : ah8.aco Γ u (fun w => fderiv ℝ u w 1) 1 z +
      ah8.aco Γ u (fun w => fderiv ℝ u w I) I z = 0) :
    bbO (amD (cYq n) u) z =
      kMc Γ u z (amD (cYq n) u z) := by
  have hdu := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd (d : ℂ) : fderiv ℝ (fun w => fderiv ℝ u w d) z d =
      fderiv ℝ (fderiv ℝ u) z d d := by
    rw [fderiv_clm_apply hdu (differentiableAt_const d)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
  simp only [ah8.aco, hd] at hτ
  have he : fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z I I =
      -(Γ (u z) (fderiv ℝ u z 1) (fderiv ℝ u z 1) +
        Γ (u z) (fderiv ℝ u z I) (fderiv ℝ u z I)) := by
    apply eq_neg_of_add_eq_zero_left
    convert hτ using 1
    abel
  rw [sOQ _ hu, he]
  change _ = kMb _ _ _ _
  rw [amD, sOM _ _ _ (hsym _ _), map_neg,
    smul_neg, neg_smul]
end PoincareMT.q6
end
section
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.q6
variable {E F M N : Type*}
  [Qj E] [Qk ℝ E] [FiniteDimensional ℝ E]
  [Qj F] [Qk ℝ F] [FiniteDimensional ℝ F]
  [Qc M] [Qe E M]
  [MetricSpace N] [Qe F N]
theorem sQf
    (e : Qi M E) (h : Qi N F)
    (he : Qd 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source)
    (hh : Qd 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ h h.source)
    (hh' : Qd 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ h.symm h.target)
    (rho : M → ℝ) (jD : Qn 𝓘(ℝ, E) 𝓘(ℝ) ∞ rho)
    (d3J : ∀ x, rho x ∈ Icc 0 1) (hK : Qm (tsupport rho))
    (hKe : tsupport rho ⊆ e.source)
    (f : C(M, N)) (hfK : MapsTo f (tsupport rho) h.source)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ g : C(M, N),
      (∀ x, rho =ᶠ[𝓝 x] 1 → Qf 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x) ∧
      (∀ x, Qf 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x →
        Qf 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x) ∧
      g.Homotopic f ∧ ∀ x, dist (g x) (f x) < epsilon := by
  let U := e.source ∩ f ⁻¹' h.source
  have hU : IsOpen U := e.open_source.inter (h.open_source.preimage f.continuous)
  have hUe : U ⊆ e.source := inter_subset_left
  have hsupport : tsupport rho ⊆ U := fun x hx => ⟨hKe hx, hfK hx⟩
  have hfU : MapsTo f U h.source := fun _ hx => hx.2
  have jU : Qv (fun z => h (f (e.symm z))) (e '' tsupport rho) := by
    rintro z ⟨x, hx, rfl⟩
    have hfx : f (e.symm (e x)) ∈ h.source := by rw [e.left_inv (hKe hx)]; exact hfK hx
    exact ((h.continuousAt hfx).comp (f := fun z => f (e.symm z))
      (f.continuous.continuousAt.comp (f := e.symm)
        (e.continuousAt_symm (e.map_source (hKe hx))))).continuousWithinAt
  have sQg : Qm (e '' tsupport rho) :=
    hK.image_of_continuousOn (e.continuousOn.mono hKe)
  have kLR : Qm ((h ∘ f) '' tsupport rho) :=
    hK.image_of_continuousOn (h.continuousOn.comp f.continuous.continuousOn hfK)
  obtain ⟨delta, hdelta, adh⟩ := jhL h kLR
    (by rintro _ ⟨x, hx, rfl⟩; exact h.map_source (hfK hx)) hepsilon
  obtain ⟨G, hG, fD7⟩ := nU0
    sQg.isClosed jU hdelta
  have kLS (x : M) (hx : x ∈ tsupport rho) :
      dist (G (e x)) (h (f x)) < delta := by
    simpa only [e.left_inv (hKe hx)] using fD7 (e x) (mem_image_of_mem e hx)
  let displacement := M40.bB1 e h rho f G
  have g84 (t : unitInterval) (x : M) (hx : x ∈ tsupport rho) :
      h (f x) + (t : ℝ) • displacement x ∈ h.target ∧
      dist (h.symm (h (f x) + (t : ℝ) • displacement x)) (f x) < epsilon := by
    have ht : (t : ℝ) * rho x ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg t.property.1 (d3J x).1,
        (mul_le_mul_of_nonneg_right t.property.2 (d3J x).1).trans
          (by simpa using (d3J x).2)⟩
    have lZ : dist (h (f x) + (t : ℝ) • displacement x) (h (f x)) < delta := by
      have hq : h (f x) + (t : ℝ) • displacement x - h (f x) =
          ((t : ℝ) * rho x) • (G (e x) - h (f x)) := by
        dsimp [displacement, M40.bB1]
        module
      rw [dist_eq_norm, hq, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
        (by simpa only [dist_eq_norm] using kLS x hx)
    have hc := adh (h (f x)) (mem_image_of_mem (h ∘ f) hx) _ lZ
    rwa [h.left_inv (hfK hx)] at hc
  have hrange (t : unitInterval) (x : M) (hx : x ∈ U) :
      h (f x) + (t : ℝ) • displacement x ∈ h.target := by
    by_cases hxs : x ∈ tsupport rho
    · exact (g84 t x hxs).1
    · have hr0 := image_eq_zero_of_notMem_tsupport hxs
      simpa only [displacement, M40.bB1, hr0,
        zero_smul, smul_zero, add_zero] using h.map_source (hfU hx)
  have eIs (x : M) (hx : x ∈ U) : h (f x) + displacement x ∈ h.target := by
    simpa using hrange 1 x hx
  let g := M40.cre e h U rho f G
  have hg : Je g := M40.gnb e h hU hUe
    jD.continuous f.continuous hG.continuous hsupport hfU eIs
  refine ⟨⟨g, hg⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact M40.gmS e h hU hUe hG
      he hh' hsupport eIs hx
  · intro x hx
    exact M40.gmT e h hU hUe
      jD hG he hh hh' hsupport hfU eIs hx
  · exact ⟨(M40.gmU e h hU hUe rho f G
      jD.continuous hG.continuous hsupport hfU hrange).symm⟩
  · intro x
    by_cases hx : x ∈ tsupport rho
    · change dist (M40.b9c h U f displacement x) (f x) < epsilon
      rw [M40.c7K h U f displacement (hsupport hx)]
      simpa using (g84 1 x hx).2
    · have hEq := M40.enQ e h U rho f G hfU hx
      change dist (M40.cre e h U rho f G x) (f x) < epsilon
      rw [hEq.self_of_nhds, dist_self]
      exact hepsilon
end PoincareMT.q6
end
section
open Set Metric
open scoped Topology unitInterval
namespace PoincareMT.q6
theorem sQh
    {Y : Type*} [Qc Y] {n : ℕ} {y z : Y}
    (a : GenLoop (Fin n) Y y)
    (H : a.val.Homotopy (ContinuousMap.const _ z)) (p : Path y z)
    (hp : ∀ (t : unitInterval) (q : Cube.boundary (Fin n)), H (t, q.val) = p t) :
    GenLoop.Homotopic a GenLoop.const := by
  let K : (ContinuousMap.const (Fin n → unitInterval) z).Homotopy
      (GenLoop.const : GenLoop (Fin n) Y y).val :=
    { toFun := fun q => p.symm q.1
      continuous_toFun := p.symm.continuous.comp continuous_fst
      map_zero_left := fun _ => p.symm.source
      map_one_left := fun _ => p.symm.target }
  obtain ⟨J⟩ := Path.Homotopic.trans_symm p
  apply Proofs.M40.Topology.g9p
    a GenLoop.const (H.trans K) (p.trans p.symm) ?_ J
  intro t q
  rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
  split_ifs
  · exact hp _ q
  · rfl
theorem sJc
    {Y : Type*} [Qc Y] (n : ℕ) (y : Y)
    [Nontrivial (HomotopyGroup.Pi (n + 1) Y y)] :
    ∃ f : C(sphere (0 : Qa ℝ (Fin (n + 2))) 1, Y),
      ¬ f.Nullhomotopic := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (1 : HomotopyGroup.Pi (n + 1) Y y)
  obtain ⟨p, hp⟩ := Quotient.exists_rep a
  obtain ⟨q, b, _, fq, e, he, _⟩ :=
    Proofs.M02.faB
      (N := Fin (n + 1)) (ι := Fin (n + 2)) (by simp) y
  let f := e.symm p
  have hfp : f.val.comp q = p.val := (he f).symm.trans
    (congrArg Subtype.val (e.apply_symm_apply p))
  refine ⟨f.val, ?_⟩
  rintro ⟨z, ⟨H⟩⟩
  let H' : p.val.Homotopy (ContinuousMap.const _ z) :=
    (H.compContinuousMap q).cast hfp (by ext; rfl)
  let trace : Path y z :=
    { toFun := fun t => H (t, b)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := (H.apply_zero b).trans f.property
      target' := H.apply_one b }
  have htrace (t : unitInterval) (w : Cube.boundary (Fin (n + 1))) :
      H' (t, w.val) = trace t := by
    change H (t, q w.val) = H (t, b)
    rw [(fq w.val).mpr w.property]
  have aag := sQh p H' trace htrace
  apply ha
  rw [← hp, HomotopyGroup.one_def]
  exact Quotient.sound aag
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology Bundle NNReal
namespace PoincareMT.q6
variable {E F M : Type*} [Qj E] [Qk ℝ E]
  [Qj F] [Qk ℝ F]
  [Qy M] [Qe F M] [Qg 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (Qb 𝓘(ℝ, F) : M → Type _)]
  [Qq F (Qb 𝓘(ℝ, F) : M → Type _)]
  [IsRiemannianManifold 𝓘(ℝ, F) M]
theorem nRj {f : E → M} {S : Set E}
    (hS : IsOpen S) {K : ℝ≥0} (hf : LipschitzOnWith K f S)
    {z : E} (hz : z ∈ S) (v : E) :
    ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z v‖ ≤ (2 * (K : ℝ)) * ‖v‖ := by
  by_cases hd : Qh 𝓘(ℝ, E) 𝓘(ℝ, F) f z
  · let e := chartAt F (f z)
    have he : e.MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) := mdifferentiable_chart (f z)
    have hx : f z ∈ e.source := mem_chart_source F (f z)
    let n := M40.bzU e he hx
    have hn : f z ∈ n.source := by
      simpa only [n, M40.cOO] using hx
    have hns : Qd 𝓘(ℝ, F) 𝓘(ℝ, Qb 𝓘(ℝ, F) (f z)) ∞ n n.source :=
      M40.dxN e he hx contMDiffOn_chart
    obtain ⟨R, hR, _, _, zO⟩ :=
      M40.dxO e he hx
        contMDiffOn_chart contMDiffOn_chart_symm 2 (by norm_num)
    have hN : n.symm '' Metric.ball (n (f z)) R ∈ 𝓝 (f z) := by
      simpa only [n.left_inv hn] using
        n.symm.image_mem_nhds (n.map_source hn) (Metric.ball_mem_nhds _ hR)
    let U := S ∩ f ⁻¹' (n.symm '' Metric.ball (n (f z)) R)
    have hU : U ∈ 𝓝 z := inter_mem (hS.mem_nhds hz)
      (hd.continuousAt.preimage_mem_nhds hN)
    have hcomp : LipschitzOnWith (2 * K) (n ∘ f) U :=
      zO.comp (hf.mono inter_subset_left) (fun _ hu => hu.2)
    have hbound := norm_fderiv_le_of_lipschitzOn ℝ hU hcomp
    have hnd := (hns.contMDiffAt (n.open_source.mem_nhds hn)).mdifferentiableAt
      (by norm_num)
    have hchain : fderiv ℝ (n ∘ f) z v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z v := by
      have hc := M40.eID e he hx
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z v)
      rw [← mfderiv_comp_apply z hnd hd, mfderiv_eq_fderiv] at hc
      exact hc
    rw [← hchain]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
  · rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    erw [zero_apply, norm_zero]
    positivity
end PoincareMT.q6
end
end
section
open Set Function Filter
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT.q6
variable {E F N : Type*}
  [Qj E] [Qk ℝ E] [FiniteDimensional ℝ E]
  [Qc F]
  [MetricSpace N] [Qe F N]
theorem sPm (f₀ : C(E, N)) {K O : Set E}
    (hK : Qm K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ (n : ℕ) (c : Fin n → N) (rho : Fin n → E → ℝ) (margin : ℝ),
      0 < margin ∧
      (∀ i, Qo ℝ ∞ (rho i)) ∧
      (∀ i x, rho i x ∈ Icc 0 1) ∧
      (∀ i, Qm (tsupport (rho i))) ∧
      (∀ i, tsupport (rho i) ⊆ O) ∧
      (∀ x ∈ K, ∃ i, rho i =ᶠ[𝓝 x] 1) ∧
      (∀ f : E → N, (∀ x, dist (f x) (f₀ x) < margin) →
        ∀ i, MapsTo f (tsupport (rho i)) (chartAt F (c i)).source) := by
  classical
  have kMh (x : K) : ∃ rho : SmoothBumpFunction 𝓘(ℝ, E) (x : E),
      tsupport rho ⊆ O ∩ f₀ ⁻¹' (chartAt F (f₀ x)).source := by
    have hn : O ∩ f₀ ⁻¹' (chartAt F (f₀ x)).source ∈ 𝓝 (x : E) :=
      inter_mem (hO.mem_nhds (hKO x.property))
        (f₀.continuous.continuousAt.preimage_mem_nhds
          ((chartAt F (f₀ x)).open_source.mem_nhds (mem_chart_source F (f₀ x))))
    obtain ⟨rho, -, jD⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) (x : E)).mem_iff.mp hn
    exact ⟨rho, jD⟩
  choose rho jD using kMh
  let W : K → Set E := fun x => interior {y | rho x y = 1}
  have hcover : K ⊆ ⋃ x : K, W x := by
    intro x hx
    apply mem_iUnion.mpr
    exact ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (rho ⟨x, hx⟩).eventuallyEq_one⟩
  obtain ⟨A, hA⟩ := hK.elim_finite_subcover W (fun _ => isOpen_interior) hcover
  let j : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let c := fun i : Fin (Fintype.card A) => f₀ (j i).val.val
  let r := fun i : Fin (Fintype.card A) => (rho (j i).val : E → ℝ)
  have hcompact (i : Fin (Fintype.card A)) : Qm (tsupport (r i)) :=
    (rho (j i).val).hasCompactSupport
  obtain ⟨margin, aby, hvalid⟩ := Proofs.M40.eIF
    (fun i => tsupport (r i)) (fun i => (chartAt F (c i)).source) f₀ hcompact
    (fun i => (chartAt F (c i)).open_source) (fun _ => f₀.continuous.continuousOn)
    (fun i _ hx => (jD (j i).val hx).2)
  refine ⟨Fintype.card A, c, r, margin, aby,
    (fun i => (rho (j i).val).contMDiff.contDiff),
    (fun i _ => (rho (j i).val).mem_Icc), hcompact,
    (fun i _ hx => (jD (j i).val hx).1), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hyA, hy⟩ := mem_iUnion₂.mp (hA hx)
    obtain ⟨i, hi⟩ := j.surjective ⟨y, hyA⟩
    refine ⟨i, ?_⟩
    have hi' : (j i).val = y := congrArg Subtype.val hi
    change (rho (j i).val : E → ℝ) =ᶠ[𝓝 x] 1
    rw [hi']
    exact mem_interior_iff_mem_nhds.mp hy
  · intro f hf
    apply hvalid f
    intro x
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff aby).mpr (hf x)
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.q6
variable {E F N : Type*}
  [Qj E] [Qk ℝ E] [FiniteDimensional ℝ E]
  [Qj F] [Qk ℝ F] [FiniteDimensional ℝ F]
  [MetricSpace N] [Qe F N]
theorem sPo
    (h : Qi N F)
    (hh : Qd 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ h h.source)
    (hh' : Qd 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ h.symm h.target)
    (rho : E → ℝ) (jD : Qo ℝ ∞ rho)
    (d3J : ∀ x, rho x ∈ Icc 0 1) (hK : Qm (tsupport rho))
    (f : C(E, N)) (hfK : MapsTo f (tsupport rho) h.source)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ g : C(E, N),
      (∀ x, dist (g x) (f x) < epsilon) ∧
      (∀ x, x ∉ tsupport rho → g x = f x) ∧
      (∀ x, Qf 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f x →
        Qf 𝓘(ℝ, E) 𝓘(ℝ, F) 1 g x) ∧
      (∀ x, rho =ᶠ[𝓝 x] 1 → Qf 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x) := by
  let e := OpenPartialHomeomorph.refl E
  let U := f ⁻¹' h.source
  have hU : IsOpen U := h.open_source.preimage f.continuous
  have hUe : U ⊆ e.source := subset_univ _
  have hsupport : tsupport rho ⊆ U := hfK
  have hfU : MapsTo f U h.source := fun _ hx => hx
  have jU : Qv (h ∘ f) (tsupport rho) :=
    h.continuousOn.comp f.continuous.continuousOn hfK
  have himage : Qm ((h ∘ f) '' tsupport rho) := hK.image_of_continuousOn jU
  obtain ⟨delta, hdelta, adh⟩ := jhL h himage
    (by rintro _ ⟨x, hx, rfl⟩; exact h.map_source (hfK hx)) hepsilon
  obtain ⟨G, hG, fD7⟩ := nU0 (isClosed_tsupport rho)
    jU hdelta
  let displacement := M40.bB1 e h rho f G
  let q := M40.aVn rho (h ∘ f) G
  have hq (x : E) : h (f x) + displacement x = q x := by
    change h (f x) + rho x • (G x - h (f x)) =
      rho x • G x + (1 - rho x) • h (f x)
    module
  have eIH (x : E) (hx : x ∈ tsupport rho) : dist (q x) (h (f x)) < delta :=
    (M40.faA (d3J x) le_rfl).trans_lt (fD7 x hx)
  have nVd (x : E) (hx : x ∈ tsupport rho) :
      q x ∈ h.target ∧ dist (h.symm (q x)) (f x) < epsilon := by
    have hc := adh (h (f x)) (mem_image_of_mem (h ∘ f) hx) (q x) (eIH x hx)
    rwa [h.left_inv (hfK hx)] at hc
  have hrange (x : E) (hx : x ∈ U) : h (f x) + displacement x ∈ h.target := by
    by_cases hxs : x ∈ tsupport rho
    · rw [hq]
      exact (nVd x hxs).1
    · have hr0 := image_eq_zero_of_notMem_tsupport hxs
      simp only [displacement, M40.bB1, hr0, zero_smul, add_zero]
      exact h.map_source (hfU hx)
  let g := M40.cre e h U rho f G
  have hg : Je g := M40.gnb e h hU hUe
    jD.continuous f.continuous hG.continuous hsupport hfU hrange
  have hagree (x : E) (hx : x ∉ tsupport rho) : g =ᶠ[𝓝 x] f :=
    M40.enQ e h U rho f G hfU hx
  refine ⟨⟨g, hg⟩, ?_, (fun x hx => (hagree x hx).self_of_nhds), ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport rho
    · change dist (M40.cre e h U rho f G x) (f x) < epsilon
      rw [M40.gmV e h U rho f G (hsupport hx)]
      exact (nVd x hx).2
    · change dist (g x) (f x) < epsilon
      rw [(hagree x hx).self_of_nhds, dist_self]
      exact hepsilon
  · intro x hx
    change Qf 𝓘(ℝ, E) 𝓘(ℝ, F) 1 g x
    by_cases hxU : x ∈ U
    · have hhf := (((hh (f x) (hfU hxU)).contMDiffAt
        (h.open_source.mem_nhds (hfU hxU))).of_le (by simp)).comp x hx
      have bVT : Qf 𝓘(ℝ, E) 𝓘(ℝ, F) 1
          (fun y => h (f y) + displacement y) x := by
        have bK3 : Qf 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 rho x :=
          jD.contMDiff.contMDiffAt.of_le (by simp)
        have hG1 : Qf 𝓘(ℝ, E) 𝓘(ℝ, F) 1 G x :=
          hG.contMDiff.contMDiffAt.of_le (by simp)
        exact hhf.add (bK3.smul (hG1.sub hhf))
      have hi := (((hh' _ (hrange x hxU)).contMDiffAt
        (h.open_target.mem_nhds (hrange x hxU))).of_le (by simp)).comp x bVT
      apply hi.congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact M40.c7K h U f displacement hy
    · exact hx.congr_of_eventuallyEq (hagree x (fun hs => hxU (hsupport hs)))
  · intro x hx
    exact M40.gmS e h hU hUe hG
      contMDiffOn_id hh' hsupport hrange hx
end PoincareMT.q6
end
section
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.q6
variable {F M N : Type*} [Qj F] [Qk ℝ F]
  [Qc M] [Qc N]
noncomputable def fay (e : Qi N F)
    (U : Set M) (f : M → N) (V : M → F) : ℝ × M → N :=
  M40.b9c e (Prod.snd ⁻¹' U) (f ∘ Prod.snd) (fun p => p.1 • V p.2)
theorem nVa (e : Qi N F)
    (U : Set M) (f : M → N) (V : M → F) (hfU : MapsTo f U e.source) (p : M) :
    fay e U f V (0, p) = f p :=
  M40.eIE e (Prod.snd ⁻¹' U) (f ∘ Prod.snd)
    (fun q : ℝ × M => q.1 • V q.2) (fun _ hp => hfU hp) (by simp)
theorem nVb (e : Qi N F)
    (U : Set M) (f : M → N) (V : M → F) (s : ℝ) {p : M} (hp : p ∈ U) :
    fay e U f V (s, p) = e.symm (e (f p) + s • V p) :=
  M40.c7K e _ _ _ hp
theorem nVc (e : Qi N F)
    {U : Set M} (hU : IsOpen U) {f : M → N} {V : M → F}
    (hf : Qv f U) (hV : Je V) (hcompact : Ql V)
    (hsupport : tsupport V ⊆ U) (hfU : MapsTo f U e.source) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo (-ε) ε, ∀ p ∈ U, e (f p) + s • V p ∈ e.target := by
  have iJ : ∀ᶠ s : ℝ in 𝓝 0, ∀ p ∈ tsupport V, e (f p) + s • V p ∈ e.target := by
    apply hcompact.eventually_forall_of_forall_eventually
    intro p hp
    have hf' : Jb f p := hf.continuousAt (hU.mem_nhds (hsupport hp))
    have hfp : Jb (fun q : ℝ × M => f q.2) (0, p) := hf'.comp continuousAt_snd
    have jU : Jb (fun q : ℝ × M => e (f q.2)) (0, p) :=
      (e.continuousAt (hfU (hsupport hp))).comp (f := fun q : ℝ × M => f q.2) hfp
    have hc : Jb (fun q : ℝ × M => e (f q.2) + q.1 • V q.2) (0, p) :=
      jU.add
        (continuousAt_fst.smul (hV.continuousAt.comp continuousAt_snd))
    exact hc.preimage_mem_nhds (e.open_target.mem_nhds
      (by simpa using e.map_source (hfU (hsupport hp))))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp iJ
  refine ⟨ε, hε, ?_⟩
  intro s hs p hp
  by_cases hVp : p ∈ tsupport V
  · apply hball (by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hs) p hVp
  · simpa only [image_eq_zero_of_notMem_tsupport hVp, smul_zero, add_zero] using
      e.map_source (hfU hp)
variable {E H K : Type*} [Qj E] [Qk ℝ E]
  [Qc H] [Qc K] [Qe H M] [Qe K N]
  {I : Jg ℝ E H} {J : Jg ℝ F K}
theorem sPi (e : Qi N F)
    {U : Set M} (hU : IsOpen U) {f : M → N} {V : M → F}
    (hf : Qn I J ∞ f) (hV : Qn I 𝓘(ℝ, F) ∞ V)
    (he : Qd J 𝓘(ℝ, F) ∞ e e.source)
    (he' : Qd 𝓘(ℝ, F) J ∞ e.symm e.target)
    (hsupport : tsupport V ⊆ U) (hfU : MapsTo f U e.source)
    {ε : ℝ} (hrange : ∀ s ∈ Ioo (-ε) ε, ∀ p ∈ U, e (f p) + s • V p ∈ e.target) :
    Qd ((𝓘(ℝ, ℝ)).prod I) J ∞ (fay e U f V)
      (Ioo (-ε) ε ×ˢ (univ : Set M)) := by
  have hsnd : Qn ((𝓘(ℝ, ℝ)).prod I) I ∞ (Prod.snd : ℝ × M → M) := contMDiff_snd
  have hfst : Qn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M → ℝ) := contMDiff_fst
  have hbase : Qn ((𝓘(ℝ, ℝ)).prod I) J ∞ (f ∘ Prod.snd) := hf.comp hsnd
  have hdelta : Qn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, F) ∞
      (fun p : ℝ × M => p.1 • V p.2) := hfst.smul (hV.comp hsnd)
  have hsupp : tsupport (fun p : ℝ × M => p.1 • V p.2) ⊆ Prod.snd ⁻¹' U :=
    (tsupport_smul_subset_right (f := fun p : ℝ × M => p.1) (g := fun p => V p.2)).trans
      ((tsupport_comp_subset_preimage V continuous_snd).trans (preimage_mono hsupport))
  intro p hp
  by_cases hpU : p.2 ∈ U
  · have hc := ((he (f p.2) (hfU hpU)).contMDiffAt
      (e.open_source.mem_nhds (hfU hpU))).comp p (hbase p)
    exact (M40.faz e (hU.preimage continuous_snd) hpU
      (hc.add (hdelta p)) he' (hrange p.1 hp.1 p.2 hpU)).contMDiffWithinAt
  · exact ((hbase p).congr_of_eventuallyEq (M40.g9k e
      (Prod.snd ⁻¹' U) (f ∘ Prod.snd) (fun p : ℝ × M => p.1 • V p.2)
      (fun _ hq => hfU hq) (fun h => hpU (hsupp h)))).contMDiffWithinAt
end PoincareMT.q6
end
section
set_option autoImplicit true
open scoped Manifold ContDiff
namespace PoincareMT.q6
abbrev aO := @PoincareMT.aO
theorem aO.laplacian_nonneg_of_isLocalMin
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) {f : M → ℝ} {x : M}
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) (hm : IsLocalMin f x) :
    0 ≤ D.laplacian f x :=
  PoincareMT.aO.eIN D hf hm
end PoincareMT.q6
end
section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution
noncomputable section
namespace PoincareMT.q6
variable {n : ℕ}
theorem sMT
    {f : aW → Qa ℝ (Fin n)} {K U : Set aW}
    (hK : Qm K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : Jd ℝ 1 f U) :
    ∃ F : aW → Qa ℝ (Fin n),
      Qo ℝ 1 F ∧ Ql F ∧
        ∃ r : ℝ, 0 < r ∧ EqOn F f (cthickening r K) := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨oF, alb, cyv, -, fD8, eIt⟩ :=
    Poincare.Analysis.Sobolev.aOi.apg.bzR
      hK.cthickening hU hrU
  let F : aW → Qa ℝ (Fin n) := fun x => oF x • f x
  have hF : Qo ℝ 1 F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport oF
    · exact (alb.of_le (by simp)).contDiffAt.smul
        ((hf x (eIt hx)).contDiffAt (hU.mem_nhds (eIt hx)))
    · apply (contDiffAt_const (c := (0 : Qa ℝ (Fin n)))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp only [F, hy, Pi.zero_apply, zero_smul]
  refine ⟨F, hF, cyv.smul_right, r, hr, ?_⟩
  intro x hx
  simp only [F, fD8 x hx, one_smul]
theorem sMU
    {f : aW → Qa ℝ (Fin n)}
    (hf : Qo ℝ 1 f) (hc : Ql f)
    (phi : ContDiffBump (0 : aW)) (x : aW) :
    fderiv ℝ (M40.bzT volume phi f) x =
      M40.bzT volume phi (fderiv ℝ f) x := by
  have h := hc.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ)
    ((phi.continuous_normed (μ := volume)).locallyIntegrable) hf x
  exact h.fderiv
theorem sMV
    {f : aW → Qa ℝ (Fin n)}
    (hf : Qo ℝ 1 f) (hc : Ql f)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ G : aW → Qa ℝ (Fin n), Qo ℝ ∞ G ∧
      (∀ x, dist (G x) (f x) < epsilon) ∧
      ∀ x, dist (fderiv ℝ G x) (fderiv ℝ f x) < epsilon := by
  obtain ⟨r0, hr0, h0⟩ := M40.fah
    (μ := volume) (hc.uniformContinuous_of_continuous hf.continuous) hepsilon
  obtain ⟨r1, hr1, h1⟩ := M40.fah
    (μ := volume) ((hc.fderiv ℝ).uniformContinuous_of_continuous
      (hf.continuous_fderiv (by simp))) hepsilon
  let r : ℝ := min r0 r1 / 2
  have hr : 0 < r := half_pos (lt_min hr0 hr1)
  let phi : ContDiffBump (0 : aW) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hr0' : phi.rOut ≤ r0 :=
    (half_lt_self (lt_min hr0 hr1)).le.trans (min_le_left _ _)
  have hr1' : phi.rOut ≤ r1 :=
    (half_lt_self (lt_min hr0 hr1)).le.trans (min_le_right _ _)
  refine ⟨M40.bzT volume phi f,
    M40.gmW phi hf.continuous.locallyIntegrable,
    h0 phi hr0', ?_⟩
  intro x
  rw [sMU hf hc]
  exact h1 phi hr1' x
theorem sMW
    {f : aW → Qa ℝ (Fin n)} {K U : Set aW}
    (hK : Qm K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : Jd ℝ 1 f U) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ G : aW → Qa ℝ (Fin n), Qo ℝ ∞ G ∧
      ∀ x ∈ K, dist (G x) (f x) < epsilon ∧
        dist (fderiv ℝ G x) (fderiv ℝ f x) < epsilon := by
  obtain ⟨F, hF, hFc, r, hr, hEq⟩ := sMT hK hU hKU hf
  obtain ⟨G, hG, hG0, hG1⟩ := sMV hF hFc hepsilon
  refine ⟨G, hG, ?_⟩
  intro x hx
  have iJ : F =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hr K hx)] with y hy
    exact hEq (thickening_subset_cthickening _ _ hy)
  rw [← iJ.self_of_nhds, ← iJ.fderiv_eq]
  exact ⟨hG0 x, hG1 x⟩
theorem sMM
    {f : aW → Qa ℝ (Fin n)} {K U : Set aW}
    (hK : Qm K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : Jd ℝ 1 f U)
    (dQ : aW × (Qa ℝ (Fin n) ×
      (aW →L[ℝ] Qa ℝ (Fin n))) → ℝ)
    (aaV : ∀ x ∈ K, Jb dQ (x, f x, fderiv ℝ f x))
    {epsilon eta : ℝ} (hepsilon : 0 < epsilon) (jh : 0 < eta) :
    ∃ G : aW → Qa ℝ (Fin n), Qo ℝ ∞ G ∧
      (∀ x ∈ K, dist (G x) (f x) < epsilon) ∧
      ∀ x ∈ K, dist (dQ (x, G x, fderiv ℝ G x))
        (dQ (x, f x, fderiv ℝ f x)) < eta := by
  let j := fun x => (x, f x, fderiv ℝ f x)
  have hj : Qv j K := by
    apply continuousOn_id.prodMk
    apply (hf.continuousOn.mono hKU).prodMk
    intro x hx
    exact (((hf x (hKU hx)).contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_fderiv
      (by simp)).continuousWithinAt
  have hcompact : Qm (j '' K) := hK.image_of_continuousOn hj
  have hu := hcompact.uniformContinuousAt_of_continuousAt dQ
    (by rintro _ ⟨x, hx, rfl⟩; exact aaV x hx) (dist_mem_uniformity jh)
  obtain ⟨delta, hdelta, adh⟩ := mem_uniformity_dist.mp hu
  obtain ⟨G, hG, lZ⟩ := sMW hK hU hKU hf
    (lt_min hepsilon hdelta)
  refine ⟨G, hG, fun x hx => (lZ x hx).1.trans_le (min_le_left _ _), ?_⟩
  intro x hx
  have hd : dist (j x) (x, G x, fderiv ℝ G x) < delta := by
    simp only [j, Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hdelta, by
      rw [dist_comm]
      exact (lZ x hx).1.trans_le (min_le_right _ _), by
      rw [dist_comm]
      exact (lZ x hx).2.trans_le (min_le_right _ _)⟩
  have hh : dist (dQ (j x)) (dQ (x, G x, fderiv ℝ G x)) < eta :=
    adh hd (mem_image_of_mem j hx)
  simpa only [j, dist_comm] using hh
end PoincareMT.q6
end
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M] [Qp M] [Qs M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [T3Space M]
structure sEI where
  data : aPs (M := M)
  sEJ : b4s data.connection 0
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
open aO
theorem g75 [Qg (𝓡 3) ∞ M] (x : M) :
    Module.finrank ℝ (Qb (𝓡 3) x) = 3 := by
  change Module.finrank ℝ (Qa ℝ (Fin 3)) = 3
  simp
variable [Qg (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem sER (D : aO g) (x : M)
    (u w z : Qb (𝓡 3) x) : D.jW x u u w z = 0 := by
  have h := D.sES x u u z
  have hneg : D.jW x u u w z = -D.jW x u u w z := by
    unfold jW
    conv_lhs => rw [h]
    simp
  linarith
theorem sET (x : M) :
    ∃ u v : Qb (𝓡 3) x, afl g x u v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let i : Fin (Module.finrank ℝ (Qb (𝓡 3) x)) :=
    ⟨0, by rw [g75]; decide⟩
  let j : Fin (Module.finrank ℝ (Qb (𝓡 3) x)) :=
    ⟨1, by rw [g75]; decide⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    norm_num [i, j] at this
  refine ⟨b i, b j, ?_, ?_, ?_⟩
  · exact b.inner_eq_ite i i |>.trans (if_pos rfl)
  · exact b.inner_eq_ite j j |>.trans (if_pos rfl)
  · exact b.inner_eq_ite i j |>.trans (if_neg hij)
theorem jgn (D : aO g) (x : M) (k : ℝ)
    (hk : ∀ u v : Qb (𝓡 3) x, afl g x u v →
      k ≤ D.jW x u v u v) :
    6 * k ≤ D.aF x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hterm (i j : Fin (Module.finrank ℝ (Qb (𝓡 3) x))) :
      k - (if i = j then k else 0) ≤ D.jW x (b i) (b j) (b i) (b j) := by
    by_cases hij : i = j
    · subst j
      simp [sER]
    · rw [if_neg hij, sub_zero]
      apply hk
      exact ⟨b.inner_eq_ite i i |>.trans (if_pos rfl),
        b.inner_eq_ite j j |>.trans (if_pos rfl),
        b.inner_eq_ite i j |>.trans (if_neg hij)⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm i j))
  have hleft :
      (∑ i : Fin (Module.finrank ℝ (Qb (𝓡 3) x)),
        ∑ j : Fin (Module.finrank ℝ (Qb (𝓡 3) x)),
          (k - if i = j then k else 0)) = 6 * k := by
    simp [Finset.sum_sub_distrib, g75]
    ring
  rw [hleft] at hsum
  exact hsum
theorem sEU (D : aO g)
    (hsec : ∀ x u v, afl g x u v →
      (-1 : ℝ) ≤ D.jW x u v u v) :
    b4s D 0 := by
  have hbdd (x : M) : BddBelow {k : ℝ | ∃ u v : Qb (𝓡 3) x,
      afl g x u v ∧ k = D.jW x u v u v} := by
    refine ⟨-1, ?_⟩
    rintro k ⟨u, v, huv, rfl⟩
    exact hsec x u v huv
  have asM (x : M) : -1 ≤ D.a1j x := by
    apply le_csInf
    · obtain ⟨u, v, huv⟩ := sET (g := g) x
      exact ⟨D.jW x u v u v, u, v, huv, rfl⟩
    · rintro k ⟨u, v, huv, rfl⟩
      exact hsec x u v huv
  have hscalar (x : M) : 6 * D.a1j x ≤ D.aF x := by
    apply jgn
    intro u v huv
    exact csInf_le (hbdd x) ⟨u, v, huv, rfl⟩
  refine ⟨le_rfl, ?_, ?_⟩
  · intro x
    have := jgn D x (-1) (hsec x)
    norm_num at this ⊢
    exact this
  · intro x hx
    have hX : D.agn x ≤ 1 := by
      dsimp [agn]
      exact max_le (by linarith [asM x]) zero_le_one
    have hlog : Real.log (D.agn x) ≤ 0 :=
      Real.log_nonpos hx.le hX
    have hdef : -D.agn x ≤ D.a1j x := by
      have := le_max_left (-D.a1j x) (0 : ℝ)
      change -D.agn x ≤ D.a1j x
      dsimp [agn]
      linarith
    have hmul := mul_nonpos_of_nonneg_of_nonpos hx.le hlog
    norm_num only [add_zero, Real.log_one] at *
    nlinarith [hscalar x]
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
open Bundle Module
namespace PoincareMT
def eHT
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [Qj E] [Qk 𝕜 E]
    {H : Type*} [Qc H] {I : Jg 𝕜 E H}
    {M : Type*} [Qc M] [Qe H M]
    {F : Type*} [Qj F] [Qk 𝕜 F]
    {V : M → Type*} [Qc (TotalSpace F V)]
    [(x : M) → AddCommGroup (V x)] [(x : M) → Module 𝕜 (V x)]
    [(x : M) → Qc (V x)] [FiberBundle F V]
    {A : Type*} [AddCommGroup A] [Module 𝕜 A]
    (Φ : (∀ x : M, V x) → A) (x : M) : Prop :=
  (∀ {U : Set M}, IsOpen U → x ∈ U →
    ∀ {σ τ : ∀ x : M, V x},
    Qd I (I.prod 𝓘(𝕜, F)) ∞ (T% σ) U →
    Qd I (I.prod 𝓘(𝕜, F)) ∞ (T% τ) U →
    (∀ y ∈ U, σ y = τ y) → Φ σ = Φ τ) ∧
  (∀ {U : Set M}, IsOpen U → x ∈ U →
    ∀ {f : M → 𝕜} {σ : ∀ x : M, V x},
    Qd I 𝓘(𝕜, 𝕜) ∞ f U →
    Qd I (I.prod 𝓘(𝕜, F)) ∞ (T% σ) U → Φ (f • σ) = f x • Φ σ) ∧
  (∀ {U : Set M}, IsOpen U → x ∈ U →
    ∀ {σ τ : ∀ x : M, V x},
    Qd I (I.prod 𝓘(𝕜, F)) ∞ (T% σ) U →
    Qd I (I.prod 𝓘(𝕜, F)) ∞ (T% τ) U → Φ (σ + τ) = Φ σ + Φ τ)
namespace eHT
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [Qj E] [Qk 𝕜 E]
    {H : Type*} [Qc H] {I : Jg 𝕜 E H}
    {M : Type*} [Qc M] [Qe H M]
    {F : Type*} [Qj F] [Qk 𝕜 F]
    {V : M → Type*} [Qc (TotalSpace F V)]
    [(x : M) → AddCommGroup (V x)] [(x : M) → Module 𝕜 (V x)]
    [(x : M) → Qc (V x)] [FiberBundle F V]
    {A : Type*} [AddCommGroup A] [Module 𝕜 A]
    {Φ : (∀ x : M, V x) → A} {x : M}
theorem pointwise
    [VectorBundle 𝕜 F V] [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    [ContMDiffVectorBundle 1 F V I] [ContMDiffVectorBundle ∞ F V I]
    (hΦ : eHT (I := I) (F := F) Φ x)
    {U : Set M} (hU : IsOpen U) (hx : x ∈ U)
    {σ σ' : ∀ x : M, V x}
    (hσ : Qd I (I.prod 𝓘(𝕜, F)) ∞ (T% σ) U)
    (hσ' : Qd I (I.prod 𝓘(𝕜, F)) ∞ (T% σ') U)
    (hσσ' : σ x = σ' x) : Φ σ = Φ σ' := by
  let e := trivializationAt F V x
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V x
  let W := U ∩ e.baseSet
  have hW : IsOpen W := hU.inter e.open_baseSet
  have hxW : x ∈ W := ⟨hx, hxe⟩
  let b := Module.Basis.ofVectorSpace 𝕜 F
  let s := e.localFrame b
  let c := e.localFrameCoeff I b
  have hs (i) : Qd I (I.prod 𝓘(𝕜, F)) ∞ (T% (s i)) W := by
    exact (e.contMDiffOn_localFrame_baseSet ∞ b i).mono Set.inter_subset_right
  have hc {τ : ∀ x : M, V x}
      (hτ : Qd I (I.prod 𝓘(𝕜, F)) ∞ (T% τ) U) (i) :
      Qd I 𝓘(𝕜, 𝕜) ∞ (LinearMap.piApply (c i) τ) W := by
    exact contMDiffOn_localFrameCoeff b hW Set.inter_subset_right
      (hτ.mono Set.inter_subset_left) i
  let expand (τ : ∀ x : M, V x) : ∀ x : M, V x :=
    fun y ↦ ∑ i, (c i y) (τ y) • s i y
  have heq {τ : ∀ x : M, V x}
      (hτ : Qd I (I.prod 𝓘(𝕜, F)) ∞ (T% τ) U) : Φ τ = Φ (expand τ) := by
    apply hΦ.1 hW hxW
    · exact hτ.mono Set.inter_subset_left
    · simpa [expand] using (ContMDiffOn.sum_section
        (fun i _ ↦ (hc hτ i).smul_section (hs i)))
    · intro y hy
      exact e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := τ) hy.2
  have hsum {τ : ∀ x : M, V x}
      (hτ : Qd I (I.prod 𝓘(𝕜, F)) ∞ (T% τ) U) :
      Φ (expand τ) = ∑ i, Φ ((LinearMap.piApply (c i) τ) • (s i)) := by
    classical
    let hterm : ∀ i : Module.Basis.ofVectorSpaceIndex 𝕜 F,
        Qd I (I.prod 𝓘(𝕜, F)) ∞
          (T% ((LinearMap.piApply (c i) τ) • (s i))) W :=
      fun i ↦ (hc hτ i).smul_section (hs i)
    have hzero : Φ (fun y : M ↦ (0 : V y)) = 0 := by
      have hz := hΦ.2.1 hW hxW (f := fun _ : M ↦ (0 : 𝕜))
        contMDiffOn_const (contMDiffOn_zeroSection 𝕜 V)
      have kJp : (fun _ : M ↦ (0 : 𝕜)) • (fun y : M ↦ (0 : V y)) =
          (fun y : M ↦ (0 : V y)) := by
        funext y
        exact zero_smul 𝕜 (0 : V y)
      rw [kJp] at hz
      simpa only [zero_smul] using hz
    have hsum' : ∀ (t : Finset (Module.Basis.ofVectorSpaceIndex 𝕜 F)),
        Φ (fun y ↦ ∑ i ∈ t, ((LinearMap.piApply (c i) τ) • (s i)) y) =
          ∑ i ∈ t, Φ ((LinearMap.piApply (c i) τ) • (s i)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using hzero
      | @insert i t hi ih =>
          simp only [Finset.sum_insert hi, ← ih]
          exact hΦ.2.2 hW hxW (hterm i)
            (ContMDiffOn.sum_section (s := t) (fun j _ ↦ hterm j))
    simpa [expand] using hsum' (Finset.univ : Finset (Module.Basis.ofVectorSpaceIndex 𝕜 F))
  rw [heq hσ, heq hσ', hsum hσ, hsum hσ']
  congr 1
  funext i
  have hci : (c i x) (σ x) = (c i x) (σ' x) := by rw [hσσ']
  calc
    Φ ((LinearMap.piApply (c i) σ) • (s i)) =
        (c i x) (σ x) • Φ (s i) := hΦ.2.1 hW hxW (hc hσ i) (hs i)
    _ = (c i x) (σ' x) • Φ (s i) := by rw [hci]
    _ = Φ ((LinearMap.piApply (c i) σ') • (s i)) :=
      (hΦ.2.1 hW hxW (hc hσ' i) (hs i)).symm
end eHT
open Filter
namespace aO
open scoped Manifold ContDiff Bundle
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
abbrev Vec (n : ℕ) (M : Type u) [Qc M]
    [Qe (Qa ℝ (Fin n)) M] :=
  (x : M) → Qb (𝓡 n) x
abbrev bHK {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (U : Set M) (X : Vec n M) :=
  Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U
private theorem sEY (D : aO g) {U : Set M} (hU : IsOpen U)
    {x : M} (hx : x ∈ U) {Y Z : Vec n M}
    (hY : bHK U Y) (hZ : bHK U Z) :
    eHT (I := 𝓡 n) (F := Qa ℝ (Fin n))
      (fun X ↦ D.abO X Y Z x) x := by
  refine ⟨?_, ?_, ?_⟩
  · intro V hV hxV X X' hX hX' hXX'
    let S := V ∩ U
    have hS : IsOpen S := hV.inter hU
    have hxS : x ∈ S := ⟨hxV, hx⟩
    exact D.kJq hS X X' Y Y Z Z
      (hX.mono Set.inter_subset_left) (hX'.mono Set.inter_subset_left)
      (hY.mono Set.inter_subset_right) (hY.mono Set.inter_subset_right)
      (hZ.mono Set.inter_subset_right) (hZ.mono Set.inter_subset_right)
      (fun y hy ↦ hXX' y hy.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hxS
  · intro V hV hxV f X hf hX
    let S := V ∩ U
    have hS : IsOpen S := hV.inter hU
    exact D.dMv hS f X Y Z
      (hf.mono Set.inter_subset_left) (hX.mono Set.inter_subset_left)
      (hY.mono Set.inter_subset_right) (hZ.mono Set.inter_subset_right)
      ⟨hxV, hx⟩
  · intro V hV hxV X X' hX hX'
    let S := V ∩ U
    have hS : IsOpen S := hV.inter hU
    exact D.d29 hS X X' Y Z
      (hX.mono Set.inter_subset_left) (hX'.mono Set.inter_subset_left)
      (hY.mono Set.inter_subset_right) (hZ.mono Set.inter_subset_right)
      ⟨hxV, hx⟩
private theorem sEZ (D : aO g) {U : Set M} (hU : IsOpen U)
    {x : M} (hx : x ∈ U) {X Z : Vec n M}
    (hX : bHK U X) (hZ : bHK U Z) :
    eHT (I := 𝓡 n) (F := Qa ℝ (Fin n))
      (fun Y ↦ D.abO X Y Z x) x := by
  refine ⟨?_, ?_, ?_⟩
  · intro V hV hxV Y Y' hY hY' fDw
    let S := V ∩ U
    have hS : IsOpen S := hV.inter hU
    have hxS : x ∈ S := ⟨hxV, hx⟩
    exact D.kJq hS X X Y Y' Z Z
      (hX.mono Set.inter_subset_right) (hX.mono Set.inter_subset_right)
      (hY.mono Set.inter_subset_left) (hY'.mono Set.inter_subset_left)
      (hZ.mono Set.inter_subset_right) (hZ.mono Set.inter_subset_right)
      (fun _ _ ↦ rfl) (fun y hy ↦ fDw y hy.1) (fun _ _ ↦ rfl) hxS
  · intro V hV hxV f Y hf hY
    let S := V ∩ U
    have hS : IsOpen S := hV.inter hU
    exact D.kJr hS f X Y Z
      (hf.mono Set.inter_subset_left) (hX.mono Set.inter_subset_right)
      (hY.mono Set.inter_subset_left) (hZ.mono Set.inter_subset_right)
      ⟨hxV, hx⟩
  · intro V hV hxV Y Y' hY hY'
    let S := V ∩ U
    have hS : IsOpen S := hV.inter hU
    exact D.kJs hS X Y Y' Z
      (hX.mono Set.inter_subset_right) (hY.mono Set.inter_subset_left)
      (hY'.mono Set.inter_subset_left) (hZ.mono Set.inter_subset_right)
      ⟨hxV, hx⟩
private theorem sE0 (D : aO g) {U : Set M} (hU : IsOpen U)
    {x : M} (hx : x ∈ U) {X Y : Vec n M}
    (hX : bHK U X) (hY : bHK U Y) :
    eHT (I := 𝓡 n) (F := Qa ℝ (Fin n))
      (fun Z ↦ D.abO X Y Z x) x := by
  refine ⟨?_, ?_, ?_⟩
  · intro V hV hxV Z Z' hZ hZ' dMD
    let S := V ∩ U
    have hS : IsOpen S := hV.inter hU
    have hxS : x ∈ S := ⟨hxV, hx⟩
    exact D.kJq hS X X Y Y Z Z'
      (hX.mono Set.inter_subset_right) (hX.mono Set.inter_subset_right)
      (hY.mono Set.inter_subset_right) (hY.mono Set.inter_subset_right)
      (hZ.mono Set.inter_subset_left) (hZ'.mono Set.inter_subset_left)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun y hy ↦ dMD y hy.1) hxS
  · intro V hV hxV f Z hf hZ
    let S := V ∩ U
    have hS : IsOpen S := hV.inter hU
    exact D.glW hS f X Y Z
      (hf.mono Set.inter_subset_left) (hX.mono Set.inter_subset_right)
      (hY.mono Set.inter_subset_right) (hZ.mono Set.inter_subset_left)
      ⟨hxV, hx⟩
  · intro V hV hxV Z Z' hZ hZ'
    let S := V ∩ U
    have hS : IsOpen S := hV.inter hU
    exact D.g77 hS X Y Z Z'
      (hX.mono Set.inter_subset_right) (hY.mono Set.inter_subset_right)
      (hZ.mono Set.inter_subset_left) (hZ'.mono Set.inter_subset_left)
      ⟨hxV, hx⟩
theorem kJt
    (D : aO g) {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (X X' Y Z : Vec n M) (hX : bHK U X) (hX' : bHK U X')
    (hY : bHK U Y) (hZ : bHK U Z) (hXX' : X x = X' x) :
    D.abO X Y Z x = D.abO X' Y Z x :=
  eHT.pointwise (sEY D hU hx hY hZ) hU hx hX hX' hXX'
theorem kJu
    (D : aO g) {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (X Y Y' Z : Vec n M) (hX : bHK U X) (hY : bHK U Y) (hY' : bHK U Y')
    (hZ : bHK U Z) (fDw : Y x = Y' x) :
    D.abO X Y Z x = D.abO X Y' Z x :=
  eHT.pointwise (sEZ D hU hx hX hZ) hU hx hY hY' fDw
theorem kJv
    (D : aO g) {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (X Y Z Z' : Vec n M) (hX : bHK U X) (hY : bHK U Y)
    (hZ : bHK U Z) (hZ' : bHK U Z') (dMD : Z x = Z' x) :
    D.abO X Y Z x = D.abO X Y Z' x :=
  eHT.pointwise (sE0 D hU hx hX hY) hU hx hZ hZ' dMD
theorem sE1
    (D : aO g) {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (X X' Y Y' Z Z' : Vec n M)
    (hX : bHK U X) (hX' : bHK U X')
    (hY : bHK U Y) (hY' : bHK U Y')
    (hZ : bHK U Z) (hZ' : bHK U Z')
    (hXX' : X x = X' x) (fDw : Y x = Y' x) (dMD : Z x = Z' x) :
    D.abO X Y Z x = D.abO X' Y' Z' x := by
  calc
    _ = D.abO X' Y Z x :=
      D.kJt hU hx X X' Y Z hX hX' hY hZ hXX'
    _ = D.abO X' Y' Z x :=
      D.kJu hU hx X' Y Y' Z hX' hY hY' hZ fDw
    _ = D.abO X' Y' Z' x :=
      D.kJv hU hx X' Y' Z Z' hX' hY' hZ hZ' dMD
theorem avC (x : M) (v : Qb (𝓡 n) x) :
    bHK (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) x).baseSet
      (FiberBundle.extend (Qa ℝ (Fin n)) v) := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  suffices Qd (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin n)) ∞
      (fun y ↦ (e ⟨y, FiberBundle.extend (Qa ℝ (Fin n)) v y⟩).2)
      e.baseSet by
    intro y hy
    rw [e.contMDiffWithinAt_section _ hy]
    exact this y hy
  let w := (e ⟨x, v⟩).2
  have hw : Qd (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin n)) ∞
      (fun _ : M ↦ w) e.baseSet := contMDiffOn_const
  exact hw.congr (fun y hy ↦ by
    simpa [FiberBundle.extend, e, w] using
      (e.continuousLinearEquivAt ℝ y hy).apply_symm_apply ((e ⟨x, v⟩).2))
theorem bOc
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (X Y Z : Vec n M) (hX : bHK U X) (hY : bHK U Y) (hZ : bHK U Z)
    {x : M} (hx : x ∈ U) :
    D.abO X Y Z x = D.curvature x (X x) (Y x) (Z x) := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  let S := U ∩ e.baseSet
  have hS : IsOpen S := hU.inter e.open_baseSet
  have hxS : x ∈ S := ⟨hx, FiberBundle.mem_baseSet_trivializationAt _ _ x⟩
  exact D.sE1 hS hxS X
    (FiberBundle.extend (Qa ℝ (Fin n)) (X x)) Y
    (FiberBundle.extend (Qa ℝ (Fin n)) (Y x)) Z
    (FiberBundle.extend (Qa ℝ (Fin n)) (Z x))
    (hX.mono Set.inter_subset_left)
    ((avC x (X x)).mono Set.inter_subset_right)
    (hY.mono Set.inter_subset_left)
    ((avC x (Y x)).mono Set.inter_subset_right)
    (hZ.mono Set.inter_subset_left)
    ((avC x (Z x)).mono Set.inter_subset_right)
    (by simp) (by simp) (by simp)
theorem ene (D : aO g) (x : M) :
    ∃ A : Qt ℝ (fun _ : Fin 4 ↦ Qb (𝓡 n) x) ℝ,
      ∀ v, D.wX x v = A v := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  let U := e.baseSet
  have hU : IsOpen U := e.open_baseSet
  have hx : x ∈ U := FiberBundle.mem_baseSet_trivializationAt _ _ x
  let ext (v : Qb (𝓡 n) x) : Vec n M :=
    FiberBundle.extend (Qa ℝ (Fin n)) v
  have hext (v : Qb (𝓡 n) x) : bHK U (ext v) := by
    exact avC x v
  let F : (Fin 4 → Qb (𝓡 n) x) → ℝ := fun v ↦
    D.jW x (v 0) (v 1) (v 2) (v 3)
  let A : Qt ℝ (fun _ : Fin 4 ↦ Qb (𝓡 n) x) ℝ :=
    MultilinearMap.mk' F (by
      intro m i a b
      fin_cases i
      · have h := D.kJt hU hx
          (ext (a + b)) (ext a + ext b) (ext (m 1)) (ext (m 3))
          (hext _) ((hext a).add_section (hext b)) (hext _) (hext _)
          (by simp [ext])
        simp only [Fin.isValue, Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero,
          not_false_eq_true, Function.update_of_ne, Fin.reduceEq, F]
        unfold jW curvature
        rw [h, D.d29 hU (ext a) (ext b)
          (ext (m 1)) (ext (m 3)) (hext _) (hext _) (hext _) (hext _) hx]
        simp [ext, add_apply, map_add]
      · have h := D.kJu hU hx
          (ext (m 0)) (ext (a + b)) (ext a + ext b) (ext (m 3))
          (hext _) (hext _) ((hext a).add_section (hext b)) (hext _)
          (by simp [ext])
        simp only [Fin.isValue, Fin.mk_one, ne_eq, zero_ne_one, not_false_eq_true,
          Function.update_of_ne, Function.update_self, Fin.reduceEq, F]
        unfold jW curvature
        rw [h, D.kJs hU (ext (m 0)) (ext a) (ext b)
          (ext (m 3)) (hext _) (hext _) (hext _) (hext _) hx]
        simp [ext, add_apply, map_add]
      · simp only [Fin.isValue, Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, F]
        unfold jW curvature
        simp only [map_add]
      · have h := D.kJv hU hx
          (ext (m 0)) (ext (m 1)) (ext (a + b)) (ext a + ext b)
          (hext _) (hext _) (hext _) ((hext a).add_section (hext b))
          (by simp [ext])
        simp only [Fin.isValue, Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, F]
        unfold jW curvature
        rw [h, D.g77 hU (ext (m 0)) (ext (m 1))
          (ext a) (ext b) (hext _) (hext _) (hext _) (hext _) hx]
        simp [ext, add_apply, map_add])
      (by
        intro m i c a
        fin_cases i
        · have h := D.kJt hU hx
            (ext (c • a)) ((fun _ : M ↦ c) • ext a) (ext (m 1)) (ext (m 3))
            (hext _) (contMDiffOn_const.smul_section (hext a)) (hext _) (hext _)
            (by simp [ext])
          simp only [Fin.isValue, Fin.zero_eta, Function.update_self, ne_eq, one_ne_zero,
            not_false_eq_true, Function.update_of_ne, Fin.reduceEq, smul_eq_mul, F]
          unfold jW curvature
          rw [h, D.dMv hU (fun _ : M ↦ c) (ext a)
            (ext (m 1)) (ext (m 3)) contMDiffOn_const (hext _) (hext _) (hext _) hx]
          simp [ext, map_smul]
        · have h := D.kJu hU hx
            (ext (m 0)) (ext (c • a)) ((fun _ : M ↦ c) • ext a) (ext (m 3))
            (hext _) (hext _) (contMDiffOn_const.smul_section (hext a)) (hext _)
            (by simp [ext])
          simp only [Fin.isValue, Fin.mk_one, ne_eq, zero_ne_one, not_false_eq_true,
            Function.update_of_ne, Function.update_self, Fin.reduceEq, smul_eq_mul, F]
          unfold jW curvature
          rw [h, D.kJr hU (fun _ : M ↦ c) (ext (m 0))
            (ext a) (ext (m 3)) contMDiffOn_const (hext _) (hext _) (hext _) hx]
          simp [ext, map_smul]
        · simp only [Fin.isValue, Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true,
            Function.update_of_ne, Function.update_self, smul_eq_mul, F]
          unfold jW curvature
          simp [smul_eq_mul]
        · have h := D.kJv hU hx
            (ext (m 0)) (ext (m 1)) (ext (c • a)) ((fun _ : M ↦ c) • ext a)
            (hext _) (hext _) (hext (c • a))
            (contMDiffOn_const.smul_section (hext a))
            (by simp [ext])
          simp only [Fin.isValue, Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true,
            Function.update_of_ne, Function.update_self, smul_eq_mul, F]
          unfold jW curvature
          rw [h, D.glW hU (fun _ : M ↦ c) (ext (m 0))
            (ext (m 1)) (ext a) contMDiffOn_const (hext _) (hext _) (hext _) hx]
          simp [ext, map_smul])
  refine ⟨A, ?_⟩
  intro v
  rfl
theorem sEW (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (X : Fin 4 → Vec n M)
    (hX : ∀ i, bHK U (X i)) :
    Qd (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun x ↦ D.wX x (fun i ↦ X i x)) U := by
  have h := D.sE2 hU (X 0) (X 1) (X 3) (X 2)
    (hX 0) (hX 1) (hX 3) (hX 2)
  apply h.congr
  intro x hx
  rw [D.bOc hU (X 0) (X 1) (X 3)
    (hX 0) (hX 1) (hX 3) hx]
  rfl
end aO
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter VectorField Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem kNy
    (v p : Qa ℝ (Fin n)) :
    Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y => TotalSpace.mk' (Qa ℝ (Fin n)) y
        (E := Qb (𝓡 n)) v) p := by
  rw [contMDiffAt_totalSpace]
  exact ⟨contMDiffAt_id, by simpa using
    (contMDiffAt_const       (I := 𝓡 n) (I' := 𝓡 n) (c := v))⟩
private theorem kNz
    (e : Qi M (Qa ℝ (Fin n)))
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {x : M} (hx : x ∈ e.source) (v : Qa ℝ (Fin n)) :
    Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (T% (mpullback (𝓡 n) (𝓡 n) e (fun _ => v))) x := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  exact (kNy v (e x)).mpullback_vectorField_preimage
    (he.contMDiffAt (e.open_source.mem_nhds hx)) ⟨hD.mfderiv hx, rfl⟩ (by simp)
private theorem sUX
    (e : Qi M (Qa ℝ (Fin n)))
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    {x : M} (hx : x ∈ e.source) (v w : Qa ℝ (Fin n)) :
    mlieBracket (𝓡 n)
      (mpullback (𝓡 n) (𝓡 n) e (fun _ => v))
      (mpullback (𝓡 n) (𝓡 n) e (fun _ => w)) x = 0 := by
  let : Qg (𝓡 n) (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qg (𝓡 n) 2 M)
  have hb := mpullback_mlieBracket
    ((kNy v (e x)).mdifferentiableAt (by simp))
    ((kNy w (e x)).mdifferentiableAt (by simp))
    (he.contMDiffAt (e.open_source.mem_nhds hx))
    (by simp only [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  rw [← hb]
  have hzero : mlieBracket (𝓡 n)
      (fun _ : Qa ℝ (Fin n) => v) (fun _ => w) = 0 := by
    funext p
    simp only [mlieBracket, mlieBracketWithin_eq_lieBracketWithin,
      lieBracketWithin, fderivWithin_univ, fderiv_const_apply]
    simp +instances
  rw [hzero]
  simp [mpullback]
def g92 (g : RiemannianMetric n M)
    (V : (x : M) → Qb (𝓡 n) x)
    (e : Qi M (Qa ℝ (Fin n)))
    (z : Qa ℝ (Fin n)) : Qa ℝ (Fin n) →L[ℝ] ℝ :=
  (g.inner (e.symm z) (V (e.symm z))).comp
    (mfderiv (𝓡 n) (𝓡 n) e (e.symm z)).inverse
private theorem sUY
    (g : RiemannianMetric n M) (V : (x : M) → Qb (𝓡 n) x)
    (e : Qi M (Qa ℝ (Fin n)))
    (z v : Qa ℝ (Fin n)) :
    g92 g V e z v =
      g.inner (e.symm z) (V (e.symm z))
        (mpullback (𝓡 n) (𝓡 n) e (fun _ => v) (e.symm z)) := rfl
theorem nXc
    (g : RiemannianMetric n M) {V : (x : M) → Qb (𝓡 n) x}
    (hV : Qn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (e : Qi M (Qa ℝ (Fin n)))
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target) :
    Jd ℝ ∞ (g92 g V e) e.target := by
  rw [contDiffOn_clm_apply]
  intro v z hz
  have hX := kNz e he hei (e.map_target hz) v
  have hi := ((g.contMDiff (e.symm z)).clm_bundle_apply (hV _)).clm_bundle_apply hX
  have hscalar := (contMDiffAt_totalSpace.mp hi).2
  have h := hscalar.comp z (hei.contMDiffAt (e.open_target.mem_nhds hz))
  exact (contMDiffAt_iff_contDiffAt.mp h).contDiffWithinAt
omit [Qg (𝓡 n) ∞ M] in
private theorem sUZ
    (e : Qi M (Qa ℝ (Fin n)))
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {z : Qa ℝ (Fin n)} (hz : z ∈ e.target) {f : M → ℝ}
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) f (e.symm z))
    (v : Qa ℝ (Fin n)) :
    fderiv ℝ (f ∘ e.symm) z v =
      mvfderiv (𝓡 n) f (e.symm z)
        (mpullback (𝓡 n) (𝓡 n) e (fun _ => v) (e.symm z)) := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hinv : (mfderiv (𝓡 n) (𝓡 n) e (e.symm z)).IsInvertible :=
    ⟨hD.mfderiv (e.map_target hz), rfl⟩
  have aaL : mpullback (𝓡 n) (𝓡 n) e (fun _ => v) (e.symm z) =
      mfderiv (𝓡 n) (𝓡 n) e.symm z v := by
    apply hD.mfderiv_injective (e.map_target hz)
    simp only [mpullback, hinv.self_apply_inverse]
    exact (congrArg (fun L => L v) (hD.comp_symm_deriv hz)).symm
  rw [aaL]
  have h := congrArg (fun L => L v) (mvfderiv_comp z hf
    ((hei.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)))
  simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at h
  exact h
theorem sU0 (D : aO g)
    {V : (x : M) → Qb (𝓡 n) x}
    (hV : Qn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (aum : ∀ (x : M) (u : Qb (𝓡 n) x), D.connection V x u = 0)
    (e : Qi M (Qa ℝ (Fin n)))
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {z : Qa ℝ (Fin n)} (hz : z ∈ e.target)
    (u v : Qa ℝ (Fin n)) :
    fderiv ℝ (g92 g V e) z u v =
      fderiv ℝ (g92 g V e) z v u := by
  let X := fun w : Qa ℝ (Fin n) => mpullback (𝓡 n) (𝓡 n) e (fun _ => w)
  have hX (w) := (kNz e he hei (e.map_target hz) w).mdifferentiableAt
    (by simp)
  have hα := ((nXc g hV e he hei).contDiffAt
    (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hderiv (a b : Qa ℝ (Fin n)) :
      fderiv ℝ (g92 g V e) z a b =
        g.inner (e.symm z) (V (e.symm z)) (D.connection (X b) (e.symm z) (X a (e.symm z))) := by
    have hinner := ((g.contMDiff (e.symm z)).clm_bundle_apply (hV _)).clm_bundle_apply
      (kNz e he hei (e.map_target hz) b)
    have hs : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun x => g.inner x (V x) (X b x)) (e.symm z) := by
      simpa [X] using (contMDiffAt_totalSpace.mp hinner).2
    have hd := sUZ e he hei hz
      (hs.mdifferentiableAt (by simp)) a
    have hpair := D.mvfderiv_inner (X a) ((hV _).mdifferentiableAt (by simp)) (hX b)
    have heval := (hα.hasFDerivAt.clm_apply (hasFDerivAt_const b z)).fderiv
    have ha := congrArg (fun L => L a) heval
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] at ha
    rw [← ha]
    change fderiv ℝ ((fun x => g.inner x (V x) (X b x)) ∘ e.symm) z a = _
    rw [hd, hpair]
    simp [aum, aiR, X]
  rw [hderiv, hderiv]
  have ht := D.connection.torsion_eq_zero_iff.mp D.aTg (hX u) (hX v)
  rw [sUX e he (e.map_target hz) u v] at ht
  exact congrArg (g.inner (e.symm z) (V (e.symm z))) (sub_eq_zero.mp ht)
theorem nXd (D : aO g)
    {V : (x : M) → Qb (𝓡 n) x}
    (hV : Qn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (aum : ∀ (x : M) (u : Qb (𝓡 n) x), D.connection V x u = 0)
    (p : M) (c : ℝ) :
    ∃ (U : Set M) (f : M → ℝ), IsOpen U ∧ p ∈ U ∧
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U ∧ f p = c ∧
      ∀ x ∈ U, mvfderiv (𝓡 n) f x = g.inner x (V x) := by
  let E := Qa ℝ (Fin n)
  let e : Qi M E := chartAt E p
  have he : Qd (𝓡 n) (𝓡 n) ∞ e e.source := by
    simpa [e, E, extChartAt, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_source] using
      (contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := p))
  have hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target := by
    simpa [e, E, extChartAt, OpenPartialHomeomorph.extend_coe_symm,
      OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm] using
      (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p)
  have hp : p ∈ e.source := mem_chart_source E p
  obtain ⟨r, φ, hr, aQe, hφ, hφp, hdφ⟩ :=
    Poincare.Analysis.sU1 e.open_target
      (nXc g hV e he hei)
      (fun z hz u v => D.sU0 hV aum e he hei hz u v)
      (e.map_source hp) c
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e p) r, φ ∘ e,
    e.isOpen_inter_preimage Metric.isOpen_ball, ⟨hp, Metric.mem_ball_self hr⟩, ?_, hφp, ?_⟩
  · intro x hx
    exact ((contMDiffAt_iff_contDiffAt.mpr hφ.contDiffAt).comp x
      (he.contMDiffAt (e.open_source.mem_nhds hx.1))).contMDiffWithinAt
  · intro x hx
    have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
      ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
    have hinv : (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible := ⟨hD.mfderiv hx.1, rfl⟩
    ext u
    have hcomp := mvfderiv_comp_apply x
      ((hφ.differentiable (by simp)) (e x)).mdifferentiableAt
      (hD.1 x hx.1 |>.mdifferentiableAt (e.open_source.mem_nhds hx.1)) u
    rw [hcomp]
    have hreal (z v : E) : mvfderiv (𝓡 n) φ z v = fderiv ℝ φ z v := by
      simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
        NormedSpace.fromTangentSpace]
      rfl
    rw [hreal]
    rw [(hdφ (e x) hx.2).fderiv]
    rw [sUY]
    erw [mpullback, e.left_inv hx.1, hinv.inverse_apply_self]
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {S : Type*} [Qc S]
  [Qe (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
lemma fFL (g : RiemannianMetric 2 S) (x : S)
    (v : Qb (𝓡 2) x) (hv : 0 < g.inner x v v) :
    g.inner x ((Real.sqrt (g.inner x v v))⁻¹ • v)
      ((Real.sqrt (g.inner x v v))⁻¹ • v) = 1 := by
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp
  exact (Real.sq_sqrt hv.le).symm
lemma hn8 (g : RiemannianMetric 2 S)
    {U : Set S} {V : (x : S) → Qb (𝓡 2) x}
    (hV : Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% V) U)
    (hpos : ∀ x ∈ U, 0 < g.inner x (V x) (V x)) :
    Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (T% (fun x => (Real.sqrt (g.inner x (V x) (V x)))⁻¹ • V x)) U := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Ja (𝓡 2) ∞ (Qa ℝ (Fin 2))
      (Qb (𝓡 2) : S → Type _) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  intro x hx
  have hs := (Real.contDiffAt_sqrt (hpos x hx).ne').comp_contMDiffWithinAt
    (f := fun y => g.inner y (V y) (V y))
    ((hV x hx).inner_bundle (hV x hx))
  exact (hs.inv₀ (Real.sqrt_ne_zero'.mpr (hpos x hx))).smul_section (hV x hx)
theorem s64 (g : RiemannianMetric 2 S) (p : S) :
    ∃ (U : Set S) (e₁ e₂ : (x : S) → Qb (𝓡 2) x),
      IsOpen U ∧ p ∈ U ∧
      Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) U ∧
      Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) U ∧
      (∀ x ∈ U, g.inner x (e₁ x) (e₁ x) = 1) ∧
      (∀ x ∈ U, g.inner x (e₂ x) (e₂ x) = 1) ∧
      (∀ x ∈ U, g.inner x (e₁ x) (e₂ x) = 0) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Ja (𝓡 2) ∞ (Qa ℝ (Fin 2))
      (Qb (𝓡 2) : S → Type _) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hdim : Module.finrank ℝ (Qb (𝓡 2) p) = 2 :=
    finrank_euclideanSpace_fin
  let b := (g.orthonormalBasis p).reindex (finCongr hdim)
  have hb (i j : Fin 2) : g.inner p (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  obtain ⟨U₀, hU₀, hp₀, hframe⟩ := kIE (n := 2) p
  let A := FiberBundle.extend (Qa ℝ (Fin 2)) (b 0)
  let B := FiberBundle.extend (Qa ℝ (Fin 2)) (b 1)
  have hA : Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% A) U₀ := hframe (b 0)
  have hB : Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% B) U₀ := hframe (b 1)
  let q₁ : S → ℝ := fun x => g.inner x (A x) (A x)
  have hq₁ : Qd (𝓡 2) 𝓘(ℝ, ℝ) ∞ q₁ U₀ := hA.inner_bundle hA
  have n2w : q₁ p = 1 := by simp [q₁, A, hb]
  let U₁ := U₀ ∩ q₁ ⁻¹' Ioi 0
  have hU₁ : IsOpen U₁ := hq₁.continuousOn.isOpen_inter_preimage hU₀ isOpen_Ioi
  have hp₁ : p ∈ U₁ := ⟨hp₀, by simp [n2w]⟩
  let e₁ := fun x => (Real.sqrt (q₁ x))⁻¹ • A x
  have he₁ : Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) U₁ :=
    g.hn8 (hA.mono inter_subset_left) (fun _ hx => hx.2)
  have n2x (x : S) (hx : x ∈ U₁) : g.inner x (e₁ x) (e₁ x) = 1 :=
    g.fFL x (A x) hx.2
  have s65 : e₁ p = b 0 := by simp [e₁, n2w, A]
  let C := fun x => B x - g.inner x (e₁ x) (B x) • e₁ x
  have hC : Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% C) U₁ :=
    (hB.mono inter_subset_left).sub_section
      ((he₁.inner_bundle (hB.mono inter_subset_left)).smul_section he₁)
  have hCp : C p = b 1 := by simp [C, s65, B, hb]
  have s66 (x : S) (hx : x ∈ U₁) : g.inner x (e₁ x) (C x) = 0 := by
    simp only [C, map_sub, map_smul, smul_eq_mul, n2x x hx, mul_one, sub_self]
  let q₂ : S → ℝ := fun x => g.inner x (C x) (C x)
  have hq₂ : Qd (𝓡 2) 𝓘(ℝ, ℝ) ∞ q₂ U₁ := hC.inner_bundle hC
  have s67 : q₂ p = 1 := by simp [q₂, hCp, hb]
  let U₂ := U₁ ∩ q₂ ⁻¹' Ioi 0
  have hU₂ : IsOpen U₂ := hq₂.continuousOn.isOpen_inter_preimage hU₁ isOpen_Ioi
  have hp₂ : p ∈ U₂ := ⟨hp₁, by simp [s67]⟩
  let e₂ := fun x => (Real.sqrt (q₂ x))⁻¹ • C x
  have he₂ : Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) U₂ :=
    g.hn8 (hC.mono inter_subset_left) (fun _ hx => hx.2)
  refine ⟨U₂, e₁, e₂, hU₂, hp₂, he₁.mono inter_subset_left, he₂,
    fun x hx => n2x x hx.1, fun x hx => ?_, fun x hx => ?_⟩
  · exact g.fFL x (C x) hx.2
  · simp only [e₂, map_smul, smul_eq_mul, s66 x hx.1, mul_zero]
theorem n2y (g : RiemannianMetric 2 S)
    {U : Set S} {X Y : (x : S) → Qb (𝓡 2) x}
    (hX : Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% X) U)
    (hY : Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% Y) U)
    (hlin : ∀ x ∈ U, LinearIndependent ℝ ![X x, Y x]) :
    ∃ e₁ e₂ : (x : S) → Qb (𝓡 2) x,
      Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) U ∧
      Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) U ∧
      (∀ x ∈ U, g.inner x (e₁ x) (e₁ x) = 1) ∧
      (∀ x ∈ U, g.inner x (e₂ x) (e₂ x) = 1) ∧
      (∀ x ∈ U, g.inner x (e₁ x) (e₂ x) = 0) ∧
      (∀ x ∈ U, 0 <
        g.inner x (X x) (e₁ x) * g.inner x (Y x) (e₂ x) -
          g.inner x (X x) (e₂ x) * g.inner x (Y x) (e₁ x)) ∧
      e₁ = fun x => (Real.sqrt (g.inner x (X x) (X x)))⁻¹ • X x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Ja (𝓡 2) ∞ (Qa ℝ (Fin 2))
      (Qb (𝓡 2) : S → Type _) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have eoB (x : S) (hx : x ∈ U) : X x ≠ 0 := by
    simpa using (hlin x hx).ne_zero 0
  have hq₁ (x : S) (hx : x ∈ U) : 0 < g.inner x (X x) (X x) :=
    real_inner_self_pos.mpr (eoB x hx)
  let e₁ := fun x => (Real.sqrt (g.inner x (X x) (X x)))⁻¹ • X x
  have he₁ := g.hn8 hX hq₁
  have hu₁ (x : S) (hx : x ∈ U) : g.inner x (e₁ x) (e₁ x) = 1 :=
    g.fFL x (X x) (hq₁ x hx)
  let C := fun x => Y x - g.inner x (e₁ x) (Y x) • e₁ x
  have hC : Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% C) U :=
    hY.sub_section ((he₁.inner_bundle hY).smul_section he₁)
  have aYC (x : S) (hx : x ∈ U) : C x ≠ 0 := by
    intro hz
    have heq : Y x =
        (g.inner x (e₁ x) (Y x) * (Real.sqrt (g.inner x (X x) (X x)))⁻¹) • X x := by
      simpa only [C, sub_eq_zero, e₁, smul_smul] using hz
    exact (LinearIndependent.pair_iff' (eoB x hx)).mp (hlin x hx) _ heq.symm
  have hq₂ (x : S) (hx : x ∈ U) : 0 < g.inner x (C x) (C x) :=
    real_inner_self_pos.mpr (aYC x hx)
  let e₂ := fun x => (Real.sqrt (g.inner x (C x) (C x)))⁻¹ • C x
  have he₂ := g.hn8 hC hq₂
  have hu₂ (x : S) (hx : x ∈ U) : g.inner x (e₂ x) (e₂ x) = 1 :=
    g.fFL x (C x) (hq₂ x hx)
  have horth (x : S) (hx : x ∈ U) : g.inner x (e₁ x) (e₂ x) = 0 := by
    simp only [e₂, C, map_smul, map_sub, smul_eq_mul, hu₁ x hx, mul_one, sub_self,
      mul_zero]
  refine ⟨e₁, e₂, he₁, he₂, hu₁, hu₂, horth, ?_, rfl⟩
  intro x hx
  have hs₁ := Real.sqrt_pos.mpr (hq₁ x hx)
  have hs₂ := Real.sqrt_pos.mpr (hq₂ x hx)
  have hXe : X x = Real.sqrt (g.inner x (X x) (X x)) • e₁ x := by
    simp [e₁, smul_smul, hs₁.ne']
  have hCe : C x = Real.sqrt (g.inner x (C x) (C x)) • e₂ x := by
    simp [e₂, smul_smul, hs₂.ne']
  have hX₁ : g.inner x (X x) (e₁ x) = Real.sqrt (g.inner x (X x) (X x)) := by
    conv_lhs => rw [hXe]
    simp only [map_smul, smul_apply, smul_eq_mul, hu₁ x hx, mul_one]
  have hX₂ : g.inner x (X x) (e₂ x) = 0 := by
    rw [hXe]
    simp only [map_smul, smul_apply, smul_eq_mul, horth x hx, mul_zero]
  have hY₂ : g.inner x (Y x) (e₂ x) = Real.sqrt (g.inner x (C x) (C x)) := by
    have hc := congrArg (fun v => g.inner x v (e₂ x)) hCe
    simpa only [C, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
      horth x hx, hu₂ x hx, mul_zero, sub_zero, mul_one] using hc
  rw [hX₁, hX₂, hY₂, zero_mul, sub_zero]
  exact mul_pos hs₁ hs₂
theorem sOi (g : RiemannianMetric 2 S)
    {U : Set S} {X Y : (x : S) → Qb (𝓡 2) x}
    (hX : Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% X) U)
    (hY : Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% Y) U)
    (hlin : ∀ x ∈ U, LinearIndependent ℝ ![X x, Y x]) :
    ∃ e₁ e₂ : (x : S) → Qb (𝓡 2) x,
      Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) U ∧
      Qd (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) U ∧
      (∀ x ∈ U, g.inner x (e₁ x) (e₁ x) = 1) ∧
      (∀ x ∈ U, g.inner x (e₂ x) (e₂ x) = 1) ∧
      (∀ x ∈ U, g.inner x (e₁ x) (e₂ x) = 0) ∧
      ∀ x ∈ U, 0 <
        g.inner x (X x) (e₁ x) * g.inner x (Y x) (e₂ x) -
          g.inner x (X x) (e₂ x) * g.inner x (Y x) (e₁ x) := by
  obtain ⟨e₁, e₂, h₁, h₂, hu₁, hu₂, ho, hp, _⟩ :=
    g.n2y hX hY hlin
  exact ⟨e₁, e₂, h₁, h₂, hu₁, hu₂, ho, hp⟩
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def aHm
    (D : aO g) {k : ℕ} (T : r6 n M k)
    (X : (x : M) → Qb (𝓡 n) x)
    (Y : Fin k → (x : M) → Qb (𝓡 n) x) (x : M) : ℝ :=
  mvfderiv (𝓡 n) (fun y => T y (fun i => Y i y)) x (X x) -
    ∑ i, T x (Function.update (fun j => Y j x) i
      (D.connection (Y i) x (X x)))
lemma tzv
    (D : aO g) {T : r6 n M 2}
    (hT : vX T)
    (Y Z : (y : M) → Qb (𝓡 n) y) (x : M)
    (hY : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Y) x)
    (hZ : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Z) x)
    (u : Qb (𝓡 n) x) :
    D.j7 T x ![u, Y x, Z x] =
      mvfderiv (𝓡 n) (fun y => T y ![Y y, Z y]) x u -
        T x ![D.connection Y x u, Z x] -
        T x ![Y x, D.connection Z x u] := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  choose A hA using hT.1
  let B : (y : M) → Qb (𝓡 n) y →ₗ[ℝ] Qb (𝓡 n) y →ₗ[ℝ] ℝ :=
    fun y => c8T (A y)
  have hB (y : M) (a b : Qb (𝓡 n) y) : B y a b = T y ![a, b] :=
    (hA y _).symm
  have hd (Y Z : (y : M) → Qb (𝓡 n) y)
      (hY : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Y) x)
      (hZ : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Z) x) :
      Qh (𝓡 n) 𝓘(ℝ, ℝ) (fun y => B y (Y y) (Z y)) x := by
    simp_rw [hB]
    convert hT.hN6 (X := ![Y, Z])
      (fun i => by fin_cases i <;> assumption) using 1
    funext y
    congr 1
    ext i
    fin_cases i <;> rfl
  let Φ := fun (Y Z : (y : M) → Qb (𝓡 n) y) =>
    mvfderiv (𝓡 n) (fun y => B y (Y y) (Z y)) x u -
      B x (D.connection Y x u) (Z x) - B x (Y x) (D.connection Z x u)
  have hΦ₁ (Z : (y : M) → Qb (𝓡 n) y)
      (hZ : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Z) x) :
      TensorialAt (𝓡 n) (Qa ℝ (Fin n)) (fun Y => Φ Y Z) x := by
    constructor
    · intro f Y hf hY
      simp [Φ, mvfderiv_fun_mul hf (hd Y Z hY hZ),
        D.connection.isCovariantDerivativeOn.leibniz hY hf,
        map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      ring
    · intro Y Y' hY hY'
      simp [Φ, mvfderiv_fun_add (hd Y Z hY hZ) (hd Y' Z hY' hZ),
        D.connection.isCovariantDerivativeOn.add hY hY',
        map_add, LinearMap.add_apply]
      ring
  have hΦ₂ (Y : (y : M) → Qb (𝓡 n) y)
      (hY : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Y) x) :
      TensorialAt (𝓡 n) (Qa ℝ (Fin n)) (fun Z => Φ Y Z) x := by
    constructor
    · intro f Z hf hZ
      simp [Φ, mvfderiv_fun_mul hf (hd Y Z hY hZ),
        D.connection.isCovariantDerivativeOn.leibniz hZ hf,
        map_add, map_smul]
      ring
    · intro Z Z' hZ hZ'
      simp [Φ, mvfderiv_fun_add (hd Y Z hY hZ) (hd Y Z' hY hZ'),
        D.connection.isCovariantDerivativeOn.add hZ hZ', map_add]
      ring
  have heq := TensorialAt.pointwise₂ hΦ₁ hΦ₂ hY
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) (Y x))
    hZ (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) (Z x))
    (by simp) (by simp)
  simp only [Φ, hB, FiberBundle.extend_apply_self] at heq
  rw [heq]
  simp [j7, Fin.sum_univ_two]
  have hu0 (a b c : Qb (𝓡 n) x) :
      Function.update ![a, b] 0 c = ![c, b] := by
    ext i
    fin_cases i <;> simp
  have hu1 (a b c : Qb (𝓡 n) x) :
      Function.update ![a, b] 1 c = ![a, c] := by
    ext i
    fin_cases i <;> simp
  have hv (y : M) : (fun i : Fin 2 =>
      FiberBundle.extend (Qa ℝ (Fin n)) (![Y x, Z x] i) y) =
      ![FiberBundle.extend (Qa ℝ (Fin n)) (Y x) y,
        FiberBundle.extend (Qa ℝ (Fin n)) (Z x) y] := by
    ext i
    fin_cases i <;> rfl
  simp_rw [hu0, hu1, hv]
  ring
lemma ocX
    (D : aO g) {k : ℕ} (T : r6 n M k)
    (x : M) (u : Qb (𝓡 n) x)
    (v : Fin k → Qb (𝓡 n) x) :
    D.aHm T
        (FiberBundle.extend (Qa ℝ (Fin n)) u)
        (fun i => FiberBundle.extend (Qa ℝ (Fin n)) (v i)) x =
      D.j7 T x (Fin.cons u v) := by
  simp only [aHm, j7,
    Fin.cons_zero, Fin.cons_succ, FiberBundle.extend_apply_self]
private lemma tzw
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T)
    (X : (y : M) → Qb (𝓡 n) y)
    (Y : Fin k → (y : M) → Qb (𝓡 n) y) (x : M)
    (hY : ∀ j, Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (Y j)) x)
    (i : Fin k) :
    TensorialAt (𝓡 n) (Qa ℝ (Fin n))
      (fun Z => D.aHm T X (Function.update Y i Z) x) x := by
  classical
  choose A hA using hT.1
  have heval (Z : (y : M) → Qb (𝓡 n) y) (y : M) :
      (fun j => Function.update Y i Z j y) =
        Function.update (fun j => Y j y) i (Z y) := by
    ext j
    by_cases h : j = i <;> simp [h, Function.update_of_ne]
  have hd (Z : (y : M) → Qb (𝓡 n) y)
      (hZ : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Z) x) :
      Qh (𝓡 n) 𝓘(ℝ, ℝ)
        (fun y => A y (Function.update (fun j => Y j y) i (Z y))) x := by
    simp_rw [← hA, ← heval]
    apply hT.hN6
    intro j
    by_cases h : j = i <;> simp [h, Function.update_of_ne, hY, hZ]
  have hexp (Z : (y : M) → Qb (𝓡 n) y) :
      D.aHm T X (Function.update Y i Z) x =
        mvfderiv (𝓡 n)
          (fun y => A y (Function.update (fun j => Y j y) i (Z y))) x (X x) -
        A x (Function.update (fun j => Y j x) i (D.connection Z x (X x))) -
        ∑ j ∈ Finset.univ.erase i, A x
          (Function.update (Function.update (fun l => Y l x) j
            (D.connection (Y j) x (X x))) i (Z x)) := by
    unfold aHm
    simp_rw [heval, hA]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, Function.update_idem]
    have hs : (∑ j ∈ Finset.univ.erase i,
        A x (Function.update (Function.update (fun l => Y l x) i (Z x)) j
          (D.connection (Function.update Y i Z j) x (X x)))) =
        ∑ j ∈ Finset.univ.erase i, A x
          (Function.update (Function.update (fun l => Y l x) j
            (D.connection (Y j) x (X x))) i (Z x)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      rw [Function.update_of_ne hji, Function.update_comm hji.symm]
    rw [hs]
    ring
  constructor
  · intro f Z hf hZ
    simp only [hexp, Pi.smul_apply', MultilinearMap.map_update_smul, smul_eq_mul]
    rw [mvfderiv_fun_mul hf (hd Z hZ),
      D.connection.isCovariantDerivativeOn.leibniz hZ hf]
    simp [MultilinearMap.map_update_add, MultilinearMap.map_update_smul,
      smul_eq_mul, ← Finset.mul_sum]
    ring
  · intro Z W hZ hW
    simp only [hexp, Pi.add_apply, MultilinearMap.map_update_add]
    rw [mvfderiv_fun_add (hd Z hZ) (hd W hW),
      D.connection.isCovariantDerivativeOn.add hZ hW]
    simp [MultilinearMap.map_update_add, Finset.sum_add_distrib]
    ring
lemma kVH
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T)
    (X : (y : M) → Qb (𝓡 n) y)
    (Y Z : Fin k → (y : M) → Qb (𝓡 n) y) (x : M)
    (hY : ∀ i, Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (Y i)) x)
    (hZ : ∀ i, Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (Z i)) x)
    (hYZ : ∀ i, Y i x = Z i x) :
    D.aHm T X Y x =
      D.aHm T X Z x := by
  classical
  have hW (s : Finset (Fin k)) (i : Fin k) :
      Qh (𝓡 n) ((𝓡 n).prod (𝓡 n))
        (T% (s.piecewise Z Y i)) x := by
    by_cases hi : i ∈ s
    · simpa [Finset.piecewise, hi] using hZ i
    · simpa [Finset.piecewise, hi] using hY i
  have hs (s : Finset (Fin k)) :
      D.aHm T X (s.piecewise Z Y) x =
        D.aHm T X Y x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.piecewise_insert]
      have h := (tzw D hT X
        (s.piecewise Z Y) x (hW s) i).pointwise (hZ i) (hW s i)
          (by simpa [Finset.piecewise, hi] using (hYZ i).symm)
      simp only [Function.update_eq_self] at h
      exact h.trans ih
  simpa using (hs Finset.univ).symm
lemma ceT
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T)
    (Y : Fin k → (y : M) → Qb (𝓡 n) y) (x : M)
    (hY : ∀ i, Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (Y i)) x)
    (u : Qb (𝓡 n) x) :
    D.j7 T x (Fin.cons u (fun i => Y i x)) =
      mvfderiv (𝓡 n) (fun y => T y (fun i => Y i y)) x u -
        ∑ i, T x (Function.update (fun j => Y j x) i (D.connection (Y i) x u)) := by
  have h := D.kVH hT
    (FiberBundle.extend (Qa ℝ (Fin n)) u) Y
    (fun i => FiberBundle.extend (Qa ℝ (Fin n)) (Y i x)) x hY
    (fun i => FiberBundle.mdifferentiableAt_extend (𝓡 n)
      (EuclideanSpace ℝ (Fin n)) (Y i x)) (fun i => by simp)
  rw [D.ocX] at h
  simpa only [aHm, FiberBundle.extend_apply_self] using h.symm
end PoincareMT.aO
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def azr (p : M) (Y : (x : M) → Qb (𝓡 n) x)
    (x : M) : Qa ℝ (Fin n) :=
  (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).continuousLinearMapAt
    ℝ x (Y x)
def aOj (p : M) (v : Qa ℝ (Fin n))
    (x : M) : Qb (𝓡 n) x :=
  (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).symmL ℝ x v
lemma joC (p : M)
    {Y : (x : M) → Qb (𝓡 n) x} {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet)
    (hY : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Y) x) :
    Qh (𝓡 n) (𝓡 n) (azr p Y) x := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  have h := (e.mdifferentiableAt_section_iff (𝓡 n) Y hx).mp hY
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy (Y y)
lemma tAD (p : M)
    {Y : (x : M) → Qb (𝓡 n) x} {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet)
    (hY : Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) x) :
    Qf (𝓡 n) (𝓡 n) ∞ (azr p Y) x := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  have h := (e.contMDiffAt_section_iff (IB := 𝓡 n) (n := ∞) hx).mp hY
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy (Y y)
lemma epo (p : M) (v : Qa ℝ (Fin n))
    {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet) :
    Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (aOj p v)) x := by
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qb (𝓡 n)) p
  have hv : Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y : M => TotalSpace.mk' E y v) x := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
  exact (e.contMDiffAt_symmL (IB := 𝓡 n) (n := ∞) hx).clm_bundle_apply hv
lemma odr (p : M) (v : Qa ℝ (Fin n))
    {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet) :
    azr p (aOj p v) x = v := by
  exact Trivialization.continuousLinearMapAt_symmL (R := ℝ) _ hx v
def gqI (D : aO g) (p : M)
    (Y : (x : M) → Qb (𝓡 n) x) (x : M) :
    Qb (𝓡 n) x →L[ℝ] Qa ℝ (Fin n) :=
  ((trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).continuousLinearMapAt
    ℝ x).comp (D.connection Y x) -
      mvfderiv (𝓡 n) (azr p Y) x
lemma tAE (D : aO g) (p : M)
    {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet) :
    TensorialAt (𝓡 n) (Qa ℝ (Fin n))
      (fun Y => D.gqI p Y x) x := by
  constructor
  · intro f Y hf hY
    have jU := joC p hx hY
    have hfun : azr p (f • Y) = f • azr p Y := by
      funext y
      exact map_smul _ (f y) (Y y)
    rw [gqI, hfun,
      D.connection.isCovariantDerivativeOn.leibniz hY hf,
      mvfderiv_smul hf jU]
    ext u
    simp [gqI, azr]
    ring
  · intro Y Z hY hZ
    have fHk := joC p hx hY
    have kV7 := joC p hx hZ
    have hfun : azr p (Y + Z) =
        azr p Y + azr p Z := by
      funext y
      exact map_add _ (Y y) (Z y)
    rw [gqI, hfun,
      D.connection.isCovariantDerivativeOn.add hY hZ,
      mvfderiv_add fHk kV7]
    ext u
    simp [gqI]
    abel
private def a36 (D : aO g) (p x : M)
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet) :
    Qa ℝ (Fin n) →ₗ[ℝ] Qa ℝ (Fin n) →ₗ[ℝ]
      Qa ℝ (Fin n) := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  let H := fun u v : Qa ℝ (Fin n) => e.continuousLinearMapAt ℝ x
    (D.connection (aOj p v) x (e.symmL ℝ x u))
  have aaL (v : Qa ℝ (Fin n)) :=
    (epo p v hx).mdifferentiableAt (by simp)
  refine LinearMap.mk₂ ℝ H ?_ ?_ ?_ ?_
  · intro u u' v
    simp [H, map_add]
  · intro c u v
    simp [H, map_smul]
  · intro u v v'
    have aKL : aOj p (v + v') =
        aOj p v + aOj p v' := by
      funext y
      exact map_add _ v v'
    simp [H, aKL, D.connection.isCovariantDerivativeOn.add (aaL v) (aaL v')]
  · intro c u v
    have aKL : aOj p (c • v) =
        c • aOj p v := by
      funext y
      exact map_smul _ c v
    simp [H, aKL, D.connection.isCovariantDerivativeOn.smul_const c (aaL v)]
def bZ4 (D : aO g) (p x : M) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) := by
  classical
  exact if hx : x ∈
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet then
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (D.a36 p x hx))
    else 0
lemma goo (D : aO g) (p : M) {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet)
    (u v : Qa ℝ (Fin n)) :
    D.bZ4 p x u v =
      azr p
        (D.aiR (aOj p u) (aOj p v))
        x := by
  simp only [bZ4, hx, dif_pos]
  rfl
lemma tAF (D : aO g) (p : M) {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet) :
    Qf (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) ∞
      (D.bZ4 p) x := by
  apply bkb
  intro u
  apply bkb
  intro v
  have h := tAD p hx
    (D.aPr
      (epo p u hx)
      (epo p v hx))
  apply h.congr_of_eventuallyEq
  filter_upwards [(trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).open_baseSet.mem_nhds hx]
    with y hy
  exact D.goo p hy u v
lemma tAG (D : aO g) (p : M)
    {Y : (x : M) → Qb (𝓡 n) x} {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet)
    (hY : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Y) x)
    (u : Qb (𝓡 n) x) :
    (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).continuousLinearMapAt
      ℝ x (D.connection Y x u) =
      mvfderiv (𝓡 n) (azr p Y) x u +
        D.bZ4 p x
          ((trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).continuousLinearMapAt
            ℝ x u) (azr p Y x) := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  let v := azr p Y x
  have hW := (epo p v hx).mdifferentiableAt (by simp)
  have heq := (D.tAE p hx).pointwise hY hW
    (e.symmL_continuousLinearMapAt hx (Y x)).symm
  have hconst : azr p (aOj p v) =ᶠ[𝓝 x]
      fun _ => v := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact odr p v hy
  have hd : mvfderiv (𝓡 n) (azr p (aOj p v)) x = 0 := by
    unfold mvfderiv
    rw [hconst.mfderiv_eq, hconst.self_of_nhds]
    exact mvfderiv_const v
  have hh := congrArg (fun L => L u) heq
  simp only [gqI, sub_apply,
    ContinuousLinearMap.comp_apply, hd, sub_zero] at hh
  rw [D.goo p hx]
  change e.continuousLinearMapAt ℝ x (D.connection Y x u) =
    mvfderiv (𝓡 n) (azr p Y) x u +
    e.continuousLinearMapAt ℝ x (D.connection (aOj p v) x
      (e.symmL ℝ x (e.continuousLinearMapAt ℝ x u)))
  rw [e.symmL_continuousLinearMapAt hx u]
  exact sub_eq_iff_eq_add'.mp hh
end PoincareMT.aO
end
end
section
open scoped BigOperators
namespace PoincareMT
variable {E : Type*} [Qj E] [Qu ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [Qr ι]
lemma kKr (L : E →ₗ[ℝ] ℝ) (v : E)
    (b : Module.Basis ι ℝ E) (c : Qw κ ℝ E) :
    L v = ∑ i, ∑ j, (Matrix.of (fun i j => inner ℝ (b i) (b j)))⁻¹ i j *
      (inner ℝ v (b i) * L (b j)) := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun u w => inner ℝ v u * L w)
    (by intros; simp [inner_add_right, add_mul])
    (by intros; simp [real_inner_smul_right, mul_assoc])
    (by intros; simp [mul_add])
    (by intros; simp [mul_left_comm])
  have hexp := congrArg L (c.sum_repr' v)
  simp only [map_sum, map_smul, smul_eq_mul] at hexp
  calc
    L v = ∑ a, inner ℝ v (c a) * L (c a) := by
      simpa only [real_inner_comm v] using hexp.symm
    _ = _ := cew B b c
end PoincareMT
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.vX
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
lemma dkJ (g : RiemannianMetric n M) {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (x : M) (v : Fin k → Qb (𝓡 n) x) (i : Fin k)
    (w : Qb (𝓡 n) x) :
    T x (Function.update v i w) =
      ∑ j, g.inner x w (g.orthonormalBasis x j) *
        T x (Function.update v i (g.orthonormalBasis x j)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := hT.1 x
  have h := congrArg (A.toLinearMap v i) ((g.orthonormalBasis x).sum_repr' w)
  simp only [map_sum, map_smul, smul_eq_mul, MultilinearMap.toLinearMap_apply, ← hA] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm]
  rfl
end PoincareMT.vX
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators Topology
open Filter
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
section Matrices
variable {ι : Type} [Fintype ι] [Qr ι]
omit [Qg (𝓡 n) ∞ M] in
private lemma kVI (G : M → Matrix ι ι ℝ) (x : M)
    (hG : ∀ i j, Qh (𝓡 n) (𝓘(ℝ, ℝ)) (fun y ↦ G y i j) x) :
    Qh (𝓡 n) (𝓘(ℝ, ℝ)) (fun y ↦ (G y).det) x := by
  simp only [Matrix.det_apply']
  have h : Qh (𝓡 n) (𝓘(ℝ, ℝ))
      (∑ σ : Equiv.Perm ι, (fun _ : M ↦ (Equiv.Perm.sign σ : ℝ)) *
        ∏ i, (fun y ↦ G y (σ i) i)) x :=
    MDifferentiableAt.sum fun σ _ ↦ mdifferentiableAt_const.mul
      (MDifferentiableAt.prod fun i _ ↦ hG (σ i) i)
  convert h using 1
  ext y
  simp
omit [Qg (𝓡 n) ∞ M] in
private lemma ocY (G : M → Matrix ι ι ℝ) (x : M)
    (hG : ∀ i j, Qh (𝓡 n) (𝓘(ℝ, ℝ)) (fun y ↦ G y i j) x)
    (hx : (G x).det ≠ 0) (i j : ι) :
    Qh (𝓡 n) (𝓘(ℝ, ℝ)) (fun y ↦ (G y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((kVI G x hG).inv hx).mul
  apply kVI
  intro a b
  by_cases ha : a = j
  · subst a
    simpa using (mdifferentiableAt_const (I := 𝓡 n) (x := x)
      (c := (Pi.single i (1 : ℝ) : ι → ℝ) b))
  · simpa [Matrix.updateRow_apply, ha] using hG a b
private lemma tzx (G : M → Matrix ι ι ℝ) (x : M)
    (hG : ∀ i j, Qh (𝓡 n) (𝓘(ℝ, ℝ)) (fun y ↦ G y i j) x)
    (hx : G x = 1) (v : Qb (𝓡 n) x) (i j : ι) :
    mvfderiv (𝓡 n) (fun y ↦ (G y)⁻¹ i j) x v =
      -mvfderiv (𝓡 n) (fun y ↦ G y i j) x v := by
  have hdet : (G x).det ≠ 0 := by simp [hx]
  have hi := ocY G x hG hdet
  have tzy : ∀ᶠ y in 𝓝 x, (G y).det ≠ 0 :=
    (kVI G x hG).continuousAt.eventually_ne hdet
  have hprod : (fun y ↦ ∑ k, (G y)⁻¹ i k * G y k j) =ᶠ[𝓝 x]
      (fun _ ↦ (1 : Matrix ι ι ℝ) i j) := by
    filter_upwards [tzy] with y hy
    exact congrArg (fun A : Matrix ι ι ℝ ↦ A i j)
      (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy))
  have hd := Filter.EventuallyEq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) hprod
  have hzero : mvfderiv (𝓡 n) (fun y ↦ ∑ k, (G y)⁻¹ i k * G y k j) x v = 0 := by
    change mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) _ x v = 0
    rw [hd]
    simp
  have hs := aO.dMx
    (fun k y ↦ (G y)⁻¹ i k * G y k j) x v (fun k ↦ (hi i k).mul (hG k j))
  rw [hs] at hzero
  simp_rw [mvfderiv_fun_mul (hi _ _) (hG _ _)] at hzero
  simp only [add_apply, smul_apply, smul_eq_mul] at hzero
  simp [hx, Matrix.one_apply, Finset.sum_add_distrib] at hzero
  linarith
private lemma tzz (G A : M → Matrix ι ι ℝ) (x : M)
    (hG : ∀ i j, Qh (𝓡 n) (𝓘(ℝ, ℝ)) (fun y ↦ G y i j) x)
    (hA : ∀ i j, Qh (𝓡 n) (𝓘(ℝ, ℝ)) (fun y ↦ A y i j) x)
    (hx : G x = 1) (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y ↦ ∑ i, ∑ j, (G y)⁻¹ i j * A y i j) x v =
      mvfderiv (𝓡 n) (fun y ↦ ∑ i, A y i i) x v -
        ∑ i, ∑ j, mvfderiv (𝓡 n) (fun y ↦ G y i j) x v * A x i j := by
  have hi := ocY G x hG (by simp [hx])
  have hm (i j : ι) : Qh (𝓡 n) (𝓘(ℝ, ℝ))
      (fun y ↦ (G y)⁻¹ i j * A y i j) x := (hi i j).mul (hA i j)
  have hs (i : ι) : Qh (𝓡 n) (𝓘(ℝ, ℝ))
      (fun y ↦ ∑ j, (G y)⁻¹ i j * A y i j) x := by
    convert (MDifferentiableAt.sum (t := Finset.univ) (fun j _ ↦ hm i j)) using 1
    ext y
    simp
  rw [aO.dMx _ x v hs,
    aO.dMx _ x v (fun i ↦ hA i i)]
  simp_rw [aO.dMx _ x v (hm _)]
  simp_rw [mvfderiv_fun_mul (hi _ _) (hA _ _)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  simp_rw [tzx G x hG hx]
  simp [hx, Matrix.one_apply, Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib, sub_eq_add_neg, mul_comm]
end Matrices
private lemma gqD {ι : Type} (x : M)
    (b : Module.Basis ι ℝ (Qb (𝓡 n) x)) :
    ∀ᶠ y in 𝓝 x, ∃ c : Module.Basis ι ℝ (Qb (𝓡 n) y),
      ∀ i, c i = FiberBundle.extend (Qa ℝ (Fin n)) (b i) y := by
  let E := Qa ℝ (Fin n)
  let V := Qb (𝓡 n) (M := M)
  let e := trivializationAt E V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E V x
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  let L := (e.continuousLinearEquivAt ℝ x hx).trans
    (e.continuousLinearEquivAt ℝ y hy).symm
  refine ⟨b.map L.toLinearEquiv, fun i ↦ ?_⟩
  change (e.continuousLinearEquivAt ℝ y hy).symm
    ((e.continuousLinearEquivAt ℝ x hx) (b i)) = _
  rw [Bundle.Trivialization.symm_continuousLinearEquivAt_eq,
    Bundle.Trivialization.symmL_apply _ hy]
  rfl
namespace aO
variable {g : RiemannianMetric n M}
lemma kIR
    (T : r6 n M 2) (x : M)
    (hlin : ∀ᶠ y in 𝓝 x, ∃ B : Qb (𝓡 n) y →ₗ[ℝ]
      Qb (𝓡 n) y →ₗ[ℝ] ℝ, ∀ a b, T y ![a, b] = B a b)
    (hT : ∀ i j, Qh (𝓡 n) (𝓘(ℝ, ℝ))
      (fun y ↦ T y ![
        FiberBundle.extend (Qa ℝ (Fin n)) (g.orthonormalBasis x i) y,
        FiberBundle.extend (Qa ℝ (Fin n)) (g.orthonormalBasis x j) y]) x)
    (v : Qb (𝓡 n) x) :
    let b := g.orthonormalBasis x
    let X := fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (b i)
    mvfderiv (𝓡 n)
      (fun y ↦ ∑ i, T y ![g.orthonormalBasis y i, g.orthonormalBasis y i]) x v =
      mvfderiv (𝓡 n) (fun y ↦ ∑ i, T y ![X i y, X i y]) x v -
        ∑ i, ∑ j, mvfderiv (𝓡 n) (fun y ↦ g.inner y (X i y) (X j y)) x v *
          T x ![b i, b j] := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Ja (𝓡 n) ∞ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) := ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let b := g.orthonormalBasis x
  let X := fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (b i)
  let G : M → Matrix _ _ ℝ := fun y i j ↦ g.inner y (X i y) (X j y)
  let A : M → Matrix _ _ ℝ := fun y i j ↦ T y ![X i y, X j y]
  have hG (i j) : Qh (𝓡 n) (𝓘(ℝ, ℝ)) (fun y ↦ G y i j) x := by
    exact ((FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n)
      (Qa ℝ (Fin n)) (b i)).inner_bundle
      (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n)
        (EuclideanSpace ℝ (Fin n)) (b j))).mdifferentiableAt (by simp)
  have hx : G x = 1 := by
    ext i j
    change g.inner x (X i x) (X j x) = _
    simp only [X, FiberBundle.extend_apply_self]
    change inner ℝ (b i) (b j) = _
    exact b.inner_eq_ite i j
  have htrace : (fun y ↦ ∑ i, T y ![g.orthonormalBasis y i, g.orthonormalBasis y i])
      =ᶠ[𝓝 x] (fun y ↦ ∑ i, ∑ j, (G y)⁻¹ i j * A y i j) := by
    filter_upwards [hlin, gqD x b.toBasis] with y hy hb
    obtain ⟨B, hB⟩ := hy
    obtain ⟨c, hc⟩ := hb
    have h := cew B c (g.orthonormalBasis y)
    change (∑ a, B (g.orthonormalBasis y a) (g.orthonormalBasis y a)) =
      ∑ i, ∑ j, (Matrix.of (fun i j ↦ g.inner y (c i) (c j)))⁻¹ i j *
        B (c i) (c j) at h
    simp only [← hB, hc, OrthonormalBasis.coe_toBasis] at h
    exact h
  have hd : mvfderiv (𝓡 n)
      (fun y ↦ ∑ i, T y ![g.orthonormalBasis y i, g.orthonormalBasis y i]) x v =
      mvfderiv (𝓡 n) (fun y ↦ ∑ i, ∑ j, (G y)⁻¹ i j * A y i j) x v := by
    exact DFunLike.congr_fun (htrace.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))) v
  dsimp only
  rw [hd]
  simpa only [A, G, X, b, FiberBundle.extend_apply_self] using
    tzz G A x hG hT hx v
lemma kQa
    (D : aO g) {T : r6 n M 2}
    (hT : vX T) (x : M) (v : Qb (𝓡 n) x) :
    (∑ i, D.j7 T x
      ![v, g.orthonormalBasis x i, g.orthonormalBasis x i]) =
      mvfderiv (𝓡 n)
        (fun y ↦ ∑ i, T y ![g.orthonormalBasis y i, g.orthonormalBasis y i]) x v := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [D.tzA hT x v]
  symm
  apply kIR (g := g) T x
  · exact Filter.Eventually.of_forall fun y ↦ by
      obtain ⟨A, hA⟩ := hT.1 y
      refine ⟨c8T A, ?_⟩
      intro a b
      exact hA ![a, b]
  · intro i j
    convert (hT.contMDiffAt_extend x
      ![g.orthonormalBasis x i, g.orthonormalBasis x j]).mdifferentiableAt (by simp) using 1
    ext y
    congr 1
    ext k
    fin_cases k <;> rfl
lemma e9n
    (D : aO g) (hD : D.adt) (x : M)
    (v : Qb (𝓡 n) x) :
    (∑ i, D.j7 D.v9 x
      ![v, g.orthonormalBasis x i, g.orthonormalBasis x i]) =
      mvfderiv (𝓡 n) D.aF x v := by
  exact D.kQa hD.2.1 x v
end aO
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology
open Filter
namespace PoincareMT
section LinearAlgebra
variable {E : Type*} [Qj E] [Qu ℝ E]
  {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
  [Qr ι] [Qr κ] [Qr σ]
private def ocU (L K : E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => L u * K v)
    (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
    (by intros; simp [mul_add]) (by intros; simp [mul_left_comm])
omit [Qr κ] in
lemma kVG
    (b : Module.Basis ι ℝ E) (c : Qw κ ℝ E) (i j : ι) :
    (∑ a, b.repr (c a) i * b.repr (c a) j) =
      (Matrix.of (fun i j => inner ℝ (b i) (b j)))⁻¹ i j := by
  let L : ι → E →ₗ[ℝ] ℝ := fun i => (Finsupp.lapply i).comp b.repr.toLinearMap
  have h := cew (ocU (L i) (L j)) b c
  simpa [ocU, L, Module.Basis.repr_self, Finsupp.single_apply] using h
omit [Qr ι] in
lemma glF
    (A : Qt ℝ (fun _ : σ => E) ℝ) (b : Module.Basis ι ℝ E)
    (v : σ → E) :
    A v = ∑ i : σ → ι, (∏ r, b.repr (v r) (i r)) * A (fun r => b (i r)) := by
  have hv : v = fun r => ∑ i, b.repr (v r) i • b i :=
    funext fun r => (b.sum_repr (v r)).symm
  conv_lhs => rw [hv, A.map_sum]
  simp only [A.map_smul_univ, smul_eq_mul]
omit [Qr κ] in
theorem e9h
    (A B : Qt ℝ (fun _ : σ => E) ℝ)
    (b : Module.Basis ι ℝ E) (c : Qw κ ℝ E) :
    (∑ a : σ → κ, A (fun r => c (a r)) * B (fun r => c (a r))) =
      ∑ i : σ → ι, ∑ j : σ → ι,
        (∏ r, (Matrix.of (fun i j => inner ℝ (b i) (b j)))⁻¹ (i r) (j r)) *
          (A (fun r => b (i r)) * B (fun r => b (j r))) := by
  classical
  conv_lhs =>
    arg 2
    ext a
    rw [glF A b, glF B b]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hterm (a : σ → κ) :
      ((∏ r, b.repr (c (a r)) (i r)) * A (fun r => b (i r))) *
        ((∏ r, b.repr (c (a r)) (j r)) * B (fun r => b (j r))) =
      (∏ r, b.repr (c (a r)) (i r) * b.repr (c (a r)) (j r)) *
        (A (fun r => b (i r)) * B (fun r => b (j r))) := by
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul,
    ← Fintype.prod_sum (fun r a => b.repr (c a) (i r) * b.repr (c a) (j r))]
  simp_rw [kVG b c]
omit [Qr ι] [Qr κ] in
theorem glC
    (A B : Qt ℝ (fun _ : σ => E) ℝ)
    (b : Qw ι ℝ E) (c : Qw κ ℝ E) :
    (∑ a : σ → ι, A (fun r => b (a r)) * B (fun r => b (a r))) =
      ∑ a : σ → κ, A (fun r => c (a r)) * B (fun r => c (a r)) := by
  classical
  exact (e9h A B b.toBasis b).trans
    (e9h A B b.toBasis c).symm
end LinearAlgebra
section Isometries
variable {E F : Type*} [Qj E] [Qu ℝ E]
  [Qj F] [Qu ℝ F]
  {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ] [Qr σ]
theorem nY9
    (A : Qt ℝ (fun _ : σ => F) ℝ) (e : E ≃ₗᵢ[ℝ] F)
    (b : Qw ι ℝ E) (c : Qw κ ℝ F) :
    (∑ a : σ → ι, (A (fun r => e (b (a r)))) ^ 2) =
      ∑ a : σ → κ, (A (fun r => c (a r))) ^ 2 := by
  simpa only [pow_two, OrthonormalBasis.map_apply] using
    glC A A (b.map e) c
end Isometries
section Continuity
variable {ι σ α : Type*} [Fintype ι] [Fintype σ] [Qr ι]
  [Qr σ]
noncomputable def cqX (G : Matrix ι ι ℝ)
    (R : (σ → ι) → ℝ) : ℝ :=
  Real.sqrt (∑ i : σ → ι, ∑ j : σ → ι,
    (∏ r, G⁻¹ (i r) (j r)) * (R i * R j))
theorem g7M {l : Filter α}
    {bvd : α → Matrix ι ι ℝ} {G : Matrix ι ι ℝ}
    {ocV : α → (σ → ι) → ℝ} {R : (σ → ι) → ℝ}
    (hG : ∀ i j, Tendsto (fun a => bvd a i j) l (𝓝 (G i j)))
    (hR : ∀ i, Tendsto (fun a => ocV a i) l (𝓝 (R i)))
    (hdet : G.det ≠ 0) :
    Tendsto (fun a => cqX (bvd a) (ocV a)) l
      (𝓝 (cqX G R)) := by
  have a7E : Tendsto bvd l (𝓝 G) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hG i j
  have hinv : Tendsto (fun a => (bvd a)⁻¹) l (𝓝 G⁻¹) := by
    apply (continuousAt_matrix_inv G ?_).tendsto.comp a7E
    have heq : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
    rw [heq]
    exact continuousAt_inv₀ hdet
  have hentry (i j : ι) : Tendsto (fun a => (bvd a)⁻¹ i j) l (𝓝 (G⁻¹ i j)) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv i)) j
  unfold cqX
  apply Real.continuous_sqrt.continuousAt.tendsto.comp
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (tendsto_finsetProd _ (fun r _ => hentry (i r) (j r))).mul ((hR i).mul (hR j))
end Continuity
theorem ocW
    {E : Type*} [Qj E] [Qu ℝ E]
    {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
    [Qr ι] [Qr σ]
    (A : Qt ℝ (fun _ : σ => E) ℝ)
    (b : Module.Basis ι ℝ E) (c : Qw κ ℝ E) :
    cqX (Matrix.of (fun i j => inner ℝ (b i) (b j)))
        (fun i : σ → ι => A (fun r => b (i r))) =
      Real.sqrt (∑ a : σ → κ, (A (fun r => c (a r))) ^ 2) := by
  unfold cqX
  exact congrArg Real.sqrt (by
    simpa only [pow_two] using (e9h A A b c).symm)
section tzu
end tzu
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private def finSumFinEquiv (k l : ℕ) : Fin k ⊕ Fin l ≃ Fin (k + l) :=
  { toFun := Sum.elim (Fin.castAdd l) (Fin.natAdd k)
    invFun := @Fin.addCases k l (fun _ => Fin k ⊕ Fin l) Sum.inl Sum.inr
    left_inv := by rintro (_ | _) <;> simp
    right_inv := by refine Fin.addCases (fun i => ?_) (fun i => ?_) <;> simp }
def tensorProduct {k l : ℕ} (S : r6 n M k)
    (T : r6 n M l) : r6 n M (k + l) :=
  fun x v ↦ S x (fun i ↦ v (Fin.castAdd l i)) * T x (fun j ↦ v (Fin.natAdd k j))
@[simp] lemma tensorProduct_apply {k l : ℕ}
    (S : r6 n M k) (T : r6 n M l)
    (x : M) (v : Fin (k + l) → Qb (𝓡 n) x) :
    tensorProduct S T x v = S x (fun i ↦ v (Fin.castAdd l i)) * T x (fun j ↦ v (Fin.natAdd k j)) := rfl
def oc2 {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {k l : ℕ} (A : Qt ℝ (fun _ : Fin k ↦ E) ℝ)
    (B : Qt ℝ (fun _ : Fin l ↦ E) ℝ) :
    Qt ℝ (fun _ : Fin (k + l) ↦ E) ℝ := by
  let C : Qt ℝ (fun i : Fin (k + l) ↦ E) ℝ :=
    { toFun := fun v ↦ A (fun i ↦ v (Fin.castAdd l i)) * B (fun j ↦ v (Fin.natAdd k j))
      map_update_add' {kVJ} := by
        intro v i a b
        refine Fin.addCases (m := k) (n := l) ?_ ?_ i
        · intro j
          have hA (z : E) : (fun q ↦ Function.update v (Fin.castAdd l j) z
              (Fin.castAdd l q)) = Function.update (fun q ↦ v (Fin.castAdd l q)) j z := by
            ext q
            by_cases h : q = j <;> simp [h]
          have hB (z : E) : (fun q ↦ Function.update v (Fin.castAdd l j) z
              (Fin.natAdd k q)) = (fun q ↦ v (Fin.natAdd k q)) := by
            ext q
            have hq : Fin.natAdd k q ≠ Fin.castAdd l j := by
              intro h
              have hh := congrArg Fin.val h
              simp only [Fin.val_natAdd, Fin.val_castAdd] at hh
              omega
            simp [hq]
          rw [hA (a + b), hB (a + b), A.map_update_add, hA a, hB a, hA b, hB b]
          ring
        · intro j
          have hA (z : E) : (fun q ↦ Function.update v (Fin.natAdd k j) z
              (Fin.castAdd l q)) = (fun q ↦ v (Fin.castAdd l q)) := by
            ext q
            have hq : Fin.castAdd l q ≠ Fin.natAdd k j := by
              intro h
              have hh := congrArg Fin.val h
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
              omega
            simp [hq]
          have hB (z : E) : (fun q ↦ Function.update v (Fin.natAdd k j) z
              (Fin.natAdd k q)) = Function.update (fun q ↦ v (Fin.natAdd k q)) j z := by
            ext q
            by_cases h : q = j <;> simp [h]
          rw [hA (a + b), hB (a + b), B.map_update_add, hA a, hB a, hA b, hB b]
          ring
      map_update_smul' {kVJ} := by
        intro v i c a
        refine Fin.addCases (m := k) (n := l) ?_ ?_ i
        · intro j
          have hA (z : E) : (fun q ↦ Function.update v (Fin.castAdd l j) z
              (Fin.castAdd l q)) = Function.update (fun q ↦ v (Fin.castAdd l q)) j z := by
            ext q
            by_cases h : q = j <;> simp [h]
          have hB (z : E) : (fun q ↦ Function.update v (Fin.castAdd l j) z
              (Fin.natAdd k q)) = (fun q ↦ v (Fin.natAdd k q)) := by
            ext q
            have hq : Fin.natAdd k q ≠ Fin.castAdd l j := by
              intro h
              have hh := congrArg Fin.val h
              simp only [Fin.val_natAdd, Fin.val_castAdd] at hh
              omega
            simp [hq]
          rw [hA (c • a), hB (c • a), A.map_update_smul, hA a, hB a]
          simp [smul_eq_mul]
          ring
        · intro j
          have hA (z : E) : (fun q ↦ Function.update v (Fin.natAdd k j) z
              (Fin.castAdd l q)) = (fun q ↦ v (Fin.castAdd l q)) := by
            ext q
            have hq : Fin.castAdd l q ≠ Fin.natAdd k j := by
              intro h
              have hh := congrArg Fin.val h
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
              omega
            simp [hq]
          have hB (z : E) : (fun q ↦ Function.update v (Fin.natAdd k j) z
              (Fin.natAdd k q)) = Function.update (fun q ↦ v (Fin.natAdd k q)) j z := by
            ext q
            by_cases h : q = j <;> simp [h]
          rw [hA (c • a), hB (c • a), B.map_update_smul, hA a, hB a]
          simp [smul_eq_mul]
          ring
      }
  exact C
lemma bHX {k l : ℕ}
    {S : r6 n M k} {T : r6 n M l}
    (hS : vX S) (hT : vX T) :
    vX (tensorProduct S T) := by
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hS.1 x
    obtain ⟨B, hB⟩ := hT.1 x
    refine ⟨oc2 (E := Qb (𝓡 n) x) (k := k) (l := l) A B, ?_⟩
    intro v
    change S x (fun i ↦ v (Fin.castAdd l i)) * T x (fun j ↦ v (Fin.natAdd k j)) = _
    simp [oc2, MultilinearMap.domDomCongr, finSumFinEquiv,
      MultilinearMap.compMultilinearMap_apply, MultilinearMap.mkPiRing_apply,
      hA, hB, Fin.append]
  · intro U hU X hX
    letI : ContMDiffRing (𝓘(ℝ, ℝ)) ∞ ℝ := instFieldContMDiffRing
    have hSX : Qd (𝓡 n) (𝓘(ℝ, ℝ)) ∞
        (fun y ↦ S y (fun i ↦ X (Fin.castAdd l i) y)) U :=
      hS.2 U hU (fun i y ↦ X (Fin.castAdd l i) y) (fun i ↦ hX (Fin.castAdd l i))
    have hTX : Qd (𝓡 n) (𝓘(ℝ, ℝ)) ∞
        (fun y ↦ T y (fun j ↦ X (Fin.natAdd k j) y)) U :=
      hT.2 U hU (fun j y ↦ X (Fin.natAdd k j) y) (fun j ↦ hX (Fin.natAdd k j))
    exact hSX.mul hTX
lemma tzD {k l : ℕ}
    {S : r6 n M k} {T : r6 n M l}
    (hS : vX S) (hT : vX T)
    (x : M) (v : Fin (k + l) → Qb (𝓡 n) x)
    (w : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n)
        (fun y ↦ tensorProduct S T y
          (fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v i) y)) x w =
      S x (fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v (Fin.castAdd l i)) x) •
        mvfderiv (𝓡 n)
          (fun y ↦ T y (fun j ↦ FiberBundle.extend
            (Qa ℝ (Fin n)) (v (Fin.natAdd k j)) y)) x w +
      T x (fun j ↦ FiberBundle.extend
          (Qa ℝ (Fin n)) (v (Fin.natAdd k j)) x) •
        mvfderiv (𝓡 n)
          (fun y ↦ S y (fun i ↦ FiberBundle.extend
            (Qa ℝ (Fin n)) (v (Fin.castAdd l i)) y)) x w := by
  have hSx := hS.contMDiffAt_extend x (fun i ↦ v (Fin.castAdd l i))
  have hTx := hT.contMDiffAt_extend x (fun j ↦ v (Fin.natAdd k j))
  unfold tensorProduct
  have hm := mvfderiv_fun_mul (hSx.mdifferentiableAt (by simp))
    (hTx.mdifferentiableAt (by simp))
  simpa [smul_eq_mul] using congrArg (fun L ↦ L w) hm
end PoincareMT
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X]
theorem j4y (A : apE n X) :
    letI := aHZ A
    Qn (gI n) 𝓘(ℝ) ∞ A.time := by
  let := aHZ A
  intro p
  let b := Classical.choose (bUv A p)
  let := aAo (A.box b).interval
  have hp : p ∈ (arN (A.box b)).target :=
    Classical.choose_spec (bUv A p)
  have yQ := j4C (fun b ↦ arN (A.box b))
    (bUv A) (ezm A) b
  have htime : Qn (gI n) 𝓘(ℝ) ∞
      (fun q : aYg (A.box b) ↦ q.1.val) :=
    (apO (A.box b).interval).aBh.comp contMDiff_fst
  have hcomp := htime.contMDiffAt.comp p
    (yQ.contMDiffAt ((arN (A.box b)).open_target.mem_nhds hp))
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(arN (A.box b)).open_target.mem_nhds hp] with q hq
  exact (eXZ (A.box b) hq).symm
theorem zpy (A : apE n X) :
    letI := aHZ A
    (gI n).boundary X = {p | A.time p ∈ frontier A.interval.domain} := by
  let := aHZ A
  ext p
  let b := Classical.choose (bUv A p)
  let q := (arN (A.box b)).symm p
  have hp : p ∈ (arN (A.box b)).target :=
    Classical.choose_spec (bUv A p)
  change (q ∈ (gI n).boundary (aYg (A.box b))) ↔
    A.time p ∈ frontier A.interval.domain
  rw [ModelWithCorners.boundary_of_boundaryless_right,
    (apO (A.box b).interval).aBy]
  change (q.1.val ∈ frontier (A.box b).interval.domain ∧ q.2 ∈ univ) ↔
    A.time p ∈ frontier A.interval.domain
  rw [and_iff_left (mem_univ _),
    zp3 A.interval (A.box b).interval
      (A.box b).c0Q q.1.property,
    eXZ (A.box b) hp]
theorem qkZ [hX : T2Space X] (A : apE n X) : T3Space X := by
  let := aHZ A
  let : Jc (EuclideanHalfSpace 1) := by
    change Jc {x : Qa ℝ (Fin 1) // 0 ≤ x 0}
    have hclosed : IsClosed {x : Qa ℝ (Fin 1) | 0 ≤ x 0} :=
      isClosed_le continuous_const (by fun_prop)
    exact hclosed.locallyCompactSpace
  let : Jc
      (ModelProd (EuclideanHalfSpace 1) (Qa ℝ (Fin n))) := by
    change Jc (EuclideanHalfSpace 1 × Qa ℝ (Fin n))
    infer_instance
  let : Jc X :=
    ChartedSpace.locallyCompactSpace
      (H := ModelProd (EuclideanHalfSpace 1) (Qa ℝ (Fin n)))
      (M := X)
  have l7 : RegularSpace X :=
    RegularSpace.of_hasBasis (fun x : X ↦ compact_basis_nhds x)
      (fun _ _ h ↦ h.2.isClosed)
  exact {
    toT0Space := @T1Space.t0Space X _ (@T2Space.t1Space X _ hX)
    toRegularSpace := l7
  }
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
universe u v w
open PoincareMT
namespace Poincare.l9.Realization
structure dGz {n : ℕ} {X : Type u} [Qc X]
    {time : X → ℝ} {I : mO} (F : ald n X time I)
    (K : mO) (C : Type v) [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C] where
  index : Type w
  interval : index → mO
  subset : ∀ b, (interval b).domain ⊆ K.domain
  j4A : ∀ b, IsOpen {t : K.domain | t.val ∈ (interval b).domain}
  covers : ∀ t : K.domain, ∃ b, t.val ∈ (interval b).domain
  cylinder : ∀ b, auf F (apO (interval b)) C
  agree : ∀ b c t (hb : t ∈ (interval b).domain) (hc : t ∈ (interval c).domain) x,
    (cylinder b).tol9 (⟨t, hb⟩, x) = (cylinder c).tol9 (⟨t, hc⟩, x)
namespace dGz
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {C : Type v} [Qc C] [Qe (Qa ℝ (Fin n)) C]
  [Qg (𝓡 n) ∞ C] (D : dGz.{u, v, w} F K C)
noncomputable def map (p : (apO K).Point × C) : F.Point :=
  (D.cylinder (Classical.choose (D.covers p.1))).tol9
    (⟨p.1.val, Classical.choose_spec (D.covers p.1)⟩, p.2)
theorem map_eq (b : D.index) (t : (apO (D.interval b)).Point) (x : C) :
    D.map (aGP (apO (D.interval b))
      (apO K) (D.subset b) t, x) = (D.cylinder b).tol9 (t, x) := by
  exact D.agree _ b t.val _ t.property x
theorem mnN (p : (apO K).Point × C) : F.rW (D.map p) = p.1.val :=
  (D.cylinder (Classical.choose (D.covers p.1))).asE _
theorem agA : Qn (gI n) (gI n) ∞ D.map := by
  let := F.chartedSpace
  let := aAo K
  apply zpR K D.interval D.subset D.j4A D.covers
  intro b
  have heq : D.map ∘ Prod.map (aGP (apO (D.interval b))
      (apO K) (D.subset b)) id = (D.cylinder b).tol9 :=
    funext fun p ↦ D.map_eq b p.1 p.2
  rw [heq]
  exact (D.cylinder b).smooth
end dGz
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
theorem mbc {n : ℕ} {X : Type*} [Qc X]
    {time : X → ℝ} {I K : mO} {F : ald n X time I}
    {D : ayA K} {C : Type*} [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    (e : auf F D C) (t : D.Point) (x : C)
    (v w : Qa ℝ (Fin n)) :
    drh e t x v w = F.q8.inner (e.tol9 (t, x))
      (cce e t x v) (cce e t x w) := rfl
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X]
theorem j4N (A : apE n X) (t : ℝ)
    (b c : {b : A.alS // t ∈ (A.box b).interval.domain}) :
    Qd (𝓡 n) (𝓡 n) ∞
      ((bMW (A.box b.val) t b.property).trans
        (bMW (A.box c.val) t c.property).symm)
      ((bMW (A.box b.val) t b.property).trans
        (bMW (A.box c.val) t c.property).symm).source := by
  let := aAo (A.box b.val).interval
  let := aAo (A.box c.val).interval
  intro x hx
  have htarget : (A.box b.val).tol9 (⟨t, b.property⟩, x) ∈
      (arN (A.box c.val)).target := by
    have h := hx.2
    change bMW (A.box b.val) t b.property x ∈
      (bMW (A.box c.val) t c.property).target at h
    rw [iGr] at h
    exact h
  have nT : Qn (𝓡 n) (gI n) ∞
      (fun y : (A.box b.val).wA ↦ ((⟨t, b.property⟩ : (A.box b.val).interval.domain), y)) :=
    contMDiff_const.prodMk contMDiff_id
  have aNA := (ezm A b.val c.val).contMDiffAt
    (((arN (A.box b.val)).trans (arN (A.box c.val)).symm).open_source.mem_nhds
      ⟨mem_univ _, htarget⟩)
  have hlocal := contMDiffAt_snd.comp x (aNA.comp x (nT x))
  apply ContMDiffAt.contMDiffWithinAt
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [((bMW (A.box b.val) t b.property).trans
    (bMW (A.box c.val) t c.property).symm).open_source.mem_nhds hx] with y hy
  exact zqX (A.box c.val) t c.property
    (bMW (A.box b.val) t b.property y) hy.2
noncomputable abbrev bhP (A : apE n X) (t : ℝ) :
    Qe (Qa ℝ (Fin n)) (bes A.time t) :=
  dV6 (H := Qa ℝ (Fin n))
    (fun b : {b : A.alS // t ∈ (A.box b).interval.domain} ↦
      bMW (A.box b.val) t b.property) (ezo A t)
theorem f2q (A : apE n X) (t : ℝ) :
    letI := bhP A t
    Qg (𝓡 n) ∞ (bes A.time t) :=
  j4B
    (fun b : {b : A.alS // t ∈ (A.box b).interval.domain} ↦
      bMW (A.box b.val) t b.property) (ezo A t)
    (j4N A t)
theorem iGk (A : apE n X)
    (b : A.alS) (t : ℝ) (ht : t ∈ (A.box b).interval.domain) :
    letI := bhP A t
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (cKJ (A.box b) t ht) :=
  qlg
    (fun b : {b : A.alS // t ∈ (A.box b).interval.domain} ↦
      bMW (A.box b.val) t b.property) (ezo A t)
    (j4N A t) ⟨b, ht⟩ (zqY (A.box b) t ht)
theorem fqs (A : apE n X) (t : ℝ) :
    letI := aHZ A
    letI := bhP A t
    Qn (𝓡 n) (gI n) ∞
      (Subtype.val : bes A.time t → X) := by
  let := aHZ A
  let := bhP A t
  apply (j4D
    (fun b : {b : A.alS // t ∈ (A.box b).interval.domain} ↦
      bMW (A.box b.val) t b.property) (ezo A t)
      (j4N A t) _).mpr
  intro b
  let := aAo (A.box b.val).interval
  exact ((deP A b.val).contMDiff.comp
    (contMDiff_const.prodMk contMDiff_id)).contMDiffOn
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X]
  {time : X → ℝ} {t : ℝ}
def mn0 (L : dVv n X time t) (x : L.carrier) :
    bes time t := ⟨L.tol9 x, L.asE x⟩
theorem qlR (L : dVv n X time t) :
    IsEmbedding (mn0 L) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp L.embedding
theorem zq7 (L : dVv n X time t) :
    Function.Surjective (mn0 L) := by
  intro p
  obtain ⟨x, hx⟩ := L.range_eq.symm ▸ (show p.val ∈ {p | time p = t} from p.property)
  exact ⟨x, Subtype.ext hx⟩
noncomputable def eev (L : dVv n X time t) :
    L.carrier ≃ₜ bes time t :=
  (Equiv.ofBijective (mn0 L)
    ⟨(qlR L).injective, zq7 L⟩).toHomeomorphOfIsInducing
      (qlR L).isInducing
noncomputable def dGB (A : apE n X)
    (L : cCK A) (b : A.alS) (t : ℝ)
    (ht : t ∈ (A.box b).interval.domain) :
    Qi (A.box b).wA (L.slice t).carrier :=
  (bMW (A.box b) t ht).trans
    (eev (L.slice t)).symm.toOpenPartialHomeomorph
theorem j4O (A : apE n X)
    (L : cCK A) (b : A.alS) (t : ℝ)
    (ht : t ∈ (A.box b).interval.domain) (x : (A.box b).wA) :
    dGB A L b t ht x = L.bUe b t ht x := by
  apply (eev (L.slice t)).injective
  change eev (L.slice t)
    ((eev (L.slice t)).symm (cKJ (A.box b) t ht x)) = _
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (L.iBN b t ht x).symm
theorem qlP (A : apE n X)
    (L : cCK A) (t : ℝ) (p : (L.slice t).carrier) :
    ∃ b : {b : A.alS // t ∈ (A.box b).interval.domain},
      p ∈ (dGB A L b.val t b.property).target := by
  obtain ⟨b, hb⟩ := ezo A t (eev (L.slice t) p)
  exact ⟨b, ⟨mem_univ p, hb⟩⟩
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u v
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
theorem eX3 {K L : mO}
    (h : (alD Q hQ a K).domain ⊆
      (alD Q hQ a L).domain) : K.domain ⊆ L.domain := by
  intro t ht
  exact (cmD Q hQ a L t).1
    (h ((cmD Q hQ a K t).2 ht))
theorem qmM {time : X → ℝ} {I K : mO}
    {S : ald n X time I} {T : ayA K}
    {e f : bwn S T} (h : e.curve = f.curve) : e = f := by
  cases e
  cases f
  cases h
  rfl
theorem gNr {time : X → ℝ} {I K : mO}
    {S : ald n X time I} {T : ayA K}
    {C : Type v} [Qc C]
    {e f : a7V S T C} (h : e.tol9 = f.tol9) :
    e = f := by
  cases e
  cases f
  cases h
  rfl
theorem qmN {time : X → ℝ} {I K : mO}
    {S : ald n X time I} {T : ayA K}
    {C : Type v} [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    {e f : auf S T C} (h : e.tol9 = f.tol9) :
    e = f := by
  cases e with
  | mk e he hi =>
    cases f with
    | mk f hf hj =>
      have hef := gNr h
      cases hef
      rfl
noncomputable def ztk (K : mO)
    (e : bwn R.e9 (R.oZ.interval K)) :
    bwn (aLp R.e9 Q hQ a)
      (R.oZ.interval (alD Q hQ a K)) := by
  let P := bI2 R.oZ Q hQ a
  let f := (P.diffeomorph K).symm
  refine {
    adn := cRX Q hQ a K A.interval e.adn
    curve := e.curve ∘ f
    smooth := e.smooth.comp f.contMDiff
    asE := ?_
    a5B := ?_ }
  · intro t
    change afw Q a (R.e9.rW (e.curve (f t))) = t.val
    rw [e.asE]
    change afw Q a (am6 Q a t.val) = t.val
    exact cgv Q hQ a t.val
  · intro t
    rw [mfderiv_comp t (e.smooth.mdifferentiable (by simp) _)
      (f.mdifferentiable (by simp) _)]
    change mfderiv (𝓡∂ 1) (gI n) e.curve (f t)
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) f t
        ((R.oZ.interval (alD Q hQ a K)).apD t)) = _
    rw [P.ijG, map_smul, e.a5B]
    rfl
noncomputable def gNs (K : mO)
    (e : bwn (aLp R.e9 Q hQ a)
      (R.oZ.interval (alD Q hQ a K))) :
    bwn R.e9 (R.oZ.interval K) := by
  let P := bI2 R.oZ Q hQ a
  let f := P.diffeomorph K
  refine {
    adn := eX3 e.adn
    curve := e.curve ∘ f
    smooth := e.smooth.comp f.contMDiff
    asE := ?_
    a5B := ?_ }
  · intro t
    have h := e.asE (f t)
    change afw Q a (R.e9.rW (e.curve (f t))) =
      afw Q a t.val at h
    exact (bLZ Q hQ a).injective h
  · intro t
    rw [mfderiv_comp t (e.smooth.mdifferentiable (by simp) _)
      (f.mdifferentiable (by simp) _)]
    change mfderiv (𝓡∂ 1) (gI n) e.curve (f t)
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) f t
        ((R.oZ.interval K).apD t)) = _
    rw [P.derivative, map_smul, e.a5B]
    change Q • ((1 / Q : ℝ) • R.e9.ajt (e.curve (f t))) = _
    rw [smul_smul, one_div, mul_inv_cancel₀ hQ.ne', one_smul]
    rfl
noncomputable def cUh (K : mO) :
    bwn R.e9 (R.oZ.interval K) ≃
      bwn (aLp R.e9 Q hQ a)
        (R.oZ.interval (alD Q hQ a K)) where
  toFun := ztk K
  invFun := gNs K
  left_inv e := by
    apply qmM
    funext t
    exact congrArg e.curve
      (((bI2 R.oZ Q hQ a).diffeomorph K).symm_apply_apply t)
  right_inv e := by
    apply qmM
    funext t
    exact congrArg e.curve
      (((bI2 R.oZ Q hQ a).diffeomorph K).apply_symm_apply t)
noncomputable def mow {C : Type v} [Qc C]
    (K : mO)
    (e : a7V R.e9 (R.oZ.interval K) C) :
    a7V (aLp R.e9 Q hQ a)
      (R.oZ.interval (alD Q hQ a K)) C := by
  let P := bI2 R.oZ Q hQ a
  let f := (P.diffeomorph K).symm
  refine {
    adn := cRX Q hQ a K A.interval e.adn
    tol9 := fun p ↦ e.tol9 (f p.1, p.2)
    embedding := e.embedding.comp (f.toHomeomorph.prodCongr (Homeomorph.refl C)).isEmbedding
    asE := ?_
    bAu := fun x ↦ (e.bAu x).comp f.contMDiff
    bqJ := ?_ }
  · intro t
    change afw Q a (R.e9.rW (e.tol9 (f t.1, t.2))) = t.1.val
    rw [e.asE]
    exact cgv Q hQ a t.1.val
  · intro t x
    change mfderiv (𝓡∂ 1) (gI n)
      ((fun s ↦ e.tol9 (s, x)) ∘ f) t _ = _
    rw [mfderiv_comp t ((e.bAu x).mdifferentiable (by simp) _)
      (f.mdifferentiable (by simp) _)]
    change mfderiv (𝓡∂ 1) (gI n) (fun s ↦ e.tol9 (s, x)) (f t)
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) f t
        ((R.oZ.interval (alD Q hQ a K)).apD t)) = _
    rw [P.ijG, map_smul, e.bqJ]
    rfl
noncomputable def eX4 {C : Type v} [Qc C]
    (K : mO)
    (e : a7V (aLp R.e9 Q hQ a)
      (R.oZ.interval (alD Q hQ a K)) C) :
    a7V R.e9 (R.oZ.interval K) C := by
  let P := bI2 R.oZ Q hQ a
  let f := P.diffeomorph K
  refine {
    adn := eX3 e.adn
    tol9 := fun p ↦ e.tol9 (f p.1, p.2)
    embedding := e.embedding.comp (f.toHomeomorph.prodCongr (Homeomorph.refl C)).isEmbedding
    asE := ?_
    bAu := fun x ↦ (e.bAu x).comp f.contMDiff
    bqJ := ?_ }
  · intro t
    have h := e.asE (f t.1, t.2)
    change afw Q a (R.e9.rW (e.tol9 (f t.1, t.2))) =
      afw Q a t.1.val at h
    exact (bLZ Q hQ a).injective h
  · intro t x
    change mfderiv (𝓡∂ 1) (gI n)
      ((fun s ↦ e.tol9 (s, x)) ∘ f) t _ = _
    rw [mfderiv_comp t ((e.bAu x).mdifferentiable (by simp) _)
      (f.mdifferentiable (by simp) _)]
    change mfderiv (𝓡∂ 1) (gI n) (fun s ↦ e.tol9 (s, x)) (f t)
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) f t
        ((R.oZ.interval K).apD t)) = _
    rw [P.derivative, map_smul, e.bqJ]
    change Q • ((1 / Q : ℝ) • R.e9.ajt (e.tol9 (f t, x))) = _
    rw [smul_smul, one_div, mul_inv_cancel₀ hQ.ne', one_smul]
noncomputable def b7i (C : Type v) [Qc C]
    (K : mO) :
    a7V R.e9 (R.oZ.interval K) C ≃
      a7V (aLp R.e9 Q hQ a)
        (R.oZ.interval (alD Q hQ a K)) C where
  toFun := mow K
  invFun := eX4 K
  left_inv e := by
    apply gNr
    funext p
    change e.tol9
      (((bI2 R.oZ Q hQ a).diffeomorph K).symm
        (((bI2 R.oZ Q hQ a).diffeomorph K) p.1), p.2) = _
    rw [Diffeomorph.symm_apply_apply]
  right_inv e := by
    apply gNr
    funext p
    change e.tol9
      (((bI2 R.oZ Q hQ a).diffeomorph K)
        (((bI2 R.oZ Q hQ a).diffeomorph K).symm p.1), p.2) = _
    rw [Diffeomorph.apply_symm_apply]
noncomputable def fqx {C : Type v} [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    (K : mO)
    (e : auf (aLp R.e9 Q hQ a)
      (R.oZ.interval (alD Q hQ a K)) C) :
    auf R.e9 (R.oZ.interval K) C := by
  let f := (bI2 R.oZ Q hQ a).diffeomorph K
  let d := f.prodCongr (Diffeomorph.refl (𝓡 n) C ∞)
  refine {
    toa7V := eX4 K e.toa7V
    smooth := e.smooth.comp d.contMDiff
    b09 := ?_ }
  intro p v w h
  apply (d.mfderivToContinuousLinearEquiv (by simp) p).injective
  apply e.b09 (d p)
  change mfderiv (gI n) (gI n) (e.tol9 ∘ d) p v =
    mfderiv (gI n) (gI n) (e.tol9 ∘ d) p w at h
  rw [mfderiv_comp p (e.smooth.mdifferentiable (by simp) _) (d.mdifferentiable (by simp) _)] at h
  exact h
noncomputable def ccz (C : Type v) [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    (K : mO) :
    auf R.e9 (R.oZ.interval K) C ≃
      auf (aLp R.e9 Q hQ a)
        (R.oZ.interval (alD Q hQ a K)) C where
  toFun := f2t K
  invFun := fqx K
  left_inv e := by
    apply qmN
    funext p
    change e.tol9
      (((bI2 R.oZ Q hQ a).diffeomorph K).symm
        (((bI2 R.oZ Q hQ a).diffeomorph K) p.1), p.2) = _
    rw [Diffeomorph.symm_apply_apply]
  right_inv e := by
    apply qmN
    funext p
    change e.tol9
      (((bI2 R.oZ Q hQ a).diffeomorph K)
        (((bI2 R.oZ Q hQ a).diffeomorph K).symm p.1), p.2) = _
    rw [Diffeomorph.apply_symm_apply]
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X]
def bwn.IsMaximal {time : X → ℝ} {I K : mO}
    {F : ald n X time I} (T : a83)
    (γ : bwn F (T.interval K)) : Prop :=
  ∀ (L : mO) (η : bwn F (T.interval L))
    (h : K.domain ⊆ L.domain),
    (∀ t : (T.interval K).Point,
      η.curve (aGP (T.interval K) (T.interval L) h t) = γ.curve t) →
    L.domain ⊆ K.domain
def a7V.IsMaximal {time : X → ℝ} {I K : mO}
    {F : ald n X time I} (T : a83)
    {C : Type v} [Qc C]
    (e : a7V F (T.interval K) C) : Prop :=
  ∀ (L : mO) (f : a7V F (T.interval L) C)
    (h : K.domain ⊆ L.domain),
    (∀ (t : (T.interval K).Point) (x : C),
      f.tol9 (aGP (T.interval K) (T.interval L) h t, x) =
        e.tol9 (t, x)) →
    L.domain ⊆ K.domain
structure eew {time : X → ℝ} {I : mO}
    (F : ald n X time I)
    (S : ∀ t : ℝ, aFQ F t) (T : a83)
    (t : ℝ) (p : (S t).Point) (r : ℝ) (K : mO) where
  radius_pos : 0 < r
  aKG : t ∈ K.domain
  embedding : a7V F (T.interval K) ((S t).abN.ball p r)
  based : embedding.cvJ ⟨t, aKG⟩ (fun x ↦ x.val.val)
variable {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
structure cvL (P : bJN R Q hQ a) where
  cUh : ∀ K : mO,
    bwn R.e9 (R.oZ.interval K) ≃
      bwn P.realization.e9
        (R.oZ.interval (alD Q hQ a K))
  iGt : ∀ (K : mO)
    (γ : bwn R.e9 (R.oZ.interval K))
    (s : (R.oZ.interval (alD Q hQ a K)).Point),
    (cUh K γ).curve s = γ.curve ((P.bQr.diffeomorph K).symm s)
  qmd : ∀ (K : mO)
    (γ : bwn P.realization.e9
      (R.oZ.interval (alD Q hQ a K)))
    (t : (R.oZ.interval K).Point),
    ((cUh K).symm γ).curve t = γ.curve (P.bQr.diffeomorph K t)
  b7i : ∀ (C : Type v) [Qc C] (K : mO),
    a7V R.e9 (R.oZ.interval K) C ≃
      a7V P.realization.e9
        (R.oZ.interval (alD Q hQ a K)) C
  eex : ∀ (C : Type v) [Qc C] (K : mO)
    (e : a7V R.e9 (R.oZ.interval K) C)
    (s : (R.oZ.interval (alD Q hQ a K)).Point) (x : C),
    (b7i C K e).tol9 (s, x) =
      e.tol9 ((P.bQr.diffeomorph K).symm s, x)
  j4S : ∀ (C : Type v) [Qc C] (K : mO)
    (e : a7V P.realization.e9
      (R.oZ.interval (alD Q hQ a K)) C)
    (t : (R.oZ.interval K).Point) (x : C),
    ((b7i C K).symm e).tol9 (t, x) =
      e.tol9 (P.bQr.diffeomorph K t, x)
  ccz : ∀ (C : Type v) [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    (K : mO),
    auf R.e9 (R.oZ.interval K) C ≃
      auf P.realization.e9
        (R.oZ.interval (alD Q hQ a K)) C
  iGu : ∀ (C : Type v) [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    (K : mO)
    (e : auf R.e9 (R.oZ.interval K) C)
    (s : (R.oZ.interval (alD Q hQ a K)).Point) (x : C),
    (ccz C K e).tol9 (s, x) =
      e.tol9 ((P.bQr.diffeomorph K).symm s, x)
  zsk : ∀ (C : Type v) [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    (K : mO)
    (e : auf P.realization.e9
      (R.oZ.interval (alD Q hQ a K)) C)
    (t : (R.oZ.interval K).Point) (x : C),
    ((ccz C K).symm e).tol9 (t, x) =
      e.tol9 (P.bQr.diffeomorph K t, x)
  mog : ∀ (C : Type v) [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    (K : mO)
    (e : auf R.e9 (R.oZ.interval K) C),
    (ccz C K e).toa7V =
      b7i C K e.toa7V
structure qme (P : bJN R Q hQ a)
    (t : ℝ) (p : (R.slices t).Point) (r : ℝ) (K : mO) where
  gNp : ((R.slices t).abN.ball p r) ≃ₜ
    ((P.realization.slices (afw Q a t)).abN.ball
      (P.ag2 t p) (Real.sqrt Q * r))
  zsl : ∀ x, (gNp x).val = P.ag2 t x.val
  fUw : ∀ x, (gNp.symm x).val = (P.ag2 t).symm x.val
  zso : ∀ x, (gNp x).val.val = x.val.val
  j4T :
    eew R.e9 R.slices R.oZ t p r K ≃
      eew P.realization.e9 P.realization.slices
        R.oZ (afw Q a t) (P.ag2 t p)
        (Real.sqrt Q * r) (alD Q hQ a K)
  zsp : ∀ e
    (s : (R.oZ.interval (alD Q hQ a K)).Point) x,
    (j4T e).embedding.tol9 (s, gNp x) =
      e.embedding.tol9 ((P.bQr.diffeomorph K).symm s, x)
  moh : ∀ e (v : (R.oZ.interval K).Point) x,
    (j4T.symm e).embedding.tol9 (v, gNp.symm x) =
      e.embedding.tol9 (P.bQr.diffeomorph K v, x)
  image_eq : ∀ e,
    Set.range (j4T e).embedding.tol9 = Set.range e.embedding.tol9
  moi : ∀ b c : ℝ,
    (alD Q hQ a K).domain =
        Set.Icc (afw Q a b) (afw Q a c) ↔
      K.domain = Set.Icc b c
  moj :
    (alD Q hQ a K).domain =
        Set.Ioc (afw Q a t - (Real.sqrt Q * r) ^ 2) (afw Q a t) ↔
      K.domain = Set.Ioc (t - r ^ 2) t
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
noncomputable def deR (P : bJN R Q hQ a)
    (V : as6 R.e9) : as6 P.realization.e9 :=
  fun p ↦ P.horizontal p (V p)
noncomputable def ccx (Q : ℝ) (γ : ℝ → X) : ℝ → X := fun s ↦ γ (s / Q)
def cC6 (Q : ℝ) (J : Set ℝ) : Set ℝ := (fun τ ↦ Q * τ) '' J
noncomputable def cUg {time : X → ℝ} {I : mO}
    (F : ald n X time I) (γ : ℝ → F.Point) (τ : ℝ) :
    F.Horizontal (γ τ) :=
  F.aou (γ τ)
    (mfderiv 𝓘(ℝ) (gI n) γ τ
      (show TangentSpace 𝓘(ℝ) τ from (1 : ℝ)))
noncomputable def cC7 {time : X → ℝ} {I : mO}
    (F : ald n X time I) (γ : ℝ → F.Point) (J : Set ℝ) (τ : ℝ) :
    F.Horizontal (γ τ) :=
  F.aou (γ τ)
    (mfderivWithin 𝓘(ℝ) (gI n) γ J τ
      (show TangentSpace 𝓘(ℝ) τ from (1 : ℝ)))
structure qma
    (P : bJN R Q hQ a) where
  linearEquiv : ∀ p : R.e9.Point,
    R.e9.Horizontal p ≃L[ℝ] P.realization.e9.Horizontal p
  zsj : ∀ (p : R.e9.Point) (v : R.e9.Horizontal p),
    linearEquiv p v = (1 / Real.sqrt Q : ℝ) • P.horizontal p v
  inner_eq : ∀ (p : R.e9.Point) (v w : R.e9.Horizontal p),
    P.realization.e9.q8.inner p (linearEquiv p v) (linearEquiv p w) =
      R.e9.q8.inner p v w
end PoincareMT
end
section
open CategoryTheory Simplicial
universe u
namespace Poincare.Topology
theorem edF
    (X : TopCat.{u}) [PathConnectedSpace X] (x : X) (n : Nat)
    (hpi : forall k : Nat, 1 <= k -> k <= n + 1 ->
      Subsingleton (HomotopyGroup.Pi k X x)) :
    Function.Injective
      (bX4
        (ModuleCat.of Int (ULift.{u} Int)) X (n + 1) x) := by
  classical
  let Y := TopCat.toSSet.obj X
  let R := ModuleCat.of Int (ULift.{u} Int)
  let C := Y.chainComplex R
  let x0 : Y.obj (Opposite.op (SimplexCategory.mk 0)) := TopCat.toSSetObj₀Equiv.symm x
  have hx0 : TopCat.toSSetObj₀Equiv x0 = x := TopCat.toSSetObj₀Equiv.apply_symm_apply x
  have hconstant (d : Nat) :
      SSet.yonedaEquiv (SSet.const x0 :
        (SSet.stdSimplex.{u}.obj (SimplexCategory.mk d)) ⟶ Y) =
        aPm X d x := by
    apply (X.toSSetObjEquiv _).injective
    ext z
    rw [i82]
    simpa only [aPm, Equiv.apply_symm_apply,
      ContinuousMap.const_apply] using hx0
  obtain ⟨K, r, H, _hcoh, _hconst, n8, htrace, hfix⟩ :=
    adSO X x (n + 1) hpi
  have pointed (s : Y.obj (Opposite.op (SimplexCategory.mk (n + 2)))) :
      Exists fun a : Y.PtSimplex (n + 2) x0 =>
        a.map = SSet.yonedaEquiv.symm (r s) := by
    apply r5E Y (n + 1) x0
    intro j
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, n8, hconstant]
  choose rho adSP using pointed
  have kAw (s : Y.obj (Opposite.op (SimplexCategory.mk (n + 2)))) :
      SSet.yonedaEquiv (rho s).map = r s := by
    rw [adSP, Equiv.apply_symm_apply]
  have adSQ (a : Y.PtSimplex (n + 2) x0) (j : Fin (n + 3)) :
      Y.δ j (SSet.yonedaEquiv a.map) = aPm X (n + 1) x := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.PtSimplex.δ_map, hconstant]
  have jD (a : Y.PtSimplex (n + 2) x0) : rho (SSet.yonedaEquiv a.map) = a := by
    apply SSet.RelativeMorphism.ext
    apply SSet.yonedaEquiv.injective
    rw [kAw, (hfix _ (adSQ a)).1]
  have aAc (s : Y.obj (Opposite.op (SimplexCategory.mk (n + 3)))) :
      Exists fun F : (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 3))) ⟶ Y =>
        forall j : Fin (n + 4), SSet.stdSimplex.δ j ≫ F = (rho (Y.δ j s)).map := by
    obtain ⟨s', _F, hs', _hF⟩ := adSR
      X (n + 1) r H (fun t => (K (n + 1) le_rfl t).toContinuousMap) htrace s
    refine ⟨SSet.yonedaEquiv.symm s', ?_⟩
    intro j
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hs', kAw]
  let cycle (p : GenLoop (Fin (n + 2)) X x) : R ⟶ C.cycles (n + 2) :=
    C.liftCycles (Y.ιChainComplex (bzB X p) -
      Y.ιChainComplex (aPm X (n + 2) x)) (n + 1) (by simp)
      (i84 R Y (bzB X p)
        (aPm X (n + 2) x)
        (fun j => (cFA X p j).trans
          (g2T X x j).symm))
  have bap (p : GenLoop (Fin (n + 2)) X x) :
      cycle p ≫ C.iCycles (n + 2) = Y.ιChainComplex (bzB X p) -
        Y.ιChainComplex (aPm X (n + 2) x) := by
    simp only [cycle, HomologicalComplex.liftCycles_i]
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  intro p q hpq
  change cycle p ≫ C.homologyπ (n + 2) = cycle q ≫ C.homologyπ (n + 2) at hpq
  let a := rho (bzB X p)
  let b := rho (bzB X q)
  have ha : SSet.yonedaEquiv a.map = bzB X p :=
    (kAw _).trans ((hfix _ (cFA X p)).1)
  have hb : SSet.yonedaEquiv b.map = bzB X q :=
    (kAw _).trans ((hfix _ (cFA X q)).1)
  have ctp := adSz X n x0 rho jD aAc
    a b (cycle p) (cycle q)
    (by rw [ha, hconstant]; exact bap p)
    (by rw [hb, hconstant]; exact bap q) hpq
  have i85 : GenLoop.Homotopic
      (d1v X (n + 1) x0 a)
      (d1v X (n + 1) x0 b) := Quotient.exact ctp
  change ContinuousMap.HomotopicRel
    (d1v X (n + 1) x0 a).val
    (d1v X (n + 1) x0 b).val (Cube.boundary (Fin (n + 2))) at i85
  rw [fAr, fAr] at i85
  have r5I := (adSS (n + 2)
    (fAq (n + 2)) (eFF (n + 2)).1
    (eFF (n + 2)).2
    (X.toSSetObjEquiv _ (SSet.yonedaEquiv a.map))
    (X.toSSetObjEquiv _ (SSet.yonedaEquiv b.map))).mp i85
  rw [ha, hb] at r5I
  obtain ⟨J⟩ := r5I
  let e := Classical.choose (cFz (n + 2))
  let eC : C((Fin (n + 2) -> unitInterval), stdSimplex Real (Fin (n + 3))) :=
    ⟨e.symm, e.symm.continuous⟩
  have anH : (X.toSSetObjEquiv _ (bzB X p)).comp eC = p.val := by
    simp only [bzB, Equiv.apply_symm_apply]
    ext t
    exact congrArg p (e.apply_symm_apply t)
  have abR : (X.toSSetObjEquiv _ (bzB X q)).comp eC = q.val := by
    simp only [bzB, Equiv.apply_symm_apply]
    ext t
    exact congrArg q (e.apply_symm_apply t)
  apply _root_.Quotient.sound
  refine ⟨{ toHomotopy := (J.toHomotopy.compContinuousMap eC).cast anH abR
            prop' := ?_ }⟩
  intro time t ht
  have fq : Exists fun i : Fin (n + 3) => e.symm t i = 0 := by
    apply (Classical.choose_spec (cFz (n + 2))
      (e.symm t)).mpr
    change e (e.symm t) ∈ Cube.boundary (Fin (n + 2))
    simpa only [e.apply_symm_apply] using ht
  change J (time, e.symm t) = p t
  exact (J.eq_fst time fq).trans (DFunLike.congr_fun anH t)
end Poincare.Topology
end
section
open CategoryTheory Limits Set Topology
open scoped Simplicial Topology unitInterval
universe w v u
namespace Poincare.Topology
theorem fpd (X : TopCat.{w})
    [PathConnectedSpace X] (x : X) (n : ℕ)
    (hpi : ∀ (k : ℕ), 1 ≤ k → k ≤ n → Subsingleton (HomotopyGroup.Pi k X x)) :
    Function.Surjective
      (bX4 (ModuleCat.of ℤ (ULift.{w} ℤ)) X n x) := by
  classical
  let R := ModuleCat.of ℤ (ULift.{w} ℤ)
  let Y := TopCat.toSSet.obj X
  obtain ⟨K, r, H, _hcoh, n8, htrace⟩ :=
    adSX X x n hpi
  let F := r5H R X n x
  let S := F.range.toAddSubgroup'
  let c (s : Y _⦋n + 1⦌) := bRy R X (r s) x (n8 s)
  have hc (s : Y _⦋n + 1⦌) : c s ∈ S := by
    obtain ⟨p, hp⟩ := adSY
      X n (r s) x (n8 s)
    change Multiplicative.ofAdd (c s) ∈ F.range
    apply MonoidHom.mem_range.mpr
    refine ⟨⟦p⟧, ?_⟩
    change Multiplicative.ofAdd (b34 R X p) =
      Multiplicative.ofAdd (c s)
    congr 1
    simp only [b34, c, hp]
  intro h
  obtain ⟨z, hz, hzh⟩ := adSZ Y n h
  have hf := adS0 R X x r H
    (K n (Nat.le_refl n)) n8 htrace z hz
  obtain ⟨a, ha⟩ := adS1 Y (n + 1) z
  let D : (Y.chainComplex R).X (n + 1) ⟶
      (Y.chainComplex R).homology (n + 1) :=
    _root_.CategoryTheory.Limits.Sigma.desc (fun s => bRy R X (r s) x (n8 s))
  have hf' :
      (Y.chainComplex R).liftCycles z n (by simp) hz ≫
          (Y.chainComplex R).homologyπ (n + 1) = z ≫ D := by
    simpa only [D] using hf
  have hsum : h = ∑ s ∈ a.support, a s • c s := by
    rw [← hzh, hf', ha]
    rw [Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Preadditive.zsmul_comp]
    change a j • (Sigma.ι (fun _ => R) j ≫
      _root_.CategoryTheory.Limits.Sigma.desc (fun s => bRy R X (r s) x (n8 s))) = _
    congr 1
    exact Sigma.ι_desc _ _
  have hh : h ∈ S := by
    rw [hsum]
    exact S.sum_mem fun s hs => S.zsmul_mem (hc s) (a s)
  obtain ⟨q, hq⟩ := MonoidHom.mem_range.mp hh
  exact ⟨q, congrArg Multiplicative.toAdd hq⟩
theorem ghO (X : TopCat.{w})
    [PathConnectedSpace X] (x : X) (n : ℕ)
    (hpi : ∀ (k : ℕ), 1 ≤ k → k ≤ n + 1 → Subsingleton (HomotopyGroup.Pi k X x)) :
    IsZero ((TopCat.toSSet.obj X).homology
      (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1)) := by
  let R := ModuleCat.of ℤ (ULift.{w} ℤ)
  let M := (TopCat.toSSet.obj X).homology R (n + 1)
  let e := frI M
  have hs := fpd X x n
    (fun k hk hkn => hpi k hk (Nat.le_trans hkn (Nat.le_succ n)))
  let := hpi (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_refl _)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, hp⟩ := hs (e.symm a)
  obtain ⟨q, hq⟩ := hs (e.symm b)
  apply e.symm.injective
  rw [← hp, ← hq, Subsingleton.elim p q]
theorem g2U (X : TopCat.{w}) [SimplyConnectedSpace X] :
    IsZero ((TopCat.toSSet.obj X).homology
      (ModuleCat.of ℤ (ULift.{w} ℤ)) 1) := by
  let x : X := Classical.choice (inferInstance : Nonempty X)
  apply ghO X x 0
  intro k hk hk1
  have hk' : k = 1 := by omega
  subst k
  exact ⟨fun p q => HomotopyGroup.pi1EquivFundamentalGroup.injective
    (Subsingleton.elim _ _)⟩
end Poincare.Topology
end
section
noncomputable section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bYr
open PoincareMT
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem iJZ (A : Set vG) (x : vG) :
    x ∈ Neg.neg '' A ↔ -x ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [neg_neg] using hy
  · intro hx
    exact ⟨-x, hx, neg_neg x⟩
theorem j9c (b : Qi E3 vG)
    (x : vG) :
    x ∈ a2a b ↔
      x ∉ b '' Metric.ball 0 1 ∧ -x ∉ b '' Metric.ball 0 1 := by
  simp only [a2a, mem_compl_iff, mem_union, iJZ, not_or]
theorem myb (b : Qi E3 vG)
    (x : vG) : -x ∈ a2a b ↔ x ∈ a2a b := by
  simp only [j9c, neg_neg, and_comm]
theorem iJY
    {p : akp} (a : vG) (ha : Quotient.mk' a = p)
    (b : Qi E3 vG) (hb0 : b 0 = a)
    {x : vG} (hx : x ∈ a2a b) : Quotient.mk' x ≠ p := by
  have haA : a ∈ b '' Metric.ball 0 1 :=
    hb0 ▸ mem_image_of_mem b (Metric.mem_ball_self (by norm_num))
  intro hxp
  rcases Quotient.exact (hxp.trans ha.symm) with h | h
  · exact ((j9c b x).mp hx).1 (h.symm ▸ haA)
  · exact ((j9c b x).mp hx).2 (by simpa only [h, neg_neg] using haA)
theorem qCg
    (b : Qi E3 vG)
    (hbs : Metric.closedBall 0 1 ⊆ b.source)
    (hBB : Disjoint (b '' Metric.closedBall 0 1)
      (Neg.neg '' (b '' Metric.closedBall 0 1))) :
    Qm (a2a b) ∧
    interior (a2a b) =
      (b '' Metric.closedBall 0 1 ∪ Neg.neg '' (b '' Metric.closedBall 0 1))ᶜ ∧
    closure (interior (a2a b)) = a2a b ∧
    frontier (a2a b) =
      b '' Metric.sphere 0 1 ∪ Neg.neg '' (b '' Metric.sphere 0 1) := by
  let A := b '' Metric.ball 0 1
  let B := b '' Metric.closedBall 0 1
  have hBc : Qm B := (isCompact_closedBall (0 : E3) 1).image_of_continuousOn
    (b.continuousOn.mono hbs)
  have hA : IsOpen A :=
    b.isOpen_image_of_subset_source Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hbs)
  have hnA : IsOpen (Neg.neg '' A) := (Homeomorph.neg vG).isOpenMap _ hA
  have hK : IsClosed (a2a b) := (hA.union hnA).isClosed_compl
  have hiB : interior B = A := (b.cbD hbs rfl).symm
  have hfB : frontier B = b '' Metric.sphere 0 1 := (b.bF5 hbs rfl).symm
  have ctP : closure A = B := by
    have h := (b.fqD
      (D := Metric.ball (0 : E3) 1) Metric.isOpen_ball
      (by simpa only [closure_ball (0 : E3) (by norm_num : (1 : ℝ) ≠ 0)] using
        isCompact_closedBall                     (0 : E3) 1)
      (by simpa only [closure_ball (0 : E3) (by norm_num : (1 : ℝ) ≠ 0)] using hbs)).2.2.1
    simpa only [closure_ball (0 : E3) (by norm_num : (1 : ℝ) ≠ 0)] using h
  have z2m : closure (Neg.neg '' A) = Neg.neg '' B := by
    have h : Neg.neg '' closure A = closure (Neg.neg '' A) :=
      (Homeomorph.neg vG).image_closure A
    rw [ctP] at h
    exact h.symm
  have z2n : IsClosed (Neg.neg '' B) :=
    ((Homeomorph.neg vG).isClosedMap _ hBc.isClosed)
  have z2o : interior (Neg.neg '' B) = Neg.neg '' A := by
    have h : Neg.neg '' interior B = interior (Neg.neg '' B) :=
      (Homeomorph.neg vG).image_interior B
    rw [hiB] at h
    exact h.symm
  have hiK : interior (a2a b) = (B ∪ Neg.neg '' B)ᶜ := by
    rw [a2a, interior_compl, closure_union, ctP, z2m]
  have l7 : closure (interior (a2a b)) = a2a b := by
    rw [hiK, closure_compl, interior_union_of_disjoint_closure
      (by simpa only [hBc.isClosed.closure_eq, z2n.closure_eq] using hBB), hiB, z2o]
    rfl
  refine ⟨hK.isCompact, hiK, l7, ?_⟩
  rw [hK.frontier_eq, hiK, ← hfB, hBc.isClosed.frontier_eq, hiB]
  have hAB : A ⊆ B := image_mono Metric.ball_subset_closedBall
  ext x
  simp only [a2a, Set.mem_sdiff, mem_compl_iff, mem_union,
    iJZ]
  have hdis (hx : x ∈ B) (hnx : -x ∈ B) : False :=
    disjoint_left.mp hBB hx ((iJZ B x).mpr hnx)
  have aKY (hx : x ∈ A) (hnx : -x ∈ B) : False := hdis (hAB hx) hnx
  have afwl (hx : x ∈ B) (hnx : -x ∈ A) : False := hdis hx (hAB hnx)
  change (¬(x ∈ A ∨ -x ∈ A) ∧ ¬¬(x ∈ B ∨ -x ∈ B)) ↔
    (x ∈ B ∧ x ∉ A) ∨ (-x ∈ B ∧ -x ∉ A)
  tauto
section z2p
variable {M : Type u} [Qc M] [Qe E3 M] [T2Space M]
  {p : akp} {U : Set M}
  (S : ata M p U)
theorem z2q
    {K : Set vG} (hK : Qm K)
    (hp : ∀ x ∈ K, Quotient.mk' x ≠ p)
    (hneg : ∀ x, -x ∈ K ↔ x ∈ K)
    (l7 : closure (interior K) = K) :
    Qm (S.cover '' K) ∧
    interior (S.cover '' K) = S.cover '' interior K ∧
    closure (interior (S.cover '' K)) = S.cover '' K ∧
    frontier (S.cover '' K) = S.cover '' frontier K ∧
    (∀ x, Quotient.mk' x ≠ p → (S.cover x ∈ S.cover '' K ↔ x ∈ K)) ∧
    (∀ x, Quotient.mk' x ≠ p →
      (S.cover x ∈ interior (S.cover '' K) ↔ x ∈ interior K)) := by
  have hSc : Qv S.cover K := S.aHq.contMDiffOn.continuousOn.mono hp
  have hTc : Qm (S.cover '' K) := hK.image_of_continuousOn hSc
  have hmem (x : vG) (hxp : Quotient.mk' x ≠ p) :
      S.cover x ∈ S.cover '' K ↔ x ∈ K := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      rcases (S.fibers y x (hp y hy) hxp).mp hyx with h | h
      · exact h ▸ hy
      · exact (hneg x).mp (h ▸ hy)
    · exact mem_image_of_mem S.cover
  let v : bev p → vG := Subtype.val
  let f : bev p → M := fun x => S.cover x
  have hv : Jf v :=
    (myc p).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hf : Jf f :=
    S.iJ1.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
      S.dHj
  have hpre : f ⁻¹' (S.cover '' K) = v ⁻¹' K := by
    ext x
    exact hmem x x.property
  have iJ2 : f ⁻¹' interior (S.cover '' K) = v ⁻¹' interior K := by
    rw [hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous, hpre,
      ← hv.isOpenMap.preimage_interior_eq_interior_preimage hv.continuous]
  have hi (x : vG) (hxp : Quotient.mk' x ≠ p) :
      S.cover x ∈ interior (S.cover '' K) ↔ x ∈ interior K :=
    Set.ext_iff.mp iJ2 (⟨x, hxp⟩ : bev p)
  have gqC : interior (S.cover '' K) = S.cover '' interior K := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := interior_subset hy
      exact ⟨x, (hi x (hp x hx)).mp hy, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hi x (hp x (interior_subset hx))).mpr hx
  have z2r : closure (interior (S.cover '' K)) = S.cover '' K := by
    apply Subset.antisymm hTc.isClosed.closure_interior_subset
    rw [gqC]
    have h := (l7.symm ▸ hSc).image_closure
    simpa only [l7] using h
  have cW : frontier (S.cover '' K) = S.cover '' frontier K := by
    have dMe : f ⁻¹' frontier (S.cover '' K) = v ⁻¹' frontier K := by
      rw [hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous, hpre,
        ← hv.isOpenMap.preimage_frontier_eq_frontier_preimage hv.continuous]
    apply Subset.antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hTc.isClosed.frontier_subset hy
      exact ⟨x, (Set.ext_iff.mp dMe (⟨x, hp x hx⟩ : bev p)).mp hy, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (Set.ext_iff.mp dMe
        (⟨x, hp x (hK.isClosed.frontier_subset hx)⟩ : bev p)).mpr hx
  exact ⟨hTc, gqC, z2r, cW, hmem, hi⟩
theorem iJX
    (a : vG) (ha : Quotient.mk' a = p)
    (b : Qi E3 vG)
    (hbs : Metric.closedBall 0 1 ⊆ b.source) (hb0 : b 0 = a)
    (hBB : Disjoint (b '' Metric.closedBall 0 1)
      (Neg.neg '' (b '' Metric.closedBall 0 1))) :
    Qm (S.cover '' a2a b) ∧
    interior (S.cover '' a2a b) =
      S.cover '' (b '' Metric.closedBall 0 1 ∪ Neg.neg '' (b '' Metric.closedBall 0 1))ᶜ ∧
    closure (interior (S.cover '' a2a b)) =
      S.cover '' a2a b ∧
    frontier (S.cover '' a2a b) = S.cover '' (b '' Metric.sphere 0 1) ∧
    (∀ x, Quotient.mk' x ≠ p →
      (S.cover x ∈ S.cover '' a2a b ↔ x ∈ a2a b)) ∧
    (∀ x, Quotient.mk' x ≠ p →
      (S.cover x ∈ interior (S.cover '' a2a b) ↔
        x ∈ (b '' Metric.closedBall 0 1 ∪ Neg.neg '' (b '' Metric.closedBall 0 1))ᶜ)) := by
  obtain ⟨hK, hiK, l7, hfK⟩ := qCg b hbs hBB
  have hp {x : vG} (hx : x ∈ a2a b) : Quotient.mk' x ≠ p :=
    iJY a ha b hb0 hx
  obtain ⟨hT, hiT, iJ3, hfT, hmem, hi⟩ :=
    z2q S hK (fun _ hx => hp hx)
      (myb b) l7
  have fq : S.cover '' (Neg.neg '' (b '' Metric.sphere 0 1)) =
      S.cover '' (b '' Metric.sphere 0 1) := by
    have hsp : b '' Metric.sphere 0 1 ⊆ a2a b :=
      (show b '' Metric.sphere 0 1 ⊆ frontier (a2a b) from
        fun _ hx => hfK.symm.subset (Or.inl hx)).trans hK.isClosed.frontier_subset
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (S.fibers x (-x) (hp (hsp hx))
        (hp ((myb b x).mpr (hsp hx)))).mpr
          (Or.inr (neg_neg x).symm)⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨-x, mem_image_of_mem Neg.neg hx,
        (S.fibers (-x) x (hp ((myb b x).mpr (hsp hx)))
          (hp (hsp hx))).mpr (Or.inr rfl)⟩
  refine ⟨hT, ?_, iJ3, ?_, hmem, ?_⟩
  · rw [hiT, hiK]
  · rw [hfT, hfK, image_union, fq, union_self]
  · intro x hxp
    rw [← hiK]
    exact hi x hxp
theorem z11
    (a : vG) (ha : Quotient.mk' a = p)
    (b : Qi E3 vG)
    (hb : Qd (𝓡 3) (𝓡 3) ∞ b b.source)
    (hbi : Qd (𝓡 3) (𝓡 3) ∞ b.symm b.target)
    (hb0 : b 0 = a) {δ : ℝ} (hδ : 0 < δ)
    (hbs : Metric.ball 0 (Real.exp δ) ⊆ b.source)
    (hBB : Disjoint (b '' Metric.ball 0 (Real.exp δ))
      (Neg.neg '' (b '' Metric.ball 0 (Real.exp δ)))) :
    ∃ c : Qi e8 M,
      c.source = univ ×ˢ Ioo (-δ) δ ∧
      Qd CylModel (𝓡 3) ∞ c c.source ∧
      Qd (𝓡 3) CylModel ∞ c.symm c.target ∧
      (∀ z ∈ c.source, c z = S.cover (b (Real.exp z.2 • (z.1 : E3)))) ∧
      frontier (S.cover '' a2a b) =
        range (fun q : aZ => c (q, 0)) ∧
      (∀ y ∈ c.target, y ∈ S.cover '' a2a b ↔ 0 ≤ (c.symm y).2) ∧
      (∀ y ∈ c.target,
        y ∈ interior (S.cover '' a2a b) ↔ 0 < (c.symm y).2) ∧
      c.target ⊆ U := by
  let : Nonempty e8 := ⟨(Poincare.Topology.by8 0, 0)⟩
  let R := Metric.ball (0 : E3) (Real.exp δ)
  let V : Opens e8 :=
    ⟨univ ×ˢ Ioo (-δ) δ, isOpen_univ.prod isOpen_Ioo⟩
  let radial : e8 → E3 := fun z => Real.exp z.2 • (z.1 : E3)
  have hrad (z : e8) : ‖radial z‖ = Real.exp z.2 := by
    simp [radial, norm_smul, Real.norm_eq_abs, Real.abs_exp]
  have bGQ (z : e8) (hz : z ∈ V) : radial z ∈ R := by
    rw [Metric.mem_ball, dist_zero_right, hrad]
    exact Real.exp_lt_exp.mpr hz.2.2
  have cQ : Metric.closedBall (0 : E3) 1 ⊆ R :=
    Metric.closedBall_subset_ball (Real.one_lt_exp_iff.mpr hδ)
  have bu8 : Metric.closedBall (0 : E3) 1 ⊆ b.source := cQ.trans hbs
  have guG : Disjoint (b '' Metric.closedBall 0 1)
      (Neg.neg '' (b '' Metric.closedBall 0 1)) :=
    hBB.mono (image_mono cQ) (image_mono (image_mono cQ))
  have hp (z : e8) (hz : z ∈ V) : Quotient.mk' (b (radial z)) ≠ p := by
    intro hzp
    rcases Quotient.exact (hzp.trans ha.symm) with h | h
    · have heq : radial z = 0 := b.injOn (hbs (bGQ z hz)) (bu8 (by simp)) (h.trans hb0.symm)
      exact smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere z.1) heq
    · have haR : a ∈ b '' R := hb0 ▸ mem_image_of_mem b (cQ (by simp))
      exact disjoint_left.mp hBB (mem_image_of_mem b (bGQ z hz)) ⟨a, haR, h.symm⟩
  let f : e8 → M := fun z => S.cover (b (radial z))
  have z2s : Function.Injective radial := by
    intro z w hzw
    apply Poincare.bBi.injective
    exact Subtype.ext hzw
  have hinj : InjOn f V := by
    intro z hz w hw hzw
    rcases (S.fibers _ _ (hp z hz) (hp w hw)).mp hzw with h | h
    · exact z2s (b.injOn (hbs (bGQ z hz)) (hbs (bGQ w hw)) h)
    · exact False.elim (disjoint_left.mp hBB (mem_image_of_mem b (bGQ z hz))
        ⟨b (radial w), mem_image_of_mem b (bGQ w hw), h.symm⟩)
  have z2t : IsLocalDiffeomorph CylModel (𝓡 3) ∞ radial := by
    intro z
    exact (Poincare.bBi.isLocalDiffeomorph z).comp
      (𝓡 3) E3 (Poincare.auM (𝓡 3)
        Poincare.a4O (Poincare.bBi z))
  let B : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 vG ∞ := {
    toPartialEquiv := b.toPartialEquiv
    open_source := b.open_source
    open_target := b.open_target
    contMDiffOn_toFun := hb
    contMDiffOn_invFun := hbi }
  have hloc (z : e8) (hz : z ∈ V) :
      IsLocalDiffeomorphAt CylModel (𝓡 3) ∞ f z := by
    have z2u : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ b (radial z) :=
      ⟨B, hbs (bGQ z hz), fun _ _ => rfl⟩
    exact (z2t z).comp (𝓡 3) M
      (z2u.comp (𝓡 3) M (S.aHq ⟨b (radial z), hp z hz⟩))
  have kVl : IsLocalDiffeomorph CylModel (𝓡 3) ∞ (fun z : V => f z) := by
    intro z
    exact (Poincare.auM CylModel V z).comp (𝓡 3) M
      (hloc z z.property)
  let e : Qi e8 M :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f V)
      (fun z hz => (hloc z hz).contMDiffAt.continuousAt.continuousWithinAt)
      kVl.isOpenMap V.isOpen
  have hes : e.source = univ ×ˢ Ioo (-δ) δ := rfl
  have heq (z : e8) : e z = S.cover (b (radial z)) := rfl
  have he : Qd CylModel (𝓡 3) ∞ e e.source :=
    fun z hz => (hloc z hz).contMDiffAt.contMDiffWithinAt
  have hei : Qd (𝓡 3) CylModel ∞ e.symm e.target := by
    intro y hy
    let z := e.symm y
    have hz : z ∈ V := e.map_target hy
    have hf := hloc z hz
    have hfy : f z = y := e.right_inv hy
    have acP : e.symm =ᶠ[𝓝 y] hf.localInverse := by
      have hc : Jb e.symm y := e.continuousAt_symm hy
      filter_upwards [e.open_target.mem_nhds hy,
        hc.preimage_mem_nhds (hf.localInverse.open_target.mem_nhds
          hf.localInverse_mem_target)] with x hx aJB
      exact (hf.localInverse_left_inv aJB).symm.trans
        (congrArg hf.localInverse (e.right_inv hx))
    have hi : Qf (𝓡 3) CylModel ∞ hf.localInverse y := by
      rw [← hfy]
      exact hf.localInverse_contMDiffAt
    exact (hi.congr_of_eventuallyEq acP).contMDiffWithinAt
  obtain ⟨_, _, _, cW, hmem, hinterior⟩ :=
    iJX S a ha b bu8 hb0 guG
  have j9d (z : e8) (hz : z ∈ V) :
      -b (radial z) ∉ b '' Metric.closedBall 0 1 := by
    intro h
    exact disjoint_left.mp hBB (mem_image_of_mem b (bGQ z hz))
      ((iJZ (b '' R) (b (radial z))).mpr (image_mono cQ h))
  have z2v (z : e8) (hz : z ∈ V) :
      b (radial z) ∈ b '' Metric.ball 0 1 ↔ z.2 < 0 := by
    constructor
    · rintro ⟨w, hw, heq⟩
      have hwr := b.injOn (bu8 (Metric.ball_subset_closedBall hw)) (hbs (bGQ z hz)) heq
      have hn := mem_ball_zero_iff.mp (hwr ▸ hw)
      rw [hrad] at hn
      exact Real.exp_lt_one_iff.mp hn
    · intro hz0
      exact mem_image_of_mem b (by rw [mem_ball_zero_iff, hrad]; exact Real.exp_lt_one_iff.mpr hz0)
  have z2w (z : e8) (hz : z ∈ V) :
      b (radial z) ∈ b '' Metric.closedBall 0 1 ↔ z.2 ≤ 0 := by
    constructor
    · rintro ⟨w, hw, heq⟩
      have hwr := b.injOn (bu8 hw) (hbs (bGQ z hz)) heq
      have hn := mem_closedBall_zero_iff.mp (hwr ▸ hw)
      rw [hrad] at hn
      exact Real.exp_le_one_iff.mp hn
    · intro hz0
      exact mem_image_of_mem b (by rw [mem_closedBall_zero_iff, hrad]; exact Real.exp_le_one_iff.mpr hz0)
  have kH (z : e8) (hz : z ∈ V) :
      e z ∈ S.cover '' a2a b ↔ 0 ≤ z.2 := by
    rw [heq, hmem _ (hp z hz), j9c, z2v z hz]
    have hn : -b (radial z) ∉ b '' Metric.ball 0 1 :=
      fun h => j9d z hz (image_mono Metric.ball_subset_closedBall h)
    simp only [hn, not_false_eq_true, and_true, not_lt]
  have mxS (z : e8) (hz : z ∈ V) :
      e z ∈ interior (S.cover '' a2a b) ↔ 0 < z.2 := by
    rw [heq, hinterior _ (hp z hz)]
    simp only [mem_compl_iff, mem_union, iJZ, z2w z hz, j9d z hz,
      or_false, not_le]
  refine ⟨e, hes, he, hei, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [cW]
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨z, hz⟩, by simp [heq, radial]⟩
    · rintro ⟨q, rfl⟩
      exact ⟨b q, mem_image_of_mem b q.property, by simp [heq, radial]⟩
  · intro y hy
    have h := kH (e.symm y) (e.map_target hy)
    rwa [e.right_inv hy] at h
  · intro y hy
    have h := mxS (e.symm y) (e.map_target hy)
    rwa [e.right_inv hy] at h
  · intro y hy
    have h := S.image_eq.subset (mem_image_of_mem S.cover (hp (e.symm y) (e.map_target hy)))
    change e (e.symm y) ∈ U at h
    rwa [e.right_inv hy] at h
end z2p
end PoincareMT.bYr
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.ata
local notation "E3" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M] [Qe E3 M] [T2Space M]
  {p : akp} {U : Set M}
  (S : ata M p U)
theorem z2D {K : Set M} (hK : Qm K) (hKU : K ⊆ U)
    (l7 : closure (interior K) = K) :
    let L := {q : vG | Quotient.mk' q ≠ p ∧ S.cover q ∈ K}
    Qm L ∧ S.cover '' L = K ∧
      interior L = {q : vG | Quotient.mk' q ≠ p ∧ S.cover q ∈ interior K} ∧
      frontier L = {q : vG | Quotient.mk' q ≠ p ∧ S.cover q ∈ frontier K} ∧
      closure (interior L) = L ∧
      ∀ q : vG, -q ∈ L ↔ q ∈ L := by
  let L := {q : vG | Quotient.mk' q ≠ p ∧ S.cover q ∈ K}
  have hL : Qm L := S.qCk hK hKU
  have himage : S.cover '' L = K := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      exact hq.2
    · intro x hx
      obtain ⟨q, hq, rfl⟩ := S.image_eq.superset (hKU hx)
      exact ⟨q, ⟨hq, hx⟩, rfl⟩
  let v : bev p → vG := Subtype.val
  let f : bev p → M := fun q => S.cover q
  have hv : Jf v :=
    (myc p).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hf : Jf f :=
    S.iJ1.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
      S.dHj
  have hpre : v ⁻¹' L = f ⁻¹' K := by
    ext q
    exact and_iff_right q.property
  have iJ2 : v ⁻¹' interior L = f ⁻¹' interior K := by
    rw [hv.isOpenMap.preimage_interior_eq_interior_preimage hv.continuous, hpre,
      ← hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous]
  have hi : interior L =
      {q : vG | Quotient.mk' q ≠ p ∧ S.cover q ∈ interior K} := by
    ext q
    constructor
    · intro hq
      have hp : Quotient.mk' q ≠ p := (interior_subset hq).1
      exact ⟨hp, (Set.ext_iff.mp iJ2 ⟨q, hp⟩).mp hq⟩
    · rintro ⟨hp, hq⟩
      exact (Set.ext_iff.mp iJ2 ⟨q, hp⟩).mpr hq
  have cW : frontier L =
      {q : vG | Quotient.mk' q ≠ p ∧ S.cover q ∈ frontier K} := by
    rw [hL.isClosed.frontier_eq, hi, hK.isClosed.frontier_eq]
    ext q
    simp only [L, mem_sdiff, mem_ofPred_eq]
    tauto
  have jwD : v ⁻¹' closure (interior L) = f ⁻¹' K := by
    rw [hv.isOpenMap.preimage_closure_eq_closure_preimage hv.continuous, iJ2,
      ← hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous, l7]
  have hreg : closure (interior L) = L := by
    apply Subset.antisymm hL.isClosed.closure_interior_subset
    intro q hq
    exact (Set.ext_iff.mp jwD ⟨q, hq.1⟩).mpr hq.2
  refine ⟨hL, himage, hi, cW, hreg, ?_⟩
  intro q
  have hp : (Quotient.mk' (-q) : akp) = Quotient.mk' q :=
    Quotient.sound (Or.inr rfl)
  constructor
  · rintro ⟨hq, hqK⟩
    have hq' : Quotient.mk' q ≠ p := hp ▸ hq
    exact ⟨hq', ((S.fibers (-q) q hq hq').mpr (Or.inr rfl)) ▸ hqK⟩
  · rintro ⟨hq, hqK⟩
    have hq' : Quotient.mk' (-q) ≠ p := hp.symm ▸ hq
    exact ⟨hq', ((S.fibers (-q) q hq' hq).mpr (Or.inr rfl)).symm ▸ hqK⟩
end PoincareMT.ata
end
section
noncomputable section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.ata
local notation "E3" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M] [Qe E3 M]
  {p : akp} {U : Set M}
  (S : ata M p U)
theorem z1Y
    (a : vG) (ha : Quotient.mk' a = p)
    {K : Set M} (hK : Qm K) (hKU : K ⊆ U) :
    ∃ b : Qi E3 vG,
      b.source = univ ∧ b 0 = a ∧
      Qd (𝓡 3) (𝓡 3) ∞ b b.source ∧
      Qd (𝓡 3) (𝓡 3) ∞ b.symm b.target ∧
      Disjoint (b '' Metric.closedBall 0 1) (Neg.neg '' (b '' Metric.closedBall 0 1)) ∧
      ∀ x ∈ b '' Metric.closedBall 0 1, Quotient.mk' x ≠ p → S.cover x ∉ K := by
  let L := {x : vG | Quotient.mk' x ≠ p ∧ S.cover x ∈ K}
  have hL : Qm L := S.qCk hK hKU
  have haL : a ∉ L := fun h => h.1 ha
  obtain ⟨V, W, hV, hW, haV, hnW, hVW⟩ :=
    t2_separation (ne_neg_of_mem_unit_sphere ℝ a)
  let O := V ∩ Neg.neg ⁻¹' W ∩ Lᶜ
  have hO : IsOpen O := (hV.inter (hW.preimage continuous_neg)).inter hL.isClosed.isOpen_compl
  have haO : a ∈ O := ⟨⟨haV, hnW⟩, haL⟩
  let e := (bUE.bhW (-a)).symm
  have hes : e.source = univ := bUE.iJ5 (-a)
  have he0 : e 0 = a := by simp [e]
  have hec : Je e := continuousOn_univ.mp (hes ▸ e.continuousOn)
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hO.preimage hec).mem_nhds (show (0 : E3) ∈ e ⁻¹' O by rwa [mem_preimage, he0]))
  let d := (Homeomorph.smulOfNeZero r hr.ne' : E3 ≃ₜ E3).toOpenPartialHomeomorph
  let b := d.trans e
  have hbs : b.source = univ := by simp [b, d, hes]
  have hb0 : b 0 = a := by change e (r • 0) = a; simpa using he0
  have hd : Qn (𝓡 3) (𝓡 3) ∞ d := by
    change Qn (𝓡 3) (𝓡 3) ∞ (fun x : E3 => r • x)
    exact ((contDiff_const : Qo ℝ ∞ (fun _ : E3 => r)).smul contDiff_id).contMDiff
  have hdi : Qn (𝓡 3) (𝓡 3) ∞ d.symm := by
    change Qn (𝓡 3) (𝓡 3) ∞ (fun x : E3 => r⁻¹ • x)
    exact ((contDiff_const : Qo ℝ ∞ (fun _ : E3 => r⁻¹)).smul contDiff_id).contMDiff
  have hbO : b '' Metric.closedBall 0 1 ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    change e (r • x) ∈ O
    apply hrO
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hr.le).trans_eq (mul_one r)
  refine ⟨b, hbs, hb0,
    (bUE.mye (-a)).comp hd.contMDiffOn inter_subset_right,
    hdi.comp_contMDiffOn
      ((bUE.myf (-a)).mono inter_subset_left), ?_, ?_⟩
  · apply hVW.mono (fun x hx => (hbO hx).1.1)
    rintro _ ⟨x, hx, rfl⟩
    exact (hbO hx).1.2
  · intro x hx hxp hxK
    exact (hbO hx).2 ⟨hxp, hxK⟩
end PoincareMT.ata
end
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def aFp {M : Type u} [Qc M]
    (sphere : aZ → M) : Prop :=
  ∃ afe : Je sphere, ∃ x₀ : M,
    ContinuousMap.Homotopic
      ({ toFun := sphere, continuous_toFun := afe } :
        ContinuousMap aZ M)
      (ContinuousMap.const aZ x₀)
structure dFB
    {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qg (𝓡 3) ∞ M] where
  sphere : aZ → M
  fZy :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ sphere
  eOE : aFp sphere
structure ac5L
    {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qg (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] where
  separating : ∀ (S : dFB (M := M)),
    gJA (Set.range S.sphere)
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bvX
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
theorem frO {kind : bay} {Y : Set M}
    (S : bvX kind Y) (hcompact : Qm Y)
    (xO : ∃ x : M, Y = connectedComponent x) :
    Nonempty (aDp kind Y) := by
  let : Qc S.model := S.az6
  let : Qe (Qa ℝ (Fin 3)) S.model := S.aEV
  let : Qg (𝓡 3) ∞ S.model := S.aKT
  have hconnected : IsConnected Y := by
    obtain ⟨x, rfl⟩ := xO
    exact isConnected_connectedComponent
  have himage : S.inverse '' Y = univ := by
    apply eq_univ_of_forall
    intro y
    exact ⟨S.forward y, S.cBp y, S.z7 y⟩
  let e : Y ≃ₜ S.model := {
    toFun := fun x => S.inverse x.val
    invFun := fun y => ⟨S.forward y, S.cBp y⟩
    left_inv := fun x => Subtype.ext (S.tA x.val x.property)
    right_inv := S.z7
    continuous_toFun :=
      continuousOn_iff_continuous_domRestrict.mp S.yF.continuousOn
    continuous_invFun := S.aa6.continuous.subtype_mk _ }
  let model : lB6.{u} kind := {
    carrier := S.model
    bXs := S.az6
    compact := ⟨himage ▸ hcompact.image_of_continuousOn S.yF.continuousOn⟩
    connected := himage ▸ hconnected.image S.inverse S.yF.continuousOn
    aXi := S.aXi }
  exact ⟨{
    model := model
    homeomorph := e
    connected := hconnected
    compact := hcompact
    component := xO
    bI9 := S
    dS0 := ⟨Homeomorph.refl S.model, fun _ => rfl⟩ }⟩
end PoincareMT.bvX
end
section
noncomputable section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT
private theorem adsg :
    IsOpenMap (Quotient.mk' : vG → akp) := by
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  have hs : (Quotient.mk' : vG → akp) ⁻¹'
      (Quotient.mk' '' U) = U ∪ Neg.neg ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rcases Quotient.exact hxy with hxy | hxy
      · exact Or.inl (hxy ▸ hy)
      · right
        change -x ∈ U
        exact hxy ▸ hy
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨-x, hx, Quotient.sound (Or.inr rfl)⟩
  rw [hs]
  exact hU.union (hU.preimage continuous_neg)
namespace bMj
variable {Q : Type u} [Qc Q]
  [Qe (Qa ℝ (Fin 3)) Q]
def homeomorph (S : bMj Q) : Q ≃ₜ akp := by
  let f : C(vG, Q) := ⟨S.cover, S.aHq.contMDiff.continuous⟩
  have hf : IsQuotientMap f := S.aHq.isLocalHomeomorph.isOpenMap.isQuotientMap
    f.continuous S.surjective
  exact hf.homeomorph.symm.trans (Homeomorph.Quotient.congrRight S.fibers)
end bMj
namespace ata
variable {Q : Type u} [Qc Q]
  [Qe (Qa ℝ (Fin 3)) Q]
  {p : akp} {U : Set Q}
def homeomorph (S : ata Q p U) :
    U ≃ₜ byA p := by
  let f : C(bev p, U) :=
    ⟨S.a0h, S.dHj.continuous⟩
  let q : C(bev p, byA p) :=
    ⟨fun x => ⟨Quotient.mk' x.val, x.property⟩,
      (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _⟩
  have hf : IsQuotientMap f := S.dHj.isOpenMap.isQuotientMap
    f.continuous S.e6i
  have hq : IsQuotientMap q := by
    have h : IsOpenQuotientMap (Quotient.mk' : vG → akp) :=
      ⟨Quotient.mk'_surjective, continuous_quotient_mk', adsg⟩
    exact (h.restrictPreimage {x | x ≠ p}).isQuotientMap
  have hrel : ∀ x y : bev p,
      Setoid.ker f x y ↔ Setoid.ker q x y := by
    intro x y
    change S.a0h x = S.a0h y ↔ q x = q y
    simp only [Subtype.ext_iff]
    change S.cover x.val = S.cover y.val ↔ Quotient.mk' x.val = Quotient.mk' y.val
    exact (S.fibers x y x.property y.property).trans
      (@Quotient.eq vG cby x.val y.val).symm
  exact hf.homeomorph.symm.trans ((Homeomorph.Quotient.congrRight hrel).trans hq.homeomorph)
end ata
namespace bhy
variable {Q : Type u} [Qc Q]
  [Qe (Qa ℝ (Fin 3)) Q] [T2Space Q]
def adsh (D : bhy Q) : D.sphere ≃ₜ aZ := by
  have hzero (x : aZ) : (x, (0 : ℝ)) ∈ univ ×ˢ Ioo (-1 : ℝ) 1 :=
    ⟨mem_univ _, by norm_num⟩
  let f : aZ → D.sphere := fun x =>
    ⟨D.collar (x, 0), D.c1S.subset ⟨(x, 0), ⟨mem_univ _, rfl⟩, rfl⟩⟩
  have hf : Je f := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro x
    have hc : Jb D.collar (x, (0 : ℝ)) :=
      (D.dSY ⟨(x, 0), hzero x⟩).contMDiffAt.continuousAt
    exact hc.comp (f := fun z : aZ => (z, (0 : ℝ)))
      (continuous_id.prodMk continuous_const).continuousAt
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact congrArg Prod.fst (D.dck (hzero x) (hzero y)
        (congrArg Subtype.val hxy))
    · intro y
      obtain ⟨⟨x, t⟩, ⟨_, ht⟩, hxy⟩ := D.c1S.symm.subset y.property
      have ht' : t = 0 := ht
      subst t
      exact ⟨x, Subtype.ext hxy⟩
  exact ((Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed hf hf.isClosedMap).symm
def adsi (D : bhy Q) :
    gCq Q inferInstance := by
  have fO : (D.ayh ∪ D.sphere) \ D.sphere = D.ayh := by
    ext x
    constructor
    · rintro ⟨hx | hx, hs⟩
      · exact hx
      · exact (hs hx).elim
    · intro hx
      exact ⟨Or.inl hx, fun hs => Set.disjoint_left.mp D.bTw hs (Or.inl hx)⟩
  have kJ : (D.aGn ∪ D.sphere) \ D.sphere = D.aGn := by
    ext x
    constructor
    · rintro ⟨hx | hx, hs⟩
      · exact hx
      · exact (hs hx).elim
    · intro hx
      exact ⟨Or.inl hx, fun hs => Set.disjoint_left.mp D.bTw hs (Or.inr hx)⟩
  refine
    { sphere := D.sphere
      o9E := D.adsh
      gCr := D.ayh ∪ D.sphere
      gCs := D.aGn ∪ D.sphere
      union_eq := ?_
      o9F := ?_
      cI9 := D.cI9
      dDd := D.dDd
      o9G := (Homeomorph.setCongr fO).trans D.cJa.homeomorph
      o9H := (Homeomorph.setCongr kJ).trans D.fSg.homeomorph }
  · rw [union_union_union_comm, union_self, D.cover]
  · ext x
    constructor
    · rintro ⟨hx | hx, hy | hy⟩
      · exact (Set.disjoint_left.mp D.disjoint hx hy).elim
      · exact hy
      · exact hx
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, Or.inr hx⟩
end bhy
end PoincareMT
end
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
private theorem adsY
    {Q : Type*} [Qc Q] [T2Space Q] [CompactSpace Q]
    (p : Q) (e : Qi Q (Qa ℝ (Fin 3)))
    (hp : p ∈ e.source) {S : Set Q} (hS : Qm S) (hpS : p ∉ S) :
    ∃ U : Set Q, IsOpen U ∧ Qm (closure U) ∧
      closure U ⊆ ({p}ᶜ : Set Q) ∧ S ⊆ U ∧ IsConnected (frontier U) := by
  have hO := e.symm.isOpen_inter_preimage hS.isClosed.isOpen_compl
  have hpO : e p ∈ e.target ∩ e.symm ⁻¹' Sᶜ := by
    exact ⟨e.map_source hp, by simpa only [mem_preimage, e.left_inv hp, mem_compl_iff] using hpS⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hpO)
  have hsource : Metric.closedBall (e p) r ⊆ e.symm.source :=
    hball.trans inter_subset_left
  let B : Set Q := e.symm '' Metric.ball (e p) r
  let K : Set Q := e.symm '' Metric.closedBall (e p) r
  have hB : IsOpen B := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hsource)
  have hK : Qm K := (isCompact_closedBall (e p) r).image_of_continuousOn
    (e.continuousOn_symm.mono hsource)
  have hBK : B ⊆ K := image_mono Metric.ball_subset_closedBall
  have hpB : p ∈ B := ⟨e p, Metric.mem_ball_self hr, e.left_inv hp⟩
  have hcl : closure Kᶜ ⊆ Bᶜ :=
    closure_minimal (compl_subset_compl.mpr hBK) hB.isClosed_compl
  have hKt : K ⊆ e.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_target (hsource hx)
  have hFt : frontier K ⊆ e.source := by
    apply frontier_subset_closure.trans
    rwa [hK.isClosed.closure_eq]
  have cW := e.symm.gRr
    (D := Metric.closedBall (e p) r) (by simpa using hsource)
  change e.symm '' frontier (Metric.closedBall (e p) r) = e.source ∩ frontier K at cW
  rw [inter_eq_right.mpr hFt] at cW
  refine ⟨Kᶜ, hK.isClosed.isOpen_compl, isClosed_closure.isCompact, ?_, ?_, ?_⟩
  · intro x hx heq
    exact hcl hx (heq ▸ hpB)
  · intro x hxS hxK
    obtain ⟨y, hy, rfl⟩ := hxK
    exact (hball hy).2 hxS
  · rw [frontier_compl, ← cW, frontier_closedBall _ hr.ne']
    apply (isConnected_sphere (E := Qa ℝ (Fin 3)) ?_ (e p) hr.le).image
      _ (e.continuousOn_symm.mono (Metric.sphere_subset_closedBall.trans hsource))
    rw [← Module.finrank_eq_rank]
    norm_num
private theorem rWx : T2Space akp := by
  have hq := Poincare.Topology.fj6
    cby Neg.neg continuous_neg (fun _ _ => Iff.rfl)
  apply (t2Space_iff_of_isOpenQuotientMap hq).mpr
  have hrel : {z : vG × vG |
      Quotient.mk' z.1 = (Quotient.mk' z.2 : akp)} =
      {z | z.1 = z.2} ∪ {z | z.1 = -z.2} := by
    ext z
    exact Quotient.eq
  rw [hrel]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst continuous_snd.neg)
private theorem adsZ (p : akp) :
    ∃ e : Qi akp (Qa ℝ (Fin 3)),
      p ∈ e.source := by
  have hl : Jf (Quotient.mk cby) :=
    Poincare.Topology.Orientation.ProjectivePlane.mHT
      cby (Homeomorph.neg vG) neg_neg
      (ne_neg_of_mem_unit_sphere ℝ) (fun _ _ => Iff.rfl)
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective p
  obtain ⟨q, ha, hq⟩ := hl a
  refine ⟨q.symm.trans (chartAt (Qa ℝ (Fin 3)) a), ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  have hqa : Quotient.mk cby a = q a := congrFun hq a
  rw [hqa]
  exact ⟨q.map_source ha, by simpa only [mem_preimage, q.left_inv ha] using mem_chart_source _ a⟩
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qp M] [Qs M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
omit [T2Space M] in
private theorem ads0 (C : nJ g)
    (ayi : C.aqJ = .bcw) :
    ∃ e : Qi M akp,
      e.source = C.carrier ∧ e.target = ({C.puncture}ᶜ : Set akp) := by
  classical
  let : T2Space akp := rWx
  have model : aRl .bcw C.puncture C.carrier :=
    ayi ▸ C.aIN
  let : Qc model.model := model.az6
  let : Qe (Qa ℝ (Fin 3)) model.model := model.aEV
  let : Qg (𝓡 3) ∞ model.model := model.aKT
  let F : C.carrier ≃ₜ model.model := {
    toFun := fun x => model.forward x.val
    invFun := fun y => ⟨model.inverse y, model.auh y⟩
    left_inv := fun x => Subtype.ext (model.tA x x.property)
    right_inv := model.z7
    continuous_toFun := continuousOn_iff_continuous_domRestrict.mp model.aa6.continuousOn
    continuous_invFun := (continuousOn_univ.mp model.yF.continuousOn).subtype_mk _ }
  let H : C.carrier ≃ₜ byA C.puncture :=
    (F.trans model.aXi).trans Homeomorph.ulift
  let : Nonempty C.carrier := ⟨⟨C.aA1.choose,
    C.aWy C.aA1.choose_spec⟩⟩
  let : Nonempty (byA C.puncture) := Nonempty.map H inferInstance
  let c : Qi C.carrier M :=
    C.rO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let p : Qi (byA C.puncture) akp :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  have hcs : c.source = univ := rfl
  have hct : c.target = C.carrier := by
    change Subtype.val '' (univ : Set C.carrier) = C.carrier
    simp
  have hps : p.source = univ := rfl
  have hpt : p.target = ({C.puncture}ᶜ : Set akp) := by
    change Subtype.val '' (univ : Set (byA C.puncture)) = _
    ext x
    simp
  let e := c.symm.trans (H.toOpenPartialHomeomorph.trans p)
  refine ⟨e, ?_, ?_⟩
  · simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      hct, hps, Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
  · simp only [e, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      hcs, hpt, Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]
theorem nJ.ads1 (C : nJ g)
    (ayi : C.aqJ = .bcw) {S : Set M}
    (hS : Qm S) (hSC : S ⊆ C.carrier) :
    ∃ U : Set M, IsOpen U ∧ Qm (closure U) ∧
      closure U ⊆ C.carrier ∧ S ⊆ U ∧ IsConnected (frontier U) := by
  let : T2Space akp := rWx
  obtain ⟨e, hs, ht⟩ := ads0 C ayi
  have heS : Qm (e '' S) := hS.image_of_continuousOn
    (e.continuousOn.mono (hs.symm ▸ hSC))
  have hpS : C.puncture ∉ e '' S := by
    rintro ⟨x, hx, heq⟩
    have hmem := ht ▸ e.map_source (hs.symm ▸ hSC hx)
    exact hmem heq
  obtain ⟨chart, hp⟩ := adsZ C.puncture
  obtain ⟨U, hU, hcompact, hUp, hSU, hconn⟩ :=
    adsY C.puncture chart hp heS hpS
  have hsource : closure U ⊆ e.symm.source := by
    simpa only [e.symm_source, ht] using hUp
  obtain ⟨hopen, hc, hcl, cW⟩ :=
    e.symm.fqD hU hcompact hsource
  refine ⟨e.symm '' U, hopen, hc, ?_, ?_, ?_⟩
  · rw [hcl]
    rintro _ ⟨x, hx, rfl⟩
    exact hs ▸ e.map_target (hsource hx)
  · intro x hx
    exact ⟨e x, hSU (mem_image_of_mem _ hx), e.left_inv (hs.symm ▸ hSC hx)⟩
  · rw [cW]
    exact hconn.image _ (e.continuousOn_symm.mono (frontier_subset_closure.trans hsource))
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qp M] [Qs M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
  (C : nJ g)
omit [T2Space M] in
theorem rWg : C.aa4 ⊆ closure C.j9.carrier := by
  rw [C.a87]
  exact inter_subset_right.trans frontier_subset_closure
omit [T2Space M] in
theorem rWh :
    (C.tZ.carrier ∩ C.core).Nonempty := by
  apply (mem_closure_iff.mp (C.irv
    (C.ar5.symm ▸ C.tZ.aay)))
    _ C.tZ.rO
  exact C.tZ.abQ C.tZ.aay
omit [T2Space M] in
theorem rWi :
    (C.tZ.carrier ∩ C.j9.carrier).Nonempty := by
  apply (mem_closure_iff.mp (C.rWg
    (C.ar5.symm ▸ C.tZ.aay)))
    _ C.tZ.rO
  exact C.tZ.abQ C.tZ.aay
theorem gI4 : C.tZ.IsSeparating := by
  refine ⟨C.tZ.iy2, ?_⟩
  intro hc
  have hin : ((connectedComponent C.tZ.center \
      C.tZ.lK) ∩ C.core).Nonempty := by
    obtain ⟨x, hx, aJB⟩ := C.rWh
    refine ⟨x, ⟨C.tZ.bhJ hx, ?_⟩, aJB⟩
    rw [← C.ar5]
    exact fun hb => Set.disjoint_left.mp C.edj aJB hb
  have hout : ((connectedComponent C.tZ.center \
      C.tZ.lK) ∩ C.j9.carrier).Nonempty := by
    obtain ⟨x, hx, arW⟩ := C.rWi
    refine ⟨x, ⟨C.tZ.bhJ hx, ?_⟩, arW⟩
    rw [← C.ar5]
    exact fun hb => Set.disjoint_left.mp C.byD
      (C.boX hb) arW
  obtain ⟨x, hx, hb⟩ := C.adrX hc.2 hin hout
  exact hx.2 (C.ar5 ▸ hb)
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT
theorem ae6.cIw (shape : ae6) :
    OrdConnected shape.active := by
  cases shape <;> simp only [ae6.active] <;> infer_instance
namespace aaz
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qp M] [Qs M]
  [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε)
theorem jXE {J : Set ℤ} (hJ : J.Nonempty)
    (hord : OrdConnected J) (aaD : J ⊆ C.shape.active) :
    IsConnected (⋃ i ∈ J, (C.b9 i).carrier) := by
  apply IsConnected.biUnion_of_chain hJ hord
    (fun i _ => (C.b9 i).aNT)
  intro i hi hnext
  exact C.aX5 i (aaD hi) (aaD hnext)
theorem exT :
    IsConnected (⋃ i : {i // i ∈ C.shape.active}, (C.b9 i.1).carrier) := by
  simpa only [iUnion_subtype] using C.jXE
    C.aBj C.shape.cIw (Subset.rfl)
theorem pSf {i : ℤ} (hi : i ∈ C.shape.active) :
    (⋃ j : {j // j ∈ C.shape.active}, (C.b9 j.1).carrier) ⊆
      connectedComponent (C.b9 i).center := by
  apply C.exT.subset_connectedComponent
  exact mem_iUnion.mpr ⟨⟨i, hi⟩,
    (C.b9 i).abQ (C.b9 i).aay⟩
end aaz
end PoincareMT
end
section
open Function Set Topology
open scoped Manifold ContDiff
namespace PoincareMT
namespace d9
variable {M E : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qc E] {g : RiemannianMetric 3 M} (N : d9 g)
theorem x0n [T2Space E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] (F : axX N.epsilon → E)
    (hF : IsOpenEmbedding F) :
    let S := range (fun y : aZ =>
      F (y, ⟨0, neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos),
        inv_pos.mpr N.epsilon_pos⟩))
    ∃ A B : Set E,
      IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = Sᶜ ∧ frontier A = S ∧ frontier B = S ∧
      F '' {z | (z.2 : ℝ) < 0} ⊆ A ∧ F '' {z | 0 < (z.2 : ℝ)} ⊆ B := by
  let : SimplyConnectedSpace aZ :=
    Poincare.Topology.c2N (by simp)
  simpa only [Topology.IsEmbedding.toHomeomorph_apply_coe] using
    Poincare.Topology.fkq
      (inv_pos.mpr N.epsilon_pos) hF.isOpen_range hF.isEmbedding.toHomeomorph
end d9
namespace axp
end axp
end PoincareMT
end
section
open Set Function
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
theorem adj0
    (D : (ℝ × ℝ) × ℝ → ℝ × ℝ) {R : ℝ} (hR : 0 < R)
    (hD : Qo ℝ ∞ D)
    (hinj : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      Injective (fun u : ℝ => D (z, u)))
    (hreg : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ u : ℝ,
      fderiv ℝ (fun v : ℝ => D (z, v)) u 1 ≠ 0)
    (htail : ∀ z u, R ≤ |u| → D (z, u) = (u, 0))
    (a8G : ∀ t s u, t ≤ 0 ∨ 1 ≤ t →
      D ((t, s), u) = D ((t, 0), u))
    (mJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ,
      (D ((t, 1), u)).2 = 0) :
    ∃ G : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
      Qo ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) ∧
      Qo ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (G p.1).symm p.2) ∧
      (∃ Q : Set (ℝ × ℝ), Qm Q ∧
        ∀ t x, x ∉ Q → G t x = x ∧ (G t).symm x = x) ∧
      (∀ t, t ≤ 0 ∨ 1 ≤ t → ∀ x, G t x = x ∧ (G t).symm x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ,
        (G t (D ((t, 0), u))).2 = 0 := by
  obtain ⟨G, hG, hGi, hQ, rP, hrange⟩ :=
    adj4 D hR hD hinj hreg htail a8G
  refine ⟨G, hG, hGi, hQ, rP, ?_⟩
  intro t ht u
  have hmem : G t (D ((t, 0), u)) ∈
      range (fun v : ℝ => D ((t, 1), v)) := by
    rw [← hrange t ht]
    exact ⟨u, rfl⟩
  rcases hmem with ⟨v, hv⟩
  rw [← hv]
  exact mJ t ht v
end PoincareMT.M25.abJ
end
