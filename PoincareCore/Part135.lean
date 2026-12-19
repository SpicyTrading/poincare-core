/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Real.Pointwise
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Analysis.Calculus.MeanValue
import PoincareCore.Part129
import PoincareCore.Part130
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => NormedAddCommGroup
local notation:max "Qg" => MDifferentiableAt
local notation:max "Qh" => ContDiffAt
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => OpenPartialHomeomorph
local notation:max "Ql" => ContMDiffAt
local notation:max "Qm" => IsCompact
local notation:max "Qn" => ContDiffOn
local notation:max "Qo" => NormedSpace
local notation:max "Qp" => MDifferentiableWithinAt
local notation:max "Qq" => TendstoUniformlyOn
local notation:max "Qr" => HasDerivAt
local notation:max "Qs" => ContinuousOn
local notation:max "Qt" => LocallyCompactSpace
local notation:max "Qu" => HasFDerivAt
local notation:max "Qv" => DecidableEq
local notation:max "Qw" => HasDerivWithinAt
local notation:max "Qx" => MeasurableSpace
local notation:max "Qy" => UniqueDiffWithinAt
local notation:max "Qz" => PartialDiffeomorph
local notation:max "Ja" => DifferentiableAt
local notation:max "Jb" => ContDiff
local notation:max "Jc" => Continuous
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open CategoryTheory Limits TopologicalSpace Set
universe u
namespace Poincare.Topology
variable {X : Type} [Qc X] [T2Space X] [RegularSpace X]
  [Qt X]
  (hDX : ∀ L : Set X, Qm L → aTK L 3)
  (aln : ∀ x : X, aiG ({x} : Set X) 3)
  (avN : ∀ x : X, ∃ B : Set X, IsOpen B ∧ x ∈ B ∧
    ∃ c : aiG B 3, ∀ y : X, ∀ hy : y ∈ B,
      ahH (singleton_subset_iff.mpr hy) 3 c = aln y)
theorem smE :
    cv5 hDX aln avN (∅ : Set X) isOpen_empty := by
  let : Qt (∅ : Set X) := isOpen_empty.locallyCompactSpace
  let e : (∅ : Set X) ≃ₜ (∅ : Set (Qa Real (Fin 3))) :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have hc (q : Nat) : IsZero (a6e (∅ : Set X) q) := by
    let := jc1 e q
    exact (aeRB q).of_iso
      (asIso (aMP
        (e : C((∅ : Set X), (∅ : Set (Qa Real (Fin 3)))))
        e.isOpenEmbedding q))
  dsimp [cv5]
  refine ⟨?_, ?_, ?_, fun q _ => hc q⟩
  · exact (nJz (X := X) 2).epi _
  · exact (hc 2).isIso
      (nJz (X := X) 1) _
  · exact (hc 3).isIso
      (nJz (X := X) 0) _
theorem qAN
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hPU : cv5 hDX aln avN U hU)
    (hPV : cv5 hDX aln avN V hV)
    (hPI : cv5 hDX aln avN (U ∩ V) (hU.inter hV)) :
    cv5 hDX aln avN (U ∪ V) (hU.union hV) := by
  let : Qt U := hU.locallyCompactSpace
  let : Qt V := hV.locallyCompactSpace
  let : Qt (↥(U ∩ V)) := (hU.inter hV).locallyCompactSpace
  let : Qt (↥(U ∪ V)) := (hU.union hV).locallyCompactSpace
  dsimp [cv5] at hPU hPV hPI ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact aeS5 U V hU hV
      hDX aln avN hPU.1 hPV.1 hPU.2.1 hPV.2.1 hPI.2.1
  · exact aeS8 U V hU hV
      hDX aln avN hPU.2.1 hPV.2.1 hPI.2.1
      hPU.2.2.1 hPV.2.2.1 hPI.2.2.1
  · exact aeTe U V hU hV
      hDX aln avN hPU.2.2.1 hPV.2.2.1 hPI.2.2.1 (hPI.2.2.2 4 le_rfl)
  · intro q hq
    have hpair : IsZero
        (a6e U q ⊞ a6e V q) :=
      (biprod_isZero_iff _ _).mpr ⟨hPU.2.2.2 q hq, hPV.2.2.2 q hq⟩
    exact (nJH U V hU hV q).isZero_of_both_isZero
      hpair (hPI.2.2.2 (q + 1) (by omega))
end Poincare.Topology
end
end
section
set_option maxHeartbeats 1600000
open MeasureTheory Set
open scoped Manifold ContDiff Bundle Topology ENNReal
noncomputable section
universe u v
namespace PoincareMT.nzv
open aw8 c1L bg2 b99
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {iota : Type v} [Fintype iota]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem ad0j (g : RiemannianMetric n M)
    (F : iota → akQ (n := n) (M := M))
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x),
      (∑ i, g.inner x (F i x) v • F i x) = v)
    (p : M) {ψ f : M → ℝ}
    (hψ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (dOb : ∀ x, |ψ x| ≤ 1)
    {K : Set M} (hK : Qm K) (hKs : K ⊆ (chartAt E p).source)
    (aV4 : ∀ x ∉ K, ψ x = 0) {C₀ B : ℝ} (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B)
    (hcoeff : ∀ (a : Fin n) (i : iota) (z : E), z ∈ chartAt E p '' K →
      |c6x g F p a i z| ≤ C₀)
    (hDψ : ∀ (i : iota) (x : M), |ae1 (F i) ψ x| ≤ B) (z : E) :
    (∑ a : Fin n,
      (fderiv ℝ (bse p (fun x => ψ x * f x)) z (EuclideanSpace.single a 1)) ^ 2) ≤
      (n : ℝ) * (Fintype.card iota : ℝ) * C₀ ^ 2 *
        (2 * (∑ i, ae1 (F i) f ((chartAt E p).symm z) ^ 2) +
          2 * (Fintype.card iota : ℝ) * B ^ 2 * f ((chartAt E p).symm z) ^ 2) := by
  classical
  have hprod : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => ψ x * f x) := hψ.mul hf
  have kBa : ∀ x ∉ K, ψ x * f x = 0 := by
    intro x hx
    rw [aV4 x hx, zero_mul]
  by_cases hzK : z ∈ chartAt E p '' K
  · have hzt : z ∈ (chartAt E p).target := by
      obtain ⟨x, hx, rfl⟩ := hzK
      exact (chartAt E p).map_source (hKs hx)
    rw [ad0k p _ hzt]
    have jU := adZh g F hF p hprod hzt hC₀
      (fun a i => hcoeff a i z hzK)
    simp only [PiLp.basisFun_apply] at jU
    apply jU.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact adZk F
      ((hψ _).mdifferentiableAt (by simp)) ((hf _).mdifferentiableAt (by simp))
      (dOb _) hB (fun i => hDψ i _)
  · rw [r8w p hK hKs kBa hzK]
    simp only [ContinuousLinearMap.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero]
    positivity
variable [CompactSpace M] [Qx M] [BorelSpace M]
theorem r72 (g : RiemannianMetric n M)
    (F : iota → akQ (n := n) (M := M))
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x),
      (∑ i, g.inner x (F i x) v • F i x) = v)
    (p : M) {ψ : M → ℝ} (hψ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (dOb : ∀ x, |ψ x| ≤ 1)
    {K : Set M} (hK : Qm K) (hKs : K ⊆ (chartAt E p).source)
    (aV4 : ∀ x ∉ K, ψ x = 0)
    {A : Set E} (hA : MeasurableSet A) (hAt : A ⊆ (chartAt E p).target)
    (hKA : chartAt E p '' K ⊆ A) {μ : Measure M} {c : ℝ} (hc : 0 < c)
    (hdom : ENNReal.ofReal c • (volume.restrict A).map (chartAt E p).symm ≤ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : M → ℝ) (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
      (hfLp : MemLp f 2 μ) (bRA : ∀ i, MemLp (ae1 (F i) f) 2 μ),
      aIA (n := n) (bse (n := n) p (fun x => ψ x * f x)) ≤
        C * (‖hfLp.toLp f‖ ^ 2 +
          ∑ i, ‖(bRA i).toLp (ae1 (F i) f)‖ ^ 2) := by
  classical
  let e : Qk M E := chartAt E p
  have himage : Qm (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have iDl : e '' K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKs hx)
  obtain ⟨C₀, hC₀, hcoeff⟩ := adZg g F p himage iDl
  obtain ⟨B, hB, hDψ⟩ := adZl F hψ
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (volume.restrict A) :=
    dCV e hA hAt hc hdom
  let Q : ℝ := (n : ℝ) * (Fintype.card iota : ℝ) * C₀ ^ 2
  let H : ℝ := (Fintype.card iota : ℝ) * B ^ 2
  let N : ℝ := ‖L‖ ^ 2
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hN : 0 ≤ N := sq_nonneg _
  refine ⟨Q * (2 * (1 + H) * N), mul_nonneg hQ (by positivity), ?_⟩
  intro f hf hfLp bRA
  let q : E → ℝ := bse p (fun x => ψ x * f x)
  let X : ℝ := ‖hfLp.toLp f‖ ^ 2
  let Y : ℝ := ∑ i, ‖(bRA i).toLp (ae1 (F i) f)‖ ^ 2
  have hX : 0 ≤ X := sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hprod : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => ψ x * f x) := hψ.mul hf
  have kBa : ∀ x ∉ K, ψ x * f x = 0 := by
    intro x hx
    rw [aV4 x hx, zero_mul]
  have jU (a : Fin n) :
      MemLp (fun z => fderiv ℝ q z (EuclideanSpace.single a 1)) 2 volume :=
    r73 p hprod hK hKs kBa a
  have fek : Integrable
      (fun z => ∑ a : Fin n, (fderiv ℝ q z (EuclideanSpace.single a 1)) ^ 2) volume :=
    integrable_finsetSum Finset.univ (fun a _ => (jU a).integrable_sq)
  have r8x : Integrable (fun z => f (e.symm z) ^ 2) (volume.restrict A) :=
    (dyM e hA hAt hc hdom hfLp).integrable_sq
  have r8y (i : iota) :
      Integrable (fun z => ae1 (F i) f (e.symm z) ^ 2) (volume.restrict A) :=
    (dyM e hA hAt hc hdom (bRA i)).integrable_sq
  have dmg : Integrable
      (fun z => ∑ i, ae1 (F i) f (e.symm z) ^ 2) (volume.restrict A) :=
    integrable_finsetSum Finset.univ (fun i _ => r8y i)
  have ad0l : Integrable
      (fun z => Q * (2 * (∑ i, ae1 (F i) f (e.symm z) ^ 2) +
        2 * H * f (e.symm z) ^ 2)) (volume.restrict A) :=
    ((dmg.const_mul 2).add (r8x.const_mul (2 * H))).const_mul Q
  have hpoint (z : E) :
      (∑ a : Fin n, (fderiv ℝ q z (EuclideanSpace.single a 1)) ^ 2) ≤
        Q * (2 * (∑ i, ae1 (F i) f (e.symm z) ^ 2) +
          2 * H * f (e.symm z) ^ 2) := by
    simpa only [Q, H, mul_assoc] using
      ad0j g F hF p hψ hf dOb hK hKs aV4 hC₀ hB hcoeff hDψ z
  have hzero (z : E) (hz : z ∉ A) :
      (∑ a : Fin n, (fderiv ℝ q z (EuclideanSpace.single a 1)) ^ 2) = 0 := by
    have hzK : z ∉ e '' K := fun hzK => hz (hKA hzK)
    have hd : fderiv ℝ q z = 0 := r8w p hK hKs kBa hzK
    simp only [hd, ContinuousLinearMap.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero]
  have heq : aIA q =
      ∫ z in A, ∑ a : Fin n, (fderiv ℝ q z (EuclideanSpace.single a 1)) ^ 2 := by
    unfold aIA
    rw [← integral_finsetSum Finset.univ (fun a _ => (jU a).integrable_sq)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  have fO : aIA q ≤
      Q * (2 * (∑ i, ∫ z in A, ae1 (F i) f (e.symm z) ^ 2) +
        2 * H * ∫ z in A, f (e.symm z) ^ 2) := by
    rw [heq]
    calc
      _ ≤ ∫ z in A, Q * (2 * (∑ i, ae1 (F i) f (e.symm z) ^ 2) +
          2 * H * f (e.symm z) ^ 2) := integral_mono fek.restrict ad0l hpoint
      _ = _ := by
        rw [integral_const_mul, integral_add (dmg.const_mul 2) (r8x.const_mul (2 * H)),
          integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ (fun i _ => r8y i)]
  have ad0m : (∫ z in A, f (e.symm z) ^ 2) ≤ N * X :=
    o4U e hA hAt hc hdom hfLp
  have nzI : (∑ i, ∫ z in A, ae1 (F i) f (e.symm z) ^ 2) ≤ N * Y := by
    calc
      _ ≤ ∑ i, N * ‖(bRA i).toLp (ae1 (F i) f)‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => o4U e hA hAt hc hdom (bRA i))
      _ = _ := (Finset.mul_sum Finset.univ _ N).symm
  have agG : aIA q ≤ Q * (2 * (N * Y) + 2 * H * (N * X)) :=
    fO.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left nzI (by norm_num))
        (mul_le_mul_of_nonneg_left ad0m (mul_nonneg (by norm_num) hH))) hQ)
  calc
    aIA q ≤ Q * (2 * (N * Y) + 2 * H * (N * X)) := agG
    _ ≤ Q * (2 * (1 + H) * N * (X + Y)) := by
      apply mul_le_mul_of_nonneg_left _ hQ
      nlinarith [mul_nonneg hN hX, mul_nonneg hH (mul_nonneg hN hY)]
    _ = _ := by
      change Q * (2 * (1 + H) * N * (X + Y)) = (Q * (2 * (1 + H) * N)) * (X + Y)
      ring
end PoincareMT.nzv
end
end
section
set_option maxHeartbeats 2000000
open scoped Manifold ContDiff Bundle BigOperators
noncomputable section
universe u v w
namespace PoincareMT.fjv
section LinearAlgebra
variable {V Z iota kappa aXm : Type*}
  [Qf V] [InnerProductSpace ℝ V]
  [Qf Z] [Qo ℝ Z]
  [Fintype iota] [Fintype kappa] [Fintype aXm]
theorem r7N (F : iota → V)
    (hF : ∀ v : V, (∑ a, inner ℝ (F a) v • F a) = v)
    (e : OrthonormalBasis kappa ℝ V) (A : V →L[ℝ] V →L[ℝ] Z) :
    (∑ a, A (F a) (F a)) = ∑ j, A (e j) (e j) := by
  have hexpand (a : iota) :
      A (F a) (F a) = ∑ j, A (e j) (inner ℝ (F a) (e j) • F a) := by
    calc
      A (F a) (F a) = A (∑ j, inner ℝ (e j) (F a) • e j) (F a) := by
        rw [e.sum_repr']
      _ = _ := by
        simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul,
          ContinuousLinearMap.smul_apply, real_inner_comm]
  calc
    (∑ a, A (F a) (F a)) = ∑ a, ∑ j, A (e j) (inner ℝ (F a) (e j) • F a) :=
      Finset.sum_congr rfl (fun a _ => hexpand a)
    _ = ∑ j, A (e j) (∑ a, inner ℝ (F a) (e j) • F a) := by
      rw [Finset.sum_comm]
      simp only [map_sum]
    _ = ∑ j, A (e j) (e j) := by simp only [hF]
theorem adYB [Qv kappa] [Qv aXm]
    (F : iota → V) (hF : ∀ v : V, (∑ a, inner ℝ (F a) v • F a) = v)
    (e : OrthonormalBasis kappa ℝ V) (b : Module.Basis aXm ℝ V)
    (A : V →L[ℝ] V →L[ℝ] Z) :
    (∑ a, A (F a) (F a)) =
      ∑ i, ∑ j, (Matrix.gram ℝ b)⁻¹ i j • A (b i) (b j) :=
  (r7N F hF e A).trans
    (anS.o8l e b A)
theorem adYC [Qv kappa] [Qv aXm]
    (F : iota → V) (hF : ∀ v : V, (∑ a, inner ℝ (F a) v • F a) = v)
    (e : OrthonormalBasis kappa ℝ V) (b : Module.Basis aXm ℝ V) (i j : aXm) :
    (∑ a, b.repr (F a) i * b.repr (F a) j) = (Matrix.gram ℝ b)⁻¹ i j := by
  letI : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  let Li : V →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let Lj : V →L[ℝ] ℝ := (b.coord j).toContinuousLinearMap
  have h := r7N F hF e (Li.smulRight Lj)
  change (∑ a, b.repr (F a) i * b.repr (F a) j) =
    ∑ r, b.repr (e r) i * b.repr (e r) j at h
  exact h.trans (anS.o9B e b i j)
end LinearAlgebra
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {iota : Type v} [Fintype iota]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem v1w (g : RiemannianMetric n M)
    (F : iota → aw8.akQ (n := n) (M := M))
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ a, g.inner x (F a x) v • F a x) = v)
    (p : M) {x : M} (hx : x ∈ (chartAt E p).source) (i j : Fin n) :
    (∑ a, (anS.boQ p x hx).repr (F a x) i *
      (anS.boQ p x hx).repr (F a x) j) =
        (anS.bTv g p (extChartAt (𝓡 n) p x))⁻¹ i j := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have acN : Matrix.gram ℝ (anS.boQ p x hx) =
      anS.bTv g p (extChartAt (𝓡 n) p x) := by
    rw [← anS.o8i g p hx]
    ext a b
    change g.inner x (anS.boQ p x hx a)
      (anS.boQ p x hx b) =
        g.inner x (anS.oX p a x) (anS.oX p b x)
    rw [anS.bMh p x hx a,
      anS.bMh p x hx b]
  rw [← acN]
  exact adYC (fun a => F a x) (hF x)
    (g.orthonormalBasis x) (anS.boQ p x hx) i j
end PoincareMT.fjv
end
end
section
open Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
  {gE : RiemannianMetric n (Qa ℝ (Fin n))}
theorem kHT
    (D : aO gE) (D' : aO g)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Ql (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : Qa ℝ (Fin n),
      gE.inner y u v = g.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    (u v : Qa ℝ (Fin n)) :
    D.oH x u v = D'.oH (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) := by
  unfold oH
  rw [D.cqU D' hf hinv d7]
  rw [d7.self_of_nhds, d7.self_of_nhds, d7.self_of_nhds]
end PoincareMT.aO
namespace Poincare.Geometry.avP.aIX
open PoincareMT
variable {m n : ℕ} {L M : Type*} [Qc L] [Qc M]
  [Qd (Qa ℝ (Fin m)) L] [Qe (𝓡 m) ∞ L]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def a6i (f : L → M) (x : L) :
    Qa ℝ (Fin m) → Qa ℝ (Fin n) :=
  fun y => extChartAt (𝓡 n) (f x) (f ((extChartAt (𝓡 m) x).symm y))
theorem gkA
    {f : L → M} (hf : Qj (𝓡 m) (𝓡 n) ∞ f) (x : L) :
    ∀ᶠ y in 𝓝 (extChartAt (𝓡 m) x x),
      Qh ℝ ∞ (a6i (m := m) (n := n) f x) y := by
  let c := extChartAt (𝓡 m) x
  let d := extChartAt (𝓡 n) (f x)
  have hc : Ql (𝓡 m) (𝓡 m) ∞ c.symm (c x) :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target x))
  have hp : c.symm (c x) = x := c.left_inv (mem_extChartAt_source x)
  have ht : ∀ᶠ y in 𝓝 (c x), f (c.symm y) ∈ d.source := by
    have hcont := hf.continuous.continuousAt.comp hc.continuousAt
    apply hcont.eventually
    simpa [hp, d] using (isOpen_extChartAt_source (I := 𝓡 n) (f x)).mem_nhds
      (mem_extChartAt_source (f x))
  filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target x), ht]
    with y hy hfy
  have hcy : Ql (𝓡 m) (𝓡 m) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hdy : Ql (𝓡 n) (𝓡 n) ∞ d (f (c.symm y)) :=
    contMDiffAt_extChartAt' (by simpa only [d, extChartAt_source] using hfy)
  exact contMDiffAt_iff_contDiffAt.mp (hdy.comp y (hf.contMDiffAt.comp y hcy))
theorem syP
    (g : RiemannianMetric n M) (h : RiemannianMetric m L)
    (gE : RiemannianMetric n (Qa ℝ (Fin n)))
    (hE : RiemannianMetric m (Qa ℝ (Fin m)))
    {f : L → M} {c : Qa ℝ (Fin m) → L}
    {d : Qa ℝ (Fin n) → M}
    {F : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    {y : Qa ℝ (Fin m)}
    (hf : Qg (𝓡 m) (𝓡 n) f (c y))
    (hc : Qg (𝓡 m) (𝓡 m) c y)
    (hd : Qg (𝓡 n) (𝓡 n) d (F y))
    (hF : Ja ℝ F y)
    (hcomm : (d ∘ F) =ᶠ[𝓝 y] (f ∘ c))
    (cOe : ∀ a b, h.inner (c y) a b =
      g.inner (f (c y)) (mfderiv (𝓡 m) (𝓡 n) f (c y) a)
        (mfderiv (𝓡 m) (𝓡 n) f (c y) b))
    (syQ : ∀ a b, hE.inner y a b =
      h.inner (c y) (mfderiv (𝓡 m) (𝓡 m) c y a)
        (mfderiv (𝓡 m) (𝓡 m) c y b))
    (g7e : ∀ a b, gE.inner (F y) a b =
      g.inner (d (F y)) (mfderiv (𝓡 n) (𝓡 n) d (F y) a)
        (mfderiv (𝓡 n) (𝓡 n) d (F y) b))
    (u v : Qa ℝ (Fin m)) :
    hE.inner y u v = gE.inner (F y) (fderiv ℝ F y u) (fderiv ℝ F y v) := by
  have hFe : Qg (𝓡 m) (𝓡 n) F y :=
    mdifferentiableAt_iff_differentiableAt.mpr hF
  have he := hcomm.mfderiv_eq (I := 𝓡 m) (I' := 𝓡 n)
  rw [mfderiv_comp y hd hFe, mfderiv_comp y hf hc] at he
  have hpoint : d (F y) = f (c y) := hcomm.self_of_nhds
  rw [syQ, cOe, g7e, hpoint]
  have he' (a : Qa ℝ (Fin m)) :
      mfderiv (𝓡 n) (𝓡 n) d (F y) (fderiv ℝ F y a) =
        mfderiv (𝓡 m) (𝓡 n) f (c y) (mfderiv (𝓡 m) (𝓡 m) c y a) := by
    have hea := congrArg (fun A => A a) he
    change mfderiv (𝓡 n) (𝓡 n) d (F y) (mfderiv (𝓡 m) (𝓡 n) F y a) =
      mfderiv (𝓡 m) (𝓡 n) f (c y) (mfderiv (𝓡 m) (𝓡 m) c y a) at hea
    rw [mfderiv_eq_fderiv] at hea
    exact hea
  exact congrArg₂ (fun a b : Qa ℝ (Fin n) => g.inner (f (c y)) a b)
    (he' u).symm (he' v).symm
theorem kHU
    (g : RiemannianMetric n M) (h : RiemannianMetric m L)
    {f : L → M} (hf : Qj (𝓡 m) (𝓡 n) ∞ f) (x : L)
    (d7 : ∀ᶠ p in 𝓝 x, ∀ a b, h.inner p a b =
      g.inner (f p) (mfderiv (𝓡 m) (𝓡 n) f p a)
        (mfderiv (𝓡 m) (𝓡 n) f p b)) :
    ∃ (gE : RiemannianMetric n (Qa ℝ (Fin n))) (_D : aO gE)
      (hE : RiemannianMetric m (Qa ℝ (Fin m))) (_D' : aO hE),
      (∀ᶠ y in 𝓝 (extChartAt (𝓡 n) (f x) (f x)), ∀ a b,
        gE.inner y a b = g.inner ((extChartAt (𝓡 n) (f x)).symm y)
          (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (f x)).symm y a)
          (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (f x)).symm y b)) ∧
      (∀ᶠ y in 𝓝 (extChartAt (𝓡 m) x x), ∀ a b,
        hE.inner y a b = h.inner ((extChartAt (𝓡 m) x).symm y)
          (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) x).symm y a)
          (mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) x).symm y b)) ∧
      (∀ᶠ y in 𝓝 (extChartAt (𝓡 m) x x), ∀ a b,
        hE.inner y a b = gE.inner (a6i (m := m) (n := n) f x y)
          (fderiv ℝ (a6i (m := m) (n := n) f x) y a)
          (fderiv ℝ (a6i (m := m) (n := n) f x) y b)) := by
  obtain ⟨gE, D, hgE⟩ := aO.fC0 g (f x)
  obtain ⟨hE, D', hhE⟩ := aO.fC0 h x
  refine ⟨gE, D, hE, D', hgE, hhE, ?_⟩
  let c := extChartAt (𝓡 m) x
  let d := extChartAt (𝓡 n) (f x)
  let F := a6i (m := m) (n := n) f x
  have hp : c.symm (c x) = x := c.left_inv (mem_extChartAt_source x)
  have hFp : F (c x) = d (f x) := by
    change d (f (c.symm (c x))) = d (f x)
    rw [hp]
  have hc : Ql (𝓡 m) (𝓡 m) ∞ c.symm (c x) :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target x))
  have emQ := gkA hf x
  have bzN : ContinuousAt F (c x) := emQ.self_of_nhds.continuousAt
  have hfc : ∀ᶠ y in 𝓝 (c x), f (c.symm y) ∈ d.source := by
    apply (hf.continuous.continuousAt.comp hc.continuousAt).eventually
    simpa [hp, d] using (isOpen_extChartAt_source (I := 𝓡 n) (f x)).mem_nhds
      (mem_extChartAt_source (f x))
  have hcomm : (d.symm ∘ F) =ᶠ[𝓝 (c x)] (f ∘ c.symm) := by
    filter_upwards [hfc] with y hy
    exact d.left_inv hy
  have syR : ∀ᶠ y in 𝓝 (c x), ∀ a b : Qa ℝ (Fin n), gE.inner (F y) a b =
      g.inner (d.symm (F y)) (mfderiv (𝓡 n) (𝓡 n) d.symm (F y) a)
        (mfderiv (𝓡 n) (𝓡 n) d.symm (F y) b) := by
    have hgE' : ∀ᶠ z in 𝓝 (F (c x)), ∀ a b : Qa ℝ (Fin n),
        gE.inner z a b = g.inner (d.symm z) (mfderiv (𝓡 n) (𝓡 n) d.symm z a)
          (mfderiv (𝓡 n) (𝓡 n) d.symm z b) := by
      simpa only [hFp] using hgE
    exact bzN.eventually hgE'
  have syS : ∀ᶠ y in 𝓝 (c x), ∀ a b, h.inner (c.symm y) a b =
      g.inner (f (c.symm y)) (mfderiv (𝓡 m) (𝓡 n) f (c.symm y) a)
        (mfderiv (𝓡 m) (𝓡 n) f (c.symm y) b) := by
    have hm' : ∀ᶠ p in 𝓝 (c.symm (c x)), ∀ a b, h.inner p a b =
        g.inner (f p) (mfderiv (𝓡 m) (𝓡 n) f p a)
          (mfderiv (𝓡 m) (𝓡 n) f p b) := by
      simpa only [hp] using d7
    exact hc.continuousAt.eventually hm'
  filter_upwards [hhE, syR, syS, emQ, hfc,
    extChartAt_target_mem_nhds' (mem_extChartAt_target x), hcomm.eventually_nhds]
    with y hyh hyg hym hyF hyf hyc syT a b
  have hcy : Ql (𝓡 m) (𝓡 m) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hyc).contMDiffAt
      (extChartAt_target_mem_nhds' hyc)
  have hyd : F y ∈ d.target := d.map_source hyf
  have hdy : Ql (𝓡 n) (𝓡 n) ∞ d.symm (F y) :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) (f x) hyd).contMDiffAt
      (extChartAt_target_mem_nhds' hyd)
  exact syP g h gE hE
    (hf.contMDiffAt.mdifferentiableAt (by simp)) (hcy.mdifferentiableAt (by simp))
    (hdy.mdifferentiableAt (by simp)) (hyF.differentiableAt (by simp))
    syT hym hyh hyg a b
end Poincare.Geometry.avP.aIX
end
section
noncomputable section
set_option warningAsError true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {E : Type*} [Qf E] [Qo ℝ E]
theorem oBj (p : M) {f : E → M} {K : Set E} {x : E}
    (hf : Qp 𝓘(ℝ, E) (𝓡 n) f K x)
    (hK : Qy ℝ K x)
    (hs : f x ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    fderivWithin ℝ ((chartAt (Qa ℝ (Fin n)) p) ∘ f) K x =
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) (f x)).comp
        (mfderivWithin 𝓘(ℝ, E) (𝓡 n) f K x) := by
  have hq := (mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt hs
  simpa only [mfderivWithin_eq_fderivWithin] using
    mfderiv_comp_mfderivWithin x hq hf hK.uniqueMDiffWithinAt
omit [Qe (𝓡 n) ∞ M] in
theorem oBk (e : ℂ ≃L[ℝ] E) (a : E)
    {f : E → M} {K : Set ℂ} {S : Set E} {z : ℂ}
    (hf : Qp 𝓘(ℝ, E) (𝓡 n) f S (a + e z))
    (hK : Qy ℝ K z) (hmap : MapsTo (fun w => a + e w) K S) :
    mfderivWithin 𝓘(ℝ, ℂ) (𝓡 n) (fun w => f (a + e w)) K z =
      (mfderivWithin 𝓘(ℝ, E) (𝓡 n) f S (a + e z)).comp e.toContinuousLinearMap := by
  have hP : Qu (fun w => a + e w) e.toContinuousLinearMap z :=
    e.hasFDerivAt.const_add a
  have hPd : Qp 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w => a + e w) K z :=
    hP.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  simpa +instances only [mfderivWithin_eq_fderivWithin,
    hP.hasFDerivWithinAt.fderivWithin hK] using!
    mfderivWithin_comp z hf hPd hmap hK.uniqueMDiffWithinAt
theorem oBg (p : M) (e : ℂ ≃L[ℝ] E) (a : E)
    {f : E → M} {K : Set ℂ} {S : Set E} {z : ℂ}
    (hf : Qp 𝓘(ℝ, E) (𝓡 n) f S (a + e z))
    (hK : Qy ℝ K z) (hmap : MapsTo (fun w => a + e w) K S)
    (hs : f (a + e z) ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    fderivWithin ℝ (fun w => (chartAt (Qa ℝ (Fin n)) p) (f (a + e w))) K z =
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) (f (a + e z))).comp
        ((mfderivWithin 𝓘(ℝ, E) (𝓡 n) f S (a + e z)).comp e.toContinuousLinearMap) := by
  have hP : Qu (fun w => a + e w) e.toContinuousLinearMap z :=
    e.hasFDerivAt.const_add a
  have hPd : Qp 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w => a + e w) K z :=
    hP.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  have hcomp := hf.comp z hPd hmap
  simpa +instances only [Function.comp_def, oBk e a hf hK hmap] using!
    oBj p hcomp hK hs
theorem uws (g : RiemannianMetric n M) (p : M)
    {gE : RiemannianMetric n (Qa ℝ (Fin n))}
    {f : E → M} {K : Set E} {x : E}
    (hf : Qp 𝓘(ℝ, E) (𝓡 n) f K x)
    (hK : Qy ℝ K x)
    (hs : f x ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    (hg : gE.jd ((chartAt (Qa ℝ (Fin n)) p) (f x)) =
      g.c7 (chartAt (Qa ℝ (Fin n)) p).symm
        ((chartAt (Qa ℝ (Fin n)) p) (f x))) (v w : E) :
    gE.inner ((chartAt (Qa ℝ (Fin n)) p) (f x))
        (fderivWithin ℝ ((chartAt (Qa ℝ (Fin n)) p) ∘ f) K x v)
        (fderivWithin ℝ ((chartAt (Qa ℝ (Fin n)) p) ∘ f) K x w) =
      g.inner (f x) (mfderivWithin 𝓘(ℝ, E) (𝓡 n) f K x v)
        (mfderivWithin 𝓘(ℝ, E) (𝓡 n) f K x w) := by
  rw [oBj p hf hK hs]
  change gE.jd _ _ _ = _
  rw [hg]
  have hsrc : f x ∈ (extChartAt (𝓡 n) p).source := by
    simpa only [extChartAt_source] using hs
  simpa +instances only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
    ContinuousLinearMap.comp_apply] using!
    aRH.c7J g p hsrc
      (mfderivWithin 𝓘(ℝ, E) (𝓡 n) f K x v)
      (mfderivWithin 𝓘(ℝ, E) (𝓡 n) f K x w)
theorem oBl (g : RiemannianMetric n M) (p : M)
    (e : ℂ ≃L[ℝ] E) (a : E)
    {gE : RiemannianMetric n (Qa ℝ (Fin n))}
    {f : E → M} {K : Set ℂ} {S : Set E} {z : ℂ}
    (hf : Qp 𝓘(ℝ, E) (𝓡 n) f S (a + e z))
    (hK : Qy ℝ K z) (hmap : MapsTo (fun w => a + e w) K S)
    (hs : f (a + e z) ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    (hg : gE.jd ((chartAt (Qa ℝ (Fin n)) p) (f (a + e z))) =
      g.c7 (chartAt (Qa ℝ (Fin n)) p).symm
        ((chartAt (Qa ℝ (Fin n)) p) (f (a + e z)))) (v w : ℂ) :
    gE.inner ((chartAt (Qa ℝ (Fin n)) p) (f (a + e z)))
        (fderivWithin ℝ (fun y => (chartAt (Qa ℝ (Fin n)) p) (f (a + e y))) K z v)
        (fderivWithin ℝ (fun y => (chartAt (Qa ℝ (Fin n)) p) (f (a + e y))) K z w) =
      g.inner (f (a + e z)) (mfderivWithin 𝓘(ℝ, E) (𝓡 n) f S (a + e z) (e v))
        (mfderivWithin 𝓘(ℝ, E) (𝓡 n) f S (a + e z) (e w)) := by
  have hP : Qu (fun y => a + e y) e.toContinuousLinearMap z :=
    e.hasFDerivAt.const_add a
  have hPd : Qp 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun y => a + e y) K z :=
    hP.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  have hcomp := hf.comp z hPd hmap
  have h := uws g p hcomp hK hs hg v w
  simpa +instances only [Function.comp_def, oBk e a hf hK hmap,
    ContinuousLinearMap.comp_apply] using! h
end PoincareMT.M64
end
end
section
noncomputable section
set_option warningAsError true
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff
namespace PoincareMT.M64
open amO atB
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem uvt
    {g : RiemannianMetric n E} (D : aO g)
    {H : ℂ → E} {r : ℝ} (hr : 0 < r)
    {c : ℝ → E} {sigma : ℝ → ℝ} (oO : ContDiff ℝ 1 sigma)
    (hc : ∀ s : ℝ, ‖(s : ℂ)‖ ≤ r → DifferentiableAt ℝ c (sigma s))
    {V : E → E} {U : Set E} (j : Fin n) (hU : IsOpen U)
    (hV : ContDiffOn ℝ ∞ V U) (hj : ∀ q ∈ U, V q j ≠ 0)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hHi : ContDiffOn ℝ ∞ H (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (hHU : MapsTo H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) U)
    (fq : ∀ s : ℝ, ‖(s : ℂ)‖ ≤ r → H (s : ℂ) = c (sigma s))
    (uvA : ∀ s : ℝ, ‖(s : ℂ)‖ ≤ r → V (H (s : ℂ)) = deriv c (sigma s))
    (abP : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z
      g.inner (H z) (T 1) (T 1) = g.inner (H z) (T I) (T I) ∧
        g.inner (H z) (T 1) (T I) = 0)
    (heq : ∀ z ∈ ball (0 : ℂ) r ∩ {w | 0 < w.im},
      ahO (amD H) z = bfp D H z (amD H z))
    (hzero : fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}) 0 ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ d < r ∧
      ContDiffOn ℝ 1 (amD H) (ball (0 : ℂ) d ∩ {z | 0 < z.im}) ∧
      MemLp (fun z => fderiv ℝ (amD H) z 1)
        2 (volume.restrict (ball (0 : ℂ) d ∩ {z | 0 < z.im})) ∧
      MemLp (fun z => fderiv ℝ (amD H) z I)
        2 (volume.restrict (ball (0 : ℂ) d ∩ {z | 0 < z.im})) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ z ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im},
        ∀ w ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im},
          ‖aEQ H r z - aEQ H r w‖ ≤ C * Real.sqrt ‖z - w‖ := by
  let : Nonempty (Fin n) := ⟨j⟩
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let K2 := closedBall (0 : ℂ) (r / 2) ∩ {z | 0 ≤ z.im}
  have hr2 : 0 < r / 2 := half_pos hr
  have hK2 : K2 ⊆ K := inter_subset_inter (closedBall_subset_closedBall (by linarith)) Subset.rfl
  have hW2 : (ball (0 : ℂ) (r / 2) ∩ {z | 0 < z.im}) ⊆
      (ball (0 : ℂ) r ∩ {z | 0 < z.im}) :=
    inter_subset_inter (ball_subset_ball (by linarith)) Subset.rfl
  have hder (z : ℂ) (hz : z ∈ K2) : fderivWithin ℝ H K2 z = fderivWithin ℝ H K z :=
    fderivWithin_subset hK2 ((bsY hr2).2.2.1 z hz)
      ((hH z (hK2 hz)).differentiableWithinAt one_ne_zero)
  have oR (z : ℂ) (hz : z ∈ K2) : aEQ H (r / 2) z = aEQ H r z := by
    unfold aEQ
    rw [hder z hz]
  let L := fun q => bOS (cZ2 (g.inner q) (V q) j)
  have hG : ContDiffOn ℝ ∞ g.jd U :=
    (contDiff_iff_contDiffAt.mpr g.afL).contDiffOn
  have hL : ContDiffOn ℝ ∞ L U :=
    bOS.contDiff.comp_contDiffOn (uvB j hG hV hj)
  have hunit (z : ℂ) (hz : z ∈ K2) : IsUnit (L (H z)) :=
    uvC _ _ j (hj _ (hHU (hK2 hz))) (g.pos _)
  have hreal (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (r / 2)) (hi : z.im = 0) :
      d6H j (b92 H L (r / 2) z) =
        b92 H L (r / 2) z := by
    have b93 : ‖z‖ < r := (mem_closedBall_zero_iff.mp hz).trans_lt (by linarith)
    have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
    have hz2 : z ∈ K2 := ⟨hz, by simp [hi]⟩
    have hzK : (z.re : ℂ) ∈ K := he.symm ▸ hK2 hz2
    have hnorm : ‖(z.re : ℂ)‖ < r := by rwa [he]
    have hh := uvD (hc z.re hnorm.le)
      oO j hH fq hnorm
      (uvA z.re hnorm.le) (hj _ (hHU hzK)) (abP _ hzK).1 (abP _ hzK).2
    have hh' : d6H j (b92 H L r z) =
        b92 H L r z := by simpa only [he] using hh
    simpa only [b92, oR z hz2] using hh'
  have h8q : fderivWithin ℝ H K2 0 ≠ 0 := by
    rw [hder 0 (by simp [K2, hr2.le])]
    exact hzero
  obtain ⟨d, hd, hdr, hqi, hq1, hqI, C, hC, aru⟩ :=
    uvE D (d6H j)
      (uvF j) (uvG j)
      hr2 hU hL (hH.mono hK2) (hHi.mono hW2) (hHU.mono hK2 Subset.rfl)
      hunit (fun z hz => heq z (hW2 hz)) hreal h8q
  refine ⟨d, hd, hdr.trans (by linarith), hqi, hq1, hqI, C, hC, ?_⟩
  intro z hz w hw
  have cQ : (closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}) ⊆ K2 :=
    inter_subset_inter (closedBall_subset_closedBall hdr.le) Subset.rfl
  rw [← oR z (cQ hz), ← oR w (cQ hw)]
  exact aru z hz w hw
end PoincareMT.M64
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
local instance : Qd (Qa ℝ (Fin 3)) e8 :=
  RiemannianMetric.aAN (n := 2) (M := aZ)
local instance : Qe (𝓡 3) ∞ e8 :=
  RiemannianMetric.aKB (n := 2) (M := aZ)
theorem p25 : mC aHr := by
  let : Qd (Qa ℝ (Fin (2 + 1))) e8 :=
    RiemannianMetric.aAN (n := 2) (M := aZ)
  let : Qe (𝓡 (2 + 1)) ∞ e8 :=
    RiemannianMetric.aKB (n := 2) (M := aZ)
  let h := ac3 (Poincare.Geometry.Riemannian.akh.ady 2)
    2 (by norm_num)
  apply h.kGA aHr
    aLm
  · intro z v w
    rw [d73]
    change ada 0 z v w =
      (ac3 (Poincare.Geometry.Riemannian.akh.ady 2)
        2 (by norm_num)).inner z.1 v.1 w.1 + v.2 * w.2
    rw [a0l,
      Poincare.Geometry.Riemannian.akh.buU]
    simp only [ada, sub_zero, mul_one,
      RiemannianMetric.a8E]
  · dsimp only [mC]
    infer_instance
def iB4 : e8 :=
  (Classical.choice (show Nonempty aZ from by
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := Qa ℝ (Fin 3))
      (x := 0) (r := 1)).mpr zero_le_one
    exact ⟨⟨x, hx⟩⟩), 0)
def fpi : ℝ :=
  (aHr.e6
    (aHr.ball iB4 (1 / 4))).toReal
theorem yyz : 0 < fpi := by
  apply ENNReal.toReal_pos
  · exact (aHr.d4J iB4
      (by norm_num : (0 : ℝ) < 1 / 4)).ne'
  · exact (aHr.cF4 p25
      iB4 (1 / 4)).ne
end PoincareMT
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem fEp (g : RiemannianMetric n M)
    {f h : aW → M} {z : aW} (hf : f =ᶠ[𝓝 z] h) :
    agl g f z = agl g h z := by
  have hi (v w : Qa ℝ (Fin n)) : g.inner (f z) v w = g.inner (h z) v w :=
    congrArg (fun p : M => g.inner p v w) hf.eq_of_nhds
  simp only [agl, xZ, hf.mfderiv_eq, hi]
  rfl
theorem enP (g : RiemannianMetric n M) (b : M)
    {φ : aW → M} {z : aW}
    (hφ : Qg (𝓡 2) (𝓡 n) φ z)
    (hz : φ z ∈ (extChartAt (𝓡 n) b).source) :
    agl g φ z =
      (1 / 2 : ℝ) * ∑ i : Fin 2,
        g.c7 (extChartAt (𝓡 n) b).symm (extChartAt (𝓡 n) b (φ z))
          (fderiv ℝ ((extChartAt (𝓡 n) b) ∘ φ) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (fderiv ℝ ((extChartAt (𝓡 n) b) ∘ φ) z (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  have hc : Qg (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b) (φ z) :=
    (contMDiffAt_extChartAt' (n := ∞)
      (by simpa only [extChartAt_source] using hz)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp z hc hφ
  rw [mfderiv_eq_fderiv] at hd
  unfold agl Matrix.trace xZ
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hd]
  exact (aRH.c7J g b hz _ _).symm
theorem yxI (g : RiemannianMetric n M) (b : M)
    {φ : ℝ × aW → M} {p : ℝ × aW}
    (hφ : Qg 𝓘(ℝ, ℝ × aW) (𝓡 n) φ p)
    (hp : φ p ∈ (extChartAt (𝓡 n) b).source) :
    agl g (fun z => φ (p.1, z)) p.2 =
      (1 / 2 : ℝ) * ∑ i : Fin 2,
        g.c7 (extChartAt (𝓡 n) b).symm (extChartAt (𝓡 n) b (φ p))
          (fderiv ℝ ((extChartAt (𝓡 n) b) ∘ φ) p (0, EuclideanSpace.basisFun (Fin 2) ℝ i))
          (fderiv ℝ ((extChartAt (𝓡 n) b) ∘ φ) p (0, EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  have hi : Qg (𝓡 2) 𝓘(ℝ, ℝ × aW) (fun z => (p.1, z)) p.2 :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt.mdifferentiableAt
  have sO : Qg (𝓡 2) (𝓡 n) (fun z => φ (p.1, z)) p.2 := hφ.comp p.2 hi
  rw [enP g b sO hp]
  have hc : Qg (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b) (φ p) :=
    (contMDiffAt_extChartAt' (n := ∞)
      (by simpa only [extChartAt_source] using hp)).mdifferentiableAt (by simp)
  have hu : Ja ℝ ((extChartAt (𝓡 n) b) ∘ φ) p :=
    (hc.comp p hφ).differentiableAt
  have hd : Qu (fun z => extChartAt (𝓡 n) b (φ (p.1, z)))
      ((fderiv ℝ ((extChartAt (𝓡 n) b) ∘ φ) p).comp
        (ContinuousLinearMap.inr ℝ ℝ aW)) p.2 :=
    HasFDerivAt.comp p.2 (f := fun z : aW => (p.1, z))
      (g := (extChartAt (𝓡 n) b) ∘ φ) hu.hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  dsimp only [Function.comp_def] at hd ⊢
  rw [hd.fderiv]
  rfl
theorem yxJ (g : RiemannianMetric n M)
    {φ : ℝ × aW → M} {p : ℝ × aW}
    (hφ : Ql 𝓘(ℝ, ℝ × aW) (𝓡 n) ∞ φ p) :
    Qh ℝ ∞ (fun q : ℝ × aW => agl g (fun z => φ (q.1, z)) q.2) p := by
  let b := φ p
  let c := extChartAt (𝓡 n) b
  let u := c ∘ φ
  let B := g.c7 c.symm
  have hc : Ql (𝓡 n) (𝓡 n) ∞ c (φ p) := contMDiffAt_extChartAt
  have hu : Qh ℝ ∞ u p := contMDiffAt_iff_contDiffAt.mp (hc.comp p hφ)
  have hB : Qh ℝ ∞ B (u p) :=
    (g.apf b).contDiffAt
      ((isOpen_extChartAt_target b).mem_nhds (c.map_source (mem_extChartAt_source b)))
  have hdu (i : Fin 2) : Qh ℝ ∞
      (fun q => fderiv ℝ u q (0, EuclideanSpace.basisFun (Fin 2) ℝ i)) p :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hE : Qh ℝ ∞ (fun q => (1 / 2 : ℝ) * ∑ i : Fin 2,
      B (u q) (fderiv ℝ u q (0, EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ u q (0, EuclideanSpace.basisFun (Fin 2) ℝ i))) p :=
    contDiffAt_const.mul (ContDiffAt.sum fun i _ =>
      (((hB.comp p hu).clm_apply (hdu i)).clm_apply (hdu i)))
  apply hE.congr_of_eventuallyEq
  have lC : ∀ᶠ q in 𝓝 p, φ q ∈ c.source :=
    hφ.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source b).mem_nhds (mem_extChartAt_source b))
  have iJ : ∀ᶠ q in 𝓝 p, Ql 𝓘(ℝ, ℝ × aW) (𝓡 n) 1 φ q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hφ.of_le (by simp))
  filter_upwards [lC, iJ]
    with q hq hφq
  exact yxI g b (hφq.mdifferentiableAt one_ne_zero) hq
end PoincareMT
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open PoincareMT.adN
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem yMd
    {n : ℕ} {T' T : ℝ} (S : auw n T' T)
    (hT : T' < 0 ∧ 0 < T)
    {W : Set ℝ} (hW : IsOpen W) (cKv : W.OrdConnected)
    (ko : Ioo T' T ⊆ W)
    {J : ℕ → Set ℝ}
    (aeN : ∀ k, bY n (S.carrier k).carrier (J k))
    (d7 : ∀ k, (aeN k).metric = (S.flow k).flow.metric)
    (htime : ∀ a b : ℝ, Icc a b ⊆ W →
      ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (e : ∀ k i, Piece U i → (S.carrier k).carrier)
    (L : ℕ → ℝ≥0)
    (he : letI : ∀ k, MetricSpace (S.carrier k).carrier :=
        fun k => (S.carrier k).aTE ((aeN k).metric 0)
      ∀ k i, LipschitzWith (L i) (e k i))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (jG : letI : ∀ k, MetricSpace (S.carrier k).carrier :=
        fun k => (S.carrier k).aTE ((aeN k).metric 0)
      ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
    (hb : letI : ∀ k, MetricSpace (S.carrier k).carrier :=
        fun k => (S.carrier k).aTE ((aeN k).metric 0)
      ∀ i j (x : Piece U i) (y : Piece U j), ∃ B : ℝ,
        ∀ k, dist (e k i x) (e k j y) ≤ B)
    {i₀ : ℕ} (q : Piece U i₀)
    (hbase : ∀ k, e k i₀ q = (S.flow k).base)
    (hcover : letI : ∀ k, MetricSpace (S.carrier k).carrier :=
        fun k => (S.carrier k).aTE ((aeN k).metric 0)
      ∀ R : ℝ, 0 < R → ∃ s : Finset ℕ, ∃ K : ∀ i, Set (Piece U i),
        (∀ i ∈ s, IsCompact (K i)) ∧
          ∀ᶠ k in atTop, ball (e k i₀ q) R ⊆ ⋃ i ∈ s, e k i '' K i)
    (aBS : ∀ i K, IsCompact K → K ⊆ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤ ((aeN k).metric 0).c7
          (aeT U hU (e k i)) x v v)
    (qO : ∀ i K, IsCompact K → K ⊆ W ×ˢ U i → ∀ m : ℕ, ∃ B : ℝ,
      ∀ᶠ k in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
          ((aeN k).metric z.1).c7
            (aeT U hU (e k i)) z.2) z‖ ≤ B)
    (mo : ∀ t ∈ W, ∀ i x, x ∈ U i → ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop,
      ∀ v, a * ‖v‖ ^ 2 ≤ ((aeN k).metric t).c7
        (aeT U hU (e k i)) x v v) :
    ∃ G : adL S,
      letI : TopologicalSpace G.f9.carrier := G.f9.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) G.f9.carrier :=
        G.f9.chartedSpace
      letI : IsManifold (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
      ∃ F : bY n G.f9.carrier W,
        F.metric = G.m4.flow.metric ∧
        G.f9.aio (F.metric 0) ∧
        ∀ q' : G.f9.carrier, ∀ m : ℕ,
          ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsCompact K →
          K ⊆ W ×ˢ (extChartAt (𝓡 n) q').target → TendstoUniformlyOn
            (fun k => iteratedFDeriv ℝ m
              (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
                ((aeN (G.subsequence k)).metric z.1).c7
                  ((fun x => ((G.embedding k).toFun (0, x)).2) ∘
                    (extChartAt (𝓡 n) q').symm) z.2))
            (iteratedFDeriv ℝ m
              (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
                (F.metric z.1).c7
                  (extChartAt (𝓡 n) q').symm z.2)) atTop K := by
  classical
  let : ∀ k, MetricSpace (S.carrier k).carrier :=
    fun k => (S.carrier k).aTE ((aeN k).metric 0)
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  have hconn : ∀ k (x : (S.carrier k).carrier) r, IsPreconnected (ball x r) := by
    intro k x r
    rw [d5.dDV]
    exact ((aeN k).metric 0).isPreconnected_ball x r
  obtain ⟨ρ, hρ, B, aHj, bfJ, D, hD, hbound, g, lV,
      F, hF, hcoeff, _hquotientJets⟩ :=
    yMe U hU e L he c hc jG
      hopen hconn hsmooth hb hW cKv (ko hT) aeN htime aBS qO mo
  let hp := fun i j x y => (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := a7W hp L (fun k => he (ρ k)) c hc (fun k => jG (ρ k))
    (fun k => hopen (ρ k)) (fun k => hconn (ρ k))
  let hO := cIh U hU hp L (fun k => he (ρ k)) c hc
    (fun k => jG (ρ k)) (fun k => hopen (ρ k)) (fun k => hconn (ρ k))
    (fun k => hsmooth (ρ k)) hbound
  let hclosed := eO9 hp L (fun k => he (ρ k)) c hc
    (fun k => jG (ρ k)) (fun k => hopen (ρ k)) (fun k => hconn (ρ k))
  let := atE U hU O
  let := aQU U hU O hO
  have asK : ∀ R : ℝ, 0 < R → ∃ s : Finset ℕ, ∃ K : ∀ i, Set (Piece U i),
      (∀ i ∈ s, IsCompact (K i)) ∧
        ∀ᶠ k in atTop, ball (e (ρ k) i₀ q) R ⊆ ⋃ i ∈ s, e (ρ k) i '' K i := by
    intro R hR
    obtain ⟨s, K, hK, hcov⟩ := hcover R hR
    exact ⟨s, K, hK, hρ.tendsto_atTop.eventually hcov⟩
  obtain ⟨hconnected, E, hE, hEc, hEp, hEK, ctF, a1g, σ, hσ,
      f, hf, akM, a0E, alQ⟩ :=
    ivm U hU hD L
      (fun k => he (ρ k)) c hc (fun k => jG (ρ k)) (fun k => hopen (ρ k))
      (fun k => hconn (ρ k)) (fun k => hsmooth (ρ k)) hbound q asK
  let : ConnectedSpace (Quotient O.setoid) := hconnected
  have a4k : Monotone E := monotone_nat_of_le_succ fun j =>
    subset_closure.trans (ctF j)
  have aI4 : ∀ a b : ℝ, Icc a b ⊆ W →
      ∀ᶠ k in atTop, Icc a b ⊆ J (ρ (σ k)) :=
    fun a b hab => (hρ.comp hσ).tendsto_atTop.eventually (htime a b hab)
  have c0W : ∀ i m K, IsCompact K → K ⊆ W ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
          ((aeN (ρ (σ k))).metric z.1).c7
            (aeT U hU (f k ∘ O.include i)) z.2))
      (iteratedFDeriv ℝ m (B i)) atTop K := by
    apply mfK U hU O hO
      hE a4k a1g f (fun k => (hf k).2.1)
      L (fun k => he (ρ (σ k))) c hc (fun k => jG (ρ (σ k)))
      (fun k => hopen (ρ (σ k))) (fun k => hconn (ρ (σ k)))
      (fun k => hsmooth (ρ (σ k))) akM a0E
      W hW (fun k => (aeN (ρ (σ k))).metric) B aHj ?_
      (fun i m K hK hKU V hV =>
        hσ.tendsto_atTop.eventually (bfJ i m K hK hKU V hV))
    intro i z hz
    obtain ⟨a, b, _, f01, eyQ⟩ :=
      exists_Icc_mem_subset_of_mem_nhds (hW.mem_nhds hz.1)
    have hab : z.1 ∈ Ioo a b := Icc_mem_nhds_iff.mp f01
    refine ⟨Ioo a b ×ˢ U i, isOpen_Ioo.prod (hU i), ⟨hab, hz.2⟩, ?_⟩
    filter_upwards [aI4 a b eyQ] with k hk
    exact gLx U hU
      (hsmooth (ρ (σ k)) i).contMDiff
      ((aeN (ρ (σ k))).smooth.mono
        (prod_mono (Ioo_subset_Icc_self.trans hk) (Subset.refl _))) isOpen_Ioo
  let C := O.cl1 U hU hO hclosed
  let yMl : anZ n T' T C :=
    C.beo F (O.include i₀ q) ko (hT.1.trans hT.2)
  have yMm : ∀ i m K, IsCompact K → K ⊆ Ioo T' T ×ˢ U i →
      TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m
          (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
            ((S.flow (ρ (σ k))).flow.metric z.1).c7
              (aeT U hU (f k ∘ O.include i)) z.2))
        (iteratedFDeriv ℝ m (B i)) atTop K := by
    intro i m K hK hKU
    simpa only [d7] using c0W i m K hK
      (hKU.trans (prod_mono ko (Subset.refl _)))
  let G0 := mfL U hU O hO hclosed
    (fun k => S.flow (ρ (σ k))) yMl g lV hF hE hEc hEK a4k a1g
    f (fun k => (hf k).1) (fun k => (hf k).2.1) hEp
    (fun k => (hf k).2.2.trans (hbase (ρ (σ k)))) B
    (fun i => (aHj i).continuousOn.mono (prod_mono ko (Subset.refl _)))
    (fun t ht => hcoeff t (ko ht)) yMm
  have hcomplete : C.aio (F.metric 0) := by
    apply G0.mfM hT
    intro A hA
    obtain ⟨j, hj⟩ := alQ A hA
    refine ⟨j, hj.mono fun k hk x hx => ?_⟩
    have h := hk x hx
    rw [hbase (ρ (σ k))] at h
    change ENNReal.ofReal A ≤
      ((S.carrier (ρ (σ k))).bck ((aeN (ρ (σ k))).metric 0)).edist
        (S.flow (ρ (σ k))).base (f k x) at h
    rw [congrArg (fun metric => metric 0) (d7 (ρ (σ k)))] at h
    exact h
  let G : adL S := G0.reindex (hρ.comp hσ)
  refine ⟨G, F, rfl, hcomplete, ?_⟩
  intro q' m K hK aHh
  obtain ⟨i, _, htarget, yQ⟩ := jBl U hU O q'
  have hKU : K ⊆ W ×ˢ U i := by
    simpa only [htarget] using aHh
  have abE : EqOn
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
        (F.metric z.1).c7 (extChartAt (𝓡 n) q').symm z.2)
      (B i) (W ×ˢ U i) := by
    rw [hF, yQ]
    exact mfx U hU O hO
      (fun i t => g t i) lV B hcoeff i
  have hsource (k : ℕ) := p7W
    U hU O q' i yQ (aeN (ρ (σ k))).metric (fun _ => f k) m
  apply ((c0W i m K hK hKU).congr ?_).congr_right ?_
  · exact Eventually.of_forall fun k p _ => congrFun (hsource k).symm p
  · intro p hp
    exact ((baA (hW.prod (hU i)) abE m) (hKU hp)).symm
end PoincareMT.M30
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.adY
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type*} [Qc M] [Qd E M]
  [Qe (𝓡 3) ∞ M]
theorem wf7
    (g : RiemannianMetric 3 M) (Φ : e8 → M)
    (c : ℝ) (theta : aZ) (s : ℝ) {p : E}
    (hΦ : Qg IC (𝓡 3) Φ (aw9 theta s p)) :
    amj (fun z v w => c * oP g Φ z v w)
      theta s p = c • g.aiY (Φ ∘ aw9 theta s) p := by
  have hd := mfderiv_comp p hΦ
    ((dcx theta s p).mdifferentiableAt (by simp))
  have hdv (v : E) : mfderiv (𝓡 3) (𝓡 3) (Φ ∘ aw9 theta s) p v =
      mfderiv IC (𝓡 3) Φ (aw9 theta s p)
        (mfderiv (𝓡 3) IC (aw9 theta s) p v) :=
    congrArg (fun D => D v) hd
  apply cg4
  intro i j
  rw [amj, bMn]
  have jU : aqK p + (0, s) =
      (aDs p, ahr p + s) := by
    apply Prod.ext
    · exact add_zero _
    · rfl
  rw [jU]
  have hP (k : Fin 3) : aDs (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      (oK k).1 :=
    congrArg Prod.fst (b1T k)
  simp only [smul_apply, smul_eq_mul,
    RiemannianMetric.cGz, hdv,
    cJh, hP, bXy]
  rfl
theorem peS
    (g : RiemannianMetric 3 M) (Φ : e8 → M)
    (c : ℝ) (theta : aZ) (s : ℝ)
    {U : Set e8} (hU : IsOpen U) (hz : (theta, s) ∈ U)
    (hΦ : Qi IC (𝓡 3) ∞ Φ U) :
    amj (fun z v w => c * oP g Φ z v w) theta s
      =ᶠ[𝓝 (0 : E)] fun p =>
        c • g.aiY (Φ ∘ aw9 theta s) p := by
  have hzero : aw9 theta s 0 ∈ U := by
    simpa only [dTs] using hz
  filter_upwards [((dcx theta s).continuous.continuousAt).preimage_mem_nhds
    (hU.mem_nhds hzero)] with p hp
  exact wf7 g Φ c theta s
    ((hΦ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
theorem lFg
    {M' : Type*} [Qc M'] [Qd E M']
    [Qe (𝓡 3) ∞ M']
    (g : RiemannianMetric 3 M) (g' : RiemannianMetric 3 M')
    (Φ : e8 → M) (Φ' : e8 → M')
    (c c' : ℝ) (theta : aZ) (s : ℝ)
    {U : Set e8} (hU : IsOpen U) (hz : (theta, s) ∈ U)
    (hΦ : Qi IC (𝓡 3) ∞ Φ U)
    (hΦ' : Qi IC (𝓡 3) ∞ Φ' U) (j : ℕ) :
    iteratedFDeriv ℝ j (fun p =>
      aVP (fun z v w => c * oP g Φ z v w) theta s p -
      aVP (fun z v w => c' * oP g' Φ' z v w) theta s p) 0 =
    iteratedFDeriv ℝ j (fun p =>
      c • g.aiY (Φ ∘ aw9 theta s) p -
      c' • g'.aiY (Φ' ∘ aw9 theta s) p) 0 := by
  suffices he : (fun p =>
      aVP (fun z v w => c * oP g Φ z v w) theta s p -
      aVP (fun z v w => c' * oP g' Φ' z v w) theta s p)
      =ᶠ[𝓝 (0 : E)] (fun p =>
        c • g.aiY (Φ ∘ aw9 theta s) p -
        c' • g'.aiY (Φ' ∘ aw9 theta s) p) from
    (he.iteratedFDeriv ℝ j).self_of_nhds
  filter_upwards [peS g Φ c theta s hU hz hΦ,
    peS g' Φ' c' theta s hU hz hΦ'] with p hp hp'
  rw [← dDw, ← dDw]
  simp only
  rw [hp, hp']
  abel
end PoincareMT.adY
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set
open scoped ContDiff Topology
namespace PoincareMT.aF4
variable {E : Type*} [Qf E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private def lFo
    (p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) :
    E →L[ℝ] E →L[ℝ] E :=
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toLinearIsometry.toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E p.1.inverse).comp
    ((2⁻¹ : ℝ) • (p.2 + (flipL.comp p.2).flip - flipL.comp p.2.flip))
private theorem peT
    {p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)}
    (hp : p.1.IsInvertible) :
    Qh ℝ ∞ lFo p := by
  have hi : Qh ℝ ∞
      (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) =>
        q.1.inverse) p := hp.contDiffAt_map_inverse.comp p contDiffAt_fst
  have hf : Jb ℝ ∞ (fun A : E →L[ℝ] E →L[ℝ] ℝ => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).contDiff
  have hf' : Jb ℝ ∞ (fun A : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).contDiff
  unfold lFo
  fun_prop
theorem peQ
    {ι : Type*} {A : ι → E → E →L[ℝ] E →L[ℝ] ℝ} (x : ι → E)
    (hA : ∀ i, Qh ℝ ∞ (A i) (x i)) (m : ℕ)
    (qO : ∃ C : ℝ, ∀ i j, j ≤ m + 1 →
      ‖iteratedFDeriv ℝ j (A i) (x i)‖ ≤ C)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ i v, a * ‖v‖ ^ 2 ≤ A i (x i) v v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i j, j ≤ m →
      ‖iteratedFDeriv ℝ j (abq.aaZ (A i)) (x i)‖ ≤ C := by
  obtain ⟨CA, hCA⟩ := qO
  let B := max CA 1
  have hB : 1 ≤ B := le_max_right _ _
  let p := fun i y => (A i y, fderiv ℝ (A i) y)
  have hD (i : ι) : Qh ℝ ∞ (fderiv ℝ (A i)) (x i) :=
    (hA i).fderiv_right (m := ∞) (by simp)
  have hps (i : ι) : Qh ℝ ∞ (p i) (x i) := (hA i).prodMk (hD i)
  have hpj (i : ι) (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (p i) (x i)‖ ≤ B := by
    dsimp only [p]
    erw [iteratedFDeriv_prodMk (hA i) (hD i) (by exact_mod_cast le_top),
      ContinuousMultilinearMap.opNorm_prod]
    apply max_le
    · exact (hCA i j (by omega)).trans (le_max_left _ _)
    · rw [norm_iteratedFDeriv_fderiv]
      exact (hCA i (j + 1) (by omega)).trans (le_max_left _ _)
  let H := (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
  let K : Set H :=
    {Q : E →L[ℝ] E →L[ℝ] ℝ | ‖Q‖ ≤ B ∧ ∀ v, a * ‖v‖ ^ 2 ≤ Q v v} ×ˢ
      Metric.closedBall (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) B
  let : ProperSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
    FiniteDimensional.proper ℝ _
  have hK : Qm K := (kOM (E := E) a B).prod
    (isCompact_closedBall _ _)
  obtain ⟨L, hL, hLj⟩ := adY.eSA hK
    (fun q hq => peT
      (bu6 ha hq.1.2)) m
  have hpK (i : ι) : p i (x i) ∈ K := by
    refine ⟨⟨?_, hell i⟩, ?_⟩
    · simpa only [norm_iteratedFDeriv_zero] using
        (hCA i 0 (Nat.zero_le _)).trans (le_max_left CA 1)
    · simpa only [Metric.mem_closedBall, dist_zero_right, p, norm_iteratedFDeriv_one] using
        (hCA i 1 (by omega)).trans (le_max_left CA 1)
  refine ⟨max 1 (m.factorial * L * B ^ m), le_max_left _ _, ?_⟩
  intro i j hj
  have heq : abq.aaZ (A i) =
      lFo ∘ p i := rfl
  rw [heq]
  apply le_trans (adY.fTe (hps i)
    (peT (bu6 ha (hell i)))
    j hB (fun l hl => hLj l (hl.trans hj) (p i (x i)) (hpK i))
    (fun l _ hl => hpj i l (hl.trans hj)))
  apply le_trans _ (le_max_right _ _)
  gcongr
end PoincareMT.aF4
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M] [Qd E₃ M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem peL
    (N : d9 g) (theta : aZ) (s : ℝ)
    {p : E₃} (hp : p ∈ aL0 N s) :
    (aZW N).aiY (aku N theta s) p =
      asv p +
        aVP (fun z v w => byE N z v w) theta s p := by
  rw [RiemannianMetric.gn3,
    evk N theta s hp]
  have h := congrFun
    (dDw (fun z v w => byE N z v w)
      theta s) p
  rw [← h]
  abel
theorem wfQ
    (N : d9 g) (z : e8)
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    (aZW N).aiY (aku N z.1 z.2)
      =ᶠ[𝓝 0] fun p => asv p +
        aVP (fun z v w => byE N z v w) z.1 z.2 p := by
  filter_upwards [(bjo N z.2).mem_nhds
    (bmU N hz)] with p hp
  exact peL N z.1 z.2 hp
theorem wfR
    (N : d9 g) (z : e8)
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (m : ℕ) :
    iteratedFDeriv ℝ m
      ((aZW N).aiY (aku N z.1 z.2)) 0 =
      iteratedFDeriv ℝ m asv 0 +
        iteratedFDeriv ℝ m
          (aVP (fun z v w => byE N z v w) z.1 z.2) 0 := by
  rw [((wfQ N z hz).iteratedFDeriv ℝ m).self_of_nhds]
  apply fun_iteratedFDeriv_add_apply
  · exact cmW.contDiffAt.of_le (by exact_mod_cast le_top)
  · exact (gDm N.aj0.close z hz).of_le
      (by exact_mod_cast le_top)
theorem wfS (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qc M] [Qd E₃ M]
        [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
        (N : d9 g), m ≤ ⌊N.epsilon⁻¹⌋₊ →
        ∀ z : e8, z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
          ‖iteratedFDeriv ℝ m
            ((aZW N).aiY
              (aku N z.1 z.2)) 0‖ ≤ C := by
  obtain ⟨A, hA, hbound⟩ := jLa m
  refine ⟨‖iteratedFDeriv ℝ m asv 0‖ + A,
    by positivity, ?_⟩
  intro M _ _ _ g N hm z hz
  rw [wfR N z hz m]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  apply (hbound N.epsilon_pos N.aj0.close hm z hz).trans
  exact (mul_le_mul_of_nonneg_left (show N.epsilon ≤ 1 by
    linarith [N.aiJ]) hA.le).trans_eq (mul_one A)
theorem peM (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qc M] [Qd E₃ M]
        [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
        (N : d9 g) (j : ℕ), j ≤ m → j ≤ ⌊N.epsilon⁻¹⌋₊ →
        ∀ z : e8, z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
          ‖iteratedFDeriv ℝ j
            ((aZW N).aiY
              (aku N z.1 z.2)) 0‖ ≤ C := by
  classical
  choose A hA hbound using fun j : Fin (m + 1) =>
    wfS.{u} j
  have hsum : 0 ≤ ∑ j, A j := Finset.sum_nonneg (fun j _ => (hA j).le)
  refine ⟨1 + ∑ j, A j, by linarith, ?_⟩
  intro M _ _ _ g N j hj horder z hz
  let j' : Fin (m + 1) := ⟨j, by omega⟩
  have hle : A j' ≤ ∑ l, A l :=
    Finset.single_le_sum (fun l _ => (hA l).le) (Finset.mem_univ j')
  exact (hbound j' N horder z hz).trans (by linarith)
end PoincareMT.adY
end
section
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aF4
variable {E : Type*} [Qf E] [Qo ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
theorem wfK
    {ι : Type*} {f : ι → E → E} (x : ι → E)
    {A B : ι → E → cYI E}
    (hf : ∀ i, Qh ℝ ∞ (f i) (x i))
    (hA : ∀ i, Qh ℝ ∞ (A i) (x i))
    (hB : ∀ i, Qh ℝ ∞ (B i) (f i (x i)))
    (m : ℕ)
    (hAj : ∃ C : ℝ, ∀ i j, j ≤ m → ‖iteratedFDeriv ℝ j (A i) (x i)‖ ≤ C)
    (hBj : ∃ C : ℝ, ∀ i j, j ≤ m → ‖iteratedFDeriv ℝ j (B i) (f i (x i))‖ ≤ C)
    (hzero : ∃ C : ℝ, ∀ i, ‖f i (x i)‖ ≤ C)
    (fO : ∃ C : ℝ, ∀ i, ‖fderiv ℝ (f i) (x i)‖ ≤ C)
    (hEq : ∀ i, ∀ᶠ y in 𝓝 (x i),
      fderiv ℝ (fderiv ℝ (f i)) y =
        eop (A i y, (B i (f i y), fderiv ℝ (f i) y))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i j, j ≤ m + 2 →
      ‖iteratedFDeriv ℝ j (f i) (x i)‖ ≤ C := by
  obtain ⟨CA, hCA⟩ := hAj
  obtain ⟨CB, hCB⟩ := hBj
  obtain ⟨C₀, hC₀⟩ := hzero
  obtain ⟨C₁, hC₁⟩ := fO
  let D := fun i => fderiv ℝ (f i)
  have hD (i : ι) : Qh ℝ ∞ (D i) (x i) :=
    (hf i).fderiv_right (m := ∞) (by simp)
  have hDj : ∀ n, n ≤ m + 1 → ∃ C : ℝ, 1 ≤ C ∧
      ∀ i j, j ≤ n → ‖iteratedFDeriv ℝ j (D i) (x i)‖ ≤ C := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨max C₁ 1, le_max_right _ _, ?_⟩
        intro i j hj
        have : j = 0 := by omega
        subst j
        simpa only [norm_iteratedFDeriv_zero] using (hC₁ i).trans (le_max_left C₁ 1)
    | succ n ih =>
        intro hn
        have hnm : n ≤ m := by omega
        obtain ⟨C, hC, hCj⟩ := ih (by omega)
        let Q := max C (max C₀ 1)
        have hQ : 1 ≤ Q := (le_max_right C₀ 1).trans (le_max_right C (max C₀ 1))
        have hfj (i : ι) (j : ℕ) (hj : j ≤ n) :
            ‖iteratedFDeriv ℝ j (f i) (x i)‖ ≤ Q := by
          cases j with
          | zero =>
              simpa only [norm_iteratedFDeriv_zero] using
                (hC₀ i).trans ((le_max_left C₀ 1).trans (le_max_right C (max C₀ 1)))
          | succ j =>
              rw [← norm_iteratedFDeriv_fderiv]
              exact (hCj i j (by omega)).trans (le_max_left _ _)
        let CB' := max CB 0
        have hCB' : 0 ≤ CB' := le_max_right _ _
        let T := max 1 (max CA (max (n.factorial * CB' * Q ^ n) C))
        have hT : 1 ≤ T := le_max_left _ _
        have hCT : C ≤ T :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        have wfL : CA ≤ T := (le_max_left _ _).trans (le_max_right _ _)
        let p := fun i y => (A i y, (B i (f i y), D i y))
        have hps (i : ι) : Qh ℝ ∞ (p i) (x i) :=
          (hA i).prodMk (((hB i).comp (x i) (hf i)).prodMk (hD i))
        have hpj (i : ι) (j : ℕ) (hj : j ≤ n) :
            ‖iteratedFDeriv ℝ j (p i) (x i)‖ ≤ T := by
          have wfM : ‖iteratedFDeriv ℝ j (B i ∘ f i) (x i)‖ ≤
              n.factorial * CB' * Q ^ n := by
            apply (adY.fTe (hf i) (hB i) j hQ
              (fun l hl => (hCB i l ((hl.trans hj).trans hnm)).trans (le_max_left _ _))
              (fun l _ hl => hfj i l (hl.trans hj))).trans
            gcongr
          have hsB : Qh ℝ ∞ (fun y => B i (f i y)) (x i) :=
            (hB i).comp (x i) (hf i)
          have peK : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
          have oaK := iteratedFDeriv_prodMk (hA i) (hsB.prodMk (hD i)) peK
          have oaL := iteratedFDeriv_prodMk hsB (hD i) peK
          change ‖iteratedFDeriv ℝ j (fun y => (A i y, (B i (f i y), D i y))) (x i)‖ ≤ T
          have wfN := ContinuousMultilinearMap.opNorm_prod
            (G := cYI E) (G' := cYI E × (E →L[ℝ] E))
            (iteratedFDeriv ℝ j (A i) (x i))
            (iteratedFDeriv ℝ j (fun y => (B i (f i y), D i y)) (x i))
          have wfO := ContinuousMultilinearMap.opNorm_prod
            (G := cYI E) (G' := E →L[ℝ] E)
            (iteratedFDeriv ℝ j (fun y => B i (f i y)) (x i))
            (iteratedFDeriv ℝ j (D i) (x i))
          rw [oaK, wfN, oaL, wfO]
          exact max_le ((hCA i j (hj.trans hnm)).trans wfL)
            (max_le (wfM.trans ((le_max_left _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))) ((hCj i j hj).trans hCT))
        let H := cYI E × (cYI E × (E →L[ℝ] E))
        let : ProperSpace H := FiniteDimensional.proper ℝ H
        obtain ⟨L, hL, hLj⟩ := adY.eSA
          (isCompact_closedBall (0 : H) T)
          (fun _ _ => kOI.contDiffAt) n
        have a5s (i : ι) : p i (x i) ∈ Metric.closedBall (0 : H) T := by
          rw [Metric.mem_closedBall, @dist_zero_right H _ (p i (x i))]
          simpa only [norm_iteratedFDeriv_zero] using
            hpj i 0 (Nat.zero_le n)
        let wfP := max C (n.factorial * L * T ^ n)
        refine ⟨wfP, hC.trans (le_max_left _ _), ?_⟩
        intro i j hj
        by_cases hjn : j ≤ n
        · exact (hCj i j hjn).trans (le_max_left _ _)
        have g9K : j = n + 1 := by omega
        subst j
        have he : fderiv ℝ (D i) =ᶠ[𝓝 (x i)]
            (fun y => eop (p i y)) := hEq i
        rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ n).self_of_nhds]
        have hb := adY.fTe (hps i)
          kOI.contDiffAt n hT
          (fun l hl => hLj l hl (p i (x i)) (a5s i))
          (fun l _ hl => hpj i l hl)
        exact hb.trans (le_max_right _ _)
  obtain ⟨C, hC, hCj⟩ := hDj (m + 1) le_rfl
  refine ⟨max C C₀, hC.trans (le_max_left _ _), ?_⟩
  intro i j hj
  cases j with
  | zero =>
      simpa only [norm_iteratedFDeriv_zero] using (hC₀ i).trans (le_max_right C C₀)
  | succ j =>
      rw [← norm_iteratedFDeriv_fderiv]
      exact (hCj i j (by omega)).trans (le_max_left _ _)
end PoincareMT.aF4
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.bmS
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem peN
    {κ : Type*} {l : Filter κ}
    {ι : Type*} {f : ι → E → E} (x : ι → E) {K : Set E}
    {B : κ → E → E →L[ℝ] E →L[ℝ] ℝ}
    (hf : ∀ i, Qh ℝ ∞ (f i) (x i))
    (hmap : ∀ i, f i (x i) ∈ K)
    (hBs : ∀ᶠ k in l, ∀ y ∈ K, Qh ℝ ∞ (B k) y)
    (m : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hfj : ∀ i j, 1 ≤ j → j ≤ m + 1 →
      ‖iteratedFDeriv ℝ j (f i) (x i)‖ ≤ C)
    (hBj : ∀ η : ℝ, 0 < η → ∀ᶠ k in l, ∀ y ∈ K, ∀ j, j ≤ m →
      ‖iteratedFDeriv ℝ j (B k) y‖ ≤ η)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in l, ∀ i j, j ≤ m →
      ‖iteratedFDeriv ℝ j (fun y => (B k (f i y)).bilinearComp
        (fderiv ℝ (f i) y) (fderiv ℝ (f i) y)) (x i)‖ ≤ η := by
  let D : ℝ := 2 ^ m * 2 ^ m * m.factorial * C ^ m * C * C
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hD : 0 < D := by dsimp [D]; positivity
  have hηD : 0 < η / D := div_pos hη hD
  filter_upwards [hBs, hBj (η / D) hηD] with k hks hkj i j hj
  apply (adY.peR
    (hf i) (hks _ (hmap i)) j hηD.le hC
    (fun l hl => hkj _ (hmap i) l (hl.trans hj))
    (fun l hl hl' => hfj i l hl (by omega))).trans
  calc
    (2 ^ j * 2 ^ j * j.factorial * C ^ j * C * C) * (η / D) ≤ D * (η / D) := by
      dsimp [D]
      gcongr
      all_goals norm_num
    _ = η := mul_div_cancel₀ η hD.ne'
theorem wf6
    {ι : Type*} {f : ι → E → E} (x : ι → E) {K : Set E}
    {B : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    (hf : ∀ i, Qh ℝ ∞ (f i) (x i))
    (hmap : ∀ i, f i (x i) ∈ K)
    (hBs : ∀ᶠ k in atTop, ∀ y ∈ K, Qh ℝ ∞ (B k) y)
    (m : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hfj : ∀ i j, 1 ≤ j → j ≤ m + 1 →
      ‖iteratedFDeriv ℝ j (f i) (x i)‖ ≤ C)
    (hBj : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ y ∈ K, ∀ j, j ≤ m →
      ‖iteratedFDeriv ℝ j (B k) y‖ ≤ η)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ i j, j ≤ m →
      ‖iteratedFDeriv ℝ j (fun y => (B k (f i y)).bilinearComp
        (fderiv ℝ (f i) y) (fderiv ℝ (f i) y)) (x i)‖ ≤ η :=
  peN x hf hmap hBs m hC hfj hBj hη
theorem peI
    {ι : Type*} {f : ι → E → E} (x : ι → E) {U K : Set E}
    {B : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    (hK : Qm K) (hKU : K ⊆ U)
    (hf : ∀ i, Qh ℝ ∞ (f i) (x i))
    (hmap : ∀ i, f i (x i) ∈ K)
    (hlocal : ∀ y ∈ U, ∃ W, IsOpen W ∧ y ∈ W ∧
      ∀ᶠ k in atTop, Qn ℝ ∞ (B k) W)
    (m : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hfj : ∀ i j, 1 ≤ j → j ≤ m + 1 →
      ‖iteratedFDeriv ℝ j (f i) (x i)‖ ≤ C)
    (hBj : ∀ j, j ≤ m → Qq
      (fun k => iteratedFDeriv ℝ j (B k)) (fun _ => 0) atTop K)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ i j, j ≤ m →
      ‖iteratedFDeriv ℝ j (fun y => (B k (f i y)).bilinearComp
        (fderiv ℝ (f i) y) (fderiv ℝ (f i) y)) (x i)‖ ≤ η := by
  apply wf6 x hf hmap
    (Poincare.Analysis.Calculus.b6v hK hKU hlocal)
    m hC hfj ?_ hη
  intro δ hδ
  have he : ∀ᶠ k in atTop, ∀ j ∈ Iic m, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (B k) y‖ ≤ δ := by
    apply (eventually_all_finite (finite_Iic m)).mpr
    intro j hj
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hBj j hj) δ hδ] with k hk y hy
    simpa only [dist_zero_left] using (hk y hy).le
  exact he.mono fun k hk y hy j hj => hk j hj y hy
end PoincareMT.bmS
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT
theorem v6o
    (u : ℝ)
    (c : Qk aZ (Qa ℝ (Fin 2)))
    (k : ℕ) :
    abt u c (ada u) k = 0 := by
  induction k with
  | zero =>
      funext p a
      simp [abt, ab6]
  | succ k ih =>
      rw [abt, ih]
      funext p a
      simp [awk]
theorem jJR
    (u : ℝ) (order : ℕ) (z : e8) :
    ah1 u (ada u) order z = 0 := by
  simp [ah1, v6o,
    akP]
theorem o9Y {epsilon : ℝ} (hε : 0 < epsilon)
    (I : Set ℝ) :
    aiP epsilon I ada := by
  refine ⟨?_, 0, sq_pos_of_pos hε, ?_⟩
  · intro u _ q a b
    exact (a22 u q a b).contDiffOn
  · intro u _ z _
    rw [jJR]
theorem o9Z {epsilon : ℝ} (hε : 0 < epsilon) (u : ℝ) :
    acF epsilon u (ada u) := by
  refine ⟨?_, 0, sq_pos_of_pos hε, ?_⟩
  · intro q a b
    exact (a22 u q a b).contDiffOn
  · intro z _
    rw [jJR]
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
theorem byl (q : aZ) :
    Qj 𝓘(ℝ, n6) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : n6 =>
        ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2)) := by
  have h : Qj (𝓡 2) (𝓡 2) ∞
      (chartAt (Qa ℝ (Fin 2)) q).symm := by
    apply contMDiffOn_univ.mp
    rw [← bfL q]
    exact contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := q)
  exact (h.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff
theorem dRk
    {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (q : aZ) (f : e8 → M)
    (p : n6)
    (hf : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f
      ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2)) (i j : Fin 3) :
    vh (oP g f)
      (chartAt (Qa ℝ (Fin 2)) q) p i j =
      g.inner (f ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2))
        (mfderiv 𝓘(ℝ, n6) (𝓡 3)
          (fun y => f ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2))
          p (oK i))
        (mfderiv 𝓘(ℝ, n6) (𝓡 3)
          (fun y => f ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2))
          p (oK j)) := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  have hc : Qg (𝓡 2) (𝓡 2) c.symm p.1 := by
    apply ((contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := q)).contMDiffAt ?_).mdifferentiableAt (by simp)
    exact c.open_target.mem_nhds (by rw [bfL]; trivial)
  have heq (v : n6) :
      mfderiv 𝓘(ℝ, n6) (𝓡 3)
        (fun y => f (c.symm y.1, y.2)) p v =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (c.symm p.1, p.2)
          (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 v.1, v.2) := by
    let L₁ := ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ
    let L₂ := ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ
    have h₁ := hc.comp p L₁.mdifferentiableAt
    have h₂ := L₂.mdifferentiableAt (x := p)
    have hh := mfderiv_comp p hf (h₁.prodMk h₂)
    have hL₁ : mfderiv 𝓘(ℝ, n6) (𝓡 2) Prod.fst p = L₁ :=
      L₁.mfderiv_eq
    have hL₂ : mfderiv 𝓘(ℝ, n6) 𝓘(ℝ, ℝ) L₂ p = L₂ :=
      L₂.mfderiv_eq
    rw [mfderiv_prodMk h₁ h₂, mfderiv_comp p hc L₁.mdifferentiableAt, hL₁, hL₂] at hh
    exact congrArg (fun L => L v) hh
  unfold vh oP
  rw [heq, heq]
private theorem wjK
    {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {f : n6 → M}
    {p : n6}
    (hf : Ql 𝓘(ℝ, n6) (𝓡 3) ∞ f p)
    (v w : n6) :
    Qh ℝ ∞ (fun y => g.inner (f y)
      (mfderiv 𝓘(ℝ, n6) (𝓡 3) f y v)
      (mfderiv 𝓘(ℝ, n6) (𝓡 3) f y w)) p := by
  have hg := (g.contMDiff (f p)).comp p hf
  have h := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    (RiemannianMetric.ceO hf v)
    (RiemannianMetric.ceO hf w)
  have hh := (Bundle.contMDiffAt_totalSpace.mp h).2
  simp at hh
  convert! contMDiffAt_iff_contDiffAt.mp hh using 1
theorem eSg
    {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {f : e8 → M} {ε : ℝ}
    (hf : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)) (s : ℝ) :
    akJ ε (fun z v w => s * oP g f z v w) := by
  intro q i j p hp
  let c := chartAt (Qa ℝ (Fin 2)) q
  let A : n6 → ℝ := fun y =>
    g.inner (f (c.symm y.1, y.2))
      (mfderiv 𝓘(ℝ, n6) (𝓡 3)
        (fun x => f (c.symm x.1, x.2)) y (oK i))
      (mfderiv 𝓘(ℝ, n6) (𝓡 3)
        (fun x => f (c.symm x.1, x.2)) y (oK j))
  have hfp : Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f (c.symm p.1, p.2) :=
    hf.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hp.2⟩)
  have hA : Qh ℝ ∞ A p := wjK g
    (hfp.comp p (byl q p)) _ _
  have heq : (fun y => vh (oP g f) c y i j)
      =ᶠ[𝓝 p] A := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show p ∈ (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ : Set n6) from
        ⟨mem_univ _, hp.2⟩)] with y hy
    exact dRk g q f y
      ((hf.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, hy.2⟩)).mdifferentiableAt (by simp)) i j
  exact (contDiffAt_const.mul (hA.congr_of_eventuallyEq heq)).contDiffWithinAt
namespace adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
end adL
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
open Matrix
namespace PoincareMT
noncomputable def lFQ
    (c : Qk aZ (Qa ℝ (Fin 2)))
    (p : n6) (a : Fin 3) :
    Qb (𝓡 3) (c.symm p.1 : Qa ℝ (Fin 3)) :=
  mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) (c.symm p.1)
    (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 (oK a).1)
noncomputable def lFR (a : Fin 3) : ℝ :=
  (oK a).2
theorem wig (q : aZ) (p : n6) :
    (ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p).PosSemidef := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let s := lFQ c p
  let t := lFR
  have hEq : ab6 0 c p =
      (2 : ℝ) • Matrix.gram ℝ s + Matrix.vecMulVec t t := by
    ext a b
    simp [ab6, vh, ada,
      s, t, Matrix.gram, Matrix.vecMulVec]
    rfl
  rw [hEq]
  exact (Matrix.PosSemidef.smul (Matrix.posSemidef_gram ℝ s) (by norm_num)).add
    (by simpa using Matrix.posSemidef_vecMulVec_self_star t)
theorem iol (q : aZ) (p : n6) :
    (ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p).PosDef :=
  (wig q p).posDef_iff_det_ne_zero.mpr
    (fSJ (u := 0) (by norm_num) q p)
noncomputable def c00 {E ι σ : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype ι] [Fintype σ] [Qv ι] [Qv σ]
    (T : (σ → ι) → ℝ) (b : Module.Basis ι ℝ E) :
    MultilinearMap ℝ (fun _ : σ => E) ℝ :=
  ∑ I : σ → ι, (MultilinearMap.mkPiRing ℝ σ (T I)).compLinearMap
    (fun r => b.coord (I r))
theorem dRo {E ι σ : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype ι] [Fintype σ] [Qv ι] [Qv σ]
    (T : (σ → ι) → ℝ) (b : Module.Basis ι ℝ E) (J : σ → ι) :
    c00 T b (fun r => b (J r)) = T J := by
  classical
  simp [c00, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, b.coord_apply]
  change (∑ I : σ → ι, (∏ r, (Finsupp.single (J r) 1) (I r)) * T I) = T J
  have hsum : (∑ I : σ → ι, (∏ r, (Finsupp.single (J r) 1) (I r)) * T I) =
      (∏ r, (Finsupp.single (J r) 1) (J r)) * T J := by
    apply Fintype.sum_eq_single J
    intro i hne
    obtain ⟨r, hr⟩ : ∃ r, i r ≠ J r := by
      by_contra h
      apply hne
      funext r
      by_contra h'
      exact h ⟨r, h'⟩
    exact mul_eq_zero.mpr (Or.inl (Finset.prod_eq_zero (Finset.mem_univ r)
      (by simp [hr])))
  simpa using hsum
lemma lFS {ι σ : Type*} [Fintype ι] [Fintype σ]
    [Qv ι] [Qv σ] (G : Matrix ι ι ℝ) (hG : G.PosDef)
    (T : (σ → ι) → ℝ) :
    0 ≤ ∑ a : σ → ι, ∑ b : σ → ι,
      (∏ r, G⁻¹ (a r) (b r)) * T a * T b := by
  let normed : Qf (ι → ℝ) := G.toNormedAddCommGroup hG
  let : Qf (ι → ℝ) := normed
  let semi : SeminormedAddCommGroup (ι → ℝ) := normed.toSeminormedAddCommGroup
  let : SeminormedAddCommGroup (ι → ℝ) := semi
  let : InnerProductSpace ℝ (ι → ℝ) := G.toInnerProductSpace hG.posSemidef
  let basis : Module.Basis ι ℝ (ι → ℝ) := Pi.basisFun ℝ ι
  let A := c00 T basis
  have a99 : Matrix.of (fun i j => inner ℝ (basis i) (basis j)) = G := by
    ext i j
    change (G *ᵥ (Pi.basisFun ℝ ι j : ι → ℝ)) ⬝ᵥ star (Pi.basisFun ℝ ι i : ι → ℝ) = G i j
    simp only [Pi.basisFun_apply]
    rw [Matrix.mulVec_single_one, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [hbi]
    · simp
  have wih :
      (∑ a : σ → ι, ∑ b : σ → ι,
        (∏ r, G⁻¹ (a r) (b r)) *
          (A (fun r => basis (a r)) * A (fun r => basis (b r)))) =
        ∑ a : σ → Fin (Module.finrank ℝ (ι → ℝ)),
          (A (fun r => stdOrthonormalBasis ℝ (ι → ℝ) (a r))) ^ 2 := by
    rw [← a99]
    simpa only [pow_two] using
      (e9h A A basis
        (stdOrthonormalBasis ℝ (ι → ℝ))).symm
  have ate :
      (∑ a : σ → ι, ∑ b : σ → ι,
        (∏ r, G⁻¹ (a r) (b r)) * T a * T b) =
        ∑ a : σ → Fin (Module.finrank ℝ (ι → ℝ)),
          (A (fun r => stdOrthonormalBasis ℝ (ι → ℝ) (a r))) ^ 2 := by
    rw [← wih]
    congr 1
    funext a
    rw [dRo T basis a]
    congr 1
    funext b
    rw [dRo T basis b]
    ring
  rw [ate]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem cl6 (q : aZ) (p : n6)
    {r : ℕ} (T : (Fin r → Fin 3) → ℝ) :
    0 ≤ akP 0 (chartAt (Qa ℝ (Fin 2)) q) p T := by
  exact lFS
    (ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p)
    (iol q p) T
end PoincareMT
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
def acG : Set e8 :=
  univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
theorem aJf : IsOpen N.acG := isOpen_univ.prod isOpen_Ioo
theorem acj {z : e8} (hz : z ∈ N.acG) :
    N.cO z ∈ N.carrier := by
  let w : axX N.epsilon := (z.1, ⟨z.2, hz.2⟩)
  have hw := (N.coordinate w).property
  rw [N.cO_eq] at hw
  exact hw
theorem aib {z : e8}
    (hz : z ∈ N.acG) : N.dD (N.cO z) = z := by
  let w : axX N.epsilon := (z.1, ⟨z.2, hz.2⟩)
  have hw := N.dD_left w
  rw [N.cO_eq] at hw
  exact hw
theorem aif {x : M} (hx : x ∈ N.carrier) :
    N.cO (N.dD x) = x := by
  have hw := congrArg Subtype.val (N.dD_right x hx)
  rw [N.cO_eq] at hw
  exact hw
def aMz : Qk e8 M where
  toFun := N.cO
  invFun := N.dD
  source := N.acG
  target := N.carrier
  map_source' := fun _ hz ↦ N.acj hz
  map_target' := N.aa3
  left_inv' := fun _ hz ↦ N.aib hz
  right_inv' := fun _ hx ↦ N.aif hx
  open_source := N.aJf
  open_target := N.rO
  continuousOn_toFun := N.acz.continuousOn
  continuousOn_invFun := N.afX.continuousOn
@[simp] theorem ae6D (z : e8) :
    N.aMz z = N.cO z := rfl
@[simp] theorem lFU (x : M) :
    N.aMz.symm x = N.dD x := rfl
theorem fSE :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    letI := RiemannianMetric.aKB (n := 2) (M := aZ)
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ N.cO N.acG := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  let e := aLm
  have he : (e.symm : e8 → e8) = id := rfl
  have h := N.acz.comp e.symm.contMDiff.contMDiffOn
    (show MapsTo e.symm N.acG N.acG from by rw [he]; exact mapsTo_id _)
  simpa only [he, Function.comp_id] using h
theorem iom :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    letI := RiemannianMetric.aKB (n := 2) (M := aZ)
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ N.dD N.carrier := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  let e := aLm
  have he : (e : e8 → e8) = id := rfl
  have h := e.contMDiff.comp_contMDiffOn N.afX
  simpa only [he, Function.id_comp] using h
end PoincareMT.d9
end
end
section
set_option maxHeartbeats 800000
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
variable {n : ℕ} (C : ℕ → d5.{0} n)
local instance aftJ (k : ℕ) :
    Qc (C k).carrier := (C k).topologicalSpace
local instance aftK (k : ℕ) :
    Qd (Qa ℝ (Fin n)) (C k).carrier :=
  (C k).chartedSpace
local instance aftL (k : ℕ) :
    Qe (𝓡 n) ∞ (C k).carrier := (C k).isManifold
variable {J : ℕ → Set ℝ} (aeN : ∀ k, bY n (C k).carrier (J k))
theorem zlU
    (p : ∀ k, (C k).carrier) {T : ℝ} (hT : 0 < T)
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (e : ∀ k i, Piece U i → (C k).carrier)
    (L : ℕ → ℝ≥0)
    (he : letI : ∀ k, MetricSpace (C k).carrier :=
        fun k => (C k).aTE ((aeN k).metric 0)
      ∀ k i, LipschitzWith (L i) (e k i))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (jG : letI : ∀ k, MetricSpace (C k).carrier :=
        fun k => (C k).aTE ((aeN k).metric 0)
      ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
    (hb : letI : ∀ k, MetricSpace (C k).carrier :=
        fun k => (C k).aTE ((aeN k).metric 0)
      ∀ i j (x : Piece U i) (y : Piece U j), ∃ B : ℝ,
      ∀ k, dist (e k i x) (e k j y) ≤ B)
    {i₀ : ℕ} (q : Piece U i₀) (hbase : ∀ k, e k i₀ q = p k)
    (hcover : letI : ∀ k, MetricSpace (C k).carrier :=
        fun k => (C k).aTE ((aeN k).metric 0)
      ∀ R : ℝ, 0 < R → ∃ s : Finset ℕ, ∃ K : ∀ i, Set (Piece U i),
      (∀ i ∈ s, IsCompact (K i)) ∧
        ∀ᶠ k in atTop, ball (e k i₀ q) R ⊆ ⋃ i ∈ s, e k i '' K i)
    (aBS : ∀ i K, IsCompact K → K ⊆ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤ ((aeN k).metric 0).c7
          (aeT U hU (e k i)) x v v)
    (qO : ∀ i K, IsCompact K → K ⊆ Iio T ×ˢ U i → ∀ m : ℕ, ∃ B : ℝ,
      ∀ᶠ k in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
          ((aeN k).metric z.1).c7
            (aeT U hU (e k i)) z.2) z‖ ≤ B)
    (mo : ∀ t ∈ Iio T, ∀ i x, x ∈ U i → ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop,
      ∀ v, a * ‖v‖ ^ 2 ≤ ((aeN k).metric t).c7
        (aeT U hU (e k i)) x v v) :
    ∃ G : al3 C (fun k => (aeN k).metric) p T,
      letI := G.f9.topologicalSpace
      letI := G.f9.chartedSpace
      letI := G.f9.isManifold
      G.f9.aio (G.m4.metric 0) := by
  let : ∀ k, MetricSpace (C k).carrier :=
    fun k => (C k).aTE ((aeN k).metric 0)
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  have hconn : ∀ k (x : (C k).carrier) r, IsPreconnected (ball x r) := by
    intro k x r
    rw [d5.dDV]
    exact ((aeN k).metric 0).isPreconnected_ball x r
  obtain ⟨ρ, hρ, B, aHj, bfJ, D, hD, hbound, g, lV, F, hF, hcoeff⟩ :=
    zlV U hU e L he c hc jG
      hopen hconn hsmooth hb hT aeN htime aBS qO mo
  let hp := fun i j x y => (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := a7W hp L (fun k => he (ρ k)) c hc (fun k => jG (ρ k))
    (fun k => hopen (ρ k)) (fun k => hconn (ρ k))
  let hO := cIh U hU hp L (fun k => he (ρ k)) c hc
    (fun k => jG (ρ k)) (fun k => hopen (ρ k)) (fun k => hconn (ρ k))
    (fun k => hsmooth (ρ k)) hbound
  let hclosed := eO9 hp L (fun k => he (ρ k)) c hc
    (fun k => jG (ρ k)) (fun k => hopen (ρ k)) (fun k => hconn (ρ k))
  let := atE U hU O
  let := aQU U hU O hO
  have asK : ∀ R : ℝ, 0 < R → ∃ s : Finset ℕ, ∃ K : ∀ i, Set (Piece U i),
      (∀ i ∈ s, IsCompact (K i)) ∧
        ∀ᶠ k in atTop, ball (e (ρ k) i₀ q) R ⊆ ⋃ i ∈ s, e (ρ k) i '' K i := by
    intro R hR
    obtain ⟨s, K, hK, hcov⟩ := hcover R hR
    exact ⟨s, K, hK, hρ.tendsto_atTop.eventually hcov⟩
  obtain ⟨hconnected, E, hE, hEc, hEp, hEK, ctF, a1g, σ, hσ,
      f, hf, akM, a0E, alQ⟩ :=
    ivm U hU hD L
      (fun k => he (ρ k)) c hc (fun k => jG (ρ k)) (fun k => hopen (ρ k))
      (fun k => hconn (ρ k)) (fun k => hsmooth (ρ k)) hbound q asK
  let : ConnectedSpace (Quotient O.setoid) := hconnected
  have a4k : Monotone E := monotone_nat_of_le_succ fun j =>
    subset_closure.trans (ctF j)
  have aI4 : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J (ρ (σ k)) :=
    fun a b hb => (hρ.comp hσ).tendsto_atTop.eventually (htime a b hb)
  have c0W := zlW
    U hU O hO hE a4k a1g f (fun k => (hf k).2.1)
    L (fun k => he (ρ (σ k))) c hc (fun k => jG (ρ (σ k)))
    (fun k => hopen (ρ (σ k))) (fun k => hconn (ρ (σ k))) (fun k => hsmooth (ρ (σ k)))
    akM a0E (fun k => aeN (ρ (σ k))) aI4 B aHj
    (fun i m K hK hKU V hV => hσ.tendsto_atTop.eventually (bfJ i m K hK hKU V hV))
  let G := zlX (fun k => C (ρ (σ k))) U hU O hO hclosed hT
    (fun k => aeN (ρ (σ k))) (fun k => p (ρ (σ k))) aI4 F (O.include i₀ q)
    g lV hF hE hEc hEK a4k a1g f (fun k => (hf k).1)
    (fun k => (hf k).2.1) hEp (fun k => (hf k).2.2.trans (hbase (ρ (σ k))))
    B (fun i => (aHj i).continuousOn) hcoeff c0W (by
      intro A hA
      obtain ⟨j, hj⟩ := alQ A hA
      refine ⟨j, hj.mono fun k hk x hx => ?_⟩
      have h := hk x hx
      rw [hbase (ρ (σ k))] at h
      exact h)
  exact ⟨G.val.c2f (hρ.comp hσ), G.property⟩
end PoincareMT.adN
end
section
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aaI.Bootstrap
variable {E V W : Type*} [Qf E] [Qo ℝ E]
  [Qf V] [Qo ℝ V]
  [Qf W] [Qo ℝ W]
noncomputable def aR2 (n : ℕ) : (j : ℕ) → Jet E V (n + j) →L[ℝ] Jet E V n
  | 0 => ContinuousLinearMap.id ℝ _
  | j + 1 => (aR2 n j).comp (truncate (n + j))
@[simp] theorem dAb (n j : ℕ) (f : ℝ × E → V) (z : ℝ × E) :
    aR2 n j (ah6 (n + j) f z) = ah6 n f z := by
  induction j with
  | zero => rfl
  | succ j ih =>
      change aR2 n j (truncate (n + j)
        (ah6 ((n + j) + 1) f z)) = _
      rw [jPm, ih]
noncomputable def bdv (n : ℕ) (Q : Jet E V n → W) :
    Jet E V (n + 1) → E →L[ℝ] W :=
  fun a => (fderiv ℝ Q (truncate n a)).comp (shift (E := E) (V := V) n a)
theorem lNX {n : ℕ} {Q : Jet E V n → W} {Ω : Set (Jet E V n)}
    (hΩ : IsOpen Ω) (hQ : Qn ℝ ∞ Q Ω) :
    Qn ℝ ∞ (bdv n Q) ((truncate n) ⁻¹' Ω) := by
  exact ((hQ.fderiv_of_isOpen hΩ (m := ∞) (by simp)).comp
    (truncate n).contDiff.contDiffOn (fun _ h => h)).clm_comp
      (shift (E := E) (V := V) n).contDiff.contDiffOn
noncomputable def operator (n : ℕ) (Q : Jet E V n → W) :
    (j : ℕ) → Jet E V (n + j) → E [×j]→L[ℝ] W
  | 0 => fun a => (continuousMultilinearCurryFin0 ℝ E W).symm (Q a)
  | j + 1 => fun a => (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j + 1) => E) W).symm (bdv (n + j) (operator n Q j) a)
theorem eTB {n : ℕ} {Q : Jet E V n → W} {Ω : Set (Jet E V n)}
    (hΩ : IsOpen Ω) (hQ : Qn ℝ ∞ Q Ω) (j : ℕ) :
    Qn ℝ ∞ (operator n Q j) ((aR2 n j) ⁻¹' Ω) := by
  induction j with
  | zero =>
      exact (continuousMultilinearCurryFin0 ℝ E W).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hQ
  | succ j ih =>
      exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => E) W).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
          (lNX (hΩ.preimage (aR2 n j).continuous) ih)
theorem jNX {n : ℕ} {Q : Jet E V n → W} {Ω : Set (Jet E V n)}
    (hΩ : IsOpen Ω) (hQ : Qn ℝ ∞ Q Ω)
    {f : ℝ × E → V} {J : Set ℝ} {U : Set E}
    (hf : Qn ℝ ∞ f (J ×ˢ U)) (hJ : IsOpen J) (hU : IsOpen U)
    (hrange : ∀ z ∈ J ×ˢ U, ah6 n f z ∈ Ω)
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) (j : ℕ) :
    operator n Q j (ah6 (n + j) f (t, x)) =
      iteratedFDeriv ℝ j (fun y => Q (ah6 n f (t, y))) x := by
  have zmP (y : E) (hy : y ∈ U) : Qh ℝ ∞ (fun y => f (t, y)) y :=
    (hf.contDiffAt ((hJ.prod hU).mem_nhds ⟨ht, hy⟩)).comp y
      (contDiffAt_const.prodMk contDiffAt_id)
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
      have heq : (fun y => operator n Q j (ah6 (n + j) f (t, y))) =ᶠ[𝓝 x]
          iteratedFDeriv ℝ j (fun y => Q (ah6 n f (t, y))) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih hy
      have hOp : Qh ℝ ∞ (operator n Q j) (ah6 (n + j) f (t, x)) :=
        (eTB hΩ hQ j).contDiffAt
          ((hΩ.preimage (aR2 n j).continuous).mem_nhds (by
            simpa using hrange (t, x) ⟨ht, hx⟩))
      have hd := hOp.differentiableAt (by simp) |>.hasFDerivAt.comp x
        (lNY (n + j) f t x (zmP x hx))
      change (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => E) W).symm _ = _
      rw [iteratedFDeriv_succ_eq_comp_left]
      congr 1
      exact hd.fderiv.symm.trans heq.fderiv_eq
end PoincareMT.aaI.Bootstrap
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem uSh
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    (i j : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
    |D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j)| ≤
      (n : ℝ) * D.iQ x := by
  classical
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (Qb (𝓡 n) x)
  let N := D.iQ x
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hdim : d = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  have xO (p : Fin d) :
      |D.jW x (b i) (b p) (b j) (b p)| ≤ N := by
    have h := dMZ g
      (isSmoothCovariantTensor_riemannEvaluation D) x
      ![b i, b p, b j, b p]
    have hi : g.inner x (b i) (b i) = 1 := by
      change inner ℝ (b i) (b i) = 1
      simp only [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
    have hp : g.inner x (b p) (b p) = 1 := by
      change inner ℝ (b p) (b p) = 1
      simp only [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
    have hj : g.inner x (b j) (b j) = 1 := by
      change inner ℝ (b j) (b j) = 1
      simp only [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
    simp only [aO.wX,
      Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, hi, hp, hj, mul_one] at h
    have hnorm : g.acp D.wX x = N := by
      change D.aah 0 x = N
      exact D.aXU x
    rw [hnorm] at h
    have habs : |D.jW x (b i) (b p) (b j) (b p)| ^ 2 ≤ N ^ 2 := by
      simpa only [sq_abs] using h
    nlinarith only [habs,
      abs_nonneg (D.jW x (b i) (b p) (b j) (b p)), hN]
  change |∑ p : Fin d,
    D.jW x (b i) (b p) (b j) (b p)| ≤ _
  calc
    _ ≤ ∑ p : Fin d, |D.jW x (b i) (b p) (b j) (b p)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin d, N := Finset.sum_le_sum fun p _ ↦ xO p
    _ = (n : ℝ) * N := by simp [hdim]
theorem uSi
    {g : RiemannianMetric n M} (D : aO g) (m : ℕ) (x : M) :
    2 * (∑ j : Fin (4 + m),
      ∑ a : Fin (4 + m) → Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
      ∑ l : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        D.e4 x (g.orthonormalBasis x (a j))
            (g.orthonormalBasis x l) *
          D.aaC D.wX m x
            (fun i ↦ g.orthonormalBasis x (a i)) *
          D.aaC D.wX m x
            (fun i ↦ g.orthonormalBasis x (Function.update a j l i))) ≤
      2 * ((m + 4 : ℕ) : ℝ) * (n : ℝ) ^ (m + 6) *
        D.aah 0 x *
        (D.aah m x) ^ 2 := by
  classical
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (Qb (𝓡 n) x)
  let N0 := D.aah 0 x
  let Nm := D.aah m x
  have hdim : d = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  have hN0 : 0 ≤ N0 := by
    dsimp [N0, aO.aah, RiemannianMetric.acp]
    exact Real.sqrt_nonneg _
  have hNm : 0 ≤ Nm := by
    dsimp [Nm, aO.aah, RiemannianMetric.acp]
    exact Real.sqrt_nonneg _
  have uSj : ∀ q : ℕ,
      vX
        (D.aaC D.wX q) := by
    intro q
    induction q with
    | zero => exact isSmoothCovariantTensor_riemannEvaluation D
    | succ q ih => exact aBA D ih
  have m5 (j : Fin (4 + m)) (a : Fin (4 + m) → Fin d) (l : Fin d) :
      |D.e4 x (b (a j)) (b l)| ≤ (n : ℝ) * N0 := by
    dsimp [N0]
    rw [D.aXU x]
    simpa [b] using uSh D x (a j) l
  have bqm (a : Fin (4 + m) → Fin d) :
      |D.aaC D.wX m x
        (fun i ↦ b (a i))| ≤ Nm := by
    have h := dMZ g
      (uSj m)
      x (fun i ↦ b (a i))
    have hi (i : Fin (4 + m)) : g.inner x (b (a i)) (b (a i)) = 1 := by
      change inner ℝ (b (a i)) (b (a i)) = 1
      simp only [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
    simp only [hi, Finset.prod_const, Finset.card_univ,
      one_pow, mul_one] at h
    have hnorm : g.acp
        (D.aaC D.wX m) x = Nm := by
      rfl
    rw [hnorm] at h
    have habs : |D.aaC D.wX m x
        (fun i ↦ b (a i))| ^ 2 ≤ Nm ^ 2 := by
      simpa only [sq_abs] using h
    have uSk : 0 ≤ |D.aaC D.wX m x
        (fun i ↦ b (a i))| := abs_nonneg _
    nlinarith [habs, uSk, hNm]
  have uSl (j : Fin (4 + m)) (a : Fin (4 + m) → Fin d) (l : Fin d) :
      |D.aaC D.wX m x
        (fun i ↦ b (Function.update a j l i))| ≤ Nm := by
    exact bqm (Function.update a j l)
  have hterm (j : Fin (4 + m)) (a : Fin (4 + m) → Fin d) (l : Fin d) :
      D.e4 x (b (a j)) (b l) *
          D.aaC D.wX m x
            (fun i ↦ b (a i)) *
          D.aaC D.wX m x
            (fun i ↦ b (Function.update a j l i)) ≤
        (n : ℝ) * N0 * Nm ^ 2 := by
    calc
      _ ≤ |D.e4 x (b (a j)) (b l)| *
          |D.aaC D.wX m x
            (fun i ↦ b (a i))| *
          |D.aaC D.wX m x
            (fun i ↦ b (Function.update a j l i))| := by
        rw [← abs_mul, ← abs_mul]
        exact le_abs_self _
      _ ≤ (n : ℝ) * N0 * Nm ^ 2 := by
        have h0 := m5 j a l
        have h1 := bqm a
        have h2 := uSl j a l
        have hp0 : 0 ≤ (n : ℝ) * N0 := mul_nonneg (Nat.cast_nonneg n) hN0
        calc
          _ ≤ ((n : ℝ) * N0) * Nm * Nm := by
            exact mul_le_mul (mul_le_mul h0 h1 (abs_nonneg _) hp0) h2
              (abs_nonneg _) (mul_nonneg hp0 hNm)
          _ = (n : ℝ) * N0 * Nm ^ 2 := by ring_nf
  have hsum :
      (∑ j : Fin (4 + m), ∑ a : Fin (4 + m) → Fin d, ∑ l : Fin d,
        D.e4 x (b (a j)) (b l) *
          D.aaC D.wX m x
            (fun i ↦ b (a i)) *
          D.aaC D.wX m x
            (fun i ↦ b (Function.update a j l i))) ≤
      ((m + 4 : ℕ) : ℝ) * (n : ℝ) ^ (m + 6) * N0 * Nm ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin (4 + m), ∑ _a : Fin (4 + m) → Fin d, ∑ _l : Fin d,
          (n : ℝ) * N0 * Nm ^ 2 := by
        exact Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum fun a _ ↦
            Finset.sum_le_sum fun l _ ↦ hterm j a l
      _ = ((m + 4 : ℕ) : ℝ) * (n : ℝ) ^ (m + 6) * N0 * Nm ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, hdim, Nat.cast_pow, nsmul_eq_mul]
        ring
  dsimp only [b, d, N0, Nm] at hsum ⊢
  nlinarith
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
noncomputable def aSO (g : RiemannianMetric n M) (x : M)
    (L : Qa ℝ (Fin n) →L[ℝ] Qb (𝓡 n) x) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := Qa ℝ (Fin n)
  let Q := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  Q.toContinuousLinearMap.comp ((g.inner x).bilinearComp L L)
noncomputable def aXd (g : RiemannianMetric n M) (x : M)
    (L : Qa ℝ (Fin n) →L[ℝ] Qb (𝓡 n) x)
    (i j : Fin n) : ℝ :=
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  inner ℝ (b0 i) ((aSO g x L).inverse (b0 j))
private theorem lhy (g : RiemannianMetric n M) (x : M)
    (L : Qa ℝ (Fin n) →L[ℝ] Qb (𝓡 n) x)
    (v w : Qa ℝ (Fin n)) :
    inner ℝ (aSO g x L v) w = g.inner x (L v) (L w) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change inner ℝ
    ((InnerProductSpace.toDual ℝ (Qa ℝ (Fin n))).symm
      (((g.inner x).bilinearComp L L) v)) w = _
  exact InnerProductSpace.toDual_symm_apply
theorem c0v (g : RiemannianMetric n M) (x : M)
    (e : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) x) :
    (aSO g x e.toContinuousLinearMap).IsInvertible := by
  let A := aSO g x e.toContinuousLinearMap
  have hker (v : Qa ℝ (Fin n)) (hv : A v = 0) : v = 0 := by
    have hpair : g.inner x (e v) (e v) = 0 := by
      have h := lhy g x e.toContinuousLinearMap v v
      change inner ℝ (A v) v = g.inner x (e v) (e v) at h
      rw [hv, inner_zero_left] at h
      exact h.symm
    have hev : e v = 0 := by
      by_contra hne
      exact (ne_of_gt (g.pos x (e v) hne)) hpair
    apply e.injective
    simpa only [map_zero] using hev
  have hinj : Function.Injective A := by
    intro v w h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, h, sub_self]
  have hsurj : Function.Surjective A := LinearMap.injective_iff_surjective.mp hinj
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
    by ext v; rfl⟩
set_option backward.isDefEq.respectTransparency false in
theorem ibq
    (g : RiemannianMetric n M) (x : M)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] TangentSpace (𝓡 n) x)
    (i j : Fin n) :
    let b0 := EuclideanSpace.basisFun (Fin n) ℝ
    let b := g.orthonormalBasis x
    (∑ a, inner ℝ (b0 i) (e.symm (b a)) *
      inner ℝ (b0 j) (e.symm (b a))) =
      aXd g x e.toContinuousLinearMap i j := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  let b := g.orthonormalBasis x
  let A := aSO g x e.toContinuousLinearMap
  let z (k : Fin n) := e (A.inverse (b0 k))
  have hInv : A.IsInvertible := c0v g x e
  have hpair (k : Fin n) (v : TangentSpace (𝓡 n) x) :
      g.inner x (z k) v = inner ℝ (b0 k) (e.symm v) := by
    have h := lhy g x e.toContinuousLinearMap
      (A.inverse (b0 k)) (e.symm v)
    change inner ℝ (A (A.inverse (b0 k))) (e.symm v) =
      g.inner x (z k) (e (e.symm v)) at h
    rw [hInv.self_apply_inverse, e.apply_symm_apply] at h
    exact h.symm
  change (∑ a, inner ℝ (b0 i) (e.symm (b a)) *
    inner ℝ (b0 j) (e.symm (b a))) = _
  calc
    _ = ∑ a, inner ℝ (z i) (b a) * inner ℝ (b a) (z j) := by
      apply Finset.sum_congr rfl
      intro a _
      change _ = g.inner x (z i) (b a) * g.inner x (b a) (z j)
      rw [g.symm x (b a) (z j), hpair i (b a), hpair j (b a)]
    _ = inner ℝ (z i) (z j) := b.sum_inner_mul_inner (z i) (z j)
    _ = inner ℝ (b0 i) (e.symm (z j)) := hpair i (z j)
    _ = inner ℝ (b0 i) (A.inverse (b0 j)) := by
      change inner ℝ (b0 i) (e.symm (e (A.inverse (b0 j)))) = _
      rw [e.symm_apply_apply]
    _ = aXd g x e.toContinuousLinearMap i j := rfl
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem fMm
    (g : RiemannianMetric n M) {r : ℕ}
    (T : r6 n M r) (x : M)
    (hT : ∃ A : MultilinearMap ℝ
      (fun _ : Fin r => TangentSpace (𝓡 n) x) ℝ,
      ∀ v, T x v = A v)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] TangentSpace (𝓡 n) x) :
    let b0 := EuclideanSpace.basisFun (Fin n) ℝ
    (g.acp T x) ^ 2 =
      ∑ a : Fin r → Fin n, ∑ b : Fin r → Fin n,
        T x (fun j => e (b0 (a j))) * T x (fun j => e (b0 (b j))) *
        ∏ j : Fin r,
          aXd g x e.toContinuousLinearMap (a j) (b j) := by
  classical
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (TangentSpace (𝓡 n) x)
  let c (i : Fin n) (v : TangentSpace (𝓡 n) x) := inner ℝ (b0 i) (e.symm v)
  let val (a : Fin r → Fin n) := T x (fun j => e (b0 (a j)))
  obtain ⟨A, hA⟩ := hT
  have hrec (v : TangentSpace (𝓡 n) x) :
      (∑ i, c i v • e (b0 i)) = v := by
    calc
      _ = e (∑ i, c i v • b0 i) := by simp only [map_sum, map_smul]
      _ = e (e.symm v) := congrArg e (b0.sum_repr' (e.symm v))
      _ = v := e.apply_symm_apply v
  have caO (v : Fin r → TangentSpace (𝓡 n) x) :
      T x v = ∑ a : Fin r → Fin n, (∏ j, c (a j) (v j)) * val a := by
    rw [hA v]
    calc
      A v = A (fun j => ∑ i, c i (v j) • e (b0 i)) := by simp only [hrec]
      _ = ∑ a : Fin r → Fin n, A (fun j => c (a j) (v j) • e (b0 (a j))) :=
        A.map_sum _
      _ = _ := by simp only [A.map_smul_univ, smul_eq_mul, val, hA]
  have bPh (a : Fin r → Fin d) :
      (T x (fun j => b (a j))) ^ 2 =
        ∑ v : Fin r → Fin n, ∑ w : Fin r → Fin n,
          val v * val w * ∏ j, (c (v j) (b (a j)) * c (w j) (b (a j))) := by
    rw [caO (fun j => b (a j)), pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.prod_mul_distrib]
    ring
  change (g.acp T x) ^ 2 =
    ∑ a : Fin r → Fin n, ∑ b : Fin r → Fin n,
      val a * val b * ∏ j, aXd g x e.toContinuousLinearMap (a j) (b j)
  calc
    _ = ∑ a : Fin r → Fin d, (T x (fun j => b (a j))) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ a : Fin r → Fin d, ∑ v : Fin r → Fin n, ∑ w : Fin r → Fin n,
        val v * val w * ∏ j, (c (v j) (b (a j)) * c (w j) (b (a j))) := by
      exact Finset.sum_congr rfl (fun a _ => bPh a)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun j k => c (v j) (b k) * c (w j) (b k))]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      exact ibq g x e (v j) (w j)
end PoincareMT.aaH
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
private theorem uR8 (g : RiemannianMetric n M) (x : M)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x) :
    let b0 := EuclideanSpace.basisFun (Fin n) ℝ
    aSO g x L =
      ∑ i : Fin n, ∑ j : Fin n,
        g.inner x (L (b0 i)) (L (b0 j)) •
          InnerProductSpace.rankOne ℝ (b0 i) (b0 j) := by
  classical
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  apply ContinuousLinearMap.ext
  intro v
  have hcoef (i : Fin n) :
      inner ℝ (b0 i) (aSO g x L v) =
        ∑ j, g.inner x (L (b0 i)) (L (b0 j)) * inner ℝ (b0 j) v := by
    calc
      _ = g.inner x (L (b0 i)) (L v) := by
        rw [real_inner_comm, lhy, g.symm]
      _ = g.inner x (L (b0 i)) (L (∑ j, inner ℝ (b0 j) v • b0 j)) := by
        rw [b0.sum_repr']
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  calc
    _ = ∑ i, inner ℝ (b0 i) (aSO g x L v) • b0 i :=
      (b0.sum_repr' _).symm
    _ = ∑ i, (∑ j, g.inner x (L (b0 i)) (L (b0 j)) * inner ℝ (b0 j) v) • b0 i := by
      simp only [hcoef]
    _ = _ := by
      simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply,
        Finset.sum_smul, smul_smul, b0]
private theorem oJn (c : M) (i : Fin n) :
    let E := EuclideanSpace ℝ (Fin n)
    let e := trivializationAt E (TangentSpace (𝓡 n) : M → Type _) c
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (T% (fun y => e.symmL ℝ y (EuclideanSpace.basisFun (Fin n) ℝ i)))
      e.baseSet := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt E (TangentSpace (𝓡 n) : M → Type _) c
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  apply (e.contMDiffOn_localFrame_baseSet ∞ b0.toBasis i).congr
  intro y hy
  apply congrArg (Bundle.TotalSpace.mk y)
  change e.symmL ℝ y (b0 i) = e.localFrame b0.toBasis i y
  simp only [e.localFrame_apply_of_mem_baseSet b0.toBasis hy,
    Bundle.Trivialization.basisAt, Module.Basis.map_apply,
    Bundle.Trivialization.linearEquivAt_symm_apply, e.symmL_apply hy]
  rfl
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem uR9
    (F : bY n M J) (c : M) (i j : Fin n) :
    let E := EuclideanSpace ℝ (Fin n)
    let e := trivializationAt E (TangentSpace (𝓡 n) : M → Type _) c
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        aXd (F.metric p.1) p.2 (e.symmL ℝ p.2) i j)
      (J ×ˢ e.baseSet) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt E (TangentSpace (𝓡 n) : M → Type _) c
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  let I := 𝓘(ℝ, ℝ).prod (𝓡 n)
  let V := J ×ˢ e.baseSet
  let X (a : Fin n) := fun y => e.symmL ℝ y (b0 a)
  let A : ℝ × M → E →L[ℝ] E :=
    fun p => aSO (F.metric p.1) p.2 (e.symmL ℝ p.2)
  change ContMDiffOn I 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => inner ℝ (b0 i) ((A p).inverse (b0 j))) V
  have hX (a : Fin n) : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (T% (X a)) e.baseSet := oJn c a
  have epH (a : Fin n) :
      ContMDiffOn I ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M => Bundle.TotalSpace.mk' E p.2 (X a p.2)) V :=
    (hX a).comp contMDiffOn_snd (fun _ hp => hp.2)
  have hG (a b : Fin n) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.metric p.1).inner p.2 (X a p.2) (X b p.2)) V := by
    intro p hp
    have hm := (F.smooth p ⟨hp.1, mem_univ p.2⟩).mono
      (show V ⊆ J ×ˢ univ from fun q hq => ⟨hq.1, mem_univ q.2⟩)
    have he : ContMDiffWithinAt I ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun q => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q.2
          ((F.metric q.1).inner q.2 (X a q.2) (X b q.2))) V p :=
      hm.clm_bundle_apply₂ (epH a p hp) (epH b p hp)
    simp only [Bundle.contMDiffWithinAt_totalSpace] at he
    exact he.2
  have hA : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞ A V := by
    have hs : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
        (fun p : ℝ × M => ∑ a : Fin n, ∑ b : Fin n,
          (F.metric p.1).inner p.2 (X a p.2) (X b p.2) •
            InnerProductSpace.rankOne ℝ (b0 a) (b0 b)) V := by
      intro p hp
      apply ContMDiffWithinAt.sum
      intro a _
      apply ContMDiffWithinAt.sum
      intro b _
      exact (hG a b p hp).smul contMDiffWithinAt_const
    apply hs.congr
    intro p hp
    exact uR8 (F.metric p.1) p.2 (e.symmL ℝ p.2)
  intro p hp
  let ep := (e.continuousLinearEquivAt ℝ p.2 hp.2).symm
  have hep : ep.toContinuousLinearMap = e.symmL ℝ p.2 :=
    e.symm_continuousLinearEquivAt_eq' hp.2
  have hInv : (A p).IsInvertible := by
    have h := c0v (F.metric p.1) p.2 ep
    rwa [hep] at h
  have hAi : ContMDiffWithinAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun q => (A q).inverse) V p :=
    hInv.contDiffAt_map_inverse.contMDiffAt.comp_contMDiffWithinAt p (hA p hp)
  have hvec : ContMDiffWithinAt I 𝓘(ℝ, E) ∞
      (fun q => (A q).inverse (b0 j)) V p :=
    hAi.clm_apply contMDiffWithinAt_const
  exact (innerSL ℝ (b0 i)).contMDiffAt.comp_contMDiffWithinAt p hvec
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem jyJ
    (F : bY n M J) {r : ℕ}
    (T : ℝ → r6 n M r)
    (hT : ∀ s, vX (T s))
    (aLS : ∀ U : Set M, IsOpen U →
      ∀ X : Fin r → (y : M) → Qb (𝓡 n) y,
        (∀ i, Qi (𝓡 n)
          ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (X i)) U) →
        Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => T p.1 p.2 (fun i => X i p.2)) (J ×ˢ U)) :
    Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ((F.metric p.1).acp (T p.1) p.2) ^ 2)
      (J ×ˢ Set.univ) := by
  classical
  intro p0 hp0
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) p0.2
  let b0 := EuclideanSpace.basisFun (Fin n) ℝ
  let I := 𝓘(ℝ, ℝ).prod (𝓡 n)
  let V := J ×ˢ e.baseSet
  let C (a : Fin r → Fin n) := fun p : ℝ × M =>
    T p.1 p.2 (fun j => e.symmL ℝ p.2 (b0 (a j)))
  let H := fun p : ℝ × M => ∑ a : Fin r → Fin n, ∑ b : Fin r → Fin n,
    C a p * C b p * ∏ j : Fin r,
      aXd (F.metric p.1) p.2 (e.symmL ℝ p.2) (a j) (b j)
  have hc : p0.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p0.2
  have hC (a : Fin r → Fin n) : Qi I 𝓘(ℝ, ℝ) ∞ (C a) V :=
    aLS e.baseSet e.open_baseSet
      (fun j y => e.symmL ℝ y (b0 (a j)))
      (fun j => oJn p0.2 (a j))
  have hH : Qi I 𝓘(ℝ, ℝ) ∞ H V := by
    intro p hp
    apply ContMDiffWithinAt.sum
    intro a _
    apply ContMDiffWithinAt.sum
    intro b _
    apply ContMDiffWithinAt.mul
    · exact (hC a p hp).mul (hC b p hp)
    · apply ContMDiffWithinAt.prod
      intro j _
      exact uR9 F p0.2 (a j) (b j) p hp
  have hnorm : Qi I 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ((F.metric p.1).acp (T p.1) p.2) ^ 2) V := by
    apply hH.congr
    intro p hp
    let ep := (e.continuousLinearEquivAt ℝ p.2 hp.2).symm
    have hep : ep.toContinuousLinearMap = e.symmL ℝ p.2 :=
      e.symm_continuousLinearEquivAt_eq' hp.2
    have hev (v : E) : ep v = e.symmL ℝ p.2 v :=
      congrArg (fun L : E →L[ℝ] Qb (𝓡 n) p.2 => L v) hep
    have h := fMm (F.metric p.1) (T p.1) p.2
      ((hT p.1).1 p.2) ep
    change ((F.metric p.1).acp (T p.1) p.2) ^ 2 =
      ∑ a : Fin r → Fin n, ∑ b : Fin r → Fin n,
        T p.1 p.2 (fun j => ep (b0 (a j))) * T p.1 p.2 (fun j => ep (b0 (b j))) *
          ∏ j, aXd (F.metric p.1) p.2 ep.toContinuousLinearMap (a j) (b j) at h
    rw [hep] at h
    have aLJ (a : Fin r → Fin n) :
        T p.1 p.2 (fun j => ep (b0 (a j))) = C a p := by
      apply congrArg (T p.1 p.2)
      funext j
      exact hev (b0 (a j))
    simpa only [aLJ] using h
  apply (hnorm p0 ⟨hp0.1, hc⟩).mono_of_mem_nhdsWithin
  exact nhdsWithin_prod self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (e.open_baseSet.mem_nhds hc))
set_option backward.isDefEq.respectTransparency false in
theorem contMDiffOn_flow_curvatureDerivativeEnergy
    (F : bY n M J) (m : ℕ) :
    Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        ((F.connection p.1).aah m p.2) ^ 2)
      (J ×ˢ Set.univ) := by
  have hsmooth (s : ℝ) (k : ℕ) :
      vX
        ((F.connection s).aaC
          (F.connection s).wX k) := by
    induction k with
    | zero => exact isSmoothCovariantTensor_riemannEvaluation (F.connection s)
    | succ k ih => exact aBA (F.connection s) ih
  exact jyJ F
    (fun s => (F.connection s).aaC
      (F.connection s).wX m)
    (fun s => hsmooth s m)
    (fun U hU X hX => dzv F
      (fun s => isSmoothCovariantTensor_riemannEvaluation (F.connection s))
      (fun V hV Y hY => epW F hV Y hY)
      m hU hX)
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aaH
private theorem uVX
    {ι : Type*} [Fintype ι] (a b : ι → ℝ) (f : ι → ℝ → ℝ)
    (hab : ∀ i, a i ≤ b i) (hsize : ∑ i, (b i - a i) = 1)
    (hf : ∀ i, Qs (f i) (Icc (a i) (b i))) :
    (∑ i, ∫ t in a i..b i, f i t) ^ 2 ≤
      ∑ i, ∫ t in a i..b i, (f i t) ^ 2 := by
  classical
  let m : ℝ := ∑ i, ∫ t in a i..b i, f i t
  have liz (i : ι) :
      (∫ t in a i..b i, (f i t - m) ^ 2) =
        (∫ t in a i..b i, (f i t) ^ 2) -
          (2 * m) * (∫ t in a i..b i, f i t) + (b i - a i) * m ^ 2 := by
    have esf : IntervalIntegrable (fun t => (f i t) ^ 2) volume (a i) (b i) :=
      ContinuousOn.intervalIntegrable_of_Icc (hab i) ((hf i).pow 2)
    have ffQ : IntervalIntegrable (fun t => (2 * m) * f i t) volume (a i) (b i) :=
      ContinuousOn.intervalIntegrable_of_Icc (hab i) (continuousOn_const.mul (hf i))
    calc
      _ = ∫ t in a i..b i, (f i t) ^ 2 - (2 * m) * f i t + m ^ 2 :=
        intervalIntegral.integral_congr (fun t _ => by ring)
      _ = _ := by
        rw [intervalIntegral.integral_add (esf.sub ffQ)
          (continuous_const.intervalIntegrable _ _),
          intervalIntegral.integral_sub esf ffQ,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [smul_eq_mul]
  have hnonneg : 0 ≤ ∑ i,
      ((∫ t in a i..b i, (f i t) ^ 2) -
        (2 * m) * (∫ t in a i..b i, f i t) + (b i - a i) * m ^ 2) := by
    apply Finset.sum_nonneg
    intro i _
    rw [← liz i]
    exact intervalIntegral.integral_nonneg (hab i) (fun t _ => sq_nonneg _)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hsize] at hnonneg
  change 0 ≤ (∑ i, ∫ t in a i..b i, (f i t) ^ 2) -
    (2 * m) * m + 1 * m ^ 2 at hnonneg
  change m ^ 2 ≤ _
  nlinarith only [hnonneg]
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "V" => EuclideanSpace ℝ (Fin n)
noncomputable def d7x
    (D : aO g) (c : Qk M V)
    (a b : ℝ) (x : ℝ → V) (P : ℝ → V →L[ℝ] V)
    (left right : V → V) (t : ℝ) (z : V) : ℝ :=
  let A : ℝ → V →L[ℝ] V := fun s => s • P s
  let B : ℝ → V →L[ℝ] V →L[ℝ] V := fun s =>
    -(axl D c (x s)).bilinearComp (A s) (A s)
  let F := daQ a b x A B left right
  let W := derivWithin (fun s => F s z) (Icc a b) t
  aIf g c (F t z) W W
set_option backward.isDefEq.respectTransparency false in
private theorem uVY
    (g : RiemannianMetric n M) (c : Qk M V) (x v : V) :
    0 ≤ aIf g c x v v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change 0 ≤ inner ℝ (mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm x v)
    (mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm x v)
  exact real_inner_self_nonneg
set_option backward.isDefEq.respectTransparency false in
private theorem uVZ
    (g : RiemannianMetric n M) (c : Qk M V) (x v w : V) :
    (aIf g c x v w) ^ 2 ≤
      aIf g c x v v * aIf g c x w w := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let S : V →L[ℝ] Qb (𝓡 n) (c.symm x) :=
    mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm x
  change (inner ℝ (S v) (S w)) ^ 2 ≤
    inner ℝ (S v) (S v) * inner ℝ (S w) (S w)
  simpa only [pow_two] using real_inner_mul_inner_self_le (S v) (S w)
set_option backward.isDefEq.respectTransparency false in
private theorem uV0
    (D : aO g) (p : M) (v w : Qb (𝓡 n) p) :
    |D.jW p v w v w| ≤
      D.iQ p * g.inner p v v * g.inner p w w := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hN : 0 ≤ D.iQ p := Real.sqrt_nonneg _
  have hv : 0 ≤ g.inner p v v := real_inner_self_nonneg (x := v)
  have hw : 0 ≤ g.inner p w w := real_inner_self_nonneg (x := w)
  have b94 : g.acp D.wX p = D.iQ p :=
    D.aXU p
  have h := dMZ g
    (isSmoothCovariantTensor_riemannEvaluation D) p ![v, w, v, w]
  simp only [aO.wX, b94, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
  apply abs_le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hN hv) hw)
  calc
    (D.jW p v w v w) ^ 2 ≤
        (D.iQ p) ^ 2 *
          (g.inner p v v * g.inner p w w * g.inner p v v * g.inner p w w) := h
    _ = (D.iQ p * g.inner p v v * g.inner p w w) ^ 2 := by ring
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem uV1 [T2Space M]
    {ι : Type*} [Fintype ι] (D : aO g)
    (a b : ι → ℝ) (hab : ∀ i, a i < b i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ 1)
    (hsize : ∑ i, (b i - a i) = 1)
    (c : ι → OpenPartialHomeomorph M V)
    (hc : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, V) ∞ (c i) (c i).source)
    (hi : ∀ i, ContMDiffOn 𝓘(ℝ, V) (𝓡 n) ∞ (c i).symm (c i).target)
    (x : ι → ℝ → V) (P : ι → ℝ → V →L[ℝ] V)
    (hx : ∀ i, ContDiffOn ℝ 1 (x i) (Icc (a i) (b i)))
    (hxt : ∀ i, MapsTo (x i) (Icc (a i) (b i)) (c i).target)
    (hP : ∀ i, ContDiffOn ℝ 1 (P i) (Icc (a i) (b i)))
    (hPd : ∀ i t, t ∈ Icc (a i) (b i) →
      HasDerivWithinAt (P i)
        (-((axl D (c i) (x i t)
          (derivWithin (x i) (Icc (a i) (b i)) t)).comp (P i t)))
        (Icc (a i) (b i)) t)
    (hiso : ∀ i t, t ∈ Icc (a i) (b i) → ∀ v w,
      aIf g (c i) (x i t) (P i t v) (P i t w) = inner ℝ v w)
    (left right : ι → V → V)
    (hl : ∀ i, ContDiffAt ℝ 2 (left i) 0)
    (hr : ∀ i, ContDiffAt ℝ 2 (right i) 0)
    (hl0 : ∀ i, left i 0 = x i (a i))
    (hr0 : ∀ i, right i 0 = x i (b i))
    (hl1 : ∀ i, fderiv ℝ (left i) 0 = a i • P i (a i))
    (hr1 : ∀ i, fderiv ℝ (right i) 0 = b i • P i (b i))
    (hl2 : ∀ i v, (fderiv ℝ (fderiv ℝ (left i)) 0 v) v =
      -axl D (c i) (x i (a i))
        (a i • P i (a i) v) (a i • P i (a i) v))
    (hr2 : ∀ i v, (fderiv ℝ (fderiv ℝ (right i)) 0 v) v =
      -axl D (c i) (x i (b i))
        (b i • P i (b i) v) (b i • P i (b i) v))
    (K : ℝ) (hK : 0 ≤ K)
    (hRm : ∀ i t, t ∈ Icc (a i) (b i) →
      D.iQ ((c i).symm (x i t)) ≤ K) :
    let e : ι → ℝ → V → ℝ := fun i =>
      d7x D (c i) (a i) (b i) (x i) (P i) (left i) (right i)
    (∀ i, ContinuousOn (fun t => fderiv ℝ (e i t) 0) (Icc (a i) (b i))) →
    (∀ i, ContinuousOn (fun t => fderiv ℝ (fderiv ℝ (e i t)) 0)
      (Icc (a i) (b i))) →
    0 ≤ fMy a b e 0 ∧
      ‖fMz a b e‖ ≤
        2 * Real.sqrt (fMy a b e 0) ∧
      (∑ j : Fin n, eOl a b e
        (EuclideanSpace.basisFun (Fin n) ℝ j)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) ≤
        2 * (n : ℝ) + 2 * (n : ℝ) * K * fMy a b e 0 := by
  classical
  dsimp only
  let e : ι → ℝ → V → ℝ := fun i =>
    d7x D (c i) (a i) (b i) (x i) (P i) (left i) (right i)
  change (∀ i, ContinuousOn (fun t => fderiv ℝ (e i t) 0) (Icc (a i) (b i))) →
    (∀ i, ContinuousOn (fun t => fderiv ℝ (fderiv ℝ (e i t)) 0)
      (Icc (a i) (b i))) → _
  intro hL hQ
  let T : ι → ℝ → V := fun i => derivWithin (x i) (Icc (a i) (b i))
  let G : ι → ℝ → V →L[ℝ] V →L[ℝ] ℝ :=
    fun i t => aIf g (c i) (x i t)
  let U : ι → ℝ → ℝ := fun i t => G i t (T i t) (T i t)
  let E0 : ℝ := fMy a b e 0
  let S (i : ι) (t : ℝ) : V →L[ℝ] TangentSpace (𝓡 n) ((c i).symm (x i t)) :=
    mfderiv 𝓘(ℝ, V) (𝓡 n) (c i).symm (x i t)
  have nQ (i : ι) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      e i t 0 = U i t ∧
        (∀ v, fderiv ℝ (e i t) 0 v = 2 * G i t (P i t v) (T i t)) ∧
        ∀ v, (fderiv ℝ (fderiv ℝ (e i t)) 0 v) v =
          2 * (G i t (P i t v) (P i t v) -
            D.jW ((c i).symm (x i t)) (S i t (T i t))
              (S i t (t • P i t v)) (S i t (T i t)) (S i t (t • P i t v))) := by
    have hxd : HasDerivWithinAt (x i) (T i t) (Icc (a i) (b i)) t :=
      ((hx i).differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hj := uV2 D (hc i) (hi i) (hab i) ht
      (x i) (P i) (hxt i ⟨le_rfl, (hab i).le⟩)
      (hxt i ⟨(hab i).le, le_rfl⟩) (hxt i ht) hxd (hPd i t ht)
      (hl i) (hr i) (hl0 i) (hr0 i) (hl1 i) (hr1 i) (hl2 i) (hr2 i)
    exact ⟨hj.2.1, hj.2.2.1, hj.2.2.2⟩
  have hT (i : ι) : ContinuousOn (T i) (Icc (a i) (b i)) :=
    (hx i).continuousOn_derivWithin (uniqueDiffOn_Icc (hab i)) le_rfl
  have hG (i : ι) : ContinuousOn (G i) (Icc (a i) (b i)) :=
    (fMA g (hc i) (hi i)).continuousOn.comp
      (hx i).continuousOn (hxt i)
  have hU (i : ι) : ContinuousOn (U i) (Icc (a i) (b i)) :=
    ((hG i).clm_apply (hT i)).clm_apply (hT i)
  have hU0 (i : ι) (t : ℝ) : 0 ≤ U i t :=
    uVY g (c i) (x i t) (T i t)
  have hE0 : E0 = ∑ i, ∫ t in a i..b i, U i t := by
    apply Finset.sum_congr rfl
    intro i _
    apply intervalIntegral.integral_congr
    intro t ht
    exact (nQ i t (by simpa only [uIcc_of_le (hab i).le] using ht)).1
  have oKJ : 0 ≤ E0 := by
    rw [hE0]
    exact Finset.sum_nonneg fun i _ =>
      intervalIntegral.integral_nonneg (hab i).le (fun t _ => hU0 i t)
  refine ⟨oKJ, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    let f : ι → ℝ → ℝ := fun i t => G i t (P i t v) (T i t)
    have hf (i : ι) : ContinuousOn (f i) (Icc (a i) (b i)) :=
      ((hG i).clm_apply ((hP i).continuousOn.clm_apply continuousOn_const)).clm_apply
        (hT i)
    have uV3 (i : ι) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
        (f i t) ^ 2 ≤ ‖v‖ ^ 2 * U i t := by
      have hh := uVZ g (c i) (x i t) (P i t v) (T i t)
      rw [hiso i t ht v v, real_inner_self_eq_norm_sq] at hh
      exact hh
    let m : ℝ := ∑ i, ∫ t in a i..b i, f i t
    have uV4 : m ^ 2 ≤ ‖v‖ ^ 2 * E0 := by
      calc
        m ^ 2 ≤ ∑ i, ∫ t in a i..b i, (f i t) ^ 2 :=
          uVX a b f (fun i => (hab i).le) hsize hf
        _ ≤ ∑ i, ∫ t in a i..b i, ‖v‖ ^ 2 * U i t := by
          apply Finset.sum_le_sum
          intro i _
          exact intervalIntegral.integral_mono_on (hab i).le
            (ContinuousOn.intervalIntegrable_of_Icc (hab i).le ((hf i).pow 2))
            (ContinuousOn.intervalIntegrable_of_Icc (hab i).le
              (continuousOn_const.mul (hU i))) (uV3 i)
        _ = ‖v‖ ^ 2 * E0 := by
          simp only [intervalIntegral.integral_const_mul]
          rw [← Finset.mul_sum, ← hE0]
    have hLin : fMz a b e v = 2 * m := by
      rw [oKK a b e (fun i => (hab i).le) hL]
      calc
        _ = ∑ i, ∫ t in a i..b i, 2 * f i t := by
          apply Finset.sum_congr rfl
          intro i _
          apply intervalIntegral.integral_congr
          intro t ht
          exact (nQ i t (by simpa only [uIcc_of_le (hab i).le] using ht)).2.1 v
        _ = 2 * m := by simp only [intervalIntegral.integral_const_mul, ← Finset.mul_sum, m]
    rw [Real.norm_eq_abs, hLin]
    apply abs_le_of_sq_le_sq _ (by positivity)
    calc
      (2 * m) ^ 2 ≤ 4 * (‖v‖ ^ 2 * E0) := by nlinarith only [uV4]
      _ = (2 * Real.sqrt E0 * ‖v‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt oKJ]
        ring
  · let basis := EuclideanSpace.basisFun (Fin n) ℝ
    have hdiag (i : ι) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) (j : Fin n) :
        (fderiv ℝ (fderiv ℝ (e i t)) 0 (basis j)) (basis j) ≤
          2 + 2 * K * U i t := by
      have hunit : G i t (P i t (basis j)) (P i t (basis j)) = 1 := by
        rw [hiso i t ht, real_inner_self_eq_norm_sq, basis.orthonormal.norm_eq_one,
          one_pow]
      have ht0 : 0 ≤ t := (ha i).trans ht.1
      have ht1 : t ≤ 1 := ht.2.trans (hb i)
      have liA : t ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ ht0 ht1 2
      have kq : |D.jW ((c i).symm (x i t)) (S i t (T i t))
          (S i t (t • P i t (basis j))) (S i t (T i t))
          (S i t (t • P i t (basis j)))| ≤ K * U i t := by
        have heval := uV0 D ((c i).symm (x i t))
          (S i t (T i t)) (S i t (t • P i t (basis j)))
        have abK : g.inner ((c i).symm (x i t))
            (S i t (t • P i t (basis j))) (S i t (t • P i t (basis j))) = t ^ 2 := by
          change G i t (t • P i t (basis j)) (t • P i t (basis j)) = t ^ 2
          simp only [map_smul, smul_apply, smul_eq_mul, hunit, mul_one, pow_two]
        change |D.jW ((c i).symm (x i t)) (S i t (T i t))
          (S i t (t • P i t (basis j))) (S i t (T i t))
          (S i t (t • P i t (basis j)))| ≤
            D.iQ ((c i).symm (x i t)) * U i t *
              g.inner ((c i).symm (x i t))
                (S i t (t • P i t (basis j))) (S i t (t • P i t (basis j))) at heval
        rw [abK] at heval
        calc
          _ ≤ D.iQ ((c i).symm (x i t)) * U i t * t ^ 2 := heval
          _ ≤ K * U i t * t ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hRm i t ht) (hU0 i t)) (sq_nonneg t)
          _ ≤ K * U i t := by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left liA (mul_nonneg hK (hU0 i t))
      rw [(nQ i t ht).2.2 (basis j), hunit]
      have nW := (abs_le.mp kq).1
      linarith only [nW]
    rw [uV5 a b e (fun i => (hab i).le) hQ]
    calc
      _ ≤ ∑ i, ∫ t in a i..b i, 2 * (n : ℝ) + 2 * (n : ℝ) * K * U i t := by
        apply Finset.sum_le_sum
        intro i _
        have htrace : ContinuousOn
            (fun t => ∑ j : Fin n, (fderiv ℝ (fderiv ℝ (e i t)) 0 (basis j)) (basis j))
            (Icc (a i) (b i)) :=
          continuousOn_finsetSum _ (fun j _ =>
            ((hQ i).clm_apply continuousOn_const).clm_apply continuousOn_const)
        exact intervalIntegral.integral_mono_on (hab i).le
          (ContinuousOn.intervalIntegrable_of_Icc (hab i).le htrace)
          (ContinuousOn.intervalIntegrable_of_Icc (hab i).le
            (continuousOn_const.add (continuousOn_const.mul (hU i))))
          (fun t ht => calc
            _ ≤ ∑ _j : Fin n, (2 + 2 * K * U i t) :=
              Finset.sum_le_sum fun j _ => hdiag i t ht j
            _ = _ := by simp only [Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring)
      _ = 2 * (n : ℝ) + 2 * (n : ℝ) * K * E0 := by
        have jyx (i : ι) :
            (fun t : ℝ => 2 * (n : ℝ) + 2 * (n : ℝ) * K * U i t) =
              (fun _ : ℝ => 2 * (n : ℝ)) +
                (fun t : ℝ => (2 * (n : ℝ) * K) * U i t) := by
          funext t
          simp only [Pi.add_apply]
        have hint (i : ι) :
            (∫ t in a i..b i, 2 * (n : ℝ) + 2 * (n : ℝ) * K * U i t) =
              (b i - a i) * (2 * (n : ℝ)) +
                (2 * (n : ℝ) * K) * (∫ t in a i..b i, U i t) := by
          have hconst :
              IntervalIntegrable (fun _ : ℝ => 2 * (n : ℝ)) volume (a i) (b i) :=
            continuous_const.intervalIntegrable _ _
          have hU' :
              IntervalIntegrable
                (fun t : ℝ => (2 * (n : ℝ) * K) * U i t) volume (a i) (b i) :=
            ContinuousOn.intervalIntegrable_of_Icc (hab i).le
              (continuousOn_const.mul (hU i))
          calc
            (∫ t in a i..b i, 2 * (n : ℝ) + 2 * (n : ℝ) * K * U i t) =
                ∫ t in a i..b i,
                  (fun _ : ℝ => 2 * (n : ℝ)) t +
                    (fun t : ℝ => (2 * (n : ℝ) * K) * U i t) t := by
              apply intervalIntegral.integral_congr
              intro t ht
              ring
            _ = (∫ t in a i..b i, (fun _ : ℝ => 2 * (n : ℝ)) t) +
                  ∫ t in a i..b i, (fun t : ℝ => (2 * (n : ℝ) * K) * U i t) t :=
              intervalIntegral.integral_add hconst hU'
            _ = (b i - a i) * (2 * (n : ℝ)) +
                  (2 * (n : ℝ) * K) * (∫ t in a i..b i, U i t) := by
              rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
              simp only [smul_eq_mul]
        simp_rw [hint]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsize, ← hE0,
          one_mul]
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
universe u
namespace PoincareMT
variable {g₀ : k5} {D : ayb.{u} g₀}
  {W : aFb D.flow}
  {aNP : cRb D.flow W}
noncomputable def jzy (Q : dBl D W aNP) : ℝ :=
  bdN Q.esp.quotient Q.initial.metric
    aNP.dBm.basepoint Q.initial.alpha
theorem oLZ (Q : dBl D W aNP) :
    0 ≤ jzy Q :=
  (Q.ag7.esq Q.initial.metric aNP.dBm.compact
    aNP.dBm.connected aNP.dBm.basepoint
    Q.initial.aRI Q.initial.alpha).nonnegative
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def u0k : Prop :=
  ∀ {M : Type u} [Qc M] [Qx M] [BorelSpace M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [CompactSpace M]
    (N : aPs (M := M))
    (G : b5S N),
    jzA N G →
      ffZ.{u} →
      gwS.{u} →
      icn.{u} →
      Nonempty (fM7 G.certificate.flow)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def jzB
    {F : l5.{u}} (g : RiemannianMetric 3 F.carrier)
    (S : aPQ.{u}) {C C₀ : aAY F}
    (h : C = C₀) (initial : bWU S C₀ g) :
    bWU S C g := h.symm ▸ initial
theorem uZZ
    {F : l5.{u}} (g : RiemannianMetric 3 F.carrier)
    (S : aPQ.{u}) {C C₀ : aAY F}
    (h : C = C₀) (initial : bWU S C₀ g) :
    bdN S.quotient (jzB g S h initial).metric
        C.basepoint (jzB g S h initial).alpha =
      bdN S.quotient initial.metric C₀.basepoint initial.alpha := by
  cases h
  rfl
variable {g₀ : k5} {D : ayb.{u} g₀}
  {W : aFb D.flow}
  {aNP : cRb D.flow W}
  (Q : dBl D W aNP)
  {T : ℝ} {hT : T ∈ D.flow.vO}
  (J : fMX D W aNP Q.ff0 T hT)
  (bhg : ffZ.{u})
noncomputable def d7G :=
  ljM W J.P
    (fun t _ ht => Q.ljN t (Set.mem_univ t) ht)
    (fun t _ ht => Q.clO t (Set.mem_univ t) ht)
    J.K J.C J.H Q.ff0 J.A
    Q.esp
    (jzB (D.flow.metric 0) Q.esp
      (aNP.jzC T hT J.fMZ) Q.initial)
    Q.ag7 Q.ari Q.aPI Q.bAs bhg
noncomputable def fMY :=
  uZ0 (d7G Q J bhg).1 (d7G Q J bhg).2
noncomputable def ff1 :=
  ljO Q.ag7 (d7G Q J bhg).1 (fMY Q J bhg)
theorem uZ1 :
    (d7G Q J bhg).1.width (a7T J.P) =
      bdN Q.esp.quotient Q.initial.metric
        aNP.dBm.basepoint Q.initial.alpha := by
  exact (uZ2 (d7G Q J bhg).2).trans
    (uZZ (D.flow.metric 0) Q.esp
      (aNP.jzC T hT J.fMZ) Q.initial)
@[simp] theorem ae1O :
    (ff1 Q J bhg).T₁ = 0 := rfl
@[simp] theorem ae1P :
    (ff1 Q J bhg).T₂ = T := rfl
theorem uZU
    (d7F : gwS.{u}) (fMW : icn.{u}) :
    Nonempty (icp (fMY Q J bhg)
      (ff1 Q J bhg) (d7G Q J bhg).2.estimate) := by
  obtain ⟨C, _hprofile⟩ := fMW
    (fun t _ ht => Q.ljN t (Set.mem_univ t) ht)
    (fun t _ ht => Q.clO t (Set.mem_univ t) ht)
    Q.esp
    (jzB (D.flow.metric 0) Q.esp
      (aNP.jzC T hT J.fMZ) Q.initial)
    Q.aPI Q.bAs bhg d7F
    (fMY Q J bhg) (ff1 Q J bhg)
  exact ⟨C⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
universe u
namespace PoincareMT
theorem uZX : u3V.{u} := by
  intro g₀ D W T P K C H B A q ag7 aoN ari X L I HX C69 J
  refine ⟨⟨?_⟩⟩
  exact (not_lt_of_ge
    ((HX.gwX _).trans (C69.profile.oMx J.B))) J.oL2
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem u6y
    (p : G.Point) (v : G.Horizontal p) :
    |arB G.wC p v v| ≤
      (n : ℝ) * bfH G.wC p *
        G.e9.q8.inner p v v := by
  let t := G.e9.rW p
  let x := aOx G.slices p
  let w := ((G.slices t).aoE x).symm v
  have h := aaH.cz7
    (G.wC.at1 t) x w
  have d7 : (G.slices t).abN.inner x w w =
      G.e9.q8.inner p v v := by
    exact ((G.slices t).ahN x w w).trans
      (congrArg₂ (fun a b : G.Horizontal p => G.e9.q8.inner p a b)
        (((G.slices t).aoE x).apply_symm_apply v)
        (((G.slices t).aoE x).apply_symm_apply v))
  change |arB G.wC p v v| ≤
    (n : ℝ) * bfH G.wC p *
      (G.slices t).abN.inner x w w at h
  rwa [d7] at h
theorem u6z
    (D : fgt G.wC)
    {T tau : ℝ} {x y : G.Point} {p : zH G T 0 tau x y}
    (R : agU G p)
    (E : ahK G R.curve (nU 0 tau)
      R.zP)
    {S a b : ℝ} (hS : 0 ≤ S) (cRm : S ≤ Real.sqrt tau)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (aCz : ∀ s ∈ Set.Ioo 0 S,
      aCy G R E s (R.zP s) = 0)
    (asq : ∀ s ∈ Set.Ioo 0 S,
      |arB G.wC (R.curve s)
        (R.zP s) (R.zP s)| ≤
      a * G.e9.q8.inner (R.curve s)
        (R.zP s) (R.zP s))
    (bau : ∀ s ∈ Set.Ioo 0 S,
      |aKR G (R.curve s) (R.zP s).val| ≤
      b * Real.sqrt (G.e9.q8.inner (R.curve s)
        (R.zP s) (R.zP s))) :
    ∀ s ∈ Set.Icc 0 S,
      Real.sqrt (G.e9.q8.inner (R.curve s)
        (R.zP s) (R.zP s)) ≤
      Real.exp (a * s ^ 2) *
        (Real.sqrt (G.e9.q8.inner (R.curve 0)
          (R.zP 0) (R.zP 0)) +
          (2 / 3 : ℝ) * b * s ^ 3) := by
  let q := fun s => G.e9.q8.inner (R.curve s)
    (R.zP s) (R.zP s)
  let q' := fun s =>
    4 * s ^ 2 * aKR G (R.curve s)
        (R.zP s).val -
      4 * s * arB G.wC (R.curve s)
        (R.zP s) (R.zP s)
  have hsubset : Icc 0 S ⊆ nU 0 tau := by
    intro s hs
    exact ⟨by simpa only [Real.sqrt_zero] using hs.1, hs.2.trans cRm⟩
  have hq : Qs q (Icc 0 S) :=
    (u6A E
      (R.smooth.continuousOn.mono R.adn)).mono hsubset
  have lkP (s : ℝ) (_hs : s ∈ Icc 0 S) : 0 ≤ q s := by
    by_cases hz : R.zP s = 0
    · simp [q, hz]
    · exact (G.e9.q8.pos _ _ hz).le
  have hq' (s : ℝ) (hs : s ∈ Ioo 0 S) : Qr q (q' s) s :=
    u6B D R E
      ⟨by simpa only [Real.sqrt_zero] using hs.1, hs.2.trans_le cRm⟩ (aCz s hs)
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 S) :
      q' s ≤ 4 * a * s * q s + 4 * b * s ^ 2 * Real.sqrt (q s) := by
    have hR := (neg_le_abs
      (arB G.wC (R.curve s)
        (R.zP s) (R.zP s))).trans (asq s hs)
    have hV := (le_abs_self
      (aKR G (R.curve s)
        (R.zP s).val)).trans (bau s hs)
    have hR' := mul_le_mul_of_nonneg_left hR
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hs.1.le)
    have hV' := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 4 * s ^ 2)
    dsimp only [q', q]
    nlinarith only [hR', hV']
  exact Real.u5P ha hb hS hq lkP hq' hbound
end PoincareMT.Generalized.asS
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem bkD
    (D : aO g) (x : M) :
    |D.aF x| ≤ (n : ℝ) ^ 2 * D.iQ x := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hb (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      g.inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    simp only [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
  have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  calc
    |D.aF x| ≤ ∑ i, |D.e4 x (b i) (b i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        (n : ℝ) * D.iQ x := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [hb, mul_one] using aaH.cz7 D x (b i)
    _ = _ := by simp [hdim, pow_two, mul_assoc]
theorem u5l
    (D : aO g) (x : M) (v : Qb (𝓡 n) x) :
    |mvfderiv (𝓡 n) D.aF x v| ≤
      (n : ℝ) ^ 2 * D.aah 1 x * g.cV x v := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hb (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      g.inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    simp only [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
  have b94 : g.acp (D.j7 D.wX) x =
      D.aah 1 x := rfl
  have hN : 0 ≤ D.aah 1 x := Real.sqrt_nonneg _
  have hV : 0 ≤ g.inner x v v := real_inner_self_nonneg (x := v)
  have dM9 : (g.cV x v) ^ 2 = g.inner x v v := Real.sq_sqrt hV
  have hNV : 0 ≤ D.aah 1 x * g.cV x v :=
    mul_nonneg hN (Real.sqrt_nonneg _)
  have d7w (i j : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      |D.j7 D.wX x ![v, b i, b j, b i, b j]| ≤
        D.aah 1 x * g.cV x v := by
    have h := aaH.dMZ g
      (aaH.aBA D
        (aaH.isSmoothCovariantTensor_riemannEvaluation D)) x ![v, b i, b j, b i, b j]
    change D.j7 D.wX x
        ![v, b i, b j, b i, b j] ^ 2 ≤
      g.acp (D.j7 D.wX) x ^ 2 *
        ∏ k : Fin 5, g.inner x (![v, b i, b j, b i, b j] k)
          (![v, b i, b j, b i, b j] k) at h
    have hprod : (∏ k : Fin 5, g.inner x (![v, b i, b j, b i, b j] k)
        (![v, b i, b j, b i, b j] k)) = g.inner x v v := by
      simp [Fin.prod_univ_five, hb]
    rw [b94, hprod] at h
    have hAbs :
        |D.j7 D.wX x ![v, b i, b j, b i, b j]| ^ 2 ≤
          (D.aah 1 x * g.cV x v) ^ 2 := by
      rw [sq_abs, mul_pow, dM9]
      exact h
    nlinarith only [hAbs, hNV,
      abs_nonneg (D.j7 D.wX x
        ![v, b i, b j, b i, b j])]
  have htrace : mvfderiv (𝓡 n) D.aF x v =
      ∑ i, ∑ j, D.j7 D.wX x
        ![v, b i, b j, b i, b j] := by
    rw [← aaH.oKi D x v]
    exact Finset.sum_congr rfl fun i _ ↦
      aaH.ibt D x v (b i) (b i)
  have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  rw [htrace]
  calc
    _ ≤ ∑ i, |∑ j, D.j7 D.wX x
        ![v, b i, b j, b i, b j]| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |D.j7 D.wX x
        ![v, b i, b j, b i, b j]| :=
      Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
        ∑ _j : Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
          D.aah 1 x * g.cV x v :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ d7w i j
    _ = _ := by simp [hdim, pow_two, mul_assoc]
end PoincareMT.Generalized.asS
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal
namespace Poincare.air.alU
private theorem wrR
    {E : Type*} [Qf E] [Qo ℝ E] [FiniteDimensional ℝ E]
    {U : Set (E × E)} (hU : IsOpen U) {x : E} (hx : (x, 0) ∈ U)
    {e : E × E → E} (he : Qn ℝ ∞ e U) (he0 : e (x, 0) = x)
    (hed : Qu (fun v => e (x, v)) (ContinuousLinearMap.id ℝ E) 0) :
    ∃ G : Qk (E × E) (E × E),
      (x, 0) ∈ G.source ∧ G.source ⊆ U ∧ (x, x) ∈ G.target ∧
      (∀ z, G z = (z.1, e z)) ∧ Qn ℝ ∞ G.symm G.target := by
  let A := fderiv ℝ e (x, 0)
  have hea := he.contDiffAt (hU.mem_nhds hx)
  have hA := (hea.differentiableAt (by simp)).hasFDerivAt
  have hright (v : E) : A (0, v) = v := by
    have hd := hA.comp 0 ((hasFDerivAt_const x (0 : E)).prodMk (hasFDerivAt_id (0 : E)))
    exact congrArg (fun L : E →L[ℝ] E => L v) (hd.unique hed)
  have hsplit (u v : E) : A (u, v) = A (u, 0) + v := by
    rw [show (u, v) = (u, 0) + (0, v) by ext <;> simp, map_add, hright]
  let L : (E × E) →L[ℝ] (E × E) := (ContinuousLinearMap.fst ℝ E E).prod A
  have hLi : Function.Injective L := by
    intro a b hab
    change (a.1, A a) = (b.1, A b) at hab
    have fO := congrArg Prod.fst hab
    change a.1 = b.1 at fO
    have kJ : A a = A b := congrArg Prod.snd hab
    have hh : A (a.1, 0) + a.2 = A (b.1, 0) + b.2 := by
      simpa only [← hsplit] using kJ
    rw [fO] at hh
    exact Prod.ext fO (add_left_cancel hh)
  let L' : (E × E) ≃L[ℝ] (E × E) := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hLi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hLi))
  let H : E × E → E × E := fun z => (z.1, e z)
  have hH : Qn ℝ ∞ H U := contDiffOn_fst.prodMk he
  have hHa := hH.contDiffAt (hU.mem_nhds hx)
  have hdH : Qu H (L' : (E × E) →L[ℝ] (E × E)) (x, 0) :=
    hasFDerivAt_fst.prodMk hA
  have dDx : {z : E × E | ∃ B : (E × E) ≃L[ℝ] (E × E),
      (B : (E × E) →L[ℝ] (E × E)) = fderiv ℝ H z} ∈ 𝓝 (x, 0) := by
    have hn := L'.nhds
    rw [← hdH.fderiv] at hn
    exact (hHa.fderiv_right (m := 0) (by simp)).continuousAt.preimage_mem_nhds hn
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) dDx)
  let G₀ := hHa.toOpenPartialHomeomorph H hdH (by simp)
  let G := G₀.restrOpen (Metric.ball (x, 0) r) Metric.isOpen_ball
  have hxG : (x, 0) ∈ G.source :=
    ⟨hHa.mem_toOpenPartialHomeomorph_source hdH (by simp), Metric.mem_ball_self hr⟩
  have hmap (z : E × E) : G z = (z.1, e z) := rfl
  refine ⟨G, hxG, (fun z hz => (hsub hz.2).1), ?_, hmap, ?_⟩
  · simpa only [hmap, he0] using G.map_source hxG
  · intro y hy
    have hz := G.map_target hy
    obtain ⟨B, hB⟩ := (hsub hz.2).2
    have hsm := hH.contDiffAt (hU.mem_nhds (hsub hz.2).1)
    have hd : Qu G (B : (E × E) →L[ℝ] (E × E)) (G.symm y) := by
      change HasFDerivAt H (B : (E × E) →L[ℝ] (E × E)) (G.symm y)
      rw [hB]
      exact (hsm.differentiableAt (by simp)).hasFDerivAt
    exact (G.contDiffAt_symm hy hd hsm).contDiffWithinAt
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem wrS
    (g : RiemannianMetric n M) (p : M) :
    let E := EuclideanSpace ℝ (Fin n)
    let c := extChartAt (𝓡 n) p
    let B := g.c7 c.symm
    ∃ (W : Set (E × E)) (Ψ : (E × E) × ℝ → E × E)
        (G : OpenPartialHomeomorph (E × E) (E × E)),
      IsOpen W ∧ (c p, 0) ∈ W ∧
      ContDiffOn ℝ ∞ Ψ (W ×ˢ Ioo (-2 : ℝ) 2) ∧
      (∀ z ∈ W, Ψ (z, 0) = z) ∧
      (∀ z ∈ W, ∀ t ∈ Ioo (-2 : ℝ) 2,
        (Ψ (z, t)).1 ∈ c.target ∧
        HasDerivAt (fun s => Ψ (z, s)) (aMY B (Ψ (z, t))) t) ∧
      G.source ⊆ W ∧ (c p, c p) ∈ G.target ∧
      (∀ z, G z = (z.1, (Ψ (z, 1)).1)) ∧ ContDiffOn ℝ ∞ G.symm G.target := by
  let E := EuclideanSpace ℝ (Fin n)
  let c := extChartAt (𝓡 n) p
  let B := g.c7 c.symm
  obtain ⟨V, δ, Φ, hV, hbase, _, hδ, hΦ, hΦ0, fkH⟩ :=
    g.gn7 p (0 : E)
  let a := δ / 2
  have ha : 0 < a := half_pos hδ
  let S := abq.b9k (E := E) a⁻¹
  let W := S ⁻¹' V
  let Ψ : (E × E) × ℝ → E × E := fun z =>
    abq.b9k a (Φ (S z.1, a * z.2))
  have hW : IsOpen W := hV.preimage S.continuous
  have hxW : (c p, (0 : E)) ∈ W := by
    have hz : S (c p, 0) = (c p, 0) := by ext <;> simp [S]
    change S (c p, 0) ∈ V
    rw [hz]
    exact hbase
  have htime {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) : a * t ∈ Ioo (-δ) δ := by
    have hl := mul_lt_mul_of_pos_left ht.1 ha
    have hu := mul_lt_mul_of_pos_left ht.2 ha
    dsimp [a] at *
    constructor <;> nlinarith
  have hΨ : ContDiffOn ℝ ∞ Ψ (W ×ˢ Ioo (-2 : ℝ) 2) := by
    apply (abq.b9k (E := E) a).contDiff.comp_contDiffOn
    exact hΦ.comp
      ((S.contDiff.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
      (fun z hz => ⟨hz.1, htime hz.2⟩)
  have hΨ0 (z : E × E) (hz : z ∈ W) : Ψ (z, 0) = z := by
    dsimp [Ψ]
    rw [mul_zero, hΦ0 (S z) hz]
    ext <;> simp [S, smul_smul, ha.ne']
  have bXC (z : E × E) (hz : z ∈ W) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) :
      (Ψ (z, t)).1 ∈ c.target ∧ HasDerivAt (fun s => Ψ (z, s))
        (aMY B (Ψ (z, t))) t := by
    exact ⟨(fkH (S z) hz (a * t) (htime ht)).1,
      abq.goa
        (fkH (S z) hz (a * t) (htime ht)).2.1⟩
  let Γ : E → ℝ → M := fun v t => c.symm (Ψ ((c p, v), t)).1
  have iJ : ∀ᶠ v : E in 𝓝 0, (c p, v) ∈ W :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hxW)
  have beR (v : E) (hv : (c p, v) ∈ W) :
      g.og (Γ v) (Ioo (-2 : ℝ) 2) := by
    exact g.dx6 p isOpen_Ioo
      (q := fun t => (Ψ ((c p, v), t)).1)
      (w := fun t => (Ψ ((c p, v), t)).2)
      (fun t ht => ⟨(bXC _ hv t ht).1,
        (bXC _ hv t ht).2.fst, (bXC _ hv t ht).2.snd⟩)
  have hΓ0 (v : E) (hv : (c p, v) ∈ W) : Γ v 0 = p := by
    dsimp [Γ]
    rw [hΨ0 _ hv]
    exact c.left_inv (mem_extChartAt_source p)
  have hΓv (v : E) (hv : (c p, v) ∈ W) :
      HasDerivAt (fun t => c (Γ v t)) v 0 := by
    have hd : HasDerivAt (fun t => (Ψ ((c p, v), t)).1) v 0 := by
      have hh : HasDerivAt (fun t => (Ψ ((c p, v), t)).1)
          (Ψ ((c p, v), 0)).2 0 := (bXC _ hv 0 (by norm_num)).2.fst
      simpa only [hΨ0 _ hv] using hh
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 2)] with t ht
    exact c.right_inv (bXC _ hv t ht).1
  have ow : ∀ᶠ v in 𝓝 0, g.og (Γ v) (Icc (0 : ℝ) 1) := by
    filter_upwards [iJ] with v hv
    intro t ht
    exact beR v hv t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ceR, io6⟩ := g.jjz p Γ ow
    (iJ.mono hΓ0) (iJ.mono hΓv)
  let e : E × E → E := fun z => (Ψ (z, 1)).1
  have he : ContDiffOn ℝ ∞ e W := hΨ.fst.comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun z hz => ⟨hz, by norm_num⟩)
  have heq : (fun v => e (c p, v)) =ᶠ[𝓝 0] fun v => c (Γ v 1) := by
    filter_upwards [iJ] with v hv
    exact (c.right_inv (bXC _ hv 1 (by norm_num)).1).symm
  have he0 : e (c p, 0) = c p := by
    simpa only [ceR] using heq.self_of_nhds
  obtain ⟨G, _, hGW, hGt, a6r, apS⟩ :=
    Poincare.air.alU.wrR hW hxW he he0
      (io6.congr_of_eventuallyEq heq)
  exact ⟨W, Ψ, G, hW, hxW, hΨ, hΨ0, bXC, hGW, hGt, a6r, apS⟩
theorem wrT
    (g : RiemannianMetric n M) (f : M → ℝ) (p : M)
    {U : Set (Qa ℝ (Fin n))} (hU : U ∈ 𝓝 (extChartAt (𝓡 n) p p))
    {C : ℝ≥0} (zO : LipschitzOnWith C (f ∘ (extChartAt (𝓡 n) p).symm) U)
    (afR : ∀ (γ : ℝ → M) (ε : ℝ), 0 < ε →
      g.og γ (Ioo (-ε) (1 + ε)) → ∀ t ∈ Icc (0 : ℝ) 1,
      f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
        g.cV (γ 0) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1) ^ 2 / 2) :
    Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f p := by
  let E := Qa ℝ (Fin n)
  let c := extChartAt (𝓡 n) p
  let B := g.c7 c.symm
  let F : E → ℝ := f ∘ c.symm
  obtain ⟨W, Ψ, G, _, _, _, hΨ0, bXC, hGW, hGt, a6r, apS⟩ :=
    g.wrS p
  have iJ : {q : E | (q, c p) ∈ G.target} ∈ 𝓝 (c p) :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (G.open_target.mem_nhds hGt)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU iJ)
  have fef : LipschitzOnWith C F (Metric.ball (c p) r) :=
    zO.mono (fun q hq => (hsub hq).1)
  have hae := Poincare.Analysis.crZ.fHg
    (volume : Measure E) Metric.isOpen_ball fef
  obtain ⟨q, aV6, fCz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ne_of_gt (Metric.isOpen_ball.measure_pos (volume : Measure E)
      ⟨c p, Metric.mem_ball_self hr⟩))
    ((ae_restrict_iff' measurableSet_ball).mpr hae)
  have hqt : (q, c p) ∈ G.target := (hsub aV6).2
  let A := fderiv ℝ F q
  have oA (v : E) (hv : (q, v) ∈ W) :
      F (Ψ ((q, v), 1)).1 = F q + A v + B q v v / 2 := by
    let z : ℝ → E := fun t => (Ψ ((q, v), t)).1
    let w : ℝ → E := fun t => (Ψ ((q, v), t)).2
    let γ : ℝ → M := fun t => c.symm (z t)
    have hz0 : z 0 = q := congrArg Prod.fst (hΨ0 (q, v) hv)
    have hw0 : w 0 = v := congrArg Prod.snd (hΨ0 (q, v) hv)
    have z4 (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
        z t ∈ c.target ∧ Qr z (w t) t ∧
        Qr w (-ajp B (z t) (w t) (w t)) t := by
      have h := bXC (q, v) hv t ⟨by linarith [ht.1], ht.2⟩
      exact ⟨h.1, h.2.fst, h.2.snd⟩
    have hγ : g.og γ (Ioo (-1 : ℝ) 2) :=
      g.dx6 p isOpen_Ioo z4
    have hzd : Qr z v 0 := by
      simpa only [hw0] using (z4 0 (by norm_num)).2.1
    have hFd : Qr (fun t => f (γ t)) (A v) 0 := by
      have hdiff : Qu F A (z 0) := by
        rw [hz0]
        exact fCz.hasFDerivAt
      exact hdiff.comp_hasDerivAt 0 hzd
    have oM := g.gn8 p hzd (z4 0 (by norm_num)).1
    have hQ : 0 ≤ B q v v := by
      let w := mfderiv (𝓡 n) (𝓡 n) c.symm q v
      change 0 ≤ g.inner (c.symm q) w w
      by_cases hw : w = 0
      · rw [hw]; simp
      · exact (g.pos (c.symm q) w hw).le
    have aek : g.cV (γ 0)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1) ^ 2 = B q v v := by
      change g.cV (c.symm (z 0))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun t => c.symm (z t)) 0 1) ^ 2 = _
      rw [oM, hz0, Real.sq_sqrt hQ]
    have h := Poincare.air.alU.wrU
      hFd (afR γ 1 (by norm_num) (by convert! hγ using 1; norm_num))
    rw [aek] at h
    change F (z 1) = F (z 0) + A v + B q v v / 2 at h
    simpa only [hz0] using h
  let v : E → E := fun x => (G.symm (q, x)).2
  have io8 : Qh ℝ ∞ v (c p) :=
    ((apS.contDiffAt (G.open_target.mem_nhds hqt)).comp (c p)
      (contDiffAt_const.prodMk contDiffAt_id)).snd
  let P : E → ℝ := fun x => F q + A (v x) + B q (v x) (v x) / 2
  have hP : Qh ℝ ∞ P (c p) := by
    exact (contDiffAt_const.add (A.contDiff.contDiffAt.comp (c p) io8)).add
      (((contDiffAt_const.clm_apply io8).clm_apply io8).div_const 2)
  have heq : F =ᶠ[𝓝 (c p)] P := by
    have htarget : ∀ᶠ x : E in 𝓝 (c p), (q, x) ∈ G.target :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (G.open_target.mem_nhds hqt)
    filter_upwards [htarget] with x hx
    have hsource := G.map_target hx
    have hinv := G.right_inv hx
    rw [a6r] at hinv
    have fO := congrArg Prod.fst hinv
    change (G.symm (q, x)).1 = q at fO
    have kJ := congrArg Prod.snd hinv
    change (Ψ (G.symm (q, x), 1)).1 = x at kJ
    have hz : G.symm (q, x) = (q, v x) := Prod.ext fO rfl
    have zF := oA (v x) (by rw [← hz]; exact hGW hsource)
    rw [hz] at kJ
    simpa only [kJ] using zF
  apply contMDiffAt_iff_source.mpr
  exact (hP.congr_of_eventuallyEq heq).contMDiffAt.contMDiffWithinAt
theorem jBt
    (g : RiemannianMetric n M) (f : M → ℝ)
    (zO : ∀ p : M, ∃ U ∈ 𝓝 (extChartAt (𝓡 n) p p), ∃ C : ℝ≥0,
      LipschitzOnWith C (f ∘ (extChartAt (𝓡 n) p).symm) U)
    (afR : ∀ (γ : ℝ → M) (ε : ℝ), 0 < ε →
      g.og γ (Ioo (-ε) (1 + ε)) → ∀ t ∈ Icc (0 : ℝ) 1,
      f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
        g.cV (γ 0) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1) ^ 2 / 2) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := by
  intro p
  obtain ⟨U, hU, C, hC⟩ := zO p
  exact g.wrT f p hU hC afR
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
open Set Filter PoincareMT Poincare.Analysis.Calculus
open scoped Manifold ContDiff Topology Bundle
namespace Poincare.air.alU
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {X : Type*} [Qc X]
  [Qd (Qa ℝ (Fin n)) X] [Qe (𝓡 n) ∞ X]
local instance : Qf
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private theorem pkS
    (g : RiemannianMetric n X)
    {a b : Qa ℝ (Fin n) → X} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hab : EqOn a b U) :
    EqOn (g.c7 a) (g.c7 b) U := by
  intro x hx
  have heq : a =ᶠ[𝓝 x] b := hab.eventuallyEq_of_mem (hU.mem_nhds hx)
  simp only [RiemannianMetric.c7, heq.mfderiv_eq]
  ext v w
  exact congrArg (fun q : X => g.inner q
    (mfderiv (𝓡 n) (𝓡 n) b x v) (mfderiv (𝓡 n) (𝓡 n) b x w)) (hab hx)
private theorem pkT
    (g : RiemannianMetric n X) (aa1 : ℕ → RiemannianMetric n X)
    (p : X) (c : Qk X (Qa ℝ (Fin n)))
    (hp : p ∈ c.source)
    (hc : IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ c.symm c.target)
    (hlim : ∀ m K, Qm K → K ⊆ c.target → Qq
      (fun k => iteratedFDeriv ℝ m ((aa1 k).c7 c.symm))
      (iteratedFDeriv ℝ m (g.c7 c.symm)) atTop K) :
    ∃ e : Qz (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) X ∞,
      p ∈ e.target ∧ ∀ m K, Qm K → K ⊆ e.source → Qq
        (fun k => iteratedFDeriv ℝ m ((aa1 k).c7 e))
        (iteratedFDeriv ℝ m (g.c7 e)) atTop K := by
  obtain ⟨d, hd, hdc⟩ := hc ⟨c p, c.map_source hp⟩
  let e₀ := d.toOpenPartialHomeomorph.restrOpen c.target c.open_target
  let e : Qz (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) X ∞ :=
    { toPartialEquiv := e₀.toPartialEquiv
      open_source := e₀.open_source
      open_target := e₀.open_target
      contMDiffOn_toFun := d.contMDiffOn.mono inter_subset_left
      contMDiffOn_invFun := d.symm.contMDiffOn.mono inter_subset_left }
  have hec : EqOn e c.symm e.source := fun _ hx => (hdc hx.1).symm
  have hcp : c p ∈ e.source := ⟨hd, c.map_source hp⟩
  have hep : e (c p) = p := (hec hcp).trans (c.left_inv hp)
  refine ⟨e, hep ▸ e.map_source hcp, ?_⟩
  intro m K hK hKs
  have heq (h : RiemannianMetric n X) := baA
    e.open_source (pkS h e.open_source hec) m
  exact ((hlim m K hK (hKs.trans inter_subset_right)).congr
    (Eventually.of_forall fun k => (heq (aa1 k)).symm.mono hKs)).congr_right
      ((heq g).symm.mono hKs)
theorem wvl
    [SecondCountableTopology X] [Nonempty X]
    (g : RiemannianMetric n X) (aa1 : ℕ → RiemannianMetric n X)
    (abp : ∀ p : X, ∃ c : Qk X (Qa ℝ (Fin n)),
      p ∈ c.source ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ c.symm c.target ∧
      ∀ m K, Qm K → K ⊆ c.target → Qq
        (fun k => iteratedFDeriv ℝ m ((aa1 k).c7 c.symm))
        (iteratedFDeriv ℝ m (g.c7 c.symm)) atTop K) :
    ∃ e : ℕ → Qz (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) X ∞,
      (∀ x : X, ∃ i, x ∈ (e i).target) ∧
      ∀ i m K, Qm K → K ⊆ (e i).source → Qq
        (fun k => iteratedFDeriv ℝ m ((aa1 k).c7 (e i)))
        (iteratedFDeriv ℝ m (g.c7 (e i))) atTop K := by
  classical
  have hlocal (p : X) :
      ∃ e : Qz (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) X ∞,
        p ∈ e.target ∧ ∀ m K, Qm K → K ⊆ e.source → Qq
          (fun k => iteratedFDeriv ℝ m ((aa1 k).c7 e))
          (iteratedFDeriv ℝ m (g.c7 e)) atTop K := by
    obtain ⟨c, hp, hc, hlim⟩ := abp p
    exact pkT g aa1 p c hp hc hlim
  choose d hd hlim using hlocal
  obtain ⟨index, hindex⟩ := isLindelof_univ.indexed_countable_subcover
    (fun p : X => (d p).target) (fun p => (d p).open_target)
    (fun p _ => mem_iUnion.mpr ⟨p, hd p⟩)
  refine ⟨fun i => d (index i), fun x => ?_, fun i => hlim (index i)⟩
  exact mem_iUnion.mp (hindex (mem_univ x))
theorem wvm
    (g : RiemannianMetric n X) (aa1 : ℕ → RiemannianMetric n X)
    (abp : ∀ p : X, ∃ c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)),
      p ∈ c.source ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ c.symm c.target ∧
      ∀ m K, IsCompact K → K ⊆ c.target → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m ((aa1 k).c7 c.symm))
        (iteratedFDeriv ℝ m (g.c7 c.symm)) atTop K)
    (W : TopologicalSpace.Opens X) :
    let gW := g.atF Subtype.val
      (Poincare.auM (𝓡 n) W)
    let jMz := fun k => (aa1 k).atF Subtype.val
      (Poincare.auM (𝓡 n) W)
    ∀ p : W, ∃ c : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin n)),
      p ∈ c.source ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ c.symm c.target ∧
      ∀ m K, IsCompact K → K ⊆ c.target → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m ((jMz k).c7 c.symm))
        (iteratedFDeriv ℝ m (gW.c7 c.symm)) atTop K := by
  dsimp only
  intro p
  obtain ⟨c₀, hp₀, hc₀, ipp⟩ := abp p
  obtain ⟨d, hpd, hlim⟩ := pkT
    g aa1 p c₀ hp₀ hc₀ ipp
  let e := d.symm.toOpenPartialHomeomorph
  let c := e.subtypeRestr ⟨p⟩
  have hct : c.target ⊆ e.target := e.subtypeRestr_target_subset ⟨p⟩
  have hce : EqOn (Subtype.val ∘ c.symm) d c.target := by
    intro x hx
    exact e.subtypeRestr_symm_apply ⟨p⟩ hx
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c c.source := by
    intro x hx
    exact (((d.symm.contMDiffOn).contMDiffAt (d.open_target.mem_nhds hx.2)).comp x
      (contMDiff_subtype_val.contMDiffAt)).contMDiffWithinAt
  have hci : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff W c.symm c.target x).mp
    exact ((d.contMDiffOn.mono hct).congr hce) x hx
  let dc : PartialDiffeomorph (𝓡 n) (𝓡 n) W (EuclideanSpace ℝ (Fin n)) ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := hcs
      contMDiffOn_invFun := hci }
  have hcoeff (h : RiemannianMetric n X) : EqOn
      ((h.atF Subtype.val
        (Poincare.auM (𝓡 n) W)).c7 c.symm)
      (h.c7 d) c.target := by
    intro x hx
    rw [RiemannianMetric.jMA h _ Subtype.val
      contMDiff_subtype_val (fun _ _ _ => rfl) c.symm
        (hci.contMDiffAt (c.open_target.mem_nhds hx))]
    exact pkS h c.open_target hce hx
  refine ⟨c, ?_, fun x => ⟨dc.symm, x.property, fun _ _ => rfl⟩, ?_⟩
  · rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hpd
  · intro m K hK hKt
    have heq (h : RiemannianMetric n X) :=
      baA c.open_target (hcoeff h) m
    exact ((hlim m K hK (hKt.trans hct)).congr
      (Eventually.of_forall fun k => (heq (aa1 k)).symm.mono hKt)).congr_right
        ((heq g).symm.mono hKt)
theorem wvn
    [SecondCountableTopology X] [Nonempty X]
    {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n X) (aa1 : ℕ → RiemannianMetric n X)
    (gM : ℕ → RiemannianMetric n M) (A : ℕ → X → M) (q : ℕ → M)
    (hA : ∀ᶠ k in atTop, Qj (𝓡 n) (𝓡 n) ∞ (A k))
    (d7 : ∀ᶠ k in atTop, ∀ x v w,
      (aa1 k).inner x v w = (gM k).inner (A k x)
        (mfderiv (𝓡 n) (𝓡 n) (A k) x v) (mfderiv (𝓡 n) (𝓡 n) (A k) x w))
    (abp : ∀ p : X, ∃ c : Qk X (Qa ℝ (Fin n)),
      p ∈ c.source ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ c.symm c.target ∧
      ∀ m K, Qm K → K ⊆ c.target → Qq
        (fun k => iteratedFDeriv ℝ m ((aa1 k).c7 c.symm))
        (iteratedFDeriv ℝ m (g.c7 c.symm)) atTop K)
    (Φ : ℕ → Qz (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {r s R : ℝ} (hrs : r < s) (hsR : s < R)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 R)
    (htarget : ∀ k, (Φ k).target = (gM k).ball (q k) R)
    (ads : ∀ k x, x ∈ Metric.ball 0 R →
      (gM k).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    (lU : ∀ᶠ k in atTop, ∀ x : X, A k x ∈ (gM k).ball (q k) r)
    (a7x : ∀ m K, Qm K → K ⊆ Metric.ball (0 : Qa ℝ (Fin n)) s →
      Qq
        (fun k => iteratedFDeriv ℝ m ((gM k).c7 (Φ k)))
        (iteratedFDeriv ℝ m (fun _ : Qa ℝ (Fin n) => innerSL ℝ)) atTop K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ F : X → Qa ℝ (Fin n),
      Qj (𝓡 n) (𝓡 n) ∞ F ∧
      (∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) F x)) ∧
      (∀ x, ∀ v w : Qb (𝓡 n) x,
        inner ℝ (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w) =
          g.inner x v w) ∧
      (∀ x, F x ∈ Metric.closedBall 0 r) ∧
      ∀ x, Tendsto (fun k => (Φ (σ k)).symm (A (σ k) x)) atTop (𝓝 (F x)) := by
  classical
  obtain ⟨e, hcover, hlim⟩ := wvl g aa1 abp
  have fGS (i : ℕ) : ∀ᶠ k in atTop,
      Qi (𝓡 n) (𝓡 n) ∞ (A k ∘ e i) (e i).source ∧
      ∀ x ∈ (e i).source, (A k ∘ e i) x ∈ (gM k).ball (q k) r := by
    filter_upwards [hA, lU] with k hkA hki
    exact ⟨hkA.comp_contMDiffOn (e i).contMDiffOn, fun x _ => hki (e i x)⟩
  have a0q (i m : ℕ) (K : Set (Qa ℝ (Fin n))) (hK : Qm K)
      (hKs : K ⊆ (e i).source) : Qq
      (fun k => iteratedFDeriv ℝ m ((gM k).c7 (A k ∘ e i)))
      (iteratedFDeriv ℝ m (g.c7 (e i))) atTop K := by
    apply (hlim i m K hK hKs).congr
    filter_upwards [hA, d7] with k hkA hkm
    apply (baA (e i).open_source ?_ m).mono hKs
    intro x hx
    exact RiemannianMetric.jMA (gM k) (aa1 k) (A k)
      hkA hkm (e i) ((e i).contMDiffOn.contMDiffAt ((e i).open_source.mem_nhds hx))
  obtain ⟨σ, hσ, f, hf, bFy, aO6, wvo, _, wvp⟩ :=
    wvq gM q Φ hrs hsR hsource htarget ads
      (fun i => (e i).open_source) (fun i k => A k ∘ e i) fGS
      (fun i => g.c7 (e i))
      (fun i x hx => (g.aii
        ((e i).contMDiffOn.contMDiffAt ((e i).open_source.mem_nhds hx))).contDiffWithinAt)
      (fun i x hx v hv => g.pos (e i x) _ (by
        intro hz
        apply hv
        apply (((e i).isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ hx).mfderivToContinuousLinearEquiv
          (by simp)).injective
        change mfderiv (𝓡 n) (𝓡 n) (e i) x v = mfderiv (𝓡 n) (𝓡 n) (e i) x 0
        rw [map_zero]
        convert! hz using 1))
      a0q a7x
  obtain ⟨F, hF, hFi, hFm, cbN⟩ :=
    wvr g e hcover f hf
      (fun i j x y hx hy hxy => wvp i j x y hx hy
        (Eventually.of_forall fun k => congrArg (A k) hxy)) wvo
  refine ⟨σ, hσ, F, hF, hFi, hFm, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hcover x
    have hright : e i ((e i).symm x) = x := (e i).right_inv hi
    have hh := cbN i ((e i).symm x) ((e i).map_target hi)
    rw [hright] at hh
    rw [hh]
    exact bFy i ((e i).map_target hi)
  · intro x
    obtain ⟨i, hi⟩ := hcover x
    have hx := (e i).map_target hi
    have ht := (aF4.ckD
      (e i).open_source (aO6 i 0)).tendsto_at hx
    have hright : e i ((e i).symm x) = x := (e i).right_inv hi
    have hh := cbN i ((e i).symm x) hx
    rw [hright] at hh
    change Tendsto (fun k => (Φ (σ k)).symm (A (σ k) (e i ((e i).symm x))))
      atTop (𝓝 (f i ((e i).symm x))) at ht
    rw [hright] at ht
    rwa [hh]
end Poincare.air.alU
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace PoincareMT.RiemannianMetric
theorem ipt
    {n : ℕ} {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, T3Space (M k)]
    [∀ k, PreconnectedSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)] [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    (g : ∀ k, RiemannianMetric n (M k)) (q : ∀ k, ℕ → M k)
    (Φ : ∀ k, ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) (M k) ∞)
    {S r : ℝ} (hr : 0 < r) (hrS : 3 * r ≤ S)
    (hsource : ∀ k j, (Φ k j).source = Metric.ball 0 S)
    (htarget : ∀ k j, (Φ k j).target = (g k).ball (q k j) S)
    (ads : ∀ k j x, x ∈ Metric.ball 0 S →
      (g k).edist (q k j) (Φ k j x) = ENNReal.ofReal ‖x‖)
    (aBS : ∀ k j, ∀ x ∈ Metric.ball 0 (3 * r), ∀ v,
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (g k).c7 (Φ k j) x v v ∧
      (g k).c7 (Φ k j) x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) :
    letI : ∀ k, MetricSpace (M k) := fun k => (g k).toMetricSpace
    let U := fun _ : ℕ => Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
    let hU : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_ball
    letI : ∀ i, Nonempty (Piece U i) := fun _ => ⟨⟨0, Metric.mem_ball_self hr⟩⟩
    let e : ∀ k i, Piece U i → M k := fun k i x => Φ k i x
    (∀ k i, LipschitzWith (3 / 2 : ℝ≥0) (e k i)) ∧
      (∀ k i x y, (1 / 2 : ℝ) * dist x y ≤ dist (e k i x) (e k i y)) ∧
      (∀ k i, Topology.IsOpenEmbedding (e k i)) ∧
      (∀ k (p : M k) s, IsPreconnected (Metric.ball p s)) ∧
      (letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
        fun i => letI : Nonempty (U i) := ⟨⟨0, Metric.mem_ball_self hr⟩⟩
          (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
        ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i)) := by
  let : ∀ k, MetricSpace (M k) := fun k => (g k).toMetricSpace
  let U := fun _ : ℕ => Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
  let hU : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_ball
  let : ∀ i, Nonempty (Piece U i) := fun _ => ⟨⟨0, Metric.mem_ball_self hr⟩⟩
  let e : ∀ k i, Piece U i → M k := fun k i x => Φ k i x
  have hs (k i : ℕ) : U i ⊆ (Φ k i).source := by
    rw [hsource]
    exact Metric.ball_subset_ball (by linarith)
  have hdist (k i : ℕ) (x y : Piece U i) :
      (1 / 2 : ℝ) * dist x y ≤ dist (e k i x) (e k i y) ∧
        dist (e k i x) (e k i y) ≤ (3 / 2 : ℝ) * dist x y := by
    have hh := (g k).toReal_edist_bounds_of_normal_pullback_bounds (q k i) (Φ k i)
      hr hrS (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 9 / 4)
      (hsource k i) (htarget k i) (ads k i) (aBS k i) x.property y.property
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [Real.sqrt_div, h4, h9] at hh
    exact hh
  refine ⟨?_, fun k i x y => (hdist k i x y).1, ?_, ?_, ?_⟩
  · intro k i
    exact LipschitzWith.of_dist_le_mul (fun x y => by simpa using (hdist k i x y).2)
  · intro k i
    exact (Φ k i).toOpenPartialHomeomorph.isOpenEmbedding_restrict.comp
      (Topology.IsOpenEmbedding.inclusion (hs k i) ((hU i).preimage continuous_subtype_val))
  · intro k p s
    rw [(g k).toMetricSpace_ball]
    exact (g k).isPreconnected_ball p s
  · intro k i
    let : Nonempty (U i) := ⟨⟨0, Metric.mem_ball_self hr⟩⟩
    exact jMG (Φ k i) (U i) (hU i) (hs k i)
theorem wws
    {n : ℕ} {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)] [∀ k, T3Space (M k)]
    [∀ k, PreconnectedSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)] [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    (g : ∀ k, RiemannianMetric n (M k)) (q : ∀ k, ℕ → M k)
    (Φ : ∀ k, ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) (M k) ∞)
    (h : ℕ → RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    {S r : ℝ} (hr : 0 < r) (hrS : 3 * r ≤ S)
    (hsource : ∀ k j, (Φ k j).source = Metric.ball 0 S)
    (htarget : ∀ k j, (Φ k j).target = (g k).ball (q k j) S)
    (ads : ∀ k j x, x ∈ Metric.ball 0 S →
      (g k).edist (q k j) (Φ k j x) = ENNReal.ofReal ‖x‖)
    (aBS : ∀ k j, ∀ x ∈ Metric.ball 0 (3 * r), ∀ v,
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (g k).c7 (Φ k j) x v v ∧
      (g k).c7 (Φ k j) x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2)
    (qO : ∀ j m C, IsCompact C → C ⊆ Metric.ball 0 r → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((g k).c7 (Φ k j)))
      (iteratedFDeriv ℝ m (h j).jd) atTop C) :
    letI : ∀ k, MetricSpace (M k) := fun k => (g k).toMetricSpace
    let U := fun _ : ℕ => Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
    let hU : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_ball
    letI : ∀ i, Nonempty (Piece U i) := fun _ => ⟨⟨0, Metric.mem_ball_self hr⟩⟩
    let e : ∀ k i, Piece U i → M k := fun k i x => Φ k i x
    let ad5 := ipt g q Φ hr hrS hsource htarget ads aBS
    ∀ (d : ∀ i j, C(Piece U i × Piece U j, ℝ))
      (hd : ∀ i j, TendstoLocallyUniformly
        (fun k (z : Piece U i × Piece U j) => dist (e k i z.1) (e k j z.2)) (d i j) atTop),
    letI : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
    let O := adN.a7W
      (fun i j x y => (hd i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y)))
      (fun _ => 3 / 2) ad5.1 (fun _ => 1 / 2) (fun _ => by norm_num)
      ad5.2.1 ad5.2.2.1 ad5.2.2.2.1
    letI := atE U hU O
    ∀ (i₀ : ℕ) (C₀ : Set (Piece U i₀)), IsCompact C₀ →
      ∀ K : Set (Quotient O.setoid), IsCompact K →
        ∃ V : Set (Quotient O.setoid), IsOpen V ∧ IsCompact (closure V) ∧
          K ∪ O.include i₀ '' C₀ ⊆ V ∧
        ∃ F : ∀ k, Quotient O.setoid → M k,
          adN.bv5 U hU O e F V ∧
          ∀ᶠ k in atTop, Topology.IsOpenEmbedding (fun x : V => F k x) ∧
            IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (F k) V ∧
            ∀ y ∈ C₀, F k (O.include i₀ y) = e k i₀ y := by
  let : ∀ k, MetricSpace (M k) := fun k => (g k).toMetricSpace
  let U := fun _ : ℕ => Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
  let hU : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_ball
  let : ∀ i, Nonempty (Piece U i) := fun _ => ⟨⟨0, Metric.mem_ball_self hr⟩⟩
  let e : ∀ k i, Piece U i → M k := fun k i x => Φ k i x
  have ad5 := ipt g q Φ hr hrS hsource htarget ads aBS
  dsimp only
  intro d hd
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  let hp := fun i j x y => (hd i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := adN.a7W hp (fun _ => 3 / 2) ad5.1
    (fun _ => 1 / 2) (fun _ => by norm_num) ad5.2.1 ad5.2.2.1 ad5.2.2.2.1
  let := atE U hU O
  intro i₀ C₀ hC₀ K hK
  have adx := pk8 g q Φ h
    hr hrS hsource htarget ads aBS qO d hp
  exact adN.pk9 U hU hd
    (fun _ => 3 / 2) ad5.1 (fun _ => 1 / 2) (fun _ => by norm_num)
    ad5.2.1 ad5.2.2.1 ad5.2.2.2.1 ad5.2.2.2.2 adx i₀ hC₀ K hK
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
private theorem vTY {n : Nat}
    (l : Qa ℝ (Fin n) →L[ℝ] ℝ) :
    l = ∑ i : Fin n,
      (l (EuclideanSpace.single i 1)) • EuclideanSpace.proj i := by
  classical
  let b := PiLp.basisFun 2 ℝ (Fin n)
  have hv (v : Qa ℝ (Fin n)) :
      v = ∑ i : Fin n, v i • EuclideanSpace.single i 1 := by
    calc
      v = ∑ i : Fin n, (b.repr v) i • b i := (b.sum_repr v).symm
      _ = ∑ i : Fin n, v i • EuclideanSpace.single i 1 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [b, PiLp.basisFun_repr, PiLp.basisFun_apply]
  apply ContinuousLinearMap.ext
  intro v
  calc
    l v = l (∑ i : Fin n, v i • EuclideanSpace.single i 1) := congrArg l (hv v)
    _ = (∑ i : Fin n,
      (l (EuclideanSpace.single i 1)) • EuclideanSpace.proj i) v := by
      simp only [map_sum, map_smul]
      simp [EuclideanSpace.proj, mul_comm]
private theorem vTZ {n : Nat}
    {G : Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ}
    (hG : G.IsInvertible) (v : Qa ℝ (Fin n)) :
    G.inverse (∑ i : Fin n,
      (G v (EuclideanSpace.single i 1)) • EuclideanSpace.proj i) = v := by
  have hc := vTY (G v)
  rw [← hc]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    congrArg (fun L : Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) => L v) hG.inverse_comp_self
private theorem o5v {n : Nat}
    {G : Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ}
    (hG : G.IsInvertible) (dv : Qa ℝ (Fin n))
    (p : Fin n -> ℝ)
    (hp : ∀ i : Fin n, G dv (EuclideanSpace.single i 1) = p i) :
    dv = G.inverse (∑ i : Fin n, p i • EuclideanSpace.proj i) := by
  calc
    dv = G.inverse (∑ i : Fin n,
        (G dv (EuclideanSpace.single i 1)) • EuclideanSpace.proj i) :=
      (vTZ hG dv).symm
    _ = G.inverse (∑ i : Fin n, p i • EuclideanSpace.proj i) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [hp i]
private theorem vT0 {n dA : ℕ}
    (qA : (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) ≃L[ℝ]
      Qa ℝ (Fin dA))
    (T : Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    (α : Fin dA) :
    qA T α = ∑ l : Fin n, ∑ j : Fin n, ∑ i : Fin n,
      (qA ((EuclideanSpace.proj j).smulRight
        ((EuclideanSpace.proj i).smulRight (EuclideanSpace.single l 1))) α) *
        (T (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) l := by
  classical
  let B : Fin n → Fin n → Fin n →
      Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    fun l j i => (EuclideanSpace.proj j).smulRight
      ((EuclideanSpace.proj i).smulRight (EuclideanSpace.single l 1))
  have hvec (u : Qa ℝ (Fin n)) :
      u = ∑ j : Fin n, u j • EuclideanSpace.single j 1 := by
    let b := PiLp.basisFun 2 ℝ (Fin n)
    calc
      u = ∑ j : Fin n, (b.repr u) j • b j := (b.sum_repr u).symm
      _ = ∑ j : Fin n, u j • EuclideanSpace.single j 1 := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [b, PiLp.basisFun_repr, PiLp.basisFun_apply]
  have hT : T = ∑ l : Fin n, ∑ j : Fin n, ∑ i : Fin n,
      (T (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) l • B l j i := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    ext l
    rw [hvec u, hvec v]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp [B, EuclideanSpace.single, Pi.single_apply, Finset.smul_sum,
      Finset.sum_smul, Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm]
  rw [hT, map_sum]
  simp only [map_sum, map_smul]
  simp [B, EuclideanSpace.single, Pi.single_apply, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
private theorem vT1
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (f : M → ℝ) (a : M) {z : Qa ℝ (Fin n)}
    (hz : z ∈ (chartAt (Qa ℝ (Fin n)) a).target)
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) f
      ((chartAt (Qa ℝ (Fin n)) a).symm z))
    (v : Qa ℝ (Fin n)) :
    fderiv ℝ (fun q => f ((chartAt (Qa ℝ (Fin n)) a).symm q)) z v =
      mvfderiv (𝓡 n) f ((chartAt (Qa ℝ (Fin n)) a).symm z)
        ((trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) a).symmL
          ℝ ((chartAt (Qa ℝ (Fin n)) a).symm z) v) := by
  let V := Qa ℝ (Fin n)
  let c := chartAt V a
  let e := trivializationAt V (Qb (𝓡 n)) a
  let x := c.symm z
  have hx : x ∈ c.source := c.map_target hz
  have hcx : c x = z := c.right_inv hz
  have hc : Qg 𝓘(ℝ, V) (𝓡 n) c.symm z :=
    ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := a)).contMDiffAt
      (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have he : e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm z := by
    have h := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := a) hx
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, Set.range_id,
      mfderivWithin_univ] at h
    change e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm (c x) at h
    rw [hcx] at h
    exact h
  rw [← mfderiv_eq_fderiv]
  change mvfderiv 𝓘(ℝ, V) (f ∘ c.symm) z v = mvfderiv (𝓡 n) f x (e.symmL ℝ x v)
  rw [mvfderiv_comp_apply z hf hc v, ← he]
  rfl
private theorem vT2
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (f : M → ℝ) (x : M)
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (v : Qb (𝓡 n) x) :
    fderiv ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z))
        ((extChartAt (𝓡 n) x) x) v = mvfderiv (𝓡 n) f x v := by
  let c := extChartAt (𝓡 n) x
  have hc : c.symm (c x) = x := c.left_inv (mem_extChartAt_source x)
  have hcs : Qg 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n)
      c.symm (c x) :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) x).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target x))).mdifferentiableAt
        (by simp)
  have hid : mfderiv 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) c.symm (c x) =
      ContinuousLinearMap.id ℝ (Qb (𝓡 n) (c x)) := by
    simpa only [(𝓡 n).range_eq_univ, mfderivWithin_univ] using
      (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
  have hdf : fderiv ℝ (fun z => f (c.symm z)) (c x) = mvfderiv (𝓡 n) f x := by
    rw [← mfderiv_eq_fderiv]
    change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f ∘ c.symm) (c x) = _
    have hf' : Qg (𝓡 n) 𝓘(ℝ, ℝ) f (c.symm (c x)) := by
      simpa only [hc] using hf
    rw [mvfderiv_comp (c x) hf' hcs, hid]
    change mvfderiv (𝓡 n) f (c.symm (c x)) = mvfderiv (𝓡 n) f x
    rw [hc]
  exact congrArg (fun L => L v) hdf
private theorem o5w
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    {U : Set M} (hU : IsOpen U)
    (Y Z : (y : M) → Qb (𝓡 n) y)
    (hY : Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => (F.connection t).e4 y (Y y) (Z y)) x := by
  let c := extChartAt (𝓡 n) x
  have hcx : c.symm (c x) = x := c.left_inv (mem_extChartAt_source x)
  have euI : c x ∈ c.target := mem_extChartAt_target x
  have hc : Ql 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) ∞ c.symm (c x) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).contMDiffAt
      (extChartAt_target_mem_nhds' euI)
  have hn : interior J ×ˢ (c.target ∩ c.symm ⁻¹' U) ∈ 𝓝 (t, c x) :=
    prod_mem_nhds (isOpen_interior.mem_nhds ht)
      (Filter.inter_mem (extChartAt_target_mem_nhds' euI)
        (hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa only [hcx] using hx))))
  have hh := (lzM F hU Y Z hY hZ x).contDiffAt hn
  have hs := hh.comp (c x) (contDiffAt_const.prodMk contDiffAt_id)
  rw [contMDiffAt_iff_source]
  simpa only [(𝓡 n).range_eq_univ, contMDiffWithinAt_univ, Function.comp_def, c] using
    hs.contMDiffAt
theorem vNO
    {n dH dA dS : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] :
    let V := EuclideanSpace ℝ (Fin n)
    letI : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
    letI : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
    letI : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := inferInstance
    letI : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
    let FH := V →L[ℝ] V →L[ℝ] ℝ
    let FA := V →L[ℝ] V →L[ℝ] V
    let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
    let BH := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] ℝ
    let BA := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
    let BS := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ]
      TangentSpace (𝓡 n) x
    ∀ (qH : FH ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
      (qA : FA ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
      (qS : FS ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
      (s : Finset M) (Q : M → Set V),
      (∀ a ∈ s, IsCompact (Q a) ∧ Q a ⊆ (chartAt V a).target) →
      ∀ (J J' : Set ℝ) (F : bY n M J) (F' : bY n M J'),
        F.metric 0 = F'.metric 0 →
        ∀ (R R' : (t : ℝ) → (x : M) → BS x),
          (∀ t x u v w, R t x u v w =
            (F.connection t).curvature x u v w) →
          (∀ t x u v w, R' t x u v w =
            (F'.connection t).curvature x u v w) →
          ∀ (K : Set ℝ), IsCompact K → K ⊆ J ∩ J' →
            let c := chartAt V
            let eH := trivializationAt FH BH
            let eA := trivializationAt FA BA
            let eS := trivializationAt FS BS
            let H : (t : ℝ) → (x : M) → BH x :=
              fun t x => (F.metric t).inner x - (F'.metric t).inner x
            let A : (t : ℝ) → (x : M) → BA x := fun t x =>
              CovariantDerivative.difference
                (F.connection t).connection (F'.connection t).connection x
            let S : (t : ℝ) → (x : M) → BS x := fun t x => R t x - R' t x
            let fH : M → Fin dH → ℝ × V → ℝ := fun a i p =>
              qH ((eH a) (TotalSpace.mk' FH
                ((c a).symm p.2) (H p.1 ((c a).symm p.2)))).2 i
            let fA : M → Fin dA → ℝ × V → ℝ := fun a i p =>
              qA ((eA a) (TotalSpace.mk' FA
                ((c a).symm p.2) (A p.1 ((c a).symm p.2)))).2 i
            let fS : M → Fin dS → ℝ × V → ℝ := fun a i p =>
              qS ((eS a) (TotalSpace.mk' FS
                ((c a).symm p.2) (S p.1 ((c a).symm p.2)))).2 i
            let density : M → ℝ × V → ℝ := fun a p =>
              (∑ i : Fin dH, (fH a i p) ^ 2) +
                (∑ i : Fin dA, (fA a i p) ^ 2) +
                (∑ i : Fin dS, (fS a i p) ^ 2)
            let gradient : M → ℝ → V → ℝ := fun a t z =>
              ∑ i : Fin dS, ∑ j : Fin n,
                (fderiv ℝ (fun y => fS a i (t, y)) z
                  (EuclideanSpace.single j 1)) ^ 2
            ∃ C : ℝ, 0 ≤ C ∧
              ∀ ε : ℝ, 0 < ε →
                ∀ t ∈ interior K, ∀ a ∈ s, ∀ z ∈ Q a,
                  (∑ i : Fin dA, 2 * fA a i (t, z) *
                    fderiv ℝ (fA a i) (t, z) (1, 0)) ≤
                      ε * gradient a t z + (C / ε + C) * density a (t, z) := by
  let V := EuclideanSpace ℝ (Fin n)
  let : NormedAddCommGroup (V →L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
  let FH := V →L[ℝ] V →L[ℝ] ℝ
  let FA := V →L[ℝ] V →L[ℝ] V
  let FS := V →L[ℝ] V →L[ℝ] V →L[ℝ] V
  let BH := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x →L[ℝ] ℝ
  let BA := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
  let BS := fun x : M => TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x
  let : NormedAddCommGroup FH := inferInstance
  let : NormedSpace ℝ FH := inferInstance
  let : NormedAddCommGroup FA := inferInstance
  let : NormedSpace ℝ FA := inferInstance
  let : NormedAddCommGroup FS := inferInstance
  let : NormedSpace ℝ FS := inferInstance
  let : ∀ x, AddCommGroup (BH x) := inferInstance
  let : ∀ x, Module ℝ (BH x) := inferInstance
  let : ∀ x, AddCommGroup (BA x) := inferInstance
  let : ∀ x, Module ℝ (BA x) := inferInstance
  let : ∀ x, AddCommGroup (BS x) := inferInstance
  let : ∀ x, Module ℝ (BS x) := inferInstance
  classical
  dsimp only
  intro qH qA qS s Q hQ J J' F F' oC R R' hR hR' K hK hKsub
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let c := chartAt V (M := M)
  let eH := trivializationAt FH BH
  let eA := trivializationAt FA BA
  let eS := trivializationAt FS BS
  let H : (t : ℝ) → (x : M) → BH x :=
    fun t x => (F.metric t).inner x - (F'.metric t).inner x
  let A : (t : ℝ) → (x : M) → BA x := fun t x =>
    CovariantDerivative.difference (F.connection t).connection (F'.connection t).connection x
  let S : (t : ℝ) → (x : M) → BS x := fun t x => R t x - R' t x
  let fH : M → Fin dH → ℝ × V → ℝ := fun a i p =>
    qH ((eH a) (TotalSpace.mk' FH ((c a).symm p.2) (H p.1 ((c a).symm p.2)))).2 i
  let fA : M → Fin dA → ℝ × V → ℝ := fun a i p =>
    qA ((eA a) (TotalSpace.mk' FA ((c a).symm p.2) (A p.1 ((c a).symm p.2)))).2 i
  let fS : M → Fin dS → ℝ × V → ℝ := fun a i p =>
    qS ((eS a) (TotalSpace.mk' FS ((c a).symm p.2) (S p.1 ((c a).symm p.2)))).2 i
  let τ : FS →L[ℝ] FH := ∑ k : Fin n,
    (ContinuousLinearMap.compL ℝ V (V →L[ℝ] V) (V →L[ℝ] ℝ)
      (ContinuousLinearMap.compL ℝ V V ℝ (EuclideanSpace.proj k))).comp
      (ContinuousLinearMap.apply ℝ (V →L[ℝ] V →L[ℝ] V)
        (EuclideanSpace.single k 1))
  have hτ (T : FS) (u v : V) :
      τ T u v = ∑ k : Fin n, (T (EuclideanSpace.single k 1) u v) k := by
    simp [τ]
    apply Finset.sum_congr rfl
    intro k hk
    rfl
  obtain ⟨R₀, hR₀, b6h⟩ :=
    cRZ F.smooth F.connection
  obtain ⟨R₁, hR₁, bXj⟩ :=
    cRZ F'.smooth F'.connection
  have bSl : R₀ = R := by
    funext t x
    ext u v w
    exact (hR₀ t x u v w).trans (hR t x u v w).symm
  have dCQ : R₁ = R' := by
    funext t x
    ext u v w
    exact (hR₁ t x u v w).trans (hR' t x u v w).symm
  rw [bSl] at b6h
  rw [dCQ] at bXj
  have hF := F.smooth.mono (Set.prod_mono
    (show J ∩ J' ⊆ J from Set.inter_subset_left) subset_rfl)
  have hF' := F'.smooth.mono (Set.prod_mono
    (show J ∩ J' ⊆ J' from Set.inter_subset_right) subset_rfl)
  have eRg := fQZ hF hF' F.connection F'.connection
  have aM6 (a : M) : (c a).source ⊆ (eA a).baseSet := by
    simp only [c, eA, V, FA, BA, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    intro x hx
    exact ⟨hx, hx, hx⟩
  have vT3 (a : M) : ContDiffOn ℝ ∞
      (fun p : ℝ × V => qA ((eA a) (TotalSpace.mk' FA ((c a).symm p.2)
        (A p.1 ((c a).symm p.2)))).2) ((J ∩ J') ×ˢ (c a).target) :=
    bvS (E := BA) qA A eRg a (aM6 a)
  have bfD (a : M) : (c a).source ⊆ (eH a).baseSet := by
    simp only [c, eH, V, FH, BH, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    intro x hx
    exact ⟨hx, hx, mem_univ x⟩
  have btG (a : M) : (c a).source ⊆ (eS a).baseSet := by
    simp only [c, eS, V, FS, BS, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    intro x hx
    exact ⟨hx, hx, hx, hx⟩
  have gAT (a : M) : ContDiffOn ℝ ∞
      (fun p : ℝ × V => qH ((eH a) (TotalSpace.mk' FH ((c a).symm p.2)
        (H p.1 ((c a).symm p.2)))).2) ((J ∩ J') ×ˢ (c a).target) := by
    have h₁ := (bvS (E := BH) qH
      (fun t x => (F.metric t).inner x) F.smooth a (bfD a)).mono
      (t := (J ∩ J') ×ˢ (c a).target)
      (Set.prod_mono (show J ∩ J' ⊆ J from Set.inter_subset_left) subset_rfl)
    have h₂ := (bvS (E := BH) qH
      (fun t x => (F'.metric t).inner x) F'.smooth a (bfD a)).mono
      (t := (J ∩ J') ×ˢ (c a).target)
      (Set.prod_mono (show J ∩ J' ⊆ J' from Set.inter_subset_right) subset_rfl)
    apply (h₁.sub h₂).congr
    intro p hp
    have hx := (bfD a) ((c a).map_target hp.2)
    change qH ((eH a) (TotalSpace.mk' FH _ (_ - _))).2 = _
    rw [← Trivialization.linearEquivAt_apply (R := ℝ) (eH a) _ hx,
      map_sub, map_sub]
    rfl
  have etA (a : M) : ContDiffOn ℝ ∞
      (fun p : ℝ × V => qS ((eS a) (TotalSpace.mk' FS ((c a).symm p.2)
        (S p.1 ((c a).symm p.2)))).2) ((J ∩ J') ×ˢ (c a).target) := by
    have h₁ := (bvS (E := BS) qS R b6h a
      (btG a)).mono (t := (J ∩ J') ×ˢ (c a).target)
      (Set.prod_mono (show J ∩ J' ⊆ J from Set.inter_subset_left) subset_rfl)
    have h₂ := (bvS (E := BS) qS R' bXj a
      (btG a)).mono (t := (J ∩ J') ×ˢ (c a).target)
      (Set.prod_mono (show J ∩ J' ⊆ J' from Set.inter_subset_right) subset_rfl)
    apply (h₁.sub h₂).congr
    intro p hp
    have hx := (btG a) ((c a).map_target hp.2)
    change qS ((eS a) (TotalSpace.mk' FS _ (_ - _))).2 = _
    rw [← Trivialization.linearEquivAt_apply (R := ℝ) (eS a) _ hx,
      map_sub, map_sub]
    rfl
  let eT := trivializationAt V (TangentSpace (𝓡 n) : M → Type _)
  let frame := fun (a : M) (i : Fin n) (y : M) =>
    (eT a).symmL ℝ y (EuclideanSpace.single i 1)
  let jHT := fun (g : ℝ → RiemannianMetric n M) (a : M) (p : ℝ × V) =>
    ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
      a ((c a).symm p.2) a ((c a).symm p.2) ((g p.1).inner ((c a).symm p.2))
  let gamma := fun (a : M) (p : ℝ × V) (i j : Fin n) =>
    (eT a).continuousLinearMapAt ℝ ((c a).symm p.2)
      ((F.connection p.1).connection (frame a j) ((c a).symm p.2)
        (frame a i ((c a).symm p.2)))
  let gamma' := fun (a : M) (p : ℝ × V) (i j : Fin n) =>
    (eT a).continuousLinearMapAt ℝ ((c a).symm p.2)
      ((F'.connection p.1).connection (frame a j) ((c a).symm p.2)
        (frame a i ((c a).symm p.2)))
  let dSC := fun (a : M) (p : ℝ × V) =>
    τ (((eS a) (TotalSpace.mk' FS ((c a).symm p.2)
      (R' p.1 ((c a).symm p.2)))).2)
  have hframe (a : M) (i : Fin n) : ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (frame a i)) (eT a).baseSet := by
    rw [(eT a).contMDiffOn_section_baseSet_iff (IB := 𝓡 n) (n := ∞)]
    refine (contMDiffOn_const (c := EuclideanSpace.single i 1)).congr ?_
    intro y hy
    simpa [frame, Trivialization.symmL_apply _ hy] using
      congrArg Prod.snd ((eT a).apply_mk_symm hy (EuclideanSpace.single i 1))
  have ikl (a : M) (ha : a ∈ s) : ContinuousOn
      (fun p : ℝ × V => (p.1, (c a).symm p.2)) (K ×ˢ Q a) := by
    apply continuousOn_fst.prodMk
    exact (c a).continuousOn_symm.comp continuousOn_snd
      (fun p hp => (hQ a ha).2 hp.2)
  have euw (a : M) {z : V} (hz : z ∈ (c a).target) :
      (c a).symm z ∈ (eT a).baseSet := by
    simpa only [eT, c, V, TangentBundle.trivializationAt_baseSet] using
      (c a).map_target hz
  have hginv (g : ℝ → RiemannianMetric n M)
      (hg : RiemannianMetric.ahF g (J ∩ J')) (a : M) (ha : a ∈ s) :
      ContinuousOn (fun p => (jHT g a p).inverse) (K ×ˢ Q a) := by
    have vT4 := (bI5 hg a).2.2
    exact vT4.continuousOn.comp (ikl a ha) (fun p hp =>
      ⟨hKsub hp.1, euw a ((hQ a ha).2 hp.2)⟩)
  have kN (g : ℝ → RiemannianMetric n M)
      (D : (t : ℝ) → aO (g t))
      (hg : RiemannianMetric.ahF g (J ∩ J'))
      (a : M) (ha : a ∈ s) (i j : Fin n) :
      ContinuousOn (fun p : ℝ × V =>
        (eT a).continuousLinearMapAt ℝ ((c a).symm p.2)
          ((D p.1).connection (frame a j) ((c a).symm p.2)
            (frame a i ((c a).symm p.2)))) (K ×ˢ Q a) := by
    have hs := contMDiffOn_connection_family_apply hg D (eT a).open_baseSet
      (frame a j) (frame a i) (hframe a j) (hframe a i)
    have hmaps : MapsTo (fun p : ℝ × M => TotalSpace.mk' V p.2
        ((D p.1).connection (frame a j) p.2 (frame a i p.2)))
        ((J ∩ J') ×ˢ (eT a).baseSet) (eT a).source := by
      intro p hp
      exact ((eT a).mem_source).mpr hp.2
    have hc := ((eT a).contMDiffOn_iff hmaps).mp hs
    apply (hc.2.continuousOn.comp (ikl a ha) (fun p hp =>
      ⟨hKsub hp.1, euw a ((hQ a ha).2 hp.2)⟩)).congr
    intro p hp
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ (eT a)
      (euw a ((hQ a ha).2 hp.2)) _
  have o5x (a : M) : ContDiffOn ℝ ∞ (dSC a)
      (J' ×ˢ (c a).target) := by
    have hh := bvS (E := BS) qS R' bXj a
      (btG a)
    have baO := qS.symm.contDiff.comp_contDiffOn hh
    have vT5 : ContDiffOn ℝ ∞
        (fun p : ℝ × V => ((eS a) (TotalSpace.mk' FS ((c a).symm p.2)
          (R' p.1 ((c a).symm p.2)))).2) (J' ×ˢ (c a).target) := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using baO
    exact τ.contDiff.comp_contDiffOn vT5
  have hpartial (a : M) (j k i : Fin n) : ContinuousOn
      (fun p : ℝ × V => fderiv ℝ (fun z => dSC a (p.1, z)
          (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) p.2
        (EuclideanSpace.single i 1)) (J' ×ˢ (c a).target) := by
    let r : ℝ × V → ℝ := fun p => dSC a p
      (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
    have hr : ContDiffOn ℝ ∞ r (J' ×ˢ (c a).target) :=
      ((o5x a).clm_apply contDiffOn_const).clm_apply contDiffOn_const
    have hw : ContDiffOn ℝ ∞ (fun p : ℝ × V =>
        fderivWithin ℝ (fun z => r (p.1, z)) (c a).target p.2
          (EuclideanSpace.single i 1)) (J' ×ˢ (c a).target) := by
      intro p hp
      have hh : ContDiffWithinAt ℝ ∞
          (fun q : (ℝ × V) × V => r (q.1.1, q.2))
          ((J' ×ˢ (c a).target) ×ˢ (c a).target) (p, p.2) :=
        (hr p hp).comp (p, p.2)
          (contDiffWithinAt_fst.fst.prodMk contDiffWithinAt_snd)
          (fun (q : (ℝ × V) × V)
            (hq : q ∈ (J' ×ˢ (c a).target) ×ˢ (c a).target) => ⟨hq.1.1, hq.2⟩)
      exact hh.fderivWithin_apply contDiffWithinAt_snd contDiffWithinAt_const
        (c a).open_target.uniqueDiffOn (by simp) hp (fun q hq => hq.2)
    apply hw.continuousOn.congr
    intro p hp
    change fderiv ℝ (fun z => r (p.1, z)) p.2 _ =
      fderivWithin ℝ (fun z => r (p.1, z)) (c a).target p.2 _
    rw [fderivWithin_of_mem_nhds ((c a).open_target.mem_nhds hp.2)]
  let cp := fun (a : M) (p : ℝ × V) (i j k : Fin n) =>
    fderiv ℝ (fun z => dSC a (p.1, z) (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1)) p.2 (EuclideanSpace.single i 1) -
      dSC a p (gamma' a p i j) (EuclideanSpace.single k 1) -
      dSC a p (EuclideanSpace.single j 1) (gamma' a p i k)
  let vp := fun (a : M) (p : ℝ × V) (i j : Fin n) =>
    (jHT F'.metric a p).inverse
      (∑ k : Fin n, (-cp a p i j k - cp a p j k i + cp a p k i j) •
        EuclideanSpace.proj k)
  have euJ (a : M) (ha : a ∈ s) : ContinuousOn (dSC a) (K ×ˢ Q a) :=
    (o5x a).continuousOn.mono (Set.prod_mono (fun t ht => (hKsub ht).2)
      (hQ a ha).2)
  have hcp (a : M) (ha : a ∈ s) (i j k : Fin n) :
      ContinuousOn (fun p => cp a p i j k) (K ×ˢ Q a) := by
    apply ((hpartial a j k i).mono (Set.prod_mono (fun t ht => (hKsub ht).2)
      (hQ a ha).2)).sub
      (((euJ a ha).clm_apply (kN F'.metric F'.connection hF' a ha i j)).clm_apply
        continuousOn_const) |>.sub
      (((euJ a ha).clm_apply continuousOn_const).clm_apply
        (kN F'.metric F'.connection hF' a ha i k))
  have hvp (a : M) (ha : a ∈ s) (i j : Fin n) :
      ContinuousOn (fun p => vp a p i j) (K ×ˢ Q a) := by
    apply (hginv F'.metric hF' a ha).clm_apply
    apply continuousOn_finsetSum
    intro k hk
    exact (((hcp a ha i j k).neg.sub (hcp a ha j k i)).add (hcp a ha k i j)).smul
      continuousOn_const
  let theta := fun (α : Fin dA) (l j i : Fin n) =>
    qA ((EuclideanSpace.proj j).smulRight
      ((EuclideanSpace.proj i).smulRight (EuclideanSpace.single l 1))) α
  let sigma := fun (β : Fin dS) => τ (qS.symm (EuclideanSpace.single β 1))
  let combine := fun (a : M) (p : ℝ × V) (α : Fin dA)
      (v : Fin n → Fin n → Fin n → ℝ) =>
    ∑ l : Fin n, ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
      theta α l j i * ((jHT F.metric a p).inverse (EuclideanSpace.proj k)) l * v i j k
  let cd := fun (a : M) (p : ℝ × V) (α : Fin dA) (β : Fin dS × Fin n) =>
    combine a p α (fun i j k =>
      -(if i = β.2 then sigma β.1 (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1) else 0) -
       (if j = β.2 then sigma β.1 (EuclideanSpace.single k 1)
          (EuclideanSpace.single i 1) else 0) +
       (if k = β.2 then sigma β.1 (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) else 0))
  let ch := fun (a : M) (p : ℝ × V) (α : Fin dA) (β : Fin dH) =>
    combine a p α (fun i j k =>
      -(qH.symm (EuclideanSpace.single β 1)) (vp a p i j) (EuclideanSpace.single k 1))
  let ca := fun (a : M) (p : ℝ × V) (α β : Fin dA) =>
    combine a p α (fun i j k => 2 * dSC a p
      ((qA.symm (EuclideanSpace.single β 1)) (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1)) (EuclideanSpace.single k 1))
  let cs := fun (a : M) (p : ℝ × V) (α : Fin dA) (β : Fin dS) =>
    combine a p α (fun i j k =>
      sigma β (gamma a p i j) (EuclideanSpace.single k 1) +
      sigma β (EuclideanSpace.single j 1) (gamma a p i k) +
      sigma β (gamma a p j k) (EuclideanSpace.single i 1) +
      sigma β (EuclideanSpace.single k 1) (gamma a p j i) -
      sigma β (gamma a p k i) (EuclideanSpace.single j 1) -
      sigma β (EuclideanSpace.single i 1) (gamma a p k j))
  have cyf (a : M) (ha : a ∈ s) (α : Fin dA)
      (v : (ℝ × V) → Fin n → Fin n → Fin n → ℝ)
      (hv : ∀ i j k, ContinuousOn (fun p => v p i j k) (K ×ˢ Q a)) :
      ContinuousOn (fun p => combine a p α (v p)) (K ×ˢ Q a) := by
    apply continuousOn_finsetSum
    intro l hl
    apply continuousOn_finsetSum
    intro j hj
    apply continuousOn_finsetSum
    intro i hi
    apply continuousOn_finsetSum
    intro k hk
    apply ContinuousOn.mul _ (hv i j k)
    exact continuousOn_const.mul ((EuclideanSpace.proj l).continuous.comp_continuousOn
      ((hginv F.metric hF a ha).clm_apply continuousOn_const))
  have hcd (a : M) (ha : a ∈ s) (α : Fin dA) (β : Fin dS × Fin n) :
      ContinuousOn (fun p => cd a p α β) (K ×ˢ Q a) := by
    apply cyf a ha α
    intro i j k
    exact continuousOn_const
  have hch (a : M) (ha : a ∈ s) (α : Fin dA) (β : Fin dH) :
      ContinuousOn (fun p => ch a p α β) (K ×ˢ Q a) := by
    apply cyf a ha α
    intro i j k
    exact ((continuousOn_const.clm_apply (hvp a ha i j)).clm_apply continuousOn_const).neg
  have hca (a : M) (ha : a ∈ s) (α β : Fin dA) :
      ContinuousOn (fun p => ca a p α β) (K ×ˢ Q a) := by
    apply cyf a ha α
    intro i j k
    exact continuousOn_const.mul
      (((euJ a ha).clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hcs (a : M) (ha : a ∈ s) (α : Fin dA) (β : Fin dS) :
      ContinuousOn (fun p => cs a p α β) (K ×ˢ Q a) := by
    apply cyf a ha α
    intro i j k
    exact (((((continuousOn_const.clm_apply (kN F.metric F.connection hF a ha i j)).clm_apply
      continuousOn_const).add ((continuousOn_const.clm_apply continuousOn_const).clm_apply
      (kN F.metric F.connection hF a ha i k))).add
      ((continuousOn_const.clm_apply (kN F.metric F.connection hF a ha j k)).clm_apply
        continuousOn_const)).add ((continuousOn_const.clm_apply continuousOn_const).clm_apply
      (kN F.metric F.connection hF a ha j i))).sub
      ((continuousOn_const.clm_apply (kN F.metric F.connection hF a ha k i)).clm_apply
        continuousOn_const) |>.sub
      ((continuousOn_const.clm_apply continuousOn_const).clm_apply
        (kN F.metric F.connection hF a ha k j))
  let gBm := fun (a : M) (p : ℝ × V) =>
    (∑ α : Fin dA, ∑ β : Fin dS × Fin n, (cd a p α β) ^ 2) +
      (∑ α : Fin dA, ∑ β : Fin dH, (ch a p α β) ^ 2) +
      (∑ α : Fin dA, ∑ β : Fin dA, (ca a p α β) ^ 2) +
      (∑ α : Fin dA, ∑ β : Fin dS, (cs a p α β) ^ 2)
  have vT6 (a : M) (ha : a ∈ s) : ContinuousOn (gBm a) (K ×ˢ Q a) := by
    apply ContinuousOn.add
    · apply ContinuousOn.add
      · apply ContinuousOn.add
        · exact continuousOn_finsetSum Finset.univ (fun α _ =>
            continuousOn_finsetSum Finset.univ (fun β _ => (hcd a ha α β).pow 2))
        · exact continuousOn_finsetSum Finset.univ (fun α _ =>
            continuousOn_finsetSum Finset.univ (fun β _ => (hch a ha α β).pow 2))
      · exact continuousOn_finsetSum Finset.univ (fun α _ =>
          continuousOn_finsetSum Finset.univ (fun β _ => (hca a ha α β).pow 2))
    · exact continuousOn_finsetSum Finset.univ (fun α _ =>
        continuousOn_finsetSum Finset.univ (fun β _ => (hcs a ha α β).pow 2))
  have o5y (a : M) (ha : a ∈ s) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K ×ˢ Q a, gBm a p ≤ B := by
    obtain ⟨B, hB⟩ := (hK.prod (hQ a ha).1).exists_bound_of_continuousOn (vT6 a ha)
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    intro p hp
    exact (le_abs_self _).trans ((hB p hp).trans (le_max_left _ _))
  let bound := fun a : M => if ha : a ∈ s then Classical.choose (o5y a ha) else 0
  have hbound (a : M) (ha : a ∈ s) :
      0 ≤ bound a ∧ ∀ p ∈ K ×ˢ Q a, gBm a p ≤ bound a := by
    dsimp only [bound]
    rw [dif_pos ha]
    exact Classical.choose_spec (o5y a ha)
  let B : ℝ := ∑ a ∈ s, bound a
  have hB : 0 ≤ B := Finset.sum_nonneg (fun a ha => (hbound a ha).1)
  have a34 (a : M) (ha : a ∈ s) {p : ℝ × V} (hp : p ∈ K ×ˢ Q a) :
      gBm a p ≤ B :=
    ((hbound a ha).2 p hp).trans (Finset.single_le_sum (fun b hb => (hbound b hb).1) ha)
  refine ⟨B + 1, by positivity, ?_⟩
  intro ε hε t ht a ha z hz
  have doO : z ∈ (c a).target := (hQ a ha).2 hz
  have jHU : t ∈ interior (J ∩ J') := interior_mono hKsub ht
  have htJ : t ∈ J ∩ J' := interior_subset jHU
  have o5z : t ∈ interior J := interior_mono inter_subset_left jHU
  have lzV : t ∈ interior J' := interior_mono inter_subset_right jHU
  have htN : J ∩ J' ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp jHU
  have dSD : DifferentiableAt ℝ
      (fun p : ℝ × V => qA ((eA a) (TotalSpace.mk' FA ((c a).symm p.2)
        (A p.1 ((c a).symm p.2)))).2) (t, z) :=
    ((vT3 a (t, z) ⟨htJ, doO⟩).contDiffAt
      (prod_mem_nhds htN ((c a).open_target.mem_nhds doO))).differentiableAt (by simp)
  have aak : HasDerivAt (fun r : ℝ => (r, z)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have jU : HasDerivAt
      (fun r : ℝ => qA ((eA a) (TotalSpace.mk' FA ((c a).symm z)
        (A r ((c a).symm z)))).2)
      (fderiv ℝ (fun p : ℝ × V => qA ((eA a) (TotalSpace.mk' FA ((c a).symm p.2)
        (A p.1 ((c a).symm p.2)))).2) (t, z) (1, 0)) t :=
    by simpa only [Function.comp_def] using
      dSD.hasFDerivAt.comp_hasDerivAt t aak
  let e := trivializationAt V (TangentSpace (𝓡 n)) a
  let x := (c a).symm z
  let E := fun k : Fin n => fun y : M => e.symmL ℝ y (EuclideanSpace.single k 1)
  have hx : x ∈ e.baseSet := by
    simpa only [x, e, c, V, TangentBundle.trivializationAt_baseSet] using
      (c a).map_target doO
  have hG (g : RiemannianMetric n M) :
      (ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
        (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
        a x a x (g.inner x)).IsInvertible := by
    apply d7Y
    intro v hv
    have heval :
        ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
          (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
          a x a x (g.inner x) v v =
          g.inner x (e.symmL ℝ x v) (e.symmL ℝ x v) := by
      rw [inCoordinates_apply_eq₂
        (F₁ := V) (F₂ := V) (F₃ := ℝ)
        (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
        (E₃ := fun _ : M => ℝ) hx hx (by simp)]
      rw [← Trivialization.symmL_apply (R := ℝ) e hx v]
      simp
    rw [heval]
    apply g.pos x
    intro hzv
    have o5A := congrArg (e.continuousLinearMapAt ℝ x) hzv
    rw [Trivialization.continuousLinearMapAt_symmL _ hx, map_zero] at o5A
    exact hv o5A
  have hE (k : Fin n) : ContMDiffOn (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (E k)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff (IB := 𝓡 n) (n := ∞)]
    refine (contMDiffOn_const (c := EuclideanSpace.single k 1)).congr ?_
    intro y hy
    simpa [E, Trivialization.symmL_apply _ hy] using
      congrArg Prod.snd (e.apply_mk_symm hy (EuclideanSpace.single k 1))
  let G := fun g : RiemannianMetric n M =>
    ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
      a x a x (g.inner x)
  let L := e.continuousLinearMapAt ℝ x
  have bix (f : M → ℝ)
      (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x) (k : Fin n) :
      fderiv ℝ (fun q => f ((extChartAt (𝓡 n) x).symm q))
          ((extChartAt (𝓡 n) x) x) (E k x) =
        fderiv ℝ (fun q => f ((c a).symm q)) z
          (EuclideanSpace.single k 1) := by
    exact (vT2 f x hf (E k x)).trans
      (vT1 f a doO hf (EuclideanSpace.single k 1)).symm
  have ik4 (k l : Fin n) :
      ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => (F.connection t).e4 y (E k y) (E l y)) x :=
    o5w F o5z e.open_baseSet (E k) (E l)
      (hE k) (hE l) hx
  have o5B (k l : Fin n) :
      ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => (F'.connection t).e4 y (E k y) (E l y)) x :=
    o5w F' lzV e.open_baseSet (E k) (E l)
      (hE k) (hE l) hx
  let C' := fun (i j k : Fin n) =>
    fderiv ℝ (fun q => (F'.connection t).e4 ((extChartAt (𝓡 n) x).symm q)
      (E j ((extChartAt (𝓡 n) x).symm q)) (E k ((extChartAt (𝓡 n) x).symm q)))
      ((extChartAt (𝓡 n) x) x) (E i x) -
      (F'.connection t).e4 x ((F'.connection t).connection (E j) x (E i x))
        (E k x) -
      (F'.connection t).e4 x (E j x)
        ((F'.connection t).connection (E k) x (E i x))
  let C := fun (i j k : Fin n) =>
    fderiv ℝ (fun q =>
      ((F.connection t).e4 ((extChartAt (𝓡 n) x).symm q)
        (E j ((extChartAt (𝓡 n) x).symm q))
        (E k ((extChartAt (𝓡 n) x).symm q))) -
      ((F'.connection t).e4 ((extChartAt (𝓡 n) x).symm q)
        (E j ((extChartAt (𝓡 n) x).symm q))
        (E k ((extChartAt (𝓡 n) x).symm q))))
      ((extChartAt (𝓡 n) x) x) (E i x) -
      ((F.connection t).e4 x ((F.connection t).connection (E j) x (E i x))
        (E k x) -
       (F'.connection t).e4 x ((F.connection t).connection (E j) x (E i x))
        (E k x)) -
      ((F.connection t).e4 x (E j x)
        ((F.connection t).connection (E k) x (E i x)) -
       (F'.connection t).e4 x (E j x)
        ((F.connection t).connection (E k) x (E i x)))
  have hC (i j k : Fin n) :
      C i j k = fderiv ℝ (fun q =>
        ((F.connection t).e4 ((c a).symm q)
          (E j ((c a).symm q)) (E k ((c a).symm q))) -
        ((F'.connection t).e4 ((c a).symm q)
          (E j ((c a).symm q)) (E k ((c a).symm q)))) z
        (EuclideanSpace.single i 1) -
        ((F.connection t).e4 x ((F.connection t).connection (E j) x (E i x))
          (E k x) -
         (F'.connection t).e4 x ((F.connection t).connection (E j) x (E i x))
          (E k x)) -
        ((F.connection t).e4 x (E j x)
          ((F.connection t).connection (E k) x (E i x)) -
         (F'.connection t).e4 x (E j x)
          ((F.connection t).connection (E k) x (E i x))) := by
    dsimp only [C]
    rw [bix _ ((ik4 j k).sub (o5B j k) |>.mdifferentiableAt (by simp)) i]
  have hC' (i j k : Fin n) :
      C' i j k = fderiv ℝ (fun q =>
        ((F'.connection t).e4 ((c a).symm q)
          (E j ((c a).symm q)) (E k ((c a).symm q)))) z
        (EuclideanSpace.single i 1) -
        (F'.connection t).e4 x ((F'.connection t).connection (E j) x (E i x))
          (E k x) -
        (F'.connection t).e4 x (E j x)
          ((F'.connection t).connection (E k) x (E i x)) := by
    dsimp only [C']
    rw [bix _ ((o5B j k).mdifferentiableAt (by simp)) i]
  have aT8 (i j k : Fin n) :
      HasDerivAt (fun r : ℝ => (F'.connection r).connection (E j) x (E i x))
        (deriv (fun r : ℝ => (F'.connection r).connection (E j) x (E i x)) t) t ∧
      (F'.metric t).inner x
          (deriv (fun r : ℝ => (F'.connection r).connection (E j) x (E i x)) t)
          (E k x) = -C' i j k - C' j k i + C' k i j := by
    simpa only [C'] using
      (fiQ F' lzV
        e.open_baseSet (E i) (E j) (E k) (hE i) (hE j) (hE k) hx)
  let W' := fun (i j : Fin n) (r : ℝ) =>
    (F'.connection r).connection (E j) x (E i x)
  let b6l := fun (i j : Fin n) (r : ℝ) =>
    CovariantDerivative.difference (F.connection r).connection
      (F'.connection r).connection x (E j x) (E i x)
  let GF := G (F.metric t)
  let GF' := G (F'.metric t)
  have jHV (g : RiemannianMetric n M) (v : TangentSpace (𝓡 n) x)
      (k : Fin n) : G g (L v) (EuclideanSpace.single k 1) =
        g.inner x v (E k x) := by
    dsimp [G, L]
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun _ : M => ℝ) hx hx (by simp)]
    rw [← Trivialization.symmL_apply (R := ℝ) e hx (L v),
      ← Trivialization.symmL_apply (R := ℝ) e hx (EuclideanSpace.single k 1)]
    rw [Trivialization.symmL_continuousLinearMapAt e hx v]
    simp [E]
  have o5C (i j k : Fin n) :
      HasDerivAt (b6l i j) (deriv (b6l i j) t) t ∧
      (F.metric t).inner x (deriv (b6l i j) t) (E k x) =
        -C i j k - C j k i + C k i j +
          2 * (F'.connection t).e4 x ((b6l i j) t) (E k x) -
          ((F.metric t).inner x (deriv (W' i j) t) (E k x) -
            (F'.metric t).inner x (deriv (W' i j) t) (E k x)) := by
    simpa only [C, b6l, W'] using
      (vTw F F' oC o5z lzV
        e.open_baseSet (E i) (E j) (E k) (hE i) (hE j) (hE k) hx)
  have vT7 (i j : Fin n) :
      L (deriv (W' i j) t) = GF'.inverse
        (∑ k : Fin n, (-C' i j k - C' j k i + C' k i j) • EuclideanSpace.proj k) := by
    apply o5v (hG (F'.metric t))
    intro k
    rw [jHV]
    exact (aT8 i j k).2
  let ik5 := GF - GF'
  have vT8 (i j : Fin n) :
      L (deriv (b6l i j) t) = GF.inverse
        (∑ k : Fin n,
          (-C i j k - C j k i + C k i j +
            2 * (F'.connection t).e4 x ((b6l i j) t) (E k x) -
            ik5 (GF'.inverse
              (∑ l : Fin n, (-C' i j l - C' j l i + C' l i j) •
                EuclideanSpace.proj l)) (EuclideanSpace.single k 1)) •
            EuclideanSpace.proj k) := by
    apply o5v (hG (F.metric t))
    intro k
    rw [jHV]
    have hp := (o5C i j k).2
    rw [← jHV (F.metric t) (deriv (W' i j) t) k,
      ← jHV (F'.metric t) (deriv (W' i j) t) k,
      vT7 i j] at hp
    dsimp [ik5, GF, GF']
    simpa only [sub_apply] using hp
  let jHW : FH :=
    ((eH a) (TotalSpace.mk' FH x (H t x))).2
  let lzW : FA :=
    ((eA a) (TotalSpace.mk' FA x (A t x))).2
  let o5D : FS :=
    ((eS a) (TotalSpace.mk' FS x (S t x))).2
  have fiY (u v : V) : ik5 u v = jHW u v := by
    change G (F.metric t) u v - G (F'.metric t) u v = jHW u v
    have fiZ (g : RiemannianMetric n M) (u v : V) :
        G g u v = g.inner x (e.symmL ℝ x u) (e.symmL ℝ x v) := by
      dsimp [G]
      rw [inCoordinates_apply_eq₂
        (F₁ := V) (F₂ := V) (F₃ := ℝ)
        (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
        (E₃ := fun _ : M => ℝ) hx hx (by simp)]
      rw [← Trivialization.symmL_apply (R := ℝ) e hx u,
        ← Trivialization.symmL_apply (R := ℝ) e hx v]
      simp
    rw [fiZ, fiZ]
    dsimp [jHW, eH]
    rw [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun _ : M => ℝ) hx hx (by simp)]
    rw [← Trivialization.symmL_apply (R := ℝ) e hx u,
      ← Trivialization.symmL_apply (R := ℝ) e hx v]
    simp [H]
  have ae4e (u v w : V) :
      o5D u v w =
        e.linearMapAt ℝ x (S t x (e.symmL ℝ x u) (e.symmL ℝ x v)
          (e.symmL ℝ x w)) := by
    have dSt : x ∈ (trivializationAt (V →L[ℝ] V)
        (fun y : M => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y) a).baseSet := by
      rw [hom_trivializationAt_baseSet]
      exact ⟨hx, hx⟩
    dsimp [o5D, eS]
    rw [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := V →L[ℝ] V)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun y : M => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y)
      hx hx dSt]
    rw [Trivialization.linearMapAt_apply, if_pos dSt, hom_trivializationAt_apply]
    change ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n)) V
      (TangentSpace (𝓡 n)) a x a x
      (S t x (e.symm x u) (e.symm x v)) w = _
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply]
    rw [Trivialization.symmL_apply (R := ℝ) e hx u,
      Trivialization.symmL_apply (R := ℝ) e hx v,
      Trivialization.symmL_apply (R := ℝ) e hx w]
  let dCY : V → FS := fun q =>
    ((eS a) (TotalSpace.mk' FS ((c a).symm q) (S t ((c a).symm q)))).2
  have vT9 (q : V) (hq : q ∈ (c a).target) (u v w : V) :
      dCY q u v w =
        e.linearMapAt ℝ ((c a).symm q)
          (S t ((c a).symm q)
            (e.symmL ℝ ((c a).symm q) u)
            (e.symmL ℝ ((c a).symm q) v)
            (e.symmL ℝ ((c a).symm q) w)) := by
    have hy : (c a).symm q ∈ e.baseSet := by
      simpa only [e, c, V, TangentBundle.trivializationAt_baseSet] using
        (c a).map_target hq
    have ik6 : (c a).symm q ∈ (trivializationAt (V →L[ℝ] V)
        (fun y : M => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y) a).baseSet := by
      rw [hom_trivializationAt_baseSet]
      exact ⟨hy, hy⟩
    dsimp [dCY, eS]
    rw [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := V →L[ℝ] V)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun y : M => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y)
      hy hy ik6]
    rw [Trivialization.linearMapAt_apply, if_pos ik6, hom_trivializationAt_apply]
    change ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n)) V
      (TangentSpace (𝓡 n)) a ((c a).symm q) a ((c a).symm q)
      (S t ((c a).symm q) (e.symm ((c a).symm q) u)
        (e.symm ((c a).symm q) v)) w = _
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply]
    rw [Trivialization.symmL_apply (R := ℝ) e hy u,
      Trivialization.symmL_apply (R := ℝ) e hy v,
      Trivialization.symmL_apply (R := ℝ) e hy w]
  have htrace (q : V) (hq : q ∈ (c a).target) (u v : V) :
      τ (dCY q) u v =
        (F.connection t).e4 ((c a).symm q)
            (e.symmL ℝ ((c a).symm q) u) (e.symmL ℝ ((c a).symm q) v) -
        (F'.connection t).e4 ((c a).symm q)
            (e.symmL ℝ ((c a).symm q) u) (e.symmL ℝ ((c a).symm q) v) := by
    let y := (c a).symm q
    have hy : y ∈ e.baseSet := by
      simpa only [y, e, c, V, TangentBundle.trivializationAt_baseSet] using
        (c a).map_target hq
    let b := (PiLp.basisFun 2 ℝ (Fin n)).map (e.linearEquivAt ℝ y hy).symm
    have gBg (v : TangentSpace (𝓡 n) y) (p : Fin n) :
        b.repr v p = ((e.linearEquivAt ℝ y hy) v) p := by
      simp [b, Module.Basis.map_repr, PiLp.basisFun_repr]
    have hb (p : Fin n) : b p = E p y := by
      simp [b, E, Trivialization.symmL_apply _ hy]
    rw [hτ]
    rw [cR3 (F.connection t) y
      (e.symmL ℝ y u) (e.symmL ℝ y v) b,
      cR3 (F'.connection t) y
      (e.symmL ℝ y u) (e.symmL ℝ y v) b]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hb]
    rw [gBg, gBg]
    rw [← hR t y (E p y) (e.symmL ℝ y u) (e.symmL ℝ y v),
      ← hR' t y (E p y) (e.symmL ℝ y u) (e.symmL ℝ y v)]
    have hs := vT9 q hq (EuclideanSpace.single p 1) u v
    rw [hs]
    change (e.linearMapAt ℝ y
      ((R t y) (e.symmL ℝ y (EuclideanSpace.single p 1))
        (e.symmL ℝ y u) (e.symmL ℝ y v) -
       (R' t y) (e.symmL ℝ y (EuclideanSpace.single p 1))
        (e.symmL ℝ y u) (e.symmL ℝ y v))).ofLp p = _
    rw [e.linearMapAt_def_of_mem hy, map_sub,
      hR t y (E p y) (e.symmL ℝ y u) (e.symmL ℝ y v),
      hR' t y (E p y) (e.symmL ℝ y u) (e.symmL ℝ y v)]
    rfl
  have hqS (T : FS) : T = ∑ β : Fin dS,
      (qS T β) • qS.symm (EuclideanSpace.single β 1) := by
    let b := PiLp.basisFun 2 ℝ (Fin dS)
    have hb (u : EuclideanSpace ℝ (Fin dS)) :
        u = ∑ β : Fin dS, u β • EuclideanSpace.single β 1 := by
      calc
        u = ∑ β, (b.repr u) β • b β := (b.sum_repr u).symm
        _ = ∑ β, u β • EuclideanSpace.single β 1 := by
          apply Finset.sum_congr rfl
          intro β hβ
          simp [b, PiLp.basisFun_repr, PiLp.basisFun_apply]
    calc
      T = qS.symm (qS T) := (qS.symm_apply_apply T).symm
      _ = qS.symm (∑ β, (qS T β) • EuclideanSpace.single β 1) :=
        congrArg qS.symm (hb (qS T))
      _ = _ := by simp only [map_sum, map_smul]
  let σ := fun (β : Fin dS) (u v : V) =>
    τ (qS.symm (EuclideanSpace.single β 1)) u v
  have lzX (q : V) (hq : q ∈ (c a).target) (u v : V) :
      τ (dCY q) u v = ∑ β : Fin dS,
        fS a β (t, q) * σ β u v := by
    rw [hqS (dCY q), map_sum]
    simp only [map_smul, smul_eq_mul, sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro β hβ
    rfl
  have d7v (i j k : Fin n) :
      fderiv ℝ (fun q : V =>
        ((F.connection t).e4 ((c a).symm q)
          (E j ((c a).symm q)) (E k ((c a).symm q))) -
        ((F'.connection t).e4 ((c a).symm q)
          (E j ((c a).symm q)) (E k ((c a).symm q)))) z
        (EuclideanSpace.single i 1) =
      ∑ β : Fin dS,
        σ β (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) *
          (fderiv ℝ (fun q => fS a β (t, q)) z
            (EuclideanSpace.single i 1)) := by
    let r : V → ℝ := fun q =>
      ((F.connection t).e4 ((c a).symm q)
        (E j ((c a).symm q)) (E k ((c a).symm q))) -
      ((F'.connection t).e4 ((c a).symm q)
        (E j ((c a).symm q)) (E k ((c a).symm q)))
    have heq : r =ᶠ[𝓝 z] (fun q => ∑ β : Fin dS,
        fS a β (t, q) * σ β (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) := by
      filter_upwards [(c a).open_target.mem_nhds doO] with q hq
      dsimp [r]
      rw [← htrace q hq (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)]
      exact lzX q hq (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)
    have hf (β : Fin dS) :
        DifferentiableAt ℝ (fun q => fS a β (t, q)) z := by
      have hh := (etA a (t, z) ⟨htJ, doO⟩).contDiffAt
        (prod_mem_nhds htN ((c a).open_target.mem_nhds doO))
      have hd := hh.differentiableAt (by simp)
      have hg : DifferentiableAt ℝ (fun q : V => (t, q)) z := by
        fun_prop
      have jU := hd.comp z hg
      have r8 := (EuclideanSpace.proj β).differentiableAt.comp z jU
      simpa only [fS, Function.comp_def, EuclideanSpace.coe_proj] using r8
    change fderiv ℝ r z (EuclideanSpace.single i 1) = _
    rw [heq.fderiv_eq]
    rw [fderiv_fun_sum (fun β _ =>
      (hf β).mul_const (σ β (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)))]
    simp only [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro β hβ
    rw [fderiv_mul_const (hf β)
      (σ β (EuclideanSpace.single j 1) (EuclideanSpace.single k 1))]
    simp only [smul_apply, smul_eq_mul]
  have vUa (i j k : Fin n) :
      C i j k =
        (∑ β : Fin dS,
          σ β (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) *
            fderiv ℝ (fun q => fS a β (t, q)) z
              (EuclideanSpace.single i 1)) -
        ((F.connection t).e4 x
            ((F.connection t).connection (E j) x (E i x)) (E k x) -
          (F'.connection t).e4 x
            ((F.connection t).connection (E j) x (E i x)) (E k x)) -
        ((F.connection t).e4 x (E j x)
            ((F.connection t).connection (E k) x (E i x)) -
          (F'.connection t).e4 x (E j x)
            ((F.connection t).connection (E k) x (E i x))) := by
    rw [hC i j k, d7v i j k]
  let θ := fun (α : Fin dA) (l j i : Fin n) =>
    (qA ((EuclideanSpace.proj j).smulRight
      ((EuclideanSpace.proj i).smulRight (EuclideanSpace.single l 1))) α)
  have dzz (r : ℝ) (i j l : Fin n) :
      (((eA a) (TotalSpace.mk' FA x (A r x))).2
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) l =
        (L (b6l i j r)) l := by
    have dSt : x ∈ (trivializationAt (V →L[ℝ] V)
        (fun y : M => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y) a).baseSet := by
      rw [hom_trivializationAt_baseSet]
      exact ⟨hx, hx⟩
    dsimp [eA]
    rw [hom_trivializationAt_apply]
    dsimp only [Bundle.TotalSpace.mk']
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := V)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun y : M => TangentSpace (𝓡 n) y)
      hx hx hx]
    rw [Trivialization.linearMapAt_apply, if_pos hx]
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx]
    dsimp [b6l, E]
    rw [Trivialization.symmL_apply (R := ℝ) e hx,
      Trivialization.symmL_apply (R := ℝ) e hx]
  have ik7 (i j l : Fin n) :
      (lzW (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) l =
        (L (b6l i j t)) l := by
    exact dzz t i j l
  have vUb (r : ℝ) (α : Fin dA) :
      fA a α (r, z) = ∑ l : Fin n, ∑ j : Fin n, ∑ i : Fin n,
        θ α l j i * (L (b6l i j r)) l := by
    dsimp only [fA]
    rw [vT0 qA
      (((eA a) (TotalSpace.mk' FA x (A r x))).2) α]
    apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [dzz]
  have vUc (α : Fin dA) :
      HasDerivAt (fun r : ℝ => fA a α (r, z))
        (∑ l : Fin n, ∑ j : Fin n, ∑ i : Fin n,
          θ α l j i * (L (deriv (b6l i j) t)) l) t := by
    have hterm (l j i : Fin n) :
        HasDerivAt (fun r : ℝ => θ α l j i * (L (b6l i j r)) l)
          (θ α l j i * (L (deriv (b6l i j) t)) l) t := by
      have hL := (hasDerivAt_const t L).clm_apply (o5C i j l).1
      have r8 : HasDerivAt
          (fun r : ℝ => (EuclideanSpace.proj l) (L (b6l i j r)))
          ((EuclideanSpace.proj l) (L (deriv (b6l i j) t))) t :=
        by
          simpa only [zero_apply, zero_add, add_zero] using
            (hasDerivAt_const t (EuclideanSpace.proj l)).clm_apply hL
      have hp := r8.const_mul (θ α l j i)
      simpa [Function.comp_def, EuclideanSpace.coe_proj,
        ContinuousLinearMap.coe_coe] using hp
    have hs := HasDerivAt.sum (u := Finset.univ) (fun l _ =>
      HasDerivAt.sum (u := Finset.univ) (fun j _ =>
        HasDerivAt.sum (u := Finset.univ) (fun i _ => hterm l j i)))
    have vUd :
        (fun r : ℝ => ∑ l : Fin n, ∑ j : Fin n, ∑ i : Fin n,
          θ α l j i * (L (b6l i j r)) l) =
          (∑ l : Fin n, ∑ j : Fin n, ∑ i : Fin n,
            fun r : ℝ => θ α l j i * (L (b6l i j r)) l) := by
      funext r
      simp only [Finset.sum_apply]
    rw [← vUd] at hs
    exact hs.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun r => vUb r α))
  have jjM (α : Fin dA) :
      fderiv ℝ (fA a α) (t, z) (1, 0) =
        ∑ l : Fin n, ∑ j : Fin n, ∑ i : Fin n,
          θ α l j i * (L (deriv (b6l i j) t)) l := by
    have vUe : DifferentiableAt ℝ (fA a α) (t, z) := by
      have h := (EuclideanSpace.proj α).differentiableAt.comp (t, z) dSD
      simpa only [fA, Function.comp_def, EuclideanSpace.coe_proj] using h
    have vUf := vUe.hasFDerivAt.comp_hasDerivAt t aak
    exact vUf.unique (vUc α)
  have hsum : (∑ i : Fin dA, 2 * fA a i (t, z) *
      fderiv ℝ (fA a i) (t, z) (1, 0)) =
      ∑ i : Fin dA, 2 * fA a i (t, z) *
        (∑ l : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          θ i l j k * (L (deriv (b6l k j) t)) l) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hd := jjM i
    simpa only using congrArg (fun q : ℝ => 2 * fA a i (t, z) * q) hd
  have jHX (q : V) (hq : q ∈ (c a).target) (u v : V) :
      dSC a (t, q) u v = (F'.connection t).e4 ((c a).symm q)
        (e.symmL ℝ ((c a).symm q) u) (e.symmL ℝ ((c a).symm q) v) := by
    let y := (c a).symm q
    have hy : y ∈ e.baseSet := euw a hq
    let b := (PiLp.basisFun 2 ℝ (Fin n)).map (e.linearEquivAt ℝ y hy).symm
    have gBg (w : TangentSpace (𝓡 n) y) (k : Fin n) :
        b.repr w k = ((e.linearEquivAt ℝ y hy) w) k := by
      simp [b, Module.Basis.map_repr, PiLp.basisFun_repr]
    have hb (k : Fin n) : b k = E k y := by
      simp [b, E, Trivialization.symmL_apply _ hy]
    have heval (u v w : V) :
        (((eS a) (TotalSpace.mk' FS y (R' t y))).2) u v w =
          e.linearMapAt ℝ y (R' t y (e.symmL ℝ y u)
            (e.symmL ℝ y v) (e.symmL ℝ y w)) := by
      have ik6 : y ∈ (trivializationAt (V →L[ℝ] V)
          (fun y : M => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y) a).baseSet := by
        rw [hom_trivializationAt_baseSet]
        exact ⟨hy, hy⟩
      dsimp only [eS]
      rw [hom_trivializationAt_apply]
      rw [inCoordinates_apply_eq₂
        (F₁ := V) (F₂ := V) (F₃ := V →L[ℝ] V)
        (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
        (E₃ := fun y : M => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y)
        hy hy ik6]
      rw [Trivialization.linearMapAt_apply, if_pos ik6, hom_trivializationAt_apply]
      change ContinuousLinearMap.inCoordinates V (TangentSpace (𝓡 n)) V
        (TangentSpace (𝓡 n)) a y a y
        (R' t y (e.symm y u) (e.symm y v)) w = _
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        Trivialization.continuousLinearMapAt_apply]
      rw [Trivialization.symmL_apply (R := ℝ) e hy u,
        Trivialization.symmL_apply (R := ℝ) e hy v,
        Trivialization.symmL_apply (R := ℝ) e hy w]
    change τ (((eS a) (TotalSpace.mk' FS y (R' t y))).2) u v = _
    rw [hτ, cR3 (F'.connection t) y
      (e.symmL ℝ y u) (e.symmL ℝ y v) b]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hb, gBg, heval, hR']
    rw [e.linearMapAt_def_of_mem hy]
    rfl
  have vUg (i j k : Fin n) : C' i j k = cp a (t, z) i j k := by
    have heq : (fun q => (F'.connection t).e4 ((c a).symm q)
        (E j ((c a).symm q)) (E k ((c a).symm q))) =ᶠ[𝓝 z]
        (fun q => dSC a (t, q) (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) := by
      filter_upwards [(c a).open_target.mem_nhds doO] with q hq
      exact (jHX q hq _ _).symm
    rw [hC', heq.fderiv_eq]
    dsimp only [cp]
    rw [jHX z doO, jHX z doO]
    change _ = _ - (F'.connection t).e4 x
        (e.symmL ℝ x (L ((F'.connection t).connection (E j) x (E i x)))) (E k x) -
      (F'.connection t).e4 x (E j x)
        (e.symmL ℝ x (L ((F'.connection t).connection (E k) x (E i x))))
    rw [Trivialization.symmL_continuousLinearMapAt e hx,
      Trivialization.symmL_continuousLinearMapAt e hx]
  have vUh (i j : Fin n) : GF'.inverse
      (∑ k : Fin n, (-C' i j k - C' j k i + C' k i j) • EuclideanSpace.proj k) =
        vp a (t, z) i j := by
    simp only [vUg]
    rfl
  have o5E (u v : TangentSpace (𝓡 n) x) :
      (F.connection t).e4 x u v - (F'.connection t).e4 x u v =
        τ (dCY z) (L u) (L v) := by
    rw [htrace z doO]
    rw [Trivialization.symmL_continuousLinearMapAt e hx,
      Trivialization.symmL_continuousLinearMapAt e hx]
  have hLE (i : Fin n) : L (E i x) = EuclideanSpace.single i 1 :=
    Trivialization.continuousLinearMapAt_symmL e hx _
  have lzY (i j k : Fin n) : C i j k =
      (∑ β : Fin dS, sigma β (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) *
        fderiv ℝ (fun q => fS a β (t, q)) z (EuclideanSpace.single i 1)) -
      (∑ β : Fin dS, fS a β (t, z) * sigma β (gamma a (t, z) i j)
        (EuclideanSpace.single k 1)) -
      (∑ β : Fin dS, fS a β (t, z) * sigma β (EuclideanSpace.single j 1)
        (gamma a (t, z) i k)) := by
    rw [vUa, o5E, o5E, hLE, hLE]
    rw [lzX z doO, lzX z doO]
  have biv {d : ℕ} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
      (q : T ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (w : T) :
      w = ∑ β : Fin d, q w β • q.symm (EuclideanSpace.single β 1) := by
    let b := PiLp.basisFun 2 ℝ (Fin d)
    have hb : q w = ∑ β : Fin d, q w β • EuclideanSpace.single β 1 := by
      calc
        q w = ∑ β : Fin d, (b.repr (q w)) β • b β := (b.sum_repr (q w)).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro β hβ
          simp [b, PiLp.basisFun_repr, PiLp.basisFun_apply]
    calc
      w = q.symm (q w) := (q.symm_apply_apply w).symm
      _ = q.symm (∑ β : Fin d, q w β • EuclideanSpace.single β 1) := congrArg q.symm hb
      _ = _ := by simp only [map_sum, map_smul]
  have vUi (i j k : Fin n) :
      ik5 (vp a (t, z) i j) (EuclideanSpace.single k 1) =
        ∑ β : Fin dH, fH a β (t, z) *
          (qH.symm (EuclideanSpace.single β 1)) (vp a (t, z) i j)
            (EuclideanSpace.single k 1) := by
    rw [fiY, biv qH jHW]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    rfl
  have vUj (i j k : Fin n) :
      (F'.connection t).e4 x (b6l i j t) (E k x) =
        ∑ β : Fin dA, fA a β (t, z) * dSC a (t, z)
          ((qA.symm (EuclideanSpace.single β 1)) (EuclideanSpace.single j 1)
            (EuclideanSpace.single i 1)) (EuclideanSpace.single k 1) := by
    have haeval : lzW (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
        L (b6l i j t) := by
      ext l
      exact ik7 i j l
    have hh := jHX z doO (L (b6l i j t)) (EuclideanSpace.single k 1)
    rw [Trivialization.symmL_continuousLinearMapAt e hx] at hh
    rw [← hh, ← haeval, biv qA lzW]
    simp only [sum_apply, smul_apply, map_sum, map_smul, smul_eq_mul]
    rfl
  let d := fun β : Fin dS × Fin n => fderiv ℝ (fun q => fS a β.1 (t, q)) z
    (EuclideanSpace.single β.2 1)
  let lzZ := fun (β : Fin dS × Fin n) (i j k : Fin n) =>
    -(if i = β.2 then sigma β.1 (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) else 0) -
     (if j = β.2 then sigma β.1 (EuclideanSpace.single k 1)
        (EuclideanSpace.single i 1) else 0) +
     (if k = β.2 then sigma β.1 (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) else 0)
  let hcoef := fun (β : Fin dH) (i j k : Fin n) =>
    -(qH.symm (EuclideanSpace.single β 1)) (vp a (t, z) i j) (EuclideanSpace.single k 1)
  let o5F := fun (β : Fin dA) (i j k : Fin n) => 2 * dSC a (t, z)
    ((qA.symm (EuclideanSpace.single β 1)) (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1)) (EuclideanSpace.single k 1)
  let o5G := fun (β : Fin dS) (i j k : Fin n) =>
    sigma β (gamma a (t, z) i j) (EuclideanSpace.single k 1) +
    sigma β (EuclideanSpace.single j 1) (gamma a (t, z) i k) +
    sigma β (gamma a (t, z) j k) (EuclideanSpace.single i 1) +
    sigma β (EuclideanSpace.single k 1) (gamma a (t, z) j i) -
    sigma β (gamma a (t, z) k i) (EuclideanSpace.single j 1) -
    sigma β (EuclideanSpace.single i 1) (gamma a (t, z) k j)
  let lower : Fin n → Fin n → Fin n → ℝ :=
    (∑ β : Fin dS × Fin n, d β • lzZ β) +
      (∑ β : Fin dH, fH a β (t, z) • hcoef β) +
      (∑ β : Fin dA, fA a β (t, z) • o5F β) +
      (∑ β : Fin dS, fS a β (t, z) • o5G β)
  have ao3 (v : Fin dS × Fin n → ℝ) (w : Fin dS → ℝ) (i : Fin n) :
      (∑ β : Fin dS × Fin n, v β * (if i = β.2 then w β.1 else 0)) =
        ∑ β : Fin dS, w β * v (β, i) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro β hβ
    simp only [mul_ite, mul_zero, Fintype.sum_ite_eq]
    exact mul_comm _ _
  have vUk (i j k : Fin n) : (∑ β : Fin dS × Fin n, d β * lzZ β i j k) =
      -(∑ β : Fin dS, sigma β (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) *
        fderiv ℝ (fun q => fS a β (t, q)) z (EuclideanSpace.single i 1)) -
      (∑ β : Fin dS, sigma β (EuclideanSpace.single k 1) (EuclideanSpace.single i 1) *
        fderiv ℝ (fun q => fS a β (t, q)) z (EuclideanSpace.single j 1)) +
      (∑ β : Fin dS, sigma β (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        fderiv ℝ (fun q => fS a β (t, q)) z (EuclideanSpace.single k 1)) := by
    simp only [lzZ, mul_add, mul_sub, mul_neg, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [ao3 d (fun β => sigma β (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1)) i,
      ao3 d (fun β => sigma β (EuclideanSpace.single k 1)
        (EuclideanSpace.single i 1)) j,
      ao3 d (fun β => sigma β (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) k]
  have jG (i j k : Fin n) :
      -C i j k - C j k i + C k i j +
        2 * (F'.connection t).e4 x (b6l i j t) (E k x) -
        ik5 (GF'.inverse (∑ l : Fin n,
          (-C' i j l - C' j l i + C' l i j) • EuclideanSpace.proj l))
          (EuclideanSpace.single k 1) = lower i j k := by
    rw [lzY, lzY, lzY, vUj, vUh, vUi]
    simp only [lower, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [vUk]
    simp only [hcoef, o5F, o5G, mul_add, mul_sub, mul_neg,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp only [Finset.mul_sum]
    simp only [mul_left_comm (2 : ℝ), mul_assoc]
    ring
  have xg (α : Fin dA) :
      fderiv ℝ (fA a α) (t, z) (1, 0) =
        (∑ β : Fin dS × Fin n, cd a (t, z) α β * d β) +
        (∑ β : Fin dH, ch a (t, z) α β * fH a β (t, z)) +
        (∑ β : Fin dA, ca a (t, z) α β * fA a β (t, z)) +
        (∑ β : Fin dS, cs a (t, z) α β * fS a β (t, z)) := by
    let T : (Fin n → Fin n → Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := combine a (t, z) α
        map_add' := by
          intro u v
          simp only [combine, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro r v
          simp only [combine, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
            Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          apply Finset.sum_congr rfl
          intro j hj
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro k hk
          ring }
    have aJ9 : fderiv ℝ (fA a α) (t, z) (1, 0) = T lower := by
      rw [jjM]
      dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk, combine]
      apply Finset.sum_congr rfl
      intro l hl
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [vT8]
      simp only [jG]
      change theta α l j i * (EuclideanSpace.proj l)
        (GF.inverse (∑ k : Fin n, lower i j k • EuclideanSpace.proj k)) = _
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      change theta α l j i *
        (lower i j k * ((jHT F.metric a (t, z)).inverse (EuclideanSpace.proj k)) l) = _
      ring
    rw [aJ9]
    dsimp only [lower]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    change (∑ β : Fin dS × Fin n, d β * cd a (t, z) α β) +
      (∑ β : Fin dH, fH a β (t, z) * ch a (t, z) α β) +
      (∑ β : Fin dA, fA a β (t, z) * ca a (t, z) α β) +
      (∑ β : Fin dS, fS a β (t, z) * cs a (t, z) α β) = _
    simp only [mul_comm]
  have aRM {I D : Type} [Fintype I] [Fintype D]
      (c : I → D → ℝ) (u : I → ℝ) (v : D → ℝ)
      {δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
      (hc : (∑ i, ∑ j, (c i j) ^ 2) ≤ B) :
      (∑ i, 2 * u i * (∑ j, c i j * v j)) ≤
        δ * (∑ j, (v j) ^ 2) + (B / δ) * (∑ i, (u i) ^ 2) := by
    let U₂ := ∑ i, (u i) ^ 2
    let V₂ := ∑ j, (v j) ^ 2
    let P := ∑ i, u i * (∑ j, c i j * v j)
    have hU : 0 ≤ U₂ := by dsimp [U₂]; positivity
    have hV : 0 ≤ V₂ := by dsimp [V₂]; positivity
    have mD : P ^ 2 ≤ U₂ * (∑ i, (∑ j, c i j * v j) ^ 2) := by
      simpa only [mul_comm] using (Finset.sum_mul_sq_le_sq_mul_sq
        (s := Finset.univ) (f := u) (g := fun i => ∑ j, c i j * v j))
    have hcoeff : (∑ i, (∑ j, c i j * v j) ^ 2) ≤ B * V₂ := by
      calc
        _ ≤ ∑ i, (∑ j, (c i j) ^ 2) * V₂ := by
          apply Finset.sum_le_sum
          intro i hi
          simpa only [mul_comm] using (Finset.sum_mul_sq_le_sq_mul_sq
            (s := Finset.univ) (f := c i) (g := v))
        _ = (∑ i, ∑ j, (c i j) ^ 2) * V₂ := by rw [← Finset.sum_mul]
        _ ≤ B * V₂ := mul_le_mul_of_nonneg_right hc hV
    have hP : 2 * P ≤ δ * V₂ + (B / δ) * U₂ := by
      by_cases hV0 : V₂ = 0
      · have hP0 : P = 0 := by
          have hnorm : ∑ i, (∑ j, c i j * v j) ^ 2 = 0 := by
            exact le_antisymm (by simpa [hV0] using hcoeff) (by positivity)
          have hi : ∀ i, ∑ j, c i j * v j = 0 := by
            intro i
            exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
              (s := Finset.univ) (fun i _ => sq_nonneg (∑ j, c i j * v j))).mp hnorm
                i (Finset.mem_univ i))
          simp [P, hi]
        simp only [hV0, hP0, mul_zero, zero_add]
        exact mul_nonneg (div_nonneg hB (le_of_lt hδ)) hU
      · have hVp : 0 < V₂ := lt_of_le_of_ne hV (Ne.symm hV0)
        have hY : 2 * P ≤ δ * V₂ + P ^ 2 / (δ * V₂) := by
          have hh := sq_nonneg (δ * V₂ - P)
          field_simp
          nlinarith
        have hQ : P ^ 2 / (δ * V₂) ≤ (B / δ) * U₂ := by
          apply (div_le_iff₀ (mul_pos hδ hVp)).mpr
          calc
            P ^ 2 ≤ U₂ * (∑ i, (∑ j, c i j * v j) ^ 2) := mD
            _ ≤ U₂ * (B * V₂) := mul_le_mul_of_nonneg_left hcoeff hU
            _ = (B / δ) * U₂ * (δ * V₂) := by field_simp
        exact hY.trans (by nlinarith)
    simpa [U₂, V₂, P, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hP
  let jHY : Fin dA → Fin dH ⊕ (Fin dA ⊕ Fin dS) → ℝ := fun α =>
    Sum.elim (ch a (t, z) α) (Sum.elim (ca a (t, z) α) (cs a (t, z) α))
  let o5H : Fin dH ⊕ (Fin dA ⊕ Fin dS) → ℝ :=
    Sum.elim (fun β => fH a β (t, z))
      (Sum.elim (fun β => fA a β (t, z)) (fun β => fS a β (t, z)))
  have hcoeff := a34 a ha (show (t, z) ∈ K ×ˢ Q a from ⟨interior_subset ht, hz⟩)
  have ae4f : 0 ≤ ∑ α : Fin dA, ∑ β : Fin dS × Fin n, (cd a (t, z) α β) ^ 2 := by
    positivity
  have ae4g : 0 ≤ ∑ α : Fin dA, ∑ β : Fin dH, (ch a (t, z) α β) ^ 2 := by
    positivity
  have ae4h : 0 ≤ ∑ α : Fin dA, ∑ β : Fin dA, (ca a (t, z) α β) ^ 2 := by
    positivity
  have ae4i : 0 ≤ ∑ α : Fin dA, ∑ β : Fin dS, (cs a (t, z) α β) ^ 2 := by
    positivity
  have hcD : (∑ α : Fin dA, ∑ β : Fin dS × Fin n, (cd a (t, z) α β) ^ 2) ≤ B := by
    dsimp only [gBm] at hcoeff
    linarith
  have hcR : (∑ α : Fin dA, ∑ β, (jHY α β) ^ 2) ≤ B := by
    simp only [jHY, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib]
    dsimp only [gBm] at hcoeff
    linarith
  have aCM := aRM (cd a (t, z)) (fun α => fA a α (t, z)) d hε hB hcD
  have o5I := aRM jHY (fun α => fA a α (t, z)) o5H
    (δ := 1) (by norm_num) hB hcR
  simp only [jHY, o5H, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    one_mul, div_one, ← add_assoc] at o5I
  have vUl : (∑ α : Fin dA, 2 * fA a α (t, z) *
      fderiv ℝ (fA a α) (t, z) (1, 0)) =
      (∑ α : Fin dA, 2 * fA a α (t, z) *
        (∑ β : Fin dS × Fin n, cd a (t, z) α β * d β)) +
      (∑ α : Fin dA, 2 * fA a α (t, z) *
        ((∑ β : Fin dH, ch a (t, z) α β * fH a β (t, z)) +
          (∑ β : Fin dA, ca a (t, z) α β * fA a β (t, z)) +
          (∑ β : Fin dS, cs a (t, z) α β * fS a β (t, z)))) := by
    simp only [xg, mul_add, Finset.sum_add_distrib]
    ring
  have hH0 : 0 ≤ ∑ β : Fin dH, (fH a β (t, z)) ^ 2 := by positivity
  have hA0 : 0 ≤ ∑ β : Fin dA, (fA a β (t, z)) ^ 2 := by positivity
  have hS0 : 0 ≤ ∑ β : Fin dS, (fS a β (t, z)) ^ 2 := by positivity
  have hden : (∑ β : Fin dA, (fA a β (t, z)) ^ 2) ≤
      (∑ β : Fin dH, (fH a β (t, z)) ^ 2) +
        (∑ β : Fin dA, (fA a β (t, z)) ^ 2) +
        (∑ β : Fin dS, (fS a β (t, z)) ^ 2) := by linarith
  have ae4j : 0 ≤ (∑ β : Fin dH, (fH a β (t, z)) ^ 2) +
      (∑ β : Fin dA, (fA a β (t, z)) ^ 2) +
      (∑ β : Fin dS, (fS a β (t, z)) ^ 2) := by positivity
  have d3Y := mul_le_mul (div_le_div_of_nonneg_right
      (show B ≤ B + 1 by linarith) (le_of_lt hε)) hden hA0
    (by positivity : 0 ≤ (B + 1) / ε)
  have aSD := mul_le_mul_of_nonneg_left hden hB
  change (∑ α : Fin dA, 2 * fA a α (t, z) *
      fderiv ℝ (fA a α) (t, z) (1, 0)) ≤
    ε * (∑ β : Fin dS, ∑ j : Fin n,
      (fderiv ℝ (fun q => fS a β (t, q)) z (EuclideanSpace.single j 1)) ^ 2) +
      ((B + 1) / ε + (B + 1)) *
        ((∑ β : Fin dH, (fH a β (t, z)) ^ 2) +
          (∑ β : Fin dA, (fA a β (t, z)) ^ 2) +
          (∑ β : Fin dS, (fS a β (t, z)) ^ 2))
  rw [vUl]
  have oR : (∑ β : Fin dS × Fin n, (d β) ^ 2) =
      ∑ β : Fin dS, ∑ j : Fin n,
        (fderiv ℝ (fun q => fS a β (t, q)) z (EuclideanSpace.single j 1)) ^ 2 := by
    simp only [d, Fintype.sum_prod_type]
  rw [oR] at aCM
  nlinarith only [aCM, o5I, d3Y, aSD]
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1600000
open scoped Manifold ContDiff Bundle BigOperators Topology Matrix
noncomputable section
universe u
namespace PoincareMT.anS
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
def btI {g background : RiemannianMetric n M}
    (D : aO g) (B : aO background)
    (x : M) : Qb (𝓡 n) x :=
  let e := g.orthonormalBasis x
  ∑ r, CovariantDerivative.difference D.connection B.connection x (e r) (e r)
theorem jH5
    {g background : RiemannianMetric n M}
    (D : aO g) (B : aO background)
    {Y : (y : M) → Qb (𝓡 n) y} {x : M}
    (hY : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) (T% Y) x)
    (v : Qb (𝓡 n) x) :
    CovariantDerivative.difference D.connection B.connection x (Y x) v =
      D.connection Y x v - B.connection Y x v := by
  have h := IsCovariantDerivativeOn.difference_apply
    D.connection.isCovariantDerivativeOnUniv B.connection.isCovariantDerivativeOnUniv
    (Set.mem_univ x) hY
  simpa only [CovariantDerivative.difference, ContinuousLinearMap.sub_apply] using
    congrArg (fun L : Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x => L v) h
theorem jH6
    {g background : RiemannianMetric n M}
    (D : aO g) (B : aO background)
    (F : Fin n → (y : M) → Qb (𝓡 n) y) (x : M)
    (b : Module.Basis (Fin n) ℝ (Qb (𝓡 n) x))
    (hpoint : ∀ a, F a x = b a) :
    btI D B x =
      ∑ a, ∑ c, (aq6 g F x).value⁻¹ a c •
        CovariantDerivative.difference D.connection B.connection x (F c x) (F a x) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := CovariantDerivative.difference D.connection B.connection x
  have acN : Matrix.gram ℝ b = (aq6 g F x).value := by
    ext a c
    change g.inner x (b a) (b c) = g.inner x (F a x) (F c x)
    rw [hpoint a, hpoint c]
  calc
    btI D B x =
        ∑ a, ∑ c, (Matrix.gram ℝ b)⁻¹ a c • A (b c) (b a) :=
      o8l (g.orthonormalBasis x) b A.flip
    _ = _ := by
      rw [acN]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      rw [hpoint a, hpoint c]
theorem v1E
    {g background : RiemannianMetric n M}
    (D : aO g) (B : aO background)
    (F : Fin n → (y : M) → Qb (𝓡 n) y) {x : M}
    (b : Module.Basis (Fin n) ℝ (Qb (𝓡 n) x))
    (hpoint : ∀ a, F a x = b a)
    (hF : ∀ a, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) (T% (F a)) x)
    (a3X : ∀ a c, VectorField.mlieBracket (𝓡 n) (F a) (F c) x = 0)
    (k : Fin n) :
    b.repr (btI D B x) k =
      cSg (aq6 background F x) (aq6 g F x) k := by
  change b.coord k (btI D B x) = _
  rw [jH6 D B F x b hpoint]
  simp only [map_sum, map_smul, smul_eq_mul]
  unfold cSg
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [jH5 D B (hF c), map_sub]
  simp only [Module.Basis.coord_apply]
  rw [lA9 D F b hpoint hF a3X k a c,
    lA9 B F b hpoint hF a3X k a c]
theorem v1F
    {g background : RiemannianMetric n M}
    (D : aO g) (B : aO background)
    (F : Fin n → (y : M) → Qb (𝓡 n) y) {x : M}
    (b : Module.Basis (Fin n) ℝ (Qb (𝓡 n) x))
    (hpoint : ∀ a, F a x = b a)
    (hF : ∀ a, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) (T% (F a)) x)
    (a3X : ∀ a c, VectorField.mlieBracket (𝓡 n) (F a) (F c) x = 0) :
    btI D B x =
      ∑ k, cSg (aq6 background F x) (aq6 g F x) k • F k x := by
  calc
    btI D B x =
        ∑ k, b.repr (btI D B x) k • b k :=
      (b.sum_repr _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [v1E D B F b hpoint hF a3X k,
        hpoint k]
theorem o8m
    {g background : RiemannianMetric n M}
    (D : aO g) (B : aO background) (p : M)
    {x : M} (hx : x ∈ (chartAt E p).source) :
    btI D B x =
      ∑ k, cSg (aq6 background (oX p) x)
        (aq6 g (oX p) x) k • oX p k x := by
  exact v1F D B (oX p) (boQ p x hx)
    (bMh p x hx)
    (fun k => ((aXO p k).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hx)).mdifferentiableAt (by simp))
    (jIC p x hx)
end PoincareMT.anS
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000
open scoped Manifold ContDiff BigOperators Matrix.Norms.Elementwise Topology
open Set
noncomputable section
universe u
namespace PoincareMT.anS
variable {n : ℕ}
theorem v5A :
    Jc (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
      quadratic p.1 p.2) := by
  unfold quadratic
  fun_prop
theorem v5B (G : Matrix (Fin n) (Fin n) ℝ)
    (a : ℝ) (xi : Fin n → ℝ) :
    quadratic G (a • xi) = a ^ 2 * quadratic G xi := by
  simp only [quadratic, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem v5C {X : Type*} [Qc X]
    (G : X → Matrix (Fin n) (Fin n) ℝ) {K : Set X} (hK : Qm K)
    (hG : Qs G K) (hpos : ∀ x ∈ K, (G x).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ xi : Fin n → ℝ,
      c * ‖xi‖ ^ 2 ≤ quadratic (G x) xi := by
  let S := K ×ˢ Metric.sphere (0 : Fin n → ℝ) 1
  have hS : Qm S := hK.prod (isCompact_sphere _ _)
  have hcoeff : Qs (fun p : X × (Fin n → ℝ) => G p.1) S :=
    hG.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hQ : Qs (fun p : X × (Fin n → ℝ) => quadratic (G p.1) p.2) S :=
    v5A.comp_continuousOn
      (hcoeff.prodMk continuous_snd.continuousOn)
  have mo : ∀ p ∈ S, 0 < quadratic (G p.1) p.2 := by
    intro p hp
    apply vYc (G p.1) (hpos p.1 hp.1)
    intro hzero
    have hn : ‖p.2‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hp.2
    simp only [hzero, norm_zero] at hn
    norm_num at hn
  obtain ⟨c, hc, hbound⟩ := hS.exists_forall_le' hQ mo
  refine ⟨c, hc, ?_⟩
  intro x hx xi
  by_cases hxi : xi = 0
  · simp [hxi, quadratic]
  let eta : Fin n → ℝ := ‖xi‖⁻¹ • xi
  have jh : eta ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    simpa only [eta, Metric.mem_sphere, dist_zero_right, RCLike.ofReal_real_eq_id, id_eq] using
      (norm_smul_inv_norm (𝕜 := ℝ) hxi)
  have jg : ‖xi‖ • eta = xi := by
    dsimp only [eta]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hxi) xi
  have hhom := v5B (G x) ‖xi‖ eta
  rw [jg] at hhom
  calc
    c * ‖xi‖ ^ 2 ≤ quadratic (G x) eta * ‖xi‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hbound (x, eta) ⟨hx, jh⟩) (sq_nonneg _)
    _ = quadratic (G x) xi := (mul_comm _ _).trans hhom.symm
theorem v5D {X : Type*} [Qc X]
    (G : X → Matrix (Fin n) (Fin n) ℝ) {K : Set X}
    (hG : Qs G K) (hpos : ∀ x ∈ K, (G x).PosDef) :
    Qs (fun x => (G x)⁻¹) K := by
  intro x hx
  exact (v5E (G x) (hpos x hx)).comp_continuousWithinAt
    (hG x hx)
theorem v5F {X : Type*} [Qc X]
    (G : X → Matrix (Fin n) (Fin n) ℝ) {K : Set X} (hK : Qm K)
    (hG : Qs G K) (hpos : ∀ x ∈ K, (G x).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ xi : Fin n → ℝ,
      c * ‖xi‖ ^ 2 ≤ quadratic (G x)⁻¹ xi :=
  v5C (fun x => (G x)⁻¹) hK
    (v5D G hG hpos) (fun x hx => (hpos x hx).inv)
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem v5G (g : RiemannianMetric n M) (p : M) :
    Qs (bTv g p) (extChartAt (𝓡 n) p).target := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact (il6 g p i j).continuousOn
theorem vXU (g : RiemannianMetric n M) (p : M)
    {K : Set E} (hK : Qm K) (hKU : K ⊆ (extChartAt (𝓡 n) p).target) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, ∀ xi : Fin n → ℝ,
      c * ‖xi‖ ^ 2 ≤ quadratic (bTv g p z)⁻¹ xi :=
  v5F (bTv g p) hK
    ((v5G g p).mono hKU)
    (fun z hz => lBo g p (hKU hz))
end PoincareMT.anS
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem oI5 {J : Set ℝ}
    (F : bY n M J) {s t K : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (hst : s ≤ t) (hK : 0 ≤ K)
    (hRm : ∀ τ ∈ Set.Icc s t, ∀ x : M, (F.connection τ).iQ x ≤ K)
    (x : M) (v : Qb (𝓡 n) x) :
    Real.exp (-2 * (n : ℝ) * K * (t - s)) * (F.metric s).inner x v v ≤
        (F.metric t).inner x v v ∧
      (F.metric t).inner x v v ≤
        Real.exp (2 * (n : ℝ) * K * (t - s)) * (F.metric s).inner x v v := by
  let q := fun τ ↦ (F.metric τ).inner x v v
  let c := 2 * (n : ℝ) * K
  have hJI : Set.Icc s t ⊆ J := F.interval.out hs ht
  have hq0 (τ : ℝ) : 0 ≤ q τ := by
    by_cases hv : v = 0
    · simp [q, hv]
    · exact (F.metric τ).pos x v hv |>.le
  have hqD (τ : ℝ) (hτ : τ ∈ Set.Icc s t) :
      Qw q (-2 * (F.connection τ).e4 x v v) (Set.Icc s t) τ :=
    (F.equation τ (hJI hτ) x v v).mono hJI
  have hBound (τ : ℝ) (hτ : τ ∈ Set.Icc s t) :
      -c * q τ ≤ -2 * (F.connection τ).e4 x v v ∧
        -2 * (F.connection τ).e4 x v v ≤ c * q τ := by
    have h := (aaH.cz7 (F.connection τ) x v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hRm τ hτ x) (Nat.cast_nonneg n)) (hq0 τ))
    have hnK : 0 ≤ (n : ℝ) * K := mul_nonneg (Nat.cast_nonneg n) hK
    have h0 := mul_nonneg hnK (hq0 τ)
    obtain ⟨hl, hu⟩ := abs_le.mp h
    dsimp only [c, q] at *
    constructor <;> nlinarith
  let p := fun τ ↦ Real.exp (c * (τ - s)) * q τ
  let m := fun τ ↦ Real.exp (-(c * (τ - s))) * q τ
  have hpD (τ : ℝ) (hτ : τ ∈ Set.Icc s t) :
      Qw p
        (Real.exp (c * (τ - s)) * (c * q τ - 2 * (F.connection τ).e4 x v v))
        (Set.Icc s t) τ := by
    convert! ((((hasDerivAt_id τ).sub_const s).const_mul c).exp.hasDerivWithinAt.mul
      (hqD τ hτ)) using 1
    dsimp only [id, Pi.neg_apply]
    ring
  have hmD (τ : ℝ) (hτ : τ ∈ Set.Icc s t) :
      Qw m
        (Real.exp (-(c * (τ - s))) * (-2 * (F.connection τ).e4 x v v - c * q τ))
        (Set.Icc s t) τ := by
    convert! (((((hasDerivAt_id τ).sub_const s).const_mul c).neg.exp.hasDerivWithinAt).mul
      (hqD τ hτ)) using 1
    dsimp only [id, Pi.neg_apply]
    ring
  have hp : MonotoneOn p (Set.Icc s t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (fun τ hτ ↦ (hpD τ hτ).continuousWithinAt)
      (fun τ hτ ↦ (hpD τ (interior_subset hτ)).mono interior_subset)
    intro τ hτ
    apply mul_nonneg (Real.exp_pos _).le
    have h := (hBound τ (interior_subset hτ)).1
    linarith
  have hm : AntitoneOn m (Set.Icc s t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
      (fun τ hτ ↦ (hmD τ hτ).continuousWithinAt)
      (fun τ hτ ↦ (hmD τ (interior_subset hτ)).mono interior_subset)
    intro τ hτ
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have h := (hBound τ (interior_subset hτ)).2
    linarith
  have hp' : q s ≤ Real.exp (c * (t - s)) * q t := by
    simpa only [p, sub_self, mul_zero, Real.exp_zero, one_mul] using
      hp ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hm' : Real.exp (-(c * (t - s))) * q t ≤ q s := by
    simpa only [m, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul] using
      hm ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  constructor
  · have h := mul_le_mul_of_nonneg_left hp' (Real.exp_pos (-(c * (t - s)))).le
    have he : Real.exp (-(c * (t - s))) * Real.exp (c * (t - s)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← mul_assoc, he, one_mul] at h
    simpa only [c, q, neg_mul] using h
  · have h := mul_le_mul_of_nonneg_left hm' (Real.exp_pos (c * (t - s))).le
    have he : Real.exp (c * (t - s)) * Real.exp (-(c * (t - s))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← mul_assoc, he, one_mul] at h
    exact h
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
open Set MeasureTheory
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem jAY {J : Set ℝ}
    (F : bY n M J) {s t K : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) (hK : 0 ≤ K)
    (x : M)
    (hRm : ∀ τ ∈ Icc s t, (F.connection τ).iQ x ≤ K)
    (v : Qb (𝓡 n) x) :
    Real.exp (-2 * (n : ℝ) * K * (t - s)) *
        (F.metric s).inner x v v ≤ (F.metric t).inner x v v ∧
      (F.metric t).inner x v v ≤
        Real.exp (2 * (n : ℝ) * K * (t - s)) * (F.metric s).inner x v v := by
  let q := fun τ ↦ (F.metric τ).inner x v v
  let c := 2 * (n : ℝ) * K
  have hJI : Set.Icc s t ⊆ J := F.interval.out hs ht
  have hq0 (τ : ℝ) : 0 ≤ q τ := by
    by_cases hv : v = 0
    · simp [q, hv]
    · exact (F.metric τ).pos x v hv |>.le
  have hqD (τ : ℝ) (hτ : τ ∈ Set.Icc s t) :
      Qw q (-2 * (F.connection τ).e4 x v v) (Set.Icc s t) τ :=
    (F.equation τ (hJI hτ) x v v).mono hJI
  have hBound (τ : ℝ) (hτ : τ ∈ Set.Icc s t) :
      -c * q τ ≤ -2 * (F.connection τ).e4 x v v ∧
        -2 * (F.connection τ).e4 x v v ≤ c * q τ := by
    have h := (cz7 (F.connection τ) x v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hRm τ hτ) (Nat.cast_nonneg n)) (hq0 τ))
    have hnK : 0 ≤ (n : ℝ) * K := mul_nonneg (Nat.cast_nonneg n) hK
    have h0 := mul_nonneg hnK (hq0 τ)
    obtain ⟨hl, hu⟩ := abs_le.mp h
    dsimp only [c, q] at *
    constructor <;> nlinarith
  let p := fun τ ↦ Real.exp (c * (τ - s)) * q τ
  let m := fun τ ↦ Real.exp (-(c * (τ - s))) * q τ
  have hpD (τ : ℝ) (hτ : τ ∈ Set.Icc s t) :
      Qw p
        (Real.exp (c * (τ - s)) * (c * q τ - 2 * (F.connection τ).e4 x v v))
        (Set.Icc s t) τ := by
    convert! ((((hasDerivAt_id τ).sub_const s).const_mul c).exp.hasDerivWithinAt.mul
      (hqD τ hτ)) using 1
    dsimp only [id, Pi.neg_apply]
    ring
  have hmD (τ : ℝ) (hτ : τ ∈ Set.Icc s t) :
      Qw m
        (Real.exp (-(c * (τ - s))) * (-2 * (F.connection τ).e4 x v v - c * q τ))
        (Set.Icc s t) τ := by
    convert! (((((hasDerivAt_id τ).sub_const s).const_mul c).neg.exp.hasDerivWithinAt).mul
      (hqD τ hτ)) using 1
    dsimp only [id, Pi.neg_apply]
    ring
  have hp : MonotoneOn p (Set.Icc s t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (fun τ hτ ↦ (hpD τ hτ).continuousWithinAt)
      (fun τ hτ ↦ (hpD τ (interior_subset hτ)).mono interior_subset)
    intro τ hτ
    apply mul_nonneg (Real.exp_pos _).le
    have h := (hBound τ (interior_subset hτ)).1
    linarith
  have hm : AntitoneOn m (Set.Icc s t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t)
      (fun τ hτ ↦ (hmD τ hτ).continuousWithinAt)
      (fun τ hτ ↦ (hmD τ (interior_subset hτ)).mono interior_subset)
    intro τ hτ
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have h := (hBound τ (interior_subset hτ)).2
    linarith
  have hp' : q s ≤ Real.exp (c * (t - s)) * q t := by
    simpa only [p, sub_self, mul_zero, Real.exp_zero, one_mul] using
      hp ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hm' : Real.exp (-(c * (t - s))) * q t ≤ q s := by
    simpa only [m, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul] using
      hm ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  constructor
  · have h := mul_le_mul_of_nonneg_left hp' (Real.exp_pos (-(c * (t - s)))).le
    have he : Real.exp (-(c * (t - s))) * Real.exp (c * (t - s)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [← mul_assoc, he, one_mul] at h
    simpa only [c, q, neg_mul] using h
  · have h := mul_le_mul_of_nonneg_left hm' (Real.exp_pos (c * (t - s))).le
    have he : Real.exp (c * (t - s)) * Real.exp (-(c * (t - s))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← mul_assoc, he, one_mul] at h
    exact h
theorem tangentNorm_comparison_at_of_curvature_bound {J : Set ℝ}
    (F : bY n M J) {s t K : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) (hK : 0 ≤ K)
    (x : M)
    (hRm : ∀ τ ∈ Icc s t, (F.connection τ).iQ x ≤ K)
    (v : Qb (𝓡 n) x) :
    Real.exp (-(n : ℝ) * K * (t - s)) *
        (F.metric s).cV x v ≤ (F.metric t).cV x v ∧
      (F.metric t).cV x v ≤
        Real.exp ((n : ℝ) * K * (t - s)) * (F.metric s).cV x v := by
  have h := jAY F hs ht hst hK x hRm v
  have hN (g : RiemannianMetric n M) : 0 ≤ g.cV x v := Real.sqrt_nonneg _
  have hsq (g : RiemannianMetric n M) :
      (g.cV x v) ^ 2 = g.inner x v v := by
    apply Real.sq_sqrt
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have nW :
      (Real.exp (-(n : ℝ) * K * (t - s)) * (F.metric s).cV x v) ^ 2 ≤
        ((F.metric t).cV x v) ^ 2 := by
    calc
      _ = Real.exp (-2 * (n : ℝ) * K * (t - s)) * (F.metric s).inner x v v := by
        rw [mul_pow, hsq, pow_two, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by simpa only [hsq] using h.1
  have apz :
      ((F.metric t).cV x v) ^ 2 ≤
        (Real.exp ((n : ℝ) * K * (t - s)) * (F.metric s).cV x v) ^ 2 := by
    calc
      _ ≤ Real.exp (2 * (n : ℝ) * K * (t - s)) * (F.metric s).inner x v v := by
        simpa only [hsq] using h.2
      _ = _ := by
        rw [mul_pow, hsq, pow_two, ← Real.exp_add]
        congr 2
        ring
  have lGj := mul_nonneg (Real.exp_pos (-(n : ℝ) * K * (t - s))).le (hN (F.metric s))
  have wkF := mul_nonneg (Real.exp_pos ((n : ℝ) * K * (t - s))).le (hN (F.metric s))
  constructor <;> nlinarith only [nW, apz, lGj, wkF, hN (F.metric t)]
theorem uXg
    {T K α r : ℝ} (F : bY n M (Icc 0 T))
    (hK : 0 < K) (hT0 : 0 ≤ T) (hT : T ≤ α / K) (p : M)
    (hRm : ∀ t ∈ Icc 0 T, ∀ x ∈ (F.metric 0).ball p r,
      (F.connection t).iQ x ≤ K)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    {x : M} (hx : x ∈ (F.metric 0).ball p r)
    (v : Qb (𝓡 n) x) :
    (F.metric 0).cV x v ≤
        Real.exp ((n : ℝ) * α) * (F.metric t).cV x v ∧
      (F.metric t).cV x v ≤
        Real.exp ((n : ℝ) * α) * (F.metric 0).cV x v := by
  have h := tangentNorm_comparison_at_of_curvature_bound F ⟨le_rfl, hT0⟩ ht ht.1 hK.le x
    (fun τ hτ => hRm τ ⟨hτ.1, hτ.2.trans ht.2⟩ x hx) v
  simp only [sub_zero] at h
  have hKt : K * t ≤ α := by
    have hTK : T * K ≤ α := (le_div_iff₀ hK).mp hT
    nlinarith [mul_le_mul_of_nonneg_left ht.2 hK.le]
  have hexp : Real.exp ((n : ℝ) * K * t) ≤ Real.exp ((n : ℝ) * α) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hKt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hN (g : RiemannianMetric n M) : 0 ≤ g.cV x v := Real.sqrt_nonneg _
  constructor
  · have hrev := mul_le_mul_of_nonneg_left h.1 (Real.exp_pos ((n : ℝ) * K * t)).le
    have he : Real.exp ((n : ℝ) * K * t) * Real.exp (-(n : ℝ) * K * t) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1; congr 1; ring
    rw [← mul_assoc, he, one_mul] at hrev
    exact hrev.trans (mul_le_mul_of_nonneg_right hexp (hN (F.metric t)))
  · exact h.2.trans (mul_le_mul_of_nonneg_right hexp (hN (F.metric 0)))
private theorem aUb
    (g : RiemannianMetric n M) (γ : ℝ → M) (a b : ℝ) :
    g.pathELength γ a b =
      ∫⁻ u in Icc a b,
        ENNReal.ofReal (g.cV (γ u)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.pathELength (𝓡 n) γ a b = _
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro u _
  dsimp only
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl
theorem dxh
    (g h : RiemannianMetric n M) {U : Set M} {C a b : ℝ}
    (hC : 0 ≤ C)
    (hcomp : ∀ x ∈ U, ∀ v : Qb (𝓡 n) x,
      g.cV x v ≤ C * h.cV x v)
    (γ : ℝ → M) (hU : MapsTo γ (Icc a b) U) :
    g.pathELength γ a b ≤ ENNReal.ofReal C * h.pathELength γ a b := by
  rw [aUb, aUb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro u hu
  calc
    _ ≤ ENNReal.ofReal (C * h.cV (γ u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1)) :=
      ENNReal.ofReal_le_ofReal (hcomp _ (hU hu) _)
    _ = _ := ENNReal.ofReal_mul hC
theorem dA9 [T2Space M]
    (g : RiemannianMetric n M) (p : M) {r : ℝ} (hr : 0 < r) :
    closure (g.ball p (r / 2)) ⊆ g.ball p r := by
  letI : Qt M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  letI : PseudoEMetricSpace M := .ofRiemannianMetric (𝓡 n) M
  have hcont : Jc (fun y => g.edist p y) :=
    continuous_const.edist continuous_id
  have hclosed : IsClosed {y | g.edist p y ≤ ENNReal.ofReal (r / 2)} := by
    exact isClosed_le hcont continuous_const
  have kF : g.ball p (r / 2) ⊆ {y | g.edist p y ≤ ENNReal.ofReal (r / 2)} := by
    intro y hy
    change g.edist p y < ENNReal.ofReal (r / 2) at hy
    exact le_of_lt hy
  have hcl : closure (g.ball p (r / 2)) ⊆
      {y | g.edist p y ≤ ENNReal.ofReal (r / 2)} :=
    closure_minimal kF hclosed
  intro y hy
  change g.edist p y < ENNReal.ofReal r
  exact (hcl hy).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hr).2 (by linarith))
end PoincareMT.aaH
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local instance afro :
    Qf (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afrp :
    Qo ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance weightedJacobiIdentitiesBilinGroup :
    Qf (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afrq :
    Qo ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afrr :
    Qf (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afrs :
    Qo ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedSpace
local instance afrt :
    Qf (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)) := ContinuousLinearMap.toNormedAddCommGroup
local instance afru :
    Qo ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)) := ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 1600000 in
theorem qbT {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hC : UniqueDiffOn ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (v w : Qa ℝ (Fin n)) :
    j2q (aEa F T x C (s, extChartAt (𝓡 n) x y))
        (auF C (extChartAt (𝓡 n) x).target
          (ay9 F T x) (s, extChartAt (𝓡 n) x y))
        (auF C (extChartAt (𝓡 n) x).target
          (auF C (extChartAt (𝓡 n) x).target
            (ay9 F T x)) (s, extChartAt (𝓡 n) x y)) v w =
      2 * s ^ 2 * (F.connection (T - s ^ 2)).k8
        (F.connection (T - s ^ 2)).aF y (oX x v y) (oX x w y) := by
  let e := extChartAt (𝓡 n) x
  let U := e.target
  let P := ay9 F T x
  let f := (F.connection (T - s ^ 2)).aF
  let f₀ := f ∘ e.symm
  have hU : IsOpen U := isOpen_extChartAt_target (I := 𝓡 n) x
  have hq : e y ∈ U := e.map_source (by simpa only [e, extChartAt_source] using hy)
  have hf : Qj (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f :=
    fun p ↦ mhQ F jo (htime s hs) p
  have hf₀ (q : Qa ℝ (Fin n)) (hq : q ∈ U) : Qh ℝ ∞ f₀ q :=
    (hf.contMDiffAt.comp q
      (((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) x) q hq).contMDiffAt
        (hU.mem_nhds hq))).contDiffAt
  have hP := cRW F jo T x htime
  have hD := btF hC hU P hP
  have fO (q : Qa ℝ (Fin n)) (hq : q ∈ U) :
      auF C U P (s, q) = (2 * s ^ 2) • fderiv ℝ f₀ q := by
    have hd := bdT hU P hP hs hq
    have abK : Qu (fun r ↦ P (s, r))
        ((2 * s ^ 2) • fderiv ℝ f₀ q) q := by
      convert ((hf₀ q hq).differentiableAt (by simp)).hasFDerivAt.const_smul (2 * s ^ 2)
        using 1 <;> rfl
    exact hd.unique abK
  have hfd : Ja ℝ (fderiv ℝ f₀) (e y) :=
    ((hf₀ (e y) hq).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have kJ : auF C U (auF C U P) (s, e y) =
      (2 * s ^ 2) • fderiv ℝ (fderiv ℝ f₀) (e y) := by
    have hd := bdT hU _ hD hs hq
    have abK : Qu (fun r ↦ auF C U P (s, r))
        ((2 * s ^ 2) • fderiv ℝ (fderiv ℝ f₀) (e y)) (e y) := by
      apply (hfd.hasFDerivAt.const_smul (2 * s ^ 2)).congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hq] with r hr
      exact fO r hr
    exact hd.unique abK
  change j2q (aEa F T x C (s, e y))
      (auF C U P (s, e y))
      (auF C U (auF C U P) (s, e y)) v w = _
  rw [qcT, fO (e y) hq, kJ,
    fQf, miO F T htime hy hs f hf]
  simp only [smul_apply, smul_eq_mul]
  dsimp only [f₀, f, e]
  ring
theorem yZJ {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hC : UniqueDiffOn ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (A v w : Qa ℝ (Fin n)) :
    ac9 F T x (s, extChartAt (𝓡 n) x y)
        (iEY (aEa F T x C (s, extChartAt (𝓡 n) x y))
          (auF C (extChartAt (𝓡 n) x).target
            (aEa F T x C) (s, extChartAt (𝓡 n) x y)) A v) w =
      (F.connection (T - s ^ 2)).jW y
        (oX x v y) (oX x A y) (oX x w y) (oX x A y) := by
  have hq : extChartAt (𝓡 n) x y ∈ (extChartAt (𝓡 n) x).target :=
    (extChartAt (𝓡 n) x).map_source (by simpa only [extChartAt_source] using hy)
  rw [qbS F jo T hC htime hy hs,
    lv6,
    j1X F T x hC htime hs hq,
    j1X F T x hC htime hs hq]
  simp only [fQf]
set_option maxHeartbeats 1200000 in
theorem gAf {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hC : UniqueDiffOn ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C)
    (hcl : (s, extChartAt (𝓡 n) x y) ∈
      closure (interior (C ×ˢ (extChartAt (𝓡 n) x).target)))
    (A v w : Qa ℝ (Fin n)) :
    cgI F T x C (s, extChartAt (𝓡 n) x y) A v w =
      -(F.connection (T - s ^ 2)).jW y
        (oX x v y) (oX x A y) (oX x w y) (oX x A y) +
      2 * s * cuc (F.connection (T - s ^ 2)) y
        (oX x A y) (oX x v y) (oX x w y) +
      2 * s ^ 2 * (F.connection (T - s ^ 2)).k8
        (F.connection (T - s ^ 2)).aF y (oX x v y) (oX x w y) -
      4 * s * aOD (F.connection (T - s ^ 2)) y
        (oX x v y) (oX x A y) (oX x w y) := by
  have hq : extChartAt (𝓡 n) x y ∈ (extChartAt (𝓡 n) x).target :=
    (extChartAt (𝓡 n) x).map_source (by simpa only [extChartAt_source] using hy)
  unfold cgI
  rw [jFU,
    yZJ F jo T hC htime hy hs,
    ← qcT,
    qbT F jo T hC htime hy hs,
    qbU F T x hC htime hs hq,
    qbV F jo T hC htime hy hs hcl]
  unfold cuc
  rw [j1R F jo T htime hy hs v w A,
    j1R F jo T htime hy hs w v A]
  ring
end PoincareMT.acL
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T τ₁ τ₂ : ℝ}
  {p : adA F T τ₁ τ₂}
set_option maxHeartbeats 1800000 in
theorem yWJ (V W : aqx F T τ₁ τ₂ p)
    (x : M) (η : ℝ → Qa ℝ (Fin n)) (hη : Jb ℝ ∞ η) (c : ℝ)
    (acg : ∀ s v, W.wJ s v = dVS V x η c (s, v))
    (hsrc : ∀ s ∈ abF τ₁ τ₂, s ∈ tsupport η →
      V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ abF τ₁ τ₂) :
    atq W s = atq V s +
      c • oX x (η s) (V.ac1 s) := by
  by_cases hsupport : s ∈ tsupport η
  swap
  · have aak : W.wJ s = V.wJ s := by
      funext v
      exact (acg s v).trans
        (iEh V x η c (z := (s, v)) hsupport)
    have cGc : η s = 0 := image_eq_zero_of_notMem_tsupport hsupport
    simp only [atq, cGc, oX, map_zero, smul_zero, add_zero]
    change jV (W.wJ s) 0 = jV (V.wJ s) 0
    rw [aak]
  have hx := hsrc s hs hsupport
  have hbase : W.ac1 s = V.ac1 s :=
    (acg s 0).trans (mif V x η c hsrc hs)
  have hxW : W.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
    rw [hbase]
    exact hx
  let U := bUq V x ∩
    drC V x η c ⁻¹' (extChartAt (𝓡 n) x).target
  have hU : IsOpen U := (j1V V x η hη c).continuousOn.isOpen_inter_preimage
    (cn5 V x) (isOpen_extChartAt_target (I := 𝓡 n) x)
  have hsV : (s, (0 : ℝ)) ∈ bUq V x :=
    ⟨V.aA2 ⟨hs, neg_neg_of_pos V.radius_pos, V.radius_pos⟩, hx⟩
  have hsU : (s, (0 : ℝ)) ∈ U := by
    refine ⟨hsV, ?_⟩
    simp only [mem_preimage, drC, zero_mul, zero_smul, add_zero, aDu]
    exact (extChartAt (𝓡 n) x).map_source
      (by simpa only [extChartAt_source, aqx.ac1] using hx)
  have iJ : ∀ᶠ v in 𝓝 (0 : ℝ), (s, v) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hsU)
  have heq : ((extChartAt (𝓡 n) x) ∘ W.wJ s) =ᶠ[𝓝 (0 : ℝ)]
      (fun v ↦ drC V x η c (s, v)) := by
    filter_upwards [iJ] with v hv
    simp only [Function.comp_apply]
    rw [acg s v, j1W V x η c (z := (s, v)) hv.1.2]
    exact (extChartAt (𝓡 n) x).right_inv hv.2
  have hdV := bCn (aDu V x)
    ((((cCX V x) (s, 0) hsV).contDiffAt
      ((cn5 V x).mem_nhds hsV)).differentiableAt (by simp))
  have d6O : Qr (fun v ↦ drC V x η c (s, v))
      (apJ (aDu V x) (s, 0) + c • η s) 0 := by
    have hdη : Qr (fun v : ℝ ↦ (v * c) • η s) (c • η s) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).mul_const c).smul_const (η s) using 1 <;>
        first | rfl | simp only [one_mul]
    exact hdV.add hdη
  have hdW := d6O.congr_of_eventuallyEq heq
  have hWs : (s, (0 : ℝ)) ∈ W.awH :=
    W.aA2 ⟨hs, neg_neg_of_pos W.radius_pos, W.radius_pos⟩
  have yWK := (((W.azM (s, 0) hWs).contMDiffAt
    (W.aKW.mem_nhds hWs)).mdifferentiableAt (by simp)).comp 0
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  calc
    atq W s = oX x
        (deriv ((extChartAt (𝓡 n) x) ∘ W.wJ s) 0) (W.ac1 s) :=
      (deD (α := W.wJ s) (s := 0) hxW yWK).symm
    _ = oX x (apJ (aDu V x) (s, 0) + c • η s)
        (V.ac1 s) := by rw [hdW.deriv, hbase]
    _ = oX x (apJ (aDu V x) (s, 0))
          (V.ac1 s) + c • oX x (η s) (V.ac1 s) := by
      simp only [oX, map_add, map_smul]
    _ = _ := by rw [gMd V hs hx]
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem y4t
    (G : alj F T iE p) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (ha : ∀ y : Qa ℝ (Fin n),
      G.toapa.action (apY (F.metric T) p y) τ /
        (2 * Real.sqrt τ) = ‖y‖ ^ 2)
    (x : Qa ℝ (Fin n))
    (acN : ∀ u v : Qa ℝ (Fin n),
      axQ (F.metric (T - τ)) (aym G τ) x u v =
        4 * τ * inner ℝ u v)
    (aqb : Function.Surjective
      (G.toapa.aGm (apY (F.metric T) p x) τ)) :
    jV (G.gamma (apY (F.metric T) p x)) τ =
      G.toapa.aGm (apY (F.metric T) p x) τ
        ((2 * τ)⁻¹ • apY (F.metric T) p x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let β := apY (F.metric T) p
  let q := G.gamma (β x) τ
  let D := G.toapa.aGm (β x) τ
  let U := jV (n := n) (G.gamma (β x)) τ
  let V := D ((2 * τ)⁻¹ • β x)
  have hpair (v : Qa ℝ (Fin n)) :
      (F.metric (T - τ)).inner q U (D (β v)) = 2 * inner ℝ x v :=
    y2v G hτ hmax ha x v
  have ads (v : Qa ℝ (Fin n)) :
      (F.metric (T - τ)).inner q V (D (β v)) = 2 * inner ℝ x v := by
    have h := acN ((2 * τ)⁻¹ • x) v
    change (F.metric (T - τ)).inner (aym G τ x)
      (mfderiv (𝓡 n) (𝓡 n) (aym G τ) x ((2 * τ)⁻¹ • x))
      (mfderiv (𝓡 n) (𝓡 n) (aym G τ) x v) = _ at h
    rw [ey4 G hτ hmax,
      ey4 G hτ hmax, drE,
      map_smul, inner_smul_left] at h
    change (F.metric (T - τ)).inner q V (D (β v)) = _ at h
    rw [h]
    simp only [conj_trivial]
    field_simp
    ring
  have k4F (w : Qb (𝓡 n) q) :
      (F.metric (T - τ)).inner q U w = (F.metric (T - τ)).inner q V w := by
    obtain ⟨W, hW⟩ := aqb w
    obtain ⟨v, hv⟩ := β.surjective W
    rw [← hW, ← hv]
    exact (hpair v).trans (ads v).symm
  change U = V
  by_contra hne
  have hpos := (F.metric (T - τ)).pos q (U - V) (sub_ne_zero.mpr hne)
  have hzero : (F.metric (T - τ)).inner q (U - V) (U - V) = 0 := by
    rw [map_sub]
    rw [(F.metric (T - τ)).symm q (U - V) U,
      (F.metric (T - τ)).symm q (U - V) V]
    exact sub_eq_zero.mpr (k4F (U - V))
  linarith only [hpos, hzero]
variable [ConnectedSpace M] [T3Space M] [Qx M] [BorelSpace M]
theorem y4g
    (hL : an6 F T iE) (akk : aKl F T iE)
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    {b : ℝ} (hb : 0 < b) (hbmax : b < iE)
    (heq : bjB F T p b = bFY n)
    (x : Qa ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) (hτb : τ < b) :
    jV (G.gamma (apY (F.metric T) p x)) τ =
      G.toapa.aGm (apY (F.metric T) p x) τ
        ((2 * τ)⁻¹ • apY (F.metric T) p x) := by
  have f0I := gMB hL akk G hmax hT ko
    acn hb hbmax hτ hτb.le heq
  have hsource := (j2w hL akk G hmax hT
    ko acn hτ (hτb.trans hbmax) f0I).1
  have hreg : (apY (F.metric T) p x, τ) ∈
      G.toapa.ahS := by
    have hx : x ∈ (aym G τ).source := hsource.symm ▸ mem_univ x
    simpa only [dGi, mem_ofPred_eq] using hx
  exact y4t G hτ (hτb.trans hbmax)
    (fun y ↦ y4s hL akk G hmax hT ko
      acn hb hbmax heq y hτ hτb) x
    (fun u v ↦ mj4 hL akk G hmax hT ko
      acn hb hbmax heq x u v hτ hτb) hreg.2.2
end PoincareMT.abG
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem zgf
    (D : aO g) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {a : ℝ}
    (ha : ∀ y, a < f y → 1 ≤ g.inner y (D.gradient f y) (D.gradient f y))
    {x : M} (hx : a < f x) (v : Qb (𝓡 n) x)
    (hv : mvfderiv (𝓡 n) f x v = 0) :
    g.inner x (D.connection (D.cih f) x v) v =
      D.k8 f x v v / g.inner x (D.gradient f x) (D.gradient f x) := by
  have hq : 0 < g.inner x (D.gradient f x) (D.gradient f x) := lt_of_lt_of_le
    (by norm_num) (ha x hx)
  have hn : Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (T% (D.aBx f)) x :=
    ((contDiffAt_inv ℝ hq.ne').contMDiffAt.comp x
      (g.bBL hf hf x)).smul_section (D.aH7 (hf x))
  have heq : D.cih f =ᶠ[𝓝 x] D.aBx f := by
    filter_upwards [(isOpen_lt continuous_const hf.continuous).mem_nhds hx] with y hy
    exact D.zgg f y (ha y hy)
  have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((D.mmO hf x).mdifferentiableAt (by simp))
    (hn.mdifferentiableAt (by simp)) (by simp) heq
  rw [congrArg (fun L => L v) hc]
  exact D.zgc (hf x) hq.ne' v hv
omit [Qe (𝓡 n) ∞ M] in
theorem zgh
    {f : M → ℝ} {Φ : ℝ → M → M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hs : Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ))
    {x : M} {t : ℝ}
    (hshift : (fun y => f (Φ t y)) =ᶠ[𝓝 x] fun y => f y + t)
    (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) f (Φ t x) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) =
      mvfderiv (𝓡 n) f x v := by
  have hF : Qj (𝓡 n) (𝓡 n) ∞ (Φ t) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have hc := mvfderiv_comp x ((hf _).mdifferentiableAt (by simp))
    ((hF x).mdifferentiableAt (by simp))
  have he : mvfderiv (𝓡 n) (f ∘ Φ t) x =
      mvfderiv (𝓡 n) (fun y => f y + t) x := by
    have heq : (f ∘ Φ t) =ᶠ[𝓝 x] (fun y => f y + t) := hshift
    unfold mvfderiv
    rw [heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)), heq.eq_of_nhds]
  rw [he, mvfderiv_fun_add ((hf x).mdifferentiableAt (by simp))
    mdifferentiableAt_const, mvfderiv_const, add_zero] at hc
  exact (congrArg (fun L => L v) hc).symm
theorem zgi
    (D : aO g) {f : M → ℝ} {Φ : ℝ → M → M}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ))
    (hΦ : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x)
      (D.cih f))
    {a : ℝ} (ha : ∀ y, a < f y → 1 ≤ g.inner y (D.gradient f y) (D.gradient f y))
    (x : M) (v : TangentSpace (𝓡 n) x) (t : ℝ) (hx : a < f (Φ t x))
    (aks : mvfderiv (𝓡 n) f (Φ t x) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) = 0) :
    let w := mfderiv (𝓡 n) (𝓡 n) (Φ t) x v
    HasDerivAt (fun s => g.inner (Φ s x)
      (mfderiv (𝓡 n) (𝓡 n) (Φ s) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ s) x v))
      (2 * D.k8 f (Φ t x) w w /
        g.inner (Φ t x) (D.gradient f (Φ t x)) (D.gradient f (Φ t x))) t := by
  have hd := D.qag
    (D.mmO hf) hs hΦ x v t
  dsimp only at hd ⊢
  rw [D.zgf hf ha hx _ aks] at hd
  convert! hd using 1
  ring
theorem zgj
    (D : aO g) {f : M → ℝ} {Φ : ℝ → M → M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hs : Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ))
    (hΦ : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x)
      (D.cih f))
    {a : ℝ} (ha : ∀ y, a < f y → 1 ≤ g.inner y (D.gradient f y) (D.gradient f y))
    (agQ : ∀ y, a < f y → ∀ w : Qb (𝓡 n) y,
      mvfderiv (𝓡 n) f y w = 0 → 0 ≤ D.k8 f y w w)
    {x : M} (v : Qb (𝓡 n) x) (hv : mvfderiv (𝓡 n) f x v = 0)
    {s t : ℝ} (tW : ∀ r ∈ Icc s t, a < f (Φ r x))
    (hshift : ∀ r ∈ Icc s t,
      (fun y => f (Φ r y)) =ᶠ[𝓝 x] fun y => f y + r) :
    MonotoneOn (fun r => g.inner (Φ r x)
      (mfderiv (𝓡 n) (𝓡 n) (Φ r) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ r) x v)) (Icc s t) := by
  have aks (r : ℝ) (hr : r ∈ Icc s t) : mvfderiv (𝓡 n) f (Φ r x)
      (mfderiv (𝓡 n) (𝓡 n) (Φ r) x v) = 0 :=
    (zgh hf hs (hshift r hr) v).trans hv
  have hd (r : ℝ) (hr : r ∈ Icc s t) :=
    D.zgi hf hs hΦ ha x v r
      (tW r hr) (aks r hr)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
  intro r hr
  rw [(hd r (interior_subset hr)).deriv]
  exact div_nonneg (mul_nonneg (by norm_num)
    (agQ _ (tW r (interior_subset hr)) _ (aks r (interior_subset hr))))
    ((by norm_num : (0 : ℝ) ≤ 1).trans (ha _ (tW r (interior_subset hr))))
theorem zgb
    (D : aO g) {f : M → ℝ} {Φ : ℝ → M → M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hs : Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ))
    (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x)
      (D.cih f))
    {a : ℝ} (ha : ∀ y, a < f y → 1 ≤ g.inner y (D.gradient f y) (D.gradient f y))
    (agQ : ∀ y, a < f y → ∀ w : Qb (𝓡 n) y,
      mvfderiv (𝓡 n) f y w = 0 → 0 ≤ D.k8 f y w w)
    {x : M} (hx : a < f x) (v : Qb (𝓡 n) x)
    (hv : mvfderiv (𝓡 n) f x v = 0) {t : ℝ} (ht : 0 ≤ t) :
    g.inner x v v ≤ g.inner (Φ t x)
      (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) := by
  have oW (y : M) (hy : a < f y) (r : ℝ) (hr : 0 ≤ r) : f (Φ r y) = f y + r := by
    have he := D.j3Z hf (hΦ y) ha
      (by simpa only [h0] using hy) (show a < f (Φ 0 y) + r by rw [h0]; linarith)
    simpa only [h0] using he
  have hm := D.zgj hf hs hΦ ha agQ v hv
    (s := 0) (t := t)
    (fun r hr => by rw [oW x hx r hr.1]; linarith [hr.1])
    (fun r hr => by
      filter_upwards [(isOpen_lt continuous_const hf.continuous).mem_nhds hx] with y hy
      exact oW y hy r hr.1)
  have hb := hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only at hb
  have hfun : Φ 0 = id := funext h0
  rw [hfun, mfderiv_id] at hb
  exact hb
end PoincareMT.aO
end
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
open Poincare.Geometry.Manifold.ahV
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin (n + 1))) M] [Qe (𝓡 (n + 1)) ∞ M]
  {g : RiemannianMetric (n + 1) M} (D : aO g) {f : M → ℝ}
  (hf : Qj (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  {a : ℝ} (ha : ∀ x, a < f x → 1 ≤ g.inner x (D.gradient f x) (D.gradient f x))
  {Φ : ℝ → M → M} (h0 : ∀ x, Φ 0 x = x)
  (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) (D.cih f))
  (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
  (hs : Qj (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞ (Function.uncurry Φ))
include ha h0 hΦ hadd hs
theorem zf9 {c d : ℝ} (hc : a < c) (hd : a < d) :
    let U := g.ahS hf
    let hreg := g.atu hf
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf U hreg n c
    letI := ahu hf U hreg n d
    ∃ e : akZ f U c ≃ₘ⟮𝓡 n, 𝓡 n⟯ akZ f U d,
      ∀ z, aai f U d (e z) = Φ (d - c) (aai f U c z) := by
  let U := g.ahS hf
  let hreg := g.atu hf
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf U hreg n c
  let := ahu hf U hreg n d
  have hshift (x : M) (t : ℝ) (hx : a < f x) (ht : a < f x + t) :
      f (Φ t x) = f x + t := by
    simpa only [h0 x] using D.j3Z hf (hΦ x) ha
      (by simpa only [h0 x] using hx) (by simpa only [h0 x] using ht)
  have hU (x : M) (hx : a < f x) : x ∈ U := by
    change 0 < Real.sqrt (g.inner x (D.gradient f x) (D.gradient f x))
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (ha x hx))
  have oW {r s : ℝ} (hr : a < r) (hs' : a < s) (x : M) (hx : f x = r) :
      f (Φ (s - r) x) = s := by
    rw [hshift x (s - r) (hx ▸ hr) (by rw [hx]; linarith), hx]
    ring
  let toD : akZ f U c → akZ f U d := fun z =>
    ⟨⟨Φ (d - c) (aai f U c z),
      hU _ (by rw [oW hc hd (aai f U c z) z.2]; exact hd)⟩,
      oW hc hd _ z.2⟩
  let toC : akZ f U d → akZ f U c := fun z =>
    ⟨⟨Φ (c - d) (aai f U d z),
      hU _ (by rw [oW hd hc (aai f U d z) z.2]; exact hc)⟩,
      oW hd hc _ z.2⟩
  refine ⟨{
    toFun := toD
    invFun := toC
    left_inv := ?_
    right_inv := ?_
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }, fun _ => rfl⟩
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    change Φ (c - d) (Φ (d - c) (aai f U c z)) = aai f U c z
    rw [← hadd, sub_add_sub_cancel, sub_self, h0]
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    change Φ (d - c) (Φ (c - d) (aai f U d z)) = aai f U d z
    rw [← hadd, sub_add_sub_cancel, sub_self, h0]
  · intro z
    apply (cxU hf n d U hreg toD z).mpr
    exact ((hs.comp (contMDiff_const.prodMk contMDiff_id))
      (aai f U c z)).comp z (aTb hf U hreg n c z)
  · intro z
    apply (cxU hf n c U hreg toC z).mpr
    exact ((hs.comp (contMDiff_const.prodMk contMDiff_id))
      (aai f U d z)).comp z (aTb hf U hreg n d z)
end PoincareMT.aO
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY.Splitting.MaximumPrinciple
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem vMA
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Ql (𝓡 n) (𝓡 n) ∞ f x) {t : ℝ} (ht : t ∈ J) :
    ContDiffWithinAt ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (g p.1).c7 f p.2)
      (J ×ˢ univ) (t, x) := by
  have hs := Poincare.Gluing.dOx hg hf ht
  have hc := ((contMDiffWithinAt_hom_bundle _).mp hs).2
  simp only [RiemannianMetric.dNh
    (n := n) (M := EuclideanSpace ℝ (Fin n)) (fun _ _ => rfl)] at hc
  have hid : ContMDiffWithinAt 𝓘(ℝ, ℝ × Qa ℝ (Fin n))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (p.1, p.2))
      (J ×ˢ univ) (t, x) :=
    contDiffWithinAt_fst.contMDiffWithinAt.prodMk contDiffWithinAt_snd.contMDiffWithinAt
  convert! (hc.comp (t, x) hid (fun _ hp => hp)).contDiffWithinAt using 1
theorem dSp {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J) (p : M) :
    Qn ℝ ∞
      (fun z : ℝ × Qa ℝ (Fin n) => cgN (g z.1) p z.2)
      (J ×ˢ (extChartAt (𝓡 n) p).target) := by
  intro z hz
  apply (vMA hg
    ((contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz.2)) hz.1).mono
  exact prod_mono_right (subset_univ _)
private theorem vMB
    {V E : Type*} [Qf V] [Qo ℝ V]
    [Qf E] [Qo ℝ E]
    {f : ℝ × V → E} {J : Set ℝ} {U : Set V}
    (hf : Qn ℝ ∞ f (J ×ˢ U)) (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U) :
    Qn ℝ ∞ (fun z : ℝ × V => fderiv ℝ (fun x => f (z.1, x)) z.2)
      (J ×ˢ U) := by
  have hd := (hf.fderivWithin (hJ.prod hU.uniqueDiffOn) (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ V))
  apply hd.congr
  intro z hz
  have hcomp := ((hf z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp z.2
    (((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)).hasFDerivWithinAt)
    (show MapsTo (fun x : V => (z.1, x)) U (J ×ˢ U) from fun _ hx => ⟨hz.1, hx⟩)
  exact (hcomp.hasFDerivAt (hU.mem_nhds hz.2)).fderiv
theorem o26 {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J) (p : M) :
    Qn ℝ ∞
      (fun z : ℝ × Qa ℝ (Fin n) => (cgN (g z.1) p z.2).inverse)
      (J ×ˢ (extChartAt (𝓡 n) p).target) := by
  intro z hz
  exact (((g z.1).aDh p hz.2).contDiffAt_map_inverse).comp_contDiffWithinAt
    z (dSp hg p z hz)
theorem vMk {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J) (hJ : UniqueDiffOn ℝ J) (p : M) :
    Qn ℝ ∞
      (fun z : ℝ × Qa ℝ (Fin n) => lyh (g z.1) p z.2)
      (J ×ˢ (extChartAt (𝓡 n) p).target) := by
  have hi := o26 hg p
  have hd := vMB (dSp hg p) hJ
    (isOpen_extChartAt_target p)
  have hf : Jb ℝ ∞ (fun A :
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (Qa ℝ (Fin n))
      (Qa ℝ (Fin n)) ℝ).contDiff
  have hf' : Jb ℝ ∞ (fun A :
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ => A.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (Qa ℝ (Fin n))
      (Qa ℝ (Fin n)) (Qa ℝ (Fin n) →L[ℝ] ℝ)).contDiff
  let E := Qa ℝ (Fin n)
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toLinearIsometry.toContinuousLinearMap
  change ContDiffOn ℝ ∞ (fun z : ℝ × E => ∑ i,
    ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E
      (cgN (g z.1) p z.2).inverse).comp
      ((2⁻¹ : ℝ) • (fderiv ℝ (cgN (g z.1) p) z.2 +
        (flipL.comp (fderiv ℝ (cgN (g z.1) p) z.2)).flip -
          flipL.comp (fderiv ℝ (cgN (g z.1) p) z.2).flip)))
      (EuclideanSpace.basisFun (Fin n) ℝ i)
      ((cgN (g z.1) p z.2).inverse (EuclideanSpace.proj i))) _
  fun_prop
end PoincareMT.bY.Splitting.MaximumPrinciple
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace
namespace PoincareMT.bY.Splitting.MaximumPrinciple
open Barrier
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def cuk (g : RiemannianMetric n M) (p : M)
    (y d : Qa ℝ (Fin n)) : ℝ :=
  ∑ i, ⟪d, (cgN g p y).inverse (EuclideanSpace.proj i)⟫_ℝ *
    ⟪d, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ
def eRc (g : RiemannianMetric n M) (p : M)
    (y : Qa ℝ (Fin n)) : ℝ :=
  ∑ i, ⟪EuclideanSpace.basisFun (Fin n) ℝ i,
    (cgN g p y).inverse (EuclideanSpace.proj i)⟫_ℝ
def fiL (g : RiemannianMetric n M) (p : M)
    (y d : Qa ℝ (Fin n)) : ℝ := -⟪d, lyh g p y⟫_ℝ
def eut (p : M) (rho C a : ℝ)
    (gamma : ℝ → Qa ℝ (Fin n)) (x : M) (t : ℝ) : ℝ :=
  cgO rho C a gamma t (extChartAt (𝓡 n) p x)
theorem o21 (p : M) (rho C a : ℝ)
    (gamma : ℝ → Qa ℝ (Fin n)) (t : ℝ) :
    Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => eut p rho C a gamma x t)
      (chartAt (Qa ℝ (Fin n)) p).source := by
  intro x hx
  exact ((contMDiffAt_iff_contDiffAt.mpr
    (jGI rho C a gamma t).contDiffAt).comp x
      (contMDiffAt_extChartAt' hx)).contMDiffWithinAt
omit [Qe (𝓡 n) ∞ M] in
theorem o22 (p : M) (rho C a : ℝ)
    {gamma : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    {velocity : Qa ℝ (Fin n)} (hg : Qr gamma velocity t) (x : M) :
    Qr (eut p rho C a gamma x)
      (gAM rho C a gamma t (extChartAt (𝓡 n) p x) velocity) t :=
  vL1 rho C a hg (extChartAt (𝓡 n) p x)
private theorem vL2 (rho C a : ℝ)
    (gamma : ℝ → Qa ℝ (Fin n)) (t : ℝ)
    (y v w : Qa ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (cgO rho C a gamma t)) y v w =
      ij2 rho C a gamma t y w v := by
  have hd : Ja ℝ (fderiv ℝ (cgO rho C a gamma t)) y :=
    ((jGI rho C a gamma t).fderiv_right
      (m := ∞) (by simp)).differentiable (by simp) y
  have h := vL3 rho C a gamma t y w v
  rw [fderiv_clm_apply hd (differentiableAt_const w)] at h
  simpa using h
theorem vL4 (g : RiemannianMetric n M) (p : M)
    (rho C a : ℝ) (gamma : ℝ → Qa ℝ (Fin n)) (t : ℝ)
    (y : Qa ℝ (Fin n)) :
    fQW g p (cgO rho C a gamma t) y =
      Real.exp (-C * (t - a)) *
        (4 * euu (bAH rho (gamma t) y) *
            cuk g p y (y - gamma t) -
          2 * doJ (bAH rho (gamma t) y) *
            (eRc g p y + fiL g p y (y - gamma t))) := by
  have hsum : (∑ i, fderiv ℝ (fderiv ℝ (cgO rho C a gamma t)) y
      (EuclideanSpace.basisFun (Fin n) ℝ i)
      ((cgN g p y).inverse (EuclideanSpace.proj i))) =
      Real.exp (-C * (t - a)) *
        (4 * euu (bAH rho (gamma t) y) *
          cuk g p y (y - gamma t) -
        2 * doJ (bAH rho (gamma t) y) * eRc g p y) := by
    simp only [vL2, ij2, cuk, eRc,
      mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold fQW
  rw [hsum, lyi]
  unfold gAN fiL
  ring
theorem vL5 {g : RiemannianMetric n M} (D : aO g)
    (p : M) (rho C a : ℝ) (gamma : ℝ → Qa ℝ (Fin n)) (t : ℝ)
    {x : M} (hx : x ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    D.laplacian (fun z => eut p rho C a gamma z t) x =
      fQW g p (cgO rho C a gamma t) (extChartAt (𝓡 n) p x) := by
  have hxs : x ∈ (extChartAt (𝓡 n) p).source := by simpa only [extChartAt_source] using hx
  have hy := (extChartAt (𝓡 n) p).map_source hxs
  have hi := (extChartAt (𝓡 n) p).left_inv hxs
  have hf := (o21 p rho C a gamma t).contMDiffAt
    ((chartAt (Qa ℝ (Fin n)) p).open_source.mem_nhds hx)
  have ab7 := vL6 D p hy (by simpa only [hi] using hf)
  rw [hi] at ab7
  rw [ab7]
  apply vL7
  filter_upwards [extChartAt_target_mem_nhds' hy] with z hz
  simp only [Function.comp_apply, eut, (extChartAt (𝓡 n) p).right_inv hz]
theorem vL8 {g : ℝ → RiemannianMetric n M}
    (D : ∀ t, aO (g t)) (p : M) (rho C a : ℝ)
    {gamma : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    {velocity : Qa ℝ (Fin n)} (hg : Qr gamma velocity t)
    {x : M} (hx : x ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    (D t).laplacian (fun z => eut p rho C a gamma z t) x -
      deriv (eut p rho C a gamma x) t =
      Real.exp (-C * (t - a)) *
        (C * expNegInvGlue (bAH rho (gamma t) (extChartAt (𝓡 n) p x)) +
          4 * euu (bAH rho (gamma t) (extChartAt (𝓡 n) p x)) *
            cuk (g t) p (extChartAt (𝓡 n) p x) (extChartAt (𝓡 n) p x - gamma t) -
          2 * doJ (bAH rho (gamma t) (extChartAt (𝓡 n) p x)) *
            (eRc (g t) p (extChartAt (𝓡 n) p x) +
              fiL (g t) p (extChartAt (𝓡 n) p x) (extChartAt (𝓡 n) p x - gamma t) +
              ⟪extChartAt (𝓡 n) p x - gamma t, velocity⟫_ℝ)) := by
  rw [vL5 (D t) p rho C a gamma t hx,
    (o22 p rho C a hg x).deriv, vL4]
  unfold gAM
  ring
end PoincareMT.bY.Splitting.MaximumPrinciple
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
noncomputable def l6v (A : l5.{u})
    (U : TopologicalSpace.Opens A.carrier) : l5.{u} where
  carrier := U
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
private theorem x8t
    {A : l5.{u}} (x : A.carrier)
    (U : TopologicalSpace.Opens A.carrier)
    (hopen : IsOpen (connectedComponent x))
    (hU : U = ⟨connectedComponent x, hopen⟩) :
    Set.range (fun y : (l6v A U).carrier => y.1) =
      connectedComponent x := by
  change Set.range (fun y : U => (y : A.carrier)) = connectedComponent x
  subst hU
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact z.property
  · intro hy
    exact ⟨⟨y, hy⟩, rfl⟩
private noncomputable def jW7
    {A : l5.{u}} (x : A.carrier)
    (U : TopologicalSpace.Opens A.carrier)
    (hU : U = ⟨connectedComponent x, by
      let : LocallyConnectedSpace A.carrier :=
        ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) A.carrier
      exact isOpen_connectedComponent⟩) :
    A.carrier → U := by
  classical
  exact fun y => if hy : y ∈ U then ⟨y, hy⟩ else ⟨x, by
    rw [hU]
    exact mem_connectedComponent⟩
private theorem x8u
    {A : l5.{u}} (x : A.carrier)
    (U : TopologicalSpace.Opens A.carrier)
    (hopen : IsOpen (connectedComponent x))
    (hU : U = ⟨connectedComponent x, hopen⟩) :
    let C := l6v A U
    let inclusion : C.carrier → A.carrier := fun y => y.1
    let inverse : A.carrier → C.carrier := jW7 x U hU
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ inverse (Set.range inclusion) := by
  classical
  let inverse' : A.carrier → U := jW7 x U hU
  change ContMDiffOn (𝓡 3) (𝓡 3) ∞ inverse'
    (Set.range (fun z : U => (z : A.carrier)))
  intro y hy
  obtain ⟨z, rfl⟩ := hy
  have hval : ∀ q ∈ Set.range (fun z : U => (z : A.carrier)),
      (Subtype.val ∘ inverse') q = q := by
    intro q hq
    obtain ⟨q', rfl⟩ := hq
    change (jW7 x U hU (q' : A.carrier) : A.carrier) = q'
    simp [jW7, q'.property]
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff U inverse'
    (Set.range (fun z : U => (z : A.carrier))) (z : A.carrier)]
  exact (contMDiffWithinAt_congr hval (hval _ ⟨z, rfl⟩)).mpr
    contMDiffWithinAt_id
noncomputable def jW8
    {A : l5.{u}} (hcompact : Qm (Set.univ : Set A.carrier))
    (x : A.carrier) : aAY A := by
  classical
  let : LocallyConnectedSpace A.carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) A.carrier
  let hopen : IsOpen (connectedComponent x) := isOpen_connectedComponent
  let U : TopologicalSpace.Opens A.carrier :=
    ⟨connectedComponent x, hopen⟩
  let C := l6v A U
  let inclusion : C.carrier → A.carrier := fun y => y.1
  let inverse : A.carrier → C.carrier := fun y =>
    if hy : y ∈ U then ⟨y, hy⟩ else ⟨x, by
      change x ∈ connectedComponent x
      exact mem_connectedComponent⟩
  refine {
    carrier := C
    basepoint := ⟨x, mem_connectedComponent⟩
    inclusion := inclusion
    inverse := inverse
    bSV := U.2.isOpenEmbedding_subtypeVal
    aBh := contMDiff_subtype_val
    yF := ?_
    tA := ?_
    cRh := ?_
    compact := ?_
    connected := ?_ }
  · exact x8u x U hopen rfl
  · intro y
    apply Subtype.ext
    simp [inverse, inclusion, y.property]
  · exact x8t x U hopen rfl
  · change IsCompact (Set.univ : Set U)
    rw [Subtype.isCompact_iff]
    simpa [U] using (hcompact.of_isClosed_subset
      (isClosed_connectedComponent (x := x)) (subset_univ _))
  · change IsConnected (Set.univ : Set U)
    let : ConnectedSpace U := Subtype.connectedSpace
      (isConnected_connectedComponent (x := x))
    exact isConnected_univ
theorem pUE {A : l5.{u}}
    (hcompact : Qm (Set.univ : Set A.carrier)) (x : A.carrier) :
    Set.range (jW8 hcompact x).inclusion = connectedComponent x :=
  (jW8 hcompact x).cRh
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def eOs
    (G40 : d7E.{u})
    {g₀ : k5}
    (D : ayb.{u} g₀)
    {K : aO9 D}
    (C : aRf D K) : Prop :=
  ∃ P : bLV.{u},
    ∃ G39 : gwU.{u},
      let l8 := Classical.choose (G40.homotopy P G39)
      let izX := Classical.choose_spec (G40.homotopy P G39)
      ∃ cQ : anJ * D.flow.parameters.epsilon ≤ l8,
        ∃ hK : jzI G39 D K,
          C = Classical.choice (izX.2 D cQ K hK)
structure eOr : Prop where
  pUk :
    (P02 : bLV.{u}) →
    (G53 : esr.{u}) →
    ∀ {g₀ : k5}
      (D : ayb.{u} g₀)
      (L : bIG D.flow)
      (P : dBn D.flow L)
      (K : aO9 D)
      (C : aRf D K)
      (T : ℝ) (hT : T ∈ D.flow.vO)
      (x : (D.flow.slice T).carrier),
      Nonempty (aUv D P.witness
        (P.aNP.cAs T hT x) K C)
  transport : ∀ (B : aGH.{u}),
    ∀ (G40 : d7E.{u}),
    ∀ {g₀ : k5}
      (D : ayb.{u} g₀)
      (W : aFb D.flow)
      (A : cRb D.flow W)
      {K : aO9 D}
      (C : aRf D K),
      eOs G40 D C →
      ∀ (T : ℝ) (hT : T ∈ D.flow.vO)
        (x : (D.flow.slice T).carrier),
        (H : aUv D W
          (A.cAs T hT x) K C) →
        Nonempty (baw D W
          (A.cAs T hT x) K C H B)
end PoincareMT
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
noncomputable local instance afel : Qf Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afem : Qo ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
theorem xyo {J : Set ℝ} {U : Set E}
    (hU : IsOpen U) (A : ℝ × E → Bilin)
    (hA : ∀ t, Qn ℝ ∞ (fun y => A (t, y)) U)
    (caP : Qn ℝ ∞ A (J ×ˢ U)) {x : E} (hx : x ∈ U) :
    ∃ B : ℝ × E → Bilin, (∀ t, Jb ℝ ∞ (fun y => B (t, y))) ∧
      Qn ℝ ∞ B (J ×ˢ univ) ∧
      ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        ∀ t : ℝ, ∀ y ∈ V, B (t, y) = A (t, y) := by
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let bump : ContDiffBump x :=
    { rIn := d / 4
      rOut := d / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith only [hd] }
  have hsupp : tsupport bump ⊆ U := by
    rw [bump.tsupport_eq]
    intro y hy
    apply hball
    have hdist : dist y x ≤ d / 2 := hy
    exact hdist.trans_lt (half_lt_self hd)
  let B : ℝ × E → Bilin := fun p => bump p.2 • A p
  have hB (t : ℝ) : Jb ℝ ∞ (fun y => B (t, y)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport bump
    · exact bump.contDiff.contDiffAt.smul ((hA t).contDiffAt (hU.mem_nhds (hsupp hy)))
    · apply (contDiffAt_const (c := (0 : Bilin))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [B, hz]
  have hBJ : Qn ℝ ∞ B (J ×ˢ univ) := by
    rintro ⟨t, y⟩ ⟨ht, _⟩
    by_cases hy : y ∈ tsupport bump
    · have hlocal : ContDiffWithinAt ℝ ∞ B (J ×ˢ U) (t, y) :=
        (bump.contDiff.comp contDiff_snd).contDiffWithinAt.smul (caP _ ⟨ht, hsupp hy⟩)
      apply hlocal.mono_of_mem_nhdsWithin
      exact nhdsWithin_prod self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hsupp hy)))
    · have hzero : ContDiffWithinAt ℝ ∞ (fun _ : ℝ × E => (0 : Bilin))
          (J ×ˢ univ) (t, y) := contDiffWithinAt_const
      apply hzero.congr_of_eventuallyEq_of_mem (hx := ⟨ht, mem_univ y⟩)
      have heq0 : ∀ᶠ z in 𝓝 y, bump z = 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
        simpa only [Pi.zero_apply] using hz
      have hsnd : Tendsto (Prod.snd : ℝ × E → E) (𝓝 (t, y)) (𝓝 y) :=
        continuous_snd.tendsto (t, y)
      have heq : ∀ᶠ p : ℝ × E in 𝓝 (t, y), bump p.2 = 0 :=
        hsnd.eventually heq0
      filter_upwards [mem_nhdsWithin_of_mem_nhds heq] with p hp
      simp [B, hp]
  refine ⟨B, hB, hBJ, Metric.ball x (d / 4), Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity), ?_, ?_⟩
  · intro y hy
    apply hball
    exact (show dist y x < d / 4 from hy).trans (by linarith only [hd])
  · intro t y hy
    have hby : bump y = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall.mpr hy.le)
    simp only [B, hby, one_smul]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M] [Qd E₃ M]
  [Qe (𝓡 3) ∞ M]
theorem ivW [T2Space M]
    {g : RiemannianMetric 3 M} (N : d9 g) (m : ℕ)
    (hm : m ≤ Nat.floor N.epsilon⁻¹) (a : M) {H : Set E₃}
    (hH : Qm H) (hHt : H ⊆ (extChartAt (𝓡 3) a).target) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (q : aZ) (z : ℝ),
      z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      N.cO (q, z) ∈ (extChartAt (𝓡 3) a).source →
      (extChartAt (𝓡 3) a) (N.cO (q, z)) ∈ H →
      ∀ j ≤ m + 1, ‖iteratedFDeriv ℝ j
        ((extChartAt (𝓡 3) a) ∘ N.bhF q z) 0‖ ≤ D := by
  by_cases hm0 : m = 0
  · subst m
    have horder : 1 ≤ Nat.floor N.epsilon⁻¹ := by
      apply (Nat.le_floor_iff (inv_pos.mpr N.epsilon_pos).le).mpr
      rw [inv_eq_one_div, le_div_iff₀ N.epsilon_pos]
      norm_num only [Nat.cast_one, one_mul]
      linarith [N.aiJ]
    obtain ⟨D, hD, hbound⟩ := N.lNq 0 horder a hH hHt
    exact ⟨D, hD, fun q z hz hsource hcenter j hj =>
      hbound q z hz hsource hcenter j (by omega)⟩
  · obtain ⟨D, hD, hbound⟩ := N.lNq (m - 1)
      (by omega) a hH hHt
    exact ⟨D, hD, fun q z hz hsource hcenter j hj =>
      hbound q z hz hsource hcenter j (by omega)⟩
theorem xv1
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    {U : Set E₃} (hU : IsOpen U) {e : E₃ → M}
    (he : Qi (𝓡 3) (𝓡 3) ∞ e U)
    {H : Set E₃} (hH : Qm H) (hHU : H ⊆ U)
    (t : Icc a b) (m : ℕ) {rho : ℝ} (jD : 0 < rho) :
    ∀ᶠ s : Icc a b in 𝓝 t, ∀ x ∈ H, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (fun y =>
        (F.metric s.val).c7 e y -
          (F.metric t.val).c7 e y) x‖ < rho := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have hj (j : Fin (m + 1)) : ∀ᶠ s : Icc a b in 𝓝 t, ∀ x ∈ H,
      ‖iteratedFDeriv ℝ j.val ((F.metric s.val).c7 e) x -
        iteratedFDeriv ℝ j.val ((F.metric t.val).c7 e) x‖ < rho := by
    have hc : Jc (fun z : Icc a b × H =>
        iteratedFDeriv ℝ j.val ((F.metric z.1.val).c7 e) z.2.val) := by
      have hmap : Jc (fun z : Icc a b × H => (z.1.val, z.2.val)) :=
        (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)
      have h := (rH.lMp hab F hU he j.val).comp_continuous
        hmap (fun z => ⟨z.1.property, hHU z.2.property⟩)
      exact h
    have hbase := hc.comp (continuous_const.prodMk continuous_snd :
      Jc (fun z : Icc a b × H => (t, z.2)))
    have hdiff := (hc.sub hbase).norm
    have iJ : ∀ᶠ s : Icc a b in 𝓝 t, ∀ x : H, x ∈ (univ : Set H) →
        ‖iteratedFDeriv ℝ j.val ((F.metric s.val).c7 e) x.val -
          iteratedFDeriv ℝ j.val ((F.metric t.val).c7 e) x.val‖ < rho := by
      apply (isCompact_univ : Qm (univ : Set H)).eventually_forall_of_forall_eventually
      intro x _
      exact hdiff.continuousAt.eventually (Iio_mem_nhds (by
        change ‖iteratedFDeriv ℝ j.val ((F.metric t.val).c7 e) x.val -
          iteratedFDeriv ℝ j.val ((F.metric t.val).c7 e) x.val‖ < rho
        simpa only [sub_self, norm_zero] using jD))
    filter_upwards [iJ] with s hs x hx
    exact hs ⟨x, hx⟩ (mem_univ _)
  filter_upwards [Filter.eventually_all.mpr hj] with s hs x hx j hjm
  have he' := he.contMDiffAt (hU.mem_nhds (hHU hx))
  have hnew := (F.metric s.val).aii he'
  have hold := (F.metric t.val).aii he'
  change ‖iteratedFDeriv ℝ j
    ((F.metric s.val).c7 e - (F.metric t.val).c7 e) x‖ < rho
  rw [iteratedFDeriv_sub_apply (hnew.of_le (by exact_mod_cast le_top))
    (hold.of_le (by exact_mod_cast le_top))]
  exact hs ⟨j, Nat.lt_succ_of_le hjm⟩ x hx
end PoincareMT.Proofs.je
end
section
open Set Filter Metric
open scoped ContDiff Topology BigOperators
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xoj
    (m : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → E) (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E),
      Qh ℝ ∞ f x → Qh ℝ ∞ B (f x) →
      (∀ j ≤ m + 1, ‖iteratedFDeriv ℝ j f x‖ ≤ D) →
      ∀ rho : ℝ, 0 ≤ rho →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j B (f x)‖ ≤ rho) →
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y =>
        (B (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y)) x‖ ≤ C * rho := by
  classical
  choose C hC hbound using fun j : Fin (m + 1) =>
    xov j hD
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro f B x hf hB aO6 rho jD bfW j hj
  let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (hbound i f B x hf hB (fun l hl => aO6 l (by omega)) rho jD
    (fun l hl => bfW l (hl.trans hj))).trans
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun l _ => hC l) (Finset.mem_univ i)) jD)
end PoincareMT.je
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private theorem dya
    {E F : Type*} [Qf E] [Qo ℝ E]
    [Qf F] [Qo ℝ F]
    {A : E → E →L[ℝ] E →L[ℝ] F} {x : E}
    (hA : Ja ℝ A x) (u v w : E) :
    fderiv ℝ (fun y => A y v w) x u = fderiv ℝ A x u v w := by
  have h := (hA.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
    (hasFDerivAt_const w x)
  simpa using congrArg (fun L => L u) h.fderiv
private theorem fcp (x a b c : Qa ℝ (Fin n)) :
    fderiv ℝ (fun y => g.inner y b c) x a =
      fderiv ℝ g.jd x a b c :=
  dya ((g.afL x).differentiableAt
    (by simp)) a b c
private theorem l8s (x a b c : Qa ℝ (Fin n)) :
    fderiv ℝ g.jd x a b c =
      fderiv ℝ g.jd x a c b := by
  rw [← fcp, ← fcp]
  congr 2
  exact funext fun y => g.symm y b c
theorem l8o (D : aO g)
    (x a b c : Qa ℝ (Fin n)) :
    fderiv ℝ g.jd x a b c =
      g.inner x (D.aeZ a b x) c +
        g.inner x b (D.aeZ a c x) := by
  have h₁ := D.bZK x a b c
  have h₂ := D.bZK x a c b
  rw [fcp, fcp, fcp] at h₁ h₂
  rw [l8s x a c b, l8s x c b a] at h₂
  rw [l8s x b c a] at h₁
  rw [g.symm x b]
  change 2 * g.inner x (D.aeZ a b x) c = _ at h₁
  change 2 * g.inner x (D.aeZ a c x) b = _ at h₂
  linarith
theorem l8m (D : aO g)
    (x u b v c : Qa ℝ (Fin n)) :
    D.jW x u b v c =
      (2⁻¹ : ℝ) *
        (fderiv ℝ (fderiv ℝ g.jd) x u c b v -
          fderiv ℝ (fderiv ℝ g.jd) x u v b c -
          fderiv ℝ (fderiv ℝ g.jd) x b c u v +
          fderiv ℝ (fderiv ℝ g.jd) x b v u c) +
      (g.inner x (D.aeZ u c x) (D.aeZ b v x) -
        g.inner x (D.aeZ b c x) (D.aeZ u v x)) := by
  rw [D.kO9,
    D.l8o x u (D.aeZ b c x) v,
    D.l8o x b (D.aeZ u c x) v]
  ring
private theorem pXx (A : Qa ℝ (Fin n) →L[ℝ] ℝ) :
    A = ∑ i, A (EuclideanSpace.basisFun (Fin n) ℝ i) • EuclideanSpace.proj i := by
  ext v
  have h := congrArg A ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul, sum_apply,
    smul_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    PiLp.proj_apply, mul_comm] using h.symm
theorem ye6 (x : Qa ℝ (Fin n))
    (A B : Qa ℝ (Fin n) →L[ℝ] ℝ) :
    g.jd x ((g.jd x).inverse A)
        ((g.jd x).inverse B) =
      ∑ i, ∑ j, g.aJA x i j *
        A (EuclideanSpace.basisFun (Fin n) ℝ i) *
        B (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  have hinv : (g.jd x).IsInvertible := by
    convert! g.akx x
  rw [hinv.self_apply_inverse]
  conv_lhs => arg 1; rw [pXx A]
  conv_lhs => arg 2; arg 2; rw [pXx B]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change B (EuclideanSpace.basisFun (Fin n) ℝ j) *
    (A (EuclideanSpace.basisFun (Fin n) ℝ i) * g.aJA x j i) = _
  rw [g.hhW x j i]
  ring
theorem l76 (D : aO g)
    (x u b v c : Qa ℝ (Fin n)) :
    D.jW x u b v c =
      (2⁻¹ : ℝ) *
        (fderiv ℝ (fderiv ℝ g.jd) x u c b v -
          fderiv ℝ (fderiv ℝ g.jd) x u v b c -
          fderiv ℝ (fderiv ℝ g.jd) x b c u v +
          fderiv ℝ (fderiv ℝ g.jd) x b v u c) +
      ∑ i, ∑ j, g.aJA x i j *
        (asL (fderiv ℝ g.jd x) u c
            (EuclideanSpace.basisFun (Fin n) ℝ i) *
          asL (fderiv ℝ g.jd x) b v
            (EuclideanSpace.basisFun (Fin n) ℝ j) -
          asL (fderiv ℝ g.jd x) b c
            (EuclideanSpace.basisFun (Fin n) ℝ i) *
          asL (fderiv ℝ g.jd x) u v
            (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
  rw [D.l8m]
  have hpair (a b c d : Qa ℝ (Fin n)) :
      g.inner x (D.aeZ a b x) (D.aeZ c d x) =
        ∑ i, ∑ j, g.aJA x i j *
          asL (fderiv ℝ g.jd x) a b
            (EuclideanSpace.basisFun (Fin n) ℝ i) *
          asL (fderiv ℝ g.jd x) c d
            (EuclideanSpace.basisFun (Fin n) ℝ j) := by
    simp only [aeZ, D.bbL]
    exact ye6 x _ _
  simp only [hpair, mul_sub, Finset.sum_sub_distrib, mul_assoc]
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aDq.l9
open Poincare.l9.Realization
variable (F : uO.{u})
  (R : bDt (bT8 F))
theorem p1M (b : F.alS) (p : (F.box b).carrier.carrier)
    (t : (R.oZ.interval (bdP F b)).Point)
    (x : byu (n := 3) p) (v : Qa ℝ (Fin 3)) :
    (cce (cKo F R b) t (aQI p x)
      (mfderiv (𝓡 3) (𝓡 3) (aQI p) x v)).val =
      ((R.dnp ⟨b, p⟩).abS t x v).val := by
  rw [f0r, (R.dnp ⟨b, p⟩).abS_eq]
  have hs := (cKo F R b).smooth.comp
    (contMDiff_const.prodMk contMDiff_id : Qj (𝓡 3) (gI 3) ∞
      (fun y : (F.box b).carrier.carrier => (t, y)))
  have h := mfderiv_comp_apply x
    ((hs (aQI p x)).mdifferentiableAt (by simp))
    ((eym p x).mdifferentiableAt (by simp)) v
  have heq : (fun y => (cKo F R b).tol9 (t, y)) ∘
      aQI p = (fun y => (R.cga ⟨b, p⟩).tol9 (t, y)) :=
    funext fun y => f0a F R b p (t, y)
  dsimp only [Function.comp_def] at h heq
  rw [heq] at h
  exact h.symm
theorem ytI (b : F.alS) (p : (F.box b).carrier.carrier)
    (t : (R.oZ.interval (bdP F b)).Point)
    (x : byu (n := 3) p) (v w : Qa ℝ (Fin 3)) :
    drh (cKo F R b) t (aQI p x)
      (mfderiv (𝓡 3) (𝓡 3) (aQI p) x v)
      (mfderiv (𝓡 3) (𝓡 3) (aQI p) x w) =
      ((F.box b).flow.metric t.val).inner (aQI p x)
        (mfderiv (𝓡 3) (𝓡 3) (aQI p) x v)
        (mfderiv (𝓡 3) (𝓡 3) (aQI p) x w) := by
  let H (q : R.e9.Point) (a b : ahC 3) :=
    R.e9.q8.inner q (R.e9.aou q a)
      (R.e9.aou q b)
  calc
    _ = H ((cKo F R b).tol9 (t, aQI p x))
        (cce (cKo F R b) t (aQI p x)
          (mfderiv (𝓡 3) (𝓡 3) (aQI p) x v)).val
        (cce (cKo F R b) t (aQI p x)
          (mfderiv (𝓡 3) (𝓡 3) (aQI p) x w)).val := by
      simp only [H, R.e9.bIL, mbc]
    _ = H ((R.cga ⟨b, p⟩).tol9 (t, x))
        ((R.dnp ⟨b, p⟩).abS t x v).val
        ((R.dnp ⟨b, p⟩).abS t x w).val := by
      rw [p1M, p1M]
      exact congrArg (fun q => H q
        ((R.dnp ⟨b, p⟩).abS t x v).val
        ((R.dnp ⟨b, p⟩).abS t x w).val)
        (f0a F R b p (t, x))
    _ = ((R.dnp ⟨b, p⟩).metric t.val).inner x v w := by
      simp only [H, R.e9.bIL]
      exact ((R.dnp ⟨b, p⟩).ahN t x v w).symm
    _ = bTp (F.box b).flow.metric p (t.val, x.val) v w :=
      R.jZf ⟨b, p⟩ t x v w
    _ = _ := by
      rw [gKE, gKE]
      rfl
theorem ytJ (b : F.alS)
    (t : (R.oZ.interval (bdP F b)).Point)
    (x : (F.box b).carrier.carrier) (v w : Qa ℝ (Fin 3)) :
    drh (cKo F R b) t x v w =
      ((F.box b).flow.metric t.val).inner x v w := by
  let y : byu (n := 3) x :=
    ⟨chartAt (Qa ℝ (Fin 3)) x x, mem_chart_target _ x⟩
  have hy : aQI x y = x :=
    (chartAt (Qa ℝ (Fin 3)) x).left_inv (mem_chart_source _ x)
  let e := (ma7 x y).mfderivToContinuousLinearEquiv (by simp)
  have hv : mfderiv (𝓡 3) (𝓡 3) (aQI x) y (e.symm v) = v :=
    e.apply_symm_apply v
  have hw : mfderiv (𝓡 3) (𝓡 3) (aQI x) y (e.symm w) = w :=
    e.apply_symm_apply w
  have h := ytI F R b x t y (e.symm v) (e.symm w)
  rw [hv, hw] at h
  exact hy ▸ h
noncomputable def p1p (b : F.alS) :
    aPa (cKo F R b) where
  metric := (F.box b).flow.metric
  smooth := (F.box b).flow.smooth
  abS := cce (cKo F R b)
  abS_eq := f0r (cKo F R b)
  ahN := fun t x v w => (ytJ F R b t x v w).symm
end PoincareMT.aDq.l9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aDq.l9
noncomputable def ap5 (a q : ℝ) (hq : 0 < q)
    (J : mO) : mO where
  domain := am6 q a '' J.domain
  ordConnected := by
    let : J.domain.OrdConnected := J.ordConnected
    exact Set.ordConnected_image (bLZ q hq a).symm
  nontrivial := J.nontrivial.image (bLZ q hq a).symm.injective
theorem ytB (a q : ℝ) (hq : 0 < q) (J : mO)
    (t : (ap5 a q hq J).domain) :
    afw q a t.val ∈ J.domain := by
  obtain ⟨s, hs, ht⟩ := t.property
  rw [← ht, cgv q hq]
  exact hs
noncomputable def bCH (a q : ℝ) (hq : 0 < q) (J : mO) :
    (ap5 a q hq J).domain ≃ₜ J.domain where
  toFun t := ⟨afw q a t.val, ytB a q hq J t⟩
  invFun s := ⟨am6 q a s.val, ⟨s.val, s.property, rfl⟩⟩
  left_inv t := Subtype.ext (caW q hq a t.val)
  right_inv s := Subtype.ext (cgv q hq a s.val)
  continuous_toFun := by unfold afw; fun_prop
  continuous_invFun := by unfold am6; fun_prop
variable {F : uO.{u}}
  (R : bDt (bT8 F))
  {C : l5.{u}} {a q : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
noncomputable def ato
    (p : (R.oZ.interval (ap5 a q e.iO J)).Point × U) :
    R.e9.Point :=
  e.aaF (bCH a q e.iO J p.1).val
    (bCH a q e.iO J p.1).property p.2.val
theorem ecJ
    (p : (R.oZ.interval (ap5 a q e.iO J)).Point × U) :
    R.e9.rW (ato R e p) = p.1.val :=
  caW q e.iO a p.1.val
theorem eVm : Topology.IsEmbedding (ato R e) :=
  e.embedding.comp ((bCH a q e.iO J).isEmbedding.prodMap
    Topology.IsEmbedding.id)
theorem dUR (s : J.domain) (x : U) :
    ato R e ((bCH a q e.iO J).symm s, x) =
      e.aaF s.val s.property x.val := by
  unfold ato
  simp only [Homeomorph.apply_symm_apply]
end PoincareMT.aDq.l9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M11
end PoincareMT.Proofs.M11
open Poincare.l9.Realization
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
local notation "GeneralizedFlowCarrierConclusion" => PoincareMT.bDt
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M11 PoincareMT.Proofs.M12
variable {F : uO.{u}}
  (R : GeneralizedFlowCarrierConclusion (bT8 F))
theorem yjO (b : F.alS)
    (p : (R.oZ.interval (bdP F b)).Point × (F.box b).carrier.carrier) :
    ∃ phi : R.e9.Point → (F.box b).carrier.carrier,
      Ql (gI 3) (𝓡 3) ∞ phi (blp F R b p) ∧
        (fun z => phi (blp F R b z)) =ᶠ[𝓝 p] Prod.snd := by
  let c := edq (n := 3) p.2
  have hp : p.2 ∈ c.target := by
    rw [jYx]
    exact mem_chart_source _ p.2
  let q : (R.oZ.interval (bdP F b)).Point × byu p.2 :=
    (p.1, c.symm p.2)
  have hq : (R.cga ⟨b, p.2⟩).tol9 q = blp F R b p := by
    rw [← f0a F R b p.2 q]
    change blp F R b (p.1, c (c.symm p.2)) = blp F R b p
    rw [c.right_inv hp]
  let hlocal := R.ic5 ⟨b, p.2⟩ q
  let phi : R.e9.Point → (F.box b).carrier.carrier :=
    fun z => aQI p.2 (hlocal.localInverse z).2
  have jw : Ql (gI 3) (𝓡 3) ∞ phi
      (blp F R b p) := by
    rw [← hq]
    exact (eym p.2 _).comp _
      (contMDiffAt_snd.comp _ hlocal.localInverse_contMDiffAt)
  have hc : ContinuousAt (fun z :
      (R.oZ.interval (bdP F b)).Point × (F.box b).carrier.carrier =>
        (z.1, c.symm z.2)) p :=
    continuous_fst.continuousAt.prodMk
      (((l9l p.2).contMDiffAt
        (c.open_target.mem_nhds hp)).continuousAt.comp continuous_snd.continuousAt)
  have hleft := hc.tendsto.eventually hlocal.localInverse_eventuallyEq_left
  refine ⟨phi, jw, ?_⟩
  filter_upwards [hleft, (c.open_target.preimage continuous_snd).mem_nhds hp]
    with z hz exz
  dsimp only [Function.comp_apply, id_eq] at hz
  have lC : blp F R b z =
      (R.cga ⟨b, p.2⟩).tol9 (z.1, c.symm z.2) := by
    rw [← f0a F R b p.2 (z.1, c.symm z.2)]
    change blp F R b z = blp F R b (z.1, c (c.symm z.2))
    rw [c.right_inv exz]
  change aQI p.2 (hlocal.localInverse (blp F R b z)).2 = z.2
  rw [lC, hz]
  exact c.right_inv exz
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
local notation "GeneralizedFlowCarrierConclusion" => PoincareMT.bDt
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
private theorem pYN (G : uO.{u}) (p : G.point) :
    p.1 ∈ G.interval := by
  obtain ⟨b, hb, x, hx⟩ := G.bIK p.1 p.2
  exact ba0 G b hb
def pYO {G : uO.{u}} {F : kW.{u}}
    (H : aG8 G F) (p : G.point) :
    Σ t, (F.slice t).carrier :=
  ⟨p.1, H.forward p.1 (pYN G p) p.2⟩
private theorem yjy {F : kW.{u}}
    {t : ℝ} (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier]
    {p z : Σ s, (F.slice s).carrier} (hpz : p = z)
    (hp : p.1 ∈ Ico (F.event t hT).kQ t)
    (hz : z.1 ∈ Ico (F.event t hT).kQ t) :
    ((F.event t hT).abr ⟨p.1, hp⟩).symm p.2 =
      ((F.event t hT).abr ⟨z.1, hz⟩).symm z.2 := by
  cases hpz
  rfl
theorem yjz
    {F : kW.{u}} {G : uO.{u}}
    (R : GeneralizedFlowCarrierConclusion (bT8 G))
    (H : aG8 G F)
    {origin scale aKV : ℝ} {I : Set ℝ} {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin scale I U)
    (ecC : dcM F e aKV)
    (aeP : ∀ s ∈ I, origin + s / scale < aKV)
    (p : R.e9.Point) (hp : R.e9.rW p = aKV) :
    p ∉ closure {z : R.e9.Point |
      ∃ (s : ℝ) (hs : s ∈ I) (x : (F.slice origin).carrier), x ∈ U ∧
        (⟨origin + s / scale, e.forward s hs x⟩ : Σ t, (F.slice t).carrier) =
          pYO H z} := by
  let : Qd
      (ModelProd (EuclideanHalfSpace 1) (Qa ℝ (Fin 3))) G.point :=
    R.e9.chartedSpace
  rcases p with ⟨t, y⟩
  change t = aKV at hp
  subst t
  rcases ecC with hempty | ⟨bMx, hn, _, s0, hs0, j8⟩
  · let : IsEmpty (F.slice aKV).carrier := hempty
    exact isEmptyElim (H.forward aKV
      (pYN G (⟨aKV, y⟩ : G.point)) y)
  · let : Nonempty (F.slice aKV).carrier := hn
    let event := F.event aKV bMx
    obtain ⟨b, htb, x, hxb⟩ := G.bIK aKV y
    let threshold := max event.kQ (origin + s0 / scale)
    have ap3 : threshold < aKV :=
      max_lt event.ag9 (aeP s0 hs0)
    let V : Set R.e9.Point := range (blp G R b) ∩
      R.e9.rW ⁻¹' Ioi threshold
    have hVopen : IsOpen V := (G.ctu b).isOpen_range.inter
      (isOpen_Ioi.preimage R.e9.bdJ.continuous)
    have gKd : (⟨aKV, y⟩ : R.e9.Point) ∈ V := by
      refine ⟨?_, ap3⟩
      exact ⟨(⟨aKV, htb⟩, x), congrArg (fun z => (⟨aKV, z⟩ : G.point)) hxb⟩
    intro hclosure
    obtain ⟨z, ⟨gvR, cuF⟩, s, hs, v, hv, hpoint⟩ :=
      mem_closure_iff_nhds.mp hclosure V (hVopen.mem_nhds gKd)
    obtain ⟨w, hw⟩ := gvR
    rw [← hw] at cuF hpoint
    have lB : origin + s / scale = w.1.val := congrArg Sigma.fst hpoint
    change threshold < w.1.val at cuF
    have aIB : threshold < origin + s / scale := by rwa [lB]
    have yjA : s0 ≤ s := by
      have h := (le_max_right event.kQ (origin + s0 / scale)).trans_lt aIB
      exact ((div_lt_div_iff_of_pos_right e.iO).mp (lt_of_add_lt_add_left h)).le
    have hpre : origin + s / scale ∈ Ico event.kQ aKV :=
      ⟨((le_max_left _ _).trans_lt aIB).le, aeP s hs⟩
    have l9k : w.1.val ∈ Ico event.kQ aKV := lB ▸ hpre
    have hnot := j8 s hs yjA v hv hpre
    have ana := H.aVR b aKV htb bMx w.1.val w.1.property
      l9k w.2
    have heq := yjy bMx hpoint hpre l9k
    change (event.abr ⟨origin + s / scale, hpre⟩).symm (e.forward s hs v) =
      (event.abr ⟨w.1.val, l9k⟩).symm
        (H.forward w.1.val (ba0 G b w.1.property)
          ((G.box b).forward w.1.val w.1.property w.2)) at heq
    exact hnot (heq.symm ▸ ana)
end PoincareMT.Proofs.wI
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem xhC (g₀ : k5)
    (N : d9 g) (cQ : N.epsilon < 1 / 200)
    {x : M} (hx : x ∈ N.carrier) (hs : (N.dD x).2 < aoH g₀)
    (v : Qb (𝓡 3) x) :
    ((1 - 6 * N.epsilon) / N.connection.aF N.center) *
      aGB g₀.metric (asw g₀ _) (aC9 g₀ N x)
        (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v)
        (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v) ≤ g.inner x v v := by
  have hc := (fWL g₀ N hx hs).mdifferentiableAt (by simp)
  have hj := (cbZ g₀ (apN g₀ N.epsilon)
    (aC9 g₀ N x)).mdifferentiableAt (by simp)
  have hi := (dEf N hx).mdifferentiableAt (by simp)
  have hp := ((fWK g₀ (aoH g₀)
    (N.dD x) hs).contMDiffAt
      ((isOpen_lt continuous_snd continuous_const).mem_nhds hs)).mdifferentiableAt (by simp)
  have heq : asw g₀ (apN g₀ N.epsilon) ∘ aC9 g₀ N
      =ᶠ[nhds x] bf4 g₀ (aoH g₀) ∘ N.dD := by
    filter_upwards [N.rO.mem_nhds hx] with y hy
    exact dEO g₀ N hy
  have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp x hj hc, mfderiv_comp x hp hi] at hd
  have hdv := congrArg (fun L => L v) hd
  have aA8 := xhD g₀ (aoH g₀)
    (N.dD x) hs (mfderiv (𝓡 3) IC N.dD x v)
  have dSX : aGB g₀.metric (asw g₀ _)
      (aC9 g₀ N x)
      (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v)
      (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v) ≤
      (ada 0) (N.dD x)
        (mfderiv (𝓡 3) IC N.dD x v)
        (mfderiv (𝓡 3) IC N.dD x v) := by
    rw [bEG, dEO g₀ N hx]
    change mfderiv (𝓡 3) (𝓡 3) (asw g₀ _) (aC9 g₀ N x)
        (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v) =
      mfderiv IC (𝓡 3) (bf4 g₀ (aoH g₀))
        (N.dD x) (mfderiv (𝓡 3) IC N.dD x v) at hdv
    erw [hdv]
    exact aA8
  have ach := pCC N hx v
  have jh := (b6T N cQ).le
  calc
    _ = ((1 - 6 * N.epsilon) * aGB g₀.metric (asw g₀ _)
        (aC9 g₀ N x)
        (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v)
        (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v)) /
          N.connection.aF N.center := by ring
    _ ≤ ((1 - 6 * N.epsilon) * (ada 0) (N.dD x)
        (mfderiv (𝓡 3) IC N.dD x v)
        (mfderiv (𝓡 3) IC N.dD x v)) /
          N.connection.aF N.center :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left dSX jh) N.aiy.le
    _ ≤ g.inner x v v := (div_le_iff₀ N.aiy).mpr (by
      simpa only [mul_comm] using ach)
theorem xhE (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (cQ : N.epsilon < 1 / 200) {C : ℝ} (hC : 0 ≤ C) (q : ℝ)
    {r : ℝ} (hr : 0 < r) {x : M} (hx : x ∈ N.carrier)
    (hs : (N.dD x).2 < aoH g₀)
    (v : Qb (𝓡 3) x) :
    (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r N.aiy
      (b6T N cQ) hr).inner (aC9 g₀ N x)
        (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v)
        (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v) ≤ g.inner x v v := by
  have ach : aGB g (aHX g₀ N) (aC9 g₀ N x)
      (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v)
      (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v) = g.inner x v v := by
    rw [bEG, xhF g₀ N j8 hx hs,
      lUr g₀ N hx hs]
  have dSX := xhC g₀ N cQ hx hs v
  have ha := jSe g₀
    (asw g₀ (apN g₀ N.epsilon) (aC9 g₀ N x))
  change 0 ≤ chH g₀ N (aC9 g₀ N x) ∧
    chH g₀ N (aC9 g₀ N x) ≤ 1 at ha
  have hm := pCD g₀ hC q N.epsilon_pos.le r
    (asw g₀ (apN g₀ N.epsilon) (aC9 g₀ N x))
  change eb7 g₀ N C q r (aC9 g₀ N x) ≤ 1 at hm
  have a2D : 0 ≤ eb7 g₀ N C q r (aC9 g₀ N x) :=
    (cCg g₀ C q N.epsilon r _).le
  rw [fWI, ach]
  have xhG : chH g₀ N (aC9 g₀ N x) * g.inner x v v +
      (1 - chH g₀ N (aC9 g₀ N x)) *
        ((1 - 6 * N.epsilon) / N.connection.aF N.center *
          aGB g₀.metric (asw g₀ _) (aC9 g₀ N x)
            (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v)
            (mfderiv (𝓡 3) (𝓡 3) (aC9 g₀ N) x v)) ≤ g.inner x v v := by
    calc
      _ ≤ chH g₀ N (aC9 g₀ N x) * g.inner x v v +
          (1 - chH g₀ N (aC9 g₀ N x)) * g.inner x v v :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left dSX (sub_nonneg.mpr ha.2))
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left xhG a2D).trans
    (by simpa using mul_le_mul_of_nonneg_right hm (dMy g x v))
theorem xeT (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (cQ : N.epsilon < 1 / 200) {C : ℝ} (hC : 0 ≤ C) (q : ℝ)
    {r : ℝ} (hr : 0 < r) (x y : M) :
    (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r N.aiy
      (b6T N cQ) hr).edist
        (aC9 g₀ N x) (aC9 g₀ N y) ≤
      adk g N.carrier x y := by
  apply xhw g _
    (chF g₀ (cCd g₀ N))
    (pBm g₀ N)
  · intro z hz htip
    exact fWL g₀ N hz
      ((pCE g₀ N hz).mp htip)
  · intro z hz htip v
    exact xhE g₀ N j8 cQ hC q hr hz
      ((pCE g₀ N hz).mp htip) v
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology Pointwise
universe u v
namespace PoincareMT.adY
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem xgI
    (D : aO g) (x : M) {a b : Qb (𝓡 3) x}
    (hab : aO.afl g x a b) :
    D.a1j x ≤ D.oH x a b := by
  let S : Set ℝ := {k | ∃ v w : Qb (𝓡 3) x,
    aO.afl g x v w ∧ k = D.jW x v w v w}
  have hS : BddBelow S := by
    refine ⟨-D.iQ x, ?_⟩
    rintro k ⟨v, w, hvw, rfl⟩
    rw [← fWF D x hvw]
    exact (abs_le.mp (D.dMz x v w)).1
  change sInf S ≤ D.oH x a b
  rw [fWF D x hab]
  exact csInf_le hS ⟨a, b, hab, rfl⟩
theorem iuy
    (D : aO g) (x : M) {a b : Qb (𝓡 3) x}
    (hab : aO.afl g x a b) :
    -D.agn x ≤ D.oH x a b := by
  have asM := xgI D x hab
  have hmax := le_max_left (-D.a1j x) (0 : ℝ)
  unfold aO.agn
  linarith only [asM, hmax]
theorem pB0
    (D : aO g) (x : M) {xi : ℝ} (hxi : 0 ≤ xi)
    (hbound : ∀ a b : Qb (𝓡 3) x,
      aO.afl g x a b → -xi ≤ D.oH x a b) :
    D.agn x ≤ xi := by
  let S : Set ℝ := {k | ∃ v w : Qb (𝓡 3) x,
    aO.afl g x v w ∧ k = D.jW x v w v w}
  have asM : -xi ≤ D.a1j x := by
    change -xi ≤ sInf S
    by_cases hS : S.Nonempty
    · apply le_csInf hS
      rintro k ⟨v, w, hvw, rfl⟩
      rw [← fWF D x hvw]
      exact hbound v w hvw
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sInf_empty]
      exact neg_nonpos.mpr hxi
  exact max_le (by linarith only [asM]) hxi
theorem lT8 (g : RiemannianMetric 3 M)
    (F : M → ℝ) (hF : Qj (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (x : M)
    (a b : Qb (𝓡 3) x)
    (hab : aO.afl
      (aHK g (fun y => Real.exp (-2 * F y))
        (be1 hF) (fun _ => Real.exp_pos _)) x a b) :
    aO.afl g x
      (Real.exp (-F x) • a) (Real.exp (-F x) • b) := by
  have he : Real.exp (-F x) * Real.exp (-F x) = Real.exp (-2 * F x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hm (v w : Qb (𝓡 3) x) :
      g.inner x (Real.exp (-F x) • v) (Real.exp (-F x) • w) =
        (aHK g (fun y => Real.exp (-2 * F y))
          (be1 hF) (fun _ => Real.exp_pos _)).inner x v w := by
    change g.inner x (Real.exp (-F x) • v) (Real.exp (-F x) • w) =
      Real.exp (-2 * F x) * g.inner x v w
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, he]
  exact ⟨(hm a a).trans hab.1, (hm b b).trans hab.2.1, (hm a b).trans hab.2.2⟩
theorem xgF
    (g : RiemannianMetric 3 M) (D : aO g)
    (F : M → ℝ) (hF : Qj (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK g (fun y => Real.exp (-2 * F y))
      (be1 hF) (fun _ => Real.exp_pos _)))
    (s : M → ℝ) (phi : ℝ → ℝ) (jw : Jb ℝ ∞ phi) (x : M)
    (hs : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ s x)
    (heq : F =ᶠ[nhds x] fun y => phi (s y))
    (B kappa : ℝ) (hp : 0 ≤ deriv phi (s x)) (ht : 0 ≤ deriv (deriv phi) (s x))
    (hH : ∀ v : Qb (𝓡 3) x, g.inner x v v = 1 → -B ≤ D.k8 s x v v)
    (hG : g.inner x (D.gradient s x) (D.gradient s x) ≤ 2)
    (zL : 2 * B * deriv phi (s x) + 2 * (deriv phi (s x)) ^ 2 ≤
      deriv (deriv phi) (s x) / 4)
    (o8 : ∀ a b : Qb (𝓡 3) x, aO.afl g x a b →
      (mvfderiv (𝓡 3) s x a) ^ 2 + (mvfderiv (𝓡 3) s x b) ^ 2 < 1 / 2 →
        kappa ≤ D.oH x a b)
    (cQ : 2 * B * deriv phi (s x) + 2 * (deriv phi (s x)) ^ 2 ≤ kappa)
    (dyH : 2 * D.agn x * phi (s x) ≤ deriv (deriv phi) (s x) / 4) :
    D'.agn x ≤ D.agn x := by
  have hxi : 0 ≤ D.agn x := le_max_right _ _
  apply pB0 D' x hxi
  intro a b hab
  have hbase := lT8 g F hF x a b hab
  have hK := iuy D x hbase
  have hnew := xgJ
    g D F hF D' s phi jw x hs heq (Real.exp (-F x) • a) (Real.exp (-F x) • b)
    hbase.1 hbase.2.1 hbase.2.2 B kappa (D.agn x) hp ht
    (hH _ hbase.1) (hH _ hbase.2.1) hG zL (o8 _ _ hbase) cQ hxi hK dyH
  rw [eu2 D' x a b
    (Real.exp_ne_zero (-F x)) (Real.exp_ne_zero (-F x))] at hnew
  exact hnew
theorem xgG
    (g : RiemannianMetric 3 M) (D : aO g)
    (F : M → ℝ) (hF : Qj (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK g (fun y => Real.exp (-2 * F y))
      (be1 hF) (fun _ => Real.exp_pos _)))
    (s : M → ℝ) (phi : ℝ → ℝ) (jw : Jb ℝ ∞ phi) (x : M)
    (hs : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ s x)
    (heq : F =ᶠ[nhds x] fun y => phi (s y))
    (B kappa : ℝ) (hp : 0 ≤ deriv phi (s x)) (ht : 0 ≤ deriv (deriv phi) (s x))
    (hH : ∀ v : Qb (𝓡 3) x, g.inner x v v = 1 → -B ≤ D.k8 s x v v)
    (hG : g.inner x (D.gradient s x) (D.gradient s x) ≤ 2)
    (zL : 2 * B * deriv phi (s x) + 2 * (deriv phi (s x)) ^ 2 ≤
      deriv (deriv phi) (s x) / 4)
    (o8 : ∀ a b : Qb (𝓡 3) x, aO.afl g x a b →
      (mvfderiv (𝓡 3) s x a) ^ 2 + (mvfderiv (𝓡 3) s x b) ^ 2 < 1 / 2 →
        kappa ≤ D.oH x a b)
    (cQ : 2 * B * deriv phi (s x) + 2 * (deriv phi (s x)) ^ 2 < kappa)
    (mo : ∀ a b : Qb (𝓡 3) x, aO.afl g x a b →
      0 < D.oH x a b)
    (a b : Qb (𝓡 3) x)
    (hab : aO.afl
      (aHK g (fun y => Real.exp (-2 * F y))
        (be1 hF) (fun _ => Real.exp_pos _)) x a b) :
    0 < D'.oH x a b := by
  have hbase := lT8 g F hF x a b hab
  have hnew := xgK
    g D F hF D' s phi jw x hs heq (Real.exp (-F x) • a) (Real.exp (-F x) • b)
    hbase.1 hbase.2.1 hbase.2.2 B kappa hp ht (hH _ hbase.1) (hH _ hbase.2.1)
    hG zL (o8 _ _ hbase) cQ (mo _ _ hbase)
  rw [eu2 D' x a b
    (Real.exp_ne_zero (-F x)) (Real.exp_ne_zero (-F x))] at hnew
  exact hnew
theorem xgH
    (g : RiemannianMetric 3 M) (D : aO g)
    (F : M → ℝ) (hF : Qj (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK g (fun y => Real.exp (-2 * F y))
      (be1 hF) (fun _ => Real.exp_pos _)))
    (s : M → ℝ) (phi : ℝ → ℝ) (jw : Jb ℝ ∞ phi) (x : M)
    (hs : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ s x)
    (heq : F =ᶠ[nhds x] fun y => phi (s y))
    (B kappa : ℝ) (hp : 0 ≤ deriv phi (s x)) (ht : 0 ≤ deriv (deriv phi) (s x))
    (hH : ∀ v : Qb (𝓡 3) x, g.inner x v v = 1 → -B ≤ D.k8 s x v v)
    (hG : g.inner x (D.gradient s x) (D.gradient s x) ≤ 2)
    (zL : 2 * B * deriv phi (s x) + 2 * (deriv phi (s x)) ^ 2 ≤
      deriv (deriv phi) (s x) / 4)
    (o8 : ∀ a b : Qb (𝓡 3) x, aO.afl g x a b →
      (mvfderiv (𝓡 3) s x a) ^ 2 + (mvfderiv (𝓡 3) s x b) ^ 2 < 1 / 2 →
        kappa ≤ D.oH x a b)
    (cQ : 2 * B * deriv phi (s x) + 2 * (deriv phi (s x)) ^ 2 < kappa)
    (bsp : D.agn x < deriv (deriv phi) (s x) / 4)
    (a b : Qb (𝓡 3) x)
    (hab : aO.afl
      (aHK g (fun y => Real.exp (-2 * F y))
        (be1 hF) (fun _ => Real.exp_pos _)) x a b) :
    0 < D'.oH x a b := by
  let v := Real.exp (-F x) • a
  let w := Real.exp (-F x) • b
  let p := deriv phi (s x)
  let t := deriv (deriv phi) (s x)
  let A := (mvfderiv (𝓡 3) s x v) ^ 2 + (mvfderiv (𝓡 3) s x w) ^ 2
  have hbase : aO.afl g x v w :=
    lT8 g F hF x a b hab
  have hK := iuy D x hbase
  have hA0 : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hL := lT9 g D F hF D'
    s phi jw x hs heq v w hbase.1 hbase.2.1 hbase.2.2 B 2 hp
    (hH v hbase.1) (hH w hbase.2.1) hG
  change 0 ≤ t at ht
  change 2 * B * p + 2 * p ^ 2 ≤ t / 4 at zL
  change 2 * B * p + 2 * p ^ 2 < kappa at cQ
  change D.agn x < t / 4 at bsp
  change Real.exp (2 * phi (s x)) *
    (D.oH x v w + t * A - 2 * B * p - 2 * p ^ 2) ≤
      D'.oH x v w at hL
  have a3X : 0 < D.oH x v w + t * A - 2 * B * p - 2 * p ^ 2 := by
    by_cases hA : 1 / 2 ≤ A
    · have hta := mul_le_mul_of_nonneg_left hA ht
      nlinarith only [hK, bsp, zL, hta]
    · have xgL := o8 v w hbase (lt_of_not_ge hA)
      nlinarith only [xgL, cQ, mul_nonneg ht hA0]
  have hpos := (mul_pos (Real.exp_pos (2 * phi (s x))) a3X).trans_le hL
  dsimp only [v, w] at hpos
  rwa [eu2 D' x a b
    (Real.exp_ne_zero (-F x)) (Real.exp_ne_zero (-F x))] at hpos
theorem lUa (g : RiemannianMetric 3 M)
    {c : ℝ} (hc : 0 < c) (x : M) (a b : Qb (𝓡 3) x) :
    aO.afl
      (aHK g (fun _ => c) contMDiff_const (fun _ => hc)) x a b ↔
        aO.afl g x (Real.sqrt c • a) (Real.sqrt c • b) := by
  have hm (v w : Qb (𝓡 3) x) :
      g.inner x (Real.sqrt c • v) (Real.sqrt c • w) =
        (aHK g (fun _ => c) contMDiff_const (fun _ => hc)).inner x v w := by
    change g.inner x (Real.sqrt c • v) (Real.sqrt c • w) = c * g.inner x v w
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, Real.mul_self_sqrt hc.le]
  unfold aO.afl
  rw [hm, hm, hm]
theorem lUb
    (D : aO g) {c : ℝ} (hc : 0 < c)
    (D' : aO (aHK g (fun _ => c) contMDiff_const (fun _ => hc)))
    (x : M) {a b : Qb (𝓡 3) x}
    (hab : aO.afl g x a b) :
    D'.oH x a b = c⁻¹ * D.oH x a b := by
  let F : M → ℝ := fun _ => -Real.log c / 2
  have hF : Qj (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := contMDiff_const
  have d7 : aHK g (fun _ => c) contMDiff_const (fun _ => hc) =
      aHK g (fun y => Real.exp (-2 * F y))
        (be1 hF) (fun _ => Real.exp_pos _) := by
    have he : (fun y => Real.exp (-2 * F y)) = fun _ => c := by
      funext y
      change Real.exp (-2 * (-Real.log c / 2)) = c
      rw [show -2 * (-Real.log c / 2) = Real.log c by ring, Real.exp_log hc]
    congr 1
    exact he.symm
  revert D'
  rw [d7]
  intro D'
  have he : Real.exp (2 * (-Real.log c / 2)) = c⁻¹ := by
    rw [show 2 * (-Real.log c / 2) = -Real.log c by ring, Real.exp_neg, Real.exp_log hc]
  have hK := lUc g D F hF D'
    (fun _ => 0) (fun _ => -Real.log c / 2) contDiff_const x contMDiffAt_const
    (Filter.Eventually.of_forall (fun _ => rfl)) a b hab.1 hab.2.1 hab.2.2
  simpa only [deriv_const', deriv_const, he, zero_mul, zero_pow (by decide : 2 ≠ 0),
    add_zero, zero_add, sub_zero] using hK
theorem xgM
    (D : aO g) {c : ℝ} (hc : 0 < c)
    (D' : aO (aHK g (fun _ => c) contMDiff_const (fun _ => hc)))
    (x : M) : D'.a1j x = c⁻¹ * D.a1j x := by
  let H := aHK g (fun _ => c) contMDiff_const (fun _ => hc)
  let S : Set ℝ := {k | ∃ a b : Qb (𝓡 3) x,
    aO.afl g x a b ∧ k = D.jW x a b a b}
  let S' : Set ℝ := {k | ∃ a b : Qb (𝓡 3) x,
    aO.afl H x a b ∧ k = D'.jW x a b a b}
  have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hp (a b : Qb (𝓡 3) x) :
      aO.afl H x a b ↔
        aO.afl g x (Real.sqrt c • a) (Real.sqrt c • b) :=
    lUa g hc x a b
  have hK (a b : Qb (𝓡 3) x)
      (hab : aO.afl H x a b) :
      D'.jW x a b a b = c⁻¹ * D.jW x
        (Real.sqrt c • a) (Real.sqrt c • b) (Real.sqrt c • a) (Real.sqrt c • b) := by
    have hbase := (hp a b).mp hab
    have hsec := lUb D hc D' x hbase
    rw [eu2 D' x a b hs hs,
      fWF D x hbase,
      fWF D' x hab] at hsec
    exact hsec
  have hsurj : Function.Surjective (fun a : Qb (𝓡 3) x => Real.sqrt c • a) := by
    intro a
    exact ⟨(Real.sqrt c)⁻¹ • a, by simp only [smul_smul, mul_inv_cancel₀ hs, one_smul]⟩
  have aKF : S' = c⁻¹ • S := by
    ext k
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      exact Set.mem_smul_set.mpr ⟨_, ⟨Real.sqrt c • a, Real.sqrt c • b,
        (hp a b).mp hab, rfl⟩, (hK a b hab).symm⟩
    · intro hk
      obtain ⟨z, ⟨a, b, hab, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hk
      obtain ⟨a', rfl⟩ := hsurj a
      obtain ⟨b', rfl⟩ := hsurj b
      have hab' := (hp a' b').mpr hab
      exact ⟨a', b', hab', (hK a' b' hab').symm⟩
  change sInf S' = c⁻¹ * sInf S
  rw [aKF]
  exact Real.sInf_smul_of_nonneg (inv_nonneg.mpr hc.le) S
theorem jSc
    (D : aO g) {c : ℝ} (hc : 0 < c)
    (D' : aO (aHK g (fun _ => c) contMDiff_const (fun _ => hc)))
    (x : M) : D'.agn x = c⁻¹ * D.agn x := by
  unfold aO.agn
  rw [xgM D hc D' x,
    mul_max_of_nonneg _ _ (inv_nonneg.mpr hc.le)]
  simp only [mul_neg, mul_zero]
section lUd
variable {X : Type v} [Qc X]
  [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
  {h : RiemannianMetric 3 X}
theorem xgN
    (D : aO g) (D' : aO h)
    {f : M → X} {U : Set M} (hU : IsOpen U)
    (hf : Qi (𝓡 3) (𝓡 3) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ a b : Qb (𝓡 3) y,
      g.inner y a b = h.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y a) (mfderiv (𝓡 3) (𝓡 3) f y b))
    {x : M} (hx : x ∈ U) :
    D.a1j x = D'.a1j (f x) := by
  let L := mfderiv (𝓡 3) (𝓡 3) f x
  have hp (a b : Qb (𝓡 3) x) :
      aO.afl g x a b ↔
        aO.afl h (f x) (L a) (L b) := by
    unfold aO.afl
    rw [d7 x hx, d7 x hx, d7 x hx]
  have hsurj : Function.Surjective L :=
    (g.aXJ h x (fun a b => (d7 x hx a b).symm)).2
  have hK (a b : Qb (𝓡 3) x) :
      D.jW x a b a b = D'.jW (f x) (L a) (L b) (L a) (L b) :=
    D.bdj D' hU hf d7 hx a b a b
  unfold aO.a1j
  congr 1
  ext k
  constructor
  · rintro ⟨a, b, hab, hk⟩
    exact ⟨L a, L b, (hp a b).mp hab, hk.trans (hK a b)⟩
  · rintro ⟨a, b, hab, hk⟩
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    exact ⟨a', b', (hp a' b').mpr hab, hk.trans (hK a' b').symm⟩
theorem ddj
    (D : aO g) (D' : aO h)
    {f : M → X} {U : Set M} (hU : IsOpen U)
    (hf : Qi (𝓡 3) (𝓡 3) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ a b : Qb (𝓡 3) y,
      g.inner y a b = h.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y a) (mfderiv (𝓡 3) (𝓡 3) f y b))
    {x : M} (hx : x ∈ U) :
    D.agn x = D'.agn (f x) := by
  unfold aO.agn
  rw [xgN D D' hU hf d7 hx]
end lUd
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M]
  [Qd E₃ M] [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
def dqr (N : d9 g) (s : ℝ) : Set E₃ :=
  aL0 N s ∩ {p | ahr p + s < 2}
theorem jSg (N : d9 g) (s : ℝ) :
    IsOpen (dqr N s) :=
  (bjo N s).inter
    (isOpen_lt (ahr.continuous.add continuous_const) continuous_const)
theorem xg5 (N : d9 g) {s : ℝ}
    (hs : s ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (hs₂ : s < 2) :
    0 ∈ dqr N s := by
  refine ⟨bmU N hs, ?_⟩
  change ahr (0 : E₃) + s < 2
  simpa only [map_zero, zero_add] using hs₂
theorem lUq (N : d9 g)
    (theta : aZ) (s : ℝ) {p : E₃} (hp : p ∈ aL0 N s) :
    N.dD (aku N theta s p) = aw9 theta s p :=
  bPV N (aw9 theta s p) ⟨Set.mem_univ _, hp⟩
theorem jSl (g₀ : k5) (N : d9 g)
    (theta : aZ) (s : ℝ) {p : E₃} (hp : p ∈ dqr N s) :
    (N.dD (aku N theta s p)).2 < aoH g₀ := by
  rw [lUq N theta s hp.1]
  change ahr p + s < g₀.s9.radius + 4
  exact hp.2.trans (by linarith [g₀.s9.radius_pos])
noncomputable def bwc (g₀ : k5) (N : d9 g)
    (theta : aZ) (s : ℝ) :
    E₃ → azR.{u} g₀ (apN g₀ N.epsilon) :=
  aC9 g₀ N ∘ aku N theta s
theorem xg6 (g₀ : k5) (N : d9 g)
    (theta : aZ) (s : ℝ) :
    bwc g₀ N theta s 0 = aC9 g₀ N (N.cO (theta, s)) := by
  simp only [bwc, Function.comp_apply, cJg]
theorem jSf (g₀ : k5) (N : d9 g)
    (theta : aZ) (s : ℝ) {p : E₃} (hp : p ∈ dqr N s) :
    Ql (𝓡 3) (𝓡 3) ∞ (bwc g₀ N theta s) p :=
  (fWL g₀ N
    (chI N theta s hp.1) (jSl g₀ N theta s hp)).comp p
      (a9g N theta s hp.1)
theorem xg7 (g₀ : k5)
    (N : d9 g) (theta : aZ) (s : ℝ) {p : E₃}
    (hp : p ∈ dqr N s) :
    asw g₀ (apN g₀ N.epsilon)
      (bwc g₀ N theta s p) ≠ 0 :=
  pCh g₀ N
    (chI N theta s hp.1) (jSl g₀ N theta s hp)
theorem pB9 (g₀ : k5) (N : d9 g)
    (theta : aZ) (s : ℝ) {p : E₃} (hp : p ∈ dqr N s) :
    aGN g₀ (asw g₀ (apN g₀ N.epsilon)
      (bwc g₀ N theta s p)) = ahr p + s := by
  rw [bwc, Function.comp_apply,
    pCi g₀ N (chI N theta s hp.1)
      (jSl g₀ N theta s hp),
    lUq N theta s hp.1]
  rfl
theorem pB7 (g₀ : k5)
    (N : d9 g) (theta : aZ) (s : ℝ) {p : E₃}
    (hp : p ∈ dqr N s) :
    aHX g₀ N (bwc g₀ N theta s p) =
      aku N theta s p :=
  lUr g₀ N (chI N theta s hp.1)
    (jSl g₀ N theta s hp)
theorem lUj (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (theta : aZ) (s : ℝ) {p : E₃} (hp : p ∈ dqr N s)
    (v : E₃) :
    mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N)
      (bwc g₀ N theta s p)
      (mfderiv (𝓡 3) (𝓡 3) (bwc g₀ N theta s) p v) =
        mfderiv (𝓡 3) (𝓡 3) (aku N theta s) p v := by
  have hF := (dUw g₀ N j8
    (xg7 g₀ N theta s hp)).mdifferentiableAt (by simp)
  have he := (jSf g₀ N theta s hp).mdifferentiableAt (by simp)
  have hinv : aHX g₀ N ∘ bwc g₀ N theta s =ᶠ[𝓝 p]
      aku N theta s := by
    filter_upwards [(jSg N s).mem_nhds hp] with q hq
    exact pB7 g₀ N theta s hq
  have hd := hinv.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp p hF he] at hd
  exact congrArg (fun D => D v) hd
theorem pB8 (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (theta : aZ) (s : ℝ) {p : E₃} (hp : p ∈ dqr N s) :
    (mfderiv (𝓡 3) (𝓡 3) (bwc g₀ N theta s) p).IsInvertible := by
  have hinj : Function.Injective
      (mfderiv (𝓡 3) (𝓡 3) (bwc g₀ N theta s) p) := by
    intro v w heq
    apply (chv N theta s hp.1).injective
    rw [← lUj g₀ N j8 theta s hp v,
      ← lUj g₀ N j8 theta s hp w, heq]
  let D : E₃ →L[ℝ] E₃ := mfderiv (𝓡 3) (𝓡 3) (bwc g₀ N theta s) p
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) rfl).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩
theorem pCg (g₀ : k5) (N : d9 g)
    (theta : aZ) (s : ℝ) {p : E₃} (hp : p ∈ dqr N s) :
    asw g₀ (apN g₀ N.epsilon)
      (bwc g₀ N theta s p) =
        bf4 g₀ (aoH g₀) (aw9 theta s p) := by
  rw [bwc, Function.comp_apply,
    dEO g₀ N (chI N theta s hp.1),
    lUq N theta s hp.1]
theorem xgZ (g₀ : k5) (N : d9 g)
    (j8 : aoH g₀ < N.epsilon⁻¹)
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : aGN g₀
      (asw g₀ (apN g₀ N.epsilon) y) < 2) :
    ∃ (theta : aZ) (s : ℝ), 0 ∈ dqr N s ∧
      bwc g₀ N theta s 0 = y ∧
      s = aGN g₀
        (asw g₀ (apN g₀ N.epsilon) y) := by
  let x := aHX g₀ N y
  have hx := dUv g₀ N j8 y
  have hs : (N.dD x).2 = aGN g₀
      (asw g₀ (apN g₀ N.epsilon) y) :=
    gGU g₀ N j8 y
  refine ⟨(N.dD x).1, (N.dD x).2,
    xg5 N (N.aa3 x hx).2 (hs.trans_lt hy), ?_, hs⟩
  rw [xg6]
  change aC9 g₀ N (N.cO (N.dD x)) = y
  rw [bk7 N hx]
  exact fmB g₀ N j8 y
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
namespace PoincareMT.adY
theorem xjT (x : ℝ) : expNegInvGlue x ≤ 1 := by
  by_cases hx : x ≤ 0
  · simp [expNegInvGlue, hx]
  · rw [expNegInvGlue, if_neg hx]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge hx)))
theorem xjU {C epsilon : ℝ} (hC : 0 ≤ C) (hepsilon : 0 ≤ epsilon)
    (q s : ℝ) : aPf C q epsilon s ≤ C * epsilon := by
  unfold aPf
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (xjT (s / q)) (mul_nonneg hC hepsilon)
theorem pDO {C epsilon : ℝ} (hC : 0 ≤ C) (hepsilon : 0 ≤ epsilon)
    (q s : ℝ) : Real.exp (-2 * C * epsilon) ≤ aAf C q epsilon s := by
  unfold aAf
  apply Real.exp_le_exp.mpr
  linarith [xjU hC hepsilon q s]
theorem xjV (g₀ : k5)
    {C epsilon : ℝ} (hC : 0 ≤ C) (hepsilon : 0 ≤ epsilon)
    (q r : ℝ) (x : cZ) :
    Real.exp (-2 * C * epsilon) ≤ bcH g₀ C q epsilon r x := by
  have hb := lUz g₀ r x
  have hn := mul_le_mul_of_nonneg_left
    (pDO hC hepsilon q (aGN g₀ x)) hb.1
  have ht := mul_le_mul_of_nonneg_left
    (pDO hC hepsilon q (g₀.s9.radius + 4))
    (sub_nonneg.mpr hb.2)
  unfold bcH
  calc
    _ = ewR g₀ r x * Real.exp (-2 * C * epsilon) +
        (1 - ewR g₀ r x) * Real.exp (-2 * C * epsilon) := by ring
    _ ≤ _ := add_le_add hn ht
theorem xjS {A C epsilon : ℝ}
    (hA : 1 < A) (hC : 0 ≤ C) (hepsilon : 0 ≤ epsilon)
    (jh : 0 < 1 - 6 * epsilon)
    (cQ : epsilon ≤ 1 / (A * (6 + 2 * C))) :
    A - 1 < Real.sqrt ((1 - 6 * epsilon) * Real.exp (-2 * C * epsilon)) * A ∧
      Real.sqrt (1 + 6 * epsilon) * A < A + 1 := by
  have agt : 0 < A := by linarith
  have aNG : 0 < 6 + 2 * C := by linarith
  have ad7 : epsilon * (A * (6 + 2 * C)) ≤ 1 :=
    (le_div_iff₀ (mul_pos agt aNG)).mp cQ
  have hexp := Real.add_one_le_exp (-2 * C * epsilon)
  have aam : 1 - (6 + 2 * C) * epsilon ≤
      (1 - 6 * epsilon) * Real.exp (-2 * C * epsilon) := by
    have h := mul_le_mul_of_nonneg_left hexp jh.le
    have mD : 0 ≤ C * epsilon ^ 2 := mul_nonneg hC (sq_nonneg epsilon)
    nlinarith
  have xjW := mul_pos jh (Real.exp_pos (-2 * C * epsilon))
  have htim := mul_le_mul_of_nonneg_right ad7 agt.le
  have afdH := mul_le_mul_of_nonneg_right aam (sq_nonneg A)
  have afdI : (A - 1) ^ 2 <
      ((1 - 6 * epsilon) * Real.exp (-2 * C * epsilon)) * A ^ 2 := by
    nlinarith
  have lpy : 6 * epsilon * A ≤ 1 := by
    have mD : 0 ≤ 2 * C * epsilon * A := by positivity
    nlinarith
  have afdJ := mul_le_mul_of_nonneg_right lpy agt.le
  have afdK : (1 + 6 * epsilon) * A ^ 2 < (A + 1) ^ 2 := by nlinarith
  constructor
  · have aek :
        (Real.sqrt ((1 - 6 * epsilon) * Real.exp (-2 * C * epsilon)) * A) ^ 2 =
          ((1 - 6 * epsilon) * Real.exp (-2 * C * epsilon)) * A ^ 2 := by
      rw [mul_pow, Real.sq_sqrt xjW.le]
    have hnonneg := mul_nonneg
      (Real.sqrt_nonneg ((1 - 6 * epsilon) * Real.exp (-2 * C * epsilon))) agt.le
    nlinarith
  · have aek : (Real.sqrt (1 + 6 * epsilon) * A) ^ 2 = (1 + 6 * epsilon) * A ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hnonneg := mul_nonneg (Real.sqrt_nonneg (1 + 6 * epsilon)) agt.le
    nlinarith
end PoincareMT.adY
end
section
set_option maxSynthPendingDepth 10
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.adY
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
theorem fof (B : abl)
    (c : ℝ) (q : aZ) (s : ℝ) (p : E) :
    amj (fun z v w => c * B z v w) q s p =
      c • amj B q s p := by
  apply cg4
  intro a b
  simp only [amj, bMn,
    smul_apply, smul_eq_mul, vh]
theorem pTx {ε : ℝ} {B₁ B₀ : abl}
    (hB : ∀ z : e8, z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ →
      ∀ v w, B₁ z v w = B₀ z v w)
    (q : aZ) (s : ℝ) {p : E}
    (hp : ahr p + s ∈ Ioo (-ε⁻¹) ε⁻¹) :
    amj B₁ q s p = amj B₀ q s p := by
  apply cg4
  intro a b
  simp only [amj, bMn,
    vh]
  exact hB _ hp _ _
theorem gJk
    {M : Type u} [Qc M] [Qd E M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {f : e8 → M} {ε : ℝ}
    (hf : Qi IC (𝓡 3) ∞ f (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹))
    (q : aZ) (s : ℝ) {p : E}
    (hp : ahr p + s ∈ Ioo (-ε⁻¹) ε⁻¹) :
    amj (oP g f) q s p =
      g.c7 (f ∘ aw9 q s) p := by
  have hfd := (hf.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    (show aw9 q s p ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ from
      ⟨mem_univ _, hp⟩))).mdifferentiableAt (by simp)
  have hcd := (dcx q s p).mdifferentiableAt (by simp)
  apply cg4
  intro a b
  rw [amj, bMn]
  have jU : aqK p + (0, s) =
      (aDs p, ahr p + s) := by
    exact Prod.ext (add_zero _) rfl
  rw [jU]
  change _ = g.inner (f (aw9 q s p))
    (mfderiv (𝓡 3) (𝓡 3) (f ∘ aw9 q s) p
      (EuclideanSpace.basisFun (Fin 3) ℝ a))
    (mfderiv (𝓡 3) (𝓡 3) (f ∘ aw9 q s) p
      (EuclideanSpace.basisFun (Fin 3) ℝ b))
  rw [mfderiv_comp p hfd hcd]
  change _ = g.inner (f (aw9 q s p))
    (mfderiv IC (𝓡 3) f (aw9 q s p)
      (mfderiv (𝓡 3) IC (aw9 q s) p (EuclideanSpace.basisFun (Fin 3) ℝ a)))
    (mfderiv IC (𝓡 3) f (aw9 q s p)
      (mfderiv (𝓡 3) IC (aw9 q s) p (EuclideanSpace.basisFun (Fin 3) ℝ b)))
  rw [cJh, cJh]
  have hP (i : Fin 3) : aDs (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      (oK i).1 := congrArg Prod.fst (b1T i)
  simp only [hP, bXy]
  rfl
private noncomputable def l5L (a b : Fin 3) : Bilin →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ b)).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ a))
private theorem x5p (a b : Fin 3) :
    ‖l5L a b‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro B
  simpa only [l5L, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, OrthonormalBasis.norm_eq_one, mul_one, one_mul] using
    B.le_opNorm₂ (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)
theorem x5q
    (B₁ B₀ : abl) (q : aZ) (s : ℝ)
    (hF : Qh ℝ ∞ (fun p => amj B₁ q s p -
      amj B₀ q s p) 0) (j : ℕ) (a b : Fin 3) :
    ‖iteratedFDeriv ℝ j (fun y =>
        vh B₁ (chartAt E₂ q) y a b -
          vh B₀ (chartAt E₂ q) y a b) (0, s)‖ ≤
      ‖iteratedFDeriv ℝ j (fun p => amj B₁ q s p -
          amj B₀ q s p) 0‖ *
        ‖aqK.symm.toContinuousLinearMap‖ ^ j := by
  let D : E → Bilin := fun p => amj B₁ q s p - amj B₀ q s p
  let L := l5L a b
  let c : n6 := (0, s)
  have heq : (fun y => vh B₁ (chartAt E₂ q) y a b -
      vh B₀ (chartAt E₂ q) y a b) =
      fun y => (L ∘ D ∘ aqK.symm) (y - c) := by
    funext y
    change _ = (amj B₁ q s (aqK.symm (y - c)) -
      amj B₀ q s (aqK.symm (y - c)))
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)
    simp only [sub_apply, amj, bMn,
      ContinuousLinearEquiv.apply_symm_apply, c, sub_add_cancel]
  rw [heq, iteratedFDeriv_comp_sub, sub_self]
  have aj7 := Poincare.Analysis.Calculus.fgZ
    aqK.symm (L ∘ D) j 0
  have heval := L.norm_iteratedFDeriv_comp_left hF (by exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞)
  have doK : ‖iteratedFDeriv ℝ j (L ∘ D) 0‖ ≤ ‖iteratedFDeriv ℝ j D 0‖ :=
    heval.trans ((mul_le_mul_of_nonneg_right (x5p a b)
      (norm_nonneg _)).trans_eq (one_mul _))
  apply aj7.trans
  simpa only [map_zero] using mul_le_mul_of_nonneg_right doK
    (pow_nonneg (norm_nonneg _) j)
theorem l5M (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B₁ B₀ : abl) (q : aZ) (s : ℝ),
      Qh ℝ ∞ (fun p => amj B₁ q s p -
        amj B₀ q s p) 0 →
      ∀ A : ℝ, 0 ≤ A →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun p => amj B₁ q s p -
        amj B₀ q s p) 0‖ ≤ A) →
      ∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh B₁ (chartAt E₂ q) y a b -
            vh B₀ (chartAt E₂ q) y a b) (0, s)‖ ≤ C * A := by
  let C := max 1 ‖aqK.symm.toContinuousLinearMap‖
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C ^ m, pow_pos (lt_of_lt_of_le zero_lt_one hC) m, ?_⟩
  intro B₁ B₀ q s hF A hA hj j hjm a b
  have hp : ‖aqK.symm.toContinuousLinearMap‖ ^ j ≤ C ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ hC hjm)
  exact (x5q B₁ B₀ q s hF j a b).trans
    ((mul_le_mul (hj j hjm) hp (pow_nonneg (norm_nonneg _) j) hA).trans_eq (mul_comm A _))
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD.brk
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qc (aCD k)] [∀ k, Qd cZ (aCD k)]
  [∀ k, Qe (𝓡 3) ∞ (aCD k)] (A : brk aEB aCD)
theorem dqc (P : kD.{0})
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 A.time) {x : cZ}
    (hx : x ∈ A.source k) (v : cZ) :
    Real.exp (-6 * A.apC 0 * t) * aEB.jd x v v ≤
        A.coefficients k t x v v ∧
      A.coefficients k t x v v ≤
        Real.exp (6 * A.apC 0 * t) * aEB.jd x v v := by
  have h := P.aj0 3 (aCD k) (Icc 0 A.time)
    (A.flow k) 0 t (A.apC 0) ⟨le_rfl, A.af7.le⟩ ht ht.1
    (A.bound_pos 0).le (fun s hs q => A.itf k ⟨hs.1, hs.2.trans ht.2⟩ q)
    (A.chart k x) (mfderiv (𝓡 3) (𝓡 3) (A.chart k) x v)
  change Real.exp (-2 * (3 : ℝ) * A.apC 0 * (t - 0)) *
      A.coefficients k 0 x v v ≤ A.coefficients k t x v v ∧
    A.coefficients k t x v v ≤
      Real.exp (2 * (3 : ℝ) * A.apC 0 * (t - 0)) *
        A.coefficients k 0 x v v at h
  rw [A.itg k hx] at h
  norm_num at h ⊢
  exact h
theorem is7 (P : kD.{0})
    {K : Set cZ} (hK : Qm K) :
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ k t, t ∈ Icc 0 A.time →
      ∀ x ∈ K, x ∈ A.source k → ∀ v : cZ,
        a * ‖v‖ ^ 2 ≤ A.coefficients k t x v v ∧
          A.coefficients k t x v v ≤ b * ‖v‖ ^ 2 := by
  have hcont : Qs aEB.jd K :=
    fun x _ => (aEB.afL x).continuousAt.continuousWithinAt
  obtain ⟨a, ha, jG⟩ := b4G hK hcont
    (fun x _ v hv => aEB.pos x v hv)
  have hnorm : ∃ b : ℝ, ∀ x ∈ K, ‖aEB.jd x‖ ≤ b :=
    hK.exists_bound_of_continuousOn (f := aEB.jd) hcont
  obtain ⟨b, hb⟩ := hnorm
  have j4 (x : cZ) (hx : x ∈ K) (v : cZ) :
      aEB.jd x v v ≤ max b 0 * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖aEB.jd x v v‖ := le_abs_self _
      _ ≤ ‖aEB.jd x‖ * ‖v‖ * ‖v‖ :=
        (aEB.jd x).le_opNorm₂ v v
      _ = ‖aEB.jd x‖ * ‖v‖ ^ 2 := by ring
      _ ≤ max b 0 * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((hb x hx).trans (le_max_left _ _)) (sq_nonneg _)
  refine ⟨Real.exp (-6 * A.apC 0 * A.time) * a,
    Real.exp (6 * A.apC 0 * A.time) * max b 0,
    mul_pos (Real.exp_pos _) ha, by positivity, ?_⟩
  intro k t ht x hx hsource v
  have hnonneg : 0 ≤ aEB.jd x v v :=
    (mul_nonneg ha.le (sq_nonneg _)).trans (jG x hx v)
  have mK := A.dqc P k ht hsource v
  have htime := mul_le_mul_of_nonneg_left ht.2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (A.bound_pos 0).le)
  constructor
  · calc
      _ = Real.exp (-6 * A.apC 0 * A.time) * (a * ‖v‖ ^ 2) := by ring
      _ ≤ Real.exp (-6 * A.apC 0 * A.time) *
          aEB.jd x v v :=
        mul_le_mul_of_nonneg_left (jG x hx v) (Real.exp_pos _).le
      _ ≤ Real.exp (-6 * A.apC 0 * t) *
          aEB.jd x v v :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hnonneg
      _ ≤ _ := mK.1
  · calc
      _ ≤ Real.exp (6 * A.apC 0 * t) *
          aEB.jd x v v := mK.2
      _ ≤ Real.exp (6 * A.apC 0 * A.time) *
          aEB.jd x v v :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htime) hnonneg
      _ ≤ Real.exp (6 * A.apC 0 * A.time) * (max b 0 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (j4 x hx v) (Real.exp_pos _).le
      _ = _ := by ring
theorem lQB (k : ℕ) (t : ℝ) (x : cZ)
    {b : ℝ} (hb : 0 ≤ b) (j4 : ∀ v, A.coefficients k t x v v ≤ b * ‖v‖ ^ 2) :
    ‖A.coefficients k t x‖ ≤ b := by
  apply atf.cyO _ hb
  · intro u v
    exact ((A.flow k).metric t).symm _ _ _
  · intro v
    have hn : 0 ≤ A.coefficients k t x v v := by
      let w := mfderiv (𝓡 3) (𝓡 3) (A.chart k) x v
      change 0 ≤ ((A.flow k).metric t).inner (A.chart k x) w w
      by_cases hw : w = 0
      · simp [hw]
      · exact (((A.flow k).metric t).pos _ _ hw).le
    rw [abs_of_nonneg hn]
    exact j4 v
end PoincareMT.nD.brk
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (cz7)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (dMZ)
end PoincareMT.M04
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (lyE)
end PoincareMT.Proofs.M03
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem w2u (D : aO g) (k : ℕ) :
    Jc (D.aah k) := by
  have hT := D.bdw D.enb k
  have h := (M04.contMDiff_tensorNorm_sq g hT).continuous.sqrt
  convert! h using 1
  funext x
  exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
theorem w19 (D : aO g)
    (k : ℕ) {K : Set M} (hK : Qm K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, D.aah k x ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (w2u D k).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
theorem atH (D : aO g) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ D.aF := by
  intro x
  have hT := (M04.isSmoothCovariantTensor_ricciEvaluation D).ak7 (g := g)
  have h := hT.ceh (x := x) (X := fun i : Fin 0 => Fin.elim0 i)
    (fun i => Fin.elim0 i)
  convert! h using 1
theorem w2b (D : aO g)
    {K : Set M} (hK : Qm K)
    (hpos : ∀ x ∈ K, 0 < D.aF x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K,
      C⁻¹ ≤ D.aF x ∧ D.aF x ≤ C := by
  have hcont : Qs D.aF K :=
    (atH D).continuous.continuousOn
  obtain ⟨A, hA⟩ := hK.bddAbove_image hcont
  have hinv : Qs (fun x => (D.aF x)⁻¹) K :=
    hcont.inv₀ (fun x hx => ne_of_gt (hpos x hx))
  obtain ⟨B, hB⟩ := hK.bddAbove_image hinv
  refine ⟨max 1 (max A B), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx
  constructor
  · apply (inv_le_comm₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (hpos x hx)).mpr
    exact (hB ⟨x, hx, rfl⟩).trans ((le_max_right A B).trans (le_max_right _ _))
  · exact (hA ⟨x, hx, rfl⟩).trans ((le_max_left A B).trans (le_max_right _ _))
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
theorem wXN {a r : ℝ} (ha : 0 ≤ a) (hr : r < a) :
    deriv (a5Q a) r = -aSj a r / 4 := by
  have he : a5Q a =ᶠ[𝓝 r] (fun s => Real.cos (s / 2)) := by
    filter_upwards [Iio_mem_nhds hr] with s hs
    exact isG hs.le
  have h := (((hasDerivAt_id' r).div_const 2).cos).congr_of_eventuallyEq he
  rw [h.deriv, jQg ha hr.le]
  ring
theorem wXO {a r : ℝ} (ha : 0 ≤ a) (hr : r ≤ a) :
    a5Q a r ^ 2 = 1 - aSj a r ^ 2 / 4 := by
  rw [isG hr, jQg ha hr]
  nlinarith only [Real.sin_sq_add_cos_sq (r / 2)]
set_option backward.isDefEq.respectTransparency false in
theorem pvP {a : ℝ} (ha : 0 < a) (hapi : a ≤ Real.pi / 2)
    (D : aO (bDk a ha hapi))
    {x : cZ} (hx : ‖x‖ < a) (u v : cZ) :
    D.jW x u v u v = (1 / 4 : ℝ) *
      (aXt a x u u * aXt a x v v - aXt a x u v ^ 2) := by
  have hoff {y : cZ} (hy : y ≠ 0) (hyr : ‖y‖ < a) :
      D.jW y u v u v = (1 / 4 : ℝ) *
        (aXt a y u u * aXt a y v v - aXt a y u v ^ 2) :=
    wWY ha hapi D hy
      (wXN ha.le hyr) (wXO ha.le hyr.le) u v
  by_cases hx0 : x = 0
  · subst x
    let : PerfectSpace cZ := perfectSpace_of_module ℝ cZ
    have hi (p q : cZ) : Jc (fun y => aXt a y p q) :=
      ((pvU ha).continuous.clm_apply continuous_const).clm_apply
        continuous_const
    have hg : Jc (fun y => (1 / 4 : ℝ) *
        (aXt a y u u * aXt a y v v - aXt a y u v ^ 2)) :=
      continuous_const.mul (((hi u u).mul (hi v v)).sub ((hi u v).pow 2))
    have he : (fun y => D.jW y u v u v) =ᶠ[𝓝[≠] (0 : cZ)]
        (fun y => (1 / 4 : ℝ) *
          (aXt a y u u * aXt a y v v - aXt a y u v ^ 2)) := by
      have hb : Metric.ball (0 : cZ) a ∈ 𝓝[≠] (0 : cZ) :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : cZ) ha)
      filter_upwards [hb, self_mem_nhdsWithin] with y hy hy0
      apply hoff
      · simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hy0
      · simpa only [dist_zero_right] using Metric.mem_ball.mp hy
    exact tendsto_nhds_unique_of_eventuallyEq
      ((wRd D u v u v).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he
  · exact hoff hx0 hx
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T3Space M] [Qx M] [BorelSpace M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem wOT
    {C : l5.{u}} {origin scale : ℝ}
    {K : Set ℝ} {U : Set C.carrier}
    (e : abI (G) C origin scale K U)
    (hU : IsOpen U) (hK : IsPreconnected K) (hzero : 0 ∈ K)
    {g : RiemannianMetric 3 C.carrier} (N : d9 g)
    (hNU : N.carrier ⊆ U) (hI : Ioc (-1 : ℝ) 0 ⊆ K)
    (sigma : ℝ) (oO : 0 < sigma) (jg : scale = sigma⁻¹ ^ 2)
    (hscalar : 0 < (G).scalar (e.aaF 0 hzero N.center))
    (irt : sigma = ((G).scalar (e.aaF 0 hzero N.center)) ^ (-1 / 2 : ℝ))
    (lZ : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (avJ e N.cO)) :
    ∃ Ns : zS (G) (origin + 0 / scale) N.epsilon,
      Ns.center = e.forward 0 hzero N.center := by
  subst scale
  have hzero' : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  let f := e.forward 0 hzero
  let irx := e.inverse 0 hzero
  let V := f '' N.carrier
  let c := N.coordinate.trans (e.wOW hNU 0 hzero)
  let coordinate := f ∘ N.cO
  let inverse := N.dD ∘ irx
  let e' := flI R e N.center hzero N.carrier
    (Ioc (-1 : ℝ) 0) hI
  have hinv (x : ((G).slice (origin + 0 / sigma⁻¹ ^ 2)).carrier) (hx : x ∈ V) :
      irx x ∈ N.carrier := by
    obtain ⟨y, hy, rfl⟩ := hx
    simpa only [irx, f, e.tA 0 hzero (hNU hy)] using hy
  have apV : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
    (e.aa6 0 hzero).comp N.acz
      (fun _ hz => hNU (N.a4z hz.2))
  have yQ : Qi (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ inverse V :=
    N.afX.comp
      ((e.yF 0 hzero).mono (image_mono hNU)) hinv
  have mK : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (avJ e' coordinate) := by
    apply lZ.congr_cylinder
    intro s hs z hz v w
    exact (wOv R e hU hK N.center
      hzero N.rO hNU (Ioc (-1 : ℝ) 0) hI (convex_Ioc _ _).isPreconnected
      hzero' hs
      ((N.acz.contMDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt
          (by simp)) (N.a4z hz) v w).symm
  refine ⟨{
    epsilon_pos := N.epsilon_pos
    center := f N.center
    aiy := hscalar
    scale := sigma
    iO := oO
    bII := irt
    carrier := V
    rO := e.irl hU N.rO hNU hzero
    coordinate := c
    cO := coordinate
    cO_eq := ?_
    acz := apV
    dD := inverse
    aa3 := fun x hx => (N.aa3 _ (hinv x hx)).2
    dD_left := ?_
    dD_right := ?_
    afX := yQ
    lK := f '' N.lK
    amF := ?_
    aay := mem_image_of_mem f N.aay
    abQ := image_mono N.abQ
    alC := e'
    bWY := ?_
    aj0 := mK
  }, rfl⟩
  · intro z
    exact congrArg f (N.cO_eq z)
  · intro z
    change N.dD (e.inverse 0 hzero (e.forward 0 hzero (N.coordinate z))) = _
    rw [e.tA 0 hzero (hNU (N.coordinate z).property)]
    exact N.dD_left z
  · intro x hx
    have hy := hinv x hx
    have hN := congrArg (fun y : N.carrier => (y : C.carrier))
      (N.dD_right (irx x) hy)
    rw [N.cO_eq] at hN
    change f (N.cO (N.dD (irx x))) = x
    exact (congrArg f hN).trans (e.z7 0 hzero ((image_mono hNU) hx))
  · rw [N.amF, image_image]
    rfl
  · intro h x _
    exact psa R e N.center hzero N.carrier
      (Ioc (-1 : ℝ) 0) hI h x
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T3Space M] [Qx M] [BorelSpace M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem wPX
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9
      (bo4 (G) p mo aG4) J)
    (hJ : UniqueDiffOn ℝ J) (q : C.limit.rS.carrier) (j r : ℕ)
    (K : Set (ℝ × EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K)
    (hdom : K ⊆ {z | z ∈ aXr C.limit q ∧
      (extChartAt (𝓡 3) q).symm z.2 ∈ C.exhaustion.space j})
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    letI := C.limit.carrier.topologicalSpace
    letI := C.limit.carrier.chartedSpace
    letI := C.limit.carrier.isManifold
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
      K ⊆ Icc (-C.exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target ∧
      ∀ a b : Fin 3, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ r
            (fun y => azQ (C.embedding k) q a b (z.1, y)) z.2 -
          iteratedFDeriv ℝ r
            (fun y => d5.ahT C.limit.carrier q
              (fun t x v w => (C.limit.flow.metric t).inner x v w) a b (z.1, y)) z.2‖ <
          epsilon := by
  let := C.limit.carrier.topologicalSpace
  let := C.limit.carrier.chartedSpace
  let := C.limit.carrier.isManifold
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := ℝ) (fun _ : Fin r =>
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
  obtain ⟨N, hjN, hN⟩ := C.aWC q j r K hK hdom epsilon hepsilon
  refine ⟨N, hjN, fun k hk => ⟨(hN k hk).1, fun a b z hz => ?_⟩⟩
  have hzk := (hN k hk).1 hz
  have hzl := (hdom hz).1
  let Dk := iteratedFDerivWithin ℝ r (azQ (C.embedding k) q a b)
    (Icc (-C.exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target) z
  let D0 := iteratedFDerivWithin ℝ r
    (d5.ahT C.limit.carrier q
      (fun t x v w => (C.limit.flow.metric t).inner x v w) a b)
    (aXr C.limit q) z
  have hsource : iteratedFDeriv ℝ r
      (fun y => azQ (C.embedding k) q a b (z.1, y)) z.2 = P Dk :=
    psW R (C.embedding k)
      (C.exhaustion.ak0 k) (convex_Icc _ _).isPreconnected
      (uniqueDiffOn_Icc (neg_lt_zero.mpr (C.exhaustion.af7 k))) q r a b z
      ⟨hzk.1, hzk.2, C.exhaustion.avu (hjN.trans hk) (hdom hz).2⟩
  have abE : iteratedFDeriv ℝ r
      (fun y => d5.ahT C.limit.carrier q
        (fun t x v w => (C.limit.flow.metric t).inner x v w) a b (z.1, y)) z.2 = P D0 :=
    flM (C.limit.flow.dSp q a b)
      hJ (isOpen_extChartAt_target q) hzl.1 hzl.2 (WithTop.coe_le_coe.mpr le_top)
  rw [hsource, abE, ← map_sub]
  exact ((Dk - D0).norm_compContinuous_linearIsometry_le
    (fun _ : Fin r => LinearIsometry.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).trans_lt
      ((hN k hk).2 a b z hz)
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T3Space M] [ConnectedSpace M] [SecondCountableTopology M]
  [Qx M] [BorelSpace M]
  {I : mO} {F : bY n M I.domain}
theorem w1q
    (R : asF F.metric I)
    (asq : a0G R.aIM)
    {T aUx tau l0 : ℝ} (hT : T ∈ I.domain)
    (out : eOR (aY6 R asq) M I
      R.product.amx R.product.aGg F T aUx
      (itm (I := I) (F := F) R asq hT aUx))
    {x : (aY6 R asq).Point}
    (E : acB (aY6 R asq) T x)
    (H : alT (aY6 R asq) T tau x E)
    (hmax : tau < aUx) (hmem : T - tau ∈ I.domain)
    {Omega : Set M} (aoV : IsOpen Omega)
    (hbound : ∀ y ∈ Omega,
      aat F T (bld R.product x) y tau ≤ l0) :
    ∃ W : Set ((aY6 R asq).Horizontal x),
      IsOpen W ∧ W ⊆ H.carrier ∧
      (∀ Z ∈ W, E.bmG Z (Real.sqrt tau) ≤ l0) ∧
      m7 ((aY6 R asq).slices
        (T - tau)).abN (H.ahe '' W) =
        m7 (F.metric (T - tau)) Omega := by
  let iota := R.product.ag2 ⟨T - tau, hmem⟩
  let B := iota '' Omega
  have hB : IsOpen B := iota.toHomeomorph.isOpenMap _ aoV
  have hx : x ∈ range R.product.amx.tol9 := by
    rw [cIe]; trivial
  have kL : m7
      ((aY6 R asq).slices (T - tau)).abN
      (H.ahe '' H.carrier)ᶜ = 0 := by
    have h := out.idc tau x E H hmax hx
    simpa only [cIe, mem_univ, ofPred_true,
      compl_eq_univ_sdiff] using h
  obtain ⟨W, hW, hWH, hWB, hvol⟩ := wYp H.rO
    H.dQ8 _ kL hB
  have r8 : bld R.product '' ((fun q => q.val) '' B) = Omega := by
    change bld R.product ''
      ((fun q => q.val) '' (iota '' Omega)) = Omega
    rw [image_image, image_image]
    have heq : (fun z => bld R.product (iota z).val) = id := by
      funext z
      rw [fWa, R.product.b1d]
      rfl
    rw [heq, image_id]
  have w1R : m7
      ((aY6 R asq).slices (T - tau)).abN B =
      m7 (F.metric (T - tau)) Omega := by
    have hc : (fun q => q.val) '' B ⊆ range R.product.amx.tol9 := by
      rw [cIe]
      exact subset_univ _
    have h := out.lk1 tau H.ai5 hmax B hB.measurableSet hc
    change m7
      ((aY6 R asq).slices (T - tau)).abN B =
      m7 (F.metric (T - tau))
        (bld R.product '' ((fun q => q.val) '' B)) at h
    exact h.trans (congrArg _ r8)
  refine ⟨W, hW, hWH, ?_, hvol.trans w1R⟩
  intro Z hZ
  obtain ⟨y, hy, hey⟩ := hWB (mem_image_of_mem H.ahe hZ)
  rw [w1L R asq hT out E H hmax.le Z (hWH hZ)]
  have hp : bld R.product (H.av4 Z) = y := by
    rw [← H.bPn Z (hWH hZ), ← hey,
      fWa, R.product.b1d]
  rw [hp]
  exact hbound y hy
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.rH
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
theorem fUG (g : RiemannianMetric n N)
    {f : M → N} (hf : Qj (𝓡 n) (𝓡 n) ∞ f) :
    vX (k := 2) (fun x v =>
      g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x (v 0))
        (mfderiv (𝓡 n) (𝓡 n) f x (v 1))) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨g.toRiemannianMetric⟩
  constructor
  · intro x
    refine ⟨MultilinearMap.mk' (R := ℝ) _ ?_ ?_, fun _ => rfl⟩
    · intro v i a b
      fin_cases i <;> simp [map_add]
    · intro v i r a
      fin_cases i <;> simp [map_smul]
  · intro U hU X hX x hx
    have hV (i : Fin 2) : Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
        (fun y => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (f y)
          (mfderiv (𝓡 n) (𝓡 n) f y (X i y))) x :=
      ((hf x).mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
        ((hX i).contMDiffAt (hU.mem_nhds hx)) (hf x)
    exact ((hV 0).inner_bundle (hV 1)).contMDiffWithinAt
theorem ev7 (g : RiemannianMetric n M) :
    vX (k := 2) (fun x v => g.inner x (v 0) (v 1)) := by
  simpa only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq] using
    fUG g (f := id) contMDiff_id
theorem ppi
    {g : RiemannianMetric n M} {h : RiemannianMetric n N}
    (D : aO g) (D' : aO h) {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : Qi (𝓡 n) (𝓡 n) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {k : ℕ} {S : r6 n M k} {T : r6 n N k}
    (hS : vX S) (hT : vX T)
    (hST : ∀ y ∈ U, ∀ v,
      S y v = T (f y) (fun i => mfderiv (𝓡 n) (𝓡 n) f y (v i)))
    (m : ℕ) {x : M} (hx : x ∈ U) :
    g.acp (D.aaC S m) x =
      h.acp (D'.aaC T m) (f x) := by
  obtain ⟨e, he⟩ := hinv x hx
  have he' (v : Qb (𝓡 n) x) : e v = mfderiv (𝓡 n) (𝓡 n) f x v :=
    congrArg (fun L => L v) he
  obtain ⟨A, hA⟩ := (D'.bdw hT m).1 (f x)
  apply g.fFh h _ _ x (f x) e.toLinearEquiv _ _ A hA
  · intro u v
    simpa only [ContinuousLinearEquiv.coe_toLinearEquiv, he',
      ContinuousLinearEquiv.coe_coe] using (d7 x hx u v).symm
  · intro v
    simpa only [ContinuousLinearEquiv.coe_toLinearEquiv, he',
      ContinuousLinearEquiv.coe_coe] using
      D.fFg D' hU hf hinv d7 hS hT hST m hx v
theorem ppf {X : Type*} [Qc X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    {g : RiemannianMetric 3 X} {epsilon : ℝ} (R : amn g epsilon) :
    vX (fun y v => R.scale * bax g R.forward y v -
      R.afY.inner y (v 0) (v 1)) :=
  ((fUG g R.aa6).const_mul R.scale).sub
    (ev7 R.afY)
theorem ppg {X : Type*} [Qc X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    {g : RiemannianMetric 3 X} {epsilon : ℝ} (R : amn g epsilon)
    {j : ℕ} (hj : j ≤ ⌊epsilon⁻¹⌋₊) (x : R.model.carrier) :
    R.afY.acp (R.aCP.aaC
      (fun y v => R.scale * bax g R.forward y v -
        R.afY.inner y (v 0) (v 1)) j) x < epsilon := by
  obtain ⟨B, hB, nQ⟩ := R.aj0
  exact lLt R.afY R.aCP
    (fun y v => R.scale * bax g R.forward y v) hj R.epsilon_pos
    ((nQ x).trans_lt hB)
theorem pph {X : Type*} [Qc X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    {g : RiemannianMetric 3 X} {epsilon : ℝ} (R : amn g epsilon)
    (x : R.model.carrier) (v : Qb (𝓡 3) x) :
    (1 - epsilon) * R.afY.inner x v v ≤
        R.scale * g.inner (R.forward x) (mfderiv (𝓡 3) (𝓡 3) R.forward x v)
          (mfderiv (𝓡 3) (𝓡 3) R.forward x v) ∧
      R.scale * g.inner (R.forward x) (mfderiv (𝓡 3) (𝓡 3) R.forward x v)
        (mfderiv (𝓡 3) (𝓡 3) R.forward x v) ≤
          (1 + epsilon) * R.afY.inner x v v := by
  let T : r6 3 R.model.carrier 2 := fun y z =>
    R.scale * bax g R.forward y z -
      R.afY.inner y (z 0) (z 1)
  obtain ⟨A, hA⟩ := (ppf R).1 x
  have hn : R.afY.acp T x < epsilon :=
    ppg R (Nat.zero_le _) x
  have hv : 0 ≤ R.afY.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (R.afY.pos x v hv).le
  have hp : (∏ i : Fin 2, R.afY.cV x (![v, v] i)) =
      R.afY.inner x v v := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RiemannianMetric.cV, ← sq, Real.sq_sqrt hv]
  have hh := bSa R.afY T x A hA ![v, v]
  rw [hp] at hh
  have hb := abs_le.mp (hh.trans (mul_le_mul_of_nonneg_right hn.le hv))
  dsimp only [T, bax, Matrix.cons_val_zero, Matrix.cons_val_one] at hb
  constructor <;> nlinarith [hb.1, hb.2]
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH
  (cz7 ffX cqY cf3 awa b5P)
end PoincareMT.M04
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem dMC
    (D : aO g) {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {γ : ℝ → M} {s : Set ℝ} (hγ : g.og γ s)
    {t : ℝ} (ht : t ∈ s) (htU : γ t ∈ U) :
    Qr (deriv (f ∘ γ))
      (D.k8 f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) t := by
  have hγt := hγ.contMDiffAt ht
  have b0m : ∀ᶠ u in 𝓝 t, γ u ∈ U :=
    hγt.continuousAt.preimage_mem_nhds (hU.mem_nhds htU)
  obtain ⟨p, q, w, hlocal⟩ := hγ t ht
  let c := extChartAt (𝓡 n) p
  let F := f ∘ c.symm
  have hF (x : Qa ℝ (Fin n)) (hx : x ∈ c.target)
      (hxU : c.symm x ∈ U) : Qh ℝ ∞ F x := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (hf.contMDiffAt (hU.mem_nhds hxU)).comp x
      ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) p hx).contMDiffAt
        (extChartAt_target_mem_nhds' hx))
  have fO : ∀ᶠ u in 𝓝 t,
      Qr (f ∘ γ) (fderiv ℝ F (q u) (w u)) u := by
    filter_upwards [hlocal, hlocal.eventually_nhds, b0m] with u hu hue huU
    have tuj : c.symm (q u) ∈ U := hu.1 ▸ huU
    have hd := ((hF (q u) hu.2.1 tuj).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt u hu.2.2.1
    apply hd.congr_of_eventuallyEq
    filter_upwards [hue] with v hv
    exact congrArg f hv.1
  have hqt := hlocal.self_of_nhds
  have obp : c.symm (q t) ∈ U := hqt.1 ▸ htU
  have kJ := (((hF (q t) hqt.2.1 obp).fderiv_right (m := ∞)
    (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hqt.2.2.1
  have aaL := kJ.clm_apply hqt.2.2.2
  have hH := D.gmn p hqt.2.1
    (hf.contMDiffAt (hU.mem_nhds obp)) (w t) (w t)
  have hL5 : Qr (deriv (f ∘ γ))
      (D.k8 f (c.symm (q t))
        (mfderiv (𝓡 n) (𝓡 n) c.symm (q t) (w t))
        (mfderiv (𝓡 n) (𝓡 n) c.symm (q t) (w t))) t := by
    rw [hH]
    have hd : Qr (fun u => fderiv ℝ F (q u) (w u))
        (fderiv ℝ (fderiv ℝ F) (q t) (w t) (w t) -
          fderiv ℝ F (q t)
            (abq.aaZ
              (g.c7 c.symm) (q t) (w t) (w t))) t := by
      simpa +instances only [Function.comp_def, map_neg, ← sub_eq_add_neg,
        abq.cem] using aaL
    exact hd.congr_of_eventuallyEq (fO.mono fun _ hu => hu.deriv)
  have aak : γ =ᶠ[𝓝 t] fun u => c.symm (q u) := hlocal.mono fun _ hu => hu.1
  have hc := ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) p hqt.2.1).contMDiffAt
    (extChartAt_target_mem_nhds' hqt.2.1)).mdifferentiableAt (by simp)
  have hv := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp t hc hqt.2.2.1.differentiableAt.mdifferentiableAt)
  rw [mfderiv_eq_fderiv] at hv
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u => c.symm (q u)) t 1 =
    mfderiv (𝓡 n) (𝓡 n) c.symm (q t) (deriv q t) at hv
  rw [hqt.2.2.1.deriv] at hv
  rw [aak.mfderiv_eq, aak.self_of_nhds, hv]
  exact hL5
end PoincareMT.aO
end
section
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.fa6
open aOe ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem trJ
    (D : aO g) {q : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → Qb (𝓡 n) (q t)} {K c : ℝ}
    (hI : IsOpen I) (hq : Qi 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    (hJ : ∀ t ∈ I, Qh ℝ ∞ (af5 q (q t) J) t)
    (hsub : Icc 0 1 ⊆ I)
    (hjac : ∀ t ∈ I, afs g q (afs g q J 1) 1 t =
      -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
    (hK : ∀ t ∈ Icc 0 1, D.iQ (q t) ≤ K)
    (hc : ∀ t ∈ Icc 0 1, g.cV (q t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = c)
    (hcr : c ≤ Poincare.ODE.Jacobi.a5b K / 4) (hJ0 : J 0 = 0) :
    g.cV (q 0) (afs g q J 1 0) ^ 2 / 2 ≤
      g.inner (q 1) (afs g q J 1 1) (J 1) := by
  have h01 : (0 : ℝ) < 1 := by norm_num
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hK0 : 0 ≤ K := (Real.sqrt_nonneg _).trans (hK 0 hzero)
  have hc0 : 0 ≤ c := by rw [← hc 0 hzero]; exact Real.sqrt_nonneg _
  have aCV : 4 * c ≤ Poincare.ODE.Jacobi.a5b K := by linarith
  have hcoeff : K * c ^ 2 ≤ 1 / 16 := by
    have h := Poincare.ODE.Jacobi.tsc
      hK0 (by positivity : 0 ≤ 4 * c) aCV
    nlinarith only [h]
  obtain ⟨P, hP0, hPi, hP, hpair, aWf⟩ :=
    jjG D h01 hI hq hJ hsub hjac hK hc hJ0
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) (q 0)) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) (q 0)
  let e : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) (q 0) :=
    (show EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) (q 0) from
      LinearEquiv.refl ℝ _).toContinuousLinearEquiv
  let y := fun s => e ((P s).inverse (J s))
  let v := fun s => e ((P s).inverse (afs g q J 1 s))
  let v' := fun s => e ((P s).inverse
    (afs g q (afs g q J 1) 1 s))
  have d4i (u : Qa ℝ (Fin n)) : ‖e u‖ = g.cV (q 0) u := by
    change ‖e u‖ = Real.sqrt (inner ℝ (e u) (e u))
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have oaI (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u : Qa ℝ (Fin n)) :
      ‖e ((P t).inverse u)‖ = g.cV (q t) u := by
    rw [d4i]
    have hp := hpair t ht ((P t).inverse u) ((P t).inverse u)
    rw [(hPi t ht).self_apply_inverse] at hp
    exact congrArg Real.sqrt hp.symm
  have hv0 : ‖v 0‖ = g.cV (q 0) (afs g q J 1 0) :=
    oaI 0 hzero _
  have jnA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Qr v (v' t) t := by
    have hqt := hq.contMDiffAt (hI.mem_nhds (hsub ht))
    have hDJ := djR g hI hq hJ (hsub ht) (mem_extChartAt_source _)
    exact e.hasFDerivAt.comp_hasDerivAt t
      (bZL g h01 ht hPi hqt (hP t ht)
        (hDJ.differentiableAt (by simp)))
  have tsd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g.cV (q t) (J t) ≤ 3 * ‖v 0‖ / 2 := by
    have hs := Poincare.ODE.Jacobi.oaJ hK0 hc0 hcr ht
    have hs' : K * c ^ 2 * Real.exp (max 1 (K * c ^ 2) * 1) * t ^ 2 ≤ 3 := by
      simpa only [mul_one] using hs.trans (by norm_num : (1 : ℝ) / 4 ≤ 3)
    have hj := ((aWf t ht).2 hs').2
    rw [← hv0] at hj
    nlinarith [mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (v 0))]
  have tse (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖v' t‖ ≤ ‖v 0‖ / 8 := by
    dsimp only [v']
    rw [hjac t (hsub ht), map_neg, map_neg, norm_neg, oaI t ht]
    have hn := goM D (q t) (J t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
    rw [hc t ht] at hn
    have kq : g.cV (q t)
        (D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) ≤
        (K * c ^ 2) * g.cV (q t) (J t) := by
      calc
        _ ≤ D.iQ (q t) * g.cV (q t) (J t) * c * c := hn
        _ = (D.iQ (q t) * c ^ 2) * g.cV (q t) (J t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hK t ht) (sq_nonneg c)) (Real.sqrt_nonneg _)
    have h := mul_le_mul hcoeff (tsd t ht) (Real.sqrt_nonneg _) (by norm_num)
    nlinarith [kq, h, norm_nonneg (v 0)]
  have tsf : ‖v 1 - v 0‖ ≤ ‖v 0‖ / 8 := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (jnA t ht).hasDerivWithinAt)
      (fun t ht => tse t (Ico_subset_Icc_self ht))
    exact h
  have tsg : ‖y 1 - (1 : ℝ) • v 0‖ ≤ 1 * ‖v 0‖ / 8 := by
    have awd := (aWf 1 hone).1
    have heq : y 1 - (1 : ℝ) • v 0 =
        e ((P 1).inverse (J 1) -
          (show EuclideanSpace ℝ (Fin n) from afs g q J 1 0)) := by
      simp only [y, v, hP0, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
        map_sub, one_smul]
    rw [heq, d4i]
    simp only [one_smul, one_pow, mul_one] at awd
    rw [← hv0] at awd
    have hs := Poincare.ODE.Jacobi.oaJ hK0 hc0 hcr hone
    simp only [one_pow, mul_one] at hs
    have h := mul_le_mul_of_nonneg_right hs (norm_nonneg (v 0))
    nlinarith [awd, h, norm_nonneg (v 0)]
  have h := Poincare.ODE.Jacobi.tsh zero_le_one tsf tsg
  have tsi : inner ℝ (v 1) (y 1) =
      g.inner (q 1) (afs g q J 1 1) (J 1) := by
    change g.inner (q 0) ((P 1).inverse (afs g q J 1 1))
      ((P 1).inverse (J 1)) = _
    rw [← hpair 1 hone, (hPi 1 hone).self_apply_inverse, (hPi 1 hone).self_apply_inverse]
  simpa only [one_mul, hv0, tsi] using h
end PoincareMT.fa6
end
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem oaG
    (g : RiemannianMetric n M)
    (e : Qk (Qa ℝ (Fin n)) M)
    (he : Qi (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qi (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {q : M} (hq : q ∈ e.target) (hpos : 0 < ‖e.symm q‖)
    (afr : ∀ w : Qa ℝ (Fin n),
      g.inner q (mfderiv (𝓡 n) (𝓡 n) e (e.symm q) (e.symm q))
        (mfderiv (𝓡 n) (𝓡 n) e (e.symm q) w) = inner ℝ (e.symm q) w) :
    Qu
      (fun y => ‖e.symm ((extChartAt (𝓡 n) q).symm y)‖)
      (‖e.symm q‖⁻¹ •
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from
          g.inner q (mfderiv (𝓡 n) (𝓡 n) e (e.symm q) (e.symm q))))
      (extChartAt (𝓡 n) q q) := by
  have hd := g.kUv e he hei hq afr
  have hsq := hd.const_mul 2
  have hcenter : (extChartAt (𝓡 n) q).symm (extChartAt (𝓡 n) q q) = q :=
    (extChartAt (𝓡 n) q).left_inv (mem_extChartAt_source q)
  have hnonzero : 2 * (‖e.symm ((extChartAt (𝓡 n) q).symm
      (extChartAt (𝓡 n) q q))‖ ^ 2 / 2) ≠ 0 := by
    rw [hcenter]
    nlinarith
  have hroot := hsq.sqrt hnonzero
  have hI8 := hroot.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun y => show
      ‖e.symm ((extChartAt (𝓡 n) q).symm y)‖ =
        Real.sqrt (2 * (‖e.symm ((extChartAt (𝓡 n) q).symm y)‖ ^ 2 / 2)) by
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sqrt_sq (norm_nonneg _)]))
  apply hI8.congr_fderiv
  rw [hcenter, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.sqrt_sq (norm_nonneg _)]
  ext w
  simp only [smul_apply, smul_eq_mul]
  field_simp
theorem tr7
    (g : RiemannianMetric n M)
    (e₁ e₂ : Qk (Qa ℝ (Fin n)) M)
    (he₁ : Qi (𝓡 n) (𝓡 n) ∞ e₁ e₁.source)
    (he₂ : Qi (𝓡 n) (𝓡 n) ∞ e₂ e₂.source)
    (ckT : Qi (𝓡 n) (𝓡 n) ∞ e₁.symm e₁.target)
    (eKg : Qi (𝓡 n) (𝓡 n) ∞ e₂.symm e₂.target)
    {q : M} (hq₁ : q ∈ e₁.target) (hq₂ : q ∈ e₂.target)
    (hpos : 0 < ‖e₁.symm q‖) (heq : ‖e₁.symm q‖ = ‖e₂.symm q‖)
    (tr8 : ∀ w : Qa ℝ (Fin n),
      g.inner q (mfderiv (𝓡 n) (𝓡 n) e₁ (e₁.symm q) (e₁.symm q))
        (mfderiv (𝓡 n) (𝓡 n) e₁ (e₁.symm q) w) = inner ℝ (e₁.symm q) w)
    (tr9 : ∀ w : Qa ℝ (Fin n),
      g.inner q (mfderiv (𝓡 n) (𝓡 n) e₂ (e₂.symm q) (e₂.symm q))
        (mfderiv (𝓡 n) (𝓡 n) e₂ (e₂.symm q) w) = inner ℝ (e₂.symm q) w)
    (atY : mfderiv (𝓡 n) (𝓡 n) e₁ (e₁.symm q) (e₁.symm q) =
      -mfderiv (𝓡 n) (𝓡 n) e₂ (e₂.symm q) (e₂.symm q)) :
    Qu
      (fun y => (‖e₁.symm ((extChartAt (𝓡 n) q).symm y)‖ +
        ‖e₂.symm ((extChartAt (𝓡 n) q).symm y)‖) / 2)
      (0 : Qa ℝ (Fin n) →L[ℝ] ℝ)
      (extChartAt (𝓡 n) q q) := by
  have h₁ := g.oaG e₁ he₁ ckT hq₁ hpos tr8
  have h₂ := g.oaG e₂ he₂ eKg hq₂ (heq ▸ hpos) tr9
  have h := ((h₁.add h₂).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun y => show
      (‖e₁.symm ((extChartAt (𝓡 n) q).symm y)‖ +
        ‖e₂.symm ((extChartAt (𝓡 n) q).symm y)‖) / 2 =
      (1 / 2 : ℝ) * (‖e₁.symm ((extChartAt (𝓡 n) q).symm y)‖ +
        ‖e₂.symm ((extChartAt (𝓡 n) q).symm y)‖) by ring))
  apply h.congr_fderiv
  ext w
  simp [heq, atY]
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency true
open Set
namespace PoincareMT.RiemannianMetric
theorem tw7
    {E : Type*} [Qf E] [Qo ℝ E]
    {R : ℝ} {v : E} (hv : v ∈ Metric.ball 0 R) :
    ∃ a b : ℝ, a < 0 ∧ 1 < b ∧
      Icc a b ⊆ {t : ℝ | t • v ∈ Metric.ball 0 R} := by
  have hvR : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  obtain ⟨δ, hδ, cQ⟩ := exists_pos_mul_lt (sub_pos.mpr hvR) ‖v‖
  refine ⟨-(1 + δ), 1 + δ, by linarith, by linarith, ?_⟩
  intro t ht
  rw [mem_ofPred_eq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
  have ht' : |t| ≤ 1 + δ := abs_le.mpr ht
  have hmul := mul_le_mul_of_nonneg_right ht' (norm_nonneg v)
  nlinarith
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (cON dMY bR2 awa ayW cey aPt aOX dMZ)
end PoincareMT.M04
end
