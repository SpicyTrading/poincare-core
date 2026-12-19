/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import PoincareCore.Part032
import PoincareCore.Part033
import PoincareCore.Part031
import PoincareCore.Part034
import PoincareCore.Part035
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => OpenPartialHomeomorph
local notation:max "Qh" => NormedSpace
local notation:max "Qi" => MDifferentiableAt
local notation:max "Qj" => ContMDiffAt
local notation:max "Qk" => ContMDiffOn
local notation:max "Ql" => ContMDiff
local notation:max "Qm" => IsCompact
local notation:max "Qn" => ContDiff
local notation:max "Qo" => ContinuousOn
local notation:max "Qp" => ContDiffOn
local notation:max "Qq" => AbstractSimplicialComplex
local notation:max "Qr" => MeasurableSpace
local notation:max "Qs" => Continuous
local notation:max "Qt" => DecidableEq
local notation:max "Qu" => LocallyPathConnectedSpace
local notation:max "Qv" => DifferentiableAt
local notation:max "Qw" => SignType
local notation:max "Qx" => BorelSpace
local notation:max "Qy" => PathConnectedSpace
local notation:max "Qz" => LinearIndependent
local notation:max "Ja" => HasDerivAt
local notation:max "Jb" => LipschitzOnWith
local notation:max "Jc" => HasCompactSupport
local notation:max "Jd" => ConnectedSpace
local notation:max "Je" => IsLocalDiffeomorph
local notation:max "Jf" => IsContinuousRiemannianBundle
local notation:max "Jg" => ContinuousAt
local notation:max "Jh" => PreAbstractSimplicialComplex
local notation:max "Ji" => IsLocalMax
local notation:max "Jj" => SimplyConnectedSpace
local notation:max "Jk" => IsPathConnected
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set VectorField
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def aiR (D : aO g)
    (X Y : (x : M) → Qc (𝓡 n) x) (x : M) :=
  D.connection Y x (X x)
noncomputable def d27 (D : aO g)
    (X Y Z W : (x : M) → Qc (𝓡 n) x) (x : M) :=
  D.connection (D.abO Y Z W) x (X x) -
    D.abO (D.aiR X Y) Z W x -
    D.abO Y (D.aiR X Z) W x -
    D.abO Y Z (D.aiR X W) x
lemma glD (D : aO g)
    {X Y : (x : M) → Qc (𝓡 n) x} {x : M}
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x) :
    D.connection (X - Y) x = D.connection X x - D.connection Y x := by
  have hneg := mdifferentiableAt_neg_section hY
  have hsum := D.connection.isCovariantDerivativeOn.add hY hneg
  have hz : D.connection (Y + -Y) x = 0 := by
    rw [add_neg_cancel]
    exact D.connection.isCovariantDerivativeOn.zero
  rw [hz] at hsum
  have hn : D.connection (-Y) x = -D.connection Y x :=
    eq_neg_of_add_eq_zero_right hsum.symm
  rw [sub_eq_add_neg, D.connection.isCovariantDerivativeOn.add hX hneg, hn,
    sub_eq_add_neg]
lemma cqV (D : aO g)
    {X Y : (x : M) → Qc (𝓡 n) x} {x : M}
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x) :
    D.aiR X Y x - D.aiR Y X x =
      mlieBracket (𝓡 n) X Y x :=
  D.connection.torsion_eq_zero_iff.mp D.aTg hX hY
lemma kIK (D : aO g)
    {A B S : (x : M) → Qc (𝓡 n) x} {x : M}
    (hA : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% A) x)
    (hB : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% B) x) :
    D.connection S x (D.aiR A B x) -
      D.connection S x (D.aiR B A x) -
      D.connection S x (mlieBracket (𝓡 n) A B x) = 0 := by
  rw [← D.cqV hA hB, map_sub]
  abel
lemma mvfderiv_inner (D : aO g)
    (X : (x : M) → Qc (𝓡 n) x)
    {Y Z : (x : M) → Qc (𝓡 n) x} {x : M}
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    mvfderiv (𝓡 n) (fun y => g.inner y (Y y) (Z y)) x (X x) =
      g.inner x (D.aiR X Y x) (Z x) +
      g.inner x (Y x) (D.aiR X Z x) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact D.a7t.mvfderiv_inner_eq X hY hZ
lemma djU (D : aO g)
    {X Y Z : (x : M) → Qc (𝓡 n) x} {x : M}
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    2 * g.inner x (D.aiR X Y x) (Z x) =
      mvfderiv (𝓡 n) (fun y => g.inner y (Y y) (Z y)) x (X x) +
      mvfderiv (𝓡 n) (fun y => g.inner y (Z y) (X y)) x (Y x) -
      mvfderiv (𝓡 n) (fun y => g.inner y (X y) (Y y)) x (Z x) +
      g.inner x (mlieBracket (𝓡 n) X Y x) (Z x) -
      g.inner x (mlieBracket (𝓡 n) Y Z x) (X x) +
      g.inner x (mlieBracket (𝓡 n) Z X x) (Y x) := by
  rw [D.mvfderiv_inner X hY hZ, D.mvfderiv_inner Y hZ hX,
    D.mvfderiv_inner Z hX hY,
    ← D.cqV hX hY,
    ← D.cqV hY hZ,
    ← D.cqV hZ hX]
  simp only [map_sub, sub_apply]
  rw [g.symm x (Y x), g.symm x (Z x), g.symm x (X x)]
  ring
lemma djV
    {f : M → ℝ} {X : (x : M) → Qc (𝓡 n) x} {x : M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (hX : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => mvfderiv (𝓡 n) f y (X y)) x := by
  have hd := hf.mfderiv_const (m := ∞) (by simp)
  have h := hd.clm_apply_of_inCoordinates hX hf
  rw [contMDiffAt_totalSpace] at h
  convert h.2 using 1
  funext y
  simp only [mvfderiv, ContinuousLinearMap.comp_apply]
  simp
  rfl
lemma bHI
    {X : (x : M) → Qc (𝓡 n) x} {x : M}
    (hX : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x) :
    ∀ᶠ y in 𝓝 x, Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) y := by
  have h1 := hX.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_cast)
  exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp h1).mono
    fun y hy => hy.mdifferentiableAt (by simp)
lemma cqZ
    {X Y : (x : M) → Qc (𝓡 n) x} {x : M}
    (hX : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x) :
    Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (mlieBracket (𝓡 n) X Y)) x := by
  have : Qf (𝓡 n) (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qf (𝓡 n) 2 M)
  have : IsManifold (𝓡 n) (∞ + 1) M := by simpa using
    (inferInstance                         : Qf (𝓡 n) ∞ M)
  exact hX.mlieBracket_vectorField hY (by simp)
lemma e9k (D : aO g)
    {X Y Z : (x : M) → Qc (𝓡 n) x} {x : M}
    (hX : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (D.aiR X Y y) (Z y)) x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hi (A B : (x : M) → Qc (𝓡 n) x)
      (hA : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) x)
      (hB : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) x) :
      Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => g.inner y (A y) (B y)) x :=
    hA.inner_bundle hB
  have hs := (((((djV (hi Y Z hY hZ) hX).add
    (djV (hi Z X hZ hX) hY)).sub
    (djV (hi X Y hX hY) hZ)).add
    (hi _ Z (cqZ hX hY) hZ)).sub
    (hi _ X (cqZ hY hZ) hX)).add
    (hi _ Y (cqZ hZ hX) hY)
  have kF := (ContinuousLinearMap.lsmul ℝ ℝ (1 / 2 : ℝ)).contDiff.contMDiff.contMDiffAt.comp x hs
  apply kF.congr_of_eventuallyEq
  filter_upwards [bHI hX,
    bHI hY,
    bHI hZ] with y hyX hyY hyZ
  simp only [Function.comp_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.add_apply]
  linarith [D.djU hyX hyY hyZ]
end PoincareMT.aO
end
section
set_option autoImplicit true
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
universe u
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem jf2
    (D : aO g) (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ b : OrthonormalBasis (Fin 3) ℝ (Qc (𝓡 3) x),
    let W := fun u v : Qc (𝓡 3) x =>
      (WithLp.toLp 2 (crossProduct (b.repr u) (b.repr v)) :
        Qa ℝ (Fin 3))
    let T := Poincare.Geometry.avP.Operator.bBQ
      (fun i j k l => D.jW x (b i) (b j) (b k) (b l))
    T.IsSymmetric ∧
    (∀ u v w z, inner ℝ (W u v) (W w z) =
      g.inner x u w * g.inner x v z - g.inner x u z * g.inner x v w) ∧
    (∀ a : Qa ℝ (Fin 3), ‖a‖ = 1 →
      ∃ u v, afl g x u v ∧ W u v = a) ∧
    (∀ u v w z, D.jW x u v w z =
      inner ℝ (W u v) (T (W w z))) ∧
    ∃ k : Fin 3 → ℝ,
    ∃ e : OrthonormalBasis (Fin 3) ℝ (Qa ℝ (Fin 3)),
      Antitone k ∧
      (∀ i, T (e i) = k i • e i) ∧
      D.a1j x = k 2 ∧
      D.aF x = 2 * (k 0 + k 1 + k 2) ∧
      D.iQ x ^ 2 = 4 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hd : Module.finrank ℝ (Qc (𝓡 3) x) = 3 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 3)), finrank_euclideanSpace]
    simp
  let b := (g.orthonormalBasis x).reindex (finCongr hd)
  obtain ⟨A, hA'⟩ := hD.1.1 x
  have hA (u v w z : Qc (𝓡 3) x) :
      D.jW x u v w z = A ![u,v,w,z] := hA' ![u,v,w,z]
  have fO (u v w z : Qc (𝓡 3) x) :
      A ![u,v,w,z] = -A ![v,u,w,z] := by
    simp only [← hA]
    calc
      D.jW x u v w z = D.jW x w z u v :=
        (hD.2.2.2.1 x u v w z).2.1
      _ = -D.jW x w z v u := (hD.2.2.2.1 x w z u v).1
      _ = -D.jW x v u w z := congrArg Neg.neg (hD.2.2.2.1 x w z v u).2.1
  have hlast (u v w z : Qc (𝓡 3) x) :
      A ![u,v,w,z] = -A ![u,v,z,w] := by
    simpa only [← hA] using (hD.2.2.2.1 x u v w z).1
  have hpair (u v w z : Qc (𝓡 3) x) :
      A ![u,v,w,z] = A ![w,z,u,v] := by
    simpa only [← hA] using (hD.2.2.2.1 x u v w z).2.1
  refine ⟨b,
    Poincare.Geometry.avP.Operator.eHy _
      (fun i j k l => (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).2.1),
    Poincare.Geometry.avP.Operator.szh b, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨u, v, hu, hv, huv, hW⟩ :=
      Poincare.Geometry.avP.Operator.szi b a ha
    exact ⟨u, v, ⟨hu, hv, huv⟩, hW⟩
  · intro u v w z
    simpa only [hA] using
      Poincare.Geometry.avP.Operator.szj
        A b fO hlast u v w z
  have hscalar : (∑ i, ∑ j, A ![b i,b j,b i,b j]) = D.aF x := by
    simp only [← hA, b, OrthonormalBasis.reindex_apply]
    simp only [← Equiv.sum_comp (finCongr hd).symm, aO.aF,
      aO.e4]
  have hnorm : (∑ i, ∑ j, ∑ k, ∑ l, (A ![b i,b j,b k,b l]) ^ 2) =
      D.iQ x ^ 2 := by
    simp only [← hA, b, OrthonormalBasis.reindex_apply]
    rw [aO.iQ, Real.sq_sqrt (by positivity)]
    simp only [← Equiv.sum_comp (finCongr hd).symm]
  obtain ⟨k, e, horder, bxu, asM, htrace, zQ⟩ :=
    Poincare.Geometry.avP.Operator.szm A b fO hlast hpair
  refine ⟨k, e, horder, ?_, ?_, hscalar.symm.trans htrace,
    hnorm.symm.trans zQ⟩
  · simpa only [hA] using bxu
  have adi :
      {q : ℝ | ∃ u v : Qc (𝓡 3) x,
        inner ℝ u u = 1 ∧ inner ℝ v v = 1 ∧ inner ℝ u v = 0 ∧
          q = A ![u,v,u,v]} =
      {q : ℝ | ∃ u v : Qc (𝓡 3) x,
        afl g x u v ∧ q = D.jW x u v u v} := by
    ext q
    constructor
    · rintro ⟨u, v, hu, hv, huv, hq⟩
      exact ⟨u, v, ⟨hu, hv, huv⟩, hq.trans (hA u v u v).symm⟩
    · rintro ⟨u, v, ⟨hu, hv, huv⟩, hq⟩
      exact ⟨u, v, hu, hv, huv, hq.trans (hA u v u v)⟩
  simpa only [adi, a1j] using asM
theorem eHK
    (D : aO g) (hD : D.adt) (x : M) :
    ∃ k₁ k₂ k₃ : ℝ,
      k₁ ≥ k₂ ∧ k₂ ≥ k₃ ∧
      D.a1j x = k₃ ∧
      D.aF x = 2 * (k₁ + k₂ + k₃) ∧
      D.iQ x ^ 2 = 4 * (k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨b, hsym, d7, hunit, hpair, k, e, horder, bxu, asM, hscalar, hnorm⟩ :=
    D.jf2 hD x
  exact ⟨k 0, k 1, k 2, horder (by decide), horder (by decide),
    asM, hscalar, hnorm⟩
end PoincareMT.aO
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma kS7 {Ω : Set M} (hΩ : IsOpen Ω)
    {f : M → ℝ} (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f Ω)
    {x : M} (hx : x ∈ Ω) :
    ∃ F : M → ℝ, Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ F ∧ F =ᶠ[𝓝 x] f := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
    (hΩ.mem_nhds hx)
  refine ⟨fun y => χ y * f y, ?_, ?_⟩
  · apply contMDiff_of_tsupport
    intro y hy
    have hyΩ : y ∈ Ω := hχ (tsupport_mul_subset_left hy)
    exact χ.contMDiffAt.mul (hf.contMDiffAt (hΩ.mem_nhds hyΩ))
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hy]
theorem kNG
    (D : aO g) {Ω : Set M} (hΩ : IsOpen Ω)
    {f : M → ℝ} (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f Ω)
    {x : M} (hx : x ∈ Ω) (hmax : Ji f x) : D.laplacian f x ≤ 0 := by
  obtain ⟨F, hF, hEq⟩ := kS7 hΩ hf hx
  have kS8 : Ji F x := by
    filter_upwards [hmax, hEq] with y hy he
    simpa only [he, hEq.self_of_nhds] using hy
  rw [← D.aUf hEq]
  exact D.laplacian_nonpos_of_isLocalMax hF kS8
theorem fES (D : aO g) {Ω : Set M} (hΩ : IsOpen Ω)
    {f h : M → ℝ} (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f Ω)
    (hh : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ h Ω) {x : M} (hx : x ∈ Ω) :
    D.laplacian (fun y => f y - h y) x = D.laplacian f x - D.laplacian h x := by
  obtain ⟨F, hF, hFf⟩ := kS7 hΩ hf hx
  obtain ⟨H, hH, hHh⟩ := kS7 hΩ hh hx
  have he : (fun y => F y - H y) =ᶠ[𝓝 x] (fun y => f y - h y) := by
    filter_upwards [hFf, hHh] with y hy hy'
    rw [hy, hy']
  rw [← D.aUf he, D.laplacian_sub hF hH,
    D.aUf hFf, D.aUf hHh]
theorem tlY
    (D : aO g) {Ω : Set M} (hΩ : IsOpen Ω)
    (hc : Qm (closure Ω)) {F F' : M → ℝ → ℝ} {K a b : ℝ}
    (hF : Qo (Function.uncurry F) (closure Ω ×ˢ Icc a b))
    (hsmooth : ∀ t ∈ Ioc a b, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => F x t) Ω)
    (hderiv : ∀ x ∈ Ω, ∀ t ∈ Ioc a b,
      HasDerivWithinAt (F x) (F' x t) (Icc a b) t)
    (hsub : ∀ x ∈ Ω, ∀ t ∈ Ioc a b,
      F' x t ≤ D.laplacian (fun y => F y t) x + K * F x t)
    (fq : ∀ x ∈ closure Ω, x ∉ Ω → ∀ t ∈ Icc a b, F x t ≤ 0)
    (oC : ∀ x ∈ closure Ω, F x a ≤ 0) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc a b, F x t ≤ 0 := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hc
  have hcont : Qo
      (fun p : closure Ω × ℝ => F p.1 p.2) (univ ×ˢ Icc a b) := by
    apply hF.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn)
    exact fun p hp => ⟨p.1.property, hp.2⟩
  have acM := Poincare.acI.Dirichlet.dyL
    (s := {x : closure Ω | (x : M) ∈ Ω})
    (F := fun (x : closure Ω) t => F x t) (F' := fun (x : closure Ω) t => F' x t)
    (K := K) hcont (fun x hx t ht => hderiv x hx t ht)
    (fun x hx t ht _ hmax => ?_)
    (fun x hx t ht => fq x x.property hx t ht)
    (fun x => oC x x.property)
  · intro x hx t ht
    exact acM ⟨x, hx⟩ t ht
  · have hlocal : Ji (fun y => F y t) (x : M) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hmax ⟨y, subset_closure hy⟩
    have ab7 := kNG D hΩ (hsmooth t ht) hx hlocal
    exact (hsub x hx t ht).trans (by linarith)
theorem n8C
    (D : aO g) {Ω : Set M} (hΩ : IsOpen Ω)
    (hc : Qm (closure Ω)) {F G F' G' : M → ℝ → ℝ} {a b : ℝ}
    (hF : Qo (Function.uncurry F) (closure Ω ×ˢ Icc a b))
    (hG : Qo (Function.uncurry G) (closure Ω ×ˢ Icc a b))
    (hFs : ∀ t ∈ Ioc a b, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => F x t) Ω)
    (hGs : ∀ t ∈ Ioc a b, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => G x t) Ω)
    (hFd : ∀ x ∈ Ω, ∀ t ∈ Ioc a b,
      HasDerivWithinAt (F x) (F' x t) (Icc a b) t)
    (hGd : ∀ x ∈ Ω, ∀ t ∈ Ioc a b,
      HasDerivWithinAt (G x) (G' x t) (Icc a b) t)
    (hsub : ∀ x ∈ Ω, ∀ t ∈ Ioc a b, F' x t ≤ D.laplacian (fun y => F y t) x)
    (ceK : ∀ x ∈ Ω, ∀ t ∈ Ioc a b, D.laplacian (fun y => G y t) x ≤ G' x t)
    (fq : ∀ x ∈ closure Ω, x ∉ Ω → ∀ t ∈ Icc a b, F x t ≤ G x t)
    (oC : ∀ x ∈ closure Ω, F x a ≤ G x a) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc a b, F x t ≤ G x t := by
  have h := tlY D hΩ hc (F := fun x t => F x t - G x t)
    (F' := fun x t => F' x t - G' x t) (K := 0) (hF.sub hG)
    (fun t ht => (hFs t ht).sub (hGs t ht))
    (fun x hx t ht => (hFd x hx t ht).sub (hGd x hx t ht))
    (fun x hx t ht => ?_)
    (fun x hx hxo t ht => sub_nonpos.mpr (fq x hx hxo t ht))
    (fun x hx => sub_nonpos.mpr (oC x hx))
  · exact fun x hx t ht => sub_nonpos.mp (h x hx t ht)
  · rw [fES D hΩ (hFs t ht) (hGs t ht) hx, zero_mul, add_zero]
    exact sub_le_sub (hsub x hx t ht) (ceK x hx t ht)
end PoincareMT.aO.Dirichlet
end
end
section
open scoped Manifold ContDiff Bundle BigOperators NNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem tkA {ι : Type*} [Countable ι]
    (g : RiemannianMetric n M) (r : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡 n) M)
    (B : ι → ℝ) (cF7 : ∀ i, 0 ≤ B i)
    (hB : ∀ i x v, |mvfderiv (𝓡 n) (ρ i) x v| ≤ B i * g.cV x v)
    (hlocal : ∀ i (δ : ℝ), 0 < δ → ∃ f : M → ℝ,
      (∀ x ∈ tsupport (ρ i), Qj (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f x) ∧
      (∀ x ∈ tsupport (ρ i), |f x - r x| ≤ δ) ∧
      (∀ x ∈ tsupport (ρ i), ∀ v,
        |mvfderiv (𝓡 n) f x v| ≤ (3 / 2 : ℝ) * g.cV x v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : M → ℝ, Ql (𝓡 n) (𝓘(ℝ, ℝ)) ∞ u ∧
      (∀ x, |u x - r x| ≤ ε) ∧
      (∀ x v, |mvfderiv (𝓡 n) u x v| ≤ 2 * g.cV x v) := by
  classical
  let : Encodable ι := Encodable.ofCountable ι
  let δ : ι → ℝ := fun i ↦ min ε ((1 / 2 : ℝ) ^ Encodable.encode i / (4 * (B i + 1)))
  have hδpos : ∀ i, 0 < δ i := by
    intro i
    dsimp [δ]
    exact lt_min hε (div_pos (by positivity) (by have := cF7 i; positivity))
  choose f hsmooth zL oR using (fun i ↦ hlocal i (δ i) (hδpos i))
  refine ⟨fun x ↦ ∑ᶠ i, ρ i x * f i x, ?_, ?_, ?_⟩
  · simpa only [smul_eq_mul] using ρ.contMDiff_finsum_smul hsmooth
  · intro x
    apply Poincare.nLX ρ f x (r x) ε
    intro i hi
    exact (zL i x hi).trans (min_le_left _ _)
  · intro x v
    have hN : 0 ≤ g.cV x v := Real.sqrt_nonneg _
    apply (Poincare.nLY ρ f x v (r x) (3 / 2)
      (g.cV x v)
      (fun i hi ↦ (hsmooth i x hi).mdifferentiableAt (by simp))
      (fun i hi ↦ oR i x hi v)).trans
    have eJ2 : ∀ i ∈ ρ.fintsupport x,
        |f i x - r x| * |mvfderiv (𝓡 n) (ρ i) x v| ≤
          ((1 / 2 : ℝ) ^ Encodable.encode i / 4) * g.cV x v := by
      intro i hi
      have aed : δ i * B i ≤ (1 / 2 : ℝ) ^ Encodable.encode i / 4 := by
        have hle := min_le_right ε
          ((1 / 2 : ℝ) ^ Encodable.encode i / (4 * (B i + 1)))
        have hden : 0 < 4 * (B i + 1) := by have := cF7 i; positivity
        have hmul := (le_div_iff₀ hden).mp hle
        change δ i * (4 * (B i + 1)) ≤ (1 / 2 : ℝ) ^ Encodable.encode i at hmul
        have := hδpos i
        nlinarith
      calc
        |f i x - r x| * |mvfderiv (𝓡 n) (ρ i) x v|
          ≤ δ i * (B i * g.cV x v) :=
            mul_le_mul (zL i x ((ρ.mem_fintsupport_iff x i).mp hi)) (hB i x v)
              (abs_nonneg _) (hδpos i).le
        _ ≤ ((1 / 2 : ℝ) ^ Encodable.encode i / 4) * g.cV x v := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right aed hN
    have hsum := Finset.sum_le_sum eJ2
    rw [← Finset.sum_mul, ← Finset.sum_div] at hsum
    have ad5 : ∑ i ∈ ρ.fintsupport x, (1 / (2 : ℝ)) ^ Encodable.encode i ≤ 2 := by
      have h := (summable_geometric_two.sum_le_tsum
        ((ρ.fintsupport x).map ⟨Encodable.encode, Encodable.encode_injective⟩)
        (fun _ _ ↦ by positivity)).trans_eq tsum_geometric_two
      simpa only [Finset.sum_map, Function.Embedding.coeFn_mk] using h
    have ajC := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ad5 (by norm_num : (0 : ℝ) ≤ 4)) hN
    nlinarith
theorem tkB [T2Space M] [SigmaCompactSpace M]
    (g : RiemannianMetric n M) (r : M → ℝ)
    (hlocal : ∀ p : M, ∃ U : Set M, U ∈ 𝓝 p ∧ ∀ δ : ℝ, 0 < δ → ∃ f : M → ℝ,
      (∀ x ∈ U, Qj (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f x) ∧
      (∀ x ∈ U, |f x - r x| ≤ δ) ∧
      (∀ x ∈ U, ∀ v,
        |mvfderiv (𝓡 n) f x v| ≤ (3 / 2 : ℝ) * g.cV x v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : M → ℝ, Ql (𝓡 n) (𝓘(ℝ, ℝ)) ∞ u ∧
      (∀ x, |u x - r x| ≤ ε) ∧
      (∀ x v, |mvfderiv (𝓡 n) u x v| ≤ 2 * g.cV x v) := by
  classical
  choose U hU hf using hlocal
  obtain ⟨ι, fs, hfs⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 n)
    isClosed_univ (fun p _ ↦ hU p)
  let : Encodable ι := fs.locallyFinite.encodable (fun i ↦ (fs i).nonempty_support)
  let ρ := fs.toSmoothPartitionOfUnity
  have hc (i : ι) : Jc (ρ i) :=
    (fs i).hasCompactSupport.mono (fs.support_toSmoothPartitionOfUnity_subset i)
  choose B hB hBd using fun i ↦
    g.g87 (ρ i).contMDiff (hc i)
  apply g.tkA r ρ B hB hBd ?_ hε
  intro i δ hδ
  obtain ⟨f, hsm, he, hd⟩ := hf (fs.c i) δ hδ
  have hs : tsupport (ρ i) ⊆ U (fs.c i) := hfs.toSmoothPartitionOfUnity i
  exact ⟨f, fun x hx ↦ hsm x (hs hx), fun x hx ↦ he x (hs hx),
    fun x hx ↦ hd x (hs hx)⟩
theorem tkC [T3Space M] [PreconnectedSpace M]
    (g : RiemannianMetric n M) (O : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : M → ℝ, Ql (𝓡 n) (𝓘(ℝ, ℝ)) ∞ u ∧
      (∀ x, |u x - (g.edist O x).toReal| ≤ ε) ∧
      (∀ x v, |mvfderiv (𝓡 n) u x v| ≤ 2 * g.cV x v) := by
  let : SecondCountableTopology M := g.secondCountableTopology
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  exact g.tkB _ (g.n8n O) hε
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
noncomputable def eJK (f : M → ℝ) : r6 n M 1 :=
  fun x v ↦ mvfderiv (𝓡 n) f x (v 0)
lemma fFx
    {f : M → ℝ} (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    vX (eJK (n := n) f) := by
  constructor
  · intro x
    exact ⟨MultilinearMap.ofSubsingleton ℝ (Qc (𝓡 n) x) ℝ
      (0 : Fin 1) (mvfderiv (𝓡 n) f x).toLinearMap, fun _ ↦ rfl⟩
  · intro U hU X hX
    have aks := hf.contMDiff_tangentMap (m := ∞) (by simp)
    have hcomp := aks.comp_contMDiffOn (hX 0)
    have hsnd := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := ∞)).comp_contMDiffOn
      hcomp
    exact hsnd
namespace aO
variable {g : RiemannianMetric n M}
lemma kP9
    (D : aO g) (f : M → ℝ) (x : M)
    (u v : Qc (𝓡 n) x) :
    D.k8 f x u v = D.j7 (eJK f) x ![u, v] := by
  simp [k8, axg, j7, eJK]
lemma dMK
    (D : aO g)
    {f : M → ℝ} (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    vX (k := 2) (fun x v ↦ D.k8 f x (v 0) (v 1)) := by
  constructor
  · intro x
    let A : MultilinearMap ℝ (fun _ : Fin 2 => Qc (𝓡 n) x) ℝ :=
      { toFun := fun v => g.inner x (D.connection (D.gradient f) x (v 0)) (v 1)
        map_update_add' := by
          intro _ v i a b
          fin_cases i <;> simp [map_add]
        map_update_smul' := by
          intro _ v i c a
          fin_cases i <;> simp }
    exact ⟨A, fun v => D.aHf (hf x) _ _⟩
  · intro U hU X hX
    have oR := D.bp1 hf
    have aeS := D.smooth.contMDiff.contMDiff
      (show ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (∞ + 1) (T% (D.gradient f)) Set.univ from by simpa using oR.contMDiffOn)
    have hc := (contMDiffOn_univ.mp aeS).contMDiffOn.clm_bundle_apply (hX 0)
    have hi := (g.contMDiff.contMDiffOn.clm_bundle_apply hc).clm_bundle_apply (hX 1)
    intro x hx
    have hscalar := (Bundle.contMDiffAt_totalSpace.mp
      ((hi x hx).contMDiffAt (hU.mem_nhds hx))).2
    simpa [aHf D (hf _)] using hscalar.contMDiffWithinAt
end aO
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T2Space M]
theorem s6C (U : Set M) (hU : IsOpen U)
    (V : (x : M) → Qc (𝓡 n) x)
    (hV : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V) U)
    (x : M) (hx : x ∈ U) :
    ∃ W : (p : M) → Qc (𝓡 n) p,
      Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) ∧
        W =ᶠ[nhds x] V := by
  obtain ⟨b, hb, hsupp, iJ⟩ := goU (n := n) U hU x hx
  refine ⟨b • V, hb.contMDiffOn.smul_section_of_tsupport hU hsupp hV, ?_⟩
  filter_upwards [iJ] with p hp
  change b p • V p = V p
  change b p = 1 at hp
  rw [hp, one_smul]
theorem hm6 (g : RiemannianMetric n M) (D : aO g)
    (U : Set M) (hU : IsOpen U) (V : (x : M) → Qc (𝓡 n) x)
    (hV : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V) U) :
    Qk (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        (E := fun q : M ↦ Qc (𝓡 n) q →L[ℝ] Qc (𝓡 n) q)
        p (D.connection V p)) U := by
  intro x hx
  obtain ⟨W, hW, hWV⟩ := s6C U hU V hV x hx
  have hW' : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (∞ + 1) (T% W) Set.univ := hW.contMDiffOn.of_le (by decide)
  have hDW := D.smooth.contMDiff.contMDiff hW'
  have iJ :
      (fun p ↦ Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        (E := fun q : M ↦ Qc (𝓡 n) q →L[ℝ] Qc (𝓡 n) q)
        p (D.connection W p)) =ᶠ[nhds x]
      (fun p ↦ Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        (E := fun q : M ↦ Qc (𝓡 n) q →L[ℝ] Qc (𝓡 n) q)
        p (D.connection V p)) := by
    filter_upwards [hWV.eventuallyEq_nhds, hU.mem_nhds hx] with p hp hUp
    have H := D.connection.isCovariantDerivativeOn.congr_of_eventuallyEq
      ((hW p).mdifferentiableAt (by simp))
      ((hV.contMDiffAt (hU.mem_nhds hUp)).mdifferentiableAt (by simp)) Filter.univ_mem hp
    exact congrArg (Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) p) H
  exact ((contMDiffOn_univ.mp hDW).contMDiffAt.congr_of_eventuallyEq
    iJ.symm).contMDiffWithinAt
theorem jkS (g : RiemannianMetric n M) (D : aO g)
    (U : Set M) (hU : IsOpen U) (V W : (x : M) → Qc (𝓡 n) x)
    (hV : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V) U)
    (hW : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) U) :
    Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (fun p ↦ D.connection W p (V p))) U :=
  (hm6 g D U hU W hW).clm_bundle_apply hV
end PoincareMT.Homothety
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.Homothety
theorem dND (Q : ℝ) (hQ : 0 ≤ Q) :
    (Real.sqrt Q)⁻¹ * (Real.sqrt Q)⁻¹ = Q⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt hQ]
variable {n : ℕ} {M : Type*} {N : Type*}
  [Qb M] [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  [Qb N] [Qe (Qa ℝ (Fin n)) N]
  [Qf (𝓡 n) ∞ N]
noncomputable def cyQ
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (x : M) :
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
      ⟨h.toRiemannianMetric⟩
    Qc (𝓡 n) x ≃ₗᵢ[ℝ] Qc (𝓡 n) (f x) := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  have hs : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  let e := (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.trans
    (LinearEquiv.smulOfNeZero ℝ (Qc (𝓡 n) (f x))
      (Real.sqrt Q)⁻¹ (inv_ne_zero hs))
  apply e.isometryOfInner
  intro u v
  change h.inner (f x) ((Real.sqrt Q)⁻¹ • mfderiv (𝓡 n) (𝓡 n) f x u)
    ((Real.sqrt Q)⁻¹ • mfderiv (𝓡 n) (𝓡 n) f x v) = g.inner x u v
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hf x u v]
  have jg : (Real.sqrt Q)⁻¹ * (Real.sqrt Q)⁻¹ * Q = 1 := by
    rw [dND Q hQ.le, inv_mul_cancel₀ hQ.ne']
  calc
    (Real.sqrt Q)⁻¹ * ((Real.sqrt Q)⁻¹ * (Q * g.inner x u v)) =
        ((Real.sqrt Q)⁻¹ * (Real.sqrt Q)⁻¹ * Q) * g.inner x u v := by ring
    _ = g.inner x u v := by rw [jg, one_mul]
theorem hnY
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (x : M) (u : Qc (𝓡 n) x) :
    cyQ g h f Q hQ hf x u =
      (Real.sqrt Q)⁻¹ • mfderiv (𝓡 n) (𝓡 n) f x u := rfl
end PoincareMT.Homothety
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Pointwise
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem sHc (g : RiemannianMetric n M)
    (f : aW → M) (c : ℝ) (z : aW) :
    xZ g (fun x => f (c • x)) z = c ^ 2 • xZ g f (c • z) := by
  ext i j
  simp only [xZ, q6.sHd, smul_apply,
    Matrix.smul_apply, smul_eq_mul, map_smul]
  ring_nf
  rfl
theorem nRV (g : RiemannianMetric n M)
    (f : aW → M) (c : ℝ) (z : aW) :
    abV g (fun x => f (c • x)) z = c ^ 2 * abV g f (c • z) := by
  unfold abV
  rw [sHc, Matrix.det_smul]
  simp only [Fintype.card_fin]
  rw [max_eq_right (mul_nonneg (sq_nonneg _) (dj4 g f (c • z))),
    max_eq_right (dj4 g f (c • z)),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg c)]
theorem nRW (g : RiemannianMetric n M)
    (f : aW → M) {c : ℝ} (hc : 0 < c) (S : Set aW) :
    (∫ z in S, abV g (fun x => f (c • x)) z ∂volume) =
      ∫ z in c • S, abV g f z ∂volume := by
  simp_rw [nRV]
  rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume _ S hc]
  have hdim : Module.finrank ℝ aW = 2 := by simp [aW]
  rw [hdim, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hc.ne'), one_mul]
theorem sHe (g : RiemannianMetric n M)
    (f : aW → M) {r : ℝ} (hr : 0 < r) :
    (∫ z in Metric.closedBall (0 : aW) r,
      abV g (fun x => f (r⁻¹ • x)) z ∂volume) =
        ∫ z in n7, abV g f z ∂volume := by
  rw [nRW g f (inv_pos.mpr hr)]
  congr 1
  rw [smul_closedBall' (inv_ne_zero hr.ne'), smul_zero, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  rfl
theorem kKc {r : ℝ} (hr : 0 < r) :
    r⁻¹ • Metric.closedBall (0 : aW) r = n7 := by
  rw [smul_closedBall' (inv_ne_zero hr.ne'), smul_zero, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  rfl
theorem nRX (g : RiemannianMetric n M)
    (f : aW → M) {c : ℝ} (hc : c ≠ 0) (S : Set aW)
    (hf : IntegrableOn (abV g f) (c • S) volume) :
    IntegrableOn (abV g (fun x => f (c • x))) S volume := by
  have hi := (q6.sHf volume (abV g f) S hc).mpr hf
  change Integrable (fun z => abV g (fun x => f (c • x)) z) (volume.restrict S)
  simp_rw [nRV]
  exact hi.const_mul (c ^ 2)
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.LoopSpace
variable {M : Type u} [Qb M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
theorem sF3 (g : RiemannianMetric 3 M)
    {F : aW → M} (hF : Ql (𝓡 2) (𝓡 3) 1 F) {K : ℝ}
    (hD : ∀ z ∈ n7, ∀ v : aW,
      g.cV (F z) (mfderiv (𝓡 2) (𝓡 3) F z v) ≤ K * ‖v‖)
    {x y : aW} (hx : x ∈ n7) (hy : y ∈ n7) :
    g.edist (F x) (F y) ≤ ENNReal.ofReal K * ENNReal.ofReal ‖x - y‖ := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let δ : ℝ → aW := AffineMap.lineMap x y
  have hδ : Ql 𝓘(ℝ, ℝ) (𝓡 2) 1 δ := (AffineMap.contDiff_lineMap x y).contMDiff
  have abf : Ql 𝓘(ℝ, ℝ) (𝓡 3) 1 (F ∘ δ) := hF.comp hδ
  have sF4 (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) δ t 1 = y - x := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using!
      (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t)).deriv
  have oM : ∀ t ∈ Icc (0 : ℝ) 1, aPt g (F ∘ δ) t ≤ K * ‖y - x‖ := by
    intro t ht
    have aev : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (F ∘ δ) t 1 =
        mfderiv (𝓡 2) (𝓡 3) F (δ t) (y - x) := by
      rw [mfderiv_comp_apply t (hF.mdifferentiableAt one_ne_zero)
        (hδ.mdifferentiableAt one_ne_zero), sF4]
    dsimp only [aPt]
    rw [aev]
    exact hD (δ t) ((convex_closedBall (0 : aW) 1).lineMap_mem hx hy ht) (y - x)
  have hdist : g.edist (F x) (F y) ≤ g.pathELength (F ∘ δ) 0 1 :=
    Manifold.riemannianEDist_le_pathELength abf.contMDiffOn
      (by simp [δ]) (by simp [δ]) zero_le_one
  rw [cey g abf zero_le_one] at hdist
  have hint : (∫ t in (0 : ℝ)..1, aPt g (F ∘ δ) t) ≤ K * ‖y - x‖ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((bR2 g abf).intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) oM
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h
  calc
    g.edist (F x) (F y) ≤ ENNReal.ofReal (K * ‖y - x‖) :=
      hdist.trans (ENNReal.ofReal_le_ofReal hint)
    _ = ENNReal.ofReal K * ENNReal.ofReal ‖x - y‖ := by
      rw [ENNReal.ofReal_mul' (norm_nonneg _), norm_sub_rev]
theorem jgw (g : RiemannianMetric 3 M)
    {F : aW → M} (hF : Ql (𝓡 2) (𝓡 3) 1 F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : c7y,
      g.edist (F x.val) (F y.val) ≤ ENNReal.ofReal K * ENNReal.ofReal ‖x.val - y.val‖ := by
  obtain ⟨K, hK, hD⟩ := sF5 g hF
  exact ⟨K, hK, fun x y => sF3 g hF hD x.property y.property⟩
end PoincareMT.LoopSpace
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal unitInterval
universe u
namespace PoincareMT
noncomputable def acA : ℝ := 2 * Real.pi
variable {M : Type u} [Qb M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
noncomputable def qo (loop : yW (M := M)) (x : ℝ) : M :=
  loop.extension !₂[Real.cos x, Real.sin x]
noncomputable def ayZ (g : RiemannianMetric 3 M)
    (loop : yW (M := M)) : ℝ :=
  ∫ x in (0 : ℝ)..acA,
    g.cV (qo loop x)
      (jV (n := 3) (qo loop) x)
end PoincareMT
end
section
open Filter Module
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin (n + 1))) M] [Qf (𝓡 (n + 1)) ∞ M]
noncomputable def dlA (g : RiemannianMetric (n + 1) M)
    (e : Qa ℝ (Fin (n + 1)) → M)
    (x : Qa ℝ (Fin (n + 1))) : ℝ :=
  Real.sqrt (Matrix.of (fun i j : Fin n => g.inner (e x)
    (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e x
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i.succ))
    (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e x
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j.succ)))).det
theorem tza
    (g : RiemannianMetric (n + 1) M)
    (e : Qa ℝ (Fin (n + 1)) → M)
    (x : Qa ℝ (Fin (n + 1)))
    (he : Function.Bijective (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e x))
    (z : Qc (𝓡 (n + 1)) (e x))
    (hz : ∀ v : Qa ℝ (Fin (n + 1)),
      g.inner (e x) z (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e x v) = v 0) :
    g.zR e x * g.cV (e x) z =
      g.dlA e x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 (n + 1)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := LinearEquiv.ofBijective
    (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e x).toLinearMap he
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.map A
  have ays : ∀ i, ⟪z, b i⟫_ℝ = if i = 0 then 1 else 0 := by
    intro i
    change g.inner (e x) z
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e x
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) = _
    rw [hz]
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  exact Poincare.bRN.tyE b z ays
end PoincareMT.RiemannianMetric
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin (n + 1))) M] [Qf (𝓡 (n + 1)) ∞ M]
  (g : RiemannianMetric (n + 1) M)
theorem tzb
    {e : Qa ℝ (Fin (n + 1)) → M} {f : M → ℝ}
    {x : Qa ℝ (Fin (n + 1))}
    (he : Qi (𝓡 (n + 1)) (𝓡 (n + 1)) e x)
    (hf : Qi (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f (e x))
    (oW : (fun y => f (e y)) =ᶠ[𝓝 x] fun y => y 0)
    (v : Qa ℝ (Fin (n + 1))) :
    g.inner (e x) (g.gradient f (e x))
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e x v) = v 0 := by
  rw [g.aha]
  have h := congrArg (fun L => L v) (mvfderiv_comp x hf he)
  simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace] at h
  change fderiv ℝ (fun y => f (e y)) x v =
    mvfderiv (𝓡 (n + 1)) f (e x)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e x v) at h
  have hd : fderiv ℝ (fun y => f (e y)) x = PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) 0 := by
    rw [oW.fderiv_eq]
    exact (PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) 0).fderiv
  rw [hd] at h
  exact h.symm
theorem ty4
    {e : Qa ℝ (Fin (n + 1)) → M} {f : M → ℝ}
    {x : Qa ℝ (Fin (n + 1))}
    (he : Qi (𝓡 (n + 1)) (𝓡 (n + 1)) e x)
    (hf : Qi (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f (e x))
    (hi : Function.Bijective (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e x))
    (oW : (fun y => f (e y)) =ᶠ[𝓝 x] fun y => y 0) :
    g.zR e x * g.cV (e x) (g.gradient f (e x)) =
      g.dlA e x :=
  g.tza e x hi (g.gradient f (e x))
    (g.tzb he hf oW)
end PoincareMT.RiemannianMetric
end
section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.RiemannianMetric
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qr M] [Qx M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem dki
    (g : RiemannianMetric n M)
    (e : Qg (Qa ℝ (Fin n)) M)
    (he : Qk (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qk (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {f : M → ℝ} (hf : Qo f e.target) :
    (∫ y in e.target, f y ∂g.e6) =
      ∫ x in e.source, f (e x) * g.zR e x := by
  have hmap := g.dxu e he hei
  have hc : Qo (fun x => f (e x)) e.source :=
    hf.comp e.continuousOn e.mapsTo
  have hm : AEStronglyMeasurable (fun x => f (e x))
      ((g.e6.restrict e.target).map e.symm) := by
    rw [hmap]
    exact hc.aestronglyMeasurable e.open_source.measurableSet
  have hi := integral_map (e.symm.continuousOn.aemeasurable e.open_target.measurableSet) hm
  have hid : (∫ y in e.target, f (e (e.symm y)) ∂g.e6) =
      ∫ y in e.target, f y ∂g.e6 := by
    apply setIntegral_congr_fun e.open_target.measurableSet
    intro y hy
    exact congrArg f (e.right_inv hy)
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ : Qo (g.zR e) e.source := by
    intro x hx
    have h := g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds hx))
      (hD.mfderiv_injective hx)
    exact h.1.continuousAt.continuousWithinAt
  change (∫ x, f (e x) ∂(g.e6.restrict e.target).map e.symm) =
    (∫ y in e.target, f (e (e.symm y)) ∂g.e6) at hi
  rw [hid, hmap] at hi
  rw [← hi]
  have kQl := setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (μ := volume)
    (f := fun x => ENNReal.ofReal (g.zR e x))
    (s := e.source)
    ((ENNReal.continuous_ofReal.comp_continuousOn hρ).aemeasurable
      e.open_source.measurableSet)
    (show ∀ᵐ x ∂volume.restrict e.source,
      ENNReal.ofReal (g.zR e x) < (⊤ : ℝ≥0∞) from
      Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun x => f (e x)) e.open_source.measurableSet
  rw [kQl]
  apply setIntegral_congr_fun e.open_source.measurableSet
  intro x hx
  simp [zR, ENNReal.toReal_ofReal, Real.sqrt_nonneg,
    smul_eq_mul, mul_comm]
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qr M] [Qx M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem ocu
    (g : RiemannianMetric n M)
    (e : Qg (Qa ℝ (Fin n)) M)
    (he : Qk (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qk (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {F : M → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y in e.target, F y ∂g.e6) =
      ∫⁻ x in e.source, ENNReal.ofReal (g.zR e x) * F (e x) := by
  have hmap := g.dxu e he hei
  have hme : AEMeasurable (fun x => F (e x))
      ((g.e6.restrict e.target).map e.symm) := by
    rw [hmap]
    exact hF.comp_aemeasurable
      (e.continuousOn.aemeasurable e.open_source.measurableSet)
  have hi := lintegral_map' hme
    (e.symm.continuousOn.aemeasurable e.open_target.measurableSet)
  change (∫⁻ x, F (e x) ∂(g.e6.restrict e.target).map e.symm) =
    (∫⁻ y in e.target, F (e (e.symm y)) ∂g.e6) at hi
  have hid : (∫⁻ y in e.target, F (e (e.symm y)) ∂g.e6) =
      ∫⁻ y in e.target, F y ∂g.e6 := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
    rw [e.right_inv hy]
  rw [hid, hmap, restrict_withDensity e.open_source.measurableSet] at hi
  rw [← hi]
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ : Qo (g.zR e) e.source := by
    intro x hx
    exact (g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds hx))
      (hD.mfderiv_injective hx)).1.continuousAt.continuousWithinAt
  exact lintegral_withDensity_eq_lintegral_mul₀
    ((ENNReal.continuous_ofReal.comp_continuousOn hρ).aemeasurable
      e.open_source.measurableSet)
    (hF.comp_aemeasurable (e.continuousOn.aemeasurable e.open_source.measurableSet))
theorem tyi
    (g h : RiemannianMetric n M)
    (e : Qg (Qa ℝ (Fin n)) M)
    (he : Qk (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qk (𝓡 n) (𝓡 n) ∞ e.symm e.target) :
    g.e6.restrict e.target =
      (h.e6.withDensity
        (fun x => ENNReal.ofReal (g.cGX h x))).restrict e.target := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hw : Measurable (fun x => ENNReal.ofReal (g.cGX h x)) :=
    (ENNReal.continuous_ofReal.comp (g.ocv h)).measurable
  ext B hB
  calc
    g.e6.restrict e.target B =
        ∫⁻ y in e.target, B.indicator 1 y ∂g.e6 :=
      (lintegral_indicator_one hB).symm
    _ = ∫⁻ x in e.source,
        ENNReal.ofReal (g.zR e x) * B.indicator 1 (e x) :=
      g.ocu e he hei
        (measurable_const.indicator hB)
    _ = ∫⁻ x in e.source, ENNReal.ofReal (h.zR e x) *
        B.indicator (fun y => ENNReal.ofReal (g.cGX h y)) (e x) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
      by_cases hxB : e x ∈ B
      · simp only [indicator_of_mem hxB, Pi.one_apply, mul_one]
        rw [g.kVp h e x (hD.mfderiv_injective hx)]
        have hpos := (h.aFq
          (he.contMDiffAt (e.open_source.mem_nhds hx)) (hD.mfderiv_injective hx)).2
        rw [← ENNReal.ofReal_mul hpos.le, ← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']
      · simp only [indicator_of_notMem hxB, mul_zero]
    _ = ∫⁻ y in e.target,
        B.indicator (fun y => ENNReal.ofReal (g.cGX h y)) y
          ∂h.e6 :=
      (h.ocu e he hei (hw.indicator hB)).symm
    _ = (h.e6.withDensity
        (fun y => ENNReal.ofReal (g.cGX h y))).restrict e.target B := by
      rw [lintegral_indicator hB, Measure.restrict_restrict hB,
        Measure.restrict_apply hB, withDensity_apply _ (hB.inter e.open_target.measurableSet)]
theorem tyj
    [SecondCountableTopology M] (g h : RiemannianMetric n M) :
    g.e6 = h.e6.withDensity
      (fun x => ENNReal.ofReal (g.cGX h x)) := by
  obtain ⟨T, hT, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun p : M => (chartAt (Qa ℝ (Fin n)) p).source)
    (fun p => (chartAt (Qa ℝ (Fin n)) p).open_source.mem_nhds
      (mem_chart_source _ p))
  apply Measure.ext_of_biUnion_eq_univ hT hcover
  intro p _
  exact g.tyi h
    (chartAt (Qa ℝ (Fin n)) p).symm
    contMDiffOn_chart_symm contMDiffOn_chart
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
variable {n m : ℕ} {M N : Type*} [Qb M] [Qb N]
  [Qe (Qa ℝ (Fin n)) M]
  [Qe (Qa ℝ (Fin m)) N]
  [Qf (𝓡 n) ∞ M] [Qf (𝓡 m) ∞ N]
theorem sXm
    (gM : RiemannianMetric n M) (gN : RiemannianMetric m N)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 m⟯ N)
    (hinner : ∀ (x : M) (v w : Qc (𝓡 n) x),
      gM.inner x v w = gN.inner (e x)
        (mfderiv (𝓡 n) (𝓡 m) e x v) (mfderiv (𝓡 n) (𝓡 m) e x w))
    (y : N) (v w : Qc (𝓡 m) y) :
    gN.inner y v w = gM.inner (e.symm y)
      (mfderiv (𝓡 m) (𝓡 n) e.symm y v) (mfderiv (𝓡 m) (𝓡 n) e.symm y w) := by
  have hcomp := mfderiv_comp y
    (e.contMDiff.mdifferentiable (by simp) (e.symm y))
    (e.symm.contMDiff.mdifferentiable (by simp) y)
  have heq : (e : M → N) ∘ (e.symm : N → M) = id := funext e.apply_symm_apply
  rw [heq, mfderiv_id] at hcomp
  have hv := congrArg (fun A => A v) hcomp
  have hw := congrArg (fun A => A w) hcomp
  have hh := hinner (e.symm y)
    (mfderiv (𝓡 m) (𝓡 n) e.symm y v) (mfderiv (𝓡 m) (𝓡 n) e.symm y w)
  change v = mfderiv (𝓡 n) (𝓡 m) e (e.symm y)
    (mfderiv (𝓡 m) (𝓡 n) e.symm y v) at hv
  change w = mfderiv (𝓡 n) (𝓡 m) e (e.symm y)
    (mfderiv (𝓡 m) (𝓡 n) e.symm y w) at hw
  rw [← hv, ← hw, e.apply_symm_apply] at hh
  exact hh.symm
theorem dLZ
    (gM : RiemannianMetric n M) (gN : RiemannianMetric m N)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 m⟯ N)
    (hinner : ∀ (x : M) (v w : Qc (𝓡 n) x),
      gM.inner x v w = gN.inner (e x)
        (mfderiv (𝓡 n) (𝓡 m) e x v) (mfderiv (𝓡 n) (𝓡 m) e x w))
    (x y : M) : gN.edist (e x) (e y) = gM.edist x y := by
  apply le_antisymm (cN9 gM gN e.contMDiff hinner x y)
  simpa only [e.symm_apply_apply] using
    cN9 gN gM e.symm.contMDiff
      (sXm gM gN e hinner) (e x) (e y)
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle InnerProductSpace
namespace PoincareMT.RiemannianMetric
variable {m n : ℕ} {M N : Type*} [Qb M] [Qb N]
  [Qe (Qa ℝ (Fin m)) M]
  [Qe (Qa ℝ (Fin n)) N]
  [Qf (𝓡 m) ∞ M] [Qf (𝓡 n) ∞ N]
theorem sXd
    (g : RiemannianMetric m M) (h : RiemannianMetric n N)
    {F : M → N} {x : M} {f : N → ℝ}
    (hF : Qi (𝓡 m) (𝓡 n) F x)
    (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) f (F x))
    (d7 : ∀ v w : Qc (𝓡 m) x,
      g.inner x v w = h.inner (F x)
        (mfderiv (𝓡 m) (𝓡 n) F x v) (mfderiv (𝓡 m) (𝓡 n) F x w)) :
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
      ⟨h.toRiemannianMetric⟩
    letI : FiniteDimensional ℝ (Qc (𝓡 n) (F x)) := by
      unfold TangentSpace
      infer_instance
    mfderiv (𝓡 m) (𝓡 n) F x (g.gradient (f ∘ F) x) =
      (mfderiv (𝓡 m) (𝓡 n) F x).range.starProjection (h.gradient f (F x)) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 n) (F x)) := by
    unfold TangentSpace
    infer_instance
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨g.gradient (f ∘ F) x, rfl⟩
  · rintro v ⟨w, rfl⟩
    rw [inner_sub_left]
    change h.inner (F x) (h.gradient f (F x)) (mfderiv (𝓡 m) (𝓡 n) F x w) -
      h.inner (F x) (mfderiv (𝓡 m) (𝓡 n) F x (g.gradient (f ∘ F) x))
        (mfderiv (𝓡 m) (𝓡 n) F x w) = 0
    rw [← d7, g.aha, h.aha, mvfderiv_comp x hf hF]
    simp only [ContinuousLinearMap.comp_apply, sub_self]
theorem sXe
    {ι : Type*} [Fintype ι] (g : RiemannianMetric m M)
    (f : ι → M → ℝ) (hf : ∀ i, Ql (𝓡 m) 𝓘(ℝ, ℝ) ∞ (f i)) (x : M) :
    letI : Bundle.RiemannianBundle (Qc (𝓡 m) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    (mfderiv (𝓡 m) 𝓘(ℝ, ι → ℝ) (fun y i => f i y) x).ker =
      (Submodule.span ℝ (Set.range (fun i => g.gradient (f i) x)))ᗮ := by
  classical
  let : Bundle.RiemannianBundle (Qc (𝓡 m) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  ext w
  simp only [LinearMap.mem_ker, Submodule.mem_orthogonal]
  constructor
  · intro h v hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
    simp only [sum_inner, real_inner_smul_left]
    apply Finset.sum_eq_zero
    intro i _
    have hi : g.inner x (g.gradient (f i) x) w = 0 := by
      rw [g.aha, ← Poincare.Geometry.Manifold.dwU f hf x w i]
      exact congrFun h i
    change c i * g.inner x (g.gradient (f i) x) w = 0
    rw [hi, mul_zero]
  · intro h
    change mfderiv (𝓡 m) 𝓘(ℝ, ι → ℝ) (fun y i => f i y) x w = (0 : ι → ℝ)
    funext i
    exact (Poincare.Geometry.Manifold.dwU f hf x w i).trans
      ((g.aha (f i) x w).symm.trans
        (h _ (Submodule.subset_span ⟨i, rfl⟩)))
end PoincareMT.RiemannianMetric
end
section
set_option autoImplicit true
open Set
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff
theorem PoincareMT.RiemannianMetric.e8D
    {n k : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) (hc : PoincareMT.mC g)
    {f : M → Fin k → ℝ} (hf : Qs f) (U : TopologicalSpace.Opens M)
    (c : Fin k → ℝ) (p : M) (r : ℝ)
    (hball : ∀ y, g.edist p y ≤ ENNReal.ofReal r → y ∈ U) :
    Qm {z : afj f U c | g.edist p (abe f U c z) ≤ ENNReal.ofReal r} := by
  apply (b8O f U c).isCompact_iff.mpr
  have he : abe f U c ''
      {z : afj f U c | g.edist p (abe f U c z) ≤ ENNReal.ofReal r} =
      {y | g.edist p y ≤ ENNReal.ofReal r} ∩ f ⁻¹' {c} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, z.2⟩
    · rintro ⟨hy, hfy⟩
      exact ⟨⟨⟨y, hball y hy⟩, hfy⟩, hy, rfl⟩
  rw [he]
  exact (g.aEl hc p r).inter_right
    (isClosed_singleton.preimage hf)
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
private theorem jjj
    {E E' : Type*} [Qd E] [Qh ℝ E]
    [Qd E'] [Qh ℝ E']
    {H H' : Type*} [Qb H] [Qb H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type*} [Qb M] [Qb N]
    [Qe H M] [Qe H' N]
    [Bundle.RiemannianBundle (Qc I : M → Type _)]
    [Bundle.RiemannianBundle (Qc J : N → Type _)]
    {F : M → N} (hF : Ql I J 1 F)
    (hbound : ∀ x (v : Qc I x), ‖mfderiv I J F x v‖ ≤ ‖v‖)
    (x y : M) :
    Manifold.riemannianEDist J (F x) (F y) ≤ Manifold.riemannianEDist I x y := by
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ, h0, h1, hγ, hlen, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  have hle : Manifold.riemannianEDist J (F x) (F y) ≤
      Manifold.pathELength J (F ∘ γ) 0 1 :=
    Manifold.riemannianEDist_le_pathELength (hF.comp hγ).contMDiffOn
      (congrArg F h0) (congrArg F h1) zero_le_one
  have uj : Manifold.pathELength J (F ∘ γ) 0 1 ≤
      Manifold.pathELength I γ 0 1 := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
      Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    apply setLIntegral_mono' measurableSet_Icc
    intro t _
    rw [mfderiv_comp_apply t (hF.mdifferentiable one_ne_zero (γ t))
      (hγ.mdifferentiable one_ne_zero t)]
    exact enorm_le_iff_norm_le.mpr (hbound (γ t) _)
  exact (hle.trans uj).trans_lt hlen
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M P : Type*} [Qb M] [Qb P]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    [Qe (Qa ℝ (Fin (n + 1))) P] [Qf (𝓡 (n + 1)) ∞ P]
    (g : RiemannianMetric n M) (G : RiemannianMetric (n + 1) P)
    (e : (M × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ P)
    (d7 : ∀ (z : M × ℝ) (v w : Qc ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
      G.inner (e z)
        (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z v)
        (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z w) =
        g.inner z.1 v.1 w.1 + v.2 * w.2)
include d7 in
theorem nX5 (x y : M × ℝ) :
    max (g.edist x.1 y.1) (EDist.edist x.2 y.2) ≤ G.edist (e x) (e y) ∧
      G.edist (e x) (e y) ≤ g.edist x.1 y.1 + EDist.edist x.2 y.2 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qc (𝓡 (n + 1)) : P → Type _) :=
    ⟨G.toRiemannianMetric⟩
  have hinv (z : P) (w : Qc (𝓡 (n + 1)) z) :
      G.inner z w w =
        g.inner (e.symm z).1
          (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm z w).1
          (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm z w).1 +
        (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm z w).2 ^ 2 := by
    have hc := mfderiv_comp z (e.contMDiff.mdifferentiable (by simp) _)
      (e.symm.contMDiff.mdifferentiable (by simp) _)
    have hid : (e ∘ e.symm : P → P) = id := by ext z; exact e.apply_symm_apply z
    rw [hid, mfderiv_id] at hc
    have hv := congrArg (fun A => A w) hc.symm
    have hh := d7 (e.symm z)
      (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm z w)
      (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm z w)
    change mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e (e.symm z)
      (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm z w) = w at hv
    rw [hv] at hh
    rw [e.apply_symm_apply] at hh
    simpa only [pow_two] using hh
  have hf : Ql (𝓡 (n + 1)) (𝓡 n) 1 (Prod.fst ∘ e.symm) :=
    contMDiff_fst.comp (e.symm.contMDiff.of_le (by simp))
  have hs : Ql (𝓡 (n + 1)) 𝓘(ℝ, ℝ) 1 (Prod.snd ∘ e.symm) :=
    contMDiff_snd.comp (e.symm.contMDiff.of_le (by simp))
  have hfst (z : P) (v : Qc (𝓡 (n + 1)) z) :
      ‖mfderiv (𝓡 (n + 1)) (𝓡 n) (Prod.fst ∘ e.symm) z v‖ ≤ ‖v‖ := by
    rw [mfderiv_comp_apply z mdifferentiableAt_fst
      (e.symm.contMDiff.mdifferentiable (by simp) z), mfderiv_fst]
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    change Real.sqrt (g.inner (e.symm z).1 _ _) ≤ Real.sqrt (G.inner z v v)
    rw [hinv]
    apply Real.sqrt_le_sqrt
    exact le_add_of_nonneg_right (sq_nonneg (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm z v).2)
  have hsnd (z : P) (v : Qc (𝓡 (n + 1)) z) :
      ‖mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (Prod.snd ∘ e.symm) z v‖ ≤ ‖v‖ := by
    rw [mfderiv_comp_apply z mdifferentiableAt_snd
      (e.symm.contMDiff.mdifferentiable (by simp) z), mfderiv_snd]
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    change Real.sqrt (_ * _) ≤ Real.sqrt (G.inner z v v)
    rw [hinv]
    apply Real.sqrt_le_sqrt
    have hnn : 0 ≤ g.inner (e.symm z).1
        (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm z v).1
        (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm z v).1 :=
      by
        by_cases hv : (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm z v).1 = 0
        · rw [hv]; simp
        · exact (g.pos _ _ hv).le
    change (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm z v).2 *
      (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm z v).2 ≤ _
    nlinarith
  have sWU := jjj hf hfst (e x) (e y)
  have sWV := jjj hs hsnd (e x) (e y)
  have ha7 (t : ℝ) (p q : M) : G.edist (e (p,t)) (e (q,t)) ≤ g.edist p q := by
    apply jjj
      ((e.contMDiff.of_le (by simp)).comp (contMDiff_id.prodMk contMDiff_const))
    intro z v
    rw [mfderiv_comp_apply z (e.contMDiff.mdifferentiable (by simp) _)
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)]
    simp only [id_eq, mfderiv_prod_left]
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    change Real.sqrt (G.inner (e (z,t)) _ _) ≤ Real.sqrt (g.inner z v v)
    rw [d7]
    change Real.sqrt (g.inner z v v + 0 * 0) ≤ Real.sqrt (g.inner z v v)
    simp
  have crn (p : M) (s t : ℝ) : G.edist (e (p,s)) (e (p,t)) ≤ EDist.edist s t := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ))]
    apply jjj
      ((e.contMDiff.of_le (by simp)).comp (contMDiff_const.prodMk contMDiff_id))
    intro z v
    rw [mfderiv_comp_apply z (e.contMDiff.mdifferentiable (by simp) _)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)]
    simp only [id_eq, mfderiv_prod_right]
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    change Real.sqrt (G.inner (e (p,z)) _ _) ≤ Real.sqrt ((show ℝ from v) * (show ℝ from v))
    rw [d7]
    change Real.sqrt (g.inner p 0 0 + (show ℝ from v) * (show ℝ from v)) ≤ Real.sqrt ((show ℝ from v) * (show ℝ from v))
    simp
  constructor
  · apply max_le
    · simpa only [Function.comp_apply, e.symm_apply_apply, RiemannianMetric.edist] using sWU
    · simpa only [Function.comp_apply, e.symm_apply_apply,
        ← IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)), RiemannianMetric.edist] using sWV
  · exact (show G.edist (e x) (e y) ≤
      G.edist (e x) (e (y.1,x.2)) + G.edist (e (y.1,x.2)) (e y) from
        Manifold.riemannianEDist_triangle).trans
      (add_le_add (ha7 x.2 x.1 y.1) (crn y.1 x.2 y.2))
include d7 in
theorem kGA [T3Space M] [T3Space P]
    (hc : mC g) : mC G := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Jf (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : CompleteSpace M := hc
  let : Bundle.RiemannianBundle (Qc (𝓡 (n + 1)) : P → Type _) :=
    ⟨G.toRiemannianMetric⟩
  let : Jf (Qa ℝ (Fin (n + 1)))
      (Qc (𝓡 (n + 1)) : P → Type _) :=
    ⟨⟨G.inner, G.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace P := EMetricSpace.ofRiemannianMetric (𝓡 (n + 1)) P
  have zO : LipschitzWith 1 e.symm := by
    intro x y
    change max (g.edist (e.symm x).1 (e.symm y).1)
      (EDist.edist (e.symm x).2 (e.symm y).2) ≤ (1 : ℝ≥0∞) * G.edist x y
    simpa only [one_mul, e.apply_symm_apply] using
      (nX5 g G e d7 (e.symm x) (e.symm y)).1
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (zO.uniformContinuous.comp_cauchySeq hu)
  refine ⟨e z, ?_⟩
  have hh := e.continuous.continuousAt.tendsto.comp hz
  simpa only [Function.comp_def, e.apply_symm_apply] using hh
include d7 in
theorem srW (p : M) :
    e '' (g.ball p (1 / 2) ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) ⊆
      G.ball (e (p, 0)) 1 := by
  rintro _ ⟨⟨x,t⟩, ⟨hx,ht⟩, rfl⟩
  have ht' : EDist.edist (0 : ℝ) t < ENNReal.ofReal (1 / 2) := by
    rw [edist_dist, Real.dist_eq, zero_sub, abs_neg]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (abs_lt.mpr ht)
  change G.edist (e (p,0)) (e (x,t)) < ENNReal.ofReal 1
  have h := (nX5 g G e d7 (p,0) (x,t)).2
  exact h.trans_lt ((ENNReal.add_lt_add hx ht').trans_eq (by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num))
end PoincareMT.RiemannianMetric
end
section
open Complex Filter Set
open scoped Topology ContDiff
namespace PoincareMT.q6
variable {V : Type*} [Qd V] [Qh ℂ V]
theorem sPt
    {f : ℂ → V} {z : ℂ} (hf : Qv ℝ f z)
    (hzero : bbO f z = 0) : Qv ℂ f z := by
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hf, ?_⟩
  have hsum : fderiv ℝ f z 1 + I • fderiv ℝ f z I = 0 :=
    (smul_eq_zero.mp hzero).resolve_left (by norm_num)
  have hI := congrArg (fun v : V => I • v) hsum
  simp only [smul_add, smul_smul, I_mul_I, neg_one_smul, smul_zero] at hI
  exact (eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hI)).symm
theorem sPu {A : ℂ → V →L[ℂ] V} {v : ℂ → V} {z : ℂ}
    (hA : Qv ℝ A z) (hv : Qv ℝ v z) :
    bbO (fun w => A w (v w)) z =
      bbO A z (v z) + A z (bbO v z) := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  have h := (R.hasFDerivAt.comp z hA.hasFDerivAt).clm_apply hv.hasFDerivAt
  change HasFDerivAt (fun w => A w (v w)) _ z at h
  have hd (d : ℂ) : fderiv ℝ (fun w => A w (v w)) z d =
      A z (fderiv ℝ v z d) + fderiv ℝ A z d (v z) := by
    rw [h.fderiv]
    rfl
  have hr (a : ℝ) (w : V) : A z (a • w) = a • A z w :=
    ((A z).restrictScalars ℝ).map_smul a w
  simp only [bbO, hd, smul_add, add_apply,
    smul_apply, map_add, hr, map_smul]
  abel
variable [CompleteSpace V]
theorem sPv
    {P A : ℂ → V →L[ℂ] V} {v : ℂ → V} {z : ℂ}
    (hP : Qv ℝ P z) (hv : Qv ℝ v z)
    (hunit : ∀ᶠ w in 𝓝 z, IsUnit (P w))
    (aQg : bbO P z = A z * P z)
    (biB : bbO v z = A z (v z)) :
    Qv ℂ (fun w => Ring.inverse (P w) (v w)) z := by
  let H : ℂ → V := fun w => Ring.inverse (P w) (v w)
  let R := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  have jh2 : IsUnit (P z) := hunit.self_of_nhds
  have hH : Qv ℝ H z :=
    (R.differentiableAt.comp z (hP.inverse jh2)).clm_apply hv
  apply sPt hH
  have he : (fun w => P w (H w)) =ᶠ[𝓝 z] v := by
    filter_upwards [hunit] with w hw
    have h := congrArg (fun L : V →L[ℂ] V => L (v w)) (Ring.mul_inverse_cancel _ hw)
    exact h
  have hderiv : bbO (fun w => P w (H w)) z =
      bbO v z := by
    simp only [bbO, he.fderiv_eq]
  rw [sPu hP hH, aQg, biB] at hderiv
  have hz : P z (H z) = v z := he.eq_of_nhds
  change A z (P z (H z)) + P z (bbO H z) = A z (v z) at hderiv
  rw [hz] at hderiv
  have hzero : P z (bbO H z) = 0 := by
    exact add_left_cancel (hderiv.trans (add_zero _).symm)
  exact (ContinuousLinearMap.isUnit_iff_bijective.mp jh2).1
    (hzero.trans (map_zero _).symm)
theorem sPw
    {P A : ℂ → V →L[ℂ] V} {v : ℂ → V} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hz : z ∈ U)
    (hP : Qp ℝ 1 P U) (hv : Qp ℝ 1 v U)
    (hunit : ∀ w ∈ U, IsUnit (P w))
    (aQg : ∀ w ∈ U, bbO P w = A w * P w)
    (biB : ∀ w ∈ U, bbO v w = A w (v w)) :
    AnalyticAt ℂ (fun w => Ring.inverse (P w) (v w)) z := by
  apply DifferentiableOn.analyticAt (s := U) _ (hU.mem_nhds hz)
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  exact sPv
    ((hP.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))
    ((hv.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))
    (Filter.mem_of_superset (hU.mem_nhds hw) fun x hx => hunit x hx)
    (aQg w hw) (biB w hw)
theorem sOV
    {P A : ℂ → V →L[ℂ] V} {v : ℂ → V} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hz : z ∈ U)
    (hP : Qp ℝ 1 P U) (hv : Qp ℝ 1 v U)
    (hunit : ∀ w ∈ U, IsUnit (P w))
    (aQg : ∀ w ∈ U, bbO P w = A w * P w)
    (biB : ∀ w ∈ U, bbO v w = A w (v w)) :
    (∀ᶠ w in 𝓝 z, v w = 0) ∨ ∀ᶠ w in 𝓝[≠] z, v w ≠ 0 := by
  have han := sPw hU hz hP hv hunit aQg biB
  rcases han.eventually_eq_zero_or_eventually_ne_zero with hzero | hiso
  · left
    filter_upwards [hzero, hU.mem_nhds hz] with w hw hwU
    have he := congrArg (fun L : V →L[ℂ] V => L (v w))
      (Ring.mul_inverse_cancel (P w) (hunit w hwU))
    change P w (Ring.inverse (P w) (v w)) = v w at he
    rw [hw, map_zero] at he
    exact he.symm
  · right
    filter_upwards [hiso] with w hw hvw
    exact hw (by rw [hvw, map_zero])
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Topology ContDiff
namespace PoincareMT.q6
section Projection
variable {W : Type*} [Qd W] [Qh ℂ W]
  [Qh ℝ W] [IsScalarTower ℝ ℂ W]
noncomputable def kMl : (ℂ →L[ℝ] W) →L[ℝ] W :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.apply ℝ W (1 : ℂ) +
    Complex.I • ContinuousLinearMap.apply ℝ W Complex.I)
theorem sPN (f : ℂ → W) (z : ℂ) :
    kMl (fderiv ℝ f z) = bbO f z := rfl
end Projection
variable {V : Type*} [Qd V] [Qh ℂ V]
  [Qh ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]
theorem sPO
    {A : ℂ → V →L[ℂ] V} (hA : Qn ℝ 1 A) (hc : Jc A)
    {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hq1 : q < 1)
    (cQ : 2 * ceF * a ≤ q)
    (hAb : ∀ z, ‖A z‖ ≤ a) (bVU : ∀ z, ‖fderiv ℝ A z‖ ≤ a) (z : ℂ) :
    bbO (dMW A) z =
      ∑' j, bbO (b4H A j) z := by
  rw [← sPN,
    (nVg hA hc ha hq hq1 cQ hAb bVU z).fderiv]
  exact kMl.map_tsum
    (jia hA hc ha hq hq1 cQ hAb bVU z).2
theorem sPP
    {A : ℂ → V →L[ℂ] V} (hA : Qn ℝ 1 A) (hc : Jc A)
    (hs : tsupport A ⊆ closedBall (0 : ℂ) 1)
    {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hq1 : q < 1)
    (cQ : 2 * ceF * a ≤ q)
    (hAb : ∀ z, ‖A z‖ ≤ a) (bVU : ∀ z, ‖fderiv ℝ A z‖ ≤ a)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bbO (dMW A) z = A z * dMW A z := by
  have hsum := jia hA hc ha hq hq1 cQ hAb bVU z
  have hcr : Summable (fun j => bbO (b4H A j) z) :=
    kMl.summable hsum.2
  rw [sPO hA hc ha hq hq1 cQ hAb bVU,
    hcr.tsum_eq_zero_add]
  have hzero : bbO (b4H A 0) z = 0 := by
    simp [b4H, bbO, fderiv_const_apply]
  rw [hzero, zero_add]
  calc
    (∑' j, bbO (b4H A (j + 1)) z) =
        ∑' j, A z * b4H A j z := by
      apply tsum_congr
      intro j
      exact sPG
        (kMm hA (jic hA hc j)) hc.mul_right
        (tsupport_mul_subset_left.trans hs) hz
    _ = A z * dMW A z :=
      ((ContinuousLinearMap.mul ℂ (V →L[ℂ] V) (A z)).map_tsum hsum.1).symm
theorem sPQ
    {A : ℂ → V →L[ℂ] V} (hA : Qn ℝ 1 A) (hc : Jc A)
    (hs : tsupport A ⊆ closedBall (0 : ℂ) 1)
    {a : ℝ} (ha : 0 ≤ a) (cQ : 2 * ceF * a ≤ 1 / 4)
    (hAb : ∀ z, ‖A z‖ ≤ a) (bVU : ∀ z, ‖fderiv ℝ A z‖ ≤ a) :
    ∃ P : ℂ → V →L[ℂ] V, Qn ℝ 1 P ∧ (∀ z, IsUnit (P z)) ∧
      ∀ z ∈ ball (0 : ℂ) 1, bbO P z = (A z).comp (P z) := by
  refine ⟨dMW A,
    sPK hA hc ha (by norm_num) (by norm_num) cQ hAb bVU,
    sPM hA hc ha cQ hAb bVU, ?_⟩
  intro z hz
  exact sPP hA hc hs ha
    (by norm_num) (by norm_num) cQ hAb bVU hz
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u v
namespace PoincareMT.q6
variable {n m : ℕ} {X : Type u} {Y : Type v} [Qb X] [Qb Y]
  [Qe (Qa ℝ (Fin n)) X]
  [Qe (Qa ℝ (Fin m)) Y]
  [Qf (𝓡 n) ∞ X] [Qf (𝓡 m) ∞ Y]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 n) (M := X)
local notation "TY" => TangentSpace (𝓡 m) (M := Y)
omit [Qf (𝓡 n) ∞ X] in
theorem nUY {k : ℕ}
    {T : r6 m Y k} (hT : vX T)
    {f : X → Y} {x : X} (hf : Qj (𝓡 n) (𝓡 m) ∞ f x)
    (V : Fin k → (y : X) → TY (f y))
    (hV : ∀ i, Qj (𝓡 n) ((𝓡 m).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨f y, V i y⟩ : TangentBundle (𝓡 m) Y)) x) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => T (f y) (fun i => V i y)) x := by
  classical
  let e := trivializationAt F TY (f x)
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let S := e.localFrame b
  let C := fun (i : Fin k) (j : Fin m) (y : X) =>
    b.repr (e (⟨f y, V i y⟩ : TangentBundle (𝓡 m) Y)).2 j
  have hx : f x ∈ e.baseSet := mem_baseSet_trivializationAt F TY (f x)
  have hc (i : Fin k) (j : Fin m) :
      Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (C i j) x := by
    exact (b.coord j).toContinuousLinearMap.contMDiffAt.comp x
      (contMDiffAt_totalSpace.mp (hV i)).2
  have hs (a : Fin k → Fin m) : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => T (f y) (fun i => S (a i) (f y))) x :=
    ((hT.2 e.baseSet e.open_baseSet (fun i => S (a i))
      (fun i => e.contMDiffOn_localFrame_baseSet ∞ b (a i))).contMDiffAt
        (e.open_baseSet.mem_nhds hx)).comp x hf
  have hsum : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => ∑ a : Fin k → Fin m,
        (∏ i, C i (a i) y) * T (f y) (fun i => S (a i) (f y))) x :=
    ContMDiffAt.sum fun a _ => (ContMDiffAt.prod fun i _ => hc i (a i)).mul (hs a)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with y hy
  obtain ⟨A, hA⟩ := hT.1 (f y)
  simp_rw [hA]
  have hdecomp : (fun i => V i y) =
      (fun i => ∑ j : Fin m, C i j y • S j (f y)) := by
    funext i
    let W := FiberBundle.extend F (V i y)
    have h := e.eq_sum_localFrameCoeff_smul (I := 𝓡 m) (b := b) (s := W) hy
    have hcoeff (j : Fin m) :
        e.localFrameCoeff (𝓡 m) b j (f y) (V i y) = C i j y := by
      simpa only [W, FiberBundle.extend_apply_self, C] using
        (e.localFrameCoeff_eq_coeff (b := b) (s := W) (i := j) hy)
    simpa only [W, FiberBundle.extend_apply_self, hcoeff, S] using h
  rw [hdecomp, A.map_sum]
  simp only [A.map_smul_univ, smul_eq_mul]
noncomputable def jh1 {k : ℕ} (f : X → Y)
    (T : r6 m Y k) : r6 n X k :=
  fun x v => T (f x) (fun i => mfderiv (𝓡 n) (𝓡 m) f x (v i))
theorem sOL {k : ℕ}
    {T : r6 m Y k} (hT : vX T)
    {f : X → Y} (hf : Ql (𝓡 n) (𝓡 m) ∞ f) :
    vX (jh1 (n := n) f T) := by
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hT.1 (f x)
    refine ⟨A.compLinearMap (fun _ => (mfderiv (𝓡 n) (𝓡 m) f x).toLinearMap), ?_⟩
    intro v
    exact hA _
  · intro U hU V hV x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply nUY hT (hf x)
    intro i
    exact ((hf.contMDiff_tangentMap (by simp)) _).comp x
      ((hV i).contMDiffAt (hU.mem_nhds hx))
end PoincareMT.q6
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.q6
theorem sO4
    {X E : Type*} [Qb X] [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] {B : X → E →L[ℝ] E →L[ℝ] ℝ} {x : X}
    (hB : Jg B x) (hpos : ∀ v : E, v ≠ 0 → 0 < B x v v) :
    ∀ᶠ y in 𝓝 x, ∀ v : E, v ≠ 0 → 0 < B y v v := by
  let : Qd (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  obtain ⟨c, hc, hbound⟩ := b4G
    (B := B) (isCompact_singleton (x := x))
    (continuousOn_singleton B x) (by simpa only [mem_singleton_iff, forall_eq] using hpos)
  have cQ : ∀ᶠ y in 𝓝 x, ‖B y - B x‖ < c := by
    exact (hB.sub continuousAt_const).norm.eventually_lt continuousAt_const (by simpa)
  filter_upwards [cQ] with y hy
  intro v hv
  have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have zL := (B y - B x).le_opNorm₂ v v
  have hneg := neg_le_abs (B y v v - B x v v)
  simp only [sub_apply, Real.norm_eq_abs] at zL
  have hstrict : ‖B y - B x‖ * ‖v‖ ^ 2 < c * ‖v‖ ^ 2 :=
    mul_lt_mul_of_pos_right hy hnorm
  have hbase := hbound x (mem_singleton x) v
  nlinarith
theorem nU7
    {E : Type*} [Qd E] [Qh ℝ E]
    (A R : E →L[ℝ] E →L[ℝ] ℝ) (Q : ℕ → E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ v w, A v w = A w v) (hQ : ∀ k v w, Q k v w = Q k w v)
    {delta : ℕ → ℝ} (hdelta : Tendsto delta atTop (𝓝 0))
    (hbound : ∀ k v, A v v ≤ Q k v v ∧ Q k v v ≤ A v v + delta k * R v v)
    (v w : E) : Tendsto (fun k => Q k v w) atTop (𝓝 (A v w)) := by
  have hdiag (u : E) : Tendsto (fun k => Q k u u) atTop (𝓝 (A u u)) := by
    have hup : Tendsto (fun k => A u u + delta k * R u u) atTop (𝓝 (A u u)) := by
      simpa only [zero_mul, add_zero] using
        (show Tendsto (fun _ : ℕ => A u u) atTop (𝓝 (A u u)) from tendsto_const_nhds).add
          (hdelta.mul_const (R u u))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun k => (hbound k u).1) (fun k => (hbound k u).2)
  have aA8 (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u t, B u t = B t u) :
      (B (v + w) (v + w) - B v v - B w w) / 2 = B v w := by
    simp only [map_add, add_apply, hB w v]
    ring
  simpa only [aA8 A hA, aA8 (Q _) (hQ _)] using
    (((hdiag (v + w)).sub (hdiag v)).sub (hdiag w)).div_const 2
end PoincareMT.q6
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
namespace beW
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private noncomputable def nQ9 (g : RiemannianMetric n M)
    (Y : (x : M) → Qc (𝓡 n) x) (x : M)
    (hY : Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x) :
    Qc (𝓡 n) x →L[ℝ] Qc (𝓡 n) x →L[ℝ] ℝ :=
  TensorialAt.mkHom₂ (fun X Z ↦ bp2 g X Y Z x) x
    (fun Z hZ ↦
      { smul := fun hf hX ↦ by
          simpa [smul_eq_mul] using sFg g hf hX hY hZ
        add := fun hX hX' ↦ by
          simpa using sFf g hX hX' hY hZ })
    (fun X hX ↦
      { smul := fun hf hZ ↦ by
          simpa [smul_eq_mul] using sFe g hf hX hY hZ
        add := fun hZ hZ' ↦ by
          simpa using sFd g hX hY hZ hZ' })
noncomputable def cOv (g : RiemannianMetric n M)
    (Y : (x : M) → Qc (𝓡 n) x) (x : M) :
    Qc (𝓡 n) x →L[ℝ] Qc (𝓡 n) x := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qc (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) x
  letI : CompleteSpace (Qc (𝓡 n) x) :=
    FiniteDimensional.complete ℝ (Qc (𝓡 n) x)
  by_cases hY : Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x
  · exact (1 / 2 : ℝ) •
      (kJJ g x).comp (nQ9 g Y x hY)
  · exact 0
theorem enn (g : RiemannianMetric n M)
    (Y X Z : (x : M) → Qc (𝓡 n) x) {x : M}
    (hX : Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (hY : Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qi (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    g.inner x (cOv g Y x (X x)) (Z x) =
      (1 / 2 : ℝ) * bp2 g X Y Z x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) x
  let : CompleteSpace (Qc (𝓡 n) x) :=
    FiniteDimensional.complete ℝ (Qc (𝓡 n) x)
  simp only [cOv, dif_pos hY, smul_apply,
    ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
  rw [kJK]
  unfold nQ9
  rw [TensorialAt.mkHom₂_apply _ _ hX hZ]
end beW
theorem c7v {n : ℕ} {M : Type u}
    [Qb M] [T2Space M] [SecondCountableTopology M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) : Nonempty (aO g) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let cov : CovariantDerivative (𝓡 n) (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    { toFun := fun Y x ↦ beW.cOv g Y x
      isCovariantDerivativeOnUniv := by
        constructor
        · intro Y Y' x hY hY' hx
          apply ContinuousLinearMap.ext
          intro X
          apply ext_inner_right ℝ
          intro Z
          have hX : Qi (𝓡 n)
              ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
              (T% (FiberBundle.extend (Qa ℝ (Fin n)) X)) x :=
            FiberBundle.mdifferentiableAt_extend (𝓡 n)
              (Qa ℝ (Fin n)) X
          have hZ : Qi (𝓡 n)
              ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
              (T% (FiberBundle.extend (Qa ℝ (Fin n)) Z)) x :=
            FiberBundle.mdifferentiableAt_extend (𝓡 n)
              (Qa ℝ (Fin n)) Z
          have hsum := beW.enn g (Y + Y')
            (FiberBundle.extend _ X) (FiberBundle.extend _ Z) hX
            (mdifferentiableAt_add_section hY hY') hZ
          have hleft := beW.enn g Y
            (FiberBundle.extend _ X) (FiberBundle.extend _ Z) hX hY hZ
          have hright := beW.enn g Y'
            (FiberBundle.extend _ X) (FiberBundle.extend _ Z) hX hY' hZ
          simp only [FiberBundle.extend_apply_self] at hsum hleft hright
          change g.inner x (beW.cOv g (Y + Y') x X) Z =
            g.inner x ((beW.cOv g Y x +
              beW.cOv g Y' x) X) Z
          simp only [add_apply]
          simp only [map_add]
          simp only [add_apply]
          rw [hsum, hleft, hright,
            beW.sFh g hX hY hY' hZ]
          ring
        · intro Y f x hY hf hx
          apply ContinuousLinearMap.ext
          intro X
          apply ext_inner_right ℝ
          intro Z
          have hX : Qi (𝓡 n)
              ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
              (T% (FiberBundle.extend (Qa ℝ (Fin n)) X)) x :=
            FiberBundle.mdifferentiableAt_extend (𝓡 n)
              (Qa ℝ (Fin n)) X
          have hZ := FiberBundle.mdifferentiableAt_extend (𝓡 n)
            (Qa ℝ (Fin n)) Z
          have sFm : Qi (𝓡 n)
              ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% (f • Y)) x :=
            hf.smul_section hY
          change g.inner x (beW.cOv g (f • Y) x X) Z =
            g.inner x ((f x • beW.cOv g Y x +
              (mvfderiv (𝓡 n) f x).smulRight (Y x)) X) Z
          simp only [add_apply, map_add]
          have hsf := beW.enn g (f • Y)
            (FiberBundle.extend _ X) (FiberBundle.extend _ Z) hX sFm hZ
          have e9C := beW.enn g Y
            (FiberBundle.extend _ X) (FiberBundle.extend _ Z) hX hY hZ
          simp only [FiberBundle.extend_apply_self] at hsf e9C
          rw [hsf]
          rw [beW.sFi g hf hX hY hZ]
          simp only [ContinuousLinearMap.smulRight_apply, smul_apply, map_smul,
            smul_eq_mul]
          rw [e9C]
          simp only [FiberBundle.extend_apply_self]
          ring }
  refine ⟨
    { connection := cov
      smooth := by
        refine ⟨⟨?_⟩⟩
        intro Y hY
        let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
          ⟨g.toRiemannianMetric⟩
        have hY' : Qk (𝓡 n)
            ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) Set.univ := by
          intro x hx
          exact (hY x hx).of_le (by simp)
        have hA : ∀ (X Y Z : (x : M) → Qc (𝓡 n) x) {x : M},
            Qi (𝓡 n)
              ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x →
            Qi (𝓡 n)
              ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x →
            Qi (𝓡 n)
              ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x →
            g.inner x (beW.cOv g Y x (X x)) (Z x) =
              (1 / 2 : ℝ) * beW.bp2 g X Y Z x := by
          intro X Y Z x hX hY hZ
          exact beW.enn g Y X Z hX hY hZ
        simpa only [Set.mem_univ, and_true] using
          (beW.g8a g
            (fun Y x ↦ beW.cOv g Y x)
            hA isOpen_univ Y hY')
      aTg := by
        apply (cov.torsion_eq_zero_iff).2
        intro X Y x hX hY
        apply ext_inner_right ℝ
        intro Z₀
        let Z : (x : M) → Qc (𝓡 n) x := FiberBundle.extend
          (Qa ℝ (Fin n)) Z₀
        have hZ : Qi (𝓡 n)
            ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x :=
          FiberBundle.mdifferentiableAt_extend (𝓡 n)
            (Qa ℝ (Fin n)) Z₀
        change g.inner x
          (beW.cOv g Y x (X x) -
            beW.cOv g X x (Y x)) Z₀ =
          g.inner x (VectorField.mlieBracket (𝓡 n) X Y x) Z₀
        simp only [map_sub]
        change (g.inner x (beW.cOv g Y x (X x)) Z₀ -
          g.inner x (beW.cOv g X x (Y x)) Z₀) =
          g.inner x (VectorField.mlieBracket (𝓡 n) X Y x) Z₀
        have e9C := beW.enn g Y X Z hX hY hZ
        have g8j := beW.enn g X Y Z hY hX hZ
        have hZx : Z x = Z₀ := by
          simp [Z]
        rw [hZx] at e9C g8j
        rw [e9C, g8j]
        have hswap := beW.sFj g hX hY hZ
        rw [hZx] at hswap
        calc
          _ = (1 / 2 : ℝ) *
              (beW.bp2 g X Y Z x -
                beW.bp2 g Y X Z x) := by ring
          _ = _ := by rw [hswap]; ring
      a7t := by
        apply (CovariantDerivative.isMetricCompatible_iff cov).2
        intro x X Y Z hX hY hZ
        change mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) =
          g.inner x (beW.cOv g Y x (X x)) (Z x) +
            g.inner x (Y x) (beW.cOv g Z x (X x))
        rw [beW.enn g Y X Z hX hY hZ]
        have hs := g.symm x (Y x)
          (beW.cOv g Z x (X x))
        rw [hs, beW.enn g Z X Y hX hZ hY]
        have hk := beW.sFk g hX hY hZ
        linarith [hk] }⟩
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem kJA (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (Y : (x : M) → Qc (𝓡 n) x)
    (hY : Qk (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U) :
    Qk (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
      (fun x ↦ Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        x (D.connection Y x)) U := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hA : ∀ (X Y Z : (x : M) → Qc (𝓡 n) x) {x : M},
      Qi (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x →
      Qi (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x →
      Qi (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x →
      g.inner x (D.connection Y x (X x)) (Z x) =
        (1 / 2 : ℝ) * beW.bp2 g X Y Z x := by
    intro X Y Z x hX hY hZ
    have hk := D.glZ X Y Z hX hY hZ
    unfold beW.bp2
    linarith
  exact beW.g8a g
    (fun Y x ↦ D.connection Y x) hA hU Y hY
theorem cGl (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (X Y : (x : M) → Qc (𝓡 n) x)
    (hX : Qk (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qk (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U) :
    Qk (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (fun x ↦ D.connection Y x (X x))) U := by
  exact (D.kJA hU Y hY).clm_bundle_apply hX
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem sFq
    (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c)
    (a : ℝ) (f : M → ℝ) (x : M) :
    (ac3 g c hc).gradient (fun y => a * f y) x =
      (a / c) • g.gradient f x := by
  apply ((ac3 g c hc).akx x).injective
  ext v
  rw [RiemannianMetric.aha, a0l]
  simp only [map_smul, smul_apply, smul_eq_mul, g.aha,
    bsq]
  field_simp
theorem kJM
    (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c)
    (f : M → ℝ) (x : M) :
    (ac3 g c hc).gradient (fun y => Real.sqrt c * f y) x =
      (Real.sqrt c)⁻¹ • g.gradient f x := by
  rw [sFq]
  congr 1
  have hs := Real.sq_sqrt hc.le
  have hsn : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  field_simp
  exact hs
theorem kJN
    (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c)
    (x : M) (v w : Qc (𝓡 n) x) :
    (ac3 g c hc).inner x
      ((Real.sqrt c)⁻¹ • v) ((Real.sqrt c)⁻¹ • w) = g.inner x v w := by
  rw [a0l]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hs := Real.sq_sqrt hc.le
  have hsn : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  field_simp
  rw [hs]
theorem sFr
    (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c)
    (x : M) (v : Qc (𝓡 n) x) :
    (ac3 g c hc).cV x ((Real.sqrt c)⁻¹ • v) =
      g.cV x v := by
  unfold RiemannianMetric.cV
  rw [kJN]
theorem fCR
    (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c)
    (f h : M → ℝ) (x : M) :
    (ac3 g c hc).inner x
      ((ac3 g c hc).gradient (fun y => Real.sqrt c * f y) x)
      ((ac3 g c hc).gradient (fun y => Real.sqrt c * h y) x) =
      g.inner x (g.gradient f x) (g.gradient h x) := by
  rw [kJM, kJM,
    kJN]
theorem jeW
    (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c)
    (f : M → ℝ) (x : M) :
    (ac3 g c hc).cV x
      ((ac3 g c hc).gradient (fun y => Real.sqrt c * f y) x) =
      g.cV x (g.gradient f x) := by
  rw [kJM, sFr]
theorem sFs
    (g : RiemannianMetric n M) (D : aO g) (c : ℝ) (hc : 0 < c)
    (a : ℝ) (f : M → ℝ) (x : M) (v w : Qc (𝓡 n) x) :
    (asA g D c hc).k8 (fun y => a * f y) x v w =
      a * D.k8 f x v w := by
  exact D.ceg a f x v w
theorem gk4
    (g : RiemannianMetric n M) (D : aO g) (c : ℝ) (hc : 0 < c)
    (f : M → ℝ) (x : M) (v : Qc (𝓡 n) x) (β : ℝ)
    (h : D.k8 f x v v ≤ β * g.inner x v v) :
    (asA g D c hc).k8
      (fun y => Real.sqrt c * f y) x v v ≤
      (β / Real.sqrt c) * (ac3 g c hc).inner x v v := by
  rw [sFs, a0l]
  calc
    _ ≤ Real.sqrt c * (β * g.inner x v v) :=
      mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg c)
    _ = _ := by
      have hs := Real.sq_sqrt hc.le
      have hsn : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
      field_simp
      nlinarith [congrArg (fun t => t * (β * g.inner x v v)) hs]
end PoincareMT
end
section
open MeasureTheory Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [Qr M] [Qx M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [T3Space M]
theorem sEQ
    (g : RiemannianMetric 3 M) (r₀ : ℝ) (_hr₀ : 0 < r₀)
    (hball : ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (a3R / 2) * ENNReal.ofReal r ^ 3 ≤
        dj0 g (g.ball x r))
    (c : ℝ) (hc : 0 < c)
    (jg : 1 ≤ Real.sqrt c * r₀) :
    ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ 1 →
      (a3R / 2) * ENNReal.ofReal r ^ 3 ≤
        dj0 (ac3 g c hc)
          ((ac3 g c hc).ball x r) := by
  intro x r hr hr1
  have yT : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have cQ : 0 < r / Real.sqrt c := div_pos hr yT
  have sFp : r / Real.sqrt c ≤ r₀ := by
    apply (div_le_iff₀ yT).mpr
    calc
      r ≤ 1 := hr1
      _ ≤ Real.sqrt c * r₀ := jg
      _ = r₀ * Real.sqrt c := by ring
  have hbase := hball x (r / Real.sqrt c) cQ sFp
  rw [d2v g c hc x r,
    sFo g c hc]
  have xg : ENNReal.ofReal (Real.sqrt c) ^ 3 *
      ((a3R / 2) *
        ENNReal.ofReal (r / Real.sqrt c) ^ 3) =
      (a3R / 2) * ENNReal.ofReal r ^ 3 := by
    rw [ENNReal.ofReal_div_of_pos yT]
    simp only [div_eq_mul_inv, mul_pow]
    rw [← ENNReal.inv_pow]
    calc
      ENNReal.ofReal (Real.sqrt c) ^ 3 *
          (a3R / 2 *
            (ENNReal.ofReal r ^ 3 * (ENNReal.ofReal (Real.sqrt c) ^ 3)⁻¹)) =
          (a3R / 2) * ENNReal.ofReal r ^ 3 *
            (ENNReal.ofReal (Real.sqrt c) ^ 3 *
              (ENNReal.ofReal (Real.sqrt c) ^ 3)⁻¹) := by ac_rfl
      _ = (a3R / 2) * ENNReal.ofReal r ^ 3 := by
        rw [ENNReal.mul_inv_cancel]
        · simp
        · exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr yT).ne'
        · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  calc
    (a3R / 2) * ENNReal.ofReal r ^ 3 =
        ENNReal.ofReal (Real.sqrt c) ^ 3 *
          ((a3R / 2) *
            ENNReal.ofReal (r / Real.sqrt c) ^ 3) := xg.symm
    _ ≤ ENNReal.ofReal (Real.sqrt c) ^ 3 *
          dj0 g (g.ball x (r / Real.sqrt c)) := by
      gcongr
end PoincareMT
end
section
open Bundle Manifold Metric Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace PoincareMT
variable {E : Type*} [Qd E] [Qh ℝ E]
  {M : Type u} [EMetricSpace M] [Qe E M]
  [Qf 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (Qc 𝓘(ℝ, E) : M → Type _)]
  [Jf E (Qc 𝓘(ℝ, E) : M → Type _)]
  [∀ z : E, Qd (Qc 𝓘(ℝ, E) z)]
  [∀ z : E, Qh ℝ (Qc 𝓘(ℝ, E) z)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]
theorem sFB (x : M) (C : ℝ≥0) (hC : 1 < C) :
    ∃ e : Qg M (Qc 𝓘(ℝ, E) x),
      ∃ R : ℝ, 0 < R ∧ x ∈ e.source ∧
        Metric.ball (e x) R ⊆ e.target ∧
        Jb C e.symm (Metric.ball (e x) R) ∧
        Jb C e (e.symm '' Metric.ball (e x) R) := by
  obtain ⟨e, hxe, hf, hh, hdf, hdh⟩ :=
    sFC (E := E) x (C := (C : ℝ)) (by exact_mod_cast hC)
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds hxe) hdf)
  obtain ⟨ε, hε, hεU⟩ := EMetric.mem_nhds_iff.mp (hUopen.mem_nhds hxU)
  obtain ⟨δ, hδ, hδε⟩ :=
    ENNReal.exists_nnreal_pos_mul_lt (a := (3 : ℝ≥0∞)) (by norm_num) hε.ne'
  have hball : Metric.eball x (3 * (δ : ℝ≥0∞)) ⊆ U := by
    apply (Metric.eball_subset_eball ?_).trans hεU
    simpa only [mul_comm] using hδε.le
  have hδe : 0 < (δ : ℝ≥0∞) := by exact_mod_cast hδ
  have zO : Jb C e (Metric.eball x δ) := by
    apply kJO hUopen
      (hf.mono (fun y hy => (hUsub hy).1)) C (zero_lt_one.trans hC) _ x δ hδ hball
    intro y hy
    have h : ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Qc 𝓘(ℝ, E) x) e y‖ < (C : ℝ) :=
      (hUsub hy).2
    simp only [enorm, nnnorm]
    exact_mod_cast h.le
  have iJ : e.symm ⁻¹' Metric.eball x δ ∈ 𝓝 (e x) := by
    have hcont : Jg e.symm (e x) := e.continuousAt_symm (e.map_source hxe)
    apply hcont.preimage_mem_nhds
    rw [e.left_inv hxe]
    exact Metric.eball_mem_nhds x hδe
  obtain ⟨R, hR, aJ4⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (e.open_target.mem_nhds (e.map_source hxe)) hdh) iJ)
  have htarget : Metric.ball (e x) R ⊆ e.target := fun a ha => (aJ4 ha).1.1
  have himage : e.symm '' Metric.ball (e x) R ⊆ Metric.eball x δ := by
    rintro _ ⟨a, ha, rfl⟩
    exact (aJ4 ha).2
  refine ⟨e, R, hR, hxe, htarget, ?_, zO.mono himage⟩
  intro a ha b hb
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
  apply nRc e.open_target hh
    (convex_ball _ _) htarget C _ ha hb
  intro z hz
  have h : ‖mfderiv 𝓘(ℝ, Qc 𝓘(ℝ, E) x) 𝓘(ℝ, E) e.symm z‖ < (C : ℝ) :=
    (aJ4 hz).1.2
  simp only [enorm, nnnorm]
  exact_mod_cast h.le
end PoincareMT
end
section
open MeasureTheory Metric Set
open scoped ENNReal NNReal
namespace PoincareMT
variable {M F : Type*} [EMetricSpace M] [Qr M] [Qx M]
  [Qd F] [Qr F] [Qx F]
theorem sFy [Qh ℝ F] (e : Qg M F)
    (C : ℝ≥0) (S : Set M) (z : F) (r : ℝ)
    (zO : Jb C e S)
    (hball : Metric.ball z r ⊆ e '' S) :
    Measure.hausdorffMeasure (3 : ℝ) (Metric.ball z r) ≤
      (C : ℝ≥0∞) ^ 3 * Measure.hausdorffMeasure (3 : ℝ) S := by
  calc
    Measure.hausdorffMeasure (3 : ℝ) (Metric.ball z r) ≤
        Measure.hausdorffMeasure (3 : ℝ) (e '' S) :=
      measure_mono hball
    _ ≤ (C : ℝ≥0∞) ^ 3 * Measure.hausdorffMeasure (3 : ℝ) S := by
      simpa only [ENNReal.rpow_ofNat] using
        zO.hausdorffMeasure_image_le (d := (3 : ℝ)) (by norm_num)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [Qf (𝓡 n) ∞ M] in
private lemma nR2 {f : M → ℝ} {F : ℝ → ℝ} {x : M}
    (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hF : Qv ℝ F (f x)) (v : Qc (𝓡 n) x) :
    mvfderiv (𝓡 n) (F ∘ f) x v = deriv F (f x) * mvfderiv (𝓡 n) f x v := by
  rw [mvfderiv_comp x hF.mdifferentiableAt hf]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv, mfderiv_eq_fderiv]
  rw [hF.hasDerivAt.hasFDerivAt.fderiv]
  change mvfderiv (𝓡 n) f x v * deriv F (f x) =
    deriv F (f x) * mvfderiv (𝓡 n) f x v
  exact mul_comm _ _
theorem cx0 (D : aO g) {f : M → ℝ} {F : ℝ → ℝ} {x : M}
    (hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hF : Qv ℝ F (f x)) :
    D.gradient (F ∘ f) x = deriv F (f x) • D.gradient f x := by
  apply (g.akx x).injective
  ext v
  rw [D.aha, nR2 hf hF]
  simp only [map_smul, smul_apply, smul_eq_mul, D.aha]
theorem sHx (D : aO g) {f : M → ℝ} {F : ℝ → ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hF : Qn ℝ ∞ F)
    (x : M) (v w : Qc (𝓡 n) x) :
    D.k8 (F ∘ f) x v w =
      deriv F (f x) * D.k8 f x v w +
        deriv (deriv F) (f x) * mvfderiv (𝓡 n) f x v * mvfderiv (𝓡 n) f x w := by
  have hdf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (deriv F ∘ f) :=
    hF.deriv'.contMDiff.comp hf
  have heq : D.gradient (F ∘ f) = (deriv F ∘ f) • D.gradient f := by
    funext y
    exact D.cx0 ((hf y).mdifferentiableAt (by simp))
      (hF.differentiable (by simp) (f y))
  rw [D.aHf ((hF.contMDiff.comp hf) x), heq,
    D.connection.isCovariantDerivativeOn.leibniz
      ((D.aH7 (hf x)).mdifferentiableAt (by simp))
      ((hdf x).mdifferentiableAt (by simp)),
    D.aHf (hf x)]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul,
    Function.comp_apply, D.aha]
  rw [nR2 ((hf x).mdifferentiableAt (by simp))
    ((hF.deriv' (n := ∞)).differentiable (by simp) (f x))]
theorem c7B (D : aO g) {f : M → ℝ} {F : ℝ → ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hF : Qn ℝ ∞ F) (x : M) :
    D.laplacian (F ∘ f) x = deriv F (f x) * D.laplacian f x +
      deriv (deriv F) (f x) * g.inner x (D.gradient f x) (D.gradient f x) := by
  unfold laplacian
  simp_rw [D.sHx hf hF]
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [D.e9I]
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Filter Set
noncomputable section
namespace PoincareMT.aO
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option backward.isDefEq.respectTransparency false in
private theorem nSA
    {X : (x : M) → Qc (𝓡 n) x} {γ : ℝ → M} {t₀ : ℝ}
    (hγ : IsMIntegralCurveAt γ X t₀) {F : M → ℝ}
    (hF : Qj (𝓡 n) 𝓘(ℝ, ℝ) 2 F (γ t₀)) :
    ∀ᶠ t in 𝓝 t₀, Ja (F ∘ γ)
      (mvfderiv (𝓡 n) F (γ t) (X (γ t))) t := by
  have hFev : ∀ᶠ t in 𝓝 t₀, Qj (𝓡 n) 𝓘(ℝ, ℝ) 2 F (γ t) :=
    hγ.hasMFDerivAt.continuousAt.eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hF)
  filter_upwards [hγ, hFev] with t ht hFt
  have hFd : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) F (γ t)
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) F (γ t)) :=
    (hFt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := hFd.comp t ht
  rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
  apply hcomp.congr_mfderiv
  ext
  exact (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) F (γ t))
    (one_smul ℝ (X (γ t)))).trans (one_smul ℝ _).symm
private theorem nSB (q : M)
    (v : Qc (𝓡 n) q) :
    ∃ γ : ℝ → M, γ 0 = q ∧
      IsMIntegralCurveAt γ (FiberBundle.extend (Qa ℝ (Fin n)) v) 0 := by
  apply exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0
  exact FiberBundle.contMDiffAt_extend (k := 1) (𝓡 n)
    (Qa ℝ (Fin n)) v
theorem nSC
    {f : M → ℝ} {q : M} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) 2 f q)
    (hmax : Ji f q) : mvfderiv (𝓡 n) f q = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨γ, hγ0, hγ⟩ := nSB q v
  have hfγ : Qj (𝓡 n) 𝓘(ℝ, ℝ) 2 f (γ 0) := hγ0.symm ▸ hf
  have h0 := (nSA hγ hfγ).self_of_nhds
  have hcont : Jg γ 0 := hγ.hasMFDerivAt.continuousAt
  have cq8 : Ji (f ∘ γ) 0 := by
    have htend : Tendsto γ (𝓝 0) (𝓝 q) := hγ0 ▸ hcont.tendsto
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) ≤ f q := htend.eventually hmax
    filter_upwards [hev] with t ht
    simpa [Function.comp, hγ0] using ht
  have hz : deriv (f ∘ γ) 0 = 0 := cq8.deriv_eq_zero
  rw [h0.deriv, hγ0, FiberBundle.extend_apply_self] at hz
  exact hz
private theorem sIt
    {f : M → ℝ} {q : M} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) 2 f q)
    {X : (x : M) → Qc (𝓡 n) x}
    (hX : Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      1 (T% X) q) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) 1
      (fun y => mvfderiv (𝓡 n) f y (X y)) q := by
  have hdf : Qj (𝓡 n) ((𝓡 n).prod
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] ℝ)) 1
      (fun y => TotalSpace.mk' (Qa ℝ (Fin n) →L[ℝ] ℝ) y
        (mvfderiv (𝓡 n) f y)) q := by
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    convert hf.mfderiv_const (m := 1) (by norm_num) using 1
    funext y
    simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates, mvfderiv,
      NormedSpace.fromTangentSpace]
    rfl
  have h := hdf.clm_bundle_apply hX
  simpa using (Bundle.contMDiffAt_totalSpace.mp h).2
theorem nSD
    (D : aO g) {f : M → ℝ} {q : M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) 2 f q)
    (hmax : Ji f q) (v : Qc (𝓡 n) q) :
    D.k8 f q v v ≤ 0 := by
  have aqb : mvfderiv (𝓡 n) f q = 0 :=
    nSC hf hmax
  let X := FiberBundle.extend (Qa ℝ (Fin n)) v
  obtain ⟨γ, hγ0, hγ⟩ := nSB q v
  have hfγ : Qj (𝓡 n) 𝓘(ℝ, ℝ) 2 f (γ 0) := hγ0.symm ▸ hf
  have kKo : ∀ᶠ t in 𝓝 (0 : ℝ), Ja (f ∘ γ)
      (mvfderiv (𝓡 n) f (γ t) (X (γ t))) t :=
    nSA hγ hfγ
  have hφ' : deriv (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => mvfderiv (𝓡 n) f (γ t) (X (γ t))) := by
    filter_upwards [kKo] with t ht
    exact ht.deriv
  have hXf : Qj (𝓡 n) 𝓘(ℝ, ℝ) 1
      (fun y => mvfderiv (𝓡 n) f y (X y)) q :=
    sIt hf
      (FiberBundle.contMDiffAt_extend (k := 1)
        (𝓡 n) (Qa ℝ (Fin n)) v)
  have h2 : Ja
      (fun t => mvfderiv (𝓡 n) f (γ t) (X (γ t)))
      (mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y (X y))
        (γ 0) (X (γ 0))) 0 := by
    have g8t := (hXf.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [← hγ0] at g8t
    have hcomp := g8t.comp 0 hγ.hasMFDerivAt
    rw [hasDerivAt_iff_hasFDerivAt]
    apply hcomp.hasFDerivAt.congr_fderiv
    ext
    exact (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => mvfderiv (𝓡 n) f y (X y)) (γ 0))
      (one_smul ℝ (X (γ 0)))).trans (one_smul ℝ _).symm
  have hdd : deriv (deriv (f ∘ γ)) 0 =
      mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y (X y)) q (X q) := by
    rw [Filter.EventuallyEq.deriv_eq hφ', h2.deriv, hγ0]
  have hcont : Jg γ 0 := hγ.hasMFDerivAt.continuousAt
  have cq8 : Ji (f ∘ γ) 0 := by
    have htend : Tendsto γ (𝓝 0) (𝓝 q) := hγ0 ▸ hcont.tendsto
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) ≤ f q := htend.eventually hmax
    filter_upwards [hev] with t ht
    simpa [Function.comp, hγ0] using ht
  have g8u : Jg (f ∘ γ) 0 := hfγ.continuousAt.comp hcont
  have atw := jgN cq8 g8u
  have hconn : mvfderiv (𝓡 n) f q
      (D.connection X q (X q)) = 0 := by simp [aqb]
  unfold k8 axg
  change mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y (X y)) q (X q) -
      mvfderiv (𝓡 n) f q (D.connection X q (X q)) ≤ 0
  rw [← hdd, hconn, sub_zero]
  exact atw
theorem kKH
    (D : aO g) {f : M → ℝ} {q : M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) 2 f q)
    (hmin : IsLocalMin f q) (v : Qc (𝓡 n) q) :
    0 ≤ D.k8 f q v v := by
  have h := nSD D (f := fun x => -f x)
    hf.neg (q := q) hmin.neg v
  have hneg : D.k8 (fun x => -f x) q v v = -D.k8 f q v v := by
    unfold k8 axg
    have hfun : (fun z => -f z) = -f := rfl
    rw [hfun]
    simp only [mvfderiv_neg, neg_apply]
    change mvfderiv (𝓡 n)
      (-(fun x => mvfderiv (𝓡 n) f x
        (FiberBundle.extend (Qa ℝ (Fin n)) v x))) q
        (FiberBundle.extend (Qa ℝ (Fin n)) v q) - _ = _
    rw [mvfderiv_neg, neg_apply]
    ring
  rw [hneg] at h
  linarith
theorem nSE
    (D : aO g) {f : M → ℝ} {q : M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) 2 f q)
    (hmin : IsLocalMin f q) : 0 ≤ D.laplacian f q := by
  unfold laplacian
  exact Finset.sum_nonneg fun i _ => D.kKH hf hmin _
theorem kKI
    (D : aO g) {f : M → ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) 2 f) {q : M}
    (hmax : Ji f q) (v : Qc (𝓡 n) q) :
    D.k8 f q v v ≤ 0 :=
  D.nSD (hf q) hmax v
theorem nSF
    (D : aO g) {f : M → ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) 2 f) {q : M}
    (hmin : IsLocalMin f q) (v : Qc (𝓡 n) q) :
    0 ≤ D.k8 f q v v :=
  D.kKH (hf q) hmin v
end PoincareMT.aO
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M] [PreconnectedSpace M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem nXi (g : RiemannianMetric n M)
    (hcomplete : mC g) {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (x : M) {r : ℝ} (hr : 0 < r) :
    ∃ y : M, g.edist x y = ENNReal.ofReal r ∧
      g.aiH γ y = g.aiH γ x + r := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcomm (p q : M) : g.edist p q = g.edist q p := Manifold.riemannianEDist_comm
  let K : Set M := {y | g.edist x y ≤ ENNReal.ofReal r}
  have hK : Qm K := g.aEl hcomplete x r
  have hxK : x ∈ K := by
    simp only [K, mem_ofPred_eq, edist, Manifold.riemannianEDist_self]
    exact zero_le
  obtain ⟨y, hyK, sVh⟩ := hK.exists_isMaxOn ⟨x, hxK⟩
    (g.gnL hγ).continuousOn
  have bOo : (g.edist x y).toReal ≤ r := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hyK
    simpa only [ENNReal.toReal_ofReal hr.le] using h
  have j4 : g.aiH γ y ≤ g.aiH γ x + r := by
    have hlip := (abs_le.mp (g.gnM hγ x y)).1
    linarith
  have jG : g.aiH γ x + r ≤ g.aiH γ y := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    have hlim : ∀ᶠ t : ℝ in atTop,
        g.aiH γ x - ε / 2 < g.aQY γ t x :=
      (tendsto_order.mp (g.ckk hγ x)).1 _ (by linarith)
    obtain ⟨t, bOp, aeY4⟩ :=
      (hlim.and (eventually_gt_atTop (r + (g.edist (γ 0) x).toReal))).exists
    have ht : 0 < t := by linarith [ENNReal.toReal_nonneg (a := g.edist (γ 0) x)]
    have acH : r < (g.edist x (γ t)).toReal := by
      have htri := g.toReal_edist_triangle (γ 0) x (γ t)
      rw [hγ, zero_sub, abs_neg, abs_of_pos ht, ENNReal.toReal_ofReal ht.le] at htri
      linarith
    obtain ⟨z, hz, _, sVi⟩ := g.g93
      x (γ t) (g.edist_ne_top x (γ t)) hr (by linarith : 0 < ε / 2) acH
    have hzK : z ∈ K := hz.le
    have dkw : g.aiH γ z ≤ g.aiH γ y := sVh hzK
    have sVj := g.kNC hγ ht.le z
    rw [hcomm z (γ t), hcomm x (γ t)] at sVi
    dsimp [aQY] at bOp sVj
    linarith
  have heq := le_antisymm j4 jG
  refine ⟨y, ?_, heq⟩
  have b4M : (g.edist x y).toReal = r := by
    have hlip := (abs_le.mp (g.gnM hγ x y)).1
    rw [heq] at hlip
    linarith
  rw [← ENNReal.ofReal_toReal (g.edist_ne_top x y), b4M]
end PoincareMT.RiemannianMetric
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Bundle
namespace PoincareMT
universe u
namespace RiemannianMetric
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def aJ6 (D : aO g) (f : M → ℝ) : Prop :=
  ∀ x, g.inner x (D.gradient f x) (D.gradient f x) = 1
def aIC (D : aO g) (f : M → ℝ) : Prop :=
  ∀ x u v, D.k8 f x u v = 0
theorem sWj
    {D : aO g} {f : M → ℝ}
    (hunit : aJ6 D f) (x : M) : D.gradient f x ≠ 0 := by
  intro hzero
  unfold aJ6 at hunit
  have nXH := hunit x
  rw [hzero] at nXH
  simp at nXH
theorem awM
    {D : aO g} {f : M → ℝ}
  (hunit : aJ6 D f) (x : M) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 := by
  intro hzero
  have oR : D.gradient f x = 0 := by
    rw [D.c7j]
    exact (g.dw2 f x).2 hzero
  exact sWj hunit x oR
theorem fEU
    {D : aO g} {f : M → ℝ}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hzero : aIC D f) (x : M)
    (u : Qc (𝓡 n) x) :
    D.connection (D.gradient f) x u = 0 := by
  apply (g.akx x).injective
  ext v
  rw [map_zero]
  rw [← D.aHf (hf x) u v]
  exact hzero x u v
end RiemannianMetric
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.gnQ
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem nXz (U : Opens M) (hUc : IsPreconnected (U : Set M))
    {f k : M → ℝ} (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hk : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ k U)
    (hd : ∀ x ∈ U, mvfderiv (𝓡 n) f x = mvfderiv (𝓡 n) k x)
    {p : M} (hp : p ∈ U) (he : f p = k p) : EqOn f k U := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hUc
  have hs : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x : U => f x - k x) := by
    intro x
    exact contMDiffAt_subtype_iff.mpr
      ((hf.contMDiffAt (U.isOpen.mem_nhds x.property)).sub
        (hk.contMDiffAt (U.isOpen.mem_nhds x.property)))
  have hz (x : U) (v : Qc (𝓡 n) x) :
      mvfderiv (𝓡 n) (fun x : U => f x - k x) x v = 0 := by
    have hf' := (hf.contMDiffAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp)
    have hk' := (hk.contMDiffAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp)
    change mvfderiv (𝓡 n) ((f - k) ∘ (Subtype.val : U → M)) x v = 0
    rw [mvfderiv_comp_apply x (hf'.sub hk')
      ((contMDiff_subtype_val (I := 𝓡 n) (n := ∞)).mdifferentiable (by simp) x) v,
      mvfderiv_sub hf' hk', hd x x.property, sub_self, zero_apply]
  intro x hx
  have h := Poincare.Manifold.nMd
    (hs.mdifferentiable (by simp)) hz (⟨x, hx⟩ : U) ⟨p, hp⟩
  change f x - k x = f p - k p at h
  rw [he, sub_self] at h
  exact sub_eq_zero.mp h
end PoincareMT.gnQ
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace PoincareMT.RiemannianMetric
variable {S : Type*} [Qb S] [Qr S] [Qx S]
  [T3Space S] [Qe (Qa ℝ (Fin 2)) S]
  [Qf (𝓡 2) ∞ S]
private theorem tf6
    (g : RiemannianMetric 2 S) {γ : ℝ → S} {s : Set ℝ}
    (hs : Qm s) (hconv : Convex ℝ s)
    (hγ : Qk 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ s)
    (p : S) (lC : MapsTo γ s (chartAt (Qa ℝ (Fin 2)) p).source) :
    g.e6 (γ '' s) = 0 := by
  let e := chartAt (Qa ℝ (Fin 2)) p
  let F := e ∘ γ
  have hF : Qp ℝ ∞ F s :=
    ((contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := p)).comp hγ lC).contDiffOn
  have hdim : dimH (F '' s) < (2 : ℝ≥0∞) := by
    calc
      dimH (F '' s) ≤ dimH s := (hF.of_le (by simp)).dimH_image_le hconv Subset.rfl
      _ ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
      _ = 1 := Real.dimH_univ
      _ < 2 := by norm_num
  have aag : volume (F '' s) = 0 := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
      Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
    have hH : Measure.hausdorffMeasure 2 (F '' s) = 0 := by
      simpa using hausdorffMeasure_of_dimH_lt (d := (2 : ℝ≥0)) (by simpa using hdim)
    simp [hH]
  have himg : e.symm '' (F '' s) = γ '' s := by
    rw [← image_comp]
    exact image_congr fun t ht => e.left_inv (lC ht)
  rw [← himg, g.cYg e.symm
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := p))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := p))
    (hs.image_of_continuousOn hF.continuousOn).measurableSet
    (by rintro _ ⟨t, ht, rfl⟩; exact e.map_source (lC ht)),
    Measure.restrict_eq_zero.mpr aag, lintegral_zero_measure]
theorem tf5
    (g : RiemannianMetric 2 S) {γ : ℝ → S} {a b : ℝ}
    (hγ : Qk 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc a b)) :
    g.e6 (γ '' Icc a b) = 0 := by
  classical
  have hlocal (t : Icc a b) : ∃ r > 0,
      g.e6 (γ '' (Icc a b ∩ Metric.ball (t : ℝ) r)) = 0 := by
    let e := chartAt (Qa ℝ (Fin 2)) (γ t)
    have hn : γ ⁻¹' e.source ∈ 𝓝[Icc a b] (t : ℝ) :=
      (hγ.continuousOn t t.property).preimage_mem_nhdsWithin
        (e.open_source.mem_nhds (mem_chart_source _ _))
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hn
    refine ⟨r / 2, half_pos hr, ?_⟩
    apply measure_mono_null (image_mono (inter_subset_inter_right _
      Metric.ball_subset_closedBall))
    apply g.tf6
      (isCompact_Icc.inter_right Metric.isClosed_closedBall)
      ((convex_Icc a b).inter (convex_closedBall (t : ℝ) (r / 2)))
      (hγ.mono inter_subset_left) (γ t)
    intro x hx
    apply hsub
    exact ⟨lt_of_le_of_lt hx.2 (half_lt_self hr), hx.1⟩
  choose r hr hzero using hlocal
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc a b => Metric.ball (t : ℝ) (r t)) (fun _ => Metric.isOpen_ball)
    (by intro t ht; exact mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hr ⟨t, ht⟩)⟩)
  apply measure_mono_null (t := ⋃ t ∈ T, γ '' (Icc a b ∩ Metric.ball (t : ℝ) (r t)))
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, htu⟩ := mem_iUnion₂.mp (hT ht)
    exact mem_iUnion₂.mpr ⟨u, hu, ⟨t, ⟨ht, htu⟩, rfl⟩⟩
  · exact (measure_biUnion_null_iff T.countable_toSet).mpr fun t _ => hzero t
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {k : ℕ}
lemma joF (D : aO g)
    {T : r6 n M k} (hT : vX T)
    (hDT : vX (D.j7 T)) (c : ℝ) :
    D.agS (fun x v => c * T x v) =
      fun x v => c * D.agS T x v := by
  funext x v
  simp only [agS, aaC,
    D.d41 hT, D.d41 hDT,
    ← Finset.mul_sum]
lemma hOk (D : aO g)
    {S T : r6 n M k}
    (hS : vX S) (hT : vX T)
    (hDS : vX (D.j7 S))
    (hDT : vX (D.j7 T)) :
    D.agS (fun x v => S x v + T x v) =
      fun x v => D.agS S x v + D.agS T x v := by
  funext x v
  simp only [agS, aaC,
    D.crw hS hT, D.crw hDS hDT,
    Finset.sum_add_distrib]
lemma tAQ (D : aO g)
    {S T : r6 n M k}
    (hS : vX S) (hT : vX T)
    (hDS : vX (D.j7 S))
    (hDT : vX (D.j7 T)) :
    D.agS (fun x v => S x v - T x v) =
      fun x v => D.agS S x v - D.agS T x v := by
  funext x v
  simp only [agS, aaC,
    D.cYN hS hT, D.cYN hDS hDT,
    Finset.sum_sub_distrib]
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma cPG
    (D : aO g) (hD : D.adt)
    (x : M) (u v w : Qc (𝓡 n) x) :
    D.j7 D.v9 x ![u, v, w] =
      D.j7 D.v9 x ![u, w, v] := by
  have hsymm (y : M) (a b : Qc (𝓡 n) y) :
      D.e4 y a b = D.e4 y b a :=
    (hD.2.2.2.1 y a b a b).2.2.2
  simp only [j7, v9, Fin.sum_univ_two]
  simp [hsymm, add_comm]
lemma tzB
    (D : aO g) (hD : D.adt)
    (x : M) (u v : Qc (𝓡 n) x) :
    D.agS D.v9 x ![u, v] =
      D.agS D.v9 x ![v, u] := by
  unfold agS
  apply Finset.sum_congr rfl
  intro i _
  simpa only [aaC, Matrix.Fin.cons_vecCons] using
    D.tzC (D.j7 D.v9)
      (D.cPG hD) x
      (g.orthonormalBasis x i) (g.orthonormalBasis x i) u v
end PoincareMT.aO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qb X]
structure GeneralizedFlowCarrierConclusion (A : apE n X) where
  oZ : a83
  e9 : ald n X A.time A.interval
  slices : ∀ t, aFQ e9 t
  cga : ∀ b, auf e9
    (oZ.interval (A.box b).interval) (A.box b).wA
  ic6 : ∀ b p, (cga b).tol9 p = (A.box b).tol9 p
  ic5 : ∀ b, Je (gI n) (gI n) ∞
    (cga b).tol9
  dnp : ∀ b, aPa (cga b)
  jZf : ∀ b (t : (oZ.interval (A.box b).interval).Point) x v w,
    ((dnp b).metric t.val).inner x v w = (A.box b).metric (t.val, x) v w
  dV4 : ∀ b t, t ∈ (A.box b).interval.domain →
    (A.box b).wA → (slices t).Point
  mnH : ∀ b t ht x,
    (dV4 b t ht x).val = (A.box b).tol9 (⟨t, ht⟩, x)
  j4w : ∀ b t ht,
    Je (𝓡 n) (𝓡 n) ∞ (dV4 b t ht)
  mnI : ∀ b t ht x v w,
    (slices t).abN.inner (dV4 b t ht x)
      (mfderiv (𝓡 n) (𝓡 n) (dV4 b t ht) x v)
      (mfderiv (𝓡 n) (𝓡 n) (dV4 b t ht) x w) = (A.box b).metric (t, x) v w
  jZc : ∀ L : cCK A, ∀ t,
    Nonempty (fo5 e9 t (slices t) (L.slice t))
  mnJ : ∀ (U : ∀ p : e9.Point, e9.Horizontal p)
    (O : Set e9.Point), IsOpen O →
    Qk (gI n)
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : e9.Point ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := e9.Horizontal) p (U p)) O →
    ∀ p ∈ O, mfderiv (gI n) 𝓘(ℝ) e9.rW p
      (VectorField.mlieBracket (gI n)
        (show ∀ q : e9.Point, TangentSpace (gI n) q from e9.ajt)
        (fun q : e9.Point ↦ (U q).val) p) = 0
  compatible : dGw.{u, u} e9 oZ
  fNs : dGw.{u, 0} e9 oZ
structure aYX {n : ℕ} {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : ℝ → RiemannianMetric n M) (I : mO) where
  oZ : a83
  e9 : ald n (I.domain × M) (fun p ↦ p.1.val) I
  slices : ∀ t, aFQ e9 t
  aLW : Diffeomorph (gI n) (gI n)
    ((oZ.interval I).Point × M) e9.Point ∞
  c0K : ∀ p, aLW p = p
  mfa : ∀ p,
    mfderiv (gI n) (gI n) aLW p
      ((oZ.interval I).apD p.1, 0) =
      e9.ajt (aLW p)
  amx : auf e9 (oZ.interval I) M
  bIM : ∀ p, amx.tol9 p = p
  aGg : aPa amx
  dQ4 : aGg.metric = g
  ag2 : ∀ t : I.domain,
    Diffeomorph (𝓡 n) (𝓡 n) M (slices t.val).Point ∞
  b1d : ∀ t x, (ag2 t x).val = (t, x)
  dBx : ∀ t x v w,
    (slices t.val).abN.inner (ag2 t x)
      (mfderiv (𝓡 n) (𝓡 n) (ag2 t) x v)
      (mfderiv (𝓡 n) (𝓡 n) (ag2 t) x w) = (g t.val).inner x v w
  compatible : dGw.{u, u} e9 oZ
  fNs : dGw.{u, 0} e9 oZ
structure dQ5 (n : ℕ) : Prop where
  realize : ∀ (X : Type u) [Qb X] [T2Space X] [SecondCountableTopology X]
    (A : apE n X), Nonempty (GeneralizedFlowCarrierConclusion A)
  dno : ∀ (M : Type u) [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M] [Nonempty M]
    (g : ℝ → RiemannianMetric n M) (I : mO),
    RiemannianMetric.ahF g I.domain →
      Nonempty (aYX g I)
end PoincareMT
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
open Set
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qb X]
  {time : X → ℝ} {I : mO}
abbrev aYg (b : byX n X time I) :=
  (apO b.interval).Point × b.wA
theorem zp5 (b : byX n X time I) : Nonempty (aYg b) := by
  obtain ⟨t, ht⟩ := b.interval.nontrivial.nonempty
  obtain ⟨x, hx⟩ := b.wA_nonempty
  exact ⟨(⟨t, ht⟩, ⟨x, hx⟩)⟩
noncomputable def arN (b : byX n X time I) :
    Qg (aYg b) X := by
  letI := zp5 b
  exact b.cTR.toOpenPartialHomeomorph b.tol9
theorem mnR (b : byX n X time I) :
    (arN b).source = univ := rfl
theorem zp6 (b : byX n X time I) :
    (arN b).target = range b.tol9 := by
  simp [arN]
theorem f2o (b : byX n X time I) (p : aYg b) :
    (arN b).symm (b.tol9 p) = p :=
  (arN b).left_inv (mem_univ p)
theorem drM (b : byX n X time I)
    {p : X} (hp : p ∈ (arN b).target) :
    b.tol9 ((arN b).symm p) = p :=
  (arN b).right_inv hp
theorem eXZ (b : byX n X time I)
    {p : X} (hp : p ∈ (arN b).target) :
    ((arN b).symm p).1.val = time p := by
  rw [← b.edC, drM b hp]
theorem j4F (b c : byX n X time I)
    (p : aYg b) {y : Qa ℝ (Fin n)}
    (T : eWo b c p.1.val p.2.val y) :
    ∀ᶠ q in 𝓝 p,
      ((arN c).symm (b.tol9 q)).1.val = q.1.val ∧
      ((arN c).symm (b.tol9 q)).2.val = T.a9n q.2.val := by
  obtain ⟨U, hU, hTU⟩ := T.c0Q
  have htU : p.1.val ∈ U := by
    have ht := T.agF
    rw [hTU] at ht
    exact ht.2
  filter_upwards [
    (hU.preimage (continuous_subtype_val.comp continuous_fst)).mem_nhds htU,
    (T.a9n.open_source.preimage
      (continuous_subtype_val.comp continuous_snd)).mem_nhds T.source_mem] with q hqt hqx
  have ht : q.1.val ∈ T.interval.domain := by
    rw [hTU]
    exact ⟨b.adn q.1.property, hqt⟩
  have heq := T.iBM q.1.val ht q.2.val hqx
  change b.tol9 q = c.tol9
    (⟨q.1.val, T.adn_right ht⟩,
      ⟨T.a9n q.2.val, T.cKm (T.a9n.map_source hqx)⟩)
    at heq
  rw [heq, f2o]
  exact ⟨rfl, rfl⟩
theorem j4E (A : apE n X) (b c : A.alS)
    (p : aYg (A.box b))
    (hp : (A.box b).tol9 p ∈ (arN (A.box c)).target) :
    Nonempty (eWo (A.box b) (A.box c) p.1.val p.2.val
      ((arN (A.box c)).symm ((A.box b).tol9 p)).2.val) := by
  let q := (arN (A.box c)).symm ((A.box b).tol9 p)
  have ht : q.1.val = p.1.val :=
    (eXZ (A.box c) hp).trans ((A.box b).edC p)
  have hc : p.1.val ∈ (A.box c).interval.domain := ht ▸ q.1.property
  apply A.transitions b c p.1.val p.1.property hc p.2 q.2
  have hq : (⟨p.1.val, hc⟩, q.2) = q := by
    apply Prod.ext
    · exact Subtype.ext ht.symm
    · rfl
  rw [hq]
  exact (drM (A.box c) hp).symm
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Bundle
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qb X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {D : ayA K}
  {C : Type*} [Qb C] [Qe (Qa ℝ (Fin n)) C]
  [Qf (𝓡 n) ∞ C]
theorem zpM (D : ayA K) :
    Ql ((𝓡∂ 1).prod ((𝓡 n).prod (𝓡 n)))
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun q : D.Point × TangentBundle (𝓡 n) C ↦
        TotalSpace.mk' (ahC n)
          (E := (Qc (gI n) : D.Point × C → Type _))
          (q.1, q.2.proj) (0, q.2.2)) := by
  have ht : Ql ((𝓡∂ 1).prod ((𝓡 n).prod (𝓡 n)))
      ((𝓡∂ 1).prod 𝓘(ℝ, Qa ℝ (Fin 1))) ∞
      (fun q : D.Point × TangentBundle (𝓡 n) C ↦
        TotalSpace.mk' (Qa ℝ (Fin 1))
          (E := (Qc (𝓡∂ 1) : D.Point → Type _)) q.1 0) :=
    (contMDiff_zeroSection ℝ (Qc (𝓡∂ 1) : D.Point → Type _)).comp contMDiff_fst
  exact contMDiff_equivTangentBundleProd_symm.comp (ht.prodMk contMDiff_snd)
noncomputable def zpN (e : auf F D C)
    (q : D.Point × TangentBundle (𝓡 n) C) :
    TotalSpace (Qa ℝ (Fin n)) F.Horizontal :=
  ⟨e.tol9 (q.1, q.2.proj), cce e q.1 q.2.proj q.2.2⟩
theorem qk5 (e : auf F D C) :
    Ql ((𝓡∂ 1).prod ((𝓡 n).prod (𝓡 n)))
      ((gI n).prod (𝓡 n)) ∞ (zpN e) := by
  let := F.chartedSpace
  let := F.isManifold
  let := F.gNb
  let := F.gNc
  let := F.gNd
  let := F.gNe
  have hpush := (e.smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp
    (zpM (C := C) D)
  have r8 := F.b5W.comp hpush
  apply r8.congr
  intro q
  apply TotalSpace.ext
  · rfl
  · apply heq_of_eq
    exact (F.bIL _ (cce e q.1 q.2.proj q.2.2)).symm
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {E : Type*} [Qd E] [Qh ℝ E]
  {H : Type*} [Qb H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [Qb M] [Qe H M]
  {F : Type*} [Qd F] [Qh ℝ F]
  {H' : Type*} [Qb H'] {J' : ModelWithCorners ℝ F H'}
  {N : Type*} [Qb N] [Qe H' N]
theorem qk6 (I : mO)
    {f : (apO I).Point × M → N} {g : ℝ × M → N}
    (hf : Ql ((𝓡∂ 1).prod J) J' ∞ f)
    (hg : ∀ (t : (apO I).Point) (x : M), g (t.val, x) = f (t, x)) :
    Qk (𝓘(ℝ).prod J) J' ∞ g (I.domain ×ˢ univ) := by
  let := aAo I
  intro p hp
  let D := deQ I ⟨p.1, hp.1⟩
  let : Fact (D.left < D.right) := ⟨D.lt⟩
  let U : Set (ℝ × M) := D.window ×ˢ univ
  let S : Set (ℝ × M) := (I.domain ×ˢ univ) ∩ U
  have hpU : p ∈ U := ⟨gNj I ⟨p.1, hp.1⟩, mem_univ _⟩
  have hU : U ∈ 𝓝 p := (D.gNi.prod isOpen_univ).mem_nhds hpU
  apply (contMDiffWithinAt_inter hU).mp
  have hinc : Ql (𝓡∂ 1) (𝓡∂ 1) ∞ D.toSegment.symm := by
    apply (zqc I).mpr
    exact contMDiff_subtypeVal_Icc
  have b7h : p.1 ∈ Icc D.left D.right := D.bwm ⟨hpU.1, hp.1⟩
  have r8 : ContMDiffWithinAt (𝓘(ℝ).prod J) (𝓡∂ 1) ∞
      (fun q : ℝ × M ↦ projIcc D.left D.right D.lt.le q.1) S p := by
    apply (contMDiffOn_projIcc p.1 b7h).comp p contMDiffWithinAt_fst
    intro q hq
    exact D.bwm ⟨hq.2.1, hq.1.1⟩
  have hs := (hf.comp (hinc.prodMap contMDiff_id)).contMDiffAt.comp_contMDiffWithinAt p
    (r8.prodMk contMDiffWithinAt_snd)
  apply hs.congr_of_mem _ ⟨hp, hpU⟩
  intro q hq
  change g q = f (D.toSegment.symm (projIcc D.left D.right D.lt.le q.1), q.2)
  rw [hg ⟨q.1, hq.1.1⟩ q.2]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    exact (congrArg Subtype.val
      (projIcc_of_mem D.lt.le (D.bwm ⟨hq.2.1, hq.1.1⟩))).symm
  · rfl
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
theorem zqo (K L : mO) (h : L.domain ⊆ K.domain) :
    range (aGP (apO L) (apO K) h) =
      {t : (apO K).Point | t.val ∈ L.domain} := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    exact s.property
  · intro ht
    exact ⟨⟨t.val, ht⟩, Subtype.ext rfl⟩
theorem zqp (K L : mO)
    (h : L.domain ⊆ K.domain) (ho : IsOpen {t : K.domain | t.val ∈ L.domain}) :
    IsOpenEmbedding (aGP (apO L) (apO K) h) :=
  ⟨mnO dV5 K L h, (zqo K L h).symm ▸ ho⟩
noncomputable def gNl (K L : mO)
    (h : L.domain ⊆ K.domain) (ho : IsOpen {t : K.domain | t.val ∈ L.domain}) :
    Qg (apO L).Point (apO K).Point := by
  letI : Nonempty (apO L).Point := L.nontrivial.nonempty.to_subtype
  exact (zqp K L h ho).toOpenPartialHomeomorph
    (aGP (apO L) (apO K) h)
theorem qlt (K L : mO)
    (h : L.domain ⊆ K.domain) (ho : IsOpen {t : K.domain | t.val ∈ L.domain}) :
    Qk (𝓡∂ 1) (𝓡∂ 1) ∞ (gNl K L h ho).symm
      (gNl K L h ho).target := by
  let := aAo K
  let := aAo L
  let e := gNl K L h ho
  intro t ht
  apply ContMDiffAt.contMDiffWithinAt
  apply (mnS L).mpr
  apply ((apO K).aBh t).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds ht] with s hs
  exact congrArg Subtype.val (e.right_inv hs)
theorem qkV (K L : mO)
    (h : L.domain ⊆ K.domain) (ho : IsOpen {t : K.domain | t.val ∈ L.domain}) :
    Je (𝓡∂ 1) (𝓡∂ 1) ∞
      (aGP (apO L) (apO K) h) := by
  let := aAo K
  let := aAo L
  intro t
  let e := gNl K L h ho
  exact ⟨{
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := (gNg L K h).contMDiffOn
    contMDiffOn_invFun := qlt K L h ho
  }, mem_univ t, fun _ _ ↦ rfl⟩
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
noncomputable def j4M (g : ℝ → RiemannianMetric n M) (I : mO)
    (hg : RiemannianMetric.ahF g I.domain) (p : M) :
    byX n (I.domain × M) (fun q ↦ q.1.val) I where
  interval := I
  wA := byu p
  wA_nonempty := ⟨chartAt (Qa ℝ (Fin n)) p p, mem_chart_target _ p⟩
  c0Q := ⟨univ, isOpen_univ, by simp⟩
  tol9 q := (q.1, aQI p q.2)
  cTR := Topology.IsOpenEmbedding.id.prodMap (mbd p)
  edC := fun _ ↦ rfl
  metric := bTp g p
  dDa := dCs g I.domain hg p
  iBS := fun t _ x _ v w ↦ jFE g p t x v w
  gKG := fun t _ x hx v hv ↦ p1N g p t x hx v hv
noncomputable def zqO (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain)
    (p q : M) (t : ℝ) (ht : t ∈ I.domain)
    (x : byu (n := n) p) (y : byu (n := n) q)
    (hxy : aQI p x = aQI q y) :
    eWo (j4M g I hg p) (j4M g I hg q) t x.val y.val where
  interval := I
  c0Q := ⟨univ, isOpen_univ, by simp⟩
  adn_left := Subset.rfl
  adn_right := Subset.rfl
  agF := ht
  a9n := cij p q
  ayI := inter_subset_left
  cKm := inter_subset_left
  source_mem := by
    refine ⟨x.property, ?_⟩
    change aQI p x ∈ (chartAt (Qa ℝ (Fin n)) q).source
    rw [hxy]
    exact (chartAt (Qa ℝ (Fin n)) q).map_target y.property
  iBL := by
    change chartAt (Qa ℝ (Fin n)) q (aQI p x) = y.val
    rw [hxy]
    exact (chartAt (Qa ℝ (Fin n)) q).right_inv y.property
  smooth := mnX p q
  bru := zqP p q
  iBM := by
    intro s hs z hz
    apply Prod.ext
    · rfl
    · exact (mnY p q z hz).symm
  ahN := fun s _ z hz v w ↦ zqQ g p q s z hz v w
noncomputable def bDF [Nonempty M] (g : ℝ → RiemannianMetric n M)
    (I : mO) (hg : RiemannianMetric.ahF g I.domain) :
    apE n (I.domain × M) where
  time q := q.1.val
  interval := I
  cf8 := continuous_subtype_val.comp continuous_fst
  ct9 := by
    ext t
    constructor
    · rintro ⟨p, rfl⟩
      exact p.1.property
    · intro ht
      exact ⟨(⟨t, ht⟩, Classical.choice ‹Nonempty M›), rfl⟩
  alS := M
  box := j4M g I hg
  bIK := by
    intro p
    refine ⟨p.2, (p.1, ⟨chartAt (Qa ℝ (Fin n)) p.2 p.2,
      mem_chart_target _ p.2⟩), ?_⟩
    apply Prod.ext
    · rfl
    · exact (chartAt (Qa ℝ (Fin n)) p.2).left_inv (mem_chart_source _ p.2)
  transitions := by
    intro p q t ht _ x y hxy
    exact ⟨zqO g I hg p q t ht x y (congrArg Prod.snd hxy)⟩
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qb X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
noncomputable def j4J (S : a83)
    (K L : mO) (h : L.domain ⊆ K.domain)
    (γ : bwn F (S.interval K)) : bwn F (S.interval L) where
  adn := fun _ ht ↦ γ.adn (h ht)
  curve := γ.curve ∘ aGP (S.interval L) (S.interval K) h
  smooth := γ.smooth.comp (S.aBh L K h)
  asE := fun t ↦ γ.asE
    (aGP (S.interval L) (S.interval K) h t)
  a5B := by
    intro t
    have hc := mfderiv_comp_apply t
      ((γ.smooth _).mdifferentiableAt (by simp))
      ((S.aBh L K h t).mdifferentiableAt (by simp))
      ((S.interval L).apD t)
    rw [S.jZe, γ.a5B] at hc
    exact hc
noncomputable def ma6 {K : mO} {D : ayA K}
    {C : Type*} [Qb C] (e : a7V F D C) (x : C) :
    bwn F D where
  adn := e.adn
  curve := fun t ↦ e.tol9 (t, x)
  smooth := e.bAu x
  asE := fun t ↦ e.asE (t, x)
  a5B := fun t ↦ e.bqJ t x
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
  {F : ald n X time I}
namespace bQs
variable {U W : Set F.Point}
noncomputable def qmV (B : bQs F U) (h : U = W)
    (D : aO B.abN) :
    aO (B.transport h).abN := by
  subst W
  exact D
noncomputable def moB (B : bQs F U)
    (D : aO B.abN) (V : as6 F)
    (x : B.Point) (v : ahC n) : ahC n :=
  (B.aoE x
    (D.connection (fun y ↦ (B.aoE y).symm (V y.val)) x
      ((B.aoE x).symm (F.aou x.val v)))).val
theorem ztz (B : bQs F U) (h : U = W)
    (D : aO B.abN) (V : as6 F)
    (x : B.Point) (v : ahC n) :
    (B.transport h).moB (B.qmV h D) V
      (B.identification h x) v = B.moB D V x v := by
  subst W
  rfl
end bQs
variable {S : ∀ t : ℝ, aFQ F t}
theorem qmW (D : arj F S)
    (V : as6 F) (t : ℝ) (x : (S t).Point)
    (v : ahC n) :
    (aUw D V x.val (F.aou x.val v)).val =
      ((S t).aoE x
        ((D.at1 t).connection (bqK S t V) x
          (((S t).aoE x).symm (F.aou x.val v)))).val := by
  rcases x with ⟨p, hp⟩
  subst t
  rfl
theorem ztA
    (F : ald n X time I) {t : ℝ}
    (G : aFQ F t) (D : aO G.abN)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) (V : as6 F)
    (x : G.Point) (v : ahC n) :
    (fqw F G Q hQ a).moB (aol D Q hQ)
      (fun p ↦ aB1 F Q hQ a p (V p)) x v =
      (G.aoE x
        (D.connection (fun y ↦ (G.aoE y).symm (V y.val)) x
          ((G.aoE x).symm (F.aou x.val v)))).val := by
  change (aB1 F Q hQ a x.val
    (G.aoE x
      (D.connection
        (fun y ↦ (G.aoE y).symm
          ((aB1 F Q hQ a y.val).symm
            (aB1 F Q hQ a y.val (V y.val)))) x
        ((G.aoE x).symm
          ((aB1 F Q hQ a x.val).symm
            ((aLp F Q hQ a).aou x.val v)))))).val = _
  rw [fQD]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rfl
noncomputable def eul
    (D : arj F S) (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    arj (aLp F Q hQ a)
      (bMf F S Q hQ a) where
  at1 s :=
    (fqw F (S (am6 Q a s)) Q hQ a).qmV
      (f2s F Q hQ a s)
      (aol (D.at1 (am6 Q a s)) Q hQ)
theorem ztB
    (D : arj F S) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (V : as6 F) (p : F.Point) (v : ahC n) :
    (aUw (eul D Q hQ a)
      (fun q ↦ aB1 F Q hQ a q (V q)) p
      ((aLp F Q hQ a).aou p v)).val =
        (aUw D V p (F.aou p v)).val := by
  let s := afw Q a (F.rW p)
  let t := am6 Q a s
  let x : (S t).Point :=
    ⟨p, (caW Q hQ a (F.rW p)).symm⟩
  let B := fqw F (S t) Q hQ a
  let h := f2s F Q hQ a s
  let y : (bMf F S Q hQ a s).Point := B.identification h x
  have hy : y.val = p := bQs.qmw B h x
  have htarget := qmW (eul D Q hQ a)
    (fun q ↦ aB1 F Q hQ a q (V q)) s y v
  have aeF := bQs.ztz B h
    (aol (D.at1 t) Q hQ)
    (fun q ↦ aB1 F Q hQ a q (V q)) x v
  have jg := ztA F (S t) (D.at1 t)
    Q hQ a V x v
  have hsource := qmW D V t x v
  have hvalue := htarget.trans (aeF.trans (jg.trans hsource.symm))
  have hpoint := congrArg
    (fun q : (aLp F Q hQ a).Point ↦
      (aUw (eul D Q hQ a)
        (fun z ↦ aB1 F Q hQ a z (V z)) q
        ((aLp F Q hQ a).aou q v)).val) hy
  exact hpoint.symm.trans hvalue
theorem lw9
    (D : arj F S) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (V : as6 F) (p : F.Point) (v : F.Horizontal p) :
    aUw (eul D Q hQ a)
      (fun q ↦ aB1 F Q hQ a q (V q)) p
      (aB1 F Q hQ a p v) =
        aB1 F Q hQ a p (aUw D V p v) := by
  apply Subtype.ext
  have h := ztB D Q hQ a V p v.val
  rw [fQD, F.bIL] at h
  exact h
end PoincareMT.aNR
end
section
open Set Metric
open scoped Topology unitInterval ContinuousMap
universe u
namespace Poincare.Topology
noncomputable section
open _root_.Topology.RelCWComplex
theorem adGF
    {X : Type u} [Qb X] [T2Space X] {C : Set X}
    [_root_.Topology.CWComplex C] (hC : C.Nonempty) : Nonempty (cell C 0) := by
  classical
  have dOq : ∃ n : Nat, Nonempty (cell C n) := by
    obtain ⟨x, hx⟩ := hC
    rw [← _root_.Topology.CWComplex.iUnion_openCell_eq_complex (C := C)] at hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    obtain ⟨j, _⟩ := mem_iUnion.mp hn
    exact ⟨n, ⟨j⟩⟩
  by_cases hzero : Nat.find dOq = 0
  · simpa only [hzero] using Nat.find_spec dOq
  · obtain ⟨j⟩ := Nat.find_spec dOq
    obtain ⟨x, hx⟩ := nonempty_cellFrontier hzero j
    obtain ⟨m, hm, j', _⟩ := _root_.Topology.CWComplex.mem_skeletonLT_iff.mp
      (cellFrontier_subset_skeletonLT (Nat.find dOq) j hx)
    have hlt : m < Nat.find dOq := by exact_mod_cast hm
    exact False.elim (Nat.find_min dOq hlt ⟨j'⟩)
theorem zYe
    {X : Type u} [Qb X] [T2Space X]
    {C : Set X} [_root_.Topology.CWComplex C] [Qy C]
    (hdim : (skeletonLT C ((3 : ℕ∞) + 1) : Set X) = C)
    (eAO : ∀ x : C, Subsingleton (HomotopyGroup.Pi 1 C x))
    (efp : ∀ x : C, Subsingleton (HomotopyGroup.Pi 2 C x))
    (eC : ∀ x : C, HomotopyGroup.Pi 3 C x ≃* Multiplicative Int)
    (eS : ∀ s : sphere (0 : Qa Real (Fin 4)) 1,
      HomotopyGroup.Pi 3 (sphere (0 : Qa Real (Fin 4)) 1) s ≃*
        Multiplicative Int) :
    Nonempty (C ≃ₕ sphere (0 : Qa Real (Fin 4)) 1) := by
  obtain ⟨j0⟩ := adGF (C := C)
    (Set.nonempty_coe_sort.mp (inferInstance : Nonempty C))
  let x0 : C := ⟨map 0 j0 0,
    (skeletonLT C 3).subset_complex (skeletonLT_mono (by norm_num)
      (closedCell_subset_skeletonLT 0 j0 ⟨0, by simp, rfl⟩))⟩
  obtain ⟨q, hq, aiS⟩ := eyu 2
  obtain ⟨f, hbase, hbij⟩ := adGG
    2 q hq aiS x0 (eS _) (eC x0)
  exact adGH
    hdim eAO efp x0 j0 rfl q hq aiS f hbase hbij
end
end Poincare.Topology
end
section
set_option autoImplicit true
section
noncomputable section
open scoped unitInterval
open Topology
variable {X : Type*} [Qb X]
namespace Poincare.Topology.a5M
variable {x₀ x : X}
theorem isCoveringMap [Qu X] [Qy X]
    [byC X] (x₀ : X) :
    IsCoveringMap (proj (x₀ := x₀)) := by
  intro x
  obtain ⟨U, blW, hxU, gg4, fz0⟩ :=
    kyL x
  let S := sheet (x₀ := x₀) U hxU
  have _ne_ι : Nonempty (Path.Homotopic.Quotient x₀ x) :=
    ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)⟩
  have _ne_fun : Nonempty (X → Poincare.Topology.a5M x₀) :=
    ⟨fun _ ↦ aZm x₀ (aqH.bBE (PathConnectedSpace.somePath x₀ x₀))⟩
  have adyT : ∀ q : Path.Homotopic.Quotient x₀ x, ∀ {W : Set X}, W ⊆ U →
      (IsOpen W ↔ IsOpen (proj (x₀ := x₀) ⁻¹' W ∩ S q)) := by
    intro q W hWU
    refine ⟨fun hW ↦ (hW.preimage (continuous_proj x₀)).inter (nuj U blW hxU q),
      fun adyU ↦ ?_⟩
    have h := isOpenMap_proj x₀ _ adyU
    rwa [Set.image_preimage_inter,
      Set.inter_eq_left.mpr (hWU.trans (rX8 gg4 hxU q))] at h
  refine ((IsEvenlyCovered.of_trivialization (t :=
    IsOpen.trivializationDiscrete (f := proj (x₀ := x₀))
      S U blW adyT (adyR fz0 hxU)
      (rX8 gg4 hxU) (adyP fz0 hxU)
      (adyQ gg4 hxU))
    ?_).to_isEvenlyCovered_preimage)
  rw [IsOpen.trivializationDiscrete_baseSet]
  exact hxU
instance discreteTopology_fiber [Qu X] [Qy X]
    [byC X] (x₀ x : X) :
    DiscreteTopology (proj (x₀ := x₀) ⁻¹' {x}) :=
  (isCoveringMap x₀ x).discreteTopology_fiber
theorem rYd (α : aqH x₀) :
    Joined (aZm x₀ (aqH.bBE (Path.refl x₀))) (aZm x₀ α) :=
  ⟨{  toFun t := aZm x₀ (aqH.bBE (Path.cNl α.toPath t))
      continuous_toFun :=
        (rX5 x₀).comp <| by
          apply Continuous.subtype_mk
          exact ContinuousMap.continuous_of_continuous_uncurry _
            (Path.rXD α.toPath)
      source' := by
        rw [Path.ntT, kyM]
        simp only [nuf]
        apply a5M.ext α.2
        apply Path.Homotopic.hpath_hext
        intro t
        rfl
      target' := by
        rw [Path.ntU, nuf]
        simp only [nuf]
        apply a5M.ext rfl
        apply Path.Homotopic.hpath_hext
        intro t
        rfl }⟩
instance pathConnectedSpace (x₀ : X) :
    Qy (Poincare.Topology.a5M x₀) := by
  refine ⟨⟨aZm x₀ (aqH.bBE (Path.refl x₀))⟩, fun z₁ z₂ ↦ ?_⟩
  obtain ⟨α₁, rfl⟩ := g1X x₀ z₁
  obtain ⟨α₂, rfl⟩ := g1X x₀ z₂
  exact (rYd α₁).symm.trans (rYd α₂)
private theorem adyV {α : aqH x₀} {y : X}
    (γ : Path (aqH.endpoint α) y) :
    aZm x₀ (aqH.append α (Path.cNl γ 0)) = aZm x₀ α := by
  have adyW :
      Path.Homotopic
        ((α.toPath.trans (Path.cNl γ 0)).cast rfl
          (by simp))
        α.toPath := by
    rw [Path.ntT]
    simpa using! Path.Homotopic.trans_refl α.toPath
  have adyX : aqH.endpoint (aqH.append α (Path.cNl γ 0)) =
      aqH.endpoint α := by
    rw [aqH.kyD]
    simp
  exact nui (x₀ := x₀) adyX adyW
private theorem adyY {α : aqH x₀} {y : X}
    (γ : Path (aqH.endpoint α) y) :
    aZm x₀ (aqH.append α (Path.cNl γ 1)) =
      aZm x₀ (aqH.append α γ) := by
  rw [Path.ntU]
  apply congrArg (aZm x₀)
  apply aqH.ext
  intro t
  change (α.toPath.trans (γ.cast _ _)) t = (α.toPath.trans γ) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> simp only [Path.cast_coe]
theorem adyZ
    [Qu X] [Qy X]
    [byC X] {α : aqH x₀} {y : X}
    (γ : Path (aqH.endpoint α) y) : (isCoveringMap x₀).liftPath γ (aZm x₀ α)
      (by simp) 1 =
      aZm x₀ (aqH.append α γ) := by
  let Γ : C(I, Poincare.Topology.a5M x₀) := by
    refine ⟨fun t ↦ aZm x₀ (aqH.append α (Path.cNl γ t)),
      ?_⟩
    exact (rX5 x₀).comp
      (aqH.rXC α γ)
  have ady0 : proj (x₀ := x₀) ∘ Γ = γ := by
    ext t
    rw [Function.comp_apply, show Γ t =
      aZm x₀ (aqH.append α (Path.cNl γ t)) from rfl,
      d1h, aqH.kyD]
  have ady1 : Γ 0 = aZm x₀ α :=
    adyV γ
  have ady2 :
      Γ = (isCoveringMap x₀).liftPath γ (aZm x₀ α)
        (by simp) :=
    ((isCoveringMap x₀).eq_liftPath_iff' (γ := γ)
      (e := aZm x₀ α)
      (γ_0 := by simp) (Γ := Γ)).2
      ⟨ady0, ady1⟩
  rw [← ady2]
  change aZm x₀ (aqH.append α (Path.cNl γ 1)) =
    aZm x₀ (aqH.append α γ)
  exact adyY γ
private theorem ady3 {α : aqH x₀}
    (γ : Path (aqH.endpoint α) (aqH.endpoint α))
    (h_end : aZm x₀ (aqH.append α γ) = aZm x₀ α) :
    (Path.Homotopic.Quotient.mk γ : Path.Homotopic.Quotient
        (aqH.endpoint α) (aqH.endpoint α)) =
      Path.Homotopic.Quotient.refl (aqH.endpoint α) := by
  apply Quotient.sound
  apply Path.Homotopic.rXX (e := α.toPath)
  have h := toPath_homotopic_of_ofBasedPath_eq h_end
  simp only [aqH.toPath_append] at h
  have h' : Path.Homotopic (α.toPath.trans γ) α.toPath := by
    convert h using 2
    ext t
    rfl
  exact h'.trans (Path.Homotopic.trans_refl α.toPath).symm
instance simplyConnectedSpace [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    [byC X] (x₀ : X) :
    Jj (Poincare.Topology.a5M x₀) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨pathConnectedSpace x₀, ?_⟩
  intro z p
  obtain ⟨α, rfl⟩ := g1X x₀ z
  let γ : Path (aqH.endpoint α) (aqH.endpoint α) :=
    (p.map (continuous_proj x₀)).cast
      (d1h x₀ α).symm (d1h x₀ α).symm
  have hγ0 : γ 0 = proj (aZm x₀ α) := by
    rw [d1h]
    exact γ.source
  have ady4 :
      (p : C(I, Poincare.Topology.a5M x₀)) =
        (isCoveringMap x₀).liftPath γ (aZm x₀ α) hγ0 :=
    ((isCoveringMap x₀).eq_liftPath_iff' (γ := γ)
      (e := aZm x₀ α) (γ_0 := hγ0) (Γ := p)).2
      ⟨by ext t; rfl, p.source⟩
  have h_end : aZm x₀ (aqH.append α γ) = aZm x₀ α := by
    rw [← adyZ, ← ady4]
    exact p.target
  have ady5 := ady3 γ h_end
  rw [← Path.Homotopic.Quotient.eq]
  apply (isCoveringMap x₀).injective_path_homotopic_map
    (aZm x₀ α) (aZm x₀ α)
  have hcast :=
    congrArg (Path.Homotopic.Quotient.cast · (d1h x₀ α) (d1h x₀ α))
      ady5
  simpa [γ, ← Path.Homotopic.Quotient.mk_map] using! hcast
theorem surjective_proj [Qy X] (x₀ : X) :
    Function.Surjective (proj (x₀ := x₀)) := by
  intro x
  exact ⟨⟨x, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)⟩, rfl⟩
instance locallyPathConnectedSpace [Qu X] [Qy X]
    [byC X] (x₀ : X) :
    Qu (Poincare.Topology.a5M x₀) :=
  (isCoveringMap x₀).isLocalHomeomorph.locallyPathConnectedSpace
end Poincare.Topology.a5M
universe u
namespace Poincare.Topology
end Poincare.Topology
end
end
end
section
open Set Bundle Filter
open scoped Manifold ContDiff Topology unitInterval
universe u v
namespace PoincareMT.LoopSpace
variable {M : Type u} [Qb M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
theorem gnd {γ δ : yW (M := M)}
    (ae5 : γ.toFun = δ.toFun) (h8L : γ.extension = δ.extension) : γ = δ := by
  cases γ
  cases δ
  cases ae5
  cases h8L
  rfl
theorem adR1 (C : ℝ × (M × M) → M)
    (h0 : ∀ p q, C (0, p, q) = q) (p : M) (γ : yW (M := M))
    (hC : ∀ z : q9,
      Qj (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (0, p, γ z))
    (z : q9) :
    aSw (dLa C 0 p γ hC) z = aSw γ z := by
  apply TotalSpace.ext
  · exact (g2J C 0 p γ hC z).trans (h0 p (γ z))
  · apply heq_of_eq
    change mfderiv (𝓡 2) (𝓡 3)
        (fun w => C (0, p, γ.extension (aCW w))) z.val
        (bdp z) = _
    have hext : (fun w => C (0, p, γ.extension (aCW w))) =
        γ.extension ∘ aCW := funext fun w => h0 p _
    rw [hext]
    exact gnc γ z
theorem adR2 (C : ℝ × (M × M) → M)
    (p : M) (γ : yW (M := M))
    (h1 : ∀ z : q9, C (1, p, γ z) = p)
    (hC : ∀ z : q9,
      Qj (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (1, p, γ z))
    (z : q9) :
    aSw (dLa C 1 p γ hC) z = aSw (aky p) z := by
  rw [r5r]
  apply TotalSpace.ext
  · exact (g2J C 1 p γ hC z).trans (h1 z)
  · apply heq_of_eq
    change mfderiv (𝓡 2) (𝓡 3)
        (fun w => C (1, p, γ.extension (aCW w))) z.val
        (bdp z) = 0
    have hext : (fun w => C (1, p, γ.extension (aCW w))) =ᶠ[𝓝 z.val]
        (fun _ => p) := by
      filter_upwards [fEm.mem_nhds (g9q z)] with w hw
      have hw0 : w ≠ 0 := by
        intro h
        have hpos := hw.1
        norm_num [h] at hpos
      let z' : q9 := ⟨aCW w, dj2 hw0⟩
      change C (1, p, γ.extension z'.val) = p
      rw [γ.boundary]
      exact h1 z'
    erw [hext.mfderiv_eq, mfderiv_const]
    rfl
theorem adR3 (C : ℝ × (M × M) → M)
    (hdiag : ∀ t p, C (t, p, p) = p) (t : ℝ) (p : M)
    (hC : ∀ z : q9,
      Qj (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t, p, aky p z)) :
    dLa C t p (aky p) hC = aky p := by
  apply gnd
  · funext z
    exact hdiag t p
  · funext w
    exact hdiag t p
noncomputable def dxq (C : ℝ × (M × M) → M)
    (t : I) (p : M) (γ : yW (M := M))
    (hC : ∀ z : q9,
      Qj (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (t, p, γ z)) :
    yW (M := M) := by
  classical
  exact if t = 0 then γ else if t = 1 then aky p else dLa C t p γ hC
theorem adR4 (C : ℝ × (M × M) → M)
    (h0 : ∀ p q, C (0, p, q) = q) (t : I) (p : M) (γ : yW (M := M))
    (h1 : ∀ z : q9, C (1, p, γ z) = p)
    (hC : ∀ z : q9,
      Qj (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (t, p, γ z))
    (z : q9) :
    dxq C t p γ hC z = dLa C t p γ hC z := by
  classical
  unfold dxq
  split_ifs with ht ht
  · subst t
    exact ((g2J C 0 p γ hC z).trans (h0 p (γ z))).symm
  · subst t
    exact ((g2J C 1 p γ hC z).trans (h1 z)).symm
  · rfl
theorem adR5 (C : ℝ × (M × M) → M)
    (h0 : ∀ p q, C (0, p, q) = q) (t : I) (p : M) (γ : yW (M := M))
    (h1 : ∀ z : q9, C (1, p, γ z) = p)
    (hC : ∀ z : q9,
      Qj (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (t, p, γ z))
    (z : q9) :
    aSw (dxq C t p γ hC) z =
      aSw (dLa C t p γ hC) z := by
  classical
  unfold dxq
  split_ifs with ht ht
  · subst t
    exact (adR1 C h0 p γ hC z).symm
  · subst t
    exact (adR2 C p γ h1 hC z).symm
  · rfl
theorem sFP (C : ℝ × (M × M) → M)
    (hdiag : ∀ t p, C (t, p, p) = p) (t : I) (p : M)
    (hC : ∀ z : q9,
      Qj (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t, p, aky p z)) :
    dxq C t p (aky p) hC = aky p := by
  classical
  unfold dxq
  split_ifs
  · rfl
  · rfl
  · exact adR3 C hdiag t p hC
theorem sFO {X : Type v} [Qb X]
    (C : ℝ × (M × M) → M) (h0 : ∀ p q, C (0, p, q) = q)
    (t : X → I) (p : X → M) (γ : X → yW (M := M))
    (h1 : ∀ x (z : q9), C (1, p x, γ x z) = p x)
    (hC : ∀ x (z : q9),
      Qj (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t x, p x, γ x z))
    (ht : Qs t) (hp : Qs p) (hγ : Qs γ) :
    Qs (fun x => dxq C (t x) (p x) (γ x) (hC x)) := by
  have hcan := (c7O _).mp
    (adRH C (fun x => (t x : ℝ)) p γ hC
      (continuous_subtype_val.comp ht) hp hγ)
  apply (c7O _).mpr
  constructor
  · have heq : (fun x => ceG (dxq C (t x) (p x) (γ x) (hC x))) =
        (fun x => ceG (dLa C (t x) (p x) (γ x) (hC x))) := by
      funext x
      apply ContinuousMap.ext
      intro z
      exact adR4 C h0 (t x) (p x) (γ x) (h1 x) (hC x) z
    rw [heq]
    exact hcan.1
  · have heq : (fun x => en2
          (dxq C (t x) (p x) (γ x) (hC x))) =
        (fun x => en2 (dLa C (t x) (p x) (γ x) (hC x))) := by
      funext x
      apply ContinuousMap.ext
      intro z
      exact adR5 C h0 (t x) (p x) (γ x) (h1 x) (hC x) z
    rw [heq]
    exact hcan.2
end PoincareMT.LoopSpace
end
section
universe w
open Set Topology CategoryTheory
open scoped unitInterval Simplicial
namespace Poincare.Topology
theorem kAB (n : ℕ) (i : Fin (n + 2))
    (z : stdSimplex ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    stdSimplex.map i.succAbove z (i.succAbove j) = z j := by
  classical
  change FunOnFinite.linearMap ℝ ℝ i.succAbove z (i.succAbove j) = z j
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_single j
  · intro k hk hkj
    exact (hkj (Fin.succAbove_right_injective (Finset.mem_filter.mp hk).2)).elim
  · intro hj
    exact (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)).elim
theorem nyu (n : ℕ) (i : Fin (n + 2)) :
    Function.Injective (stdSimplex.map (S := ℝ) i.succAbove) := by
  intro z w heq
  apply stdSimplex.ext
  funext j
  have h := congrArg (fun y : stdSimplex ℝ (Fin (n + 2)) => y (i.succAbove j)) heq
  simpa only [kAB] using h
theorem r5Y (n : ℕ) (i : Fin (n + 3)) (j : Fin (n + 2))
    (z : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex.map i.succAbove (stdSimplex.map j.succAbove z) =
      stdSimplex.map (i.succAbove j).succAbove (stdSimplex.map (j.predAbove i).succAbove z) := by
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  apply congrArg (fun a : Fin (n + 1) → Fin (n + 3) => stdSimplex.map a z)
  funext k
  exact (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
theorem adTr (n : ℕ) (i : Fin (n + 3)) (j : Fin (n + 2))
    (z w : stdSimplex ℝ (Fin (n + 2)))
    (heq : stdSimplex.map i.succAbove z = stdSimplex.map (i.succAbove j).succAbove w) :
    ∃ u : stdSimplex ℝ (Fin (n + 1)),
      z = stdSimplex.map j.succAbove u ∧ w = stdSimplex.map (j.predAbove i).succAbove u := by
  classical
  have hzj : z j = 0 := by
    rw [← kAB (n + 1) i z j]
    rw [heq]
    change FunOnFinite.linearMap ℝ ℝ (i.succAbove j).succAbove w (i.succAbove j) = 0
    rw [FunOnFinite.linearMap_apply_apply]
    simp [Fin.succAbove_ne]
  have hsum : ∑ k : Fin (n + 1), z (j.succAbove k) = 1 := by
    have hs := Fin.sum_univ_succAbove (fun k => z k) j
    simpa only [stdSimplex.sum_eq_one, hzj, zero_add] using hs.symm
  let u : stdSimplex ℝ (Fin (n + 1)) :=
    ⟨fun k => z (j.succAbove k), fun k => z.property.1 _, hsum⟩
  have hu : stdSimplex.map j.succAbove u = z := by
    apply stdSimplex.ext
    funext k
    rcases Fin.eq_self_or_eq_succAbove j k with hk | ⟨l, hk⟩
    · rw [hk]
      change FunOnFinite.linearMap ℝ ℝ j.succAbove u j = z j
      rw [hzj, FunOnFinite.linearMap_apply_apply]
      simp [Fin.succAbove_ne]
    · rw [hk]
      exact kAB n j u l
  have hw : stdSimplex.map (i.succAbove j).succAbove
      (stdSimplex.map (j.predAbove i).succAbove u) =
        stdSimplex.map (i.succAbove j).succAbove w :=
    (r5Y n i j u).symm.trans
      ((congrArg (stdSimplex.map i.succAbove) hu).trans heq)
  exact ⟨u, hu.symm, ((nyu (n + 1) (i.succAbove j)) hw).symm⟩
theorem r5L
    (n : ℕ) {X : Type*} [Qb X]
    (h : Fin (n + 3) → C(unitInterval × stdSimplex ℝ (Fin (n + 2)), X))
    (aEM : ∀ (i : Fin (n + 3)) (j : Fin (n + 2)) (t : unitInterval)
      (u : stdSimplex ℝ (Fin (n + 1))),
      h i (t, stdSimplex.map j.succAbove u) =
        h (i.succAbove j) (t, stdSimplex.map (j.predAbove i).succAbove u)) :
    ∀ (i k : Fin (n + 3)) (z w : stdSimplex ℝ (Fin (n + 2))) (t : unitInterval),
      stdSimplex.map i.succAbove z = stdSimplex.map k.succAbove w → h i (t, z) = h k (t, w) := by
  intro i k z w t heq
  by_cases hik : i = k
  · subst k
    have hzw := nyu (n + 1) i heq
    cases hzw
    rfl
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
    obtain ⟨u, rfl, rfl⟩ := adTr n i j z w heq
    exact aEM i j t u
theorem adTa
    {X : Type*} [Qb X]
    (h : Fin 2 → C(unitInterval × stdSimplex ℝ (Fin 1), X)) :
    ∀ (i j : Fin 2) (z w : stdSimplex ℝ (Fin 1)) (t : unitInterval),
      stdSimplex.map i.succAbove z = stdSimplex.map j.succAbove w → h i (t, z) = h j (t, w) := by
  intro i j z w t heq
  by_cases hij : i = j
  · subst j
    have hzw := nyu 0 i heq
    cases hzw
    rfl
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
    have hleft : stdSimplex.map i.succAbove z i = 0 := by
      change FunOnFinite.linearMap ℝ ℝ i.succAbove z i = 0
      rw [FunOnFinite.linearMap_apply_apply]
      simp [Fin.succAbove_ne]
    have hright : stdSimplex.map j.succAbove w i = 1 := by
      rw [← hk, kAB]
      exact stdSimplex.eq_one_of_unique w k
    exact (zero_ne_one (hleft.symm.trans
      ((congrArg (fun y : stdSimplex ℝ (Fin 2) => y i) heq).trans hright))).elim
theorem r5M (X : TopCat.{w}) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n + 2⦌) (i : Fin (n + 3)) (j : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ j ((TopCat.toSSet.obj X).δ i s) =
      (TopCat.toSSet.obj X).δ (j.predAbove i) ((TopCat.toSSet.obj X).δ (i.succAbove j) s) := by
  apply (X.toSSetObjEquiv _).injective
  ext z
  simp only [TopCat.toSSetObjEquiv_δ_apply]
  exact congrArg (X.toSSetObjEquiv _ s) (r5Y n i j z)
theorem nyn (n : ℕ) {X : Type*} [Qb X]
    (f : C(stdSimplex ℝ (Fin (n + 1)), X))
    (h : C(unitInterval × {y : stdSimplex ℝ (Fin (n + 1)) // ∃ i, y i = 0}, X))
    (h0 : ∀ z : {y : stdSimplex ℝ (Fin (n + 1)) // ∃ i, y i = 0}, h (0, z) = f z) :
    ∃ F : C(unitInterval × stdSimplex ℝ (Fin (n + 1)), X),
      (∀ z, F (0, z) = f z) ∧
        ∀ (t : unitInterval) (z : {y : stdSimplex ℝ (Fin (n + 1)) // ∃ i, y i = 0}),
          F (t, z) = h (t, z) := by
  obtain ⟨e, he⟩ := cFz n
  let b : C(Cube.boundary (Fin n),
      {y : stdSimplex ℝ (Fin (n + 1)) // ∃ i, y i = 0}) := {
    toFun := fun z => ⟨e.symm z, (he _).mpr (by simpa only [e.apply_symm_apply] using z.property)⟩
    continuous_toFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  }
  let f' : C(I^(Fin n), X) := f.comp ⟨e.symm, e.symm.continuous⟩
  let h' : C(unitInterval × Cube.boundary (Fin n), X) :=
    h.comp ⟨fun z => (z.1, b z.2), continuous_fst.prodMk (b.continuous.comp continuous_snd)⟩
  obtain ⟨G, hG0, hGB⟩ := d7O f' h' (fun z => h0 (b z))
  let F : C(unitInterval × stdSimplex ℝ (Fin (n + 1)), X) :=
    G.comp ⟨fun z => (z.1, e z.2), continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩
  refine ⟨F, fun z => (hG0 (e z)).trans (congrArg f (e.symm_apply_apply z)), fun t z => ?_⟩
  have hz : e z.val ∈ Cube.boundary (Fin n) := (he _).mp z.property
  have hb : b ⟨e z.val, hz⟩ = z := Subtype.ext (e.symm_apply_apply z.val)
  exact (hGB t ⟨e z.val, hz⟩).trans (congrArg (fun w => h (t, w)) hb)
end Poincare.Topology
end
section
open CategoryTheory Simplicial
universe u
namespace Poincare.Topology
noncomputable def fAq (n : Nat) :
    C((Fin n -> unitInterval), stdSimplex Real (Fin (n + 1))) :=
  (nyk n).choose
theorem eFF (n : Nat) :
    And (forall t, fAq n t 0 = ∏ k : Fin n, (1 - (t k : Real)))
      (forall t (j : Fin n), fAq n t j.succ =
        (t j : Real) * ∏ k : Fin n, if j < k then 1 - (t k : Real) else 1) :=
  (nyk n).choose_spec
noncomputable def d1v (X : TopCat.{u}) (n : Nat)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 0)))
    (a : (TopCat.toSSet.obj X).PtSimplex (n + 1) x) :
    GenLoop (Fin (n + 1)) X (TopCat.toSSetObj₀Equiv x) :=
  (r5D X n x a (fAq (n + 1))
    (fun t ht => (i81 (n + 1) _
      (eFF (n + 1)).1 (eFF (n + 1)).2 t).mpr ht)).choose
theorem fAr (X : TopCat.{u}) (n : Nat)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 0)))
    (a : (TopCat.toSSet.obj X).PtSimplex (n + 1) x) :
    (d1v X n x a).val =
      (X.toSSetObjEquiv _ (SSet.yonedaEquiv a.map)).comp (fAq (n + 1)) :=
  (r5D X n x a (fAq (n + 1))
    (fun t ht => (i81 (n + 1) _
      (eFF (n + 1)).1 (eFF (n + 1)).2 t).mpr ht)).choose_spec
noncomputable def e69 (X : TopCat.{u}) (n : Nat)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 0)))
    (a : (TopCat.toSSet.obj X).PtSimplex (n + 1) x) :
    HomotopyGroup (Fin (n + 1)) X (TopCat.toSSetObj₀Equiv x) :=
  _root_.Quotient.mk _ (d1v X n x a)
theorem adSt (X : TopCat.{u}) (n : Nat)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 0))) :
    e69 X n x SSet.RelativeMorphism.const = 1 := by
  have h : d1v X n x SSet.RelativeMorphism.const =
      (GenLoop.const : GenLoop (Fin (n + 1)) X (TopCat.toSSetObj₀Equiv x)) := by
    apply Subtype.ext
    rw [fAr]
    ext t
    exact i82 X (n + 1) x _
  exact (congrArg (fun f : GenLoop (Fin (n + 1)) X (TopCat.toSSetObj₀Equiv x) =>
    (_root_.Quotient.mk _ f : HomotopyGroup (Fin (n + 1)) X (TopCat.toSSetObj₀Equiv x))) h).trans
      (HomotopyGroup.one_def (N := Fin (n + 1)) (X := X) (x := TopCat.toSSetObj₀Equiv x)).symm
theorem adSu (X : TopCat.{u}) (n : Nat)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 0)))
    (a b : (TopCat.toSSet.obj X).PtSimplex (n + 1) x) (i : Fin (n + 2))
    (r : SSet.PtSimplex.RelStruct a b i) :
    e69 X n x a = e69 X n x b := by
  have H := adSv X (n + 1) x a b i r
    (fAq (n + 1))
    (fun t ht => (i81 (n + 1) _
      (eFF (n + 1)).1 (eFF (n + 1)).2 t).mpr ht)
    (d1v X n x a) (d1v X n x b)
    (fAr X n x a) (fAr X n x b)
  exact _root_.Quotient.sound H
theorem adSw (X : TopCat.{u}) (n : Nat)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 0)))
    (a b c : (TopCat.toSSet.obj X).PtSimplex (n + 2) x)
    (r : SSet.PtSimplex.MulStruct a b c (0 : Fin (n + 2))) :
    e69 X (n + 1) x c =
      e69 X (n + 1) x a * e69 X (n + 1) x b := by
  exact adSx X n x a b c r (fAq (n + 2))
    (eFF (n + 2)).1 (eFF (n + 2)).2
    (d1v X (n + 1) x a)
    (d1v X (n + 1) x b)
    (d1v X (n + 1) x c)
    (fAr X (n + 1) x a)
    (fAr X (n + 1) x b)
    (fAr X (n + 1) x c)
end Poincare.Topology
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qr M] [Qx M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
  (C : nJ g)
theorem eSu : IsClosed C.vQ :=
  C.aCB.isClosed
omit [T2Space M] in
theorem d9s : IsOpen C.core := by
  rw [C.ar6]
  exact isOpen_interior
omit [T2Space M] in
theorem aUF : C.core ⊆ C.vQ := by
  rw [C.ar6]
  exact interior_subset
omit [T2Space M] in
theorem a3e : C.vQ ⊆ C.carrier := by
  rw [C.al8]
  exact sdiff_subset
omit [T2Space M] in
theorem aWy : C.core ⊆ C.carrier :=
  C.aUF.trans C.a3e
theorem ggT :
    C.aa4 = C.vQ \ C.core := by
  rw [← C.aFw, frontier, C.eSu.closure_eq,
    C.ar6]
theorem boX : C.aa4 ⊆ C.vQ := by
  rw [C.ggT]
  exact sdiff_subset
theorem edj : Disjoint C.core C.aa4 := by
  rw [C.ggT]
  exact disjoint_sdiff_right
omit [T2Space M] in
theorem byD : Disjoint C.vQ C.j9.carrier := by
  rw [C.al8]
  exact disjoint_sdiff_left
theorem l7Y :
    C.vQ = C.core ∪ C.aa4 := by
  rw [C.ggT,
    union_sdiff_cancel C.aUF]
omit [T2Space M] in
theorem b1R :
    C.carrier = C.vQ ∪ C.j9.carrier := by
  rw [C.al8, sdiff_union_of_subset C.aoh]
theorem e6E {S : Set M} (hS : IsPreconnected S)
    (kO : Disjoint S C.aa4) :
    S ⊆ C.core ∨ S ⊆ C.vQᶜ := by
  apply hS.subset_or_subset C.d9s C.eSu.isOpen_compl
    (disjoint_compl_right.mono_left C.aUF)
  intro x hx
  by_cases lP : x ∈ C.vQ
  · left
    by_contra hint
    exact (Set.disjoint_left.mp kO) hx
      (C.ggT.symm ▸ ⟨lP, hint⟩)
  · exact Or.inr lP
theorem izB {S : Set M} (hS : IsPreconnected S)
    (hin : (S ∩ C.core).Nonempty) (hout : (S \ C.vQ).Nonempty) :
    (S ∩ C.aa4).Nonempty := by
  by_contra h
  have hd : Disjoint S C.aa4 :=
    disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h)
  rcases C.e6E hS hd with kH | kH
  · obtain ⟨x, hx, atQ⟩ := hout
    exact atQ (C.aUF (kH hx))
  · obtain ⟨x, hx, aJB⟩ := hin
    exact kH hx (C.aUF aJB)
theorem adrX {S : Set M} (hS : IsPreconnected S)
    (hin : (S ∩ C.core).Nonempty) (hout : (S ∩ C.j9.carrier).Nonempty) :
    (S ∩ C.aa4).Nonempty := by
  apply C.izB hS hin
  obtain ⟨x, hx, arW⟩ := hout
  exact ⟨x, hx, fun aj8 => Set.disjoint_left.mp C.byD aj8 arW⟩
end PoincareMT.nJ
end
section
open scoped Manifold ContDiff
open Set
universe u
namespace PoincareMT
theorem adsc (p : akp) :
    Jd (byA p) := by
  obtain ⟨v, rfl⟩ := Quotient.mk_surjective p
  obtain ⟨e⟩ := Poincare.Topology.ns6
    (n := 2) v
  have hrank : 1 < Module.rank ℝ (Qa ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let : Jd ({0}ᶜ : Set (Qa ℝ (Fin 3))) :=
    Subtype.connectedSpace (isConnected_compl_singleton_of_one_lt_rank hrank 0)
  let : Jd ({v, -v}ᶜ : Set vG) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  let q : ({v, -v}ᶜ : Set vG) →
      byA (Quotient.mk cby v) :=
    fun x => ⟨Quotient.mk' x.val, by
      intro h
      have hx : x.val ≠ v ∧ x.val ≠ -v := by
        simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
          using x.property
      rcases Quotient.exact h with h | h
      · exact hx.1 h
      · exact hx.2 h⟩
  have hq : Qs q :=
    (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := Quotient.mk_surjective y.val
    have hmem : x ∈ ({v, -v}ᶜ : Set vG) := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      constructor
      · intro h
        subst x
        exact y.property hx.symm
      · intro h
        apply y.property
        rw [← hx]
        exact Quotient.sound (Or.inr h)
    exact ⟨⟨x, hmem⟩, Subtype.ext hx⟩
  exact hsurj.connectedSpace hq
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
theorem aRl.aNT {kind : bkU}
    {p : akp} {carrier : Set M}
    (model : aRl kind p carrier) : IsConnected carrier := by
  let : Qb model.model := model.az6
  let : Qe (Qa ℝ (Fin 3)) model.model := model.aEV
  let : Qf (𝓡 3) ∞ model.model := model.aKT
  have : Jd model.model := by
    cases kind with
    | euclidean =>
      exact model.aXi.symm.surjective.connectedSpace
        model.aXi.symm.continuous
    | bcw =>
      let := adsc p
      let : Jd (ULift.{u} (byA p)) :=
        Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
      exact model.aXi.symm.surjective.connectedSpace
        model.aXi.symm.continuous
  have himage : model.inverse '' univ = carrier := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact model.auh y
    · intro hx
      exact ⟨model.forward x, mem_univ _, model.tA x hx⟩
  rw [← himage]
  exact isConnected_univ.image _ model.yF.continuousOn
variable [Qf (𝓡 3) ∞ M] [Qr M] [Qx M]
  [T2Space M] [T3Space M]
omit [T2Space M] in
theorem nJ.aNT {g : RiemannianMetric 3 M}
    (cap : nJ g) : IsConnected cap.carrier :=
  cap.aIN.aNT
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
theorem aRl.g1E
    {p : akp} {U : Set M}
    (model : aRl .euclidean p U) (hU : IsOpen U) :
    ∃ e : Qg M (Qa ℝ (Fin 3)),
      e.source = U ∧ e.target = univ ∧
      Qk (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qk (𝓡 3) (𝓡 3) ∞ e.symm e.target := by
  let : Qb model.model := model.az6
  let : Qe (Qa ℝ (Fin 3)) model.model := model.aEV
  let : Qf (𝓡 3) ∞ model.model := model.aKT
  obtain ⟨d⟩ := model.aZO
  let f : M → Qa ℝ (Fin 3) := d ∘ model.forward
  let inv : Qa ℝ (Fin 3) → M := model.inverse ∘ d.symm
  have hf : Qk (𝓡 3) (𝓡 3) ∞ f U :=
    d.contMDiff.comp_contMDiffOn model.aa6
  have hinv : Qk (𝓡 3) (𝓡 3) ∞ inv univ :=
    model.yF.comp d.symm.contMDiff.contMDiffOn (fun _ _ => mem_univ _)
  let e : Qg M (Qa ℝ (Fin 3)) := {
    toFun := f
    invFun := inv
    source := U
    target := univ
    map_source' := fun _ _ => mem_univ _
    map_target' := fun y _ => model.auh (d.symm y)
    left_inv' := by
      intro x hx
      change model.inverse (d.symm (d (model.forward x))) = x
      rw [d.symm_apply_apply]
      exact model.tA x hx
    right_inv' := by
      intro y _
      change d (model.forward (model.inverse (d.symm y))) = y
      rw [model.z7, d.apply_symm_apply]
    open_source := hU
    open_target := isOpen_univ
    continuousOn_toFun := hf.continuousOn
    continuousOn_invFun := hinv.continuousOn }
  exact ⟨e, rfl, rfl, hf, hinv⟩
variable [Qf (𝓡 3) ∞ M] [Qr M] [Qx M]
  [T3Space M] {g : RiemannianMetric 3 M}
theorem nJ.g1E (C : nJ g)
    (ayi : C.aqJ = .euclidean) :
    ∃ e : Qg M (Qa ℝ (Fin 3)),
      e.source = C.carrier ∧ e.target = univ ∧
      Qk (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qk (𝓡 3) (𝓡 3) ∞ e.symm e.target := by
  have model : aRl .euclidean C.puncture C.carrier :=
    ayi ▸ C.aIN
  exact model.g1E C.rO
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
theorem aRl.i7w
    {p : akp} {U : Set M}
    (model : aRl .bcw p U) (hU : IsOpen U) :
    Nonempty (ata M p U) := by
  let : Qb model.model := model.az6
  let : Qe (Qa ℝ (Fin 3)) model.model := model.aEV
  let : Qf (𝓡 3) ∞ model.model := model.aKT
  obtain ⟨S⟩ := model.aZO
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3) model.model M ∞ := {
    toFun := model.inverse
    invFun := model.forward
    source := univ
    target := U
    map_source' := fun y _ => model.auh y
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun y _ => model.z7 y
    right_inv' := fun x hx => model.tA x hx
    open_source := isOpen_univ
    open_target := hU
    contMDiffOn_toFun := model.yF
    contMDiffOn_invFun := model.aa6 }
  have hinj : Function.Injective model.inverse :=
    Function.LeftInverse.injective model.z7
  refine ⟨{
    cover := model.inverse ∘ S.cover
    image_eq := ?_
    fibers := ?_
    aHq := ?_ }⟩
  · rw [image_comp, S.image_eq]
    apply Subset.antisymm
    · rintro _ ⟨y, _, rfl⟩
      exact model.auh y
    · intro x hx
      exact ⟨model.forward x, mem_univ _, model.tA x hx⟩
  · intro x y hx hy
    exact hinj.eq_iff.trans (S.fibers x y hx hy)
  · intro x
    exact (S.aHq x).comp (𝓡 3) M
      (d.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (mem_univ _))
variable [Qf (𝓡 3) ∞ M] [Qr M] [Qx M]
  [T3Space M] {g : RiemannianMetric 3 M}
theorem nJ.i7w (C : nJ g)
    (ayi : C.aqJ = .bcw) :
    Nonempty (ata M C.puncture C.carrier) := by
  have model : aRl .bcw C.puncture C.carrier :=
    ayi ▸ C.aIN
  exact model.i7w C.rO
end PoincareMT
end
section
open Set
namespace PoincareMT.ae6
def extendLeft : ae6 → ae6
  | .finite a b => .finite (a - 1) b
  | .forward a => .forward (a - 1)
  | .backward b => .backward b
  | .aD7 => .aD7
def extendRight : ae6 → ae6
  | .finite a b => .finite a (b + 1)
  | .forward a => .forward a
  | .backward b => .backward (b + 1)
  | .aD7 => .aD7
theorem rWN {shape : ae6} {b : ℤ}
    (hb : b ∈ shape.active) (hnext : b + 1 ∉ shape.active)
    {i : ℤ} (hi : i ∈ shape.active) : i ≤ b := by
  cases shape <;> simp_all only [active, mem_Icc, mem_Ici, mem_Iic, mem_univ,
    not_true_eq_false] <;> omega
theorem jK4 {shape : ae6} {b : ℤ}
    (hb : b ∈ shape.active) (hnext : b + 1 ∉ shape.active) :
    shape.extendRight.active = insert (b + 1) shape.active := by
  cases shape <;> ext i <;>
    simp_all only [extendRight, active, mem_Icc, mem_Ici, mem_Iic, mem_univ,
      mem_insert_iff, not_true_eq_false] <;> omega
end PoincareMT.ae6
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
def aaz.singleton (N : d9 g) : aaz g N.epsilon where
  shape := .finite 0 0
  b9 := fun _ => N
  axq := {N}
  selected := by
    intro i hi
    refine ⟨N, Set.mem_singleton N, rfl, rfl, rfl, rfl, rfl, 1, Or.inl rfl, ?_⟩
    intro z hz
    simp
  aBj := ⟨0, by simp [ae6.active]⟩
  aaX := by intros; rfl
  boJ := by
    intro i hi j hj hij
    simp only [ae6.active, Set.mem_Icc] at hi hj
    omega
  aX5 := by
    intro i hi hj
    simp only [ae6.active, Set.mem_Icc] at hi hj
    omega
  aBY := by
    intro i hi hj
    simp only [ae6.active, Set.mem_Icc] at hi hj
    omega
  aGi := by
    intro i hi hj
    simp only [ae6.active, Set.mem_Icc] at hi hj
    omega
  bcp := by
    intro i hi j hj hij
    simp only [ae6.active, Set.mem_Icc] at hi hj
    omega
  bkI := by
    intro i hi hj
    simp only [ae6.active, Set.mem_Icc] at hi hj
    omega
@[simp] theorem aaz.singleton_union (N : d9 g) :
    (⋃ i : {i // i ∈ (aaz.singleton N).shape.active},
      ((aaz.singleton N).b9 i.1).carrier) = N.carrier := by
  have : Nonempty {i // i ∈ (aaz.singleton N).shape.active} :=
    ⟨⟨0, by simp [singleton, ae6.active]⟩⟩
  simp [singleton, ae6.active]
end PoincareMT
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT.aaz
variable {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qr M] [Qx M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {ε : ℝ}
def aeA (C : aaz g ε) : Opens M :=
  ⟨⋃ i : {i // i ∈ C.shape.active}, (C.b9 i.1).carrier,
    isOpen_iUnion fun i => (C.b9 i.1).rO⟩
end PoincareMT.aaz
end
section
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qr M] [Qx M]
  [T2Space M] [T3Space M]
structure avV (g : RiemannianMetric 3 M) where
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  bIU : ℝ
  cgC : 0 < bIU
  ca8 : bIU ≤ 1 / 200
  aBZ : epsilon ≤ bIU
  aan : ℝ
  axN : 0 < aan
  X : Set M
  bho : IsConnected X
  vP : Set (d9 g)
  caps : Set (nJ g)
  cAT : ∀ x ∈ X,
    (∃ N, N ∈ vP ∧ N.center = x) ∨
      (∃ C, C ∈ caps ∧ x ∈ C.core)
  aR8 : ∀ N ∈ vP, N.epsilon = epsilon
  aPS : ∀ C ∈ caps, C.epsilon = epsilon
  bFU : ∀ C ∈ caps, C.aan ≤ aan
structure axp (g : RiemannianMetric 3 M) where
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  bIU : ℝ
  cgC : 0 < bIU
  ca8 : bIU ≤ 1 / 200
  aBZ : epsilon ≤ bIU
  X : Set M
  bho : IsConnected X
  vP : Set (d9 g)
  bCK : ∀ x ∈ X, ∃ N, N ∈ vP ∧ N.center = x
  aR8 : ∀ N ∈ vP, N.epsilon = epsilon
def avV.jJI {g : RiemannianMetric 3 M}
    (H : avV g) : Prop := H.X = Set.univ
end PoincareMT
end
section
open Set
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
theorem adlz
    (F : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ))
    (hF : Qn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2))
    {K : Set (ℝ × ℝ)} (hK : Qm K)
    (hfix : ∀ z x, x ∉ K → F z x = x)
    (mJ : ∀ z u : ℝ, (F z (u, 0)).2 = 0) {ε : ℝ} (hε : 0 < ε)
    (aa9 : ∀ z, z ≤ 0 ∨ 1 ≤ z → ∀ x : ℝ × ℝ, |x.2| < ε → F z x = x) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
      Qn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => C p.1 p.2) ∧
      Qn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (C p.1).symm p.2) ∧
      (∀ z x, |x.2| ≤ δ → C z (F z x) = x) ∧
      (∀ z, z ≤ 0 ∨ 1 ≤ z → ∀ x, C z x = x) ∧
      ∃ Q : Set (ℝ × ℝ), Qm Q ∧
        ∀ z x, x ∉ Q → C z x = x ∧ (C z).symm x = x := by
  have hFi := nrY F hF
  have rP (z : ℝ) (hz : z ≤ 0 ∨ 1 ≤ z) (u : ℝ) : F z (u, 0) = (u, 0) :=
    aa9 z hz (u, 0) (by simpa only [abs_zero] using hε)
  obtain ⟨A, hA, hAi, kxW, bKI, _, _, ⟨QA, hQA, f99⟩, _⟩ :=
    adly F hF hFi hK hfix mJ rP
  have bVa (z : ℝ) (hz : z ≤ 0 ∨ 1 ≤ z) (x : ℝ × ℝ) : A z x = x :=
    bKI z (rP z hz) x
  let L : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) := fun z => (F z).trans (A z)
  have hL : Qn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => L p.1 p.2) :=
    hA.comp (contDiff_fst.prodMk hF)
  have nrZ (z u : ℝ) : L z (u, 0) = (u, 0) := kxW z u
  let K₁ := K ∪ QA
  have hK₁ : Qm K₁ := hK.union hQA
  have cvR (z : ℝ) (x : ℝ × ℝ) (hx : x ∉ K₁) : L z x = x := by
    change A z (F z x) = x
    rw [hfix z x (fun h => hx (Or.inl h)), (f99 z x (fun h => hx (Or.inr h))).1]
  have kxX (z : ℝ) (hz : z ≤ 0 ∨ 1 ≤ z) (x : ℝ × ℝ) (hx : |x.2| < ε) :
      L z x = x := by
    change A z (F z x) = x
    rw [aa9 z hz x hx, bVa z hz]
  obtain ⟨a, c, _, m, M, _, hm, ha, hc, lDo, hbound, adlA, _, haK, hcK⟩ :=
    adk8 L hL hK₁ cvR nrZ hε kxX
  obtain ⟨D, hD, hDi, bJ2, dDp, adlB, QD, hQD, aUU⟩ :=
    adlD a c ha hc haK hcK hm hbound
  have klJ (z : ℝ) (hz : z ≤ 0 ∨ 1 ≤ z) (x : ℝ × ℝ) : D z x = x :=
    adlB z (fun u => adlA z u hz) x
  have rUt (z : ℝ) (hz : z ≤ 0 ∨ 1 ≤ z) (x : ℝ × ℝ) : (D z).symm x = x := by
    apply (D z).toEquiv.injective
    change D z ((D z).symm x) = D z x
    rw [Diffeomorph.apply_symm_apply, klJ z hz]
  let J : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) := fun z => (L z).trans (D z).symm
  have hJ : Qn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => J p.1 p.2) :=
    hDi.comp (contDiff_fst.prodMk hL)
  have fJ9 (z u : ℝ) : J z (u, 0) = (u, 0) := by
    change (D z).symm (L z (u, 0)) = (u, 0)
    rw [nrZ, ← bJ2 z u, Diffeomorph.symm_apply_apply, bJ2]
  have lLk (z u : ℝ) : fderiv ℝ (J z) (u, 0) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have heq : fderiv ℝ (L z) (u, 0) = fderiv ℝ (D z) (u, 0) := by
      apply ContinuousLinearMap.ext
      intro w
      exact (lDo z u w).trans (dDp z u w).symm
    have hd := ((D z).contDiff.differentiable (by simp) (u, 0)).hasFDerivAt
    have hdi := ((D z).symm.contDiff.differentiable (by simp) (u, 0)).hasFDerivAt
    have m7c := ((D z).symm.contDiff.differentiable (by simp) (D z (u, 0))).hasFDerivAt
    have hleft := m7c.comp (u, 0) hd
    rw [bJ2] at hleft
    have hid : ((D z).symm : (ℝ × ℝ) → ℝ × ℝ) ∘ (D z) = id :=
      funext (fun x => (D z).symm_apply_apply x)
    rw [hid] at hleft
    have hcancel := hleft.unique (hasFDerivAt_id (u, 0))
    have hl := ((L z).contDiff.differentiable (by simp) (u, 0)).hasFDerivAt
    have dAk : HasFDerivAt ((D z).symm : (ℝ × ℝ) → ℝ × ℝ)
        (fderiv ℝ (D z).symm (u, 0)) (L z (u, 0)) := by
      rw [nrZ]
      exact hdi
    have hh := dAk.comp (u, 0) hl
    change HasFDerivAt (J z)
      ((fderiv ℝ (D z).symm (u, 0)).comp (fderiv ℝ (L z) (u, 0))) (u, 0) at hh
    rw [heq, hcancel] at hh
    exact hh.fderiv
  let K₂ := K₁ ∪ QD
  have hK₂ : Qm K₂ := hK₁.union hQD
  have bXY (z : ℝ) (x : ℝ × ℝ) (hx : x ∉ K₂) : J z x = x := by
    change (D z).symm (L z x) = x
    rw [cvR z x (fun h => hx (Or.inl h)), (aUU z x (fun h => hx (Or.inr h))).2]
  have nr0 (z : ℝ) (hz : z ≤ 0 ∨ 1 ≤ z) (x : ℝ × ℝ) (hx : |x.2| < ε) :
      J z x = x := by
    change (D z).symm (L z x) = x
    rw [kxX z hz x hx, rUt z hz]
  obtain ⟨δ, hδ, E, hE, hEi, adlE, adlF, ec5⟩ :=
    adlw (fun p => J p.1 p.2) hJ hK₂ bXY fJ9 lLk hε
      nr0
  let C : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) :=
    fun z => ((A z).trans (D z).symm).trans (E z).symm
  have hC : Qn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => C p.1 p.2) :=
    hEi.comp (contDiff_fst.prodMk (hDi.comp (contDiff_fst.prodMk hA)))
  have hCi : Qn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (C p.1).symm p.2) :=
    hAi.comp (contDiff_fst.prodMk (hD.comp (contDiff_fst.prodMk hE)))
  refine ⟨δ, hδ, C, hC, hCi, ?_, ?_, K₂, hK₂, ?_⟩
  · intro z x hx
    change (E z).symm (J z x) = x
    rw [← adlE z x hx, Diffeomorph.symm_apply_apply]
  · intro z hz x
    change (E z).symm ((D z).symm (A z x)) = x
    rw [bVa z hz, rUt z hz]
    apply (E z).toEquiv.injective
    change E z ((E z).symm x) = E z x
    rw [Diffeomorph.apply_symm_apply, adlF z hz]
  · intro z x hx
    have hAx : A z x = x := (f99 z x (fun h => hx (Or.inl (Or.inr h)))).1
    have hDx : (D z).symm x = x := (aUU z x (fun h => hx (Or.inr h))).2
    have hEx : (E z).symm x = x := (ec5 z x hx).2
    have hh : C z x = x := by
      change (E z).symm ((D z).symm (A z x)) = x
      rw [hAx, hDx, hEx]
    refine ⟨hh, ?_⟩
    have hi := congrArg (C z).symm hh
    simpa only [Diffeomorph.symm_apply_apply] using hi.symm
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Function Filter
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
theorem adj5
    (C : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ))
    {a b s0 R : ℝ} (hab : a ≤ b) (hR : 0 < R)
    (hC : Qn ℝ ∞ C)
    (hinj : ∀ t ∈ Icc a b, Injective (fun u : ℝ => C ((t, s0), u)))
    (hreg : ∀ t ∈ Icc a b, ∀ u : ℝ,
      fderiv ℝ (fun v : ℝ => C ((t, s0), v)) u 1 ≠ 0)
    (htail : ∀ z u, R ≤ |u| → C (z, u) = (u, 0)) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : (ℝ × ℝ) → ((ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)),
      Qn ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => F p.1 p.2) ∧
      Qn ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (F p.1).symm p.2) ∧
      (∃ Q : Set (ℝ × ℝ), Qm Q ∧
        ∀ z x, x ∉ Q → F z x = x ∧ (F z).symm x = x) ∧
      (∀ z, Jc (fun x => F z x - x) ∧
        Jc (fun x => (F z).symm x - x)) ∧
      (∀ z, (∀ u, C (z, u) = C ((z.1, s0), u)) →
        ∀ x, F z x = x ∧ (F z).symm x = x) ∧
      ∀ t ∈ Icc a b, ∀ s ∈ Icc (s0 - r) (s0 + r),
        range (fun u : ℝ => F (t, s) (C ((t, s0), u))) =
          range (fun u : ℝ => C ((t, s), u)) := by
  let C0 : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun p => C ((p.1.1, s0), p.2)
  have hC0 : Qn ℝ ∞ C0 :=
    hC.comp ((contDiff_fst.fst.prodMk contDiff_const).prodMk contDiff_snd)
  obtain ⟨m, hm, _, w, hw, _, T, hs, he, hT, hInv, adku⟩ :=
    nrG C0 (a := a) (b := b) (c := s0) (d := s0)
      hab le_rfl hR hC0 (fun z hz => hinj z.1 hz.1)
      (fun z hz u => hreg z.1 hz.1 u) (fun z u hu => htail (z.1, s0) u hu)
  let U : Set (ℝ × ℝ) := Ioo (a - m) (b + m) ×ˢ Ioo (s0 - m) (s0 + m)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have apA (p : (ℝ × ℝ) × (ℝ × ℝ)) : (T p).1 = p.1 := by
    rw [he]
  have hzero (z : ℝ × ℝ) (u : ℝ) :
      T (z, (u, 0)) = (z, C ((z.1, s0), u)) := by
    simpa only [C0, zero_smul, add_zero] using he (z, (u, 0))
  have bmh (z : ℝ × ℝ) (hz : z ∈ U) (u : ℝ) : (z, (u, 0)) ∈ T.source := by
    rw [hs]
    refine ⟨hz, ?_⟩
    change |(0 : ℝ)| < w
    simpa only [abs_zero] using hw
  have ddI (t : ℝ) (ht : t ∈ Icc a b) : (t, s0) ∈ U := by
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith, by linarith⟩⟩
  let H : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun p => (p.1, C p)
  have hH : Qn ℝ ∞ H := contDiff_fst.prodMk hC
  let V : Set ((ℝ × ℝ) × ℝ) := H ⁻¹' T.target
  have hV : IsOpen V := T.open_target.preimage hH.continuous
  let xi : (ℝ × ℝ) × ℝ → ℝ := fun p => (T.symm (H p)).2.1
  let eta : (ℝ × ℝ) × ℝ → ℝ := fun p => (T.symm (H p)).2.2
  have aae : Qp ℝ ∞ (fun p => T.symm (H p)) V :=
    hInv.comp hH.contDiffOn (fun _ hp => hp)
  have hxi : Qp ℝ ∞ xi V := aae.snd.fst
  have jh : Qp ℝ ∞ eta V := aae.snd.snd
  have aM4 (z : ℝ × ℝ) (hz : z ∈ U) (u : ℝ)
      (hc : C (z, u) = C ((z.1, s0), u)) :
      (z, u) ∈ V ∧ xi (z, u) = u ∧ eta (z, u) = 0 := by
    have yI : T (z, (u, 0)) = H (z, u) := by
      rw [hzero]
      exact Prod.ext rfl hc.symm
    have hi : T.symm (H (z, u)) = (z, (u, 0)) := by
      rw [← yI]
      exact T.left_inv (bmh z hz u)
    refine ⟨?_, congrArg (fun p => p.2.1) hi, congrArg (fun p => p.2.2) hi⟩
    change H (z, u) ∈ T.target
    rw [← yI]
    exact T.map_source (bmh z hz u)
  have hbase (t : ℝ) (ht : t ∈ Icc a b) (u : ℝ) :
      ((t, s0), u) ∈ V ∧ xi ((t, s0), u) = u ∧ eta ((t, s0), u) = 0 :=
    aM4 (t, s0) (ddI t ht) u rfl
  have kxV (z : ℝ × ℝ) (hz : z ∈ U) (u : ℝ) (hu : R + 1 ≤ |u|) :
      (z, u) ∈ V ∧ xi (z, u) = u ∧ eta (z, u) = 0 := by
    have yI : T (z, (u, 0)) = H (z, u) := by
      rw [adku z hz u 0 (by simpa only [abs_zero] using hw) hu]
      change (z, (u, 0)) = (z, C (z, u))
      rw [htail z u (by linarith)]
    have hi : T.symm (H (z, u)) = (z, (u, 0)) := by
      rw [← yI]
      exact T.left_inv (bmh z hz u)
    refine ⟨?_, congrArg (fun p => p.2.1) hi, congrArg (fun p => p.2.2) hi⟩
    change H (z, u) ∈ T.target
    rw [← yI]
    exact T.map_source (bmh z hz u)
  let D : (ℝ × ℝ) × ℝ → ℝ := fun p => fderiv ℝ xi p (0, 1)
  have dOL : Qo D V :=
    (hxi.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const
  have hder (z : ℝ × ℝ) (u : ℝ) (hp : (z, u) ∈ V) :
      Ja (fun v => xi (z, v)) (D (z, u)) u :=
    j6P ((hxi.contDiffAt (hV.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt
  let A := w / 2
  have hA : 0 < A := half_pos hw
  have hAw : A < w := by dsimp [A]; linarith
  let L := R + 2
  have hL : 0 < L := by dsimp [L]; linarith
  let Good : Set ((ℝ × ℝ) × ℝ) :=
    V ∩ (fun p => (D p, eta p)) ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioo (-A) A)
  have aMv : IsOpen Good :=
    (dOL.prodMk jh.continuousOn).isOpen_inter_preimage hV
      (isOpen_Ioi.prod isOpen_Ioo)
  have hK0 : (Icc a b ×ˢ ({s0} : Set ℝ)) ×ˢ Icc (-L) L ⊆ Good := by
    rintro ⟨⟨t, s⟩, u⟩ ⟨⟨ht, hs0⟩, _⟩
    have hss : s = s0 := hs0
    subst s
    have w8 : (fun v => xi ((t, s0), v)) = id :=
      funext (fun v => (hbase t ht v).2.1)
    have hd := hder (t, s0) u (hbase t ht u).1
    rw [w8] at hd
    have hD : D ((t, s0), u) = 1 := hd.unique (hasDerivAt_id u)
    refine ⟨(hbase t ht u).1, ?_, ?_⟩
    · change 0 < D ((t, s0), u)
      rw [hD]
      exact zero_lt_one
    · change -A < eta ((t, s0), u) ∧ eta ((t, s0), u) < A
      rw [(hbase t ht u).2.2]
      exact ⟨neg_neg_of_pos hA, hA⟩
  obtain ⟨N0, W, hN0, _, hKN0, hLW, hNW⟩ :=
    generalized_tube_lemma (isCompact_Icc.prod isCompact_singleton)
      isCompact_Icc aMv hK0
  have cHg : Icc a b ×ˢ ({s0} : Set ℝ) ⊆ U := by
    rintro ⟨t, s⟩ ⟨ht, hs0⟩
    have hss : s = s0 := hs0
    subst s
    exact ddI t ht
  obtain ⟨Nt, Ns, hNt, hNs, htNt, hsNs, adky⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (hN0.inter hU)
      (subset_inter hKN0 cHg)
  obtain ⟨alpha, aal, adkz⟩ := f3A hab hNt htNt
  obtain ⟨nu, hnu, hsnu⟩ := f3A (a := s0) (b := s0) le_rfl hNs
    (by simpa only [Icc_self] using hsNs)
  let J : Set (ℝ × ℝ) :=
    Ioo (a - alpha) (b + alpha) ×ˢ Ioo (s0 - nu) (s0 + nu)
  have hJ : IsOpen J := isOpen_Ioo.prod isOpen_Ioo
  have hJN (z : ℝ × ℝ) (hz : z ∈ J) : z ∈ N0 ∩ U :=
    adky ⟨adkz hz.1, hsnu hz.2⟩
  have iJ (z : ℝ × ℝ) (hz : z ∈ J) (u : ℝ) :
      (z, u) ∈ V ∧ 0 < D (z, u) ∧ |eta (z, u)| < A := by
    by_cases hu : |u| ≤ L
    · have hg : (z, u) ∈ Good := hNW ⟨(hJN z hz).1, hLW (abs_le.mp hu)⟩
      exact ⟨hg.1, hg.2.1, abs_lt.mpr hg.2.2⟩
    · have acH : R + 1 < |u| := by dsimp [L] at hu; linarith
      have hc := kxV z (hJN z hz).2 u acH.le
      have heq : (fun v => xi (z, v)) =ᶠ[𝓝 u] id := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds acH] with v hv
        exact (kxV z (hJN z hz).2 v hv.le).2.1
      have hid := (hasDerivAt_id u).congr_of_eventuallyEq heq
      have hD : D (z, u) = 1 := (hder z u hc.1).unique hid
      refine ⟨hc.1, ?_, ?_⟩
      · rw [hD]
        exact zero_lt_one
      · rw [hc.2.2, abs_zero]
        exact hA
  let r := nu / 4
  have hr : 0 < r := div_pos hnu (by norm_num)
  obtain ⟨taut, bdG, nrI, adkC, adkD⟩ :=
    fqN a b (half_pos aal)
  obtain ⟨rUb, a0z, nrJ, adkE, adkF⟩ :=
    fqN (s0 - r) (s0 + r) hr
  let tau : (ℝ × ℝ) → ℝ := fun z => taut z.1 * rUb z.2
  have kB : Qn ℝ ∞ tau := (bdG.comp contDiff_fst).mul (a0z.comp contDiff_snd)
  have nrK (z : ℝ × ℝ) : 0 ≤ tau z ∧ tau z ≤ 1 := by
    refine ⟨mul_nonneg (nrI z.1).1 (nrJ z.2).1, ?_⟩
    dsimp only [tau]
    nlinarith [(nrI z.1).1, (nrI z.1).2,
      (nrJ z.2).1, (nrJ z.2).2]
  have cnl (t s : ℝ) (ht : t ∈ Icc a b) (hsr : s ∈ Icc (s0 - r) (s0 + r)) :
      tau (t, s) = 1 := by
    simp only [tau, adkC t ht, adkE s hsr, one_mul]
  let K : Set (ℝ × ℝ) :=
    Icc (a - alpha / 2) (b + alpha / 2) ×ˢ Icc (s0 - 2 * r) (s0 + 2 * r)
  have hK : Qm K := isCompact_Icc.prod isCompact_Icc
  have hKJ : K ⊆ J := by
    intro z hz
    dsimp [K] at hz
    dsimp [J, r] at *
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have abY {l u x : ℝ} (hx : x ∉ Icc l u) : x ≤ l ∨ u ≤ x := by
    by_cases hl : l ≤ x
    · exact Or.inr (le_of_not_gt (fun h => hx ⟨hl, h.le⟩))
    · exact Or.inl (lt_of_not_ge hl).le
  have ggA (z : ℝ × ℝ) (hz : z ∉ K) : tau z = 0 := by
    by_cases ht : z.1 ∈ Icc (a - alpha / 2) (b + alpha / 2)
    · have hzs : z.2 ∉ Icc (s0 - 2 * r) (s0 + 2 * r) := fun hs => hz ⟨ht, hs⟩
      have cAY : rUb z.2 = 0 := by
        apply adkF
        rcases abY hzs with hl | hu
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      simp only [tau, cAY, mul_zero]
    · simp only [tau, adkD z.1 (abY ht), zero_mul]
  have aix (f : (ℝ × ℝ) × ℝ → ℝ) (hf : Qp ℝ ∞ f (J ×ˢ univ)) :
      Qn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => tau p.1 * f p) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p.1 ∈ J
    · exact (kB.comp contDiff_fst).contDiffAt.mul
        (hf.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩))
    · have hpK : p.1 ∉ K := fun h => hp (hKJ h)
      have hn : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 p, q.1 ∉ K :=
        (hK.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hpK
      have hconst : ContDiffAt ℝ ∞ (fun _ : (ℝ × ℝ) × ℝ => (0 : ℝ)) p :=
        contDiffAt_const
      apply hconst.congr_of_eventuallyEq
      filter_upwards [hn] with q hq
      simp only [ggA q.1 hq, zero_mul]
  have hJV : J ×ˢ (univ : Set ℝ) ⊆ V := fun p hp => (iJ p.1 hp.1 p.2).1
  let P : (ℝ × ℝ) × ℝ → ℝ := fun p => p.2 + tau p.1 * (xi p - p.2)
  have hP : Qn ℝ ∞ P :=
    contDiff_snd.add (aix (fun p => xi p - p.2) ((hxi.mono hJV).sub contDiffOn_snd))
  have ggp (z : ℝ × ℝ) (hz : z ∉ J) (u : ℝ) : P (z, u) = u := by
    simp only [P, ggA z (fun h => hz (hKJ h)), zero_mul, add_zero]
  have ggK (z : ℝ × ℝ) (u : ℝ) (hu : L ≤ |u|) : P (z, u) = u := by
    by_cases hz : z ∈ J
    · have hc := kxV z (hJN z hz).2 u (by dsimp [L] at hu; linarith)
      simp only [P, hc.2.1, sub_self, mul_zero, add_zero]
    · exact ggp z hz u
  have hPpos (z : ℝ × ℝ) (u : ℝ) : 0 < deriv (fun v => P (z, v)) u := by
    by_cases hz : z ∈ J
    · have hdx := hder z u (iJ z hz u).1
      have hdP : Ja (fun v => P (z, v))
          (1 + tau z * (D (z, u) - 1)) u := by
        convert! (hasDerivAt_id u).add ((hdx.sub (hasDerivAt_id u)).const_mul (tau z))
      rw [hdP.deriv]
      convert iId (iJ z hz u).2.1 (nrK z) using 1
      ring
    · have heq : (fun v => P (z, v)) = id := funext (ggp z hz)
      rw [heq, deriv_id]
      exact zero_lt_one
  have f5L (z : ℝ × ℝ) : Surjective (fun u => P (z, u)) := by
    apply f3u
      (hP.continuous.comp (continuous_const.prodMk continuous_id)) (-L) L
    intro u hu
    apply ggK
    rcases hu with hl | hr
    · exact (by linarith : L ≤ -u).trans (neg_le_abs u)
    · exact hr.trans (le_abs_self u)
  let cXt := ez5 hP hPpos f5L
  have ggL (p : (ℝ × ℝ) × ℝ) : cXt p = (p.1, P p) :=
    mr7 hP hPpos f5L p
  have nrL (p : (ℝ × ℝ) × ℝ) : (cXt.symm p).1 = p.1 := by
    have h := congrArg Prod.fst (cXt.apply_symm_apply p)
    simpa only [ggL] using h
  let G : (ℝ × ℝ) × ℝ → ℝ := fun p => (cXt.symm p).2
  have hG : Qn ℝ ∞ G := cXt.symm.contDiff.snd
  have bU0 (z : ℝ × ℝ) (u : ℝ) : P (z, G (z, u)) = u := by
    have h := congrArg Prod.snd (cXt.apply_symm_apply (z, u))
    rw [ggL] at h
    have hp : cXt.symm (z, u) = (z, G (z, u)) := Prod.ext (nrL _) rfl
    rw [hp] at h
    exact h
  have i60 (z : ℝ × ℝ) (u : ℝ) : G (z, P (z, u)) = u := by
    have h := congrArg Prod.snd (cXt.symm_apply_apply (z, u))
    rw [ggL] at h
    exact h
  have dh4 (z : ℝ × ℝ) (u : ℝ) (hu : L ≤ |u|) : G (z, u) = u := by
    simpa only [ggK z u hu] using i60 z u
  let g : (ℝ × ℝ) × ℝ → ℝ := fun p => tau p.1 * eta (p.1, G p)
  have hg : Qn ℝ ∞ g := aix (fun p => eta (p.1, G p))
    (jh.comp (contDiff_fst.prodMk hG).contDiffOn (fun p hp => (iJ p.1 hp.1 _).1))
  have fHJ (p : (ℝ × ℝ) × ℝ) : |g p| < A := by
    by_cases hz : p.1 ∈ J
    · simp only [g, abs_mul, abs_of_nonneg (nrK p.1).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (nrK p.1).2).trans_lt
        (iJ p.1 hz (G p)).2.2
    · simp only [g, ggA p.1 (fun h => hz (hKJ h)), zero_mul, abs_zero]
      exact hA
  have ehJ (z : ℝ × ℝ) (u : ℝ) (hu : z ∉ K ∨ L ≤ |u|) : g (z, u) = 0 := by
    rcases hu with hz | hu
    · simp only [g, ggA z hz, zero_mul]
    · by_cases hz : z ∈ J
      · have hc := kxV z (hJN z hz).2 u (by dsimp [L] at hu; linarith)
        simp only [g, dh4 z u hu, hc.2.2, mul_zero]
      · simp only [g, ggA z (fun h => hz (hKJ h)), zero_mul]
  obtain ⟨F, hF, hFi, hQ, b9W, nrM, nrN⟩ :=
    rUc T hK (fun z hz => (hJN z (hKJ hz)).2)
      hA hAw hL hs apA hT hInv g hg fHJ ehJ
  refine ⟨r, hr, F, hF, hFi, hQ, b9W, ?_, ?_⟩
  · intro z a8G x
    apply nrM z ?_ x
    intro u
    by_cases hz : z ∈ J
    · have hc := aM4 z (hJN z hz).2 (G (z, u)) (a8G _)
      simp only [g, hc.2.2, mul_zero]
    · exact ehJ z u (Or.inl (fun h => hz (hKJ h)))
  · intro t ht s hsr
    let z : ℝ × ℝ := (t, s)
    have hzK : z ∈ K := by
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
        ⟨by linarith [hsr.1], by linarith [hsr.2]⟩⟩
    have hzJ := hKJ hzK
    have hzU := (hJN z hzJ).2
    have btj : tau z = 1 := cnl t s ht hsr
    have hPxi (v : ℝ) : P (z, v) = xi (z, v) := by
      dsimp only [P]
      rw [btj]
      ring
    have afT (u : ℝ) : F z (C ((t, s0), u)) = C (z, G (z, u)) := by
      have hp : H (z, G (z, u)) ∈ T.target := (iJ z hzJ _).1
      have nrO : (T.symm (H (z, G (z, u)))).1 = z := by
        have h := congrArg Prod.fst (T.right_inv hp)
        simpa only [apA, H] using h
      have hxiG : xi (z, G (z, u)) = u := by
        rw [← hPxi]
        exact bU0 z u
      have aEK : g (z, u) = eta (z, G (z, u)) := by
        simp only [g, btj, one_mul]
      have hinv : T.symm (H (z, G (z, u))) = (z, (u, g (z, u))) := by
        exact Prod.ext nrO (Prod.ext hxiG aEK.symm)
      have hout : (T (z, (u, g (z, u)))).2 = C (z, G (z, u)) := by
        rw [← hinv]
        exact congrArg Prod.snd (T.right_inv hp)
      have h := nrN z hzU u
      rw [hzero] at h
      exact h.trans hout
    apply Subset.antisymm
    · rintro _ ⟨u, rfl⟩
      exact ⟨G (z, u), (afT u).symm⟩
    · rintro _ ⟨u, rfl⟩
      refine ⟨P (z, u), ?_⟩
      change F z (C ((t, s0), P (z, u))) = C (z, u)
      rw [afT, i60]
end PoincareMT.M25.abJ
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M25.abJ
variable {E F M : Type*} [Qd E] [Qh ℝ E]
variable [Qd F] [Qh ℝ F]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable [Qb M] [Qe E M] [Qf 𝓘(ℝ, E) ∞ M]
variable [Nonempty M]
theorem adqG (ψ : M × ℝ → F) {U : Set (M × ℝ)} (hU : IsOpen U)
    (hψ : Qk (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ ψ U)
    (hi : InjOn ψ U)
    (hd : ∀ p ∈ U, Function.Injective
      (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ψ p))
    (hdim : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ F) :
    ∃ e : Qg (M × ℝ) F, (e : M × ℝ → F) = ψ ∧
      e.source = U ∧ e.target = ψ '' U ∧
      Qk 𝓘(ℝ, F) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target := by
  let : Qe (E × ℝ) (M × ℝ) := prodChartedSpace E M ℝ ℝ
  let : Qf 𝓘(ℝ, E × ℝ) ∞ (M × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod M ℝ
  have hf : Qk 𝓘(ℝ, E × ℝ) 𝓘(ℝ, F) ∞ ψ U := by
    rwa [modelWithCornersSelf_prod]
  have hb (p : M × ℝ) (hp : p ∈ U) :
      Function.Bijective (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, F) ψ p) := by
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, F) ψ p) := by
      change Function.Injective
        (fun v : E × ℝ => (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, F) ψ p) v : E × ℝ → F)
      rw [modelWithCornersSelf_prod]
      exact hd p hp
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, F) ψ p).toLinearMap) hdim).mp hinj⟩
  let e := g1C ψ hU hf hb hi
  refine ⟨e, rfl, rfl, rfl, ?_⟩
  have he := adqH ψ hU hf hb hi
  rwa [modelWithCornersSelf_prod] at he
end PoincareMT.M25.abJ
end
section
open Set
open scoped ContDiff NNReal Manifold
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qd E] [Qh ℝ E]
variable [FiniteDimensional ℝ E]
variable (f : E → E) {K L : ℝ≥0}
variable (hK : LipschitzWith K f) (hL : ∀ x, ‖f x‖ ≤ L)
theorem adrm {d : ℝ}
    (aa9 : Qp ℝ ∞ (fun p : E × ℝ => bxa f hK hL p.1 p.2)
      (univ ×ˢ Ioo (-d) d)) (n : ℕ) (p : E × ℝ) (hp : p.2 ∈ Ioo (-d) d) :
    ContDiffAt ℝ ∞ (fun q : E × ℝ => bxa f hK hL q.1 ((n : ℝ) * q.2)) p := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, fzU] using contDiffAt_fst
  | succ n ih =>
    have o9 : ContDiffAt ℝ ∞
        (fun q : E × ℝ => bxa f hK hL q.1 q.2)
        (bxa f hK hL p.1 ((n : ℝ) * p.2), p.2) :=
      aa9.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hp⟩)
    have hcomp := o9.comp p (ih.prodMk contDiffAt_snd)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      ns2] using hcomp
theorem adqY {d : ℝ} (hd : 0 < d)
    (aa9 : Qp ℝ ∞ (fun p : E × ℝ => bxa f hK hL p.1 p.2)
      (univ ×ˢ Ioo (-d) d)) :
    Qn ℝ ∞ (fun p : E × ℝ => bxa f hK hL p.1 p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  obtain ⟨n, hn⟩ := exists_nat_gt (|p.2| / d)
  have hn0 : 0 < (n : ℝ) := (div_nonneg (abs_nonneg p.2) hd.le).trans_lt hn
  have cQ : p.2 / (n : ℝ) ∈ Ioo (-d) d := by
    apply abs_lt.mp
    rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
    have hbound := (div_lt_iff₀ hd).mp hn
    nlinarith
  have adrn := adrm f hK hL aa9 n (p.1, p.2 / n) cQ
  have hcomp := adrn.comp p (contDiffAt_fst.prodMk (contDiffAt_snd.div_const (n : ℝ)))
  have jg (q : E × ℝ) : (n : ℝ) * (q.2 / n) = q.2 := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ q.2 hn0.ne']
  simpa only [Function.comp_def, jg] using hcomp
end PoincareMT.M25.abJ
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.aaz
variable {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qr M] [Qx M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {ε : ℝ}
theorem fhQ (C : aaz g ε)
    {i : ℤ} (hi : i ∈ C.shape.active) (J : Finset ℤ)
    (hJ : ∀ j ∈ J, j ∈ C.shape.active ∧ i < j)
    {b : ℝ} (hb : -ε⁻¹ < b) :
    ∃ a ∈ Ioo (-ε⁻¹) b, ∀ j ∈ J,
      Disjoint (C.b9 j).carrier ((C.b9 i).region (-ε⁻¹) a) := by
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨a, ha, hab⟩ := exists_between hb
    exact ⟨a, ⟨ha, hab⟩, by simp⟩
  | @insert j J hj ih =>
    obtain ⟨a, ha, kO⟩ := ih (fun k hk => hJ k (Finset.mem_insert_of_mem hk))
    obtain ⟨s, hs, hdisj⟩ := C.bcp i hi j
      (hJ j (Finset.mem_insert_self _ _)).1 (hJ j (Finset.mem_insert_self _ _)).2
    refine ⟨min a s, ⟨lt_min ha.1 hs.1, (min_le_left _ _).trans_lt ha.2⟩, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · apply hdisj.mono_right
      intro x hx
      exact ⟨hx.1, hx.2.1, hx.2.2.trans_le (min_le_right _ _)⟩
    · apply (kO k hk).mono_right
      intro x hx
      exact ⟨hx.1, hx.2.1, hx.2.2.trans_le (min_le_left _ _)⟩
end PoincareMT.aaz
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
def advI : Prop :=
  ∀ (_h76 : qK8.{u})
    (_h77 : rXb.{u})
    (_h75 : ggV.{u})
    (_h78 : rXa.{u}),
    gNu.{u}
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
set_option linter.style.haveILetI false
theorem advG : rXa.{u} := by
  intro M _ _ _ _ _ _ P S T bnV
  letI : Qb S.model := S.az6
  letI : Qe (Qa ℝ (Fin 3)) S.model := S.aEV
  letI : Qf (𝓡 3) ∞ S.model := S.aKT
  letI : T2Space S.model := S.mCF
  letI : SecondCountableTopology S.model := S.mCG
  letI : CompactSpace S.model := S.bSX
  letI : Jj S.model := T.kyy
  rcases bnV S.model with ⟨d⟩
  exact ⟨{ identification := S.iLT.trans d.toHomeomorph }⟩
end PoincareMT
end
section
noncomputable section
open Set Metric
open scoped Topology
namespace Poincare.Manifold.kG
private abbrev E3 := Qa Real (Fin 3)
theorem zGB
    (A B : E3 ≃ₜ E3)
    (hdisj : Disjoint (A '' sphere (0 : E3) 1) (B '' sphere (0 : E3) 1))
    {p : E3} (hpA : p ∈ A '' sphere (0 : E3) 1) (hpB : p ∈ B '' ball (0 : E3) 1) :
    A '' closedBall (0 : E3) 1 ⊆ B '' ball (0 : E3) 1 := by
  have hconn : IsPreconnected (A '' sphere (0 : E3) 1) :=
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num [E3])
      (0 : E3) zero_le_one).isPreconnected.image A A.continuous.continuousOn
  have cW : frontier (B '' ball (0 : E3) 1) = B '' sphere (0 : E3) 1 := by
    rw [← B.image_frontier, frontier_ball _ one_ne_zero]
  have fq : A '' sphere (0 : E3) 1 ⊆ B '' ball (0 : E3) 1 := by
    apply Poincare.Topology.c3I
      (B.isOpenMap _ isOpen_ball) hconn
    · rwa [cW]
    · exact ⟨p, hpA, hpB⟩
  exact B.iIa A
    (by rw [← Module.finrank_eq_rank]; norm_num [E3]) fq
theorem zGC
    (A B : E3 ≃ₜ E3)
    (hdisj : Disjoint (A '' sphere (0 : E3) 1) (B '' sphere (0 : E3) 1))
    {p q : E3} (hpA : p ∈ A '' sphere (0 : E3) 1)
    (hpB : p ∉ B '' closedBall (0 : E3) 1)
    (hqB : q ∈ B '' sphere (0 : E3) 1)
    (hqA : q ∉ A '' closedBall (0 : E3) 1) :
    Disjoint (A '' closedBall (0 : E3) 1) (B '' closedBall (0 : E3) 1) := by
  rcases A.f26 B
    (by rw [← Module.finrank_eq_rank]; norm_num [E3]) hdisj with hd | hAB | hBA
  · exact hd
  · exact (hpB (image_mono ball_subset_closedBall
      (hAB (image_mono sphere_subset_closedBall hpA)))).elim
  · exact (hqA (image_mono ball_subset_closedBall
      (hBA (image_mono sphere_subset_closedBall hqB)))).elim
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2+1) := ⟨by simp⟩
theorem quK :
    ∃ e : Qg E2 S2,
      0 ∈ e.source ∧ e 0 = bGI ∧
      Qk (𝓡 2) (𝓡 2) ∞ e e.source ∧
      Qk (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      ∀ x ∈ e.source, height (e x) = -1-(x 0)^2+(x 1)^2 := by
  obtain ⟨Q, hQ0, hQzero, hQU, hQ, hQi, zF⟩ := zJT
  let e := Q.trans cvX
  have he (x : E2) : e x = cvX (Q x) := rfl
  have hes (x : E2) (hx : x ∈ e.source) : x ∈ Q.source := hx.1
  have het (p : S2) (hp : p ∈ e.target) : cvX.symm p ∈ Q.target := hp.2
  refine ⟨e, ⟨hQ0, hQU hQ0⟩, by rw [he, hQzero, quM], ?_, ?_, ?_⟩
  · exact mtP.comp (hQ.contMDiffOn.mono inter_subset_left)
      (fun _ hx => hx.2)
  · exact hQi.contMDiffOn.comp mtQ.contMDiffOn
      (fun p hp => het p hp)
  · intro x hx
    rw [he, zJU (hQU (hes x hx)), zF x (hes x hx)]
end Poincare.Manifold.kG.Saddle
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zKQ {p : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0) : (p : E3) 2 ≠ 1 / 2 := by
  intro hz
  have h := (c3K hp).2
  rw [hz] at h
  norm_num at h
theorem iIS {p : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0) :
    ciw ((p : E3) 2) = 0 := by
  obtain ⟨hy, hc⟩ := c3K hp
  have hn : ((p : E3) 0)^2 = 1 - ((p : E3) 2)^2 := by
    have hn := EuclideanSpace.norm_sq_eq (p : E3)
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hy] at hn
    nlinarith
  have hm : (p : E3) 0 * (2 * (p : E3) 2 - 1) = -((3 / 10) * (p : E3) 2) := by
    linarith
  have hs := congrArg (fun t : Real => t^2) hm
  rw [mul_pow, neg_sq, mul_pow, hn] at hs
  dsimp [ciw]
  nlinarith
theorem muf :
    InjOn (fun p : S2 => (p : E3) 2)
      {p | mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0} := by
  intro p hp q hq hz
  change (p : E3) 2 = (q : E3) 2 at hz
  obtain ⟨hpy, hpc⟩ := c3K hp
  obtain ⟨hqy, hqc⟩ := c3K hq
  have hn : 2 * (p : E3) 2 - 1 ≠ 0 := by
    intro he
    exact zKQ hp (by linarith)
  have hx : (p : E3) 0 = (q : E3) 0 := by
    rw [← hz] at hqc
    have he : ((p : E3) 0 - (q : E3) 0) * (2 * (p : E3) 2 - 1) = 0 := by
      nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hx
  · exact hpy.trans hqy.symm
  · exact hz
theorem zKR : {z : Real | ciw z = 0}.Finite := by
  let P : Polynomial Real :=
    (1 - Polynomial.X^2) * (2 * Polynomial.X - 1)^2 - Polynomial.C (9 / 100) * Polynomial.X^2
  have hP : P ≠ 0 := by
    intro hp
    have h := congrArg (Polynomial.eval (0 : Real)) hp
    norm_num [P] at h
  convert Polynomial.finite_setOfPred_isRoot hP using 1
  ext z
  simp [Polynomial.IsRoot, P, ciw]
theorem qvo :
    {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0}.Finite := by
  apply Set.Finite.of_finite_image (f := fun p : S2 => (p : E3) 2) ?_ muf
  apply zKR.subset
  rintro z ⟨p, hp, rfl⟩
  exact iIS hp
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
open Set Metric
open scoped ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E2 := Qa Real (Fin 2)
def a0b (z : Real) : Real := Real.sqrt (1 - z^2)
def b2O (z : Real) (q : E2) : Real :=
  Real.sqrt (1 - (z + q 0)^2 - (q 1)^2)
def eAf (z : Real) (q : E2) : Real :=
  1 + (z + q 0) - (z + q 0)^2 - (3 / 10) * b2O z q
def dWz (z : Real) (q : E2) : Real :=
  1 - (3 / 10) / (a0b (z + q 0) + a0b z) -
    (3 / 10) * z * (2*z + q 0) /
      (a0b z * (a0b (z + q 0) + a0b z)^2)
def gOG (z : Real) (q : E2) : Real :=
  (3 / 10) / (a0b (z + q 0) + b2O z q)
def bhL (z : Real) : Set E2 :=
  {q | 0 < 1 - (z + q 0)^2 - (q 1)^2}
theorem qvh (z : Real) : IsOpen (bhL z) := by
  apply isOpen_lt continuous_const
  fun_prop
theorem zKy {z : Real}
    (hz : 0 < 1 - z^2)
    (aqb : a0b z * (2*z - 1) = (3 / 10) * z)
    {q : E2} (hq : q ∈ bhL z) :
    eAf z q = eAf z 0 - dWz z q * (q 0)^2 +
      gOG z q * (q 1)^2 := by
  let R := a0b (z + q 0)
  let R₀ := a0b z
  let T := b2O z q
  have hR₀ : 0 < R₀ := Real.sqrt_pos.mpr hz
  have hT : 0 < T := Real.sqrt_pos.mpr hq
  have hrad : 0 < 1 - (z + q 0)^2 := by
    have h := hq
    change 0 < 1 - (z + q 0)^2 - (q 1)^2 at h
    nlinarith [sq_nonneg (q 1)]
  have hR : 0 < R := Real.sqrt_pos.mpr hrad
  have hR₂ : R^2 = 1 - (z + q 0)^2 := Real.sq_sqrt hrad.le
  have mt6 : R₀^2 = 1 - z^2 := Real.sq_sqrt hz.le
  have hT₂ : T^2 = 1 - (z + q 0)^2 - (q 1)^2 := Real.sq_sqrt hq.le
  have hsum : R + R₀ ≠ 0 := ne_of_gt (add_pos hR hR₀)
  have mt7 : R + T ≠ 0 := ne_of_gt (add_pos hR hT)
  have hdiff : R₀ - R = (2*z + q 0) * q 0 / (R + R₀) := by
    apply (eq_div_iff hsum).mpr
    nlinarith [hR₂, mt6]
  have iIR : R - T = (q 1)^2 / (R + T) := by
    apply (eq_div_iff mt7).mpr
    nlinarith [hR₂, hT₂]
  have hc : 1 - 2*z = -(3 / 10) * z / R₀ := by
    apply (eq_div_iff hR₀.ne').mpr
    change a0b z * (2*z - 1) = (3 / 10) * z at aqb
    dsimp [R₀]
    nlinarith [aqb]
  have hquot : (3 / 10 : Real) * (2*z + q 0) / (R + R₀) - (3 / 10) * z / R₀ =
      (3 / 10) * q 0 / (R + R₀) + (3 / 10) * z * (R₀ - R) / (R₀ * (R + R₀)) := by
    field_simp
    ring
  have h1 : eAf z q - eAf z 0 =
      q 0 * ((1 - 2*z) - q 0 + (3 / 10) * (2*z + q 0) / (R + R₀)) +
        (3 / 10) * (q 1)^2 / (R + T) := by
    have mt8 : T = R₀ - (2*z + q 0)*q 0/(R + R₀) - (q 1)^2/(R + T) := by
      linarith [hdiff, iIR]
    change (1 + (z + q 0) - (z + q 0)^2 - (3 / 10)*T) -
      (1 + (z + (0 : E2) 0) - (z + (0 : E2) 0)^2 -
        (3 / 10)*b2O z 0) = _
    have hzero : b2O z 0 = R₀ := by simp [b2O, R₀, a0b]
    rw [hzero]
    conv_lhs => rw [mt8]
    simp only [PiLp.zero_apply, add_zero]
    ring
  have xg : eAf z q - eAf z 0 =
      -dWz z q * (q 0)^2 + gOG z q * (q 1)^2 := by
    rw [h1, hc]
    have mt9 : -(3 / 10 : Real)*z/R₀ - q 0 + (3 / 10)*(2*z+q 0)/(R+R₀) =
        -q 0 + ((3 / 10)*(2*z+q 0)/(R+R₀) - (3 / 10)*z/R₀) := by ring
    rw [mt9, hquot, hdiff]
    change _ = -(1 - (3 / 10)/(R+R₀) - (3 / 10)*z*(2*z+q 0)/(R₀*(R+R₀)^2))*
      (q 0)^2 + ((3 / 10)/(R+T))*(q 1)^2
    field_simp
    ring
  linarith
theorem dnu {z : Real} (hz : 0 < 1 - z^2) :
    Qp Real ∞ (dWz z) (bhL z) ∧
      Qp Real ∞ (gOG z) (bhL z) := by
  have hR₀ : 0 < a0b z := Real.sqrt_pos.mpr hz
  have hR (q : E2) (hq : q ∈ bhL z) : 0 < a0b (z + q 0) := by
    apply Real.sqrt_pos.mpr
    change 0 < 1 - (z + q 0)^2 - (q 1)^2 at hq
    nlinarith [sq_nonneg (q 1)]
  have hT (q : E2) (hq : q ∈ bhL z) : 0 < b2O z q :=
    Real.sqrt_pos.mpr hq
  have hRs : Qp Real ∞ (fun q : E2 => a0b (z + q 0)) (bhL z) := by
    apply (show ContDiffOn Real ∞ (fun q : E2 => 1 - (z + q 0)^2) _ by fun_prop).sqrt
    exact fun q hq => ne_of_gt (Real.sqrt_pos.mp (hR q hq))
  have hTs : Qp Real ∞ (b2O z) (bhL z) := by
    apply (show ContDiffOn Real ∞ (fun q : E2 => 1 - (z + q 0)^2 - (q 1)^2) _ by fun_prop).sqrt
    exact fun q hq => ne_of_gt (Real.sqrt_pos.mp (hT q hq))
  constructor
  · unfold dWz
    apply (contDiffOn_const.sub (contDiffOn_const.div
      (hRs.add contDiffOn_const) (fun q hq => ne_of_gt (add_pos (hR q hq) hR₀)))).sub
    apply (show ContDiffOn Real ∞ (fun q : E2 => (3 / 10)*z*(2*z+q 0)) _ by fun_prop).div
      (contDiffOn_const.mul ((hRs.add contDiffOn_const).pow 2))
    intro q hq
    exact mul_ne_zero hR₀.ne' (pow_ne_zero _ (ne_of_gt (add_pos (hR q hq) hR₀)))
  · exact contDiffOn_const.div (hRs.add hTs) (fun q hq => ne_of_gt (add_pos (hR q hq) (hT q hq)))
theorem zKz {z : Real} (hl : (3 / 5 : Real) < z) (hu : z < 5 / 8) :
    0 < dWz z 0 := by
  have hz : 0 < 1 - z^2 := by nlinarith
  have hR : 0 < a0b z := Real.sqrt_pos.mpr hz
  have f3O : (a0b z)^2 = 1-z^2 := Real.sq_sqrt hz.le
  have b2d : (3 / 4 : Real) < a0b z := by nlinarith
  have bav : (3 / 10 : Real) < 2 * (a0b z)^3 := by
    have hs : (3 / 4 : Real)^2 < (a0b z)^2 := by nlinarith
    have hm := mul_lt_mul_of_pos_left hs hR
    nlinarith
  have heq : dWz z 0 = 1 - (3 / 10)/(2*(a0b z)^3) := by
    simp only [dWz, PiLp.zero_apply, add_zero]
    field_simp
    nlinarith [f3O]
  rw [heq]
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr bav)
theorem zKA {z : Real} {q : E2} (hq : q ∈ bhL z) :
    0 < gOG z q :=
  div_pos (by norm_num) (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hq))
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
open Set Metric
namespace Poincare.Manifold.kG.Reverse
theorem qzP
    {E : Type*} [Qd E] [Qh Real E]
    (B : E ≃ₜ E) {C : Set E} (hC : IsPreconnected C)
    (kO : Disjoint C (B '' sphere (0 : E) 1))
    (hpoint : (C ∩ (B '' closedBall (0 : E) 1)ᶜ).Nonempty) :
    C ⊆ (B '' closedBall (0 : E) 1)ᶜ := by
  apply Poincare.Topology.c3I
    (B.isClosedMap _ isClosed_closedBall).isOpen_compl hC _ hpoint
  rwa [frontier_compl, ← B.image_frontier,
    frontier_closedBall (0 : E) (by norm_num : (1 : Real) ≠ 0)]
end Poincare.Manifold.kG.Reverse
end
section
open Set Metric
namespace Poincare.Manifold.kG.Reverse
theorem mvH
    {E V : Type*} [Qd E] [Qh Real E] [ProperSpace E]
    [Qd V] [Qh Real V]
    (B : E ≃ₜ E) (p : E → V) (hp : Qs p) (hpo : IsOpenMap p)
    {c : Real} (hc : 0 ≤ c)
    (fq : ∀ y ∈ B '' sphere (0 : E) 1, ‖p y‖ ≤ c) :
    ∀ y ∈ B '' closedBall (0 : E) 1, ‖p y‖ ≤ c := by
  have hK : Qm (B '' closedBall (0 : E) 1) :=
    (isCompact_closedBall 0 1).image B.continuous
  have hne : (B '' closedBall (0 : E) 1).Nonempty :=
    ⟨B 0, mem_image_of_mem B (by simp)⟩
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne hp.norm.continuousOn
  suffices hzc : ‖p z‖ ≤ c by
    intro y hy
    exact (hmax hy).trans hzc
  by_contra hn
  have hpos : 0 < ‖p z‖ := hc.trans_lt (lt_of_not_ge hn)
  have fLZ : z ∈ B '' ball (0 : E) 1 := by
    obtain ⟨x, hx, rfl⟩ := hz
    refine mem_image_of_mem B (mem_ball_zero_iff.mpr ?_)
    have hle := mem_closedBall_zero_iff.mp hx
    by_contra hnot
    have heq : ‖x‖ = 1 := le_antisymm hle (le_of_not_gt hnot)
    exact hn (fq _ (mem_image_of_mem B (mem_sphere_zero_iff_norm.mpr heq)))
  have hopen : IsOpen (p '' (B '' ball (0 : E) 1)) :=
    hpo _ (B.isOpenMap _ isOpen_ball)
  obtain ⟨ε, hε, b4e⟩ := Metric.isOpen_iff.mp hopen _ (mem_image_of_mem p fLZ)
  let a : Real := 1 + ε / (2 * ‖p z‖)
  have ha : 0 < a := by dsimp [a]; positivity
  have cyd : ε / (2 * ‖p z‖) * ‖p z‖ = ε / 2 := by field_simp
  have iJ : a • p z ∈ ball (p z) ε := by
    rw [mem_ball, dist_eq_norm, show a • p z - p z = (a - 1) • p z by
      rw [sub_smul, one_smul]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ a - 1 by
      dsimp [a]
      linarith [div_pos hε (mul_pos (by norm_num : (0 : Real) < 2) hpos)])]
    dsimp [a]
    rw [add_sub_cancel_left, cyd]
    linarith
  obtain ⟨w, hw, heq⟩ := b4e iJ
  have hle := hmax ((image_mono ball_subset_closedBall) hw)
  change ‖p w‖ ≤ ‖p z‖ at hle
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hle
  dsimp [a] at hle
  rw [add_mul, one_mul, cyd] at hle
  linarith
end Poincare.Manifold.kG.Reverse
end
section
open Set Metric Function Filter
open scoped Topology ContDiff
namespace Poincare.Manifold.kG.Plane
theorem qoI
    {E : Type*} [Qd E] [Qh ℝ E]
    (e : ℂ ≃ₗᵢ[ℝ] E) (a : ℝ) (x : E) (m : ℤ) :
    ccB e (a + (m : ℝ) * (2 * Real.pi), x) =
      ccB e (a, x) + (m : ℝ) * (2 * Real.pi) := by
  have zW : Circle.exp (-(a + (m : ℝ) * (2 * Real.pi))) = Circle.exp (-a) := by
    rw [show -(a + (m : ℝ) * (2 * Real.pi)) = -a - (m : ℝ) * (2 * Real.pi) by ring]
    exact Circle.periodic_exp.sub_int_mul_eq m
  simp only [ccB, zW]
  ring
theorem zwq
    {E : Type*} [Qd E] [InnerProductSpace ℝ E]
    (e : ℂ ≃ₗᵢ[ℝ] E) (q0 : sphere (0 : E) 1)
    (T : Qg (ℝ × E) (ℝ × E))
    (hInv : Qp ℝ ∞ T.symm T.target)
    (hx : ∀ y ∈ T.target, (T.symm y).2 ≠ 0)
    {K : Set ℝ} (γ : ℝ → ℝ → E)
    (hγ : Qn ℝ ∞ (fun p : ℝ × ℝ => γ p.1 p.2))
    (hper : ∀ z, Periodic (γ z) (2 * Real.pi))
    (hdom : ∀ z ∈ K, ∀ s ∈ Icc 0 (2 * Real.pi),
      ((z, s), γ z s) ∈ cKP e q0 T)
    (hpos : ∀ z ∈ K, ∀ s ∈ Icc 0 (2 * Real.pi),
      0 < fderiv ℝ (fun y : E => bBc e q0 T ((z, s), y))
        (γ z s) (deriv (γ z) s)) :
    let F : ℝ × ℝ → ℝ := fun p => bBc e q0 T (p, γ p.1 p.2)
    Qp ℝ ∞ F (K ×ˢ univ) ∧
      (∀ z s, F (z, s + 2 * Real.pi) = F (z, s) + 2 * Real.pi) ∧
      ∀ z ∈ K, ∀ s, 0 < deriv (fun t => F (z, t)) s := by
  let F : ℝ × ℝ → ℝ := fun p => bBc e q0 T (p, γ p.1 p.2)
  change Qp ℝ ∞ F (K ×ˢ univ) ∧
    (∀ z s, F (z, s + 2 * Real.pi) = F (z, s) + 2 * Real.pi) ∧
    ∀ z ∈ K, ∀ s, 0 < deriv (fun t => F (z, t)) s
  have hshift (z s : ℝ) (m : ℤ) :
      F (z, s + (m : ℝ) * (2 * Real.pi)) = F (z, s) + (m : ℝ) * (2 * Real.pi) := by
    change ccB e
      (s + (m : ℝ) * (2 * Real.pi),
        (bUw q0 T (z, γ z (s + (m : ℝ) * (2 * Real.pi))) : E)) = _
    rw [(hper z).int_mul m s]
    exact qoI e s _ m
  have dO0 (s : ℝ) : ∃ m : ℤ, s - (m : ℝ) * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
    let m : ℤ := ⌊s / (2 * Real.pi)⌋
    have hτ : 0 < 2 * Real.pi := by positivity
    have hlo : (m : ℝ) * (2 * Real.pi) ≤ s := (le_div_iff₀ hτ).mp (Int.floor_le _)
    have hhi : s < ((m : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ hτ).mp (Int.lt_floor_add_one _)
    exact ⟨m, ⟨by linarith, by nlinarith⟩⟩
  have kL (z : ℝ) (hz : z ∈ K) (s : ℝ) :
      ((z, s), γ z s) ∈ cKP e q0 T := by
    obtain ⟨m, hm⟩ := dO0 s
    have zW : Circle.exp (-(s - (m : ℝ) * (2 * Real.pi))) = Circle.exp (-s) := by
      rw [show -(s - (m : ℝ) * (2 * Real.pi)) = -s + (m : ℝ) * (2 * Real.pi) by ring]
      exact Circle.periodic_exp.int_mul m (-s)
    have h := hdom z hz (s - (m : ℝ) * (2 * Real.pi)) hm
    simp only [cKP, mem_ofPred_eq,
      (hper z).sub_int_mul_eq m, zW] at h
    exact h
  obtain ⟨hV, hA⟩ := f2J e q0 T hInv hx
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have anc : Qn ℝ ∞ (fun p : ℝ × ℝ => (p, γ p.1 p.2)) :=
      contDiff_id.prodMk hγ
    exact ((hA.contDiffAt (hV.mem_nhds (kL p.1 hp.1 p.2))).comp p
      anc.contDiffAt).contDiffWithinAt
  · intro z s
    simpa only [Int.cast_one, one_mul] using hshift z s 1
  · intro z hz s
    obtain ⟨m, hm⟩ := dO0 s
    let r := s - (m : ℝ) * (2 * Real.pi)
    let D := fderiv ℝ (fun y : E => bBc e q0 T ((z, r), y))
      (γ z r) (deriv (γ z) r)
    have hγz : Qn ℝ ∞ (γ z) := hγ.comp (contDiff_const.prodMk contDiff_id)
    have hr : Ja (fun t => F (z, t)) D r :=
      zEi e q0 T hInv hx (γ z) z r
        (hγz.differentiable (by simp) r) (hdom z hz r hm)
    have b5g : Ja
        (fun t => F (z, t - (m : ℝ) * (2 * Real.pi)) + (m : ℝ) * (2 * Real.pi)) D s := by
      convert! (hr.scomp s ((hasDerivAt_id s).sub_const ((m : ℝ) * (2 * Real.pi)))).add_const
        ((m : ℝ) * (2 * Real.pi)) using 1
      simp only [one_smul]
    have heq (t : ℝ) : F (z, t) =
        F (z, t - (m : ℝ) * (2 * Real.pi)) + (m : ℝ) * (2 * Real.pi) := by
      simpa only [sub_add_cancel] using hshift z (t - (m : ℝ) * (2 * Real.pi)) m
    have hd : Ja (fun t => F (z, t)) D s :=
      b5g.congr_of_eventuallyEq (Eventually.of_forall heq)
    rw [hd.deriv]
    exact hpos z hz r hm
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qd E] [Qh ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {p : Polygon E n}
theorem amq.iGX (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) {x : E} (hx : x ∉ p.boundary ℝ) :
    frontier (connectedComponentIn (p.boundary ℝ)ᶜ x) = p.boundary ℝ := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) hp.three_le
  exact (hp.qsh hdim).iGX
    (msh p) (msi p hn) hx
theorem amq.zFP (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) :
    ∃ a ∉ p.boundary ℝ, ∃ b ∉ p.boundary ℝ,
      connectedComponentIn (p.boundary ℝ)ᶜ a ≠ connectedComponentIn (p.boundary ℝ)ᶜ b ∧
        connectedComponentIn (p.boundary ℝ)ᶜ a ∪ connectedComponentIn (p.boundary ℝ)ᶜ b =
          (p.boundary ℝ)ᶜ := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) hp.three_le
  exact (hp.qsh hdim).zwF
    (msh p) (msi p hn)
    (hp.msA hdim)
theorem amq.zFQ (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) :
    ∃ U V : Set E, IsOpen U ∧ IsOpen V ∧ Jk U ∧ Jk V ∧
      Disjoint U V ∧ U ∪ V = (p.boundary ℝ)ᶜ ∧ Bornology.IsBounded U ∧
      ¬ Bornology.IsBounded V ∧ frontier U = p.boundary ℝ ∧ frontier V = p.boundary ℝ := by
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, hdim]
    norm_num
  obtain ⟨x, hx, dfa, hbounded⟩ :=
    zFL hrank (zEP p)
  obtain ⟨a, ha, b, hb, hne, hcover⟩ := hp.zFP hdim
  let K := connectedComponentIn (p.boundary ℝ)ᶜ
  let P (U V : Set E) : Prop :=
    IsOpen U ∧ IsOpen V ∧ Jk U ∧ Jk V ∧
      Disjoint U V ∧ U ∪ V = (p.boundary ℝ)ᶜ ∧ Bornology.IsBounded U ∧
      ¬ Bornology.IsBounded V ∧ frontier U = p.boundary ℝ ∧ frontier V = p.boundary ℝ
  change ∃ U V, P U V
  have hopen (z : E) : IsOpen (K z) :=
    (msh p).isOpen_compl.connectedComponentIn
  have abf {z : E} (hz : z ∉ p.boundary ℝ) : Jk (K z) :=
    (hopen z).isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hz)
  have c7f (a b : E) (ha : a ∉ p.boundary ℝ) (hb : b ∉ p.boundary ℝ)
      (hne : K a ≠ K b) (hcover : K a ∪ K b = (p.boundary ℝ)ᶜ)
      (h6f : K b = K x) : P (K a) (K b) := by
    have hane : K a ≠ K x := by rwa [← h6f]
    refine ⟨hopen a, hopen b, abf ha, abf hb, ?_, hcover,
      hbounded a ha hane, ?_, hp.iGX hdim ha,
      hp.iGX hdim hb⟩
    · exact Set.disjoint_left.mpr fun z hza hzb =>
        hne ((connectedComponentIn_eq hza).trans (connectedComponentIn_eq hzb).symm)
    · rw [h6f]
      exact dfa
  have bci : x ∈ K a ∪ K b := hcover.symm ▸ hx
  rcases bci with hxa | hxb
  · exact ⟨K b, K a, c7f b a hb ha hne.symm
      ((union_comm (K b) (K a)).trans hcover) (connectedComponentIn_eq hxa)⟩
  · exact ⟨K a, K b, c7f a b ha hb hne hcover (connectedComponentIn_eq hxb)⟩
end Poincare.Manifold.kG.Plane
end
section
open Set Function
namespace Poincare.Manifold.kG.Plane
variable {n : ℕ} [NeZero n]
theorem zuV (j k : ℤ) :
    aFV n (j + k) = aFV n j + aFV n k := by
  apply Fin.ext
  change ((j + k) % (n : ℤ)).toNat =
    (((j % (n : ℤ)).toNat + (k % (n : ℤ)).toNat) % n)
  apply Int.ofNat_inj.mp
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [Int.natCast_emod, Int.natCast_add,
    Int.toNat_of_nonneg (Int.emod_nonneg (j + k) hn),
    Int.toNat_of_nonneg (Int.emod_nonneg j hn),
    Int.toNat_of_nonneg (Int.emod_nonneg k hn)]
  exact Int.add_emod j k n
variable {E : Type*} [Qd E] [Qh ℝ E]
def dGG (p : Polygon E n) (a : Fin n) : Polygon E n := ⟨fun i => p (i + a)⟩
theorem amq.zuW {p : Polygon E n} (hp : amq p) (a : Fin n) :
    amq (dGG p a) := by
  have u6 (i : Fin n) : (dGG p a).edgeSet ℝ i = p.edgeSet ℝ (i + a) := by
    simp only [aRu, dGG, finRotate_apply]
    congr 2
    abel
  refine ⟨hp.three_le, hp.aTP.comp (add_left_injective a), ?_⟩
  intro i j hij x hx
  rw [u6, u6] at hx
  have rP := hp.bt3 (i + a) (j + a) (fun h => hij (add_right_cancel h)) hx
  simpa only [dGG, finRotate_apply, add_assoc, add_comm, add_left_comm] using rP
theorem zuX (ρ : ℝ → ℝ) (p : Polygon E n) (a : Fin n)
    (t : ℝ) :
    aL6 ρ (dGG p a) t =
      aL6 ρ p (t + (a.val : ℝ)) := by
  have hfloor : ⌊t + (a.val : ℝ) + 1 / 2⌋ = ⌊t + 1 / 2⌋ + (a.val : ℤ) := by
    rw [show t + (a.val : ℝ) + 1 / 2 = (t + 1 / 2) + (a.val : ℤ) by push_cast; ring,
      Int.floor_add_intCast]
  simp only [aL6, aFU, dGG, hfloor]
  rw [show ⌊t + 1 / 2⌋ + (a.val : ℤ) - 1 = (⌊t + 1 / 2⌋ - 1) + (a.val : ℤ) by omega,
    show ⌊t + 1 / 2⌋ + (a.val : ℤ) + 1 = (⌊t + 1 / 2⌋ + 1) + (a.val : ℤ) by omega]
  simp only [zuV, cKO, Int.cast_add, Int.cast_natCast]
  congr 1
  ring
theorem zuY (ρ : ℝ → ℝ) (p : Polygon E n) (a : Fin n) :
    range (aL6 ρ (dGG p a)) =
      range (aL6 ρ p) := by
  have hfun : aL6 ρ (dGG p a) =
      aL6 ρ p ∘ (fun t => t + (a.val : ℝ)) :=
    funext (zuX ρ p a)
  rw [hfun]
  exact (add_right_surjective (a.val : ℝ)).range_comp _
theorem zuZ {m : ℕ} (p : Polygon E (m + 4)) (k : Fin (m + 4))
    (hmid : p k = midpoint ℝ (p ((finRotate (m + 4)).symm k)) (p (finRotate (m + 4) k))) :
    dGG p (finRotate (m + 4) k) (Fin.last (m + 3)) =
      midpoint ℝ
        (dGG p (finRotate (m + 4) k) (Fin.last (m + 2)).castSucc)
        (dGG p (finRotate (m + 4) k) 0) := by
  have zu0 : (Fin.last (m + 3) : Fin (m + 4)) + 1 = 0 := by
    simpa only [finRotate_apply] using (finRotate_last (n := m + 3))
  have hlast : (Fin.last (m + 3) : Fin (m + 4)) + finRotate (m + 4) k = k := by
    rw [finRotate_apply]
    calc
      Fin.last (m + 3) + (k + 1) = (Fin.last (m + 3) + 1) + k := by abel
      _ = k := by rw [zu0, zero_add]
  have aeH : (Fin.last (m + 2)).castSucc + finRotate (m + 4) k =
      (finRotate (m + 4)).symm k := by
    apply (finRotate (m + 4)).injective
    rw [Equiv.apply_symm_apply]
    have hr : finRotate (m + 4) (Fin.last (m + 2)).castSucc = Fin.last (m + 3) :=
      finRotate_of_lt (Fin.last (m + 2)).isLt
    calc
      finRotate (m + 4) ((Fin.last (m + 2)).castSucc + finRotate (m + 4) k) =
          finRotate (m + 4) (Fin.last (m + 2)).castSucc + finRotate (m + 4) k := by
        simp only [finRotate_apply]
        abel
      _ = k := by rw [hr, hlast]
  simpa only [dGG, hlast, aeH, zero_add] using hmid
end Poincare.Manifold.kG.Plane
end
section
open Function
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qd E] [Qh ℝ E]
  {n : ℕ} [NeZero n]
theorem qnL (ρ : ℝ → ℝ) (γ : ℝ → E)
    (h : ℝ) (hγ : Periodic γ (h * (n : ℝ))) :
    aL6 ρ
      (ezs γ (fun i : Fin (n + 1) => h * (i.val : ℝ))) =
        aFU ρ (fun j : ℤ => γ (h * (j : ℝ))) := by
  unfold aL6
  congr 1
  funext j
  change γ (h * ((aFV n j).val : ℝ)) = γ (h * (j : ℝ))
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hcast : ((aFV n j).val : ℝ) = ((j % (n : ℤ) : ℤ) : ℝ) := by
    change (((j % (n : ℤ)).toNat : ℕ) : ℝ) = _
    exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg j hn)
  rw [hcast]
  have hdecomp : ((j % (n : ℤ) : ℤ) : ℝ) +
      ((j / (n : ℤ) : ℤ) : ℝ) * (n : ℝ) = (j : ℝ) := by
    exact_mod_cast Int.emod_add_ediv_mul j (n : ℤ)
  have heq : h * (j : ℝ) = h * ((j % (n : ℤ) : ℤ) : ℝ) +
      ((j / (n : ℤ) : ℤ) : ℝ) * (h * (n : ℝ)) := by
    rw [← hdecomp]
    ring
  rw [heq]
  exact ((hγ.int_mul (j / (n : ℤ))) _).symm
theorem zuU (ρ : ℝ → ℝ) (γ : ℝ → E)
    {h : ℝ} (hh : h ≠ 0) (hγ : Periodic γ (h * (n : ℝ))) :
    Periodic (fun t => aFU ρ (fun j : ℤ => γ (h * (j : ℝ))) (t / h))
      (h * (n : ℝ)) := by
  have hp := iGN ρ
    (ezs γ (fun i : Fin (n + 1) => h * (i.val : ℝ)))
  rw [qnL ρ γ h hγ] at hp
  intro t
  change aFU ρ (fun j : ℤ => γ (h * (j : ℝ))) ((t + h * (n : ℝ)) / h) = _
  rw [show (t + h * (n : ℝ)) / h = t / h + (n : ℝ) by field_simp]
  exact hp (t / h)
end Poincare.Manifold.kG.Plane
end
section
open Set Function
open scoped ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qd E] [Qh ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} [NeZero n]
theorem zuT
    {V : Type*} [Qd V] [Qh ℝ V] {K : Set V}
    (hK : Qm K) (p : V → Polygon E n)
    (hp : ∀ i, Qs (fun z => p z i))
    (bFs : ∀ z ∈ K, amq (p z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1 / 4 ∧
      ∀ δ : ℝ, 0 < δ → δ < d → ∀ ρ : ℝ → ℝ, Qn ℝ ∞ ρ →
        (∀ s, δ ≤ |s| → ρ s = |s|) →
        (∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) → (∀ s, |deriv ρ s| ≤ 1) →
        (∀ z ∈ K, InjOn (aL6 ρ (p z)) (Ico 0 (n : ℝ))) ∧
        (∀ z ∈ K, ∀ t, deriv (aL6 ρ (p z)) t ≠ 0) ∧
        ∀ z ∈ K, ∀ t, dist (aL6 ρ (p z) t)
          (anj (p z) t) < ε := by
  have hsum : Qs (fun z : V => ∑ i : Fin n, ‖p z i‖) :=
    continuous_finsetSum _ (fun i _ => (hp i).norm)
  obtain ⟨b, hb⟩ := hK.bddAbove_image hsum.continuousOn
  let B := max b 0 + 1
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hB (z : V) (hz : z ∈ K) (i : Fin n) : ‖p z i‖ ≤ B := by
    calc
      ‖p z i‖ ≤ ∑ j : Fin n, ‖p z j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (p z j)) (Finset.mem_univ i)
      _ ≤ b := hb ⟨z, hz, rfl⟩
      _ ≤ B := by dsimp [B]; linarith [le_max_left b 0]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  obtain ⟨η, hη, aBd⟩ := qnN hK
    (T := (n : ℝ)) (r := 1 / 4) (by linarith) (by norm_num) (by linarith)
    (fun z => anj (p z))
    (f2H hp).continuousOn
    (fun _ _ => qnO _)
    (fun z hz => (bFs z hz).dGH)
  obtain ⟨d, hd, aZL⟩ := exists_between
    (show 0 < min (1 / 4 : ℝ) (min ε η / (2 * B)) by positivity)
  have qnP : d < 1 / 4 := lt_of_lt_of_le aZL (min_le_left _ _)
  have zL : 2 * d * B < min ε η := by
    have h := (lt_div_iff₀ (show 0 < 2 * B by positivity)).mp
      (lt_of_lt_of_le aZL (min_le_right _ _))
    nlinarith
  refine ⟨d, hd, qnP, ?_⟩
  intro δ hδ hδd ρ hρ htail hbound hder
  have bOb : δ < 1 / 4 := hδd.trans qnP
  have kF : δ < 1 / 2 := by linarith
  have hreg (z : V) (hz : z ∈ K) := (bFs z hz).zuP
    hδ bOb htail hbound (hρ.differentiable (by simp)) hder
  have lZ (z : V) (hz : z ∈ K) (t : ℝ) :
      dist (aL6 ρ (p z) t) (anj (p z) t) < min ε η := by
    apply (mo0 (p z) hδ kF htail hbound (hB z hz) t).trans_lt
    nlinarith
  refine ⟨?_, fun z hz => (hreg z hz).2, ?_⟩
  · apply aBd (fun z => aL6 ρ (p z))
      (fun _ _ => iGN _ _)
    · intro z hz t _
      exact lt_of_lt_of_le (lZ z hz t) (min_le_right _ _)
    · intro z hz
      exact (hreg z hz).1
  · intro z hz t
    exact lt_of_lt_of_le (lZ z hz t) (min_le_left _ _)
end Poincare.Manifold.kG.Plane
end
section
open Set Function Filter
open scoped Topology ContDiff
namespace Poincare.Manifold.kG.Plane
def dGI (u v : Qa ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0
theorem zu7 {u v : Qa ℝ (Fin 2)}
    (hu : u ≠ 0) (hdet : dGI u v = 0) : ∃ r : ℝ, v = r • u := by
  dsimp [dGI] at hdet
  by_cases hu0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := by
      intro h
      apply hu
      ext i
      fin_cases i <;> simp [hu0, h]
    have hv0 : v 0 = 0 := by
      have hh : u 1 * v 0 = 0 := by rw [hu0] at hdet; nlinarith
      exact (mul_eq_zero.mp hh).resolve_left hu1
    refine ⟨v 1 / u 1, ?_⟩
    ext i
    fin_cases i <;> simp [PiLp.smul_apply, hu0, hv0, hu1]
  · refine ⟨v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · simp [PiLp.smul_apply, hu0]
    · simp only [PiLp.smul_apply, smul_eq_mul]
      change v 1 = v 0 / u 0 * u 1
      field_simp [hu0]
      nlinarith
theorem amq.zu8
    {p : Polygon (Qa ℝ (Fin 2)) 3} (hp : amq p) :
    dGI (p 1 - p 0) (p 2 - p 1) ≠ 0 := by
  intro hdet
  have hu : p 1 - p 0 ≠ 0 := by
    intro h
    exact (by decide : (1 : Fin 3) ≠ 0) (hp.aTP (sub_eq_zero.mp h))
  obtain ⟨r, hr⟩ := zu7 hu hdet
  have hcol : Collinear ℝ ({p 0, p 1, p 2} : Set (Qa ℝ (Fin 2))) := by
    apply (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mpr
    refine ⟨p 0, p 1 - p 0, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | hx
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · rw [mem_singleton_iff] at hx
      subst x
      refine ⟨r + 1, ?_⟩
      change p 2 = (r + 1) • (p 1 - p 0) + p 0
      calc
        p 2 = (p 2 - p 1) + p 1 := by module
        _ = (r + 1) • (p 1 - p 0) + p 0 := by rw [hr]; module
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · have heq := (hp.aVV 1 2).mp (by
      simpa [aRu] using h.symm.mem_segment)
    exact (by decide : ¬((1 : Fin 3) = 2 ∨ 1 = finRotate 3 2)) heq
  · have heq := (hp.aVV 2 0).mp (by
      simpa [aRu] using h.symm.mem_segment)
    exact (by decide : ¬((2 : Fin 3) = 0 ∨ 2 = finRotate 3 0)) heq
  · have heq := (hp.aVV 0 1).mp (by
      simpa [aRu] using h.symm.mem_segment)
    exact (by decide : ¬((0 : Fin 3) = 1 ∨ 0 = finRotate 3 1)) heq
theorem zu9 {ρ : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (aqC : δ < 2 / 9)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    (hder : ∀ s, |deriv ρ s| ≤ 1) (t : ℝ) :
    0 < 1 / 3 + (t * deriv ρ t - ρ t) / 2 := by
  by_cases ht : |t| ≤ δ
  · have hmul : |t * deriv ρ t| ≤ |t| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hder t) (abs_nonneg t)).trans_eq (mul_one _)
    have hlo := (abs_le.mp hmul).1
    have hρ := (hbound t).2
    linarith
  · have ht' : δ < |t| := lt_of_not_ge ht
    by_cases ht0 : 0 ≤ t
    · have hdt : δ < t := by simpa [abs_of_nonneg ht0] using ht'
      have heq : ρ =ᶠ[𝓝 t] id := by
        filter_upwards [isOpen_Ioi.mem_nhds hdt] with s hs
        have hs0 : 0 ≤ s := le_trans hδ.le hs.le
        simpa [abs_of_nonneg hs0] using htail s (by simpa [abs_of_nonneg hs0] using hs.le)
      have hd : deriv ρ t = 1 := heq.deriv_eq.trans (deriv_id t)
      rw [hd, htail t ht'.le, abs_of_nonneg ht0]
      norm_num
    · have aOw : t < 0 := lt_of_not_ge ht0
      have hdt : t < -δ := by rw [abs_of_neg aOw] at ht'; linarith
      have heq : ρ =ᶠ[𝓝 t] (fun s => -s) := by
        filter_upwards [isOpen_Iio.mem_nhds hdt] with s hs
        change s < -δ at hs
        have hs0 : s < 0 := lt_trans hs (neg_neg_of_pos hδ)
        simpa [abs_of_neg hs0] using htail s (by rw [abs_of_neg hs0]; linarith)
      have hd : deriv ρ t = -1 := heq.deriv_eq.trans (by simp)
      rw [hd, htail t ht'.le, abs_of_neg aOw]
      norm_num
theorem zva {E : Type*} [Qd E]
    [Qh ℝ E] {ρ : ℝ → ℝ} (P : ℤ → E) {δ : ℝ}
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    (hρ : Differentiable ℝ ρ) (t : ℝ) :
    Ja (aFU ρ P)
      (deriv (aIp ρ (P ⌊t + 1 / 2⌋)
        (P ⌊t + 1 / 2⌋ - P (⌊t + 1 / 2⌋ - 1))
        (P (⌊t + 1 / 2⌋ + 1) - P ⌊t + 1 / 2⌋)) (t - ⌊t + 1 / 2⌋)) t := by
  let i : ℤ := ⌊t + 1 / 2⌋
  have hlo : (i : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have hhi : t + 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have ht : t ∈ Ioo ((i : ℝ) - 1 + δ) ((i : ℝ) + 1 - δ) := by
    constructor <;> linarith
  let Γ := aIp ρ (P i) (P i - P (i - 1)) (P (i + 1) - P i)
  have hΓ := ezr (P i) (P i - P (i - 1))
    (P (i + 1) - P i) (hρ (t - i))
  have hΓ' : Ja Γ (deriv Γ (t - i)) (t - i) := hΓ.congr_deriv hΓ.deriv.symm
  have adx : Ja (fun s : ℝ => Γ (s - i)) (deriv Γ (t - i)) t := by
    simpa only [Function.comp_def, one_smul, id_eq] using
      hΓ'.scomp t ((hasDerivAt_id t).sub_const (i : ℝ))
  apply adx.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact cKN P hδ aqE htail hbound i hs
noncomputable def j5h (p : Polygon (Qa ℝ (Fin 2)) 3) :
    Qa ℝ (Fin 2) := (1 / 3 : ℝ) • (p 0 + p 1 + p 2)
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace amA
variable {X : Type*} [Qb X] {A C K : Set X}
theorem abvI
    (H : (A × Ioo (-1 : ℝ) 1) ≃ₜ C) (hC : IsOpen C)
    (hbase : ∀ a, (H (aT1 a) : X) = (a : X))
    (kH : ∀ z, (H z : X) ∈ K ↔ 0 ≤ (z.2 : ℝ))
    (hA : IsConnected A) (hAK : A ⊆ K) :
    ∃ q ∈ Kᶜ, A ⊆ frontier (connectedComponentIn Kᶜ q) ∧
      ∀ x ∈ Kᶜ,
        ((frontier (connectedComponentIn Kᶜ x) ∩ A).Nonempty ↔
          connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ q) ∧
        (connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ q →
          ∀ y ∈ C, y ∈ (connectedComponentIn Kᶜ x)ᶜ ↔ y ∈ K) := by
  let : Jd A := isConnected_iff_connectedSpace.mp hA
  let N := range (eDR H)
  have hN : IsConnected N := mZ2 H
  have hNK : N ⊆ Kᶜ := by
    rintro _ ⟨z, rfl⟩ hk
    have ht := (kH
      (z.1, ⟨z.2.val, z.2.property.1, lt_trans z.2.property.2 (by norm_num)⟩)).mp hk
    exact (not_le_of_gt z.2.property.2) ht
  obtain ⟨q, hqN⟩ := hN.nonempty
  let E := connectedComponentIn Kᶜ q
  have hNE : N ⊆ E := hN.isPreconnected.subset_connectedComponentIn hqN hNK
  have hAE : A ⊆ frontier E := by
    intro a ha
    refine ⟨closure_mono hNE (mZ3 H hbase ha), ?_⟩
    intro hai
    exact connectedComponentIn_subset Kᶜ q (interior_subset hai) (hAK ha)
  refine ⟨q, hNK hqN, hAE, ?_⟩
  intro x hx
  let U := connectedComponentIn Kᶜ x
  have abH (y : C) (hy : (y : X) ∉ K) : (y : X) ∈ N := by
    let z := H.symm y
    have hHz : (H z : X) = (y : X) := congrArg Subtype.val (H.apply_symm_apply y)
    have ht : (z.2 : ℝ) < 0 := by
      apply lt_of_not_ge
      intro hnonneg
      exact hy (hHz ▸ (kH z).mpr hnonneg)
    have hm := ga4 H z ht
    exact hHz ▸ hm
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨a, haU, haA⟩
      have haC : a ∈ C := by
        have hm := (H (aT1 (⟨a, haA⟩ : A))).property
        simpa only [hbase] using hm
      obtain ⟨y, hyC, hyU⟩ := mem_closure_iff.mp haU.1 C hC haC
      have hyE : y ∈ E := hNE (abH ⟨y, hyC⟩
        (connectedComponentIn_subset Kᶜ x hyU))
      exact (connectedComponentIn_eq hyU).trans (connectedComponentIn_eq hyE).symm
    · intro hUE
      obtain ⟨a, ha⟩ := hA.nonempty
      refine ⟨a, ?_, ha⟩
      rw [hUE]
      exact hAE ha
  · intro hUE y hyC
    constructor
    · intro hyU
      by_contra hyK
      have hyE : y ∈ E := hNE (abH ⟨y, hyC⟩ hyK)
      have hyU' : y ∈ U := by
        change y ∈ connectedComponentIn Kᶜ x
        rw [hUE]
        exact hyE
      exact hyU hyU'
    · intro hyK hyU
      exact connectedComponentIn_subset Kᶜ x hyU hyK
end amA
end
section
open Set
namespace amA
variable {X : Type*} [Qb X] {S C K R : Set X}
theorem abvP
    (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C) (hCR : C ⊆ R)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X))
    (kH : ∀ z, (H z : X) ∈ K ↔ 0 ≤ (z.2 : ℝ)) :
    ∃ G : (((Subtype.val : R → X) ⁻¹' S) × Ioo (-1 : ℝ) 1) ≃ₜ
        ((Subtype.val : R → X) ⁻¹' C),
      (∀ z, ((G z : R) : X) =
        (H (⟨((z.1 : R) : X), z.1.property⟩, z.2) : X)) ∧
      (∀ s, (G (aT1 s) : R) = (s : R)) ∧
      ∀ z, (G z : R) ∈ (Subtype.val : R → X) ⁻¹' K ↔
        0 ≤ (z.2 : ℝ) := by
  have hSR : S ⊆ R := by
    intro s hs
    have hmem := hCR (H (aT1 (⟨s, hs⟩ : S))).property
    simpa only [hbase] using hmem
  have dfw : S ⊆ range (Subtype.val : R → X) := by
    simpa only [Subtype.range_coe] using hSR
  have dyv : C ⊆ range (Subtype.val : R → X) := by
    simpa only [Subtype.range_coe] using hCR
  let T : ((Subtype.val : R → X) ⁻¹' S) ≃ₜ S :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange dfw
  let J : ((Subtype.val : R → X) ⁻¹' C) ≃ₜ C :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange dyv
  have hJ (z : C) : ((J.symm z : R) : X) = (z : X) := by
    exact congrArg (Subtype.val : C → X) (J.apply_symm_apply z)
  let G := (T.prodCongr (Homeomorph.refl (Ioo (-1 : ℝ) 1))).trans
    (H.trans J.symm)
  have hG (z : ((Subtype.val : R → X) ⁻¹' S) × Ioo (-1 : ℝ) 1) :
      ((G z : R) : X) = (H (T z.1, z.2) : X) := hJ _
  refine ⟨G, hG, ?_, ?_⟩
  · intro s
    apply Subtype.ext
    exact (hG (aT1 s)).trans (hbase (T s))
  · intro z
    change ((G z : R) : X) ∈ K ↔ 0 ≤ (z.2 : ℝ)
    rw [hG]
    exact kH (T z.1, z.2)
end amA
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped unitInterval
namespace PoincareMT.aY.dO
open PoincareMT Poincare.Manifold.kG
theorem aa9p (q : auS ≃ₜ auS) :
    ∃ L : ℝ ≃ₜ ℝ, ∀ t, asV (L t) = q (asV t) := by
  obtain ⟨b, hb⟩ := eSq (q (asV 0))
  obtain ⟨L, ⟨hL0, hL⟩, _⟩ := c17.existsUnique_continuousMap_lifts
    ⟨fun t => q (asV t), q.continuous.comp cvV.continuous⟩
    0 b hb
  have hLt (t : ℝ) : asV (L t) = q (asV t) := congrFun hL t
  have hb' : asV 0 = q.symm (asV (L 0)) := by rw [hLt]; simp
  obtain ⟨K, ⟨hK0, hK⟩, _⟩ := c17.existsUnique_continuousMap_lifts
    ⟨fun t => q.symm (asV t),
      q.symm.continuous.comp cvV.continuous⟩ (L 0) 0 hb'
  have hKt (t : ℝ) : asV (K t) = q.symm (asV t) := congrFun hK t
  have hKL : (fun t => K (L t)) = id :=
    c17.eq_of_comp_eq (K.continuous.comp L.continuous)
      continuous_id (by ext t; simp [hKt, hLt]) 0 hK0
  have hLK : (fun t => L (K t)) = id :=
    c17.eq_of_comp_eq (L.continuous.comp K.continuous)
      continuous_id (by ext t; simp [hKt, hLt]) (L 0) (by simp [hK0])
  let H : ℝ ≃ₜ ℝ := {
    toFun := L
    invFun := K
    left_inv := congrFun hKL
    right_inv := congrFun hLK
    continuous_toFun := L.continuous
    continuous_invFun := K.continuous }
  exact ⟨H, hLt⟩
theorem aa9q (q : auS ≃ₜ auS)
    (L : ℝ ≃ₜ ℝ) (hL : ∀ t, asV (L t) = q (asV t)) :
    (∀ t, L (t + 1) = L t + 1) ∨ (∀ t, L (t + 1) = L t - 1) := by
  have aap (s t : ℝ) (h : asV s = asV t) :
      asV (L s) = asV (L t) := by rw [hL, hL, h]
  have hinj (s t : ℝ) (h : asV (L s) = asV (L t)) :
      asV s = asV t := by
    rw [hL, hL] at h
    exact q.injective h
  rcases L.continuous.strictMono_of_inj L.injective with hm | hm
  · exact Or.inl (j62 L.continuous hm
      (fun t => aap (t + 1) t (iIw t)) hinj)
  · have hm' : StrictMono (fun t : ℝ => L (-t)) := fun a b hab => hm (neg_lt_neg hab)
    have dl7 : ∀ t, asV (L (-(t + 1))) = asV (L (-t)) := by
      intro t
      apply aap
      exact dG2.mpr ⟨-1, by simp; ring⟩
    have hinj' (s t : ℝ) (h : asV (L (-s)) = asV (L (-t))) :
        asV s = asV t := by
      obtain ⟨n, hn⟩ := dG2.mp (hinj (-s) (-t) h)
      exact dG2.mpr ⟨-n, by push_cast; linarith⟩
    have hp := j62 (L.continuous.comp continuous_neg)
      hm' dl7 hinj'
    right
    intro t
    have hh := hp (-(t + 1))
    dsimp only [Function.comp_apply] at hh
    have he : - (-(t + 1) + 1) = t := by ring
    rw [he, neg_neg] at hh
    linarith
variable {X : Type*} [Qb X]
theorem aa9r {b x : X}
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p q : Path b x) (a : Path x x) :
    q.auX a ∈ J ↔ p.auX a ∈ J := by
  have h := Path.aa9j J p q (Path.refl x) a
  rw [Path.gUx q (Path.Homotopic.trans_refl a),
    Path.gUx p (Path.Homotopic.refl_trans a)] at h
  exact h
def cpH {x : ℝ} {n : ℤ} (a : Path x (x + n)) :
    Path (asV x) (asV x) :=
  (a.map cvV.continuous).cast rfl (dW7 x n).symm
theorem aa9s {x y : ℝ} {n : ℤ}
    (a : Path x (x + n)) (c : Path y (y + n)) :
    (cpH a).Homotopic
      ((((Path.segment x y).map cvV.continuous).trans
        (cpH c)).trans
          ((Path.segment x y).map cvV.continuous).symm) := by
  let d := Path.segment x y
  let e := Path.segment (y + (n : ℝ)) (x + n)
  have h := (SimplyConnectedSpace.paths_homotopic a ((d.trans c).trans e)).map
    ⟨asV, cvV.continuous⟩
  have h' := h.pathCast rfl (dW7 x n).symm
  have he : (e.map cvV.continuous).cast
      (dW7 y n).symm (dW7 x n).symm =
      (d.map cvV.continuous).symm := by
    apply Path.ext
    funext t
    change asV (AffineMap.lineMap (y + (n : ℝ)) (x + n) (t : ℝ)) =
      asV (AffineMap.lineMap x y (1 - (t : ℝ)))
    have heq : AffineMap.lineMap (y + (n : ℝ)) (x + n) (t : ℝ) =
        AffineMap.lineMap x y (1 - (t : ℝ)) + n := by
      simp only [AffineMap.lineMap_apply, smul_eq_mul, vsub_eq_sub, vadd_eq_add]
      ring
    rw [heq, dW7]
  simpa only [Path.map_trans, Path.cast_trans _ _ rfl
    (dW7 y n).symm (dW7 x n).symm,
    Path.cast_trans _ _ rfl rfl (dW7 y n).symm,
    Path.cast_rfl_rfl, he, cpH] using h'
theorem q4h {x y : ℝ} {n : ℤ}
    (a : Path x (x + n)) (c : Path y (y + n)) (f : C(auS, X))
    {b : X} (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b (f (asV x))) (q : Path b (f (asV y))) :
    q.auX ((cpH c).map f.continuous) ∈ J ↔
      p.auX ((cpH a).map f.continuous) ∈ J := by
  let d := ((Path.segment x y).map cvV.continuous).map f.continuous
  have h := (aa9s a c).map f
  simp only [Path.map_trans, ← Path.map_symm] at h
  rw [Path.gUx p h]
  have he : p.auX
      ((d.trans ((cpH c).map f.continuous)).trans d.symm) =
      (p.trans d).auX ((cpH c).map f.continuous) := by
    exact inv_injective (aa4H p p d d _).symm
  rw [he]
  exact aa9r J (p.trans d) q _
theorem q4i {L : ℝ → ℝ} {e : ℝ}
    (hp : ∀ t, L (t + 1) = L t + e) (t : ℝ) (n : ℤ) :
    L (t + n) = L t + n * e := by
  have hper : Function.Periodic (fun s => L s - s * e) 1 := by
    intro s
    dsimp only
    rw [hp]
    ring
  have h := hper.int_mul n t
  simp only [mul_one] at h
  linarith
theorem aa9t {z : auS} (rho : Path z z) :
    ∃ (x : ℝ) (n : ℤ) (a : Path x (x + n)) (hx : z = asV x),
      rho = (cpH a).cast hx hx := by
  obtain ⟨x, hx⟩ := eSq z
  obtain ⟨A, hA, hA0⟩ := c17.exists_path_lifts
    rho.toContinuousMap x (by simpa using hx.symm)
  have hA1 : asV (A 1) = asV x := by
    have h := congrFun hA 1
    change asV (A 1) = rho 1 at h
    simpa only [Path.target, hx] using h
  obtain ⟨n, hn⟩ := dG2.mp hA1
  let a : Path x (x + n) := {
    toContinuousMap := A
    source' := hA0
    target' := hn }
  refine ⟨x, n, a, hx.symm, ?_⟩
  apply Path.ext
  funext t
  exact (congrFun hA t).symm
theorem aa9u {z : auS} (rho : Path z z)
    (h : auS ≃ₜ auS) (f : C(auS, X))
    {b : X} (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b (f z)) (q : Path b (f (h z))) :
    q.auX ((rho.map h.continuous).map f.continuous) ∈ J ↔
      p.auX (rho.map f.continuous) ∈ J := by
  obtain ⟨L, hL⟩ := aa9p h
  obtain ⟨x, n, a, hx, rfl⟩ := aa9t rho
  subst z
  let p' := p
  let q' : Path b (f (asV (L x))) := q.cast rfl (congrArg f (hL x))
  rcases aa9q h L hL with hp | hp
  · have hn : L (x + n) = L x + n := by
      simpa using q4i hp x n
    let c : Path (L x) (L x + n) := (a.map L.continuous).cast rfl hn.symm
    have hc : (cpH c).map f.continuous =
        (((cpH a).map h.continuous).map f.continuous).cast
          (congrArg f (hL x)) (congrArg f (hL x)) := by
      apply Path.ext
      funext t
      exact congrArg f (hL (a t))
    have H := q4h a c f J p' q'
    rw [hc] at H
    exact H
  · have hn : L (x + n) = L x + (-n : ℤ) := by
      have hp' : ∀ t, L (t + 1) = L t + (-1 : ℝ) := by intro t; simpa [sub_eq_add_neg] using hp t
      have hh := q4i hp' x n
      simpa using hh
    let c : Path (L x) (L x + (-n : ℤ)) := (a.map L.continuous).cast rfl hn.symm
    let ar : Path (x + n) ((x + n) + (-n : ℤ)) := a.symm.cast rfl (by push_cast; ring)
    let pr : Path b (f (asV (x + n))) :=
      p.cast rfl (congrArg f (dW7 x n))
    have hc : (cpH c).map f.continuous =
        (((cpH a).map h.continuous).map f.continuous).cast
          (congrArg f (hL x)) (congrArg f (hL x)) := by
      apply Path.ext
      funext t
      exact congrArg f (hL (a t))
    have ha : (cpH ar).map f.continuous =
        ((cpH a).map f.continuous).symm.cast
          (congrArg f (dW7 x n))
          (congrArg f (dW7 x n)) := rfl
    have H := q4h ar c f J pr q'
    rw [hc, ha] at H
    change q.auX (((cpH a).map h.continuous).map f.continuous) ∈ J ↔
      p.auX ((cpH a).map f.continuous) ∈ J
    have H' : q.auX (((cpH a).map h.continuous).map f.continuous) ∈ J ↔
        p.auX ((cpH a).map f.continuous).symm ∈ J := H
    have hs : p.auX ((cpH a).map f.continuous).symm =
        (p.auX ((cpH a).map f.continuous))⁻¹ := by
      have hh := congrArg Inv.inv (dg4 p p
        ((cpH a).map f.continuous))
      simpa only [q1S, inv_inv] using hh
    simpa only [hs, J.inv_mem_iff] using H'
theorem aa9v
    {C : Type*} [Qb C] (e : C ≃ₜ auS)
    {z : C} (rho : Path z z) (h : C ≃ₜ C) (f : C(C, X))
    {b : X} (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b (f z)) (q : Path b (f (h z))) :
    q.auX ((rho.map h.continuous).map f.continuous) ∈ J ↔
      p.auX (rho.map f.continuous) ∈ J := by
  let k := e.symm.trans (h.trans e)
  let g : C(auS, X) := f.comp ⟨e.symm, e.symm.continuous⟩
  have hp : g (e z) = f z := by simp [g]
  have hq : g (k (e z)) = f (h z) := by simp [g, k]
  have H := aa9u (rho.map e.continuous) k g J
    (p.cast rfl hp) (q.cast rfl hq)
  have h0 : (rho.map e.continuous).map g.continuous =
      (rho.map f.continuous).cast hp hp := by
    apply Path.ext
    funext t
    change f (e.symm (e (rho t))) = f (rho t)
    rw [e.symm_apply_apply]
  have h1 : (((rho.map e.continuous).map k.continuous).map g.continuous) =
      ((rho.map h.continuous).map f.continuous).cast hq hq := by
    apply Path.ext
    funext t
    change f (e.symm (e (h (e.symm (e (rho t)))))) = f (h (rho t))
    simp only [e.symm_apply_apply]
  rw [h0, h1] at H
  exact H
end PoincareMT.aY.dO
end
end
section
open Set
namespace List
theorem q8e {α : Type*} (l : List α) (s : Set α)
    (h : ∃ v ∈ l, v ∈ s) :
    ∃ (p : List α) (v : α) (q : List α),
      l = p ++ v :: q ∧ v ∈ s ∧ ∀ w ∈ q, w ∉ s := by
  classical
  induction l with
  | nil =>
    obtain ⟨v, hv, _⟩ := h
    exact (List.not_mem_nil hv).elim
  | cons a l ih =>
    by_cases ht : ∃ v ∈ l, v ∈ s
    · obtain ⟨p, v, q, he, hv, hq⟩ := ih ht
      exact ⟨a :: p, v, q, by simp only [cons_append, he], hv, hq⟩
    · have ha : a ∈ s := by
        obtain ⟨v, hv, hs⟩ := h
        rcases mem_cons.mp hv with rfl | hv
        · exact hs
        · exact (ht ⟨v, hv, hs⟩).elim
      exact ⟨[], a, l, rfl, ha, fun w hw hs => ht ⟨w, hw, hs⟩⟩
end List
namespace Geometry
theorem aa23
    {E : Type*} [Qd E] [Qh ℝ E]
    (l : List E) (f : E → E) (T : Set E)
    (kO : ∀ (p : List E) (v : E) (q : List E), l = p ++ v :: q →
      ∀ S : Finset E, (S : Set E) ⊆ T ∪ f '' {w | w ∈ p} →
        affineSpan ℝ (S : Set E) ≠ ⊤ → f v ∉ affineSpan ℝ (S : Set E))
    (s t : Finset E) (hfree : ∃ v ∈ l, v ∈ s)
    (nT : ∀ w ∈ s, w ∉ l → f w ∈ T) (ht : (t : Set E) ⊆ T) :
    affineSpan ℝ (f '' (s : Set E) ∪ (t : Set E)) = ⊤ ∨
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (f '' (s : Set E))))
        (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨p, v, q, he, hv, hq⟩ := l.q8e (s : Set E) hfree
  let S : Finset E := (s.erase v).image f ∪ t
  have iUx : (S : Set E) ⊆ f '' (s : Set E) ∪ (t : Set E) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact Or.inl (mem_image_of_mem f (Finset.mem_erase.mp hw).2)
    · exact Or.inr hy
  by_cases htop : affineSpan ℝ (S : Set E) = ⊤
  · left
    apply top_unique
    rw [← htop]
    exact affineSpan_mono ℝ iUx
  · right
    have hST : (S : Set E) ⊆ T ∪ f '' {w | w ∈ p} := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        have hwv := Finset.mem_erase.mp hw
        by_cases hwl : w ∈ l
        · have hwp : w ∈ p := by
            rw [he] at hwl
            rcases List.mem_append.mp hwl with hp | hq'
            · exact hp
            · rcases List.mem_cons.mp hq' with f94 | hwq
              · exact (hwv.1 f94).elim
              · exact (hq w hwq hwv.2).elim
          exact Or.inr ⟨w, hwp, rfl⟩
        · exact Or.inl (nT w hwv.2 hwl)
      · exact Or.inl (ht hy)
    have dEL := kO p v q he S hST htop
    apply AffineSubspace.q8f
      (mem_image_of_mem f hv)
    intro hmem
    apply dEL
    apply affineSpan_mono ℝ ?_ hmem
    rintro y (⟨⟨w, hw, rfl⟩, hne⟩ | hy)
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_image.mpr
      refine ⟨w, Finset.mem_erase.mpr ⟨?_, hw⟩, rfl⟩
      intro f94
      exact hne (congrArg f f94)
    · exact Finset.mem_union.mpr (Or.inr hy)
end Geometry
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M02.Topology
export Poincare.Topology (j8Z eZm mxG)
end PoincareMT.Proofs.M02.Topology
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem ku9 (A : E →ᵃ[ℝ] ℝ) {v u : E} (hu : A u ≠ A v) :
    InjOn A (affineSpan ℝ ({v, u} : Set E)) := by
  intro x hx y hy hxy
  exact (A.eEX hu hx rfl).trans
    (A.eEX hu hy hxy.symm).symm
theorem acTx (A : E →ᵃ[ℝ] ℝ) {v u : E} {c : ℝ}
    (h : (A v < c ∧ c < A u) ∨ (A u < c ∧ c < A v)) :
    A.as1 v u c ∈ segment ℝ v u := by
  rcases h with ⟨hv, hu⟩ | ⟨hu, hv⟩
  · exact openSegment_subset_segment ℝ v u (A.njd hv hu)
  · rw [← A.ac0G (ne_of_lt (hu.trans hv)) c, segment_symm ℝ v u]
    exact openSegment_subset_segment ℝ u v (A.njd hu hv)
end AffineMap
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qd E] [Qh ℝ E] [Qt E]
  [Qd F] [Qh ℝ F] [Qt F]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
omit [Qt E] in
theorem ac2l {v : E → F}
    (q7 : L.faces = (fun s : Finset E => s.image v) '' K.faces) :
    L.vertices = v '' K.vertices := by
  ext y
  constructor
  · intro hy
    change {y} ∈ L.faces at hy
    rw [q7] at hy
    obtain ⟨s, hs, he⟩ := hy
    dsimp only at he
    have hmem : y ∈ s.image v := by rw [he]; simp
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hmem
    exact ⟨x, K.down_closed hs (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty _), hxy⟩
  · rintro ⟨x, hx, rfl⟩
    change {v x} ∈ L.faces
    rw [q7]
    exact ⟨{x}, hx, by simp⟩
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem acOT (K : SimplicialComplex ℝ E)
    (L : SimplicialComplex ℝ F) (hK : K.faces.Finite)
    (aS4 : ∀ s ∈ K.faces, Qz ℝ ((↑) : s → E))
    (b73 : InjOn (NormedSpace.normalize : E → E) K.space)
    (a51 : ∀ s ∈ L.faces, Qz ℝ ((↑) : s → F))
    (bjP : InjOn (NormedSpace.normalize : F → F) L.space)
    (Q : E →L[ℝ] F) (hQ : InjOn Q K.vertices)
    (q7 : L.faces = (fun s : Finset E => s.image Q) '' K.faces) :
    ∃ (g : F → E)
      (e : (K.aNl aS4 b73).space ≃ₜ (L.aNl a51 bjP).space),
      (L.aNl a51 bjP).n9 g ∧
      (∀ x : (K.aNl aS4 b73).space, (e x : F) = Q x) ∧
      (∀ y : (L.aNl a51 bjP).space, (e.symm y : E) = g y) := by
  let w : F → E := fun y => if y = 0 then 0 else Function.invFunOn Q K.vertices y
  have aeu := ac2l q7
  have hleft : LeftInvOn w Q K.vertices := by
    intro x hx
    have hvx : Q x ∈ L.vertices := aeu ▸ mem_image_of_mem Q hx
    have hne : Q x ≠ 0 := by
      intro he
      apply (a51 {Q x} hvx).b8f
      simp [he]
    dsimp only [w]
    rw [if_neg hne]
    exact hQ.leftInvOn_invFunOn hx
  have iXU : ∀ s ∈ K.faces, ∃ t ∈ L.faces,
      Q '' (s : Set E) ⊆ (t : Set F) := by
    intro s hs
    exact ⟨s.image Q, q7 ▸ mem_image_of_mem _ hs, by simp⟩
  have iXV : ∀ t ∈ L.faces, ∃ s ∈ K.faces,
      w '' (t : Set F) ⊆ (s : Set E) := by
    intro t ht
    rw [q7] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    refine ⟨s, hs, ?_⟩
    rw [Finset.coe_image]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hleft (K.down_closed hs (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty _))]
    exact hx
  have hright : RightInvOn w Q L.vertices := by
    intro y hy
    rw [aeu] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hleft hx]
  obtain ⟨f, g, e, hf, hg, hfv, _, hef, heg⟩ :=
    K.rFx L hK aS4 b73 a51 bjP
      Q w (map_zero Q) (by simp [w]) iXU iXV hleft hright
  have hfQ : EqOn f Q (K.aNl aS4 b73).space :=
    hf.c5b
      ((K.aNl aS4 b73).wY Q.toContinuousAffineMap) hfv
  exact ⟨g, e, hg, fun x => (hef x).trans (hfQ x.property), heg⟩
end Geometry.SimplicialComplex
end
section
open Set
open scoped Pointwise
namespace LinearMap
variable {E F : Type*} [Qd E] [Qh ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]
theorem bYI (Q : E →ₗ[ℝ] F) {C : Set E}
    (hC : Convex ℝ C) (hne : C.Nonempty) (hQ : InjOn Q C) :
    InjOn Q (affineSpan ℝ C) := by
  obtain ⟨p, hp⟩ := Set.Nonempty.intrinsicInterior hC hne
  have hpC := intrinsicInterior_subset hp
  have ac1B := (Set.rLU hp
    (fun q hq => hC.starConvex hq) Q).mpr hQ
  apply ac1B.mono
  intro x hx
  refine ⟨p, hpC, x - p,
    (affineSpan ℝ C).vsub_mem_direction hx (subset_affineSpan ℝ C hpC), ?_⟩
  abel_nf
theorem c4o {ι : Type*} (Q : E →ₗ[ℝ] F)
    {p : ι → E} (hp : AffineIndependent ℝ p)
    (hQ : InjOn Q (convexHull ℝ (Set.range p))) : AffineIndependent ℝ (Q ∘ p) := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact affineIndependent_of_subsingleton ℝ _
  | inr h =>
    have hspan := Q.bYI (convex_convexHull ℝ _)
      (Set.range_nonempty p).convexHull hQ
    rw [affineSpan_convexHull] at hspan
    exact hp.rMP Q.toAffineMap hspan
end LinearMap
end
section
open Set
namespace bnj
variable {ι : Type*} [Fintype ι] [Qt ι]
noncomputable def dKH (s : Finset ι) : (s → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi (fun i => if hi : i ∈ s then
    ContinuousLinearMap.proj ⟨i, hi⟩ else 0)
omit [Fintype ι] in
theorem kv1 (s : Finset ι) (q : s → ℝ) {i : ι} (hi : i ∈ s) :
    dKH s q i = q ⟨i, hi⟩ := by
  simp only [dKH, ContinuousLinearMap.pi_apply, dif_pos hi,
    ContinuousLinearMap.proj_apply]
omit [Fintype ι] in
theorem i42 (s : Finset ι) (q : s → ℝ) {i : ι} (hi : i ∉ s) :
    dKH s q i = 0 := by
  simp only [dKH, ContinuousLinearMap.pi_apply, dif_neg hi,
    zero_apply]
theorem rNA (s : Finset ι) (q : s → ℝ) :
    ∑ i, dKH s q i = ∑ i, q i := by
  have he : (∑ i, dKH s q i) = ∑ i ∈ s, dKH s q i := by
    symm
    apply Fintype.sum_subset
    intro i hi
    by_contra his
    exact hi (i42 s q his)
  rw [he, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl (fun i _ => kv1 s q i.property)
def aSo (s : Finset ι) : Set (ι → ℝ) :=
  {q | q ∈ stdSimplex ℝ ι ∧ ∀ i ∉ s, q i = 0}
omit [Qt ι] in
theorem qLh (s : Finset ι) : IsClosed (aSo s) := by
  have he : aSo s = stdSimplex ℝ ι ∩
      ⋂ i ∉ s, {q : ι → ℝ | q i = 0} := by
    ext q
    simp only [aSo, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [he]
  exact (isClosed_stdSimplex ℝ ι).inter (isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const)
omit [Qt ι] in
theorem ac3E (s : Finset ι) : Qm (aSo s) :=
  (isCompact_stdSimplex ℝ ι).of_isClosed_subset (qLh s) (fun _ h => h.1)
theorem ac26 (s : Finset ι) {η : ℝ} (hη : 0 ≤ η)
    {q : s → ℝ} (hq : q ∈ diz s η) : dKH s q ∈ aSo s := by
  refine ⟨⟨fun i => ?_, (rNA s q).trans hq.2⟩,
    fun i hi => i42 s q hi⟩
  by_cases hi : i ∈ s
  · rw [kv1 s q hi]
    exact hη.trans (hq.1 ⟨i, hi⟩)
  · rw [i42 s q hi]
end bnj
namespace PreAbstractSimplicialComplex
open bnj
variable {ι : Type*} [Fintype ι] [Qt ι]
def asf (A : Jh ι) : Set (ι → ℝ) :=
  ⋃ s ∈ A.faces, aSo s
omit [Qt ι] in
theorem rNJ (A : Jh ι) :
    Qm A.asf :=
  (Set.toFinite A.faces).isCompact_biUnion (fun s _ => ac3E s)
omit [Qt ι] in
theorem efV (A : Jh ι)
    {s : Finset ι} (hs : s ∈ A.faces) : aSo s ⊆ A.asf :=
  subset_iUnion₂_of_subset s hs Subset.rfl
end PreAbstractSimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qt E]
theorem abPH (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hq : q ∈ K.vertices) (hAq : A q = 0)
    (hzero : ∀ v ∈ K.vertices, A v = 0 → v = q)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) :
    K.space ∩ {x | A x = 0} = {q} ∪
      (K.du9 A q).akK (K.dJT A q) := by
  ext x
  constructor
  · rintro ⟨hx, hAx⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, hcard, hst⟩ := hpure s hs
    have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono hst hxs
    have hvK (v : E) (hv : v ∈ t) : v ∈ K.vertices :=
      K.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have eB6 (v : E) (hv : v ∈ t) (hvq : v ≠ q) : A v ≠ 0 :=
      fun hz => hvq (hzero v (hvK v hv) hz)
    by_cases hqt : q ∈ t
    · rcases A.nj6 hcard hqt hAq eB6 with
        af9 | ⟨he, sO⟩
      · exact Or.inl (af9 ▸ And.intro hxt hAx)
      · have heK : t.erase q ∈ K.faces := K.down_closed ht (Finset.erase_subset _ _)
          (Finset.card_pos.mp (by rw [AffineMap.aJR.card A he]; decide))
        let e : K.cXi A := ⟨t.erase q, heK, he⟩
        have hadj : (K.du9 A q).Adj none (some e) := by
          change insert q (t.erase q) ∈ K.faces ∧ (insert q (t.erase q)).card = 3
          rw [Finset.insert_erase hqt]
          exact ⟨ht, hcard⟩
        refine Or.inr ⟨none, some e, hadj, ?_⟩
        change x ∈ segment ℝ q (A.bum (t.erase q) he)
        rw [← sO]
        exact ⟨hxt, hAx⟩
    · have hreg : ∀ v ∈ t, A v ≠ 0 :=
        fun v hv => eB6 v hv (fun heq => hqt (heq ▸ hv))
      obtain ⟨e, f, he, hf, het, hft, hef, sO⟩ :=
        A.iOh hcard hreg ⟨x, hxt, hAx⟩
      have heK : e ∈ K.faces := K.down_closed ht het
        (Finset.card_pos.mp (by rw [AffineMap.aJR.card A he]; decide))
      have hfK : f ∈ K.faces := K.down_closed ht hft
        (Finset.card_pos.mp (by rw [AffineMap.aJR.card A hf]; decide))
      let e' : K.cXi A := ⟨e, heK, he⟩
      let f' : K.cXi A := ⟨f, hfK, hf⟩
      have hadj : (K.du9 A q).Adj (some e') (some f') :=
        ⟨fun h => hef (congrArg Subtype.val h), t, ht, hcard, het, hft⟩
      refine Or.inr ⟨some e', some f', hadj, ?_⟩
      change x ∈ segment ℝ (A.bum e he) (A.bum f hf)
      rw [← sO]
      exact ⟨hxt, hAx⟩
  · rintro (hx | ⟨a, b, hab, hx⟩)
    · rcases mem_singleton_iff.mp hx with rfl
      exact ⟨K.vertices_subset_space hq, hAq⟩
    · obtain ⟨t, ht, _, sO⟩ := K.njU A hAq hab
      rw [sO] at hx
      exact ⟨K.convexHull_subset_space ht hx.1, hx.2⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qh ℝ E]
  [FiniteDimensional ℝ E] [Qt E]
theorem abPG (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hAq : A q = 0)
    {a b c d : Option (K.cXi A)}
    (hab : (K.du9 A q).Adj a b)
    (hcd : (K.du9 A q).Adj c d) :
    segment ℝ (K.dJT A q a) (K.dJT A q b) ∩
      segment ℝ (K.dJT A q c) (K.dJT A q d) ⊆
        convexHull ℝ (({K.dJT A q a,
          K.dJT A q b} : Set E) ∩
          {K.dJT A q c, K.dJT A q d}) := by
  obtain ⟨s, hs, _, sO⟩ := K.njU A hAq hab
  obtain ⟨t, ht, _, eyh⟩ := K.njU A hAq hcd
  apply rIg
  · rw [sO, eyh]
    exact K.kuH hs ht {x | A x = 0}
  · rw [sO, eyh, inter_comm (convexHull ℝ (s : Set E) ∩ _)]
    exact K.kuH ht hs {x | A x = 0}
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace AbstractSimplicialComplex
variable {ι E : Type*} [Qd E] [Qh ℝ E]
  {v : ι → E}
omit [Qd E] [Qh ℝ E] in
private theorem i39 {A : Qq ι}
    [Qt E] {t : Finset E}
    (ht : t ∈ (A.toPreAbstractSimplicialComplex.map v).faces) :
    (t : Set E) ⊆ range v := by
  obtain ⟨s, _, rfl⟩ := ht
  simpa only [Finset.coe_image] using image_subset_range v s
noncomputable def rHV (A : Qq ι)
    (hv : Qz ℝ v) : SimplicialComplex ℝ E := by
  classical
  refine { A.toPreAbstractSimplicialComplex.map v with
    indep := fun hs => (hv.linearIndepOn_id.mono (i39 hs)).affineIndependent
    inter_subset_convexHull := ?_ }
  intro s t hs ht
  have hsub : ((s ∪ t : Finset E) : Set E) ⊆ range v := by
    simpa only [Finset.coe_union] using
      union_subset (i39 hs) (i39 ht)
  exact ((hv.linearIndepOn_id.mono hsub).affineIndependent.convexHull_inter').symm.subset
theorem acNl (A : Qq ι)
    (hv : Qz ℝ v) :
    (A.rHV hv).faces =
      {t : Finset E | ∃ s ∈ A.faces, (t : Set E) = v '' (s : Set ι)} := by
  classical
  ext t
  change (∃ s ∈ A.faces, s.image v = t) ↔ _
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, Finset.coe_image⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs, Finset.coe_injective (Finset.coe_image.trans he.symm)⟩
theorem m7u (A : Qq ι)
    (hv : Qz ℝ v) : A.bVf v := by
  classical
  refine ⟨hv.injective, A.rHV hv, A.acNl hv,
    fun _ ht => hv.linearIndepOn_id.mono (i39 ht), ?_⟩
  apply hv.linearIndepOn_id.iZr.mono
  intro x hx
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  exact convexHull_mono (i39 hs) hxs
end AbstractSimplicialComplex
end
section
open Set ContinuousLinearMap
open scoped Topology ContDiff
variable {X Y E F : Type*} [Qd X] [Qh ℝ X]
  [FiniteDimensional ℝ X] [Qd Y] [Qh ℝ Y]
  [FiniteDimensional ℝ Y] [Qd E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Qd F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
theorem Continuous.acHY
    {f : X × Y → E →L[ℝ] F} (hf : Qs f) (J : F →L[ℝ] E)
    (hframe : ∀ z, Function.RightInverse J (f z)) (n : ℕ∞)
    {C : Set X} (hC : Qm C) (hc : Convex ℝ C) (hi : (interior C).Nonempty)
    {P K : Set Y} (hP : Qm P) (hK : Qm K) (hKP : K ⊆ interior P)
    {S V : Set (X × Y)} (hS : IsClosed S) (hSC : S ⊆ (interior C)ᶜ ×ˢ K)
    (hV : V ∈ 𝓝ˢ S) (hfV : Qp ℝ n f V) (A : Set E)
    [ContractibleSpace {Q : E →L[ℝ] F // Function.RightInverse J Q ∧
      Q.ker.aHD A}]
    (cW : ∀ x ∈ frontier C, ∀ p ∈ P, (f (x, p)).ker.aHD A) :
    ∃ g : X × Y → E →L[ℝ] F, Qn ℝ n g ∧
      (∀ z, Function.RightInverse J (g z)) ∧ g =ᶠ[𝓝ˢ S] f ∧
      ∀ z ∈ C ×ˢ K, (g z).ker.aHD A := by
  obtain ⟨g, hgn, heq, hgt⟩ := hf.acIs
    J hframe hC hc hi hP A cW
  have gO6 : (g : X × Y → E →L[ℝ] F) =ᶠ[𝓝ˢ S] f :=
    heq.filter_mono (nhdsSet_mono (hSC.trans (prod_mono Subset.rfl hKP)))
  obtain ⟨O, hO, hSO, bnl⟩ := eventually_nhdsSet_iff_exists.mp gO6
  have hVO : V ∩ O ∈ 𝓝ˢ S := Filter.inter_mem hV (hO.mem_nhdsSet.mpr hSO)
  have bR6 : Qp ℝ n (g : X × Y → E →L[ℝ] F) (V ∩ O) :=
    (hfV.mono inter_subset_left).congr (fun z hz => bnl z hz.2)
  obtain ⟨k, hk, hkn, hkeq, hkt⟩ :=
    g.continuous.acIa J hgn n
      (hC.prod hK) hS hVO bR6 A
      (fun z hz => hgt z ⟨hz.1, interior_subset (hKP hz.2)⟩)
  exact ⟨k, hk, hkn, hkeq.trans gO6, hkt⟩
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qt E]
theorem acMb (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hreg : ∀ v ∈ K.vertices, A v ≠ 0)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) :
    K.space ∩ {x | A x = 0} =
      {x | ∃ e f : K.cpa A, (K.dtv A).Adj e f ∧
        x ∈ segment ℝ (K.cpb A hreg e) (K.cpb A hreg f)} := by
  ext x
  constructor
  · rintro ⟨hx, hAx⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, hcard, hst⟩ := hpure s hs
    have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono hst hxs
    have eB6 : ∀ v ∈ t, A v ≠ 0 := fun v hv => hreg v
      (K.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
    obtain ⟨e, f, he, hf, het, hft, hne, sO⟩ :=
      A.iOh hcard eB6 ⟨x, hxt, hAx⟩
    have heK : e ∈ K.faces := K.down_closed ht het
      (Finset.card_pos.mp (by rw [AffineMap.aJR.card A he]; decide))
    have hfK : f ∈ K.faces := K.down_closed ht hft
      (Finset.card_pos.mp (by rw [AffineMap.aJR.card A hf]; decide))
    let e' : K.cpa A := ⟨e, heK,
      (A.dtw e (fun v hv => eB6 v (het hv))).mp he⟩
    let f' : K.cpa A := ⟨f, hfK,
      (A.dtw f (fun v hv => eB6 v (hft hv))).mp hf⟩
    refine ⟨e', f', ⟨fun h => hne (congrArg Subtype.val h), t, ht, hcard, het, hft⟩, ?_⟩
    change x ∈ segment ℝ (A.bum e he) (A.bum f hf)
    rw [← sO]
    exact ⟨hxt, hAx⟩
  · rintro ⟨e, f, hef, hxe⟩
    obtain ⟨t, ht, _, _, _, sO⟩ := K.kec A hreg hef
    rw [sO] at hxe
    exact ⟨convexHull_subset_space ht hxe.1, hxe.2⟩
end Geometry.SimplicialComplex
end
section
open Set NormedSpace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qh ℝ E]
  [Qt E]
theorem kdP (K : SimplicialComplex ℝ E)
    {x : E} (hx : x ∈ (K.jZ 0).space)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    r • x ∈ (K.jZ 0).space := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  have his : insert (0 : E) s ∈ (K.jZ 0).faces :=
    ⟨hs.2, by simpa only [Finset.insert_idem] using hs.2⟩
  apply convexHull_subset_space his
  rw [Finset.coe_insert]
  exact i3A hxs hr
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
section General
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
def lJ (K : SimplicialComplex 𝕜 E) : Qq K.vertices where
  faces := {s | s.map (Function.Embedding.subtype _) ∈ K.faces}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨Finset.map_nonempty.mp (K.nonempty_of_mem_faces hs), ?_⟩
    intro t hts ht
    exact K.down_closed hs (Finset.map_subset_map.mpr hts) (Finset.map_nonempty.mpr ht)
  singleton_mem v := by
    change ({v} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
    rw [Finset.map_singleton]
    exact v.property
theorem gUE (K : SimplicialComplex 𝕜 E) :
    K.faces = {t : Finset E | ∃ s ∈ K.lJ.faces,
      (t : Set E) = Subtype.val '' (s : Set K.vertices)} := by
  classical
  ext t
  constructor
  · intro ht
    have hv : ∀ x ∈ t, x ∈ K.vertices := by
      intro x hx
      rw [vertices_eq]
      exact mem_iUnion₂.mpr ⟨t, ht, hx⟩
    have he := Finset.subtype_map_of_mem hv
    refine ⟨t.subtype (fun x => x ∈ K.vertices), ?_, ?_⟩
    · change (t.subtype (fun x => x ∈ K.vertices)).map (Function.Embedding.subtype _) ∈ K.faces
      rwa [he]
    · simpa only [Finset.coe_map, Function.Embedding.coe_subtype] using
        (congrArg (fun s : Finset E => (s : Set E)) he).symm
  · rintro ⟨s, hs, he⟩
    have heq : s.map (Function.Embedding.subtype _) = t := by
      apply Finset.coe_injective
      simpa only [Finset.coe_map, Function.Embedding.coe_subtype] using he.symm
    change s.map (Function.Embedding.subtype _) ∈ K.faces at hs
    rwa [heq] at hs
end General
variable {E : Type*} [Qd E] [Qh ℝ E]
end Geometry.SimplicialComplex
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem acN3 (A : E →ᵃ[ℝ] ℝ)
    {q : E} (hq : A q = 0) (s : Set E) :
    convexHull ℝ (insert q s) ∩ {x | 0 ≤ A x} =
      convexHull ℝ (insert q (convexHull ℝ s ∩ {x | 0 ≤ A x})) := by
  by_cases hs : s.Nonempty
  · apply Subset.antisymm
    · rintro x ⟨hx, hAx⟩
      rw [convexHull_insert hs] at hx
      obtain ⟨a, ha, y, hy, hxy⟩ := mem_convexJoin.mp hx
      have haq : a = q := mem_singleton_iff.mp ha
      subst a
      rw [segment_eq_image_lineMap] at hxy
      obtain ⟨t, ht, rfl⟩ := hxy
      change 0 ≤ A (lineMap q y t) at hAx
      have hz : 0 ≤ t * A y := by
        simpa only [A.apply_lineMap, hq, lineMap_apply_ring', sub_zero, add_zero] using hAx
      by_cases ht0 : t = 0
      · subst t
        simpa only [lineMap_apply_zero] using
          subset_convexHull ℝ _ (mem_insert q (convexHull ℝ s ∩ {x | 0 ≤ A x}))
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (fun h => ht0 h.symm)
        have hy0 : 0 ≤ A y := (mul_nonneg_iff_of_pos_left htpos).mp hz
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (mem_insert _ _))
          (subset_convexHull ℝ _ (mem_insert_of_mem q
            (show y ∈ convexHull ℝ s ∩ {x | 0 ≤ A x} from ⟨hy, hy0⟩)))
          (lineMap_mem_segment ℝ q y ht)
    · apply convexHull_min
      · intro x hx
        rcases mem_insert_iff.mp hx with rfl | hx
        · exact ⟨subset_convexHull ℝ _ (mem_insert _ _), hq.ge⟩
        · exact ⟨convexHull_mono (subset_insert q s) hx.1, hx.2⟩
      · exact (convex_convexHull ℝ _).inter ((convex_Ici (0 : ℝ)).affine_preimage A)
  · have hs0 : s = ∅ := not_nonempty_iff_eq_empty.mp hs
    simp only [hs0, convexHull_empty, empty_inter, insert_empty_eq, convexHull_singleton]
    ext x
    constructor
    · exact fun hx => hx.1
    · rintro rfl
      exact ⟨mem_singleton _, hq.ge⟩
theorem acN4 (A : E →ᵃ[ℝ] ℝ) {u v : E}
    (hu : A u < 0) (hv : 0 < A v) :
    convexHull ℝ ({u, v} : Set E) ∩ {x | 0 ≤ A x} =
      segment ℝ (A.aHA u v) v := by
  let w := A.aHA u v
  have hw : A w = 0 := A.e0W (hu.trans hv).ne
  have eYK : w ∈ segment ℝ u v :=
    openSegment_subset_segment ℝ u v (A.fs7 hu hv)
  have efu : w ∈ affineSpan ℝ ({u, v} : Set E) :=
    convexHull_subset_affineSpan _ (by rwa [convexHull_pair])
  have hwv : w ≠ v := fun h => hv.ne' (h ▸ hw)
  have aRR : affineSpan ℝ ({w, v} : Set E) = affineSpan ℝ ({u, v} : Set E) :=
    affineSpan_pair_eq_of_left_mem_of_ne efu hwv
  apply Subset.antisymm
  · rintro x ⟨hx, hx0⟩
    have am4 : ({u, v} : Set E) ⊆ {z | A z ≤ A v} := by
      intro z hz
      change A z ≤ A v
      rcases mem_insert_iff.mp hz with hz | hz
      · rw [hz]
        exact (hu.trans hv).le
      · rw [mem_singleton_iff.mp hz]
    have j4 : convexHull ℝ ({u, v} : Set E) ⊆ {z | A z ≤ A v} :=
      convexHull_min am4 ((convex_Iic (A v)).affine_preimage A)
    have hxv : A x ≤ A v := j4 hx
    have mHg : x ∈ affineSpan ℝ ({w, v} : Set E) := by
      rw [aRR]
      exact convexHull_subset_affineSpan _ hx
    have heq := A.eEX (show A v ≠ A w by rw [hw]; exact hv.ne')
      mHg rfl
    rw [heq, d0W, hw]
    simp only [sub_zero]
    exact lineMap_mem_segment ℝ w v
      ⟨div_nonneg hx0 hv.le, (div_le_one hv).mpr hxv⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [convexHull_pair]
      exact (convex_segment u v).segment_subset eYK (right_mem_segment ℝ u v) hx
    · have hnonneg : convexHull ℝ ({w, v} : Set E) ⊆ {x | 0 ≤ A x} :=
        convexHull_min (by
          rintro z (rfl | rfl)
          · exact hw.ge
          · exact hv.le)
          ((convex_Ici (0 : ℝ)).affine_preimage A)
      exact hnonneg (by rwa [convexHull_pair])
theorem acN5 (A : E →ᵃ[ℝ] ℝ) {q u v : E}
    (hq : A q = 0) (hu : A u < 0) (hv : 0 < A v) :
    convexHull ℝ (insert q ({u, v} : Set E)) ∩ {x | 0 ≤ A x} =
      convexHull ℝ (insert q ({A.aHA u v, v} : Set E)) := by
  rw [A.acN3 hq, A.acN4 hu hv,
    ← convexHull_pair, insert_eq, convexHull_convexHull_union_right]
  rfl
end AffineMap
end
section
open Set Geometry NormedSpace
namespace AbstractSimplicialComplex
variable {ι E : Type*} [Qd E] [Qh ℝ E]
  {A : Qq ι} {v : ι → E}
theorem bVf.abUl (hv : A.bVf v)
    {s : Finset ι} (hs : s ∈ A.faces) :
    Qz ℝ ((↑) : ↥(v '' (s : Set ι)) → E) := by
  classical
  obtain ⟨L, q7, hlin, _⟩ := hv.2
  have hsi : s.image v ∈ L.faces := by
    rw [q7]
    exact ⟨s, hs, Finset.coe_image⟩
  have h : Qz ℝ ((↑) : ↥(s.image v : Set E) → E) := hlin _ hsi
  rwa [Finset.coe_image] at h
theorem bVf.abUo (hv : A.bVf v)
    {s : Finset ι} (hs : s ∈ A.faces) (i : ι) :
    NormedSpace.normalize (v i) ∈ NormedSpace.normalize '' convexHull ℝ (v '' (s : Set ι)) ↔
      i ∈ s := by
  classical
  obtain ⟨L, q7, _, hinj⟩ := hv.2
  have hsi : s.image v ∈ L.faces := by
    rw [q7]
    exact ⟨s, hs, Finset.coe_image⟩
  have hvi : v i ∈ L.vertices := by
    change {v i} ∈ L.faces
    rw [q7]
    exact ⟨{i}, A.singleton_mem i, by simp⟩
  constructor
  · rintro ⟨x, hx, hxi⟩
    have hxs : x ∈ convexHull ℝ (s.image v : Set E) := by
      simpa only [Finset.coe_image] using hx
    have hix : v i = x := hinj (L.vertices_subset_space hvi)
      (SimplicialComplex.convexHull_subset_space hsi hxs) hxi.symm
    have himem := (L.vertex_mem_convexHull_iff hvi hsi).mp (hix ▸ hxs)
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp himem
    exact hv.1 hji ▸ hj
  · intro hi
    exact ⟨v i, subset_convexHull ℝ _ ⟨i, hi, rfl⟩, rfl⟩
end AbstractSimplicialComplex
end
section
open Set NormedSpace
open scoped unitInterval
namespace AbstractSimplicialComplex
variable {ι E : Type*} [Qd E] [Qh ℝ E]
  {A : Qq ι}
noncomputable def aKx.normalized (v : A.aKx E) : A.aKx E :=
  ⟨fun i => NormedSpace.normalize (v.val i), v.property.normalize⟩
theorem aKx.kt2 :
    Qs (aKx.normalized : A.aKx E → A.aKx E) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro v
  exact (khb (v.property.ne_zero i)).comp
    (f := fun v : A.aKx E => v.val i)
    (((continuous_apply i).comp continuous_subtype_val).continuousAt)
theorem aKx.acIn (v : A.aKx E) (i : ι) :
    ‖v.normalized.val i‖ = 1 := norm_normalize (v.property.ne_zero i)
theorem aKx.acIo (v : A.aKx E)
    (hv : ∀ i, ‖v.val i‖ = 1) : v.normalized = v :=
  Subtype.ext (funext fun i => normalize_eq_self_of_norm_eq_one (hv i))
noncomputable def aKx.interpolate (t : I) (v : A.aKx E) :
    A.aKx E :=
  ⟨fun i => (1 - (t : ℝ)) • v.val i + (t : ℝ) • NormedSpace.normalize (v.val i), by
    have h := v.property.rFy (fun x => 1 - (t : ℝ) + (t : ℝ) * ‖x‖⁻¹)
      (fun i => Geometry.SimplicialComplex.acIp
        (inv_pos.mpr (norm_pos_iff.mpr (v.property.ne_zero i))) t.property)
    simpa only [add_smul, mul_smul, NormedSpace.normalize] using h⟩
theorem aKx.niH :
    Qs (fun tv : I × A.aKx E => tv.2.interpolate tv.1) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have ht : Qs (fun tv : I × A.aKx E => (tv.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hv : Qs (fun tv : I × A.aKx E => tv.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hn : Qs (fun tv : I × A.aKx E =>
      NormedSpace.normalize (tv.2.val i)) :=
    (continuous_apply i).comp (continuous_subtype_val.comp
      (aKx.kt2.comp continuous_snd))
  exact ((continuous_const.sub ht).smul hv).add (ht.smul hn)
@[simp] theorem aKx.acIq (v : A.aKx E) :
    v.interpolate 0 = v := by
  apply Subtype.ext
  funext i
  change (1 - (0 : ℝ)) • v.val i + (0 : ℝ) • NormedSpace.normalize (v.val i) = v.val i
  simp
@[simp] theorem aKx.interpolate_one (v : A.aKx E) :
    v.interpolate 1 = v.normalized := by
  apply Subtype.ext
  funext i
  change (1 - (1 : ℝ)) • v.val i + (1 : ℝ) • NormedSpace.normalize (v.val i) =
    NormedSpace.normalize (v.val i)
  simp
abbrev cjq (A : Qq ι) (E : Type*)
    [Qd E] [Qh ℝ E] :=
  {v : A.aKx E // ∀ i, ‖v.val i‖ = 1}
end AbstractSimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def cjk (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) : Prop :=
  ∀ s ∈ K.faces, s.card = 3 → ∀ t ∈ K.faces, t.card = 3 →
    ∀ x ∈ convexHull ℝ (s : Set E), x ∈ convexHull ℝ (t : Set E) →
      (A s x = 0 ↔ A t x = 0)
theorem abBE (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) {F : Type*} (f : E → F) (N : Set F)
    (h : ∀ t ∈ K.faces, t.card = 3 → ∀ x ∈ convexHull ℝ (t : Set E),
      A t x = 0 ↔ f x ∈ N) : K.cjk A := by
  intro s hs hsc t ht htc x hxs hxt
  exact (h s hs hsc x hxs).trans (h t ht htc x hxt).symm
theorem cjk.nlD {K : SimplicialComplex ℝ E}
    {A : Finset E → E →ᵃ[ℝ] ℝ} (h : K.cjk A)
    {s t e : Finset E} (hs : s ∈ K.faces) (hsc : s.card = 3)
    (ht : t ∈ K.faces) (htc : t.card = 3) (hes : e ⊆ s) (het : e ⊆ t) :
    ∀ x ∈ convexHull ℝ (e : Set E), A s x = 0 ↔ A t x = 0 := by
  intro x hx
  exact h s hs hsc t ht htc x (convexHull_mono hes hx) (convexHull_mono het hx)
theorem cjk.acWe {K : SimplicialComplex ℝ E}
    {A : Finset E → E →ᵃ[ℝ] ℝ} (h : K.cjk A)
    {s t e : Finset E} (hs : s ∈ K.faces) (hsc : s.card = 3)
    (ht : t ∈ K.faces) (htc : t.card = 3) (hes : e ⊆ s) (het : e ⊆ t) :
    (A s).aJR e ↔ (A t).aJR e :=
  ⟨fun he => he.rLw (h.nlD hs hsc ht htc hes het),
    fun he => he.rLw (h.nlD ht htc hs hsc het hes)⟩
theorem cjk.acWf {K : SimplicialComplex ℝ E}
    {A : Finset E → E →ᵃ[ℝ] ℝ} (h : K.cjk A)
    {s t e : Finset E} (hs : s ∈ K.faces) (hsc : s.card = 3)
    (ht : t ∈ K.faces) (htc : t.card = 3) (hes : e ⊆ s) (het : e ⊆ t)
    (he : (A s).aJR e) (he' : (A t).aJR e) :
    (A s).bum e he = (A t).bum e he' :=
  AffineMap.acWp he he' (h.nlD hs hsc ht htc hes het)
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
variable {E : Type*} {m n : ℕ}
theorem g0j (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (hinj : Function.Injective (Fin.append u v)) :
    Function.Injective (Fin.snoc u (v 0) : Fin ((m + 1) + 1) → E) ∧
      Function.Injective (Fin.snoc v (u 0) : Fin ((n + 1) + 1) → E) := by
  obtain ⟨hu, hv, hdis⟩ := Fin.append_injective_iff.mp hinj
  constructor
  · apply Fin.snoc_injective_of_injective hu
    rintro ⟨i, hi⟩
    exact hdis i 0 hi
  · apply Fin.snoc_injective_of_injective hv
    rintro ⟨i, hi⟩
    exact hdis 0 i hi.symm
theorem rKX (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin ((m + 1) + 1)) :
    (∃ j, ((mk (Fin.snoc u (v 0))).aq4 i : Set E) =
      ((mk (Fin.append u v)).aq4 j : Set E)) ∨
        ((mk (Fin.snoc u (v 0))).aq4 i : Set E) = {u 0, v 0} := by
  induction i using Fin.lastCases with
  | last =>
    right
    rw [g0q, pair_comm]
  | cast i =>
    left
    exact ⟨i.castAdd (n + 1), congrArg (fun s : Finset E => (s : Set E))
      (kvk u v i)⟩
theorem rKY (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin ((n + 1) + 1)) :
    (∃ j, ((mk (Fin.snoc v (u 0))).aq4 i : Set E) =
      ((mk (Fin.append u v)).aq4 j : Set E)) ∨
        ((mk (Fin.snoc v (u 0))).aq4 i : Set E) = {u 0, v 0} := by
  induction i using Fin.lastCases with
  | last => exact Or.inr (g0q v (u 0))
  | cast i =>
    left
    exact ⟨Fin.natAdd (m + 1) i, congrArg (fun s : Finset E => (s : Set E))
      (kvl u v i)⟩
variable [Qd E] [Qh ℝ E]
theorem i4p (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (hP : (mk (Fin.append u v)).vH)
    (hinj : Function.Injective (Fin.append u v))
    (ahd : segment ℝ (u 0) (v 0) ∩ (mk (Fin.append u v)).boundary ℝ ⊆ {u 0, v 0}) :
    (mk (Fin.snoc u (v 0))).vH ∧
      (mk (Fin.snoc v (u 0))).vH := by
  have hd : segment ℝ ((mk (Fin.append u v)) ((0 : Fin (m + 1)).castAdd (n + 1)))
      ((mk (Fin.append u v)) (Fin.natAdd (m + 1) (0 : Fin (n + 1)))) ∩
        (mk (Fin.append u v)).boundary ℝ ⊆
      {(mk (Fin.append u v)) ((0 : Fin (m + 1)).castAdd (n + 1)),
        (mk (Fin.append u v)) (Fin.natAdd (m + 1) (0 : Fin (n + 1)))} := by
    simpa only [Fin.append_left, Fin.append_right] using ahd
  constructor
  · apply (mk (Fin.append u v)).rKZ hP hinj _ _ hd
    intro i
    simpa only [Fin.append_left, Fin.append_right] using rKX u v i
  · apply (mk (Fin.append u v)).rKZ hP hinj _ _ hd
    intro i
    simpa only [Fin.append_left, Fin.append_right] using rKY u v i
end Polygon
end
section
open Set
namespace Polygon
variable {E : Type*} [Qd E] [Qh ℝ E] {n m : ℕ}
theorem gVi (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (t : Fin (m + 2) → ℝ) (ht : StrictMono t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 1)) = 1) :
    Function.Injective (P.bNB t) := by
  have u7 (j : Fin (m + 1)) : t j.castSucc ∈ Ico (0 : ℝ) 1 := by
    constructor
    · rw [← ht0]
      exact ht.monotone (Fin.zero_le _)
    · rw [← ht1]
      apply ht
      change j.val < m + 1
      exact j.isLt
  intro k l he
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective l
  rw [P.duC, P.duC] at he
  obtain ⟨hi, hj⟩ := P.nld hP hinj (u7 j) (u7 j') he
  exact congrArg finProdFinEquiv (Prod.ext hi (Fin.castSucc_injective (m + 1) (ht.injective hj)))
theorem gVh (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (t : Fin (m + 2) → ℝ) (ht : StrictMono t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 1)) = 1) :
    (P.bNB t).vH := by
  have u7 (j : Fin (m + 2)) : t j ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [← ht0]
      exact ht.monotone (Fin.zero_le _)
    · rw [← ht1]
      exact ht.monotone (Fin.le_last _)
  have j6 (i : Fin (n + 3)) (j : Fin (m + 1)) (r : ℝ) :
      AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) r ∈
        ((P.bNB t).aq4 (finProdFinEquiv (i, j)) : Set E) ↔
      r = t j.castSucc ∨ r = t j.succ := by
    simp only [aq4, Finset.coe_pair, mem_insert_iff, mem_singleton_iff,
      P.duC, P.iUs t ht0 ht1,
      (AffineMap.lineMap_injective ℝ (P.c6i hinj i)).eq_iff]
  have hold (i : Fin (n + 3)) (j : Fin (m + 1)) {r : ℝ}
      (hr : r ∈ Icc (t j.castSucc) (t j.succ)) : r ∈ Icc (0 : ℝ) 1 :=
    ⟨(u7 _).1.trans hr.1, hr.2.trans (u7 _).2⟩
  have agu (i : Fin (n + 3)) (j : Fin (m + 1)) {r : ℝ}
      (hr : r ∈ Icc (t j.castSucc) (t j.succ))
      (hv : AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) r ∈ range P) :
      r = t j.castSucc ∨ r = t j.succ := by
    obtain ⟨v, hv⟩ := hv
    have b0S := (P.aVV hP hinj v i).mp
      (show P v ∈ P.edgeSet ℝ i from ⟨r, hold i j hr, hv.symm⟩)
    rcases b0S with b0S | b0S
    · have hr0 : r = 0 := AffineMap.lineMap_injective ℝ (P.c6i hinj i)
        (by rw [AffineMap.lineMap_apply_zero]; exact hv.symm.trans (congrArg P b0S))
      exact Or.inl (le_antisymm (by linarith [(u7 j.castSucc).1]) hr.1)
    · have hr1 : r = 1 := AffineMap.lineMap_injective ℝ (P.c6i hinj i)
        (by rw [AffineMap.lineMap_apply_one]; exact hv.symm.trans (congrArg P b0S))
      exact Or.inr (le_antisymm hr.2 (by linarith [(u7 j.succ).2]))
  intro k l x hx
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective l
  by_cases hi : i = i'
  · subst i'
    by_cases hj : j = j'
    · subst j'
      rw [inter_self, ← brM]
      exact hx.1
    · obtain ⟨r, hr, hrx⟩ := (P.gfw t ht ht0 ht1 i j) ▸ hx.1
      obtain ⟨s, hs, hsx⟩ := (P.gfw t ht ht0 ht1 i j') ▸ hx.2
      have hrs : r = s := AffineMap.lineMap_injective ℝ
        (P.c6i hinj i) (hrx.trans hsx.symm)
      subst s
      obtain ⟨hjr, hjr'⟩ := ht.mXP hj hr hs
      apply subset_convexHull ℝ _
      exact hrx ▸ ⟨(j6 i j r).mpr hjr, (j6 i j' r).mpr hjr'⟩
  · obtain ⟨r, hr, hrx⟩ := (P.gfw t ht ht0 ht1 i j) ▸ hx.1
    obtain ⟨s, hs, hsx⟩ := (P.gfw t ht ht0 ht1 i' j') ▸ hx.2
    have hxi : x ∈ P.edgeSet ℝ i := ⟨r, hold i j hr, hrx⟩
    have dac : x ∈ P.edgeSet ℝ i' := ⟨s, hold i' j' hs, hsx⟩
    have hxv : x ∈ range P := by
      by_contra h
      exact hi (P.dKD hP hinj h hxi dac)
    apply subset_convexHull ℝ _
    exact ⟨hrx ▸ (j6 i j r).mpr (agu i j hr (hrx.symm ▸ hxv)),
      hsx ▸ (j6 i' j' s).mpr (agu i' j' hs (hsx.symm ▸ hxv))⟩
end Polygon
end
section
open Set Metric
theorem Metric.ac2w {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] (δ : ℝ) (s : Set E) (t : Set F) :
    thickening δ (s ×ˢ t) = thickening δ s ×ˢ thickening δ t := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨u, v⟩, huv, hd⟩ := mem_thickening_iff.mp hx
    have hdist : dist x.1 u < δ ∧ dist x.2 v < δ := max_lt_iff.mp hd
    exact ⟨mem_thickening_iff.mpr ⟨u, huv.1, hdist.1⟩,
      mem_thickening_iff.mpr ⟨v, huv.2, hdist.2⟩⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨u, hu, hdu⟩ := mem_thickening_iff.mp hx
    obtain ⟨v, hv, hdv⟩ := mem_thickening_iff.mp hy
    exact mem_thickening_iff.mpr ⟨(u, v), ⟨hu, hv⟩, max_lt_iff.mpr ⟨hdu, hdv⟩⟩
theorem ac2x
    {E F : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Qd F] [Qh ℝ F]
    [FiniteDimensional ℝ F] (hdim : 2 < Module.finrank ℝ (E × F))
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    IsSimplyConnected (thickening δ (closedBall (0 : E) r ×ˢ {(0 : F)}) \
      (closedBall (0 : E) r ×ˢ {(0 : F)})) := by
  rw [ac2w, thickening_closedBall hδ hr, thickening_singleton, add_comm δ r]
  exact ac2y hdim hr hδ
namespace OpenPartialHomeomorph
theorem ac2z
    {E F X : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Qd F] [Qh ℝ F]
    [FiniteDimensional ℝ F] [Qb X] [T2Space X]
    (hdim : 2 < Module.finrank ℝ (E × F)) (Q : Qg (E × F) X)
    {r : ℝ} (hr : 0 ≤ r) (hsource : closedBall (0 : E) r ×ˢ {(0 : F)} ⊆ Q.source)
    {W : Set X} (hW : IsOpen W) (hCW : Q '' (closedBall (0 : E) r ×ˢ {(0 : F)}) ⊆ W) :
    ∃ V : Set X, IsOpen V ∧ Q '' (closedBall (0 : E) r ×ˢ {(0 : F)}) ⊆ V ∧
      closure V ⊆ W ∧ Qm (closure V) ∧
      IsSimplyConnected (V \ Q '' (closedBall (0 : E) r ×ˢ {(0 : F)})) := by
  let C : Set (E × F) := closedBall (0 : E) r ×ˢ {(0 : F)}
  have hC : Qm C := (isCompact_closedBall (0 : E) r).prod isCompact_singleton
  have hD : IsOpen (Q.source ∩ Q ⁻¹' W) :=
    Q.continuousOn_toFun.isOpen_inter_preimage Q.open_source hW
  have hCD : C ⊆ Q.source ∩ Q ⁻¹' W :=
    fun x hx => ⟨hsource hx, hCW ⟨x, hx, rfl⟩⟩
  obtain ⟨δ, hδ, hδD⟩ := hC.exists_cthickening_subset_open hD hCD
  have hthick : thickening δ C ⊆ Q.source :=
    (thickening_subset_cthickening δ C).trans (hδD.trans inter_subset_left)
  let V : Set X := Q '' thickening δ C
  let D : Set X := Q '' cthickening δ C
  have hDc : Qm D := hC.cthickening.image_of_continuousOn
    (Q.continuousOn_toFun.mono (hδD.trans inter_subset_left))
  have hVD : closure V ⊆ D :=
    closure_minimal (image_mono (thickening_subset_cthickening δ C)) hDc.isClosed
  refine ⟨V, Q.isOpen_image_of_subset_source isOpen_thickening hthick,
    image_mono (self_subset_thickening hδ C), ?_,
    hDc.of_isClosed_subset isClosed_closure hVD, ?_⟩
  · rintro x hx
    obtain ⟨z, hz, rfl⟩ := hVD hx
    exact (hδD hz).2
  · change IsSimplyConnected ((Q '' thickening δ C) \ Q '' C)
    rw [← (Q.injOn.mono hthick).image_sdiff_subset (self_subset_thickening hδ C)]
    exact Q.nlN (sdiff_subset.trans hthick)
      (ac2x hdim hr hδ)
theorem ac2A
    {E F X : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Qd F] [Qh ℝ F]
    [FiniteDimensional ℝ F] [Qb X] [T2Space X] [CompactSpace X]
    (hdim : 2 < Module.finrank ℝ (E × F)) (Q : Qg (E × F) X)
    {r : ℝ} (hr : 0 ≤ r) (hsource : closedBall (0 : E) r ×ˢ {(0 : F)} ⊆ Q.source)
    {A : Set X} (hA : Qm A)
    (hdis : Disjoint A (Q '' (closedBall (0 : E) r ×ˢ {(0 : F)}))) :
    ∃ K : Set X, Qm K ∧ A ⊆ interior K ∧
      Disjoint K (Q '' (closedBall (0 : E) r ×ˢ {(0 : F)})) ∧
      IsSimplyConnected (Kᶜ \ Q '' (closedBall (0 : E) r ×ˢ {(0 : F)})) := by
  have hCA : Q '' (closedBall (0 : E) r ×ˢ {(0 : F)}) ⊆ Aᶜ :=
    fun x hx hxA => disjoint_left.mp hdis hxA hx
  obtain ⟨V, hV, hCV, hVA, _, hsc⟩ :=
    Q.ac2z hdim hr hsource
      hA.isClosed.isOpen_compl hCA
  refine ⟨Vᶜ, hV.isClosed_compl.isCompact, ?_, ?_, ?_⟩
  · rw [interior_compl]
    exact fun x hx hxV => hVA hxV hx
  · exact disjoint_left.mpr fun x hx hxC => hx (hCV hxC)
  · simpa only [compl_compl] using hsc
end OpenPartialHomeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem nmk
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices)
    {β : ℝ} (hreg : ∀ z ∈ K.vertices, z ≠ q → A z < 0 ∨ β < A z)
    {s : Finset E} (hs : s ∈ K.faces)
    (adi : convexHull ℝ (s : Set E) ∩ {z | A z = 0} ⊆ {q})
    {x : E} (hxs : x ∈ convexHull ℝ (s : Set E)) (hxA : A x ∈ Ioc 0 β) :
    q ∈ s ∧ ∀ z ∈ s, z ≠ q → β < A z := by
  classical
  have mo : ∃ v ∈ s, 0 < A v := by
    by_contra h
    push Not at h
    have ac2W : A x ≤ 0 :=
      convexHull_min h ((convex_Iic (0 : ℝ)).affine_preimage A) hxs
    exact hxA.1.not_ge ac2W
  obtain ⟨v, hvs, hv⟩ := mo
  have j9d (z : E) (hzs : z ∈ s) : ¬A z < 0 := by
    intro hz
    let e : Finset E := {z, v}
    have hes : e ⊆ s := by simp [e, Finset.insert_subset_iff, hzs, hvs]
    have he : e ∈ K.faces := K.down_closed hs hes (by simp [e])
    have hAe : A.aJR e := ⟨z, v, hz, hv, by simp [e]⟩
    have hp := A.dix e hAe
    have hpq : A.bum e hAe = q :=
      mem_singleton_iff.mp (adi ⟨convexHull_mono hes hp.1, hp.2⟩)
    exact K.i4D A he hAe hqK hpq
  have abZ (z : E) (hz : z ∈ s) (hzq : z ≠ q) : β < A z :=
    (hreg z (K.down_closed hs (Finset.singleton_subset_iff.mpr hz)
      (Finset.singleton_nonempty z)) hzq).resolve_left (j9d z hz)
  refine ⟨?_, abZ⟩
  by_contra hqs
  have am4 : ∀ z ∈ s, β < A z :=
    fun z hz => abZ z hz (fun h => hqs (h ▸ hz))
  have fPA : β < A x :=
    convexHull_min am4 ((convex_Ioi β).affine_preimage A) hxs
  exact fPA.not_ge hxA.2
theorem nkD
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) {q : E}
    (hqK : q ∈ K.vertices) (hAq : A q = 0) {β c : ℝ} (hβ : 0 < β)
    (hreg : ∀ z ∈ K.vertices, z ≠ q → A z < 0 ∨ β < A z)
    {s : Finset E} (hs : s ∈ K.faces) (hsc : s.card = 3)
    (adi : convexHull ℝ (s : Set E) ∩ {z | A z = 0} ⊆ {q})
    (hc : c ∈ Ioc 0 β) :
    convexHull ℝ (s : Set E) ∩ {x | A x = c} =
      AffineMap.homothety q (c / β) ''
        (convexHull ℝ (s : Set E) ∩ {x | A x = β}) := by
  classical
  by_cases hpos : ∃ x ∈ convexHull ℝ (s : Set E), A x ∈ Ioc 0 β
  · obtain ⟨x, hxs, hxA⟩ := hpos
    obtain ⟨hqs, abZ⟩ :=
      K.nmk A hqK hreg hs adi hxs hxA
    have hcard : (s.erase q).card = 2 := by rw [Finset.card_erase_of_mem hqs, hsc]
    obtain ⟨u, v, _, huv⟩ := Finset.card_eq_two.mp hcard
    have hu : u ∈ s.erase q := by rw [huv]; simp
    have hv : v ∈ s.erase q := by rw [huv]; simp
    have hset : (s : Set E) = insert q {u, v} := by
      rw [← Finset.insert_erase hqs, huv]
      simp
    rw [hset]
    exact A.acQD hAq hβ
      (abZ u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1)
      (abZ v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1) hc
  · have hempty (t : ℝ) (ht : t ∈ Ioc 0 β) :
        convexHull ℝ (s : Set E) ∩ {x | A x = t} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hpos
      refine ⟨x, hx.1, ?_⟩
      rw [hx.2]
      exact ht
    rw [hempty c hc, hempty β ⟨hβ, le_rfl⟩, image_empty]
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qt E]
def kuk (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) (q : E) : Option (K.cXi A) → Finset E
  | none => {q}
  | some e => e.val
theorem acLr (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) (q : E) (e : K.cXi A)
    (v : Option (K.cXi A)) :
    (K.du9 A q).Adj (some e) v ↔
      e.val ∪ K.kuk A q v ∈ K.faces ∧
        (e.val ∪ K.kuk A q v).card = 3 := by
  cases v with
  | none =>
    change (insert q e.val ∈ K.faces ∧ (insert q e.val).card = 3) ↔
      (e.val ∪ {q} ∈ K.faces ∧ (e.val ∪ {q}).card = 3)
    rw [Finset.union_singleton]
  | some f =>
    constructor
    · rintro ⟨hne, t, ht, hcard, het, hft⟩
      have hef : e.val ≠ f.val := fun h => hne (Subtype.ext h)
      have hu := Finset.gfe (AffineMap.aJR.card A e.property.2)
        (AffineMap.aJR.card A f.property.2) hcard het hft hef
      change e.val ∪ f.val ∈ K.faces ∧ (e.val ∪ f.val).card = 3
      rw [hu]
      exact ⟨ht, hcard⟩
    · rintro ⟨ht, hcard⟩
      have hne : e ≠ f := by
        intro h
        subst f
        change (e.val ∪ e.val).card = 3 at hcard
        rw [Finset.union_self, AffineMap.aJR.card A e.property.2] at hcard
        omega
      exact ⟨hne, e.val ∪ f.val, ht, hcard, Finset.subset_union_left, Finset.subset_union_right⟩
theorem rHd (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hAq : A q = 0)
    (hzero : ∀ v ∈ K.vertices, A v = 0 → v = q)
    (e : K.cXi A) {t : Finset E}
    (ht : t ∈ K.faces) (hcard : t.card = 3) (het : e.val ⊆ t) :
    ∃! v : Option (K.cXi A),
      e.val ∪ K.kuk A q v = t := by
  classical
  have hne : q ∉ e.val := fun hq => e.property.2.ne_zero hq hAq
  by_cases hqt : q ∈ t
  · have b9E : e.val ⊆ t.erase q := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hne (h ▸ hx), het hx⟩
    have heq : e.val = t.erase q := Finset.eq_of_subset_of_card_le b9E (by
      rw [Finset.card_erase_of_mem hqt, hcard, AffineMap.aJR.card A e.property.2])
    refine ⟨none, ?_, fun v hv => ?_⟩
    · change e.val ∪ {q} = t
      rw [Finset.union_singleton, heq, Finset.insert_erase hqt]
    · cases v with
      | none => rfl
      | some f =>
        have i4O : q ∈ e.val ∪ f.val := hv.symm ▸ hqt
        rcases Finset.mem_union.mp i4O with he | hf
        · exact False.elim (hne he)
        · exact False.elim (f.property.2.ne_zero hf hAq)
  · have hreg : ∀ v ∈ t, A v ≠ 0 := by
      intro v hv hz
      have hvK := K.down_closed ht (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
      exact hqt (hzero v hvK hz ▸ hv)
    have gfy := (A.dtw e.val
      (fun v hv => hreg v (het hv))).mp e.property.2
    obtain ⟨f, hf, i4P⟩ := gfy.i4L hcard het
    have hfA := (A.dtw f (fun v hv => hreg v (hf.2.1 hv))).mpr hf.1
    have hfK : f ∈ K.faces := K.down_closed ht hf.2.1
      (Finset.card_pos.mp (by rw [hf.1.card]; decide))
    let f' : K.cXi A := ⟨f, hfK, hfA⟩
    refine ⟨some f', ?_, fun v hv => ?_⟩
    · exact Finset.gfe gfy.card hf.1.card hcard het hf.2.1 hf.2.2.symm
    · cases v with
      | none =>
        have i4O : q ∈ e.val ∪ {q} := Finset.mem_union_right _ (Finset.mem_singleton_self q)
        exact False.elim (hqt (hv ▸ i4O))
      | some g =>
        have hgt : g.val ⊆ t := hv ▸ Finset.subset_union_right
        have hge : g.val ≠ e.val := by
          intro h
          have hsize : (e.val ∪ g.val).card = 3 := hv ▸ hcard
          rw [h, Finset.union_self, gfy.card] at hsize
          omega
        have nlB := (A.dtw g.val
          (fun w hw => hreg w (hgt hw))).mp g.property.2
        exact congrArg some (Subtype.ext (i4P g.val ⟨nlB, hgt, hge⟩))
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qh ℝ E]
  [FiniteDimensional ℝ E]
theorem fwq (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = Module.finrank ℝ E + 1)
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    x ∈ interior K.space := by
  let b := (K.indep hs).bY5 hcard
  have h : x ∈ interior (convexHull ℝ (range b)) :=
    b.eBW (by simpa [b] using hx)
  exact interior_mono (by simpa [b] using K.convexHull_subset_space hs) h
theorem iN1 (K : SimplicialComplex ℝ E)
    {f t u : Finset E} (kvG : f.card = Module.finrank ℝ E)
    (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (htcard : t.card = Module.finrank ℝ E + 1)
    (hucard : u.card = Module.finrank ℝ E + 1)
    (hft : f ⊆ t) (hfu : f ⊆ u) (htu : t ≠ u)
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (f : Set E))) :
    x ∈ interior (convexHull ℝ (t : Set E) ∪ convexHull ℝ (u : Set E)) := by
  classical
  obtain ⟨p, hpf, hpt⟩ := Finset.exists_eq_insert_iff.mpr
    (And.intro hft (show f.card + 1 = t.card by omega))
  obtain ⟨q, hqf, hqu⟩ := Finset.exists_eq_insert_iff.mpr
    (And.intro hfu (show f.card + 1 = u.card by omega))
  have hpq : p ≠ q := by
    intro he
    apply htu
    rw [← hpt, ← hqu, he]
  have hpmem : p ∈ t := by rw [← hpt]; exact Finset.mem_insert_self p f
  let i : t := ⟨p, hpmem⟩
  let b := (K.indep ht).bY5 htcard
  have aNM : b '' {j : t | j ≠ i} = (f : Set E) := by
    ext y
    constructor
    · rintro ⟨j, hj, rfl⟩
      change (j : E) ∈ f
      have hjp : (j : E) ≠ p := fun he => hj (Subtype.ext he)
      have hjt := (Finset.ext_iff.mp hpt (j : E)).mpr j.property
      exact (Finset.mem_insert.mp hjt).resolve_left hjp
    · intro hy
      refine ⟨⟨y, hft hy⟩, ?_, rfl⟩
      intro he
      have he' : y = p := congrArg Subtype.val he
      exact hpf (he' ▸ (show y ∈ f from hy))
  have hrange : range b = (t : Set E) := (K.indep ht).iZh htcard
  have nlT : range (Function.update b i q) = (u : Set E) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hji : j = i
      · subst j
        rw [Function.update_self, ← hqu]
        exact Finset.mem_insert_self q f
      · rw [Function.update_of_ne hji]
        have hjf : b j ∈ (f : Set E) := by
          rw [← aNM]
          exact mem_image_of_mem b hji
        exact hfu hjf
    · intro hy
      rw [← hqu] at hy
      rcases Finset.mem_insert.mp hy with he | hyf
      · exact ⟨i, by simpa only [Function.update_self] using he.symm⟩
      · change y ∈ (f : Set E) at hyf
        rw [← aNM] at hyf
        obtain ⟨j, hj, rfl⟩ := hyf
        exact ⟨j, Function.update_of_ne hj q b⟩
  have kL : affineSpan ℝ (range (Function.update b i q)) = ⊤ := by
    rw [nlT]
    simpa using ((K.indep hu).bY5 hucard).tot
  have aIa : x ∈ intrinsicInterior ℝ (convexHull ℝ (b '' {j : t | j ≠ i})) := by
    rw [aNM]
    exact hx
  have hxi : b.coord i x = 0 := b.gcs
    (s := {j : t | j ≠ i}) (by simp)
    (convexHull_subset_affineSpan _ (intrinsicInterior_subset aIa))
  have hxpos : ∀ j, j ≠ i → 0 < b.coord j x := fun j hj =>
    b.m6U aIa hj
  have acXq : t ∩ u = f := by
    ext y
    simp only [← hpt, ← hqu, Finset.mem_inter, Finset.mem_insert]
    aesop
  have hinter : ∀ y ∈ convexHull ℝ (range b) ∩
      convexHull ℝ (range (Function.update b i q)), b.coord i y = 0 := by
    intro y hy
    rw [hrange, nlT] at hy
    have hyf := K.inter_subset_convexHull ht hu hy
    rw [← Finset.coe_inter, acXq, ← aNM] at hyf
    exact b.gcs (s := {j : t | j ≠ i}) (by simp)
      (convexHull_subset_affineSpan _ hyf)
  have aga := b.acXr i q x kL hxi hxpos hinter
  rw [hrange, nlT] at aga
  exact aga
theorem fte (K : SimplicialComplex ℝ E)
    {f t u : Finset E} (kvG : f.card = Module.finrank ℝ E)
    (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (htcard : t.card = Module.finrank ℝ E + 1)
    (hucard : u.card = Module.finrank ℝ E + 1)
    (hft : f ⊆ t) (hfu : f ⊆ u) (htu : t ≠ u)
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (f : Set E))) :
    x ∈ interior K.space :=
  interior_mono (union_subset (K.convexHull_subset_space ht)
    (K.convexHull_subset_space hu))
      (K.iN1 kvG ht hu htcard hucard hft hfu htu hx)
end Geometry.SimplicialComplex
end
section
open Set
namespace PoincareMT.aY
theorem aaoc
    {X κ : Type*} [Qb X] [T2Space X] {R Q : Set X}
    (S O : κ → Set X) (hS : ∀ i, Qm (S i))
    (W : ∀ i, (S i × unitInterval) ≃ₜ closure (O i))
    (hQ : Q = R \ ⋃ i, O i)
    (hO : ∀ i, IsOpen (O i)) (hOR : ∀ i, closure (O i) ⊆ R)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hSC : ∀ i, S i ⊆ closure (O i))
    (hopen : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hcenter : ∀ i z, (W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2) :
    ∃ (HB : ∀ i, S i ≃ₜ S i) (c : κ → X × ℝ → X),
      (∀ i, Qo (c i) (S i ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ i, Topology.IsEmbedding
        (fun z : (S i ×ˢ Icc (-1 : ℝ) 1 : Set (X × ℝ)) => c i z)) ∧
      (∀ i (z : S i), c i ((z : X),0) = (HB i z : X)) ∧
      (∀ i, c i '' (S i ×ˢ Ioo (-1 : ℝ) 1) = O i) ∧
      (∀ i, IsOpen (c i '' (S i ×ˢ Ioo (-1 : ℝ) 1))) ∧
      (∀ i (b : Bool), c i '' (S i ×ˢ ({if b then (1 : ℝ) else -1} : Set ℝ)) ⊆ Q) ∧
      Disjoint (⋃ i, S i) Q := by
  classical
  choose HB c hc hi hzero dRt d4R j6 hSO using
    fun i => aamh (hS i) (W i) (hO i) (hSC i)
      (hopen i) (hcenter i)
  refine ⟨HB,c,hc,hi,hzero,dRt,fun i => (dRt i).symm ▸ hO i,?_,?_⟩
  · intro i b x hx
    have hxF := j6 i b hx
    rw [hQ]
    refine ⟨hOR i (frontier_subset_closure hxF),?_⟩
    intro xQ
    obtain ⟨j,hj⟩ := mem_iUnion.mp xQ
    by_cases hji : j = i
    · exact hxF.2 ((hO i).interior_eq.symm ▸ (hji ▸ hj))
    · exact disjoint_left.mp (hdis (Ne.symm hji))
        (frontier_subset_closure hxF) (subset_closure hj)
  · apply disjoint_left.mpr
    intro x hxS hxQ
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxS
    exact (hQ.subset hxQ).2 (mem_iUnion.mpr ⟨i,hSO i hi⟩)
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY.aeQ
theorem aaVW
    {X A : Type*} [Qb X] [Qb A]
    {S O K : Set X} (W : (A × unitInterval) ≃ₜ K)
    (hO : IsOpen O) (hOK : O ⊆ K) (hSO : S ⊆ O)
    (hcenter : ∀ z, (W z : X) ∈ S ↔ (z.2 : ℝ) = 1/2)
    (γ : C(unitInterval,X)) (f0Q : γ 0 ∈ S)
    (aaWT : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∉ S) :
    ∃ (ε : ℝ) (positive : Bool), 0 < ε ∧ ε ≤ 1/2 ∧
      (∀ t : unitInterval, (t : ℝ) < ε → γ t ∈ O) ∧
      ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < ε →
        ∀ z : A × unitInterval, (W z : X) = γ t →
          if positive then 1/2 < (z.2 : ℝ) else (z.2 : ℝ) < 1/2 := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (hO.preimage γ.continuous) 0 (hSO f0Q)
  let ε := min r (1/2)
  have hε : 0 < ε := lt_min hr (by norm_num)
  have aHu : ε ≤ 1/2 := min_le_right _ _
  have hmaps (t : unitInterval) (ht : (t : ℝ) < ε) : γ t ∈ O := by
    apply hball
    change dist (t : ℝ) 0 < r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact ht.trans_le (min_le_left _ _)
  let u (t : Ioo (0 : ℝ) ε) : unitInterval := ⟨t,t.property.1.le,
    t.property.2.le.trans (aHu.trans (by norm_num))⟩
  let lift (t : Ioo (0 : ℝ) ε) : K := ⟨γ (u t),hOK (hmaps (u t) t.property.2)⟩
  have hlift : Qs lift :=
    (γ.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  let height (t : Ioo (0 : ℝ) ε) : ℝ := (W.symm (lift t)).2
  have hh : Qs height :=
    continuous_subtype_val.comp (continuous_snd.comp (W.symm.continuous.comp hlift))
  have hne (t : Ioo (0 : ℝ) ε) : height t ≠ 1/2 := by
    intro he
    have hS := (hcenter (W.symm (lift t))).mpr he
    rw [W.apply_symm_apply] at hS
    exact aaWT (u t) t.property.1 (t.property.2.trans_le
      (aHu.trans (by norm_num))) hS
  let : PreconnectedSpace (Ioo (0 : ℝ) ε) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  obtain ⟨positive,mo⟩ : ∃ positive : Bool, ∀ t : Ioo (0 : ℝ) ε,
      if positive then 1/2 < height t else height t < 1/2 := by
    rcases isPreconnected_univ.mapsTo_Ioi_or_Iio hh.continuousOn (fun t _ => hne t) with hp | hn
    · exact ⟨true,fun t => hp (mem_univ t)⟩
    · exact ⟨false,fun t => hn (mem_univ t)⟩
  refine ⟨ε,positive,hε,aHu,hmaps,?_⟩
  intro t ht hte z hz
  let v : Ioo (0 : ℝ) ε := ⟨t,ht,hte⟩
  have hv : W z = lift v := Subtype.ext hz
  have hsymm : W.symm (lift v) = z := by rw [← hv,W.symm_apply_apply]
  simpa only [height,hsymm] using mo v
end PoincareMT.aY.aeQ
end
section
open Set
namespace PoincareMT.aY.eEP
local notation "P2" => (ℝ × ℝ)
theorem actA
    {I J : Type*} [Finite I] [Finite J]
    (a b : I → P2) (c d : J → P2) (hcd : ∀ j, c j ≠ d j)
    (ej2 : ∀ i k, i ≠ k →
      segment ℝ (a i) (b i) ∩ segment ℝ (a k) (b k) ⊆ {a i, b i})
    (ej3 : ∀ j k, j ≠ k →
      segment ℝ (c j) (d j) ∩ segment ℝ (c k) (d k) ⊆ {c j, d j})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : P2, ‖v‖ < ε ∧
      ((⋃ i, segment ℝ (a i) (b i)) ∩ ⋃ j, segment ℝ (c j + v) (d j + v)).Finite ∧
      ∀ p ∈ (⋃ i, segment ℝ (a i) (b i)) ∩ ⋃ j, segment ℝ (c j + v) (d j + v),
        ∀ O : Set P2, IsOpen O → p ∈ O →
        ∃ (F : P2 ≃ᴬ[ℝ] P2) (U : Set P2),
          IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ F 0 = p ∧
          (∀ z, F z ∈ U → (F z ∈ ⋃ i, segment ℝ (a i) (b i) ↔ z.2 = 0)) ∧
          ∀ z, F z ∈ U → (F z ∈ ⋃ j, segment ℝ (c j + v) (d j + v) ↔ z.1 = 0) := by
  obtain ⟨v, hv, hav⟩ := act9 a b c d hε
  refine ⟨v, hv, acua a b (fun j => c j + v)
    (fun j => d j + v) (fun i j =>
      acub (hav i j).1), ?_⟩
  intro p hp O hO hpO
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp.1
  obtain ⟨j, hj⟩ := mem_iUnion.mp hp.2
  obtain ⟨ha, hb, hc, hd⟩ := hav i j
  have hopen := acuc ha hb hc hd ⟨hi, hj⟩
  have hlin := acud
    (fun h => hcd j (add_right_cancel h)) ha (dvE _ _ hi) (dvE _ _ hj)
  have hleft : ∀ k, p ∈ segment ℝ (a k) (b k) → k = i := by
    intro k hk
    by_contra hki
    have j6 := ej2 i k (Ne.symm hki) ⟨hi, hk⟩
    simp only [mem_insert_iff, mem_singleton_iff] at j6
    rcases j6 with rfl | rfl
    · exact ha (dvE _ _ hj)
    · exact hb (dvE _ _ hj)
  have aXZ (k : J) :
      p ∈ segment ℝ (c k + v) (d k + v) ↔ p - v ∈ segment ℝ (c k) (d k) := by
    have hpv : v + (p - v) = p := by abel
    simpa only [hpv, add_comm v (c k), add_comm v (d k)] using
      (mem_segment_translate ℝ v (x := p - v) (b := c k) (c := d k))
  have hright : ∀ k, p ∈ segment ℝ (c k + v) (d k + v) → k = j := by
    intro k hk
    by_contra hkj
    have j6 := ej3 j k (Ne.symm hkj) ⟨(aXZ j).mp hj, (aXZ k).mp hk⟩
    simp only [mem_insert_iff, mem_singleton_iff] at j6
    rcases j6 with hpc | hpd
    · exact hc ((sub_eq_iff_eq_add.mp hpc) ▸ dvE _ _ hi)
    · exact hd ((sub_eq_iff_eq_add.mp hpd) ▸ dvE _ _ hi)
  exact acue a b (fun j => c j + v) (fun j => d j + v)
    i j hlin hopen hleft hright hO hpO
end PoincareMT.aY.eEP
end
section
open Set SignType
namespace PoincareMT.aY.dO.Annuli.aqN
variable {B X P ι : Type*} [Qb B] [Qb X]
  [Qb P]
private theorem ackU {U : Set (B × ℝ)} (hU : IsOpen U)
    (p : B) (hp : (p, (0 : ℝ)) ∈ U) :
    ∃ W : Set B, IsOpen W ∧ p ∈ W ∧ ∃ r : ℝ, 0 < r ∧
      W ×ˢ Ioo (-r) r ⊆ U := by
  obtain ⟨W, V, hW, hpW, hV, hzero, hsub⟩ :=
    mem_nhds_prod_iff'.mp (hU.mem_nhds hp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzero)
  refine ⟨W, hW, hpW, r, hr, ?_⟩
  intro z hz
  apply hsub ⟨hz.1, hball ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hz.2
private theorem ackV {U : Set (B × ℝ)}
    (hU : IsOpen U) (g : B × ℝ → ℝ) (hg : Qo g U)
    (hzero : ∀ z ∈ U, g z = 0 ↔ z.2 = 0)
    (p : B) (hp : (p, (0 : ℝ)) ∈ U) :
    ∃ s : Qw, s ≠ 0 ∧ ∃ W : Set B, IsOpen W ∧ p ∈ W ∧
      ∃ r : ℝ, 0 < r ∧ W ×ˢ Ioo (-r) r ⊆ U ∧
        ∀ q ∈ W, ∀ t ∈ Ioo (0 : ℝ) r, sign (g (q, t)) = s := by
  obtain ⟨V, hV, hpV, r, hr, hsub⟩ := ackU hU p hp
  have kF : r / 2 ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have hgne (q : B) (hq : q ∈ V) : g (q, r / 2) ≠ 0 := by
    intro he
    have := (hzero _ (hsub ⟨hq, kF⟩)).mp he
    linarith
  let s := sign (g (p, r / 2))
  have hgc : Qo (fun q => sign (g (q, r / 2))) V := by
    have hc : Qo (fun q => g (q, r / 2)) V :=
      hg.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun q hq => hsub ⟨hq, kF⟩)
    intro q hq
    exact (continuousAt_sign_of_ne_zero (hgne q hq)).comp_continuousWithinAt
      (f := fun q => g (q, r / 2))
      (hc q hq)
  let W := V ∩ (fun q => sign (g (q, r / 2))) ⁻¹' {s}
  have hW : IsOpen W := hgc.isOpen_inter_preimage hV (isOpen_discrete _)
  refine ⟨s, sign_ne_zero.mpr (hgne p hpV), W, hW, ⟨hpV, rfl⟩,
    r, hr, fun z hz => hsub ⟨hz.1.1, hz.2⟩, ?_⟩
  intro q hq t ht
  have kH : Qo (fun t => sign (g (q, t))) (Ioo (0 : ℝ) r) := by
    have hc : Qo (fun t => g (q, t)) (Ioo (0 : ℝ) r) := by
      apply hg.comp (continuous_const.prodMk continuous_id).continuousOn
      intro t ht
      exact hsub ⟨hq.1, lt_trans (neg_lt_zero.mpr hr) ht.1, ht.2⟩
    intro t ht
    have htU : (q, t) ∈ U := hsub ⟨hq.1, by constructor <;> linarith [ht.1, ht.2]⟩
    apply (continuousAt_sign_of_ne_zero ?_).comp_continuousWithinAt
      (hc t ht)
    intro he
    exact (ne_of_gt ht.1) ((hzero _ htU).mp he)
  have hconn := (convex_Ioo (0 : ℝ) r).isPreconnected.image _ kH
  have heq := hconn.subsingleton (mem_image_of_mem _ ht)
    (mem_image_of_mem _ (show r / 2 ∈ Ioo (0 : ℝ) r from ⟨by linarith, by linarith⟩))
  exact heq.trans hq.2
def dib (E : ι → Qg X (P × ℝ))
    (F : B × ℝ → X) (p : B) (s : Qw) : Prop :=
  s ≠ 0 ∧ ∃ i : ι, ∃ W : Set B, IsOpen W ∧ p ∈ W ∧ ∃ r : ℝ, 0 < r ∧
    (∀ q ∈ W, F (q, 0) ∈ (E i).source) ∧
    ∀ q ∈ W, ∀ t ∈ Ioo (0 : ℝ) r, sign (E i (F (q, t))).2 = s
theorem ackW
    {S : Set X} {U : Set (B × ℝ)} (hU : IsOpen U)
    (F : B × ℝ → X) (hF : Qo F U)
    (hbase : ∀ p, (p, (0 : ℝ)) ∈ U)
    (hzero : ∀ z ∈ U, F z ∈ S ↔ z.2 = 0)
    (E : ι → Qg X (P × ℝ))
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (E i).source)
    (hpair : ∀ i y, y ∈ (E i).source → (y ∈ S ↔ (E i y).2 = 0))
    (p : B) : ∃ s, dib E F p s := by
  obtain ⟨i, hpi⟩ := hcover (F (p, 0)) ((hzero _ (hbase p)).mpr rfl)
  let V := U ∩ F ⁻¹' (E i).source
  have hV : IsOpen V := hF.isOpen_inter_preimage hU (E i).open_source
  have hg : Qo (fun z => (E i (F z)).2) V :=
    ((E i).continuousOn.comp (hF.mono inter_subset_left) (fun _ hz => hz.2)).snd
  obtain ⟨s, hs, W, hW, hpW, r, hr, hsub, hsign⟩ :=
    ackV hV _ hg
      (fun z hz => (hpair i (F z) hz.2).symm.trans (hzero z hz.1)) p ⟨hbase p, hpi⟩
  refine ⟨s, hs, i, W, hW, hpW, r, hr, ?_, hsign⟩
  intro q hq
  exact (hsub ⟨hq, neg_lt_zero.mpr hr, hr⟩).2
theorem dib.exists_open
    {E : ι → Qg X (P × ℝ)} {F : B × ℝ → X}
    {p : B} {s : Qw} (hs : dib E F p s) :
    ∃ W : Set B, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, dib E F q s := by
  obtain ⟨hs, i, W, hW, hpW, r, hr, hbase, hsign⟩ := hs
  exact ⟨W, hW, hpW, fun q hq => ⟨hs, i, W, hW, hq, r, hr, hbase, hsign⟩⟩
theorem dib.unique
    {S : Set X} {E : ι → Qg X (P × ℝ)} {F : B × ℝ → X}
    (lV : ∀ i j (x : S), (x : X) ∈ (E i).source ∩ (E j).source →
      ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
        EqOn (fun y => sign (E i y).2) (fun y => sign (E j y).2) V)
    {p : B} (hF : Jg F (p, (0 : ℝ))) (hbase : F (p, 0) ∈ S)
    {s t : Qw} (hs : dib E F p s)
    (ht : dib E F p t) : s = t := by
  obtain ⟨_, i, W, _, hpW, r, hr, hi, hs⟩ := hs
  obtain ⟨_, j, W', _, rxz, r', hr', hj, ht⟩ := ht
  obtain ⟨V, hV, hpV, heq⟩ := lV i j ⟨F (p, 0), hbase⟩ ⟨hi p hpW, hj p rxz⟩
  have hfc : Jg (fun u : ℝ => F (p, u)) 0 :=
    hF.comp (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp
    (hfc.preimage_mem_nhds (hV.mem_nhds hpV))
  let a := min r (min r' d) / 2
  have ha : 0 < a := by dsimp [a]; exact half_pos (lt_min hr (lt_min hr' hd))
  have hal : a < min r (min r' d) := by
    dsimp [a]
    exact half_lt_self (lt_min hr (lt_min hr' hd))
  have har : a < r := hal.trans_le (min_le_left _ _)
  have glu : a < r' := hal.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have had : a < d := hal.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpoint : F (p, a) ∈ V := hball (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha] using had)
  exact (hs p hpW a ⟨ha, har⟩).symm.trans
    ((heq hpoint).trans (ht p rxz a ⟨ha, glu⟩))
theorem rxx
    {S : Set X} {U : Set (B × ℝ)} (hU : IsOpen U)
    (F : B × ℝ → X) (hF : Qo F U)
    (hbase : ∀ p, (p, (0 : ℝ)) ∈ U)
    (hzero : ∀ z ∈ U, F z ∈ S ↔ z.2 = 0)
    (E : ι → Qg X (P × ℝ))
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (E i).source)
    (hpair : ∀ i y, y ∈ (E i).source → (y ∈ S ↔ (E i y).2 = 0))
    (lV : ∀ i j (x : S), (x : X) ∈ (E i).source ∩ (E j).source →
      ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
        EqOn (fun y => sign (E i y).2) (fun y => sign (E j y).2) V) :
    ∃ ν : B → Qw, IsLocallyConstant ν ∧ (∀ p, ν p ≠ 0) ∧
      ∀ p, dib E F p (ν p) := by
  classical
  choose ν hν using ackW hU F hF hbase hzero E hcover hpair
  refine ⟨ν, ?_, fun p => (hν p).1, hν⟩
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨W, hW, hpW, hWν⟩ := (hν p).exists_open
  refine ⟨W, hW, hpW, ?_⟩
  intro q hq
  exact (hν q).unique lV (hF.continuousAt (hU.mem_nhds (hbase q)))
    ((hzero _ (hbase q)).mpr rfl) (hWν q hq)
end PoincareMT.aY.dO.Annuli.aqN
end
section
open Set SignType
namespace amA
variable {P X : Type*} [Qb P] [Qb X]
theorem bwU.ab1w
    {q r : Qg (P × ℝ) X} {x : P} {ci ck : SignTypeˣ}
    (h : bwU (q.trans r.symm) x ((ck : Qw) * (ci : Qw)))
    (ni nk : X → ℝ)
    (hni : ∀ w ∈ q.source, ni (q w) = w.2)
    (hnk : ∀ w ∈ r.source, nk (r w) = w.2) :
    ∃ V : Set X, IsOpen V ∧ q (x, 0) ∈ V ∧ V ⊆ q.target ∩ r.target ∧
      EqOn (fun y => sign (dHV ci * ni y))
        (fun y => sign (dHV ck * nk y)) V := by
  obtain ⟨_, U, hU, hxU, hUs, hsign⟩ := h
  have hUq : U ⊆ q.source := fun w hw => (hUs hw).1
  refine ⟨q '' U, q.isOpen_image_of_subset_source hU hUq,
    mem_image_of_mem q hxU, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hwr : q w ∈ r.target := (hUs hw).2
    exact ⟨q.map_source (hUq hw), hwr⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hwr : q w ∈ r.target := (hUs hw).2
    have hnk' : nk (q w) = (r.symm (q w)).2 := by
      have hn := hnk (r.symm (q w)) (r.map_target hwr)
      rwa [r.right_inv hwr] at hn
    have hs := hsign w hw
    change sign (r.symm (q w)).2 =
      ((ck : Qw) * (ci : Qw)) * sign w.2 at hs
    change sign (dHV ci * ni (q w)) = sign (dHV ck * nk (q w))
    rw [gQ9, gQ9, hni w (hUq hw), hnk', hs]
    have hsq : (ck : Qw) * (ck : Qw) = 1 := mul_inv_cancel₀ ck.ne_zero
    calc
      (ci : Qw) * sign w.2 =
          ((ck : Qw) * (ck : Qw)) * ((ci : Qw) * sign w.2) := by
            rw [hsq, one_mul]
      _ = (ck : Qw) * (((ck : Qw) * (ci : Qw)) * sign w.2) := by
        ac_rfl
end amA
end
section
open scoped unitInterval
namespace PoincareMT.aY.dh7
universe u
variable {G J : Type u} [Group G] [Group J]
def kqE (G J : Type u) [Group G] [Group J] :
    J →* Equiv.Perm (G × J) :=
  (Equiv.prodComm J G).permCongrHom.toMonoidHom.comp (gdI J G)
private theorem mulSingle_mul {Index : Type u} {F : Index → Type u} [∀ i, Group (F i)]
    [Qt Index] (i : Index) (g : F i) (p : ∀ j, F j) :
    Pi.mulSingle i g * p = Function.update p i (g * p i) := by
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [Pi.mulSingle_eq_of_ne hj, Function.update_of_ne hj]
open Classical in
private theorem accp
    {W U V : Type u} [Qb W] [Qb U] [Qb V]
    (f : C(W, U)) (g : C(W, V)) (c : ZerothHomotopy W)
    (hf : Function.Injective (FundamentalGroup.map f c.out))
    (hg : Function.Injective (FundamentalGroup.map g c.out)) :
    ∃ e : Equiv.Perm ((∀ i, cp7 U i) × (∀ j, cp7 V j)),
      ∀ q : cp7 W c,
        e * gdI _ (∀ j, cp7 V j)
            (Pi.mulSingle (cdx f c) (ejR f c q)) =
          kqE (∀ i, cp7 U i) _
            (Pi.mulSingle (cdx g c) (ejR g c q)) * e := by
  obtain ⟨e, he⟩ := accn
    (cp7 U) (cp7 V) (cdx f c) (cdx g c)
    (ejR f c) (ejR g c)
    (ruy f c hf) (ruy g c hg)
  refine ⟨e, ?_⟩
  intro q
  apply Equiv.ext
  intro p
  change e (Pi.mulSingle (cdx f c) (ejR f c q) * p.1, p.2) =
    ((e p).1, Pi.mulSingle (cdx g c) (ejR g c q) * (e p).2)
  simpa only [mulSingle_mul] using he q p
variable {W U V : Type u} [Qb W] [Qb U] [Qb V]
set_option backward.isDefEq.respectTransparency false in
theorem accq
    (f : C(W, U)) (g : C(W, V))
    (hf : ∀ x, Function.Injective (FundamentalGroup.map f x))
    (hg : ∀ x, Function.Injective (FundamentalGroup.map g x)) :
    ∃ frame : W → Equiv.Perm ((∀ i, cp7 U i) × (∀ j, cp7 V j)),
      ∀ p : C(unitInterval, W),
        gdI _ (∀ j, cp7 V j) (b3N (f.comp p)) =
          frame (p 0) *
            kqE (∀ i, cp7 U i) _ (b3N (g.comp p)) *
              (frame (p 1))⁻¹ := by
  classical
  let GU := ∀ i, cp7 U i
  let GV := ∀ j, cp7 V j
  let A := Equiv.Perm (GU × GV)
  let a : GU →* A := gdI GU GV
  let b : GV →* A := kqE GU GV
  choose e he using fun c : ZerothHomotopy W =>
    accp f g c (hf c.out) (hg c.out)
  let u (c : ZerothHomotopy W) (x : W) (hx : Joined c.out x) : A :=
    a (Pi.mulSingle (cdx f c) (gYD f c x hx))
  let v (c : ZerothHomotopy W) (x : W) (hx : Joined c.out x) : A :=
    b (Pi.mulSingle (cdx g c) (gYD g c x hx))
  let kqF (c : ZerothHomotopy W) (x : W) (hx : Joined c.out x) : A :=
    u c x hx * (e c)⁻¹ * (v c x hx)⁻¹
  let frame (x : W) : A :=
    kqF (ZerothHomotopy.mk x) x ((e5e _ _).mpr rfl)
  refine ⟨frame, ?_⟩
  intro p
  let c := ZerothHomotopy.mk (p 0)
  have h₀ : Joined c.out (p 0) := (e5e _ _).mpr rfl
  have h₁ : Joined c.out (p 1) := h₀.trans ⟨p.toPath⟩
  have hc₁ : ZerothHomotopy.mk (p 1) = c :=
    ((e5e _ _).mp h₁).symm
  have lLd : frame (p 0) = kqF c (p 0) h₀ := rfl
  have j2j : frame (p 1) = kqF c (p 1) h₁ := by
    dsimp only [frame]
    simp only [hc₁]
  let aq : A := a (Pi.mulSingle (cdx f c)
    (ejR f c (b3N p c)))
  let bq : A := b (Pi.mulSingle (cdx g c)
    (ejR g c (b3N p c)))
  have haq : aq = (e c)⁻¹ * bq * e c := by
    have h := he c (b3N p c)
    change e c * aq = bq * e c at h
    exact (eq_inv_mul_iff_mul_eq).mpr h |>.trans (mul_assoc _ _ _).symm
  have fO : a (b3N (f.comp p)) =
      u c (p 0) h₀ * aq * (u c (p 1) h₁)⁻¹ := by
    rw [ruz f p c h₀ h₁]
    simp only [Pi.mulSingle_mul, Pi.mulSingle_inv, map_mul]
    dsimp only [u, aq]
    congr 1
    exact map_inv a _
  have kJ : b (b3N (g.comp p)) =
      v c (p 0) h₀ * bq * (v c (p 1) h₁)⁻¹ := by
    rw [ruz g p c h₀ h₁]
    simp only [Pi.mulSingle_mul, Pi.mulSingle_inv, map_mul]
    dsimp only [v, bq]
    congr 1
    exact map_inv b _
  change a (b3N (f.comp p)) =
    frame (p 0) * b (b3N (g.comp p)) * (frame (p 1))⁻¹
  rw [lLd, j2j, fO, kJ, haq]
  dsimp only [kqF]
  simp only [mul_inv_rev, mul_assoc]
  simp only [A, inv_inv, inv_mul_cancel_left]
end PoincareMT.aY.dh7
end
section
open Set
namespace amA
variable {B : Type*} [Qb B]
def ga6 : (B × Ioo (-1 : ℝ) 1) ≃ₜ (B × Ioo (-1 : ℝ) 1) where
  toFun z := (z.1, ⟨-(z.2 : ℝ), by
    constructor <;> linarith [z.2.property.1, z.2.property.2]⟩)
  invFun z := (z.1, ⟨-(z.2 : ℝ), by
    constructor <;> linarith [z.2.property.1, z.2.property.2]⟩)
  left_inv z := Prod.ext rfl (Subtype.ext (neg_neg (z.2 : ℝ)))
  right_inv z := Prod.ext rfl (Subtype.ext (neg_neg (z.2 : ℝ)))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
variable {X : Type*} [Qb X] {S C U V : Set X}
theorem abrv [Jj X]
    [Qu X] [Jd S]
    (hS : IsClosed S) (hC : IsOpen C) (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X))
    (alR : ∀ x ∈ Sᶜ, connectedComponentIn Sᶜ x = U ∨ connectedComponentIn Sᶜ x = V) :
    ∃ G : (S × Ioo (-1 : ℝ) 1) ≃ₜ C,
      (∀ s, (G (aT1 s) : X) = (s : X)) ∧
      (∀ z, (z.2 : ℝ) < 0 → (G z : X) ∈ U) ∧
      (∀ z, 0 < (z.2 : ℝ) → (G z : X) ∈ V) := by
  classical
  let s0 : S := Classical.choice inferInstance
  let zp : S × Ioo (-1 : ℝ) 1 := (s0, ⟨1 / 2, by constructor <;> norm_num⟩)
  let zm : S × Ioo (-1 : ℝ) 1 := (s0, ⟨-(1 / 2), by constructor <;> norm_num⟩)
  have hp : 0 < (zp.2 : ℝ) := by norm_num [zp]
  have hm : (zm.2 : ℝ) < 0 := by norm_num [zm]
  have aKQ : (H zp : X) ∈ Sᶜ := (e3J H hbase zp (ne_of_gt hp)).1
  have dfj : (H zm : X) ∈ Sᶜ := (e3J H hbase zm (ne_of_lt hm)).1
  have hP : range (fwB H) ⊆ connectedComponentIn Sᶜ (H zp : X) :=
    (rcR H).isPreconnected.subset_connectedComponentIn
      (gWa H zp hp) (rcS H hbase)
  have hM : range (eDR H) ⊆ connectedComponentIn Sᶜ (H zm : X) :=
    (mZ2 H).isPreconnected.subset_connectedComponentIn
      (ga4 H zm hm) (rcT H hbase)
  have hsep := rcU hS hC H hbase zp zm hp hm
  rcases alR (H zm) dfj with hMU | hMV
  · have hPV : connectedComponentIn Sᶜ (H zp : X) = V := by
      rcases alR (H zp) aKQ with hPU | hPV
      · exfalso
        apply hsep
        rw [hPU, ← hMU]
        exact mem_connectedComponentIn dfj
      · exact hPV
    refine ⟨H, hbase, ?_, ?_⟩
    · intro z hz
      exact hMU ▸ hM (ga4 H z hz)
    · intro z hz
      exact hPV ▸ hP (gWa H z hz)
  · have hPU : connectedComponentIn Sᶜ (H zp : X) = U := by
      rcases alR (H zp) aKQ with hPU | hPV
      · exact hPU
      · exfalso
        apply hsep
        rw [hPV, ← hMV]
        exact mem_connectedComponentIn dfj
    let G := (ga6 (B := S)).trans H
    refine ⟨G, ?_, ?_, ?_⟩
    · intro s
      have hr : ga6 (aT1 s) = aT1 s :=
        Prod.ext rfl (Subtype.ext (neg_zero : -(0 : ℝ) = 0))
      change (H (ga6 (aT1 s)) : X) = (s : X)
      rw [hr, hbase]
    · intro z hz
      have hzn : 0 < ((ga6 z).2 : ℝ) := neg_pos.mpr hz
      exact hPU ▸ hP (gWa H (ga6 z) hzn)
    · intro z hz
      have hzn : ((ga6 z).2 : ℝ) < 0 := neg_neg_of_pos hz
      exact hMV ▸ hM (ga4 H (ga6 z) hzn)
end amA
end
section
open Set Metric
namespace OpenPartialHomeomorph
variable {E X : Type*} [Qd E] [Qh ℝ E] [ProperSpace E]
  [Qb X] [T2Space X]
theorem absM (C : Qg X E)
    (hCt : C.target = univ) {A : Set X} (hA : Qm A) (hAs : A ⊆ C.source) :
    ∃ Q : Set X, Qm Q ∧ A ⊆ interior Q ∧ Q ⊆ C.source ∧
      aPk E Q (frontier Q) := by
  have hCA : Qm (C '' A) := hA.image_of_continuousOn (C.continuousOn.mono hAs)
  obtain ⟨r, hr, hAr⟩ := hCA.isBounded.subset_ball_lt 0 (0 : E)
  have m0q : aPk E (closedBall (0 : E) r) (frontier (closedBall 0 r)) :=
    mHc (isCompact_closedBall 0 r) (convex_closedBall 0 r)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self hr)⟩
  have htarget (z : E) : z ∈ C.symm.source := by
    change z ∈ C.target
    rw [hCt]
    trivial
  obtain ⟨hQ, b1I⟩ := C.symm.m0r (isCompact_closedBall 0 r)
    (fun z _ => htarget z) m0q
  have absN : IsOpen (C.symm '' ball (0 : E) r) :=
    C.symm.isOpen_image_of_subset_source isOpen_ball (fun z _ => htarget z)
  have hIQ : C.symm '' ball (0 : E) r ⊆ interior (C.symm '' closedBall 0 r) :=
    interior_maximal (image_mono ball_subset_closedBall) absN
  refine ⟨C.symm '' closedBall 0 r, hQ, ?_, ?_, b1I⟩
  · intro x hx
    exact hIQ ⟨C x, hAr ⟨x, hx, rfl⟩, C.left_inv (hAs hx)⟩
  · rintro x ⟨z, _, rfl⟩
    exact C.map_target (htarget z)
end OpenPartialHomeomorph
end
section
open Set Filter Metric
open scoped Topology
namespace Homeomorph
variable {X E : Type*} [MetricSpace X] [CompactSpace X]
  [Qd E] [Qh ℝ E] [ProperSpace E]
theorem rcK
    (K : ℕ → Set X) (hK : ∀ n, Qm (K n))
    (ake : ∀ n, K (n + 1) ⊆ interior (K n))
    (hpair : ∀ n, aPk E (K n) (frontier (K n))) :
    ∃ f : C(X, X), Function.Surjective f ∧
      (∀ x y, f x = f y ↔ x = y ∨ (x ∈ ⋂ n, K n) ∧ (y ∈ ⋂ n, K n)) ∧
      EqOn f id (interior (K 0))ᶜ := by
  classical
  have hanti : Antitone K := antitone_nat_of_succ_le fun n =>
    (ake n).trans interior_subset
  have hpos (n : ℕ) : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  choose shrink hfix cQ using fun (n : ℕ) (H : X ≃ₜ X) =>
    (hpair n).abqU (hK n).isClosed (hK (n + 1))
      (ake n) H H.continuous.continuousOn (hpos n)
  let H : ℕ → X ≃ₜ X := Nat.rec (Homeomorph.refl X)
    (fun n Hn => (shrink n Hn).trans Hn)
  have klD (n : ℕ) (x : X) :
      H (n + 1) x = H n (shrink n (H n) x) := rfl
  have auH (n : ℕ) (x : X) (hx : x ∉ interior (K 0)) : H n x = x := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [klD, hfix n (H n) (fun h => hx (interior_mono (hanti (Nat.zero_le n)) h))]
        exact ih
  have hstep (n : ℕ) : EqOn (H ((n + 1) + 1)) (H (n + 1)) (K (n + 1))ᶜ := by
    intro x hx
    rw [klD, hfix (n + 1) (H (n + 1)) (fun h => hx (interior_subset h))]
    rfl
  have hbound (n : ℕ) (x : X) (hx : x ∈ K (n + 1))
      (y : X) (hy : y ∈ K (n + 1)) :
      dist (H (n + 1) x) (H (n + 1) y) ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
    rw [klD, klD]
    exact (cQ n (H n) x hx y hy).le
  obtain ⟨f, _, hf, abD, nT⟩ := abqL
    (fun n => K (n + 1)) (fun n => (hK (n + 1)).isClosed)
    (fun n m hnm => hanti (Nat.add_le_add_right hnm 1))
    (fun n => H (n + 1)) hstep (fun n => (1 : ℝ) / ((n : ℝ) + 1))
    (fun n => (hpos n).le) tendsto_one_div_add_atTop_nhds_zero_nat hbound
  have hinter : (⋂ n, K (n + 1)) = ⋂ n, K n := by
    ext x
    simp only [mem_iInter]
    constructor
    · intro hx n
      exact hanti (Nat.le_succ n) (hx n)
    · intro hx n
      exact hx (n + 1)
  refine ⟨f, hf, ?_, ?_⟩
  · simpa only [hinter] using abD
  · intro x hx
    exact nT x (fun n => auH (n + 1) x hx)
end Homeomorph
end
section
open Set
namespace ContinuousMap
variable {E X : Type*} [Qd E] [Qh ℝ E]
  [Qb X] [T2Space X] [RegularSpace X]
theorem abtk (g : C(X, X)) (c : X) (hc : c ∈ range g)
    (abD : ∀ x y, g x = g y ↔ x = y ∨ (g x = c ∧ g y = c))
    (C : Qg X E) (hCs : C.source = univ) (hCt : C.target = univ)
    (R : Qg X X)
    (hRs : R.source = (g ⁻¹' {c})ᶜ) (hRt : R.target = range g \ {c})
    (hRg : EqOn R g R.source) {Q : Set X} (hQ : Qm Q)
    (hpair : aPk E Q (frontier Q))
    (hfQ : g ⁻¹' {c} ⊆ interior Q) (himage : IsOpen (g '' interior Q))
    {U : Set X} (hU : IsOpen U) (hfU : g ⁻¹' {c} ⊆ U) :
    ∃ K : Set X, Qm K ∧ g ⁻¹' {c} ⊆ interior K ∧ K ⊆ U ∧
      aPk E K (frontier K) := by
  let U' := U ∩ interior Q
  have hU' : IsOpen U' := hU.inter isOpen_interior
  have bLD : g ⁻¹' {c} ⊆ U' := fun x hx => ⟨hfU hx, hfQ hx⟩
  have hsat : g ⁻¹' (g '' U') = U' := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      rcases (abD x y).mp he.symm with hxy | hxy
      · exact hxy.symm ▸ hy
      · exact bLD hxy.1
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hgU : IsOpen (g '' U') :=
    g.absq hQ hU' inter_subset_right hsat himage
  have hcgU : c ∈ g '' U' := by
    obtain ⟨x, hx⟩ := hc
    exact ⟨x, bLD hx, hx⟩
  have hcC : c ∈ C.source := hCs.symm ▸ mem_univ c
  obtain ⟨k, hks, hkt, V, hV, hcV, bML⟩ :=
    C.rdk hCt hcC hgU hcgU
  have rdp : k.source = univ := hks.trans hCs
  have hkW : k.target ⊆ range g := hkt.trans (image_subset_range g U')
  obtain ⟨H, hHs, auH, hHg⟩ :=
    R.abtm g.continuous c hRs hRt hRg k rdp hkW hV hcV bML
  have rdq (x : X) : x ∈ H.source := hHs.symm ▸ mem_univ x
  have hHf {x : X} (hx : x ∈ g ⁻¹' {c}) : H x = x := by
    have hxV : g x ∈ V := by
      change g x = c at hx
      simpa only [hx] using hcV
    exact auH hxV
  have hHU (x : X) : H x ∈ U' := by
    have hkm : k (g x) ∈ k.target := k.map_source (rdp.symm ▸ mem_univ (g x))
    have hgm : g (H x) ∈ g '' U' := by rw [hHg]; exact hkt hkm
    have hm : H x ∈ g ⁻¹' (g '' U') := hgm
    rwa [hsat] at hm
  obtain ⟨hK, ga9⟩ := H.m0r hQ (fun x _ => rdq x) hpair
  have hHI : IsOpen (H '' interior Q) :=
    H.isOpen_image_of_subset_source isOpen_interior (fun x _ => rdq x)
  have hHK : H '' interior Q ⊆ interior (H '' Q) :=
    interior_maximal (image_mono interior_subset) hHI
  refine ⟨H '' Q, hK, ?_, ?_, ga9⟩
  · intro x hx
    exact hHK ⟨x, hfQ hx, hHf hx⟩
  · rintro x ⟨y, _, rfl⟩
    exact (hHU y).1
end ContinuousMap
end
section
open Set SignType
namespace amA
variable {X P : Type*} [MetricSpace X] [Qb P]
theorem qN5 {S : Set X} (hS : Qm S)
    (E : S → Qg X (P × ℝ))
    (hcover : ∀ x : S, (x : X) ∈ (E x).source)
    (hpair : ∀ i y, y ∈ (E i).source → (y ∈ S ↔ (E i y).2 = 0))
    (acP : ∀ i j (x : S), (x : X) ∈ (E i).source ∩ (E j).source →
      ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
        EqOn (fun y => sign (E i y).2) (fun y => sign (E j y).2) V) :
    ∃ W Rpos aZd : Set X, IsOpen W ∧ S ⊆ W ∧
      Rpos ∪ aZd = W ∧ Rpos ∩ aZd = S ∧
      IsClosed ((Subtype.val : W → X) ⁻¹' Rpos) ∧
      IsClosed ((Subtype.val : W → X) ⁻¹' aZd) ∧
      ∀ x : S, ∃ (i : S) (V : Set X), IsOpen V ∧ (x : X) ∈ V ∧
        V ⊆ (E i).source ∧ V ⊆ W ∧
        ∀ y ∈ V, (y ∈ Rpos ↔ 0 ≤ (E i y).2) ∧
          (y ∈ aZd ↔ (E i y).2 ≤ 0) := by
  classical
  obtain ⟨U, t, hU, ht⟩ := abqW hS
    (fun i : S => (E i).source) (fun i => (E i).open_source) id hcover
  let O' : t → Set X := fun i => (E i.val).source
  let U' : t → Set X := fun i => U i.val
  let g : t → X → Qw := fun i y => sign (E i.val y).2
  obtain ⟨N, hN, hSN, hEq⟩ := abqV S O' U' g
    (fun i => (hU i.val).2.2) (fun i j x hx xQ => acP i.val j.val ⟨x, hx⟩ xQ)
  let W := N ∩ ⋃ i : t, U' i
  have hW : IsOpen W := hN.inter (isOpen_iUnion (fun i : t => (hU i.val).1))
  have hSW : S ⊆ W := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨hSN hx, mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩⟩
  have hUO (i : t) : U' i ⊆ (E i.val).source :=
    subset_closure.trans (hU i.val).2.2
  let Pos := ⋃ i : t, W ∩ (U' i ∩ {y | 0 < (E i.val y).2})
  let Neg := ⋃ i : t, W ∩ (U' i ∩ {y | (E i.val y).2 < 0})
  have hPos : IsOpen Pos := isOpen_iUnion (fun i : t =>
    hW.inter (((E i.val).continuousOn.mono (hUO i)).snd.isOpen_inter_preimage
      (hU i.val).1 isOpen_Ioi))
  have lUl : IsOpen Neg := isOpen_iUnion (fun i : t =>
    hW.inter (((E i.val).continuousOn.mono (hUO i)).snd.isOpen_inter_preimage
      (hU i.val).1 isOpen_Iio))
  have hpos (i : t) (y : X) (hyW : y ∈ W) (hyi : y ∈ U' i) :
      y ∈ Pos ↔ 0 < (E i.val y).2 := by
    constructor
    · intro hy
      obtain ⟨j, _, hyj, hjpos⟩ := mem_iUnion.mp hy
      have heq : sign (E i.val y).2 = sign (E j.val y).2 :=
        hEq i j ⟨⟨hyW.1, hyi⟩, hyj⟩
      exact sign_eq_one_iff.mp (heq.trans (sign_pos hjpos))
    · intro hy
      exact mem_iUnion.mpr ⟨i, hyW, hyi, hy⟩
  have hneg (i : t) (y : X) (hyW : y ∈ W) (hyi : y ∈ U' i) :
      y ∈ Neg ↔ (E i.val y).2 < 0 := by
    constructor
    · intro hy
      obtain ⟨j, _, hyj, hjneg⟩ := mem_iUnion.mp hy
      have heq : sign (E i.val y).2 = sign (E j.val y).2 :=
        hEq i j ⟨⟨hyW.1, hyi⟩, hyj⟩
      exact sign_eq_neg_one_iff.mp (heq.trans (sign_neg hjneg))
    · intro hy
      exact mem_iUnion.mpr ⟨i, hyW, hyi, hy⟩
  let Rpos := W \ Neg
  let aZd := W \ Pos
  have hRp (i : t) (y : X) (hyW : y ∈ W) (hyi : y ∈ U' i) :
      y ∈ Rpos ↔ 0 ≤ (E i.val y).2 := by
    change (y ∈ W ∧ y ∉ Neg) ↔ _
    rw [and_iff_right hyW, hneg i y hyW hyi, not_lt]
  have hRm (i : t) (y : X) (hyW : y ∈ W) (hyi : y ∈ U' i) :
      y ∈ aZd ↔ (E i.val y).2 ≤ 0 := by
    change (y ∈ W ∧ y ∉ Pos) ↔ _
    rw [and_iff_right hyW, hpos i y hyW hyi, not_lt]
  have hunion : Rpos ∪ aZd = W := by
    apply Subset.antisymm
    · exact union_subset (fun _ h => h.1) (fun _ h => h.1)
    · intro y hy
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hy.2
      rcases le_total 0 (E i.val y).2 with hp | hm
      · exact Or.inl ((hRp i y hy hyi).mpr hp)
      · exact Or.inr ((hRm i y hy hyi).mpr hm)
  have hinter : Rpos ∩ aZd = S := by
    ext y
    constructor
    · intro hy
      have hyW : y ∈ W := hy.1.1
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hyW.2
      exact (hpair i.val y (hUO i hyi)).mpr
        (le_antisymm ((hRm i y hyW hyi).mp hy.2) ((hRp i y hyW hyi).mp hy.1))
    · intro hyS
      have hyW := hSW hyS
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hyW.2
      have hz := (hpair i.val y (hUO i hyi)).mp hyS
      exact ⟨(hRp i y hyW hyi).mpr hz.symm.le, (hRm i y hyW hyi).mpr hz.le⟩
  have abtn : IsClosed ((Subtype.val : W → X) ⁻¹' Rpos) := by
    have heq : (Subtype.val : W → X) ⁻¹' Rpos =
        ((Subtype.val : W → X) ⁻¹' Neg)ᶜ := by
      ext y
      exact and_iff_right y.property
    rw [heq]
    exact (lUl.preimage continuous_subtype_val).isClosed_compl
  have abto : IsClosed ((Subtype.val : W → X) ⁻¹' aZd) := by
    have heq : (Subtype.val : W → X) ⁻¹' aZd =
        ((Subtype.val : W → X) ⁻¹' Pos)ᶜ := by
      ext y
      exact and_iff_right y.property
    rw [heq]
    exact (hPos.preimage continuous_subtype_val).isClosed_compl
  refine ⟨W, Rpos, aZd, hW, hSW, hunion, hinter, abtn, abto, ?_⟩
  intro x
  have hxW := hSW x.property
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hxW.2
  refine ⟨i.val, W ∩ U' i, hW.inter (hU i.val).1, ⟨hxW, hxi⟩,
    inter_subset_right.trans (hUO i), inter_subset_left, ?_⟩
  intro y hy
  exact ⟨hRp i y hy.1 hy.2, hRm i y hy.1 hy.2⟩
end amA
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
private instance afw0 : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
private instance afw1 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
noncomputable def ciz :
    Diffeomorph (𝓡 1) (𝓡 1) Circle auS ∞ where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr z.val, by
    simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map] using z.norm_coe⟩
  invFun z := ⟨Complex.orthonormalBasisOneI.repr.symm z.val, by
    apply mem_sphere_zero_iff_norm.mpr
    simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map] using z.property⟩
  left_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply z.val)
  right_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply z.val)
  contMDiff_toFun :=
    (Complex.orthonormalBasisOneI.repr.contDiff.contMDiff.comp
      contMDiff_coe_sphere).codRestrict_sphere (fun z => by
        simpa only [Function.comp_apply, Metric.mem_sphere, dist_zero_right,
          LinearIsometryEquiv.norm_map] using z.property)
  contMDiff_invFun :=
    (Complex.orthonormalBasisOneI.repr.symm.contDiff.contMDiff.comp
      contMDiff_coe_sphere).codRestrict_sphere (fun z => by
        simpa only [Function.comp_apply, Metric.mem_sphere, dist_zero_right,
          LinearIsometryEquiv.norm_map] using z.property)
noncomputable def coC (s : ℝ) : auS :=
  ciz (Circle.exp (2 * Real.pi * s))
theorem qFx : Ql 𝓘(ℝ, ℝ) (𝓡 1) ∞ coC :=
  ciz.contMDiff.comp
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)
theorem kaj (s t : ℝ) :
    coC s = coC t ↔ ∃ n : ℤ, s = t + (n : ℝ) := by
  change ciz (Circle.exp (2 * Real.pi * s)) =
    ciz (Circle.exp (2 * Real.pi * t)) ↔ _
  have hiff : ciz (Circle.exp (2 * Real.pi * s)) =
      ciz (Circle.exp (2 * Real.pi * t)) ↔
        Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) :=
    ⟨fun h => by
      simpa only [Diffeomorph.symm_apply_apply] using congrArg ciz.symm h,
      congrArg ciz⟩
  rw [hiff, Circle.exp_eq_exp]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_⟩
    calc
      2 * Real.pi * s = 2 * Real.pi * t + (n : ℝ) * (2 * Real.pi) := hn
      _ = 2 * Real.pi * (t + (n : ℝ)) := by ring
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩
theorem z8M : Function.Surjective coC := by
  intro b
  obtain ⟨s, hs⟩ := Circle.exp_surjective (ciz.symm b)
  refine ⟨s / (2 * Real.pi), ?_⟩
  have jg : 2 * Real.pi * (s / (2 * Real.pi)) = s := by
    field_simp
  dsimp [coC]
  rw [jg, hs, Diffeomorph.apply_symm_apply]
noncomputable def coD (b : auS) : ℂ := (ciz.symm b).val
theorem z8N : Ql (𝓡 1) 𝓘(ℝ, ℂ) ∞ coD :=
  contMDiff_coe_sphere.comp ciz.symm.contMDiff
theorem qFy (b0 : auS) :
    Ql (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun b => coD b / coD b0) := by
  have hdiv : Qn ℝ ∞ (fun z : ℂ => z / coD b0) := contDiff_id.div_const _
  exact hdiv.contMDiff.comp z8N
def eZB (b0 : auS) : Set auS :=
  {b | coD b / coD b0 ∈ Complex.slitPlane}
theorem qFz (b0 : auS) : IsOpen (eZB b0) :=
  Complex.isOpen_slitPlane.preimage (qFy b0).continuous
theorem z8O (b0 : auS) : b0 ∈ eZB b0 := by
  change (ciz.symm b0 : ℂ) / (ciz.symm b0 : ℂ) ∈ Complex.slitPlane
  rw [div_self (Circle.coe_ne_zero _)]
  exact Complex.one_mem_slitPlane
noncomputable def dW6 (b0 b : auS) : ℝ :=
  (Complex.arg (coD b0) +
    (Complex.log (coD b / coD b0)).im) / (2 * Real.pi)
theorem mz2 (b0 b : auS) :
    coC (dW6 b0 b) = b := by
  have jg : 2 * Real.pi * dW6 b0 b =
      Complex.arg (coD b0) +
        Complex.arg (coD b / coD b0) := by
    dsimp [dW6]
    rw [Complex.log_im]
    field_simp
  dsimp [coC]
  rw [jg, Circle.exp_add]
  have h0 : Circle.exp (Complex.arg (coD b0)) = ciz.symm b0 :=
    Circle.exp_arg _
  have hb : Circle.exp (Complex.arg (coD b / coD b0)) =
      ciz.symm b / ciz.symm b0 := by
    simpa only [Circle.coe_div, coD] using
      (Circle.exp_arg (ciz.symm b / ciz.symm b0))
  rw [h0, hb]
  have hm : ciz.symm b0 *
      (ciz.symm b / ciz.symm b0) = ciz.symm b := by
    simp
  rw [hm, Diffeomorph.apply_symm_apply]
theorem qFA (b0 : auS) :
    Qk (𝓡 1) 𝓘(ℝ, ℝ) ∞ (dW6 b0) (eZB b0) := by
  intro b hb
  have hlog : Qj (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun z => Complex.log (coD z / coD b0)) b :=
    ((Complex.contDiffAt_log hb).restrict_scalars ℝ).contMDiffAt.comp b
      (qFy b0 b)
  have him : Qj (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z => (Complex.log (coD z / coD b0)).im) b :=
    Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp b hlog
  have jg : Qn ℝ ∞ (fun t : ℝ =>
      (Complex.arg (coD b0) + t) / (2 * Real.pi)) :=
    (contDiff_const.add contDiff_id).div_const _
  exact (jg.contMDiff.contMDiffAt.comp b him).contMDiffWithinAt
end PoincareMT.M38
end
section
open Set Topology
namespace PoincareMT.M38.a03
theorem z8L
    {M : Type*} [Qb M] (π : M → auS) (hπ : Qs π)
    (U : Set M) (a : a03 π)
    (hcompact : Qm (closure (connectedComponentIn (projection π ⁻¹' U) a))) :
    InjOn (projection π) (connectedComponentIn (projection π ⁻¹' U) a) := by
  let V := projection π ⁻¹' U
  let C := connectedComponentIn V a
  have aBd (n : ℤ) (z : a03 π) (hz : z ∈ C) (hnz : n +ᵥ z ∈ C) :
      (fun x : a03 π => n +ᵥ x) '' C ⊆ C := by
    have hsub : (fun x : a03 π => n +ᵥ x) '' C ⊆ V := by
      rintro _ ⟨x, hx, rfl⟩
      change projection π (n +ᵥ x) ∈ U
      rw [qFv]
      exact connectedComponentIn_subset V a hx
    have hc : IsPreconnected ((fun x : a03 π => n +ᵥ x) '' C) :=
      isPreconnected_connectedComponentIn.image _ (continuous_const_vadd n).continuousOn
    have hs := hc.subset_connectedComponentIn (mem_image_of_mem _ hz) hsub
    exact hs.trans_eq (connectedComponentIn_eq hnz).symm
  intro y hy z hz heq
  obtain ⟨n, hn⟩ := (qFw π hπ).apply_eq_iff_mem_orbit.mp heq
  change n +ᵥ z = y at hn
  have atw (k : ℤ) (aBd : (fun x : a03 π => k +ᵥ x) '' C ⊆ C) :
      (k : ℝ) ≤ 0 := by
    have hclosure : (fun x : a03 π => k +ᵥ x) '' closure C ⊆ closure C :=
      (image_closure_subset_closure_image (continuous_const_vadd k)).trans (closure_mono aBd)
    obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn ⟨y, subset_closure hy⟩
      (eA6 π).continuousOn
    have hle := hmax (hclosure (mem_image_of_mem _ hp))
    change height π p + k ≤ height π p at hle
    linarith
  have hle := atw n (aBd n z hz (hn.symm ▸ hy))
  have hneg : -n +ᵥ y = z := by rw [← hn, neg_vadd_vadd]
  have hge := atw (-n) (aBd (-n) y hy (hneg.symm ▸ hz))
  have lIK : (n : ℝ) = 0 := by
    rw [Int.cast_neg] at hge
    linarith
  have hnzero : n = 0 := by exact_mod_cast lIK
  simpa only [hnzero, zero_vadd] using hn.symm
end PoincareMT.M38.a03
end
section
namespace PoincareMT.M38
def cDE (period : ℝ) (x y : e8) : Prop :=
  ∃ n : ℤ, (x.1 = y.1 ∧ x.2 = y.2 + (n : ℝ) * period) ∨
    (x.1 = -y.1 ∧ x.2 = (n : ℝ) * period - y.2)
namespace cDE
theorem refl (period : ℝ) (x : e8) : cDE period x x :=
  ⟨0, Or.inl ⟨rfl, by simp⟩⟩
theorem symm {period : ℝ} {x y : e8}
    (h : cDE period x y) : cDE period y x := by
  rcases h with ⟨n, h | h⟩
  · refine ⟨-n, Or.inl ⟨h.1.symm, ?_⟩⟩
    rw [h.2, Int.cast_neg]
    ring
  · refine ⟨n, Or.inr ⟨?_, ?_⟩⟩
    · rw [h.1, neg_neg]
    · rw [h.2]
      ring
theorem trans {period : ℝ} {x y z : e8}
    (h : cDE period x y) (k : cDE period y z) :
    cDE period x z := by
  rcases h with ⟨n, h | h⟩ <;> rcases k with ⟨m, k | k⟩
  · refine ⟨n + m, Or.inl ⟨h.1.trans k.1, ?_⟩⟩
    rw [h.2, k.2, Int.cast_add]
    ring
  · refine ⟨n + m, Or.inr ⟨h.1.trans k.1, ?_⟩⟩
    rw [h.2, k.2, Int.cast_add]
    ring
  · refine ⟨n - m, Or.inr ⟨h.1.trans (congrArg Neg.neg k.1), ?_⟩⟩
    rw [h.2, k.2, Int.cast_sub]
    ring
  · refine ⟨n - m, Or.inl ⟨?_, ?_⟩⟩
    · rw [h.1, k.1, neg_neg]
    · rw [h.2, k.2, Int.cast_sub]
      ring
end cDE
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.M38
variable {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
theorem mAe
    (q : vG → M) (hq : Je (𝓡 3) (𝓡 3) ∞ q)
    {f : aZ → M} (hf : Manifold.IsImmersion (𝓡 2) (𝓡 3) ∞ f)
    {F : aZ → vG} (hF : Qs F)
    (hlift : ∀ z, q (F z) = f z) :
    Manifold.IsImmersion (𝓡 2) (𝓡 3) ∞ F := by
  apply Manifold.IsImmersionOfComplement.isImmersion (F := hf.complement)
  intro x
  let h := hf.isImmersionOfComplement_complement x
  obtain ⟨φ, hx, heq⟩ := hq (F x)
  let s := F ⁻¹' φ.source
  have hs : IsOpen s := φ.open_source.preimage hF
  let d := h.domChart.restr s
  let b := φ.toOpenPartialHomeomorph.trans h.codChart
  have a8z : d.source = h.domChart.source ∩ s := h.domChart.restr_source' s hs
  have hb : b ∈ IsManifold.maximalAtlas (𝓡 3) ∞ vG := by
    apply b.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
        (φ.contMDiffOn.mono inter_subset_left) inter_subset_right
    · exact φ.symm.contMDiffOn.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mono
          inter_subset_left) inter_subset_right
  have hsource (y : aZ) (hy : y ∈ d.source) : F y ∈ b.source := by
    rw [a8z] at hy
    change F y ∈ φ.source ∧ φ (F y) ∈ h.codChart.source
    refine ⟨hy.2, ?_⟩
    rw [← heq hy.2, hlift]
    exact h.source_subset_preimage_source hy.1
  have hdx : x ∈ d.source := by
    rw [a8z]
    exact ⟨h.mem_domChart_source, hx⟩
  apply Manifold.IsImmersionAtOfComplement.mk_of_charts h.equiv d b hdx
    (hsource x hdx) (restr_mem_maximalAtlas _ h.domChart_mem_maximalAtlas hs) hb hsource
  intro v hv
  have hv' : v ∈ d.target := by simpa using hv
  have hdv := d.map_target hv'
  rw [a8z] at hdv
  change h.codChart (φ (F (d.symm v))) = h.equiv (v, 0)
  rw [← heq hdv.2, hlift]
  apply h.writtenInCharts
  simpa using hv'.1
theorem z9x
    (q : vG → M) (hq : Je (𝓡 3) (𝓡 3) ∞ q)
    (hcover : IsCoveringMap q)
    (f : aZ → M) (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (z₀ : aZ) (p₀ : vG) (hp₀ : q p₀ = f z₀) :
    ∃ F : aZ → vG,
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ F ∧
      F z₀ = p₀ ∧ ∀ z, q (F z) = f z := by
  let : Jj aZ := Poincare.Topology.dbA 0
  let : Qu aZ :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 2)) aZ
  obtain ⟨F, ⟨hF₀, hFq⟩, _⟩ := hcover.existsUnique_continuousMap_lifts
    ⟨f, hf.contMDiff.continuous⟩ z₀ p₀ hp₀
  have hlift (z : aZ) : q (F z) = f z := congrFun hFq z
  have hi := mAe q hq hf.isImmersion F.continuous hlift
  have hinj : Function.Injective F := by
    intro x y hxy
    exact hf.isEmbedding.injective
      ((hlift x).symm.trans ((congrArg q hxy).trans (hlift y)))
  exact ⟨F, ⟨hi, (F.continuous.isClosedEmbedding hinj).isEmbedding⟩, hF₀, hlift⟩
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M38
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
noncomputable def cwc : RiemannianMetric 3 vG := by
  let g₄ : RiemannianMetric 4 (Qa ℝ (Fin 4)) :=
    { riemannianMetricVectorSpace (Qa ℝ (Fin 4)) with
      contMDiff := (riemannianMetricVectorSpace
        (Qa ℝ (Fin 4))).contMDiff.of_le le_top }
  let inclusion : vG → Qa ℝ (Fin 4) := Subtype.val
  let A (x : vG) :
      Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 4) :=
    mfderiv (𝓡 3) (𝓡 4) inclusion x
  have hA (x : vG) : Function.Injective (A x) := by
    change Function.Injective (mvfderiv (𝓡 3) inclusion x)
    exact injective_mvfderiv_subtypeVal_sphere x
  refine {
    inner := Poincare.Gluing.bZ0 g₄ inclusion
    symm := ?_
    pos := ?_
    isVonNBounded := ?_
    contMDiff := ?_ }
  · intro x v w
    change inner ℝ (A x v) (A x w) = inner ℝ (A x w) (A x v)
    exact real_inner_comm _ _
  · intro x v hv
    change 0 < inner ℝ (A x v) (A x v)
    apply real_inner_self_pos.mpr
    intro hz
    exact hv ((hA x) (hz.trans (map_zero (A x)).symm))
  · intro x
    change Bornology.IsVonNBounded ℝ
      {v : Qa ℝ (Fin 3) | inner ℝ (A x v) (A x v) < 1}
    let B : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 4) := A x
    obtain ⟨K, _, hK⟩ :=
      (LinearMap.injective_iff_antilipschitz B.toLinearMap).mp (hA x)
    apply (NormedSpace.isVonNBounded_iff ℝ).mpr
    apply (hK.isBounded_preimage (Metric.isBounded_ball (x := (0 : Qa ℝ (Fin 4)))
      (r := 1))).subset
    intro v hv
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
      ContinuousLinearMap.coe_coe, B]
    simp only [Set.mem_setOf_eq, real_inner_self_eq_norm_sq] at hv
    nlinarith [norm_nonneg (A x v)]
  · intro x
    exact Poincare.Gluing.gnU g₄ (contMDiff_coe_sphere x)
theorem qIu (x : vG) (v w : Qc (𝓡 3) x) :
    cwc.inner x v w = inner ℝ
      (mfderiv (𝓡 3) (𝓡 4) (Subtype.val : vG → Qa ℝ (Fin 4)) x v)
      (mfderiv (𝓡 3) (𝓡 4) (Subtype.val : vG → Qa ℝ (Fin 4)) x w) := rfl
end PoincareMT.M38
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology NNReal
universe u
namespace Poincare.Topology
set_option maxHeartbeats 4000000 in
theorem zYP
    {N : Nat} (hN : 3 < N) {M : Type u} [Qb M]
    [Qe (Qa Real (Fin 3)) M]
    [Qf (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
    (e : C(M, Qa Real (Fin N)))
    (hs : Ql (𝓡 3) (𝓘(Real, Qa Real (Fin N))) ∞ e)
    (he : _root_.Topology.IsClosedEmbedding e)
    (hi : ∀ p : M, Function.Injective
      (mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e p))
    (epsilon : NNReal) (hepsilon : 0 < epsilon)
    (oQ : (epsilon : Real) ≤ brC N (N - 4) / (1000 * (N + 1)))
    (hmax : Real) (iJJ : 0 < hmax) :
    ∃ h : Real, 0 < h ∧ h < hmax ∧
    ∃ rho : Real, 0 < rho ∧ 6 * (N + 1 : Real) * h < rho ∧
    ∃ K : Geometry.SimplicialComplex Real (Qa Real (Fin N)),
      Set.Finite K.faces ∧
      (∀ x, infDist x (Set.range e) ≤ 10 * (N + 1 : Real) * h → x ∈ K.space) ∧
      (∀ s ∈ K.faces, s.card ≤ N + 1 ∧
        diam (convexHull Real (s : Set (Qa Real (Fin N)))) ≤
          2 * (N + 1 : Real) * h ∧
        (2 ≤ s.card → ∀ v ∈ s,
          h / 4 ≤ infDist v
            (affineSpan Real ((s.erase v : Finset (Qa Real (Fin N))) :
              Set (Qa Real (Fin N))) : Set (Qa Real (Fin N))))) ∧
      (∀ s ∈ K.faces, s.card + 3 ≤ N →
        ∀ x ∈ convexHull Real (s : Set (Qa Real (Fin N))),
          brC N (N - 4) * h < infDist x (Set.range e)) ∧
      (∀ p : M, ∃ g : Qg (aP3 e p) M,
        g.source = ball 0 (2 * rho) ∧ g 0 = p ∧
        (∀ v ∈ g.source,
          (aP3 e p).orthogonalProjectionOnto (e (g v) - e p) = v) ∧
        Jb epsilon (fun v : aP3 e p =>
          e (g v) - e p - (v : Qa Real (Fin N))) g.source ∧
        (∀ q : M, dist (e q) (e p) < rho → q ∈ g.target)) ∧
      (∀ (p : M) (s : Finset (Qa Real (Fin N))), s ∈ K.faces →
        (∀ x ∈ convexHull Real (s : Set (Qa Real (Fin N))),
          ‖x - e p‖ ≤ 6 * (N + 1 : Real) * h) →
        ((∃ q : M, e q ∈ convexHull Real (s : Set (Qa Real (Fin N)))) ↔
          ∃ x ∈ convexHull Real (s : Set (Qa Real (Fin N))),
            bt8 (aP3 e p) (e p) x = 0) ∧
        (∀ v ∈ s, (∃ q : M,
          e q ∈ convexHull Real (s : Set (Qa Real (Fin N)))) →
          ∃ t : Finset (Qa Real (Fin N)), t ∈ K.faces ∧ t ⊆ s ∧
            v ∈ t ∧ t.card = N - 2 ∧
            ∃ x0 ∈ convexHull Real (t : Set (Qa Real (Fin N))),
              bt8 (aP3 e p) (e p) x0 = 0 ∧
              ∃ q : M, e q ∈ convexHull Real (t : Set (Qa Real (Fin N))) ∧
                ‖e q - x0‖ ≤
                  (diam (t : Set (Qa Real (Fin N))) /
                    (brC N (N - 4) * h / 2)) *
                      ((epsilon : Real) * (6 * (N + 1 : Real) * h)) ∧
                ∀ q' : M,
                  e q' ∈ convexHull Real (t : Set (Qa Real (Fin N))) → q' = q)) := by
  classical
  let E := Qa Real (Fin N)
  let L : Real := N + 1
  let b : Real := brC N (N - 4)
  have hL : 0 < L := by dsimp [L]; positivity
  have hb : 0 < b := by
    dsimp [b, brC, b2R, dWO]
    positivity
  have faF : (epsilon : Real) * (1000 * L) ≤ b :=
    (le_div_iff₀ (by positivity : (0 : Real) < 1000 * L)).mp oQ
  obtain ⟨rho, jD, hg⟩ := qAR e hs he hi epsilon hepsilon
  obtain ⟨h, hh, qAW, B, hB, w, H, K, afv0, afv1, hHw, pkB,
      afv2, a18, dWP, iJL, eZd, eZl, c2b, iJM⟩ :=
    zYB hN e hs he hi
      (min hmax (rho / (100 * L))) (by positivity)
  have iJK : h < hmax := qAW.trans_le (min_le_left _ _)
  have afv3 : h * (100 * L) < rho :=
    (lt_div_iff₀ (by positivity : (0 : Real) < 100 * L)).mp
      (qAW.trans_le (min_le_right _ _))
  have bz9 : 6 * L * h < rho := by nlinarith [mul_pos hL hh]
  have ha : 0 < b * h / 2 := by positivity
  have dQm : (epsilon : Real) * (6 * L * h) < b * h / 2 := by
    have hmul := mul_le_mul_of_nonneg_right faF hh.le
    nlinarith [mul_pos hb hh]
  have mxy : b * h / 2 + (epsilon : Real) * (6 * L * h) ≤ b * h := by
    linarith
  refine ⟨h, hh, iJK, rho, jD, bz9, K, iJL, eZd,
    eZl, iJM, hg, ?_⟩
  intro p s hsK hsize
  let T := aP3 e p
  have hdim : Module.finrank Real Tᗮ + 3 = N := by
    have h := T.finrank_add_finrank_orthogonal
    rw [show Module.finrank Real T = 3 from mxx e p (hi p),
      finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨g, hgs, hg0, bQy, ccH, bSN⟩ := hg p
  have o8 : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real Tᗮ →
      ∀ x ∈ convexHull Real (t : Set E),
        b * h / 2 + (epsilon : Real) * (6 * L * h) ≤ infDist x (Set.range e) := by
    intro t hts htcard x hx
    have htne : t.Nonempty := by
      by_contra hn
      have ht : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      simp only [ht, Finset.coe_empty, convexHull_empty, Set.mem_empty_iff_false] at hx
    have htK : t ∈ K.faces := K.down_closed hsK hts htne
    exact mxy.trans (iJM t htK (by omega) x hx).le
  have hdiam : diam (s : Set E) ≤ 2 * L * h := by
    exact (diam_mono (subset_convexHull Real (s : Set E))
      (s.finite_toSet.isCompact_convexHull Real).isBounded).trans (eZl s hsK).2.1
  have ate : (epsilon : Real) * (diam (s : Set E) / (b * h / 2)) < 1 := by
    have hnum : (epsilon : Real) * diam (s : Set E) < b * h / 2 := by
      have hmul := mul_le_mul_of_nonneg_right faF hh.le
      have hd := mul_le_mul_of_nonneg_left hdiam epsilon.coe_nonneg
      nlinarith [mul_pos hb hh]
    rw [← mul_div_assoc]
    exact (div_lt_one ha).mpr hnum
  obtain ⟨hiff, aFM⟩ := mxz e he.injective p g
    rho (6 * L * h) (b * h / 2) epsilon hgs hg0 bQy ccH bSN s
      (K.nonempty_of_mem_faces hsK) ha bz9 hsize o8 dQm ate
  refine ⟨hiff, ?_⟩
  intro v hv nZ
  obtain ⟨t, hts, hvt, htcard, x0, hx0, ciy, q, hq, zL, huniq⟩ :=
    aFM v hv nZ
  change t.card = Module.finrank Real Tᗮ + 1 at htcard
  exact ⟨t, K.down_closed hsK hts ⟨v, hvt⟩, hts, hvt, by omega,
    x0, hx0, ciy, q, hq, zL, huniq⟩
end Poincare.Topology
end
end
section
noncomputable section
open Set Metric
open scoped BigOperators
universe u v
namespace Poincare.Topology
variable {I : Type u} [PartialOrder I] [Fintype I]
variable {E : Type v} [Qd E] [Qh Real E]
theorem mxA
    {I : Type u} [Finite I]
    {E : Type v} [Qd E] [Qh Real E]
    (c : I → E) (t : Finset I) (x : E)
    (hx : x ∈ convexHull Real (c '' (t : Set I))) :
    ∃ w : I → Real, (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ t → w i = 0) ∧
      (∑ i ∈ t, w i) = 1 ∧ (∑ i ∈ t, w i • c i) = x := by
  classical
  let := Fintype.ofFinite I
  let L : (I → Real) →ₗ[Real] E := Fintype.linearCombination Real c
  let b : I → I → Real := fun i => Pi.single i 1
  have himage : L '' convexHull Real (b '' (t : Set I)) =
      convexHull Real (c '' (t : Set I)) := by
    rw [L.image_convexHull, Set.image_image]
    congr 1
    have heval : (fun i => L (b i)) = c := by
      funext i
      simp only [L, b, Fintype.linearCombination_apply_single, one_smul]
    exact congrArg (fun f : I → E => f '' (t : Set I)) heval
  rw [← himage] at hx
  obtain ⟨w, hw, hval⟩ := hx
  have hstd : w ∈ stdSimplex Real I := by
    apply convexHull_min _ (convex_stdSimplex Real I) hw
    rintro _ ⟨i, _, rfl⟩
    exact single_mem_stdSimplex Real i
  have hzero (i : I) (hi : i ∉ t) : w i = 0 := by
    have hc : Convex Real {z : I → Real | z i = 0} := by
      intro a ha b hb r s hr hs hrs
      change r * a i + s * b i = 0
      rw [ha, hb]
      simp
    apply convexHull_min _ hc hw
    rintro _ ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp only [b, Set.mem_ofPred_eq, Pi.single_apply, if_neg hij]
  refine ⟨w, hstd.1, hzero, ?_, ?_⟩
  · exact (Finset.sum_subset (Finset.subset_univ t)
      (fun i _ hi => hzero i hi)).trans hstd.2
  · have hsum : (∑ i ∈ t, w i • c i) = ∑ i, w i • c i :=
      Finset.sum_subset (Finset.subset_univ t)
        (fun i _ hi => by rw [hzero i hi, zero_smul])
    exact hsum.trans hval
def efr (c d : I → E)
    (hinj : Function.Injective (a3o I c)) (x : E) : E := by
  classical
  exact if hx : x ∈ Set.range (a3o I c) then
    a3o I d
      ((Equiv.ofInjective (a3o I c) hinj).symm ⟨x, hx⟩)
  else 0
theorem mxP (c d : I → E)
    (hinj : Function.Injective (a3o I c))
    (z : (aJm I).space) :
    efr c d hinj (a3o I c z) =
      a3o I d z := by
  unfold efr
  rw [dif_pos (Set.mem_range_self z), Equiv.ofInjective_symm_apply]
theorem zZg (c d : I → E)
    (hinj : Function.Injective (a3o I c))
    (x : E) (hx : x ∈ Set.range (a3o I c)) :
    efr c d hinj x ∈ Set.range (a3o I d) := by
  obtain ⟨z, rfl⟩ := hx
  rw [mxP]
  exact Set.mem_range_self z
theorem mxB (c d : I → E)
    (hinj : Function.Injective (a3o I c))
    (t : Finset I) (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i)
    (w : I → Real) (hw : ∀ i, 0 ≤ w i)
    (hzero : ∀ i, i ∉ t → w i = 0) (hsum : ∑ i ∈ t, w i = 1) :
    efr c d hinj (∑ i ∈ t, w i • c i) =
      ∑ i ∈ t, w i • d i := by
  have hsum' : ∑ i, w i = 1 :=
    (Finset.sum_subset (Finset.subset_univ t) (fun i _ hi => hzero i hi)).symm.trans hsum
  have oD : w ∈ (aJm I).space :=
    (bQB I w).mpr ⟨hw, hsum', fun i j hi hj =>
      hchain i (by_contra fun h => hi (hzero i h))
        j (by_contra fun h => hj (hzero j h))⟩
  have heval (f : I → E) : (∑ i ∈ t, w i • f i) =
      a3o I f ⟨w, oD⟩ :=
    Finset.sum_subset (Finset.subset_univ t)
      (fun i _ hi => by rw [hzero i hi, zero_smul])
  rw [heval c, mxP, heval d]
theorem zZe (c d : I → E)
    (hinj : Function.Injective (a3o I c))
    (delta : Real) (hd : ∀ i, ‖d i - c i‖ ≤ delta)
    (x : E) (hx : x ∈ Set.range (a3o I c)) :
    ‖efr c d hinj x - x‖ ≤ delta := by
  obtain ⟨z, rfl⟩ := hx
  rw [mxP]
  have hz := (bQB I z.val).mp z.property
  change ‖(∑ i, z.val i • d i) - ∑ i, z.val i • c i‖ ≤ delta
  rw [← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  calc
    ‖∑ i, z.val i • (d i - c i)‖ ≤ ∑ i, ‖z.val i • (d i - c i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, z.val i * delta := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hz.1 i)]
      exact mul_le_mul_of_nonneg_left (hd i) (hz.1 i)
    _ = delta := by rw [← Finset.sum_mul, hz.2.1, one_mul]
theorem z0e
    (c d : I → E) (hinj : Function.Injective (a3o I c))
    (kappa : NNReal)
    (hbound : ∀ (t : Finset I),
      (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) →
      ∀ w : I → Real, (∑ i ∈ t, w i) = 0 →
        ‖∑ i ∈ t, w i • (d i - c i)‖ ≤
          (kappa : Real) * ‖∑ i ∈ t, w i • c i‖)
    (U : Set E) (hU : Convex Real U)
    (hUr : U ⊆ Set.range (a3o I c)) :
    Jb kappa (fun x => efr c d hinj x - x) U := by
  classical
  let J := {t : Finset I //
    t.Nonempty ∧ ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i}
  let C (t : J) := convexHull Real (c '' (t.val : Set I))
  apply z0w C
    (fun t => ((t.val.finite_toSet.image c).isCompact_convexHull Real).isClosed)
    (fun _ => convex_convexHull Real _) U hU ?_ kappa _ ?_
  · intro x hx
    obtain ⟨t, ht, hchain, hxt⟩ :=
      (eZm c x).mp (hUr hx)
    exact Set.mem_iUnion.mpr ⟨⟨t, ht, hchain⟩, hxt⟩
  · intro t
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    obtain ⟨w, hw, ara, bDH, a94⟩ :=
      mxA c t.val x hx
    obtain ⟨w', hw', mxQ, iJQ, qBv⟩ :=
      mxA c t.val y hy
    have hfx : efr c d hinj x - x =
        ∑ i ∈ t.val, w i • (d i - c i) := by
      rw [← a94, mxB c d hinj t.val t.property.2 w hw ara bDH]
      simp only [smul_sub, Finset.sum_sub_distrib]
    have hfy : efr c d hinj y - y =
        ∑ i ∈ t.val, w' i • (d i - c i) := by
      rw [← qBv, mxB c d hinj t.val t.property.2 w' hw' mxQ iJQ]
      simp only [smul_sub, Finset.sum_sub_distrib]
    have hsum : ∑ i ∈ t.val, (w i - w' i) = 0 := by
      rw [Finset.sum_sub_distrib, bDH, iJQ, sub_self]
    have h := hbound t.val t.property.2 (fun i => w i - w' i) hsum
    simp only [sub_smul, Finset.sum_sub_distrib] at h
    rw [a94, qBv] at h
    simpa only [dist_eq_norm, hfx, hfy] using h
end Poincare.Topology
end
end
section
noncomputable section
open Set Metric
open scoped BigOperators NNReal
universe u v w
namespace Poincare.Topology
private theorem zZz
    {E : Type u} [Qd E] [Qh Real E]
    {I : Type w} (s : Finset I) (hs : s.Nonempty) (f g : I → E) (D : Real)
    (h : ∀ i ∈ s, ‖f i - g i‖ ≤ D) :
    ‖s.centerMass (fun _ => (1 : Real)) f - s.centerMass (fun _ => (1 : Real)) g‖ ≤ D := by
  have hsum : 0 < ∑ i ∈ s, (1 : Real) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hs.card_pos
  have hc := (convex_closedBall (0 : E) D).centerMass_mem
    (t := s) (w := fun _ => (1 : Real)) (z := fun i => f i - g i)
      (fun _ _ => zero_le_one) hsum (fun i hi => mem_closedBall_zero_iff.mpr (h i hi))
  have heq : s.centerMass (fun _ => (1 : Real)) (fun i => f i - g i) =
      s.centerMass (fun _ => (1 : Real)) f - s.centerMass (fun _ => (1 : Real)) g := by
    simp only [Finset.centerMass, one_smul, Finset.sum_sub_distrib, smul_sub]
  rw [heq] at hc
  exact mem_closedBall_zero_iff.mp hc
set_option maxHeartbeats 3000000 in
theorem zY7
    {E : Type u} [Qd E] [InnerProductSpace Real E]
    [FiniteDimensional Real E] {M : Type v} [Qb M]
    {T : Submodule Real E} [T.HasOrthogonalProjection]
    (e : C(M, E)) (he : Function.Injective e) (p : M)
    (g : Qg T M) (rho R a D : Real) (epsilon : NNReal)
    (hgs : g.source = ball (0 : T) (2 * rho)) (hg0 : g 0 = p)
    (bQy : ∀ v ∈ g.source,
      T.orthogonalProjectionOnto (e (g v) - e p) = v)
    (ccH : Jb epsilon
      (fun v : T => e (g v) - e p - (v : E)) g.source)
    (bSN : ∀ q : M, dist (e q) (e p) < rho → q ∈ g.target)
    (s : Finset E) (hsne : s.Nonempty) (ha : 0 < a) (hD : 0 < D)
    (bz9 : R < rho) (hdim : 0 < Module.finrank Real Tᗮ)
    (hsize : ∀ x ∈ convexHull Real (s : Set E), ‖x - e p‖ ≤ R)
    (hdiam : diam (convexHull Real (s : Set E)) ≤ D)
    (o8 : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real Tᗮ →
      ∀ x ∈ convexHull Real (t : Set E),
        a + (epsilon : Real) * R ≤ infDist x (Set.range e))
    (cQ : (epsilon : Real) * R < a)
    (ate : (epsilon : Real) * (diam (s : Set E) / a) < 1)
    (nZ : ∃ q : M, e q ∈ convexHull Real (s : Set E)) :
    dHh (Set.range e) (Module.finrank Real Tᗮ + 1) s =
      dHh {x | bt8 T (e p) x = 0}
        (Module.finrank Real Tᗮ + 1) s ∧
    (∀ t ∈ dHh (Set.range e) (Module.finrank Real Tᗮ + 1) s,
      ‖dsB (Set.range e) t -
          dsB {x | bt8 T (e p) x = 0} t‖ ≤
        (diam (t : Set E) / a) * ((epsilon : Real) * R)) ∧
    ‖ccI (Set.range e) (Module.finrank Real Tᗮ + 1) s -
        ccI {x | bt8 T (e p) x = 0}
          (Module.finrank Real Tᗮ + 1) s‖ ≤ (D / a) * ((epsilon : Real) * R) ∧
    ∃ w : E → Real, (∀ v ∈ s, 0 ≤ w v) ∧ (∑ v ∈ s, w v) = 1 ∧
      (∑ v ∈ s, w v • v) =
        ccI {x | bt8 T (e p) x = 0}
          (Module.finrank Real Tᗮ + 1) s ∧
      ∀ v ∈ s, a / (D * (2 : Real) ^ s.card) ≤ w v := by
  classical
  let A := bt8 T (e p)
  let P : Set E := {x | A x = 0}
  let k := Module.finrank Real Tᗮ + 1
  obtain ⟨v0, hv0⟩ := hsne
  have hR : 0 ≤ R := (norm_nonneg (v0 - e p)).trans
    (hsize v0 (subset_convexHull Real _ hv0))
  obtain ⟨hdist, _⟩ := qA8 e p g rho R epsilon hR bz9
    hgs hg0 bQy ccH bSN
  have gPf : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real Tᗮ →
      ∀ x ∈ convexHull Real (t : Set E), a ≤ ‖A x‖ := by
    intro t hts htc x hx
    have h1 := o8 t hts htc x hx
    have h2 := hdist x (hsize x (convexHull_mono hts hx))
    change a ≤ ‖bt8 T (e p) x‖
    linarith
  have gPg (t : Finset E) (hts : t ⊆ s) :
      ∀ x ∈ convexHull Real (t : Set E), ‖x - e p‖ ≤ R :=
    fun x hx => hsize x (convexHull_mono hts hx)
  have j8X (t : Finset E) (hts : t ⊆ s) :
      (epsilon : Real) * (diam (t : Set E) / a) < 1 :=
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (diam_mono hts s.finite_toSet.isBounded) ha.le)
      epsilon.coe_nonneg).trans_lt ate
  have hlocal (t : Finset E) (hts : t ⊆ s) (htne : t.Nonempty) :=
    mxz e he p g rho R a epsilon hgs hg0 bQy ccH bSN
      t htne ha bz9 (gPg t hts)
      (fun r hr => o8 r (hr.trans hts)) cQ (j8X t hts)
  have j8Y (t : Finset E) (hts : t ⊆ s) (htc : t.card = k) :
      (∃ x ∈ convexHull Real (t : Set E), x ∈ Set.range e) ↔
        ∃ x ∈ convexHull Real (t : Set E), x ∈ P := by
    have htne : t.Nonempty := Finset.card_pos.mp (by dsimp [k] at htc; omega)
    have h := (hlocal t hts htne).1
    constructor
    · rintro ⟨x, hx, q, rfl⟩
      exact h.mp ⟨q, hx⟩
    · intro hzero
      obtain ⟨q, hq⟩ := h.mpr hzero
      exact ⟨e q, hq, Set.mem_range_self q⟩
  have frH : dHh (Set.range e) k s = dHh P k s := by
    ext t
    rw [efq, efq]
    constructor
    · rintro ⟨hts, htc, htm⟩
      exact ⟨hts, htc, (j8Y t hts htc).mp htm⟩
    · rintro ⟨hts, htc, htm⟩
      exact ⟨hts, htc, (j8Y t hts htc).mpr htm⟩
  have aAW (t : Finset E) (ht : t ∈ dHh (Set.range e) k s) :
      ‖dsB (Set.range e) t - dsB P t‖ ≤
        (diam (t : Set E) / a) * ((epsilon : Real) * R) := by
    obtain ⟨hts, htc, htm⟩ := (efq (Set.range e) k s t).mp ht
    have htp := (j8Y t hts htc).mp htm
    obtain ⟨hx0, ciy⟩ := j8V P t htp
    obtain ⟨hxM, zZA⟩ := j8V (Set.range e) t htm
    obtain ⟨qM, hqM⟩ := zZA
    have qA9 : e qM ∈ convexHull Real (t : Set E) := hqM.symm ▸ hxM
    obtain ⟨q, hq, zL, huniq⟩ := qBa e he p g rho R a epsilon
      hgs hg0 bQy ccH bSN ha bz9 A t rfl htc
      (fun r hr => gPf r (hr.trans hts)) (dsB P t) hx0 ciy
      (gPg t hts) cQ.le (j8X t hts)
    have zZB : qM = q := huniq qM qA9
      (mxI e p g bQy qM (bSN qM (by
        simpa only [dist_eq_norm] using (gPg t hts (e qM) qA9).trans_lt bz9)))
    rw [← hqM, zZB]
    exact zL
  have qBb : ∀ v ∈ s, ∃ t : Finset E, t ⊆ s ∧ v ∈ t ∧ t.card = k ∧
      ∃ x ∈ convexHull Real (t : Set E), x ∈ P := by
    intro v hv
    obtain ⟨t, hts, hvt, htc, x0, hx0, ciy, _⟩ :=
      (hlocal s (Finset.Subset.refl s) ⟨v0, hv0⟩).2 v hv nZ
    exact ⟨t, hts, hvt, htc, x0, hx0, ciy⟩
  have hFne : (dHh (Set.range e) k s).Nonempty := by
    obtain ⟨t, hts, hvt, htc, htp⟩ := qBb v0 hv0
    exact ⟨t, (efq (Set.range e) k s t).mpr
      ⟨hts, htc, (j8Y t hts htc).mpr htp⟩⟩
  have akf : ‖ccI (Set.range e) k s - ccI P k s‖ ≤
      (D / a) * ((epsilon : Real) * R) := by
    unfold ccI
    rw [← frH]
    apply zZz _ hFne
    intro t ht
    have hts := ((efq (Set.range e) k s t).mp ht).1
    have zZC : diam (t : Set E) ≤ D :=
      (diam_mono (show (t : Set E) ⊆ convexHull Real (s : Set E) from
        fun x hx => subset_convexHull Real _ (hts hx))
          (s.finite_toSet.isCompact_convexHull Real).isBounded).trans hdiam
    exact (aAW t ht).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right zZC ha.le) (mul_nonneg epsilon.coe_nonneg hR))
  have bIh : P.Nonempty := by
    refine ⟨e p, ?_⟩
    change Tᗮ.orthogonalProjectionOnto (e p - e p) = 0
    simp
  have zZD : ∀ t : Finset E, t ⊆ s → t.card < k →
      ∀ x ∈ convexHull Real (t : Set E), a ≤ infDist x P := by
    intro t hts htc x hx
    apply (le_infDist bIh).mpr
    intro y hy
    have hyzero : A y = 0 := hy
    calc
      a ≤ ‖A x‖ := gPf t hts (by dsimp [k] at htc; omega) x hx
      _ = ‖A x - A y‖ := by rw [hyzero, sub_zero]
      _ ≤ dist x y := by
        change ‖Tᗮ.orthogonalProjectionOnto (x - e p) -
          Tᗮ.orthogonalProjectionOnto (y - e p)‖ ≤ dist x y
        rw [← map_sub, sub_sub_sub_cancel_right, dist_eq_norm]
        exact Tᗮ.norm_orthogonalProjectionOnto_apply_le (x - y)
  obtain ⟨w, hw, hsum, hpoint, hbound⟩ := qAV P k
    (by dsimp [k]; omega) s ⟨v0, hv0⟩ a D ha hD hdiam zZD qBb
  exact ⟨frH, aAW, akf, w, hw, hsum, hpoint, hbound⟩
end Poincare.Topology
end
end
section
set_option autoImplicit true
open Set Metric
noncomputable section
namespace Poincare.GromovHausdorff
universe u
namespace aQW
def r1J
    (S : aQW.{u}) (n k : Nat) (R : Real) :
    Metric.closedBall (S.stage n).base R ->
      Metric.closedBall (S.stage (n + k)).base R :=
  fun x =>
    ⟨S.d1o n k x,
      Metric.mem_closedBall.mpr (by
        calc
          dist (S.d1o n k x) (S.stage (n + k)).base =
              dist (S.d1o n k x)
                (S.d1o n k (S.stage n).base) := by
            rw [S.adJc n k]
          _ = dist (x : (S.stage n).carrier) (S.stage n).base :=
            (S.adJd n k).dist_eq _ _
          _ <= R := x.property)⟩
theorem adJe
    (S : aQW.{u})
    (aBd : ∀ R : ℝ, ∃ n : ℕ, ∀ k : ℕ,
      Function.Surjective
        (S.r1J n k (R + 1))) :
    ∀ R : ℝ, ∃ n : ℕ,
      Metric.closedBall S.aoy.base R ⊆
        Set.range (S.bjX n) := by
  intro R
  obtain ⟨n, hn⟩ := aBd R
  refine ⟨n, ?_⟩
  let U : Set S.aoy.carrier :=
    ⋃ m : ℕ, Set.range (S.bjX m)
  have hU : Dense U := by
    simpa [U] using S.adJf
  have hC : IsClosed (Set.range (S.bjX n)) :=
    (S.r1K n).isClosed
  intro y hy
  have hlocal : Metric.ball y 1 ∩ U ⊆
      Set.range (S.bjX n) := by
    rintro z ⟨hz, hzU⟩
    rcases Set.mem_iUnion.mp hzU with ⟨m, hzm⟩
    rcases Set.mem_range.mp hzm with ⟨x, rfl⟩
    have hzy : dist (S.bjX m x) y < 1 :=
      Metric.mem_ball.mp hz
    have hyR : dist y S.aoy.base ≤ R :=
      Metric.mem_closedBall.mp hy
    have apn : x ∈
        Metric.closedBall (S.stage m).base (R + 1) := by
      apply Metric.mem_closedBall.mpr
      calc
        dist x (S.stage m).base =
            dist (S.bjX m x) S.aoy.base :=
          (S.adJa m x).symm
        _ ≤ dist (S.bjX m x) y +
              dist y S.aoy.base := dist_triangle _ _ _
        _ ≤ 1 + R := add_le_add hzy.le hyR
        _ = R + 1 := by ring
    by_cases hmn : m ≤ n
    · exact (S.kzD hmn) ⟨x, rfl⟩
    · have hnm : n ≤ m := Nat.le_of_lt (lt_of_not_ge hmn)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hnm
      subst m
      obtain ⟨w, hw⟩ := hn k ⟨x, apn⟩
      refine ⟨w, ?_⟩
      calc
        S.bjX n w =
            S.bjX (n + k) (S.d1o n k w) := by
          exact (congrFun (S.adJg n k) w).symm
        _ = S.bjX (n + k) x := by
          apply congrArg (S.bjX (n + k))
          exact congrArg Subtype.val hw
  have azk : y ∈ Metric.ball y 1 :=
    Metric.mem_ball_self (by norm_num)
  exact (closure_minimal hlocal hC)
    ((hU.open_subset_closure_inter Metric.isOpen_ball) azk)
theorem adJh
    (S : aQW.{u})
    (hinner : ∀ i : ℕ,
      Metric.ball (S.stage (i + 1)).base (i : ℝ) ⊆
        Set.range (S.transition i))
    {n : ℕ} {R : ℝ} (hRn : R < (n : ℝ)) (k : ℕ) :
    Function.Surjective (S.r1J n k R) := by
  induction k with
  | zero =>
      intro y
      exact ⟨y, rfl⟩
  | succ k ih =>
      intro y
      have hRnk : R < ((n + k : ℕ) : ℝ) :=
        hRn.trans_le (by exact_mod_cast Nat.le_add_right n k)
      have et2 : (y : (S.stage (n + (k + 1))).carrier) ∈
          Metric.ball (S.stage (n + k + 1)).base ((n + k : ℕ) : ℝ) :=
        Metric.mem_ball.mpr (y.property.trans_lt hRnk)
      obtain ⟨x, hx⟩ := hinner (n + k) et2
      have apn : x ∈ Metric.closedBall (S.stage (n + k)).base R := by
        apply Metric.mem_closedBall.mpr
        calc
          dist x (S.stage (n + k)).base =
              dist (S.transition (n + k) x)
                (S.transition (n + k) (S.stage (n + k)).base) :=
            ((S.dv2 (n + k)).dist_eq _ _).symm
          _ = dist (y : (S.stage (n + (k + 1))).carrier)
                (S.stage (n + k + 1)).base := by
            rw [hx, S.g2k]
          _ ≤ R := y.property
      obtain ⟨w, hw⟩ := ih ⟨x, apn⟩
      refine ⟨w, Subtype.ext ?_⟩
      change S.transition (n + k) (S.d1o n k w) = y
      exact (congrArg (S.transition (n + k)) (congrArg Subtype.val hw)).trans hx
theorem ocR
    (S : aQW.{u})
    (hinner : ∀ i : ℕ,
      Metric.ball (S.stage (i + 1)).base (i : ℝ) ⊆
        Set.range (S.transition i)) :
    ∀ R : ℝ, ∃ n : ℕ,
      Metric.closedBall S.aoy.base R ⊆
        Set.range (S.bjX n) := by
  apply S.adJe
  intro R
  obtain ⟨n, hn⟩ := exists_nat_gt (R + 1)
  exact ⟨n, S.adJh hinner hn⟩
end aQW
end Poincare.GromovHausdorff
end
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
theorem adKy
    (s : Finset M) (r : M → ℝ)
    (hr : ∀ x ∈ s, 0 < r x)
    (htarget : ∀ x ∈ s,
      closedBall (chartAt (Qa ℝ (Fin 2)) x x) (r x) ⊆
        (chartAt (Qa ℝ (Fin 2)) x).target)
    (hinter : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      ((chartAt (Qa ℝ (Fin 2)) x).symm ''
          sphere (chartAt (Qa ℝ (Fin 2)) x x) (r x) ∩
        (chartAt (Qa ℝ (Fin 2)) y).symm ''
          sphere (chartAt (Qa ℝ (Fin 2)) y y) (r y)).Finite) :
    ∃ (n : (s × Fin 2) → ℕ) (c : ∀ i, Fin (n i + 1) → ℝ)
      (edge : ∀ i, Fin (n i) → aVx M),
      (∀ i, 0 < n i) ∧
      (∀ i k, InjOn (edge i k).map (Icc (0 : ℝ) 1)) ∧
      (∀ x : s, (⋃ i : Fin 2, ⋃ k, (edge (x, i) k).map '' Icc (0 : ℝ) 1) =
        frontier ((chartAt (Qa ℝ (Fin 2)) (x : M)).symm ''
          closedBall (chartAt (Qa ℝ (Fin 2)) (x : M) x) (r x))) ∧
      (∀ p q : Σ i, Fin (n i), p ≠ q →
        (edge p.1 p.2).map '' Icc (0 : ℝ) 1 ∩ (edge q.1 q.2).map '' Icc (0 : ℝ) 1 ⊆
        {(edge p.1 p.2).map 0, (edge p.1 p.2).map 1} ∩
          {(edge q.1 q.2).map 0, (edge q.1 q.2).map 1}) ∧
      (∀ i, StrictMono (c i) ∧ c i 0 = 0 ∧ c i (Fin.last (n i)) = 1) ∧
      (∀ i k t, (edge i k).map t =
        (chartAt (Qa ℝ (Fin 2)) (i.1 : M)).symm
          (bxc
            (chartAt (Qa ℝ (Fin 2)) (i.1 : M) i.1) (r i.1)
            ((i.2 : ℝ) * Real.pi)
            (c i k.castSucc + t * (c i k.succ - c i k.castSucc)))) := by
  classical
  have agL (x : s) : sphere (chartAt (Qa ℝ (Fin 2)) (x : M) x) (r x) ⊆
      (chartAt (Qa ℝ (Fin 2)) (x : M)).target :=
    sphere_subset_closedBall.trans (htarget x x.property)
  choose arc hmap hinj afn using fun x : s =>
    r2h (M := M) x
      (chartAt (Qa ℝ (Fin 2)) (x : M) x) (hr x x.property) (agL x)
  let arcs : (s × Fin 2) → aVx M := fun i => arc i.1 i.2
  have hsub (x : s) (i : Fin 2) : (arc x i).map '' Icc (0 : ℝ) 1 ⊆
      (chartAt (Qa ℝ (Fin 2)) (x : M)).symm ''
        sphere (chartAt (Qa ℝ (Fin 2)) (x : M) x) (r x) := by
    rw [← afn x]
    exact subset_iUnion (fun j : Fin 2 => (arc x j).map '' Icc (0 : ℝ) 1) i
  have hfinite (i j : s × Fin 2) (hij : i ≠ j) :
      ((arcs i).map '' Icc (0 : ℝ) 1 ∩ (arcs j).map '' Icc (0 : ℝ) 1).Finite := by
    rcases i with ⟨x, i⟩
    rcases j with ⟨y, j⟩
    by_cases hxy : x = y
    · subst y
      have hij' : i ≠ j := fun h => hij (h ▸ rfl)
      dsimp [arcs]
      rw [hmap x i, hmap x j]
      exact adKz (x : M) _ (hr x x.property) (agL x) hij'
    · exact (hinter x x.property y y.property
        (fun h => hxy (Subtype.ext h))).subset (inter_subset_inter (hsub x i) (hsub y j))
  obtain ⟨n, c, edge, aiE, _, bOB⟩ := adKA arcs
    (fun i => hinj i.1 i.2) hfinite
  refine ⟨n, c, edge, fun i => (aiE i).1,
    fun i => (aiE i).2.2.2.2.2.1, ?_, bOB,
    fun i => ⟨(aiE i).2.1, (aiE i).2.2.1, (aiE i).2.2.2.1⟩, ?_⟩
  · intro x
    have adKB (i : Fin 2) := (aiE (x, i)).2.2.2.2.2.2.1
    simp_rw [adKB]
    rw [i8A (x : M) (isCompact_closedBall _ _) (htarget x x.property),
      frontier_closedBall _ (hr x x.property).ne']
    exact afn x
  · intro i k t
    rw [(aiE i).2.2.2.2.1 k t]
    change (arc i.1 i.2).map _ = _
    rw [hmap i.1 i.2]
    rfl
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 2)) M]
def ar0 (x : M) (r : ℝ) : Set M :=
  (chartAt (Qa ℝ (Fin 2)) x).symm ''
    sphere (chartAt (Qa ℝ (Fin 2)) x x) r
noncomputable def g2t (x : M) (r : ℝ) (i : Fin 2) : ℝ → M :=
  (chartAt (Qa ℝ (Fin 2)) x).symm ∘
    bxc (chartAt (Qa ℝ (Fin 2)) x x) r ((i : ℝ) * Real.pi)
def cjO (x : M) (rx : ℝ) (y : M) (ry : ℝ) : Prop :=
  ∀ i : Fin 2,
    g2t y ry i 0 ∉ ar0 x rx ∧
    g2t y ry i 1 ∉ ar0 x rx ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, g2t y ry i t ∈ ar0 x rx →
      deriv (fun u => ‖chartAt (Qa ℝ (Fin 2)) x
        (g2t y ry i u) - chartAt (Qa ℝ (Fin 2)) x x‖ ^ 2) t ≠ 0
variable [T2Space M] [Qf (𝓡 2) ∞ M]
theorem adLg
    (s : Finset M) (R : M → ℝ) (hpos : ∀ x, 0 < R x)
    (hsub : ∀ x, closedBall (chartAt (Qa ℝ (Fin 2)) x x) (R x) ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target) :
    ∃ ρ : M → ℝ, (∀ x ∈ s, ρ x ∈ Ioo (R x / 4) (R x / 3)) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        (ar0 x (ρ x) ∩ ar0 y (ρ y)).Finite) ∧
      (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z →
        ∀ p ∈ ar0 x (ρ x), p ∈ ar0 y (ρ y) → p ∉ ar0 z (ρ z)) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        cjO x (ρ x) y (ρ y) ∨
          cjO y (ρ y) x (ρ x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp, by simp, by simp⟩
  | @insert x s hx ih =>
      obtain ⟨ρ, hρ, hfinite, a4A, l7⟩ := ih
      let V : Set M := ⋃ y : s, ⋃ z : s, ⋃ (_ : y ≠ z),
        ar0 y (ρ y) ∩ ar0 z (ρ z)
      have hV : V.Finite := finite_iUnion fun y => finite_iUnion fun z =>
        finite_iUnion fun hyz => hfinite y y.property z z.property
          (fun h => hyz (Subtype.ext h))
      have alO (y : s) := r2h (M := M) y
        (chartAt (Qa ℝ (Fin 2)) (y : M) (y : M))
        (show 0 < ρ y from (div_pos (hpos y) (by norm_num)).trans (hρ y y.property).1)
        (show sphere (chartAt (EuclideanSpace ℝ (Fin 2)) (y : M) (y : M)) (ρ y) ⊆
            (chartAt (Qa ℝ (Fin 2)) (y : M)).target from
          sphere_subset_closedBall.trans ((closedBall_subset_closedBall
            (by linarith [(hρ y y.property).2, hpos y])).trans (hsub y)))
      choose edge hmap hinj hcover using alO
      let edges : (s × Fin 2) → aVx M := fun i => edge i.1 i.2
      obtain ⟨a, ha, kO, hinter⟩ := adKT
        x edges hV.toFinset (a := R x / 4) (b := R x / 3) (r := R x / 2) (R := R x)
        (div_pos (hpos x) (by norm_num)) (by linarith [hpos x])
        (by linarith [hpos x]) (by linarith [hpos x]) (hsub x)
      have hnew (y : s) : (ar0 (y : M) (ρ y) ∩ ar0 x a).Finite := by
        rw [show ar0 (y : M) (ρ y) = ⋃ i, (edge y i).map '' Icc (0 : ℝ) 1 from
          (hcover y).symm, iUnion_inter]
        exact finite_iUnion (fun i => (hinter (y, i)).1)
      have r2y (y : s) : cjO x a y (ρ y) := by
        intro i
        simpa only [edges, hmap y i, g2t, ar0] using (hinter (y, i)).2
      have i7z (y : M) (hy : y ∈ s) (z : M) (hz : z ∈ s) (hyz : y ≠ z)
          (p : M) (hpy : p ∈ ar0 y (ρ y)) (hpz : p ∈ ar0 z (ρ z)) :
          p ∉ ar0 x a := by
        apply kO p
        rw [Set.Finite.mem_toFinset]
        exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_iUnion.mpr ⟨⟨z, hz⟩,
          mem_iUnion.mpr ⟨fun h => hyz (congrArg Subtype.val h), hpy, hpz⟩⟩⟩
      refine ⟨Function.update ρ x a, ?_, ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · simpa using ha
        · have hyx : y ≠ x := fun h => hx (h ▸ hy)
          simpa [hyx] using hρ y hy
      · intro y hy z hz hyz
        rcases Finset.mem_insert.mp hy with rfl | hys
        · have hzs : z ∈ s := (Finset.mem_insert.mp hz).resolve_left (Ne.symm hyz)
          simpa [Ne.symm hyz, inter_comm] using hnew ⟨z, hzs⟩
        · have hyx : y ≠ x := fun h => hx (h ▸ hys)
          rcases Finset.mem_insert.mp hz with rfl | hzs
          · simpa [hyx] using hnew ⟨y, hys⟩
          · have hzx : z ≠ x := fun h => hx (h ▸ hzs)
            simpa [hyx, hzx] using hfinite y hys z hzs hyz
      · intro y hy z hz w hw hyz hyw hzw p hpy hpz hpw
        rcases Finset.mem_insert.mp hy with rfl | hys
        · have hzs : z ∈ s := (Finset.mem_insert.mp hz).resolve_left (Ne.symm hyz)
          have hws : w ∈ s := (Finset.mem_insert.mp hw).resolve_left (Ne.symm hyw)
          exact i7z z hzs w hws hzw p (by simpa [Ne.symm hyz] using hpz)
            (by simpa [Ne.symm hyw] using hpw) (by simpa using hpy)
        · have hyx : y ≠ x := fun h => hx (h ▸ hys)
          rcases Finset.mem_insert.mp hz with rfl | hzs
          · have hws : w ∈ s := (Finset.mem_insert.mp hw).resolve_left (Ne.symm hzw)
            exact i7z y hys w hws hyw p (by simpa [hyx] using hpy)
              (by simpa [Ne.symm hzw] using hpw) (by simpa using hpz)
          · have hzx : z ≠ x := fun h => hx (h ▸ hzs)
            rcases Finset.mem_insert.mp hw with rfl | hws
            · exact i7z y hys z hzs hyz p (by simpa [hyx] using hpy)
                (by simpa [hzx] using hpz) (by simpa using hpw)
            · have hwx : w ≠ x := fun h => hx (h ▸ hws)
              exact a4A y hys z hzs w hws hyz hyw hzw p (by simpa [hyx] using hpy)
                (by simpa [hzx] using hpz) (by simpa [hwx] using hpw)
      · intro y hy z hz hyz
        rcases Finset.mem_insert.mp hy with rfl | hys
        · have hzs : z ∈ s := (Finset.mem_insert.mp hz).resolve_left (Ne.symm hyz)
          exact Or.inl (by simpa [Ne.symm hyz] using r2y ⟨z, hzs⟩)
        · have hyx : y ≠ x := fun h => hx (h ▸ hys)
          rcases Finset.mem_insert.mp hz with rfl | hzs
          · exact Or.inr (by simpa [hyx] using r2y ⟨y, hys⟩)
          · have hzx : z ≠ x := fun h => hx (h ▸ hzs)
            simpa [hyx, hzx] using l7 y hys z hzs hyz
theorem adLh [CompactSpace M] :
    ∃ (s : Finset M) (r : M → ℝ),
      (∀ x ∈ s, 0 < r x) ∧
      (∀ x ∈ s, closedBall (chartAt (Qa ℝ (Fin 2)) x x) (r x) ⊆
        (chartAt (Qa ℝ (Fin 2)) x).target) ∧
      (⋃ x ∈ s, (chartAt (Qa ℝ (Fin 2)) x).symm ''
        ball (chartAt (Qa ℝ (Fin 2)) x x) (r x)) = (univ : Set M) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        (ar0 x (r x) ∩ ar0 y (r y)).Finite) ∧
      (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z →
        ∀ p ∈ ar0 x (r x), p ∈ ar0 y (r y) → p ∉ ar0 z (r z)) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        cjO x (r x) y (r y) ∨
          cjO y (r y) x (r x)) := by
  obtain ⟨s, R, hpos, hsub, hcover⟩ := adKu (M := M)
  obtain ⟨r, hr, hinter, a4A, l7⟩ :=
    adLg s R hpos hsub
  refine ⟨s, r, ?_, ?_, ?_, hinter, a4A, l7⟩
  · intro x hx
    exact (div_pos (hpos x) (by norm_num)).trans (hr x hx).1
  · intro x hx
    exact (closedBall_subset_closedBall (by linarith [(hr x hx).2, hpos x])).trans (hsub x)
  · apply Subset.antisymm (subset_univ _)
    rw [← hcover]
    intro y hy
    obtain ⟨x, hx, z, hz, rfl⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨x, hx,
      ⟨z, ball_subset_ball (hr x hx).1.le hz, rfl⟩⟩
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
namespace Poincare.Topology
universe u v
variable {X : Type u} [Qb X] {I : Type v} [Finite I]
theorem jyr
    (A : I → Set X) (hclosed : ∀ i, IsClosed (A i)) :
    frontier (⋃ i, A i) ⊆ ⋃ i, frontier (A i) := by
  intro p hp
  obtain ⟨i, hpi⟩ := mem_iUnion.mp ((isClosed_iUnion_of_finite hclosed).frontier_subset hp)
  refine mem_iUnion.mpr ⟨i, subset_closure hpi, ?_⟩
  intro aMk
  exact hp.2 (interior_mono (subset_iUnion A i) aMk)
theorem fF7
    (A : I → Set X) (hclosed : ∀ i, IsClosed (A i))
    (l7 : ∀ i, closure (interior (A i)) = A i) :
    closure (interior (⋃ i, A i)) = ⋃ i, A i := by
  apply subset_antisymm (closure_minimal interior_subset (isClosed_iUnion_of_finite hclosed))
  apply iUnion_subset
  intro i
  rw [← l7 i]
  exact closure_mono (interior_mono (subset_iUnion A i))
end Poincare.Topology
namespace PoincareMT.Topology.Surface
universe u v w
variable {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
section adMl
end adMl
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
universe u v
variable {M : Type u} [Qb M] [T2Space M]
  [Qe Plane M] [Qf (𝓡 2) ∞ M]
structure i8H {I : Type v}
    (F : I → Qg Plane M) (b : I → AffineBasis (Fin 3) ℝ Plane) where
  marks : I → Finset M
  subdivision : ∀ i, jxJ (F i) (b i) (marks i)
  intersections : ∀ (a d : (i : I) × (subdivision i).mesh.Triangle), a ≠ d →
    (∃ k l : Fin 3,
      ((subdivision a.1).face a.2).carrier ∩ ((subdivision d.1).face d.2).carrier =
        (((subdivision a.1).face a.2).boundary k).map '' Icc (0 : ℝ) 1 ∧
      (((subdivision a.1).face a.2).boundary k).map '' Icc (0 : ℝ) 1 =
        (((subdivision d.1).face d.2).boundary l).map '' Icc (0 : ℝ) 1) ∨
    ∃ w : Fin 3,
      ((subdivision a.1).face a.2).carrier ∩ ((subdivision d.1).face d.2).carrier ⊆
        {F a.1 (acE (subdivision a.1).mesh a.2 w)}
  bmb : ∀ (a d : (i : I) × (subdivision i).mesh.Triangle), a ≠ d →
    ((subdivision a.1).face a.2).carrier ∩ ((subdivision d.1).face d.2).carrier ⊆
      frontier ((subdivision a.1).face a.2).carrier
  cover : (⋃ a : (i : I) × (subdivision i).mesh.Triangle,
    ((subdivision a.1).face a.2).carrier) = univ
namespace i8H
variable {I : Type v} {F : I → Qg Plane M}
  {b : I → AffineBasis (Fin 3) ℝ Plane} (R : i8H F b)
abbrev Child := (i : I) × (R.subdivision i).mesh.Triangle
abbrev mesh (i : I) : vE := (R.subdivision i).mesh
abbrev face (a : R.Child) : auq M := (R.subdivision a.1).face a.2
abbrev coordinates (a : R.Child) : Qg Plane M := F a.1
noncomputable abbrev basis (a : R.Child) : AffineBasis (Fin 3) ℝ Plane :=
  acE (R.mesh a.1) a.2
omit [T2Space M] in
theorem ayI (a : R.Child) :
    convexHull ℝ (range (R.basis a)) ⊆ (R.coordinates a).source :=
  (R.subdivision a.1).ayI a.2
omit [T2Space M] in
theorem dyk (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source) (i : I) :
    (R.mesh i).tobzA.support ⊆ (F i).source := by
  rw [(R.subdivision i).support]
  exact hsource i
omit [T2Space M] in
theorem aCZ (a : R.Child) :
    (R.face a).carrier = R.coordinates a '' convexHull ℝ (range (R.basis a)) :=
  (R.subdivision a.1).aCZ a.2
omit [T2Space M] in
theorem amf (a : R.Child) (k : Fin 3) :
    ((R.face a).boundary k).map = R.coordinates a ∘
      adz (R.basis a (k.succAbove 0)) (R.basis a (k.succAbove 1)) :=
  (R.subdivision a.1).amf a.2 k
omit [T2Space M] in
theorem bH3 (a : R.Child) (k : Fin 3) :
    InjOn ((R.face a).boundary k).map (Icc (0 : ℝ) 1) :=
  (R.subdivision a.1).bH3 a.2 k
end i8H
end PoincareMT.Topology.Surface
end
