/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UnitInterval
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Normed.Affine.Convex
import PoincareCore.Part020
import PoincareCore.Part018
import PoincareCore.Part017
import PoincareCore.Part019
import PoincareCore.Part021
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => ContDiffOn
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => AddCircle
local notation:max "Qg" => IsCompact
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => LinearIndependent
local notation:max "Qj" => Continuous
local notation:max "Qk" => NormedSpace
local notation:max "Ql" => HasDerivAt
local notation:max "Qm" => ChartedSpace
local notation:max "Qn" => SignType
local notation:max "Qo" => FundamentalGroup
local notation:max "Qp" => IsCoveringMap
local notation:max "Qq" => IsManifold
local notation:max "Qr" => ContMDiffOn
local notation:max "Qs" => ContDiffAt
local notation:max "Qt" => AffineBasis
local notation:max "Qu" => ZerothHomotopy
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Pointwise
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E3 := Qa Real (Fin 3)
theorem zJJ {v : E3} (hv : ‖v‖ = 1)
    (c : Real) {r : Real} (hr : 0 < r)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (hA : ∀ x, A x = r • x) (x : Hemisphere.Plane v) :
    agE hv (c + 2 * r ^ 2) (r ^ 2) (sq_pos_of_pos hr).ne' A
      (dsk v (-2) 1 x) =
        dsk v c r (r • x) := by
  have hn : ‖r • x‖ ^ 2 = r ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  have hu : r ^ 2 * ‖x‖ ^ 2 / r ^ 2 = ‖x‖ ^ 2 := by field_simp
  rw [bgG, iIL hv,
    quj, hA, dsk, hn, hu]
  simp only [one_pow, div_one, Submodule.coe_smul]
  module
theorem quA {v : E3} (hv : ‖v‖ = 1)
    (c : Real) {r : Real} (hr : 0 < r)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (hA : ∀ x, A x = r • x) :
    agE hv (c + 2 * r ^ 2) (r ^ 2) (sq_pos_of_pos hr).ne' A ''
      bYn v (-2) 1 = bYn v c r := by
  have hball : (fun x : Hemisphere.Plane v => r • x) '' closedBall 0 (7 / 8 : Real) =
      closedBall 0 (7 * r / 8) := by
    change r • closedBall (0 : Hemisphere.Plane v) (7 / 8 : Real) = _
    rw [smul_closedBall' hr.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hr]
    congr 1
    ring
  unfold bYn
  simp only [mul_one]
  rw [← hball, image_image, image_image]
  apply image_congr
  intro x _
  exact zJJ hv c hr A hA x
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev S2 := Metric.sphere (0 : Qa Real (Fin 3)) 1
theorem zIy
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    (p : S2) (b : Real)
    (l7 : ∀ q, h q = b → mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0) :
    ∃ k : S2 → Real, ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ k ∧
      (∀ᶠ x in 𝓝ˢ (closure (connectedComponentIn (h ⁻¹' Iio b) p)), k x = h x) ∧
      ∀ x ∉ closure (connectedComponentIn (h ⁻¹' Iio b) p), b < k x := by
  let : LocallyConnectedSpace S2 := ChartedSpace.locallyConnectedSpace E2 S2
  obtain ⟨U, hU, hKU, hUK⟩ :=
    Poincare.Topology.zIz hh.continuous p b
      (fun q hq => by
        simpa only [hq] using Poincare.Geometry.Manifold.kF9
          hh isOpen_univ (mem_univ q) (l7 q hq))
  obtain ⟨χ, awy, bsI, bn7⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 2)
      (s := closure (connectedComponentIn (h ⁻¹' Iio b) p)) (t := U)
      isClosed_closure (by simpa only [hU.interior_eq] using hKU) (n := ⊤)
  let k : S2 → Real := fun x => χ x * h x + (1 - χ x) * (b + 1)
  refine ⟨k, (χ.contMDiff.mul hh).add
    ((contMDiff_const.sub χ.contMDiff).mul contMDiff_const), ?_, ?_⟩
  · filter_upwards [awy] with x hx
    simp only [k, hx, one_mul, sub_self, zero_mul, add_zero]
  · intro x hx
    by_cases hxU : x ∈ U
    · have hbx : b < h x := lt_of_not_ge (fun hxb => hx (hUK ⟨hxU, hxb⟩))
      have hnonneg := (bn7 x).1
      have hle := (bn7 x).2
      by_cases hzero : χ x = 0
      · simp only [k, hzero, zero_mul, sub_zero, one_mul, zero_add]
        linarith
      · have hpos : 0 < χ x := lt_of_le_of_ne hnonneg (Ne.symm hzero)
        have hp := mul_pos hpos (sub_pos.mpr hbx)
        dsimp [k]
        nlinarith
    · simp only [k, bsI x hxU, zero_mul, sub_zero, one_mul, zero_add]
      linarith
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private instance : ConnectedSpace S1 := isConnected_iff_connectedSpace.mp
  (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) zero_le_one)
theorem qqw :
    IsPreconnected {q : S2 | Saddle.height q = -1} := by
  have hnorm (q : S1) : (q : E2) 0 ^ 2 + (q : E2) 1 ^ 2 = 1 := by
    rw [← Saddle.bBd, norm_eq_of_mem_sphere q]
    norm_num
  have hrad (q : S1) : 0 ≤ (1 + (q : E2) 1) / 2 := by
    have h := hnorm q
    nlinarith [sq_nonneg ((q : E2) 0)]
  let v (σ : Real) (q : S1) : E3 := WithLp.toLp 2
    ![σ * Real.sqrt ((1 + (q : E2) 1) / 2), (q : E2) 0 / 2, ((q : E2) 1 - 1) / 2]
  have hv (σ : Real) (hσ : σ ^ 2 = 1) (q : S1) : ‖v σ q‖ = 1 := by
    have hn := EuclideanSpace.norm_sq_eq (v σ q)
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hn
    change ‖v σ q‖ ^ 2 = (σ * Real.sqrt ((1 + (q : E2) 1) / 2)) ^ 2 +
      ((q : E2) 0 / 2) ^ 2 + (((q : E2) 1 - 1) / 2) ^ 2 at hn
    rw [mul_pow, hσ, one_mul, Real.sq_sqrt (hrad q)] at hn
    nlinarith [hnorm q, norm_nonneg (v σ q)]
  let γ (σ : Real) (hσ : σ ^ 2 = 1) (q : S1) : S2 :=
    ⟨v σ q, mem_sphere_zero_iff_norm.mpr (hv σ hσ q)⟩
  have hγ (σ : Real) (hσ : σ ^ 2 = 1) : Qj (γ σ hσ) := by
    apply Continuous.subtype_mk
    dsimp [v]
    fun_prop
  have ju (σ : Real) (hσ : σ ^ 2 = 1) (q : S1) : Saddle.height (γ σ hσ q) = -1 := by
    rw [Saddle.bga]
    change ((q : E2) 1 - 1) / 2 - (σ * Real.sqrt ((1 + (q : E2) 1) / 2)) ^ 2 = -1
    rw [mul_pow, hσ, one_mul, Real.sq_sqrt (hrad q)]
    ring
  let q₀ : S1 := ⟨-EuclideanSpace.single 1 1, by simp⟩
  have hbase (σ : Real) (hσ : σ ^ 2 = 1) : γ σ hσ q₀ = Saddle.bGI := by
    apply Subtype.ext
    ext i
    fin_cases i <;> norm_num [γ, v, q₀, Saddle.bGI] <;> decide
  have hcover : range (γ 1 (by norm_num)) ∪ range (γ (-1) (by norm_num)) =
      {q : S2 | Saddle.height q = -1} := by
    apply Subset.antisymm
    · rintro q (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact ju 1 (by norm_num) u
      · exact ju (-1) (by norm_num) u
    · intro q hq
      change Saddle.height q = -1 at hq
      rw [Saddle.bga] at hq
      have hqn := EuclideanSpace.norm_sq_eq (q : E3)
      rw [norm_eq_of_mem_sphere q] at hqn
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hqn
      let u : E2 := WithLp.toLp 2 ![2 * (q : E3) 1, 2 * (q : E3) 2 + 1]
      have hu : ‖u‖ = 1 := by
        have hn := Saddle.bBd u
        change ‖u‖ ^ 2 = (2 * (q : E3) 1) ^ 2 + (2 * (q : E3) 2 + 1) ^ 2 at hn
        nlinarith [norm_nonneg u]
      let u' : S1 := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
      have zAq : (1 + (u' : E2) 1) / 2 = (q : E3) 0 ^ 2 := by
        change (1 + (2 * (q : E3) 2 + 1)) / 2 = _
        linarith
      have heq (σ : Real) (hσ : σ ^ 2 = 1) (hs : σ * |(q : E3) 0| = (q : E3) 0) :
          γ σ hσ u' = q := by
        apply Subtype.ext
        ext i
        fin_cases i
        · change σ * Real.sqrt ((1 + (u' : E2) 1) / 2) = (q : E3) 0
          rw [zAq, Real.sqrt_sq_eq_abs, hs]
        · change (2 * (q : E3) 1) / 2 = (q : E3) 1
          ring
        · change (2 * (q : E3) 2 + 1 - 1) / 2 = (q : E3) 2
          ring
      by_cases hx : 0 ≤ (q : E3) 0
      · exact Or.inl ⟨u', heq 1 (by norm_num) (by simp [abs_of_nonneg hx])⟩
      · exact Or.inr ⟨u', heq (-1) (by norm_num) (by simp [abs_of_neg (lt_of_not_ge hx)])⟩
  rw [← hcover]
  apply IsPreconnected.union Saddle.bGI
  · exact ⟨q₀, hbase 1 (by norm_num)⟩
  · exact ⟨q₀, hbase (-1) (by norm_num)⟩
  · exact isPreconnected_range (hγ 1 (by norm_num))
  · exact isPreconnected_range (hγ (-1) (by norm_num))
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem f6A (A : E →ᵃ[ℝ] ℝ) {q u v : E}
    (hq : A q = 0) (hu : A u < 0) (hv : 0 < A v) :
    convexHull ℝ (insert q ({u, v} : Set E)) ∩ {x | A x = 0} =
      segment ℝ q (A.aHA u v) := by
  rw [A.rGX hq,
    A.kdt hu hv, convexHull_pair]
theorem nlc (A : E →ᵃ[ℝ] ℝ) {q u v : E}
    (hq : A q = 0) (hu : 0 < A u) (hv : 0 < A v) :
    convexHull ℝ (insert q ({u, v} : Set E)) ∩ {x | A x = 0} = {q} := by
  have hbase : convexHull ℝ ({u, v} : Set E) ∩ {x | A x = 0} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hpos : 0 < A x := convexHull_min
      (by intro y hy; rcases hy with rfl | rfl <;> assumption)
      ((convex_Ioi (0 : ℝ)).affine_preimage A) hx.1
    exact (hx.2 ▸ hpos).false
  rw [A.rGX hq, hbase, insert_empty_eq, convexHull_singleton]
theorem acUL (A : E →ᵃ[ℝ] ℝ) {q u v : E}
    (hq : A q = 0) (hu : A u < 0) (hv : A v < 0) :
    convexHull ℝ (insert q ({u, v} : Set E)) ∩ {x | A x = 0} = {q} := by
  simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using
    (-A).nlc
      (by simpa using hq) (neg_pos.mpr hu) (neg_pos.mpr hv)
theorem nj6
    [DecidableEq E] (A : E →ᵃ[ℝ] ℝ) {t : Finset E} (ht : t.card = 3) {q : E}
    (hqt : q ∈ t) (hq : A q = 0) (hreg : ∀ v ∈ t, v ≠ q → A v ≠ 0) :
    convexHull ℝ (t : Set E) ∩ {x | A x = 0} = {q} ∨
      ∃ he : A.aJR (t.erase q),
        convexHull ℝ (t : Set E) ∩ {x | A x = 0} =
          segment ℝ q (A.bum (t.erase q) he) := by
  classical
  have hc : (t.erase q).card = 2 := by rw [Finset.card_erase_of_mem hqt, ht]
  obtain ⟨u, v, _, huv⟩ := Finset.card_eq_two.mp hc
  have hut : u ∈ t.erase q := by rw [huv]; simp
  have hvt : v ∈ t.erase q := by rw [huv]; simp
  have hu := hreg u (Finset.mem_erase.mp hut).2 (Finset.mem_erase.mp hut).1
  have hv := hreg v (Finset.mem_erase.mp hvt).2 (Finset.mem_erase.mp hvt).1
  have kvj : (t : Set E) = insert q {u, v} := by
    have he : t = insert q {u, v} := by rw [← huv, Finset.insert_erase hqt]
    rw [he, Finset.coe_insert, Finset.coe_pair]
  rcases lt_or_gt_of_ne hu with hu | hu <;> rcases lt_or_gt_of_ne hv with hv | hv
  · exact Or.inl (by rw [kvj]; exact A.acUL hq hu hv)
  · have he : A.aJR (t.erase q) :=
      ⟨u, v, hu, hv, by rw [huv, Finset.coe_pair]⟩
    refine Or.inr ⟨he, ?_⟩
    rw [A.gfd he hu hv (by rw [huv, Finset.coe_pair]), kvj]
    exact A.f6A hq hu hv
  · have heq : (↑(t.erase q) : Set E) = {v, u} := by
      rw [huv, Finset.coe_pair, Set.pair_comm]
    have he : A.aJR (t.erase q) := ⟨v, u, hv, hu, heq⟩
    refine Or.inr ⟨he, ?_⟩
    rw [A.gfd he hv hu heq, kvj, Set.pair_comm u v]
    exact A.f6A hq hv hu
  · exact Or.inl (by rw [kvj]; exact A.nlc hq hu hv)
end AffineMap
end
section
open Set Geometry
namespace Polygon
variable {E F : Type*} [Qe E] [Qk ℝ E]
  [Qe F] [Qk ℝ F] {n : ℕ}
private theorem rKM (P : Polygon E n) (Q : Polygon F n)
    (hP : P.vH) (hQ : Q.vH)
    (v : E → F) (hv : ∀ i, v (P i) = Q i) :
    ∀ s ∈ (P.aSn hP).faces,
      ∃ t ∈ (Q.aSn hQ).faces, v '' (s : Set E) ⊆ (t : Set F) := by
  classical
  intro s hs
  obtain ⟨_, i, hsi⟩ := (P.nlm hP s).mp hs
  refine ⟨Q.aq4 i, Q.nlb hQ i, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have atG : x = P i ∨ x = P (finRotate n i) := by
    simpa only [aq4, Finset.mem_insert, Finset.mem_singleton] using hsi hx
  rcases atG with rfl | rfl
  · rw [hv]
    exact Finset.mem_insert_self _ _
  · rw [hv]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem rKN (P : Polygon E (n + 3)) (Q : Polygon F (n + 3))
    (hP : P.vH) (hQ : Q.vH)
    (amM : Function.Injective P) (aOO : Function.Injective Q) :
    ∃ (f : E → F) (g : F → E)
      (e : (P.aSn hP).space ≃ₜ (Q.aSn hQ).space),
      (P.aSn hP).n9 f ∧
      (Q.aSn hQ).n9 g ∧
      (∀ i, f (P i) = Q i) ∧ (∀ i, g (Q i) = P i) ∧
      (∀ x, (e x : F) = f x) ∧ (∀ y, (e.symm y : E) = g y) := by
  classical
  let v : E → F := fun x => Q (Function.invFun P x)
  let w : F → E := fun y => P (Function.invFun Q y)
  have hv (i) : v (P i) = Q i := congrArg Q (Function.leftInverse_invFun amM i)
  have hw (i) : w (Q i) = P i := congrArg P (Function.leftInverse_invFun aOO i)
  obtain ⟨f, g, e, hf, hg, hfv, hgw, hef, heg⟩ :=
    (P.aSn hP).gWJ (Q.aSn hQ)
      (P.bew hP) v w
      (rKM P Q hP hQ v hv)
      (rKM Q P hQ hP w hw)
      (by
        intro x hx
        rw [P.i4G hP] at hx
        obtain ⟨i, rfl⟩ := hx
        rw [hv, hw])
      (by
        intro y hy
        rw [Q.i4G hQ] at hy
        obtain ⟨i, rfl⟩ := hy
        rw [hw, hv])
  refine ⟨f, g, e, hf, hg, ?_, ?_, hef, heg⟩
  · intro i
    exact (hfv (by rw [P.i4G]; exact mem_range_self i)).trans (hv i)
  · intro i
    exact (hgw (by rw [Q.i4G]; exact mem_range_self i)).trans (hw i)
theorem acUT (P : Polygon E (n + 3)) (Q : Polygon F (n + 3))
    (hP : P.vH) (hQ : Q.vH)
    (amM : Function.Injective P) (aOO : Function.Injective Q) :
    Nonempty (P.boundary ℝ ≃ₜ Q.boundary ℝ) := by
  obtain ⟨_, _, e, _⟩ := P.rKN Q hP hQ amM aOO
  exact ⟨((Homeomorph.setCongr (P.a69 hP).symm).trans e).trans
    (Homeomorph.setCongr (Q.a69 hQ))⟩
end Polygon
end
section
open Set
private theorem rKB :
    AffineIndependent ℝ ![((1 : ℝ), (0 : ℝ)), (0, 0), (0, 1)] := by
  let S : AffineSubspace ℝ (ℝ × ℝ) :=
    (affineSpan ℝ {(1 : ℝ)}).comap
      (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).toAffineMap
  apply affineIndependent_of_ne_of_mem_of_notMem_of_mem (s := S)
  · norm_num
  · simp [S]
  · simp [S]
  · simp [S]
theorem AffineIndependent.acUD {a b c : ℝ × ℝ}
    (h : AffineIndependent ℝ ![a, b, c]) :
    ∃ e : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ), e a = (1, 0) ∧ e b = (0, 0) ∧ e c = (0, 1) := by
  let B : Qt (Fin 3) ℝ (ℝ × ℝ) := ⟨![a, b, c], h,
    h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  let C : Qt (Fin 3) ℝ (ℝ × ℝ) :=
    ⟨![(1, 0), (0, 0), (0, 1)], rKB,
      rKB.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by simp [Module.finrank_prod])⟩
  obtain ⟨e, he⟩ := B.nlh C 1
  exact ⟨e.toContinuousAffineEquiv, he 0, he 1, he 2⟩
namespace Polygon
theorem acUE {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) :
    ∃ (i : Fin (n + 3)) (e : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ))
      (L : (ℝ × ℝ) →ₗ[ℝ] ℝ),
      e (P ((finRotate (n + 3)).symm i)) = (1, 0) ∧
      e (P i) = (0, 0) ∧ e (P (finRotate (n + 3) i)) = (0, 1) ∧
      (∀ j, L (e (P j)) ≤ 0) ∧ 0 < L (-1, -1) := by
  obtain ⟨H, i, _, hmax, hind⟩ := P.rKC hP hinj
  obtain ⟨e, aeH, hcenter, hnext⟩ := hind.acUD
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ := H.comp e.symm.toAffineEquiv.linear.toLinearMap
  have hL : ∀ x, L (e x) = H x - H (P i) := by
    intro x
    have hx : e.symm.toAffineEquiv.linear (e x) = x - P i := by
      have he := e.symm.toAffineEquiv.toAffineMap.linearMap_vsub (e x) (e (P i))
      change e.symm.toAffineEquiv.linear (e x - e (P i)) =
        e.symm (e x) - e.symm (e (P i)) at he
      simp only [e.symm_apply_apply] at he
      simpa only [hcenter, show (0, 0) = (0 : ℝ × ℝ) from rfl,
        sub_zero] using he
    change H (e.symm.toAffineEquiv.linear (e x)) = _
    rw [hx, map_sub]
  have hpne : (finRotate (n + 3)).symm i ≠ i := by
    intro heq
    have h := aeH
    rw [heq, hcenter] at h
    norm_num at h
  have hnne : finRotate (n + 3) i ≠ i := by
    intro heq
    have h := hnext
    rw [heq, hcenter] at h
    norm_num at h
  have hp : L (1, 0) < 0 := by
    rw [← aeH, hL]
    exact sub_neg.mpr (hmax _ hpne)
  have hn : L (0, 1) < 0 := by
    rw [← hnext, hL]
    exact sub_neg.mpr (hmax _ hnne)
  refine ⟨i, e, L, aeH, hcenter, hnext, ?_, ?_⟩
  · intro j
    rw [hL]
    by_cases hji : j = i
    · simp only [hji, sub_self, le_refl]
    · exact (sub_neg.mpr (hmax j hji)).le
  · have heq : ((-1 : ℝ), (-1 : ℝ)) = -((1, 0) + (0, 1) : ℝ × ℝ) := by
      ext <;> norm_num
    rw [heq, map_neg, map_add]
    linarith
end Polygon
end
section
open Set
namespace Polygon
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
theorem dKD (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    {q : E} (hq : q ∉ range P) {i j : Fin (n + 3)}
    (hi : q ∈ P.edgeSet ℝ i) (hj : q ∈ P.edgeSet ℝ j) : i = j := by
  classical
  by_contra hij
  by_cases hnext : j = finRotate (n + 3) i
  · subst j
    have heq : q = P (finRotate (n + 3) i) := by
      have : q ∈ P.edgeSet ℝ i ∩ P.edgeSet ℝ (finRotate (n + 3) i) := ⟨hi, hj⟩
      rwa [P.i4F hP hinj i] at this
    exact hq ⟨_, heq.symm⟩
  · have hsubset : (P.aq4 i : Set E) ∩ P.aq4 j ⊆ {P i} := by
      intro x hx
      simp only [aq4, Finset.coe_pair, mem_inter_iff, mem_insert_iff,
        mem_singleton_iff] at hx
      rcases hx.1 with rfl | rfl
      · exact mem_singleton _
      · rcases hx.2 with hj | hj
        · exact (hnext (hinj hj).symm).elim
        · exact (hij ((finRotate (n + 3)).injective (hinj hj))).elim
    have heq : q = P i := by
      have h := (convexHull_mono hsubset) (hP i j ⟨hi, hj⟩)
      simpa only [convexHull_singleton, mem_singleton_iff] using h
    exact hq ⟨i, heq.symm⟩
theorem rKr (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (hnv : P.cjG) (i : Fin (n + 3)) :
    ∃ q ∈ P.edgeSet ℝ i,
      (∀ j, q.1 ≠ (P j).1) ∧ ∀ j, j ≠ i → q ∉ P.edgeSet ℝ j := by
  have hlt : min (P i).1 (P (finRotate (n + 3) i)).1 <
      max (P i).1 (P (finRotate (n + 3) i)).1 := min_lt_max.mpr (hnv i)
  obtain ⟨x, hx, hreg⟩ := ((Ioo_infinite hlt).sdiff
    (finite_range (fun j => (P j).1))).nonempty
  let q : ℝ × ℝ := (x, bbn.height (P i) (P (finRotate (n + 3) i)) x)
  have hq : q ∈ P.edgeSet ℝ i := by
    rw [edgeSet, affineSegment_eq_segment, bbn.ccR (hnv i)]
    exact ⟨⟨hx.1.le, hx.2.le⟩, rfl⟩
  have l7 (j) : q.1 ≠ (P j).1 := fun h => hreg ⟨j, h.symm⟩
  refine ⟨q, hq, l7, ?_⟩
  intro j hji hj
  have hqv : q ∉ range P := by
    rintro ⟨k, hk⟩
    exact l7 k (congrArg Prod.fst hk).symm
  exact hji (P.dKD hP hinj hqv hj hq)
end Polygon
end
section
namespace bbn
theorem acUy {a b : ℝ × ℝ} (hab : a.1 ≠ b.1) (x : ℝ) :
    height b a x = height a b x := by
  simp only [height, AffineMap.lineMap_apply_module', smul_eq_mul]
  field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hab.symm]
  ring
theorem rKy (a b q : ℝ × ℝ) :
    b8l b a q = -b8l a b q := by
  by_cases hab : a.1 = b.1
  · simp [b8l, hab]
  · unfold b8l ekw
    rw [acUy hab]
    ring
end bbn
theorem Polygon.acUz {m n : ℕ}
    (u : Fin (m + 1) → ℝ × ℝ) (v : Fin (n + 1) → ℝ × ℝ) (q : ℝ × ℝ) :
    (Polygon.mk (Fin.append u v)).aV3 q =
      (Polygon.mk (Fin.snoc u (v 0))).aV3 q +
        (Polygon.mk (Fin.snoc v (u 0))).aV3 q := by
  apply Fin.acNA (fun a b => bbn.b8l a b q)
  rw [bbn.rKy (u 0) (v 0), add_neg_cancel]
end
section
open Set
namespace Polygon
def cdG (n : ℕ) : Polygon (ℝ × ℝ) (n + 3) :=
  ⟨Fin.snoc (fun i : Fin (n + 2) => ((i : ℝ), 0)) (0, 1)⟩
theorem kvt (n : ℕ) (i : Fin (n + 2)) :
    cdG n i.castSucc = ((i : ℝ), 0) := by
  simp [cdG]
theorem nln (n : ℕ) :
    cdG n (Fin.last (n + 2)) = (0, 1) := by
  simp [cdG]
theorem rIU (n : ℕ) :
    Function.Injective (cdG n) := by
  change Function.Injective (Fin.snoc (fun i : Fin (n + 2) => ((i : ℝ), (0 : ℝ))) (0, 1))
  apply Fin.snoc_injective_iff.mpr
  constructor
  · intro i j hij
    apply Fin.ext
    have h : (i.val : ℝ) = j.val := congrArg Prod.fst hij
    exact_mod_cast h
  · rintro ⟨i, hi⟩
    have := congrArg Prod.snd hi
    norm_num at this
theorem g0p (n : ℕ) (i : Fin (n + 1)) :
    (cdG n).edgeSet ℝ i.castSucc.castSucc =
      segment ℝ ((i : ℝ), 0) ((i : ℝ) + 1, 0) := by
  have hr : finRotate (n + 3) i.castSucc.castSucc = i.castSucc.succ :=
    finRotate_of_lt (by omega)
  have hi : i.castSucc.succ = i.succ.castSucc := rfl
  simp only [edgeSet, hr, hi, kvt,
    Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, affineSegment_eq_segment]
theorem i4I (n : ℕ) :
    (cdG n).edgeSet ℝ (Fin.last (n + 1)).castSucc =
      segment ℝ ((n : ℝ) + 1, 0) (0, 1) := by
  have hr : finRotate (n + 3) (Fin.last (n + 1)).castSucc = Fin.last (n + 2) := by simp
  simp only [edgeSet, hr, kvt, nln,
    Fin.val_last, Nat.cast_add, Nat.cast_one, affineSegment_eq_segment]
theorem i4H (n : ℕ) :
    (cdG n).edgeSet ℝ (Fin.last (n + 2)) =
      segment ℝ (0, 1) (0, 0) := by
  simpa [cdG] using
    i4J (fun i : Fin (n + 2) => ((i : ℝ), 0)) ((0, 1) : ℝ × ℝ)
private theorem kvv {a b : ℝ} (hab : a ≤ b) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (a, 0) (b, 0)) : x.2 = 0 ∧ a ≤ x.1 ∧ x.1 ≤ b := by
  obtain ⟨hx1, hx2⟩ := Prod.segment_subset (𝕜 := ℝ) (a, 0) (b, 0) hx
  rw [segment_same] at hx2
  rw [segment_eq_Icc hab] at hx1
  exact ⟨hx2, hx1⟩
private theorem rKR {r : ℝ} (hr : 0 ≤ r) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (r, 0) (0, 1)) :
    0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + r * x.2 = r := by
  rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
  change 0 ≤ a * r + b * 0 ∧ 0 ≤ a * 0 + b * 1 ∧
    a * r + b * 0 + r * (a * 0 + b * 1) = r
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith
private theorem rKS {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (0, 1) (0, 0)) : x.1 = 0 := by
  have h := (Prod.segment_subset (𝕜 := ℝ) (0, 1) (0, 0) hx).1
  simpa only [segment_same, mem_singleton_iff] using h
private theorem acVd (i j : ℕ) :
    segment ℝ ((i : ℝ), (0 : ℝ)) ((i : ℝ) + 1, 0) ∩
        segment ℝ ((j : ℝ), 0) ((j : ℝ) + 1, 0) ⊆
      convexHull ℝ (({((i : ℝ), 0), ((i : ℝ) + 1, 0)} : Set (ℝ × ℝ)) ∩
        {((j : ℝ), 0), ((j : ℝ) + 1, 0)}) := by
  wlog hij : i ≤ j generalizing i j
  · simpa only [inter_comm] using this j i (le_of_not_ge hij)
  by_cases heq : i = j
  · subst j
    simp only [inter_self, convexHull_pair]
    exact Subset.rfl
  intro x hx
  obtain ⟨hy, hi, hi'⟩ := kvv (le_add_of_nonneg_right zero_le_one) hx.1
  obtain ⟨_, hj, _⟩ := kvv (le_add_of_nonneg_right zero_le_one) hx.2
  have hn : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
  have hxi : x = ((i : ℝ) + 1, 0) := Prod.ext (by linarith) hy
  have hxj : x = ((j : ℝ), 0) := Prod.ext (by linarith) hy
  exact subset_convexHull ℝ _ ⟨by simp [hxi], by simp [hxj]⟩
private theorem rKT {n : ℕ} (i : Fin (n + 1)) :
    segment ℝ ((i : ℝ), (0 : ℝ)) ((i : ℝ) + 1, 0) ∩
        segment ℝ ((n : ℝ) + 1, 0) (0, 1) ⊆
      convexHull ℝ (({((i : ℝ), 0), ((i : ℝ) + 1, 0)} : Set (ℝ × ℝ)) ∩
        {((n : ℝ) + 1, 0), (0, 1)}) := by
  intro x hx
  obtain ⟨hy, _, hi⟩ := kvv (le_add_of_nonneg_right zero_le_one) hx.1
  obtain ⟨_, _, he⟩ := rKR (r := (n : ℝ) + 1) (by positivity) hx.2
  have hn : (i : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (show i.val + 1 ≤ n + 1 by omega)
  have hxi : x = ((i : ℝ) + 1, 0) := Prod.ext (by rw [hy] at he; nlinarith) hy
  have hxn : x = ((n : ℝ) + 1, 0) := Prod.ext (by rw [hy] at he; nlinarith) hy
  exact subset_convexHull ℝ _ ⟨by simp [hxi], by simp [hxn]⟩
private theorem rKU (i : ℕ) :
    segment ℝ ((i : ℝ), (0 : ℝ)) ((i : ℝ) + 1, 0) ∩ segment ℝ (0, 1) (0, 0) ⊆
      convexHull ℝ (({((i : ℝ), 0), ((i : ℝ) + 1, 0)} : Set (ℝ × ℝ)) ∩ {(0, 1), (0, 0)}) := by
  intro x hx
  obtain ⟨hy, hi, _⟩ := kvv (le_add_of_nonneg_right zero_le_one) hx.1
  have hx0 := rKS hx.2
  have hxi : x = ((i : ℝ), 0) := Prod.ext (by have := Nat.cast_nonneg (α := ℝ) i; linarith) hy
  have hxz : x = (0, 0) := Prod.ext hx0 hy
  exact subset_convexHull ℝ _ ⟨by simp [hxi], by simp [hxz]⟩
private theorem rKV {r : ℝ} (hr : 0 < r) :
    segment ℝ (r, (0 : ℝ)) (0, 1) ∩ segment ℝ (0, 1) (0, 0) ⊆
      convexHull ℝ (({(r, 0), (0, 1)} : Set (ℝ × ℝ)) ∩ {(0, 1), (0, 0)}) := by
  intro x hx
  obtain ⟨_, _, he⟩ := rKR hr.le hx.1
  have hx0 := rKS hx.2
  have hxc : x = (0, 1) := Prod.ext hx0 (by rw [hx0] at he; nlinarith)
  exact subset_convexHull ℝ _ ⟨by simp [hxc], by simp [hxc]⟩
theorem rIT (n : ℕ) :
    (cdG n).vH := by
  intro i j
  have hbase (i : Fin (n + 1)) :
      ((cdG n).aq4 i.castSucc.castSucc : Set (ℝ × ℝ)) =
        {((i : ℝ), 0), ((i : ℝ) + 1, 0)} := by
    have hr : finRotate (n + 3) i.castSucc.castSucc = i.succ.castSucc :=
      finRotate_of_lt (by omega)
    simp only [aq4, Finset.coe_pair, hr, kvt,
      Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have hslope :
      ((cdG n).aq4 (Fin.last (n + 1)).castSucc : Set (ℝ × ℝ)) =
        {((n : ℝ) + 1, 0), (0, 1)} := by
    have hr : finRotate (n + 3) (Fin.last (n + 1)).castSucc = Fin.last (n + 2) := by simp
    simp [aq4, hr, kvt, nln]
  have hlast :
      ((cdG n).aq4 (Fin.last (n + 2)) : Set (ℝ × ℝ)) =
        {(0, 1), (0, 0)} := by
    simpa [cdG] using
      g0q (fun i : Fin (n + 2) => ((i : ℝ), 0)) ((0, 1) : ℝ × ℝ)
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp only [inter_self, brM, subset_refl]
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        simpa only [i4H, i4I,
          hlast, hslope, inter_comm] using rKV (show 0 < (n : ℝ) + 1 by positivity)
      | cast j =>
        simpa only [i4H, g0p,
          hlast, hbase, inter_comm] using rKU j.val
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simpa only [i4H, i4I,
          hlast, hslope] using rKV (show 0 < (n : ℝ) + 1 by positivity)
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp only [inter_self, brM, subset_refl]
        | cast j =>
          simpa only [i4I, g0p,
            hslope, hbase, inter_comm] using rKT j
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simpa only [i4H, g0p,
          hlast, hbase] using rKU i.val
      | cast j =>
        induction j using Fin.lastCases with
        | last =>
          simpa only [i4I, g0p,
            hslope, hbase] using rKT i
        | cast j =>
          simpa only [g0p, hbase] using acVd i.val j.val
end Polygon
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem nla (A : E →ᵃ[ℝ] ℝ) {s : Set E}
    (hreg : ∀ u ∈ s, A u ≠ 0) {x : E} (hx : x ∈ convexHull ℝ s) (hAx : A x = 0) :
    ∃ u ∈ s, ∃ v ∈ s, A u < 0 ∧ 0 < A v := by
  have hneg : ∃ u ∈ s, A u < 0 := by
    by_contra hn
    have hpos : ∀ u ∈ s, 0 < A u := fun u hu =>
      lt_of_le_of_ne (le_of_not_gt (fun h => hn ⟨u, hu, h⟩)) (hreg u hu).symm
    have hh : 0 < A x := convexHull_min hpos ((convex_Ioi (0 : ℝ)).affine_preimage A) hx
    exact (hAx ▸ hh).false
  have hpos : ∃ v ∈ s, 0 < A v := by
    by_contra hp
    have hneg : ∀ u ∈ s, A u < 0 := fun u hu =>
      lt_of_le_of_ne (le_of_not_gt (fun h => hp ⟨u, hu, h⟩)) (hreg u hu)
    have hh : A x < 0 := convexHull_min hneg ((convex_Iio (0 : ℝ)).affine_preimage A) hx
    exact (hAx ▸ hh).false
  obtain ⟨u, hu, hAu⟩ := hneg
  obtain ⟨v, hv, hAv⟩ := hpos
  exact ⟨u, hu, v, hv, hAu, hAv⟩
theorem kds (A : E →ᵃ[ℝ] ℝ) {u w v : E}
    (hu : A u < 0) (hw : A w < 0) (hv : 0 < A v) :
    convexHull ℝ (insert v ({u, w} : Set E)) ∩ {x | A x = 0} =
      segment ℝ (A.aHA u v) (A.aHA w v) := by
  classical
  have hs : ∀ z ∈ ({u, w} : Finset E), A z < 0 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hu
    · exact Finset.mem_singleton.mp hz ▸ hw
  simpa only [Finset.coe_pair, Set.image_pair, convexHull_pair] using
    A.acUa {u, w} hs hv
private theorem rKl (A : E →ᵃ[ℝ] ℝ) {u w v : E}
    (huw : u ≠ w) (hu : A u < 0) (hw : A w < 0) (hv : 0 < A v)
    {t : Finset E} (ht : (t : Set E) = insert v {u, w}) :
    ∃ (e f : Finset E) (he : A.aJR e) (hf : A.aJR f),
      e ⊆ t ∧ f ⊆ t ∧ e ≠ f ∧
        convexHull ℝ (t : Set E) ∩ {x | A x = 0} =
          segment ℝ (A.bum e he) (A.bum f hf) := by
  classical
  have he : A.aJR {u, v} := ⟨u, v, hu, hv, Finset.coe_pair⟩
  have hf : A.aJR {w, v} := ⟨w, v, hw, hv, Finset.coe_pair⟩
  refine ⟨{u, v}, {w, v}, he, hf, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change z ∈ (t : Set E)
    rw [ht]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp
    · exact Finset.mem_singleton.mp hz ▸ mem_insert v {u, w}
  · intro z hz
    change z ∈ (t : Set E)
    rw [ht]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp
    · exact Finset.mem_singleton.mp hz ▸ mem_insert v {u, w}
  · intro heq
    have b0n : u ∈ ({w, v} : Finset E) := heq ▸ Finset.mem_insert_self u {v}
    rcases Finset.mem_insert.mp b0n with heq | heq
    · exact huw heq
    · have huv : u = v := Finset.mem_singleton.mp heq
      exact (huv ▸ hu).not_gt hv
  · rw [A.gfd he hu hv Finset.coe_pair,
      A.gfd hf hw hv Finset.coe_pair, ht]
    exact A.kds hu hw hv
theorem iOh (A : E →ᵃ[ℝ] ℝ) {t : Finset E}
    (ht : t.card = 3) (hreg : ∀ u ∈ t, A u ≠ 0)
    (sO : (convexHull ℝ (t : Set E) ∩ {x | A x = 0}).Nonempty) :
    ∃ (e f : Finset E) (he : A.aJR e) (hf : A.aJR f),
      e ⊆ t ∧ f ⊆ t ∧ e ≠ f ∧
        convexHull ℝ (t : Set E) ∩ {x | A x = 0} =
          segment ℝ (A.bum e he) (A.bum f hf) := by
  classical
  obtain ⟨x, hx, hAx⟩ := sO
  obtain ⟨u, hut, v, hvt, hu, hv⟩ := A.nla hreg hx hAx
  have huv : u ≠ v := fun h => (h ▸ hu).not_gt hv
  have hpair : ({u, v} : Finset E) ⊆ t :=
    Finset.insert_subset_iff.mpr ⟨hut, Finset.singleton_subset_iff.mpr hvt⟩
  have hd : (t \ {u, v}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hpair, ht, Finset.card_pair huv]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd
  have hwt : w ∈ t \ {u, v} := hw ▸ Finset.mem_singleton_self w
  have htw : t = insert w {u, v} := by
    rw [← Finset.union_sdiff_of_subset hpair, hw, Finset.union_singleton]
  have huw : u ≠ w := fun h => (Finset.mem_sdiff.mp hwt).2
    (h ▸ Finset.mem_insert_self u {v})
  have hvw : v ≠ w := fun h => (Finset.mem_sdiff.mp hwt).2
    (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  rcases lt_or_gt_of_ne (hreg w (Finset.mem_sdiff.mp hwt).1) with dbE | ar3
  · apply rKl A huw hu dbE hv
    rw [htw, Finset.coe_insert, Finset.coe_pair]
    ext z
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  · have htn : (t : Set E) = insert u {v, w} := by
      rw [htw, Finset.coe_insert, Finset.coe_pair]
      ext z
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    obtain ⟨e, f, he, hf, het, hft, hef, sO⟩ := rKl (-A)
      hvw (neg_neg_of_pos hv) (neg_neg_of_pos ar3) (neg_pos.mpr hu) htn
    have heA := (A.rKm e).mp he
    have hfA := (A.rKm f).mp hf
    refine ⟨e, f, heA, hfA, het, hft, hef, ?_⟩
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero,
      A.rKn heA he, A.rKn hfA hf] using sO
end AffineMap
end
section
open Set
namespace Geometry.SimplicialComplex
theorem acWX {N : ℕ}
    {S U : Set (Qa ℝ (Fin N))} (hS : Qg S)
    (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ K : Geometry.SimplicialComplex ℝ (Qa ℝ (Fin N)),
      K.faces.Finite ∧ S ⊆ interior K.space ∧ K.space ⊆ U := by
  by_cases hne : S.Nonempty
  · obtain ⟨ε, hε, hεU⟩ := hS.exists_thickening_subset_open hU hSU
    obtain ⟨K, hKf, hSK, hKε⟩ :=
      PoincareMT.Proofs.M02.Topology.abtC hS ε hε
    refine ⟨K, hKf, hSK, fun x hx => hεU ?_⟩
    exact (Metric.mem_thickening_iff_infDist_lt hne).mpr (hKε x hx)
  · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨⊥, Set.finite_empty, ?_, ?_⟩ <;> simp [hS0, space_bot]
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace OpenPartialHomeomorph
theorem nlN
    {X Y : Type*} [Qb X] [Qb Y]
    (e : Qc X Y) {s : Set X} (hsub : s ⊆ e.source)
    (hs : IsSimplyConnected s) : IsSimplyConnected (e '' s) := by
  let : SimplyConnectedSpace s := hs
  exact (e.homeomorphOfImageSubsetSource hsub rfl).symm.toHomotopyEquiv.simplyConnectedSpace
theorem rLH
    {X Y : Type*} [Qb X] [Qb Y]
    (e : Qc X Y) {s : Set X} (hsub : s ⊆ e.source)
    {x : X} (hx : x ∈ e.source) :
    e '' (s \ {x}) = (e '' s) \ {e x} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
    intro heq
    exact hz.2 (e.injOn (hsub hz.1) hx heq)
  · rintro ⟨⟨z, hz, rfl⟩, hne⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    intro hzx
    exact hne (congrArg e hzx)
end OpenPartialHomeomorph
theorem rLI
    {E : Type*} [Qe E] [Qk ℝ E]
    [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E)
    (c : E) {r : ℝ} (hr : 0 < r) : IsSimplyConnected (ball c r \ {c}) := by
  let e : Qc E E := OpenPartialHomeomorph.univBall c r
  have hes : e.source = univ := OpenPartialHomeomorph.univBall_source c r
  have het : e.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
  have he0 : e 0 = c := OpenPartialHomeomorph.univBall_apply_zero c r
  have himage : e '' ({0}ᶜ : Set E) = ball c r \ {c} := by
    rw [show ({0}ᶜ : Set E) = univ \ {0} by
      ext x
      exact ⟨fun hx => ⟨mem_univ x, hx⟩, And.right⟩]
    rw [e.rLH (hes.symm.subset) (by rw [hes]; trivial)]
    rw [← hes, e.image_source_eq_target, het, he0]
  rw [← himage]
  exact e.nlN
    (fun _ _ => hes.symm ▸ mem_univ _) (acXb hdim)
end
section
open Set
open scoped Pointwise Topology
namespace Geometry.SimplicialComplex
section Algebraic
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [DecidableEq E]
def ags (K : SimplicialComplex 𝕜 E) (s : Finset E) : SimplicialComplex 𝕜 E where
  faces := {t | t ∈ K.faces ∧ s ∪ t ∈ K.faces}
  indep ht := K.indep ht.1
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨K.nonempty_of_mem_faces ht.1, ?_⟩
    intro u hut hu
    exact ⟨K.down_closed ht.1 hut hu,
      K.down_closed ht.2 (Finset.union_subset_union Subset.rfl hut)
        (Finset.union_nonempty.mpr (Or.inr hu))⟩
  inter_subset_convexHull ht hu := K.inter_subset_convexHull ht.1 hu.1
theorem geg (K : SimplicialComplex 𝕜 E) (s : Finset E) :
    K.ags s ≤ K := fun _ ht => ht.1
theorem rFg (K : SimplicialComplex 𝕜 E) : Antitone K.ags := by
  intro s t hst r hr
  refine ⟨hr.1, K.down_closed hr.2 (Finset.union_subset_union hst Finset.Subset.rfl) ?_⟩
  exact Finset.union_nonempty.mpr (Or.inr (K.nonempty_of_mem_faces hr.1))
theorem gZf {K : SimplicialComplex 𝕜 E}
    (hK : K.faces.Finite) (s : Finset E) : (K.ags s).faces.Finite :=
  hK.subset (K.geg s)
end Algebraic
variable {E : Type*} [Qe E] [Qk ℝ E] [DecidableEq E]
theorem gWB (K : SimplicialComplex ℝ E) (s : Finset E)
    {p : E} (hp : p ∈ convexHull ℝ (s : Set E)) : StarConvex ℝ p (K.ags s).space := by
  intro x hx a b ha hb hab
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
  have hst : s ∪ t ∈ (K.ags s).faces :=
    ⟨ht.2, by simpa only [← Finset.union_assoc, Finset.union_self] using ht.2⟩
  apply convexHull_subset_space hst
  exact (convex_convexHull ℝ _)
    (convexHull_mono (by simp only [Finset.coe_union]; exact subset_union_left) hp)
    (convexHull_mono (by simp only [Finset.coe_union]; exact subset_union_right) hxt) ha hb hab
end Geometry.SimplicialComplex
namespace Submodule
end Submodule
end
section
open Set
namespace Geometry.SimplicialComplex
variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]
omit [IsStrictOrderedRing 𝕜] in
theorem c4R (R L M : SimplicialComplex 𝕜 E)
    (hLR : L ≤ R) (hMR : M ≤ R) : (L ⊓ M).space = L.space ∩ M.space := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact ⟨mem_space_iff.mpr ⟨s, hs.1, hxs⟩, mem_space_iff.mpr ⟨s, hs.2, hxs⟩⟩
  · rintro x ⟨hxL, hxM⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxL
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxM
    have hxi : x ∈ convexHull 𝕜 ((s ∩ t : Finset E) : Set E) := by
      simpa only [Finset.coe_inter] using R.inter_subset_convexHull (hLR hs) (hMR ht) ⟨hxs, hxt⟩
    have hne : (s ∩ t).Nonempty := by
      exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxi⟩)
    exact mem_space_iff.mpr ⟨s ∩ t,
      ⟨L.down_closed hs Finset.inter_subset_left hne,
        M.down_closed ht Finset.inter_subset_right hne⟩, hxi⟩
theorem abBb (R L M C D : SimplicialComplex 𝕜 E)
    (hLR : L ≤ R) (hMR : M ≤ R) (hLC : L ≤ C) (hMD : M ≤ D)
    (hinter : C.space ∩ D.space ⊆ L.space ∩ M.space)
    {s t : Finset E} (hs : s ∈ C.faces) (ht : t ∈ D.faces) :
    convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆
      convexHull 𝕜 ((s : Set E) ∩ t) := by
  apply C.kjR D (L ⊓ M)
    (le_trans inf_le_left hLC) (le_trans inf_le_right hMD) ?_ hs ht
  rw [R.c4R L M hLR hMR]
  exact hinter
end Geometry.SimplicialComplex
end
section
open Set NormedSpace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qe E] [Qk ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E}
omit [Qk ℝ E] in
private theorem rL9 (s : Finset E) :
    (s : Set E) ⊆ insert (0 : E) (s.erase 0 : Set E) := by
  intro x hx
  by_cases h : x = 0
  · exact Or.inl h
  · exact Or.inr (Finset.mem_erase.mpr ⟨h, hx⟩)
private theorem acYB
    (hlin : ∀ s ∈ K.faces, Qi ℝ ((↑) : s → E))
    {s : Finset E} (hs : s.erase 0 = ∅ ∨ s.erase 0 ∈ K.faces) :
    AffineIndependent ℝ ((↑) : s → E) := by
  rcases hs with he | n8
  · apply (affineIndependent_of_subsingleton ℝ ((↑) : ↥({(0 : E)} : Set E) → E)).mono
    intro x hx
    change x = 0
    by_contra hx0
    have hmem : x ∈ s.erase 0 := Finset.mem_erase.mpr ⟨hx0, hx⟩
    exact Finset.notMem_empty x (he ▸ hmem)
  · exact (hlin _ n8).acYo.mono (rL9 s)
private theorem rMa
    (hlin : ∀ s ∈ K.faces, Qi ℝ ((↑) : s → E))
    {s : Finset E} (hs : s.erase 0 = ∅ ∨ s.erase 0 ∈ K.faces)
    (hzero : (0 : E) ∈ convexHull ℝ (s : Set E)) : (0 : E) ∈ s := by
  by_contra hs0
  rw [Finset.erase_eq_of_notMem hs0] at hs
  rcases hs with he | n8
  · simp [he] at hzero
  · exact (hlin _ n8).b8f hzero
private theorem rMb {s : Finset E}
    (hs : s.erase 0 = ∅ ∨ s.erase 0 ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hx0 : x ≠ 0) :
    s.erase 0 ∈ K.faces ∧
      ∃ y ∈ convexHull ℝ (s.erase 0 : Set E), ∃ r ∈ Ioc (0 : ℝ) 1, x = r • y := by
  obtain ⟨y, hy, r, hr, he⟩ := kt5
    (convexHull_mono (rL9 s) hx) hx0
  have hsK : s.erase 0 ∈ K.faces := hs.resolve_left (fun hempty => by simp [hempty] at hy)
  exact ⟨hsK, y, hy, r, hr, he⟩
private theorem acYC
    (hlin : ∀ s ∈ K.faces, Qi ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    {s t : Finset E} (hs : s.erase 0 = ∅ ∨ s.erase 0 ∈ K.faces)
    (ht : t.erase 0 = ∅ ∨ t.erase 0 ∈ K.faces) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ t) := by
  rintro x ⟨hxs, hxt⟩
  by_cases hx0 : x = 0
  · subst x
    exact subset_convexHull ℝ _ ⟨rMa hlin hs hxs, rMa hlin ht hxt⟩
  obtain ⟨hsK, y, hy, a, ha, hxa⟩ := rMb hs hxs hx0
  obtain ⟨htK, z, hz, b, hb, hxb⟩ := rMb ht hxt hx0
  have hyx : NormedSpace.normalize y = NormedSpace.normalize x := by
    rw [hxa, normalize_smul_of_pos ha.1]
  have hzx : NormedSpace.normalize z = NormedSpace.normalize x := by
    rw [hxb, normalize_smul_of_pos hb.1]
  have hyz := hinj (convexHull_subset_space hsK hy) (convexHull_subset_space htK hz)
    (hyx.trans hzx.symm)
  have i4U := K.inter_subset_convexHull hsK htK ⟨hy, hyz ▸ hz⟩
  have hsubset : (s.erase 0 : Set E) ∩ (t.erase 0 : Set E) ⊆ (s : Set E) ∩ t :=
    fun _ hv => ⟨Finset.erase_subset _ _ hv.1, Finset.erase_subset _ _ hv.2⟩
  have bOe : y ∈ convexHull ℝ ((s : Set E) ∩ t) := convexHull_mono hsubset i4U
  by_cases hs0 : (0 : E) ∈ s
  · by_cases ht0 : (0 : E) ∈ t
    · rw [hxa]
      exact (convex_convexHull ℝ ((s : Set E) ∩ t)).smul_mem_of_zero_mem
        (subset_convexHull ℝ _ ⟨hs0, ht0⟩) bOe ⟨ha.1.le, ha.2⟩
    · have hxt' : x ∈ convexHull ℝ (t.erase 0 : Set E) := by
        simpa only [Finset.erase_eq_of_notMem ht0] using hxt
      have hxy := hinj (convexHull_subset_space htK hxt')
        (convexHull_subset_space hsK hy) hyx.symm
      simpa only [hxy] using bOe
  · have hxs' : x ∈ convexHull ℝ (s.erase 0 : Set E) := by
      simpa only [Finset.erase_eq_of_notMem hs0] using hxs
    have hxy := hinj (convexHull_subset_space hsK hxs')
      (convexHull_subset_space hsK hy) hyx.symm
    simpa only [hxy] using bOe
def aNl (K : SimplicialComplex ℝ E)
    (hlin : ∀ s ∈ K.faces, Qi ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) : SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ (s.erase 0 = ∅ ∨ s.erase 0 ∈ K.faces)}
  indep hs := acYB hlin hs.2
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    refine ⟨ht, ?_⟩
    by_cases he : t.erase 0 = ∅
    · exact Or.inl he
    · right
      rcases hs.2 with hs' | hs'
      · have hsub := Finset.erase_subset_erase (0 : E) hts
        rw [hs'] at hsub
        exact (he (Finset.subset_empty.mp hsub)).elim
      · exact K.down_closed hs' (Finset.erase_subset_erase _ hts)
          (Finset.nonempty_iff_ne_empty.mpr he)
  inter_subset_convexHull hs ht := acYC hlin hinj hs.2 ht.2
theorem dJm
    (hlin : ∀ s ∈ K.faces, Qi ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) :
    (0 : E) ∈ (K.aNl hlin hinj).vertices :=
  ⟨Finset.singleton_nonempty _, Or.inl (by simp)⟩
theorem dhh
    (hlin : ∀ s ∈ K.faces, Qi ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) : K ≤ K.aNl hlin hinj := by
  intro s hs
  have hs0 : (0 : E) ∉ s := fun h =>
    (hlin s hs).b8f (subset_convexHull ℝ _ h)
  exact ⟨K.nonempty_of_mem_faces hs, Or.inr (by rwa [Finset.erase_eq_of_notMem hs0])⟩
theorem kuT
    (hlin : ∀ s ∈ K.faces, Qi ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) :
    (K.aNl hlin hinj).link 0 = K := by
  ext s
  constructor
  · intro hs
    have hbase := hs.1.2
    rw [Finset.erase_eq_of_notMem hs.2.1] at hbase
    exact hbase.resolve_left hs.1.1.ne_empty
  · intro hs
    have hs0 : (0 : E) ∉ s := fun h =>
      (hlin s hs).b8f (subset_convexHull ℝ _ h)
    exact ⟨dhh hlin hinj hs, hs0, Finset.insert_nonempty _ _,
      Or.inr (by rwa [Finset.erase_insert hs0])⟩
theorem rJk
    (hlin : ∀ s ∈ K.faces, Qi ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) :
    (K.aNl hlin hinj).jZ 0 = K.aNl hlin hinj := by
  ext s
  refine ⟨fun hs => hs.1, fun hs => ⟨hs, Finset.insert_nonempty _ _, ?_⟩⟩
  simpa only [Finset.erase_insert_eq_erase] using hs.2
end Geometry.SimplicialComplex
end
section
open Set
variable (ι : Type*) [Fintype ι]
def diz (η : ℝ) : Set (ι → ℝ) :=
  {q | (∀ i, η ≤ q i) ∧ ∑ i, q i = 1}
theorem acXp (η : ℝ) : IsClosed (diz ι η) := by
  have he : diz ι η =
      (⋂ i, {q : ι → ℝ | η ≤ q i}) ∩ {q | ∑ i, q i = 1} := by
    ext q
    simp [diz]
  rw [he]
  exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
    (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
variable [Nonempty ι]
namespace ContinuousMap
end ContinuousMap
end
section
open Set Metric
namespace Homeomorph
variable {E : Type*} [Qe E] [Qk ℝ E]
  [FiniteDimensional ℝ E]
theorem acW0 (p : E ≃ₜ ball (0 : E) 2)
    {D : ℝ} (yJ : ∀ x, ‖(p x : E) - NormedSpace.aU7 x‖ ≤
      D * (2 - ‖NormedSpace.aU7 x‖)) :
    ∃ F : E ≃ₜ E,
      (∀ x, F (NormedSpace.aU7 x) = (p x : E)) ∧
      ∀ y ∉ ball (0 : E) 2, F y = y := by
  let e := (cdI : E ≃ₜ ball (0 : E) 2).symm.trans p
  have hbound (y : ball (0 : E) 2) :
      ‖(e y : E) - y‖ ≤ D * max (2 - ‖(y : E)‖) 0 := by
    have he : NormedSpace.aU7 (cdI.symm y) = (y : E) :=
      congrArg Subtype.val ((cdI : E ≃ₜ ball (0 : E) 2).apply_symm_apply y)
    have hy : 0 < 2 - ‖(y : E)‖ := sub_pos.mpr (mem_ball_zero_iff.mp y.property)
    change ‖(p (cdI.symm y) : E) - y‖ ≤ _
    simpa only [he, max_eq_left hy.le] using yJ (cdI.symm y)
  have hcompact : Qg (closure (ball (0 : E) 2)) :=
    (isCompact_closedBall (0 : E) 2).of_isClosed_subset
      isClosed_closure closure_ball_subset_closedBall
  obtain ⟨F, hF, hfix⟩ := e.acIQ isOpen_ball hcompact
    (b := fun y => D * max (2 - ‖y‖) 0) (by fun_prop) (by
      intro y hy
      have hn : 2 ≤ ‖y‖ := by simpa only [mem_compl_iff, mem_ball_zero_iff, not_lt] using hy
      dsimp only
      rw [max_eq_right (by linarith), mul_zero]) hbound
  refine ⟨F, fun x => ?_, hfix⟩
  have h := hF (cdI x)
  simpa only [rLE, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, e] using h
theorem abRU (p : E ≃ₜ ball (0 : E) 2)
    {D : ℝ} (yJ : ∀ x, ‖(p x : E) - NormedSpace.aU7 x‖ ≤
      D * (2 - ‖NormedSpace.aU7 x‖))
    (g : E ≃ₜ E) {C : ℝ} (hC : ∀ x, ‖g x - x‖ ≤ C) :
    ∃ H : E ≃ₜ E,
      (∀ x, H (p x) = (p (g x) : E)) ∧ ∀ y ∉ ball (0 : E) 2, H y = y := by
  obtain ⟨F, hF, hfix⟩ := p.acW0 yJ
  let G := g.nlM hC
  let H := (F.symm.trans G).trans F
  refine ⟨H, ?_, ?_⟩
  · intro x
    have hFi : F.symm (p x) = NormedSpace.aU7 x := by
      apply F.injective
      rw [F.apply_symm_apply, hF]
    change F (G (F.symm (p x))) = (p (g x) : E)
    rw [hFi]
    have hG : G (NormedSpace.aU7 x) = NormedSpace.aU7 (g x) := by
      have h := g.acW1 hC (cdI x).property
      change G (NormedSpace.aU7 x) =
        (cdI (g (cdI.symm (cdI x))) : E) at h
      simpa only [Homeomorph.symm_apply_apply, rLE] using h
    rw [hG, hF]
  · intro y hy
    have hFi : F.symm y = y := by
      apply F.injective
      rw [F.apply_symm_apply, hfix y hy]
    change F (G (F.symm y)) = y
    rw [hFi, g.acW2 hC hy, hfix y hy]
end Homeomorph
end
section
open Set
namespace PoincareMT.aY
theorem qLZ
    {E X : Type*} [Qb E] [T2Space E]
    [Qb X] [T2Space X] {A : Set E} (hA : Qg A)
    (c : E × ℝ → X)
    (hc : Qh c (A ×ˢ Icc (-1 : ℝ) 1))
    (hi : InjOn c (A ×ˢ Icc (-1 : ℝ) 1))
    {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1)
    (ho : IsOpen (c '' (A ×ˢ Ioo a b))) :
    let K := c '' (A ×ˢ Icc a b)
    Qg K ∧ interior K = c '' (A ×ˢ Ioo a b) ∧
      closure (interior K) = K ∧
      frontier K = c '' (A ×ˢ {a}) ∪ c '' (A ×ˢ {b}) := by
  let K := c '' (A ×ˢ Icc a b)
  let O := c '' (A ×ˢ Ioo a b)
  have hsub : A ×ˢ Icc a b ⊆ A ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono subset_rfl (Icc_subset_Icc ha.le hb.le)
  have hK : Qg K := (hA.prod isCompact_Icc).image_of_continuousOn (hc.mono hsub)
  have qM8 : closure (A ×ˢ Ioo a b) = A ×ˢ Icc a b := by
    rw [closure_prod_eq,hA.isClosed.closure_eq,closure_Ioo hab.ne]
  have hclosure : closure O = K := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)) hK.isClosed
    · change c '' (A ×ˢ Icc a b) ⊆ closure (c '' (A ×ˢ Ioo a b))
      rw [←qM8]
      apply ContinuousOn.image_closure
      rw [qM8]
      exact hc.mono hsub
  have hleft (x : E) (hx : x ∈ A) : c (x,a) ∉ interior K := by
    have hout : MapsTo c (A ×ˢ Ioo (-1) a) Kᶜ := by
      rintro z hz ⟨w,hw,heq⟩
      have hzw := hi (hsub hw)
        ⟨hz.1,hz.2.1.le,(hz.2.2.le.trans hab.le).trans hb.le⟩ heq
      have he := congrArg Prod.snd hzw
      linarith [hw.2.1,hz.2.2]
    have hcl : closure (A ×ˢ Ioo (-1) a) = A ×ˢ Icc (-1) a := by
      rw [closure_prod_eq,hA.isClosed.closure_eq,closure_Ioo ha.ne]
    have hcont : Qh c (closure (A ×ˢ Ioo (-1) a)) := by
      rw [hcl]
      exact hc.mono (prod_mono subset_rfl (Icc_subset_Icc le_rfl (hab.le.trans hb.le)))
    have hm := hout.closure_of_continuousOn hcont
      (hcl.symm.subset (show (x,a) ∈ A ×ˢ Icc (-1) a from ⟨hx,ha.le,le_rfl⟩))
    simpa only [closure_compl,mem_compl_iff] using hm
  have hright (x : E) (hx : x ∈ A) : c (x,b) ∉ interior K := by
    have hout : MapsTo c (A ×ˢ Ioo b 1) Kᶜ := by
      rintro z hz ⟨w,hw,heq⟩
      have hzw := hi (hsub hw)
        ⟨hz.1,ha.le.trans (hab.le.trans hz.2.1.le),hz.2.2.le⟩ heq
      have he := congrArg Prod.snd hzw
      linarith [hw.2.2,hz.2.1]
    have hcl : closure (A ×ˢ Ioo b 1) = A ×ˢ Icc b 1 := by
      rw [closure_prod_eq,hA.isClosed.closure_eq,closure_Ioo hb.ne]
    have hcont : Qh c (closure (A ×ˢ Ioo b 1)) := by
      rw [hcl]
      exact hc.mono (prod_mono subset_rfl (Icc_subset_Icc (ha.le.trans hab.le) le_rfl))
    have hm := hout.closure_of_continuousOn hcont
      (hcl.symm.subset (show (x,b) ∈ A ×ˢ Icc b 1 from ⟨hx,le_rfl,hb.le⟩))
    simpa only [closure_compl,mem_compl_iff] using hm
  have hint : interior K = O := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := interior_subset hx
      refine ⟨z,⟨hz.1,?_,?_⟩,rfl⟩
      · apply lt_of_le_of_ne hz.2.1
        intro heq
        exact hleft z.1 hz.1 (heq ▸ hx)
      · apply lt_of_le_of_ne hz.2.2
        intro heq
        exact hright z.1 hz.1 (heq ▸ hx)
    · exact interior_maximal (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)) ho
  refine ⟨hK,hint,by rw [hint,hclosure],?_⟩
  rw [hK.isClosed.frontier_eq,hint]
  ext x
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,hnot⟩
    have he : z.2 = a ∨ z.2 = b := by
      by_cases he : z.2 = a
      · exact Or.inl he
      · right
        by_contra he'
        exact hnot ⟨z,⟨hz.1,lt_of_le_of_ne hz.2.1 (Ne.symm he),
          lt_of_le_of_ne hz.2.2 he'⟩,rfl⟩
    exact he.elim (fun h => Or.inl ⟨z,⟨hz.1,h⟩,rfl⟩)
      (fun h => Or.inr ⟨z,⟨hz.1,h⟩,rfl⟩)
  · rintro (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
    · have he : z.2 = a := hz.2
      refine ⟨⟨z,⟨hz.1,by rw [he]; exact ⟨le_rfl,hab.le⟩⟩,rfl⟩,?_⟩
      rw [←hint]
      simpa only [←he] using hleft z.1 hz.1
    · have he : z.2 = b := hz.2
      refine ⟨⟨z,⟨hz.1,by rw [he]; exact ⟨hab.le,le_rfl⟩⟩,rfl⟩,?_⟩
      rw [←hint]
      simpa only [←he] using hright z.1 hz.1
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem qL4
    {E X : Type*} [Qb E] [Qb X] [T2Space X]
    {A : Set E} (hA : Qg A) (c : E × ℝ → X)
    (hc : Qh c (A ×ˢ Icc (-1 : ℝ) 1))
    (hi : InjOn c (A ×ˢ Icc (-1 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) (hεle : ε ≤ 1) :
    ∃ W : (A × unitInterval) ≃ₜ (c '' (A ×ˢ Icc (-ε) ε)),
      ∀ z, (W z : X) = c (z.1, (2 * (z.2 : ℝ) - 1) * ε) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have ht (z : A × unitInterval) : (2 * (z.2 : ℝ) - 1) * ε ∈ Icc (-ε) ε := by
    constructor <;> nlinarith [z.2.property.1, z.2.property.2]
  have kL (z : A × unitInterval) :
      ((z.1 : E), (2 * (z.2 : ℝ) - 1) * ε) ∈ A ×ˢ Icc (-1 : ℝ) 1 := by
    exact ⟨z.1.property, ⟨by linarith [(ht z).1], by linarith [(ht z).2]⟩⟩
  let f : A × unitInterval → c '' (A ×ˢ Icc (-ε) ε) := fun z =>
    ⟨c (z.1, (2 * (z.2 : ℝ) - 1) * ε),
      ⟨((z.1 : E), (2 * (z.2 : ℝ) - 1) * ε), ⟨z.1.property, ht z⟩, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro z w h
      have heq := hi (kL z) (kL w) (congrArg Subtype.val h)
      apply Prod.ext
      · exact Subtype.ext (congrArg Prod.fst heq)
      · apply Subtype.ext
        have hh := congrArg Prod.snd heq
        dsimp at hh
        nlinarith
    · rintro ⟨x, ⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
      have hpos : 0 < 2 * ε := by positivity
      let u : unitInterval := ⟨(t + ε) / (2 * ε),
        div_nonneg (by linarith [ht.1]) hpos.le,
        (div_le_iff₀ hpos).mpr (by linarith [ht.2])⟩
      refine ⟨(⟨a, ha⟩, u), Subtype.ext ?_⟩
      change c (a, (2 * ((t + ε) / (2 * ε)) - 1) * ε) = c (a, t)
      congr 1
      ext
      · rfl
      · field_simp; ring
  have hfc : Qj f := by
    apply Continuous.subtype_mk
    exact hc.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
          continuous_const).mul continuous_const)) kL
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) hfc, fun _ => rfl⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aamc
    {E X : Type*} [Qb E] [T2Space E]
    [Qb X] [T2Space X]
    {A : Set E} {R : Set X} {c : E × ℝ → X}
    (hA : Qg A) (hR : Qg R) (l7 : closure (interior R) = R)
    (hc : Topology.IsEmbedding
      (fun z : (A ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) => c z))
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hδ : δ ≤ 1)
    (lU : MapsTo c (A ×ˢ Icc (-δ) δ) (interior R))
    (hopen : IsOpen (c '' (A ×ˢ Ioo (-ε) ε))) :
    closure (interior (R \ c '' (A ×ˢ Ioo (-ε) ε))) =
      R \ c '' (A ×ˢ Ioo (-ε) ε) := by
  have a1J : ε ≤ 1 := hεδ.le.trans hδ
  have hcont : Qh c (A ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr hc.continuous
  have hinj : InjOn c (A ×ˢ Icc (-1 : ℝ) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hc.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have kL {z : E × ℝ} (hz : z ∈ A ×ˢ Icc (-δ) δ) :
      z ∈ A ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have aG1 {z : E × ℝ} (hz : z ∈ A ×ˢ Icc (-ε) ε) :
      z ∈ A ×ˢ Icc (-δ) δ :=
    ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hclosure := hcont.eBr hA hε a1J
  have cU6 : closure (c '' (A ×ˢ Ioo (-ε) ε)) ⊆ interior R := by
    rw [hclosure]
    rintro _ ⟨z, hz, rfl⟩
    exact lU (aG1 hz)
  obtain ⟨hQ, hint, _, adq, _⟩ := eBq hR hopen cU6
  rw [hclosure] at hint adq
  have hclosed : IsClosed (c '' (A ×ˢ Icc (-ε) ε)) := by
    rw [← hclosure]
    exact isClosed_closure
  have ayC {a b : ℝ} (ha : -δ ≤ a) (hb : b ≤ δ) (hab : a < b)
      (hout : b ≤ -ε ∨ ε ≤ a) :
      c '' (A ×ˢ Icc a b) ⊆ closure (interior (R \ c '' (A ×ˢ Ioo (-ε) ε))) := by
    have qMi : closure (A ×ˢ Ioo a b) = A ×ˢ Icc a b := by
      rw [closure_prod_eq, hA.isClosed.closure_eq, closure_Ioo hab.ne]
    have qMj {z : E × ℝ} (hz : z ∈ A ×ˢ Icc a b) :
        z ∈ A ×ˢ Icc (-δ) δ :=
      ⟨hz.1, ha.trans hz.2.1, hz.2.2.trans hb⟩
    have hcab : Qh c (closure (A ×ˢ Ioo a b)) := by
      rw [qMi]
      exact hcont.mono fun _ hz => kL (qMj hz)
    have hsubset : c '' (A ×ˢ Ioo a b) ⊆ interior (R \ c '' (A ×ˢ Ioo (-ε) ε)) := by
      rw [hint]
      rintro _ ⟨z, hz, rfl⟩
      have hzδ := qMj (show z ∈ A ×ˢ Icc a b from ⟨hz.1, hz.2.1.le, hz.2.2.le⟩)
      refine ⟨lU hzδ, ?_⟩
      rintro ⟨w, hw, hwz⟩
      have ht := congrArg Prod.snd (hinj (kL (aG1 hw)) (kL hzδ) hwz)
      rcases hout with hout | hout
      · linarith [hw.2.1, hz.2.2]
      · linarith [hw.2.2, hz.2.1]
    have hdense := hcab.image_closure.trans (closure_mono hsubset)
    rwa [qMi] at hdense
  have rP : c '' (A ×ˢ {-ε}) ∪ c '' (A ×ˢ {ε}) ⊆
      closure (interior (R \ c '' (A ×ˢ Ioo (-ε) ε))) := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · apply ayC (a := -δ) (b := -ε) le_rfl (by linarith) (by linarith) (Or.inl le_rfl)
      exact ⟨z, ⟨hz.1, by rw [show z.2 = -ε from hz.2]; constructor <;> linarith⟩, rfl⟩
    · apply ayC (a := ε) (b := δ) (by linarith) le_rfl hεδ (Or.inr le_rfl)
      exact ⟨z, ⟨hz.1, by rw [show z.2 = ε from hz.2]; constructor <;> linarith⟩, rfl⟩
  apply Subset.antisymm
  · exact closure_minimal interior_subset hQ.isClosed
  · intro x hx
    by_cases hxC : x ∈ c '' (A ×ˢ Icc (-ε) ε)
    · apply rP
      rw [← hc.iL3 hA hε a1J hopen]
      exact adq.subset ⟨hxC, hx⟩
    · have an3 : x ∈ closure (interior R) := l7.symm.subset hx.1
      have heq : (c '' (A ×ˢ Icc (-ε) ε))ᶜ ∩ interior R =
          interior (R \ c '' (A ×ˢ Ioo (-ε) ε)) := by
        rw [hint]
        ext y
        exact and_comm
      rw [← heq]
      exact hclosed.isOpen_compl.inter_closure ⟨hxC, an3⟩
end PoincareMT.aY
end
section
open Set
namespace Polygon
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {m n : ℕ}
theorem aapk
    (u : Fin (m + 2) → E) (v : Fin (n + 2) → E)
    (huv : u (Fin.last (m + 1)) = v 0)
    (hvu : v (Fin.last (n + 1)) = u 0)
    (hu : ∀ i j : Fin (m + 1),
      segment ℝ (u i.castSucc) (u i.succ) ∩ segment ℝ (u j.castSucc) (u j.succ) ⊆
        convexHull ℝ (({u i.castSucc, u i.succ} : Set E) ∩ {u j.castSucc, u j.succ}))
    (hv : ∀ i j : Fin (n + 1),
      segment ℝ (v i.castSucc) (v i.succ) ∩ segment ℝ (v j.castSucc) (v j.succ) ⊆
        convexHull ℝ (({v i.castSucc, v i.succ} : Set E) ∩ {v j.castSucc, v j.succ}))
    (aPp : ∀ (i : Fin (m + 1)) (j : Fin (n + 1)),
      segment ℝ (u i.castSucc) (u i.succ) ∩ segment ℝ (v j.castSucc) (v j.succ) ⊆
        convexHull ℝ (({u i.castSucc, u i.succ} : Set E) ∩ {v j.castSucc, v j.succ})) :
    (bcV u v).vH := by
  classical
  intro i j
  rw [brM, brM]
  induction i using Fin.addCases with
  | left i =>
    rw [iMw u v huv]
    induction j using Fin.addCases with
    | left j =>
      simpa only [iMw u v huv, Finset.coe_pair, convexHull_pair]
        using hu i j
    | right j =>
      simpa only [iMx u v hvu, Finset.coe_pair, convexHull_pair]
        using aPp i j
  | right i =>
    rw [iMx u v hvu]
    induction j using Fin.addCases with
    | left j =>
      simpa only [iMw u v huv, Finset.coe_pair, convexHull_pair,
        inter_comm] using aPp j i
    | right j =>
      simpa only [iMx u v hvu, Finset.coe_pair, convexHull_pair]
        using hv i j
end Polygon
end
section
open Set
namespace Polygon
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem aao6 (a b : E) (hab : a ≠ b) :
    ∃ q : Fin 3 → E, Function.Injective q ∧ q 0 = a ∧ q 2 = b ∧
      auJ q = segment ℝ a b ∧
      ∀ i j : Fin 2,
        segment ℝ (q i.castSucc) (q i.succ) ∩ segment ℝ (q j.castSucc) (q j.succ) ⊆
          convexHull ℝ (({q i.castSucc, q i.succ} : Set E) ∩ {q j.castSucc, q j.succ}) := by
  let m := midpoint ℝ a b
  let q : Fin 3 → E := ![a, m, b]
  have hm : Sbtw ℝ a m b := sbtw_midpoint_of_ne ℝ hab
  have ham : a ≠ m := hm.left_ne
  have hmb : m ≠ b := hm.ne_right
  have hqi : Function.Injective q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [q]
  have o7 : auJ q = segment ℝ a b := by
    calc
      auJ q = segment ℝ a m ∪ segment ℝ m b := by
        ext x
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          fin_cases i
          · exact Or.inl hi
          · exact Or.inr hi
        · rintro (hx | hx)
          · exact mem_iUnion.mpr ⟨0, hx⟩
          · exact mem_iUnion.mpr ⟨1, hx⟩
      _ = segment ℝ a b := hm.wbtw.iMu
  have mD : segment ℝ a m ∩ segment ℝ m b ⊆ {m} := by
    rintro x ⟨hxa, hxb⟩
    exact (hm.wbtw.trans_left_right (mem_segment_iff_wbtw.mp hxa)).swap_left_iff.mp
      (mem_segment_iff_wbtw.mp hxb)
  have aPp : segment ℝ a m ∩ segment ℝ m b ⊆
      convexHull ℝ (({a, m} : Set E) ∩ {m, b}) := by
    intro x hx
    apply subset_convexHull ℝ _
    exact ⟨Or.inr (mD hx), Or.inl (mD hx)⟩
  refine ⟨q, hqi, rfl, rfl, o7, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · simp only [inter_self, convexHull_pair]
    exact subset_rfl
  · exact aPp
  · change segment ℝ m b ∩ segment ℝ a m ⊆
      convexHull ℝ (({m, b} : Set E) ∩ {a, m})
    simpa only [inter_comm] using aPp
  · simp only [inter_self, convexHull_pair]
    exact subset_rfl
end Polygon
end
section
open Set Metric unitInterval
namespace PoincareMT.aY
theorem aaFw
    {X Y : Type*} [Qb X] [Qb Y]
    {A B F : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (H : (Y × Icc (-1 : ℝ) 1) ≃ₜ B)
    (hcover : A ∪ B = F)
    (lW : ∀ z, (H z : X) ∈ A ↔ (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1) :
    let C := (fun z => (H z : X)) '' {z | (z.2 : ℝ) = 0}
    ∃ K : C(I × ↥(F \ C),F),
      (∀ x : ↥(F \ C), (K (0,x) : X) = x) ∧
      (∀ x : ↥(F \ C), (K (1,x) : X) ∈ A) ∧
      ∀ t (x : ↥(F \ C)), (x : X) ∈ A → (K (t,x) : X) = x := by
  classical
  let C := (fun z => (H z : X)) '' {z | (z.2 : ℝ) = 0}
  let Z := F \ C
  let s : Set (I × Z) := {z | z.2.val ∈ A}
  let t : Set (I × Z) := {z | z.2.val ∈ B}
  have hs : IsClosed s := hA.preimage (continuous_subtype_val.comp continuous_snd)
  have ht : IsClosed t := hB.preimage (continuous_subtype_val.comp continuous_snd)
  have hst : s ∪ t = univ := by
    apply eq_univ_of_forall
    intro z
    exact hcover.symm.subset z.2.property.1
  let v : t → Y × Icc (-1 : ℝ) 1 := fun z => H.symm ⟨z.val.2,z.property⟩
  have hv : Qj v := H.symm.continuous.comp
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  have atL (z : t) : (H (v z) : X) = z.val.2 :=
    congrArg Subtype.val (H.apply_symm_apply _)
  let u : t → ℝ := fun z => (v z).2
  have hu : Qj u := continuous_subtype_val.comp hv.snd
  have c0i (z : t) : u z ≠ 0 := by
    intro hz
    exact z.val.2.property.2 ⟨v z,hz,atL z⟩
  let egE : t → ℝ := fun z => u z / |u z|
  have hσ : Qj egE := hu.div hu.abs (fun z => abs_ne_zero.mpr (c0i z))
  have gtm (z : t) : |egE z| = 1 := by
    simp only [egE,abs_div,abs_abs]
    exact div_self (abs_ne_zero.mpr (c0i z))
  have qSK (z : t) : egE z ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp (gtm z).le
  let w : t → ℝ := fun z => (1 - (z.val.1 : ℝ)) * u z + (z.val.1 : ℝ) * egE z
  have hw : Qj w := by
    dsimp only [w]
    exact (continuous_const.sub (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))).mul hu |>.add
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul hσ)
  have gyc (z : t) : w z ∈ Icc (-1 : ℝ) 1 := by
    have hz0 := z.val.1.property.1
    have hz1 := z.val.1.property.2
    have hu0 := (v z).2.property.1
    have hu1 := (v z).2.property.2
    have hs0 := (qSK z).1
    have hs1 := (qSK z).2
    change -1 ≤ (1 - (z.val.1 : ℝ)) * u z + (z.val.1 : ℝ) * egE z ∧
      (1 - (z.val.1 : ℝ)) * u z + (z.val.1 : ℝ) * egE z ≤ 1
    change -1 ≤ u z at hu0
    change u z ≤ 1 at hu1
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hu0),
      mul_nonneg hz0 (sub_nonneg.mpr hs0),
      mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hu1),
      mul_nonneg hz0 (sub_nonneg.mpr hs1)]
  let moved : t → Y × Icc (-1 : ℝ) 1 := fun z => ((v z).1,⟨w z,gyc z⟩)
  have hm : Qj moved := hv.fst.prodMk (hw.subtype_mk _)
  let f : C(s,F) := ⟨fun z => ⟨z.val.2,z.val.2.property.1⟩,by fun_prop⟩
  let g : C(t,F) := ⟨fun z => ⟨H (moved z),hcover.subset (Or.inr (H (moved z)).property)⟩,
    (continuous_subtype_val.comp (H.continuous.comp hm)).subtype_mk _⟩
  have nT (z : t) (hz : z.val.2.val ∈ A) : moved z = v z := by
    have h := (lW (v z)).mp ((atL z).symm ▸ hz)
    have hsign : egE z = u z := by
      rcases h with h | h
      · change u z = -1 at h
        simp [egE,h]
      · change u z = 1 at h
        simp [egE,h]
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change w z = u z
    dsimp only [w]
    rw [hsign]
    ring
  have hagree (z : I × Z) (hzs : z ∈ s) (hzt : z ∈ t) :
      f ⟨z,hzs⟩ = g ⟨z,hzt⟩ := by
    apply Subtype.ext
    change z.2.val = (H (moved ⟨z,hzt⟩) : X)
    rw [nT ⟨z,hzt⟩ hzs]
    exact (atL ⟨z,hzt⟩).symm
  obtain ⟨K,hKs,hKt⟩ := afP.e1k s t hs ht hst f g hagree
  refine ⟨K,?_,?_,?_⟩
  · intro x
    by_cases hx : x.val ∈ A
    · exact congrArg Subtype.val (hKs ⟨(0,x),hx⟩)
    · have hxB : x.val ∈ B := (hcover.symm.subset x.property.1).resolve_left hx
      rw [hKt ⟨(0,x),hxB⟩]
      change (H (moved ⟨(0,x),hxB⟩) : X) = x.val
      have hh : moved ⟨(0,x),hxB⟩ = v ⟨(0,x),hxB⟩ := by
        apply Prod.ext
        · rfl
        apply Subtype.ext
        simp [moved,w,u]
      rw [hh]
      exact atL _
  · intro x
    by_cases hx : x.val ∈ A
    · rw [hKs ⟨(1,x),hx⟩]
      exact hx
    · have hxB : x.val ∈ B := (hcover.symm.subset x.property.1).resolve_left hx
      rw [hKt ⟨(1,x),hxB⟩]
      apply (lW (moved ⟨(1,x),hxB⟩)).mpr
      have habs := gtm ⟨(1,x),hxB⟩
      have hh : (moved ⟨(1,x),hxB⟩).2.val = egE ⟨(1,x),hxB⟩ := by simp [moved,w]
      rw [hh]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with h | h
      · exact Or.inr h
      · exact Or.inl h
  · intro t' x hx
    exact congrArg Subtype.val (hKs ⟨(t',x),hx⟩)
theorem aaFx
    {X Y : Type*} [Qb X] [Qb Y]
    (inc : C(Y,X)) (r : C(X,Y))
    (disk : C(closedBall (0 : Fin 2 → ℝ) 1,X))
    (f g : C(sphere (0 : Fin 2 → ℝ) 1,Y)) (h : f.Homotopic g)
    (lW : ∀ z : sphere (0 : Fin 2 → ℝ) 1,
      disk ⟨z,sphere_subset_closedBall z.property⟩ = inc (f z))
    (hfix : ∀ z, r (inc (g z)) = g z) :
    ∃ F : C(closedBall (0 : Fin 2 → ℝ) 1,Y),
      ∀ z : sphere (0 : Fin 2 → ℝ) 1,
        F ⟨z,sphere_subset_closedBall z.property⟩ = f z := by
  let rim : C(sphere (0 : Fin 2 → ℝ) 1,closedBall (0 : Fin 2 → ℝ) 1) :=
    ⟨fun z => ⟨z,sphere_subset_closedBall z.property⟩,by fun_prop⟩
  let G := r.comp disk
  have heq : (r.comp inc).comp g = g := ContinuousMap.ext hfix
  have hh : f.Homotopic ((r.comp inc).comp f) := by
    have hp := (ContinuousMap.Homotopic.refl (r.comp inc)).comp h
    rw [heq] at hp
    exact h.trans hp.symm
  have heq' : G.comp rim = (r.comp inc).comp f := by
    ext z
    exact congrArg r (lW z)
  have hG : G.Nullhomotopic := by
    let : ContractibleSpace (closedBall (0 : Fin 2 → ℝ) 1) :=
      (convex_closedBall (0 : Fin 2 → ℝ) 1).contractibleSpace
        ⟨0,mem_closedBall_self (by norm_num)⟩
    simpa only [ContinuousMap.comp_id] using (id_nullhomotopic _).comp_right G
  obtain ⟨y,hy⟩ := hG.comp_left rim
  rw [heq'] at hy
  exact (show f.Nullhomotopic from ⟨y,hh.trans hy⟩).egF f
end PoincareMT.aY
end
section
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
theorem aaQv
    {ι : Type*} [Finite ι] (n : ι → ℕ) (P : ∀ i, Polygon V3 (n i + 3)) :
    ∃ v ∈ frontier (closedBall (0 : V3) 1), v ∉ ⋃ i, (P i).boundary ℝ := by
  classical
  let π : V3 →ₗ[ℝ] P2 := (LinearMap.proj 0).prod (LinearMap.proj 1)
  let J := Σ i, Fin (n i + 3)
  let A : J → AffineSubspace ℝ P2 := fun j =>
    affineSpan ℝ (({π (P j.1 j.2), π (P j.1 (finRotate (n j.1 + 3) j.2))} :
      Finset P2) : Set P2)
  have hA (j : J) : A j ≠ ⊤ := by
    have hdim := cUY
      (s := {π (P j.1 j.2), π (P j.1 (finRotate (n j.1 + 3) j.2))})
      (Finset.insert_nonempty _ _) (d := 1) (by
        exact (Finset.card_insert_le _ _).trans (by simp))
    intro heq
    have bsr : Module.finrank ℝ (A j).direction ≤ 1 := hdim
    rw [heq,AffineSubspace.direction_top,finrank_top] at bsr
    norm_num [Module.finrank_prod] at bsr
  obtain ⟨p,hp,hpA⟩ := (AffineSubspace.eg1 A hA).inter_open_nonempty
    (ball (0 : P2) 1) isOpen_ball ⟨0,mem_ball_self zero_lt_one⟩
  have hpn : ‖p‖ < 1 := mem_ball_zero_iff.mp hp
  let v : V3 := ![p.1,p.2,1]
  have hvn : ‖v‖ = 1 := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i
      · exact (norm_fst_le p).trans hpn.le
      · exact (norm_snd_le p).trans hpn.le
      · norm_num [v]
    · simpa [v] using (norm_le_pi_norm v (2 : Fin 3))
  refine ⟨v,?_,?_⟩
  · rw [frontier_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact mem_sphere_zero_iff_norm.mpr hvn
  · intro hv
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    have hπ : π v ∈ affineSegment ℝ (π (P i j))
        (π (P i (finRotate (n i + 3) j))) := by
      exact (affineSegment_image π.toAffineMap _ _).subset (mem_image_of_mem π hj)
    apply hpA
    refine mem_iUnion.mpr ⟨⟨i,j⟩,?_⟩
    have heq : π v = p := by ext <;> simp [π,v]
    rw [←heq]
    simpa only [A,Finset.coe_pair] using affineSegment_subset_affineSpan ℝ _ _ hπ
end PoincareMT.aY
end
section
open Set
namespace Poincare.Topology
theorem ab99
    {Z X Y : Type*} [Qb Z] [Qb X] [Qb Y]
    (i : C(Z, X)) (f : C(X, Y)) (x : Z)
    (hsur : Function.Surjective (FundamentalGroup.map i x))
    (aNB : ∀ gamma : Qo Z x,
      FundamentalGroup.map (f.comp i) x gamma = 1 → FundamentalGroup.map i x gamma = 1) :
    Function.Injective (FundamentalGroup.map f (i x)) := by
  apply (injective_iff_map_eq_one (FundamentalGroup.map f (i x))).mpr
  intro alpha aal
  obtain ⟨gamma, rfl⟩ := hsur alpha
  apply aNB gamma
  simpa only [FundamentalGroup.map_comp, MonoidHom.comp_apply] using aal
theorem rtL
    {X Y : Type*} [Qb X] [Qb Y]
    (f : C(X, Y)) {x y : X} (p : Path x y)
    (hy : Function.Injective (FundamentalGroup.map f y)) :
    Function.Injective (FundamentalGroup.map f x) := by
  apply (injective_iff_map_eq_one (FundamentalGroup.map f x)).mpr
  intro gamma kN
  let c := Path.Homotopic.Quotient.mk p
  let eta : Qo X y := c.symm.trans (gamma.trans c)
  have hmap : FundamentalGroup.map f y eta = 1 := by
    change Path.Homotopic.Quotient.map gamma f = Path.Homotopic.Quotient.refl (f x) at kN
    change (c.symm.trans (gamma.trans c)).map f = Path.Homotopic.Quotient.refl (f y)
    rw [Path.Homotopic.Quotient.map_trans, Path.Homotopic.Quotient.map_symm,
      Path.Homotopic.Quotient.map_trans, kN,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans]
  have jh := (injective_iff_map_eq_one (FundamentalGroup.map f y)).mp hy eta hmap
  have h := congrArg (fun q : Qo X y => c.trans (q.trans c.symm)) jh
  change c.trans ((c.symm.trans (gamma.trans c)).trans c.symm) =
    c.trans ((Path.Homotopic.Quotient.refl y).trans c.symm) at h
  change (gamma : Path.Homotopic.Quotient x x) = Path.Homotopic.Quotient.refl x
  simpa only [Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.iZ2, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using h
theorem rr3
    {E X Y : Type*} [Qb E] [Zero E]
    [Qb X] [T2Space X] [Qb Y]
    {K : Set E} (hK : Qg K) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X) (hc : Qh c (K ×ˢ Icc (0 : ℝ) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (0 : ℝ) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ico (0 : ℝ) r)))
    (f : C(X, Y))
    (aNB : ∀ (x : ↥((c '' (K ×ˢ ({0} : Set ℝ)))ᶜ))
      (gamma : Qo ↥((c '' (K ×ˢ ({0} : Set ℝ)))ᶜ) x),
      FundamentalGroup.map
        (f.comp (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥((c '' (K ×ˢ ({0} : Set ℝ)))ᶜ), X))) x gamma = 1 →
      FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥((c '' (K ×ˢ ({0} : Set ℝ)))ᶜ), X)) x gamma = 1) :
    ∀ x : X, Function.Injective (FundamentalGroup.map f x) := by
  let U := (c '' (K ×ˢ ({0} : Set ℝ)))ᶜ
  let i : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hoff (x : U) : Function.Injective (FundamentalGroup.map f (x : X)) :=
    ab99 i f x
      (acaa hK hr c hc hi ho x) (aNB x)
  intro x
  by_cases hx : x ∈ c '' (K ×ˢ ({0} : Set ℝ))
  · obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ := hx
    have ht0 : t = 0 := ht
    subst t
    have hmid : (a, r / 2) ∈ K ×ˢ Icc (0 : ℝ) r := ⟨ha, by constructor <;> linarith⟩
    have kO : c (a, r / 2) ∈ U := by
      rintro ⟨z, hz, hzeq⟩
      have hz0 : z.2 = 0 := hz.2
      have hzP : z ∈ K ×ˢ Icc (0 : ℝ) r :=
        ⟨hz.1, by rw [hz0]; exact ⟨le_rfl, hr.le⟩⟩
      have heq := congrArg (fun w : (K ×ˢ Icc (0 : ℝ) r : Set (E × ℝ)) => w.val.2)
        (hi.injective (show c (⟨z, hzP⟩ : (K ×ˢ Icc (0 : ℝ) r : Set (E × ℝ))) =
          c (⟨(a, r / 2), hmid⟩ : (K ×ˢ Icc (0 : ℝ) r : Set (E × ℝ))) from hzeq))
      change z.2 = r / 2 at heq
      linarith
    let p : Path (c (a, 0)) (c (a, r / 2)) := {
      toFun := fun s => c (a, (s : ℝ) * (r / 2))
      continuous_toFun := hc.comp_continuous
        (continuous_const.prodMk (continuous_subtype_val.mul continuous_const)) (by
          intro s
          refine ⟨ha, ?_, ?_⟩
          · exact mul_nonneg s.property.1 (by linarith)
          · nlinarith [s.property.2])
      source' := by simp
      target' := by simp }
    exact rtL f p (hoff ⟨_, kO⟩)
  · exact hoff ⟨x, hx⟩
end Poincare.Topology
end
section
open Set Topology CategoryTheory
namespace PoincareMT.aY.buA
private theorem acG9
    {X Y : Type*} [Qb X] [Qb Y]
    {f g : C(X, Y)} (H : f.Homotopy g) (x : X)
    (hf : Function.Injective (FundamentalGroup.map f x)) :
    Function.Injective (FundamentalGroup.map g x) := by
  let N := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  intro u v huv
  apply hf
  apply (cancel_mono (N.app ⟨x⟩)).mp
  exact (N.naturality u).trans ((congrArg (fun q => N.app ⟨x⟩ ≫ q) huv).trans
    (N.naturality v).symm)
theorem acHa (p : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hp : 0 < p) (hA : A.det ≠ 0)
    (c : Qf p × Qf p) : Qp (cFm p A c) :=
  (acHb p A hp hA).homeomorph_comp (Homeomorph.addLeft c)
theorem acGX (p : ℝ) (hp : 0 < p)
    (f : C(Qf p × Qf p, Qf p × Qf p))
    (hf : Function.Injective (FundamentalGroup.map f 0)) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.det ≠ 0 ∧
      Qp (cFm p A (f 0)) ∧
      Nonempty (f.HomotopyRel (cFm p A (f 0)) {0}) := by
  obtain ⟨A, ⟨H⟩⟩ := acG8 p f
  have hinj := acG9 H.toHomotopy 0 hf
  have hA := acHc p A hp (f 0) hinj
  exact ⟨A, hA, acHa p A hp hA (f 0), ⟨H⟩⟩
end PoincareMT.aY.buA
end
section
open Set
namespace Poincare.Topology
theorem ab8f
    {E X Y : Type*} [Qb E] [Qb X] [T2Space X]
    [Qb Y] [T2Space Y]
    {K : Set E} (hK : Qg K) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X)
    (hc : Qh c (K ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ioo (-r) r)))
    {R : Set X} (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2)
    (q : C(X, Y)) (zW : ∀ z ∈ K ×ˢ Icc (-r) r, q (c z) = q (c (z.1, 0)))
    (theta : Y) (x0 : ↥(R ∩ q ⁻¹' {theta})) :
    let cFf := K ∩ (fun z => q (c (z, 0))) ⁻¹' {theta}
    let S := R ∩ q ⁻¹' {theta}
    Qg cFf ∧ ∃ cS : E × ℝ → S,
      (∀ z ∈ cFf ×ˢ Icc (0 : ℝ) r, (cS z : X) = c z) ∧
      Qh cS (cFf ×ˢ Icc (0 : ℝ) r) ∧
      Topology.IsEmbedding (fun z : (cFf ×ˢ Icc (0 : ℝ) r : Set (E × ℝ)) => cS z) ∧
      IsOpen (cS '' (cFf ×ˢ Ico (0 : ℝ) r)) ∧
      cS '' (cFf ×ˢ ({0} : Set ℝ)) = (Subtype.val : S → X) ⁻¹' frontier R := by
  classical
  intro cFf S
  have kqk (z : E) (hz : z ∈ K) : (z, (0 : ℝ)) ∈ K ×ˢ Icc (-r) r :=
    ⟨hz, by linarith, hr.le⟩
  have hqc : Qj (fun z : K => q (c (z, 0))) :=
    q.continuous.comp (hc.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun z => kqk z z.property))
  have hKt : Qg cFf := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hcompact : Qg {z : K | q (c (z, 0)) = theta} :=
      (isClosed_singleton.preimage hqc).isCompact
    have himage : (Subtype.val : K → E) '' {z : K | q (c (z, 0)) = theta} = cFf := by
      ext z
      simp only [mem_image, mem_ofPred_eq, cFf, mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ ⟨w.property, hw⟩,
        fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩⟩
    rw [← himage]
    exact hcompact.image continuous_subtype_val
  have hsub : cFf ×ˢ Icc (0 : ℝ) r ⊆ K ×ˢ Icc (-r) r := by
    intro z hz
    exact ⟨hz.1.1, by linarith [hz.2.1], hz.2.2⟩
  have hvalid (z : E × ℝ) (hz : z ∈ cFf ×ˢ Icc (0 : ℝ) r) : c z ∈ S := by
    exact ⟨(kH z (hsub hz)).mpr hz.2.1, (zW z (hsub hz)).trans hz.1.2⟩
  let cS : E × ℝ → S := fun z => if h : c z ∈ S then ⟨c z, h⟩ else x0
  have hval (z : E × ℝ) (hz : z ∈ cFf ×ˢ Icc (0 : ℝ) r) : (cS z : X) = c z := by
    simp only [cS, dif_pos (hvalid z hz)]
  have hcont : Qh cS (cFf ×ˢ Icc (0 : ℝ) r) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := (hc.mono hsub).mapsToRestrict hvalid
    convert h using 1
    exact funext (fun z => Subtype.ext (hval z z.property))
  have hemb : Topology.IsEmbedding
      (fun z : (cFf ×ˢ Icc (0 : ℝ) r : Set (E × ℝ)) => cS z) := by
    apply Topology.IsEmbedding.of_comp hcont.domRestrict continuous_subtype_val
    convert hi.comp (Topology.IsEmbedding.inclusion hsub) using 1
    exact funext (fun z => hval z z.property)
  have iSo : cS '' (cFf ×ˢ Ico (0 : ℝ) r) =
      (Subtype.val : S → X) ⁻¹' (c '' (K ×ˢ Ioo (-r) r)) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change (cS z : X) ∈ c '' (K ×ˢ Ioo (-r) r)
      rw [hval z ⟨hz.1, hz.2.1, hz.2.2.le⟩]
      exact ⟨z, ⟨hz.1.1, by linarith [hz.2.1], hz.2.2⟩, rfl⟩
    · rintro ⟨z, hz, hzx⟩
      have aP5 : z ∈ K ×ˢ Icc (-r) r := ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
      have hzpos : 0 ≤ z.2 := (kH z aP5).mp (hzx.symm ▸ x.property.1)
      have e4I : q (c (z.1, 0)) = theta := by
        rw [← zW z aP5, hzx]
        exact x.property.2
      have hzt : z ∈ cFf ×ˢ Ico (0 : ℝ) r := ⟨⟨hz.1, e4I⟩, hzpos, hz.2.2⟩
      exact ⟨z, hzt, Subtype.ext ((hval z ⟨hzt.1, hzt.2.1, hzt.2.2.le⟩).trans hzx)⟩
  refine ⟨hKt, cS, hval, hcont, hemb, ?_, ?_⟩
  · rw [iSo]
    exact ho.preimage continuous_subtype_val
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change (cS z : X) ∈ frontier R
      have hzt : z ∈ cFf ×ˢ Icc (0 : ℝ) r :=
        ⟨hz.1, by rw [show z.2 = 0 from hz.2]; exact ⟨le_rfl, hr.le⟩⟩
      rw [hval z hzt, ← hzero]
      exact ⟨z, ⟨hz.1.1, hz.2⟩, rfl⟩
    · intro hx
      obtain ⟨z, hz, hzx⟩ := hzero.symm ▸ hx
      have hz0 : z.2 = 0 := hz.2
      have aP5 : z ∈ K ×ˢ Icc (-r) r := ⟨hz.1, by rw [hz0]; exact ⟨by linarith, hr.le⟩⟩
      have e4I : q (c (z.1, 0)) = theta := by
        rw [← zW z aP5, hzx]
        exact x.property.2
      have hzt : z ∈ cFf ×ˢ Icc (0 : ℝ) r := ⟨⟨hz.1, e4I⟩, by rw [hz0]; exact ⟨le_rfl, hr.le⟩⟩
      exact ⟨z, ⟨hzt.1, hz0⟩, Subtype.ext ((hval z hzt).trans hzx)⟩
end Poincare.Topology
end
section
set_option autoImplicit true
noncomputable section
open scoped unitInterval
namespace IsCoveringMap
theorem ab8W
    {X Y : Type*} [Qb X] [Qb Y]
    [T2Space X] [CompactSpace X] [PathConnectedSpace X]
    {g : C(X, Y)} (hg : Qp g)
    (f : C(I × X, Y)) (hzero : ∀ x, f (0, x) = g x)
    (hone : Qp (fun x => f (1, x))) :
    ∃ H : X ≃ₜ X, ∃ L : (ContinuousMap.id X).Homotopy (H : C(X, X)),
      ∀ t x, g (L (t, x)) = f (t, x) := by
  let lift : C(I × X, X) := hg.liftHomotopy f (ContinuousMap.id X) hzero
  have hlift : ∀ t x, g (lift (t, x)) = f (t, x) :=
    fun t x => congr_fun (hg.liftHomotopy_lifts f (ContinuousMap.id X) hzero) (t, x)
  let last : C(X, X) :=
    ⟨fun x => lift (1, x), lift.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let L : (ContinuousMap.id X).Homotopy last :=
    { lift with
      map_zero_left := hg.liftHomotopy_zero f (ContinuousMap.id X) hzero
      map_one_left := fun _ => rfl }
  have hcomp : IsLocalHomeomorph (g ∘ last) := by
    convert hone.isLocalHomeomorph using 1
    exact funext (hlift 1)
  have hlast : Qp last :=
    isLocalHomeomorph_iff_isCoveringMap.mp
      (hcomp.of_comp hg.isLocalHomeomorph last.continuous)
  exact ⟨hlast.nbu L, L, hlift⟩
theorem ab8X
    {p q : ℝ} (hp : 0 < p) (_hq : 0 < q)
    {g : C(Qf p, Qf q)} (hg : Qp g)
    (f : C(I × Qf p, Qf q))
    (hzero : ∀ x, f (0, x) = g x)
    (hone : Qp (fun x => f (1, x))) :
    ∃ H : Qf p ≃ₜ Qf p,
      ∃ L : (ContinuousMap.id (Qf p)).Homotopy
        (H : C(Qf p, Qf p)),
        ∀ t x, g (L (t, x)) = f (t, x) := by
  let : Fact (0 < p) := ⟨hp⟩
  exact hg.ab8W f hzero hone
end IsCoveringMap
end
end
section
open Set Metric
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem abWJ
    {X Y : Type*} [Qb X] [Qb Y]
    (i : C(Y, X)) (gamma : C(Q, Y))
    (hinj : Function.Injective (FundamentalGroup.map i (gamma ajf)))
    (ambient : C(D, X))
    (fq : ∀ x : Q, ambient ⟨x, sphere_subset_closedBall x.property⟩ = i (gamma x)) :
    ∃ filling : C(D, Y),
      ∀ x : Q, filling ⟨x, sphere_subset_closedBall x.property⟩ = gamma x := by
  let : ContractibleSpace D := (convex_closedBall (0 : V2) 1).contractibleSpace
    ⟨0, mem_closedBall_self (by norm_num)⟩
  let j : C(Q, D) := ⟨fun x => ⟨x, sphere_subset_closedBall x.property⟩, by fun_prop⟩
  let rim : Path (j ajf) (j ajf) := acZ.map j.continuous
  have ate := (SimplyConnectedSpace.paths_homotopic rim
    (Path.refl (j ajf))).map ambient
  have hbase : ambient (j ajf) = i (gamma ajf) := fq ajf
  have aM0 : (rim.map ambient.continuous).cast hbase.symm hbase.symm =
      (acZ.map gamma.continuous).map i.continuous := by
    ext t
    exact fq (acZ t)
  have hrefl : ((Path.refl (j ajf)).map ambient.continuous).cast
      hbase.symm hbase.symm =
      Path.refl (i (gamma ajf)) := by
    ext t
    exact hbase
  have abWK : ((acZ.map gamma.continuous).map i.continuous).Homotopic
      (Path.refl (i (gamma ajf))) := by
    simpa only [aM0, hrefl] using ate.pathCast hbase.symm hbase.symm
  have hmap : FundamentalGroup.map i (gamma ajf)
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous))) = 1 :=
    Path.Homotopic.Quotient.eq.mpr abWK
  have aag : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) = 1 :=
    hinj (hmap.trans (map_one (FundamentalGroup.map i (gamma ajf))).symm)
  exact (dYg gamma
    (Path.Homotopic.Quotient.exact aag)).egF gamma
theorem abWL
    {X : Type*} [Qb X] {N : Set X}
    (gamma : C(Q, N))
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X)) (gamma ajf)))
    (ambient : C(D, X))
    (fq : ∀ x : Q, ambient ⟨x, sphere_subset_closedBall x.property⟩ = (gamma x : X)) :
    ∃ filling : C(D, N),
      ∀ x : Q, filling ⟨x, sphere_subset_closedBall x.property⟩ = gamma x :=
  abWJ
    ⟨Subtype.val, continuous_subtype_val⟩ gamma hinj ambient fq
end PoincareMT.aY.dO
end
section
open Set
namespace FundamentalGroup
variable {X : Type*} [Qb X] {P D : Set X}
theorem abXU (hD : IsClosed D)
    (cW : Disjoint P (frontier D)) :
    IsClopen ((Subtype.val : P → X) ⁻¹' (P \ D)) := by
  have heq : (Subtype.val : P → X) ⁻¹' D =
      (Subtype.val : P → X) ⁻¹' interior D := by
    ext x
    change (x : X) ∈ D ↔ (x : X) ∈ interior D
    constructor
    · intro hx
      apply (mem_interior_iff_notMem_frontier hx).mpr
      exact fun h => disjoint_left.mp cW x.property h
    · exact fun hx => interior_subset hx
  have hclopen : IsClopen ((Subtype.val : P → X) ⁻¹' D) :=
    ⟨hD.preimage continuous_subtype_val, heq ▸ isOpen_interior.preimage continuous_subtype_val⟩
  have hcomp : (Subtype.val : P → X) ⁻¹' (P \ D) =
      ((Subtype.val : P → X) ⁻¹' D)ᶜ := by
    ext x
    exact and_iff_right x.property
  rw [hcomp]
  exact hclopen.compl
theorem m8L
    (hD : IsClosed D) (cW : Disjoint P (frontier D))
    (hinj : ∀ x : P, Function.Injective
      (map (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X)) x))
    (x : ↥(P \ D)) : Function.Injective
      (map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(P \ D), X)) x) := by
  have hsub : P \ D ⊆ P := sdiff_subset
  have hi := m8U hsub
    (abXU hD cW) x
  have heq : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(P \ D), X)) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X)).comp
        (ContinuousMap.inclusion hsub) := rfl
  rw [heq, map_comp]
  exact (hinj (ContinuousMap.inclusion hsub x)).comp hi
end FundamentalGroup
end
section
open Set
namespace FundamentalGroup
variable {X Y : Type*} [Qb X] [Qb Y] {S F : Set X}
theorem abYb (hSF : S ⊆ F)
    (xO : ∀ x ∈ S, connectedComponentIn F x = S) (x : S) :
    Function.Surjective (map (ContinuousMap.inclusion hSF) x) := by
  intro a
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  let f : unitInterval → X := fun t => (p t : X)
  have hf : Qj f := continuous_subtype_val.comp p.continuous
  have hx : (x : X) ∈ range f := ⟨0, congrArg Subtype.val p.source⟩
  have hF : range f ⊆ F := by
    rintro _ ⟨t, rfl⟩
    exact (p t).property
  have hS : range f ⊆ S := by
    rw [← xO x x.property]
    exact (isPreconnected_range hf).subset_connectedComponentIn hx hF
  let q : Path x x :=
    { toFun := fun t => ⟨p t, hS (mem_range_self t)⟩
      continuous_toFun := hf.subtype_mk _
      source' := Subtype.ext (congrArg (fun y : F => (y : X)) p.source)
      target' := Subtype.ext (congrArg (fun y : F => (y : X)) p.target) }
  refine ⟨Path.Homotopic.Quotient.mk q, ?_⟩
  change Path.Homotopic.Quotient.mk (q.map (continuous_inclusion hSF)) =
    Path.Homotopic.Quotient.mk p
  congr 1
theorem abYc (hSF : S ⊆ F)
    (xO : ∀ x ∈ S, connectedComponentIn F x = S)
    (f : C(Y, F)) (fS : C(Y, S))
    (xg : f = (ContinuousMap.inclusion hSF).comp fS) (c : Y)
    (hf : Function.Surjective (map f c)) :
    Function.Surjective (map fS c) := by
  subst f
  intro z
  obtain ⟨a, ha⟩ := hf (map (ContinuousMap.inclusion hSF) (fS c) z)
  refine ⟨a, e4S hSF xO (fS c) ?_⟩
  rw [map_comp, MonoidHom.comp_apply] at ha
  exact ha
theorem abYd (hSF : S ⊆ F)
    (xO : ∀ x ∈ S, connectedComponentIn F x = S)
    (f : C(Y, F)) (fS : C(Y, S))
    (xg : f = (ContinuousMap.inclusion hSF).comp fS) (c : Y)
    (hf : Function.Bijective (map f c)) :
    Function.Bijective (map fS c) := by
  refine ⟨?_, abYc
    hSF xO f fS xg c hf.2⟩
  subst f
  intro a b hab
  apply hf.1
  rw [map_comp, MonoidHom.comp_apply, MonoidHom.comp_apply, hab]
end FundamentalGroup
end
section
open Set AffineSubspace
namespace PoincareMT.aY.eEP
local notation "P2" => (ℝ × ℝ)
theorem dvE (a b : P2) :
    segment ℝ a b ⊆ (affineSpan ℝ ({a, b} : Set P2) : Set P2) := by
  simpa only [convexHull_pair] using convexHull_subset_affineSpan (𝕜 := ℝ) ({a, b} : Set P2)
theorem acub
    {a b c d : P2} (ha : a ∉ affineSpan ℝ ({c, d} : Set P2)) :
    (segment ℝ a b ∩ segment ℝ c d).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have heq := (affineSpan_pair_eq_of_mem_of_mem_of_ne
    (dvE a b hx.1) (dvE a b hy.1) hxy).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne
      (dvE c d hx.2) (dvE c d hy.2) hxy)
  exact ha (heq ▸ left_mem_affineSpan_pair ℝ a b)
theorem acud
    {a b c d x : P2} (hcd : c ≠ d)
    (ha : a ∉ affineSpan ℝ ({c, d} : Set P2))
    (hx : x ∈ affineSpan ℝ ({a, b} : Set P2))
    (hx' : x ∈ affineSpan ℝ ({c, d} : Set P2)) :
    Qi ℝ ![b - a, d - c] := by
  rw [linearIndependent_fin2]
  refine ⟨sub_ne_zero.mpr hcd.symm, ?_⟩
  intro r hr
  change r • (d - c) = b - a at hr
  have hd : d - c ∈ (affineSpan ℝ ({c, d} : Set P2)).direction :=
    vsub_mem_direction (right_mem_affineSpan_pair ℝ c d) (left_mem_affineSpan_pair ℝ c d)
  have hu : b - a ∈ (affineSpan ℝ ({c, d} : Set P2)).direction :=
    hr ▸ (affineSpan ℝ ({c, d} : Set P2)).direction.smul_mem r hd
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  have hm := vadd_mem_of_mem_direction
    ((affineSpan ℝ ({c, d} : Set P2)).direction.neg_mem
      ((affineSpan ℝ ({c, d} : Set P2)).direction.smul_mem t hu)) hx'
  apply ha
  have heq : -(t • (b - a)) + x = a := by
    rw [← ht, AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    abel
  simpa only [vadd_eq_add, heq] using hm
theorem acuc
    {a b c d x : P2}
    (ha : a ∉ affineSpan ℝ ({c, d} : Set P2))
    (hb : b ∉ affineSpan ℝ ({c, d} : Set P2))
    (hc : c ∉ affineSpan ℝ ({a, b} : Set P2))
    (hd : d ∉ affineSpan ℝ ({a, b} : Set P2))
    (hx : x ∈ segment ℝ a b ∩ segment ℝ c d) :
    x ∈ openSegment ℝ a b ∩ openSegment ℝ c d := by
  exact ⟨mem_openSegment_of_ne_left_right
    (fun h => ha (h.symm ▸ dvE c d hx.2))
    (fun h => hb (h.symm ▸ dvE c d hx.2)) hx.1,
    mem_openSegment_of_ne_left_right
      (fun h => hc (h.symm ▸ dvE a b hx.1))
      (fun h => hd (h.symm ▸ dvE a b hx.1)) hx.2⟩
end PoincareMT.aY.eEP
end
section
noncomputable section
open Set Topology
namespace PoincareMT.aY.dO.Annuli.bRq
local notation "I" => Icc (0 : ℝ) 1
theorem acnM
    {X A C D : Type} [Qb X] [T2Space X]
    [Qb C] [CompactSpace C]
    [Qb D] [CompactSpace D]
    {N B : Set X} {a : A × I → X}
    (HN : (C × I) ≃ₜ N) (HB : (D × I) ≃ₜ B)
    (ha : Function.Injective a)
    (hinter : N ∩ B = range a)
    {r : A → C} {q : A → D}
    (fyE : ∀ z t, (HN (r z,t) : X) = a (z,t))
    (fyF : ∀ z t, (HB (q z,t) : X) = a (z,t))
    (fyG : ∀ x t, (HN (x,t) : X) ∈ range a ↔ ∃ z, r z = x)
    (dbr : ∀ y t, (HB (y,t) : X) ∈ range a ↔ ∃ z, q z = y) :
    ∀ (x : C) (y : D) (s t : I),
      (HN (x,s) : X) = HB (y,t) ↔
        (HN (x,⟨0,by norm_num⟩) : X) = HB (y,⟨0,by norm_num⟩) ∧ s = t := by
  intro x y s t
  constructor
  · intro hxy
    have cv9 : (HN (x,s) : X) ∈ range a := by
      apply hinter.subset
      exact ⟨(HN (x,s)).property, hxy ▸ (HB (y,t)).property⟩
    have hbmem : (HB (y,t) : X) ∈ range a := by
      apply hinter.subset
      exact ⟨hxy ▸ (HN (x,s)).property, (HB (y,t)).property⟩
    obtain ⟨zn,hzn⟩ := (fyG x s).mp cv9
    obtain ⟨zb,hzb⟩ := (dbr y t).mp hbmem
    have gcr : (HN (x,s) : X) = a (zn,s) := by
      rw [← hzn]
      exact fyE zn s
    have atC : (HB (y,t) : X) = a (zb,t) := by
      rw [← hzb]
      exact fyF zb t
    have u7 : a (zn,s) = a (zb,t) := gcr.symm.trans (hxy.trans atC)
    have hzt : (zn,s) = (zb,t) := ha u7
    have hz : zn = zb := congrArg Prod.fst hzt
    have acR : (HN (x,⟨0,by norm_num⟩) : X) =
        HB (y,⟨0,by norm_num⟩) := by
      calc
        (HN (x,⟨0,by norm_num⟩) : X) = HN (r zn,⟨0,by norm_num⟩) := by rw [hzn]
        _ = a (zn,⟨0,by norm_num⟩) := fyE zn _
        _ = a (zb,⟨0,by norm_num⟩) := by rw [hz]
        _ = HB (q zb,⟨0,by norm_num⟩) := (fyF zb _).symm
        _ = HB (y,⟨0,by norm_num⟩) := by rw [hzb]
    exact ⟨acR, congrArg Prod.snd hzt⟩
  · rintro ⟨acR,hst⟩
    have cv9 : (HN (x,⟨0,by norm_num⟩) : X) ∈ range a := by
      apply hinter.subset
      exact ⟨(HN (x,⟨0,by norm_num⟩)).property,
        acR ▸ (HB (y,⟨0,by norm_num⟩)).property⟩
    have hbmem : (HB (y,⟨0,by norm_num⟩) : X) ∈ range a := by
      apply hinter.subset
      exact ⟨acR ▸ (HN (x,⟨0,by norm_num⟩)).property,
        (HB (y,⟨0,by norm_num⟩)).property⟩
    obtain ⟨zn,hzn⟩ := (fyG x ⟨0,by norm_num⟩).mp cv9
    obtain ⟨zb,hzb⟩ := (dbr y ⟨0,by norm_num⟩).mp hbmem
    have u7 : a (zn,⟨0,by norm_num⟩) = a (zb,⟨0,by norm_num⟩) := by
      calc
        a (zn,⟨0,by norm_num⟩) = HN (r zn,⟨0,by norm_num⟩) := (fyE zn _).symm
        _ = HN (x,⟨0,by norm_num⟩) := by rw [hzn]
        _ = HB (y,⟨0,by norm_num⟩) := acR
        _ = HB (q zb,⟨0,by norm_num⟩) := by rw [hzb]
        _ = a (zb,⟨0,by norm_num⟩) := fyF zb _
    have hz : zn = zb := congrArg Prod.fst (ha u7)
    calc
      (HN (x,s) : X) = HN (r zn,s) := by rw [hzn]
      _ = a (zn,s) := fyE zn s
      _ = a (zb,s) := by rw [hz]
      _ = a (zb,t) := by rw [hst]
      _ = HB (q zb,t) := (fyF zb t).symm
      _ = HB (y,t) := by rw [hzb]
theorem acnN
    {X A C D : Type} [Qb X] [T2Space X]
    [Qb C] [CompactSpace C]
    [Qb D] [CompactSpace D]
    {N B : Set X} {a : A × I → X}
    (HN : (C × I) ≃ₜ N) (HB : (D × I) ≃ₜ B)
    (ha : Function.Injective a)
    (hinter : N ∩ B = range a)
    {r : A → C} {q : A → D}
    (fyE : ∀ z t, (HN (r z,t) : X) = a (z,t))
    (fyF : ∀ z t, (HB (q z,t) : X) = a (z,t))
    (fyG : ∀ x t, (HN (x,t) : X) ∈ range a ↔ ∃ z, r z = x)
    (dbr : ∀ y t, (HB (y,t) : X) ∈ range a ↔ ∃ z, q z = y) :
    ∃ H : ((range (fun x : C => (HN (x,⟨0,by norm_num⟩) : X)) ∪
        range (fun y : D => (HB (y,⟨0,by norm_num⟩) : X)) : Set X) × I) ≃ₜ
        ((N ∪ B : Set X) : Type),
      (∀ x t, (H (⟨(HN (x,⟨0,by norm_num⟩) : X),
        mem_union_left (range (fun y : D => (HB (y,⟨0,by norm_num⟩) : X)))
          (mem_range_self x)⟩,t) : X) = HN (x,t)) ∧
      ∀ y t, (H (⟨(HB (y,⟨0,by norm_num⟩) : X),
        mem_union_right (range (fun x : C => (HN (x,⟨0,by norm_num⟩) : X)))
          (mem_range_self y)⟩,t) : X) = HB (y,t) := by
  apply acnO HN HB
  exact acnM HN HB ha hinter fyE fyF fyG dbr
end PoincareMT.aY.dO.Annuli.bRq
end
end
section
open Set
namespace PoincareMT.aY.dO.Annuli.bRq
theorem acnZ
    {X C D T : Type*} (b : C → X) (c : D → X)
    (f : C × T → X) (g : D × T → X)
    (H : (range b ∪ range c : Set X) × T → X)
    (hf : ∀ x t, H (⟨b x, Or.inl (mem_range_self x)⟩, t) = f (x, t))
    (hg : ∀ y t, H (⟨c y, Or.inr (mem_range_self y)⟩, t) = g (y, t))
    (t : T) :
    range (fun x => H (x, t)) =
      range (fun x => f (x, t)) ∪ range (fun y => g (y, t)) := by
  ext z
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    rcases hx with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, (hf x t).symm⟩
    · exact Or.inr ⟨y, (hg y t).symm⟩
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨⟨b x, Or.inl (mem_range_self x)⟩, hf x t⟩
    · exact ⟨⟨c y, Or.inr (mem_range_self y)⟩, hg y t⟩
end PoincareMT.aY.dO.Annuli.bRq
end
section
open Set
namespace AddCircle
private theorem rwZ {h t : ℝ}
    (hzero : h = 0 ↔ t = 0) (hnonneg : 0 ≤ h ↔ 0 ≤ t) :
    (0 < h ↔ 0 < t) ∧ (h < 0 ↔ t < 0) := by
  constructor
  · constructor
    · intro hh
      have htn : t ≠ 0 := fun ht => (ne_of_gt hh) (hzero.mpr ht)
      exact lt_of_le_of_ne (hnonneg.mp hh.le) (Ne.symm htn)
    · intro ht
      have hhn : h ≠ 0 := fun hh => (ne_of_gt ht) (hzero.mp hh)
      exact lt_of_le_of_ne (hnonneg.mpr ht.le) (Ne.symm hhn)
  · simpa only [not_le] using not_congr hnonneg
theorem rwX {E : Type*} [Qb E]
    (p : ℝ) [Fact (0 < p)] {B : Set E} {a b eta delta : ℝ}
    (jh : 0 < eta) (hdelta : 0 ≤ delta)
    (ha : 0 < a - 2 * eta) (hab : a + 2 * eta < b - 2 * eta)
    (hb : b + 2 * eta < p)
    {f : E × ℝ → AddCircle p} (hc : ContinuousOn f (B ×ˢ Icc (-delta) delta))
    (hf : MapsTo f (B ×ˢ Icc (-delta) delta)
      (bw6 p (a - eta) (a + eta) ∪
        bw6 p (b - eta) (b + eta)))
    (kH : ∀ z ∈ B ×ˢ Icc (-delta) delta,
      f z ∈ nV p a b ↔ 0 ≤ z.2)
    (cW : ∀ z ∈ B ×ˢ Icc (-delta) delta,
      f z ∈ ({(a : Qf p), (b : Qf p)} : Set (Qf p)) ↔ z.2 = 0) :
    ∃ v : E × ℝ → ℝ, ContinuousOn v (B ×ˢ Icc (-delta) delta) ∧
      (∀ z ∈ B ×ˢ Icc (-delta) delta, (v z : AddCircle p) = f z) ∧
      (∀ z ∈ B ×ˢ Icc (-delta) delta, v z ∈ Ioo (0 : ℝ) p) ∧
      (∀ x ∈ B, f (x, 0) ∈ ({(a : Qf p), (b : Qf p)} : Set (Qf p))) ∧
      ∀ x ∈ B,
        (f (x, 0) = (a : AddCircle p) → ∀ t ∈ Icc (-delta) delta,
          |v (x, t) - a| < eta ∧ (v (x, t) = a ↔ t = 0) ∧
          (a ≤ v (x, t) ↔ 0 ≤ t) ∧ (a < v (x, t) ↔ 0 < t) ∧
          (v (x, t) < a ↔ t < 0)) ∧
        (f (x, 0) = (b : AddCircle p) → ∀ t ∈ Icc (-delta) delta,
          |v (x, t) - b| < eta ∧ (v (x, t) = b ↔ t = 0) ∧
          (v (x, t) ≤ b ↔ 0 ≤ t) ∧ (v (x, t) < b ↔ 0 < t) ∧
          (b < v (x, t) ↔ t < 0)) := by
  have ha0 : 0 < a := by linarith
  have jMP : b < p := by linarith
  have haa : 0 ≤ a - eta := by linarith
  have rw0 : a + eta ≤ b - eta := by linarith
  have hbb : b + eta ≤ p := by linarith
  have haI : a ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith
  have hbI : b ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith
  obtain ⟨v, hvc, hval, p8, ioN, jpc⟩ :=
    aciq p jh.le haa rw0 hbb hc hf
  have aiS := acip p jh hdelta haa rw0 hbb hc hf
  have hzero (x : E) (hx : x ∈ B) :
      f (x, 0) ∈ ({(a : Qf p), (b : Qf p)} : Set (Qf p)) :=
    (cW (x, 0) ⟨hx, neg_nonpos.mpr hdelta, hdelta⟩).mpr rfl
  refine ⟨v, hvc, hval, p8, hzero, ?_⟩
  intro x hx
  constructor
  · intro zW t ht
    have hz : (x, t) ∈ B ×ˢ Icc (-delta) delta := ⟨hx, ht⟩
    have hbounds : v (x, t) ∈ Ioo (a - eta) (a + eta) :=
      (ioN (x, t) hz).mp ((aiS x hx).1 zW ht)
    have hvI : v (x, t) ∈ Ico (0 : ℝ) (0 + p) := by
      simpa only [zero_add] using
        (show v (x, t) ∈ Ico (0 : ℝ) p from
          ⟨(p8 (x, t) hz).1.le, (p8 (x, t) hz).2⟩)
    have heq : v (x, t) = a ↔ t = 0 := by
      constructor
      · intro hv
        apply (cW (x, t) hz).mp
        rw [← hval (x, t) hz, hv]
        exact Or.inl rfl
      · intro ht0
        apply (coe_eq_coe_iff_of_mem_Ico hvI haI).mp
        exact (hval (x, t) hz).trans (by simpa only [ht0] using zW)
    have aaj : a ≤ v (x, t) ↔ 0 ≤ t := by
      have abC : v (x, t) ∈ Icc a b ↔ 0 ≤ t := by
        have h := kH (x, t) hz
        rw [← hval (x, t) hz,
          dve p ha0.le jMP
            ⟨(p8 (x, t) hz).1.le, (p8 (x, t) hz).2⟩] at h
        exact h
      constructor
      · intro hv
        exact abC.mp ⟨hv, by linarith [hbounds.2]⟩
      · intro ht0
        exact (abC.mpr ht0).1
    have ajv : (a < v (x, t) ↔ 0 < t) ∧ (v (x, t) < a ↔ t < 0) := by
      simpa only [sub_pos, sub_neg] using
        rwZ (sub_eq_zero.trans heq) (sub_nonneg.trans aaj)
    exact ⟨abs_lt.mpr ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩,
      heq, aaj, ajv.1, ajv.2⟩
  · intro zW t ht
    have hz : (x, t) ∈ B ×ˢ Icc (-delta) delta := ⟨hx, ht⟩
    have hbounds : v (x, t) ∈ Ioo (b - eta) (b + eta) :=
      (jpc (x, t) hz).mp ((aiS x hx).2 zW ht)
    have hvI : v (x, t) ∈ Ico (0 : ℝ) (0 + p) := by
      simpa only [zero_add] using
        (show v (x, t) ∈ Ico (0 : ℝ) p from
          ⟨(p8 (x, t) hz).1.le, (p8 (x, t) hz).2⟩)
    have heq : v (x, t) = b ↔ t = 0 := by
      constructor
      · intro hv
        apply (cW (x, t) hz).mp
        rw [← hval (x, t) hz, hv]
        exact Or.inr rfl
      · intro ht0
        apply (coe_eq_coe_iff_of_mem_Ico hvI hbI).mp
        exact (hval (x, t) hz).trans (by simpa only [ht0] using zW)
    have aaj : v (x, t) ≤ b ↔ 0 ≤ t := by
      have abC : v (x, t) ∈ Icc a b ↔ 0 ≤ t := by
        have h := kH (x, t) hz
        rw [← hval (x, t) hz,
          dve p ha0.le jMP
            ⟨(p8 (x, t) hz).1.le, (p8 (x, t) hz).2⟩] at h
        exact h
      constructor
      · intro hv
        exact abC.mp ⟨by linarith [hbounds.1], hv⟩
      · intro ht0
        exact (abC.mpr ht0).2
    have hzero' : b - v (x, t) = 0 ↔ t = 0 := by
      rw [sub_eq_zero, eq_comm]
      exact heq
    have ajv : (v (x, t) < b ↔ 0 < t) ∧ (b < v (x, t) ↔ t < 0) := by
      simpa only [sub_pos, sub_neg] using
        rwZ hzero' (sub_nonneg.trans aaj)
    exact ⟨abs_lt.mpr ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩,
      heq, aaj, ajv.1, ajv.2⟩
end AddCircle
end
section
open Set Bundle
namespace amA
theorem ab1z
    {P X ι : Type*} [Qb P] [Qb X]
    [LocallyConnectedSpace P] [SimplyConnectedSpace P]
    [LocallyPathConnectedSpace P] [Nonempty P]
    (q : ι → Qc (P × ℝ) X) (b : P → X) (S : Set X)
    (hzero : ∀ i x, (x, (0 : ℝ)) ∈ (q i).source → q i (x, 0) = b x)
    (hpair : ∀ i z, z ∈ (q i).source → (q i z ∈ S ↔ z.2 = 0))
    (hcover : ∀ x : P, ∃ i, (x, (0 : ℝ)) ∈ (q i).source) :
    ∃ a : ι → P → SignTypeˣ,
      (∀ i, Qh (a i) {x | (x, (0 : ℝ)) ∈ (q i).source}) ∧
      ∀ i j x, (x, (0 : ℝ)) ∈ (q i).source → (x, (0 : ℝ)) ∈ (q j).source →
        bwU ((q i).trans (q j).symm) x
          ((a j x : Qn) * (a i x : Qn)) := by
  classical
  let B (i : ι) : Set P := {x | (x, (0 : ℝ)) ∈ (q i).source}
  have hB (i : ι) : IsOpen (B i) :=
    (q i).open_source.preimage (continuous_id.prodMk continuous_const)
  let t (i j : ι) := (q i).trans (q j).symm
  have ht (i j : ι) : ∀ z ∈ (t i j).source, (t i j z).2 = 0 ↔ z.2 = 0 :=
    acih (q i) (q j) S (hpair i) (hpair j)
  have hbase (i j : ι) (x : P) (hx : x ∈ B i ∩ B j) :
      (x, (0 : ℝ)) ∈ (t i j).source ∧ t i j (x, 0) = (x, 0) :=
    acii (q i) (q j) x hx.1 hx.2
      ((hzero i x hx.1).trans (hzero j x hx.2).symm)
  let c (i j : ι) (x : P) : Qn :=
    if hx : x ∈ B i ∩ B j then
      nbY (t i j) (ht i j) ⟨x, (hbase i j x hx).1⟩
    else 1
  have gYU (i j : ι) (x : P) (hx : x ∈ B i ∩ B j) :
      bwU (t i j) x (c i j x) := by
    dsimp only [c]
    rw [dif_pos hx]
    exact nbZ _ _ _
  have hcne (i j : ι) (x : P) : c i j x ≠ 0 := by
    by_cases hx : x ∈ B i ∩ B j
    · exact (gYU i j x hx).1
    · dsimp only [c]
      rw [dif_neg hx]
      exact one_ne_zero
  have acij (i : ι) (x : P) (hx : x ∈ B i) : c i i x = 1 := by
    apply (gYU i i x ⟨hx, hx⟩).unique
    refine ⟨one_ne_zero, (t i i).source, (t i i).open_source,
      (hbase i i x ⟨hx, hx⟩).1, subset_rfl, ?_⟩
    intro z hz
    change SignType.sign ((q i).symm (q i z)).2 = 1 * SignType.sign z.2
    rw [(q i).left_inv hz.1, one_mul]
  have acik (i j k : ι) (x : P) (hx : x ∈ B i ∩ B j ∩ B k) :
      c j k x * c i j x = c i k x :=
    acil (q i) (q j) (q k) x (hbase i j x hx.1).2
      (gYU i j x hx.1) (gYU j k x ⟨hx.1.2, hx.2⟩)
      (gYU i k x ⟨hx.1.1, hx.2⟩)
  have hcc (i j : ι) : Qh (c i j) (B i ∩ B j) := by
    let f : ↥(B i ∩ B j) → {x : P // (x, (0 : ℝ)) ∈ (t i j).source} :=
      fun x => ⟨x, (hbase i j x x.property).1⟩
    have hf : Qj f := continuous_subtype_val.subtype_mk _
    have h := (acbO
      (t i j) (ht i j)).continuous.comp hf
    rw [continuousOn_iff_continuous_domRestrict]
    convert h using 1
    funext x
    exact dif_pos x.property
  let d (i j : ι) (x : P) : SignTypeˣ := Units.mk0 (c i j x) (hcne i j x)
  have acim (i : ι) (x : P) (hx : x ∈ B i) : d i i x = 1 := by
    apply Units.ext
    exact acij i x hx
  have acin (i j k : ι) (x : P) (hx : x ∈ B i ∩ B j ∩ B k) :
      d j k x * d i j x = d i k x := by
    apply Units.ext
    exact acik i j k x hx
  have hdc (i j : ι) : Qh (d i j) (B i ∩ B j) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Units.continuous_iff.mpr
    exact ⟨(hcc i j).domRestrict, (hcc i j).domRestrict⟩
  choose indexAt hindex using hcover
  let Z : FiberBundleCore ι P SignTypeˣ := {
    baseSet := B
    isOpen_baseSet := hB
    indexAt := indexAt
    mem_baseSet_at := hindex
    coordChange := fun i j x v => d i j x * v
    coordChange_self := fun i x hx v => by rw [acim i x hx, one_mul]
    continuousOn_coordChange := fun i j =>
      ((hdc i j).comp continuous_fst.continuousOn (fun _ h => h.1)).mul
        continuous_snd.continuousOn
    coordChange_comp := fun i j k x hx v => by
      rw [← mul_assoc, acin i j k x hx] }
  have hZ : Qp Z.proj := FiberBundle.isCoveringMap
  let x0 : P := Classical.choice inferInstance
  let z0 : Z.TotalSpace := ⟨x0, (1 : SignTypeˣ)⟩
  obtain ⟨sigma, ⟨_, oO⟩, _⟩ :=
    hZ.existsUnique_continuousMap_lifts (ContinuousMap.id P) x0 z0 rfl
  have hs (x : P) : Z.proj (sigma x) = x := congrFun oO x
  let a (i : ι) (x : P) : SignTypeˣ := (Z.localTriv i (sigma x)).2
  have hac (i : ι) : Qh (a i) (B i) := by
    have hsource : ∀ x ∈ B i, sigma x ∈ (Z.localTriv i).source := by
      intro x hx
      change (sigma x).proj ∈ B i
      have hp : (sigma x).proj = x := hs x
      rwa [hp]
    exact ((Z.localTriv i).continuousOn.comp sigma.continuous.continuousOn hsource).snd
  have ha (i j : ι) (x : P) (hx : x ∈ B i ∩ B j) :
      a j x = d i j x * a i x := by
    have hp : (sigma x).proj = x := hs x
    change Z.coordChange (Z.indexAt (sigma x).proj) j (sigma x).proj (sigma x).snd =
      d i j x * Z.coordChange (Z.indexAt (sigma x).proj) i (sigma x).proj (sigma x).snd
    rw [hp]
    exact (Z.coordChange_comp (Z.indexAt x) i j x
      ⟨⟨Z.mem_baseSet_at x, hx.1⟩, hx.2⟩ (sigma x).snd).symm
  refine ⟨a, hac, ?_⟩
  intro i j x hxi hxj
  have axv : (a j x : Qn) = c i j x * (a i x : Qn) :=
    congrArg (fun v : SignTypeˣ => (v : Qn)) (ha i j x ⟨hxi, hxj⟩)
  have hsq : (a i x : Qn) * (a i x : Qn) = 1 :=
    mul_inv_cancel₀ (Units.ne_zero (a i x))
  rw [axv, mul_assoc, hsq, mul_one]
  exact gYU i j x ⟨hxi, hxj⟩
end amA
end
section
open Set
namespace PoincareMT.aY
variable {X : Type*} [Qb X]
private theorem acgI {A B C D : Type*}
    [Qb A] [Qb B] [Qb C] [Qb D]
    (f : C(A, B)) (g : C(B, D)) (r : C(A, C)) (i : C(C, D))
    (hcomm : g.comp f = i.comp r) (x : A)
    (hr : Function.Injective (FundamentalGroup.map r x))
    (hi : Function.Injective (FundamentalGroup.map i (r x))) :
    Function.Injective (FundamentalGroup.map f x) := by
  intro a b hab
  apply hr
  apply hi
  have h := congrArg (FundamentalGroup.map g (f x)) hab
  rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply] at h
  have h' := Eq.mp (congrArg (fun k : C(A, D) =>
    FundamentalGroup.map k x a = FundamentalGroup.map k x b) hcomm) h
  simpa only [FundamentalGroup.map_comp_apply] using h'
theorem rwg (D : C(unitInterval × X, X))
    (hzero : ∀ x, D (0, x) = x) {S : Set X}
    (hS : ∀ t, MapsTo (fun x => D (t, x)) S S) (x : S) :
    Function.Injective (FundamentalGroup.map
      (⟨fun y : S => ⟨D (1, y), hS 1 y.property⟩,
        (D.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩ :
          C(S, S)) x) := by
  let g : C(S, S) := ⟨fun y => ⟨D (1, y), hS 1 y.property⟩,
    (D.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let H : (ContinuousMap.id S).HomotopyRel g ∅ := {
    toFun := fun z => ⟨D (z.1, z.2), hS z.1 z.2.property⟩
    continuous_toFun := (D.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (hzero x)
    map_one_left := fun _ => rfl
    prop' := by simp }
  exact (H.eji x).1
namespace dvf
variable {R : Set X} (C : dvf R)
theorem acgJ (x : C.overlap) :
    Function.Injective (FundamentalGroup.map
      (⟨fun y : C.overlap => ⟨C.motion (1, y), C.gc4 y.property⟩,
        (C.motion.continuous.comp
          (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩ :
            C(C.overlap, frontier R)) x) := by
  let r : C(C.overlap, frontier R) :=
    ⟨fun y => ⟨C.motion (1, y), C.gc4 y.property⟩,
      (C.motion.continuous.comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  have hinj := rwg C.motion C.gXV C.iZ4 x
  intro a b hab
  apply hinj
  have h := congrArg (FundamentalGroup.map (ContinuousMap.inclusion C.frontier_subset) (r x)) hab
  rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply] at h
  exact h
theorem rwd {T U : Set X}
    (hU : U = T ∪ C.overlap) (hST : frontier R ⊆ T)
    (kq9 : ∀ t, MapsTo (fun x => C.motion (t, x)) T T)
    (hpi : ∀ x : frontier R,
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hST) x))
    (x : C.overlap) :
    Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (show C.overlap ⊆ U by rw [hU]; exact subset_union_right)) x) := by
  let hWU : C.overlap ⊆ U := by rw [hU]; exact subset_union_right
  have hUT : MapsTo (fun y => C.motion (1, y)) U T := by
    intro y hy
    rw [hU] at hy
    rcases hy with hy | hy
    · exact kq9 1 hy
    · exact hST (C.gc4 hy)
  let f : C(C.overlap, U) := ContinuousMap.inclusion hWU
  let g : C(U, T) := ⟨fun y => ⟨C.motion (1, y), hUT y.property⟩,
    (C.motion.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let r : C(C.overlap, frontier R) :=
    ⟨fun y => ⟨C.motion (1, y), C.gc4 y.property⟩,
      (C.motion.continuous.comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  exact acgI f g r (ContinuousMap.inclusion hST) rfl x
    (C.acgJ x) (hpi (r x))
theorem rwe {T U : Set X}
    (hU : U = T ∪ C.overlap) (hST : frontier R ⊆ T)
    (kq9 : ∀ t, MapsTo (fun x => C.motion (t, x)) T T)
    (x : T) :
    Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (show T ⊆ U by rw [hU]; exact subset_union_left)) x) := by
  let hTU : T ⊆ U := by rw [hU]; exact subset_union_left
  have hUT : MapsTo (fun y => C.motion (1, y)) U T := by
    intro y hy
    rw [hU] at hy
    rcases hy with hy | hy
    · exact kq9 1 hy
    · exact hST (C.gc4 hy)
  let g : C(U, T) := ⟨fun y => ⟨C.motion (1, y), hUT y.property⟩,
    (C.motion.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  have hinj := rwg C.motion C.gXV kq9 x
  intro a b hab
  apply hinj
  have h := congrArg (FundamentalGroup.map g (ContinuousMap.inclusion hTU x)) hab
  rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply] at h
  exact h
end dvf
end PoincareMT.aY
end
section
open Set
open scoped unitInterval
namespace PoincareMT.aY.dh7
variable {X : Type*} [Qb X]
open Path.Homotopic.Quotient
noncomputable def nb4 {b x : X} (t : Path.Homotopic.Quotient b x) :
    (Qo X x)ᵐᵒᵖ ≃* (Qo X b)ᵐᵒᵖ where
  toFun q := MulOpposite.op (t.trans ((MulOpposite.unop q).trans t.symm))
  invFun q := MulOpposite.op (t.symm.trans ((MulOpposite.unop q).trans t))
  left_inv q := by
    apply MulOpposite.unop_injective
    change t.symm.trans ((t.trans ((MulOpposite.unop q).trans t.symm)).trans t) = _
    simp only [trans_assoc, nb5, symm_trans, trans_refl]
  right_inv q := by
    apply MulOpposite.unop_injective
    change t.trans ((t.symm.trans ((MulOpposite.unop q).trans t)).trans t.symm) = _
    simp only [trans_assoc, iZ2, trans_symm, trans_refl]
  map_mul' p q := by
    apply MulOpposite.unop_injective
    change t.trans (((MulOpposite.unop p).trans (MulOpposite.unop q)).trans t.symm) =
      (t.trans ((MulOpposite.unop p).trans t.symm)).trans
        (t.trans ((MulOpposite.unop q).trans t.symm))
    simp only [trans_assoc, nb5]
abbrev cp7 (X : Type*) [Qb X] (c : Qu X) :=
  (Qo X c.out)ᵐᵒᵖ
theorem e5e (c : Qu X) (x : X) :
    Joined c.out x ↔ c = ZerothHomotopy.mk x := by
  constructor
  · intro h
    exact (Quotient.out_eq' c).symm.trans (Quotient.sound h)
  · intro h
    exact Quotient.exact ((Quotient.out_eq' c).trans h)
noncomputable def cM2 (c : Qu X) (x : X)
    (h : Joined c.out x) : Path.Homotopic.Quotient c.out x := mk h.somePath
noncomputable def b3N (p : C(unitInterval, X)) :
    ∀ c : Qu X, cp7 X c :=
  fun c => cp8 c.out (cM2 c) p
@[simp] theorem acci (x : X) :
    b3N (ContinuousMap.const unitInterval x) = 1 := by
  funext c
  exact nb6 c.out (cM2 c) x
theorem accj (p : C(unitInterval, X))
    (c : Qu X) (hc : c ≠ ZerothHomotopy.mk (p 0)) :
    b3N p c = 1 := by
  exact gYC c.out (cM2 c) (mk p.toPath)
    (fun h => hc ((e5e c (p 0)).mp h))
theorem acck (S : C(unitInterval × unitInterval, X)) :
    b3N (S.bNJ 0) * b3N (S.bNK 1) =
      b3N (S.bNK 0) * b3N (S.bNJ 1) := by
  funext c
  exact nb7 c.out (cM2 c) S
noncomputable def kqD (x : X) :
    (Qo X x)ᵐᵒᵖ →* (∀ c : Qu X, cp7 X c) where
  toFun q c := dh8 c.out (cM2 c) (MulOpposite.unop q)
  map_one' := by
    funext c
    exact rux c.out (cM2 c) x
  map_mul' p q := by
    funext c
    exact nb8 c.out (cM2 c)
      (MulOpposite.unop p) (MulOpposite.unop q)
@[simp] theorem accl (x : X) (p : Path x x) :
    kqD x (MulOpposite.op (mk p)) =
      b3N p.toContinuousMap := by
  funext c
  exact (nb9 c.out (cM2 c) p).symm
theorem accm (x : X) :
    Function.Injective (kqD x) := by
  let c := ZerothHomotopy.mk x
  have hx : Joined c.out x := (e5e c x).mpr rfl
  intro p q hpq
  have heq := congrFun hpq c
  change dh8 c.out (cM2 c) (MulOpposite.unop p) =
    dh8 c.out (cM2 c) (MulOpposite.unop q) at heq
  rw [dKn _ _ _ hx hx,
    dKn _ _ _ hx hx] at heq
  exact (nb4 (cM2 c x hx)).injective heq
end PoincareMT.aY.dh7
end
section
open Set SignType
namespace amA
variable {X : Type*} [Qb X] {S C : Set X}
def dZE (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C) (y : C) : ℝ :=
  (H.symm y).2
theorem abq6 (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C) :
    Qj (dZE H) :=
  continuous_subtype_val.comp (continuous_snd.comp H.symm.continuous)
theorem klE (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X)) (y : C) :
    dZE H y = 0 ↔ (y : X) ∈ S := by
  constructor
  · intro hy
    have hz : H.symm y = aT1 (H.symm y).1 :=
      Prod.ext rfl (Subtype.ext hy)
    have heq : (y : X) = ((H.symm y).1 : X) := by
      calc
        (y : X) = (H (H.symm y) : X) := congrArg Subtype.val (H.apply_symm_apply y).symm
        _ = (H (aT1 (H.symm y).1) : X) := congrArg (fun z => (H z : X)) hz
        _ = ((H.symm y).1 : X) := hbase _
    rw [heq]
    exact (H.symm y).1.property
  · intro hy
    let s : S := ⟨y.val, hy⟩
    have heq : H (aT1 s) = y := Subtype.ext (hbase s)
    rw [← heq, dZE, H.symm_apply_apply]
    rfl
theorem e3J (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X))
    (z : S × Ioo (-1 : ℝ) 1) (hz : (z.2 : ℝ) ≠ 0) : (H z : X) ∈ Sᶜ ∩ C := by
  refine ⟨?_, (H z).property⟩
  intro hS
  have hzero := (klE H hbase (H z)).mpr hS
  rw [dZE, H.symm_apply_apply] at hzero
  exact hz hzero
noncomputable def ga3 (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X)) (x : X) : SignTypeˣ := by
  classical
  exact if hx : x ∈ Sᶜ ∩ C then
    Units.mk0 (sign (dZE H ⟨x, hx.2⟩)) (by
      intro h
      exact hx.1 ((klE H hbase ⟨x, hx.2⟩).mp
        (sign_eq_zero_iff.mp h)))
  else 1
theorem rcO (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X))
    (x : X) (hx : x ∈ Sᶜ ∩ C) :
    (ga3 H hbase x : Qn) = sign (dZE H ⟨x, hx.2⟩) := by
  rw [ga3, dif_pos hx]
  rfl
theorem abq7 (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X))
    (z : S × Ioo (-1 : ℝ) 1) (hz : (z.2 : ℝ) ≠ 0) :
    (ga3 H hbase (H z) : Qn) = sign (z.2 : ℝ) := by
  rw [rcO H hbase (H z) (e3J H hbase z hz)]
  change sign (dZE H (H z)) = sign (z.2 : ℝ)
  rw [dZE, H.symm_apply_apply]
theorem abq8 (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X)) :
    Qh (ga3 H hbase) (Sᶜ ∩ C) := by
  let f : ↥(Sᶜ ∩ C) → C := fun x => ⟨x.val, x.property.2⟩
  have hf : Qj f := continuous_subtype_val.subtype_mk _
  have ju : Qj (fun x : ↥(Sᶜ ∩ C) => dZE H (f x)) :=
    (abq6 H).comp hf
  have hne (x : ↥(Sᶜ ∩ C)) : dZE H (f x) ≠ 0 := by
    intro h
    exact x.property.1 ((klE H hbase (f x)).mp h)
  have hsign : Qj (fun x : ↥(Sᶜ ∩ C) => sign (dZE H (f x))) :=
    continuous_iff_continuousAt.mpr (fun x =>
      (continuousAt_sign_of_ne_zero (hne x)).comp
        (f := fun y : ↥(Sᶜ ∩ C) => dZE H (f y)) ju.continuousAt)
  have hv : Qj (fun x : ↥(Sᶜ ∩ C) =>
      (ga3 H hbase x.val : Qn)) := by
    convert hsign using 1
    funext x
    exact rcO H hbase x.val x.property
  rw [continuousOn_iff_continuous_domRestrict]
  refine Units.continuous_iff.mpr ⟨hv, ?_⟩
  have hinv (s : Qn) : s⁻¹ = s := rfl
  simpa only [Units.val_inv_eq_inv_val, hinv, Set.domRestrict_apply] using hv
theorem abq9 [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [Nonempty X] (hS : IsClosed S) (hC : IsOpen C)
    (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X)) :
    ∃ a0 a1 : X → SignTypeˣ, Qh a0 Sᶜ ∧ Qh a1 C ∧
      ∀ z : S × Ioo (-1 : ℝ) 1, (z.2 : ℝ) ≠ 0 →
        (a1 (H z) : Qn) = sign (z.2 : ℝ) * (a0 (H z) : Qn) := by
  have hSC : S ⊆ C := by
    intro x hx
    have hmem := (H (aT1 ⟨x, hx⟩)).property
    simpa only [hbase] using hmem
  have hcover : Sᶜ ∪ C = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ S
    · exact Or.inr (hSC hx)
    · exact Or.inl hx
  obtain ⟨a0, a1, ha0, ha1, lV⟩ := abra
    Sᶜ C hS.isOpen_compl hC hcover (ga3 H hbase)
      (abq8 H hbase)
  refine ⟨a0, a1, ha0, ha1, ?_⟩
  intro z hz
  have heq := congrArg Units.val (lV (H z) (e3J H hbase z hz))
  change (a1 (H z) : Qn) =
    (ga3 H hbase (H z) : Qn) * (a0 (H z) : Qn) at heq
  rwa [abq7 H hbase z hz] at heq
end amA
end
section
open Set
namespace amA
variable {B : Type*} [MetricSpace B]
noncomputable def rcX (height : B → ℝ)
    (hc : Qj height) (hpos : ∀ b, 0 < height b) (hle : ∀ b, height b ≤ 1) :
    (B × Ico (0 : ℝ) 1) ≃ₜ cEX height where
  toFun z := by
    have hlt : height z.1 * (z.2 : ℝ) < height z.1 := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left z.2.property.2 (hpos z.1)
    exact ⟨(z.1, ⟨height z.1 * z.2, mul_nonneg (hpos z.1).le z.2.property.1,
      hlt.trans_le (hle z.1)⟩), hlt⟩
  invFun z := (z.val.1, ⟨(z.val.2 : ℝ) / height z.val.1,
    div_nonneg z.val.2.property.1 (hpos z.val.1).le,
    (div_lt_one (hpos z.val.1)).mpr z.property⟩)
  left_inv z := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact mul_div_cancel_left₀ (z.2 : ℝ) (ne_of_gt (hpos z.1))
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change height z.val.1 * ((z.val.2 : ℝ) / height z.val.1) = (z.val.2 : ℝ)
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt (hpos z.val.1))]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk continuous_fst
    apply Continuous.subtype_mk
    exact (hc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    apply Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val).div
      ((hc.comp continuous_fst).comp continuous_subtype_val)
      (fun z => ne_of_gt (hpos z.val.1))
theorem abrl (height : B → ℝ)
    (hc : Qj height) (hpos : ∀ b, 0 < height b) (hle : ∀ b, height b ≤ 1)
    (b : B) :
    (rcX height hc hpos hle (aeM b) :
      B × Ico (0 : ℝ) 1) = aeM b := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact mul_zero (height b)
theorem abrm {X : Type*} [Qb X]
    (e : Qc (B × Ico (0 : ℝ) 1) X) (i : B → X)
    (hsource : ∀ b, aeM b ∈ e.source)
    (nT : ∀ b, e (aeM b) = i b) :
    ∃ U : Set X, IsOpen U ∧ range i ⊆ U ∧
      ∃ c : (B × Ico (0 : ℝ) 1) ≃ₜ U, ∀ b, (c (aeM b) : X) = i b := by
  obtain ⟨height, hbounds, hpos, hS⟩ := rcN isOpen_univ e.open_source
    (fun b _ => hsource b)
  have hp (b : B) : 0 < height b := (hpos b).mpr (mem_univ b)
  have hle (b : B) : height b ≤ 1 := (hbounds b).2
  have hSS : cEX height ⊆ e.source := subset_closure.trans hS
  let U := e '' cEX height
  let R := rcX height height.continuous hp hle
  let c : (B × Ico (0 : ℝ) 1) ≃ₜ U :=
    R.trans (e.homeomorphOfImageSubsetSource hSS rfl)
  refine ⟨U, e.isOpen_image_of_subset_source
    (rcF height height.continuous) hSS, ?_, c, ?_⟩
  · rintro x ⟨b, rfl⟩
    exact ⟨aeM b, hp b, nT b⟩
  · intro b
    change e (R (aeM b)) = i b
    rw [abrl height height.continuous hp hle]
    exact nT b
end amA
end
section
open Set
namespace amA
variable {B : Type*} [MetricSpace B] [LocallyCompactSpace B]
theorem abre
    (e : Qc (B × Ico (0 : ℝ) 1) (B × Ico (0 : ℝ) 1))
    {W K : Set B} (hW : IsOpen W) (hK : Qg K) (hKW : K ⊆ W)
    (hsource : ∀ b ∈ W, aeM b ∈ e.source)
    (nT : ∀ b ∈ W, e (aeM b) = aeM b) :
    ∃ N : Set (B × Ico (0 : ℝ) 1), Qg N ∧
      aeM '' K ⊆ interior N ∧
      N ⊆ e.source ∩ (Prod.fst ⁻¹' W) ∧
      ∃ H : (B × Ico (0 : ℝ) 1) ≃ₜ (B × Ico (0 : ℝ) 1),
        (∀ z ∉ interior N, H z = z) ∧
        (∀ b, H (aeM b) = aeM b) ∧
        (∀ T, N ⊆ T → H ⁻¹' T = T) ∧
        ∃ V, IsOpen V ∧ aeM '' K ⊆ V ∧ V ⊆ N ∧
          ∀ z ∈ V, e (H z) = z := by
  classical
  let : LocallyCompactSpace (Ico (0 : ℝ) 1) :=
    (show IsLocallyClosed (Ico (0 : ℝ) 1) from
      ⟨Iio 1, Ici 0, isOpen_Iio, isClosed_Ici, by
        ext t
        exact and_comm⟩).locallyCompactSpace
  have csB : Qj (aeM : B → B × Ico (0 : ℝ) 1) :=
    continuous_id.prodMk continuous_const
  obtain ⟨N, hN, hKN, iVR⟩ := exists_compact_between (hK.image csB)
    (e.open_source.inter (hW.preimage continuous_fst)) (by
      rintro z ⟨b, hb, rfl⟩
      exact ⟨hsource b (hKW hb), hKW hb⟩)
  have hNS : N ⊆ e.source := iVR.trans inter_subset_left
  let M := e '' N
  let f : N ≃ₜ M := e.homeomorphOfImageSubsetSource hNS rfl
  let O := interior N ∩ e '' interior N
  have hO : IsOpen O := isOpen_interior.inter
    (e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hNS))
  have hKO : aeM '' K ⊆ O := by
    rintro z ⟨b, hb, rfl⟩
    have hz := hKN ⟨b, hb, rfl⟩
    exact ⟨hz, ⟨aeM b, hz, nT b (hKW hb)⟩⟩
  obtain ⟨U, hU, hKU, drn⟩ := normal_exists_closure_subset hK.isClosed
    (hW.inter (hO.preimage csB)) (by
      intro b hb
      exact ⟨hKW hb, hKO ⟨b, hb, rfl⟩⟩)
  obtain ⟨height, hbounds, hpos, hAO⟩ := rcN hU hO
    (fun b hb => (drn hb).2)
  have hAN : closure (cEX height) ⊆ N :=
    hAO.trans (fun _ hz => interior_subset hz.1)
  have hAM : closure (cEX height) ⊆ M := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := (hAO hz).2
    exact ⟨w, interior_subset hw, hwz⟩
  have bo8 (z : N) (hz : (z.val.2 : ℝ) = 0) :
      (f z : B × Ico (0 : ℝ) 1) = z := by
    have hzb : z.val = aeM z.val.1 := Prod.ext rfl (Subtype.ext hz)
    change e z.val = z.val
    rw [hzb]
    exact nT z.val.1 (iVR z.property).2
  obtain ⟨g, a5W, gDW⟩ := abqQ
    height height.continuous hbounds hpos hN f hAN hAM
    (fun z _ hz => bo8 z hz)
  have blU (z : N) (hz : z.val ∈ frontier N) : g z = f z := by
    have hzint : z.val ∉ interior N :=
      (mem_frontier_iff_notMem_interior z.property).mp hz
    have hzA : z.val ∉ cEX height :=
      fun hzA => hzint (hAO (subset_closure hzA)).1
    apply gDW z hzA
    intro mZT
    obtain ⟨w, hw, hfw⟩ := (hAO (subset_closure mZT)).2
    have hwz : w = z.val := e.injOn (hNS (interior_subset hw)) (hNS z.property) hfw
    exact hzint (hwz ▸ hw)
  let k : N ≃ₜ N := g.trans f.symm
  have bbt (z : N) (hz : z.val ∈ frontier N) : k z = z := by
    change f.symm (g z) = z
    rw [blU z hz, f.symm_apply_apply]
  let H := k.aY7 hN.isClosed bbt
  have bfl {z : B × Ico (0 : ℝ) 1} (hz : z ∈ N) :
      H z = (k ⟨z, hz⟩ : B × Ico (0 : ℝ) 1) :=
    k.bBo hN.isClosed bbt hz
  have eP8 {z : B × Ico (0 : ℝ) 1} (hz : z ∉ N) : H z = z :=
    k.b7E hN.isClosed bbt hz
  have hHN (z : B × Ico (0 : ℝ) 1) : H z ∈ N ↔ z ∈ N := by
    by_cases hz : z ∈ N
    · exact iff_of_true (by rw [bfl hz]; exact (k ⟨z, hz⟩).property) hz
    · rw [eP8 hz]
  refine ⟨N, hN, hKN, iVR, H, ?_, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hzN : z ∈ N
    · exact k.ga1 hN.isClosed bbt
        ((mem_frontier_iff_notMem_interior hzN).mpr hz)
    · exact eP8 hzN
  · intro b
    by_cases hbN : aeM b ∈ N
    · let z : N := ⟨aeM b, hbN⟩
      have hfz : (f z : B × Ico (0 : ℝ) 1) = z := bo8 z rfl
      have hgf : g z = f z := by
        by_cases hb : 0 < height b
        · apply Subtype.ext
          calc
            (g z : B × Ico (0 : ℝ) 1) = z := a5W z (subset_closure (by
              change 0 < height b / 2
              exact div_pos hb (by norm_num)))
            _ = f z := hfz.symm
        · have hzA : z.val ∉ cEX height := hb
          exact gDW z hzA (by simpa only [hfz] using hzA)
      rw [bfl hbN]
      change (f.symm (g z) : B × Ico (0 : ℝ) 1) = aeM b
      rw [hgf, f.symm_apply_apply]
    · exact eP8 hbN
  · intro T hNT
    ext z
    by_cases hz : z ∈ N
    · exact iff_of_true (hNT ((hHN z).mpr hz)) (hNT hz)
    · change H z ∈ T ↔ z ∈ T
      rw [eP8 hz]
  · let V := cEX (fun b => height b / 2)
    have hVN : V ⊆ N := by
      intro z hz
      apply hAN (subset_closure ?_)
      change (z.2 : ℝ) < height z.1 / 2 at hz
      change (z.2 : ℝ) < height z.1
      have hp := (hbounds z.1).1
      linarith
    refine ⟨V, rcF _ (height.continuous.div_const 2), ?_, hVN, ?_⟩
    · rintro z ⟨b, hb, rfl⟩
      change 0 < height b / 2
      exact div_pos ((hpos b).mpr (hKU hb)) (by norm_num)
    · intro z hz
      rw [bfl (hVN hz)]
      change (f (f.symm (g ⟨z, hVN hz⟩)) : B × Ico (0 : ℝ) 1) = z
      rw [f.apply_symm_apply]
      exact a5W ⟨z, hVN hz⟩ (subset_closure hz)
end amA
end
section
open Set
namespace amA
variable {X P : Type*} [Qb X] [Qb P]
theorem gWb
    (e : Qc X (P × ℝ)) {S R : Set X} (hSR : S ⊆ R)
    (hpair : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (kH : ∀ y ∈ e.source, y ∈ R ↔ 0 ≤ (e y).2)
    (x : S) (hx : (x : X) ∈ e.source) :
    ∃ c : Qc (S × Ico (0 : ℝ) 1) R,
      aeM x ∈ c.source ∧
        ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion hSR a := by
  obtain ⟨q, hqx, hqt, hbase, hnormal⟩ :=
    rcW e S hpair x hx
  apply abrh q R _ (Set.inclusion hSR) hbase x hqx
  intro z hz
  rw [kH _ (hqt (q.map_source hz)), hnormal z hz]
theorem mZ4
    (e : Qc X (P × ℝ)) {S R : Set X} (hSR : S ⊆ R)
    (hpair : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (kH : ∀ y ∈ e.source, y ∈ R ↔ (e y).2 ≤ 0)
    (x : S) (hx : (x : X) ∈ e.source) :
    ∃ c : Qc (S × Ico (0 : ℝ) 1) R,
      aeM x ∈ c.source ∧
        ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion hSR a := by
  let f := e.transHomeomorph ((Homeomorph.refl P).prodCongr (Homeomorph.neg ℝ))
  have aT8 (y : X) (hy : y ∈ f.source) : y ∈ S ↔ (f y).2 = 0 := by
    change y ∈ S ↔ -(e y).2 = 0
    rw [neg_eq_zero]
    exact hpair y hy
  have bCC (y : X) (hy : y ∈ f.source) : y ∈ R ↔ 0 ≤ (f y).2 := by
    change y ∈ R ↔ 0 ≤ -(e y).2
    rw [neg_nonneg]
    exact kH y hy
  exact gWb f hSR aT8 bCC x hx
theorem abri
    {S Rpos aZd : Set X} (hp : S ⊆ Rpos) (hm : S ⊆ aZd)
    (E : S → Qc X (P × ℝ))
    (hpair : ∀ i y, y ∈ (E i).source → (y ∈ S ↔ (E i y).2 = 0))
    (hlocal : ∀ x : S, ∃ (i : S) (V : Set X), IsOpen V ∧ (x : X) ∈ V ∧
      V ⊆ (E i).source ∧
      ∀ y ∈ V, (y ∈ Rpos ↔ 0 ≤ (E i y).2) ∧ (y ∈ aZd ↔ (E i y).2 ≤ 0)) :
    (∀ x : S, ∃ c : Qc (S × Ico (0 : ℝ) 1) Rpos,
      aeM x ∈ c.source ∧
        ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion hp a) ∧
    (∀ x : S, ∃ c : Qc (S × Ico (0 : ℝ) 1) aZd,
      aeM x ∈ c.source ∧
        ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion hm a) := by
  have hchoose (x : S) : ∃ e : Qc X (P × ℝ),
      (x : X) ∈ e.source ∧
      (∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) ∧
      ∀ y ∈ e.source, (y ∈ Rpos ↔ 0 ≤ (e y).2) ∧ (y ∈ aZd ↔ (e y).2 ≤ 0) := by
    obtain ⟨i, V, hV, hxV, hVE, kH⟩ := hlocal x
    let e := (E i).restr V
    have hsource : e.source = V := by
      rw [OpenPartialHomeomorph.restr_source' _ _ hV]
      exact inter_eq_right.mpr hVE
    refine ⟨e, ?_, ?_, ?_⟩
    · rw [hsource]
      exact hxV
    · intro y hy
      rw [hsource] at hy
      exact hpair i y (hVE hy)
    · intro y hy
      rw [hsource] at hy
      exact kH y hy
  constructor
  · intro x
    obtain ⟨e, hx, ckZ, iVS⟩ := hchoose x
    exact gWb e hp ckZ
      (fun y hy => (iVS y hy).1) x hx
  · intro x
    obtain ⟨e, hx, ckZ, iVS⟩ := hchoose x
    exact mZ4 e hm ckZ
      (fun y hy => (iVS y hy).2) x hx
end amA
end
section
open Set Bundle
namespace amA.bBp
variable {X P ι : Type*} [Qb X] [Qe P]
  [Qk ℝ P] {S : Set X} (A : bBp P S ι)
noncomputable def dtc (i j : ι) (x : S) : SignTypeˣ :=
  Units.mk0 (A.b3c i j x) (A.mEz i j x)
theorem abqF (i : ι) (x : S) (hx : x ∈ A.baseSet i) :
    A.dtc i i x = 1 := by
  apply Units.ext
  exact A.abqG i x hx
theorem abqH (i j k : ι) (x : S)
    (hx : x ∈ A.baseSet i ∩ A.baseSet j ∩ A.baseSet k) :
    A.dtc j k x * A.dtc i j x = A.dtc i k x := by
  apply Units.ext
  exact A.abqI i j k x hx
theorem abqJ (i j : ι) :
    Qh (A.dtc i j) (A.baseSet i ∩ A.baseSet j) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply Units.continuous_iff.mpr
  constructor
  · exact (A.rcE i j).domRestrict
  · exact (A.rcE i j).domRestrict
noncomputable def duI : FiberBundleCore ι S SignTypeˣ where
  baseSet := A.baseSet
  isOpen_baseSet := A.isOpen_baseSet
  indexAt := A.indexAt
  mem_baseSet_at := A.mem_source_at
  coordChange i j x v := A.dtc i j x * v
  coordChange_self i x hx v := by rw [A.abqF i x hx, one_mul]
  continuousOn_coordChange i j :=
    ((A.abqJ i j).comp continuous_fst.continuousOn
      (fun _ h => h.1)).mul continuous_snd.continuousOn
  coordChange_comp i j k x hx v := by
    rw [← mul_assoc, A.abqH i j k x hx]
theorem abqK : Qp A.duI.proj :=
  FiberBundle.isCoveringMap
end amA.bBp
end
section
open Set Topology
namespace ContinuousMap
variable {X Y : Type*} [Qb X] [Qb Y]
  [RegularSpace Y] [T1Space Y]
theorem absm (q : C(X, Y)) (hq : IsQuotientMap q)
    (a b : Y) (hab : a ≠ b)
    (abD : ∀ x y, q x = q y ↔ x = y ∨
      (q x = a ∧ q y = a) ∨ (q x = b ∧ q y = b))
    (R : Qc X Y)
    (hRs : R.source = (q ⁻¹' ({a, b} : Set Y))ᶜ) (hRt : R.target = ({a, b} : Set Y)ᶜ)
    (hRq : EqOn R q R.source) (h : Qc Y Y)
    (hhs : h.source = univ) (hb : b ∉ h.target)
    {V : Set Y} (hV : IsOpen V) (ha : a ∈ V) (hfix : EqOn h id V) :
    ∃ (g : C(X, X)) (c : X), c ∈ range g ∧
      g ⁻¹' {c} = q ⁻¹' {b} ∧
      (∀ x y, g x = g y ↔ x = y ∨ (g x = c ∧ g y = c)) ∧
      range g = q ⁻¹' h.target ∧
      (∃ Rg : Qc X X,
        Rg.source = (g ⁻¹' {c})ᶜ ∧ Rg.target = range g \ {c} ∧
        EqOn Rg g Rg.source) ∧
      ∀ U : Set X, IsOpen U → q ⁻¹' {a} ⊆ U → q ⁻¹' {b} ⊆ U →
        IsOpen (g '' U) := by
  obtain ⟨g, c, hqc, gWh, gWi, _, _, hqg, e3M, cDv,
      Rg, gWj, iV4, m0j⟩ :=
    q.absn hq.surjective a b hab abD
      R hRs hRt hRq h hhs hb hV ha hfix
  have b74 (y : Y) : y ∈ h.source := hhs.symm ▸ mem_univ y
  have klN (x : X) : g x = c ↔ q x = b := by
    constructor
    · intro hx
      exact h.injOn (b74 _) (b74 _)
        ((hqg x).symm.trans ((congrArg q hx).trans hqc))
    · intro hx
      have he : q (g x) = q c := by rw [hqg, hx, hqc]
      rcases (abD (g x) c).mp he with hxy | hA | hB
      · exact hxy
      · exact False.elim (gWh hA.2)
      · exact False.elim (gWi hB.2)
  have hpre : g ⁻¹' {c} = q ⁻¹' {b} := by
    ext x
    exact klN x
  have dyv : c ∈ range g := by
    obtain ⟨x, hx⟩ := hq.surjective b
    exact ⟨x, (klN x).mpr hx⟩
  refine ⟨g, c, dyv, hpre, ?_, cDv, ?_, ?_⟩
  · intro x y
    rw [e3M, klN x, klN y]
  · exact ⟨Rg, gWj.trans (congrArg compl hpre).symm,
      iV4.trans (congrArg (fun T : Set X => T \ {c}) cDv).symm, m0j⟩
  · intro U hU hAU hBU
    have hsat : q ⁻¹' (q '' U) = U := by
      ext x
      constructor
      · rintro ⟨y, hy, he⟩
        rcases (abD x y).mp he.symm with hxy | hA | hB
        · exact hxy.symm ▸ hy
        · exact hAU hA.1
        · exact hBU hB.1
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hqU : IsOpen (q '' U) := hq.rdf hU hsat
    have hgU : g '' U = q ⁻¹' (h '' (q '' U)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨q x, ⟨x, hx, rfl⟩, (hqg x).symm⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩, he⟩
        have hyt : q y ∈ h.target := he ▸ h.map_source (b74 (q x))
        have hyr : y ∈ range g := by rw [cDv]; exact hyt
        obtain ⟨w, hw⟩ := hyr
        have hqwx : q w = q x := by
          apply h.injOn (b74 _) (b74 _)
          exact (hqg w).symm.trans ((congrArg q hw).trans he.symm)
        have hwU : w ∈ U := by
          have hm : w ∈ q ⁻¹' (q '' U) := ⟨x, hx, hqwx.symm⟩
          rwa [hsat] at hm
        exact ⟨w, hwU, hw⟩
    rw [hgU]
    exact (h.isOpen_image_of_subset_source hqU (fun y _ => b74 y)).preimage q.continuous
end ContinuousMap
end
section
open Set
namespace PoincareMT.aY.Smoothing
variable {n : ℕ} {theta : ℝ}
def gcC (w : a0f n theta) (i : Fin (n + 3)) :
    Set (Qf (2 * Real.pi)) :=
  (fun x : ℝ => (x : Qf (2 * Real.pi))) '' Icc (a9H w i) (a9H w i + w.val i)
def gXD (w : a0f n theta) (i : Fin (n + 3)) :
    Set (Qf (2 * Real.pi)) :=
  (fun x : ℝ => (x : Qf (2 * Real.pi))) '' Ioo (a9H w i) (a9H w i + w.val i)
theorem m7D (w : a0f n theta) (i : Fin (n + 3)) :
    a9H w i + w.val i ≤ 2 * Real.pi := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (iZs w.val).trans w.property.2.1 |>.le
  · rw [← fxZ]
    exact (gcE w.property j.succ).2.le
theorem m7E (w : a0f n theta)
    {i j : Fin (n + 3)} (hij : i < j) : a9H w i + w.val i ≤ a9H w j := by
  have hi : i.val < n + 2 := by have := j.isLt; exact Nat.lt_of_lt_of_le hij (by omega)
  let k : Fin (n + 2) := ⟨i.val, hi⟩
  have hki : k.castSucc = i := Fin.ext rfl
  calc
    a9H w i + w.val i = a9H w k.succ := by rw [← hki, fxZ]
    _ ≤ a9H w j := (m7C w.property).monotone (by
      change k.val + 1 ≤ j.val
      exact hij)
theorem abTW (w : a0f n theta) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    ∃ i, x ∈ Icc (a9H w i) (a9H w i + w.val i) := by
  classical
  let s : Finset (Fin (n + 3)) := Finset.univ.filter (fun i => a9H w i ≤ x)
  have hs : s.Nonempty := ⟨0, by simp [s, hx.1]⟩
  let i := s.max' hs
  have himem : i ∈ s := Finset.max'_mem _ _
  refine ⟨i, (Finset.mem_filter.mp himem).2, ?_⟩
  by_cases c0s : i = Fin.last (n + 2)
  · rw [c0s, iZs, w.property.2.1]
    exact hx.2
  · have hi : i.val < n + 2 := by
      have hil := i.isLt
      have hine : i.val ≠ n + 2 := fun h => c0s (Fin.ext h)
      omega
    let j : Fin (n + 2) := ⟨i.val, hi⟩
    have hji : j.castSucc = i := Fin.ext rfl
    have hnot : j.succ ∉ s := by
      intro hmem
      have hle : j.succ ≤ i := Finset.le_max' _ _ hmem
      change j.val + 1 ≤ i.val at hle
      dsimp [j] at hle
      omega
    have hxj : x < a9H w j.succ := by
      apply lt_of_not_ge
      intro hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    rw [fxZ, hji] at hxj
    exact hxj.le
theorem abTJ (w : a0f n theta) :
    ⋃ i, gcC w i = univ := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  apply eq_univ_iff_forall.mpr
  intro z
  obtain ⟨x, hx, hxz⟩ := AddCircle.eq_coe_Ico z
  obtain ⟨i, hi⟩ := abTW w (Ico_subset_Icc_self hx)
  exact mem_iUnion.mpr ⟨i, ⟨x, hi, hxz⟩⟩
theorem abTX (w : a0f n theta) :
    Pairwise (fun i j => Disjoint (gXD w i) (gXD w j)) := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  intro i j hij
  apply disjoint_left.mpr
  rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
  have da1 : x ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) :=
    ⟨(gcE w.property i).1.trans hx.1.le,
      by simpa using hx.2.trans_le (m7D w i)⟩
  have mZR : y ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) :=
    ⟨(gcE w.property j).1.trans hy.1.le,
      by simpa using hy.2.trans_le (m7D w j)⟩
  have hxy : x = y :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico da1 mZR).mp (hxz.trans hyz.symm)
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hle := m7E w hij
    linarith [hx.2, hy.1]
  · have hle := m7E w hji
    linarith [hy.2, hx.1]
theorem rm2 (w : a0f n theta) (i : Fin (n + 3)) :
    ((a9H w i + w.val i : ℝ) : Qf (2 * Real.pi)) =
      dZ8 w (i + 1) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [iZs, w.property.2.1, Fin.last_add_one]
    simp [dZ8, AddCircle.coe_period]
  · rw [Fin.coeSucc_eq_succ, ← fxZ]
    rfl
theorem koP (w : a0f n theta)
    (i k : Fin (n + 3)) : dZ8 w k ∉ gXD w i := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  rintro ⟨x, hx, hxk⟩
  have da1 : x ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) :=
    ⟨(gcE w.property i).1.trans hx.1.le,
      by simpa using hx.2.trans_le (m7D w i)⟩
  change (x : Qf (2 * Real.pi)) = (a9H w k : Qf (2 * Real.pi)) at hxk
  have gC0 : x = a9H w k :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico da1
      (by simpa using gcE w.property k)).mp hxk
  rcases le_or_gt k i with hki | hik
  · have hle := (m7C w.property).monotone hki
    linarith [hx.1]
  · have hle := m7E w hik
    linarith [hx.2]
theorem rnb (w : a0f n theta)
    (i : Fin (n + 3)) : gcC w i =
      gXD w i ∪ {dZ8 w i, dZ8 w (i + 1)} := by
  unfold gcC gXD
  rw [← Ioo_union_both (show a9H w i ≤ a9H w i + w.val i by
    linarith [(w.property.1 i).1]), image_union, image_pair, rm2]
  rfl
theorem abTG (w : a0f n theta) {i j : Fin (n + 3)} (hij : i ≠ j) :
    gcC w i ∩ gcC w j =
      {dZ8 w i, dZ8 w (i + 1)} ∩
        {dZ8 w j, dZ8 w (j + 1)} := by
  ext z
  rw [rnb, rnb]
  constructor
  · rintro ⟨hi, hj⟩
    have mJl : z ∉ gXD w i := by
      intro hz
      rcases hj with hj | hj
      · exact (abTX w hij).le_bot ⟨hz, hj⟩
      · rcases hj with rfl | hj
        · exact koP w i j hz
        · rw [mem_singleton_iff] at hj
          subst z
          exact koP w i (j + 1) hz
    have koQ := hi.resolve_left mJl
    refine ⟨koQ, hj.resolve_left ?_⟩
    intro hz
    rcases koQ with rfl | koQ
    · exact koP w j i hz
    · rw [mem_singleton_iff] at koQ
      subst z
      exact koP w j (i + 1) hz
  · rintro ⟨hi, hj⟩
    exact ⟨Or.inr hi, Or.inr hj⟩
end PoincareMT.aY.Smoothing
end
section
open scoped Manifold ContDiff
namespace PoincareMT.aY
variable {ι M E : Type*} [Qb M]
  [Qe E] [Qk ℝ E]
theorem abS0
    (c : ι → Qc M (Qa ℝ (Fin 3)))
    (hcover : ∀ x : M, ∃ i, x ∈ (c i).source)
    (v : M → E) (P : M → Submodule ℝ E)
    (b : ι → Qa ℝ (Fin 3) →ᴬ[ℝ] E)
    (Q : ι → E → E →L[ℝ] Qa ℝ (Fin 3))
    (hQ : ∀ i z, z ∈ (c i).target → Qs ℝ ∞ (Q i) (b i z))
    (hspec : ∀ i y, y ∈ (c i).source →
      Function.RightInverse (b i).contLinear (Q i (v y)) ∧
        (Q i (v y)).ker = P y ∧ Q i (b i (c i y)) = Q i (v y) ∧
        b i (c i y) - v y ∈ P y) :
    ∃ atlas : Qm (Qa ℝ (Fin 3)) M,
      letI := atlas; Qq (𝓡 3) ∞ M := by
  apply abS2 c hcover b Q hQ
  · intro i j z hz
    have hi := hspec i ((c i).symm z) ((c i).map_target hz.1)
    have hj := hspec j ((c i).symm z) hz.2
    rw [(c i).right_inv hz.1] at hi
    apply ContinuousLinearMap.abS3
      (Q i (b i z)) (Q j (v ((c i).symm z))) (b j).contLinear _ hj.1
    rw [hi.2.2.1, hi.2.1, hj.2.1]
  · intro i j z hz
    have hi := hspec i ((c i).symm z) ((c i).map_target hz.1)
    have hj := hspec j ((c i).symm z) hz.2
    rw [(c i).right_inv hz.1] at hi
    have hmem : b j (c j ((c i).symm z)) - b i z ∈ P ((c i).symm z) := by
      convert! (P ((c i).symm z)).sub_mem hj.2.2.2 hi.2.2.2 using 1
      abel
    rw [← hi.2.1, ← hi.2.2.1] at hmem
    exact hmem
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
local notation "B" => closedBall (0 : ι → ℝ) 1
local notation "D" => ap1
  (Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ))
theorem abK9
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (g : (B × ((κ → ℝ) ⧸ L.toAddSubgroup)) ≃ₜ
      (B × ((κ → ℝ) ⧸ L.toAddSubgroup)))
    (H : (ContinuousMap.id (B × ((κ → ℝ) ⧸ L.toAddSubgroup))).HomotopyRel
      ⟨g, g.continuous⟩ ({a : B | ‖(a : ι → ℝ)‖ = 1} ×ˢ univ)) :
    ∃ G : D ≃ₜ D,
      (∀ x, ((bgs ι κ (G x)).1,
          QuotientAddGroup.mk (bgs ι κ (G x)).2) =
        g ((bgs ι κ x).1,
          QuotientAddGroup.mk (bgs ι κ x).2)) ∧
      (∀ x : D, (x : (ι ⊕ κ) → ℝ) ∈ frontier D → G x = x) ∧
      ∃ C > 0, ∀ x : D, ‖(G x : (ι ⊕ κ) → ℝ) - x‖ ≤ C := by
  obtain ⟨G, hG, a7m, _, C, _, hC⟩ :=
    IsZLattice.abSK L g
      {a : B | ‖(a : ι → ℝ)‖ = 1} H
  let e := bgs ι κ
  let G' := (e.trans G).trans e.symm
  have heG (x : D) : e (G' x) = G (e x) := e.apply_symm_apply _
  refine ⟨G', ?_, ?_, max 2 C, lt_max_of_lt_left (by norm_num), ?_⟩
  · intro x
    change ((e (G' x)).1, QuotientAddGroup.mk (e (G' x)).2) =
      g ((e x).1, QuotientAddGroup.mk (e x).2)
    rw [heG]
    exact hG (e x)
  · intro x hx
    apply e.injective
    rw [heG]
    exact a7m (e x) (abSL ι κ x hx)
  · exact abSM ι κ G hC
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY.afP
variable {ι E : Type*} [Finite ι]
  [AddCommGroup E] [Module ℝ E]
private theorem abQE
    (v : Module.Basis ι ℝ E) (i : ι) (a : E →ₗ[ℝ] E)
    (hfix : ∀ j, j ≠ i → a (v j) = v j) :
    LinearMap.det a = v.repr (a (v i)) i := by
  classical
  let := Fintype.ofFinite ι
  have hm : LinearMap.toMatrix v v a =
      (1 : Matrix ι ι ℝ).updateCol i (v.repr (a (v i))) := by
    ext j k
    by_cases hki : k = i
    · subst k
      simp only [LinearMap.toMatrix_apply, Matrix.updateCol_self]
    · rw [LinearMap.toMatrix_apply, hfix k hki, Matrix.updateCol_ne hki]
      simp only [v.repr_self, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  rw [← LinearMap.det_toMatrix v a, hm]
  have h := Matrix.det_updateCol_sum (1 : Matrix ι ι ℝ) i (v.repr (a (v i)))
  simpa [Matrix.one_apply] using h
omit [Finite ι] in
private theorem abQF (b : Qt ι ℝ E)
    (i j : ι) (hij : i ≠ j) (q : E) :
    (b.basisOf j).repr (q - b j) ⟨i, hij⟩ = b.coord i q := by
  classical
  let c : E →ᵃ[ℝ] ℝ :=
    ((b.basisOf j).coord ⟨i, hij⟩).toAffineMap.comp
      (AffineMap.id ℝ E - AffineMap.const ℝ E (b j))
  have hc : c = b.coord i := by
    apply AffineMap.ext_on b.tot
    rintro _ ⟨k, rfl⟩
    by_cases hkj : k = j
    · subst k
      simp only [c, AffineMap.comp_apply, LinearMap.coe_toAffineMap,
        AffineMap.coe_sub, Pi.sub_apply, AffineMap.id_apply,
        AffineMap.const_apply, sub_self, map_zero, b.coord_apply_ne hij]
    · change (b.basisOf j).repr (b k -ᵥ b j) ⟨i, hij⟩ = b.coord i (b k)
      rw [← b.basisOf_apply j ⟨k, hkj⟩, (b.basisOf j).repr_self]
      simp only [Finsupp.single_apply, b.coord_apply, Subtype.mk.injEq, eq_comm]
  exact congrArg (fun f : E →ᵃ[ℝ] ℝ => f q) hc
theorem abQG (b : Qt ι ℝ E)
    (i j : ι) (hij : i ≠ j) (a : E →ᵃ[ℝ] E)
    (hfix : ∀ k, k ≠ i → a (b k) = b k) :
    LinearMap.det a.linear = b.coord i (a (b i)) := by
  classical
  have hbase : a (b j) = b j := hfix j hij.symm
  have nT (k : {k : ι // k ≠ j}) (hk : k ≠ ⟨i, hij⟩) :
      a.linear (b.basisOf j k) = b.basisOf j k := by
    have hki : (k : ι) ≠ i := fun h => hk (Subtype.ext h)
    rw [b.basisOf_apply, a.linearMap_vsub, hfix k hki, hbase]
  have h := abQE (b.basisOf j) ⟨i, hij⟩ a.linear nT
  rw [b.basisOf_apply, a.linearMap_vsub, hbase] at h
  exact h.trans (abQF b i j hij (a (b i)))
theorem abQH (b : Qt ι ℝ E)
    (i j : ι) (hij : i ≠ j) (a : E →ᵃ[ℝ] E)
    (hfix : ∀ k, k ≠ i → a (b k) = b k) (q : E) :
    LinearMap.det a.linear * b.coord i q = b.coord i (a q) := by
  classical
  have he : (b.coord i).comp a = b.coord i (a (b i)) • b.coord i := by
    apply AffineMap.ext_on b.tot
    rintro _ ⟨k, rfl⟩
    change b.coord i (a (b k)) = b.coord i (a (b i)) * b.coord i (b k)
    by_cases hki : k = i
    · subst k
      rw [b.coord_apply_eq, mul_one]
    · rw [hfix k hki, b.coord_apply_ne (Ne.symm hki), mul_zero]
  rw [abQG b i j hij a hfix]
  exact (congrArg (fun f : E →ᵃ[ℝ] ℝ => f q) he).symm
theorem abQB
    (b : Qt ι ℝ E) (i j : ι) (hij : i ≠ j)
    (A B : E ≃ᵃ[ℝ] E)
    (hagree : ∀ k, k ≠ i → B (b k) = A (b k))
    (q : E) (hq : b.coord i q < 0)
    (himage : b.coord i (A.symm (B q)) < 0) :
    0 < LinearMap.det (A.linear : E →ₗ[ℝ] E) *
      LinearMap.det (B.linear : E →ₗ[ℝ] E) := by
  let C := A.symm.toAffineMap.comp B.toAffineMap
  have hfix (k : ι) (hk : k ≠ i) : C (b k) = b k := by
    change A.symm (B (b k)) = b k
    rw [hagree k hk, A.symm_apply_apply]
  have hc := abQH b i j hij C hfix q
  have hcpos : 0 < LinearMap.det C.linear := by
    by_contra h
    have hn := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h) hq.le
    rw [hc] at hn
    exact (not_lt_of_ge hn) himage
  have hdet : LinearMap.det C.linear =
      LinearMap.det (A.linear.symm : E →ₗ[ℝ] E) *
        LinearMap.det (B.linear : E →ₗ[ℝ] E) := by
    exact LinearMap.det_comp _ _
  have hmul : LinearMap.det C.linear * LinearMap.det (A.linear : E →ₗ[ℝ] E) =
      LinearMap.det (B.linear : E →ₗ[ℝ] E) := by
    rw [hdet]
    calc
      _ = (LinearMap.det (A.linear.symm : E →ₗ[ℝ] E) *
          LinearMap.det (A.linear : E →ₗ[ℝ] E)) *
          LinearMap.det (B.linear : E →ₗ[ℝ] E) := by ring
      _ = _ := by rw [A.linear.det_symm_mul_det, one_mul]
  have bz7 : LinearMap.det (A.linear : E →ₗ[ℝ] E) ≠ 0 := A.linear.isUnit_det'.ne_zero
  have hpos := mul_pos hcpos (sq_pos_of_ne_zero bz7)
  rw [← hmul]
  nlinarith
end PoincareMT.aY.afP
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M38
variable {I : Type u} {O : Type v} [Qb O]
  [Qm (Qa ℝ (Fin 3)) O]
  (U : I → Set (Qa ℝ (Fin 3))) (hU : ∀ i, IsOpen (U i))
  [∀ i, Nonempty (U i)]
  (e : ∀ i, Qc (U i) O)
theorem kav
    (hsmooth : ∀ i,
      letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      Qr (𝓡 3) (𝓡 3) ∞ (e i) (e i).source ∧
        Qr (𝓡 3) (𝓡 3) ∞ (e i).symm (e i).target) :
    Poincare.Gluing.buN U hU (dXb e) := by
  intro i j
  by_cases hij : i = j
  · subst j
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    change Qr (𝓡 3) (𝓡 3) ∞
      (bJY e i i) (bJY e i i).source
    simpa only [iKU, OpenPartialHomeomorph.refl_apply,
      OpenPartialHomeomorph.refl_source] using
      (contMDiff_id.contMDiffOn : Qr (𝓡 3) (𝓡 3) ∞ (id : U i → U i) Set.univ)
  · letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hU j).isOpenEmbedding_subtypeVal.singletonChartedSpace
    change Qr (𝓡 3) (𝓡 3) ∞
      (bJY e i j) (bJY e i j).source
    simp only [bJY, dif_neg hij, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.symm_source]
    exact (hsmooth j).2.comp ((hsmooth i).1.mono Set.inter_subset_left)
      (fun _ hx => hx.2)
theorem qGg
    (hclosed : ∀ i j, i ≠ j → IsClosed {q : U i × U j |
      q.1 ∈ (e i).source ∧ q.2 ∈ (e j).source ∧ e i q.1 = e j q.2}) :
    T2Space (Quotient (dXb e).setoid) := by
  apply Poincare.Gluing.avO.ePa
  intro i j
  by_cases hij : i = j
  · subst j
    change IsClosed {q : U i × U i |
      q.1 ∈ (bJY e i i).source ∧ bJY e i i q.1 = q.2}
    simpa [bJY] using (isClosed_eq continuous_fst continuous_snd :
      IsClosed {q : U i × U i | q.1 = q.2})
  · have heq : {q : U i × U j | (dXb e).Rel ⟨i, q.1⟩ ⟨j, q.2⟩} =
        {q : U i × U j |
          q.1 ∈ (e i).source ∧ q.2 ∈ (e j).source ∧ e i q.1 = e j q.2} := by
      ext q
      exact c4h e hij q.1 q.2
    rw [heq]
    exact hclosed i j hij
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace Poincare.Topology.czc
variable (M : Type u) [Qb M]
  [Qm (Qa ℝ (Fin 3)) M] [Qq (𝓡 3) ∞ M]
@[instance_reducible] noncomputable def chartedSpace :
    Qm (Qa ℝ (Fin 3)) (TotalSpace M) :=
  Poincare.Manifold.cj1.chartedSpace (isCoveringMap M).isLocalHomeomorph
theorem isManifold : letI := chartedSpace M
    Qq (𝓡 3) ∞ (TotalSpace M) :=
  Poincare.Manifold.cj1.isManifold
    (isCoveringMap M).isLocalHomeomorph (𝓡 3) ∞
theorem isLocalDiffeomorph : letI := chartedSpace M
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (proj M) :=
  Poincare.Manifold.cj1.isLocalDiffeomorph
    (isCoveringMap M).isLocalHomeomorph (𝓡 3) ∞
theorem iJI : letI := chartedSpace M
    ∀ p : TotalSpace M, mfderiv (𝓡 3) (𝓡 3) (proj M) p =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin 3)) := by
  let := chartedSpace M
  let := isManifold M
  intro p
  have heq : (fun y => chartAt (Qa ℝ (Fin 3)) (proj M p)
      (proj M ((chartAt (Qa ℝ (Fin 3)) p).symm y))) =ᶠ[
        𝓝 (chartAt (Qa ℝ (Fin 3)) p p)] id := by
    filter_upwards [(chartAt (Qa ℝ (Fin 3)) p).open_target.mem_nhds
      ((chartAt (Qa ℝ (Fin 3)) p).map_source (mem_chart_source _ p))] with y hy
    change chartAt (Qa ℝ (Fin 3)) (proj M p)
      (proj M ((Poincare.Manifold.cj1.a8y
        (isCoveringMap M).isLocalHomeomorph p).symm y)) = y
    rw [Poincare.Manifold.cj1.kFO
      (isCoveringMap M).isLocalHomeomorph p hy]
    exact (chartAt (Qa ℝ (Fin 3)) (proj M p)).right_inv hy.1
  rw [MDifferentiableAt.mfderiv (((isLocalDiffeomorph M) p).mdifferentiableAt (by simp))]
  simpa only [writtenInExtChartAt, Function.comp_def, mfld_simps, fderivWithin_univ] using
    heq.fderiv_eq.trans (fderiv_id (𝕜 := ℝ))
theorem zYt : letI := chartedSpace M
    ∀ p : TotalSpace M,
      (extChartAt (𝓡 3) p : TotalSpace M → Qa ℝ (Fin 3)) =
        extChartAt (𝓡 3) (proj M p) ∘ proj M := by
  let := chartedSpace M
  intro p
  funext q
  exact Poincare.Manifold.cj1.jdW
    (isCoveringMap M).isLocalHomeomorph p q
theorem zYu : letI := chartedSpace M
    ∀ (p q : TotalSpace M), q ∈ (chartAt (Qa ℝ (Fin 3)) p).source →
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (proj M p)) (proj M q) =
        mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) p) q := by
  let := chartedSpace M
  let := isManifold M
  intro p q hq
  have hb : proj M q ∈ (chartAt (Qa ℝ (Fin 3)) (proj M p)).source := by
    have h := hq.2
    change (((isCoveringMap M).isLocalHomeomorph.localInverseAt p).symm q) ∈
      (chartAt (Qa ℝ (Fin 3)) (proj M p)).source at h
    simpa only [IsLocalHomeomorph.localInverseAt_symm] using h
  have hcomp := mfderiv_comp q (mdifferentiableAt_extChartAt hb)
    (((isLocalDiffeomorph M) q).mdifferentiableAt (by simp))
  rw [← zYt M p] at hcomp
  ext v
  have hv := congrArg (fun L => L v) hcomp
  rw [iJI] at hv
  exact hv.symm
theorem t2Space [T2Space M] : T2Space (TotalSpace M) := by
  constructor
  intro p q hne
  by_cases hpq : proj M p = proj M q
  · exact (isCoveringMap M).isSeparatedMap p q hpq hne
  · obtain ⟨U, V, hU, hV, hp, hq, hUV⟩ := t2_separation hpq
    exact ⟨proj M ⁻¹' U, proj M ⁻¹' V,
      hU.preimage (isCoveringMap M).continuous, hV.preimage (isCoveringMap M).continuous,
      hp, hq, hUV.preimage (proj M)⟩
theorem t3Space [T2Space M] : T3Space (TotalSpace M) := by
  let := chartedSpace M
  let := t2Space M
  let : LocallyCompactSpace (TotalSpace M) :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin 3)) (TotalSpace M)
  infer_instance
theorem j8P : letI := chartedSpace M
    ContMDiff (𝓡 3) (𝓡 3) ∞ (flip M) := by
  let := chartedSpace M
  apply Poincare.Manifold.cj1.nLK
    (isCoveringMap M).isLocalHomeomorph (𝓡 3) ∞ (gO8 M)
  exact (isLocalDiffeomorph M).contMDiff
theorem zYv : letI := chartedSpace M
    ∀ p : TotalSpace M, mfderiv (𝓡 3) (𝓡 3) (flip M) p =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin 3)) := by
  let := chartedSpace M
  let := isManifold M
  intro p
  have hcomp := mfderiv_comp p
    (((isLocalDiffeomorph M) (flip M p)).mdifferentiableAt (by simp))
    ((j8P M p).mdifferentiableAt (by simp))
  change mfderiv (𝓡 3) (𝓡 3) (proj M) p =
    (mfderiv (𝓡 3) (𝓡 3) (proj M) (flip M p)).comp
      (mfderiv (𝓡 3) (𝓡 3) (flip M) p) at hcomp
  ext v
  have hv := congrArg (fun L => L v) hcomp
  rw [iJI, iJI] at hv
  exact hv.symm
noncomputable def tt3 : letI := chartedSpace M
    Diffeomorph (𝓡 3) (𝓡 3) (TotalSpace M) (TotalSpace M) ∞ := by
  let := chartedSpace M
  exact {
    toEquiv := (zYq M).toEquiv
    contMDiff_toFun := j8P M
    contMDiff_invFun := j8P M
  }
theorem tt6 (g : PoincareMT.RiemannianMetric 3 M) :
    letI := chartedSpace M
    letI := isManifold M
    ∀ (p : TotalSpace M) (v w : TangentSpace (𝓡 3) p),
      (g.atF (proj M) (isLocalDiffeomorph M)).inner (flip M p)
        (mfderiv (𝓡 3) (𝓡 3) (flip M) p v) (mfderiv (𝓡 3) (𝓡 3) (flip M) p w) =
      (g.atF (proj M) (isLocalDiffeomorph M)).inner p v w := by
  let := chartedSpace M
  let := isManifold M
  intro p v w
  have hderiv : (mfderiv (𝓡 3) (𝓡 3) (proj M) (flip M p)).comp
      (mfderiv (𝓡 3) (𝓡 3) (flip M) p) = mfderiv (𝓡 3) (𝓡 3) (proj M) p := by
    rw [← mfderiv_comp p (((isLocalDiffeomorph M) _).mdifferentiableAt (by simp))
      ((j8P M p).mdifferentiableAt (by simp))]
    rfl
  simp only [PoincareMT.RiemannianMetric.eod]
  change g.inner (proj M (flip M p))
    (((mfderiv (𝓡 3) (𝓡 3) (proj M) (flip M p)).comp
      (mfderiv (𝓡 3) (𝓡 3) (flip M) p)) v)
    (((mfderiv (𝓡 3) (𝓡 3) (proj M) (flip M p)).comp
      (mfderiv (𝓡 3) (𝓡 3) (flip M) p)) w) = _
  rw [hderiv, zYo]
end Poincare.Topology.czc
end
section
noncomputable section
open scoped Manifold ContDiff Topology
open Set
universe u
namespace Poincare.Topology
variable {N : Nat} {M : Type u} [Qb M]
  [Qm (Qa Real (Fin 3)) M]
  [Qq (𝓡 3) ∞ M]
set_option maxHeartbeats 3000000 in
theorem zYX [T2Space M] [CompactSpace M] [Nonempty M]
    (e : C(M, Qa Real (Fin N)))
    (hs : ContMDiff (𝓡 3) (𝓘(Real, Qa Real (Fin N))) ∞ e)
    (he : _root_.Topology.IsClosedEmbedding e)
    (hi : ∀ p : M, Function.Injective
      (mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e p)) :
    ∃ C : Real, 0 < C ∧ ∀ (p q : M) (v : Qa Real (Fin N)),
      v ∈ (aP3 e p)ᗮ →
        |inner Real v (e q - e p)| ≤ C * ‖v‖ * ‖e q - e p‖ ^ 2 := by
  classical
  have hlocal : ∀ p0 : M, ∃ U : Set M, IsOpen U ∧ p0 ∈ U ∧
      ∃ C : Real, 0 < C ∧ ∀ p ∈ U, ∀ (q : M) (v : Qa Real (Fin N)),
        v ∈ (aP3 e p)ᗮ →
          |inner Real v (e q - e p)| ≤ C * ‖v‖ * ‖e q - e p‖ ^ 2 := by
    intro p0
    let c := chartAt (Qa Real (Fin 3)) p0
    let F : Qa Real (Fin 3) → Qa Real (Fin N) := e ∘ c.symm
    have hp0 : p0 ∈ c.source := mem_chart_source _ _
    have hx0 : c p0 ∈ c.target := c.map_source hp0
    have hF : Qd Real ∞ F c.target :=
      (hs.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡 3) (x := p0))).contDiffOn
    have hc : c.MDifferentiable (𝓡 3) (𝓡 3) := mdifferentiable_chart p0
    have hderiv (x : Qa Real (Fin 3)) (hx : x ∈ c.target) :
        fderiv Real F x =
          (mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e (c.symm x)).comp
            (mfderiv (𝓡 3) (𝓡 3) c.symm x) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp x ((hs.mdifferentiable (by simp)).mdifferentiableAt)
        (hc.symm.mdifferentiableAt hx)
    have hFi : Function.Injective (fderiv Real F (c p0)) := by
      rw [hderiv _ hx0]
      exact (hi (c.symm (c p0))).comp (hc.symm.mfderiv_injective hx0)
    let L := fderiv Real F (c p0)
    let E : Qa Real (Fin 3) ≃L[Real] L.range :=
      (LinearEquiv.ofInjective L.toLinearMap hFi).toContinuousLinearEquiv
    let B := ‖(E.symm : L.range →L[Real] Qa Real (Fin 3))‖
    let m : Real := (B + 1)⁻¹
    have hB : 0 ≤ B := by
      simpa only [B] using
        (norm_nonneg (E.symm : L.range →L[Real] EuclideanSpace Real (Fin 3)))
    have hB1 : 0 < B + 1 := by linarith
    have hm : 0 < m := inv_pos.mpr hB1
    have hL (v : Qa Real (Fin 3)) : m * ‖v‖ ≤ ‖L v‖ := by
      have h := (E.symm : L.range →L[Real] Qa Real (Fin 3)).le_opNorm (E v)
      have hv : ‖v‖ ≤ B * ‖L v‖ := by
        have hE : ‖E v‖ = ‖L v‖ := rfl
        simpa only [ContinuousLinearEquiv.coe_coe, E.symm_apply_apply, hE] using h
      calc
        m * ‖v‖ = ‖v‖ / (B + 1) := by dsimp [m]; ring
        _ ≤ ‖L v‖ := (div_le_iff₀ hB1).mpr (by nlinarith [norm_nonneg (L v)])
    let a : NNReal := ⟨m / 2, (half_pos hm).le⟩
    have hFc := hF.contDiffAt (c.open_target.mem_nhds hx0)
    obtain ⟨A, hA, akM⟩ :=
      (hFc.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds
        (c := a) (Or.inr (half_pos hm))
    have hDF : Qs Real 1 (fderiv Real F) (c p0) :=
      (hF.fderiv_of_isOpen (m := 1) c.open_target
        (by simpa only [one_add_one_eq_two, Nat.cast_ofNat] using
          ENat.natCast_le_of_coe_top_le_withTop (N := (∞ : WithTop ENat)) le_rfl 2)).contDiffAt
        (c.open_target.mem_nhds hx0)
    obtain ⟨K, D, hD, zO⟩ := hDF.exists_lipschitzOnWith
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem hA hD) (c.open_target.mem_nhds hx0))
    have htarget : Metric.ball (c p0) R ⊆ c.target := fun x hx => (hball hx).2
    have jU (x y : Qa Real (Fin 3))
        (hx : x ∈ Metric.ball (c p0) R) (hy : y ∈ Metric.ball (c p0) R) :
        ‖x - y‖ ≤ (2 / m) * ‖F x - F y‖ := by
      have awd : ‖F x - F y - L (x - y)‖ ≤ (m / 2) * ‖x - y‖ :=
        akM x (hball hx).1.1 y (hball hy).1.1
      have hsum : ‖L (x - y)‖ ≤ ‖F x - F y‖ + ‖F x - F y - L (x - y)‖ := by
        calc
          ‖L (x - y)‖ = ‖(F x - F y) - (F x - F y - L (x - y))‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      have nW := hL (x - y)
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hm).mpr
      nlinarith
    have awd (x y : Qa Real (Fin 3))
        (hx : x ∈ Metric.ball (c p0) R) (hy : y ∈ Metric.ball (c p0) R) :
        ‖F y - F x - fderiv Real F x (y - x)‖ ≤ (K : Real) * ‖y - x‖ ^ 2 := by
      let H : Qa Real (Fin 3) → Qa Real (Fin N) :=
        fun z => F z - F x - fderiv Real F x (z - x)
      have acW : segment Real x y ⊆ Metric.ball (c p0) R :=
        (convex_ball _ _).segment_subset hx hy
      have hH (z : Qa Real (Fin 3)) (hz : z ∈ segment Real x y) :
          HasFDerivWithinAt H (fderiv Real F z - fderiv Real F x) (segment Real x y) z := by
        have hz' := htarget (acW hz)
        have hFz : DifferentiableAt Real F z :=
          (hF.contDiffAt (c.open_target.mem_nhds hz')).differentiableAt (by simp)
        convert! ((hFz.hasFDerivAt.sub_const (F x)).sub
          ((fderiv Real F x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x))).hasFDerivWithinAt
          using 1
      have hbound (z : Qa Real (Fin 3)) (hz : z ∈ segment Real x y) :
          ‖fderiv Real F z - fderiv Real F x‖ ≤ (K : Real) * ‖y - x‖ := by
        have hdz : ‖fderiv Real F z - fderiv Real F x‖ ≤ (K : Real) * ‖z - x‖ := by
          simpa only [dist_eq_norm] using
            zO.dist_le_mul z (hball (acW hz)).1.2 x (hball hx).1.2
        exact hdz.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) K.coe_nonneg)
      have h := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hH hbound
        (left_mem_segment Real x y) (right_mem_segment Real x y)
      simpa only [H, sub_self, map_zero, sub_zero, pow_two, mul_assoc] using h
    let U := c.source ∩ c ⁻¹' Metric.ball (c p0) (R / 2)
    let V := c.source ∩ c ⁻¹' Metric.ball (c p0) R
    let Q := c.symm '' Metric.closedBall (c p0) (R / 2)
    have hU : IsOpen U := c.isOpen_inter_preimage Metric.isOpen_ball
    have hV : IsOpen V := c.isOpen_inter_preimage Metric.isOpen_ball
    have hcb : Metric.closedBall (c p0) (R / 2) ⊆ c.target := by
      intro x hx
      apply htarget
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
    have hQ : Qg Q := (isCompact_closedBall (c p0) (R / 2)).image_of_continuousOn
      (c.symm.continuousOn.mono hcb)
    have hQV : Q ⊆ V := by
      rintro p ⟨x, hx, rfl⟩
      refine ⟨c.symm.map_source (hcb hx), ?_⟩
      change c (c.symm x) ∈ Metric.ball (c p0) R
      rw [c.right_inv (hcb hx)]
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
    have hUQ : U ⊆ Q := by
      intro p hp
      exact ⟨c p, Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hp.2)), c.left_inv hp.1⟩
    have hsep : Disjoint (e '' Q) (e '' Vᶜ) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
      exact hq ((he.injective heq) ▸ hQV hp)
    obtain ⟨delta, hdelta, hdist⟩ := Metric.exists_pos_forall_lt_edist
      (hQ.image e.continuous) ((isClosed_compl_iff.mpr hV).isCompact.image
        e.continuous).isClosed hsep
    have dB9 : 0 < (delta : Real) := hdelta
    let C0 : Real := ((K : Real) + 1) * (2 / m) ^ 2
    have hC0 : 0 < C0 := by dsimp [C0]; positivity
    let C : Real := max C0 (delta : Real)⁻¹
    have hC : 0 < C := lt_of_lt_of_le hC0 (le_max_left _ _)
    refine ⟨U, hU, ⟨hp0, by simpa using half_pos hR⟩, C, hC, ?_⟩
    intro p hp q v hv
    by_cases hq : q ∈ V
    · have hpc : c p ∈ Metric.ball (c p0) R :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hp.2) (by linarith))
      have hT : (fderiv Real F (c p)).range = aP3 e p := by
        rw [hderiv _ (c.map_source hp.1)]
        change LinearMap.range
          ((mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e (c.symm (c p))).toLinearMap.comp
            (mfderiv (𝓡 3) (𝓡 3) c.symm (c p)).toLinearMap) = _
        rw [LinearMap.range_comp_of_range_eq_top _
          (LinearMap.range_eq_top.mpr (hc.symm.mfderiv_surjective (c.map_source hp.1)))]
        rw [c.left_inv hp.1]
        rfl
      have hFp : F (c p) = e p := congrArg e (c.left_inv hp.1)
      have hFq : F (c q) = e q := congrArg e (c.left_inv hq.1)
      have hlin : inner Real v (fderiv Real F (c p) (c q - c p)) = 0 := by
        apply Submodule.inner_left_of_mem_orthogonal (K := aP3 e p) _ hv
        rw [← hT]
        exact ⟨c q - c p, rfl⟩
      have f4j := awd (c p) (c q) hpc hq.2
      rw [hFp, hFq] at f4j
      have hc' := jU (c q) (c p) hq.2 hpc
      rw [hFp, hFq] at hc'
      have hsq : ‖c q - c p‖ ^ 2 ≤ (2 / m) ^ 2 * ‖e q - e p‖ ^ 2 := by
        calc
          ‖c q - c p‖ ^ 2 ≤ ((2 / m) * ‖e q - e p‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hc' 2
          _ = _ := mul_pow _ _ _
      have hrA : ‖e q - e p - fderiv Real F (c p) (c q - c p)‖ ≤ C0 * ‖e q - e p‖ ^ 2 := by
        calc
          _ ≤ (K : Real) * ‖c q - c p‖ ^ 2 := f4j
          _ ≤ (K : Real) * ((2 / m) ^ 2 * ‖e q - e p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq K.coe_nonneg
          _ ≤ ((K : Real) + 1) * ((2 / m) ^ 2 * ‖e q - e p‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by dsimp [C0]; ring
      calc
        |inner Real v (e q - e p)| =
            |inner Real v (e q - e p - fderiv Real F (c p) (c q - c p))| := by
          congr 1
          rw [inner_sub_right v (e q - e p) (fderiv Real F (c p) (c q - c p)),
            hlin, sub_zero]
        _ ≤ ‖v‖ * ‖e q - e p - fderiv Real F (c p) (c q - c p)‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * (C0 * ‖e q - e p‖ ^ 2) := mul_le_mul_of_nonneg_left hrA (norm_nonneg _)
        _ = C0 * ‖v‖ * ‖e q - e p‖ ^ 2 := by ring
        _ ≤ C * ‖v‖ * ‖e q - e p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (sq_nonneg _)
    · have be0 := hdist (e p) ⟨p, hUQ hp, rfl⟩ (e q) ⟨q, hq, rfl⟩
      have acH : (delta : Real) < ‖e q - e p‖ := by
        simpa only [edist_dist, ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg delta.coe_nonneg,
          dist_comm (e p) (e q), dist_eq_norm] using be0
      have afR : ‖e q - e p‖ ≤ (delta : Real)⁻¹ * ‖e q - e p‖ ^ 2 := by
        rw [inv_mul_eq_div]
        apply (le_div_iff₀ dB9).mpr
        nlinarith [norm_nonneg (e q - e p)]
      calc
        |inner Real v (e q - e p)| ≤ ‖v‖ * ‖e q - e p‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * ((delta : Real)⁻¹ * ‖e q - e p‖ ^ 2) :=
          mul_le_mul_of_nonneg_left afR (norm_nonneg _)
        _ = (delta : Real)⁻¹ * ‖v‖ * ‖e q - e p‖ ^ 2 := by ring
        _ ≤ C * ‖v‖ * ‖e q - e p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (sq_nonneg _)
  choose U hUo hUc C hC hbound using hlocal
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun p _ => Set.mem_iUnion.mpr ⟨p, hUc p⟩)
  have j4 : ∃ D : Real, 0 < D ∧ ∀ i ∈ t, C i ≤ D := by
    clear ht
    induction t using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert i t hi ih =>
        obtain ⟨D, hD, hDt⟩ := ih
        refine ⟨max D (C i), lt_of_lt_of_le hD (le_max_left _ _), ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact le_max_right _ _
        · exact (hDt j hj).trans (le_max_left _ _)
  obtain ⟨D, hD, j4⟩ := j4
  refine ⟨D, hD, ?_⟩
  intro p q v hv
  obtain ⟨i, hi, hp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  exact (hbound i p hp q v hv).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (j4 i hi) (norm_nonneg _)) (sq_nonneg _))
theorem qAX
    (e : C(M, Qa Real (Fin N)))
    (hs : ContMDiff (𝓡 3) (𝓘(Real, Qa Real (Fin N))) ∞ e)
    (z : Qa Real (Fin N)) (p : M)
    (hp : ∀ q : M, dist z (e p) ≤ dist z (e q)) :
    z - e p ∈ (aP3 e p)ᗮ := by
  let c := chartAt (Qa Real (Fin 3)) p
  let F : Qa Real (Fin 3) → Qa Real (Fin N) := e ∘ c.symm
  have hpc : p ∈ c.source := mem_chart_source _ _
  have hcp : c p ∈ c.target := c.map_source hpc
  have hc : c.MDifferentiable (𝓡 3) (𝓡 3) := mdifferentiable_chart p
  have hFd : DifferentiableAt Real F (c p) :=
    ((hs.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡 3) (x := p))).contDiffOn.contDiffAt
      (c.open_target.mem_nhds hcp)).differentiableAt (by simp)
  have hderiv : fderiv Real F (c p) =
      (mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e (c.symm (c p))).comp
        (mfderiv (𝓡 3) (𝓡 3) c.symm (c p)) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp _ ((hs.mdifferentiable (by simp)).mdifferentiableAt)
      (hc.symm.mdifferentiableAt hcp)
  have hT : (fderiv Real F (c p)).range = aP3 e p := by
    rw [hderiv]
    change LinearMap.range
      ((mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e (c.symm (c p))).toLinearMap.comp
        (mfderiv (𝓡 3) (𝓡 3) c.symm (c p)).toLinearMap) = _
    rw [LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (hc.symm.mfderiv_surjective hcp)), c.left_inv hpc]
    rfl
  have hFp : F (c p) = e p := congrArg e (c.left_inv hpc)
  have hmin : IsLocalMin (fun x => ‖z - F x‖ ^ 2) (c p) := by
    apply Filter.Eventually.of_forall
    intro x
    have h := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hp (c.symm x))
    simpa only [F, Function.comp_apply, dist_eq_norm, c.left_inv hpc] using h
  have hzero := hmin.hasFDerivAt_eq_zero ((hasFDerivAt_const z (c p)).sub hFd.hasFDerivAt).norm_sq
  rw [← hT, Submodule.mem_orthogonal']
  rintro v ⟨w, rfl⟩
  have hw := DFunLike.congr_fun hzero w
  have hw' : 2 * inner Real (z - F (c p)) (-(fderiv Real F (c p) w)) = 0 := by
    simpa only [ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
      Pi.sub_apply, zero_apply, zero_sub, neg_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat] using hw
  rw [hFp, inner_neg_right] at hw'
  change inner Real (z - e p) (fderiv Real F (c p) w) = 0
  linarith only [hw']
end Poincare.Topology
end
end
section
noncomputable section
open scoped BigOperators Manifold ContDiff Topology
universe u
namespace Poincare.Topology
set_option maxHeartbeats 6000000 in
theorem zYB
    {N : Nat} (hN : 3 < N) {M : Type u} [Qb M]
    [Qm (Qa Real (Fin 3)) M]
    [Qq (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
    (e : C(M, Qa Real (Fin N)))
    (hs : ContMDiff (𝓡 3) (𝓘(Real, Qa Real (Fin N))) ∞ e)
    (he : _root_.Topology.IsClosedEmbedding e)
    (hi : ∀ p : M, Function.Injective
      (mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e p))
    (hmax : Real) (iJJ : 0 < hmax) :
    ∃ h : Real, 0 < h ∧ h < hmax ∧ ∃ B : Nat, 0 < B ∧
    ∃ w : (Fin N → Int) → Qa Real (Fin N),
    ∃ H : Qa Real (Fin N) ≃ₜ Qa Real (Fin N),
    ∃ K : Geometry.SimplicialComplex Real (Qa Real (Fin N)),
      Set.Finite {z | w z ≠ by7 h z} ∧
      (∀ z, dist (w z) (by7 h z) ≤ b2R N * h) ∧
      (∀ z, H (by7 h z) = w z) ∧
      (∀ x, dist (H x) x ≤ b2R N * h) ∧
      LipschitzWith (1 / 4 : NNReal) (fun x => H x - x) ∧
      (∀ z pi, ∃ A : Qa Real (Fin N) →ᵃ[Real]
          Qa Real (Fin N),
        ∀ x ∈ convexHull Real (bhV (N := N) h z pi :
          Set (Qa Real (Fin N))), H x = A x) ∧
      K.faces = {s | ∃ t ∈ dsz h B, s = t.image H} ∧
      Set.Finite K.faces ∧
      (∀ x, Metric.infDist x (Set.range e) ≤ 10 * (N + 1 : Real) * h →
        x ∈ K.space) ∧
      (∀ s ∈ K.faces, s.card ≤ N + 1 ∧
        Metric.diam (convexHull Real (s : Set (Qa Real (Fin N)))) ≤
          2 * (N + 1 : Real) * h ∧
        (2 ≤ s.card → ∀ v ∈ s,
          h / 4 ≤ Metric.infDist v
            (affineSpan Real ((s.erase v : Finset (Qa Real (Fin N))) :
              Set (Qa Real (Fin N))) : Set (Qa Real (Fin N))))) ∧
      (∀ v ∈ K.vertices,
        Set.ncard {s | s ∈ K.faces ∧ v ∈ s} ≤ dHg N) ∧
      (∀ s ∈ K.faces, s.card + 3 ≤ N →
        ∀ x ∈ convexHull Real (s : Set (Qa Real (Fin N))),
          brC N (N - 4) * h < Metric.infDist x (Set.range e)) := by
  classical
  let E := Qa Real (Fin N)
  let S : Set E := Set.range e
  let L : Real := N + 1
  let rho := b2R N
  let nu := dWO N
  let A := rho * nu
  let b := brC N
  have hL : 1 ≤ L := by
    have hn : (0 : Real) ≤ N := Nat.cast_nonneg N
    dsimp [L]
    linarith
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have jD : 0 < rho := by dsimp [rho, b2R]; positivity
  have h7U : rho ≤ 1 / 16 := by
    change 1 / (16 * L) ≤ 1 / 16
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hnu : 0 < nu := by dsimp [nu, dWO]; positivity
  have zYC : nu ≤ 1 / 4 := by
    change 1 / (4 * L ^ 2 * (dHg N + 1 : Real)) ≤ 1 / 4
    have hj : (1 : Real) ≤ dHg N + 1 := by
      have : (0 : Real) ≤ dHg N := by positivity
      linarith
    have hsq : 1 ≤ L ^ 2 := by nlinarith
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have hp := mul_le_mul hsq hj (by norm_num : (0 : Real) ≤ 1) (sq_nonneg L)
    nlinarith
  have hA : 0 < A := mul_pos jD hnu
  have hA' : A ≤ 1 / 64 := by
    have hh := mul_le_mul h7U zYC hnu.le (by norm_num)
    norm_num at hh
    exact hh
  have hb (r : Nat) : b r = (A / 2) * (A / (8 * L)) ^ r := rfl
  have hbpos (r : Nat) : 0 < b r := by rw [hb]; positivity
  have hratio : A / (8 * L) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have eZk {r s : Nat} (hrs : r ≤ s) : b s ≤ b r := by
    rw [hb, hb]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) hratio hrs) (by positivity)
  have aDA : b 0 = A / 2 := by rw [hb]; simp
  have g7I (r : Nat) : b r ≤ A / 2 := by simpa [aDA] using eZk (Nat.zero_le r)
  have msw (r : Nat) : b (r + 1) = b r * A / (8 * L) := by
    rw [hb, hb, pow_succ]
    ring
  let epsilon : NNReal := ⟨b (N - 4) / (1000 * L), by
    exact (div_pos (hbpos (N - 4)) (by positivity)).le⟩
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    exact div_pos (hbpos (N - 4)) (by positivity)
  obtain ⟨R, hR, hg⟩ := qAR e hs he hi epsilon hepsilon
  let h := min hmax (R / (13 * L)) / 2
  have hh : 0 < h := by dsimp [h]; positivity
  have zYD : h < hmax := by
    have jCu := min_le_left hmax (R / (13 * L))
    dsimp [h]
    linarith
  let delta := L * h
  have qAS : 0 < delta := mul_pos hLp hh
  have cQ : 12 * delta < R := by
    have jCu := min_le_right hmax (R / (13 * L))
    have hhh : h ≤ R / (13 * L) / 2 := by dsimp [h]; linarith
    have hmul := (le_div_iff₀ (by positivity : (0 : Real) < 13 * L)).mp
      (show 2 * h ≤ R / (13 * L) by linarith)
    dsimp [delta]
    nlinarith
  have aJy : rho * h < delta := by dsimp [delta]; nlinarith
  have afvW : delta + 2 * (rho * h) < 2 * delta := by dsimp [delta]; nlinarith
  have fMj (r : Nat) : b r * h < delta := by
    have hb' := g7I r
    dsimp [delta]
    nlinarith
  let err := b (N - 4) * h / 100
  have afvX : 0 < err := by
    dsimp [err]
    exact div_pos (mul_pos (hbpos (N - 4)) hh) (by norm_num)
  have oQ : (epsilon : Real) * (7 * delta) ≤ err := by
    have heq : (epsilon : Real) * (7 * delta) = (7 / 1000 : Real) * (b (N - 4) * h) := by
      change (b (N - 4) / (1000 * L)) * (7 * (L * h)) = _
      field_simp [hLp.ne']
    rw [heq]
    dsimp [err]
    nlinarith [mul_pos (hbpos (N - 4)) hh]
  have hSne : S.Nonempty := Set.range_nonempty e
  have hSc : Qg S := isCompact_range e.continuous
  let P (p : M) : AffineSubspace Real E := AffineSubspace.mk' (e p) (aP3 e p)
  have r7 (p : M) :
      (∀ q : E, dist q (e p) < 6 * delta →
        Metric.infDist q S ≤ Metric.infDist q (P p : Set E) + err) ∧
      (∀ y : M, dist (e y) (e p) < 7 * delta → ∀ x : E,
        Metric.infDist x (P p : Set E) ≤ dist x (e y) + err) := by
    obtain ⟨g, hsource, aLD, jU, ccH, hcover⟩ := hg p
    let T := aP3 e p
    have hzero : (0 : T) ∈ g.source := by
      rw [hsource]
      simpa using (show (0 : Real) < 2 * R by positivity)
    have yJ (v : T) (hv : v ∈ g.source) :
        ‖e (g v) - e p - (v : E)‖ ≤ (epsilon : Real) * ‖v‖ := by
      simpa [aLD] using ccH.dist_le_mul v hv 0 hzero
    have hnorm (q : E) : ‖T.orthogonalProjectionOnto (q - e p)‖ ≤ dist q (e p) := by
      calc
        ‖T.orthogonalProjectionOnto (q - e p)‖ ≤ ‖q - e p‖ :=
          T.norm_orthogonalProjectionOnto_apply_le (q - e p)
        _ = dist q (e p) := (dist_eq_norm q (e p)).symm
    have r8 (q : E) : (EuclideanGeometry.orthogonalProjection (P p) q : E) =
        e p + (T.orthogonalProjectionOnto (q - e p) : E) := by
      simpa [P, T, AffineSubspace.direction_mk', vsub_eq_sub, vadd_eq_add, add_comm] using
        EuclideanGeometry.orthogonalProjection_apply_mem (P p)
          (p := q) (x := e p)
          (AffineSubspace.self_mem_mk' (e p) (aP3 e p))
    have qAT (v : T) (hv : v ∈ g.source) :
        dist (e p + (v : E)) (e (g v)) ≤ (epsilon : Real) * ‖v‖ := by
      calc
        dist (e p + (v : E)) (e (g v)) = ‖e (g v) - e p - (v : E)‖ := by
          rw [dist_comm, dist_eq_norm]
          congr 1
          abel
        _ ≤ _ := yJ v hv
    constructor
    · intro q hq
      let v := T.orthogonalProjectionOnto (q - e p)
      have aB7 : ‖v‖ < 6 * delta := (hnorm q).trans_lt hq
      have hv : v ∈ g.source := by rw [hsource, Metric.mem_ball, dist_zero_right]; linarith
      have hd := qAT v hv
      have hd' : dist (e p + (v : E)) (e (g v)) ≤ err :=
        hd.trans ((mul_le_mul_of_nonneg_left (by linarith : ‖v‖ ≤ 7 * delta)
          (NNReal.coe_nonneg epsilon)).trans oQ)
      have kJg : dist q (e p + (v : E)) = Metric.infDist q (P p : Set E) := by
        rw [← r8 q]
        exact EuclideanGeometry.dist_orthogonalProjection_eq_infDist (P p) q
      calc
        Metric.infDist q S ≤ dist q (e (g v)) := Metric.infDist_le_dist_of_mem ⟨g v, rfl⟩
        _ ≤ dist q (e p + (v : E)) + dist (e p + (v : E)) (e (g v)) := dist_triangle _ _ _
        _ ≤ Metric.infDist q (P p : Set E) + err := by rw [kJg]; linarith
    · intro y hy x
      have hyt : y ∈ g.target := hcover y (by linarith)
      let v := g.symm y
      have hv : v ∈ g.source := g.map_target hyt
      have hgv : g v = y := g.right_inv hyt
      have hcv : T.orthogonalProjectionOnto (e y - e p) = v := by
        simpa only [hgv] using jU v hv
      have aB7 : ‖v‖ < 7 * delta := by rw [← hcv]; exact (hnorm (e y)).trans_lt hy
      have hd : dist (e p + (v : E)) (e y) ≤ err := by
        rw [← hgv]
        exact (qAT v hv).trans ((mul_le_mul_of_nonneg_left aB7.le
          (NNReal.coe_nonneg epsilon)).trans oQ)
      have hmem : e p + (v : E) ∈ P p := by
        change e p + (v : E) - e p ∈ T
        simp
      calc
        Metric.infDist x (P p : Set E) ≤ dist x (e p + (v : E)) :=
          Metric.infDist_le_dist_of_mem hmem
        _ ≤ dist x (e y) + dist (e y) (e p + (v : E)) := dist_triangle _ _ _
        _ ≤ dist x (e y) + err := by rw [dist_comm (e y)]; linarith
  obtain ⟨R0, hR0, cYx⟩ := hSc.isBounded.subset_closedBall_lt 0 (0 : E)
  let lattice : Set E := Set.range (by7 (N := N) h)
  let active : Set E := {v | v ∈ lattice ∧ Metric.infDist v S < 3 * delta}
  have aij (z : Fin N → Int) :
      by7 h z ∈ bhV h z (Equiv.refl (Fin N)) := by
    apply Finset.mem_image.mpr
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
    change bgf h z (Equiv.refl (Fin N)) ⟨0, by omega⟩ = _
    simp [bgf, by7]
  have zYE : active.Finite := by
    let C := {q : (Fin N → Int) × Equiv.Perm (Fin N) |
      (convexHull Real (bhV h q.1 q.2 : Set E) ∩
        Metric.closedBall (0 : E) (R0 + 3 * delta)).Nonempty}
    have hC : C.Finite := j8S h hh 0 (R0 + 3 * delta)
    have hunion : (⋃ q ∈ C, (bhV h q.1 q.2 : Set E)).Finite :=
      hC.biUnion (fun q _ => (bhV h q.1 q.2).finite_toSet)
    apply hunion.subset
    rintro v ⟨⟨z, rfl⟩, hv⟩
    obtain ⟨q, hq, hd⟩ := (Metric.infDist_lt_iff hSne).mp hv
    have hqn : dist q 0 ≤ R0 := cYx hq
    have hvn : by7 h z ∈ Metric.closedBall (0 : E) (R0 + 3 * delta) := by
      rw [Metric.mem_closedBall]
      have ht := dist_triangle (by7 h z) q 0
      linarith
    have hcell : (z, Equiv.refl (Fin N)) ∈ C :=
      ⟨by7 h z, subset_convexHull Real _ (aij z), hvn⟩
    exact Set.mem_iUnion.mpr ⟨(z, Equiv.refl (Fin N)), Set.mem_iUnion.mpr ⟨hcell, aij z⟩⟩
  let V := zYE.toFinset
  have hV (v : E) : v ∈ V ↔ v ∈ lattice ∧ Metric.infDist v S < 3 * delta := by
    simp only [V, Set.Finite.mem_toFinset, active, Set.mem_ofPred_eq]
  let Face (s : Finset E) : Prop := s.Nonempty ∧ ∃ z pi, s ⊆ bhV h z pi
  have agu {s : Finset E} (hsf : Face s) {v : E} (hv : v ∈ s) : v ∈ lattice := by
    obtain ⟨z, pi, hsub⟩ := hsf.2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hsub hv)
    exact ⟨fun i => z i + if (pi.symm i).val < k.val then 1 else 0, rfl⟩
  have hdist {s : Finset E} (hsf : Face s) {v w : E} (hv : v ∈ s) (hw : w ∈ s) :
      dist v w ≤ delta := by
    obtain ⟨z, pi, hsub⟩ := hsf.2
    exact (Metric.dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull Real).isBounded
      (subset_convexHull Real _ hv) (subset_convexHull Real _ hw)).trans
      (f4i h hh z pi s hsf.1 hsub).2.2.1
  have hdiam (f : E → E) (hf : ∀ v ∈ lattice, dist (f v) v ≤ rho * h)
      {s : Finset E} (hsf : Face s) {x y : E}
      (hx : x ∈ convexHull Real (s.image f : Set E))
      (hy : y ∈ convexHull Real (s.image f : Set E)) : dist x y < 2 * delta := by
    obtain ⟨x', hx', y', hy', hxy⟩ := convexHull_exists_dist_ge2 hx hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy'
    have hv' := hf v (agu hsf hv)
    have hw' := hf w (agu hsf hw)
    have hd := hdist hsf hv hw
    have ht1 := dist_triangle (f v) v (f w)
    have ht2 := dist_triangle v w (f w)
    rw [dist_comm w (f w)] at ht2
    linarith
  have acH (f : E → E) (hfix : ∀ v, v ∉ V → f v = v)
      (hf : ∀ v ∈ lattice, dist (f v) v ≤ rho * h)
      {s : Finset E} (hsf : Face s) {a : E} (ha : a ∈ s) (dfr : a ∉ V)
      (x : E) (hx : x ∈ convexHull Real (s.image f : Set E)) (r : Nat) :
      b r * h < Metric.infDist x S := by
    have ha' : 3 * delta ≤ Metric.infDist a S := by
      by_contra hh'
      exact dfr ((hV a).mpr ⟨agu hsf ha, lt_of_not_ge hh'⟩)
    have haim : a ∈ convexHull Real (s.image f : Set E) := by
      apply subset_convexHull Real _
      exact Finset.mem_image.mpr ⟨a, ha, hfix a dfr⟩
    have hd := hdiam f hf hsf hx haim
    have hi' := Metric.infDist_le_infDist_add_dist (s := S) (x := a) (y := x)
    rw [dist_comm a x] at hi'
    have hb' := fMj r
    linarith
  have aE3 (p : M) (r : Nat) (hr : r ≤ N - 4) (x : E)
      (hx : dist x (e p) < 6 * delta)
      (hxp : (3 / 2 : Real) * b r * h ≤ Metric.infDist x (P p : Set E)) :
      b r * h < Metric.infDist x S := by
    obtain ⟨q, ⟨y, rfl⟩, hq⟩ := hSc.exists_infDist_eq_dist hSne x
    by_cases iJ : dist x (e y) < delta
    · have hyp : dist (e y) (e p) < 7 * delta := by
        have ht := dist_triangle (e y) x (e p)
        rw [dist_comm (e y) x] at ht
        linarith
      have hb' := (r7 p).2 y hyp x
      have zL : err ≤ b r * h / 100 := by
        dsimp [err]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (eZk hr) hh.le) (by norm_num)
      rw [hq]
      nlinarith [mul_pos (hbpos r) hh]
    · rw [hq]
      exact (fMj r).trans_le (le_of_not_gt iJ)
  have hind : ∀ U : Finset E, U ⊆ V → ∃ f : E → E,
      (∀ v, v ∉ U → f v = v) ∧
      (∀ v ∈ lattice, dist (f v) v ≤ rho * h) ∧
      (∀ s : Finset E, Face s → (∀ v ∈ s, v ∈ V → v ∈ U) → s.card + 3 ≤ N →
        ∀ x ∈ convexHull Real (s.image f : Set E), b (s.card - 1) * h < Metric.infDist x S) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨id, by simp, ?_, ?_⟩
      · intro v _
        exact (dist_self v).le.trans (mul_pos jD hh).le
      · intro s hsf hcomp _ x hx
        obtain ⟨a, ha⟩ := hsf.1
        have dfr : a ∉ V := fun hh' => Finset.notMem_empty a (hcomp a ha hh')
        exact acH id (by simp)
          (by intro v _; exact (dist_self v).le.trans (mul_pos jD hh).le)
          hsf ha dfr x hx (s.card - 1)
    | @insert v U hvU ih =>
      intro hins
      have hU : U ⊆ V := fun a ha => hins (Finset.mem_insert_of_mem ha)
      have hvV : v ∈ V := hins (Finset.mem_insert_self v U)
      obtain ⟨f, hfix, hf, aSe⟩ := ih hU
      obtain ⟨q, ⟨p, rfl⟩, hvp⟩ := (Metric.infDist_lt_iff hSne).mp ((hV v).mp hvV).2
      let F : Set (Finset E) := {s | Face s ∧ v ∈ s ∧ s.card + 3 ≤ N ∧
        ∀ a ∈ s, a ≠ v → a ∈ U}
      let star : Set (Finset E) := {s | s.Nonempty ∧ v ∈ s ∧ ∃ z pi, s ⊆ bhV h z pi}
      have ab8 := mxw h hh v
      have gPa : F ⊆ star := fun s hs' => ⟨hs'.1.1, hs'.2.1, hs'.1.2⟩
      have zYF : F.Finite := ab8.1.subset gPa
      let : Fintype F := zYF.fintype
      let m := Fintype.card F
      let ix : Fin m ≃ F := (Fintype.equivFin F).symm
      have hm : m ≤ dHg N := by
        change Fintype.card F ≤ _
        rw [Set.fintypeCard_eq_ncard]
        exact (Set.ncard_le_ncard gPa ab8.1).trans ab8.2
      let Q (s : Finset E) := (s.erase v).image f
      let Ps (s : Finset E) : AffineSubspace Real E := AffineSubspace.mk' (e p)
        (aP3 e p ⊔ Submodule.span Real (Q s |>.image (fun q => q - e p) : Set E))
      have hPP (s : Finset E) : P p ≤ Ps s :=
        (AffineSubspace.mk'_le_mk'_iff (e p)).mpr le_sup_left
      have hQP (s : Finset E) (q : E) (hq : q ∈ Q s) : q ∈ Ps s := by
        change q - e p ∈ aP3 e p ⊔ _
        apply Submodule.mem_sup_right
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
      have hdim (s : Finset E) (hs' : s ∈ F) : Module.finrank Real (Ps s).direction < N := by
        have hcard : (s.erase v).card = s.card - 1 := Finset.card_erase_of_mem hs'.2.1
        have gPb : (Q s).card ≤ s.card - 1 := by
          exact (Finset.card_image_le).trans hcard.le
        have hspan : Module.finrank Real
            (Submodule.span Real ((Q s).image (fun q => q - e p) : Set E)) ≤ (Q s).card :=
          (finrank_span_finset_le_card (R := Real) _).trans Finset.card_image_le
        have hrank := Submodule.finrank_add_le_finrank_add_finrank
          (aP3 e p)
          (Submodule.span Real ((Q s).image (fun q => q - e p) : Set E))
        rw [mxx e p (hi p)] at hrank
        have ca2 := hs'.2.2.1
        let D : Submodule Real E := aP3 e p ⊔ Submodule.span Real
          ((Q s).image (fun q => q - e p) : Set E)
        have afvY : Module.finrank Real D ≤ 3 + (Q s).card := by
          dsimp [D]
          exact hrank.trans (by
            simpa [add_comm] using (Nat.add_le_add_left hspan 3))
        have hdir : Module.finrank Real D < N := by
          omega
        change Module.finrank Real (AffineSubspace.mk' (e p) D).direction < N
        rw [AffineSubspace.direction_mk']
        exact hdir
      obtain ⟨a, ha, kO⟩ := zYG (by omega : 0 < N)
        v (rho * h) (mul_pos jD hh) (fun i : Fin m => Ps (ix i).val)
        (fun _ => AffineSubspace.mk'_nonempty _ _) (fun i => hdim _ (ix i).property)
      let wv := cv6 v (rho * h) a
      have hwv : dist wv v < rho * h := ha
      have hsep (s : Finset E) (hs' : s ∈ F) : A * h < Metric.infDist wv (Ps s : Set E) := by
        have hden : A * h ≤ rho * h / (4 * L ^ 2 * (m + 1 : Real)) := by
          have hm' : (m : Real) ≤ dHg N := by exact_mod_cast hm
          calc
            A * h = rho * h / (4 * L ^ 2 * (dHg N + 1 : Real)) := by
              dsimp [A, nu, dWO, L]
              ring
            _ ≤ _ := div_le_div_of_nonneg_left (mul_pos jD hh).le (by positivity)
              (by gcongr)
        have hi' := kO (ix.symm ⟨s, hs'⟩)
        simpa only [Equiv.apply_symm_apply] using hden.trans_lt hi'
      let f' : E → E := Function.update f v wv
      have hfv : f' v = wv := by simp [f']
      have cYt (a : E) (ha : a ∉ insert v U) : f' a = a := by
        have hav : a ≠ v := by intro h'; apply ha; simp [h']
        have haU : a ∉ U := fun h' => ha (Finset.mem_insert_of_mem h')
        simpa [f', hav] using hfix a haU
      have hf' : ∀ a ∈ lattice, dist (f' a) a ≤ rho * h := by
        intro a ha
        by_cases hav : a = v
        · subst a
          simpa only [hfv] using hwv.le
        · simpa [f', hav] using hf a ha
      refine ⟨f', cYt, hf', ?_⟩
      intro s hsf hcomp hsc x hx
      by_cases hall : ∀ a ∈ s, a ∈ V
      · by_cases hsv : v ∈ s
        · have hsF : s ∈ F := by
            refine ⟨hsf, hsv, hsc, ?_⟩
            intro a ha hav
            exact (Finset.mem_insert.mp (hcomp a ha (hall a ha))).resolve_left hav
          have aoW : (s.erase v).image f' = Q s := by
            apply Finset.image_congr
            intro a ha
            exact Function.update_of_ne (Finset.mem_erase.mp ha).1 wv f
          have himage : s.image f' = insert wv (Q s) := by
            conv_lhs => rw [← Finset.insert_erase hsv]
            rw [Finset.image_insert, aoW, hfv]
          have a1B : (Q s : Set E) ⊆ (s.image f' : Set E) := by
            rw [himage]
            exact Finset.subset_insert _ _
          have gqp : wv ∈ convexHull Real (s.image f' : Set E) := by
            apply subset_convexHull Real _
            exact Finset.mem_image.mpr ⟨v, hsv, hfv⟩
          have iJ (y : E) (hy : y ∈ convexHull Real (s.image f' : Set E)) :
              dist y (e p) < 6 * delta := by
            have hd := hdiam f' hf' hsf hy gqp
            have ht1 := dist_triangle y wv (e p)
            have ht2 := dist_triangle wv v (e p)
            linarith
          apply aE3 p (s.card - 1) (by omega) x (iJ x hx)
          by_cases heq : (s.erase v).Nonempty
          · have bM5 : (s.erase v).card = s.card - 1 := Finset.card_erase_of_mem hsv
            have hr : 0 < s.card - 1 := by have := Finset.card_pos.mpr heq; omega
            have zYH : Face (s.erase v) := by
              obtain ⟨z, pi, hsub⟩ := hsf.2
              exact ⟨heq, z, pi, (Finset.erase_subset v s).trans hsub⟩
            have j8T : b (N - 4) ≤ b ((s.card - 1) - 1) := eZk (by omega)
            have zYI : ∀ q ∈ convexHull Real (Q s : Set E),
                (2 / 3 : Real) * b ((s.card - 1) - 1) * h ≤ Metric.infDist q (P p : Set E) := by
              intro q hq
              have zYJ := aSe (s.erase v) zYH
                (fun a ha _ => hsF.2.2.2 a (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1)
                (by omega) q hq
              rw [bM5] at zYJ
              have hqn := iJ q (convexHull_mono a1B hq)
              have yI := (r7 p).1 q hqn
              have zL : err ≤ b ((s.card - 1) - 1) * h / 100 := by
                dsimp [err]
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right j8T hh.le) (by norm_num)
              nlinarith [mul_pos (hbpos ((s.card - 1) - 1)) hh]
            have hj := zYK (P p) (Ps s)
              (AffineSubspace.mk'_nonempty _ _) (hPP s) (Q s) (heq.image f) (hQP s)
              wv ((2 / 3 : Real) * b ((s.card - 1) - 1) * h) (A * h) (2 * delta)
              (mul_pos (mul_pos (by norm_num) (hbpos _)) hh)
              (mul_pos hA hh) (by nlinarith) zYI (hsep s hsF).le
              (fun q hq => (hdiam f' hf' hsf gqp (convexHull_mono a1B hq)).le)
              x (by simpa only [himage] using hx)
            have hrec : b (s.card - 1) * (8 * L) = b ((s.card - 1) - 1) * A := by
              have hh' := msw ((s.card - 1) - 1)
              rw [Nat.sub_add_cancel hr] at hh'
              exact (eq_div_iff (by positivity)).mp hh'
            have hAh : A * h ≤ delta := by dsimp [delta]; nlinarith
            have hprod : 0 ≤ b (s.card - 1) * L * h ^ 2 := by
              exact mul_nonneg (mul_nonneg (hbpos _).le hLp.le) (sq_nonneg h)
            have hjoin : (3 / 2 : Real) * b (s.card - 1) * h ≤
                ((2 / 3 : Real) * b ((s.card - 1) - 1) * h) * (A * h) /
                  (2 * delta + A * h) := by
              apply (le_div_iff₀ (by positivity)).mpr
              calc
                    (3 / 2 : Real) * b (s.card - 1) * h * (2 * delta + A * h) ≤
                    (3 / 2 : Real) * b (s.card - 1) * h * (3 * delta) := by
                      apply mul_le_mul_of_nonneg_left
                      · linarith
                      · exact mul_nonneg (mul_nonneg (by norm_num) (hbpos _).le) hh.le
                _ = (9 / 2 : Real) * (b (s.card - 1) * L * h ^ 2) := by dsimp [delta]; ring
                _ ≤ (16 / 3 : Real) * (b (s.card - 1) * L * h ^ 2) := by nlinarith
                _ = (2 / 3 : Real) * (b (s.card - 1) * (8 * L)) * h ^ 2 := by ring
                _ = ((2 / 3 : Real) * b ((s.card - 1) - 1) * h) * (A * h) := by rw [hrec]; ring
            exact hjoin.trans hj
          · have bM5 : s.erase v = ∅ := Finset.not_nonempty_iff_eq_empty.mp heq
            have hsone : s = {v} := by simpa [bM5] using
              (Finset.insert_erase      hsv).symm
            have hQ : Q s = ∅ := by simp [Q, bM5]
            have hxw : x = wv := by simpa [himage, hQ] using hx
            have hps : Ps s = P p := by simp [Ps, hQ, P]
            have hse := hsep s hsF
            rw [hps] at hse
            rw [hxw, hsone]
            simp only [Finset.card_singleton, Nat.sub_self, aDA]
            nlinarith [mul_pos hA hh]
        · have hcomp' : ∀ a ∈ s, a ∈ V → a ∈ U := by
            intro a ha haV
            have hav : a ≠ v := by intro hh'; subst a; exact hsv ha
            exact (Finset.mem_insert.mp (hcomp a ha haV)).resolve_left hav
          have himage : s.image f' = s.image f := by
            apply Finset.image_congr
            intro a ha
            have hav : a ≠ v := fun hav => hsv (hav ▸ ha)
            exact Function.update_of_ne hav wv f
          exact aSe s hsf hcomp' hsc x (by simpa only [himage] using hx)
      · push Not at hall
        obtain ⟨a, ha, dfr⟩ := hall
        exact acH f' (fun a ha => cYt a (fun ha' => ha (hins ha'))) hf' hsf ha dfr x hx
          (s.card - 1)
  obtain ⟨f, hfix, hf, aSe⟩ := hind V le_rfl
  let w (z : Fin N → Int) := f (by7 h z)
  have hgp : Function.Injective (by7 (N := N) h) := by
    intro z z' heq
    funext i
    have heq' := congrArg (fun x : E => x i) heq
    change h * (z i : Real) = h * (z' i : Real) at heq'
    exact_mod_cast (mul_left_cancel₀ hh.ne' heq')
  have hsupport : Set.Finite {z | w z ≠ by7 h z} := by
    apply (Set.Finite.preimage hgp.injOn V.finite_toSet).subset
    intro z hz
    by_contra hnot
    exact hz (hfix (by7 h z) hnot)
  have hw : ∀ z, dist (w z) (by7 h z) ≤ b2R N * h :=
    fun z => hf _ ⟨z, rfl⟩
  obtain ⟨H, hHw, hHd, hHl, hHa⟩ := zYL h hh w hw
  obtain ⟨B, hB⟩ := exists_nat_gt (max (1 : Real) ((R0 + 11 * delta) / h))
  have hBp : 0 < B := by
    have hb' : (1 : Real) < B := (le_max_left _ _).trans_lt hB
    exact_mod_cast (lt_trans zero_lt_one hb')
  have afvZ : R0 + 11 * delta < (B : Real) * h :=
    (div_lt_iff₀ hh).mp ((le_max_right _ _).trans_lt hB)
  obtain ⟨K, hKf, hKfin, hKs, eZl, c2b⟩ :=
    zYM h hh B hBp H hHl hHa
  refine ⟨h, hh, zYD, B, hBp, w, H, K, hsupport, hw, hHw, hHd, hHl, hHa,
    hKf, hKfin, ?_, eZl, c2b, ?_⟩
  · intro x hx
    change Metric.infDist x S ≤ 10 * L * h at hx
    obtain ⟨q, hq, hqx⟩ := hSc.exists_infDist_eq_dist hSne x
    have hqn : dist q 0 ≤ R0 := cYx hq
    have hxn : dist x 0 ≤ R0 + 10 * delta := by
      have ht := dist_triangle x q 0
      dsimp [delta]
      rw [hqx] at hx
      linarith
    let y := H.symm x
    have hyx : H y = x := H.apply_symm_apply x
    have hxy : dist x y ≤ rho * h := by simpa only [hyx] using hHd y
    have hyn : ‖y‖ < (B : Real) * h := by
      have ht := dist_triangle y x 0
      rw [dist_comm y x, dist_zero_right y] at ht
      linarith
    rw [hKs]
    refine ⟨y, ?_, hyx⟩
    intro i
    have hi' : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    exact ⟨by have := (abs_le.mp (hi'.trans hyn.le)).1; linarith,
      (abs_le.mp (hi'.trans hyn.le)).2⟩
  · intro s hsK hsc x hx
    rw [hKf] at hsK
    obtain ⟨t, ht, rfl⟩ := hsK
    obtain ⟨htne, z, pi, _, htsub⟩ := ht
    have htf : Face t := ⟨htne, z, pi, htsub⟩
    have himage : t.image H = t.image f := by
      apply Finset.image_congr
      intro a ha
      obtain ⟨z', rfl⟩ := agu htf ha
      exact hHw z'
    have hcard : (t.image H).card = t.card := Finset.card_image_of_injective t H.injective
    rw [hcard] at hsc
    have zYN := aSe t htf (by intro a _ ha; exact ha) hsc x
      (by simpa only [himage] using hx)
    exact (mul_le_mul_of_nonneg_right (eZk (by omega : t.card - 1 ≤ N - 4))
      hh.le).trans_lt zYN
end Poincare.Topology
end
end
section
open scoped BigOperators
open Set
noncomputable section
universe u v
namespace Poincare.Topology
def bQA {V : Type u} [Fintype V] (z : V → Real) : Finset V :=
  Finset.univ.filter (fun v => z v ≠ 0)
theorem dWQ {V : Type u} [Fintype V]
    (z : V → Real) (v : V) : v ∈ bQA z ↔ z v ≠ 0 := by
  simp [bQA]
def eft {V : Type u} [Fintype V]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V) : Set (V → Real) :=
  {z | z ∈ stdSimplex Real V ∧ bQA z ⊆ s ∧ A z = 0}
abbrev dWR {V : Type u} [Fintype V]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V) :=
  {t : Finset V // ∃ z ∈ eft A s, bQA z = t}
def gPi {V : Type u} [Fintype V]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V) (t : dWR A s) : V → Real :=
  t.property.choose
theorem qBf {V : Type u} [Fintype V]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V) (t : dWR A s) :
    gPi A s t ∈ eft A s ∧
      bQA (gPi A s t) = t.val :=
  t.property.choose_spec
theorem qBn {V : Type u} [Fintype V]
    (z : V → Real) (hz : z ∈ stdSimplex Real V) :
    (bQA z).Nonempty := by
  by_contra hne
  have hzero : ∀ v, z v = 0 := by
    intro v
    by_contra hv
    exact hne ⟨v, (dWQ z v).mpr hv⟩
  have hsum := hz.2
  simp only [hzero, Finset.sum_const_zero] at hsum
  exact zero_ne_one hsum
theorem qBm
    {V : Type u} [Fintype V]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V)
    (z c : V → Real) (hz : z ∈ eft A s)
    (hc : c ∈ eft A s)
    (hsupport : bQA z = bQA c)
    (hne : z ≠ c) :
    ∃ (a : Real) (y : V → Real), 0 ≤ a ∧ a < 1 ∧
      y ∈ eft A s ∧
      bQA y ⊂ bQA z ∧
      z = a • c + (1 - a) • y := by
  classical
  let t := bQA z
  have ht : t.Nonempty := qBn z hz.1
  have hcp (v : V) (hv : v ∈ t) : 0 < c v := by
    have hcv : c v ≠ 0 := (dWQ c v).mp (hsupport ▸ hv)
    exact lt_of_le_of_ne (hc.1.1 v) (Ne.symm hcv)
  obtain ⟨v0, hv0, hmin⟩ := t.exists_min_image (fun v => z v / c v) ht
  let a := z v0 / c v0
  have ha : 0 ≤ a := div_nonneg (hz.1.1 v0) (hc.1.1 v0)
  have hle (v : V) : a * c v ≤ z v := by
    by_cases hv : v ∈ t
    · exact (le_div_iff₀ (hcp v hv)).mp (hmin v hv)
    · have hzv : z v = 0 := not_ne_iff.mp ((dWQ z v).not.mp hv)
      have hcv : c v = 0 := by
        apply not_ne_iff.mp
        intro h
        apply hv
        change v ∈ bQA z
        rw [hsupport]
        exact (dWQ c v).mpr h
      simp [hzv, hcv]
  have ha1 : a ≤ 1 := by
    have hsum := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => hle v)
    simpa only [← Finset.mul_sum, hc.1.2, hz.1.2, mul_one] using hsum
  have halt : a < 1 := by
    refine lt_of_le_of_ne ha1 ?_
    intro heq
    apply hne
    have hpoint := (Finset.sum_eq_sum_iff_of_le
      (fun v (_ : v ∈ (Finset.univ : Finset V)) => hle v)).mp (by
        simp only [← Finset.mul_sum, hc.1.2, hz.1.2, mul_one, heq])
    funext v
    simpa only [heq, one_mul] using (hpoint v (Finset.mem_univ v)).symm
  have hb : 0 < 1 - a := sub_pos.mpr halt
  let y : V → Real := (1 - a)⁻¹ • (z - a • c)
  have iJP (v : V) : y v = (z v - a * c v) / (1 - a) := by
    simp only [y, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hynonneg (v : V) : 0 ≤ y v := by
    rw [iJP]
    exact div_nonneg (sub_nonneg.mpr (hle v)) hb.le
  have z0f : ∑ v, y v = 1 := by
    simp only [iJP, div_eq_mul_inv, ← Finset.sum_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum,
      hz.1.2, hc.1.2, mul_one]
    exact mul_inv_cancel₀ hb.ne'
  have efi : A y = 0 := by
    have hy : y = (1 - a)⁻¹ • (z - c) +ᵥ c := by
      funext v
      change (1 - a)⁻¹ * (z v - a * c v) = (1 - a)⁻¹ * (z v - c v) + c v
      field_simp
      ring
    have aj7 : A.linear (z - c) = 0 := by
      simpa only [vsub_eq_sub, hz.2.2, hc.2.2, sub_self] using A.linearMap_vsub z c
    rw [hy, A.map_vadd, map_smul, aj7, smul_zero, hc.2.2, zero_vadd]
  have hsub : bQA y ⊆ t := by
    intro v hv
    by_contra hvt
    have hzv : z v = 0 := not_ne_iff.mp ((dWQ z v).not.mp hvt)
    have hcv : c v = 0 := by
      apply not_ne_iff.mp
      intro h
      apply hvt
      change v ∈ bQA z
      rw [hsupport]
      exact (dWQ c v).mpr h
    exact ((dWQ y v).mp hv) (by simp [iJP, hzv, hcv])
  have z0g : y v0 = 0 := by
    rw [iJP]
    have hprod : a * c v0 = z v0 := by
      exact div_mul_cancel₀ _ (hcp v0 hv0).ne'
    rw [hprod, sub_self, zero_div]
  have hstrict : bQA y ⊂ t := by
    refine lt_of_le_of_ne hsub ?_
    intro heq
    exact ((dWQ y v0).mp (heq ▸ hv0)) z0g
  refine ⟨a, y, ha, halt, ⟨⟨hynonneg, z0f⟩, hsub.trans hz.2.1, efi⟩,
    hstrict, ?_⟩
  funext v
  change z v = a * c v + (1 - a) * y v
  rw [iJP, mul_div_cancel₀ _ hb.ne']
  ring
end Poincare.Topology
end
end
section
open Set Metric
open scoped BigOperators
universe u v
namespace Poincare.Topology
open scoped Classical in
theorem zZ2
    {E : Type u} [Qe E] [Qk Real E]
    (s : Finset E) (a : Real) (ha : 0 < a)
    (halt : ∀ v ∈ s,
      a ≤ infDist v (affineSpan Real ((s.erase v : Finset E) : Set E) : Set E))
    (w : s → Real) (hsum : ∑ v, w v = 0) :
    ‖w‖ ≤ ‖∑ v : s, w v • (v : E)‖ / a := by
  classical
  let W (v : E) : Real := if hv : v ∈ s then w ⟨v, hv⟩ else 0
  have hW (v : s) : W v = w v := by simp only [W, dif_pos v.property]
  have jiH : ∑ v ∈ s, W v = 0 := by
    rw [← Finset.sum_coe_sort]
    simp only [hW]
    exact hsum
  have zZ3 : ∑ v ∈ s, W v • v = ∑ v : s, w v • (v : E) := by
    rw [← Finset.sum_coe_sort]
    simp only [hW]
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) ha.le)).mpr
  intro v
  have h := zZ4 s v v.property a ha
    (halt v v.property) W jiH
  simpa only [hW, zZ3, Real.norm_eq_abs] using h
open scoped Classical in
theorem zZ5
    {E : Type u} [Qe E] [Qk Real E]
    {I : Type v} [PartialOrder I]
    (s : Finset E) (a : Real) (ha : 0 < a)
    (halt : ∀ v ∈ s,
      a ≤ infDist v (affineSpan Real ((s.erase v : Finset E) : Set E) : Set E))
    (c : I → s → Real) (support : I → Finset s)
    (hc : ∀ i v, c i v ≠ 0 ↔ v ∈ support i)
    (hsupport : ∀ i, (support i).Nonempty)
    (hstrict : ∀ {i j : I}, i < j → support i ⊂ support j)
    (eta : Real) (jh : 0 < eta)
    (o8 : ∀ i v, v ∈ support i → eta ≤ |c i v|)
    (hnorm : ∀ i, ‖c i‖ ≤ 1) (mxK : ∀ i, ∑ v, c i v = 1)
    (d : I → E) (delta : Real) (hdelta : 0 ≤ delta)
    (t : Finset I) (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i)
    (hd : ∀ i ∈ t, ‖d i‖ ≤ delta)
    (w : I → Real) (f4n : ∑ i ∈ t, w i = 0) :
    ‖∑ i ∈ t, w i • d i‖ ≤
      (delta / a * ((1 + eta⁻¹) ^ t.card - 1)) *
        ‖∑ i ∈ t, w i • (∑ v : s, c i v • (v : E))‖ := by
  classical
  let b : s → Real := ∑ i ∈ t, w i • c i
  have zZ6 : ∑ v : s, b v = 0 := by
    simp only [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, mxK, mul_one]
    exact f4n
  have heval : (∑ v : s, b v • (v : E)) =
      ∑ i ∈ t, w i • (∑ v : s, c i v • (v : E)) := by
    simp only [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_smul, Finset.smul_sum]
  have hb := zZ2 s a ha halt b zZ6
  rw [heval] at hb
  have ewB := zZ7 c support hc hsupport hstrict
    eta jh o8 hnorm t hchain w
  have hcoef : 0 ≤ (1 + eta⁻¹) ^ t.card - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (inv_nonneg.mpr jh.le)))
  calc
    ‖∑ i ∈ t, w i • d i‖ ≤ ∑ i ∈ t, ‖w i • d i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ t, |w i| * delta := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hd i hi) (abs_nonneg _)
    _ = delta * ∑ i ∈ t, |w i| := by
      simp only [mul_comm]
      rw [Finset.mul_sum]
    _ ≤ delta * (((1 + eta⁻¹) ^ t.card - 1) * ‖b‖) :=
      mul_le_mul_of_nonneg_left ewB hdelta
    _ ≤ delta * (((1 + eta⁻¹) ^ t.card - 1) *
        (‖∑ i ∈ t, w i • (∑ v : s, c i v • (v : E))‖ / a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hcoef) hdelta
    _ = _ := by ring
end Poincare.Topology
end
section
open scoped BigOperators
universe u v
namespace Poincare.Topology
variable {E : Type u} [Qe E] [Qk Real E]
variable {I : Type v} [PartialOrder I] [Fintype I]
private theorem qBx
    (z : (aJm I).space) :
    ∃ j : I, z.val j ≠ 0 ∧ ∀ i, z.val i ≠ 0 → i ≤ j := by
  classical
  let s := Finset.univ.filter (fun i => z.val i ≠ 0)
  have hz := (bQB I z.val).mp z.property
  have hs : s.Nonempty := by
    by_contra h
    have hzero (i : I) : z.val i = 0 := by
      by_contra hi
      exact h ⟨i, by simp [s, hi]⟩
    have heq := hz.2.1
    simp only [hzero, Finset.sum_const_zero] at heq
    exact zero_ne_one heq
  obtain ⟨j, hj, hmax⟩ := Finset.exists_maximal hs
  have hzj : z.val j ≠ 0 := (Finset.mem_filter.mp hj).2
  refine ⟨j, hzj, ?_⟩
  intro i hi
  rcases hz.2.2 i j hi hzj with hij | hji
  · exact hij
  · exact hmax (by simp [s, hi]) hji
theorem qBy
    (K : Geometry.SimplicialComplex Real E) (s : I → Finset E)
    (hs : ∀ i, s i ∈ K.faces)
    (horder : ∀ i j, i ≤ j ↔ s i ⊆ s j)
    (w : I → E → Real)
    (hw : ∀ i x, 0 ≤ w i x)
    (ar3 : ∀ i x, 0 < w i x ↔ x ∈ s i)
    (bDH : ∀ i, ∑ x ∈ s i, w i x = 1) :
    Function.Injective (a3o I (fun i => ∑ x ∈ s i, w i x • x)) := by
  classical
  have ara (i : I) (x : E) (hx : x ∉ s i) : w i x = 0 :=
    le_antisymm (not_lt.mp (fun h => hx ((ar3 i x).mp h))) (hw i x)
  let weights (z : (aJm I).space) : E → Real :=
    ∑ i, z.val i • w i
  have ewB (z : (aJm I).space) (j : I)
      (hj : ∀ i, z.val i ≠ 0 → i ≤ j) :
      (∀ x, 0 ≤ weights z x) ∧
      (∀ x, x ∉ s j → weights z x = 0) ∧
      (∑ x ∈ s j, weights z x) = 1 ∧
      (∑ x ∈ s j, weights z x • x) =
        a3o I (fun i => ∑ x ∈ s i, w i x • x) z := by
    have hz := (bQB I z.val).mp z.property
    have hcoeff (i : I) : (∑ x ∈ s j, z.val i * w i x) = z.val i := by
      by_cases hi : z.val i = 0
      · simp only [hi, zero_mul, Finset.sum_const_zero]
      · have hsub : s i ⊆ s j := (horder i j).mp (hj i hi)
        have heq : ∑ x ∈ s j, w i x = 1 := by
          rw [← bDH i]
          exact (Finset.sum_subset hsub (fun x _ hx => ara i x hx)).symm
        rw [← Finset.mul_sum, heq, mul_one]
    have bvj (i : I) : (∑ x ∈ s j, (z.val i * w i x) • x) =
        z.val i • ∑ x ∈ s i, w i x • x := by
      by_cases hi : z.val i = 0
      · simp only [hi, zero_mul, zero_smul, Finset.sum_const_zero]
      · have hsub : s i ⊆ s j := (horder i j).mp (hj i hi)
        rw [Finset.smul_sum]
        simp only [smul_smul]
        apply (Finset.sum_subset hsub _).symm
        intro x _ hx
        rw [ara i x hx, mul_zero, zero_smul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      change 0 ≤ (∑ i, z.val i • w i) x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hz.1 i) (hw i x))
    · intro x hx
      simp only [weights, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : z.val i = 0
      · rw [hi, zero_mul]
      · have hxi : x ∉ s i := fun h => hx ((horder i j).mp (hj i hi) h)
        rw [ara i x hxi, mul_zero]
    · simp only [weights, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl (fun i _ => hcoeff i)).trans hz.2.1
    · simp only [weights, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => bvj i)
  intro z z' heq
  obtain ⟨j, _, hj⟩ := qBx z
  obtain ⟨j', _, hj'⟩ := qBx z'
  obtain ⟨iJR, cUF, frM, aB0⟩ := ewB z j hj
  obtain ⟨z0y, z0z, z0A, z0B⟩ := ewB z' j' hj'
  have z0C : weights z = weights z' :=
    qBz K (hs j) (hs j') (weights z) (weights z')
      (fun x _ => iJR x) (fun x _ => z0y x) frM z0A cUF z0z
      (aB0.trans (heq.trans z0B.symm))
  have hz := (bQB I z.val).mp z.property
  have hz' := (bQB I z'.val).mp z'.property
  have hcoeff := qBo s w
    (fun i => K.nonempty_of_mem_faces (hs i)) horder hw ar3 Finset.univ z.val z'.val
    (fun i _ => hz.1 i) (fun i _ => hz'.1 i)
    (fun i _ j _ hi hj => hz.2.2 i j hi hj)
    (fun i _ j _ hi hj => hz'.2.2 i j hi hj) z0C
  apply Subtype.ext
  funext i
  exact hcoeff i (Finset.mem_univ i)
noncomputable def f4k
    (K : Geometry.SimplicialComplex Real E) (s : I → Finset E)
    (hs : ∀ i, s i ∈ K.faces)
    (horder : ∀ i j, i ≤ j ↔ s i ⊆ s j)
    (c : I → E)
    (hc : ∀ i, ∃ w : E → Real, (∀ x ∈ s i, 0 < w x) ∧
      (∑ x ∈ s i, w x) = 1 ∧ (∑ x ∈ s i, w x • x) = c i) :
    (aJm I).space ≃ₜ Set.range (a3o I c) := by
  classical
  choose w hw bDH a94 using hc
  let w' (i : I) (x : E) := if x ∈ s i then w i x else 0
  have hnonneg (i : I) (x : E) : 0 ≤ w' i x := by
    dsimp [w']
    split_ifs with hx
    · exact (hw i x hx).le
    · exact le_refl _
  have hpos (i : I) (x : E) : 0 < w' i x ↔ x ∈ s i := by
    by_cases hx : x ∈ s i
    · simp only [w', if_pos hx, hx, iff_true]
      exact hw i x hx
    · simp only [w', if_neg hx, lt_self_iff_false, hx]
  have hsum (i : I) : ∑ x ∈ s i, w' i x = 1 :=
    (Finset.sum_congr rfl (fun x hx => if_pos hx)).trans (bDH i)
  have hval : (fun i => ∑ x ∈ s i, w' i x • x) = c := by
    funext i
    exact (Finset.sum_congr rfl (fun x hx => by simp only [w', if_pos hx])).trans (a94 i)
  have hinj : Function.Injective (a3o I c) := by
    rw [← hval]
    exact qBy K s hs horder w' hnonneg hpos hsum
  letI : CompactSpace (aJm I).space :=
    isCompact_iff_compactSpace.mp j8W
  let e := Equiv.ofInjective (a3o I c) hinj
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    ((a3o I c).continuous.subtype_mk _)
end Poincare.Topology
end
section
open Set Metric
open scoped NNReal
universe u v w
namespace Poincare.Topology
theorem zZw
    {E : Type u} [Qe E] [Qk Real E]
    [FiniteDimensional Real E]
    {F : Type v} [Qe F] [InnerProductSpace Real F]
    [FiniteDimensional Real F]
    {T : Type w} [Qe T] [Qk Real T]
    (A : E →ᵃ[Real] F) (s : Finset E) (a : Real) (ha : 0 < a)
    (hcard : s.card = Module.finrank Real F + 1)
    (o8 : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real F →
      ∀ x ∈ convexHull Real (t : Set E), a ≤ ‖A x‖)
    (x0 : E) (hx0 : x0 ∈ convexHull Real (s : Set E)) (ciy : A x0 = 0)
    (p : E) (Q : E →L[Real] T) (hQ : ‖Q‖ ≤ 1)
    (f : T → F) (epsilon : NNReal) (rho R : Real)
    (hsize : ∀ x ∈ convexHull Real (s : Set E), ‖x - p‖ ≤ R)
    (bz9 : R < rho) (hf0 : f 0 = 0)
    (hf : LipschitzOnWith epsilon f (ball (0 : T) rho))
    (cQ : (epsilon : Real) * R ≤ a)
    (ate : (epsilon : Real) * (diam (s : Set E) / a) < 1) :
    ∃ x ∈ convexHull Real (s : Set E), A x = f (Q (x - p)) ∧
      ‖x - x0‖ ≤ (diam (s : Set E) / a) * ((epsilon : Real) * R) ∧
      ∀ z ∈ convexHull Real (s : Set E), A z = f (Q (z - p)) → z = x := by
  obtain ⟨B, hB1, hB2⟩ :=
    zZv A s a ha hcard o8 ⟨x0, hx0, ciy⟩
  have bHU := zZx A s a ha o8
    ⟨x0, hx0, ciy⟩ B hB2
  let g (n : F) : E := x0 + (B n : E)
  have jU (x : E) (hx : x ∈ convexHull Real (s : Set E)) : g (A x) = x := by
    have hv : x - x0 ∈ vectorSpan Real (s : Set E) :=
      vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
        (convexHull_subset_affineSpan _ hx) (convexHull_subset_affineSpan _ hx0)
    have hAv : A.linear (⟨x - x0, hv⟩ : vectorSpan Real (s : Set E)) = A x := by
      simpa only [vsub_eq_sub, ciy, sub_zero] using A.linearMap_vsub x x0
    have h := hB2 ⟨x - x0, hv⟩
    rw [hAv] at h
    have hb : (B (A x) : E) = x - x0 := congrArg Subtype.val h
    dsimp only [g]
    rw [hb]
    abel
  have hAg (n : F) : A (g n) = n := by
    change A (x0 + (B n : E)) = n
    rw [add_comm]
    change A ((B n : E) +ᵥ x0) = n
    rw [A.map_vadd]
    change A.linear (B n) + A x0 = n
    rw [hB1, ciy, add_zero]
  have hball := mxH
    A s a ha o8 ⟨x0, hx0, ciy⟩
  have zZy (n : F) (hn : ‖n‖ ≤ a) : g n ∈ convexHull Real (s : Set E) := by
    obtain ⟨x, hx, hAx⟩ := hball (mem_closedBall_zero_iff.mpr hn)
    have h := jU x hx
    rw [hAx] at h
    rw [h]
    exact hx
  have hR : 0 ≤ R := (norm_nonneg _).trans (hsize x0 hx0)
  have jD : 0 < rho := hR.trans_lt bz9
  have bsX (v : E) : ‖Q v‖ ≤ ‖v‖ := by
    calc
      ‖Q v‖ ≤ ‖Q‖ * ‖v‖ := Q.le_opNorm v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hQ (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  have hsource (x : E) (hx : x ∈ convexHull Real (s : Set E)) :
      Q (x - p) ∈ ball (0 : T) rho :=
    mem_ball_zero_iff.mpr ((bsX _).trans (hsize x hx) |>.trans_lt bz9)
  have qA7 (x : E) (hx : x ∈ convexHull Real (s : Set E)) :
      ‖f (Q (x - p))‖ ≤ (epsilon : Real) * R := by
    have h := hf.dist_le_mul (Q (x - p)) (hsource x hx) 0 (mem_ball_self jD)
    rw [hf0, dist_zero_right, dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((bsX _).trans (hsize x hx)) epsilon.coe_nonneg)
  have fc8 (n m : F) :
      ‖Q (g n - p) - Q (g m - p)‖ ≤ ‖B.toContinuousLinearMap‖ * ‖n - m‖ := by
    have heq : Q (g n - p) - Q (g m - p) = Q (B (n - m) : E) := by
      rw [← map_sub]
      congr 1
      simp only [g, map_sub, Submodule.coe_sub]
      abel
    rw [heq]
    exact (bsX _).trans (B.toContinuousLinearMap.le_opNorm (n - m))
  let r : Real := (epsilon : Real) * R
  have hr : 0 ≤ r := mul_nonneg epsilon.coe_nonneg hR
  let S := closedBall (0 : F) r
  have aEK (n : S) : g (n : F) ∈ convexHull Real (s : Set E) :=
    zZy n ((mem_closedBall_zero_iff.mp n.property).trans cQ)
  let H : S → S := fun n =>
    ⟨f (Q (g (n : F) - p)), mem_closedBall_zero_iff.mpr (qA7 _ (aEK n))⟩
  let K : NNReal := epsilon * ‖B.toContinuousLinearMap‖₊
  have hK : K < 1 := by
    change (epsilon : Real) * ‖B.toContinuousLinearMap‖ < 1
    exact (mul_le_mul_of_nonneg_left bHU epsilon.coe_nonneg).trans_lt ate
  have hH : ContractingWith K H := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul ?_⟩
    intro n m
    change dist (f (Q (g (n : F) - p))) (f (Q (g (m : F) - p))) ≤
      (K : Real) * dist (n : F) (m : F)
    have h := hf.dist_le_mul (Q (g (n : F) - p)) (hsource _ (aEK n))
      (Q (g (m : F) - p)) (hsource _ (aEK m))
    simp only [dist_eq_norm] at h ⊢
    calc
      _ ≤ (epsilon : Real) * ‖Q (g (n : F) - p) - Q (g (m : F) - p)‖ := h
      _ ≤ (epsilon : Real) * (‖B.toContinuousLinearMap‖ * ‖(n : F) - (m : F)‖) :=
        mul_le_mul_of_nonneg_left (fc8 n m) epsilon.coe_nonneg
      _ = (K : Real) * ‖(n : F) - (m : F)‖ := by
        simp only [K, NNReal.coe_mul, coe_nnnorm, mul_assoc]
  let : CompleteSpace S := isClosed_closedBall.isComplete.completeSpace_coe
  let n0 : S := ⟨0, mem_closedBall_self hr⟩
  obtain ⟨n, hn, _⟩ := hH.exists_fixedPoint n0 (edist_ne_top _ _)
  have nT : f (Q (g (n : F) - p)) = (n : F) := congrArg Subtype.val hn
  refine ⟨g n, aEK n, (hAg n).trans nT.symm, ?_, ?_⟩
  · have heq : ‖g (n : F) - x0‖ = ‖B (n : F)‖ := by
      change ‖x0 + (B (n : F) : E) - x0‖ = ‖(B (n : F) : E)‖
      congr 1
      abel
    rw [heq]
    exact (B.toContinuousLinearMap.le_opNorm n).trans
      (mul_le_mul bHU (mem_closedBall_zero_iff.mp n.property)
        (norm_nonneg _) (div_nonneg diam_nonneg ha.le))
  · intro z hz heq
    have hAz : ‖A z‖ ≤ r := by
      rw [heq]
      exact qA7 z hz
    let m : S := ⟨A z, mem_closedBall_zero_iff.mpr hAz⟩
    have hm : Function.IsFixedPt H m := by
      apply Subtype.ext
      change f (Q (g (A z) - p)) = A z
      rw [jU z hz]
      exact heq.symm
    have hmn := congrArg Subtype.val (hH.fixedPoint_unique' hm hn)
    exact (jU z hz).symm.trans (congrArg g hmn)
end Poincare.Topology
end
section
set_option autoImplicit true
open Set Filter Topology
open scoped Topology NNReal ENNReal lp
noncomputable section
namespace Poincare.GromovHausdorff
universe u
private theorem adH6
    (A : ℕ → aIy.{0})
    [∀ n, CompactSpace (A n).carrier]
    {p : _root_.GromovHausdorff.GHSpace}
    (hgh : Tendsto
      (fun n => _root_.GromovHausdorff.toGHSpace (A n).carrier)
      atTop (𝓝 p)) :
    Tendsto
      (fun n => _root_.GromovHausdorff.ghDist (A n).carrier p.Rep)
      atTop (𝓝 0) := by
  have hdist : Tendsto
      (fun n => dist (_root_.GromovHausdorff.toGHSpace (A n).carrier) p)
      atTop (𝓝 0) := by
    simpa only [dist_self] using
      (hgh.dist
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => p) atTop (𝓝 p)))
  simpa [_root_.GromovHausdorff.ghDist,
    _root_.GromovHausdorff.GHSpace.toGHSpace_rep] using hdist
private theorem adH7
    (A : ℕ → aIy.{0})
    [∀ n, CompactSpace (A n).carrier]
    (p : _root_.GromovHausdorff.GHSpace) :
    ∃ f : ∀ n, (A n).carrier → lp (fun _ : ℕ => ℝ) ∞,
      ∃ g : ∀ _, p.Rep → lp (fun _ : ℕ => ℝ) ∞,
        (∀ n, Isometry (f n)) ∧
        (∀ n, Isometry (g n)) ∧
        (∀ n, _root_.GromovHausdorff.ghDist (A n).carrier p.Rep =
          Metric.hausdorffDist (Set.range (f n)) (Set.range (g n))) := by
  have nwI : ∀ n, ∃ f : (A n).carrier → lp (fun _ : ℕ => ℝ) ∞,
      ∃ g : p.Rep → lp (fun _ : ℕ => ℝ) ∞,
        Isometry f ∧ Isometry g ∧
          _root_.GromovHausdorff.ghDist (A n).carrier p.Rep =
            Metric.hausdorffDist (Set.range f) (Set.range g) := by
    intro n
    simpa using
      (_root_.GromovHausdorff.ghDist_eq_hausdorffDist
        (A n).carrier p.Rep)
  choose f g hfg using nwI
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro n
    exact (hfg n).1
  · intro n
    exact (hfg n).2.1
  · intro n
    exact (hfg n).2.2
private theorem adH8
    (A : ℕ → aIy.{0})
    (Y : aIy.{0})
    [∀ n, CompactSpace (A n).carrier] [CompactSpace Y.carrier]
    {E : Type} [Qe E]
    (f : ∀ n, (A n).carrier → E)
    (g : ∀ _, Y.carrier → E)
    (hf : ∀ n, Isometry (f n))
    (hg : ∀ n, Isometry (g n))
    (zL : Tendsto
      (fun n => Metric.hausdorffDist (Set.range (f n)) (Set.range (g n)))
      atTop (𝓝 0))
    (hbase : Tendsto
      (fun n => dist (f n (A n).base) (g n Y.base))
      atTop (𝓝 0)) :
    ∃ S : beS
        (fun n => (A n).toaxe)
        Y.toaxe,
      Tendsto
        (fun n => @Metric.hausdorffDist (S.ambient n).carrier inferInstance
          (Set.range (S.left n)) (Set.range (S.right n)))
        atTop (𝓝 0) := by
  let S : beS
      (fun n => (A n).toaxe)
      Y.toaxe :=
    { ambient := fun _ =>
        { carrier := E
          metric := inferInstance }
      left := f
      right := fun n y =>
        (f n (A n).base - g n Y.base) +ᵥ g n y
      bgE := hf
      beU := fun n =>
        (isometry_vadd E (f n (A n).base - g n Y.base)).comp (hg n)
      dL5 := fun n => by
        change f n (A n).base =
          (f n (A n).base - g n Y.base) + g n Y.base
        exact (sub_add_cancel _ _).symm
      e6X := by
        apply squeeze_zero
        · intro n
          exact Metric.hausdorffDist_nonneg
        · intro n
          exact adH9
            (f n) (g n) (hf n) (hg n) (A n).base Y.base
        · simpa [Function.comp_def] using zL.add hbase }
  refine ⟨S, ?_⟩
  exact S.e6X
theorem adH5
    (A : ℕ → ℕ → aIy.{0})
    [∀ i n, CompactSpace (A i n).carrier]
    (hbounded : ∀ i, i8y (A i))
    (p : ℕ → _root_.GromovHausdorff.GHSpace)
    (hgh : ∀ i, Tendsto
      (fun n => _root_.GromovHausdorff.toGHSpace (A i n).carrier)
      atTop (𝓝 (p i))) :
    ∃ φ : ℕ → ℕ, ∃ Y : ℕ → cdS.{0},
      StrictMono φ ∧
      (∀ i, (Y i).carrier = (p i).Rep) ∧
      ∀ i, ∃ S : beS
          (fun n => (A i (φ n)).toaxe)
          (cdS.toaIy
            (Y i)).toaxe,
        Tendsto
          (fun n => @Metric.hausdorffDist (S.ambient n).carrier inferInstance
            (Set.range (S.left n)) (Set.range (S.right n)))
          atTop (𝓝 0) ∧
        cOf
          (fun n => A i (φ n))
          (cdS.toaIy (Y i)) := by
  classical
  have nwI : ∀ i, ∃ f : ∀ n, (A i n).carrier →
      lp (fun _ : ℕ => ℝ) ∞,
      ∃ g : ∀ _, (p i).Rep → lp (fun _ : ℕ => ℝ) ∞,
        (∀ n, Isometry (f n)) ∧
        (∀ n, Isometry (g n)) ∧
        (∀ n, _root_.GromovHausdorff.ghDist (A i n).carrier (p i).Rep =
          Metric.hausdorffDist (Set.range (f n)) (Set.range (g n))) :=
    fun i => adH7 (A i) (p i)
  choose f g hfg using nwI
  have hf : ∀ i n, Isometry (f i n) := fun i => (hfg i).1
  have hg : ∀ i n, Isometry (g i n) := fun i => (hfg i).2.1
  have zL : ∀ i, Tendsto
      (fun n => Metric.hausdorffDist
        (Set.range (f i n)) (Set.range (g i n)))
      atTop (𝓝 0) := by
    intro i
    have hdist := adH6 (A i) (hgh i)
    convert hdist using 1
    funext n
    exact ((hfg i).2.2 n).symm
  have adIa (i n : ℕ) :
      ∃ q : (p i).Rep,
        dist (f i n (A i n).base) (g i n q) ≤
          Metric.hausdorffDist (Set.range (f i n)) (Set.range (g i n)) := by
    have hfin : Metric.hausdorffEDist (Set.range (f i n))
        (Set.range (g i n)) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (Set.range_nonempty (f i n)) (Set.range_nonempty (g i n))
        (isCompact_range (hf i n).continuous).isBounded
        (isCompact_range (hg i n).continuous).isBounded
    obtain ⟨z, hz, hzeq⟩ :=
      (isCompact_range (hg i n).continuous).exists_infDist_eq_dist
        (Set.range_nonempty (g i n)) (f i n (A i n).base)
    rcases hz with ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    rw [← hzeq]
    exact Metric.infDist_le_hausdorffDist_of_mem
      (Set.mem_range_self (A i n).base) hfin
  choose near iJ using adIa
  let marked : ℕ → ∀ i, (p i).Rep := fun n i => near i n
  obtain ⟨q, φ, hφ, dxb⟩ := CompactSpace.tendsto_subseq marked
  let Y : ℕ → cdS := fun i =>
    { carrier := (p i).Rep
      metric := inferInstance
      compact := inferInstance
      nonempty := inferInstance
      base := q i }
  refine ⟨φ, Y, hφ, ?_, ?_⟩
  · intro i
    rfl
  · intro i
    let Yfd : aIy :=
      cdS.toaIy (Y i)
    letI : CompactSpace Yfd.carrier := by
      change CompactSpace (p i).Rep
      infer_instance
    have adIb : Tendsto
        (fun n => dist (f i (φ n) (A i (φ n)).base)
          (g i (φ n) (near i (φ n))))
        atTop (𝓝 0) := by
      apply squeeze_zero
      · intro n
        exact dist_nonneg
      · intro n
        exact iJ i (φ n)
      · simpa [Function.comp_def] using (zL i).comp hφ.tendsto_atTop
    have adIc : Tendsto (fun n => near i (φ n)) atTop (𝓝 (q i)) := by
      simpa [marked, Function.comp_def] using
        (continuousAt_apply i q).tendsto.comp dxb
    have b8Q : Tendsto (fun n => dist (near i (φ n)) (q i))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (tendsto_iff_dist_tendsto_zero.mp adIc)
    have hbase : Tendsto
        (fun n => dist (f i (φ n) (A i (φ n)).base)
          (g i (φ n) (q i))) atTop (𝓝 0) := by
      apply squeeze_zero
      · intro n
        exact dist_nonneg
      · intro n
        calc
          dist (f i (φ n) (A i (φ n)).base) (g i (φ n) (q i)) ≤
              dist (f i (φ n) (A i (φ n)).base)
                  (g i (φ n) (near i (φ n))) +
                dist (g i (φ n) (near i (φ n)))
                  (g i (φ n) (q i)) :=
            dist_triangle _ _ _
          _ = dist (f i (φ n) (A i (φ n)).base)
                  (g i (φ n) (near i (φ n))) +
                dist (near i (φ n)) (q i) := by
              rw [(hg i (φ n)).dist_eq]
      · simpa using adIb.add b8Q
    obtain ⟨S, hS⟩ :=
      adH8
        (A := fun n => A i (φ n)) (Y := Yfd)
        (f := fun n => f i (φ n)) (g := fun n => g i (φ n))
        (hf := fun n => hf i (φ n)) (hg := fun n => hg i (φ n))
        (zL := by
          convert (zL i).comp hφ.tendsto_atTop using 1
          all_goals rfl)
        (hbase := hbase)
    have lZ6 : i8y (fun n => A i (φ n)) := by
      obtain ⟨C, hC⟩ := hbounded i
      exact ⟨C, fun n x y => hC (φ n) x y⟩
    have nwH : cOf (fun n => A i (φ n)) Yfd :=
      adId
        (fun n => A i (φ n)) Yfd lZ6 S
    refine ⟨S, ?_, ?_⟩
    · simpa [Yfd] using hS
    · simpa [Yfd] using nwH
end Poincare.GromovHausdorff
end
end
section
set_option autoImplicit true
open Set Metric
noncomputable section
namespace Poincare.GromovHausdorff
universe u
structure aQW where
  stage : ℕ → cdS.{u}
  transition : ∀ n, (stage n).carrier → (stage (n + 1)).carrier
  dv2 : ∀ n, Isometry (transition n)
  g2k : ∀ n, transition n (stage n).base = (stage (n + 1)).base
namespace aQW
def b8v
    (S : aQW.{u}) : axe.{u} :=
  { carrier := Metric.InductiveLimit S.dv2
    metric := inferInstance
    base := Metric.toInductiveLimit S.dv2 0 (S.stage 0).base }
def d1p (S : aQW.{u}) (n : ℕ) :
    (S.stage n).carrier → S.b8v.carrier :=
  Metric.toInductiveLimit S.dv2 n
theorem adJj (S : aQW.{u}) (n : ℕ) :
    Isometry (S.d1p n) :=
  Metric.toInductiveLimit_isometry S.dv2 n
theorem r1L
    (S : aQW.{u}) (n : ℕ) :
    S.d1p (n + 1) ∘ S.transition n = S.d1p n :=
  Metric.toInductiveLimit_commute S.dv2 n
theorem adJk (S : aQW.{u}) :
    ∀ n, S.d1p n (S.stage n).base = S.b8v.base := by
  intro n
  induction n with
  | zero =>
      change Metric.toInductiveLimit S.dv2 0 (S.stage 0).base =
        Metric.toInductiveLimit S.dv2 0 (S.stage 0).base
      rfl
  | succ n ih =>
      have hcomm := congrFun (S.r1L n) (S.stage n).base
      rw [Function.comp_apply, S.g2k n] at hcomm
      exact hcomm.trans ih
def aoy
    (S : aQW.{u}) : axe.{u} :=
  { carrier := UniformSpace.Completion S.b8v.carrier
    metric := inferInstance
    base := (S.b8v.base :
      UniformSpace.Completion S.b8v.carrier) }
def bjX (S : aQW.{u}) (n : ℕ) :
    (S.stage n).carrier → S.aoy.carrier :=
  ((↑) : S.b8v.carrier →
      UniformSpace.Completion S.b8v.carrier) ∘ S.d1p n
theorem elc
    (S : aQW.{u}) (n : ℕ) :
    Isometry (S.bjX n) :=
  UniformSpace.Completion.coe_isometry.comp (S.adJj n)
theorem r1M
    (S : aQW.{u}) (n : ℕ) :
    S.bjX (n + 1) ∘ S.transition n = S.bjX n := by
  change ((↑) : S.b8v.carrier →
      UniformSpace.Completion S.b8v.carrier) ∘
      (S.d1p (n + 1) ∘ S.transition n) =
    ((↑) : S.b8v.carrier →
      UniformSpace.Completion S.b8v.carrier) ∘ S.d1p n
  rw [S.r1L n]
theorem i8x
    (S : aQW.{u}) (n : ℕ) :
    S.bjX n (S.stage n).base = S.aoy.base := by
  change (S.d1p n (S.stage n).base :
      UniformSpace.Completion S.b8v.carrier) =
    (S.b8v.base :
      UniformSpace.Completion S.b8v.carrier)
  rw [S.adJk n]
theorem r1K
    (S : aQW.{u}) (n : ℕ) :
    Qg (Set.range (S.bjX n)) :=
  isCompact_range (S.elc n).continuous
theorem adJf
    (S : aQW.{u}) :
    Dense (⋃ n : ℕ, Set.range (S.bjX n)) := by
  let U : Set S.b8v.carrier :=
    ⋃ n : ℕ, Set.range (S.d1p n)
  have hU : Dense U := by
    change Dense (⋃ n : ℕ,
      Set.range (Metric.toInductiveLimit S.dv2 n))
    exact Metric.dense_iUnion_range_toInductiveLimit S.dv2
  have jBD :
      Dense (((↑) : S.b8v.carrier →
        UniformSpace.Completion S.b8v.carrier) '' U) :=
    (UniformSpace.Completion.isDenseInducing_coe.dense_image).mpr hU
  have aKF :
      (((↑) : S.b8v.carrier →
        UniformSpace.Completion S.b8v.carrier) '' U) =
        (⋃ n : ℕ, Set.range (S.bjX n)) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      rcases mem_iUnion.1 hx with ⟨n, hxn⟩
      rcases mem_range.1 hxn with ⟨z, hzx⟩
      refine mem_iUnion.2 ⟨n, mem_range.2 ⟨z, ?_⟩⟩
      change (S.d1p n z : UniformSpace.Completion S.b8v.carrier) = y
      calc
        (S.d1p n z : UniformSpace.Completion S.b8v.carrier) =
            (x : UniformSpace.Completion S.b8v.carrier) :=
          congrArg (fun w : S.b8v.carrier =>
            (w : UniformSpace.Completion S.b8v.carrier)) hzx
        _ = y := hxy
    · intro hy
      rcases mem_iUnion.1 hy with ⟨n, hyn⟩
      rcases mem_range.1 hyn with ⟨z, hzy⟩
      refine ⟨S.d1p n z,
        mem_iUnion.2 ⟨n, mem_range.2 ⟨z, rfl⟩⟩, ?_⟩
      exact hzy
  rw [aKF] at jBD
  exact jBD
theorem adJb
    (S : aQW.{u}) (n : ℕ) :
    Set.range (S.bjX n) ⊆
      Set.range (S.bjX (n + 1)) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨S.transition n x, ?_⟩
  have hcomm := congrFun (S.r1M n) x
  simpa [Function.comp_apply] using hcomm
theorem adH3
    (S : aQW.{u})
    (hcover : ∀ R : ℝ, ∃ n : ℕ,
      Metric.closedBall S.aoy.base R ⊆
        Set.range (S.bjX n)) :
    ProperSpace S.aoy.carrier := by
  refine ⟨fun x R ↦ ?_⟩
  obtain ⟨n, hn⟩ := hcover (dist S.aoy.base x + R)
  apply (S.r1K n).of_isClosed_subset
    Metric.isClosed_closedBall
  intro y hy
  apply hn
  rw [Metric.mem_closedBall] at hy ⊢
  calc
    dist y S.aoy.base ≤ dist y x + dist x S.aoy.base :=
      dist_triangle _ _ _
    _ ≤ R + dist x S.aoy.base := by gcongr
    _ = dist S.aoy.base x + R := by rw [dist_comm]; ring
end aQW
end Poincare.GromovHausdorff
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
universe u
namespace Poincare.GromovHausdorff
theorem beS.adI7
    {X : ℕ → aIy.{u}}
    {Y : aIy.{u}}
    (S : beS
      (fun j => (X j).toaxe) Y.toaxe)
    {p x : ∀ j, (X j).carrier} {p0 x0 : Y.carrier}
    (hp : S.bj2 p p0) (hx : S.bj2 x x0)
    {T c ρ σ : ℝ} (hT : 0 < T) (hc : 0 ≤ c) (hρσ : ρ < σ)
    (hcompact : Qg (Metric.closedBall Y.base σ))
    (hsource : ∀ j, Qg (Metric.closedBall (x j) T))
    (hbound : ∀ j, dist (X j).base (x j) + T ≤ ρ)
    (aLC : ∀ j, ∀ y ∈ Metric.ball (x j) T, ∀ s : ℝ, 0 < s →
      ∃ z : (X j).carrier, dist y z < s ∧
        c * dist y z < dist (p j) z - dist (p j) y) :
    ∃ q : Y.carrier, dist x0 q = T ∧ c * T ≤ dist p0 q - dist p0 x0 := by
  classical
  have hw (j : ℕ) : ∃ q : (X j).carrier,
      dist (x j) q = T ∧ c * T ≤ dist (p j) q - dist (p j) (x j) :=
    Poincare.r07 (hsource j) hT hc
      (continuous_const.dist continuous_id).continuousOn (aLC j)
  choose q hq bsp using hw
  have bj8 (j : ℕ) : dist (X j).base (q j) ≤ ρ := by
    calc
      dist (X j).base (q j) ≤ dist (X j).base (x j) + dist (x j) (q j) :=
        dist_triangle _ _ _
      _ = dist (X j).base (x j) + T := by rw [hq j]
      _ ≤ ρ := hbound j
  obtain ⟨_, _, q0, _, φ, hφ, hq0⟩ :=
    e8I S hρσ hcompact q bj8
  let Sφ := S.comp φ hφ.tendsto_atTop
  have hpφ : Sφ.bj2 (fun j => p (φ j)) p0 :=
    hp.comp φ hφ.tendsto_atTop
  have hxφ : Sφ.bj2 (fun j => x (φ j)) x0 :=
    hx.comp φ hφ.tendsto_atTop
  have hqφ : Sφ.bj2 (fun j => q (φ j)) q0 := hq0
  have hdist := Sφ.dMl hxφ hqφ
  have hconst : Tendsto (fun j => dist (x (φ j)) (q (φ j))) atTop (𝓝 T) := by
    simpa only [hq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => T) atTop (𝓝 T))
  refine ⟨q0, tendsto_nhds_unique hdist hconst, ?_⟩
  exact ge_of_tendsto
    ((Sφ.dMl hpφ hqφ).sub
      (Sφ.dMl hpφ hxφ))
    (Eventually.of_forall (fun j => bsp (φ j)))
theorem beS.ssM
    {X : ℕ → aIy.{u}}
    {Y : aIy.{u}}
    (S : beS
      (fun j => (X j).toaxe) Y.toaxe)
    {p x : ∀ j, (X j).carrier} {p0 x0 : Y.carrier}
    (hp : S.bj2 p p0) (hx : S.bj2 x x0)
    {a b δ ρ σ c c' : ℝ} (hδ : 0 < δ) (aMU : ρ + δ < σ)
    (hc' : 0 ≤ c') (hcc' : c < c')
    (hcompact : Qg (Metric.closedBall Y.base σ))
    (hsource : ∀ᶠ j in atTop, Qg (Metric.closedBall (x j) δ))
    (hbound : ∀ᶠ j in atTop, dist (X j).base (x j) ≤ ρ)
    (aLC : ∀ᶠ j in atTop, ∀ y : (X j).carrier,
      a < dist (p j) y → dist (p j) y < b → ∀ s : ℝ, 0 < s →
        ∃ z : (X j).carrier, dist y z < s ∧
          c' * dist y z < dist (p j) z - dist (p j) y)
    (ha : a < dist p0 x0) (hb : dist p0 x0 < b) :
    ∀ s : ℝ, 0 < s → ∃ z : Y.carrier, dist x0 z < s ∧
      c * dist x0 z < dist p0 z - dist p0 x0 := by
  intro s hs
  obtain ⟨T, hT, cQ⟩ := exists_between
    (lt_min hs (lt_min hδ (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))))
  have hTs : T < s := cQ.trans_le (min_le_left _ _)
  have hTδ : T < δ :=
    (cQ.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hTm : T < min (dist p0 x0 - a) (b - dist p0 x0) :=
    (cQ.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hTa : T < dist p0 x0 - a := hTm.trans_le (min_le_left _ _)
  have hTb : T < b - dist p0 x0 := hTm.trans_le (min_le_right _ _)
  have hdist := S.dMl hp hx
  have jG : ∀ᶠ j in atTop, a + T < dist (p j) (x j) :=
    hdist.eventually_const_lt (by linarith only [hTa])
  have j4 : ∀ᶠ j in atTop, dist (p j) (x j) < b - T :=
    hdist.eventually_lt_const (by linarith only [hTb])
  have ae3 : ∀ᶠ j in atTop,
      Qg (Metric.closedBall (x j) T) ∧
      dist (X j).base (x j) + T ≤ ρ + δ ∧
      ∀ y ∈ Metric.ball (x j) T, ∀ t : ℝ, 0 < t →
        ∃ z : (X j).carrier, dist y z < t ∧
          c' * dist y z < dist (p j) z - dist (p j) y := by
    filter_upwards [hsource, hbound, aLC, jG, j4] with j adI8 ipn adI9 cku cGq
    refine ⟨adI8.of_isClosed_subset Metric.isClosed_closedBall
      (Metric.closedBall_subset_closedBall hTδ.le), add_le_add ipn hTδ.le, ?_⟩
    intro y hy
    have hxy : dist (x j) y < T := by
      simpa only [Metric.mem_ball, dist_comm] using hy
    have htri : dist (p j) (x j) ≤ dist (p j) y + dist (x j) y := by
      simpa only [dist_comm] using dist_triangle (p j) y (x j)
    exact adI9 y (by linarith only [cku, hxy, htri])
      (by linarith only [cGq, hxy, dist_triangle (p j) (x j) y])
  obtain ⟨φ, hφ, nwT⟩ := Filter.extraction_of_frequently_atTop ae3.frequently
  obtain ⟨q, hq, bsp⟩ :=
    (S.comp φ hφ.tendsto_atTop).adI7
      (hp.comp φ hφ.tendsto_atTop) (hx.comp φ hφ.tendsto_atTop) hT hc' aMU hcompact
      (fun j => (nwT j).1) (fun j => (nwT j).2.1)
      (fun j => (nwT j).2.2)
  refine ⟨q, by rw [hq]; exact hTs, ?_⟩
  rw [hq]
  exact (mul_lt_mul_of_pos_right hcc' hT).trans_le bsp
end Poincare.GromovHausdorff
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
universe u v
namespace Poincare.GromovHausdorff
theorem adI2
    {X Y : axe.{u}} {s t R ε : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (Q : bpS (asB X s hs) (asB Y t ht))
    (hsone : 1 ≤ s) (hεR : 1 + ε ≤ R)
    {ι : Type v} (y : ι → (asB Y t ht).carrier) (r : ι → ℝ)
    (u : ι → (asB X s hs).carrier) (q : ι → X.carrier)
    (hu : ∀ i, dist (Q.left (u i)) (Q.right (y i)) < ε)
    (hq : ∀ i, dist (u i).val (q i) < ε)
    (hQ : bnZ Q < ε)
    (hcover : Metric.closedBall Y.base R ⊆
      ⋃ i, Metric.ball (y i).val (r i)) :
    Metric.ball X.base 1 ⊆ ⋃ i, Metric.ball (q i) (r i + 3 * ε) := by
  intro x hx
  have hx1 : dist X.base x < 1 := Metric.mem_ball'.mp hx
  let xj : (asB X s hs).carrier :=
    ⟨x, Metric.mem_ball'.mpr (hx1.trans_le hsone)⟩
  obtain ⟨w, hw⟩ := ght Q hQ xj
  have hrad := (abs_lt.mp
    (d2F Q xj w hw)).1
  have hwR : w.val ∈ Metric.closedBall Y.base R := by
    rw [Metric.mem_closedBall, dist_comm]
    change -ε < dist X.base x - dist Y.base w.val at hrad
    linarith
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hwR)
  refine mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr ?_⟩
  have hwi : dist w.val (y i).val < r i := Metric.mem_ball.mp hi
  have htr := dist_triangle4 (Q.left xj) (Q.right w) (Q.right (y i)) (Q.left (u i))
  rw [Q.bgE.dist_eq, Q.beU.dist_eq,
    dist_comm (Q.right (y i)) (Q.left (u i))] at htr
  have hxq := dist_triangle x (u i).val (q i)
  have hui := hu i
  have hqi := hq i
  change dist x (u i).val ≤ dist (Q.left xj) (Q.right w) +
    dist w.val (y i).val + dist (Q.left (u i)) (Q.right (y i)) at htr
  linarith
end Poincare.GromovHausdorff
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace Poincare.GromovHausdorff
universe u
theorem nNm
    {X : ℕ → axe.{u}} {Y : axe.{u}}
    (hconv : aVe X Y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ s : ℕ → ℝ, (∀ j : ℕ, (j : ℝ) + 1 < s j) ∧
        ∃ hs : ∀ j, 0 < s j,
          ∃ Q : ∀ j, bpS
            (asB (X (φ j)) (s j) (hs j))
            (asB Y ((j : ℝ) + 2) (by positivity)),
            ∀ j, bnZ (Q j) < 1 / ((j : ℝ) + 1) := by
  classical
  let R : ℕ → ℝ := fun j => (j : ℝ) + 2
  have hR (j : ℕ) : 0 < R j := by dsimp [R]; positivity
  let ε : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  choose δ hδ hpos adI1 using fun j => hconv (R j) (hR j)
  have adX (n : ℕ) : ∀ᶠ j in atTop,
      -1 < δ n j ∧
        cOg (asB (X j) (R n + δ n j) (hpos n j))
          (asB Y (R n) (hR n)) < ε n / 2 :=
    ((hδ n).eventually_const_lt (by norm_num)).and
      ((adI1 n).2.eventually_lt_const (by positivity))
  obtain ⟨φ, hφ, fC8⟩ :=
    Filter.Tendsto.subseq_mem adX (u := id) tendsto_id
  let s : ℕ → ℝ := fun j => R j + δ j (φ j)
  have hs (j : ℕ) : 0 < s j := hpos j (φ j)
  have hjs (j : ℕ) : (j : ℝ) + 1 < s j := by
    have hj : -1 < δ j (φ j) := (fC8 j).1
    dsimp [s, R]
    linarith
  have hex (j : ℕ) :
      ∃ Q : bpS (asB (X (φ j)) (s j) (hs j))
          (asB Y (R j) (hR j)),
        bnZ Q < ε j := by
    obtain ⟨Q, hQ⟩ := gln
      (asB (X (φ j)) (s j) (hs j)) (asB Y (R j) (hR j))
      (show 0 < ε j / 2 by positivity)
    refine ⟨Q, ?_⟩
    have hj := (fC8 j).2
    change cOg (asB (X (φ j)) (s j) (hs j))
      (asB Y (R j) (hR j)) < ε j / 2 at hj
    linarith
  choose Q hQ using hex
  refine ⟨φ, hφ, s, hjs, hs, Q, ?_⟩
  intro j
  simpa only [ε, one_div] using hQ j
end Poincare.GromovHausdorff
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open TopologicalSpace
universe u
namespace Poincare.GromovHausdorff
theorem ste
    {X : ℕ → axe.{u}} {Y : axe.{u}}
    [ProperSpace Y.carrier]
    (s t : ℕ → ℝ) (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j)
    (hs_top : Tendsto s atTop atTop) (ht_top : Tendsto t atTop atTop)
    (Q : ∀ j, bpS (asB (X j) (s j) (hs j))
      (asB Y (t j) (ht j)))
    (hQ : Tendsto (fun j => bnZ (Q j)) atTop (𝓝 0))
    {ρ : ℝ} (E : ∀ j, Set (X j).carrier) (hne : ∀ j, (E j).Nonempty)
    (hbound : ∀ j x, x ∈ E j → dist (X j).base x ≤ ρ) :
    ∃ φ : ℕ → ℕ, ∃ K : NonemptyCompacts Y.carrier, ∃ ε : ℕ → ℝ,
      StrictMono φ ∧ (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ hρs : ∀ j, ρ < s (φ j), ∃ hρt : ∀ j, ρ < t (φ j),
      ∃ hK : (K : Set Y.carrier) ⊆ Metric.closedBall Y.base ρ,
      (∀ j (x : E (φ j)), ∃ y : K,
        dist ((Q (φ j)).left
          ⟨x.val, Metric.mem_ball'.mpr ((hbound (φ j) x.val x.property).trans_lt (hρs j))⟩)
          ((Q (φ j)).right
          ⟨y.val, Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hK y.property)).trans_lt
            (hρt j))⟩) < ε j) ∧
      (∀ j (y : K), ∃ x : E (φ j),
        dist ((Q (φ j)).left
          ⟨x.val, Metric.mem_ball'.mpr ((hbound (φ j) x.val x.property).trans_lt (hρs j))⟩)
          ((Q (φ j)).right
          ⟨y.val, Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hK y.property)).trans_lt
            (hρt j))⟩) < ε j) := by
  classical
  let e : ℕ → ℝ := fun j => bnZ (Q j) + 1 / ((j : ℝ) + 1)
  have hQe (j : ℕ) : bnZ (Q j) < e j :=
    lt_add_of_pos_right _ (by positivity)
  have aqp (j : ℕ) : 0 < e j :=
    (gkU (Q j)).trans_lt (hQe j)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, add_zero] using
      hQ.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (((hs_top.eventually_gt_atTop (ρ + 2)).and
      (ht_top.eventually_gt_atTop (ρ + 2))).and
      (he.eventually_lt_const (by norm_num : (0 : ℝ) < 1)))
  have hJs (j : ℕ) : ρ + 2 < s (j + J) := (hJ (j + J) (by omega)).1.1
  have hJt (j : ℕ) : ρ + 2 < t (j + J) := (hJ (j + J) (by omega)).1.2
  have hJe (j : ℕ) : e (j + J) < 1 := (hJ (j + J) (by omega)).2
  let src (j : ℕ) (x : E (j + J)) : (asB (X (j + J)) (s (j + J)) (hs _)).carrier :=
    ⟨x.val, Metric.mem_ball'.mpr ((hbound _ x.val x.property).trans_lt (by linarith [hJs j]))⟩
  choose near iJ using fun j (x : E (j + J)) =>
    ght (Q (j + J)) (hQe _) (src j x)
  have hrad (j : ℕ) (x : E (j + J)) :
      dist Y.base (near j x).val ≤ ρ + e (j + J) := by
    have hh := (abs_lt.mp (d2F
      (Q (j + J)) (src j x) (near j x) (iJ j x))).1
    change -e (j + J) < dist (X (j + J)).base x.val - dist Y.base (near j x).val at hh
    linarith [hbound (j + J) x.val x.property]
  let C := Metric.closedBall Y.base (ρ + 1)
  let : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let nwS (j : ℕ) (x : E (j + J)) : C :=
    ⟨(near j x).val, by
      rw [Metric.mem_closedBall, dist_comm]
      linarith [hrad j x, hJe j]⟩
  let target (j : ℕ) (y : C) : (asB Y (t (j + J)) (ht _)).carrier :=
    ⟨y.val, Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp y.property).trans_lt (by linarith [hJt j]))⟩
  let : ∀ j, Nonempty (E (j + J)) := fun j => (hne (j + J)).to_subtype
  let czD (j : ℕ) : NonemptyCompacts C :=
    ⟨⟨closure (Set.range (nwS j)), isClosed_closure.isCompact⟩,
      (Set.range_nonempty (nwS j)).closure⟩
  obtain ⟨K₀, _, ψ, hψ, adI4⟩ := isCompact_univ.tendsto_subseq
    (x := czD) (fun _ => mem_univ _)
  let φ := fun j => ψ j + J
  have hφ : StrictMono φ := fun x y hxy => Nat.add_lt_add_right (hψ hxy) J
  let K : NonemptyCompacts Y.carrier := K₀.map Subtype.val continuous_subtype_val
  let d (j : ℕ) := dist (czD (ψ j)) K₀ + 1 / ((j : ℝ) + 1)
  have akF (j : ℕ) : 0 < d j := by dsimp [d]; positivity
  have hlt (j : ℕ) : Metric.hausdorffDist (czD (ψ j) : Set C) K₀ < d j :=
    lt_add_of_pos_right _ (by positivity)
  have hfinite (j : ℕ) : Metric.hausdorffEDist (czD (ψ j) : Set C) K₀ ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (czD (ψ j)).nonempty K₀.nonempty (czD (ψ j)).isCompact.isBounded K₀.isCompact.isBounded
  have hd : Tendsto d atTop (𝓝 0) := by
    have hh := tendsto_iff_dist_tendsto_zero.mp adI4
    simpa only [d, Function.comp_def, add_zero] using
      hh.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let ε (j : ℕ) := 2 * e (φ j) + d j
  have hεpos (j : ℕ) : 0 < ε j :=
    add_pos (mul_pos (by norm_num) (aqp _)) (akF _)
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Function.comp_def, mul_zero, add_zero] using
      ((he.comp hφ.tendsto_atTop).const_mul 2).add hd
  have yI (j : ℕ) (x : E (φ j)) :
      ∃ y ∈ K₀, dist ((Q (φ j)).left (src (ψ j) x))
        ((Q (φ j)).right (target (ψ j) y)) < ε j := by
    have cv9 : nwS (ψ j) x ∈ czD (ψ j) :=
      subset_closure (Set.mem_range_self _)
    obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt cv9 (hlt j) (hfinite j)
    refine ⟨y, hy, ?_⟩
    have hn := iJ (ψ j) x
    have ht' : dist (near (ψ j) x).val y.val < d j := hxy
    have hh := dist_triangle ((Q (φ j)).left (src (ψ j) x))
      ((Q (φ j)).right (near (ψ j) x)) ((Q (φ j)).right (target (ψ j) y))
    rw [(Q (φ j)).beU.dist_eq] at hh
    change dist ((Q (φ j)).left (src (ψ j) x)) ((Q (φ j)).right (target (ψ j) y)) ≤
      _ + dist (near (ψ j) x).val y.val at hh
    dsimp only [ε]
    linarith [aqp (φ j)]
  have wL (j : ℕ) (y : C) (hy : y ∈ K₀) :
      ∃ x : E (φ j), dist ((Q (φ j)).left (src (ψ j) x))
        ((Q (φ j)).right (target (ψ j) y)) < ε j := by
    obtain ⟨z, hz, hzy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hy (hlt j) (hfinite j)
    obtain ⟨z', ⟨x, rfl⟩, hzx⟩ := Metric.mem_closure_iff.mp hz (e (φ j)) (aqp (φ j))
    refine ⟨x, ?_⟩
    have hn := iJ (ψ j) x
    have hz' : dist z.val (near (ψ j) x).val < e (φ j) := hzx
    have hy' : dist z.val y.val < d j := hzy
    have hh := dist_triangle ((Q (φ j)).left (src (ψ j) x))
      ((Q (φ j)).right (near (ψ j) x)) ((Q (φ j)).right (target (ψ j) y))
    rw [(Q (φ j)).beU.dist_eq] at hh
    change dist ((Q (φ j)).left (src (ψ j) x)) ((Q (φ j)).right (target (ψ j) y)) ≤
      _ + dist (near (ψ j) x).val y.val at hh
    have htri := dist_triangle (near (ψ j) x).val z.val y.val
    rw [dist_comm (near (ψ j) x).val z.val] at htri
    dsimp only [ε]
    linarith
  have hK : (K : Set Y.carrier) ⊆ Metric.closedBall Y.base ρ := by
    intro y hy
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    have hle (j : ℕ) : dist Y.base y₀.val ≤ ρ + ε j := by
      obtain ⟨x, hx⟩ := wL j y₀ hy₀
      have hh := (abs_lt.mp (d2F
        (Q (φ j)) (src (ψ j) x) (target (ψ j) y₀) hx)).1
      change -ε j < dist (X (φ j)).base x.val - dist Y.base y₀.val at hh
      linarith [hbound (φ j) x.val x.property]
    rw [Metric.mem_closedBall, dist_comm]
    exact ge_of_tendsto (by simpa only [add_zero] using tendsto_const_nhds.add hε)
      (Eventually.of_forall hle)
  have hρs (j : ℕ) : ρ < s (φ j) := by linarith [hJs (ψ j)]
  have hρt (j : ℕ) : ρ < t (φ j) := by linarith [hJt (ψ j)]
  refine ⟨φ, K, ε, hφ, hεpos, hε, hρs, hρt, hK, ?_, ?_⟩
  · intro j x
    obtain ⟨y, hy, hxy⟩ := yI j x
    exact ⟨⟨y.val, ⟨y, hy, rfl⟩⟩, hxy⟩
  · intro j y
    obtain ⟨y₀, hy₀, hval⟩ := y.property
    obtain ⟨x, hx⟩ := wL j y₀ hy₀
    refine ⟨x, ?_⟩
    convert hx using 1
    congr 2
    exact Subtype.ext hval.symm
end Poincare.GromovHausdorff
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace Poincare.GromovHausdorff
universe u
theorem sAb
    {X : ℕ → aIy.{u}}
    {Y : aIy.{u}}
    (S : beS
      (fun j => (X j).toaxe) Y.toaxe)
    {ρ σ : ℝ} (hρσ : ρ < σ) (hcompact : Qg (Metric.closedBall Y.base σ))
    {k : ℕ} (x : ∀ j, Fin k → (X j).carrier)
    (hx : ∀ j i, dist (X j).base (x j i) ≤ ρ) :
    ∃ y : Fin k → Y.carrier, (∀ i, dist Y.base (y i) ≤ ρ) ∧
      ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), ∀ i,
        (S.comp φ hφ.tendsto_atTop).bj2 (fun j => x (φ j) i) (y i) := by
  induction k generalizing X with
  | zero =>
      refine ⟨Fin.elim0, ?_, id, strictMono_id, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ k ih =>
      obtain ⟨_, _, y₀, hy₀, φ, hφ, fCL⟩ :=
        e8I S hρσ hcompact
          (fun j => x j 0) (fun j => hx j 0)
      obtain ⟨y, hy, ψ, hψ, hconv⟩ :=
        ih (S.comp φ hφ.tendsto_atTop)
          (fun j i => x (φ j) i.succ) (fun j i => hx (φ j) i.succ)
      refine ⟨Fin.cons y₀ y, ?_, φ ∘ ψ, hφ.comp hψ, ?_⟩
      · exact Fin.cases hy₀ hy
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact Filter.Tendsto.comp fCL hψ.tendsto_atTop
        · exact hconv i
end Poincare.GromovHausdorff
end
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Curves
def cNs (horizontal : Bool) (z : ℝ × ℝ) : ℝ :=
  if horizontal then z.1 else z.2
def bNW (horizontal : Bool) (sign u : ℝ) : ℝ × ℝ :=
  if horizontal then (sign * u, 0) else (0, sign * u)
theorem adD2
    {g : ℝ → ℝ} (hg : ∀ᶠ t in 𝓝 0, Qs ℝ ∞ g t)
    (aLD : g 0 = 0) (hpos : 0 < deriv g 0)
    {V : Set ℝ} (hV : V ∈ 𝓝 0) :
    ∃ A : Qc ℝ ℝ,
      0 ∈ A.source ∧ A 0 = 0 ∧ A.target ⊆ V ∧
      (∀ t, A.symm t = g t) ∧ StrictMonoOn A A.source ∧
      Qd ℝ ∞ A A.source ∧ Qd ℝ ∞ A.symm A.target := by
  have hg0 := hg.self_of_nhds
  have a6j : ContinuousAt (deriv g) 0 :=
    (hg0.derivWithin (m := 0) (by simp)).continuousAt
  have akF : ∀ᶠ t in 𝓝 0, 0 < deriv g t :=
    continuousAt_const.eventually_lt a6j hpos
  obtain ⟨l, r, hzero, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((show ∀ᶠ t in 𝓝 0, t ∈ V from hV).and (hg.and akF))
  let W := Ioo l r
  have hWg (t : ℝ) (ht : t ∈ W) : Qs ℝ ∞ g t := (hsub ht).2.1
  have hWp (t : ℝ) (ht : t ∈ W) : 0 < deriv g t := (hsub ht).2.2
  have rZT : Qh g W := fun t ht => (hWg t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g W :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) rZT
      (fun t ht => hWp t (interior_subset ht))
  have e6S : IsOpenMap (W.domRestrict g) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro t
    have hd := ((hWg t t.property).hasStrictDerivAt (by simp)).hasStrictFDerivAt_equiv
      (ne_of_gt (hWp t t.property))
    change 𝓝 (g t) ≤ Filter.map (g ∘ Subtype.val) (𝓝 t)
    rw [← Filter.map_map, isOpen_Ioo.isOpenEmbedding_subtypeVal.map_nhds_eq,
      hd.map_nhds_eq_of_equiv]
  let G := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hmono.injOn.toPartialEquiv g W) rZT e6S isOpen_Ioo
  have rZU (t : ℝ) : G t = g t := rfl
  have hG0 : 0 ∈ G.source := hzero
  have hGt0 : 0 ∈ G.target := by simpa only [rZU, aLD] using G.map_source hG0
  have adD4 : G.symm 0 = 0 := by simpa only [rZU, aLD] using G.left_inv hG0
  have iJw : StrictMonoOn G G.source := hmono
  refine ⟨G.symm, hGt0, adD4, (fun t ht => (hsub ht).1),
    (fun _ => rfl), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_contra h
    have hle := iJw.monotoneOn (G.map_target hy) (G.map_target hx) (le_of_not_gt h)
    rw [G.right_inv hy, G.right_inv hx] at hle
    exact (not_le_of_gt hxy) hle
  · intro x hx
    have ht := G.map_target hx
    have hd := ((hWg (G.symm x) ht).hasStrictDerivAt (by simp)).hasStrictFDerivAt_equiv
      (ne_of_gt (hWp (G.symm x) ht))
    exact (G.contDiffAt_symm hx hd.hasFDerivAt (hWg (G.symm x) ht)).contDiffWithinAt
  · intro t ht
    exact (hWg t ht).contDiffWithinAt
theorem adD5
    {f : ℝ → ℝ × ℝ} (hf : DifferentiableAt ℝ f 0) (hfzero : f 0 = 0)
    (hreg : deriv f 0 ≠ 0)
    (aQm : ∀ᶠ t in 𝓝 0, (f t).1 = 0 ∨ (f t).2 = 0) :
    ∃ horizontal : Bool,
      deriv (fun t => cNs horizontal (f t)) 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 0,
        f t = bNW horizontal 1 (cNs horizontal (f t)) := by
  have jU (k : Bool) :
      Ql (fun t => cNs k (f t)) (cNs k (deriv f 0)) 0 := by
    cases k
    · simpa [cNs] using hf.hasDerivAt.hasFDerivAt.snd.hasDerivAt
    · simpa [cNs] using hf.hasDerivAt.hasFDerivAt.fst.hasDerivAt
  have hex : ∃ k : Bool, cNs k (deriv f 0) ≠ 0 := by
    by_cases h : (deriv f 0).1 = 0
    · refine ⟨false, ?_⟩
      simpa [cNs] using (show (deriv f 0).2 ≠ 0 from fun h' =>
        hreg (Prod.ext h h'))
    · exact ⟨true, h⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, ?_, ?_⟩
  · rw [(jU k).deriv]
    exact hk
  · have hne : ∀ᶠ t in 𝓝 0, t ≠ 0 → cNs k (f t) ≠ 0 := by
      simpa using eventually_nhdsWithin_iff.mp ((jU k).eventually_ne (c := 0) hk)
    filter_upwards [aQm, hne] with t ht hn
    by_cases aBR : t = 0
    · subst t
      cases k <;> ext <;> simp [hfzero, cNs, bNW]
    have hc := hn aBR
    cases k
    · simp only [cNs, Bool.false_eq_true, ite_false] at hc
      ext <;> simp [bNW, cNs, ht.resolve_right hc]
    · simp only [cNs, ite_true] at hc
      ext <;> simp [bNW, cNs, ht.resolve_left hc]
theorem adD6
    {f : ℝ → ℝ × ℝ} {U : Set ℝ} (hU : IsOpen U) (hzero : (0 : ℝ) ∈ U)
    (hf : Qd ℝ ∞ f U) (hfzero : f 0 = 0) (hreg : deriv f 0 ≠ 0)
    (aQm : ∀ᶠ t in 𝓝 0, (f t).1 = 0 ∨ (f t).2 = 0) :
    ∃ (horizontal : Bool) (sign δ : ℝ) (A : Qc ℝ ℝ),
      (sign = 1 ∨ sign = -1) ∧ 0 < δ ∧ A 0 = 0 ∧
      Icc 0 δ ⊆ A.source ∧ A.target ⊆ U ∧ StrictMonoOn A A.source ∧
      Qd ℝ ∞ A A.source ∧ Qd ℝ ∞ A.symm A.target ∧
      (∀ t, A.symm t = sign * cNs horizontal (f t)) ∧
      (∀ u ∈ A.source, f (A u) = bNW horizontal sign u) ∧
      (∀ u ∈ Ioc 0 δ, 0 < A u ∧
        A '' Icc 0 u = Icc 0 (A u) ∧
        f '' Icc 0 (A u) = bNW horizontal sign '' Icc 0 u) := by
  have hf0 := hf.contDiffAt (hU.mem_nhds hzero)
  obtain ⟨k, hk, mJ⟩ := adD5
    (hf0.differentiableAt (by simp)) hfzero hreg aQm
  let g : ℝ → ℝ := fun t => cNs k (f t)
  have hg (t : ℝ) (ht : t ∈ U) : Qs ℝ ∞ g t := by
    cases k
    · exact (hf.contDiffAt (hU.mem_nhds ht)).snd
    · exact (hf.contDiffAt (hU.mem_nhds ht)).fst
  obtain ⟨sign, hsign, hpos⟩ : ∃ sign : ℝ,
      (sign = 1 ∨ sign = -1) ∧ 0 < sign * deriv g 0 := by
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by simpa using hpos⟩
  have adD7 : sign * sign = 1 := by rcases hsign with rfl | rfl <;> norm_num
  let q : ℝ → ℝ := fun t => sign * g t
  have c8b : ∀ᶠ t in 𝓝 0, Qs ℝ ∞ q t := by
    filter_upwards [hU.mem_nhds hzero] with t ht
    exact contDiffAt_const.mul (hg t ht)
  have ajO : q 0 = 0 := by cases k <;> simp [q, g, cNs, hfzero]
  have hqpos : 0 < deriv q 0 := by
    have hd := ((hg 0 hzero).differentiableAt (by simp)).hasDerivAt.const_mul sign
    rw [hd.deriv]
    exact hpos
  obtain ⟨A, hA0, a5e, bzP, cJ3, f0M, cQa, adD8⟩ :=
    adD2 c8b ajO hqpos
      ((show ∀ᶠ t in 𝓝 0, t ∈ U from hU.mem_nhds hzero).and mJ)
  have kxW (u : ℝ) (hu : u ∈ A.source) :
      f (A u) = bNW k sign u := by
    have ht := bzP (A.map_source hu)
    have hq : sign * g (A u) = u := by simpa only [cJ3] using A.left_inv hu
    have ag6 : g (A u) = sign * u := by
      calc
        g (A u) = (sign * sign) * g (A u) := by rw [adD7, one_mul]
        _ = sign * u := by rw [mul_assoc, hq]
    rw [ht.2]
    change bNW k 1 (g (A u)) = bNW k sign u
    rw [ag6]
    cases k <;> simp [bNW]
  obtain ⟨l, r, h0, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (A.open_source.mem_nhds hA0)
  let δ := r / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [h0.2]
  have bxD : Icc 0 δ ⊆ A.source := by
    intro u hu
    exact hsub ⟨h0.1.trans_le hu.1, by dsimp [δ] at hu; linarith [hu.2, h0.2]⟩
  refine ⟨k, sign, δ, A, hsign, hδ, a5e, bxD,
    (fun t ht => (bzP ht).1), f0M, cQa, adD8,
    cJ3, kxW, ?_⟩
  intro u hu
  have husub : Icc 0 u ⊆ A.source := (Icc_subset_Icc_right hu.2).trans bxD
  have huA : u ∈ A.source := husub (right_mem_Icc.mpr hu.1.le)
  have hAu : 0 < A u := by simpa only [a5e] using f0M hA0 huA hu.1
  have himage : A '' Icc 0 u = Icc 0 (A u) := by
    simpa only [a5e] using (A.continuousOn.mono husub).image_Icc_of_monotoneOn
      hu.1.le (f0M.monotoneOn.mono husub)
  refine ⟨hAu, himage, ?_⟩
  rw [← himage, image_image]
  exact image_congr (fun t ht => kxW t (husub ht))
end Poincare.Topology.Plane.Curves
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Curves
private theorem adE4
    {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hg : Qd ℝ ∞ g U)
    (h0 : (0 : ℝ) ∈ U) (hpos : 0 < deriv g 0) :
    ∃ (l u : ℝ) (G : Qc ℝ ℝ),
      l < 0 ∧ 0 < u ∧ G.source = Ioo l u ∧ (∀ t, G t = g t) ∧
      (∀ t ∈ G.source, 0 < deriv g t) ∧ StrictMonoOn G G.source ∧
      Qd ℝ ∞ G G.source ∧ Qd ℝ ∞ G.symm G.target := by
  have hdc := hg.continuousOn_deriv_of_isOpen hU (by simp)
  have hopen : IsOpen (U ∩ {t | 0 < deriv g t}) :=
    hdc.isOpen_inter_preimage hU isOpen_Ioi
  obtain ⟨l, u, hzero, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hopen.mem_nhds ⟨h0, hpos⟩)
  have hWU : Ioo l u ⊆ U := fun _ ht => (hsub ht).1
  have bx1 : ∀ t ∈ Ioo l u, 0 < deriv g t := fun _ ht => (hsub ht).2
  have hmono : StrictMonoOn g (Ioo l u) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hg.continuousOn.mono hWU)
      (fun t ht => bx1 t (interior_subset ht))
  have e6S : IsOpenMap ((Ioo l u).domRestrict g) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro t
    have ghf : Qs ℝ ∞ g t :=
      (hg t (hWU t.property)).contDiffAt (hU.mem_nhds (hWU t.property))
    have hd := (ghf.hasStrictDerivAt (by simp)).hasStrictFDerivAt_equiv
      (ne_of_gt (bx1 t t.property))
    change 𝓝 (g t) ≤ Filter.map (g ∘ Subtype.val) (𝓝 t)
    rw [← Filter.map_map, isOpen_Ioo.isOpenEmbedding_subtypeVal.map_nhds_eq,
      hd.map_nhds_eq_of_equiv]
  let G := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hmono.injOn.toPartialEquiv g (Ioo l u)) (hg.continuousOn.mono hWU) e6S isOpen_Ioo
  refine ⟨l, u, G, hzero.1, hzero.2, rfl, fun _ => rfl, bx1, hmono,
    hg.mono hWU, ?_⟩
  intro y hy
  have hys : G.symm y ∈ Ioo l u := G.map_target hy
  have ghf : Qs ℝ ∞ g (G.symm y) :=
    (hg _ (hWU hys)).contDiffAt (hU.mem_nhds (hWU hys))
  have hd := (ghf.hasStrictDerivAt (by simp)).hasStrictFDerivAt_equiv
    (ne_of_gt (bx1 _ hys))
  exact (G.contDiffAt_symm hy hd.hasFDerivAt ghf).contDiffWithinAt
def cPs (lo : ℝ → ℝ) (a u w r : ℝ) : ℝ :=
  lo a + r * w - lo (a + r * u)
@[simp] theorem afEm (lo : ℝ → ℝ) (a u w : ℝ) :
    cPs lo a u w 0 = 0 := by simp [cPs]
structure c8B (lo : ℝ → ℝ) (a u w : ℝ) where
  parameter : Qc ℝ ℝ
  nvR : ∃ l < (0 : ℝ), ∃ r > (0 : ℝ), parameter.source = Ioo l r
  map_eq : ∀ r, parameter r = cPs lo a u w r
  kRQ : ∀ r ∈ parameter.source, 0 < deriv parameter r
  strictMono : StrictMonoOn parameter parameter.source
  smooth : Qd ℝ ∞ parameter parameter.source
  ce9 : Qd ℝ ∞ parameter.symm parameter.target
theorem r0f {lo : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hlo : Qd ℝ ∞ lo U) {a u w : ℝ} (ha : a ∈ U)
    (adx : 0 < w - deriv lo a * u) : Nonempty (c8B lo a u w) := by
  let V : Set ℝ := (fun r => a + r * u) ⁻¹' U
  have hV : IsOpen V := hU.preimage (by fun_prop)
  have hV0 : (0 : ℝ) ∈ V := by simpa [V] using ha
  have ju : Qd ℝ ∞ (cPs lo a u w) V := by
    exact (contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const)).sub
      (hlo.comp (contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const)) (fun _ hr => hr))
  have cOb : Ql lo (deriv lo a) a :=
    ((hlo a ha).contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp) |>.hasDerivAt
  have adE5 : Ql (fun r : ℝ => a + r * u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add a
  have feI : Ql (fun r : ℝ => lo (a + r * u)) (deriv lo a * u) 0 := by
    have kRR : HasDerivAt lo (deriv lo a) (a + 0 * u) := by simpa using cOb
    exact kRR.comp (0 : ℝ) adE5
  have hd : Ql (cPs lo a u w) (w - deriv lo a * u) 0 := by
    change Ql (fun r : ℝ => lo a + r * w - lo (a + r * u)) _ _
    convert! (((hasDerivAt_id (0 : ℝ)).mul_const w).const_add (lo a)).sub feI using 1
    simp
  obtain ⟨l, r, G, hl, hr, hsource, hmap, mo, hmono, hsmooth, hinv⟩ :=
    adE4 hV ju hV0 (hd.deriv.symm ▸ adx)
  refine ⟨⟨G, ⟨l, hl, r, hr, hsource⟩, hmap, ?_, hmono, hsmooth, hinv⟩⟩
  have heq : (G : ℝ → ℝ) = cPs lo a u w := funext hmap
  simpa only [heq] using mo
namespace c8B
variable {lo : ℝ → ℝ} {a u w : ℝ} (C : c8B lo a u w)
theorem dNV : (0 : ℝ) ∈ C.parameter.source := by
  obtain ⟨l, hl, r, hr, heq⟩ := C.nvR
  rw [heq]
  exact ⟨hl, hr⟩
@[simp] theorem dQF : C.parameter 0 = 0 := by rw [C.map_eq]; simp
theorem g2b : (0 : ℝ) ∈ C.parameter.target := by
  simpa only [C.dQF] using C.parameter.map_source C.dNV
@[simp] theorem inverse_zero : C.parameter.symm 0 = 0 := by
  simpa only [C.dQF] using C.parameter.left_inv C.dNV
noncomputable def horizontal (z : ℝ) : ℝ := a + C.parameter.symm z * u
@[simp] theorem kzn : C.horizontal 0 = a := by simp [horizontal]
theorem fGo : Qd ℝ ∞ C.horizontal C.parameter.target :=
  contDiffOn_const.add (C.ce9.mul contDiffOn_const)
theorem eJS {z : ℝ} (hz : z ∈ C.parameter.target) :
    (C.horizontal z, lo (C.horizontal z) + z) =
      (a + C.parameter.symm z * u, lo a + C.parameter.symm z * w) := by
  have h := C.parameter.right_inv hz
  rw [C.map_eq] at h
  refine Prod.ext (by rfl) ?_
  dsimp [horizontal, cPs] at *
  linarith
theorem n6S {z : ℝ} (hz : z ∈ C.parameter.target) :
    0 < deriv C.parameter.symm z := by
  have hs := C.parameter.map_target hz
  have hp := C.kRQ _ hs
  have hd : Ql C.parameter (deriv C.parameter (C.parameter.symm z))
      (C.parameter.symm z) :=
    ((C.smooth _ hs).contDiffAt (C.parameter.open_source.mem_nhds hs)).differentiableAt
      (by simp) |>.hasDerivAt
  rw [(C.parameter.hasDerivAt_symm hz hp.ne' hd).deriv]
  exact inv_pos.mpr hp
theorem c8C {r : ℝ} (hr : r ∈ C.parameter.source) :
    C.horizontal (C.parameter r) = a + r * u := by
  simp only [horizontal, C.parameter.left_inv hr]
theorem eNE {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ r ∈ Ioo (0 : ℝ) ε,
      r ∈ C.parameter.source ∧ C.parameter r ∈ Ioo (0 : ℝ) δ := by
  have ju : ∀ᶠ r in 𝓝 (0 : ℝ), C.parameter r ∈ Ioo (-δ) δ := by
    apply (C.parameter.continuousAt C.dNV).preimage_mem_nhds
    rw [C.dQF]
    exact isOpen_Ioo.mem_nhds ⟨by linarith, hδ⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (C.parameter.open_source.mem_nhds C.dNV) ju)
  refine ⟨ε, hε, fun r hr => ?_⟩
  have h := hball (show r ∈ Metric.ball (0 : ℝ) ε by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr.1] using hr.2)
  refine ⟨h.1, ?_, h.2.2⟩
  simpa only [C.dQF] using C.strictMono C.dNV h.1 hr.1
end c8B
structure aF9 (lo : ℝ → ℝ) (a b ua wa ub wb : ℝ) where
  left : c8B lo a ua wa
  right : c8B lo b ub wb
  radius : ℝ
  radius_pos : 0 < radius
  ffe : Ioo (-radius) radius ⊆ left.parameter.target ∩ right.parameter.target
  separated : ∀ z ∈ Ioo (-radius) radius, left.horizontal z < right.horizontal z
theorem oDv {lo : ℝ → ℝ} {Ua Ub : Set ℝ}
    (hUa : IsOpen Ua) (hloA : Qd ℝ ∞ lo Ua)
    (hUb : IsOpen Ub) (hloB : Qd ℝ ∞ lo Ub)
    {a b ua wa ub wb : ℝ} (hab : a < b) (ha : a ∈ Ua) (hb : b ∈ Ub)
    (ia2 : 0 < wa - deriv lo a * ua) (eN8 : 0 < wb - deriv lo b * ub) :
    Nonempty (aF9 lo a b ua wa ub wb) := by
  obtain ⟨L⟩ := r0f hUa hloA ha ia2
  obtain ⟨R⟩ := r0f hUb hloB hb eN8
  have hLc : ContinuousAt L.horizontal 0 :=
    L.fGo.continuousOn.continuousAt
      (L.parameter.open_target.mem_nhds L.g2b)
  have hRc : ContinuousAt R.horizontal 0 :=
    R.fGo.continuousOn.continuousAt
      (R.parameter.open_target.mem_nhds R.g2b)
  have hsep : ∀ᶠ z in 𝓝 (0 : ℝ), L.horizontal z < R.horizontal z :=
    hLc.eventually_lt hRc (by simpa only [L.kzn, R.kzn] using hab)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (L.parameter.open_target.mem_nhds L.g2b)
      (R.parameter.open_target.mem_nhds R.g2b)) hsep)
  have adX {z : ℝ} (hz : z ∈ Ioo (-δ) δ) :
      (z ∈ L.parameter.target ∧ z ∈ R.parameter.target) ∧ L.horizontal z < R.horizontal z := by
    apply hball
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt, mem_Ioo] using hz
  exact ⟨⟨L, R, δ, hδ, fun _ hz => (adX hz).1, fun _ hz => (adX hz).2⟩⟩
namespace aF9
variable {lo : ℝ → ℝ} {a b ua wa ub wb : ℝ}
  (P : aF9 lo a b ua wa ub wb)
noncomputable abbrev A : ℝ → ℝ := P.left.horizontal
noncomputable abbrev B : ℝ → ℝ := P.right.horizontal
@[simp] theorem A_zero : P.A 0 = a := P.left.kzn
@[simp] theorem cGR : P.B 0 = b := P.right.kzn
theorem dNT : Qd ℝ ∞ P.A (Ioo (-P.radius) P.radius) :=
  P.left.fGo.mono (fun _ hz => (P.ffe hz).1)
theorem dk6 : Qd ℝ ∞ P.B (Ioo (-P.radius) P.radius) :=
  P.right.fGo.mono (fun _ hz => (P.ffe hz).2)
theorem nvU {z : ℝ} (hz : z ∈ Ioo (-P.radius) P.radius) :
    (P.A z, lo (P.A z) + z) =
      (a + P.left.parameter.symm z * ua, lo a + P.left.parameter.symm z * wa) :=
  P.left.eJS (P.ffe hz).1
theorem nvV {z : ℝ} (hz : z ∈ Ioo (-P.radius) P.radius) :
    (P.B z, lo (P.B z) + z) =
      (b + P.right.parameter.symm z * ub, lo b + P.right.parameter.symm z * wb) :=
  P.right.eJS (P.ffe hz).2
noncomputable def coordinates {X : Set ℝ} (hX : IsOpen X) (hlo : Qd ℝ ∞ lo X) :
    Qc (ℝ × ℝ) (ℝ × ℝ) :=
  dvY isOpen_Ioo P.dNT P.dk6 P.separated hX hlo
theorem a33 {X : Set ℝ} (hX : IsOpen X) (hlo : Qd ℝ ∞ lo X)
    (q : ℝ × ℝ) : P.coordinates hX hlo q = b4Z P.A P.B lo q :=
  rZ2 isOpen_Ioo P.dNT P.dk6 P.separated hX hlo q
theorem eoL {X : Set ℝ} (hX : IsOpen X) (hlo : Qd ℝ ∞ lo X) :
    Qd ℝ ∞ (P.coordinates hX hlo) (P.coordinates hX hlo).source :=
  adEC isOpen_Ioo P.dNT P.dk6 P.separated hX hlo
theorem ldc {X : Set ℝ} (hX : IsOpen X) (hlo : Qd ℝ ∞ lo X) :
    Qd ℝ ∞ (P.coordinates hX hlo).symm (P.coordinates hX hlo).target :=
  adED isOpen_Ioo P.dNT P.dk6 P.separated hX hlo
end aF9
end Poincare.Topology.Plane.Curves
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace Poincare.Topology.Plane.Curves
variable {E : Type*} [Qe E] [Qk ℝ E]
theorem adE0
    (A B : E ≃L[ℝ] (ℝ × ℝ)) {v d : E} {r s f' g' : ℝ}
    (hs : s ≠ 0) (hAv : A v = r • ((1 : ℝ), f'))
    (hBv : B v = s • ((1 : ℝ), g'))
    (hAd : (A d).2 - f' * (A d).1 ≠ 0) :
    (B d).2 - g' * (B d).1 ≠ 0 := by
  intro hzero
  let c := (B d).1 / s
  have hdc : d = c • v := by
    apply B.injective
    rw [map_smul, hBv, smul_smul]
    have hcs : c * s = (B d).1 := by dsimp [c]; exact div_mul_cancel₀ _ hs
    rw [hcs]
    apply Prod.ext
    · simp
    · change (B d).2 = (B d).1 * g'
      linarith
  apply hAd
  rw [hdc, map_smul, hAv, smul_smul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
  ring
theorem r0b
    (A B : E ≃L[ℝ] (ℝ × ℝ)) {p v d : E} {r s f' : ℝ} {g : ℝ → ℝ}
    (hs : s ≠ 0) (hAv : A v = r • ((1 : ℝ), f'))
    (hBv : B v = s • ((1 : ℝ), deriv g (B p).1))
    (hAd : (A d).2 - f' * (A d).1 ≠ 0)
    (hg : DifferentiableAt ℝ g (B p).1) (hp : (B p).2 = g (B p).1)
    (kH : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < (B (p + t • d)).2 - g (B (p + t • d)).1) :
    0 < (B d).2 - deriv g (B p).1 * (B d).1 := by
  let f : ℝ → ℝ := fun t => (B (p + t • d)).2 - g (B (p + t • d)).1
  have hx : Ql (fun t : ℝ => (B (p + t • d)).1) (B d).1 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (B p).1).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (B d).1) using 1 <;>
      simp [map_add, map_smul, Pi.add_def]
  have hy : Ql (fun t : ℝ => (B (p + t • d)).2) (B d).2 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (B p).2).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (B d).2) using 1 <;>
      simp [map_add, map_smul, Pi.add_def]
  have hgc : Ql (fun t : ℝ => g (B (p + t • d)).1)
      (deriv g (B p).1 * (B d).1) 0 := by
    have hg' : Ql g (deriv g (B p).1) (B (p + (0 : ℝ) • d)).1 := by
      simpa only [zero_smul, add_zero] using hg.hasDerivAt
    exact hg'.comp 0 hx
  have hf : Ql f ((B d).2 - deriv g (B p).1 * (B d).1) 0 :=
    hy.sub hgc
  have hfzero : f 0 = 0 := by simp only [f, zero_smul, add_zero, hp, sub_self]
  have hnonneg : 0 ≤ (B d).2 - deriv g (B p).1 * (B d).1 := by
    apply ge_of_tendsto hf.tendsto_slope_zero_right
    filter_upwards [kH, self_mem_nhdsWithin] with t ht htpos
    have lcg : 0 < t := htpos
    simpa only [zero_add, hfzero, sub_zero, smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr lcg.le) ht.le
  exact lt_of_le_of_ne hnonneg (Ne.symm (adE0 A B hs hAv hBv hAd))
end Poincare.Topology.Plane.Curves
end
section
set_option autoImplicit true
namespace Poincare.Topology.Plane.Jordan
open Metric Set Function Bornology
theorem lbY
    {r : sphere (0 : Qa ℝ (Fin 2)) 1 → Qa ℝ (Fin 2)}
    (hcont : Qj r) (hinj : Injective r) :
    ∃ U V : Set (Qa ℝ (Fin 2)),
      IsOpen U ∧ IsOpen V ∧ IsPathConnected U ∧ IsPathConnected V ∧
      IsBounded U ∧ ¬ IsBounded V ∧
      Disjoint U V ∧ U ∪ V = (range r)ᶜ ∧
      frontier U = range r ∧ frontier V = range r ∧
      Qg (closure U) := by
  obtain ⟨x, hx, hxb⟩ := adzn Brouwer.gOh hcont hinj
  obtain ⟨y, hy, hyu⟩ := adzo r hcont
  let U := connectedComponentIn (range r)ᶜ x
  let V := connectedComponentIn (range r)ᶜ y
  have hne : U ≠ V := by
    intro h
    apply hyu
    change IsBounded V
    rw [← h]
    exact hxb
  refine ⟨U, V, i7W r hcont x, i7W r hcont y,
    kyQ r hcont hx, kyQ r hcont hy,
    hxb, hyu, ?_, ?_, ?_, ?_, hxb.isCompact_closure⟩
  · refine disjoint_left.mpr fun z hzU hzV => hne ?_
    exact (connectedComponentIn_eq hzU).trans (connectedComponentIn_eq hzV).symm
  · apply Subset.antisymm
    · exact union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
    · intro z hz
      by_cases hzb : IsBounded (connectedComponentIn (range r)ᶜ z)
      · left
        have heq := adzp Brouwer.gOh hcont hinj z hz x hx hzb hxb
        change z ∈ connectedComponentIn (range r)ᶜ x
        rw [← heq]
        exact mem_connectedComponentIn hz
      · right
        have heq := adzq r hcont hzb hyu
        change z ∈ connectedComponentIn (range r)ᶜ y
        rw [← heq]
        exact mem_connectedComponentIn hz
  · exact nuo Brouwer.gOh hcont hinj hx ⟨y, hy, hne.symm⟩
  · exact nuo Brouwer.gOh hcont hinj hy ⟨x, hx, hne⟩
end Poincare.Topology.Plane.Jordan
end
section
open Set Metric
namespace Poincare.Topology.Plane.anf
theorem adFd {C : Set Plane} (hC : Bornology.IsBounded C) :
    ∃ b : Qt (Fin 3) ℝ Plane, C ⊆ convexHull ℝ (range b) := by
  obtain ⟨R, hR, hball⟩ := hC.subset_ball_lt 0 (0 : Plane)
  have hab : -3 * R < R := by linarith
  have hcd : -R < 7 * R := by linarith
  refine ⟨Poincare.Topology.Plane.Triangles.bdz hab hcd, ?_⟩
  intro z hz
  have hn : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hball hz
  have hx : -R < z 0 ∧ z 0 < R := abs_lt.mp ((PiLp.norm_apply_le z 0).trans_lt hn)
  have hy : -R < z 1 ∧ z 1 < R := abs_lt.mp ((PiLp.norm_apply_le z 1).trans_lt hn)
  rw [Poincare.Topology.Plane.Triangles.fGm]
  refine ⟨div_nonneg (by linarith) (by linarith), ?_, ?_⟩
  · rw [div_le_div_iff₀ (by linarith : 0 < 7 * R - -R) (by linarith : 0 < R - -3 * R)]
    nlinarith [mul_lt_mul_of_pos_right hx.1 hR, mul_lt_mul_of_pos_right hy.2 hR]
  · rw [div_le_iff₀ (by linarith : 0 < R - -3 * R)]
    linarith
end Poincare.Topology.Plane.anf
end
section
set_option autoImplicit true
namespace Poincare.Topology.Plane.anf
open Set
private theorem adFu
    {s : Set Plane} {x : Plane} (f g : Plane →ᵃ[ℝ] ℝ)
    (hf : ∀ y ∈ s, 0 ≤ f y) (hg : ∀ y ∈ s, 0 ≤ g y)
    (hx : x ∈ convexHull ℝ s) (hfx : f x = 0) (hgx : g x = 0)
    (hunique : ∀ y, f y = 0 → g y = 0 → y = x) : x ∈ s := by
  have adFv : x ∈ convexHull ℝ (s ∩ {y | f y = 0}) := by
    rw [← fLW s f hf]
    exact ⟨hx, hfx⟩
  have adFw : x ∈ convexHull ℝ ((s ∩ {y | f y = 0}) ∩ {y | g y = 0}) := by
    rw [← fLW _ g (fun y hy => hg y hy.1)]
    exact ⟨adFv, hgx⟩
  obtain ⟨y, hy⟩ := convexHull_nonempty_iff.mp ⟨x, adFw⟩
  exact hunique y hy.1.2 hy.2 ▸ hy.1.1
noncomputable def fAb (S : Finset Plane) : List (Plane →ᵃ[ℝ] ℝ) :=
  S.toList.flatMap fun x => [ghj (x 0), ghk (x 1)]
theorem adFx {S : Finset Plane} {x : Plane} (hx : x ∈ S) :
    ghj (x 0) ∈ fAb S := by
  simp only [fAb, List.mem_flatMap]
  exact ⟨x, by simpa using hx, by simp⟩
theorem adFy {S : Finset Plane} {x : Plane} (hx : x ∈ S) :
    ghk (x 1) ∈ fAb S := by
  simp only [fAb, List.mem_flatMap]
  exact ⟨x, by simpa using hx, by simp⟩
namespace vE
variable (M : vE)
theorem nwh
    {f g : Plane →ᵃ[ℝ] ℝ} (hf : M.aFJ f) (hg : M.aFJ g)
    {x : Plane} (hfx : f x = 0) (hgx : g x = 0)
    (hunique : ∀ y, f y = 0 → g y = 0 → y = x)
    {t : Finset M.Vertex} (ht : t ∈ M.triangles)
    (hx : x ∈ M.tobzA.cxE t) : x ∈ M.position '' (t : Set M.Vertex) := by
  have orient (a : Plane →ᵃ[ℝ] ℝ) (ha : M.aFJ a) :
      ∃ b : Plane →ᵃ[ℝ] ℝ, (∀ v ∈ t, 0 ≤ b (M.position v)) ∧
        ∀ y, b y = 0 ↔ a y = 0 := by
    rcases ha t ht with ha | ha
    · exact ⟨a, ha, fun _ => Iff.rfl⟩
    · exact ⟨-a, (fun v hv => by simpa using ha v hv), fun y => by simp⟩
  obtain ⟨f', hf', gIa⟩ := orient f hf
  obtain ⟨g', hg', cCB⟩ := orient g hg
  apply adFu f' g'
    (fun y hy => ?_) (fun y hy => ?_) hx ((gIa x).mpr hfx) ((cCB x).mpr hgx)
    (fun y hyf hyg => hunique y ((gIa y).mp hyf) ((cCB y).mp hyg))
  · obtain ⟨v, hv, rfl⟩ := hy
    exact hf' v hv
  · obtain ⟨v, hv, rfl⟩ := hy
    exact hg' v hv
noncomputable def dQD (S : Finset Plane) : vE :=
  M.ac7 (fAb S)
theorem oH5 (S : Finset Plane) :
    (M.dQD S).tobzA.support = M.tobzA.support :=
  M.bxH (fAb S)
theorem adFz (S : Finset Plane)
    {x : Plane} (hxS : x ∈ S) {t : Finset (M.dQD S).Vertex}
    (ht : t ∈ (M.dQD S).triangles)
    (hx : x ∈ (M.dQD S).tobzA.cxE t) :
    x ∈ (M.dQD S).position '' (t : Set (M.dQD S).Vertex) := by
  apply (M.dQD S).nwh
    (M.dNG (fAb S) (adFx hxS))
    (M.dNG (fAb S) (adFy hxS))
    (by simp) (by simp) ?_ ht hx
  intro y hy0 hy1
  apply adFe
  · simpa using sub_eq_zero.mp hy0
  · simpa using sub_eq_zero.mp hy1
theorem uOJ (S : Finset Plane)
    {x : Plane} (hxS : x ∈ S) (hx : x ∈ M.tobzA.support) :
    ∃ t ∈ (M.dQD S).triangles,
      ∃ v ∈ t, (M.dQD S).position v = x := by
  have hx' : x ∈ (M.dQD S).tobzA.support := by
    rwa [M.oH5]
  rw [(M.dQD S).toPlaneComplex_support] at hx'
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx'
  obtain ⟨v, hv, hvx⟩ := M.adFz S hxS ht hxt
  exact ⟨t, ht, v, hv, hvx⟩
end vE
end Poincare.Topology.Plane.anf
end
section
open Set
open scoped ContDiff Topology Matrix
namespace Poincare.Topology.Plane.Triangles
variable {E : Type*} [Qe E] [Qk ℝ E]
noncomputable def bva (F : Qc (ℝ × ℝ) E) (ε : ℝ) (z : E) : ℝ :=
  (F.symm z).1 + (F.symm z).2 - ε
private theorem rZQ
    (F : Qc (ℝ × ℝ) E)
    (hF : Qd ℝ ∞ F F.source) (hI : Qd ℝ ∞ F.symm F.target)
    {q : ℝ × ℝ} (hq : q ∈ F.source) :
    Function.LeftInverse (fderiv ℝ F.symm (F q)) (fderiv ℝ F q) := by
  have hdF := ((hF q hq).contDiffAt (F.open_source.mem_nhds hq)).differentiableAt
    (by simp) |>.hasFDerivAt
  have hdI := ((hI (F q) (F.map_source hq)).contDiffAt
    (F.open_target.mem_nhds (F.map_source hq))).differentiableAt (by simp) |>.hasFDerivAt
  have he := (hdI.comp q hdF).unique
    ((hasFDerivAt_id q).congr_of_eventuallyEq (F.eventually_left_inverse hq))
  intro v
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L v) he
private theorem kzf
    (F : Qc (ℝ × ℝ) E) (hI : Qd ℝ ∞ F.symm F.target)
    (ε : ℝ) {q : ℝ × ℝ} (hq : q ∈ F.source) (v : E) :
    fderiv ℝ (bva F ε) (F q) v =
      (fderiv ℝ F.symm (F q) v).1 + (fderiv ℝ F.symm (F q) v).2 := by
  unfold bva
  have hdI := ((hI (F q) (F.map_source hq)).contDiffAt
    (F.open_target.mem_nhds (F.map_source hq))).differentiableAt (by simp) |>.hasFDerivAt
  have he := congrArg (fun L : E →L[ℝ] ℝ => L v) ((hdI.fst.add hdI.snd).sub_const ε).fderiv
  simpa only [Pi.add_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] using he
omit [Qk ℝ E] in
theorem rZI
    (F : Qc (ℝ × ℝ) E) {ε : ℝ}
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ⊆ F.source) :
    ∀ z ∈ F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε}, bva F ε z ≤ 0 := by
  rintro z ⟨q, hq, rfl⟩
  rw [bva, F.left_inv (hsource hq)]
  exact sub_nonpos.mpr hq.2.2
theorem kQ4
    (F : Qc (ℝ × ℝ) E) (hF : Qd ℝ ∞ F F.source)
    {ε : ℝ} (hε : 0 < ε)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ⊆ F.source)
    (ahd : ∀ t ∈ Icc (0 : ℝ) 1, F ((1 - t) * ε, t * ε) =
      (1 - t) • F (ε, 0) + t • F (0, ε))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fderiv ℝ F ((1 - t) * ε, t * ε) (-ε, ε) = F (0, ε) - F (ε, 0) := by
  have hq : ((1 - t) * ε, t * ε) ∈ F.source := hsource
    ⟨mul_nonneg (sub_nonneg.mpr ht.2) hε.le, mul_nonneg ht.1 hε.le, by dsimp; linarith⟩
  have hdF := ((hF _ hq).contDiffAt (F.open_source.mem_nhds hq)).differentiableAt
    (by simp) |>.hasFDerivAt
  have abf : Ql (fun u : ℝ => ((1 - u) * ε, u * ε)) (-ε, ε) t := by
    simpa using (((hasDerivAt_id t).const_sub 1).mul_const ε).prodMk
      ((hasDerivAt_id t).mul_const ε)
  have hd := hdF.comp_hasDerivAt (f := fun u : ℝ => ((1 - u) * ε, u * ε)) t abf
  have w8 : Ql (fun u : ℝ => (1 - u) • F (ε, 0) + u • F (0, ε))
      (F (0, ε) - F (ε, 0)) t := by
    convert! (((hasDerivAt_id t).const_sub 1).smul_const (F (ε, 0))).add
      ((hasDerivAt_id t).smul_const (F (0, ε))) using 1
    simp [sub_eq_add_neg, add_comm]
  have h9L := w8.hasDerivWithinAt.congr_of_mem ahd ht
  exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)).symm.trans
    (h9L.derivWithin (uniqueDiffOn_Icc_zero_one t ht))
theorem jxv
    (F : Qc (ℝ × ℝ) E)
    (hF : Qd ℝ ∞ F F.source) (hI : Qd ℝ ∞ F.symm F.target)
    {ε : ℝ} (hε : 0 < ε)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ⊆ F.source)
    (ahd : ∀ t ∈ Icc (0 : ℝ) 1, F ((1 - t) * ε, t * ε) =
      (1 - t) • F (ε, 0) + t • F (0, ε)) :
    Qi ℝ (![deriv (fun s : ℝ => F (s, 0)) ε,
      F (0, ε) - F (ε, 0)] : Fin 2 → E) ∧
    Qi ℝ (![deriv (fun t : ℝ => F (0, t)) ε,
      F (ε, 0) - F (0, ε)] : Fin 2 → E) ∧
    fderiv ℝ F.symm (F (ε, 0)) (F (0, ε) - F (ε, 0)) = (-ε, ε) ∧
    fderiv ℝ F.symm (F (0, ε)) (F (ε, 0) - F (0, ε)) = (ε, -ε) ∧
    fderiv ℝ (bva F ε) (F (ε, 0)) (deriv (fun s : ℝ => F (s, 0)) ε) = 1 ∧
    fderiv ℝ (bva F ε) (F (0, ε)) (deriv (fun t : ℝ => F (0, t)) ε) = 1 ∧
    fderiv ℝ (bva F ε) (F (ε, 0)) (F (0, ε) - F (ε, 0)) = 0 ∧
    fderiv ℝ (bva F ε) (F (0, ε)) (F (ε, 0) - F (0, ε)) = 0 := by
  have hq₁ : (ε, (0 : ℝ)) ∈ F.source := hsource ⟨hε.le, le_rfl, by simp⟩
  have hq₂ : ((0 : ℝ), ε) ∈ F.source := hsource ⟨le_rfl, hε.le, by simp⟩
  have gdW := rZQ F hF hI hq₁
  have kzg := rZQ F hF hI hq₂
  have hdF₁ := ((hF _ hq₁).contDiffAt (F.open_source.mem_nhds hq₁)).differentiableAt
    (by simp) |>.hasFDerivAt
  have hdF₂ := ((hF _ hq₂).contDiffAt (F.open_source.mem_nhds hq₂)).differentiableAt
    (by simp) |>.hasFDerivAt
  have b45 : deriv (fun s : ℝ => F (s, 0)) ε = fderiv ℝ F (ε, 0) (1, 0) :=
    (hdF₁.comp_hasDerivAt (f := fun s : ℝ => (s, 0)) ε
      ((hasDerivAt_id ε).prodMk (hasDerivAt_const ε (0 : ℝ)))).deriv
  have gqB : deriv (fun t : ℝ => F (0, t)) ε = fderiv ℝ F (0, ε) (0, 1) :=
    (hdF₂.comp_hasDerivAt (f := fun t : ℝ => (0, t)) ε
      ((hasDerivAt_const ε (0 : ℝ)).prodMk (hasDerivAt_id ε))).deriv
  have nvK : fderiv ℝ F (ε, 0) (-ε, ε) = F (0, ε) - F (ε, 0) := by
    simpa using kQ4 F hF hε hsource ahd (t := 0) ⟨le_rfl, zero_le_one⟩
  have nvL : fderiv ℝ F (0, ε) (ε, -ε) = F (ε, 0) - F (0, ε) := by
    have hc : fderiv ℝ F (0, ε) (-ε, ε) = F (0, ε) - F (ε, 0) := by
      simpa using kQ4 F hF hε hsource ahd (t := 1) ⟨zero_le_one, le_rfl⟩
    have hn := congrArg Neg.neg hc
    rw [← map_neg] at hn
    simpa using hn
  have adDY : Qi ℝ (![((1 : ℝ), (0 : ℝ)), (-ε, ε)] : Fin 2 → ℝ × ℝ) := by
    rw [linearIndependent_fin2]
    constructor
    · intro h
      exact hε.ne' (congrArg Prod.snd h)
    · intro a h
      have haε : a * ε = 0 := congrArg Prod.snd h
      have ha : a = 0 := (mul_eq_zero.mp haε).resolve_right hε.ne'
      have he := congrArg Prod.fst h
      simp [ha] at he
  have adDZ : Qi ℝ (![((0 : ℝ), (1 : ℝ)), (ε, -ε)] : Fin 2 → ℝ × ℝ) := by
    rw [linearIndependent_fin2]
    constructor
    · intro h
      exact hε.ne' (congrArg Prod.fst h)
    · intro a h
      have haε : a * ε = 0 := congrArg Prod.fst h
      have ha : a = 0 := (mul_eq_zero.mp haε).resolve_right hε.ne'
      have he := congrArg Prod.snd h
      simp [ha] at he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [b45, ← nvK]
    convert adDY.map_injOn (fderiv ℝ F (ε, 0)).toLinearMap gdW.injective.injOn using 1
    ext i
    fin_cases i <;> rfl
  · rw [gqB, ← nvL]
    convert adDZ.map_injOn (fderiv ℝ F (0, ε)).toLinearMap kzg.injective.injOn using 1
    ext i
    fin_cases i <;> rfl
  · rw [← nvK]
    exact gdW (-ε, ε)
  · rw [← nvL]
    exact kzg (ε, -ε)
  · rw [kzf F hI ε hq₁, b45, gdW]
    norm_num
  · rw [kzf F hI ε hq₂, gqB, kzg]
    norm_num
  · rw [kzf F hI ε hq₁, ← nvK, gdW]
    simp
  · rw [kzf F hI ε hq₂, ← nvL, kzg]
    simp
end Poincare.Topology.Plane.Triangles
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
noncomputable def bxc (c : Qa ℝ (Fin 2)) (r a : ℝ) :
    ℝ → Qa ℝ (Fin 2) :=
  fun t => Complex.orthonormalBasisOneI.repr
    (circleMap (Complex.orthonormalBasisOneI.repr.symm c) r (a + t * Real.pi))
theorem fAl (c : Qa ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) (a t : ℝ) :
    bxc c r a t ∈ sphere c r := by
  have himage := Complex.orthonormalBasisOneI.repr.image_sphere
    (Complex.orthonormalBasisOneI.repr.symm c) r
  rw [LinearIsometryEquiv.apply_symm_apply] at himage
  rw [← himage]
  exact ⟨_, circleMap_mem_sphere _ hr _, rfl⟩
theorem adKD (c : Qa ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (a : ℝ) :
    InjOn (bxc c r a) (Icc (0 : ℝ) 1) := by
  intro s hs t ht heq
  have hangle := eq_of_circleMap_eq hr.ne'
    (show |(a + s * Real.pi) - (a + t * Real.pi)| < 2 * Real.pi from by
      rw [abs_lt]
      constructor <;> nlinarith [Real.pi_pos,
        mul_nonneg hs.1 Real.pi_pos.le, mul_nonneg ht.1 Real.pi_pos.le,
        mul_le_mul_of_nonneg_right hs.2 Real.pi_pos.le,
        mul_le_mul_of_nonneg_right ht.2 Real.pi_pos.le])
    (Complex.orthonormalBasisOneI.repr.injective heq)
  nlinarith [Real.pi_pos]
theorem adKE
    (c : Qa ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    bxc c r a '' Icc (0 : ℝ) 1 ∩
        bxc c r (a + Real.pi) '' Icc (0 : ℝ) 1 ⊆
      {bxc c r a 0, bxc c r a 1} := by
  rintro x ⟨⟨t, ht, rfl⟩, ⟨u, hu, heq⟩⟩
  by_cases aBR : t = 0
  · exact Or.inl (congrArg (bxc c r a) aBR)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm aBR)
  have hangle := eq_of_circleMap_eq hr.ne'
    (show |(a + t * Real.pi) - (a + Real.pi + u * Real.pi)| < 2 * Real.pi from by
      rw [abs_lt]
      constructor <;> nlinarith [Real.pi_pos,
        mul_pos htpos Real.pi_pos, mul_nonneg hu.1 Real.pi_pos.le,
        mul_le_mul_of_nonneg_right ht.2 Real.pi_pos.le,
        mul_le_mul_of_nonneg_right hu.2 Real.pi_pos.le])
    (Complex.orthonormalBasisOneI.repr.injective heq.symm)
  have htone : t = 1 := by
    apply le_antisymm ht.2
    apply le_of_mul_le_mul_right (a := Real.pi) _ Real.pi_pos
    nlinarith [mul_nonneg hu.1 Real.pi_pos.le]
  exact Or.inr (congrArg (bxc c r a) htone)
theorem adKF
    (c : Qa ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    {i j : Fin 2} (hij : i ≠ j) :
    (bxc c r ((i : ℝ) * Real.pi) '' Icc (0 : ℝ) 1 ∩
      bxc c r ((j : ℝ) * Real.pi) '' Icc (0 : ℝ) 1).Finite := by
  have hfinite : (bxc c r 0 '' Icc (0 : ℝ) 1 ∩
      bxc c r Real.pi '' Icc (0 : ℝ) 1).Finite :=
    ((finite_singleton (bxc c r 0 1)).insert
      (bxc c r 0 0)).subset
      (by simpa using adKE c hr 0)
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simpa using hfinite
  · simpa [inter_comm] using hfinite
  · exact (hij rfl).elim
theorem kzN (c : Qa ℝ (Fin 2)) (r a : ℝ) :
    ContDiff ℝ ∞ (bxc c r a) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.comp
    ((contDiff_circleMap _ _).comp (contDiff_const.add (contDiff_id.mul contDiff_const)))
theorem r2j
    (c : Qa ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (a t : ℝ) :
    Function.Injective (fderiv ℝ (bxc c r a) t) := by
  let E := Complex.orthonormalBasisOneI.repr
  let v := Real.pi • (circleMap 0 r (a + t * Real.pi) * Complex.I)
  have hd : Ql (bxc c r a) (E v) t := by
    exact E.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_circleMap _ _ _).scomp t
        (by simpa using ((hasDerivAt_id t).mul_const Real.pi).const_add a))
  have hv : v ≠ 0 := by
    apply smul_ne_zero Real.pi_ne_zero
    exact mul_ne_zero (circleMap_ne_center hr.ne') Complex.I_ne_zero
  have hEv : E v ≠ 0 := fun h => hv (E.injective (by simpa using h))
  rw [hd.hasFDerivAt.fderiv]
  exact smul_left_injective ℝ hEv
theorem adKG
    (c : Qa ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (a t : ℝ) :
    deriv (bxc c r a) t ≠ 0 := by
  intro h
  apply one_ne_zero (α := ℝ)
  apply r2j c hr a t
  simpa only [fderiv_apply_one_eq_deriv, map_zero] using h
theorem adKH
    (c : Qa ℝ (Fin 2)) (r θ a b : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => bxc c r θ (a + t * (b - a))) :=
  (kzN c r θ).comp
    (contDiff_const.add (contDiff_id.mul contDiff_const))
theorem adKI
    (c : Qa ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    {a b : ℝ} (hab : a < b) (t : ℝ) :
    deriv (fun u : ℝ => bxc c r θ (a + u * (b - a))) t ≠ 0 := by
  have hinner : Ql (fun u : ℝ => a + u * (b - a)) (b - a) t := by
    simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
  have o9 := ((kzN c r θ).differentiable
    (by simp)).differentiableAt (x := a + t * (b - a)) |>.hasDerivAt
  change deriv (bxc c r θ ∘ fun u : ℝ => a + u * (b - a)) t ≠ 0
  rw [(o9.scomp t hinner).deriv]
  exact smul_ne_zero (sub_ne_zero.mpr hab.ne')
    (adKG c hr θ _)
theorem r2k (c : Qa ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) :
    (⋃ i : Fin 2, bxc c r ((i : ℝ) * Real.pi) '' Icc (0 : ℝ) 1) =
      sphere c r := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
    exact fAl c hr.le _ _
  · intro x hx
    let E := Complex.orthonormalBasisOneI.repr
    have hx' : E.symm x ∈ sphere (E.symm c) r := by
      change dist (E.symm x) (E.symm c) = r
      rw [E.symm.dist_map]
      exact hx
    rw [← abs_of_pos hr, ← image_circleMap_Ioc] at hx'
    obtain ⟨θ, hθ, hmap⟩ := hx'
    by_cases bN7 : θ ≤ Real.pi
    · refine mem_iUnion.mpr ⟨0, θ / Real.pi, ?_, ?_⟩
      · exact ⟨(div_pos hθ.1 Real.pi_pos).le, (div_le_one Real.pi_pos).mpr bN7⟩
      · simp only [bxc, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add,
          div_mul_cancel₀ _ Real.pi_ne_zero]
        exact (congrArg E hmap).trans (E.apply_symm_apply x)
    · refine mem_iUnion.mpr ⟨1, (θ - Real.pi) / Real.pi, ?_, ?_⟩
      · constructor
        · exact div_nonneg (by linarith) Real.pi_pos.le
        · apply (div_le_one Real.pi_pos).mpr
          linarith [hθ.2]
      · simp only [bxc, Fin.val_one, Nat.cast_one, one_mul,
          div_mul_cancel₀ _ Real.pi_ne_zero, add_sub_cancel]
        exact (congrArg E hmap).trans (E.apply_symm_apply x)
universe u
variable {M : Type u} [Qb M]
  [Qm (Qa ℝ (Fin 2)) M]
theorem adKz (p : M)
    (c : Qa ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (agL : sphere c r ⊆ (chartAt (Qa ℝ (Fin 2)) p).target)
    {i j : Fin 2} (hij : i ≠ j) :
    (((chartAt (Qa ℝ (Fin 2)) p).symm ∘
        bxc c r ((i : ℝ) * Real.pi)) '' Icc (0 : ℝ) 1 ∩
      ((chartAt (Qa ℝ (Fin 2)) p).symm ∘
        bxc c r ((j : ℝ) * Real.pi)) '' Icc (0 : ℝ) 1).Finite := by
  have hsub (k : Fin 2) : bxc c r ((k : ℝ) * Real.pi) '' Icc (0 : ℝ) 1 ⊆
      (chartAt (Qa ℝ (Fin 2)) p).target := by
    rintro x ⟨t, ht, rfl⟩
    exact agL (fAl c hr.le _ _)
  rw [image_comp, image_comp,
    ← (chartAt (EuclideanSpace ℝ (Fin 2)) p).symm.injOn.image_inter (hsub i) (hsub j)]
  exact (adKF c hr hij).image _
variable [Qq (𝓡 2) ∞ M]
theorem adKJ (p : M)
    (c : Qa ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (a : ℝ)
    (agL : sphere c r ⊆ (chartAt (Qa ℝ (Fin 2)) p).target) :
    ∃ e : aVx M,
      e.map = (chartAt (Qa ℝ (Fin 2)) p).symm ∘ bxc c r a ∧
      InjOn e.map (Icc (0 : ℝ) 1) := by
  have htarget (t : ℝ) := agL (fAl c hr.le a t)
  let e : aVx M := {
    map := (chartAt (Qa ℝ (Fin 2)) p).symm ∘ bxc c r a
    smooth := (contMDiffOn_chart_symm (I := 𝓡 2) (x := p)).comp
      (kzN c r a).contMDiff.contMDiffOn (fun t _ => htarget t)
    regular := by
      intro t ht
      rw [mfderiv_comp t
        ((mdifferentiable_chart (I := 𝓡 2) p).mdifferentiableAt_symm (htarget t))
        (((kzN c r a).differentiable (by simp)).differentiableAt.mdifferentiableAt),
        mfderiv_eq_fderiv]
      exact ((mdifferentiable_chart (I := 𝓡 2) p).symm.mfderiv_injective (htarget t)).comp
        (r2j c hr a t) }
  refine ⟨e, rfl, ?_⟩
  intro s hs t ht heq
  exact adKD c hr a hs ht
    ((chartAt (Qa ℝ (Fin 2)) p).symm.injOn (htarget s) (htarget t) heq)
theorem r2h (p : M)
    (c : Qa ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (agL : sphere c r ⊆ (chartAt (Qa ℝ (Fin 2)) p).target) :
    ∃ e : Fin 2 → aVx M,
      (∀ i, (e i).map = (chartAt (Qa ℝ (Fin 2)) p).symm ∘
        bxc c r ((i : ℝ) * Real.pi)) ∧
      (∀ i, InjOn (e i).map (Icc (0 : ℝ) 1)) ∧
      (⋃ i, (e i).map '' Icc (0 : ℝ) 1) =
        (chartAt (Qa ℝ (Fin 2)) p).symm '' sphere c r := by
  choose e he hinj using fun i : Fin 2 =>
    adKJ p c hr ((i : ℝ) * Real.pi) agL
  refine ⟨e, he, hinj, ?_⟩
  simp_rw [he, image_comp]
  rw [← image_iUnion, r2k c hr]
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
noncomputable def m8 : Qa ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
@[simp] theorem i8B (z : EuclideanSpace ℝ (Fin 2)) :
    m8 z = (z 0, z 1) := rfl
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qb M]
  [Qm (Qa ℝ (Fin 2)) M] [Qq (𝓡 2) ∞ M]
theorem aVx.adKK (e : aVx M)
    (p : M) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hsource : e.map t ∈ (chartAt (Qa ℝ (Fin 2)) p).source) :
    Qs ℝ ∞ ((chartAt (Qa ℝ (Fin 2)) p) ∘ e.map) t ∧
      deriv ((chartAt (Qa ℝ (Fin 2)) p) ∘ e.map) t ≠ 0 := by
  have he := e.smooth.contMDiffAt (Icc_mem_nhds ht.1 ht.2)
  have hc := (contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := p)).contMDiffAt
    ((chartAt (Qa ℝ (Fin 2)) p).open_source.mem_nhds hsource)
  have hcomp := hc.comp t he
  have hinj : Function.Injective
      (fderiv ℝ ((chartAt (Qa ℝ (Fin 2)) p) ∘ e.map) t) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp t
      (hc.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))]
    exact ((mdifferentiable_chart (I := 𝓡 2) p).mfderiv_injective hsource).comp
      (e.regular t ht)
  refine ⟨hcomp.contDiffAt, ?_⟩
  intro hzero
  apply one_ne_zero (α := ℝ)
  apply hinj
  rw [fderiv_apply_one_eq_deriv, hzero, map_zero]
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u v
variable {M : Type u} [Qb M]
  [Qm (Qa ℝ (Fin 2)) M] [Qq (𝓡 2) ∞ M]
theorem adKN {I : Type v} [Finite I]
    (e : I → aVx M) (g : M → ℝ)
    (hg : ContMDiff (𝓡 2) (𝓘(ℝ, ℝ)) ∞ g)
    (s : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, c ∉ s ∧ ∀ i,
      g ((e i).map 0) ≠ c ∧ g ((e i).map 1) ≠ c ∧
      ((e i).map '' Icc (0 : ℝ) 1 ∩ g ⁻¹' {c}).Finite ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, g ((e i).map t) = c →
        deriv (fun u => g ((e i).map u)) t ≠ 0 := by
  have hcomp (i : I) : Qd ℝ ∞ (fun t => g ((e i).map t)) (Icc (0 : ℝ) 1) :=
    (hg.comp_contMDiffOn (e i).smooth).contDiffOn
  obtain ⟨c, hc, kO, hreg⟩ := Poincare.Analysis.adKO
    (fun i t => g ((e i).map t)) (fun _ => 0) (fun _ => 1)
    (fun i => (hcomp i).continuousOn)
    (fun i => ((hcomp i).differentiableOn (by simp)).mono Ioo_subset_Icc_self) s hab
  refine ⟨c, hc, kO, fun i => ⟨(hreg i).1, (hreg i).2.1, ?_, (hreg i).2.2.2⟩⟩
  apply ((hreg i).2.2.1.image (e i).map).subset
  rintro x ⟨⟨t, ht, rfl⟩, hx⟩
  exact ⟨t, ⟨ht, hx⟩, rfl⟩
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qb M]
  [Qm (Qa ℝ (Fin 2)) M] [Qq (𝓡 2) ∞ M]
private theorem kzP {a b t : ℝ}
    (hab : a ≤ b) (ht : t ∈ Icc (0 : ℝ) 1) :
    a + t * (b - a) ∈ Icc a b := by
  constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hab),
    mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab)]
noncomputable def aVx.ghx (e : aVx M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : aVx M where
  map t := e.map (a + t * (b - a))
  smooth := e.smooth.comp
    (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.contMDiffOn
    (fun t ht => Icc_subset_Icc ha hb (kzP hab.le ht))
  regular := by
    intro t ht
    have hinner : a + t * (b - a) ∈ Ioo (0 : ℝ) 1 := by
      constructor <;> nlinarith [mul_pos ht.1 (sub_pos.mpr hab),
        mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hab)]
    have hd : HasFDerivAt (fun s : ℝ => a + s * (b - a))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (b - a)) t := by
      convert! ((hasFDerivAt_id t).smul_const (b - a)).const_add a using 1
    change Function.Injective
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) (e.map ∘ fun s => a + s * (b - a)) t)
    rw [mfderiv_comp t
      ((e.smooth.mdifferentiableOn (by simp)).mdifferentiableAt
        (Icc_mem_nhds hinner.1 hinner.2)) hd.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hd.fderiv]
    exact (e.regular _ hinner).comp (smul_left_injective ℝ (sub_ne_zero.mpr hab.ne'))
@[simp]
theorem aVx.afEX (e : aVx M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (e.ghx ha hab hb).map 0 = e.map a := by
  simp [aVx.ghx]
@[simp]
theorem aVx.afEY (e : aVx M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (e.ghx ha hab hb).map 1 = e.map b := by
  simp [aVx.ghx]
theorem aVx.adKP (e : aVx M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (e.ghx ha hab hb).map '' Icc (0 : ℝ) 1 = e.map '' Icc a b := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, kzP hab.le ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(t - a) / (b - a), ?_, ?_⟩
    · exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le),
        (div_le_one (sub_pos.mpr hab)).mpr (by linarith [ht.2])⟩
    · change e.map (a + (t - a) / (b - a) * (b - a)) = e.map t
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
      congr 1
      ring
theorem aVx.adKQ (e : aVx M)
    (he : InjOn e.map (Icc (0 : ℝ) 1)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    InjOn (e.ghx ha hab hb).map (Icc (0 : ℝ) 1) := by
  intro s hs t ht h
  have hp := he (Icc_subset_Icc ha hb (kzP hab.le hs))
    (Icc_subset_Icc ha hb (kzP hab.le ht)) h
  exact mul_right_cancel₀ (sub_ne_zero.mpr hab.ne') (add_left_cancel hp)
theorem adKR (s : Finset ℝ)
    (hs : ∀ t ∈ s, t ∈ Icc (0 : ℝ) 1) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ), 0 < n ∧ StrictMono c ∧
      c 0 = 0 ∧ c (Fin.last n) = 1 ∧
      range c = (↑s : Set ℝ) ∪ {0, 1} := by
  classical
  let cuts := insert 0 (insert 1 s)
  have hzero : (0 : ℝ) ∈ cuts := by simp [cuts]
  have hone : (1 : ℝ) ∈ cuts := by simp [cuts]
  have hcard : 2 ≤ cuts.card := Finset.one_lt_card.mpr ⟨0, hzero, 1, hone, by norm_num⟩
  let n := cuts.card - 1
  have hn : 0 < n := by dsimp [n]; omega
  have hcard' : cuts.card = n + 1 := by dsimp [n]; omega
  let c : Fin (n + 1) ↪o ℝ := cuts.orderEmbOfFin hcard'
  have hmem (i : Fin (n + 1)) : c i ∈ cuts := cuts.orderEmbOfFin_mem hcard' i
  have hbounds : ∀ t ∈ cuts, t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    simp only [cuts, Finset.mem_insert] at ht
    rcases ht with rfl | rfl | ht
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hs t ht
  have hrange : range c = (↑cuts : Set ℝ) := cuts.range_orderEmbOfFin hcard'
  refine ⟨n, c, hn, c.strictMono, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, c i = 0 := by rw [← mem_range, hrange]; exact hzero
    exact le_antisymm (hi ▸ c.monotone (Fin.zero_le i)) (hbounds _ (hmem 0)).1
  · obtain ⟨i, hi⟩ : ∃ i, c i = 1 := by rw [← mem_range, hrange]; exact hone
    exact le_antisymm (hbounds _ (hmem (Fin.last n))).2
      (hi ▸ c.monotone (Fin.le_last i))
  · rw [hrange]
    ext t
    simp only [cuts, Finset.mem_coe, Finset.mem_insert, mem_union, mem_insert_iff,
      mem_singleton_iff]
    tauto
theorem jk5 {n : ℕ} (hn : 0 < n)
    (c : Fin (n + 1) → ℝ) (hc : Monotone c) :
    (⋃ i : Fin n, Icc (c i.castSucc) (c i.succ)) = Icc (c 0) (c (Fin.last n)) := by
  classical
  apply Subset.antisymm
  · intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact ⟨(hc (Fin.zero_le _)).trans hi.1, hi.2.trans (hc (Fin.le_last _))⟩
  · intro t ht
    let s := Finset.univ.filter (fun i : Fin (n + 1) => c i ≤ t)
    have hs : s.Nonempty := ⟨0, by simp [s, ht.1]⟩
    let j := s.max' hs
    have hj : c j ≤ t := (Finset.mem_filter.mp (s.max'_mem hs)).2
    by_cases hlast : j = Fin.last n
    · let i : Fin n := ⟨n - 1, by omega⟩
      have hi : i.succ = Fin.last n := by ext; dsimp [i]; omega
      apply mem_iUnion.mpr
      refine ⟨i, ?_, ?_⟩
      · exact (hc (Fin.castSucc_le_succ i)).trans (hi ▸ hlast ▸ hj)
      · simpa only [hi] using ht.2
    · have hjlt : j.val < n := by
        have ieK := j.isLt
        have cF6 : j.val ≠ n := fun h => hlast (Fin.ext h)
        omega
      let i : Fin n := ⟨j.val, hjlt⟩
      have hi : i.castSucc = j := by ext; rfl
      apply mem_iUnion.mpr
      refine ⟨i, hi ▸ hj, ?_⟩
      by_contra h
      have hsucc : i.succ ∈ s := by simp [s, (not_le.mp h).le]
      have hle := s.le_max' i.succ hsucc
      have hlt : j < i.succ := hi ▸ (Fin.castSucc_lt_succ (i := i))
      exact (not_lt_of_ge hle) hlt
theorem aVx.adKS (e : aVx M)
    (he : InjOn e.map (Icc (0 : ℝ) 1)) (s : Finset ℝ)
    (hs : ∀ t ∈ s, t ∈ Icc (0 : ℝ) 1) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ) (piece : Fin n → aVx M),
      0 < n ∧ StrictMono c ∧ c 0 = 0 ∧ c (Fin.last n) = 1 ∧
      range c = (↑s : Set ℝ) ∪ {0, 1} ∧
      (∀ i t, (piece i).map t = e.map (c i.castSucc + t * (c i.succ - c i.castSucc))) ∧
      (∀ i, InjOn (piece i).map (Icc (0 : ℝ) 1)) ∧
      (⋃ i, (piece i).map '' Icc (0 : ℝ) 1) = e.map '' Icc (0 : ℝ) 1 ∧
      (∀ i j, i < j → (piece i).map '' Icc (0 : ℝ) 1 ∩
        (piece j).map '' Icc (0 : ℝ) 1 ⊆ {e.map (c i.succ)}) ∧
      (∀ i, Disjoint ((piece i).map '' Ioo (0 : ℝ) 1) (e.map '' range c)) := by
  obtain ⟨n, c, hn, hc, hzero, hone, hrange⟩ := adKR s hs
  have hbounds (i : Fin (n + 1)) : c i ∈ Icc (0 : ℝ) 1 := by
    constructor
    · simpa only [hzero] using hc.monotone (Fin.zero_le i)
    · simpa only [hone] using hc.monotone (Fin.le_last i)
  have hinc (i : Fin n) : c i.castSucc < c i.succ := hc Fin.castSucc_lt_succ
  let piece (i : Fin n) := e.ghx (hbounds i.castSucc).1 (hinc i) (hbounds i.succ).2
  have himage (i : Fin n) : (piece i).map '' Icc (0 : ℝ) 1 =
      e.map '' Icc (c i.castSucc) (c i.succ) := e.adKP _ _ _
  have hsub (i : Fin n) : Icc (c i.castSucc) (c i.succ) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (hbounds i.castSucc).1 (hbounds i.succ).2
  refine ⟨n, c, piece, hn, hc, hzero, hone, hrange, fun _ _ => rfl,
    fun i => e.adKQ he _ _ _, ?_, ?_, ?_⟩
  · simp_rw [himage]
    rw [← image_iUnion, jk5 hn c hc.monotone, hzero, hone]
  · intro i j hij x hx
    rw [himage i, himage j] at hx
    obtain ⟨a, ha, rfl⟩ := hx.1
    obtain ⟨b, hb, hab⟩ := hx.2
    have heq : b = a := he (hsub j hb) (hsub i ha) hab
    have horder : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    have ha' : c i.succ ≤ a := (hc.monotone horder).trans (heq ▸ hb.1)
    exact congrArg e.map (le_antisymm ha.2 ha')
  · intro i
    apply Set.disjoint_left.mpr
    rintro x ⟨t, ht, rfl⟩ ⟨a, ⟨k, rfl⟩, heq⟩
    have ht' : c i.castSucc + t * (c i.succ - c i.castSucc) ∈
        Ioo (c i.castSucc) (c i.succ) := by
      constructor <;> nlinarith [mul_pos ht.1 (sub_pos.mpr (hinc i)),
        mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr (hinc i))]
    have heq' : c k = c i.castSucc + t * (c i.succ - c i.castSucc) :=
      he (hbounds k) (hsub i ⟨ht'.1.le, ht'.2.le⟩) heq
    have hleft : i.castSucc < k := hc.lt_iff_lt.mp (heq' ▸ ht'.1)
    have hright : k < i.succ := hc.lt_iff_lt.mp (heq' ▸ ht'.2)
    have hl : i.val < k.val := hleft
    have hr : k.val < i.val + 1 := hright
    omega
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qb M] [T2Space M]
  [Qm (Qa ℝ (Fin 2)) M] [Qq (𝓡 2) ∞ M]
omit [Qm (Qa ℝ (Fin 2)) M] [Qq (𝓡 2) ∞ M] in
private theorem adLC
    (F : Qc (Qa ℝ (Fin 2)) M)
    {K : Set (Qa ℝ (Fin 2))} (hcompact : Qg K)
    (hK : K ⊆ F.source) : frontier (F '' K) = F '' frontier K := by
  have himage : F '' K ⊆ F.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact F.map_source (hK hz)
  have cHM := hcompact.image_of_continuousOn (F.continuousOn.mono hK)
  have g6b : F.IsImage K (F '' K) := by
    intro z hz
    constructor
    · rintro ⟨w, hw, heq⟩
      exact F.injOn (hK hw) hz heq ▸ hw
    · exact mem_image_of_mem F
  simpa only [inter_eq_right.mpr (hcompact.isClosed.frontier_subset.trans hK),
    inter_eq_right.mpr (cHM.isClosed.frontier_subset.trans himage)] using
    g6b.frontier.image_eq.symm
private theorem r2S (a b : Qa ℝ (Fin 2)) :
    adz a b '' Icc (0 : ℝ) 1 = affineSegment ℝ a b := by
  unfold affineSegment
  congr 1
  funext t
  simp [adz, AffineMap.lineMap_apply, add_comm]
omit [T2Space M] in
theorem adLD
    (F : Qc (Qa ℝ (Fin 2)) M)
    (hF : Qr (𝓡 2) (𝓡 2) ∞ F F.source)
    (auc : Qr (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    {a b : Qa ℝ (Fin 2)} (hab : a ≠ b)
    (acW : ∀ t ∈ Icc (0 : ℝ) 1, adz a b t ∈ F.source) :
    ∃ e : aVx M, e.map = F ∘ adz a b ∧
      InjOn e.map (Icc (0 : ℝ) 1) ∧ e.map 0 = F a ∧ e.map 1 = F b := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hsm : ContDiff ℝ ∞ (adz a b) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hd (t : ℝ) : HasFDerivAt (adz a b)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (b - a)) t :=
    ((hasFDerivAt_id t).smul_const (b - a)).const_add a
  have hdiff : F.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨hF.mdifferentiableOn (by simp), auc.mdifferentiableOn (by simp)⟩
  let e : aVx M := {
    map := F ∘ adz a b
    smooth := hF.comp hsm.contMDiff.contMDiffOn acW
    regular := by
      intro t ht
      have hsource := acW t ⟨ht.1.le, ht.2.le⟩
      rw [mfderiv_comp t (hdiff.mdifferentiableAt hsource)
        (hd t).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, (hd t).fderiv]
      exact (hdiff.mfderiv_injective hsource).comp (smul_left_injective ℝ hba) }
  refine ⟨e, rfl, ?_, ?_, ?_⟩
  · intro s hs t ht h
    have heq := F.injOn (acW s hs) (acW t ht) h
    exact smul_left_injective ℝ hba (add_left_cancel heq)
  · simp [e, adz]
  · simp [e, adz]
theorem h9C
    (F : Qc (Qa ℝ (Fin 2)) M)
    (hF : Qr (𝓡 2) (𝓡 2) ∞ F F.source)
    (auc : Qr (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (b : Qt (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hsub : convexHull ℝ (range b) ⊆ F.source) (p : M)
    (lC : F '' convexHull ℝ (range b) ⊆
      (chartAt (Qa ℝ (Fin 2)) p).source) :
    ∃ f : auq M, f.map = F ∧ f.source = convexHull ℝ (range b) ∧
      f.carrier = F '' convexHull ℝ (range b) ∧ InjOn f.map f.source ∧
      ∀ i : Fin 3, (f.boundary i).map =
        F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1)) := by
  classical
  have acW (i : Fin 3) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      adz (b (i.succAbove 0)) (b (i.succAbove 1)) t ∈ F.source := by
    apply hsub
    apply segment_subset_convexHull (mem_range_self (i.succAbove 0))
      (mem_range_self (i.succAbove 1))
    rw [← affineSegment_eq_segment, ← r2S]
    exact mem_image_of_mem _ ht
  have hne (i : Fin 3) : b (i.succAbove 0) ≠ b (i.succAbove 1) := by
    intro h
    have hi : (0 : Fin 2) = 1 :=
      (Fin.succAbove_right_injective (p := i)) (b.ind.injective h)
    norm_num at hi
  choose edge u6 hinj hstart j6 using fun i : Fin 3 =>
    adLD F hF auc (hne i) (acW i)
  let f : auq M := {
    map := F
    source := convexHull ℝ (range b)
    hw7 := (finite_range b).isCompact_convexHull ℝ
    nw4 := by
      refine ⟨b 0, b 1, b 2, ?_⟩
      congr 1
      ext y
      simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    smooth := hF.mono hsub
    carrier := F '' convexHull ℝ (range b)
    bOw := rfl
    chart := p
    cGO := lC
    boundary := edge
    bLg := by
      rw [adLC F ((finite_range b).isCompact_convexHull ℝ) hsub,
        dyu, image_iUnion]
      congr 1
      funext i
      rw [u6 i, ← r2S, image_image]
      rfl }
  exact ⟨f, rfl, rfl, rfl, F.injOn.mono hsub, u6⟩
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qb M] [T2Space M]
  [Qm (Qa ℝ (Fin 2)) M]
theorem adLf
    (s : Finset M) (r : M → ℝ) (hpos : ∀ p ∈ s, 0 < r p)
    (htarget : ∀ p ∈ s,
      closedBall (chartAt (Qa ℝ (Fin 2)) p p) (r p) ⊆
        (chartAt (Qa ℝ (Fin 2)) p).target)
    (hcover : (⋃ p ∈ s, (chartAt (Qa ℝ (Fin 2)) p).symm ''
      ball (chartAt (Qa ℝ (Fin 2)) p p) (r p)) = (univ : Set M))
    (hloc : ∀ x ∈ acU s r, ∃ U : Set M,
      IsOpen U ∧ x ∈ U ∧
        Finite (ConnectedComponents ((U \ acU s r) : Set M))) :
    Finite (ConnectedComponents ((acU s r)ᶜ : Set M)) := by
  apply Poincare.Topology.adNi
    (adNj s r htarget) _ hloc
  intro x hx
  obtain ⟨y, hy, hyK, _⟩ := r3N
    s r hpos htarget hcover x hx (V := ∅) finite_empty
  exact ⟨y, hy, hyK⟩
end PoincareMT.Topology.Surface
end
