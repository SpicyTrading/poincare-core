/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Ray
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Join
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Geometry.Polygon.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Affine
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Perfect
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Connected.PathConnected
import PoincareCore.Part014
import PoincareCore.Part015
import PoincareCore.Part011
import PoincareCore.Part013
import PoincareCore.Part016
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => AddCircle
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => OpenPartialHomeomorph
local notation:max "Qf" => Continuous
local notation:max "Qg" => LinearIndependent
local notation:max "Qh" => EuclideanSpace
local notation:max "Qi" => ContDiffAt
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => IsCompact
local notation:max "Ql" => ContDiff
local notation:max "Qm" => InnerProductSpace
local notation:max "Qn" => AffineIndependent
local notation:max "Qo" => HasFDerivAt
local notation:max "Qp" => ContMDiff
local notation:max "Qq" => DecidableEq
local notation:max "Qr" => SimpleGraph
local notation:max "Qs" => IsCoveringMap
local notation:max "Qt" => Diffeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qh Real (Fin 2)
private abbrev S1 := Metric.sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
theorem msT {e : E2 -> E2}
    (he : Ql Real ∞ e) (hfix : ∀ p : S1, e p = p) (p : S1)
    (u : E2) (hu : inner Real (p : E2) u = 0) : fderiv Real e p u = u := by
  let L : TangentSpace (𝓡 1) p →L[Real] E2 :=
    mfderiv (𝓡 1) (𝓡 2) (Subtype.val : S1 -> E2) p
  have hrange : L.range = (Real ∙ (p : E2))ᗮ := by
    convert! range_mvfderiv_subtypeVal p
  have heq : e ∘ (Subtype.val : S1 -> E2) = Subtype.val := funext hfix
  have hchain := mfderiv_comp p (he.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_coe_sphere (n := 1) p).mdifferentiableAt
      (show (∞ : ℕ∞ω) ≠ 0 by simp))
  rw [heq, mfderiv_eq_fderiv] at hchain
  have huL : u ∈ L.range := by
    rw [hrange, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hu
  obtain ⟨w, rfl⟩ := huL
  exact (congrArg (fun A => A w) hchain).symm
private theorem j6L
    (A : E2 →L[Real] E2) (p : S1)
    (aks : ∀ u, inner Real (p : E2) u = 0 -> A u = u)
    (hnormal : 0 < inner Real (p : E2) (A p))
    {t : Real} (ht : t ∈ Icc 0 1) :
    Function.Bijective ((1 - t) • ContinuousLinearMap.id Real E2 + t • A) := by
  let B := (1 - t) • ContinuousLinearMap.id Real E2 + t • A
  have hpp : inner Real (p : E2) p = 1 := by simp
  have hcoef : 0 < 1 - t + t * inner Real (p : E2) (A p) := by
    by_cases ht0 : t = 0
    · simp [ht0]
    · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have := mul_pos htp hnormal
      linarith [ht.2]
  have hB (u : E2) : B u = (1 - t) • u + t • A u := rfl
  have hinj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    change B u = 0 at hu
    have r8 : inner Real (p : E2) (u - inner Real (p : E2) u • (p : E2)) = 0 := by
      simp only [inner_sub_right, inner_smul_right, hpp, mul_one, sub_self]
    have hAu : A u = u - inner Real (p : E2) u • (p : E2) +
        inner Real (p : E2) u • A p := by
      have hh := aks _ r8
      rw [map_sub, map_smul] at hh
      exact eq_add_of_sub_eq hh
    have aFr := congrArg (inner Real (p : E2)) hu
    rw [hB, hAu] at aFr
    simp only [inner_add_right, inner_sub_right, inner_smul_right, hpp,
      mul_one, inner_zero_right, sub_self, zero_add] at aFr
    have hpu : inner Real (p : E2) u = 0 := by
      have hz : (1 - t + t * inner Real (p : E2) (A p)) * inner Real (p : E2) u = 0 := by
        nlinarith [aFr]
      exact (mul_eq_zero.mp hz).resolve_left hcoef.ne'
    rw [hB, aks u hpu, ← add_smul, sub_add_cancel, one_smul] at hu
    exact hu
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
theorem qtb {e : E2 -> E2}
    (he : Ql Real ∞ e) (hfix : ∀ p : S1, e p = p)
    (hnormal : ∀ p : S1, 0 < inner Real (p : E2) (fderiv Real e p p))
    {t : Real} (ht : t ∈ Icc 0 1) (p : S1) :
    Function.Bijective (fderiv Real (fun x : E2 => (1 - t) • x + t • e x) p) := by
  have hd := ((hasFDerivAt_id (p : E2)).const_smul (1 - t)).add
    ((he.differentiable (by simp) p).hasFDerivAt.const_smul t)
  change Function.Bijective (fderiv Real ((1 - t) • (id : E2 -> E2) + t • e) (p : E2))
  rw [hd.fderiv]
  exact j6L (fderiv Real e p) p
    (msT he hfix p) (hnormal p) ht
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qh Real (Fin 3)
def dsk (v : E3) (c r : Real) (x : Hemisphere.Plane v) : E3 :=
  ((Real.sqrt (b2N (‖x‖ ^ 2 / r ^ 2)))⁻¹ • x : Hemisphere.Plane v) +
    (c + ‖x‖ ^ 2) • v
def bYn (v : E3) (c r : Real) : Set E3 :=
  dsk v c r '' closedBall 0 (7 * r / 8)
theorem iIL {v : E3} (hv : ‖v‖ = 1)
    (c r : Real) (x : Hemisphere.Plane v) :
    inner Real v (dsk v c r x) = c + ‖x‖ ^ 2 := by
  unfold dsk
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow,
    mul_one, Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (((Real.sqrt (b2N (‖x‖ ^ 2 / r ^ 2)))⁻¹ • x : Hemisphere.Plane v).property),
    zero_add]
theorem quj (v : E3) (c r : Real) (x : Hemisphere.Plane v) :
    (Hemisphere.Plane v).orthogonalProjectionOnto (dsk v c r x) =
      (Real.sqrt (b2N (‖x‖ ^ 2 / r ^ 2)))⁻¹ • x := by
  simp [dsk]
theorem zJl (v : E3) (c : Real) {r : Real}
    (hr : 0 < r) (x : Hemisphere.Plane v) :
    ‖(Hemisphere.Plane v).orthogonalProjectionOnto (dsk v c r x)‖ ^ 2 =
      r ^ 2 * bnh (‖x‖ ^ 2 / r ^ 2) := by
  rw [quj, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (ee6 _))), mul_pow, inv_pow,
    Real.sq_sqrt (ee6 _).le]
  unfold bnh
  field_simp
private theorem zJm {u : Real} (hu : 0 ≤ u) (hu1 : u < 1 / 2) :
    bnh u < 1 := by
  have hlt := j7f ⟨hu, hu1.le⟩
    (show (1 / 2 : Real) ∈ Icc (0 : Real) (1 / 2) by norm_num) hu1
  simpa only [cK4 le_rfl] using hlt
private theorem quk
    {v : E3} (c : Real) {r u : Real} (hr : 0 < r)
    (hu : u ∈ Icc (0 : Real) (49 / 64))
    (q : Hemisphere.Plane v)
    (hq : ‖q‖ ^ 2 = r ^ 2 * bnh u) :
    (q : E3) + (c + r ^ 2 * u) • v ∈ bYn v c r := by
  let x : Hemisphere.Plane v := Real.sqrt (b2N u) • q
  have hr2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
  have hxu : ‖x‖ ^ 2 = r ^ 2 * u := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (ee6 u)),
      mul_pow, Real.sq_sqrt (ee6 u).le]
    change b2N u * ‖q‖ ^ 2 = _
    rw [hq]
    unfold bnh
    field_simp [(ee6 u).ne']
  have hxu' : ‖x‖ ^ 2 / r ^ 2 = u := by rw [hxu]; field_simp
  refine ⟨x, mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · nlinarith [hu.2, norm_nonneg x, mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hu.2)]
  · unfold dsk
    rw [hxu', hxu]
    congr 1
    apply congrArg Subtype.val
    change ((Real.sqrt (b2N u))⁻¹ •
      (Real.sqrt (b2N u) • q) : Hemisphere.Plane v) = q
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (ee6 u)).ne', one_smul]
theorem zJn {v : E3} (hv : ‖v‖ = 1)
    (c : Real) {r : Real} (hr : 0 < r) (y : E3) :
    y ∈ bYn v c r ↔
      (‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ < r ∧
        inner Real v y = c + r ^ 2 *
          gOx (‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ ^ 2 / r ^ 2)) ∨
      (‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ = r ∧
        inner Real v y ∈ Icc (c + r ^ 2 / 2) (c + (7 * r / 8) ^ 2)) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  constructor
  · rintro ⟨x, hx, rfl⟩
    let u := ‖x‖ ^ 2 / r ^ 2
    have hu0 : 0 ≤ u := div_nonneg (sq_nonneg _) hr2.le
    have hxu : ‖x‖ ^ 2 = r ^ 2 * u := by dsimp [u]; field_simp
    have hxnorm := mem_closedBall_zero_iff.mp hx
    have hu1 : u ≤ 49 / 64 := by
      apply (div_le_iff₀ hr2).mpr
      nlinarith [norm_nonneg x]
    have hnorm := zJl v c hr x
    change _ = r ^ 2 * bnh u at hnorm
    by_cases hu : u < 1 / 2
    · have hR := zJm hu0 hu
      have hz0 : 0 ≤ bnh u :=
        div_nonneg hu0 (ee6 u).le
      have hz : ‖(Hemisphere.Plane v).orthogonalProjectionOnto
          (dsk v c r x)‖ ^ 2 / r ^ 2 = bnh u := by
        rw [hnorm]
        field_simp
      refine Or.inl ⟨?_, ?_⟩
      · nlinarith [mul_pos hr2 (sub_pos.mpr hR),
          norm_nonneg ((Hemisphere.Plane v).orthogonalProjectionOnto
            (dsk v c r x))]
      · rw [iIL hv, hz,
          quh hz0 hR ⟨hu0, hu⟩ rfl, hxu]
    · rw [cK4 (le_of_not_gt hu), mul_one] at hnorm
      refine Or.inr ⟨?_, ?_⟩
      · nlinarith [norm_nonneg ((Hemisphere.Plane v).orthogonalProjectionOnto
          (dsk v c r x))]
      · rw [iIL hv, hxu]
        constructor
        · nlinarith [mul_nonneg hr2.le (sub_nonneg.mpr (le_of_not_gt hu))]
        · nlinarith [mul_nonneg hr2.le (sub_nonneg.mpr hu1)]
  · let q := (Hemisphere.Plane v).orthogonalProjectionOnto y
    have hdecomp : (q : E3) + inner Real v y • v = y := by
      rw [add_comm]
      exact (Poincare.Geometry.Euclidean.aDg hv).apply_symm_apply y
    rintro (⟨hqr, bL5⟩ | ⟨hqr, bL5⟩)
    · let z := ‖q‖ ^ 2 / r ^ 2
      have hz0 : 0 ≤ z := div_nonneg (sq_nonneg _) hr2.le
      have hz1 : z < 1 := by
        apply (div_lt_iff₀ hr2).mpr
        have hq0 := norm_nonneg q
        change ‖q‖ < r at hqr
        nlinarith
      let u := gOx z
      have hu := (j7g hz0 hz1).1
      have huR := (j7g hz0 hz1).2
      have hq : ‖q‖ ^ 2 = r ^ 2 * bnh u := by
        rw [huR]
        dsimp [z]
        field_simp
      have hmem := quk c hr
        (show u ∈ Icc (0 : Real) (49 / 64) from ⟨hu.1, by linarith [hu.2]⟩) q hq
      rwa [← bL5, hdecomp] at hmem
    · let u := (inner Real v y - c) / r ^ 2
      have hu0 : 1 / 2 ≤ u := (le_div_iff₀ hr2).mpr (by linarith [bL5.1])
      have hu1 : u ≤ 49 / 64 := (div_le_iff₀ hr2).mpr (by nlinarith [bL5.2])
      have hyu : c + r ^ 2 * u = inner Real v y := by dsimp [u]; field_simp; ring
      have hq : ‖q‖ ^ 2 = r ^ 2 * bnh u := by
        rw [cK4 hu0, mul_one]
        change ‖q‖ = r at hqr
        rw [hqr]
      have hmem := quk c hr ⟨by linarith, hu1⟩ q hq
      rwa [hyu, hdecomp] at hmem
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped ContDiff Topology
namespace Poincare.Manifold.kG
def bQw (u : Real) : Real :=
  bnh u / (2 - u) ^ 2
theorem mtI {u : Real} (hu : u < 2) :
    Qi Real ∞ bQw u :=
  j7e.contDiffAt.div
    ((contDiffAt_const.sub contDiffAt_id).pow 2) (pow_ne_zero _ (by linarith))
theorem zJq {u : Real} (hu : u < 2) :
    deriv bQw u =
      (deriv bnh u * (2 - u) + 2 * bnh u) /
        (2 - u) ^ 3 := by
  have hd := (j7e.differentiable (by simp) u).hasDerivAt
  have he := hd.div (((hasDerivAt_const u (2 : Real)).sub (hasDerivAt_id u)).pow 2)
    (pow_ne_zero 2 (show 2 - u ≠ 0 by linarith))
  change HasDerivAt bQw _ u at he
  rw [he.deriv]
  simp only [Nat.cast_ofNat, Pi.pow_apply, Pi.sub_apply, id_eq, Nat.reduceSub,
    pow_one, zero_sub, mul_neg, mul_one]
  field_simp [show 2 - u ≠ 0 by linarith]
  ring
theorem qus {u : Real} (hu : u ∈ Ioo (-1 : Real) 1) :
    0 < deriv bQw u := by
  rw [zJq (by linarith [hu.2])]
  apply div_pos _ (pow_pos (by linarith [hu.2]) _)
  by_cases hu0 : u < 0
  · have heq : bnh =ᶠ[𝓝 u] id := by
      filter_upwards [gt_mem_nhds (show u < 1 / 4 by linarith)] with x hx
      exact gOw hx.le
    rw [heq.deriv_eq, deriv_id, gOw (by linarith)]
    linarith [hu.1]
  have eG1 := le_of_not_gt hu0
  have hR : 0 ≤ bnh u :=
    div_nonneg eG1 (ee6 u).le
  by_cases eUz : u < 1 / 2
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (que eUz) (by linarith)) (by positivity)
  have hder : 0 ≤ deriv bnh u := by
    rw [qud]
    apply div_nonneg _ (sq_nonneg _)
    have hw : cDp u ≤ 1 := Real.smoothTransition.le_one _
    have hd : 0 ≤ deriv cDp u := quc.deriv_nonneg
    exact add_nonneg (sub_nonneg.mpr hw)
      (mul_nonneg (mul_nonneg eG1 (by linarith [hu.2])) hd)
  rw [cK4 (le_of_not_gt eUz)]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hder (by linarith [hu.2])) (by norm_num)
theorem mtJ :
    StrictMonoOn bQw (Icc (-1 : Real) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro u hu
    exact (mtI (by linarith [hu.2])).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    exact qus hu
theorem qut : bQw (-1) = -1 / 9 := by
  rw [bQw, gOw (by norm_num)]
  norm_num
theorem zJr : bQw 0 = 0 := by
  rw [bQw, gOw (by norm_num)]
  norm_num
theorem zJs : bQw (1 / 2) = 4 / 9 := by
  rw [bQw, cK4 le_rfl]
  norm_num
theorem quu : bQw 1 = 1 := by
  rw [bQw, cK4 (by norm_num)]
  norm_num
theorem mtK {z : Real} (hz : z ∈ Ioo (-1 / 9 : Real) 1) :
    ∃! u : Real, u ∈ Ioo (-1 : Real) 1 ∧ bQw u = z := by
  have hc : Qj bQw (Icc (-1 : Real) 1) := by
    intro u hu
    exact (mtI (by linarith [hu.2])).continuousAt.continuousWithinAt
  obtain ⟨u, hu, huz⟩ := intermediate_value_Icc (by norm_num : (-1 : Real) ≤ 1) hc
    (show z ∈ Icc (bQw (-1)) (bQw 1) by
      rw [qut, quu]
      exact ⟨hz.1.le, hz.2.le⟩)
  have hu0 : -1 < u := lt_of_le_of_ne hu.1 (by
    intro he
    rw [← he, qut] at huz
    linarith [hz.1])
  have hu1 : u < 1 := lt_of_le_of_ne hu.2 (by
    intro he
    rw [he, quu] at huz
    linarith [hz.2])
  refine ⟨u, ⟨⟨hu0, hu1⟩, huz⟩, ?_⟩
  rintro w ⟨hw, hwz⟩
  exact mtJ.injOn ⟨hw.1.le, hw.2.le⟩ hu (hwz.trans huz.symm)
def dWy (z : Real) : Real :=
  if hz : z ∈ Ioo (-1 / 9 : Real) 1 then
    Classical.choose (mtK hz) else z
theorem frk {z : Real} (hz : z ∈ Ioo (-1 / 9 : Real) 1) :
    dWy z ∈ Ioo (-1 : Real) 1 ∧
      bQw (dWy z) = z := by
  rw [dWy, dif_pos hz]
  exact (Classical.choose_spec (mtK hz)).1
theorem quw {z u : Real} (hz : z ∈ Ioo (-1 / 9 : Real) 1)
    (hu : u ∈ Ioo (-1 : Real) 1) (he : bQw u = z) :
    dWy z = u :=
  (mtK hz).unique (frk hz) ⟨hu, he⟩
theorem zJt {z : Real} (hz : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ dWy z := by
  have hs := frk (show z ∈ Ioo (-1 / 9 : Real) 1 from
    ⟨by linarith, hz1⟩)
  by_contra hn
  have hlt := mtJ ⟨hs.1.1.le, hs.1.2.le⟩
    (show (0 : Real) ∈ Icc (-1 : Real) 1 by norm_num) (lt_of_not_ge hn)
  rw [hs.2, zJr] at hlt
  exact (not_lt_of_ge hz) hlt
theorem zJu {z : Real} (hz : 4 / 9 ≤ z) (hz1 : z < 1) :
    1 / 2 ≤ dWy z := by
  have hs := frk (show z ∈ Ioo (-1 / 9 : Real) 1 from
    ⟨by linarith, hz1⟩)
  by_contra hn
  have hlt := mtJ ⟨hs.1.1.le, hs.1.2.le⟩
    (show (1 / 2 : Real) ∈ Icc (-1 : Real) 1 by norm_num) (lt_of_not_ge hn)
  rw [hs.2, zJs] at hlt
  exact (not_lt_of_ge hz) hlt
theorem zJv {z : Real} (hz : z ∈ Ioo (-1 / 9 : Real) 1) :
    Qi Real ∞ dWy z := by
  let u := dWy z
  have hu : u ∈ Ioo (-1 : Real) 1 := (frk hz).1
  have hder : deriv bQw u ≠ 0 := (qus hu).ne'
  let L : Real ≃L[Real] Real :=
    (LinearEquiv.smulOfNeZero Real Real (deriv bQw u) hder).toContinuousLinearEquiv
  have hf := mtI (show u < 2 by linarith [hu.2])
  have hd : Qo bQw L.toContinuousLinearMap u := by
    convert! (hf.differentiableAt (by simp)).hasFDerivAt using 1
    ext
    simp [L]
  let Q := hf.toOpenPartialHomeomorph bQw hd (by simp)
  have huQ : u ∈ Q.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hQu : Q u = z := (frk hz).2
  have hzQ : z ∈ Q.target := hQu ▸ Q.map_source huQ
  have hQi : Qi Real ∞ Q.symm z := by
    have hi := hf.to_localInverse hd (by simp)
    change Qi Real ∞ Q.symm (bQw u) at hi
    simpa only [show bQw u = z from hQu] using hi
  have zJw : Q.symm z = u := by rw [← hQu, Q.left_inv huQ]
  have zJx : ∀ᶠ y in 𝓝 z, Q.symm y ∈ Ioo (-1 : Real) 1 :=
    hQi.continuousAt.eventually (isOpen_Ioo.mem_nhds (zJw ▸ hu))
  apply hQi.congr_of_eventuallyEq
  filter_upwards [zJx, Q.open_target.mem_nhds hzQ, isOpen_Ioo.mem_nhds hz]
    with y hy hyQ hyz
  exact quw hyz hy (Q.right_inv hyQ)
def ee7 (t : Real) : Real :=
  (2 - dWy ((1 - t ^ 2) / t ^ 2)) / (-t)
private theorem j7i {t : Real} (ht : t ∈ Ioo (-21 / 20 : Real) (-3 / 4)) :
    (1 - t ^ 2) / t ^ 2 ∈ Ioo (-1 / 9 : Real) 1 := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_neg (by linarith [ht.2])
  constructor
  · apply (lt_div_iff₀ ht2).mpr
    nlinarith [ht.1, ht.2]
  · apply (div_lt_iff₀ ht2).mpr
    nlinarith [ht.2]
theorem zJy {t : Real}
    (ht : t ∈ Ioo (-21 / 20 : Real) (-3 / 4)) :
    Qi Real ∞ ee7 t := by
  have ht0 : t ≠ 0 := by linarith [ht.2]
  have hz : Qi Real ∞ (fun s : Real => (1 - s ^ 2) / s ^ 2) t :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).div (contDiffAt_id.pow 2) (pow_ne_zero _ ht0)
  exact (contDiffAt_const.sub
    ((zJv (j7i ht)).comp t hz)).div
      contDiffAt_id.neg (neg_ne_zero.mpr ht0)
theorem quy {t : Real}
    (ht : t ∈ Ioo (-21 / 20 : Real) (-3 / 4)) :
    0 < ee7 t := by
  apply div_pos
  · linarith [(frk (j7i ht)).1.2]
  · linarith [ht.2]
theorem zJz {t : Real} (ht : t ≠ 0) :
    ee7 t * t = dWy ((1 - t ^ 2) / t ^ 2) - 2 := by
  unfold ee7
  field_simp
  ring
theorem quz {t : Real}
    (ht : t ∈ Ioo (-21 / 20 : Real) (-3 / 4)) :
    ee7 t ^ 2 * (1 - t ^ 2) =
      bnh (dWy ((1 - t ^ 2) / t ^ 2)) := by
  have hs := frk (j7i ht)
  have ht0 : t ≠ 0 := by linarith [ht.2]
  have hu2 : 2 - dWy ((1 - t ^ 2) / t ^ 2) ≠ 0 := by linarith [hs.1.2]
  unfold bQw at hs
  have he := (div_eq_iff (pow_ne_zero 2 hu2)).mp hs.2
  unfold ee7
  rw [he]
  field_simp
theorem zJA {t : Real}
    (ht : t ∈ Ioo (-9 / 11 : Real) (-3 / 4)) :
    ee7 t = (Real.sqrt (1 - t ^ 2))⁻¹ := by
  have ht' : t ∈ Ioo (-21 / 20 : Real) (-3 / 4) := ⟨by linarith [ht.1], ht.2⟩
  have ht2 : 0 < t ^ 2 := sq_pos_of_neg (by linarith [ht.2])
  have hz : 4 / 9 ≤ (1 - t ^ 2) / t ^ 2 := by
    apply (le_div_iff₀ ht2).mpr
    nlinarith [ht.1, ht.2]
  have hu := zJu hz (j7i ht').2
  have hsq := quz ht'
  rw [cK4 hu] at hsq
  have hrad : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hroot := Real.sq_sqrt hrad.le
  have hprod : ee7 t * Real.sqrt (1 - t ^ 2) = 1 := by
    have hpos := mul_pos (quy ht') (Real.sqrt_pos.mpr hrad)
    nlinarith [sq_nonneg (ee7 t * Real.sqrt (1 - t ^ 2) - 1)]
  rw [← one_div]
  exact (eq_div_iff (Real.sqrt_pos.mpr hrad).ne').mpr hprod
def cUx (t : Real) : Real :=
  if t < -4 / 5 then ee7 t else (Real.sqrt (1 - t ^ 2))⁻¹
theorem qun {t : Real} (ht : t ∈ Icc (-1 : Real) 0) :
    0 < cUx t := by
  unfold cUx
  split_ifs with hl
  · exact quy ⟨by linarith [ht.1], by linarith⟩
  · apply inv_pos.mpr
    apply Real.sqrt_pos.mpr
    nlinarith [ht.2]
theorem quq {t : Real}
    (ht : -9 / 11 < t) :
    cUx t = (Real.sqrt (1 - t ^ 2))⁻¹ := by
  unfold cUx
  split_ifs with hl
  · exact zJA ⟨ht, by linarith⟩
  · rfl
theorem zJo {t : Real}
    (ht : t ∈ Ioo (-21 / 20 : Real) 1) :
    Qi Real ∞ cUx t := by
  by_cases hl : t < -4 / 5
  · apply (zJy ⟨ht.1, by linarith⟩).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hl] with s hs
    exact if_pos hs
  · have hrad : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
    have hf : Qi Real ∞ (fun s : Real => (Real.sqrt (1 - s ^ 2))⁻¹) t :=
      ((Real.contDiffAt_sqrt hrad.ne').comp t
        (contDiffAt_const.sub (contDiffAt_id.pow 2))).inv (Real.sqrt_pos.mpr hrad).ne'
    apply hf.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show -9 / 11 < t by linarith)] with s hs
    exact quq hs
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology Manifold ContDiff
namespace Poincare.Manifold.kG
variable {E : Type*} [Qb E] [Qm Real E]
  [FiniteDimensional Real E]
omit [FiniteDimensional Real E] in
theorem mwg {x : E} (hx : ‖x‖ < 1) :
    Qi Real ∞ (fun y : E => bYq (‖y‖ ^ 2)) x := by
  have hsq : Ql Real ∞ (fun y : E => ‖y‖ ^ 2) := by
    simpa only [id_eq, real_inner_self_eq_norm_sq] using
      (contDiff_id.inner Real contDiff_id :
        Ql Real ∞ (fun y : E => inner Real y y))
  exact (zRX (by nlinarith [norm_nonneg x])).comp x hsq.contDiffAt
theorem zRU
    (P : Qt 𝓘(Real, E) 𝓘(Real, E) E E ∞)
    (hball : P '' ball (0 : E) 1 = ball (0 : E) 1)
    {ε : Real} (hε : 0 < ε) (_hε1 : ε < 1)
    (ad6 : ∀ x : E, |‖x‖ - 1| < ε → ‖P x‖ = ‖x‖) :
    ∃ b : E → Real, Ql Real ∞ b ∧ HasCompactSupport b ∧
      tsupport b ⊆ ball (0 : E) 1 ∧
      (∀ x ∈ ball (0 : E) 1, b x =
        bYq (‖x‖ ^ 2) - bYq (‖P.symm x‖ ^ 2)) ∧
      (∀ x ∉ ball (0 : E) 1, b x = 0) := by
  classical
  let b : E → Real := fun x => if x ∈ ball (0 : E) 1 then
    bYq (‖x‖ ^ 2) - bYq (‖P.symm x‖ ^ 2) else 0
  let K : Set E := P '' closedBall (0 : E) (1 - ε / 2)
  have hK : Qk K := (isCompact_closedBall _ _).image P.continuous
  have lU (x : E) (hx : x ∈ ball (0 : E) 1) : P.symm x ∈ ball (0 : E) 1 := by
    rw [← hball] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy
  have hKB : K ⊆ ball (0 : E) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hball]
    refine ⟨x, ?_, rfl⟩
    rw [mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at hx
    linarith
  have aDA (x : E) (hx : x ∉ K) : b x = 0 := by
    by_cases hxb : x ∈ ball (0 : E) 1
    · have hp : ‖P.symm x‖ < 1 := mem_ball_zero_iff.mp (lU x hxb)
      have aKQ : 1 - ε / 2 < ‖P.symm x‖ := by
        apply lt_of_not_ge
        intro h
        exact hx ⟨P.symm x, mem_closedBall_zero_iff.mpr h, P.apply_symm_apply x⟩
      have hpc : |‖P.symm x‖ - 1| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
      have heq : ‖x‖ = ‖P.symm x‖ := by simpa using ad6 (P.symm x) hpc
      simp only [b, if_pos hxb, heq, sub_self]
    · exact if_neg hxb
  have frC : tsupport b ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hnot
    exact hx (aDA x hnot)
  have hb : Ql Real ∞ b := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball (0 : E) 1
    · have h1 := mwg (mem_ball_zero_iff.mp hx)
      have h2 := (mwg
        (mem_ball_zero_iff.mp (lU x hx))).comp x P.symm.contMDiff.contDiff.contDiffAt
      apply (h1.sub h2).congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact if_pos hy
    · have hxK : x ∉ K := fun h => hx (hKB h)
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact aDA y hy
  exact ⟨b, hb, hK.of_isClosed_subset isClosed_closure frC,
    frC.trans hKB, fun x hx => if_pos hx, fun x hx => if_neg hx⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle
private abbrev E3 := Qh Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2+1) := ⟨by simp⟩
def height (p : S2) : Real := shear p 2
theorem bga (p : S2) : height p = (p : E3) 2 - ((p : E3) 0)^2 := mtO p
private def f3J (p : E3) : E3 →L[Real] Real :=
  EuclideanSpace.proj (𝕜 := Real) 2 - (2*p 0) • EuclideanSpace.proj (𝕜 := Real) 0
private theorem iIN (p : E3) :
    Qo (fun p : E3 => p 2 - (p 0)^2) (f3J p) p := by
  convert! (EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).hasFDerivAt.sub
    ((EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).hasFDerivAt.pow 2) using 1
  simp [f3J]
theorem bYb : Qp (𝓡 2) 𝓘(Real, Real) ∞ height := by
  have hs : ContDiff Real ∞ (fun p : E3 => p 2 - (p 0)^2) := by fun_prop
  rw [show height = (fun p : E3 => p 2 - (p 0)^2) ∘ (Subtype.val : S2 → E3) from
    funext bga]
  exact hs.contMDiff.comp (contMDiff_coe_sphere (n := 2))
private theorem iIO (p : S2) :
    mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0 ↔
      ∀ w : E3, inner Real (p : E3) w = 0 → w 2 - 2*(p : E3) 0*w 0 = 0 := by
  let D := mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S2 → E3) p
  have hrange : D.range = (Real ∙ (p : E3))ᗮ := by
    convert! range_mvfderiv_subtypeVal p
  have hcomp : mfderiv (𝓡 2) 𝓘(Real, Real) height p =
      (f3J p).comp D := by
    have heq : height = (fun p : E3 => p 2 - (p 0)^2) ∘ Subtype.val := funext bga
    rw [heq, mfderiv_comp p (iIN p).differentiableAt.mdifferentiableAt
      ((contMDiff_coe_sphere (n := 2) (m := ∞) p).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, (iIN p).fderiv]
  rw [hcomp]
  constructor
  · intro hz w hw
    have hw' : w ∈ D.range := hrange ▸
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw)
    obtain ⟨u, rfl⟩ := hw'
    exact congrArg (fun L : TangentSpace (𝓡 2) p →L[Real] Real => L u) hz
  · intro hw
    ext u
    have hmem : D u ∈ (Real ∙ (p : E3))ᗮ := hrange ▸ (show D u ∈ D.range from ⟨u, rfl⟩)
    exact hw (D u) (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem)
private theorem f3K (p w : E3) :
    inner Real p w = p 0*w 0 + p 1*w 1 + p 2*w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
theorem iIP (p : S2) :
    mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0 ↔
      (p : E3) 1 = 0 ∧ ((p : E3) 0 = 0 ∨ (p : E3) 2 = -1/2) := by
  rw [iIO]
  constructor
  · intro hp
    have hy := hp (vector 0 ((p : E3) 2) (-(p : E3) 1))
      (by rw [f3K]; simp; ring)
    have hx := hp (vector ((p : E3) 2) 0 (-(p : E3) 0))
      (by rw [f3K]; simp; ring)
    have hy0 : (p : E3) 1 = 0 := by simpa using hy
    refine ⟨hy0, ?_⟩
    by_cases hx0 : (p : E3) 0 = 0
    · exact Or.inl hx0
    · right
      have hmul : (p : E3) 0 * (2*(p : E3) 2 + 1) = 0 := by
        simp only [c3L, cKR] at hx
        nlinarith
      have := (mul_eq_zero.mp hmul).resolve_left hx0
      linarith
  · rintro ⟨hy, hx | hz⟩ w hw
    · have hn : ((p : E3) 2)^2 = 1 := by
        have hn := EuclideanSpace.norm_sq_eq (p : E3)
        simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hx, hy] at hn
        exact hn.symm
      have hz : (p : E3) 2 ≠ 0 := by nlinarith
      rw [f3K, hx, hy] at hw
      have hw2 : w 2 = 0 := (mul_eq_zero.mp (by simpa using hw)).resolve_left hz
      simp [hx, hw2]
    · rw [f3K, hy, hz] at hw
      nlinarith
theorem mqR {p : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0) :
    height p = -5/4 ∨ height p = -1 ∨ height p = 1 := by
  obtain ⟨hy, hx | hz⟩ := (iIP p).mp hp
  · have hn : ((p : E3) 2)^2 = 1 := by
      have hn := EuclideanSpace.norm_sq_eq (p : E3)
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hx, hy] at hn
      exact hn.symm
    rcases sq_eq_one_iff.mp hn with h | h
    · exact Or.inr (Or.inr (by rw [bga, hx, h]; norm_num))
    · exact Or.inr (Or.inl (by rw [bga, hx, h]; norm_num))
  · left
    have hn := EuclideanSpace.norm_sq_eq (p : E3)
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hy, hz] at hn
    rw [bga, hz]
    nlinarith
def bGI : S2 := ⟨-EuclideanSpace.single 2 1, by simp⟩
theorem dWh : height bGI = -1 := by
  rw [bga]
  simp [bGI]
theorem quL :
    mfderiv (𝓡 2) 𝓘(Real, Real) height bGI = 0 := by
  rw [iIP]
  simp [bGI]
theorem mqS (p : S2) (hp : height p ∈ Icc (-9/8 : Real) (1/2)) :
    mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0 ↔ p = bGI := by
  constructor
  · intro hc
    obtain ⟨hy, hx | hz⟩ := (iIP p).mp hc
    · have hn : ((p : E3) 2)^2 = 1 := by
        have hn := EuclideanSpace.norm_sq_eq (p : E3)
        simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hx, hy] at hn
        exact hn.symm
      have ju : height p = (p : E3) 2 := by rw [bga, hx]; ring
      have hz : (p : E3) 2 = -1 := by rw [ju] at hp; nlinarith [hp.2]
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [bGI, hx, hy, hz]
    · have ju : height p = -5/4 := by
        have hn := EuclideanSpace.norm_sq_eq (p : E3)
        simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hy, hz] at hn
        rw [bga, hz]
        nlinarith
      rw [ju] at hp
      norm_num at hp
  · rintro rfl
    exact quL
end Poincare.Manifold.kG.Saddle
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qh Real (Fin 2)
private abbrev S2 := sphere (0 : Qh Real (Fin 3)) 1
theorem zLd
    {h : S2 → Real} (hh : Qp (𝓡 2) 𝓘(Real, Real) ∞ h)
    {p : S2} (hunique : ∀ q, h q = h p →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q = p)
    (e : Qe E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (σ : Fin 2 → Real) (hσ : ∀ i, σ i ≠ 0)
    (zF : ∀ x ∈ e.source, h (e x) = h p + ∑ i, σ i * x i ^ 2)
    {R : Real} (hR : 0 < R) (hRs : closedBall (0 : E2) R ⊆ e.source) :
    ∃ H : S2 → Real, Qp (𝓡 2) 𝓘(Real, Real) ∞ H ∧
      (∀ q, mfderiv (𝓡 2) 𝓘(Real, Real) H q = 0 ↔
        mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0) ∧
      H p ≠ h p ∧
      (∀ q, mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q ≠ p → H q = h q) ∧
      (∀ q ∉ e '' closedBall (0 : E2) R, H =ᶠ[𝓝 q] h) ∧
      ∀ q, H q = h p → mfderiv (𝓡 2) 𝓘(Real, Real) H q ≠ 0 := by
  classical
  let Q : E2 → Real := fun x => h p + ∑ i, σ i * x i ^ 2
  have hQ := Poincare.Analysis.Calculus.Morse.qvB (h p) σ
  have hQc (x : E2) : fderiv Real Q x = 0 ↔ x = 0 :=
    Poincare.Analysis.Calculus.Morse.gNY (h p) σ hσ x
  obtain ⟨g, t, hg, _, hgc, _, hgo, hg0⟩ :=
    zLe hQ (0 : E2)
      (half_pos hR) (half_lt_self hR) (by norm_num : (0 : Real) < 1)
      (fun x hx hz => hx.2 ((hQc x).mp hz ▸ mem_ball_self (half_pos hR)))
      (finite_singleton (h p))
  let H : S2 → Real := fun q => if q ∈ e.target then g (e.symm q) else h q
  have hHe (x : E2) (hx : x ∈ e.source) : H (e x) = g x := by
    simp only [H, if_pos (e.map_source hx), e.left_inv hx]
  have hout : ∀ q ∉ e '' closedBall (0 : E2) R, H =ᶠ[𝓝 q] h := by
    intro q hq
    have hclosed : IsClosed (e '' closedBall (0 : E2) R) :=
      ((isCompact_closedBall 0 R).image_of_continuousOn (e.continuousOn.mono hRs)).isClosed
    filter_upwards [hclosed.isOpen_compl.mem_nhds hq] with y hy
    by_cases hyt : y ∈ e.target
    · have hys := e.map_target hyt
      have hyR : e.symm y ∉ closedBall (0 : E2) R :=
        fun hyR => hy ⟨e.symm y, hyR, e.right_inv hyt⟩
      rw [show H y = g (e.symm y) from if_pos hyt, hgo hyR]
      exact (zF (e.symm y) hys).symm.trans (congrArg h (e.right_inv hyt))
    · exact if_neg hyt
  have hH : Qp (𝓡 2) 𝓘(Real, Real) ∞ H := by
    intro q
    by_cases hqt : q ∈ e.target
    · have hl := hg.contMDiff.contMDiffAt.comp q
        ((hei q hqt).contMDiffAt (e.open_target.mem_nhds hqt))
      apply hl.congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds hqt] with y hy
      exact if_pos hy
    · have hqo : q ∉ e '' closedBall (0 : E2) R := by
        rintro ⟨x, hx, rfl⟩
        exact hqt (e.map_source (hRs hx))
      exact (hh q).congr_of_eventuallyEq (hout q hqo)
  have aqb (q : S2) : mfderiv (𝓡 2) 𝓘(Real, Real) H q = 0 ↔
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 := by
    by_cases hqt : q ∈ e.target
    · have hqs := e.map_target hqt
      rw [← e.right_inv hqt,
        gN3 hH e he hei hqs hHe,
        gN3 hh e he hei hqs zF]
      exact hgc _
    · have hqo : q ∉ e '' closedBall (0 : E2) R := by
        rintro ⟨x, hx, rfl⟩
        exact hqt (e.map_source (hRs hx))
      rw [(hout q hqo).mfderiv_eq]
  have qvC : H p ≠ h p := by
    rw [← hep, hHe 0 he0]
    simpa only [mem_singleton_iff, hep] using hg0
  have ae5 (q : S2) (hqc : mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0)
      (hqp : q ≠ p) : H q = h q := by
    by_cases hqt : q ∈ e.target
    · have hzero : mfderiv (𝓡 2) 𝓘(Real, Real) h (e (e.symm q)) = 0 := by
        rw [e.right_inv hqt]
        exact hqc
      have hz : e.symm q = 0 := (hQc _).mp
        ((gN3 hh e he hei
          (e.map_target hqt) zF).mp hzero)
      exact (hqp ((e.right_inv hqt).symm.trans ((congrArg e hz).trans hep))).elim
    · exact if_neg hqt
  refine ⟨H, hH, aqb, qvC, ae5, hout, ?_⟩
  intro q hq hqc
  have j7w := (aqb q).mp hqc
  by_cases hqp : q = p
  · exact qvC (hqp ▸ hq)
  · exact hqp (hunique q ((ae5 q j7w hqp).symm.trans hq) j7w)
theorem zLf
    {h : S2 → Real} (hh : Qp (𝓡 2) 𝓘(Real, Real) ∞ h)
    {p : S2} (hunique : ∀ q, h q = h p →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q = p)
    (e : Qe E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (σ : Fin 2 → Real) (hσ : ∀ i, σ i ≠ 0)
    (zF : ∀ x ∈ e.source, h (e x) = h p + ∑ i, σ i * x i ^ 2)
    {R : Real} (hR : 0 < R) (hRs : closedBall (0 : E2) R ⊆ e.source)
    {K : Set S2} (hKl : K ⊆ h ⁻¹' {h p})
    (dCg : Disjoint K (e '' closedBall (0 : E2) R)) :
    ∃ H : S2 → Real, Qp (𝓡 2) 𝓘(Real, Real) ∞ H ∧
      Qk (H ⁻¹' {h p}) ∧
      (∀ q, H q = h p → mfderiv (𝓡 2) 𝓘(Real, Real) H q ≠ 0) ∧
      (∀ q ∈ K, H =ᶠ[𝓝 q] h) ∧ K ⊆ H ⁻¹' {h p} := by
  obtain ⟨H, hH, _, _, _, hout, l7⟩ :=
    zLd hh hunique e he0 hep he hei σ hσ zF hR hRs
  have acP (q : S2) (hq : q ∈ K) : H =ᶠ[𝓝 q] h :=
    hout q (fun hq' => disjoint_left.mp dCg hq hq')
  refine ⟨H, hH, (isClosed_singleton.preimage hH.continuous).isCompact,
    l7, acP, ?_⟩
  intro q hq
  exact (acP q hq).eq_of_nhds.trans (hKl hq)
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
open Set
namespace Poincare.Manifold.kG.Saddle.Nested
def bUB : Real := (2 - Real.sqrt 19) / 10
def bt6 : Real := (2 + Real.sqrt 19) / 10
def bUA (z : Real) : Real := (10 / 3) * z * (z - 1)
def bjH (z : Real) : Real := 1 - z^2 - (bUA z)^2
theorem j7o : 4 < Real.sqrt 19 ∧ Real.sqrt 19 < 5 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : Real) ≤ 19)
  have hn := Real.sqrt_nonneg (19 : Real)
  constructor <;> nlinarith
theorem f3N : -(3 / 5 : Real) < bUB ∧ bUB < 0 := by
  have hs := j7o
  dsimp [bUB]
  constructor <;> linarith
theorem eAe : (3 / 5 : Real) < bt6 ∧ bt6 < 1 := by
  have hs : (4 : Real) < Real.sqrt 19 := j7o.1
  have hs' := j7o.2
  dsimp [bt6]
  constructor <;> linarith
theorem frn (z : Real) :
    bjH z = (100 / 9) *
      ((z - bUB) * (z - 3 / 5) * (z - bt6) * (1 - z)) := by
  have hroots : (z - bUB) * (z - bt6) = z^2 - (2 / 5) * z - 3 / 20 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : Real) ≤ 19)
    dsimp [bUB, bt6]
    nlinarith
  calc
    bjH z = (100 / 9) *
        ((z^2 - (2 / 5) * z - 3 / 20) * (z - 3 / 5) * (1 - z)) := by
      dsimp [bjH, bUA]
      ring
    _ = _ := by rw [← hroots]; ring
@[simp] theorem zKw : bjH bUB = 0 := by
  rw [frn]
  simp
@[simp] theorem afu8 : bjH (3 / 5) = 0 := by
  rw [frn]
  norm_num
@[simp] theorem zKx : bjH bt6 = 0 := by
  rw [frn]
  simp
@[simp] theorem afu9 : bjH 1 = 0 := by
  rw [frn]
  simp
theorem zKi (z : Real) :
    bjH z = 0 ↔ z = bUB ∨ z = 3 / 5 ∨ z = bt6 ∨ z = 1 := by
  constructor
  · intro hz
    rw [frn] at hz
    have hp := (mul_eq_zero.mp hz).resolve_left (by norm_num : (100 / 9 : Real) ≠ 0)
    rcases mul_eq_zero.mp hp with hp | hp
    · rcases mul_eq_zero.mp hp with hp | hp
      · rcases mul_eq_zero.mp hp with hp | hp
        · exact Or.inl (sub_eq_zero.mp hp)
        · exact Or.inr (Or.inl (sub_eq_zero.mp hp))
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp hp)))
    · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp hp).symm))
  · rintro (rfl | rfl | rfl | rfl) <;> simp
theorem ee8 (z : Real) :
    0 ≤ bjH z ↔ z ∈ Icc bUB (3 / 5) ∨ z ∈ Icc bt6 1 := by
  have hab : bUB < (3 / 5 : Real) := f3N.2.trans (by norm_num)
  have hbc := eAe.1
  have hcd := eAe.2
  rw [frn, mul_nonneg_iff_of_pos_left (by norm_num : (0 : Real) < 100 / 9)]
  constructor
  · intro hp
    have haz : bUB ≤ z := by
      by_contra hz
      have hz' : z < bUB := lt_of_not_ge hz
      have hneg : (z - bUB) * (z - 3 / 5) * (z - bt6) * (1 - z) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
          (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)) (by linarith)
      exact (not_lt_of_ge hp) hneg
    by_cases hzb : z ≤ 3 / 5
    · exact Or.inl ⟨haz, hzb⟩
    have hbz : (3 / 5 : Real) < z := lt_of_not_ge hzb
    have hcz : bt6 ≤ z := by
      by_contra hz
      have hz' : z < bt6 := lt_of_not_ge hz
      have hneg : (z - bUB) * (z - 3 / 5) * (z - bt6) * (1 - z) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
          (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
      exact (not_lt_of_ge hp) hneg
    have hz1 : z ≤ 1 := by
      by_contra hz
      have hz' : 1 < z := lt_of_not_ge hz
      have hneg : (z - bUB) * (z - 3 / 5) * (z - bt6) * (1 - z) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (mul_pos (by linarith) (by linarith))
          (by linarith)) (by linarith)
      exact (not_lt_of_ge hp) hneg
    exact Or.inr ⟨hcz, hz1⟩
  · rintro (hz | hz)
    · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [hz.1]) (by linarith [hz.2]))
        (by linarith [hz.2])) (by linarith [hz.2])
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith [hz.1])
        (by linarith [hz.1])) (by linarith [hz.1])) (by linarith [hz.2])
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
variable {E : Type*} [Qb E] [Qd Real E]
theorem zXF [CompleteSpace E]
    {χ : E -> Real} (hχ : Ql Real ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ δ > 0, ∀ a : E, ‖a‖ < δ ->
      ∃ F : Real -> Qt 𝓘(Real, E) 𝓘(Real, E) E E ∞,
        (∀ x, F 0 x = x) ∧
        Ql Real ∞ (fun z : Real × E => F z.1 z.2) ∧
        (∀ s x, x ∉ tsupport χ -> F s x = x) ∧
        ∀ s x, F s x = x + χ x • (Real.smoothTransition s • a) := by
  obtain ⟨δ, hδ, bWy⟩ := zXG hχ hχc
  refine ⟨δ, hδ, fun a ha => ?_⟩
  have cQ (s : Real) : ‖Real.smoothTransition s • a‖ < δ := by
    calc
      _ = Real.smoothTransition s * ‖a‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg s)]
      _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one s) (norm_nonneg a)
      _ < δ := by simpa using ha
  choose e he hes hei fg3 a4o using fun s => bWy _ (cQ s)
  let F (s : Real) : Qt 𝓘(Real, E) 𝓘(Real, E) E E ∞ := {
    toEquiv := (e s).toEquiv
    contMDiff_toFun := (hes s).contMDiff
    contMDiff_invFun := (hei s).contMDiff }
  have hF (s : Real) (x : E) : F s x = x + χ x • (Real.smoothTransition s • a) := he s x
  refine ⟨F, ?_, ?_, a4o, hF⟩
  · intro x
    simp [hF, Real.smoothTransition.zero]
  · have heq : (fun z : Real × E => F z.1 z.2) =
        (fun z : Real × E => z.2 + χ z.2 • (Real.smoothTransition z.1 • a)) :=
      funext fun z => hF z.1 z.2
    rw [heq]
    exact contDiff_snd.add ((hχ.comp contDiff_snd).smul
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const))
theorem zXH [FiniteDimensional Real E]
    {h : E -> Real} (hh : Ql Real ∞ h) (p : E)
    {r R S ε : Real} (hr : 0 < r) (hrR : r < R) (hS : 0 < S) (hε : 0 < ε)
    (l7 : ∀ x ∈ closedBall p R \ ball p r, fderiv Real h x ≠ 0)
    {A : Set Real} (hA : A.Finite) :
    ∃ (b : E -> Real) (a : Real)
        (F : Real -> Qt 𝓘(Real, E × Real) 𝓘(Real, E × Real)
          (E × Real) (E × Real) ∞),
      Ql Real ∞ b ∧ tsupport b ⊆ closedBall p R ∧
      EqOn b 1 (closedBall p r) ∧ |a| < ε ∧
      (∀ z, F 0 z = z) ∧
      Ql Real ∞ (fun z : Real × (E × Real) => F z.1 z.2) ∧
      (∀ s z, z ∉ closedBall p R ×ˢ closedBall (0 : Real) S -> F s z = z) ∧
      (∀ s x, F s (x, 0) = (x, Real.smoothTransition s * a * b x)) ∧
      (∀ s x, fderiv Real
        (fun y => h y + (Real.smoothTransition s * a) * b y) x = 0 ↔
          fderiv Real h x = 0) ∧ h p + a ∉ A := by
  obtain ⟨b, hb, hbc, cX8, hbR, δ, hδ, hshift⟩ :=
    qAJ hh p hr hrR l7
  let ρ : ContDiffBump (0 : Real) := ⟨S / 2, S, half_pos hS, half_lt_self hS⟩
  let χ : E × Real -> Real := fun z => b z.1 * ρ z.2
  have hχ : Ql Real ∞ χ := (hb.comp contDiff_fst).mul (ρ.contDiff.comp contDiff_snd)
  let K := closedBall p R ×ˢ closedBall (0 : Real) S
  have hK : Qk K := (isCompact_closedBall p R).prod (isCompact_closedBall 0 S)
  have hsupp : Function.support χ ⊆ K := by
    rintro ⟨x, z⟩ hxz
    constructor
    · by_contra hx
      have aDA : b x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hbR h))
      exact hxz (by simp [χ, aDA])
    · by_contra hz
      have eAL : ρ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rwa [ρ.tsupport_eq]
      exact hxz (by simp [χ, eAL])
  have hχK : tsupport χ ⊆ K := closure_minimal hsupp hK.isClosed
  have hχc : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact hK hsupp
  obtain ⟨α, hα, bvO⟩ := zXF hχ hχc
  let η := min ε (min δ α)
  have hη : 0 < η := lt_min hε (lt_min hδ hα)
  obtain ⟨a, ha, haA⟩ := (Ioo_infinite (show -η < η by linarith)).exists_notMem_finite
    (hA.image (fun c => c - h p))
  have haη : |a| < η := abs_lt.mpr ha
  have haδ : |a| < δ := haη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have haα : |a| < α := haη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨F, hF0, hFs, arE, hF⟩ := bvO (0, a) (by simpa using haα)
  refine ⟨b, a, F, hb, hbR, cX8, haη.trans_le (min_le_left _ _), hF0, hFs,
    ?_, ?_, ?_, ?_⟩
  · intro s z hz
    exact arE s z (fun h => hz (hχK h))
  · intro s x
    rw [hF]
    have eAL : ρ 0 = 1 := ρ.one_of_mem_closedBall (mem_closedBall_self (half_pos hS).le)
    simp [χ, eAL, mul_comm, mul_left_comm]
  · intro s x
    apply (hshift (Real.smoothTransition s * a) ?_).1 x
    calc
      |Real.smoothTransition s * a| = Real.smoothTransition s * |a| := by
        rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s)]
      _ ≤ 1 * |a| := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one s) (abs_nonneg a)
      _ < δ := by simpa using haδ
  · intro ha'
    exact haA ⟨h p + a, ha', by ring⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Reverse
private theorem zUX
    {E : Type*} [Qb E] [Qd Real E]
    [FiniteDimensional Real E] (A A' L : E →L[Real] E)
    (hL : Function.Bijective L) (hcomm : L.comp A' = A.comp L) {t : Real}
    (hA' : Function.Bijective ((1 - t) • ContinuousLinearMap.id Real E + t • A')) :
    Function.Bijective ((1 - t) • ContinuousLinearMap.id Real E + t • A) := by
  let F := (1 - t) • ContinuousLinearMap.id Real E + t • A
  let G := (1 - t) • ContinuousLinearMap.id Real E + t • A'
  have hFG (u : E) : L (G u) = F (L u) := by
    change L ((1 - t) • u + t • A' u) = (1 - t) • L u + t • A (L u)
    rw [map_add, map_smul, map_smul]
    have hh := congrArg (fun M : E →L[Real] E => M u) hcomm
    change L (A' u) = A (L u) at hh
    rw [hh]
  have hinj : Function.Injective F := by
    intro x y hxy
    obtain ⟨u, rfl⟩ := hL.2 x
    obtain ⟨v, rfl⟩ := hL.2 y
    apply congrArg L
    apply hA'.1
    apply hL.1
    change L (G u) = L (G v)
    simpa only [hFG] using hxy
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
private abbrev E3 := Qh Real (Fin 3)
theorem zUN
    (B D : Qt (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hball : D '' (B '' closedBall (0 : E3) 1) ⊆ B '' closedBall (0 : E3) 1)
    {U : Set E3} (hU : IsOpen U)
    (hfix : ∀ x ∈ U ∩ (B '' sphere (0 : E3) 1), D x = x)
    {x : E3} (hx : x ∈ U ∩ (B '' sphere (0 : E3) 1))
    {t : Real} (ht : t ∈ Icc 0 1) :
    Function.Bijective (fderiv Real (fun y => (1 - t) • y + t • D y) x) := by
  obtain ⟨p, hp, hpx⟩ := hx.2
  have hpU : B p ∈ U := hpx ▸ hx.1
  have hDp : D (B p) = B p := hfix (B p) ⟨hpU, ⟨p, hp, rfl⟩⟩
  let G := B.trans (D.trans B.symm)
  have hG (y : E3) : G y = B.symm (D (B y)) := rfl
  have hGp : G p = p := by rw [hG, hDp, B.symm_apply_apply]
  have cvO : MapsTo G (closedBall (0 : E3) 1) (closedBall (0 : E3) 1) := by
    intro y hy
    obtain ⟨z, hz, heq⟩ := hball ⟨B y, ⟨y, hy, rfl⟩, rfl⟩
    rw [hG, ← heq, B.symm_apply_apply]
    exact hz
  have atp : ∀ y ∈ B ⁻¹' U ∩ sphere (0 : E3) 1, G y = y := by
    intro y hy
    rw [hG, hfix (B y) ⟨hy.1, ⟨y, hy.2, rfl⟩⟩, B.symm_apply_apply]
  have aPF := zUS
    G cvO (hU.preimage B.continuous) atp ht ⟨p, hp⟩ hpU
  have hBd : Differentiable Real B := B.contMDiff.contDiff.differentiable (by simp)
  have hDd : Differentiable Real D := D.contMDiff.contDiff.differentiable (by simp)
  have hGd : Differentiable Real G := G.contMDiff.contDiff.differentiable (by simp)
  have hcomm : (B : E3 -> E3) ∘ G = (D : E3 -> E3) ∘ B := by
    funext y
    exact B.apply_symm_apply (D (B y))
  have hleft := fderiv_comp p (hBd (G p)) (hGd p)
  have hright := fderiv_comp p (hDd (B p)) (hBd p)
  rw [hGp] at hleft
  have aj7 : (fderiv Real B p).comp (fderiv Real G p) =
      (fderiv Real D (B p)).comp (fderiv Real B p) := by
    rw [← hleft, hcomm, hright]
  have hBL : Function.Bijective (fderiv Real B p) := by
    have hh := (B.mfderivToContinuousLinearEquiv (by simp) p).bijective
    change Function.Bijective (mfderiv (𝓡 3) (𝓡 3) B p) at hh
    simpa only [mfderiv_eq_fderiv, TangentSpace] using hh
  have hdG := ((hasFDerivAt_id p).const_smul (1 - t)).add
    ((hGd p).hasFDerivAt.const_smul t)
  change Function.Bijective
    (fderiv Real ((1 - t) • (id : E3 -> E3) + t • (G : E3 -> E3)) p) at aPF
  rw [hdG.fderiv] at aPF
  have hdD := ((hasFDerivAt_id (B p)).const_smul (1 - t)).add
    ((hDd (B p)).hasFDerivAt.const_smul t)
  rw [← hpx]
  change Function.Bijective
    (fderiv Real ((1 - t) • (id : E3 -> E3) + t • (D : E3 -> E3)) (B p))
  rw [hdD.fderiv]
  exact zUX _ _ _ hBL aj7 aPF
end Poincare.Manifold.kG.Reverse
end
end
section
open Set Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
theorem qoJ {r : ℝ} (hr : 0 < r) :
    ∃ β : ℝ → ℝ, ∃ B : ℝ, 0 < B ∧ Ql ℝ ∞ β ∧ β 0 = 1 ∧
      (∀ x, 0 ≤ β x ∧ β x ≤ 1) ∧ (∀ x, r ≤ |x| → β x = 0) ∧
      ∀ x, |deriv β x| ≤ B := by
  let β : ℝ → ℝ := fun x => Real.smoothTransition (2 - 2 * (x / r) ^ 2)
  have hβ : Ql ℝ ∞ β := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_id.div_const r).pow 2)))
  have hzero : ∀ x, r ≤ |x| → β x = 0 := by
    intro x hx
    have hsq : r ^ 2 ≤ x ^ 2 := by
      nlinarith [sq_abs x, mul_nonneg (sub_nonneg.mpr hx)
        (add_nonneg (abs_nonneg x) hr.le)]
    have hq : 1 ≤ (x / r) ^ 2 := by
      rw [div_pow]
      exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa using hsq)
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hsupp : HasCompactSupport β := by
    apply HasCompactSupport.intro (isCompact_Icc : Qk (Icc (-r) r))
    intro x hx
    apply hzero x
    by_contra hn
    have ht := abs_lt.mp (lt_of_not_ge hn)
    exact hx ⟨ht.1.le, ht.2.le⟩
  obtain ⟨C, hC⟩ := hsupp.deriv.exists_bound_of_continuous
    (hβ.continuous_deriv (by simp))
  refine ⟨β, max C 0 + 1, by linarith [le_max_right C 0], hβ, ?_, ?_, hzero, ?_⟩
  · norm_num [β, Real.smoothTransition.one_of_one_le]
  · intro x
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x
    have h := hC x
    rw [Real.norm_eq_abs] at h
    linarith [le_max_left C 0]
theorem qr9
    {V : Type*} [Qb V] [Qd ℝ V] [CompleteSpace V]
    (β : ℝ → ℝ) (hβ : Ql ℝ ∞ β) (hβ0 : β 0 = 1)
    (a d : V → ℝ) (ha : Ql ℝ ∞ a) (hd : Ql ℝ ∞ d)
    {A B r : ℝ} (hderiv : ∀ x, |deriv β x| ≤ B)
    (cQ : ∀ z, B * |d z| < 1) (hcenter : ∀ z, |a z| ≤ A)
    (hsupport : ∀ x, r ≤ |x| → β x = 0) :
    ∃ D : (V × ℝ) ≃ₘ[ℝ] (V × ℝ),
      (∀ p, D p = (p.1, p.2 + β (p.2 - a p.1) * d p.1)) ∧
      (∀ z, StrictMono (fun x : ℝ => (D (z, x)).2)) ∧
      (∀ z x, x ≤ -A - r ∨ A + r ≤ x → D (z, x) = (z, x)) ∧
      ∀ z, D (z, a z) = (z, a z + d z) := by
  let F : V × ℝ → ℝ := fun p => p.2 + β (p.2 - a p.1) * d p.1
  have hF : Ql ℝ ∞ F := contDiff_snd.add
    ((hβ.comp (contDiff_snd.sub (ha.comp contDiff_fst))).mul (hd.comp contDiff_fst))
  have hD : ∀ z x, HasDerivAt (fun y => F (z, y))
      (1 + deriv β (x - a z) * d z) x := by
    intro z x
    convert! (hasDerivAt_id x).add
      ((((hβ.differentiable (by simp)) (x - a z)).hasDerivAt.comp x
        ((hasDerivAt_id x).sub_const (a z))).mul_const (d z)) using 1
    simp
  have hpos : ∀ z x, 0 < deriv (fun y => F (z, y)) x := by
    intro z x
    rw [(hD z x).deriv]
    have hprod : |deriv β (x - a z) * d z| < 1 := calc
      _ = |deriv β (x - a z)| * |d z| := abs_mul _ _
      _ ≤ B * |d z| := mul_le_mul_of_nonneg_right (hderiv _) (abs_nonneg _)
      _ < 1 := cQ z
    linarith [(abs_lt.mp hprod).1]
  have hfix : ∀ z x, x ≤ -A - r ∨ A + r ≤ x → F (z, x) = x := by
    intro z x hx
    have hsep : r ≤ |x - a z| := by
      rcases hx with hx | hx
      · linarith [(abs_le.mp (hcenter z)).1, neg_le_abs (x - a z)]
      · linarith [(abs_le.mp (hcenter z)).2, le_abs_self (x - a z)]
    simp only [F, hsupport (x - a z) hsep, zero_mul, add_zero]
  have hsurj : ∀ z, Surjective (fun x => F (z, x)) := by
    intro z
    exact f3u
      (hF.continuous.comp (continuous_const.prodMk continuous_id)) (-A - r) (A + r)
      (hfix z)
  refine ⟨ez5 hF hpos hsurj, ?_, ?_, ?_, ?_⟩
  · intro p
    rfl
  · intro z
    exact strictMono_of_deriv_pos (hpos z)
  · intro z x hx
    change (z, F (z, x)) = (z, x)
    exact Prod.ext rfl (hfix z x hx)
  · intro z
    change (z, a z + β (a z - a z) * d z) = (z, a z + d z)
    simp only [sub_self, hβ0, one_mul]
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function
open scoped ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qd ℝ E]
noncomputable def ccB (e : ℂ ≃ₗᵢ[ℝ] E) (p : ℝ × E) : ℝ :=
  p.1 + Complex.arg (e.symm p.2 * (Circle.exp (-p.1) : ℂ))
theorem j5n (e : ℂ ≃ₗᵢ[ℝ] E) :
    IsOpen {p : ℝ × E | e.symm p.2 * (Circle.exp (-p.1) : ℂ) ∈ Complex.slitPlane} := by
  apply Complex.isOpen_slitPlane.preimage
  simp only [Circle.coe_exp]
  fun_prop
theorem mpc (e : ℂ ≃ₗᵢ[ℝ] E) {k : ℕ∞ω} :
    ContDiffOn ℝ k (ccB e)
      {p : ℝ × E | e.symm p.2 * (Circle.exp (-p.1) : ℂ) ∈ Complex.slitPlane} := by
  have zW : Ql ℝ k (fun p : ℝ × E => e.symm p.2 * (Circle.exp (-p.1) : ℂ)) := by
    simp only [Circle.coe_exp]
    exact (e.symm.contDiff.comp contDiff_snd).mul
      (((Complex.ofRealCLM.contDiff.comp contDiff_fst.neg).mul contDiff_const).cexp)
  intro p hp
  have hl := ((Complex.contDiffAt_log (n := k) hp).restrict_scalars ℝ).comp p
    zW.contDiffAt
  have hi := Complex.imCLM.contDiff.contDiffAt.comp p hl
  change ContDiffWithinAt ℝ k
    (fun x : ℝ × E => x.1 + Complex.arg (e.symm x.2 * (Circle.exp (-x.1) : ℂ))) _ p
  simpa only [Function.comp_def, Complex.imCLM_apply,
    Complex.log_im] using
    (contDiffAt_fst.add hi).contDiffWithinAt
theorem j6N (e : ℂ ≃ₗᵢ[ℝ] E)
    (a : ℝ) (q : sphere (0 : E) 1) :
    aSl e (ccB e (a, (q : E))) = q := by
  let u : Circle := ⟨e.symm (q : E), by
    exact mem_sphere_zero_iff_norm.mpr
      ((e.symm.norm_map (q : E)).trans (norm_eq_of_mem_sphere q))⟩
  have zW : e.symm (q : E) * (Circle.exp (-a) : ℂ) =
      ((u * Circle.exp (-a) : Circle) : ℂ) := rfl
  apply Subtype.ext
  change e (Circle.exp (a + Complex.arg (e.symm (q : E) * (Circle.exp (-a) : ℂ))) : ℂ) =
    (q : E)
  rw [zW, Circle.exp_add, Circle.exp_arg]
  have hcancel : Circle.exp a * (u * Circle.exp (-a)) = u := by
    simp [Circle.exp_neg, mul_left_comm]
  rw [hcancel]
  exact e.apply_symm_apply _
theorem zEj (e : ℂ ≃ₗᵢ[ℝ] E)
    (a b : ℝ) (hab : b - a ∈ Ioc (-Real.pi) Real.pi) :
    ccB e (a, (aSl e b : E)) = b := by
  change a + Complex.arg (e.symm (e (Circle.exp b : ℂ)) * (Circle.exp (-a) : ℂ)) = b
  rw [e.symm_apply_apply, ← Circle.coe_mul, ← Circle.exp_add,
    show b + -a = b - a by ring, Circle.arg_exp hab.1 hab.2]
  ring
theorem mr6 (e : ℂ ≃ₗᵢ[ℝ] E)
    (a b : ℝ) (hab : b - a ∈ Ioo (-Real.pi) Real.pi) :
    (a, (aSl e b : E)) ∈
      {p : ℝ × E | e.symm p.2 * (Circle.exp (-p.1) : ℂ) ∈ Complex.slitPlane} := by
  change e.symm (e (Circle.exp b : ℂ)) * (Circle.exp (-a) : ℂ) ∈ Complex.slitPlane
  rw [e.symm_apply_apply, ← Circle.coe_mul, ← Circle.exp_add,
    show b + -a = b - a by ring, Complex.mem_slitPlane_iff_arg,
    Circle.arg_exp hab.1 hab.2.le]
  exact ⟨hab.2.ne, Circle.coe_ne_zero _⟩
end Poincare.Manifold.kG.Plane
end
section
open Set Function
open scoped ContDiff Manifold
namespace Poincare.Manifold.kG.Plane
theorem qov {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : Qf f) (hper : ∀ t, f (t + T) = f t + T) : Surjective f := by
  have hnat (n : ℕ) (t : ℝ) : f (t + (n : ℝ) * T) = f t + (n : ℝ) * T := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper, ih]
      ring
  intro y
  obtain ⟨N, hN⟩ := exists_nat_gt ((|y - f 0| + 1) / T)
  have hB : |y - f 0| + 1 < (N : ℝ) * T := (div_lt_iff₀ hT).mp hN
  have aeB : f ((N : ℝ) * T) = f 0 + (N : ℝ) * T := by simpa using hnat N 0
  have aec : f (-((N : ℝ) * T)) = f 0 - (N : ℝ) * T := by
    have h := hnat N (-((N : ℝ) * T))
    rw [neg_add_cancel] at h
    linarith
  exact intermediate_value_univ (-((N : ℝ) * T)) ((N : ℝ) * T) hf
    ⟨by rw [aec]; linarith [neg_abs_le (y - f 0)],
      by rw [aeB]; linarith [le_abs_self (y - f 0)]⟩
theorem qod
    {V : Type*} [Qb V] [Qd ℝ V] [CompleteSpace V]
    {F : V × ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hF : Ql ℝ ∞ F)
    (hper : ∀ z t, F (z, t + T) = F (z, t) + T)
    (hpos : ∀ z t, 0 < deriv (fun s => F (z, s)) t) :
    ∃ G : V × ℝ → ℝ, Ql ℝ ∞ G ∧ ∀ z t,
      F (z, G (z, t)) = t ∧ G (z, F (z, t)) = t ∧
        G (z, t + T) = G (z, t) + T := by
  have hsurj (z : V) : Surjective (fun t => F (z, t)) :=
    qov hT
      (hF.continuous.comp (continuous_const.prodMk continuous_id)) (hper z)
  let D := ez5 hF hpos hsurj
  let G : V × ℝ → ℝ := fun p => (D.symm p).2
  have hfst (p : V × ℝ) : (D.symm p).1 = p.1 := by
    have h := congrArg Prod.fst (D.apply_symm_apply p)
    simpa only [D, mr7] using h
  have hleft (z : V) (t : ℝ) : F (z, G (z, t)) = t := by
    have h := congrArg Prod.snd (D.apply_symm_apply (z, t))
    change F ((D.symm (z, t)).1, G (z, t)) = t at h
    rwa [hfst] at h
  have hright (z : V) (t : ℝ) : G (z, F (z, t)) = t :=
    congrArg Prod.snd (D.symm_apply_apply (z, t))
  refine ⟨G, D.symm.contDiff.snd, ?_⟩
  intro z t
  refine ⟨hleft z t, hright z t, ?_⟩
  apply (strictMono_of_deriv_pos (hpos z)).injective
  change F (z, G (z, t + T)) = F (z, G (z, t) + T)
  rw [hleft, hper, hleft]
end Poincare.Manifold.kG.Plane
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.cDe
private abbrev E2 := Qh Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
theorem qrV
    {D : E2 -> E2} (hD : Ql Real ∞ D)
    {U : Set E2} (hU : IsOpen U)
    (hfix : ∀ x ∈ U ∩ sphere (0 : E2) 1, D x = x)
    (p : S1) (hpU : (p : E2) ∈ U)
    (u : E2) (hu : inner Real (p : E2) u = 0) : fderiv Real D p u = u := by
  let L : TangentSpace (𝓡 1) p →L[Real] E2 :=
    mfderiv (𝓡 1) (𝓡 2) (Subtype.val : S1 -> E2) p
  have hrange : L.range = (Real ∙ (p : E2))ᗮ := by
    convert! range_mvfderiv_subtypeVal p
  have heq : D ∘ (Subtype.val : S1 -> E2) =ᶠ[𝓝 p] (Subtype.val : S1 -> E2) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hU.mem_nhds hpU)] with q hq
    exact hfix q ⟨hq, q.property⟩
  have hchain := mfderiv_comp p (hD.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_coe_sphere (n := 1) p).mdifferentiableAt
      (show (∞ : ℕ∞ω) ≠ 0 by simp))
  rw [heq.mfderiv_eq (I := 𝓡 1) (I' := 𝓡 2), mfderiv_eq_fderiv] at hchain
  have huL : u ∈ L.range := by
    rw [hrange, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hu
  obtain ⟨w, rfl⟩ := huL
  exact (congrArg (fun A => A w) hchain).symm
theorem zD1
    {D : E2 -> E2} (hD : Ql Real ∞ D)
    {U : Set E2} (hU : IsOpen U)
    (hfix : ∀ x ∈ U ∩ sphere (0 : E2) 1, D x = x)
    (p : S1) (hpU : (p : E2) ∈ U)
    (hinj : Injective (fderiv Real D p))
    (lU : ∀ᶠ t in 𝓝[<] (0 : Real), ‖D ((1 + t) • (p : E2))‖ ≤ 1) :
    0 < inner Real (p : E2) (fderiv Real D p p) := by
  have hDp : D p = p := hfix p ⟨hpU, p.property⟩
  have aak : HasDerivAt (fun t : Real => D ((1 + t) • (p : E2)))
      (fderiv Real D p p) 0 := by
    have hd := ((hasDerivAt_const (0 : Real) (1 : Real)).add (hasDerivAt_id 0)).smul_const (p : E2)
    have hD0 : Qo D (fderiv Real D p) ((1 + (0 : Real)) • (p : E2)) := by
      simpa using (hD.differentiable (by simp) p).hasFDerivAt
    have hc := hD0.comp_hasDerivAt 0
      (show HasDerivAt (fun t : Real => (1 + t) • (p : E2)) (p : E2) 0 by simpa using hd)
    convert! hc using 1
  have hlim := aak.norm_sq.tendsto_slope_zero_left
  have hnonneg : 0 ≤ 2 * inner Real (p : E2) (fderiv Real D p p) := by
    simp only [zero_add, add_zero, one_smul, hDp, norm_eq_of_mem_sphere p, one_pow] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [lU, self_mem_nhdsWithin] with t ht aOw
    change 0 ≤ t⁻¹ * (‖D ((1 + t) • (p : E2))‖ ^ 2 - 1)
    apply mul_nonneg_of_nonpos_of_nonpos
    · exact inv_nonpos.mpr (le_of_lt aOw)
    · nlinarith [norm_nonneg (D ((1 + t) • (p : E2)))]
  have hne : inner Real (p : E2) (fderiv Real D p p) ≠ 0 := by
    intro hz
    have aks := qrV hD hU hfix p hpU
      (fderiv Real D p p) hz
    have heq : fderiv Real D p p = (p : E2) := hinj aks
    rw [heq] at hz
    simp at hz
  exact lt_of_le_of_ne (by linarith) hne.symm
theorem zD2
    {D : E2 -> E2} (hD : Ql Real ∞ D)
    {U : Set E2} (hU : IsOpen U)
    (hfix : ∀ x ∈ U ∩ sphere (0 : E2) 1, D x = x)
    (p : S1) (hpU : (p : E2) ∈ U)
    (hinj : Injective (fderiv Real D p))
    (lU : ∀ᶠ s in 𝓝[<] (0 : Real), ‖D ((1 + s) • (p : E2))‖ ≤ 1)
    {t : Real} (ht : t ∈ Icc 0 1) :
    Bijective (fderiv Real (fun y => (1 - t) • y + t • D y) p) := by
  have hd := ((hasFDerivAt_id (p : E2)).const_smul (1 - t)).add
    ((hD.differentiable (by simp) p).hasFDerivAt.const_smul t)
  change Bijective (fderiv Real ((1 - t) • (id : E2 -> E2) + t • D) (p : E2))
  rw [hd.fderiv]
  exact Reverse.j6L _ (p : E2) (by simp)
    (qrV hD hU hfix p hpU)
    (zD1 hD hU hfix p hpU hinj lU) ht
end Poincare.Manifold.kG.akl.cDe
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Compression
private abbrev E2 := Qh Real (Fin 2)
theorem zzd
    (U : Opens E2)
    (F : Real → Qt (𝓡 2) (𝓡 2) U U ∞)
    (hF : Qp (𝓘(Real, Real).prod (𝓡 2)) (𝓡 2) ∞
      (fun z : Real × U => F z.1 z.2))
    {K : Set E2} (hK : Qk K) (hKU : K ⊆ U)
    (hfix : ∀ (t : Real) (x : U), (x : E2) ∉ K → F t x = x) :
    ∃ dQ : Real → Qt (𝓡 2) (𝓡 2) E2 E2 ∞,
      Ql Real ∞ (fun z : Real × E2 => dQ z.1 z.2) ∧
      Ql Real ∞ (fun z : Real × E2 => (dQ z.1).symm z.2) ∧
      (∀ (t : Real) (x : U), dQ t x = (F t x : E2)) ∧
      ∀ (t : Real) (x : E2), x ∉ K → dQ t x = x := by
  classical
  have hex (t : Real) := Diffeomorph.fZg U (F t) hK hKU (hfix t)
  choose dQ aaV b7n using hex
  have hsmooth : Qp (𝓘(Real, Real).prod (𝓡 2)) (𝓡 2) ∞
      (fun z : Real × E2 => dQ z.1 z.2) := by
    intro p
    by_cases hp : p.2 ∈ U
    · let C : Opens (Real × E2) := ⟨univ ×ˢ (U : Set E2), isOpen_univ.prod U.isOpen⟩
      let arg : C → Real × U := fun z => (z.val.1, ⟨z.val.2, z.property.2⟩)
      have harg : Qp (𝓘(Real, Real).prod (𝓡 2))
          (𝓘(Real, Real).prod (𝓡 2)) ∞ arg := by
        apply ContMDiff.prodMk
        · exact contMDiff_fst.comp contMDiff_subtype_val
        · apply (ContMDiff.subtypeVal_comp_iff U
            (fun z : C => (⟨z.val.2, z.property.2⟩ : U))).mp
          exact contMDiff_snd.comp contMDiff_subtype_val
      have hlocal : Qp (𝓘(Real, Real).prod (𝓡 2)) (𝓡 2) ∞
          (fun z : C => (F z.val.1 ⟨z.val.2, z.property.2⟩ : E2)) :=
        contMDiff_subtype_val.comp (hF.comp harg)
      have heq : (fun z : C => dQ z.val.1 z.val.2) =
          (fun z : C => (F z.val.1 ⟨z.val.2, z.property.2⟩ : E2)) :=
        funext (fun z => aaV z.val.1 ⟨z.val.2, z.property.2⟩)
      apply (contMDiffAt_subtype_iff (x := (⟨p, ⟨mem_univ _, hp⟩⟩ : C))).mp
      change ContMDiffAt (𝓘(Real, Real).prod (𝓡 2)) (𝓡 2) ∞
        (fun z : C => dQ z.val.1 z.val.2) _
      rw [heq]
      exact hlocal.contMDiffAt
    · have hpK : p.2 ∉ K := fun hx => hp (hKU hx)
      apply contMDiffAt_snd.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds hpK)] with z hz
      exact b7n z.1 z.2 hz
  have yQ := Poincare.Manifold.eYp dQ hsmooth
  have hs : Ql Real ∞ (fun z : Real × E2 => dQ z.1 z.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hsmooth
    exact hsmooth.contDiff
  have hi : Ql Real ∞ (fun z : Real × E2 => (dQ z.1).symm z.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at yQ
    exact yQ.contDiff
  exact ⟨dQ, hs, hi, aaV, b7n⟩
end Poincare.Manifold.kG.akl.Compression
end
end
section
noncomputable section
open Set Metric Function
namespace Poincare.Manifold.kG.akl.Terminal
private abbrev E2 := Qh Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private theorem mqV (C : Fin 2 → S1 → E2)
    (hC : Disjoint (range (C 0)) (range (C 1))) :
    Pairwise (fun i j => Disjoint (range (C i)) (range (C j))) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hC
  · exact hC.symm
  · exact (hij rfl).elim
private theorem qqu
    (C D : Fin 2 → S1 → E2) (hC : ∀ i, Qf (C i)) (hD : ∀ i, Qf (D i))
    (bgc : Disjoint (range (C 0)) (range (C 1)))
    (bbj : Disjoint (range (D 0)) (range (D 1)))
    (hunion : (⋃ i, range (C i)) = ⋃ i, range (D i))
    {i j : Fin 2} {x : E2} (hxC : x ∈ range (C i)) (hxD : x ∈ range (D j)) :
    range (C i) = range (D j) := by
  let : ConnectedSpace S1 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) zero_le_one)
  have hCi := Poincare.Topology.eeQ
    (fun k => range (C k)) (fun k => (isCompact_range (hC k)).isClosed)
    (fun k => isPreconnected_range (hC k)) (mqV C bgc) rfl hxC
  have hDj := Poincare.Topology.eeQ
    (fun k => range (D k)) (fun k => (isCompact_range (hD k)).isClosed)
    (fun k => isPreconnected_range (hD k)) (mqV D bbj) hunion.symm hxD
  exact hCi.symm.trans hDj
theorem zzX
    (C D : Fin 2 → S1 → E2) (hC : ∀ i, Qf (C i)) (hD : ∀ i, Qf (D i))
    (bgc : Disjoint (range (C 0)) (range (C 1)))
    (bbj : Disjoint (range (D 0)) (range (D 1)))
    (hunion : (⋃ i, range (C i)) = ⋃ i, range (D i))
    (nZ : ∀ i, (range (C i) ∩ range (D i)).Nonempty) :
    ∀ i, range (C i) = range (D i) := by
  intro i
  obtain ⟨x, hxC, hxD⟩ := nZ i
  exact qqu C D hC hD bgc bbj hunion hxC hxD
theorem zAk
    (C D : Fin 2 → S1 → E2) (hC : ∀ i, Qf (C i)) (hD : ∀ i, Qf (D i))
    (bgc : Disjoint (range (C 0)) (range (C 1)))
    (bbj : Disjoint (range (D 0)) (range (D 1)))
    (hunion : (⋃ i, range (C i)) = ⋃ i, range (D i)) :
    ∃ E : Equiv.Perm (Fin 2), ∀ i, range (C i) = range (D (E i)) := by
  classical
  let q : S1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hm (i : Fin 2) : ∃ j, C i q ∈ range (D j) :=
    mem_iUnion.mp (hunion.subset (mem_iUnion_of_mem i (mem_range_self q)))
  choose j hj using hm
  have heq (i : Fin 2) : range (C i) = range (D (j i)) :=
    qqu C D hC hD bgc bbj hunion (mem_range_self q) (hj i)
  have hji : Injective j := by
    intro i k hik
    have hEq : range (C i) = range (C k) := by rw [heq i, heq k, hik]
    by_contra hne
    exact disjoint_left.mp (mqV C bgc hne)
      (mem_range_self q) (hEq.subset (mem_range_self q))
  exact ⟨Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card j).mpr ⟨hji, rfl⟩), heq⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {n : ℕ}
def aN4 (k : Fin n) (m : ℕ) : Fin (m + 1) → Fin n :=
  fun i => (finRotate n)^[i.val] k
theorem msk (k : Fin n) (m : ℕ) : aN4 k m 0 = k := rfl
theorem f3w (k : Fin n) (m : ℕ) :
    aN4 k m (Fin.last m) = (finRotate n)^[m] k := rfl
theorem ez6 (k : Fin n) (m : ℕ) (i : Fin m) :
    aN4 k m i.succ = finRotate n (aN4 k m i.castSucc) := by
  exact Function.iterate_succ_apply' _ _ _
theorem iIh (k : Fin n) {m : ℕ} (hm : m < n) :
    Function.Injective (aN4 k m) := by
  let : NeZero n := k.neZero
  have hindex (i : Fin (m + 1)) :
      aN4 k m i = k + (⟨i.val, by omega⟩ : Fin n) := by
    simpa only [aN4, finCycle_apply] using
      (congrFun (finCycle_eq_finRotate_iterate (k := (⟨i.val, by omega⟩ : Fin n))) k).symm
  intro i j hij
  rw [hindex, hindex] at hij
  have hval : (⟨i.val, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ := add_left_cancel hij
  exact Fin.ext (congrArg (fun x : Fin n => x.val) hval)
def bM3 {E : Type*} (p : Polygon E n) (k : Fin n) (m : ℕ) : Polygon E (m + 1) :=
  ⟨fun i => p (aN4 k m i)⟩
section Normed
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem ez7 (p : Polygon E n) (k : Fin n) (m : ℕ) (i : Fin m) :
    (bM3 p k m).edgeSet ℝ i.castSucc =
      p.edgeSet ℝ (aN4 k m i.castSucc) := by
  rw [aRu, aRu]
  change segment ℝ (p (aN4 k m i.castSucc))
    (p (aN4 k m (finRotate (m + 1) i.castSucc))) = _
  rw [show finRotate (m + 1) i.castSucc = i.succ from finRotate_of_lt i.isLt,
    ez6]
theorem iIi (p : Polygon E n) (k : Fin n) (m : ℕ) :
    (bM3 p k m).edgeSet ℝ (Fin.last m) =
      segment ℝ (p ((finRotate n)^[m] k)) (p k) := by
  rw [aRu]
  change segment ℝ (p (aN4 k m (Fin.last m)))
    (p (aN4 k m (finRotate (m + 1) (Fin.last m)))) = _
  rw [finRotate_last, msk, f3w]
theorem zER (p : Polygon E n) (k : Fin n) (m : ℕ) :
    (bM3 p k m).boundary ℝ =
      (⋃ i : Fin m, p.edgeSet ℝ (aN4 k m i.castSucc)) ∪
        segment ℝ (p ((finRotate n)^[m] k)) (p k) := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := (cK0 _ x).mp hx
    revert hi
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro hi
      exact Or.inr ((iIi p k m) ▸ hi)
    · intro hi
      exact Or.inl (mem_iUnion.mpr ⟨j, (ez7 p k m j) ▸ hi⟩)
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact bGN _ i.castSucc
        ((ez7 p k m i).symm ▸ hi)
    · exact bGN _ (Fin.last m)
        ((iIi p k m).symm ▸ hx)
theorem amq.zES {p : Polygon E n}
    (hp : amq p) (a b : Fin n)
    (hdiag : Disjoint (openSegment ℝ (p a) (p b)) (p.boundary ℝ)) (i : Fin n) :
    segment ℝ (p a) (p b) ∩ p.edgeSet ℝ i ⊆
      {p a, p b} ∩ {p i, p (finRotate n i)} := by
  rintro x ⟨acW, u6⟩
  have j6 : x = p a ∨ x = p b := by
    rw [← insert_endpoints_openSegment] at acW
    rcases acW with ha | hb | hopen
    · exact Or.inl ha
    · exact Or.inr hb
    · exact (Set.disjoint_left.mp hdiag hopen
        (bGN p i u6)).elim
  refine ⟨j6, ?_⟩
  rcases j6 with rfl | rfl
  · rcases (hp.aVV a i).mp u6 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases (hp.aVV b i).mp u6 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
theorem amq.msl {p : Polygon E n} (hp : amq p)
    (k : Fin n) (m : ℕ) (hm2 : 2 ≤ m) (hm : m < n)
    (hdiag : Disjoint (openSegment ℝ (p k) (p ((finRotate n)^[m] k)))
      (p.boundary ℝ)) : amq (bM3 p k m) := by
  have hinj := iIh k hm
  have hnext (i : Fin m) :
      (bM3 p k m) (finRotate (m + 1) i.castSucc) =
        p (finRotate n (aN4 k m i.castSucc)) := by
    change p (aN4 k m (finRotate (m + 1) i.castSucc)) = _
    rw [show finRotate (m + 1) i.castSucc = i.succ from finRotate_of_lt i.isLt,
      ez6]
  have hlast : (bM3 p k m) (Fin.last m) = p ((finRotate n)^[m] k) := rfl
  have hzero : (bM3 p k m) (finRotate (m + 1) (Fin.last m)) = p k := by
    rw [finRotate_last]
    rfl
  have lZ (i : Fin m) :
      (bM3 p k m).edgeSet ℝ (Fin.last m) ∩
        (bM3 p k m).edgeSet ℝ i.castSucc ⊆
      {(bM3 p k m) (Fin.last m),
        (bM3 p k m) (finRotate (m + 1) (Fin.last m))} ∩
      {(bM3 p k m) i.castSucc,
        (bM3 p k m) (finRotate (m + 1) i.castSucc)} := by
    rw [iIi, ez7, hlast, hzero, hnext]
    exact hp.zES _ k
      (by rwa [openSegment_symm]) _
  refine ⟨by omega, hp.aTP.comp hinj, ?_⟩
  intro i j
  refine Fin.lastCases ?_ (fun a => ?_) i
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · intro hne
      exact (hne rfl).elim
    · intro _
      exact lZ b
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · intro _ x hx
      exact ⟨(lZ a ⟨hx.2, hx.1⟩).2, (lZ a ⟨hx.2, hx.1⟩).1⟩
    · intro hne
      rw [ez7, ez7, hnext, hnext]
      exact hp.bt3 _ _ (fun hab => hne (hinj hab))
end Normed
end Poincare.Manifold.kG.Plane
end
section
open Set Function
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem zEC (e : ℂ ≃ₗᵢ[ℝ] E) {a b : ℝ}
    (ha : a ∈ Icc 0 (2 * Real.pi)) (hb : b ∈ Icc 0 (2 * Real.pi))
    (heq : aSl e a = aSl e b) :
    a = b ∨ (a = 0 ∧ b = 2 * Real.pi) ∨ (a = 2 * Real.pi ∧ b = 0) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h0 : (0 : ℝ) ∈ Ico 0 (2 * Real.pi) := ⟨le_rfl, hp⟩
  have hinj := j5v e (a := 0) (b := 2 * Real.pi)
    (by simp)
  have p8 := (iGO e).eq
  by_cases hat : a = 2 * Real.pi
  · by_cases hbt : b = 2 * Real.pi
    · exact Or.inl (hat.trans hbt.symm)
    · have hb' : b ∈ Ico 0 (2 * Real.pi) :=
        ⟨hb.1, lt_of_le_of_ne hb.2 hbt⟩
      have hbeq : aSl e b = aSl e 0 := by
        rw [← heq, hat, p8]
      exact Or.inr (Or.inr ⟨hat, hinj hb' h0 hbeq⟩)
  · have ha' : a ∈ Ico 0 (2 * Real.pi) :=
      ⟨ha.1, lt_of_le_of_ne ha.2 hat⟩
    by_cases hbt : b = 2 * Real.pi
    · have bgS : aSl e a = aSl e 0 := by
        rw [heq, hbt, p8]
      exact Or.inr (Or.inl ⟨hinj ha' h0 bgS, hbt⟩)
    · exact Or.inl (hinj ha' ⟨hb.1, lt_of_le_of_ne hb.2 hbt⟩ heq)
theorem qsf {n : ℕ} {s : Fin (n + 1) → ℝ}
    (hs : StrictMono s) {i j : Fin n} (hij : i ≠ j) {x : ℝ}
    (hi : x ∈ Icc (s i.castSucc) (s i.succ))
    (hj : x ∈ Icc (s j.castSucc) (s j.succ)) :
    (x = s i.castSucc ∨ x = s i.succ) ∧
      (x = s j.castSucc ∨ x = s j.succ) := by
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hidx : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact Nat.succ_le_of_lt hij
    have h := hs.monotone hidx
    exact ⟨Or.inr (by linarith [hi.2, hj.1]), Or.inl (by linarith [hi.2, hj.1])⟩
  · have hidx : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      exact Nat.succ_le_of_lt hji
    have h := hs.monotone hidx
    exact ⟨Or.inl (by linarith [hj.2, hi.1]), Or.inr (by linarith [hj.2, hi.1])⟩
theorem msd {n : ℕ} (hn : 0 < n)
    (s : Fin (n + 1) → ℝ) {x : ℝ} (hx : x ∈ Icc (s 0) (s (Fin.last n))) :
    ∃ i : Fin n, x ∈ Icc (s i.castSucc) (s i.succ) := by
  classical
  have hex : ∃ i : Fin n, x ≤ s i.succ := by
    let i : Fin n := ⟨n - 1, by omega⟩
    have hi : i.succ = Fin.last n := by
      apply Fin.ext
      change n - 1 + 1 = n
      omega
    exact ⟨i, by simpa only [hi] using hx.2⟩
  let j := Fin.find (fun i : Fin n => x ≤ s i.succ) hex
  refine ⟨j, ?_, Fin.find_spec hex⟩
  by_cases hj : j.val = 0
  · have hzero : j.castSucc = 0 := Fin.ext hj
    simpa only [hzero] using hx.1
  · let k : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hkj : k < j := by
      change j.val - 1 < j.val
      omega
    have hpred : k.succ = j.castSucc := by
      apply Fin.ext
      change j.val - 1 + 1 = j.val
      omega
    have hnot := Fin.find_min hex hkj
    rw [hpred] at hnot
    exact (lt_of_not_ge hnot).le
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
theorem j5f {E : Type*}
    [AddCommGroup E] [Module ℝ E] {u v : E} (hnot : ¬ SameRay ℝ u v) :
    ∃ X : E →ₗ[ℝ] ℝ, X u < 0 ∧ 0 < X v := by
  classical
  have hu : u ≠ 0 := by rintro rfl; exact hnot (SameRay.zero_left v)
  have hv : v ≠ 0 := by rintro rfl; exact hnot (SameRay.zero_right u)
  by_cases hli : Qg ℝ ![u, v]
  · have hneg : Qg ℝ ![-u, v] := by
      apply linearIndependent_fin2.mpr
      refine ⟨hv, ?_⟩
      intro c hc
      change c • v = -u at hc
      apply (linearIndependent_fin2.mp hli).2 (-c)
      change (-c) • v = u
      rw [neg_smul, hc, neg_neg]
    obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_eq_one hneg.linearIndepOn_univ
    have hfu : -f u = 1 := by simpa using hf 0 (mem_univ _)
    have hfv : f v = 1 := by simpa using hf 1 (mem_univ _)
    exact ⟨f, by linarith, by linarith⟩
  · have a7r : SameRay ℝ u (-v) :=
      (sameRay_or_sameRay_neg_iff_not_linearIndependent.mpr hli).resolve_left hnot
    obtain ⟨r, hr, hru⟩ := a7r.exists_pos_left hu (neg_ne_zero.mpr hv)
    obtain ⟨f, hfu⟩ := Module.Projective.exists_dual_eq_one ℝ hu
    have hrel := congrArg f hru
    simp only [map_smul, map_neg, hfu, smul_eq_mul, mul_one] at hrel
    refine ⟨-f, ?_, ?_⟩
    · change -f u < 0
      rw [hfu]
      exact neg_lt_zero.mpr zero_lt_one
    · change 0 < -f v
      linarith
theorem qsk {E : Type*}
    [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {u v : E} (hnot : ¬ SameRay ℝ u v) :
    ∃ e : E ≃L[ℝ] (ℝ × ℝ), (e u).1 < 0 ∧ 0 < (e v).1 := by
  obtain ⟨X, hXu, hXv⟩ := j5f hnot
  have hX : X ≠ 0 := by
    intro hz
    have hu := LinearMap.congr_fun hz u
    exact hXu.ne (by simpa using hu)
  obtain ⟨e, he⟩ := qsi hdim X hX
  refine ⟨e.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ), ?_, ?_⟩
  · change (e u).2 < 0
    rw [he]
    exact hXu
  · change 0 < (e v).2
    rw [he]
    exact hXv
theorem gND {E : Type*}
    [AddCommGroup E] [Module ℝ E] {q a b : E} (ha : a ≠ q) (hb : b ≠ q)
    (hinter : segment ℝ q a ∩ segment ℝ q b ⊆ {q}) :
    ¬ SameRay ℝ (a - q) (b - q) := by
  intro hs
  obtain ⟨r, hr, hru⟩ := hs.exists_pos_left (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
  let t : ℝ := min 1 r / 2
  have hm : 0 < min (1 : ℝ) r := lt_min zero_lt_one hr
  have ht : 0 < t := by dsimp [t]; linarith
  have ht1 : t < 1 := by
    have := min_le_left (1 : ℝ) r
    dsimp [t]
    linarith
  have htr : t < r := by
    have := min_le_right (1 : ℝ) r
    dsimp [t]
    linarith
  let p := AffineMap.lineMap q a t
  have hpA : p ∈ segment ℝ q a := lineMap_mem_segment ℝ q a ⟨ht.le, ht1.le⟩
  have hpB : p ∈ segment ℝ q b := by
    have he : AffineMap.lineMap q b (t / r) = p := by
      dsimp [p]
      rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
        ← hru, smul_smul, div_mul_cancel₀ _ hr.ne']
    rw [← he]
    exact lineMap_mem_segment ℝ q b
      ⟨(div_pos ht hr).le, (div_le_one hr).mpr htr.le⟩
  have a5m : p = q := hinter ⟨hpA, hpB⟩
  have hzero : t • (a - q) = 0 := by
    have heq := congrArg (fun z => z - q) a5m
    simpa only [p, AffineMap.lineMap_apply_module', add_sub_cancel_right, sub_self] using heq
  exact ha (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left ht.ne'))
end Poincare.Manifold.kG.Plane
end
section
open Set Filter
open scoped Topology
namespace Poincare.Manifold.kG.Plane
section Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
noncomputable def ez9 (X H : E →ₗ[ℝ] ℝ) (a b q : E) : ZMod 2 := by
  classical
  exact if X q < X (bYg H a b (H q)) then 1 else 0
theorem zFr (X H : E →ₗ[ℝ] ℝ) (a b q : E) :
    cvU X H a b q = ez9 X H a b q *
      (bJU (H a) (H q) + bJU (H b) (H q)) := by
  classical
  by_cases hX : X q < X (bYg H a b (H q))
  · rw [qsC X H hX]
    simp only [ez9, if_pos hX, one_mul]
  · rw [msx X H (le_of_not_gt hX)]
    simp only [ez9, if_neg hX, zero_mul]
end Module
theorem msy {T : Type*} [Qa T]
    {f : T → ℝ} {q : T} {a : ℝ} (hf : ContinuousAt f q) (ha : a ≠ f q) :
    ∀ᶠ z in 𝓝 q, bJU a (f z) = bJU a (f q) := by
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · filter_upwards [hf.eventually (eventually_gt_nhds hlt)] with z hz
    simp only [bJU, if_pos hlt.le, if_pos hz.le]
  · filter_upwards [hf.eventually (eventually_lt_nhds hgt)] with z hz
    simp only [bJU, if_neg (not_le_of_gt hgt), if_neg (not_le_of_gt hz)]
theorem qsD
    {E : Type*} [Qb E] [Qd ℝ E]
    (X H : E →ₗ[ℝ] ℝ) (hX : Qf X) (hH : Qf H)
    (aae : Function.Injective (fun x => (X x, H x)))
    {a b q : E} (hab : H a ≠ H b) (hq : q ∉ segment ℝ a b) :
    ∀ᶠ z in 𝓝 q, cvU X H a b z = ez9 X H a b q *
      (bJU (H a) (H z) + bJU (H b) (H z)) := by
  classical
  by_cases hlo : min (H a) (H b) ≤ H q
  · by_cases hhi : H q ≤ max (H a) (H b)
    · have hm := (j5z H hab (H q)).mpr ⟨hlo, hhi⟩
      have hne : X q ≠ X (bYg H a b (H q)) := by
        intro heq
        have he : q = bYg H a b (H q) :=
          aae (Prod.ext heq (mse H hab (H q)).symm)
        exact hq (he.symm ▸ hm)
      have iIm : Qf (fun z => X (bYg H a b (H z))) :=
        hX.comp ((zEO H a b).continuous.comp hH)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · filter_upwards [hX.continuousAt.eventually_lt iIm.continuousAt hlt] with z hz
        rw [qsC X H hz]
        simp only [ez9, if_pos hlt, one_mul]
      · filter_upwards [iIm.continuousAt.eventually_lt hX.continuousAt hgt] with z hz
        rw [msx X H hz.le]
        simp only [ez9, if_neg (not_lt_of_ge hgt.le), zero_mul]
    · filter_upwards [hH.continuousAt.eventually
        (eventually_gt_nhds (lt_of_not_ge hhi))] with z hz
      have hnc : ¬ee2 (H a) (H b) (H z) :=
        fun hc => not_lt_of_ge hz.le hc.2
      rw [← msz]
      simp only [cvU, iIn, hnc, false_and, if_false, mul_zero]
  · filter_upwards [hH.continuousAt.eventually
      (eventually_lt_nhds (lt_of_not_ge hlo))] with z hz
    have hnc : ¬ee2 (H a) (H b) (H z) :=
      fun hc => not_le_of_gt hz hc.1
    rw [← msz]
    simp only [cvU, iIn, hnc, false_and, if_false, mul_zero]
end Poincare.Manifold.kG.Plane
end
section
open Set Function Filter
open scoped Topology
namespace Poincare.Manifold.kG.Plane
def aFV (n : ℕ) [NeZero n] (j : ℤ) : Fin n :=
  ⟨(j % (n : ℤ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ (by
    exact_mod_cast NeZero.ne n))).mpr (Int.emod_lt_of_pos _ (by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)))⟩
variable {n : ℕ} [NeZero n]
theorem cKO (i : Fin n) : aFV n (i.val : ℤ) = i := by
  apply Fin.ext
  change ((i.val : ℤ) % (n : ℤ)).toNat = i.val
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast i.isLt)]
  rfl
theorem j5g (j : ℤ) :
    aFV n (j + n) = aFV n j := by
  apply Fin.ext
  exact congrArg Int.toNat (Int.add_emod_right j n)
theorem eYc (j : ℤ) :
    aFV n (j + 1) = finRotate n (aFV n j) := by
  rw [finRotate_apply]
  apply Fin.ext
  change ((j + 1) % (n : ℤ)).toNat = ((j % (n : ℤ)).toNat + 1 % n) % n
  apply Int.ofNat_inj.mp
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_one,
    Int.toNat_of_nonneg (Int.emod_nonneg (j + 1) hn),
    Int.toNat_of_nonneg (Int.emod_nonneg j hn)]
  exact Int.add_emod j 1 n
variable {E : Type*} [Qb E] [Qd ℝ E]
noncomputable def anj (p : Polygon E n) (t : ℝ) : E :=
  let j : ℤ := ⌊t⌋
  p (aFV n j) + (t - j) •
    (p (aFV n (j + 1)) - p (aFV n j))
theorem drT (p : Polygon E n) (i : ℤ) {t : ℝ}
    (ht : t ∈ Icc (i : ℝ) ((i : ℝ) + 1)) :
    anj p t = p.edgePath ℝ (aFV n i) (t - i) := by
  by_cases hlt : t < (i : ℝ) + 1
  · have hf : ⌊t⌋ = i := Int.floor_eq_iff.mpr ⟨ht.1, hlt⟩
    simp only [anj, hf, Polygon.edgePath,
      AffineMap.lineMap_apply_module', eYc]
    exact add_comm _ _
  · have heq : t = ((i + 1 : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_one]
      exact le_antisymm ht.2 (le_of_not_gt hlt)
    rw [heq, anj, Int.floor_intCast]
    simp only [sub_self, zero_smul, add_zero, Int.cast_add, Int.cast_one]
    rw [show (i : ℝ) + 1 - i = 1 by ring]
    simp only [Polygon.edgePath, AffineMap.lineMap_apply_one, eYc]
theorem qnO (p : Polygon E n) :
    Periodic (anj p) (n : ℝ) := by
  intro t
  have hf : ⌊t + (n : ℝ)⌋ = ⌊t⌋ + (n : ℤ) := by
    exact Int.floor_add_intCast t n
  simp only [anj, hf]
  rw [show ⌊t⌋ + (n : ℤ) + 1 = (⌊t⌋ + 1) + n by omega]
  simp only [j5g, Int.cast_add, Int.cast_natCast]
  congr 2
  ring
theorem qnK (p : Polygon E n) (i : ℤ) {t : ℝ}
    (ht : t ∈ Ioo ((i : ℝ) - 1) ((i : ℝ) + 1)) :
    anj p t = aIp abs (p (aFV n i))
      (p (aFV n i) - p (aFV n (i - 1)))
      (p (aFV n (i + 1)) - p (aFV n i)) (t - i) := by
  by_cases hti : t < (i : ℝ)
  · have hmem : t ∈ Icc ((i - 1 : ℤ) : ℝ) (((i - 1 : ℤ) : ℝ) + 1) := by
      simp only [Int.cast_sub, Int.cast_one]
      constructor <;> linarith [ht.1]
    rw [drT p (i - 1) hmem]
    simp only [Polygon.edgePath, AffineMap.lineMap_apply_module',
      ← eYc, sub_add_cancel, Int.cast_sub, Int.cast_one,
      aIp, abs_of_neg (sub_neg.mpr hti)]
    module
  · have hmem : t ∈ Icc (i : ℝ) ((i : ℝ) + 1) := ⟨le_of_not_gt hti, ht.2.le⟩
    rw [drT p i hmem]
    simp only [Polygon.edgePath, AffineMap.lineMap_apply_module',
      ← eYc, aIp, abs_of_nonneg (sub_nonneg.mpr hmem.1)]
    module
theorem f2H {Z : Type*} [Qa Z]
    {p : Z → Polygon E n} (hp : ∀ i, Qf (fun z => p z i)) :
    Qf (fun x : Z × ℝ => anj (p x.1) x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let i : ℤ := ⌊x.2⌋
  have hlo : (i : ℝ) ≤ x.2 := Int.floor_le _
  have hhi : x.2 < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have hx : x.2 ∈ Ioo ((i : ℝ) - 1) ((i : ℝ) + 1) := ⟨by linarith, hhi⟩
  have hF : Qf (fun y : Z × ℝ => aIp abs
      (p y.1 (aFV n i))
      (p y.1 (aFV n i) - p y.1 (aFV n (i - 1)))
      (p y.1 (aFV n (i + 1)) - p y.1 (aFV n i))
      (y.2 - i)) := by
    unfold aIp
    have hi : Qf (fun y : Z × ℝ => p y.1 (aFV n i)) :=
      (hp (aFV n i)).comp continuous_fst
    have hm : Qf (fun y : Z × ℝ => p y.1 (aFV n (i - 1))) :=
      (hp (aFV n (i - 1))).comp continuous_fst
    have hn : Qf (fun y : Z × ℝ => p y.1 (aFV n (i + 1))) :=
      (hp (aFV n (i + 1))).comp continuous_fst
    have htime : Qf (fun y : Z × ℝ => y.2 - (i : ℝ)) :=
      continuous_snd.sub continuous_const
    exact (hi.add (((htime.sub htime.abs).div_const 2).smul (hi.sub hm))).add
      (((htime.add htime.abs).div_const 2).smul (hn.sub hi))
  apply hF.continuousAt.congr_of_eventuallyEq
  have hU : ∀ᶠ y : Z × ℝ in 𝓝 x, y.2 ∈ Ioo ((i : ℝ) - 1) ((i : ℝ) + 1) :=
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hx)
  filter_upwards [hU] with y hy
  exact qnK (p y.1) i hy
theorem amq.dGH {p : Polygon E n}
    (hp : amq p) : InjOn (anj p) (Ico 0 (n : ℝ)) := by
  intro s hs t ht heq
  let j : ℤ := ⌊s⌋
  let k : ℤ := ⌊t⌋
  have hjs : (j : ℝ) ≤ s := Int.floor_le _
  have hsj : s < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hkt : (k : ℝ) ≤ t := Int.floor_le _
  have htk : t < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hj0 : 0 ≤ j := Int.floor_nonneg.mpr hs.1
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr ht.1
  have hjn : j < (n : ℤ) := by exact_mod_cast lt_of_le_of_lt hjs hs.2
  have hkn : k < (n : ℤ) := by exact_mod_cast lt_of_le_of_lt hkt ht.2
  have hej := drT p j ⟨hjs, hsj.le⟩
  have hek := drT p k ⟨hkt, htk.le⟩
  rw [hej, hek] at heq
  by_cases hidx : aFV n j = aFV n k
  · have ae5 := congrArg Fin.val hidx
    change (j % (n : ℤ)).toNat = (k % (n : ℤ)).toNat at ae5
    rw [Int.emod_eq_of_lt hj0 hjn, Int.emod_eq_of_lt hk0 hkn] at ae5
    have hjk : j = k := by
      have hv := congrArg (fun a : ℕ => (a : ℤ)) ae5
      simpa only [Int.toNat_of_nonneg hj0, Int.toNat_of_nonneg hk0] using hv
    rw [hidx] at heq
    have u7 := hp.eYI (aFV n k) heq
    rw [hjk] at u7
    linarith
  · have hsj' : s - (j : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith
    have eVs : t - (k : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith
    have rP := hp.bt3 (aFV n j) (aFV n k)
      hidx ⟨⟨s - j, hsj', rfl⟩, ⟨t - k, eVs, heq.symm⟩⟩
    have zEI : p.edgePath ℝ (aFV n j) (s - j) =
        p (aFV n j) := by
      rcases rP.1 with h | h
      · exact h
      · have u7 : s - (j : ℝ) = 1 := hp.eYI _ (by
          simpa only [Polygon.edgePath, AffineMap.lineMap_apply_one, mem_singleton_iff] using h)
        linarith
    have zEJ : p.edgePath ℝ (aFV n j) (s - j) =
        p (aFV n k) := by
      rcases rP.2 with h | h
      · exact h
      · have u7 : t - (k : ℝ) = 1 := hp.eYI _ (by
          simpa only [Polygon.edgePath, AffineMap.lineMap_apply_one] using heq.symm.trans h)
        linarith
    exact False.elim (hidx (hp.aTP (zEI.symm.trans zEJ)))
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Filter
open scoped Topology ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem qnY {ρ : ℝ → ℝ} (P : ℤ → E) {δ : ℝ}
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) (i : ℤ) {t : ℝ}
    (ht : t ∈ Ioo ((i : ℝ) - 1 + δ) ((i : ℝ) + 1 - δ))
    (hρ : DifferentiableAt ℝ ρ (t - i)) :
    HasDerivAt (aFU ρ P)
      (((1 - deriv ρ (t - i)) / 2) • (P i - P (i - 1)) +
        ((1 + deriv ρ (t - i)) / 2) • (P (i + 1) - P i)) t := by
  have h := (ezr (P i) (P i - P (i - 1))
    (P (i + 1) - P i) hρ).scomp t ((hasDerivAt_id t).sub_const (i : ℝ))
  simp only [Function.comp_def, id_eq, one_smul] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact cKN P hδ aqE htail hbound i hs
theorem qnZ {ρ : ℝ → ℝ}
    (p u v y : E) {ε δ t : ℝ} (_hδ : 0 < δ) (aqE : δ < 1 / 2)
    (ht : |t| ≤ 1 / 2) (hρ : |t| ≤ ρ t ∧ ρ t ≤ |t| + δ)
    (hp : dist p y ≤ ε) (hu : dist (p - u) y ≤ ε) (hv : dist (p + v) y ≤ ε) :
    dist (aIp ρ p u v t) y ≤ ε := by
  let a := (ρ t - t) / 2
  let b := (ρ t + t) / 2
  let k := 1 - ρ t
  have ha : 0 ≤ a := by dsimp [a]; linarith [le_abs_self t, hρ.1]
  have hb : 0 ≤ b := by dsimp [b]; linarith [neg_le_abs t, hρ.1]
  have hk : 0 ≤ k := by dsimp [k]; linarith [hρ.2]
  have heq : aIp ρ p u v t - y =
      k • (p - y) + a • (p - u - y) + b • (p + v - y) := by
    dsimp [aIp, k, a, b]
    module
  rw [dist_eq_norm] at hp hu hv ⊢
  rw [heq]
  calc
    ‖k • (p - y) + a • (p - u - y) + b • (p + v - y)‖ ≤
        ‖k • (p - y)‖ + ‖a • (p - u - y)‖ + ‖b • (p + v - y)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = k * ‖p - y‖ + a * ‖p - u - y‖ + b * ‖p + v - y‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk,
        abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ k * ε + a * ε + b * ε :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp hk)
        (mul_le_mul_of_nonneg_left hu ha)) (mul_le_mul_of_nonneg_left hv hb)
    _ = ε := by dsimp [k, a, b]; ring
theorem qnT {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : Qk K) {c d : X → ℝ → E} {l u : ℝ}
    (hc : Qj (fun p : X × ℝ => c p.1 p.2) (K ×ˢ Icc (l - 1) (u + 1)))
    (hd : ∀ z ∈ K, ∀ s ∈ Icc (l - 1) (u + 1), HasDerivAt (c z) (d z s) s)
    (hcont : Qj (fun p : X × ℝ => d p.1 p.2) (K ×ˢ Icc (l - 1) (u + 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ h : ℝ, 0 < h → h < η → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∀ ρ : ℝ → ℝ, Differentiable ℝ ρ →
          (∀ s, δ ≤ |s| → ρ s = |s|) →
          (∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) →
          (∀ s, |deriv ρ s| ≤ 1) → ∀ z ∈ K, ∀ t ∈ Icc l u,
            dist (aFU ρ (fun i : ℤ => c z (h * i)) (t / h)) (c z t) < ε ∧
              ‖deriv (fun s => aFU ρ (fun i : ℤ => c z (h * i)) (s / h)) t -
                d z t‖ < ε := by
  obtain ⟨rc, hrc, mo7⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) (ε / 2) (half_pos hε)
  obtain ⟨rd, hrd, hclosed⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont) (ε / 2) (half_pos hε)
  have hmin : 0 < min (1 / 2 : ℝ) (min rc rd / 2) := by positivity
  obtain ⟨η, hη, hηb⟩ := exists_between hmin
  have cP6 : η < 1 / 2 := hηb.trans_le (min_le_left _ _)
  refine ⟨η, hη, cP6, ?_⟩
  intro h hh hηh δ hδ aqE ρ hρ htail hbound hder z hz t ht
  have hhh : h < 1 / 2 := hηh.trans cP6
  have hrc' : 2 * h < rc := by
    have h := hηb.trans_le (min_le_right _ _)
    linarith [min_le_left rc rd]
  have mo8 : 2 * h < rd := by
    have h := hηb.trans_le (min_le_right _ _)
    linarith [min_le_right rc rd]
  let j : ℤ := ⌊t / h + 1 / 2⌋
  let A : ℝ := h * j
  let P : ℤ → E := fun i => c z (h * i)
  have cku : (j : ℝ) ≤ t / h + 1 / 2 := Int.floor_le _
  have cGq : t / h + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have qij : t - h / 2 < A := by
    have h := (div_lt_iff₀ hh).mp (show t / h < (j : ℝ) + 1 / 2 by linarith)
    dsimp [A]
    nlinarith
  have zvf : A ≤ t + h / 2 := by
    have h := (le_div_iff₀ hh).mp (show (j : ℝ) - 1 / 2 ≤ t / h by linarith)
    dsimp [A]
    nlinarith
  have fCX : t ∈ Icc (l - 1) (u + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have iJ (s : ℝ) (hs : s ∈ Icc (A - h) (A + h)) : |s - t| < 2 * h := by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have aMf (s : ℝ) (hs : s ∈ Icc (A - h) (A + h)) : s ∈ Icc (l - 1) (u + 1) := by
    rcases abs_lt.mp (iJ s hs) with ⟨hlo, hhi⟩
    constructor <;> linarith [ht.1, ht.2]
  have hpos (s : ℝ) (hs : s ∈ Icc (A - h) (A + h)) : dist (c z s) (c z t) ≤ ε / 2 := by
    apply le_of_lt
    apply mo7 (z, s) ⟨hz, aMf s hs⟩ (z, t) ⟨hz, fCX⟩
    simpa only [dist_prod_same_left, Real.dist_eq] using (iJ s hs).trans hrc'
  have abx (s : ℝ) (hs : s ∈ Icc (A - h) (A + h)) : ‖d z s - d z t‖ ≤ ε / 2 := by
    have h := hclosed (z, s) ⟨hz, aMf s hs⟩ (z, t) ⟨hz, fCX⟩ (by
      simpa only [dist_prod_same_left, Real.dist_eq] using (iJ s hs).trans mo8)
    exact le_of_lt (by simpa only [dist_eq_norm] using h)
  have aeH : h * ((j - 1 : ℤ) : ℝ) = A - h := by
    simp only [Int.cast_sub, Int.cast_one]
    dsimp [A]
    ring
  have hnext : h * ((j + 1 : ℤ) : ℝ) = A + h := by
    simp only [Int.cast_add, Int.cast_one]
    dsimp [A]
    ring
  have hm : A ∈ Icc (A - h) (A + h) := ⟨by linarith, by linarith⟩
  have hl : A - h ∈ Icc (A - h) (A + h) := ⟨le_rfl, by linarith⟩
  have hr : A + h ∈ Icc (A - h) (A + h) := ⟨by linarith, le_rfl⟩
  constructor
  · change dist (aIp ρ (P j) (P j - P (j - 1)) (P (j + 1) - P j)
      (t / h - j)) (c z t) < ε
    apply lt_of_le_of_lt (qnZ _ _ _ _ hδ aqE
      (by rw [abs_le]; constructor <;> linarith) (hbound (t / h - j)) ?_ ?_ ?_)
      (half_lt_self hε)
    · exact hpos A hm
    · simpa only [sub_sub_cancel, P, aeH] using hpos (A - h) hl
    · simpa only [add_sub_cancel, P, hnext] using hpos (A + h) hr
  · have hleft : ∀ s ∈ Icc (A - h) A, s ∈ Icc (A - h) (A + h) :=
      fun s hs => ⟨hs.1, hs.2.trans (by linarith)⟩
    have hright : ∀ s ∈ Icc A (A + h), s ∈ Icc (A - h) (A + h) :=
      fun s hs => ⟨(show A - h ≤ A by linarith).trans hs.1, hs.2⟩
    have hu := iGP (show A - h < A by linarith)
      (fun s hs => (hd z hz s (aMf s (hleft s hs))).hasDerivWithinAt)
      (fun s hs => abx s (hleft s hs))
    have hv := iGP (show A < A + h by linarith)
      (fun s hs => (hd z hz s (aMf s (hright s hs))).hasDerivWithinAt)
      (fun s hs => abx s (hright s hs))
    rw [slope_def_module, show A - (A - h) = h by ring] at hu
    rw [slope_def_module, show A + h - A = h by ring] at hv
    let U := h⁻¹ • (P j - P (j - 1))
    let V := h⁻¹ • (P (j + 1) - P j)
    have hU : ‖U - d z t‖ ≤ ε / 2 := by simpa only [U, P, aeH] using hu
    have hV : ‖V - d z t‖ ≤ ε / 2 := by simpa only [V, P, hnext] using hv
    let α := (1 - deriv ρ (t / h - j)) / 2
    let β := (1 + deriv ρ (t / h - j)) / 2
    have ha : 0 ≤ α := by dsimp [α]; linarith [(abs_le.mp (hder (t / h - j))).2]
    have hb : 0 ≤ β := by dsimp [β]; linarith [(abs_le.mp (hder (t / h - j))).1]
    have hlocal : t / h ∈ Ioo ((j : ℝ) - 1 + δ) ((j : ℝ) + 1 - δ) := by
      constructor <;> linarith
    have adD := (qnY P hδ aqE htail hbound
      j hlocal (hρ _)).scomp t ((hasDerivAt_id t).div_const h)
    simp only [Function.comp_def, id_eq, one_div] at adD
    have heq : deriv (fun s => aFU ρ P (s / h)) t = α • U + β • V := by
      rw [adD.deriv]
      dsimp [α, β, U, V]
      simp only [smul_add, smul_smul]
      congr 1 <;> congr 1 <;> ring
    change ‖deriv (fun s => aFU ρ P (s / h)) t - d z t‖ < ε
    rw [heq]
    have hsub : α • U + β • V - d z t = α • (U - d z t) + β • (V - d z t) := by
      dsimp [α, β]
      module
    rw [hsub]
    calc
      ‖α • (U - d z t) + β • (V - d z t)‖ ≤ ‖α • (U - d z t)‖ + ‖β • (V - d z t)‖ :=
        norm_add_le _ _
      _ = α * ‖U - d z t‖ + β * ‖V - d z t‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ α * (ε / 2) + β * (ε / 2) := add_le_add
        (mul_le_mul_of_nonneg_left hU ha) (mul_le_mul_of_nonneg_left hV hb)
      _ = ε / 2 := by dsimp [α, β]; ring
      _ < ε := half_lt_self hε
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qm ℝ E]
variable [Fact (Module.finrank ℝ E = 2)]
variable (o : Orientation ℝ E (Fin 2)) (q0 : sphere (0 : E) 1)
variable (c : ℝ → sphere (0 : E) 1 → E)
noncomputable def bGF (p : ℝ × E) : E :=
  a14 q0 c p + (‖p.2‖ - 1) •
    bMY o (a14 q0 c)
      (p.1, (aNj q0 p.2 : E))
@[simp] theorem iGY (z : ℝ) (q : sphere (0 : E) 1) :
    bGF o q0 c (z, (q : E)) = c z q := by
  simp [bGF, norm_eq_of_mem_sphere q]
theorem mpy (z : ℝ) (q : sphere (0 : E) 1)
    {r : ℝ} (hr : -1 < r) :
    bGF o q0 c (z, (1 + r) • (q : E)) =
      c z q + r • bMY o (a14 q0 c) (z, (q : E)) := by
  have hpos : 0 < 1 + r := by linarith
  simp [bGF, qse q0 c z hpos,
    gOi q0 hpos, norm_smul, Real.norm_eq_abs,
    abs_of_pos hpos, norm_eq_of_mem_sphere q]
variable (hc : Qp (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞
  (fun p : ℝ × sphere (0 : E) 1 => c p.1 p.2))
include hc
theorem qsZ (z : ℝ) (q : sphere (0 : E) 1)
    (hv : cDo o (a14 q0 c) (z, (q : E)) ≠ 0) :
    Qi ℝ ∞ (bGF o q0 c) (z, (q : E)) := by
  have hq := ne_zero_of_mem_unit_sphere q
  have hp : (z, (q : E)) ∈ univ ×ˢ ({0} : Set E)ᶜ := ⟨mem_univ _, hq⟩
  have hC := (fqO q0 c hc).contDiffAt
    ((isOpen_univ.prod isClosed_singleton.isOpen_compl).mem_nhds hp)
  have hP : Qi ℝ ∞ (fun x : E => (aNj q0 x : E)) (q : E) :=
    iIe q0 hq
  have hP' : Qi ℝ ∞
      (fun p : ℝ × E => (aNj q0 p.2 : E)) (z, (q : E)) :=
    ContDiffAt.comp (g := fun x : E => (aNj q0 x : E))
      (f := (Prod.snd : ℝ × E → E)) (z, (q : E)) hP contDiffAt_snd
  have hR : Qi ℝ ∞
      (fun p : ℝ × E => (p.1, (aNj q0 p.2 : E))) (z, (q : E)) :=
    contDiffAt_fst.prodMk hP'
  have hN : Qi ℝ ∞ (bMY o (a14 q0 c))
      (z, (aNj q0 (q : E) : E)) := by
    simpa only [cDd] using msK o hC hv
  have hNR : Qi ℝ ∞ (fun p : ℝ × E =>
      bMY o (a14 q0 c)
        (p.1, (aNj q0 p.2 : E))) (z, (q : E)) :=
    ContDiffAt.comp (g := bMY o (a14 q0 c))
      (f := fun p : ℝ × E => (p.1, (aNj q0 p.2 : E)))
      (z, (q : E)) hN hR
  exact hC.add ((((contDiffAt_norm ℝ hq).comp (z, (q : E)) contDiffAt_snd).sub
    contDiffAt_const).smul hNR)
theorem zF5 (z : ℝ) (q : sphere (0 : E) 1)
    (hv : cDo o (a14 q0 c) (z, (q : E)) ≠ 0) :
    Qo (fun x => bGF o q0 c (z, x))
      (fderiv ℝ (fun x => a14 q0 c (z, x)) (q : E) +
        (innerSL ℝ (q : E)).smulRight
          (bMY o (a14 q0 c) (z, (q : E)))) (q : E) := by
  have hq := ne_zero_of_mem_unit_sphere q
  have hp : (z, (q : E)) ∈ univ ×ˢ ({0} : Set E)ᶜ := ⟨mem_univ _, hq⟩
  have hC := (fqO q0 c hc).contDiffAt
    ((isOpen_univ.prod isClosed_singleton.isOpen_compl).mem_nhds hp)
  have hG := (hC.comp (q : E) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by simp)
  have hN : Qi ℝ ∞ (bMY o (a14 q0 c))
      (z, (aNj q0 (q : E) : E)) := by
    simpa only [cDd] using msK o hC hv
  have hN' := (hN.comp (q : E)
    (contDiffAt_const.prodMk (iIe q0 hq))).differentiableAt
      (by simp)
  have h := hG.hasFDerivAt.add (((zEy q).sub_const 1).smul hN'.hasFDerivAt)
  simpa only [Function.comp_def, Pi.add_def, Pi.smul_def', bGF,
    norm_eq_of_mem_sphere q, sub_self, zero_smul, zero_add,
    cDd] using h
theorem zF6 (z : ℝ) (q : sphere (0 : E) 1)
    (hv : cDo o (a14 q0 c) (z, (q : E)) ≠ 0) :
    fderiv ℝ (fun x => bGF o q0 c (z, x)) (q : E) (q : E) =
        bMY o (a14 q0 c) (z, (q : E)) ∧
      fderiv ℝ (fun x => bGF o q0 c (z, x)) (q : E)
          (o.rightAngleRotation (q : E)) =
        cDo o (a14 q0 c) (z, (q : E)) := by
  rw [(zF5 o q0 c hc z q hv).fderiv]
  have hp : (z, (q : E)) ∈ univ ×ˢ ({0} : Set E)ᶜ :=
    ⟨mem_univ _, ne_zero_of_mem_unit_sphere q⟩
  have hC := (fqO q0 c hc).contDiffAt
    ((isOpen_univ.prod isClosed_singleton.isOpen_compl).mem_nhds hp)
  have hG := (hC.comp (q : E) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by simp)
  constructor
  · change fderiv ℝ (fun x => a14 q0 c (z, x)) (q : E) (q : E) +
      inner ℝ (q : E) (q : E) •
        bMY o (a14 q0 c) (z, (q : E)) = _
    rw [zEx q0 c z (q : E) hG,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q]
    simp
  · change fderiv ℝ (fun x => a14 q0 c (z, x)) (q : E)
        (o.rightAngleRotation (q : E)) + inner ℝ (q : E) (o.rightAngleRotation (q : E)) •
        bMY o (a14 q0 c) (z, (q : E)) = _
    rw [real_inner_comm (o.rightAngleRotation (q : E)) (q : E),
      o.inner_rightAngleRotation_self, zero_smul, add_zero]
    rfl
theorem qsW (z : ℝ) (q : sphere (0 : E) 1)
    (hv : cDo o (a14 q0 c) (z, (q : E)) ≠ 0) :
    Bijective (fderiv ℝ (fun x => bGF o q0 c (z, x)) (q : E)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [show Module.finrank ℝ E = 2 from Fact.out]
    norm_num)
  let D := fderiv ℝ (fun x => bGF o q0 c (z, x)) (q : E)
  let b := o.basisRightAngleRotation (q : E) (ne_zero_of_mem_unit_sphere q)
  let N := bMY o (a14 q0 c) (z, (q : E))
  let V := cDo o (a14 q0 c) (z, (q : E))
  have hd := zF6 o q0 c hc z q hv
  have hN : N ≠ 0 := by
    have hn : ‖N‖ = 1 := zF2 o _ _ hv
    intro hzero
    simp [hzero] at hn
  have horth : inner ℝ N V = 0 := zF3 o _ _
  have hlin : Qg ℝ (![N, V] : Fin 2 → E) := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i
      · exact hN
      · exact hv
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact horth
      · exact (real_inner_comm N V).trans horth
      · exact (hij rfl).elim
  have himage : D.toLinearMap ∘ b = (![N, V] : Fin 2 → E) := by
    have hb : (b : Fin 2 → E) = ![(q : E), o.rightAngleRotation (q : E)] :=
      o.coe_basisRightAngleRotation (q : E) (ne_zero_of_mem_unit_sphere q)
    funext i
    rw [Function.comp_apply, hb]
    fin_cases i
    · exact hd.1
    · exact hd.2
  have hinj : Injective D.toLinearMap :=
    LinearMap.injective_of_linearIndependent b.span_eq (himage.symm ▸ hlin)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
theorem zFZ (z : ℝ) (q : sphere (0 : E) 1)
    (hv : cDo o (a14 q0 c) (z, (q : E)) ≠ 0) :
    ∃ e : Qe (ℝ × E) (ℝ × E),
      (z, (q : E)) ∈ e.source ∧
      (∀ p : ℝ × E, e p = (p.1, bGF o q0 c p)) ∧
      Qi ℝ ∞ e.symm (z, c z q) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [show Module.finrank ℝ E = 2 from Fact.out]
    norm_num)
  let A := bGF o q0 c
  let T : ℝ × E → ℝ × E := fun p => (p.1, A p)
  let L := fderiv ℝ A (z, (q : E))
  let D := fderiv ℝ (fun x => A (z, x)) (q : E)
  let d : E ≃L[ℝ] E := (LinearEquiv.ofBijective D.toLinearMap
    (qsW o q0 c hc z q hv)).toContinuousLinearEquiv
  have hA : Qi ℝ ∞ A (z, (q : E)) :=
    qsZ o q0 c hc z q hv
  have hAD : HasFDerivAt A L (z, (q : E)) := (hA.differentiableAt (by simp)).hasFDerivAt
  have hsp : L.comp (ContinuousLinearMap.inr ℝ ℝ E) = (d : E →L[ℝ] E) := by
    have h := hAD.comp (q : E) (hasFDerivAt_prodMk_right z (q : E))
    exact h.fderiv.symm
  let B : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).skewProd d (L.comp (ContinuousLinearMap.inl ℝ ℝ E))
  have hB : (B : ℝ × E →L[ℝ] ℝ × E) = (ContinuousLinearMap.fst ℝ ℝ E).prod L := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · rfl
    · change d p.2 + L (p.1, 0) = L p
      have hd : d p.2 = L (0, p.2) :=
        (congrArg (fun f : E →L[ℝ] E => f p.2) hsp).symm
      rw [hd, ← map_add]
      simp
  have hTD : Qo T (B : ℝ × E →L[ℝ] ℝ × E) (z, (q : E)) := by
    rw [hB]
    exact hasFDerivAt_fst.prodMk hAD
  have hT : Qi ℝ ∞ T (z, (q : E)) := contDiffAt_fst.prodMk hA
  let e := hT.toOpenPartialHomeomorph T hTD (by simp)
  refine ⟨e, hT.mem_toOpenPartialHomeomorph_source hTD (by simp), ?_, ?_⟩
  · intro p
    rfl
  · have hInv := hT.to_localInverse hTD (by simp)
    change Qi ℝ ∞ e.symm (T (z, (q : E))) at hInv
    simpa only [T, A, iGY] using hInv
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Topology
variable {X : Type*} [Qa X]
theorem qnn (τ : X ≃ₜ X) (hτ : Function.Involutive τ)
    {A B S : Set X} (hA : IsOpen A) (hB : IsOpen B) (hcA : IsConnected A)
    (hdis : Disjoint A B) (cW : frontier A = S) (hS : S.Nonempty)
    (eQM : τ '' S ⊆ B) : Disjoint (closure A) (τ '' closure A) := by
  have cAJ : closure A ⊆ Bᶜ :=
    closure_minimal (disjoint_left.mp hdis) hB.isClosed_compl
  have kO : Disjoint (closure A) (τ '' S) :=
    disjoint_left.mpr fun _ hx hy => cAJ hx (eQM hy)
  apply disjoint_left.mpr
  intro x hx hxτ
  have nZ : (closure A ∩ τ '' A).Nonempty := by
    obtain ⟨y, hy, rfl⟩ := hxτ
    have hyA : y ∈ A := by
      by_contra hyA
      have hyS : y ∈ S := cW ▸ (hA.frontier_eq.symm ▸ ⟨hy, hyA⟩)
      exact disjoint_left.mp kO hx (mem_image_of_mem τ hyS)
    exact ⟨τ y, hx, mem_image_of_mem τ hyA⟩
  have hsub : closure A ⊆ τ '' A :=
    c3I (τ.isOpenMap A hA)
      hcA.closure.isPreconnected
      (by rw [← τ.image_frontier, cW]; exact kO) nZ
  obtain ⟨z, hz⟩ := hS
  have bxJ : z ∈ closure A := frontier_subset_closure (cW.symm ▸ hz)
  obtain ⟨y, hy, hyz⟩ := hsub bxJ
  have hτz : τ z ∈ A := by rw [← hyz, hτ]; exact hy
  obtain ⟨w, hw, hwz⟩ := hsub (subset_closure hτz)
  have hzw : z = w := by
    have heq := congrArg τ hwz
    exact (hτ z).symm.trans (heq.symm.trans (hτ w))
  have hzA : z ∈ A := hzw ▸ hw
  exact (hA.frontier_eq ▸ (cW.symm ▸ hz)).2 hzA
theorem zux (τ : X ≃ₜ X) (hτ : Function.Involutive τ)
    {A B S : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hcA : IsConnected A) (hcB : IsConnected B) (hcS : IsConnected S)
    (hdis : Disjoint A B) (hcover : A ∪ B = Sᶜ)
    (bkB : frontier A = S) (a6D : frontier B = S)
    (hSS : Disjoint S (τ '' S)) :
    (Disjoint (closure A) (τ '' closure A) ∧ τ '' S ⊆ B) ∨
      (Disjoint (closure B) (τ '' closure B) ∧ τ '' S ⊆ A) := by
  have zuy : IsPreconnected (τ '' S) :=
    (hcS.image τ τ.continuous.continuousOn).isPreconnected
  have hsub : τ '' S ⊆ A ∪ B := by
    rw [hcover]
    exact disjoint_right.mp hSS
  rcases zuy.subset_or_subset hA hB hdis hsub with kH | kH
  · exact Or.inr ⟨qnn τ hτ hB hA hcB hdis.symm
      a6D hcS.nonempty kH, kH⟩
  · exact Or.inl ⟨qnn τ hτ hA hB hcA hdis
      bkB hcS.nonempty kH, kH⟩
end Poincare.Topology
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qd ℝ E] [Qq E]
  {K : SimplicialComplex ℝ E} {f : E → ℝ}
theorem n9.rdR (hf : K.n9 f)
    (p : E) (r : ℝ) (ab8 : K.jZ p = K) (hp : r < f p)
    (abZ : ∀ v ∈ K.vertices, v ≠ p → f v = r) :
    (∀ x ∈ K.space, r ≤ f x) ∧
      (K.link p).space = K.space ∩ {x | f x = r} := by
  have aeu (v : E) (hv : v ∈ K.vertices) : r ≤ f v := by
    by_cases h : v = p
    · subst v
      exact hp.le
    · exact (abZ v hv h).ge
  have jG (x : E) (hx : x ∈ K.space) : r ≤ f x := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha⟩ := hf s hs
    have am4 : (s : Set E) ⊆ a ⁻¹' Ici r := by
      intro v hv
      change r ≤ a v
      rw [← ha (subset_convexHull ℝ _ hv)]
      exact aeu v (K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v))
    have hax : r ≤ a x :=
      convexHull_min am4 ((convex_Ici r).affine_preimage a.toAffineMap) hxs
    rwa [← ha hxs] at hax
  have hneg : K.n9 (fun x => -f x) :=
    hf.postcomp (-ContinuousAffineMap.id ℝ ℝ)
  have ceK := hneg.m0L (-r) (by
    intro s hs
    apply Or.inl
    intro v hv
    exact neg_le_neg (aeu v (K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v))))
  have bKX : K.ayT {x | -r ≤ -f x} = K.link p := by
    ext s
    constructor
    · intro hs
      have hcone : s ∈ (K.jZ p).faces := ab8.symm ▸ hs.1
      refine ⟨hs.1, ?_, hcone.2⟩
      intro hps
      have h := hs.2 p hps
      change -r ≤ -f p at h
      linarith
    · intro hs
      refine ⟨hs.1, ?_⟩
      intro v hv
      have hvp : v ≠ p := fun he => hs.2.1 (he ▸ hv)
      change -r ≤ -f v
      rw [abZ v (K.down_closed hs.1 (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)) hvp]
  rw [bKX] at ceK
  refine ⟨jG, ?_⟩
  rw [ceK]
  ext x
  constructor
  · rintro ⟨hx, gWt⟩
    have caF := jG x hx
    refine ⟨hx, ?_⟩
    change -r ≤ -f x at gWt
    change f x = r
    exact le_antisymm (neg_le_neg_iff.mp gWt) caF
  · rintro ⟨hx, hfx⟩
    exact ⟨hx, by change -r ≤ -f x; rw [hfx]⟩
end Geometry.SimplicialComplex
end
section
namespace ContinuousMap.Homotopy
variable {X Y : Type*} [Qa X] [Qa Y]
  {f g : C(X, Y)}
theorem re7 (H : f.Homotopy g) {x : X} (p : Path x x)
    (hp : (p.map g.continuous).Homotopic (Path.refl (g x))) :
    (p.map f.continuous).Homotopic (Path.refl (f x)) := by
  have hg : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map g.continuous)) = 1 :=
    Path.Homotopic.Quotient.eq.mpr hp
  have htrace := ((H.evalAt x).f8I (p.map g.continuous)).mpr hg
  apply Path.Homotopic.Quotient.exact
  rw [H.mOV p]
  exact htrace
end ContinuousMap.Homotopy
end
section
open Set
namespace AffineSubspace
theorem abhP
    {E ι : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (A : AffineSubspace ℝ E) {v : E} (hv : v ∈ A)
    (B : ι → AffineSubspace ℝ E) (hB : ∀ i, ¬A ≤ B i) :
    ∃ u : A.direction, ∀ {ε : ℝ}, 0 < ε →
      ∃ a : ℝ, a ∈ Ioo 0 ε ∧ ∀ i, v + a • (u : E) ∉ B i := by
  let av : A.direction →ᵃ[ℝ] E :=
    AffineMap.const ℝ A.direction v + A.direction.subtype.toAffineMap
  let C : ι → AffineSubspace ℝ A.direction := fun i => (B i).comap av
  have hC : ∀ i, C i ≠ ⊤ := by
    intro i hi
    apply hB i
    intro x hx
    let q : A.direction := ⟨x - v, vsub_mem_direction hx hv⟩
    have hq : q ∈ C i := by
      rw [hi]
      trivial
    have hmem : av q ∈ B i := (mem_comap.mp hq)
    have heq : av q = x := by
      change v + (x - v) = x
      abel
    exact heq ▸ hmem
  obtain ⟨u, hu⟩ := q8z C hC
  refine ⟨u, ?_⟩
  intro ε hε
  obtain ⟨a, ha, kO⟩ := q8A C (0 : A.direction) u hu hε
  refine ⟨a, ha, ?_⟩
  intro i hi
  apply kO i
  change av ((0 : A.direction) + a • u) ∈ B i
  change v + (((0 : A.direction) + a • u : A.direction) : E) ∈ B i
  simpa only [zero_add, Submodule.coe_smul] using hi
end AffineSubspace
end
section
open Set unitInterval
namespace AddCircle
variable {p : ℝ} [Fact (0 < p)]
omit [Fact (0 < p)] in
theorem aa98
    (q₀ q₁ : C(Qc p, Qc p)) (H : q₀.Homotopy q₁)
    (L₀ L₁ : C(I, ℝ))
    (hL₀ : ∀ t, (L₀ t : Qc p) = q₀ ((p * (t : ℝ) : ℝ) : Qc p))
    (hL₁ : ∀ t, (L₁ t : Qc p) = q₁ ((p * (t : ℝ) : ℝ) : Qc p)) :
    L₀ 1 - L₀ 0 = L₁ 1 - L₁ 0 := by
  let F : C(I × I, Qc p) := H.toContinuousMap.comp
    ⟨fun z ↦ (z.1, ((p * (z.2 : ℝ) : ℝ) : AddCircle p)), by fun_prop⟩
  have hF₀ (x : I) : F (0, x) = (L₀ x : Qc p) :=
    (H.apply_zero _).trans (hL₀ x).symm
  let cov := isCoveringMap_coe p
  let G := cov.liftHomotopy F L₀ hF₀
  have hG (t x : I) : (G (t, x) : Qc p) =
      H (t, ((p * (x : ℝ) : ℝ) : Qc p)) :=
    congrFun (cov.liftHomotopy_lifts F L₀ hF₀) (t, x)
  have hG₀ (x : I) : G (0, x) = L₀ x := cov.liftHomotopy_zero F L₀ hF₀ x
  have hd : G (1, 1) - G (1, 0) = G (0, 1) - G (0, 0) := by
    apply cov.const_of_comp (g := fun t : I ↦ G (t, 1) - G (t, 0)) (by fun_prop) _ 1 0
    intro t u
    simp only [coe_sub, hG]
    change H (t, ((p * 1 : ℝ) : Qc p)) - H (t, ((p * 0 : ℝ) : Qc p)) =
      H (u, ((p * 1 : ℝ) : Qc p)) - H (u, ((p * 0 : ℝ) : Qc p))
    simp only [mul_one, mul_zero, coe_period, coe_zero, sub_self]
  have zW : G (1, 1) - L₁ 1 = G (1, 0) - L₁ 0 := by
    apply cov.const_of_comp (g := fun x : I ↦ G (1, x) - L₁ x) (by fun_prop) _ 1 0
    intro x y
    simp only [coe_sub, hG, H.apply_one, hL₁, sub_self]
  rw [hG₀, hG₀] at hd
  linarith
theorem aa96
    (q₀ q₁ : C(Qc p, Qc p)) (H : q₀.Homotopy q₁)
    (b₀ b₁ : ℝ) (iSz iSA : Bool) (e₀ e₁ : C(I, I))
    (f7C : (e₀ 0 : ℝ) = 0) (f7D : (e₀ 1 : ℝ) = 1)
    (f7E : (e₁ 0 : ℝ) = 0) (f7F : (e₁ 1 : ℝ) = 1)
    (h₀ : ∀ t : I, q₀ ((p * (t : ℝ) : ℝ) : Qc p) =
      ((b₀ + (if iSz then p * (e₀ t : ℝ) else -(p * (e₀ t : ℝ))) : ℝ) : Qc p))
    (h₁ : ∀ t : I, q₁ ((p * (t : ℝ) : ℝ) : Qc p) =
      ((b₁ + (if iSA then p * (e₁ t : ℝ) else -(p * (e₁ t : ℝ))) : ℝ) : Qc p)) :
    iSz = iSA := by
  let L₀ : C(I, ℝ) :=
    ⟨fun t ↦ b₀ + (if iSz then p * (e₀ t : ℝ) else -(p * (e₀ t : ℝ))),
      by cases iSz <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop⟩
  let L₁ : C(I, ℝ) :=
    ⟨fun t ↦ b₁ + (if iSA then p * (e₁ t : ℝ) else -(p * (e₁ t : ℝ))),
      by cases iSA <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop⟩
  have h := aa98 q₀ q₁ H L₀ L₁
    (fun t ↦ (h₀ t).symm) (fun t ↦ (h₁ t).symm)
  have hp := Fact.out (p := 0 < p)
  simp only [L₀, L₁, ContinuousMap.coe_mk, f7C, f7D, f7E, f7F,
    mul_one, mul_zero, neg_zero, ite_self, add_zero] at h
  cases iSz <;> cases iSA
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    linarith
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    linarith
  · rfl
end AddCircle
end
section
namespace PoincareMT.aY.dO
variable {X : Type*} [Qa X]
  {b z0 z1 a0 a1 c0 c1 l0 l1 r0 r1 : X}
theorem aa4E
    (p : Path b z0) (q : Path b z1)
    (ra0 : Path z0 a0) (rc0 : Path z0 c0) (rl0 : Path z0 l0) (rr0 : Path z0 r0)
    (ra1 : Path z1 a1) (rc1 : Path z1 c1) (rl1 : Path z1 l1) (rr1 : Path z1 r1)
    (U0 : Path a0 c0) (L0 : Path l0 a0) (R0 : Path r0 c0)
    (U1 : Path a1 c1) (L1 : Path l1 a1) (R1 : Path r1 c1)
    (hU0 : U0.Homotopic (ra0.symm.trans rc0))
    (hL0 : L0.Homotopic (rl0.symm.trans ra0))
    (hR0 : R0.Homotopic (rr0.symm.trans rc0))
    (hU1 : U1.Homotopic (ra1.symm.trans rc1))
    (hL1 : L1.Homotopic (rl1.symm.trans ra1))
    (hR1 : R1.Homotopic (rr1.symm.trans rc1))
    (a : Path a0 a1) (β : Path r1 l1) (c : Path c1 c0) (d : Path l0 r0) :
    let A := awt (p.trans ra0) (q.trans ra1) a
    let B := awt (q.trans rr1) (q.trans rl1) β
    let C := awt (q.trans rc1) (p.trans rc0) c
    let D := awt (p.trans rl0) (p.trans rr0) d
    awt (p.trans ra0) (p.trans ra0)
        (((a.trans U1).trans c).trans U0.symm) = A * C ∧
      awt (p.trans ra0) (p.trans ra0)
        (((((((a.trans L1.symm).trans β.symm).trans R1).trans c).trans R0.symm).trans
          d.symm).trans L0) = A * B⁻¹ * C * D⁻¹ := by
  dsimp only
  have hu0 := bEd p ra0 rc0 U0 hU0
  have hl0 := bEd p rl0 ra0 L0 hL0
  have hr0 := bEd p rr0 rc0 R0 hR0
  have hu1 := bEd q ra1 rc1 U1 hU1
  have hl1 := bEd q rl1 ra1 L1 hL1
  have hr1 := bEd q rr1 rc1 R1 hR1
  constructor
  · rw [aV0 (p.trans ra0) (p.trans rc0) (p.trans ra0),
      aV0 (p.trans ra0) (q.trans rc1) (p.trans rc0),
      aV0 (p.trans ra0) (q.trans ra1) (q.trans rc1),
      dg4, hu0, hu1, inv_one, mul_one, mul_one]
  · rw [aV0 (p.trans ra0) (p.trans rl0) (p.trans ra0),
      aV0 (p.trans ra0) (p.trans rr0) (p.trans rl0),
      aV0 (p.trans ra0) (p.trans rc0) (p.trans rr0),
      aV0 (p.trans ra0) (q.trans rc1) (p.trans rc0),
      aV0 (p.trans ra0) (q.trans rr1) (q.trans rc1),
      aV0 (p.trans ra0) (q.trans rl1) (q.trans rr1),
      aV0 (p.trans ra0) (q.trans ra1) (q.trans rl1)]
    simp only [dg4, hl0, hr0, hl1, hr1, inv_one, mul_one]
theorem aa4F
    (p : Path b z0) (q : Path b z1)
    (ra0 : Path z0 a0) (rc0 : Path z0 c0) (rl0 : Path z0 l0) (rr0 : Path z0 r0)
    (ra1 : Path z1 a1) (rc1 : Path z1 c1) (rl1 : Path z1 l1) (rr1 : Path z1 r1)
    (U0 : Path a0 c0) (L0 : Path l0 a0) (R0 : Path r0 c0)
    (U1 : Path a1 c1) (L1 : Path l1 a1) (R1 : Path r1 c1)
    (hU0 : U0.Homotopic (ra0.symm.trans rc0))
    (hL0 : L0.Homotopic (rl0.symm.trans ra0))
    (hR0 : R0.Homotopic (rr0.symm.trans rc0))
    (hU1 : U1.Homotopic (ra1.symm.trans rc1))
    (hL1 : L1.Homotopic (rl1.symm.trans ra1))
    (hR1 : R1.Homotopic (rr1.symm.trans rc1))
    (a : Path a1 a0) (β : Path r0 l1) (c : Path c1 c0) (d : Path l0 r1) :
    let A := awt (q.trans ra1) (p.trans ra0) a
    let B := awt (p.trans rr0) (q.trans rl1) β
    let C := awt (q.trans rc1) (p.trans rc0) c
    let D := awt (p.trans rl0) (q.trans rr1) d
    awt (q.trans ra1) (q.trans ra1)
        (((a.trans U0).trans c.symm).trans U1.symm) = A * C⁻¹ ∧
      awt (q.trans ra1) (q.trans ra1)
        (((((((a.trans L0.symm).trans d).trans R1).trans c).trans R0.symm).trans
          β).trans L1) = A * D * C * B := by
  dsimp only
  have hu0 := bEd p ra0 rc0 U0 hU0
  have hl0 := bEd p rl0 ra0 L0 hL0
  have hr0 := bEd p rr0 rc0 R0 hR0
  have hu1 := bEd q ra1 rc1 U1 hU1
  have hl1 := bEd q rl1 ra1 L1 hL1
  have hr1 := bEd q rr1 rc1 R1 hR1
  constructor
  · rw [aV0 (q.trans ra1) (q.trans rc1) (q.trans ra1),
      aV0 (q.trans ra1) (p.trans rc0) (q.trans rc1),
      aV0 (q.trans ra1) (p.trans ra0) (p.trans rc0)]
    simp only [dg4, hu0, hu1, inv_one, mul_one]
  · rw [aV0 (q.trans ra1) (q.trans rl1) (q.trans ra1),
      aV0 (q.trans ra1) (p.trans rr0) (q.trans rl1),
      aV0 (q.trans ra1) (p.trans rc0) (p.trans rr0),
      aV0 (q.trans ra1) (q.trans rc1) (p.trans rc0),
      aV0 (q.trans ra1) (q.trans rr1) (q.trans rc1),
      aV0 (q.trans ra1) (p.trans rl0) (q.trans rr1),
      aV0 (q.trans ra1) (p.trans ra0) (p.trans rl0)]
    simp only [dg4, hl0, hr0, hl1, hr1, inv_one, mul_one]
end PoincareMT.aY.dO
end
section
open Set Topology
namespace PoincareMT.aY.dO
theorem rcB
    {E Y X I : Type*} [Qa E] [T2Space E]
    [Qa Y] [T2Space Y] [Finite I]
    {S G K Q : Set E} {G' Q' : Set Y} {f : E → X}
    (U : I → Set E) (mate : I → I) (ae4 : G → G)
    (hG : G = {x | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y})
    (hcover : ⋃ i, U i = G)
    (hcompact : ∀ i, Qk (U i)) (hconn : ∀ i, IsConnected (U i))
    (hdisj : Pairwise (fun i l ↦ Disjoint (U i) (U l)))
    (bYS : ∀ x : G, f x = f (ae4 x))
    (hne : ∀ x : G, (x : E) ≠ ae4 x)
    (hunique : ∀ (x : G) (y : E), y ∈ S → f x = f y → (x : E) ≠ y →
      y = (ae4 x : E))
    (avi : ∀ (i : I) (x : G), (x : E) ∈ U i → (ae4 x : E) ∈ U (mate i))
    (hKS : K ⊆ S) (oL : ∀ i, U i ⊆ K ∨ Disjoint (U i) K)
    (j : K → Y) (hj : Function.Injective j) (hc : Qf j)
    (hnew : G' = j '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y})
    (hmark : ∀ x : K, j x ∈ Q' ↔ (x : E) ∈ Q) :
    (ConnectedComponents.mk '' ((Subtype.val : G' → Y) ⁻¹' Q')).ncard =
      {i | U i ⊆ K ∧ U (mate i) ⊆ K ∧ (U i ∩ Q).Nonempty}.ncard ∧
    (ConnectedComponents.mk '' ((Subtype.val : G' → Y) ⁻¹' Q'))ᶜ.ncard =
      {i | U i ⊆ K ∧ U (mate i) ⊆ K ∧ Disjoint (U i) Q}.ncard := by
  let P (i : I) : Prop := U i ⊆ K ∧ U (mate i) ⊆ K
  let V (i : {i // P i}) : Set Y := j '' ((Subtype.val : K → E) ⁻¹' U i.val)
  have dUJ : ⋃ i, V i = G' := by
    rw [hnew, mZL U mate ae4 hG hcover
      bYS hne hunique avi hKS oL]
    simp only [preimage_iUnion, image_iUnion, V, P]
  obtain ⟨hv, mW6, abqk, abql⟩ := rcz
    U P j hj hc hcompact hconn hdisj (fun _ h ↦ h.1) hmark
  have aKZ := fvD V
    (fun i ↦ (hv i).1.isClosed) mW6 dUJ (fun i ↦ (hv i).2) Q'
  have hcount (p : I → Prop) :
      {i : {i // P i} | p i.val}.ncard = {i : I | P i ∧ p i}.ncard := by
    rw [← Set.ncard_image_of_injective _ (@Subtype.val_injective I P)]
    congr 1
    ext i
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right]
    constructor
    · rintro ⟨l, ⟨hl, hp⟩, rfl⟩
      exact ⟨hl, hp⟩
    · rintro ⟨hi, hp⟩
      exact ⟨i, ⟨hi, hp⟩, rfl⟩
  constructor
  · rw [aKZ.1]
    simp only [V, abqk]
    simpa only [P, and_assoc] using hcount (fun i ↦ (U i ∩ Q).Nonempty)
  · rw [aKZ.2]
    simp only [V, abql]
    simpa only [P, and_assoc] using hcount (fun i ↦ Disjoint (U i) Q)
theorem mRu
    {E Y X I : Type*} [Qa E] [T2Space E]
    [Qa Y] [T2Space Y] [Finite I]
    {S G K Q : Set E} {G' Q' : Set Y} {f : E → X}
    (U : I → Set E) (mate : I → I) (ae4 : G → G)
    (hG : G = {x | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y})
    (hcover : ⋃ i, U i = G)
    (hcompact : ∀ i, Qk (U i)) (hconn : ∀ i, IsConnected (U i))
    (hdisj : Pairwise (fun i l ↦ Disjoint (U i) (U l)))
    (bYS : ∀ x : G, f x = f (ae4 x))
    (hne : ∀ x : G, (x : E) ≠ ae4 x)
    (hunique : ∀ (x : G) (y : E), y ∈ S → f x = f y → (x : E) ≠ y →
      y = (ae4 x : E))
    (avi : ∀ (i : I) (x : G), (x : E) ∈ U i → (ae4 x : E) ∈ U (mate i))
    (hKS : K ⊆ S) (oL : ∀ i, U i ⊆ K ∨ Disjoint (U i) K)
    (j : K → Y) (hj : Function.Injective j) (hc : Qf j)
    (hnew : G' = j '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y})
    (hmark : ∀ x : K, j x ∈ Q' ↔ (x : E) ∈ Q)
    (i : I) (hiQ : (U i ∩ Q).Nonempty) (hiK : ¬ U i ⊆ K) :
    (ConnectedComponents.mk '' ((Subtype.val : G' → Y) ⁻¹' Q')).ncard <
      (ConnectedComponents.mk '' ((Subtype.val : G → E) ⁻¹' Q)).ncard ∧
    (ConnectedComponents.mk '' ((Subtype.val : G' → Y) ⁻¹' Q'))ᶜ.ncard ≤
      (ConnectedComponents.mk '' ((Subtype.val : G → E) ⁻¹' Q))ᶜ.ncard := by
  obtain ⟨iH8, mZM⟩ := rcB U mate ae4
    hG hcover hcompact hconn hdisj bYS hne hunique avi hKS oL j hj hc hnew hmark
  obtain ⟨mZN, mZO⟩ := fvD
    U (fun i ↦ (hcompact i).isClosed) hdisj hcover hconn Q
  rw [iH8, mZM, mZN, mZO]
  constructor
  · apply Set.ncard_lt_ncard (ht := Set.toFinite _)
    refine ⟨fun _ h ↦ h.2.2, ?_⟩
    intro h
    exact hiK (h hiQ).1
  · exact Set.ncard_le_ncard (fun _ h ↦ h.2.2)
theorem q5k
    {E Y X I : Type*} [Qa E] [T2Space E]
    [Qa Y] [T2Space Y] [Finite I]
    {S G K Q : Set E} {G' Q' : Set Y} {f : E → X}
    (U : I → Set E) (mate : I → I) (ae4 : G → G)
    (hG : G = {x | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y})
    (hcover : ⋃ i, U i = G)
    (hcompact : ∀ i, Qk (U i)) (hconn : ∀ i, IsConnected (U i))
    (hdisj : Pairwise (fun i l ↦ Disjoint (U i) (U l)))
    (bYS : ∀ x : G, f x = f (ae4 x))
    (hne : ∀ x : G, (x : E) ≠ ae4 x)
    (hunique : ∀ (x : G) (y : E), y ∈ S → f x = f y → (x : E) ≠ y →
      y = (ae4 x : E))
    (avi : ∀ (i : I) (x : G), (x : E) ∈ U i → (ae4 x : E) ∈ U (mate i))
    (hKS : K ⊆ S) (oL : ∀ i, U i ⊆ K ∨ Disjoint (U i) K)
    (j : K → Y) (hj : Function.Injective j) (hc : Qf j)
    (hnew : G' = j '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y})
    (hmark : ∀ x : K, j x ∈ Q' ↔ (x : E) ∈ Q)
    (i : I) (hiQ : Disjoint (U i) Q) (hiK : ¬ U i ⊆ K) :
    (ConnectedComponents.mk '' ((Subtype.val : G' → Y) ⁻¹' Q')).ncard ≤
      (ConnectedComponents.mk '' ((Subtype.val : G → E) ⁻¹' Q)).ncard ∧
    (ConnectedComponents.mk '' ((Subtype.val : G' → Y) ⁻¹' Q'))ᶜ.ncard <
      (ConnectedComponents.mk '' ((Subtype.val : G → E) ⁻¹' Q))ᶜ.ncard := by
  obtain ⟨iH8, mZM⟩ := rcB U mate ae4
    hG hcover hcompact hconn hdisj bYS hne hunique avi hKS oL j hj hc hnew hmark
  obtain ⟨mZN, mZO⟩ := fvD
    U (fun i ↦ (hcompact i).isClosed) hdisj hcover hconn Q
  rw [iH8, mZM, mZN, mZO]
  constructor
  · exact Set.ncard_le_ncard (fun _ h ↦ h.2.2)
  · apply Set.ncard_lt_ncard (ht := Set.toFinite _)
    refine ⟨fun _ h ↦ h.2.2, ?_⟩
    intro h
    exact hiK (h hiQ).1
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry
variable {X T α Y : Type*} [Qa X] [Qa T]
omit [Qa T] in
theorem aa2s
    (H G : X ≃ₜ X) {U : Set X} (heq : EqOn H G U)
    (hfix : EqOn G id Uᶜ) (A B : Set X) :
    H '' A ∩ (B ∩ U) = G '' A ∩ (B ∩ U) := by
  have hsymm : EqOn G.symm id Uᶜ := by
    intro x hx
    apply G.injective
    rw [G.apply_symm_apply]
    exact (hfix hx).symm
  have apS := gTK G.symm hsymm
  have aa2t (x : X) (hx : H x ∈ U) : x ∈ U := by
    have hy : G.symm (H x) ∈ U := apS hx
    have he : H (G.symm (H x)) = H x := (heq hy).trans (G.apply_symm_apply _)
    exact H.injective he ▸ hy
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    exact ⟨⟨y, hy, (heq (aa2t y hx.2)).symm⟩, hx⟩
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    have hyU : y ∈ U := by simpa only [G.symm_apply_apply] using apS hx.2
    exact ⟨⟨y, hy, heq hyU⟩, hx⟩
omit [Qa T] in
theorem aa2u
    (p : X → Y) (F : α → T → X ≃ₜ X) (V : α → Set Y)
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' V a)ᶜ)
    (hdis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (l : List α) (hl : l.Nodup) (t : T) {a : α} (ha : a ∈ l) (A B : Set X) :
    p '' (a7j F l t '' A ∩ B) ∩ V a =
      p '' (F a t '' A ∩ B) ∩ V a := by
  have hpre : Pairwise (fun a b ↦ Disjoint (p ⁻¹' V a) (p ⁻¹' V b)) :=
    fun a b hne ↦ (hdis hne).preimage p
  have heq := mP4 F (fun a ↦ p ⁻¹' V a)
    hfix hpre l hl t a ha
  rw [← image_inter_preimage p (a7j F l t '' A ∩ B) (V a),
    ← image_inter_preimage p (F a t '' A ∩ B) (V a), inter_assoc, inter_assoc,
    aa2s _ _ heq (hfix a t) A B]
omit [Qa T] in
theorem mPv
    (p : X → Y) (F : α → T → X ≃ₜ X) (V : α → Set Y)
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' V a)ᶜ)
    (hdis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (l : List α) (hl : l.Nodup) (t : T) {a : α} (ha : a ∈ l)
    (A B : Set X) {y : Y} (hy : y ∈ V a) :
    y ∈ p '' (a7j F l t '' A ∩ B) ↔
      y ∈ p '' (F a t '' A ∩ B) := by
  have h := congrArg (fun S : Set Y ↦ y ∈ S)
    (aa2u p F V hfix hdis l hl t ha A B)
  exact Eq.to_iff (by simpa only [mem_inter_iff, hy, and_true] using h)
end Geometry
end
section
namespace SimpleGraph.Walk
variable {V : Type*} {G : Qr V}
private theorem mYj {n : ℕ} (p : Fin (n + 1) → V)
    (h : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) :
    (dJv p (fun i => Walk.cons (h i) .nil)).length = n := by
  induction n with
  | zero => rw [mYf, length_nil]
  | succ n ih =>
    erw [mYg, length_append, ih, length_cons, length_nil]
private theorem ablg {n : ℕ} (p : Fin (n + 1) → V)
    (h : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) (i : Fin (n + 1)) :
    (dJv p (fun i => Walk.cons (h i) .nil)).getVert i.val = p i := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have hlt := i.isLt; omega)
    subst i
    rw [mYf]
    rfl
  | succ n ih =>
    erw [mYg, getVert_append', mYj]
    by_cases hi : i.val ≤ n
    · rw [if_pos hi]
      exact ih (p ∘ Fin.castSucc) (fun j => h j.castSucc) ⟨i.val, by omega⟩
    · rw [if_neg hi]
      have hval : i.val = n + 1 := by omega
      have hlast : i = Fin.last (n + 1) := Fin.ext hval
      subst i
      simp only [Fin.val_last]
      rw [show n + 1 - n = 1 from by omega]
      rfl
theorem ablh {u v : V} (w : G.Walk u v) :
    dJv (fun i : Fin (w.length + 1) => w.getVert i.val)
      (fun i : Fin w.length => Walk.cons (w.adj_getVert_succ i.isLt) .nil) =
        w.copy w.getVert_zero.symm w.getVert_length.symm := by
  apply ext_getVert_le_length
  · erw [mYj, length_copy]
  · intro k hk
    rw [mYj] at hk
    erw [getVert_copy]
    exact ablg _ _ ⟨k, by omega⟩
private theorem abli {X : Type*} [Qa X]
    (a : V → X) (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
    {u v u' v' : V} (w : G.Walk u v) (hu : u = u') (hv : v = v') :
    bpC a edge (w.copy hu hv) =
      (bpC a edge w).cast (congrArg a hu.symm) (congrArg a hv.symm) := by
  subst u'
  subst v'
  rfl
theorem abk7 {X : Type*} [Qa X]
    (a : V → X) (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
    {u v : V} (w : G.Walk u v) :
    ((bpC a edge w).cast (congrArg a w.getVert_zero)
      (congrArg a w.getVert_length)).Homotopic
        (_root_.Path.concat (fun i : Fin (w.length + 1) => a (w.getVert i.val))
          (fun i : Fin w.length => edge (w.adj_getVert_succ i.isLt))) := by
  let p : Fin (w.length + 1) → V := fun i => w.getVert i.val
  let h (i : Fin w.length) := w.adj_getVert_succ i.isLt
  have hreal := Path.Homotopic.Quotient.eq.mp
    (mXu a edge p (fun i => Walk.cons (h i) .nil))
  erw [ablh, abli] at hreal
  exact hreal.trans (Path.Homotopic.concat_hcomp (a ∘ p)
    (fun i => bpC a edge (Walk.cons (h i) .nil)) (fun i => edge (h i))
    (fun i => Path.Homotopic.trans_refl (edge (h i))))
end SimpleGraph.Walk
end
section
open Set
namespace Geometry.SimplicialComplex
theorem cLB
    {E : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (T : Finset (AffineSubspace ℝ E)) {d : ℕ}
    (hd : ∀ A ∈ T, Module.finrank ℝ A.direction ≤ d)
    (hcover : ∀ x ∈ K.space, ∃ A ∈ T, x ∈ A)
    {a : Finset E} (ha : a ∈ K.faces) : a.card ≤ d + 1 := by
  classical
  have asK : convexHull ℝ (a : Set E) ⊆ ⋃ A : T, (A.val : Set E) := by
    intro x hx
    obtain ⟨A, hAT, hxA⟩ := hcover x (K.convexHull_subset_space ha hx)
    exact mem_iUnion.mpr ⟨⟨A, hAT⟩, hxA⟩
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ha
  have hne : (convexHull ℝ (a : Set E)).Nonempty :=
    ⟨v, subset_convexHull ℝ (a : Set E) hv⟩
  obtain ⟨A, hA⟩ := Convex.f6F
    (convex_convexHull ℝ (a : Set E)) hne (fun A : T => A.val) asK
  have aeu : Set.range ((↑) : a → E) ⊆ A.val := by
    rintro x ⟨w, rfl⟩
    exact hA (subset_convexHull ℝ (a : Set E) w.property)
  have hdir : vectorSpan ℝ (Set.range ((↑) : a → E)) ≤ A.val.direction :=
    vectorSpan_mono ℝ aeu
  have hrank : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : a → E))) ≤ d :=
    (Submodule.finrank_mono hdir).trans (hd A.val A.property)
  have hcard := (K.indep ha).card_le_finrank_succ.trans (Nat.add_le_add_right hrank 1)
  simpa only [Fintype.card_coe] using hcard
end Geometry.SimplicialComplex
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M02.Topology
export Poincare.Topology (qBz)
end PoincareMT.Proofs.M02.Topology
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M02.Topology
export Poincare.Topology (j82)
end PoincareMT.Proofs.M02.Topology
end
section
noncomputable section
open Set
open scoped Topology
namespace PoincareMT.Proofs.M02.Topology
theorem abtC
    {N : Nat} {S : Set (Qh Real (Fin N))}
    (hS : Qk S) (epsilon : Real) (hepsilon : 0 < epsilon) :
    ∃ K : Geometry.SimplicialComplex Real (Qh Real (Fin N)),
      K.faces.Finite ∧ S ⊆ interior K.space ∧
      ∀ x ∈ K.space, Metric.infDist x S < epsilon := by
  classical
  let E := Qh Real (Fin N)
  let h : Real := epsilon / (2 * (N + 1 : Real))
  have hh : 0 < h := by dsimp [h]; positivity
  have aIG : (N + 1 : Real) * h < epsilon := by
    have hL : 0 < (N + 1 : Real) := by positivity
    have heq : (N + 1 : Real) * h = epsilon / 2 := by
      dsimp [h]
      field_simp
    rw [heq]
    linarith
  obtain ⟨R, hR, hbound⟩ := hS.isBounded.exists_pos_norm_le
  obtain ⟨B, hB⟩ := exists_nat_gt (R / h)
  have hB0 : 0 < B := by
    have hpos : (0 : Real) < B := (div_pos hR hh).trans hB
    exact_mod_cast hpos
  have hRB : R < (B : Real) * h := (div_lt_iff₀ hh).mp hB
  obtain ⟨K0, q7, hfinite, oD⟩ := gPk h hh B hB0
  have hball : Metric.ball (0 : E) ((B : Real) * h) ⊆ K0.space := by
    intro x hx
    rw [oD]
    intro i
    have jU : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hxnorm : ‖x‖ < (B : Real) * h := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    rcases abs_le.mp jU with ⟨hlo, hhi⟩
    constructor <;> linarith
  let good : Set (Finset E) := {t | t ∈ K0.faces ∧
    (convexHull Real (t : Set E) ∩ S).Nonempty}
  let selected : Set (Finset E) := {s | s.Nonempty ∧
    ∃ t ∈ good, s ⊆ t}
  have aeG : selected ⊆ K0.faces := by
    rintro s ⟨hs, t, ht, hst⟩
    exact K0.down_closed ht.1 hst hs
  let K : Geometry.SimplicialComplex Real E :=
    { faces := selected
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨hs.1, ?_⟩
        intro t hts ht
        obtain ⟨a, ha, hsa⟩ := hs.2
        exact ⟨ht, a, ha, hts.trans hsa⟩
      indep := fun hs => K0.indep (aeG hs)
      inter_subset_convexHull := fun hs ht =>
        K0.inter_subset_convexHull (aeG hs) (aeG ht) }
  have adX (t : Finset E) (ht : t ∈ good) : t ∈ K.faces :=
    ⟨K0.nonempty_of_mem_faces ht.1, t, ht, Finset.Subset.refl t⟩
  let bad : Set (Finset E) := {t | t ∈ K0.faces ∧
    Disjoint (convexHull Real (t : Set E)) S}
  let A : Set E := ⋃ t ∈ bad, convexHull Real (t : Set E)
  have hbad : bad.Finite := hfinite.subset (fun _ ht => ht.1)
  have hA : IsClosed A := hbad.isClosed_biUnion fun t _ =>
    (t.finite_toSet.isCompact_convexHull Real).isClosed
  let V : Set E := Metric.ball 0 ((B : Real) * h) \ A
  have hV : IsOpen V := Metric.isOpen_ball.inter hA.isOpen_compl
  have hSV : S ⊆ V := by
    intro x hx
    refine ⟨?_, ?_⟩
    · exact Metric.mem_ball.mpr (by
        simpa only [dist_zero_right] using (hbound x hx).trans_lt hRB)
    · intro hxA
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hxA
      exact Set.disjoint_left.mp ht.2 hxt hx
  have hVK : V ⊆ K.space := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp (hball hx.1)
    have abtD : t ∈ good := by
      refine ⟨ht, ?_⟩
      by_contra hn
      have htb : t ∈ bad := ⟨ht, Set.disjoint_left.mpr fun y hy hyS => hn ⟨y, hy, hyS⟩⟩
      exact hx.2 (Set.mem_iUnion₂.mpr ⟨t, htb, hxt⟩)
    exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t, adX t abtD, hxt⟩
  refine ⟨K, hfinite.subset aeG,
    hSV.trans (interior_maximal hVK hV), ?_⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨t, ht, hst⟩ := hs.2
  obtain ⟨y, hyt, hyS⟩ := ht.2
  have hxt : x ∈ convexHull Real (t : Set E) := convexHull_mono hst hxs
  have hdiam : Metric.diam (convexHull Real (t : Set E)) ≤ (N + 1 : Real) * h := by
    have cPq := ht.1
    rw [q7] at cPq
    obtain ⟨abtE, z, pi, _hz, abtF⟩ := cPq
    exact (f4i h hh z pi t abtE abtF).2.2.1
  exact ((Metric.infDist_le_dist_of_mem hyS).trans
    ((Metric.dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull Real).isBounded
      hxt hyt).trans hdiam)).trans_lt aIG
end PoincareMT.Proofs.M02.Topology
end
end
section
open Set Metric
namespace ContinuousMap
variable {E Y : Type*} [Qb E] [Qd ℝ E] [ProperSpace E]
  [Qa Y] [ContractibleSpace Y]
theorem ac1s {s : Set E}
    (hs : IsClosed s) (hc : Convex ℝ s) (hi : (interior s).Nonempty)
    (hb : Bornology.IsBounded s) (f : C(frontier s, Y)) :
    ∃ g : C(s, Y), ∀ x : frontier s, g ⟨x, hs.frontier_subset x.property⟩ = f x := by
  obtain ⟨e, _, ac1t, ac1u⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hb
  have hes : e '' s = closedBall (0 : E) 1 := by
    simpa only [hs.closure_eq] using ac1t
  let a : frontier s ≃ₜ sphere (0 : E) 1 :=
    (e.image (frontier s)).trans (Homeomorph.setCongr ac1u)
  let b : s ≃ₜ closedBall (0 : E) 1 :=
    (e.image s).trans (Homeomorph.setCongr hes)
  obtain ⟨g, hg⟩ := (f.comp ⟨a.symm, a.symm.continuous⟩).kl6
  refine ⟨g.comp ⟨b, b.continuous⟩, ?_⟩
  intro x
  have hcomm : b ⟨x, hs.frontier_subset x.property⟩ =
      ⟨a x, sphere_subset_closedBall (a x).property⟩ := Subtype.ext rfl
  change g (b ⟨x, hs.frontier_subset x.property⟩) = f x
  rw [hcomm, hg]
  exact congrArg f (a.symm_apply_apply x)
end ContinuousMap
end
section
universe w
open Set Topology
namespace Geometry
theorem ac2i
    {U V ι : Type*} [Qb U] [Qd ℝ U]
    [Qb V] [Qd ℝ V] [Finite ι]
    (D : Set U) (C : ι → Set U) (hcompact : ∀ i, Qk (C i))
    (hconvex : ∀ i, Convex ℝ (C i)) (hcover : D = ⋃ i, C i)
    (F : U → V) (A : ι → U →ᴬ[ℝ] V) (hF : ∀ i, EqOn F (A i) (C i)) :
    ∃ S : Set D, S.Finite ∧
      ∀ (E : Type w) [Qa E] [T2Space E]
        (p : E → V), IsLocallyInjective p →
        ∀ (g : C(D, E)), (∀ u, p (g u) = F u) →
        ∀ (T : E ≃ₜ E), (∀ e, p (T e) = p e) → (∀ e, T e ≠ e) →
        (range g ∩ T '' range g).Nonempty →
        ∃ a ∈ S, ∃ b ∈ S, g a = T (g b) ∧ g a ≠ g b := by
  classical
  have hCD (i : ι) : C i ⊆ D := by
    intro x hx
    rw [hcover]
    exact mem_iUnion.mpr ⟨i, hx⟩
  let J := {ij : ι × ι // (A ij.1 '' C ij.1 ∩ A ij.2 '' C ij.2).Nonempty}
  have hchoose (j : J) : ∃ u v : D,
      (u : U) ∈ C j.val.1 ∧ (v : U) ∈ C j.val.2 ∧ A j.val.1 u = A j.val.2 v := by
    obtain ⟨x, ⟨u, hu, hux⟩, v, hv, hvx⟩ := j.property
    exact ⟨⟨u, hCD _ hu⟩, ⟨v, hCD _ hv⟩, hu, hv, hux.trans hvx.symm⟩
  choose nme nmg bE4 using hchoose
  let S : Set D := range nme ∪ range nmg
  refine ⟨S, (finite_range nme).union (finite_range nmg), ?_⟩
  intro E instE idz p hp g hg T hTp bqc nZ
  let gi (i : ι) : C(C i, E) :=
    ⟨fun u => g ⟨u, hCD i u.property⟩,
      g.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have xg (i : ι) : ∃ k : C(A i '' C i, E),
      (∀ v, p (k v) = (v : V)) ∧
      (∀ u : C i, k ⟨A i u, ⟨u, u.property, rfl⟩⟩ = gi i u) ∧ range k = range (gi i) :=
    hp.ac1w (hcompact i) (hconvex i) (A i) (gi i)
      (fun u => (hg ⟨u, hCD i u.property⟩).trans (hF i u.property))
  choose k hk using xg
  have gq5 (i : ι) (u : D) (hu : (u : U) ∈ C i) :
      k i ⟨A i u, ⟨u, hu, rfl⟩⟩ = g u := (hk i).2.1 ⟨u, hu⟩
  obtain ⟨z, ⟨x, hxz⟩, y, ⟨y0, hy0⟩, hyz⟩ := nZ
  have hxy : g x = T (g y0) := hxz.trans (hyz.symm.trans (congrArg T hy0).symm)
  have hxD : (x : U) ∈ ⋃ i, C i := hcover.subset x.property
  have hyD : (y0 : U) ∈ ⋃ i, C i := hcover.subset y0.property
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hxD
  obtain ⟨j, hyj⟩ := mem_iUnion.mp hyD
  let xi : A i '' C i := ⟨A i x, ⟨x, hxi, rfl⟩⟩
  let yj : A j '' C j := ⟨A j y0, ⟨y0, hyj, rfl⟩⟩
  have hkxi : k i xi = g x := gq5 i x hxi
  have hkyj : k j yj = g y0 := gq5 j y0 hyj
  let Tkj : C(A j '' C j, E) :=
    ⟨fun v => T (k j v), T.continuous.comp (k j).continuous⟩
  have kst : (range (k i) ∩ range Tkj).Nonempty :=
    ⟨g x, ⟨xi, hkxi⟩, ⟨yj, (congrArg T hkyj).trans hxy.symm⟩⟩
  obtain ⟨hagree, hrange⟩ := hp.ac1r
    (Convex.affine_image (A i).toAffineMap (hconvex i))
    (Convex.affine_image (A j).toAffineMap (hconvex j))
    (k i) Tkj (hk i).1 (fun v => (hTp (k j v)).trans ((hk j).1 v)) kst
  obtain ⟨e, he⟩ := kst
  rw [hrange] at he
  obtain ⟨common, _⟩ := he
  let pair : J := ⟨(i, j), ⟨common, common.property⟩⟩
  let a : D := nme pair
  let b : D := nmg pair
  have ha : (a : U) ∈ C i := (bE4 pair).1
  have hb : (b : U) ∈ C j := (bE4 pair).2.1
  have rNd : A i a = A j b := (bE4 pair).2.2
  let av : A i '' C i := ⟨A i a, ⟨a, ha, rfl⟩⟩
  let bv : A j '' C j := ⟨A j b, ⟨b, hb, rfl⟩⟩
  have nmh : A i a ∈ A j '' C j := ⟨b, hb, rNd.symm⟩
  let c : (A i '' C i ∩ A j '' C j : Set V) := ⟨A i a, av.property, nmh⟩
  have agh := hagree c
  change k i av = T (k j ⟨A i a, nmh⟩) at agh
  have heqv : (⟨A i a, nmh⟩ : A j '' C j) = bv := Subtype.ext rNd
  rw [heqv] at agh
  have hab : g a = T (g b) := (gq5 i a ha).symm.trans
    (agh.trans (congrArg T (gq5 j b hb)))
  refine ⟨a, Or.inl ⟨pair, rfl⟩, b, Or.inr ⟨pair, rfl⟩, hab, ?_⟩
  exact fun heq => bqc (g b) (hab.symm.trans heq)
end Geometry
end
section
open Set
namespace Polygon
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] {n : ℕ}
def aUZ (P : Polygon E n) (f : E →ᵃ[ℝ] F) : Polygon F n := ⟨f ∘ P⟩
theorem i4K (P : Polygon E n) (f : E →ᵃ[ℝ] F) (i : Fin n) :
    (P.aUZ f).edgeSet ℝ i = f '' P.edgeSet ℝ i :=
  (affineSegment_image f _ _).symm
theorem kvx (P : Polygon E n) (f : E →ᵃ[ℝ] F) (i : Fin n) :
    ((P.aUZ f).aq4 i : Set F) = f '' (P.aq4 i : Set E) := by
  classical
  simp [aq4, aUZ, Function.comp_def, image_pair]
theorem bYD (P : Polygon E n) (f : E →ᵃ[ℝ] F) :
    (P.aUZ f).boundary ℝ = f '' P.boundary ℝ := by
  simp only [boundary, i4K, image_iUnion]
theorem dXC (P : Polygon E n) (hP : P.vH)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) :
    (P.aUZ f).vH := by
  intro i j
  rw [P.i4K, P.i4K, ← image_inter hf,
    P.kvx, P.kvx, ← image_inter hf,
    ← f.image_convexHull]
  exact image_mono (hP i j)
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem aqi.c4S {K L : SimplicialComplex ℝ E}
    (hLK : L.aqi K) : K.vertices ⊆ L.vertices := by
  classical
  intro p hp
  obtain ⟨s, hs, hps⟩ := mem_space_iff.mp
    (hLK.aaN.symm.subset (K.vertices_subset_space hp))
  obtain ⟨t, ht, hst⟩ := hLK.bDU s hs
  have hpt : p ∈ t := (K.vertex_mem_convexHull_iff hp ht).mp (hst hps)
  have hext : IsExtreme ℝ (convexHull ℝ (t : Set E)) ({p} : Set E) := by
    simpa only [Finset.coe_singleton, convexHull_singleton] using
      (K.indep ht).kfk (Finset.singleton_subset_iff.mpr hpt)
  have ac3w : p ∈ (convexHull ℝ (s : Set E)).extremePoints ℝ :=
    (hext.mono hst (singleton_subset_iff.mpr hps)).mem_extremePoints
  have hpsv : p ∈ s := extremePoints_convexHull_subset ac3w
  exact L.down_closed hs (Finset.singleton_subset_iff.mpr hpsv)
    (Finset.singleton_nonempty p)
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n m : ℕ}
def bNB (P : Polygon E n) (t : Fin (m + 2) → ℝ) : Polygon E (n * (m + 1)) :=
  ⟨fun k => let ij := finProdFinEquiv.symm k
    AffineMap.lineMap (P ij.1) (P (finRotate n ij.1)) (t ij.2.castSucc)⟩
theorem duC (P : Polygon E n) (t : Fin (m + 2) → ℝ)
    (i : Fin n) (j : Fin (m + 1)) :
    P.bNB t (finProdFinEquiv (i, j)) =
      AffineMap.lineMap (P i) (P (finRotate n i)) (t j.castSucc) := by
  exact congrArg (fun ij : Fin n × Fin (m + 1) =>
    AffineMap.lineMap (P ij.1) (P (finRotate n ij.1)) (t ij.2.castSucc))
      (finProdFinEquiv.symm_apply_apply (i, j))
theorem iUs (P : Polygon E n) (t : Fin (m + 2) → ℝ)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 1)) = 1)
    (i : Fin n) (j : Fin (m + 1)) :
    P.bNB t (finRotate (n * (m + 1)) (finProdFinEquiv (i, j))) =
      AffineMap.lineMap (P i) (P (finRotate n i)) (t j.succ) := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [rK6, duC]
    change AffineMap.lineMap _ _ (t 0) = AffineMap.lineMap _ _ (t (Fin.last (m + 1)))
    rw [ht0, ht1, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  · rw [rK5, duC]
    rfl
theorem gfw (P : Polygon E n) (t : Fin (m + 2) → ℝ)
    (ht : StrictMono t) (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 1)) = 1)
    (i : Fin n) (j : Fin (m + 1)) :
    (P.bNB t).edgeSet ℝ (finProdFinEquiv (i, j)) =
      AffineMap.lineMap (P i) (P (finRotate n i)) '' Icc (t j.castSucc) (t j.succ) := by
  rw [edgeSet, duC, iUs P t ht0 ht1]
  rw [← affineSegment_image, affineSegment_eq_segment, segment_eq_Icc (ht Fin.castSucc_lt_succ).le]
theorem gVj (P : Polygon E n) (t : Fin (m + 2) → ℝ)
    (ht : StrictMono t) (ht0 : t 0 = 0) (ht1 : t (Fin.last (m + 1)) = 1) :
    (P.bNB t).boundary ℝ = P.boundary ℝ := by
  have hmem (j : Fin (m + 2)) : t j ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [← ht0]
      exact ht.monotone (Fin.zero_le _)
    · rw [← ht1]
      exact ht.monotone (Fin.le_last _)
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [P.gfw t ht ht0 ht1] at hk
    obtain ⟨r, hr, rfl⟩ := hk
    exact mem_iUnion.mpr ⟨i, r, ⟨(hmem _).1.trans hr.1, hr.2.trans (hmem _).2⟩, rfl⟩
  · intro hx
    obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.mp hx
    have hr' : r ∈ Icc (t 0) (t (Fin.last (m + 1))) := by rwa [ht0, ht1]
    obtain ⟨j, hj⟩ := ht.monotone.bpv hr'
    apply mem_iUnion.mpr
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    rw [P.gfw t ht ht0 ht1]
    exact ⟨r, hj, rfl⟩
end Polygon
end
section
open Set
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qa F]
theorem acNh
    {B T : Set E} {upper : E → ℝ}
    (C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    {x : E} (hx : x ∈ B) (hpos : 0 < upper x)
    (H : E → F) (hH : Qf H) {Q : Set F}
    (kH : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).1 = x → 0 < (p : E × ℝ).2 → H (C p) ∈ Q) :
    H x ∈ closure Q := by
  let I := Icc (0 : ℝ) (upper x)
  let V : Set I := {z | 0 < (z : ℝ)}
  let z₀ : I := ⟨0, le_rfl, hpos.le⟩
  let P : I → {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} :=
    fun z => ⟨(x, z), hx, z.property⟩
  let f : I → F := fun z => H (C (P z))
  have hP : Qf P :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hf : Qf f :=
    hH.comp (continuous_subtype_val.comp (C.continuous.comp hP))
  have hV : (Subtype.val : I → ℝ) '' V = Ioc 0 (upper x) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.property.2⟩
    · intro hz
      exact ⟨⟨z, hz.1.le, hz.2⟩, hz.1, rfl⟩
  have hz₀ : z₀ ∈ closure V := by
    rw [closure_subtype, hV, closure_Ioc hpos.ne]
    exact ⟨le_rfl, hpos.le⟩
  have hmap : MapsTo f V Q := fun z hz => kH (P z) rfl hz
  have hzero : f z₀ = H x := congrArg H (acR (P z₀) rfl)
  rw [← hzero]
  exact hf.continuousWithinAt.mem_closure hz₀ hmap
end Homeomorph
end
section
open Set
open scoped BigOperators
namespace Module.Basis
variable {ι E : Type*}
  [Qb E] [Qd ℝ E]
def eEY (b : Basis ι ℝ E) (s : Set ι) : ConvexCone ℝ E where
  carrier := {x | (∀ i, 0 ≤ b.repr x i) ∧ ∀ i ∉ s, b.repr x i = 0}
  smul_mem' := by
    intro c hc x hx
    constructor
    · intro i
      simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using mul_nonneg hc.le (hx.1 i)
    · intro i hi
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hx.2 i hi, mul_zero]
  add_mem' := by
    intro x hx y hy
    constructor
    · intro i
      simpa only [map_add, Finsupp.add_apply] using add_nonneg (hx.1 i) (hy.1 i)
    · intro i hi
      simp only [map_add, Finsupp.add_apply, hx.2 i hi, hy.2 i hi, add_zero]
variable [Finite ι]
theorem i3S (b : Basis ι ℝ E) (s : Set ι) :
    b.eEY s = ConvexCone.hull ℝ (insert 0 (b '' s)) := by
  classical
  let := Fintype.ofFinite ι
  apply le_antisymm
  · intro x hx
    let C := ConvexCone.hull ℝ (insert (0 : E) (b '' s))
    have hzero : (0 : E) ∈ C := ConvexCone.subset_hull (mem_insert _ _)
    have hterm : ∀ i : ι, b.repr x i • b i ∈ C := by
      intro i
      by_cases hi : i ∈ s
      · rcases (hx.1 i).eq_or_lt with hc | hc
        · rw [← hc, zero_smul]
          exact hzero
        · exact C.smul_mem hc (ConvexCone.subset_hull (mem_insert_of_mem _ ⟨i, hi, rfl⟩))
      · rw [hx.2 i hi, zero_smul]
        exact hzero
    rw [← b.sum_repr x]
    exact Finset.sum_induction _ (fun y => y ∈ C) (fun _ _ hx hy => C.add_mem hx hy)
      hzero (fun i _ => hterm i)
  · apply ConvexCone.hull_min
    rintro x (rfl | hx)
    · constructor <;> simp
    · obtain ⟨i, hi, rfl⟩ := hx
      constructor
      · intro j
        simp only [repr_self_apply]
        split_ifs <;> norm_num
      · intro j hj
        have hij : i ≠ j := fun he => hj (he ▸ hi)
        simp only [repr_self_apply, if_neg hij]
theorem rHI (b : Basis ι ℝ E)
    {s : Set ι} {x : E} (hx : x ∈ b.eEY s) :
    ∃ r : ℝ, 0 < r ∧ ∃ y ∈ convexHull ℝ (insert 0 (b '' s)), r • y = x := by
  rw [b.i3S, ← ConvexCone.e5N] at hx
  exact (ConvexCone.mem_hull_of_convex (convex_convexHull ℝ _)).mp hx
end Module.Basis
end
section
open Geometry
namespace Submodule
variable {E : Type*} [Qb E] [Qm ℝ E]
  [FiniteDimensional ℝ E]
abbrev d0V (U : Submodule ℝ E) :=
  {K : aLx E // IsCompl U K.subspace}
abbrev e5Z (U : Submodule ℝ E) :=
  {Q : E →L[ℝ] U // ∀ u : U, Q u = u}
noncomputable def dKF (U : Submodule ℝ E) (K : U.d0V) :
    U.e5Z :=
  ⟨(U.projectionOnto K.val.subspace K.property).toContinuousLinearMap,
    fun u => projectionOnto_apply_left K.property u⟩
theorem kvR (U : Submodule ℝ E) (K : U.d0V) :
    (U.dKF K).val.ker = K.val.subspace :=
  ker_projectionOnto K.property
def kvS (U : Submodule ℝ E) (Q : U.e5Z) : U.d0V :=
  ⟨⟨Q.val.ker⟩, LinearMap.isCompl_of_proj Q.property⟩
theorem acZ4 (U : Submodule ℝ E)
    (K : U.d0V) : U.kvS (U.dKF K) = K := by
  apply Subtype.ext
  apply aLx.ext
  exact U.kvR K
theorem acZ5 (U : Submodule ℝ E)
    (Q : U.e5Z) : U.dKF (U.kvS Q) = Q := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun L : E →ₗ[ℝ] U => L x)
    (Q.val.toLinearMap.projectionOnto_of_proj Q.property)
theorem acZ6 (U : Submodule ℝ E) : Qf U.kvS := by
  apply Continuous.subtype_mk
  change Qf (fun Q : U.e5Z => (⟨Q.val.ker⟩ : aLx E))
  apply aLx.niC.mpr
  change Qf (fun Q : U.e5Z => Q.val.ker.starProjection)
  have he : (fun Q : U.e5Z => Q.val.ker.starProjection) =
      (fun Q => Q.val.g0d) :=
    funext (fun Q => Q.val.njG (fun u => ⟨u, Q.property u⟩))
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro Q
  exact (Q.val.rH0 (fun u => ⟨u, Q.property u⟩)).comp
    (f := fun R : U.e5Z => R.val) continuous_subtype_val.continuousAt
theorem acZ7 (U : Submodule ℝ E)
    (K : U.d0V) :
    (U.dKF K).val =
      ContinuousLinearMap.eEZ U.subtypeL K.val.subspace.starProjection := by
  have he := (U.dKF K).val.rHu U.subtypeL
    (U.dKF K).property
  simpa only [U.kvR K] using he.symm
theorem acZ8 (U : Submodule ℝ E) :
    Qf U.dKF := by
  apply Continuous.subtype_mk
  change Qf (fun K : U.d0V => (U.dKF K).val)
  have he : (fun K : U.d0V => (U.dKF K).val) =
      (fun K => ContinuousLinearMap.eEZ U.subtypeL
        K.val.subspace.starProjection) :=
    funext (U.acZ7)
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro K
  have hinj : Function.Injective (ContinuousLinearMap.cdF U.subtypeL
      K.val.subspace.starProjection) := by
    have h := (U.dKF K).val.njH
      U.subtypeL (U.dKF K).property
    simpa only [U.kvR K] using h
  exact (ContinuousLinearMap.acMv U.subtypeL _ hinj).comp
    (f := fun K : U.d0V => K.val.subspace.starProjection)
    ((aLx.rHU E).comp continuous_subtype_val).continuousAt
noncomputable def acZ9 (U : Submodule ℝ E) :
    U.d0V ≃ₜ U.e5Z where
  toFun := U.dKF
  invFun := U.kvS
  left_inv := U.acZ4
  right_inv := U.acZ5
  continuous_toFun := U.acZ8
  continuous_invFun := U.acZ6
end Submodule
end
section
open Set Metric
namespace Geometry
variable (ι κ : Type*) [Fintype ι]
noncomputable def bgs :
    ap1 (Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)) ≃ₜ
      (closedBall (0 : ι → ℝ) 1 × (κ → ℝ)) where
  toFun x := (⟨fun i => x.1 (Sum.inl i), by
    rw [mem_closedBall_zero_iff]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    exact x.2 _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩,
    fun j => x.1 (Sum.inr j))
  invFun y := ⟨Sum.elim y.1.1 y.2, by
    rintro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact (norm_le_pi_norm y.1.1 j).trans (mem_closedBall_zero_iff.mp y.1.2)⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i <;> rfl
  right_inv y := rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_pi fun i => (continuous_apply (Sum.inl i)).comp continuous_subtype_val
    · exact continuous_pi fun j => (continuous_apply (Sum.inr j)).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    | inr j => exact (continuous_apply j).comp continuous_snd
theorem abSL
    (x : ap1 (Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)))
    (hx : (x : (ι ⊕ κ) → ℝ) ∈
      frontier (ap1 (Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)))) :
    ‖((bgs ι κ x).1 : ι → ℝ)‖ = 1 := by
  have hle := mem_closedBall_zero_iff.mp (bgs ι κ x).1.2
  apply le_antisymm hle
  by_contra h
  have hlt : ‖fun i => x.1 (Sum.inl i)‖ < 1 := lt_of_not_ge h
  let U : Set ((ι ⊕ κ) → ℝ) := {y | ‖fun i : ι => y (Sum.inl i)‖ < 1}
  have hU : IsOpen U := isOpen_lt
    (continuous_pi fun i => continuous_apply (Sum.inl i)).norm continuous_const
  have hsub : U ⊆ ap1
      (Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)) := by
    intro y hy i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact (norm_le_pi_norm (fun i : ι => y (Sum.inl i)) j).trans hy.le
  exact hx.2 (mem_interior.mpr ⟨U, hsub, hU, hlt⟩)
variable [Fintype κ]
theorem abSM
    (G : (closedBall (0 : ι → ℝ) 1 × (κ → ℝ)) ≃ₜ
      (closedBall (0 : ι → ℝ) 1 × (κ → ℝ))) {C : ℝ}
    (hC : ∀ a v, ‖(G (a, v)).2 - v‖ ≤ C)
    (x : ap1 (Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ))) :
    ‖((bgs ι κ).symm (G (bgs ι κ x)) :
      (ι ⊕ κ) → ℝ) - x‖ ≤ max 2 C := by
  apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (by norm_num))).mpr
  intro i
  rcases i with i | j
  · have ha := mem_closedBall_zero_iff.mp (G (bgs ι κ x)).1.2
    have hb := mem_closedBall_zero_iff.mp (bgs ι κ x).1.2
    apply (norm_sub_le _ _).trans
    exact (add_le_add ((norm_le_pi_norm _ i).trans ha)
      ((norm_le_pi_norm _ i).trans hb)).trans (by norm_num)
  · exact ((norm_le_pi_norm _ j).trans
      (hC (bgs ι κ x).1 (bgs ι κ x).2)).trans
      (le_max_right _ _)
end Geometry
end
section
open Set unitInterval
namespace IsCoveringMap
variable {E X : Type*} [Qa E] [Qa X]
  {p : E → X} (hp : Qs p)
include hp
theorem rcD {A : Set X} {f : C(X, X)}
    (H : (ContinuousMap.id X).HomotopyRel f A) (hf : ∀ x, f x ∈ A) :
    ∃ (g : C(E, E)) (L : (ContinuousMap.id E).HomotopyRel g (p ⁻¹' A)),
      (∀ (t : I) (e : E), p (L (t, e)) = H (t, p e)) ∧
      range g = p ⁻¹' A := by
  let T := hp.cXl H.toHomotopy
  let g : C(E, E) :=
    ⟨fun e => T (1, e), T.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let L : (ContinuousMap.id E).HomotopyRel g (p ⁻¹' A) :=
    { toContinuousMap := T
      map_zero_left := hp.gfJ H.toHomotopy
      map_one_left := fun _ => rfl
      prop' := fun t e he =>
        hp.kv6 H.toHomotopy (fun s => H.eq_fst s he) t }
  refine ⟨g, L, hp.e52 H.toHomotopy, ?_⟩
  ext e
  constructor
  · rintro ⟨z, rfl⟩
    change p (T (1, z)) ∈ A
    rw [hp.e52 H.toHomotopy, H.toHomotopy.apply_one]
    exact hf (p z)
  · intro he
    exact ⟨e, hp.kv6 H.toHomotopy (fun s => H.eq_fst s he) 1⟩
theorem rcC [ConnectedSpace E]
    {A : Set X} {f : C(X, X)}
    (H : (ContinuousMap.id X).HomotopyRel f A) (hf : ∀ x, f x ∈ A) :
    IsConnected (p ⁻¹' A) := by
  obtain ⟨g, _, _, hg⟩ := hp.rcD H hf
  rw [← hg]
  exact isConnected_range g.continuous
end IsCoveringMap
end
section
open Set
variable {E A : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qa A] [CompactSpace A] [T2Space A]
theorem IsZLattice.abSK
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (g : (A × (E ⧸ L.toAddSubgroup)) ≃ₜ (A × (E ⧸ L.toAddSubgroup)))
    (S : Set A)
    (H : (ContinuousMap.id (A × (E ⧸ L.toAddSubgroup))).HomotopyRel
      ⟨g, g.continuous⟩ (S ×ˢ univ)) :
    ∃ G : (A × E) ≃ₜ (A × E),
      (∀ y, ((G y).1, QuotientAddGroup.mk (G y).2) =
        g (y.1, QuotientAddGroup.mk y.2)) ∧
      (∀ y, y.1 ∈ S → G y = y) ∧
      (∀ a x z, z ∈ L → G (a, x + z) = ((G (a, x)).1, (G (a, x)).2 + z)) ∧
      ∃ C > 0, ∀ a x, ‖(G (a, x)).2 - x‖ ≤ C := by
  let q : E → E ⧸ L.toAddSubgroup := QuotientAddGroup.mk
  have hq : Qs q :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm DiscreteTopology.isDiscrete).isCoveringMap
  let p : A × E → A × (E ⧸ L.toAddSubgroup) := Prod.map id q
  have hp : Qs p := hq.id_prod
  obtain ⟨G, hGp, a7m, ac5p, _⟩ := hp.ac5j g (S ×ˢ univ) H
  have rOn (a : A) (x z : E) (hz : z ∈ L) :
      G (a, x + z) = ((G (a, x)).1, (G (a, x)).2 + z) := by
    let d : C(A × E, A × E) :=
      ⟨fun y => (y.1, y.2 + z), continuous_fst.prodMk (continuous_snd.add continuous_const)⟩
    refine ac5p d ?_ (a, x)
    funext y
    change (y.1, q (y.2 + z)) = (y.1, q y.2)
    refine Prod.ext rfl ?_
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (by
      simpa only [add_sub_cancel_left, Submodule.mem_toAddSubgroup] using hz)
  refine ⟨G, hGp, fun y hy => a7m y ⟨hy, mem_univ _⟩, rOn, ?_⟩
  exact IsZLattice.acPa L (fun y => (G y).2)
    G.continuous.snd (fun a x z hz => congrArg Prod.snd (rOn a x z hz))
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem rKm (A : E →ᵃ[ℝ] ℝ) (e : Finset E) :
    (-A).aJR e ↔ A.aJR e := by
  constructor
  · rintro ⟨u, v, hu, hv, he⟩
    refine ⟨v, u, ?_, ?_, he.trans (Set.pair_comm _ _)⟩
    · exact neg_pos.mp hv
    · exact neg_neg_iff_pos.mp hu
  · rintro ⟨u, v, hu, hv, he⟩
    exact ⟨v, u, neg_neg_of_pos hv, neg_pos.mpr hu, he.trans (Set.pair_comm _ _)⟩
theorem gfd (A : E →ᵃ[ℝ] ℝ) {e : Finset E}
    (he : A.aJR e) {u v : E} (hu : A u < 0) (hv : 0 < A v)
    (heq : (e : Set E) = {u, v}) : A.bum e he = A.aHA u v := by
  have hp := A.dix e he
  apply A.eBm (ne_of_lt (hu.trans hv))
  · apply convexHull_subset_affineSpan
    rw [← heq]
    exact hp.1
  · exact hp.2
theorem rKn (A : E →ᵃ[ℝ] ℝ) {e : Finset E}
    (he : A.aJR e) (hne : (-A).aJR e) :
    (-A).bum e hne = A.bum e he := by
  apply (aJR.existsUnique A he).unique
  · have hp := (-A).dix e hne
    exact ⟨hp.1, neg_eq_zero.mp hp.2⟩
  · exact A.dix e he
variable [Qq E]
theorem dtw (A : E →ᵃ[ℝ] ℝ) (e : Finset E)
    (hreg : ∀ u ∈ e, A u ≠ 0) :
    A.aJR e ↔ e.cwz (fun u => decide (0 < A u)) := by
  classical
  constructor
  · rintro ⟨u, v, hu, hv, he⟩
    refine ⟨u, v, by simp [not_lt.mpr hu.le, hv], ?_⟩
    exact Finset.coe_injective (by simpa only [Finset.coe_pair] using he)
  · rintro ⟨u, v, dmY, rfl⟩
    have hu0 := hreg u (Finset.mem_insert_self _ _)
    have hv0 := hreg v (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    by_cases hu : 0 < A u <;> by_cases hv : 0 < A v
    · exact (dmY (by simp [hu, hv])).elim
    · refine ⟨v, u, lt_of_le_of_ne (le_of_not_gt hv) hv0, hu, ?_⟩
      simpa only [Finset.coe_pair] using Set.pair_comm u v
    · exact ⟨u, v, lt_of_le_of_ne (le_of_not_gt hu) hu0, hv, Finset.coe_pair⟩
    · exact (dmY (by simp [hu, hv])).elim
end AffineMap
end
section
open Set Filter bbn
open scoped Topology BigOperators
namespace Polygon
variable {n : ℕ}
def cjG (P : Polygon (ℝ × ℝ) n) : Prop :=
  ∀ i, (P i).1 ≠ (P (finRotate n i)).1
noncomputable def aV3 (P : Polygon (ℝ × ℝ) n) (q : ℝ × ℝ) : ℤ :=
  ∑ i, b8l (P i) (P (finRotate n i)) q
private theorem rNX {I : Type*} [Fintype I] (r : Equiv.Perm I)
    (H C : I → ℤ) :
    (∑ i, (H i - H (r i)) * C i) = ∑ i, H i * (C i - C (r.symm i)) := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    Equiv.sum_comp r (fun i => H i * C (r.symm i))
theorem ac4B (P : Polygon (ℝ × ℝ) n)
    (hP : P.cjG) {q : ℝ × ℝ} (hq : q ∉ P.boundary ℝ) :
    ∀ᶠ z in 𝓝 q, P.aV3 z = P.aV3 q := by
  let r := finRotate n
  let H (i : Fin n) (z : ℝ × ℝ) := b8k (P i).1 z
  let C (i : Fin n) := ekw (P i) (P (r i)) q
  have alO (i : Fin n) : ∀ᶠ z in 𝓝 q,
      b8l (P i) (P (r i)) z = (H i z - H (r i) z) * C i := by
    apply rNV (hP i)
    intro h
    apply hq
    exact mem_iUnion.mpr ⟨i, by simpa only [edgeSet, affineSegment_eq_segment] using h⟩
  have aeu (i : Fin n) : ∀ᶠ z in 𝓝 q,
      H i z * (C i - C (r.symm i)) = H i q * (C i - C (r.symm i)) := by
    by_cases hi : q.1 = (P i).1
    · have aeH : (P (r.symm i)).1 ≠ (P i).1 := by
        simpa only [r, Equiv.apply_symm_apply] using hP (r.symm i)
      have hc : C i = C (r.symm i) := by
        simp only [C, ekw, Equiv.apply_symm_apply, hi, rF8,
          rF9 aeH]
      exact Eventually.of_forall fun z => by rw [hc, sub_self, mul_zero, mul_zero]
    · filter_upwards [ac4w hi] with z hz
      rw [show H i z = H i q from hz]
  filter_upwards [Filter.eventually_all.mpr alO,
    Filter.eventually_all.mpr aeu] with z hz hv
  calc
    P.aV3 z = ∑ i, (H i z - H (r i) z) * C i :=
      Finset.sum_congr rfl fun i _ => hz i
    _ = ∑ i, H i z * (C i - C (r.symm i)) := rNX r _ C
    _ = ∑ i, H i q * (C i - C (r.symm i)) := Finset.sum_congr rfl fun i _ => hv i
    _ = P.aV3 q := (rNX r _ C).symm
theorem rKI (P : Polygon (ℝ × ℝ) n)
    (hP : P.cjG) :
    IsLocallyConstant (fun q : ↥((P.boundary ℝ)ᶜ) => P.aV3 q.val) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro q
  exact continuous_subtype_val.continuousAt.eventually
    (P.ac4B hP q.property)
end Polygon
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem aJR.ne_zero {A : E →ᵃ[ℝ] ℝ} {e : Finset E}
    (he : A.aJR e) {v : E} (hv : v ∈ e) : A v ≠ 0 := by
  obtain ⟨u, w, hu, hw, heq⟩ := he
  have hv' : v ∈ ({u, w} : Set E) := heq ▸ hv
  rcases hv' with rfl | rfl
  · exact hu.ne
  · exact hw.ne'
end AffineMap
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem rLo (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {e f : Finset E}
    (he : e ∈ K.faces) (hf : f ∈ K.faces) (hAe : A.aJR e)
    (kvG : f.card = 2) {x : E}
    (hxe : x ∈ convexHull ℝ (e : Set E))
    (hxf : x ∈ convexHull ℝ (f : Set E)) (hAx : A x = 0) : e = f := by
  classical
  have bgi := AffineMap.aJR.card A hAe
  by_contra hne
  have hx : x ∈ convexHull ℝ ((e ∩ f : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull he hf]
    exact ⟨hxe, hxf⟩
  have gfv : e ∩ f ≠ e := by
    intro hi
    exact hne (Finset.eq_of_subset_of_card_le
      (hi ▸ Finset.inter_subset_right) (by omega))
  have hlt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, gfv⟩)
  have hpos := (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hx⟩)).card_pos
  have hcard : (e ∩ f).card = 1 := by omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  have hve : v ∈ e := Finset.inter_subset_left (by rw [hv]; exact Finset.mem_singleton_self v)
  rw [hv, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx
  exact hAe.ne_zero hve (hx ▸ hAx)
theorem ac4n (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) :
    Function.Injective (fun e : {e : Finset E | e ∈ K.faces ∧ A.aJR e} =>
      A.bum e.val e.property.2) := by
  intro e f hef
  change A.bum e.val e.property.2 = A.bum f.val f.property.2 at hef
  apply Subtype.ext
  have he := A.dix e.val e.property.2
  have hf := A.dix f.val f.property.2
  exact K.rLo A e.property.1 f.property.1 e.property.2
    (AffineMap.aJR.card A f.property.2) he.1 (by rw [hef]; exact hf.1) he.2
theorem i4D (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    {e : Finset E} (he : e ∈ K.faces) (hAe : A.aJR e)
    {q : E} (hq : q ∈ K.vertices) : A.bum e hAe ≠ q := by
  intro hpq
  have hp := A.dix e hAe
  rw [hpq] at hp
  exact hAe.ne_zero ((K.vertex_mem_convexHull_iff hq he).mp hp.1) hp.2
end Geometry.SimplicialComplex
end
section
open Set
namespace NormedSpace
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem acKu (L : E →ₗ[ℝ] ℝ) {x : E}
    (hx : 1 ≤ L x) (he : ‖x‖ = L x) :
    aU7 x = (2 : ℝ) • L.bNP x := by
  rw [gZ8 (he ▸ hx), he,
    LinearMap.bNP, smul_smul, div_eq_mul_inv]
theorem rhy (s : Finset E)
    (hind : Qn ℝ ((↑) : s → E))
    (aus : (∀ x ∈ convexHull ℝ (s : Set E), ‖x‖ ≤ 1) ∨
      ∃ L : E →ₗ[ℝ] ℝ, ∀ x ∈ convexHull ℝ (s : Set E), 1 ≤ L x ∧ ‖x‖ = L x) :
    Qn ℝ ((↑) : ↥(aU7 '' (s : Set E)) → E) ∧
      aU7 '' convexHull ℝ (s : Set E) =
        convexHull ℝ (aU7 '' (s : Set E)) := by
  classical
  rcases aus with lP | ⟨L, hL⟩
  · have hc : EqOn (aU7 : E → E) id (convexHull ℝ (s : Set E)) :=
      fun x hx => fwH (lP x hx)
    have am4 := hc.mono (subset_convexHull ℝ (s : Set E))
    have hi : aU7 '' (s : Set E) = (s : Set E) :=
      am4.image_eq.trans (image_id _)
    rw [hi]
    exact ⟨hind, hc.image_eq.trans (image_id _)⟩
  · let a : E →ᵃ[ℝ] E := (2 : ℝ) • AffineMap.id ℝ E
    have ha : Function.Injective a := smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0)
    have hd (x : E) (hx : x ∈ (s : Set E)) : 0 < 1 + L x := by
      have h := (hL x (subset_convexHull ℝ _ hx)).1
      linarith
    have hc : EqOn aU7 (a ∘ L.bNP)
        (convexHull ℝ (s : Set E)) := by
      intro x hx
      exact acKu L (hL x hx).1 (hL x hx).2
    have am4 := hc.mono (subset_convexHull ℝ (s : Set E))
    constructor
    · have h := (L.acKv hind
          (fun i : s => (hd i i.property).ne')).map' a ha
      have he : a ∘ (L.bNP ∘ ((↑) : s → E)) =
          aU7 ∘ ((↑) : s → E) := by
        funext v
        exact (am4 v.property).symm
      rw [he] at h
      have hr : range (aU7 ∘ ((↑) : s → E)) =
          aU7 '' (s : Set E) := by ext y; simp
      have h' := h.range
      change Qn ℝ ((↑) : range (aU7 ∘ ((↑) : s → E)) → E) at h'
      rwa [hr] at h'
    · calc
        aU7 '' convexHull ℝ (s : Set E) =
            (a ∘ L.bNP) '' convexHull ℝ (s : Set E) := hc.image_eq
        _ = a '' (L.bNP '' convexHull ℝ (s : Set E)) := by
          rw [image_image]
          rfl
        _ = a '' convexHull ℝ (L.bNP '' (s : Set E)) := by
          rw [L.acKw hd]
        _ = convexHull ℝ (a '' (L.bNP '' (s : Set E))) := a.image_convexHull _
        _ = convexHull ℝ (aU7 '' (s : Set E)) := by
          rw [image_image]
          exact congrArg (convexHull ℝ) am4.image_eq.symm
end NormedSpace
end
section
open Set Metric
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qd ℝ E]
  {K : SimplicialComplex ℝ E} {p : E → E}
theorem n9.abRT (hp : K.n9 p)
    (agu : EqOn p NormedSpace.aU7 K.vertices)
    {D : ℝ} (aIG : ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ D)
    {x : E} (hx : x ∈ K.space) :
    ‖p x - NormedSpace.aU7 x‖ ≤
      2 * D * (2 - ‖NormedSpace.aU7 x‖) := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  apply hp.rGh hs hxs
  intro v hv
  have hvK : v ∈ K.vertices := by
    rw [vertices_eq]
    exact mem_biUnion hs hv
  rw [agu hvK, norm_sub_rev]
  have hdist : ‖x - v‖ ≤ D := by
    rw [← dist_eq_norm]
    exact (dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded
      hxs (subset_convexHull ℝ _ hv)).trans (aIG s hs)
  exact (NormedSpace.rGi x v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (by norm_num))
      (sub_pos.mpr (NormedSpace.rGj x)).le)
end Geometry.SimplicialComplex
end
section
open Set Metric Topology
open PoincareMT.Proofs.M02.Topology
namespace Geometry.SimplicialComplex
variable {N : ℕ}
def nkn (h : ℝ) : Set (Finset (Qh ℝ (Fin N))) :=
  {s | s.Nonempty ∧ ∃ (z : Fin N → ℤ) (p : Equiv.Perm (Fin N)),
    s ⊆ bhV h z p}
theorem rGg (h : ℝ) (hh : 0 < h) :
    ∃ K : SimplicialComplex ℝ (Qh ℝ (Fin N)),
      K.faces = nkn h ∧ K.space = univ ∧
      LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set (Qh ℝ (Fin N)))) := by
  classical
  let E := Qh ℝ (Fin N)
  choose K q7 _ oD using fun n : ℕ =>
    gPk (N := N) h hh (n + 1) (Nat.zero_lt_succ n)
  have hmono : Monotone K := by
    intro n m hnm s hs
    change s ∈ (K n).faces at hs
    change s ∈ (K m).faces
    rw [q7 n] at hs
    rw [q7 m]
    obtain ⟨hsne, z, p, hz, hsub⟩ := hs
    refine ⟨hsne, z, p, fun i => ?_, hsub⟩
    have hi := hz i
    constructor <;> omega
  have hdir : Directed (· ≤ ·) K := fun i j =>
    ⟨max i j, hmono (le_max_left i j), hmono (le_max_right i j)⟩
  let D := i4n K hdir
  have rIL : D.faces = nkn h := by
    ext s
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := mem_iUnion.mp hs
      rw [q7 n] at hn
      obtain ⟨hne, z, p, _, hsub⟩ := hn
      exact ⟨hne, z, p, hsub⟩
    · rintro ⟨hne, z, p, hsub⟩
      let n := Finset.univ.sup (fun i : Fin N => (z i).natAbs)
      apply mem_iUnion.mpr
      refine ⟨n, ?_⟩
      rw [q7 n]
      refine ⟨hne, z, p, fun i => ?_, hsub⟩
      have hi : (z i).natAbs ≤ n :=
        Finset.le_sup (f := fun i : Fin N => (z i).natAbs) (Finset.mem_univ i)
      have acO7 : |z i| ≤ (n : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hi
      have hib := abs_le.mp acO7
      constructor <;> omega
  refine ⟨D, rIL, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro x
    change x ∈ (i4n K hdir).space
    rw [rIM]
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ / h)
    have hnorm : ‖x‖ ≤ (n + 1 : ℝ) * h := by
      have hn' := (div_lt_iff₀ hh).mp hn
      nlinarith
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    rw [oD n]
    intro i
    have hi : |x i| ≤ (n + 1 : ℝ) * h :=
      (show |x i| ≤ ‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans hnorm
    have hib := abs_le.mp hi
    constructor <;> push_cast <;> linarith
  · intro c
    refine ⟨ball c 1, ball_mem_nhds c (by norm_num), ?_⟩
    have hfin := j8S (N := N) h hh c 1
    have acO8 := hfin.biUnion fun q _ =>
      (bhV h q.1 q.2).powerset.finite_toSet
    apply (acO8.preimage (f := (Subtype.val : D.faces → Finset E))
      Subtype.val_injective.injOn).subset
    intro s hs
    have fzf : s.val ∈ nkn h := rIL ▸ s.property
    obtain ⟨_, z, p, hsub⟩ := fzf
    apply mem_iUnion₂.mpr
    refine ⟨(z, p), ?_, Finset.mem_powerset.mpr hsub⟩
    obtain ⟨x, hxs, hxc⟩ := hs
    exact ⟨x, convexHull_mono (show (s.val : Set E) ⊆ bhV h z p from hsub) hxs,
      ball_subset_closedBall hxc⟩
end Geometry.SimplicialComplex
end
section
namespace Submodule
variable {E F : Type*} [Qb E] [Qm ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qd ℝ F]
noncomputable def acJX (V : Submodule ℝ E) :
    (E →L[ℝ] F) ≃ₜ ((V →L[ℝ] F) × (Vᗮ →L[ℝ] F)) where
  toFun Q := (Q.comp V.subtypeL, Q.comp Vᗮ.subtypeL)
  invFun R := R.1.comp V.orthogonalProjectionOnto + R.2.comp Vᗮ.orthogonalProjectionOnto
  left_inv Q := by
    apply ContinuousLinearMap.ext
    intro x
    change Q (V.starProjection x) + Q (Vᗮ.starProjection x) = Q x
    rw [← map_add, V.starProjection_add_starProjection_orthogonal x]
  right_inv R := by
    apply Prod.ext
    · apply ContinuousLinearMap.ext
      intro x
      change R.1 (V.orthogonalProjectionOnto (x : E)) +
        R.2 (Vᗮ.orthogonalProjectionOnto (x : E)) = R.1 x
      rw [V.orthogonalProjectionOnto_mem_subspace_eq_self,
        V.orthogonalProjectionOnto_orthogonal_apply_eq_zero x.property, map_zero, add_zero]
    · apply ContinuousLinearMap.ext
      intro x
      change R.1 (V.orthogonalProjectionOnto (x : E)) +
        R.2 (Vᗮ.orthogonalProjectionOnto (x : E)) = R.2 x
      rw [V.orthogonalProjectionOnto_apply_of_mem_orthogonal x.property,
        Vᗮ.orthogonalProjectionOnto_mem_subspace_eq_self, map_zero, zero_add]
  continuous_toFun := (continuous_id.clm_comp continuous_const).prodMk
    (continuous_id.clm_comp continuous_const)
  continuous_invFun := (continuous_fst.clm_comp continuous_const).add
    (continuous_snd.clm_comp continuous_const)
noncomputable def abUd (V : Submodule ℝ E)
    (p : (V →L[ℝ] F) → Prop) :
    {Q : E →L[ℝ] F // p (Q.comp V.subtypeL)} ≃ₜ
      ({R : V →L[ℝ] F // p R} × (Vᗮ →L[ℝ] F)) := by
  let e : (E →L[ℝ] F) ≃ₜ ((V →L[ℝ] F) × (Vᗮ →L[ℝ] F)) :=
    V.acJX
  refine
    { toFun := fun Q => (⟨(e Q.val).1, Q.property⟩, (e Q.val).2)
      invFun := fun R => ⟨e.symm (R.1.val, R.2), ?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · change p ((e (e.symm (R.1.val, R.2))).1)
    rw [e.apply_symm_apply]
    exact R.1.property
  · intro Q
    apply Subtype.ext
    exact e.symm_apply_apply Q.val
  · intro R
    apply Prod.ext
    · apply Subtype.ext
      change (e (e.symm (R.1.val, R.2))).1 = R.1.val
      exact congrArg Prod.fst (e.apply_symm_apply (R.1.val, R.2))
    · change (e (e.symm (R.1.val, R.2))).2 = R.2
      exact congrArg Prod.snd (e.apply_symm_apply (R.1.val, R.2))
  · exact ((e.continuous.comp continuous_subtype_val).fst.subtype_mk (fun _ => _)).prodMk
      (e.continuous.comp continuous_subtype_val).snd
  · exact (e.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk (fun _ => _)
end Submodule
end
section
open Set Filter
open scoped Topology
theorem AffineIndependent.acJ1 {a b c : ℝ × ℝ}
    (h : Qn ℝ ![a, b, c]) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (e b).2 = 0 ∧
      ∀ᶠ x in 𝓝 b, x ∈ segment ℝ a b ∪ segment ℝ b c ↔ (e x).2 = 0 := by
  obtain ⟨f, ha, hb, hc⟩ := h.acJ2
  let s := Homeomorph.kt7 (abs : ℝ → ℝ) continuous_abs
  let e := f.toHomeomorph.trans s
  have hmap (x : ℝ × ℝ) :
      x ∈ segment ℝ a b ∪ segment ℝ b c ↔
        f x ∈ segment ℝ (-1, 1) (0, 0) ∪ segment ℝ (0, 0) (1, 1) := by
    have hab : f '' segment ℝ a b = segment ℝ (f a) (f b) :=
      image_segment ℝ f.toAffineEquiv.toAffineMap a b
    have hbc : f '' segment ℝ b c = segment ℝ (f b) (f c) :=
      image_segment ℝ f.toAffineEquiv.toAffineMap b c
    rw [← ha, ← hb, ← hc, ← hab, ← hbc, ← image_union]
    exact f.injective.mem_set_image.symm
  refine ⟨e, ?_, ?_⟩
  · change (f b).2 - |(f b).1| = 0
    simp [hb]
  · have hnhds : ∀ᶠ x in 𝓝 b, |(f x).1| < 1 :=
      (isOpen_lt (continuous_abs.comp (continuous_fst.comp f.continuous))
        continuous_const).mem_nhds (by simp [hb])
    filter_upwards [hnhds] with x hx
    rw [hmap x, acJ3 hx]
    exact (Homeomorph.rGb abs continuous_abs (f x)).symm
theorem acJ4 {a b c : ℝ × ℝ}
    (hab : a ≠ b) (hcb : c ≠ b)
    (hinter : segment ℝ a b ∩ segment ℝ b c ⊆ {b}) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (e b).2 = 0 ∧
      ∀ᶠ x in 𝓝 b, x ∈ segment ℝ a b ∪ segment ℝ b c ↔ (e x).2 = 0 := by
  by_cases h : Qn ℝ ![a, b, c]
  · exact h.acJ1
  · have hc : Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
      simpa only [affineIndependent_iff_not_collinear_set, not_not] using h
    have hb := hc.rgH hab hcb hinter
    rw [hb.wbtw.iMu]
    exact bbn.rGc hb.wbtw.mem_segment hab.symm hcb.symm
end
section
open Set NormedSpace
namespace Complex
theorem abUq {a b c : ℝ} (hab : a < b)
    (hba : b - a < Real.pi) (hbc : b - c < Real.pi)
    (hc : (Circle.exp c : ℂ) ∉ NormedSpace.normalize ''
      segment ℝ (Circle.exp a : ℂ) (Circle.exp b))
    (ha : (Circle.exp a : ℂ) ∉ NormedSpace.normalize ''
      segment ℝ (Circle.exp b : ℂ) (Circle.exp c)) : b < c := by
  by_contra h
  have hcb : c ≤ b := le_of_not_gt h
  by_cases hac : a ≤ c
  · apply hc
    rw [koM hab hba]
    exact ⟨c, ⟨hac, hcb⟩, rfl⟩
  · have hca : c < a := lt_of_not_ge hac
    apply ha
    rw [segment_symm ℝ, koM (hca.trans hab) hbc]
    exact ⟨a, ⟨hca.le, hab.le⟩, rfl⟩
end Complex
namespace Circle
noncomputable def gcF (x y : Circle) : ℝ := Complex.arg (y / x : Circle)
theorem iZt (x y : Circle) : x * Circle.exp (gcF x y) = y := by
  rw [gcF, Circle.exp_arg]
  exact mul_div_cancel _ _
theorem abUm (x y : Circle) : -Real.pi < gcF x y :=
  Complex.neg_pi_lt_arg _
theorem abUn {x y : Circle}
    (hlin : Qg ℝ ((↑) : ↥({(x : ℂ), (y : ℂ)} : Set ℂ) → ℂ)) :
    gcF x y < Real.pi := by
  apply lt_of_le_of_ne (Complex.arg_le_pi _)
  intro hpi
  have eZ8 : gcF x y = Real.pi := hpi
  have he := congrArg (fun z : Circle => (z : ℂ)) (iZt x y)
  rw [eZ8] at he
  have hy : (y : ℂ) = -(x : ℂ) := by
    simpa only [coe_mul, coe_exp, Complex.exp_pi_mul_I, mul_neg_one] using he.symm
  apply hlin.b8f
  rw [convexHull_pair]
  refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hy, smul_neg, add_neg_cancel]
end Circle
end
section
open Set
namespace bbn
theorem acN2 {a b q : ℝ × ℝ}
    (ha : a.1 + a.2 = 1) (hb : b.1 + b.2 = 1)
    (hapos : ¬ (0 < a.1 ∧ 0 < a.2)) (hbpos : ¬ (0 < b.1 ∧ 0 < b.2))
    (hq : q ∈ segment ℝ a b) (hqx : 0 < q.1) (hqy : 0 < q.2)
    (hqh : q.1 + q.2 = 1) : segment ℝ (1, 0) (0, 1) ⊆ segment ℝ a b := by
  have hqa := (Prod.segment_subset (𝕜 := ℝ) a b hq).1
  rw [segment_eq_uIcc] at hqa
  have dbx : a.1 ≤ 0 ∨ 1 ≤ a.1 := by
    by_cases h : a.1 ≤ 0
    · exact Or.inl h
    · right
      have h2 : a.2 ≤ 0 := le_of_not_gt (fun h2 => hapos ⟨lt_of_not_ge h, h2⟩)
      linarith
  have bLM : b.1 ≤ 0 ∨ 1 ≤ b.1 := by
    by_cases h : b.1 ≤ 0
    · exact Or.inl h
    · right
      have h2 : b.2 ≤ 0 := le_of_not_gt (fun h2 => hbpos ⟨lt_of_not_ge h, h2⟩)
      linarith
  have hbounds : min a.1 b.1 ≤ 0 ∧ 1 ≤ max a.1 b.1 := by
    rcases dbx with hal | har <;> rcases bLM with hbl | hbr
    · exact (not_le_of_gt hqx (hqa.2.trans (max_le hal hbl))).elim
    · exact ⟨(min_le_left _ _).trans hal, hbr.trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans hbl, har.trans (le_max_left _ _)⟩
    · have h1 : 1 ≤ q.1 := (le_min har hbr).trans hqa.1
      linarith
  let f : ℝ →ᵃ[ℝ] ℝ × ℝ := AffineMap.lineMap (0, 1) (1, 0)
  have hfa : f a.1 = a := by
    rw [show f a.1 = a.1 • ((1, 0) - (0, 1)) + (0, 1) from
      AffineMap.lineMap_apply_module' _ _ _]
    apply Prod.ext
    · change a.1 * (1 - 0) + 0 = a.1
      ring
    · change a.1 * (0 - 1) + 1 = a.2
      linarith
  have hfb : f b.1 = b := by
    rw [show f b.1 = b.1 • ((1, 0) - (0, 1)) + (0, 1) from
      AffineMap.lineMap_apply_module' _ _ _]
    apply Prod.ext
    · change b.1 * (1 - 0) + 0 = b.1
      ring
    · change b.1 * (0 - 1) + 1 = b.2
      linarith
  have himage : f '' segment ℝ a.1 b.1 = segment ℝ a b := by
    rw [image_segment, hfa, hfb]
  have hzero : ((0, 1) : ℝ × ℝ) ∈ segment ℝ a b := by
    rw [← himage]
    refine ⟨0, ?_, AffineMap.lineMap_apply_zero _ _⟩
    rw [segment_eq_uIcc]
    exact ⟨hbounds.1, zero_le_one.trans hbounds.2⟩
  have hone : ((1, 0) : ℝ × ℝ) ∈ segment ℝ a b := by
    rw [← himage]
    refine ⟨1, ?_, AffineMap.lineMap_apply_one _ _⟩
    rw [segment_eq_uIcc]
    exact ⟨hbounds.1.trans zero_le_one, hbounds.2⟩
  exact (convex_segment (𝕜 := ℝ) a b).segment_subset hone hzero
end bbn
end
section
open Set
open scoped ContDiff
namespace ContinuousLinearMap
variable {E F : Type*} [Qb E] [Qm ℝ E]
  [Qb F] [Qm ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem acLR (Q : E →L[ℝ] F)
    (hQ : Function.Surjective Q) {n : ℕ∞ω} :
    Qi ℝ n (g0d : (E →L[ℝ] F) → E →L[ℝ] E) Q := by
  have hadj : Qi ℝ n (adjoint : (E →L[ℝ] F) → F →L[ℝ] E) Q :=
    (adjoint : (E →L[ℝ] F) ≃ₗᵢ[ℝ] (F →L[ℝ] E)).toContinuousLinearEquiv.contDiff.contDiffAt
  have hS : Qi ℝ n (fun R : E →L[ℝ] F => R.comp (adjoint R)) Q :=
    contDiffAt_id.clm_comp hadj
  have hi := (Q.njE hQ).contDiffAt_map_inverse.comp Q hS
  exact contDiffAt_const.sub ((hadj.clm_comp hi).clm_comp contDiffAt_id)
theorem acLS (J : F →L[ℝ] E) (P : E →L[ℝ] E)
    (hP : Function.Injective (cdF J P)) {n : ℕ∞ω} :
    Qi ℝ n (eEZ J) P := by
  have hD : Qi ℝ n (fun R : E →L[ℝ] E => ContinuousLinearMap.id ℝ E - R) P :=
    contDiffAt_const.sub contDiffAt_id
  have hA : Qi ℝ n (cdF J) P := hD.clm_comp contDiffAt_const
  have i33 : Qi ℝ n (fun R => adjoint (cdF J R)) P :=
    (adjoint : (F →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] F)).toContinuousLinearEquiv.contDiff.contDiffAt.comp P hA
  have a99 := (cdF J P).njF hP
  have hi := a99.contDiffAt_map_inverse.comp P (i33.clm_comp hA)
  exact (hi.clm_comp i33).clm_comp hD
end ContinuousLinearMap
variable {X E F : Type*} [Qb X] [Qd ℝ X]
  [Qb E] [Qm ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qm ℝ F] [FiniteDimensional ℝ F]
theorem ContDiffOn.ker_starProjection {Q : X → E →L[ℝ] F} {U : Set X} {n : ℕ∞ω}
    (hQ : ContDiffOn ℝ n Q U) (hsurj : ∀ x ∈ U, Function.Surjective (Q x)) :
    ContDiffOn ℝ n (fun x => (Q x).ker.starProjection) U := by
  have hreg : ContDiffOn ℝ n (fun x => (Q x).g0d) U :=
    fun x hx => ((Q x).acLR (hsurj x hx)).comp_contDiffWithinAt
      x (hQ x hx)
  exact hreg.congr (fun x hx => (Q x).njG (hsurj x hx))
end
section
open Set NormedSpace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qd ℝ E] [Qq E]
  {K : SimplicialComplex ℝ E}
theorem cLt {s : Finset E} (hs : s ∈ (K.link 0).faces) :
    Qg ℝ ((↑) : s → E) := by
  have hnonzero : ∀ v ∈ (s : Set E), v ≠ (0 : E) := fun v hv h => hs.2.1 (h ▸ hv)
  have h := (linearIndependent_set_iff_affineIndependent_vadd_union_singleton
    ℝ hnonzero (0 : E)).mpr
  apply h
  let f : ↥({(0 : E)} ∪ (fun v : E => v +ᵥ (0 : E)) '' (s : Set E)) →
      ↥(insert (0 : E) s) := fun v => ⟨v.val, by simpa [vadd_eq_add] using v.property⟩
  exact (K.indep hs.2.2).comp_embedding
    ⟨f, fun x y hxy => Subtype.ext
      (congrArg (fun z : ↥(insert (0 : E) s) => (z : E)) hxy)⟩
theorem fsN (K : SimplicialComplex ℝ E) : (0 : E) ∉ (K.link 0).space := by
  intro hzero
  obtain ⟨s, hs, hx⟩ := mem_space_iff.mp hzero
  exact (cLt hs).b8f hx
theorem rGM {x y : E}
    (hx : x ∈ (K.link 0).space) (hy : y ∈ (K.link 0).space)
    (hxy : NormedSpace.normalize x = NormedSpace.normalize y) (hnorm : ‖x‖ ≤ ‖y‖) : x = y := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy
  have hy0 : y ≠ 0 := fun h =>
    (cLt ht).b8f (h ▸ hyt)
  have hys : y ∈ convexHull ℝ ((insert 0 t : Finset E) : Set E) :=
    convexHull_mono (by intro z hz; exact Finset.mem_insert_of_mem hz) hyt
  have hratio : ‖x‖ / ‖y‖ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (norm_nonneg _) (norm_nonneg _), (div_le_one (norm_pos_iff.mpr hy0)).mpr hnorm⟩
  have hxeq : x = (‖x‖ / ‖y‖) • y := by
    calc
      x = ‖x‖ • NormedSpace.normalize x := (norm_smul_normalize x).symm
      _ = ‖x‖ • NormedSpace.normalize y := by rw [hxy]
      _ = (‖x‖ / ‖y‖) • y := by rw [NormedSpace.normalize, smul_smul, div_eq_mul_inv]
  have dpp : x ∈ convexHull ℝ ((insert 0 t : Finset E) : Set E) := by
    rw [hxeq]
    exact (convex_convexHull ℝ _).smul_mem_of_zero_mem
      (subset_convexHull ℝ _ (Finset.mem_insert_self _ _)) hys hratio
  have hinter := K.inter_subset_convexHull hs.1 ht.2.2 ⟨hxs, dpp⟩
  rw [Finset.coe_insert, Set.inter_insert_of_notMem hs.2.1] at hinter
  have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono inter_subset_right hinter
  exact (cLt ht).iZr hxt hyt hxy
theorem ciF (K : SimplicialComplex ℝ E) :
    InjOn (NormedSpace.normalize : E → E) (K.link 0).space := by
  intro x hx y hy hxy
  rcases le_total ‖x‖ ‖y‖ with hle | hle
  · exact rGM hx hy hxy hle
  · exact (rGM hy hx hxy.symm hle).symm
theorem dts {x : E} (hx : x ∈ (K.jZ 0).space) (hx0 : x ≠ 0) :
    ∃ y ∈ (K.link 0).space, ∃ r ∈ Ioc (0 : ℝ) 1, x = r • y := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  have hu : (s.erase 0).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    rcases (Finset.erase_eq_empty_iff s 0).mp he with he | he
    · simp [he] at hxs
    · exact hx0 (by simpa [he] using hxs)
  have acKm : s.erase 0 ∈ (K.link 0).faces :=
    ⟨K.down_closed hs.1 (Finset.erase_subset _ _) hu, Finset.notMem_erase _ _,
      K.down_closed hs.2 (Finset.insert_subset_insert _ (Finset.erase_subset _ _))
        (Finset.insert_nonempty _ _)⟩
  have dpp : x ∈ convexHull ℝ ((insert 0 (s.erase 0) : Finset E) : Set E) :=
    convexHull_mono (Finset.insert_erase_subset _ _) hxs
  rw [Finset.coe_insert, convexHull_insert hu, mem_convexJoin] at dpp
  obtain ⟨p, hp, y, hy, a, b, ha, hb, hab, heq⟩ := dpp
  rw [mem_singleton_iff] at hp
  subst p
  simp only [smul_zero, zero_add] at heq
  have hb0 : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_smul] at heq
    exact hx0 heq.symm
  exact ⟨y, convexHull_subset_space acKm hy, b, ⟨lt_of_le_of_ne hb hb0.symm, by linarith⟩,
    heq.symm⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Submodule
variable {E F : Type*} [Qb E] [Qm ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qd ℝ F]
def aHD (K : Submodule ℝ E) (S : Set E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, ∀ y ∈ S,
    c * ‖x - y‖ ≤ ‖(x - y) - K.starProjection (x - y)‖
theorem niF (Q : E →L[ℝ] F) {S : Set E}
    {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ S, ∀ y ∈ S, c * ‖x - y‖ ≤ ‖Q x - Q y‖) :
    Q.ker.aHD S := by
  have hden : 0 < ‖Q‖ + 1 := by positivity
  refine ⟨c / (‖Q‖ + 1), div_pos hc hden, fun x hx y hy => ?_⟩
  have hk : Q (Q.ker.starProjection (x - y)) = 0 :=
    Q.ker.starProjection_apply_mem (x - y)
  have hop : ‖Q x - Q y‖ ≤ ‖Q‖ * ‖(x - y) - Q.ker.starProjection (x - y)‖ := by
    calc
      ‖Q x - Q y‖ = ‖Q ((x - y) - Q.ker.starProjection (x - y))‖ := by
        rw [map_sub, hk, map_sub, sub_zero]
      _ ≤ _ := Q.le_opNorm ((x - y) - Q.ker.starProjection (x - y))
  calc
    c / (‖Q‖ + 1) * ‖x - y‖ = (c * ‖x - y‖) / (‖Q‖ + 1) := by ring
    _ ≤ ‖(x - y) - Q.ker.starProjection (x - y)‖ := by
      apply (div_le_iff₀ hden).mpr
      have hn := norm_nonneg ((x - y) - Q.ker.starProjection (x - y))
      have hxy := hb x hx y hy
      nlinarith
theorem aHD.injOn {K : Submodule ℝ E} {S : Set E}
    (hK : K.aHD S) (Q : E →L[ℝ] F) (hker : Q.ker = K) :
    InjOn Q S := by
  obtain ⟨c, hc, hb⟩ := hK
  intro x hx y hy he
  have hxy : x - y ∈ K := by
    rw [← hker]
    change Q (x - y) = 0
    rw [map_sub, he, sub_self]
  have h := hb x hx y hy
  rw [K.starProjection_eq_self_iff.mpr hxy, sub_self, norm_zero] at h
  have hz : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)
theorem aHD.mono {K : Submodule ℝ E} {S T : Set E}
    (hK : K.aHD T) (hST : S ⊆ T) : K.aHD S := by
  obtain ⟨c, hc, hb⟩ := hK
  exact ⟨c, hc, fun x hx y hy => hb x (hST hx) y (hST hy)⟩
theorem acOI {K L : Submodule ℝ E} {S : Set E}
    {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ S, ∀ y ∈ S, c * ‖x - y‖ ≤ ‖(x - y) - K.starProjection (x - y)‖)
    (hKL : ‖K.starProjection - L.starProjection‖ ≤ c / 2) :
    L.aHD S := by
  refine ⟨c / 2, half_pos hc, fun x hx y hy => ?_⟩
  have hop := (K.starProjection - L.starProjection).le_opNorm (x - y)
  have hd := norm_sub_norm_le ((x - y) - K.starProjection (x - y))
    ((x - y) - L.starProjection (x - y))
  have he : (x - y - K.starProjection (x - y)) -
      (x - y - L.starProjection (x - y)) =
      -(K.starProjection (x - y) - L.starProjection (x - y)) := by abel
  rw [he, norm_neg] at hd
  have hmul := mul_le_mul_of_nonneg_right hKL (norm_nonneg (x - y))
  have hxy := hb x hx y hy
  change ‖K.starProjection (x - y) - L.starProjection (x - y)‖ ≤ _ at hop
  linarith
end Submodule
namespace Geometry.aLx
variable {E : Type*} [Qb E] [Qm ℝ E]
  [FiniteDimensional ℝ E]
theorem niz (S : Set E) :
    IsOpen {K : aLx E | K.subspace.aHD S} := by
  apply isOpen_iff_mem_nhds.mpr
  intro K hK
  obtain ⟨c, hc, hb⟩ := hK
  have hn := (rHU E).continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds K.subspace.starProjection (half_pos hc))
  apply Filter.mem_of_superset hn
  intro L hL
  apply Submodule.acOI hc hb
  exact (by simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    using hL : ‖K.subspace.starProjection - L.subspace.starProjection‖ < c / 2).le
end Geometry.aLx
end
section
open scoped ContDiff
variable {E F : Type*} [Qb E] [Qd ℝ E]
  [Qb F] [Qd ℝ F]
theorem ContDiffAt.acPl
    {Q : E → E →L[ℝ] F} {a : E} (hQ : Qi ℝ ∞ Q a) :
    HasStrictFDerivAt (fun y => Q y (y - a)) (Q a) a := by
  have hd := (hQ.differentiableAt (by simp)).hasFDerivAt.clm_apply
    ((hasFDerivAt_id a).sub_const a)
  have hderiv : Qo (fun y => Q y (y - a)) (Q a) a := by
    convert! hd using 1
    ext v
    simp
  exact (hQ.clm_apply (contDiffAt_id.sub contDiffAt_const)).hasStrictFDerivAt' hderiv (by simp)
end
section
open Set
namespace SimpleGraph
variable {V : Type*}
theorem ac4e [Finite V] (G : Qr V) (hG : G ≠ ⊥)
    (heven : ∀ v, Even (G.neighborSet v).ncard) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle := by
  classical
  let := Fintype.ofFinite V
  by_contra h
  have hacyc : G.IsAcyclic := by
    intro v p hp
    exact h ⟨v, p, hp⟩
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hG
  let C := G.connectedComponentMk a
  have ha : a ∈ C := rfl
  have hb : b ∈ C := C.mem_supp_of_adj_mem_supp ha hab
  let a' : C := ⟨a, ha⟩
  let b' : C := ⟨b, hb⟩
  have hne : a' ≠ b' := fun heq => hab.ne (congrArg Subtype.val heq)
  let : Nontrivial C := ⟨⟨a', b', hne⟩⟩
  obtain ⟨v, hv⟩ := (hacyc.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  have hcard : (C.toSimpleGraph.neighborSet v).ncard = 1 := by
    rw [← Set.fintypeCard_eq_ncard, C.toSimpleGraph.card_neighborSet_eq_degree, hv]
  have he := heven v.val
  rw [← C.co0 G v, hcard] at he
  exact (by decide : ¬ Even (1 : ℕ)) he
theorem IsCycles.ac4r {G : Qr V} (hG : G.IsCycles) (v : V) :
    Even (G.neighborSet v).ncard := by
  by_cases hv : (G.neighborSet v).Nonempty
  · rw [hG hv]
    exact even_two
  · rw [Set.not_nonempty_iff_eq_empty.mp hv, Set.ncard_empty]
    exact Even.zero
theorem ac4f [Finite V] (G H : Qr V) (hHG : H ≤ G)
    (heven : ∀ v, Even (G.neighborSet v).ncard) (hH : H.IsCycles) :
    ∀ v, Even ((G \ H).neighborSet v).ncard := by
  intro v
  have hsub : H.neighborSet v ⊆ G.neighborSet v := fun _ hv => hHG hv
  rw [neighborSet_sdiff, Set.ncard_sdiff' hsub]
  exact (Nat.even_sub (Set.ncard_le_ncard hsub)).mpr
    ⟨fun _ => hH.ac4r v, fun _ => heven v⟩
end SimpleGraph
end
section
open Set
namespace SimpleGraph
variable {V E : Type*} [AddCommGroup E] [Module ℝ E]
def akK (G : Qr V) (p : V → E) : Set E :=
  {x | ∃ v w, G.Adj v w ∧ x ∈ segment ℝ (p v) (p w)}
theorem f7o (G : Qr V) (p : V → E) :
    G.akK p = ⋃ C : G.ConnectedComponent,
      C.toSimpleGraph.akK (fun v => p v.val) := by
  ext x
  constructor
  · rintro ⟨v, w, hvw, hx⟩
    let C := G.connectedComponentMk v
    have hv : v ∈ C := rfl
    have hw : w ∈ C := C.mem_supp_of_adj_mem_supp hv hvw
    exact mem_iUnion.mpr ⟨C, ⟨v, hv⟩, ⟨w, hw⟩, hvw, hx⟩
  · intro hx
    obtain ⟨C, v, w, hvw, hx⟩ := mem_iUnion.mp hx
    exact ⟨v.val, w.val, hvw, hx⟩
theorem e04 (G : Qr V) (p : V → E)
    (hinj : Function.Injective p)
    (hinter : ∀ ⦃v w a b⦄, G.Adj v w → G.Adj a b →
      segment ℝ (p v) (p w) ∩ segment ℝ (p a) (p b) ⊆
        convexHull ℝ (({p v, p w} : Set E) ∩ {p a, p b})) :
    Pairwise fun C D : G.ConnectedComponent =>
      Disjoint (C.toSimpleGraph.akK (fun v => p v.val))
        (D.toSimpleGraph.akK (fun v => p v.val)) := by
  intro C D hCD
  apply Set.disjoint_left.mpr
  rintro x ⟨v, w, hvw, hx⟩ ⟨a, b, hab, hy⟩
  have hne (s : C) (t : D) : p s.val ≠ p t.val := by
    intro h
    exact hCD (SimpleGraph.ConnectedComponent.eq_of_common_vertex s.property
      (hinj h ▸ t.property))
  have hempty : ({p v.val, p w.val} : Set E) ∩ {p a.val, p b.val} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with ⟨h | h, k | k⟩ <;>
      exact hne _ _ (h.symm.trans k)
  have h : x ∈ convexHull ℝ (({p v.val, p w.val} : Set E) ∩ {p a.val, p b.val}) :=
    hinter hvw hab ⟨hx, hy⟩
  simp only [hempty, convexHull_empty, notMem_empty] at h
theorem ac34 (G : Qr V) (p : V → E)
    {n : ℕ} (e : Fin (n + 3) ≃ V)
    (he : ∀ v w, G.Adj v w ↔ ∃ i, (e i = v ∧ e (i + 1) = w) ∨
      (e i = w ∧ e (i + 1) = v)) :
    G.akK p = (Polygon.mk (fun i => p (e i))).boundary ℝ := by
  ext x
  simp only [Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment,
    finRotate_apply, mem_iUnion]
  constructor
  · rintro ⟨v, w, hvw, hx⟩
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (he v w).mp hvw
    · exact ⟨i, hx⟩
    · exact ⟨i, by simpa only [segment_symm] using hx⟩
  · rintro ⟨i, hx⟩
    exact ⟨e i, e (i + 1), (he _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩, hx⟩
end SimpleGraph
end
section
open Set Geometry
namespace Polygon
variable {E : Type*} {m n : ℕ}
def bcV (u : Fin (m + 1) → E) (v : Fin (n + 1) → E) : Polygon E (m + n) :=
  mk (Fin.append (Fin.init u) (Fin.init v))
theorem iNV (u : Fin (m + 2) → E) (v : Fin (n + 2) → E)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : u (Fin.last (m + 1)) = v 0)
    (hvu : v (Fin.last (n + 1)) = u 0)
    (hinter : range u ∩ range v ⊆ {u 0, v 0}) :
    Function.Injective (bcV u v) := by
  apply Fin.append_injective_iff.mpr
  refine ⟨hu.comp (Fin.castSucc_injective _), hv.comp (Fin.castSucc_injective _), ?_⟩
  intro i j hij
  have hi : u i.castSucc ∈ range u ∩ range v :=
    ⟨mem_range_self _, ⟨j.castSucc, hij.symm⟩⟩
  rcases hinter hi with ha | hb
  · have hj : v j.castSucc = v (Fin.last (n + 1)) :=
      hij.symm.trans (ha.trans hvu.symm)
    exact (Fin.castSucc_ne_last j) (hv hj)
  · have hi' : u i.castSucc = u (Fin.last (m + 1)) := hb.trans huv.symm
    exact (Fin.castSucc_ne_last i) (hu hi')
variable [AddCommGroup E] [Module ℝ E]
def auJ (u : Fin (n + 1) → E) : Set E :=
  ⋃ i : Fin n, segment ℝ (u i.castSucc) (u i.succ)
theorem dtn (u : Fin (n + 2) → E) (i : Fin (n + 2)) :
    u i ∈ auJ u := by
  induction i using Fin.lastCases with
  | last =>
    exact mem_iUnion.mpr ⟨Fin.last n, right_mem_segment ℝ _ _⟩
  | cast i => exact mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩
theorem kvi (u : Fin (n + 1) → E) :
    auJ (fun i => u i.rev) = auJ u := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    simp only [Fin.rev_castSucc, Fin.rev_succ] at hi
    exact mem_iUnion.mpr ⟨i.rev, by rw [segment_symm]; exact hi⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    refine ⟨i.rev, ?_⟩
    simpa only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev, segment_symm] using hi
omit [AddCommGroup E] [Module ℝ E] in
theorem iMw [Qq E]
    (u : Fin (m + 2) → E) (v : Fin (n + 2) → E)
    (huv : u (Fin.last (m + 1)) = v 0) (i : Fin (m + 1)) :
    (bcV u v).aq4 (i.castAdd (n + 1)) = {u i.castSucc, u i.succ} := by
  classical
  simp only [bcV, aq4, Fin.append_left, Fin.kuD]
  rw [show Fin.init v 0 = u (Fin.last (m + 1)) from huv.symm, Fin.snoc_init_self]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.init]
omit [AddCommGroup E] [Module ℝ E] in
theorem iMx [Qq E]
    (u : Fin (m + 2) → E) (v : Fin (n + 2) → E)
    (hvu : v (Fin.last (n + 1)) = u 0) (i : Fin (n + 1)) :
    (bcV u v).aq4 (Fin.natAdd (m + 1) i) = {v i.castSucc, v i.succ} := by
  classical
  simp only [bcV, aq4, Fin.append_right, Fin.kuE]
  rw [show Fin.init u 0 = v (Fin.last (n + 1)) from hvu.symm, Fin.snoc_init_self]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.init]
theorem fs6 (u : Fin (m + 2) → E) (v : Fin (n + 2) → E)
    (huv : u (Fin.last (m + 1)) = v 0)
    (hvu : v (Fin.last (n + 1)) = u 0) :
    (bcV u v).boundary ℝ = auJ u ∪ auJ v := by
  classical
  have hleft (i : Fin (m + 1)) :
      (bcV u v).edgeSet ℝ (i.castAdd (n + 1)) =
        segment ℝ (u i.castSucc) (u i.succ) := by
    rw [brM, iMw u v huv,
      Finset.coe_pair, convexHull_pair]
  have hright (i : Fin (n + 1)) :
      (bcV u v).edgeSet ℝ (Fin.natAdd (m + 1) i) =
        segment ℝ (v i.castSucc) (v i.succ) := by
    rw [brM, iMx u v hvu,
      Finset.coe_pair, convexHull_pair]
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    induction i using Fin.addCases with
    | left i => exact Or.inl (mem_iUnion.mpr ⟨i, hleft i ▸ hi⟩)
    | right i => exact Or.inr (mem_iUnion.mpr ⟨i, hright i ▸ hi⟩)
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i.castAdd (n + 1), (hleft i).symm ▸ hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨Fin.natAdd (m + 1) i, (hright i).symm ▸ hi⟩
theorem kvn [Qq E]
    (K : SimplicialComplex ℝ E)
    (u : Fin (m + 2) → E) (v : Fin (n + 2) → E)
    (huv : u (Fin.last (m + 1)) = v 0)
    (hvu : v (Fin.last (n + 1)) = u 0)
    (hu : ∀ i : Fin (m + 1), ({u i.castSucc, u i.succ} : Finset E) ∈ K.faces)
    (hv : ∀ i : Fin (n + 1), ({v i.castSucc, v i.succ} : Finset E) ∈ K.faces) :
    (bcV u v).vH := by
  have n8 (i : Fin ((m + 1) + (n + 1))) : (bcV u v).aq4 i ∈ K.faces := by
    induction i using Fin.addCases with
    | left i => rw [iMw u v huv]; exact hu i
    | right i => rw [iMx u v hvu]; exact hv i
  intro i j
  rw [brM, brM]
  exact K.inter_subset_convexHull (n8 i) (n8 j)
end Polygon
end
section
open Set Metric
open scoped Topology
namespace Homeomorph
variable {E : Type*} [Qb E] {R : ℝ}
noncomputable def fxL
    (e : closedBall (0 : E) R ≃ₜ closedBall (0 : E) R)
    (he : ∀ x : closedBall (0 : E) R, ‖(x : E)‖ = R → e x = x) : E ≃ₜ E :=
  e.aY7 isClosed_closedBall fun x hx =>
    he x (by simpa only [mem_sphere, dist_zero_right] using frontier_closedBall_subset_sphere hx)
theorem kn1
    (e : closedBall (0 : E) R ≃ₜ closedBall (0 : E) R)
    (he : ∀ x : closedBall (0 : E) R, ‖(x : E)‖ = R → e x = x)
    {x : E} (hx : x ∈ closedBall (0 : E) R) :
    e.fxL he x = (e ⟨x, hx⟩ : E) :=
  e.bBo _ _ hx
theorem m5H
    (e : closedBall (0 : E) R ≃ₜ closedBall (0 : E) R)
    (he : ∀ x : closedBall (0 : E) R, ‖(x : E)‖ = R → e x = x)
    (x : E) (hx : R ≤ ‖x‖) :
    e.fxL he x = x := by
  by_cases hxB : x ∈ closedBall (0 : E) R
  · rw [e.kn1 he hxB]
    have hnorm : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hxB
    exact congrArg Subtype.val (he ⟨x, hxB⟩ (le_antisymm hnorm hx))
  · exact e.b7E _ _ hxB
variable [Qd ℝ E]
noncomputable def abL6
    (e : closedBall (0 : E) R ≃ₜ closedBall (0 : E) R) (hR : 0 ≤ R)
    (he : ∀ x : closedBall (0 : E) R, ‖(x : E)‖ = R → e x = x) :
    ContinuousMap.HomotopyWith (ContinuousMap.id E)
      ⟨e.fxL he, (e.fxL he).continuous⟩
      (fun f => IsHomeomorph f ∧ ∀ x, R ≤ ‖x‖ → f x = x) :=
  (e.fxL he).rMf hR
    (e.m5H he)
end Homeomorph
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem ruQ (e : E ≃ₜ E) {S : Set E}
    (hS : StarConvex ℝ (0 : E) S) (he : ∀ x ∉ S, e x = x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E} (hx : x ∉ S) :
    e.buC t x = x := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have abK : t⁻¹ • x ∉ S := by
    intro h
    have h' := hS.smul_mem h ht.1 ht.2
    rw [smul_inv_smul₀ ht0] at h'
    exact hx h'
  rw [e.gdL ht0, he _ abK, smul_inv_smul₀ ht0]
theorem ruR (e : E ≃ₜ E) {S : Set E}
    (hS : StarConvex ℝ (0 : E) S) (he : ∀ x ∉ S, e x = x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : E} (hx : x ∈ Sᶜ ∪ frontier S) :
    e.buC t x = x := by
  have hfix : EqOn (e.buC t) id Sᶜ :=
    fun _ hy => e.ruQ hS he ht hy
  rcases hx with hx | hx
  · exact hfix hx
  · exact hfix.closure (e.buC t).continuous continuous_id
      (frontier_eq_closure_inter_closure (s := S) ▸ hx).2
noncomputable def iYY (e : E ≃ₜ E)
    {R : ℝ} (hR : 0 ≤ R) (hball : ∀ x, R ≤ ‖x‖ → e x = x)
    {S : Set E} (hS : StarConvex ℝ (0 : E) S) (he : ∀ x ∉ S, e x = x) :
    ContinuousMap.HomotopyWith (ContinuousMap.id E) ⟨e, e.continuous⟩
      (fun f => IsHomeomorph f ∧ (∀ x, R ≤ ‖x‖ → f x = x) ∧
        ∀ x ∈ Sᶜ ∪ frontier S, f x = x) where
  toHomotopy := (e.rMf hR hball).toHomotopy
  prop' t := ⟨(e.buC (t : ℝ)).isHomeomorph,
    fun _ hx => e.rMg hball t.property hx,
    fun _ hx => e.ruR hS he t.property hx⟩
end Homeomorph
end
section
namespace ContinuousLinearMap
variable {E F : Type*} [Qb E] [Qd ℝ E]
  [Qb F] [Qd ℝ F]
def acH6 (J : F →L[ℝ] E) (Q0 Q : E →L[ℝ] F)
    (h0 : Function.RightInverse J Q0) (hQ : Function.RightInverse J Q) :
    (F × Q0.ker) ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse
    (J.coprod ((ContinuousLinearMap.id ℝ E - J.comp Q).comp Q0.ker.subtypeL))
    (Q.prod (Q0.projKerOfRightInverse J h0))
    (fun z => by
      apply Prod.ext
      · change Q (J z.1 + ((z.2 : E) - J (Q z.2))) = z.1
        rw [map_add, map_sub, hQ, hQ, sub_self, add_zero]
      · change Q0.projKerOfRightInverse J h0
          (J z.1 + ((z.2 : E) - J (Q z.2))) = z.2
        rw [map_add, map_sub, projKerOfRightInverse_comp_inv,
          projKerOfRightInverse_apply_idem, projKerOfRightInverse_comp_inv,
          sub_zero, zero_add])
    (fun y => by
      change J (Q y) + ((y - J (Q0 y)) - J (Q (y - J (Q0 y)))) = y
      rw [Q.map_sub, hQ, J.map_sub]
      abel)
end ContinuousLinearMap
namespace ContinuousAffineMap
variable {E F : Type*} [Qb E] [Qd ℝ E]
  [Qb F] [Qd ℝ F]
theorem acH7 (a : F →ᴬ[ℝ] E)
    {Q : F → E →L[ℝ] F} (x0 x : F) (hQ : DifferentiableAt ℝ Q x) :
    Qo (a.b3U Q x0)
      (a.contLinear.coprod ((ContinuousLinearMap.id ℝ E - a.contLinear.comp (Q x)).comp
        (Q x0).ker.subtypeL)) (x, 0) := by
  let H := (Q x0).ker
  have hx : Qo (fun z : F × H => a z.1)
      (a.contLinear.comp (ContinuousLinearMap.fst ℝ F H)) (x, 0) :=
    a.hasFDerivAt.comp (x, (0 : H)) (ContinuousLinearMap.fst ℝ F H).hasFDerivAt
  have hz : Qo (fun z : F × H => (z.2 : E))
      (H.subtypeL.comp (ContinuousLinearMap.snd ℝ F H)) (x, 0) :=
    H.subtypeL.hasFDerivAt.comp (x, (0 : H))
      (ContinuousLinearMap.snd ℝ F H).hasFDerivAt
  have hq : Qo (fun z : F × H => Q z.1)
      ((fderiv ℝ Q x).comp (ContinuousLinearMap.fst ℝ F H)) (x, 0) :=
    hQ.hasFDerivAt.comp (x, (0 : H)) (ContinuousLinearMap.fst ℝ F H).hasFDerivAt
  have hd := (hx.add hz).sub (a.contLinear.hasFDerivAt.comp (x, (0 : H)) (hq.clm_apply hz))
  convert! hd using 1
  apply ContinuousLinearMap.ext
  intro z
  simp [ContinuousLinearMap.coprod_apply]
  abel
theorem acHx (a : F →ᴬ[ℝ] E)
    {Q : F → E →L[ℝ] F} (x0 x : F) (hQ : DifferentiableAt ℝ Q x)
    (h0 : Function.RightInverse a.contLinear (Q x0))
    (hx : Function.RightInverse a.contLinear (Q x)) :
    (fderiv ℝ (a.b3U Q x0) (x, 0)).IsInvertible := by
  rw [(a.acH7 x0 x hQ).fderiv]
  exact ⟨a.contLinear.acH6 (Q x0) (Q x) h0 hx, rfl⟩
end ContinuousAffineMap
end
section
open Set Filter
open scoped Topology
namespace ContinuousAffineMap
variable {E F : Type*} [Qb E] [Qd ℝ E]
  [Qb F] [Qd ℝ F]
theorem acHN (a : F →ᴬ[ℝ] E)
    (Q : F → E →L[ℝ] F) (x0 : F)
    (hnorm : ∀ x, Function.RightInverse a.contLinear (Q x))
    (e : Qe (F × (Q x0).ker) E)
    (he : (e : F × (Q x0).ker → E) = a.b3U Q x0)
    {x : F} (hsource : (x, 0) ∈ e.source) {G : E → E →L[ℝ] F} {V : Set E}
    (hV : V ∈ 𝓝 (a x)) (hG : Qj G V)
    (aSm : ∀ z ∈ V, ∀ᶠ w in 𝓝 z, w - z ∈ (G z).ker → G w = G z)
    (sO : (fun v => G (a v)) =ᶠ[𝓝 x] Q) :
    G =ᶠ[𝓝 (a x)] (fun y => Q (e.symm y).1) := by
  have hzero : e (x, 0) = a x := by rw [he, a.rFl]
  have htarget : a x ∈ e.target := hzero ▸ e.map_source hsource
  have hinv : e.symm (a x) = (x, 0) := by
    rw [← hzero]
    exact e.left_inv hsource
  have hbase : Tendsto (fun y => (e.symm y).1) (𝓝 (a x)) (𝓝 x) := by
    simpa only [hinv] using (e.continuousAt_symm htarget).fst.tendsto
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  have fxx : ∀ᶠ y in 𝓝 (a x), a (e.symm y).1 ∈ Metric.ball (a x) r :=
    (a.continuous.continuousAt.tendsto.comp hbase)
      (Metric.ball_mem_nhds (a x) hr)
  filter_upwards [e.open_target.mem_nhds htarget, Metric.ball_mem_nhds (a x) hr,
    fxx, hbase.eventually sO] with y hy azk dTd rFp
  have hey : a.b3U Q x0 (e.symm y) = y := by
    rw [← he]
    exact e.right_inv hy
  have hker : y - a (e.symm y).1 ∈ (G (a (e.symm y).1)).ker := by
    rw [rFp]
    simpa only [hey] using a.rFq Q x0 hnorm (e.symm y)
  exact ((hG.mono hball).rFi
    (convex_ball (a x) r) (fun z hz => aSm z (hball hz)) dTd azk hker).trans
    rFp
end ContinuousAffineMap
end
section
open Set Filter
open scoped Topology ContDiff
namespace ContinuousAffineMap
variable {E F : Type*} [Qb E] [Qd ℝ E]
  [Qb F] [Qd ℝ F]
theorem rFe (a : F →ᴬ[ℝ] E) (Q : F → E →L[ℝ] F)
    (x0 : F) (h0 : Function.RightInverse a.contLinear (Q x0))
    (z : F × (Q x0).ker) :
    (Q x0).projKerOfRightInverse a.contLinear h0
      (a.b3U Q x0 z - a z.1) = z.2 := by
  have he : a.b3U Q x0 z - a z.1 =
      (z.2 : E) - a.contLinear (Q z.1 z.2) := by
    unfold b3U
    abel
  rw [he, map_sub, ContinuousLinearMap.projKerOfRightInverse_apply_idem,
    ContinuousLinearMap.projKerOfRightInverse_comp_inv, sub_zero]
theorem acH0 (a : F →ᴬ[ℝ] E) (Q : F → E →L[ℝ] F)
    (x0 : F) (h0 : Function.RightInverse a.contLinear (Q x0))
    {x : F} (hx : Function.RightInverse a.contLinear (Q x)) {y : E}
    (hy : y - a x ∈ (Q x).ker) :
    a.b3U Q x0
      (x, (Q x0).projKerOfRightInverse a.contLinear h0 (y - a x)) = y := by
  change Q x (y - a x) = 0 at hy
  change a x + ((y - a x) - a.contLinear (Q x0 (y - a x))) -
    a.contLinear (Q x ((y - a x) - a.contLinear (Q x0 (y - a x)))) = y
  rw [(Q x).map_sub, hx, hy, zero_sub, map_neg]
  abel
theorem acHM (a : F →ᴬ[ℝ] E) (Q : F → E →L[ℝ] F)
    (x0 : F) (hQ : ∀ x, Function.RightInverse a.contLinear (Q x))
    (e : Qe (F × (Q x0).ker) E)
    (he : (e : F × (Q x0).ker → E) = a.b3U Q x0)
    {y : E} (hy : y ∈ e.target) :
    ∀ᶠ w in 𝓝 y, w - y ∈ (Q (e.symm y).1).ker →
      (e.symm w).1 = (e.symm y).1 := by
  let x := (e.symm y).1
  let k : E → F × (Q x0).ker := fun w =>
    (x, (Q x0).projKerOfRightInverse a.contLinear (hQ x0) (w - a x))
  have hk : Qf k := continuous_const.prodMk
    (((Q x0).projKerOfRightInverse a.contLinear (hQ x0)).continuous.comp
      (continuous_id.sub continuous_const))
  have hey : a.b3U Q x0 (e.symm y) = y := by
    rw [← he]
    exact e.right_inv hy
  have hky : k y = e.symm y := by
    refine Prod.ext rfl ?_
    change (Q x0).projKerOfRightInverse a.contLinear (hQ x0)
      (y - a (e.symm y).1) = (e.symm y).2
    have h := a.rFe Q x0 (hQ x0) (e.symm y)
    rwa [hey] at h
  have iJ : ∀ᶠ w in 𝓝 y, k w ∈ e.source :=
    hk.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (hky.symm ▸ e.map_target hy))
  have niB : y - a x ∈ (Q x).ker := by
    simpa only [hey] using a.rFq Q x0 hQ (e.symm y)
  filter_upwards [iJ] with w hw hwy
  have acH1 : w - a x ∈ (Q x).ker := by
    convert (Q x).ker.add_mem hwy niB using 1
    abel
  have hew : e (k w) = w := by
    rw [he]
    exact a.acH0 Q x0 (hQ x0) (hQ x) acH1
  have hi := e.left_inv hw
  rw [hew] at hi
  simpa only [k] using congrArg Prod.fst hi
end ContinuousAffineMap
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qa E]
theorem rHi
    {S s s' d F : Set E} (H : E ≃ₜ E) (A : E → ℝ) (hA : Qf A)
    (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (j8 : s ∩ s' ⊆ {y | A y = 0}) (hd : d ⊆ {y | A y = 0})
    (aD3 : ∀ y, A y ≤ A (H y))
    (hfix : ∀ y ∈ s, A y < 0 → H y = y)
    {β γ : ℝ}
    (hsource : ∀ x ∈ S, A x ∈ Ioo (-γ) β → A x ≠ 0 →
      x ∈ closure (S ∩ {y | A y < A x}) ∧
        x ∈ closure (S ∩ {y | A x < A y}))
    (mo : ∀ x ∈ H '' (s ∪ d), A x ∈ Ioo (0 : ℝ) β → x ∉ F →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y})) :
    ∀ x ∈ H '' (s ∪ d), A x ∈ Ioo (-γ) β → A x ≠ 0 → x ∉ F →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
  intro x hx hxA amE hxF
  rcases lt_or_gt_of_ne amE with hxneg | hxpos
  · obtain ⟨y, hy, hyx⟩ := hx
    have hyA : A y < 0 := (aD3 y).trans_lt (by simpa only [hyx] using hxneg)
    have hys : y ∈ s := hy.resolve_right (fun hyd => hyA.ne (hd hyd))
    have hxy : x = y := hyx.symm.trans (hfix y hys hyA)
    have hxs : x ∈ s := hxy.symm ▸ hys
    obtain ⟨hlo, hhi⟩ := hsource x (hunion.subset (Or.inl hxs)) hxA amE
    exact H.rIz A hA hs' hunion
      j8 hfix hxs hxneg hlo hhi
  · exact mo x hx ⟨hxpos, hxA.2⟩ hxF
end Homeomorph
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qa E]
theorem kuL
    {S s s' d F : Set E} (H : E ≃ₜ E) (A : E → ℝ) (hA : Qf A)
    (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (j8 : s ∩ s' ⊆ {y | A y = 0}) (hd : d ⊆ {y | A y = 0})
    {δ β γ : ℝ} (_hδ : 0 < δ) (hδβ : δ < β) (hδγ : δ < γ)
    (hfix : ∀ y, δ ≤ |A y| → H y = y)
    (hsource : ∀ x ∈ S, x ∈ closure ((S ∩ {y | A y = A x}) \ {x}) →
      x ∈ closure (S ∩ {y | A y < A x}) ∧
        x ∈ closure (S ∩ {y | A x < A y}))
    (hzero : ∀ x ∈ H '' (s ∪ d), A x = 0 →
      x ∈ closure (((H '' (s ∪ d)) ∩ {y | A y = 0}) \ {x}) →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < 0}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | 0 < A y}))
    (hlocal : ∀ x ∈ H '' (s ∪ d), A x ∈ Ioo (-γ) β → A x ≠ 0 → x ∉ F →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}))
    (c9w : ∀ x ∈ F,
      x ∉ closure (((H '' (s ∪ d)) ∩ {y | A y = A x}) \ {x})) :
    ∀ x ∈ H '' (s ∪ d),
      x ∈ closure (((H '' (s ∪ d)) ∩ {y | A y = A x}) \ {x}) →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
  intro x hx hacc
  by_cases amE : A x = 0
  · have acR2 : x ∈ closure (((H '' (s ∪ d)) ∩ {y | A y = 0}) \ {x}) := by
      simpa only [amE] using hacc
    simpa only [amE] using hzero x hx amE acR2
  by_cases aYU : A x ∈ Ioo (-γ) β
  · exact hlocal x hx aYU amE (fun hxF => c9w x hxF hacc)
  have hxδ : δ < |A x| := by
    by_contra h
    have hbound := abs_le.mp (le_of_not_gt h)
    exact aYU ⟨by linarith [hbound.1], by linarith [hbound.2]⟩
  have oW : (H '' (s ∪ d)) ∩ {y | A y = A x} = s ∩ {y | A y = A x} := by
    apply H.ku5
      (fun y hy => hfix y (by change A y = A x at hy; rw [hy]; exact hxδ.le))
    apply disjoint_left.mpr
    intro y hyd hy
    exact amE (hy.symm.trans (hd hyd))
  have hxs : x ∈ s := (oW.subset ⟨hx, rfl⟩).1
  have hsS : s ⊆ S := subset_union_left.trans hunion.subset
  have acR3 : x ∈ closure ((S ∩ {y | A y = A x}) \ {x}) := by
    apply closure_mono _ hacc
    intro y hy
    exact ⟨⟨hsS (oW.subset hy.1).1, hy.1.2⟩, hy.2⟩
  obtain ⟨hlo, hhi⟩ := hsource x (hsS hxs) acR3
  have hxnot : x ∉ s' := fun hx' => amE (j8 ⟨hxs, hx'⟩)
  let U := {y | δ < |A y|} ∩ s'ᶜ
  have hU : IsOpen U := (isOpen_lt continuous_const hA.abs).inter hs'.isOpen_compl
  have hxU : x ∈ U := ⟨hxδ, hxnot⟩
  have aE3 {V : Set E} (h : x ∈ closure (S ∩ V)) :
      x ∈ closure ((H '' (s ∪ d)) ∩ V) := by
    apply closure_mono _ (hU.inter_closure ⟨hxU, h⟩)
    intro y hy
    have hys : y ∈ s := (hunion.symm.subset hy.2.1).resolve_right hy.1.2
    exact ⟨⟨y, Or.inl hys, hfix y hy.1.1.le⟩, hy.2.2⟩
  exact ⟨aE3 hlo, aE3 hhi⟩
end Homeomorph
end
section
open Set
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qa F]
theorem rJz
    {B : Set E} {T : Set F} {lower upper : E → ℝ}
    (C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)} ≃ₜ T)
    (A : F → ℝ) (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)}) :
    (lower (p : E × ℝ).1 < (p : E × ℝ).2 →
      (C p : F) ∈ closure (T ∩ {y | A y < A (C p)})) ∧
    ((p : E × ℝ).2 < upper (p : E × ℝ).1 →
      (C p : F) ∈ closure (T ∩ {y | A (C p) < A y})) := by
  let I := Icc (lower (p : E × ℝ).1) (upper (p : E × ℝ).1)
  let zc : I := ⟨(p : E × ℝ).2, p.property.2⟩
  let P : I → {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)} :=
    fun z => ⟨((p : E × ℝ).1, z), p.property.1, z.property⟩
  let f : I → F := fun z => C (P z)
  have hP : Qf P :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hf : Qf f := continuous_subtype_val.comp (C.continuous.comp hP)
  have hfc : f zc = (C p : F) := rfl
  constructor
  · intro hlo
    let V : Set I := {z | (z : ℝ) < (p : E × ℝ).2}
    have himage : (Subtype.val : I → ℝ) '' V =
        Ico (lower (p : E × ℝ).1) (p : E × ℝ).2 := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.property.1, hw⟩
      · intro hz
        exact ⟨⟨z, hz.1, hz.2.le.trans p.property.2.2⟩, hz.2, rfl⟩
    have hz : zc ∈ closure V := by
      rw [closure_subtype, himage, closure_Ico hlo.ne]
      exact ⟨hlo.le, le_rfl⟩
    rw [← hfc]
    apply hf.continuousWithinAt.mem_closure hz
    intro z hz
    refine ⟨(C (P z)).property, ?_⟩
    change A (C (P z)) < A (C p)
    rw [ju (P z), ju p]
    exact hz
  · intro hhi
    let V : Set I := {z | (p : E × ℝ).2 < (z : ℝ)}
    have himage : (Subtype.val : I → ℝ) '' V =
        Ioc (p : E × ℝ).2 (upper (p : E × ℝ).1) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hw, w.property.2⟩
      · intro hz
        exact ⟨⟨z, p.property.2.1.trans hz.1.le, hz.2⟩, hz.1, rfl⟩
    have hz : zc ∈ closure V := by
      rw [closure_subtype, himage, closure_Ioc hhi.ne]
      exact ⟨le_rfl, hhi.le⟩
    rw [← hfc]
    apply hf.continuousWithinAt.mem_closure hz
    intro z hz
    refine ⟨(C (P z)).property, ?_⟩
    change A (C p) < A (C (P z))
    rw [ju p, ju (P z)]
    exact hz
end Homeomorph
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem acV8 (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {q : E}
    (hq : q ∈ closure ((K.space ∩ {x | A x = 0}) \ {q})) :
    let ι := {s : Finset E | s ∈ K.faces ∧ s.card = 3 ∧
      ∃ x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, x ≠ q}
    (⋃ i : ι, convexHull ℝ (i.val : Set E) ∩ {x | A x = 0}) =
      K.space ∩ {x | A x = 0} := by
  classical
  let ι := {s : Finset E | s ∈ K.faces ∧ s.card = 3 ∧
    ∃ x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, x ≠ q}
  have hfinite : {s : Finset E | s ∈ K.faces ∧ s.card = 3 ∧
      ∃ x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, x ≠ q}.Finite :=
    hK.subset fun _ hs => hs.1
  let : Fintype ι := hfinite.fintype
  let B : Set E := ⋃ i : ι, convexHull ℝ (i.val : Set E) ∩ {x | A x = 0}
  have hB : B ⊆ K.space ∩ {x | A x = 0} := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨K.convexHull_subset_space i.property.1 hi.1, hi.2⟩
  have bQN : (K.space ∩ {x | A x = 0}) \ {q} ⊆ B := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx.1.1
    obtain ⟨t, ht, htc, hst⟩ := hpure s hs
    have hxt : x ∈ convexHull ℝ (t : Set E) ∩ {x | A x = 0} :=
      ⟨convexHull_mono hst hxs, hx.1.2⟩
    let i : ι := ⟨t, ht, htc, x, hxt, hx.2⟩
    exact mem_iUnion.mpr ⟨i, hxt⟩
  have hclosed : IsClosed B := by
    apply isClosed_iUnion_of_finite
    intro i
    exact ((i.val.finite_toSet.isCompact_convexHull ℝ).inter_right
      (isClosed_eq A.continuous_of_finiteDimensional continuous_const)).isClosed
  have hqB : q ∈ B := (closure_minimal bQN hclosed) hq
  exact Subset.antisymm hB (fun x hx => by
    by_cases hxq : x = q
    · exact hxq.symm ▸ hqB
    · exact bQN ⟨hx, hxq⟩)
end Geometry.SimplicialComplex
end
section
open Set
theorem acVm {V E : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V E]
    (L : E →ᵃ[ℝ] ℝ) {a b c : E} (hab : L a < L b) (hcb : L c < L b)
    (hinter : affineSegment ℝ a b ∩ affineSegment ℝ b c ⊆ {b}) :
    Qn ℝ ![a, b, c] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro h
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · have hb := h.map L
    rcases le_total (L a) (L c) with hac | hca
    · exact (not_le_of_gt hcb) ((wbtw_iff_of_le hac).mp hb).2
    · exact (not_le_of_gt hab) ((wbtw_iff_of_le hca).mp hb.symm).2
  · have j3r : c = b := hinter ⟨h.symm, right_mem_affineSegment ℝ b c⟩
    exact (ne_of_lt hcb) (congrArg L j3r)
  · have hab' : a = b := hinter ⟨left_mem_affineSegment ℝ a b, h.symm⟩
    exact (ne_of_lt hab) (congrArg L hab')
namespace Polygon
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
private theorem rK0 (i : Fin (n + 3)) : finRotate (n + 3) i ≠ i := by
  rw [finRotate_apply]
  intro h
  have h1 : (1 : Fin (n + 3)) = 0 := add_left_cancel
    (show i + 1 = i + 0 by simpa only [add_zero] using h)
  have hval := congrArg Fin.val h1
  change 1 % (n + 3) = 0 at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  exact Nat.one_ne_zero hval
private theorem acVn (i : Fin (n + 3)) :
    finRotate (n + 3) (finRotate (n + 3) i) ≠ i := by
  simp only [finRotate_apply, add_assoc]
  intro h
  have h2 : (1 : Fin (n + 3)) + 1 = 0 := add_left_cancel
    (show i + (1 + 1) = i + 0 by simpa only [add_zero] using h)
  have hval := congrArg Fin.val h2
  change (1 % (n + 3) + 1 % (n + 3)) % (n + 3) = 0 at hval
  rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3)] at hval
  norm_num only [Nat.reduceAdd] at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega
theorem i4F (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) (i : Fin (n + 3)) :
    P.edgeSet ℝ i ∩ P.edgeSet ℝ (finRotate (n + 3) i) = {P (finRotate (n + 3) i)} := by
  have h20 := hinj.ne (acVn i)
  have aeu : (P.aq4 i : Set E) ∩
      P.aq4 (finRotate (n + 3) i) = {P (finRotate (n + 3) i)} := by
    ext x
    simp only [aq4, Finset.coe_pair, mem_inter_iff, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h | h⟩
      · exact h
      · exact (h20 h.symm).elim
      · rfl
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, Or.inl rfl⟩
  apply Subset.antisymm
  · simpa only [aeu, convexHull_singleton] using hP i (finRotate (n + 3) i)
  · rintro x rfl
    exact ⟨right_mem_affineSegment ℝ _ _, left_mem_affineSegment ℝ _ _⟩
theorem acVo (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (L : E →ᵃ[ℝ] ℝ) (i : Fin (n + 3))
    (hmax : ∀ j, j ≠ i → L (P j) < L (P i)) :
    Qn ℝ
      ![P ((finRotate (n + 3)).symm i), P i, P (finRotate (n + 3) i)] := by
  have aeH : (finRotate (n + 3)).symm i ≠ i := by
    intro h
    exact rK0 i (by simpa only [Equiv.apply_symm_apply] using
      (congrArg      (finRotate (n + 3)) h).symm)
  apply acVm L (hmax _ aeH)
    (hmax _ (rK0 i))
  simpa only [edgeSet, Equiv.apply_symm_apply] using
    (P.i4F hP hinj ((finRotate (n + 3)).symm i)).subset
theorem rKC (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) :
    ∃ (L : E →ₗ[ℝ] ℝ) (i : Fin (n + 3)),
      Function.Injective (fun j => L (P j)) ∧
      (∀ j, j ≠ i → L (P j) < L (P i)) ∧
      Qn ℝ
        ![P ((finRotate (n + 3)).symm i), P i, P (finRotate (n + 3) i)] := by
  obtain ⟨L, i, hL, hi⟩ := P.acRk hinj
  exact ⟨L, i, hL, hi, P.acVo hP hinj L.toAffineMap i hi⟩
end Polygon
end
section
open Set
namespace Polygon
variable {E : Type*} {m n : ℕ}
theorem kvk (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin (m + 1)) :
    (mk (Fin.snoc u (v 0))).aq4 i.castSucc =
      (mk (Fin.append u v)).aq4 (i.castAdd (n + 1)) := by
  classical
  have alH : finRotate ((m + 1) + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  simp only [aq4, alH, Fin.snoc_castSucc,
    Fin.append_left, Fin.kuD]
theorem kvl (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin (n + 1)) :
    (mk (Fin.snoc v (u 0))).aq4 i.castSucc =
      (mk (Fin.append u v)).aq4 (Fin.natAdd (m + 1) i) := by
  classical
  have alH : finRotate ((n + 1) + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  simp only [aq4, alH, Fin.snoc_castSucc,
    Fin.append_right, Fin.kuE]
theorem g0q (u : Fin (m + 1) → E) (z : E) :
    ((mk (Fin.snoc u z)).aq4 (Fin.last (m + 1)) : Set E) = {z, u 0} := by
  classical
  simp [aq4]
variable [AddCommGroup E] [Module ℝ E]
theorem nli (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin (m + 1)) :
    (mk (Fin.snoc u (v 0))).edgeSet ℝ i.castSucc =
      (mk (Fin.append u v)).edgeSet ℝ (i.castAdd (n + 1)) := by
  rw [brM, brM, kvk]
theorem nlj (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin (n + 1)) :
    (mk (Fin.snoc v (u 0))).edgeSet ℝ i.castSucc =
      (mk (Fin.append u v)).edgeSet ℝ (Fin.natAdd (m + 1) i) := by
  rw [brM, brM, kvl]
theorem i4J (u : Fin (m + 1) → E) (z : E) :
    (mk (Fin.snoc u z)).edgeSet ℝ (Fin.last (m + 1)) = segment ℝ z (u 0) := by
  rw [brM, g0q, convexHull_pair]
theorem rK7 (u : Fin (m + 1) → E) (v : Fin (n + 1) → E) :
    (mk (Fin.snoc u (v 0))).boundary ℝ =
      (⋃ i : Fin (m + 1), (mk (Fin.append u v)).edgeSet ℝ (i.castAdd (n + 1))) ∪
        segment ℝ (u 0) (v 0) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    induction i using Fin.lastCases with
    | last =>
      right
      rwa [i4J, segment_symm] at hi
    | cast i =>
      left
      exact mem_iUnion.mpr ⟨i, (nli u v i) ▸ hi⟩
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i.castSucc, (nli u v i).symm ▸ hi⟩
    · apply mem_iUnion.mpr
      refine ⟨Fin.last (m + 1), ?_⟩
      rwa [i4J, segment_symm]
theorem rK8 (u : Fin (m + 1) → E) (v : Fin (n + 1) → E) :
    (mk (Fin.snoc v (u 0))).boundary ℝ =
      (⋃ i : Fin (n + 1), (mk (Fin.append u v)).edgeSet ℝ (Fin.natAdd (m + 1) i)) ∪
        segment ℝ (u 0) (v 0) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    induction i using Fin.lastCases with
    | last =>
      right
      rwa [i4J] at hi
    | cast i =>
      left
      exact mem_iUnion.mpr ⟨i, (nlj u v i) ▸ hi⟩
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i.castSucc, (nlj u v i).symm ▸ hi⟩
    · apply mem_iUnion.mpr
      refine ⟨Fin.last (n + 1), ?_⟩
      rwa [i4J]
theorem nlf (u : Fin (m + 1) → E) (v : Fin (n + 1) → E) :
    (mk (Fin.snoc u (v 0))).boundary ℝ ∪ (mk (Fin.snoc v (u 0))).boundary ℝ =
      (mk (Fin.append u v)).boundary ℝ ∪ segment ℝ (u 0) (v 0) := by
  rw [rK7, rK8]
  have h :
      (⋃ i : Fin (m + 1), (mk (Fin.append u v)).edgeSet ℝ (i.castAdd (n + 1))) ∪
        (⋃ i : Fin (n + 1), (mk (Fin.append u v)).edgeSet ℝ (Fin.natAdd (m + 1) i)) =
      (mk (Fin.append u v)).boundary ℝ := by
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i.castAdd (n + 1), hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Fin.natAdd (m + 1) i, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      induction i using Fin.addCases with
      | left i => exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)
      | right i => exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
  rw [union_union_union_comm, union_self, h]
end Polygon
end
section
open Set
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem IsCompact.abG9
    {C : Set E} (hC : Qk C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C)
    (e : E ≃L[ℝ] ((ℝ × ℝ) × ℝ)) {p : E} (hp : p ∈ C)
    {σ : ℝ} (hσ : σ ≠ 0) (hep : e p = ((0, σ), 0)) :
    ∃ (q : E) (ρ : ℝ), q ∈ frontier C ∧ 1 ≤ ρ ∧
      q = ρ • p ∧ e q = ((0, ρ * σ), 0) ∧ ρ * σ ≠ 0 ∧
      (p ∈ interior C → 1 < ρ) := by
  have hpne : p ≠ 0 := by
    intro hp0
    have h := hep
    rw [hp0, map_zero] at h
    have hσ0 : (0 : ℝ) = σ := congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2) h
    exact hσ hσ0.symm
  obtain ⟨q, hq, t, ht, hpq⟩ := hC.fxN hcv hzero hp hpne
  have hρ : 1 ≤ t⁻¹ := (one_le_inv₀ ht.1).mpr ht.2
  have hqeq : q = t⁻¹ • p := by rw [hpq, inv_smul_smul₀ ht.1.ne']
  have heq : e q = ((0, t⁻¹ * σ), 0) := by
    rw [hqeq, map_smul, hep]
    ext <;> simp
  refine ⟨q, t⁻¹, hq, hρ, hqeq, heq, mul_ne_zero (inv_ne_zero ht.1.ne') hσ, ?_⟩
  intro aMk
  apply lt_of_le_of_ne hρ
  intro ide
  have hqp : q = p := by rw [hqeq, ← ide, one_smul]
  exact hq.2 (hqp.symm ▸ aMk)
end
section
open Set Metric
namespace Homeomorph
theorem ac4W
    {E F X Y A B : Type*}
    [Qb E] [Qd ℝ E] [ProperSpace E] [Nontrivial E]
    [Qb F] [Qd ℝ F] [ProperSpace F] [Nontrivial F]
    [Qa X] [Qa Y] [Qa A] [Qa B]
    (iA : A → X) (iB : B → Y)
    (hX : X ≃ₜ closedBall (0 : E) 1) (hY : Y ≃ₜ closedBall (0 : F) 1)
    (hA : A ≃ₜ sphere (0 : E) 1) (hB : B ≃ₜ sphere (0 : F) 1)
    (hXA : ∀ a, hX (iA a) = ⟨hA a, sphere_subset_closedBall (hA a).property⟩)
    (hYB : ∀ b, hY (iB b) = ⟨hB b, sphere_subset_closedBall (hB b).property⟩)
    (e : A ≃ₜ B) : ∃ f : X ≃ₜ Y, ∀ a, f (iA a) = iB (e a) := by
  let es := hA.symm.trans (e.trans hB)
  let f := hX.trans (es.nk5.trans hY.symm)
  refine ⟨f, ?_⟩
  intro a
  apply hY.injective
  change hY (hY.symm (es.nk5 (hX (iA a)))) = hY (iB (e a))
  rw [hY.apply_symm_apply, hXA, hYB, acT6]
  apply Subtype.ext
  change (hB (e (hA.symm (hA a))) : F) = (hB (e a) : F)
  rw [hA.symm_apply_apply]
end Homeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qd ℝ E]
  [Qb F] [Qd ℝ F] [FiniteDimensional ℝ F]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
  {f : E → F} {g : F → E}
theorem n9.acXS (hf : K.n9 f)
    (hleft : LeftInvOn g f K.space)
    (q7 : ∀ t ∈ L.faces, ∃ s ∈ K.faces, f '' (s : Set E) = (t : Set F)) :
    L.n9 g := by
  intro t ht
  obtain ⟨s, hs, hst⟩ := q7 t ht
  obtain ⟨a, ha⟩ := (L.indep ht).eBT g
  obtain ⟨b, hb⟩ := hf s hs
  have hab : EqOn (a.toAffineMap.comp b.toAffineMap) (AffineMap.id ℝ E) (s : Set E) := by
    intro x hx
    change a (b x) = x
    rw [← hb (subset_convexHull ℝ _ hx)]
    exact (ha (hst ▸ mem_image_of_mem f hx)).trans (hleft (K.subset_space hs hx))
  have hab' := AffineMap.eqOn_affineSpan hab
  refine ⟨a, fun y hy => ?_⟩
  have hy' : y ∈ f '' convexHull ℝ (s : Set E) := by
    rw [hf.image_convexHull hs, hst]
    exact hy
  obtain ⟨x, hx, rfl⟩ := hy'
  have heq : a (f x) = x := by
    rw [hb hx]
    exact hab' (convexHull_subset_affineSpan _ hx)
  exact (hleft (convexHull_subset_space hs hx)).trans heq.symm
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {K E ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E]
theorem kjR (C D J : SimplicialComplex K E)
    (hJC : J ≤ C) (hJD : J ≤ D) (hinter : C.space ∩ D.space ⊆ J.space)
    {s t : Finset E} (hs : s ∈ C.faces) (ht : t ∈ D.faces) :
    convexHull K (s : Set E) ∩ convexHull K (t : Set E) ⊆
      convexHull K ((s : Set E) ∩ t) := by
  classical
  rintro x ⟨hxs, hxt⟩
  obtain ⟨j, hj, hxj⟩ := mem_space_iff.mp
    (hinter ⟨C.convexHull_subset_space hs hxs, D.convexHull_subset_space ht hxt⟩)
  have hsj := C.inter_subset_convexHull hs (hJC hj) ⟨hxs, hxj⟩
  have htj := D.inter_subset_convexHull ht (hJD hj) ⟨hxt, hxj⟩
  have heq := (J.indep hj).convexHull_inter
    (t₁ := s ∩ j) (t₂ := t ∩ j) Finset.inter_subset_right Finset.inter_subset_right
  simp only [Finset.coe_inter] at heq
  have hx : x ∈ convexHull K (((s : Set E) ∩ j) ∩ ((t : Set E) ∩ j)) := by
    rw [heq]
    exact ⟨hsj, htj⟩
  have hsub : (((s : Set E) ∩ j) ∩ ((t : Set E) ∩ j)) ⊆ (s : Set E) ∩ t :=
    fun _ h => ⟨h.1.1, h.2.1⟩
  exact convexHull_mono hsub hx
omit [IsStrictOrderedRing K]
def c4y (C : ι → SimplicialComplex K E)
    (mD : ∀ i j, ∀ s ∈ (C i).faces, ∀ t ∈ (C j).faces,
      convexHull K (s : Set E) ∩ convexHull K (t : Set E) ⊆
        convexHull K ((s : Set E) ∩ t)) : SimplicialComplex K E where
  faces := ⋃ i, (C i).faces
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact ⟨(C i).nonempty_of_mem_faces hi,
      fun t hts ht => mem_iUnion.mpr ⟨i, (C i).down_closed hi hts ht⟩⟩
  indep := by
    intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact (C i).indep hi
  inter_subset_convexHull := by
    intro s t hs ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht
    exact mD i j s hi t hj
variable (C : ι → SimplicialComplex K E)
  (mD : ∀ i j, ∀ s ∈ (C i).faces, ∀ t ∈ (C j).faces,
    convexHull K (s : Set E) ∩ convexHull K (t : Set E) ⊆
      convexHull K ((s : Set E) ∩ t))
theorem kqB :
    (c4y C mD).faces = ⋃ i, (C i).faces := rfl
theorem kcO (i : ι) : C i ≤ c4y C mD := by
  intro s hs
  exact mem_iUnion.mpr ⟨i, hs⟩
theorem eBK :
    (c4y C mD).space = ⋃ i, (C i).space := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨i, mem_space_iff.mpr ⟨s, hi, hxs⟩⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hi
    exact mem_space_iff.mpr ⟨s, mem_iUnion.mpr ⟨i, hs⟩, hxs⟩
theorem kc3 [Finite ι] (hC : ∀ i, (C i).faces.Finite) :
    (c4y C mD).faces.Finite := finite_iUnion hC
end Geometry.SimplicialComplex
end
section
open Set
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem AffineIndependent.acYE
    {s t : Finset E} (hs : Qn ℝ ((↑) : s → E))
    (ht : Qg ℝ ((↑) : t → E))
    (hsub : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    Qg ℝ ((↑) : s → E) := by
  obtain ⟨L, hL⟩ := ht.nlR
  exact hs.njn L one_ne_zero
    (fun v => hL v (hsub (subset_convexHull ℝ _ v.property)))
namespace Geometry.SimplicialComplex
theorem kbH
    (J K : SimplicialComplex ℝ E)
    (hK : ∀ t ∈ K.faces, Qg ℝ ((↑) : t → E))
    (q7 : ∀ s ∈ J.faces, ∃ t ∈ K.faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    ∀ s ∈ J.faces, Qg ℝ ((↑) : s → E) := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := q7 s hs
  exact (J.indep hs).acYE (hK t ht) hst
theorem aqi.i4s
    {J K : SimplicialComplex ℝ E} (hJK : J.aqi K)
    (hK : ∀ t ∈ K.faces, Qg ℝ ((↑) : t → E)) :
    ∀ s ∈ J.faces, Qg ℝ ((↑) : s → E) :=
  J.kbH K hK hJK.bDU
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace AffineBasis
variable {ι E : Type*} [Finite ι] [Qq ι]
  [Qb E] [Qd ℝ E]
theorem m6W (b : AffineBasis ι ℝ E)
    (i : ι) (q : E) (kL : affineSpan ℝ (range (Function.update b i q)) = ⊤) :
    b.coord i q ≠ 0 := by
  intro hzero
  let S := affineSpan ℝ (b '' {j | j ≠ i})
  have hq : q ∈ S := (b.rL5 _ q).mpr (by
    intro j hj
    have hji : j = i := by simpa using hj
    simpa only [hji] using hzero)
  have hspan : affineSpan ℝ (range (Function.update b i q)) ≤ S := by
    apply affineSpan_le.mpr
    rintro _ ⟨j, rfl⟩
    change Function.update b i q j ∈ S
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
      exact hq
    · rw [Function.update_of_ne hji]
      exact subset_affineSpan ℝ _ (mem_image_of_mem b hji)
  have hbi : b i ∈ S := hspan (by rw [kL]; trivial)
  have hz := b.gcs (s := {j | j ≠ i})
    (i := i) (by simp) hbi
  simp at hz
theorem m6V (b : AffineBasis ι ℝ E)
    (i : ι) (q x : E) (hqi : b.coord i q ≠ 0)
    (hxi : b.coord i x = 0) (hx : ∀ j, j ≠ i → 0 < b.coord j x)
    (hinter : ∀ y ∈ convexHull ℝ (range b) ∩
      convexHull ℝ (range (Function.update b i q)), b.coord i y = 0) :
    b.coord i q < 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℝ E := b.finiteDimensional
  rcases lt_or_gt_of_ne hqi with hneg | hpos
  · exact hneg
  exfalso
  let V : Set ℝ := {t | ∀ j ∈ Finset.univ.erase i,
    0 < b.coord j (AffineMap.lineMap x q t)}
  have hV : IsOpen V := by
    have he : V = ⋂ j ∈ Finset.univ.erase i,
        {t | 0 < b.coord j (AffineMap.lineMap x q t)} := by
      ext t
      simp only [V, mem_ofPred_eq, mem_iInter]
    rw [he]
    exact isOpen_biInter_finset (fun j _ => isOpen_lt continuous_const
      ((continuous_barycentric_coord b j).comp AffineMap.lineMap_continuous))
  have hzV : 0 ∈ V := by
    intro j hj
    simpa only [AffineMap.lineMap_apply_zero] using hx j (Finset.ne_of_mem_erase hj)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzV)
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht : 0 < t := lt_min (half_pos hδ) (by norm_num)
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have ht1 : t ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have htV : t ∈ V := hball (by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht] using htδ)
  let y := AffineMap.lineMap x q t
  have hyi : b.coord i y = t * b.coord i q := by
    change b.coord i (AffineMap.lineMap x q t) = _
    rw [AffineMap.apply_lineMap]
    simp only [hxi, AffineMap.lineMap_apply,
      vsub_eq_sub, vadd_eq_add, sub_zero, add_zero, smul_eq_mul]
  have aZ5 : y ∈ convexHull ℝ (range b) := by
    rw [b.convexHull_eq_nonneg_coord]
    intro j
    by_cases hji : j = i
    · subst j
      exact hyi ▸ (mul_pos ht hpos).le
    · exact (htV j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)).le
  have aUm : x ∈ convexHull ℝ (range (Function.update b i q)) := by
    apply b.rLT i q x hqi
    · simp only [hxi, zero_div, le_refl]
    · intro j hji
      simpa only [hxi, zero_div, zero_mul, sub_zero] using (hx j hji).le
  have cEW : q ∈ convexHull ℝ (range (Function.update b i q)) :=
    subset_convexHull ℝ _ ⟨i, Function.update_self i q b⟩
  have e0F : y ∈ convexHull ℝ (range (Function.update b i q)) :=
    (convex_convexHull ℝ _).lineMap_mem aUm cEW ⟨ht.le, ht1⟩
  have hz := hinter y ⟨aZ5, e0F⟩
  rw [hyi] at hz
  exact (mul_pos ht hpos).ne' hz
theorem acXr (b : AffineBasis ι ℝ E)
    (i : ι) (q x : E) (kL : affineSpan ℝ (range (Function.update b i q)) = ⊤)
    (hxi : b.coord i x = 0) (hx : ∀ j, j ≠ i → 0 < b.coord j x)
    (hinter : ∀ y ∈ convexHull ℝ (range b) ∩
      convexHull ℝ (range (Function.update b i q)), b.coord i y = 0) :
    x ∈ interior (convexHull ℝ (range b) ∪
      convexHull ℝ (range (Function.update b i q))) :=
  b.acXx i q x
    (b.m6V i q x
      (b.m6W i q kL) hxi hx hinter) hxi hx
end AffineBasis
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qd ℝ E]
  [Qb F] [Qd ℝ F]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
private theorem rL4 {f : E → F}
    (q7 : ∀ s ∈ K.faces, ∃ t ∈ L.faces, f '' (s : Set E) ⊆ (t : Set F)) :
    MapsTo f K.vertices L.vertices := by
  intro x hx
  obtain ⟨t, ht, hst⟩ := q7 {x} hx
  exact L.down_closed ht
    (Finset.singleton_subset_iff.mpr (hst ⟨x, by simp, rfl⟩)) (Finset.singleton_nonempty _)
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem gWJ (K : SimplicialComplex ℝ E)
    (L : SimplicialComplex ℝ F) (hK : K.faces.Finite) (v : E → F) (w : F → E)
    (hv : ∀ s ∈ K.faces, ∃ t ∈ L.faces, v '' (s : Set E) ⊆ (t : Set F))
    (hw : ∀ t ∈ L.faces, ∃ s ∈ K.faces, w '' (t : Set F) ⊆ (s : Set E))
    (hleft : LeftInvOn w v K.vertices) (hright : RightInvOn w v L.vertices) :
    ∃ (f : E → F) (g : F → E) (e : K.space ≃ₜ L.space),
      K.n9 f ∧ L.n9 g ∧
      EqOn f v K.vertices ∧ EqOn g w L.vertices ∧
      (∀ x : K.space, (e x : F) = f x) ∧
      (∀ y : L.space, (e.symm y : E) = g y) := by
  obtain ⟨f, hf, hfv⟩ := K.cMj v
  obtain ⟨g, hg, hgw⟩ := L.cMj w
  have gfA : ∀ s ∈ K.faces, ∃ t ∈ L.faces, f '' (s : Set E) ⊆ (t : Set F) := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hv s hs
    have hvS : (s : Set E) ⊆ K.vertices := by
      rw [vertices_eq]
      exact subset_biUnion_of_mem hs
    exact ⟨t, ht, ((hfv.mono hvS).image_eq).subset.trans hst⟩
  have gfB : ∀ t ∈ L.faces, ∃ s ∈ K.faces, g '' (t : Set F) ⊆ (s : Set E) := by
    intro t ht
    obtain ⟨s, hs, hts⟩ := hw t ht
    have hwT : (t : Set F) ⊆ L.vertices := by
      rw [vertices_eq]
      exact subset_biUnion_of_mem ht
    exact ⟨s, hs, ((hgw.mono hwT).image_eq).subset.trans hts⟩
  have acYj := rL4 gfA
  have acYk := rL4 gfB
  have hgf : LeftInvOn g f K.space :=
    (hf.f98 hg gfA).c5b
      (K.wY (ContinuousAffineMap.id ℝ E)) fun x hx => by
        change g (f x) = x
        rw [hgw (acYj hx), hfv hx]
        exact hleft hx
  have hfg : RightInvOn g f L.space :=
    (hg.f98 hf gfB).c5b
      (L.wY (ContinuousAffineMap.id ℝ F)) fun y hy => by
        change f (g y) = y
        rw [hfv (acYk hy), hgw hy]
        exact hright hy
  have hbij : BijOn f K.space L.space :=
    ⟨hf.iXW gfA, hgf.injOn,
      fun y hy => ⟨g y, hg.iXW gfB hy, hfg hy⟩⟩
  let e := hf.acWz hK hbij
  refine ⟨f, g, e, hf, hg, hfv, hgw, fun _ => rfl, ?_⟩
  intro y
  have hval : f (e.symm y) = (y : F) :=
    congrArg Subtype.val (e.apply_symm_apply y)
  exact (hgf (e.symm y).property).symm.trans (congrArg g hval)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qd ℝ E]
  [Qb F] [Qd ℝ F]
  {K : SimplicialComplex ℝ E}
private theorem kvI (Q : E →L[ℝ] F) (s : Set E) :
    Q '' convexHull ℝ s = convexHull ℝ (Q '' s) := by
  simpa only [LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe] using
    Q.toLinearMap.toAffineMap.image_convexHull s
theorem rL8 (Q : E →L[ℝ] F) {s : Finset E}
    (hlin : Qg ℝ ((↑) : s → E))
    (hQ : InjOn Q (Submodule.span ℝ (s : Set E))) :
    Qg ℝ ((↑) : ↥(Q '' (s : Set E)) → F) := by
  have hs : LinearIndepOn ℝ id (s : Set E) := hlin
  have hmap := hs.map_injOn Q.toLinearMap
    (by simpa only [image_id, ContinuousLinearMap.coe_coe] using hQ)
  simpa only [LinearIndepOn, Function.comp_def, id_eq, ContinuousLinearMap.coe_coe]
    using hmap.id_image
noncomputable def i3R (K : SimplicialComplex ℝ E)
    (hlin : ∀ s ∈ K.faces, Qg ℝ ((↑) : s → E))
    (Q : E →L[ℝ] F) (hspan : ∀ s ∈ K.faces, InjOn Q (Submodule.span ℝ (s : Set E)))
    (hinj : InjOn Q K.space) : SimplicialComplex ℝ F := by
  classical
  refine { K.toPreAbstractSimplicialComplex.map Q with
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro _ ⟨s, hs, rfl⟩
    have h := rL8 Q (hlin s hs) (hspan s hs)
    change Qn ℝ ((↑) : ↥((s.image Q : Finset F) : Set F) → F)
    rw [Finset.coe_image]
    exact h.affineIndependent
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ x ⟨hxs, hxt⟩
    simp only [Finset.coe_image] at hxs hxt ⊢
    rw [← kvI] at hxs hxt
    obtain ⟨y, hy, hyx⟩ := hxs
    obtain ⟨z, hz, hzx⟩ := hxt
    have he : y = z := hinj (convexHull_subset_space hs hy)
      (convexHull_subset_space ht hz) (hyx.trans hzx.symm)
    have i4U := K.inter_subset_convexHull hs ht ⟨hy, he.symm ▸ hz⟩
    have aIa : x ∈ convexHull ℝ (Q '' ((s : Set E) ∩ t)) := by
      rw [← kvI]
      exact ⟨y, i4U, hyx⟩
    apply convexHull_mono (s := Q '' ((s : Set E) ∩ t)) ?_ aIa
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu.1, rfl⟩, ⟨u, hu.2, rfl⟩⟩
theorem kue [Qq F]
    (hlin : ∀ s ∈ K.faces, Qg ℝ ((↑) : s → E))
    (Q : E →L[ℝ] F) (hspan : ∀ s ∈ K.faces, InjOn Q (Submodule.span ℝ (s : Set E)))
    (hinj : InjOn Q K.space) :
    (K.i3R hlin Q hspan hinj).faces =
      (fun s : Finset E => s.image Q) '' K.faces := by
  classical
  change (fun s : Finset E => @Finset.image E F (Classical.decEq F) Q s) '' K.faces = _
  congr 1
  funext s
  ext x
  simp only [Finset.mem_image]
theorem acKo
    (hlin : ∀ s ∈ K.faces, Qg ℝ ((↑) : s → E))
    (Q : E →L[ℝ] F) (hspan : ∀ s ∈ K.faces, InjOn Q (Submodule.span ℝ (s : Set E)))
    (hinj : InjOn Q K.space) {t : Finset F} (ht : t ∈ (K.i3R hlin Q hspan hinj).faces) :
    Qg ℝ ((↑) : t → F) := by
  classical
  rw [kue] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  change Qg ℝ ((↑) : ↥((s.image Q : Finset F) : Set F) → F)
  rw [Finset.coe_image]
  exact rL8 Q (hlin s hs) (hspan s hs)
theorem acKp
    (hlin : ∀ s ∈ K.faces, Qg ℝ ((↑) : s → E))
    (Q : E →L[ℝ] F) (hspan : ∀ s ∈ K.faces, InjOn Q (Submodule.span ℝ (s : Set E)))
    (hinj : InjOn Q K.space) :
    (K.i3R hlin Q hspan hinj).space = Q '' K.space := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy
    rw [kue] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    rw [Finset.coe_image, ← kvI] at hyt
    obtain ⟨x, hx, hxy⟩ := hyt
    exact ⟨x, convexHull_subset_space hs hx, hxy⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    apply convexHull_subset_space (s := s.image Q)
      (show s.image Q ∈ (K.i3R hlin Q hspan hinj).faces from
        (kue hlin Q hspan hinj) ▸ mem_image_of_mem _ hs)
    rw [Finset.coe_image, ← kvI]
    exact mem_image_of_mem Q hxs
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace Homeomorph
variable {E : Type*} [Qb E] [Qd ℝ E]
noncomputable def cdI : E ≃ₜ ball (0 : E) 2 :=
  (Homeomorph.Set.univ E).symm.trans
    (OpenPartialHomeomorph.aU7.toHomeomorphSourceTarget)
theorem rLE (x : E) : (cdI x : E) = NormedSpace.aU7 x := rfl
theorem rLJ (g : E ≃ₜ E) {C : ℝ}
    (hC : ∀ x, ‖g x - x‖ ≤ C) (y : ball (0 : E) 2) :
    ‖(cdI (g (cdI.symm y)) : E) - y‖ ≤ 2 * C * max (2 - ‖(y : E)‖) 0 := by
  let x := (cdI : E ≃ₜ ball (0 : E) 2).symm y
  have he : NormedSpace.aU7 x = (y : E) :=
    congrArg Subtype.val ((cdI : E ≃ₜ ball (0 : E) 2).apply_symm_apply y)
  have hy : 0 < 2 - ‖(y : E)‖ := sub_pos.mpr (mem_ball_zero_iff.mp y.property)
  change ‖NormedSpace.aU7 (g x) - (y : E)‖ ≤ _
  rw [max_eq_left hy.le, ← he, norm_sub_rev]
  exact (NormedSpace.rGi x (g x)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev] using hC x)
        (by norm_num)) (by rw [he]; exact hy.le))
noncomputable def nlM (g : E ≃ₜ E) {C : ℝ}
    (hC : ∀ x, ‖g x - x‖ ≤ C) : E ≃ₜ E := by
  let e := ((cdI : E ≃ₜ ball (0 : E) 2).symm.trans g).trans cdI
  refine e.acIu isOpen_ball
    (b := fun y => 2 * C * max (2 - ‖y‖) 0) (by fun_prop) ?_
    (rLJ g hC) ?_
  · intro y hy
    have hn : 2 ≤ ‖y‖ := by simpa only [mem_compl_iff, mem_ball_zero_iff, not_lt] using hy
    dsimp only
    rw [max_eq_right (by linarith), mul_zero]
  · have hsymm (x : E) : ‖g.symm x - x‖ ≤ C := by
      rw [norm_sub_rev]
      simpa only [g.apply_symm_apply] using hC (g.symm x)
    exact rLJ g.symm hsymm
theorem acW1 (g : E ≃ₜ E) {C : ℝ}
    (hC : ∀ x, ‖g x - x‖ ≤ C) {y : E} (hy : y ∈ ball (0 : E) 2) :
    g.nlM hC y =
      (cdI (g (cdI.symm ⟨y, hy⟩)) : E) := by
  classical
  exact Equiv.Perm.extendDomain_apply_subtype
    (((cdI : E ≃ₜ ball (0 : E) 2).symm.trans g).trans cdI).toEquiv
    (Equiv.refl (ball (0 : E) 2)) hy
theorem acW2 (g : E ≃ₜ E) {C : ℝ}
    (hC : ∀ x, ‖g x - x‖ ≤ C) {y : E} (hy : y ∉ ball (0 : E) 2) :
    g.nlM hC y = y := by
  classical
  exact Equiv.Perm.extendDomain_apply_not_subtype
    (((cdI : E ≃ₜ ball (0 : E) 2).symm.trans g).trans cdI).toEquiv
    (Equiv.refl (ball (0 : E) 2)) hy
end Homeomorph
end
section
open Set Metric
open scoped unitInterval
namespace Path
theorem acW8
    {E : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E)
    (x : ({0}ᶜ : Set E)) (p : Path x x) : p.Homotopic (.refl x) := by
  classical
  let U : Set E := {0}ᶜ
  obtain ⟨n, t, S, ht0, htn, _, hS⟩ :=
    p.acW9 isClosed_singleton.isOpen_compl
  let a : Fin (n + 2) → U := fun i => p (t i)
  have haL (i : Fin (n + 1)) : (a i.castSucc : E) ∈ S i := by
    simpa only [Path.source] using (hS i).2.2 0
  have haR (i : Fin (n + 1)) : (a i.succ : E) ∈ S i := by
    simpa only [Path.target] using (hS i).2.2 1
  have acW (i : Fin (n + 1)) :
      segment ℝ (a i.castSucc : E) (a i.succ : E) ⊆ U :=
    ((hS i).1.segment_subset (haL i) (haR i)).trans (hS i).2.1
  obtain ⟨y, hy0, hy⟩ := Submodule.acJg hdim
    (fun i : Fin (n + 2) × Fin (n + 2) => (a i.1 : E))
    (fun i : Fin (n + 2) × Fin (n + 2) => (a i.2 : E))
  let Y : U := ⟨y, hy0⟩
  have ads (i : Fin (n + 2)) : segment ℝ y (a i : E) ⊆ U := by
    have u6 : (0 : E) ∉ segment ℝ (a i : E) (a i : E) := by
      rw [segment_same]
      intro hzero
      exact (a i).property (mem_singleton_iff.mp hzero).symm
    have adp := rF7
      u6 (hy (i, i))
    have hzero : (0 : E) ∉ segment ℝ y (a i : E) := by
      rw [show ({y, (a i : E), (a i : E)} : Set E) = {y, (a i : E)} by
        ext z
        simp, convexHull_pair] at adp
      exact adp
    intro z hz
    change z ≠ 0
    intro hz0
    exact hzero (hz0 ▸ hz)
  let r : (i : Fin (n + 2)) → Path Y (a i) :=
    fun i => Path.cU9 U Y (a i) (ads i)
  let T : Fin (n + 1) → Set E :=
    fun i => convexHull ℝ ({y, (a i.castSucc : E), (a i.succ : E)} : Set E)
  have hTU (i : Fin (n + 1)) : T i ⊆ U := by
    have hzero : (0 : E) ∉ T i := rF7
      (fun hz => acW i hz rfl) (hy (i.castSucc, i.succ))
    intro z hz
    change z ≠ 0
    intro hz0
    exact hzero (hz0 ▸ hz)
  have hTy (i : Fin (n + 1)) : y ∈ T i := subset_convexHull ℝ _ (by simp)
  have hTL (i : Fin (n + 1)) : (a i.castSucc : E) ∈ T i :=
    subset_convexHull ℝ _ (by simp)
  have hTR (i : Fin (n + 1)) : (a i.succ : E) ∈ T i :=
    subset_convexHull ℝ _ (by simp)
  have aiE (i : Fin (n + 1)) :
      (p.subpath (t i.castSucc) (t i.succ)).Homotopic
        ((r i.castSucc).symm.trans (r i.succ)) := by
    let e := Path.cU9 U (a i.castSucc) (a i.succ) (acW i)
    have fO : (p.subpath (t i.castSucc) (t i.succ)).Homotopic e :=
      Path.e2J (hS i).1 (hS i).2.1 _ _ (hS i).2.2
        (fun u => Path.f6S (hS i).1 _ _ _ (haL i) (haR i) u)
    refine fO.trans (Path.e2J (convex_convexHull ℝ _)
      (hTU i) _ _ ?_ ?_)
    · intro u
      exact Path.f6S (convex_convexHull ℝ _) _ _ _ (hTL i) (hTR i) u
    · intro u
      have hu : ((r i.castSucc).symm.trans (r i.succ)) u ∈
          range (r i.castSucc) ∪ range (r i.succ) := by
        rw [← Path.symm_range (r i.castSucc), ← Path.trans_range]
        exact mem_range_self u
      rcases hu with ⟨v, hv⟩ | ⟨v, hv⟩
      · rw [← hv]
        exact Path.f6S (convex_convexHull ℝ _) _ _ _ (hTy i) (hTL i) v
      · rw [← hv]
        exact Path.f6S (convex_convexHull ℝ _) _ _ _ (hTy i) (hTR i) v
  have ate := Path.Homotopic.acXa a Y r
    (fun i => p.subpath (t i.castSucc) (t i.succ)) aiE
  have e3p := Path.Homotopic.concat_subpath p t
  have h := e3p.symm.trans ate
  have h0 : x = a 0 := by simp [a, ht0]
  have hn : x = a (Fin.last (n + 1)) := by simp [a, htn]
  let r0 : Path Y x := (r 0).cast rfl h0
  have j6 : (r (Fin.last (n + 1))).cast rfl hn = r0 := by
    ext u
    change AffineMap.lineMap y (a (Fin.last (n + 1)) : E) (u : ℝ) =
      AffineMap.lineMap y (a 0 : E) (u : ℝ)
    rw [← hn, ← h0]
  have hleft : (p.subpath (t 0) (t (Fin.last (n + 1)))).cast h0 hn = p := by
    ext u
    simp only [Path.cast_coe, Path.subpath, Path.coe_mk_mk, ht0, htn,
      Icc.convexComb_zero_one, Function.comp_apply]
  have hright : ((r 0).symm.trans (r (Fin.last (n + 1)))).cast h0 hn =
      r0.symm.trans r0 := by
    rw [Path.cast_trans _ _ h0 rfl hn, Path.cast_symm, j6]
  have agZ := h.pathCast h0 hn
  rw [hleft, hright] at agZ
  exact agZ.trans (Path.Homotopic.symm_trans r0)
end Path
theorem acXb
    {E : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E) :
    IsSimplyConnected ({0}ᶜ : Set E) := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  constructor
  · apply isPathConnected_iff_pathConnectedSpace.mp
    apply isPathConnected_compl_singleton_of_one_lt_rank
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ E by omega)
  · exact Path.acW8 hdim
end
section
open Set
variable {E X : Type*} [Qa E] [T2Space E]
  [Qa X] [T2Space X]
theorem ContinuousOn.eBr
    {A : Set E} (hA : Qk A) {c : E × ℝ → X}
    (hc : Qj c (A ×ˢ Icc (-1 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) (au7 : ε ≤ 1) :
    closure (c '' (A ×ˢ Ioo (-ε) ε)) = c '' (A ×ˢ Icc (-ε) ε) := by
  have hsub : A ×ˢ Icc (-ε) ε ⊆ A ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hx, by constructor <;> linarith [ht.1, ht.2]⟩
  have hcl : closure (A ×ˢ Ioo (-ε) ε) = A ×ˢ Icc (-ε) ε := by
    rw [closure_prod_eq, hA.isClosed.closure_eq, closure_Ioo (by linarith : -ε ≠ ε)]
  apply le_antisymm
  · apply closure_minimal
    · exact image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
    · exact ((hA.prod isCompact_Icc).image_of_continuousOn (hc.mono hsub)).isClosed
  · rw [← hcl]
    apply ContinuousOn.image_closure
    rw [hcl]
    exact hc.mono hsub
theorem Topology.IsEmbedding.iL3
    {A : Set E} (hA : Qk A) {c : E × ℝ → X}
    (hc : Topology.IsEmbedding
      (fun z : (A ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) => c z))
    {ε : ℝ} (hε : 0 < ε) (au7 : ε ≤ 1)
    (ho : IsOpen (c '' (A ×ˢ Ioo (-ε) ε))) :
    frontier (c '' (A ×ˢ Ioo (-ε) ε)) =
      c '' (A ×ˢ {-ε}) ∪ c '' (A ×ˢ {ε}) := by
  have hcont : Qj c (A ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr hc.continuous
  have hinj : InjOn c (A ×ˢ Icc (-1 : ℝ) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hc.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hsub : A ×ˢ Icc (-ε) ε ⊆ A ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hx, by constructor <;> linarith [ht.1, ht.2]⟩
  rw [frontier, ho.interior_eq, hcont.eBr hA hε au7]
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hn⟩
    have hnot : ¬(-ε < z.2 ∧ z.2 < ε) := fun ht => hn ⟨z, ⟨hz.1, ht⟩, rfl⟩
    have heq : z.2 = -ε ∨ z.2 = ε := by
      rcases hz.2 with ⟨hl, hu⟩
      by_cases he : z.2 = -ε
      · exact Or.inl he
      · exact Or.inr (by by_contra hu'; exact hnot ⟨lt_of_le_of_ne hl (Ne.symm he),
          lt_of_le_of_ne hu hu'⟩)
    rcases heq with hl | hu
    · exact Or.inl ⟨z, ⟨hz.1, hl⟩, rfl⟩
    · exact Or.inr ⟨z, ⟨hz.1, hu⟩, rfl⟩
  · intro hx
    have hz : ∃ z ∈ A ×ˢ Icc (-ε) ε, c z = x ∧ (z.2 = -ε ∨ z.2 = ε) := by
      rcases hx with ⟨z, hz, hzx⟩ | ⟨z, hz, hzx⟩
      · exact ⟨z, ⟨hz.1, by rw [show z.2 = -ε from hz.2]; constructor <;> linarith⟩,
          hzx, Or.inl hz.2⟩
      · exact ⟨z, ⟨hz.1, by rw [show z.2 = ε from hz.2]; constructor <;> linarith⟩,
          hzx, Or.inr hz.2⟩
    obtain ⟨z, hz, rfl, j6⟩ := hz
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro ⟨w, hw, heq⟩
    have hwc : w ∈ A ×ˢ Icc (-ε) ε := ⟨hw.1, hw.2.1.le, hw.2.2.le⟩
    have hwz := hinj (hsub hwc) (hsub hz) heq
    subst w
    rcases j6 with j6 | j6 <;> linarith [hw.2.1, hw.2.2]
end
section
open Set
namespace PoincareMT.aY
theorem aanX
    {X κ : Type*} [Qa X] [T2Space X] [Finite κ]
    {R : Set X} (O : κ → Set X) (hR : Qk R)
    (hO : ∀ i, IsOpen (O i)) (hOR : ∀ i, closure (O i) ⊆ interior R)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (B : κ × Bool → Set X) (hBsub : ∀ j, B j ⊆ closure (O j.1))
    (cW : frontier (R \ ⋃ i, O i) = frontier R ∪ ⋃ j, B j) (i : κ) :
    frontier (O i) = B (i,false) ∪ B (i,true) := by
  obtain ⟨hQ,_,bd0,hinc,_⟩ := cU4 hR hO hOR hdis
  apply Subset.antisymm
  · intro x hx
    have hxC := frontier_subset_closure hx
    have hxQ : x ∈ frontier (R \ ⋃ j, O j) :=
      bd0.symm.subset (Or.inr (mem_iUnion.mpr ⟨i,hx⟩))
    rcases cW.subset hxQ with hxR | hxB
    · exact False.elim (hxR.2 (hOR i hxC))
    · obtain ⟨⟨j,b⟩,hjb⟩ := mem_iUnion.mp hxB
      have hji : j = i := by
        by_contra hne
        exact disjoint_left.mp (hdis hne) (hBsub (j,b) hjb) hxC
      subst j
      cases b
      · exact Or.inl hjb
      · exact Or.inr hjb
  · intro x hx
    have hex : ∃ b, x ∈ B (i,b) := by
      rcases hx with hx | hx
      · exact ⟨false,hx⟩
      · exact ⟨true,hx⟩
    obtain ⟨b,hb⟩ := hex
    exact (hinc i).subset ⟨hBsub (i,b) hb,hQ.isClosed.frontier_subset
      (cW.symm.subset (Or.inr (mem_iUnion.mpr ⟨(i,b),hb⟩)))⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qd ℝ E]
  [Qb F] [Qd ℝ F]
theorem aaMA
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ)
    {p : E} (hp : p ∈ closure (K.space ∩ {x | 0 < A x})) :
    ∃ s ∈ K.faces, p ∈ convexHull ℝ (s : Set E) ∧ ∃ v ∈ s, 0 < A v := by
  let T : Set (Finset E) := {s | s ∈ K.faces ∧ ∃ v ∈ s, 0 < A v}
  have hT : T.Finite := hK.subset (fun _ hs => hs.1)
  have hclosed : IsClosed (⋃ s ∈ T, convexHull ℝ (s : Set E)) :=
    hT.isClosed_biUnion (fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed)
  have hsub : K.space ∩ {x | 0 < A x} ⊆ ⋃ s ∈ T, convexHull ℝ (s : Set E) := by
    rintro x ⟨hxK, hxA⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxK
    have hpos : ∃ v ∈ s, 0 < A v := by
      by_contra! h
      have hle : convexHull ℝ (s : Set E) ⊆ {y | A y ≤ 0} :=
        convexHull_min (fun v hv => h v hv) ((convex_Iic (0 : ℝ)).affine_preimage A)
      exact (not_lt_of_ge (show A x ≤ 0 from hle hxs)) (show 0 < A x from hxA)
    exact mem_iUnion₂.mpr ⟨s, ⟨hs, hpos⟩, hxs⟩
  obtain ⟨s, hsT, hps⟩ := mem_iUnion₂.mp (closure_minimal hsub hclosed hp)
  exact ⟨s, hsT.1, hps, hsT.2⟩
theorem n9.qU2
    {K : SimplicialComplex ℝ E} {f : E → F} (hf : K.n9 f)
    (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ) (B : F →ᵃ[ℝ] ℝ)
    (hpos : ∀ v ∈ K.vertices, 0 < A v → 0 < B (f v))
    {p : E} (hp : p ∈ closure (K.space ∩ {x | 0 < A x}))
    (hzero : B (f p) = 0) :
    f p ∈ closure ((f '' K.space) ∩ {y | 0 < B y}) := by
  obtain ⟨s, hs, hps, v, hv, hvA⟩ := K.aaMA hK A hp
  have hfp : f p ∈ convexHull ℝ (f '' (s : Set E)) :=
    (hf.image_convexHull hs).subset (mem_image_of_mem f hps)
  have hfv : f v ∈ convexHull ℝ (f '' (s : Set E)) :=
    subset_convexHull ℝ _ (mem_image_of_mem f hv)
  have hvK : v ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hvB := hpos v hvK hvA
  have iJ := (convex_convexHull ℝ (f '' (s : Set E))).eB0
    B hfp hfv (by simpa only [hzero] using hvB)
  rw [hzero] at iJ
  apply closure_mono _ iJ
  rintro y ⟨hy, hyB⟩
  exact ⟨(image_mono (K.convexHull_subset_space hs)) ((hf.image_convexHull hs).symm.subset hy),
    hyB⟩
theorem n9.aaMB
    {K : SimplicialComplex ℝ E} {f : E → F} (hf : K.n9 f)
    (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ) (B : F →ᵃ[ℝ] ℝ)
    (hneg : ∀ v ∈ K.vertices, A v < 0 → B (f v) < 0)
    {p : E} (hp : p ∈ closure (K.space ∩ {x | A x < 0}))
    (hzero : B (f p) = 0) :
    f p ∈ closure ((f '' K.space) ∩ {y | B y < 0}) := by
  simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using
    hf.qU2 hK (-A) (-B)
      (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hneg)
      (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hp)
      (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hzero)
theorem n9.aaoP
    {K : SimplicialComplex ℝ E} {f : E → F} (hf : K.n9 f)
    (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ) (B : F →ᵃ[ℝ] ℝ)
    (hpos : ∀ v ∈ K.vertices, 0 < A v → 0 < B (f v))
    (hneg : ∀ v ∈ K.vertices, A v < 0 → B (f v) < 0)
    {p : E} (hp : p ∈ closure (K.space ∩ {x | A x < 0}) ∧
      p ∈ closure (K.space ∩ {x | 0 < A x}))
    (hzero : B (f p) = 0) :
    f p ∈ closure ((f '' K.space) ∩ {y | B y < 0}) ∧
      f p ∈ closure ((f '' K.space) ∩ {y | 0 < B y}) :=
  ⟨hf.aaMB hK A B hneg hp.1 hzero,
    hf.qU2 hK A B hpos hp.2 hzero⟩
end Geometry.SimplicialComplex
end
section
set_option autoImplicit true
noncomputable section
open Set amA
namespace PoincareMT.aY
variable {X Y B : Type*} [Qa X] [Qa Y] [Qa B]
def aaOT (X : Type*) [Qa X] :
    ContinuousMap.HomotopyEquiv X (X × Icc (0 : ℝ) 1) where
  toFun := ⟨fun x => (x, ⟨0, by norm_num⟩), continuous_id.prodMk continuous_const⟩
  invFun := ContinuousMap.fst
  left_inv := by rfl
  right_inv := by
    refine ⟨{
      toFun := fun z => (z.2.1, ⟨(z.1 : ℝ) * (z.2.2 : ℝ),
        mul_nonneg z.1.property.1 z.2.2.property.1,
        (mul_le_mul_of_nonneg_right z.1.property.2 z.2.2.property.1).trans
          (by simpa using z.2.2.property.2)⟩)
      continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
        (((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _)
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      apply Prod.ext
      · rfl
      · exact Subtype.ext (zero_mul _)
    · intro x
      apply Prod.ext
      · rfl
      · exact Subtype.ext (one_mul _)
theorem aaOU (H : (X × Icc (0 : ℝ) 1) ≃ₜ Y)
    (e : X ≃ₜ B) (i : C(B, Y))
    (hmark : ∀ x, H (x, ⟨0, by norm_num⟩) = i (e x)) (b : B) :
    Function.Surjective (FundamentalGroup.map i b) := by
  let E := (e.symm.toHomotopyEquiv.trans (aaOT X)).trans
    H.toHomotopyEquiv
  have hE : E.toFun = i := by
    ext x
    exact (hmark (e.symm x)).trans (congrArg i (e.apply_symm_apply x))
  subst i
  exact (FundamentalGroup.dgG E b).2
theorem aaOV (H : (X × Icc (0 : ℝ) 1) ≃ₜ Y)
    (e : X ≃ₜ B) (i : B → Y)
    (hmark : ∀ x, H (x, ⟨0, by norm_num⟩) = i (e x)) (b : B) :
    ∃ c : Qe (B × Ico (0 : ℝ) 1) Y,
      c.source = univ ∧ ∀ a, c (aeM a) = i a := by
  let j : Ico (0 : ℝ) 1 → Icc (0 : ℝ) 1 := inclusion Ico_subset_Icc_self
  have hj : Topology.IsOpenEmbedding j := by
    apply Topology.IsOpenEmbedding.inclusion
    have heq : (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' Ico 0 1 =
        {t : Icc (0 : ℝ) 1 | (t : ℝ) < 1} := by
      ext t
      simp only [mem_preimage, mem_Ico, mem_ofPred_eq, t.property.1, true_and]
    rw [heq]
    exact isOpen_lt continuous_subtype_val continuous_const
  let f : B × Ico (0 : ℝ) 1 → Y := fun z => H (e.symm z.1, j z.2)
  have hf : Topology.IsOpenEmbedding f :=
    H.isOpenEmbedding.comp (e.symm.isOpenEmbedding.prodMap hj)
  let : Nonempty (B × Ico (0 : ℝ) 1) := ⟨aeM b⟩
  refine ⟨hf.toOpenPartialHomeomorph f, rfl, ?_⟩
  intro a
  change H (e.symm a, ⟨0, _⟩) = i a
  exact (hmark (e.symm a)).trans (congrArg i (e.apply_symm_apply a))
end PoincareMT.aY
end
end
section
open Set
namespace PoincareMT.aY
theorem aasS
    {E X : Type*} [Qa E] [Zero E]
    [Qa X] [T2Space X]
    {N : Set E} {R U : Set X}
    (hUc : IsConnected U) (hUR : U ⊆ R) (hN : Qk N)
    (c : E × ℝ → X) (hc : Qj c (N ×ˢ Icc (-1 : ℝ) 1))
    (hi : Topology.IsEmbedding (fun z : (N ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) => c z))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (c4q : MapsTo c (N ×ˢ Icc (-δ) δ) R)
    (hin : MapsTo c (N ×ˢ Icc (-δ) 0) U)
    (mFb : MapsTo c (N ×ˢ Ico (-δ) 0) (interior U))
    (hout : Disjoint (c '' (N ×ˢ Ioc 0 δ)) U)
    (hopen : IsOpen (c '' (N ×ˢ Ioo (-δ/12) (δ/12))))
    (hp : ∃ p ∈ U, p ∉ interior U ∧ p ∉ c '' (N ×ˢ Icc (-δ) δ))
    (F : X ≃ₜ X) (hfix : EqOn F id (c '' (N ×ˢ Icc (-δ/2) (δ/2)))ᶜ)
    (kcV : ∀ z ∈ N ×ˢ Icc (-δ/2) (δ/2),
      F (c z) = c (z.1,if z.2 ≤ 0 then (3*z.2+δ/2)/2 else (z.2+δ/2)/2)) :
    let Q := R \ interior U
    let Q' := R \ (c '' (N ×ˢ Ioo (-δ/12) (δ/12)))
    F '' Q ⊆ Q' ∧ ∀ x ∈ Q', ∃ y ∈ Q, F y ∈ connectedComponentIn Q' x := by
  let O := c '' (N ×ˢ Ioo (-δ/12) (δ/12))
  let C := c '' (N ×ˢ Icc (-δ/2) (δ/2))
  have kL : N ×ˢ Icc (-δ) δ ⊆ N ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hz => ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have kF : N ×ˢ Icc (-δ/2) (δ/2) ⊆ N ×ˢ Icc (-δ) δ :=
    fun _ hz => ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hCR : C ⊆ R := by rintro _ ⟨z,hz,rfl⟩; exact c4q (kF hz)
  have cfj : MapsTo F R R := by
    intro x hx
    by_contra hn
    have hFF : F (F x) = F x := hfix (fun h => hn (hCR h))
    exact hn ((F.injective hFF).symm ▸ hx)
  have hinj : InjOn c (N ×ˢ Icc (-1 : ℝ) 1) := by
    intro z hz w hw hzw
    exact congrArg Subtype.val (hi.injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,hw⟩) hzw)
  have b0w : O ⊆ c '' (N ×ˢ Icc (-δ) δ) :=
    image_mono (fun _ hz => ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩)
  have lP : IsConnected (U \ O) := by
    dsimp only [O]
    rw [neg_div]
    apply aasT hUc hN c hc hi
      (by positivity : 0 < δ/12) (by linarith : δ/12 ≤ 1)
    · intro z hz
      exact hin ⟨hz.1,by linarith [hz.2.1],hz.2.2⟩
    · apply hout.mono_left
      apply image_mono
      intro z hz
      exact ⟨hz.1,hz.2.1,by linarith [hz.2.2]⟩
    · simpa only [neg_div] using hopen
  refine ⟨?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    refine ⟨cfj hy.1,?_⟩
    rintro ⟨z,hz,hzy⟩
    let t := (2*z.2-δ/2)/3
    have ht : t ∈ Icc (-δ/2) (δ/2) := by
      dsimp [t]
      constructor <;> linarith [hz.2.1,hz.2.2]
    have aOw : t < 0 := by dsimp [t]; linarith [hz.2.2]
    have heq : F (c (z.1,t)) = F y := by
      rw [kcV (z.1,t) ⟨hz.1,ht⟩,if_pos aOw.le]
      have a2E : (3*t+δ/2)/2 = z.2 := by dsimp [t]; ring
      simpa only [a2E] using hzy
    have hcy : c (z.1,t) = y := F.injective heq
    apply hy.2
    rw [←hcy]
    exact mFb ⟨hz.1,by linarith [ht.1],aOw⟩
  · intro x hx
    by_cases hxU : x ∈ U
    · obtain ⟨p,hpU,hpi,aKQ⟩ := hp
      have hpO : p ∉ O := fun h => aKQ (b0w h)
      have bM6 : F p = p := hfix (fun h => aKQ (image_mono kF h))
      refine ⟨p,⟨hUR hpU,hpi⟩,?_⟩
      rw [bM6]
      exact lP.isPreconnected.subset_connectedComponentIn ⟨hxU,hx.2⟩
        (show U \ O ⊆ R \ O from fun _ h => ⟨hUR h.1,h.2⟩) ⟨hpU,hpO⟩
    · by_cases hxC : x ∈ C
      · obtain ⟨z,hz,hzx⟩ := hxC
        have htpos : 0 < z.2 := by
          by_contra h
          apply hxU
          rw [←hzx]
          exact hin ⟨hz.1,by linarith [hz.2.1],le_of_not_gt h⟩
        have hta : δ/12 ≤ z.2 := by
          by_contra h
          exact hx.2 ⟨z,⟨hz.1,by linarith,lt_of_not_ge h⟩,hzx⟩
        let y := c (z.1,δ/2)
        have hyR : y ∈ R := c4q ⟨hz.1,by linarith,by linarith⟩
        have aoF : y ∉ U := fun hy => disjoint_left.mp hout
          ⟨(z.1,δ/2),⟨hz.1,by linarith,by linarith⟩,rfl⟩ hy
        have iNd : F y = y := by
          rw [kcV (z.1,δ/2) ⟨hz.1,by constructor <;> linarith⟩,
            if_neg (by linarith : ¬δ/2 ≤ 0)]
          congr 1
          apply Prod.ext
          · rfl
          · ring
        let A := ({z.1} : Set E) ×ˢ Icc z.2 (δ/2)
        have kcW : A ⊆ N ×ˢ Icc (-1 : ℝ) 1 := by
          intro w hw
          have hw1 : w.1 = z.1 := hw.1
          exact ⟨hw1.symm ▸ hz.1,by linarith [hw.2.1,hz.2.1],by linarith [hw.2.2]⟩
        have ds9 : IsPreconnected (c '' A) :=
          (isPreconnected_singleton.prod isPreconnected_Icc).image c (hc.mono kcW)
        have hAQ : c '' A ⊆ R \ O := by
          rintro _ ⟨w,hw,rfl⟩
          have hw1 : w.1 = z.1 := hw.1
          refine ⟨c4q ⟨hw1.symm ▸ hz.1,by linarith [hw.2.1,hz.2.1],by linarith [hw.2.2]⟩,?_⟩
          rintro ⟨v,hv,hvw⟩
          have biB := congrArg Prod.snd (hinj
            (kL ⟨hv.1,by linarith [hv.2.1],by linarith [hv.2.2]⟩) (kcW hw) hvw)
          linarith [hv.2.2,hw.2.1]
        refine ⟨y,⟨hyR,fun h => aoF (interior_subset h)⟩,?_⟩
        rw [iNd]
        apply ds9.subset_connectedComponentIn
          (show x ∈ c '' A from ⟨z,⟨rfl,le_rfl,hz.2.2⟩,hzx⟩) hAQ
        exact ⟨(z.1,δ/2),⟨rfl,hz.2.2,le_rfl⟩,rfl⟩
      · exact ⟨x,⟨hx.1,fun h => hxU (interior_subset h)⟩,
          (hfix hxC).symm ▸ mem_connectedComponentIn hx⟩
end PoincareMT.aY
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.aY.aeQ
theorem aaWG
    {A X Y : Type*} [Qa A] [LocallyPathConnectedSpace A]
    [Qa X] [T2Space X] [CompactSpace X]
    [Qa Y] [T2Space Y]
    {f : X → Y} (hf : Qf f) {y : Y} (hfinite : (f ⁻¹' {y}).Finite)
    {γ : A × ℝ → X} {ε : ℝ} (hε : 0 < ε)
    (hγ : Qj γ (univ ×ˢ Ioo 0 ε)) (a : A)
    (r8 : Tendsto (f ∘ γ) (𝓝 a ×ˢ 𝓝[>] 0) (𝓝 y)) :
    ∃ x : X, f x = y ∧ Tendsto γ (𝓝 a ×ˢ 𝓝[>] 0) (𝓝 x) := by
  have aiS {x : X} (hx : MapClusterPt x (𝓝 a ×ˢ 𝓝[>] 0) γ) : f x = y := by
    apply eq_of_nhds_neBot
    exact hx.map hf.continuousAt (by simpa only [Tendsto, map_map] using r8)
  obtain ⟨x,hx⟩ := exists_clusterPt_of_compactSpace (map γ (𝓝 a ×ˢ 𝓝[>] (0 : ℝ)))
  refine ⟨x,aiS hx,tendsto_nhds_of_unique_mapClusterPt fun z hz => ?_⟩
  apply mNa hf hfinite (aiS hz) (aiS hx)
  intro V hV hyV
  obtain ⟨u₀,hu₀,v,hv,afm⟩ := mem_prod_iff.mp (r8 (hV.mem_nhds hyV))
  obtain ⟨u,⟨hu,hau,fuu⟩,huu⟩ := (isOpen_isPathConnected_basis a).mem_iff.mp hu₀
  obtain ⟨δ,hδ,hδv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hv
  let e := min ε δ
  have he : 0 < e := lt_min hε hδ
  have bOP : u ×ˢ Ioo 0 e ∈ 𝓝 a ×ˢ 𝓝[>] (0 : ℝ) :=
    prod_mem_prod (hu.mem_nhds hau) ((nhdsGT_basis 0).mem_of_mem he)
  have himage := Filter.image_mem_map (m := γ) bOP
  refine ⟨γ '' (u ×ˢ Ioo 0 e),
    (fuu.isConnected.isPreconnected.prod isPreconnected_Ioo).image γ
      (hγ.mono (prod_mono (subset_univ _) (Ioo_subset_Ioo_right (min_le_left _ _)))),
    ?_,hz.mem_closure_of_mem _ himage,hx.mem_closure_of_mem _ himage⟩
  rintro _ ⟨⟨b,t⟩,ht,rfl⟩
  exact afm ⟨huu ht.1,hδv ⟨ht.2.1,ht.2.2.trans_le (min_le_right _ _)⟩⟩
theorem aaWH
    {A X Y : Type*} [Qa A] [LocallyPathConnectedSpace A]
    [Qa X] [T2Space X] [CompactSpace X]
    [Qa Y] [T2Space Y]
    {f : X → Y} (hf : Qf f) (ψ : A → Y)
    (hfinite : ∀ a, (f ⁻¹' {ψ a}).Finite)
    {γ : A × ℝ → X} {ε : ℝ} (hε : 0 < ε)
    (hγ : Qj γ (univ ×ˢ Ioo 0 ε))
    (r8 : ∀ a, Tendsto (f ∘ γ) (𝓝 a ×ˢ 𝓝[>] 0) (𝓝 (ψ a))) :
    ∃ σ : C(A,X), (∀ a, f (σ a) = ψ a) ∧
      ∀ a, Tendsto γ (𝓝 a ×ˢ 𝓝[>] 0) (𝓝 (σ a)) := by
  choose σ hσ hlim using fun a =>
    aaWG hf (hfinite a) hε hγ a (r8 a)
  have afe : Qf σ := by
    apply continuous_iff_continuousAt.mpr
    intro a
    apply (closed_nhds_basis (σ a)).tendsto_right_iff.mpr
    intro V hV
    obtain ⟨u,hu,v,hv,afm⟩ := mem_prod_iff.mp (hlim a hV.1)
    apply mem_of_superset hu
    intro b hb
    have aaWI : Tendsto (fun t : ℝ => γ (b,t)) (𝓝[>] 0) (𝓝 (σ b)) :=
      (hlim b).comp (tendsto_const_nhds.prodMk tendsto_id)
    exact hV.2.mem_of_tendsto aaWI (mem_of_superset hv (fun t ht => afm ⟨hb,ht⟩))
  exact ⟨⟨σ,afe⟩,hσ,hlim⟩
theorem qYU
    {A X Y : Type*} [Qa A] [LocallyPathConnectedSpace A]
    [Qa X] [T2Space X] [CompactSpace X]
    [Qa Y] [T2Space Y]
    {D : Set X} {B : Set Y} {f : X → Y} (hf : Qf f)
    (H : D ≃ₜ B) (hH : ∀ x : D, f x = H x)
    (φ : C(A × ℝ,Y)) {ε : ℝ} (hε : 0 < ε)
    (az2 : ∀ a t, t ∈ Ioo 0 ε → φ (a,t) ∈ B)
    (hfinite : ∀ a, (f ⁻¹' {φ (a,0)}).Finite) :
    ∃ (σ : C(A,X)) (η : A × ℝ → X),
      (∀ a, f (σ a) = φ (a,0)) ∧
      (∀ a, Tendsto η (𝓝 a ×ˢ 𝓝[>] 0) (𝓝 (σ a))) ∧
      (∀ a t (ht : t ∈ Ioo 0 ε), η (a,t) = H.symm ⟨φ (a,t),az2 a t ht⟩) ∧
      Qj η (univ ×ˢ Ioo 0 ε) := by
  classical
  have kF : ε / 2 ∈ Ioo 0 ε := by constructor <;> linarith
  let η (z : A × ℝ) : X := if ht : z.2 ∈ Ioo 0 ε then
    H.symm ⟨φ z,az2 z.1 z.2 ht⟩ else H.symm ⟨φ (z.1,ε / 2),az2 _ _ kF⟩
  have dCr (a : A) (t : ℝ) (ht : t ∈ Ioo 0 ε) :
      η (a,t) = H.symm ⟨φ (a,t),az2 a t ht⟩ := dif_pos ht
  have hη : Qj η (univ ×ˢ Ioo 0 ε) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h := continuous_subtype_val.comp (H.symm.continuous.comp
      ((φ.continuous.comp continuous_subtype_val).subtype_mk
        (fun z : (univ ×ˢ Ioo 0 ε : Set (A × ℝ)) => az2 _ _ z.property.2)))
    exact h.congr (fun z => (dCr z.1.1 z.1.2 z.property.2).symm)
  have r8 (a : A) : Tendsto (f ∘ η) (𝓝 a ×ˢ 𝓝[>] 0) (𝓝 (φ (a,0))) := by
    have hφ : Tendsto φ (𝓝 a ×ˢ 𝓝[>] 0) (𝓝 (φ (a,0))) :=
      (φ.continuous.tendsto (a,0)).mono_left (by
        rw [nhds_prod_eq]
        exact Filter.prod_mono le_rfl nhdsWithin_le_nhds)
    apply hφ.congr'
    filter_upwards [prod_mem_prod (univ_mem : (univ : Set A) ∈ 𝓝 a)
      ((nhdsGT_basis 0).mem_of_mem hε)] with z hz
    change φ z = f (η z)
    rw [show η z = H.symm ⟨φ z,az2 z.1 z.2 hz.2⟩ from dCr _ _ hz.2,
      hH,H.apply_symm_apply]
  obtain ⟨σ,hσ,hlim⟩ := aaWH hf
    (fun a => φ (a,0)) hfinite hε hη r8
  exact ⟨σ,η,hσ,hlim,dCr,hη⟩
end PoincareMT.aY.aeQ
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.aY.aeQ
theorem aaVc
    {X : Type*} [Qa X] [T3Space X]
    {γ : ℝ → X} {ε : ℝ} {x : X} (hε : 0 < ε)
    (hγ : Qj γ (Ioo 0 ε)) (hlim : Tendsto γ (𝓝[>] 0) (𝓝 x)) :
    ∃ ξ : C(unitInterval,X), ξ 0 = x ∧
      ∀ t : unitInterval, 0 < (t : ℝ) → ξ t = γ (ε / 2 * t) := by
  let time (t : unitInterval) : ℝ := ε / 2 * t
  have ht (t : unitInterval) : time t ∈ Ico 0 ε := by
    change 0 ≤ ε / 2 * (t : ℝ) ∧ ε / 2 * (t : ℝ) < ε
    constructor
    · exact mul_nonneg (by linarith) t.property.1
    · nlinarith [t.property.2]
  have hc : Qf (fun t => extendFrom (Ioo 0 ε) γ (time t)) :=
    (continuousOn_Ico_extendFrom_Ioo hγ hlim).comp_continuous
      (continuous_const.mul continuous_subtype_val) ht
  refine ⟨⟨fun t => extendFrom (Ioo 0 ε) γ (time t),hc⟩,?_,?_⟩
  · change extendFrom (Ioo 0 ε) γ (ε / 2 * 0) = x
    rw [mul_zero]
    exact eq_lim_at_left_extendFrom_Ioo hε hlim
  · intro t hpos
    exact extendFrom_extends hγ _ ⟨mul_pos (by linarith) hpos,(ht t).2⟩
end PoincareMT.aY.aeQ
end
section
open Set
namespace Poincare.Topology
theorem acaj
    {E X : Type*} [Qa E] [Zero E]
    [Qa X] [T2Space X]
    {K : Set E} (hK : Qk K) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X) (hc : Qj c (K ×ˢ Icc (0 : ℝ) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (0 : ℝ) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ico (0 : ℝ) r)))
    (x : ↥((c '' (K ×ˢ ({0} : Set ℝ)))ᶜ))
    (hx : (x : X) ∉ c '' (K ×ˢ Ico (0 : ℝ) (r / 2)))
    (gamma : Path (x : X) x) :
    ∃ eta : Path x x, gamma.Homotopic (eta.map continuous_subtype_val) := by
  obtain ⟨D, hzero, _, nT, j6, _⟩ := ab98 hK hr c hc hi ho
  let eta : Path x x := {
    toFun := fun t => ⟨D (1, gamma t), j6 (gamma t)⟩
    continuous_toFun := (D.continuous.comp (continuous_const.prodMk gamma.continuous)).subtype_mk _
    source' := Subtype.ext (by change D (1, gamma 0) = x; rw [gamma.source, nT 1 x hx])
    target' := Subtype.ext (by change D (1, gamma 1) = x; rw [gamma.target, nT 1 x hx]) }
  refine ⟨eta, ⟨{
    toFun := fun z => D (z.1, gamma z.2)
    continuous_toFun := D.continuous.comp (continuous_fst.prodMk (gamma.continuous.comp continuous_snd))
    map_zero_left := fun t => hzero (gamma t)
    map_one_left := fun _ => rfl
    prop' := ?_ }⟩⟩
  intro t s hs
  rcases hs with hs | hs
  · subst s
    change D (t, gamma 0) = gamma 0
    rw [gamma.source, nT t x hx]
  · subst s
    change D (t, gamma 1) = gamma 1
    rw [gamma.target, nT t x hx]
theorem acak
    {E X : Type*} [Qa E] [Zero E]
    [Qa X] [T2Space X]
    {K : Set E} (hK : Qk K) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X) (hc : Qj c (K ×ˢ Icc (0 : ℝ) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (0 : ℝ) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ico (0 : ℝ) r)))
    (x : ↥((c '' (K ×ˢ ({0} : Set ℝ)))ᶜ))
    (hx : (x : X) ∉ c '' (K ×ˢ Ico (0 : ℝ) (r / 2))) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((c '' (K ×ˢ ({0} : Set ℝ)))ᶜ), X)) x) := by
  intro gamma
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective gamma
  obtain ⟨q, hq⟩ := acaj hK hr c hc hi ho x hx p
  exact ⟨Path.Homotopic.Quotient.mk q, Path.Homotopic.Quotient.eq.mpr hq.symm⟩
theorem acaa
    {E X : Type*} [Qa E] [Zero E]
    [Qa X] [T2Space X]
    {K : Set E} (hK : Qk K) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X) (hc : Qj c (K ×ˢ Icc (0 : ℝ) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (0 : ℝ) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ico (0 : ℝ) r)))
    (x : ↥((c '' (K ×ˢ ({0} : Set ℝ)))ᶜ)) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((c '' (K ×ˢ ({0} : Set ℝ)))ᶜ), X)) x) := by
  obtain ⟨delta, hd, hdr, kO⟩ := acae hr c hi x.property
  have hsub : K ×ˢ Icc (0 : ℝ) delta ⊆ K ×ˢ Icc (0 : ℝ) r :=
    prod_mono Subset.rfl (Icc_subset_Icc_right hdr)
  have hi' : Topology.IsEmbedding (fun z : (K ×ˢ Icc (0 : ℝ) delta : Set (E × ℝ)) => c z) :=
    hi.comp (Topology.IsEmbedding.inclusion hsub)
  apply acak hK hd c (hc.mono hsub) hi'
    (acad hdr c hi ho) x
  intro hx
  apply kO
  apply image_mono (prod_mono Subset.rfl ?_) hx
  intro t ht
  exact ⟨ht.1, by linarith [ht.2]⟩
end Poincare.Topology
end
section
open Set Topology
namespace PoincareMT.aY.buA
variable (p : ℝ)
theorem acG7
    (f : C(Qc p × Qc p, Qc p × Qc p)) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (E : C(Qc p × Qc p, ℝ × ℝ)),
      ∀ z, f z = quotientMap p (E z) + cFn p A z := by
  let f₁ : C(Qc p × Qc p, Qc p) :=
    ⟨fun x => (f x).1, continuous_fst.comp f.continuous⟩
  let f₂ : C(Qc p × Qc p, Qc p) :=
    ⟨fun x => (f x).2, continuous_snd.comp f.continuous⟩
  obtain ⟨a, b, e₁, he₁⟩ := rE5 p f₁
  obtain ⟨c, d, e₂, he₂⟩ := rE5 p f₂
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, d]
  let E : C(Qc p × Qc p, ℝ × ℝ) :=
    ⟨fun z => (e₁ z, e₂ z), e₁.continuous.prodMk e₂.continuous⟩
  refine ⟨A, E, fun z => Prod.ext ?_ ?_⟩
  · change f₁ z = (e₁ z : Qc p) + (a • z.1 + b • z.2)
    rw [he₁]
    abel
  · change f₂ z = (e₂ z : Qc p) + (c • z.1 + d • z.2)
    rw [he₂]
    abel
def rE6
    (f : C(Qc p × Qc p, Qc p × Qc p))
    (A : Matrix (Fin 2) (Fin 2) ℤ) (E : C(Qc p × Qc p, ℝ × ℝ))
    (h : ∀ z, f z = quotientMap p (E z) + cFn p A z) :
    f.HomotopyRel (cFm p A (f 0)) {0} where
  toFun z := quotientMap p (E z.2 + (z.1 : ℝ) • (E 0 - E z.2)) + cFn p A z.2
  continuous_toFun := by fun_prop
  map_zero_left z := by simpa using (h z).symm
  map_one_left z := by
    have hzero : quotientMap p (E 0) = f 0 := by simpa using (h 0).symm
    simp [hzero, add_comm]
  prop' t z hz := by
    obtain rfl : z = 0 := Set.mem_singleton_iff.mp hz
    simpa using (h 0).symm
@[simp] theorem afBJ
    (f : C(Qc p × Qc p, Qc p × Qc p))
    (A : Matrix (Fin 2) (Fin 2) ℤ) (E : C(Qc p × Qc p, ℝ × ℝ))
    (h : ∀ z, f z = quotientMap p (E z) + cFn p A z)
    (t : unitInterval) (x : Qc p × Qc p) :
    rE6 p f A E h (t, x) =
      quotientMap p (E x + (t : ℝ) • (E 0 - E x)) + cFn p A x := rfl
theorem acG8
    (f : C(Qc p × Qc p, Qc p × Qc p)) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
      Nonempty (f.HomotopyRel (cFm p A (f 0)) {0}) := by
  obtain ⟨A, E, h⟩ := acG7 p f
  exact ⟨A, ⟨rE6 p f A E h⟩⟩
end PoincareMT.aY.buA
end
section
open scoped unitInterval
namespace PoincareMT.aY.buA
variable (p : ℝ)
def i3z (n : ℤ) : Path (0 : Qc p) 0 where
  toFun t := n • AddCircle.bGW p t
  continuous_toFun := (AddCircle.bGW p).continuous.zsmul n
  source' := by simp
  target' := by simp
theorem rE9 (hp : 0 < p) (n : ℤ)
    (h : (i3z p n).Homotopic (Path.refl (0 : Qc p))) : n = 0 := by
  let : Fact (0 < p) := ⟨hp⟩
  let cov := AddCircle.isCoveringMap_coe p
  let f : C(unitInterval, ℝ) :=
    ⟨fun t => (n : ℝ) * ((t : ℝ) * p),
      continuous_const.mul (continuous_subtype_val.mul_const p)⟩
  have h0 : (i3z p n) 0 = ((0 : ℝ) : Qc p) := by
    simp only [Path.source, AddCircle.coe_zero]
  have h1 : (Path.refl (0 : Qc p)) 0 = ((0 : ℝ) : Qc p) := rfl
  have hf : f = cov.liftPath (i3z p n).toContinuousMap 0 h0 := by
    apply (cov.eq_liftPath_iff' h0).mpr
    constructor
    · funext t
      change (((n : ℝ) * ((t : ℝ) * p) : ℝ) : Qc p) =
        n • (((t : ℝ) * p : ℝ) : Qc p)
      simp [← zsmul_eq_mul]
    · change (n : ℝ) * (0 * p) = 0
      simp
  have hc : cov.liftPath (Path.refl (0 : Qc p)).toContinuousMap 0 h1 =
      ContinuousMap.const unitInterval (0 : ℝ) := cov.liftPath_const rfl
  have he := cov.liftPath_apply_one_eq_of_homotopicRel h 0 h0 h1
  rw [← hf, hc] at he
  have hn : (n : ℝ) * p = 0 := by simpa [f] using he
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right hp.ne')
variable (A : Matrix (Fin 2) (Fin 2) ℤ)
theorem nir (hp : 0 < p)
    (hinj : Function.Injective (FundamentalGroup.map (cFn p A) 0))
    (n m : ℤ) (h0 : A 0 0 * n + A 0 1 * m = 0)
    (h1 : A 1 0 * n + A 1 1 * m = 0) : n = 0 ∧ m = 0 := by
  let γ : Path (0 : Qc p × Qc p) 0 :=
    (i3z p n).prod (i3z p m)
  have fxk : γ.map (cFn p A).continuous =
      Path.refl (cFn p A 0) := by
    apply Path.ext
    funext t
    change (A 0 0 • (n • AddCircle.bGW p t) +
        A 0 1 • (m • AddCircle.bGW p t),
      A 1 0 • (n • AddCircle.bGW p t) +
        A 1 1 • (m • AddCircle.bGW p t)) =
      (A 0 0 • (0 : Qc p) + A 0 1 • 0, A 1 0 • 0 + A 1 1 • 0)
    simp only [smul_smul, ← add_smul, h0, h1, zero_smul,
      smul_zero, add_zero]
  have hγ : γ.Homotopic (Path.refl 0) := by
    apply Path.Homotopic.Quotient.exact
    apply hinj
    change Path.Homotopic.Quotient.mk (γ.map (cFn p A).continuous) =
      Path.Homotopic.Quotient.mk ((Path.refl 0).map (cFn p A).continuous)
    rw [fxk]
    rfl
  constructor
  · apply rE9 p hp n
    exact hγ.map ContinuousMap.fst
  · apply rE9 p hp m
    exact hγ.map ContinuousMap.snd
theorem acHl (hp : 0 < p)
    (hinj : Function.Injective (FundamentalGroup.map (cFn p A) 0)) :
    A.det ≠ 0 := by
  intro hdet
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
    simpa only [Matrix.det_fin_two] using hdet
  have hrow := nir p A hp hinj
    (A 0 1) (-A 0 0) (by ring) (by nlinarith [hd])
  have h00 : A 0 0 = 0 := neg_eq_zero.mp hrow.2
  have acHm := nir p A hp hinj
    (A 1 1) (-A 1 0) (by rw [h00, hrow.1]; ring) (by ring)
  have h10 : A 1 0 = 0 := neg_eq_zero.mp acHm.2
  have hone := nir p A hp hinj
    1 0 (by simp [h00]) (by simp [h10])
  exact one_ne_zero hone.1
theorem acHc (hp : 0 < p)
    (c : Qc p × Qc p)
    (hinj : Function.Injective (FundamentalGroup.map (cFm p A c) 0)) :
    A.det ≠ 0 := by
  apply acHl p A hp
  intro u v huv
  apply hinj
  let tr : C(Qc p × Qc p, Qc p × Qc p) :=
    ⟨fun x => c + x, continuous_const.add continuous_id⟩
  change Path.Homotopic.Quotient.map u (tr.comp (cFn p A)) =
    Path.Homotopic.Quotient.map v (tr.comp (cFn p A))
  rw [Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp]
  exact congrArg (fun q => Path.Homotopic.Quotient.map q tr) huv
end PoincareMT.aY.buA
end
section
set_option autoImplicit true
noncomputable section
namespace ContinuousMap.Homotopy
variable {X : Type*} [Qa X] {f : C(X, X)}
theorem acGI
    (F : (ContinuousMap.id X).Homotopy f) (x : X) :
    Function.Surjective (FundamentalGroup.map f x) := by
  let Frel : (ContinuousMap.id X).HomotopyRel f ∅ :=
    { F with prop' := by simp }
  exact (Frel.eji x).2
end ContinuousMap.Homotopy
namespace IsCoveringMap
variable {X : Type*} [Qa X] [PathConnectedSpace X] {f : C(X, X)}
theorem acGK (hf : Qs f)
    (F : (ContinuousMap.id X).Homotopy f) : Function.Bijective f := by
  let x : X := Classical.choice inferInstance
  exact hf.rE0 x
    (F.acGI x)
def nbu (hf : Qs f)
    (F : (ContinuousMap.id X).Homotopy f) : X ≃ₜ X :=
  hf.isLocalHomeomorph.toHomeomorphOfBijective (hf.acGK F)
@[simp] theorem afBE (hf : IsCoveringMap f)
    (F : (ContinuousMap.id X).Homotopy f) (x : X) :
    hf.nbu F x = f x := rfl
def rE2 {S : Set X} (hf : Qs f)
    (F : (ContinuousMap.id X).HomotopyRel f S) : X ≃ₜ X :=
  hf.nbu F.toHomotopy
@[simp] theorem afBF {S : Set X} (hf : IsCoveringMap f)
    (F : (ContinuousMap.id X).HomotopyRel f S) (x : X) :
    hf.rE2 F x = f x := rfl
end IsCoveringMap
end
end
section
open CategoryTheory
namespace FundamentalGroup
theorem rqY
    {X Y : Type*} [Qa X] [Qa Y]
    {f g : C(X, Y)} (H : f.Homotopy g) (x : X)
    (hf : Function.Injective (map f x)) : Function.Injective (map g x) := by
  let T := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  intro a b hab
  apply hf
  change (FundamentalGroupoid.map f).map a = (FundamentalGroupoid.map f).map b
  apply (cancel_mono (T.app ⟨x⟩)).mp
  rw [T.naturality, T.naturality]
  exact congrArg (fun u => T.app ⟨x⟩ ≫ u) hab
end FundamentalGroup
end
section
open Set
namespace PoincareMT.aY
theorem ab3b
    {E X : Type*} [Qa E] [T2Space E]
    [Qa X] [T2Space X]
    {P : Set X} (hP : Qk P) {K : Set E} (hK : Qk K)
    (c : E × ℝ → X) {r eps : ℝ} (oQ : 0 < eps) (bxZ : eps < r)
    (hc : Qj c (K ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier P)
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ P ↔ 0 ≤ z.2)
    (hopen : IsOpen (c '' (K ×ˢ Ioo (-r) r))) :
    let D := P ∪ c '' (K ×ˢ Icc (-eps) 0)
    Qk D ∧ P ⊆ interior D ∧
      frontier D = c '' (K ×ˢ ({-eps} : Set ℝ)) := by
  intro D
  have hr : 0 < r := oQ.trans bxZ
  have hsub : K ×ˢ Icc (-eps) 0 ⊆ K ×ˢ Icc (-r) r := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], hz.2.2.trans hr.le⟩
  have hD : Qk D := hP.union ((hK.prod isCompact_Icc).image_of_continuousOn (hc.mono hsub))
  have cQ : IsOpen (c '' (K ×ˢ Ioo (-eps) eps)) := by
    let A : Set (E × ℝ) := K ×ˢ Icc (-r) r
    let V : Set A := (fun z => z.1.2) ⁻¹' Ioo (-eps) eps
    let f : A → X := fun z => c z
    have hV : IsOpen V := isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)
    have hVW : f '' V ⊆ c '' (K ×ˢ Ioo (-r) r) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, ⟨z.property.1, by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩
    have hWr : c '' (K ×ˢ Ioo (-r) r) ⊆ range f := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz.1, hz.2.1.le, hz.2.2.le⟩, rfl⟩
    have heq : f '' V = c '' (K ×ˢ Ioo (-eps) eps) := by
      apply subset_antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨z, ⟨z.property.1, hz⟩, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩, hz.2, rfl⟩
    rw [← heq]
    exact hi.isInducing.df1 hV hopen hVW hWr
  let O := interior P ∪ c '' (K ×ˢ Ioo (-eps) eps)
  have hOo : IsOpen O := isOpen_interior.union cQ
  have hOD : O ⊆ D := by
    rintro x (hx | ⟨z, hz, rfl⟩)
    · exact Or.inl (interior_subset hx)
    · by_cases ht : 0 ≤ z.2
      · exact Or.inl ((kH z ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩).mpr ht)
      · exact Or.inr ⟨z, ⟨hz.1, hz.2.1.le, (lt_of_not_ge ht).le⟩, rfl⟩
  have hOi : O ⊆ interior D := interior_maximal hOD hOo
  have hPO : P ⊆ O := by
    intro x hx
    by_cases aga : x ∈ interior P
    · exact Or.inl aga
    · have ag8 : x ∈ frontier P := ⟨subset_closure hx, aga⟩
      obtain ⟨z, hz, rfl⟩ := hzero.symm.subset ag8
      have ht : z.2 = 0 := hz.2
      exact Or.inr ⟨z, ⟨hz.1, by rw [ht]; constructor <;> linarith⟩, rfl⟩
  have hPi : P ⊆ interior D := hPO.trans hOi
  refine ⟨hD, hPi, subset_antisymm ?_ ?_⟩
  · intro x hx
    rcases hD.isClosed.frontier_subset hx with hxP | ⟨z, hz, rfl⟩
    · exact False.elim (hx.2 (hPi hxP))
    · have ht : z.2 = -eps := by
        by_contra ht
        have nW : -eps < z.2 := lt_of_le_of_ne hz.2.1 (Ne.symm ht)
        exact hx.2 (hOi (Or.inr ⟨z, ⟨hz.1, nW, hz.2.2.trans_lt oQ⟩, rfl⟩))
      exact ⟨z, ⟨hz.1, ht⟩, rfl⟩
  · rintro x ⟨z, hz, rfl⟩
    have ht : z.2 = -eps := hz.2
    have hzD : c z ∈ D := Or.inr ⟨z, ⟨hz.1, by rw [ht]; exact ⟨le_rfl, neg_nonpos.mpr oQ.le⟩⟩, rfl⟩
    refine ⟨subset_closure hzD, ?_⟩
    have hout : MapsTo c (K ×ˢ Ioo (-r) (-eps)) Dᶜ := by
      intro w hw hwD
      rcases hwD with hwP | ⟨v, hv, hvw⟩
      · have hnonneg := (kH w ⟨hw.1, hw.2.1.le, by linarith [hw.2.2]⟩).mp hwP
        linarith [hw.2.2]
      · have hvw' : v = w := congrArg Subtype.val
          (hi.injective (a₁ := ⟨v, hsub hv⟩)
            (a₂ := ⟨w, hw.1, hw.2.1.le, by linarith [hw.2.2]⟩) hvw)
        have heq := congrArg Prod.snd hvw'
        linarith [hv.2.1, hw.2.2]
    have hcl : closure (K ×ˢ Ioo (-r) (-eps)) = K ×ˢ Icc (-r) (-eps) := by
      rw [closure_prod_eq, hK.isClosed.closure_eq, closure_Ioo (by linarith : -r ≠ -eps)]
    have hcont : Qj c (closure (K ×ˢ Ioo (-r) (-eps))) := by
      rw [hcl]
      exact hc.mono (prod_mono subset_rfl (Icc_subset_Icc le_rfl (by linarith)))
    have abE := hout.closure_of_continuousOn hcont
      (hcl.symm.subset (show z ∈ K ×ˢ Icc (-r) (-eps) from
        ⟨hz.1, by rw [ht]; exact ⟨by linarith, le_rfl⟩⟩))
    simpa only [closure_compl, mem_compl_iff] using abE
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY.acr
theorem gX0
    (p : ℝ) [Fact (0 < p)] {c a b : ℝ}
    (ha : c < a) (hab : a < b) (hb : b < c + p) :
    (interior (AddCircle.nV p a b))ᶜ = AddCircle.nV p b (a + p) := by
  rw [AddCircle.rpp p ha hb]
  ext z
  constructor
  · intro hz
    let t := AddCircle.equivIco p a z
    have ht : (t : ℝ) ∈ Ico a (a + p) := t.property
    have htz : ((t : ℝ) : Qc p) = z := AddCircle.coe_equivIco
    by_cases hbt : b ≤ (t : ℝ)
    · exact ⟨t, ⟨hbt, ht.2.le⟩, htz⟩
    · have hta : (t : ℝ) = a := by
        apply le_antisymm _ ht.1
        by_contra! hat
        exact hz ⟨t, ⟨hat, lt_of_not_ge hbt⟩, htz⟩
      exact ⟨a + p, ⟨by linarith, le_rfl⟩,
        (AddCircle.coe_add_period p a).trans (hta ▸ htz)⟩
  · rintro ⟨t, ht, rfl⟩ ⟨u, hu, hut⟩
    have htI : t ∈ Ioc a (a + p) := ⟨hab.trans_le ht.1, ht.2⟩
    have huI : u ∈ Ioc a (a + p) := ⟨hu.1, by linarith [hu.2]⟩
    have hEq : u = t := (AddCircle.coe_eq_coe_iff_of_mem_Ioc huI htI).mp hut
    linarith [hu.2, ht.1]
end PoincareMT.aY.acr
end
section
open Set amA
namespace PoincareMT.aY.acr
theorem abYg
    {C S T B : Type*} [Qa C] [Qa S]
    [Qa T] [Qa B]
    (H : T ≃ₜ S) (gamma : C ≃ₜ B) (f : C → S) (i : B → T)
    (hcomm : ∀ z, H (i (gamma z)) = f z)
    {U : Set S} (hU : IsOpen U)
    (d : (C × Ico (0 : ℝ) 1) ≃ₜ U)
    (hbase : ∀ z, (d (aeM z) : S) = f z) :
    ∀ x : B, ∃ c : Qe (B × Ico (0 : ℝ) 1) T,
      aeM x ∈ c.source ∧
        ∀ a, aeM a ∈ c.source → c (aeM a) = i a := by
  intro x
  let O : TopologicalSpace.Opens S := ⟨U, hU⟩
  let j := O.openPartialHomeomorphSubtypeCoe ⟨d (aeM (gamma.symm x))⟩
  let D := (gamma.symm.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1))).trans d
  let c := (D.transOpenPartialHomeomorph j).transHomeomorph H.symm
  refine ⟨c, ?_, ?_⟩
  · change D (aeM x) ∈ j.source
    trivial
  · intro a _
    change H.symm (d (aeM (gamma.symm a))) = i a
    rw [hbase, ← hcomm, gamma.apply_symm_apply, H.symm_apply_apply]
end PoincareMT.aY.acr
end
section
open Set
namespace AddCircle
variable (p : ℝ) [Fact (0 < p)]
theorem acgV {h : C(Qc p, Qc p)}
    (H : (ContinuousMap.id (Qc p)).Homotopy h) : Function.Surjective h := by
  let F : (ContinuousMap.id (Qc p)).HomotopyRel h ∅ :=
    { H with prop' := by intro _ _ hx; exact False.elim hx }
  have hinj := (F.eji 0).1
  intro c
  by_contra hc
  have aso (x : Qc p) : h x ≠ c := fun he => hc ⟨x, he⟩
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective c
  let e := openPartialHomeomorphCoe p a
  have htarget (x : Qc p) : h x ∈ e.target := by
    change h x ∉ {((a : ℝ) : Qc p)}
    rw [ha]
    exact aso x
  let l : C(Qc p, ℝ) :=
    ⟨fun x => e.symm (h x),
      e.symm.continuousOn.comp_continuous h.continuous htarget⟩
  let q : C(ℝ, Qc p) := ⟨(↑), AddCircle.continuous_mk' p⟩
  have xg : q.comp l = h := by
    ext x
    exact e.right_inv (htarget x)
  let a0 : FundamentalGroup (Qc p) 0 :=
    Path.Homotopic.Quotient.mk (bGW p)
  have hreal : FundamentalGroup.map l 0 a0 = 1 := Subsingleton.elim _ _
  have fxk : FundamentalGroup.map h 0 a0 = 1 := by
    rw [← xg, FundamentalGroup.map_comp_apply, hreal, map_one]
  have ha0 : a0 = 1 := hinj (fxk.trans (map_one (FundamentalGroup.map h 0)).symm)
  exact nch p ha0
end AddCircle
end
section
open Set
namespace PoincareMT.aY
theorem acuL
    {E X Z : Type*} (c : E × ℝ → X) (rim : Bool → Z → E)
    (G : X → X) (f : ℝ × Z → X) (a : ℝ) (b : Bool) (z : Z) :
    cqb c rim G f a (if b then 2 else -2, z) = c (rim b z, 0) := by
  cases b <;> norm_num [cqb]
theorem acuI
    {E X Z : Type*} (c : E × ℝ → X) (rim : Bool → Z → E)
    {K : Set E} {A : Set Z} {R : Set X} {a : ℝ} (ha : 0 < a)
    (hc : MapsTo c (K ×ˢ Icc (0 : ℝ) a) R)
    (lW : ∀ b, MapsTo (rim b) A K)
    (G : X → X) (f : ℝ × Z → X)
    (hG : MapsTo (G ∘ f) (Icc (-1 : ℝ) 1 ×ˢ A) R) :
    MapsTo (cqb c rim G f a) (Icc (-2 : ℝ) 2 ×ˢ A) R := by
  intro z hz
  unfold cqb
  split_ifs with hl hu
  · apply hc
    exact ⟨lW false hz.2, by nlinarith [hz.1.1], by nlinarith⟩
  · apply hc
    exact ⟨lW true hz.2, by nlinarith [hz.1.2], by nlinarith⟩
  · exact hG ⟨⟨(lt_of_not_ge hl).le, (lt_of_not_ge hu).le⟩, hz.2⟩
theorem acuK
    {E X Z : Type*} (c : E × ℝ → X) (rim : Bool → Z → E)
    {K : Set E} {A : Set Z} {B : Set X} {a : ℝ} (ha : 0 < a)
    (hc : ∀ z ∈ K ×ˢ Icc (0 : ℝ) a, c z ∈ B ↔ z.2 = 0)
    (lW : ∀ b, MapsTo (rim b) A K)
    (G : X → X) (f : ℝ × Z → X)
    (hG : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ A, G (f z) ∉ B)
    {z : ℝ × Z} (hz : z ∈ Icc (-2 : ℝ) 2 ×ˢ A) :
    cqb c rim G f a z ∈ B ↔ z.1 = -2 ∨ z.1 = 2 := by
  unfold cqb
  split_ifs with hl hu
  · rw [hc _ ⟨lW false hz.2, by nlinarith [hz.1.1], by nlinarith⟩]
    constructor
    · intro h
      exact Or.inl (by nlinarith)
    · rintro (h | h)
      · rw [h]; ring
      · linarith
  · rw [hc _ ⟨lW true hz.2, by nlinarith [hz.1.2], by nlinarith⟩]
    constructor
    · intro h
      exact Or.inr (by nlinarith)
    · rintro (h | h)
      · linarith
      · rw [h]; ring
  · have hnot := hG z ⟨⟨(lt_of_not_ge hl).le, (lt_of_not_ge hu).le⟩, hz.2⟩
    constructor
    · exact fun h => (hnot h).elim
    · rintro (h | h) <;> linarith
theorem acuJ
    {E X Z : Type*} (c : E × ℝ → X) (rim : Bool → Z → E)
    {K : Set E} {A : Set Z} {a : ℝ} (ha : 0 < a)
    (hc : InjOn c (K ×ˢ Icc (0 : ℝ) a))
    (lW : ∀ b, MapsTo (rim b) A K)
    (G : X → X) (f : ℝ × Z → X)
    (o8 : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ A, G (f z) ∉ c '' (K ×ˢ Ico (0 : ℝ) a)) :
    (cqb c rim G f a '' (Icc (-2 : ℝ) 2 ×ˢ A)) ∩
        (c '' (K ×ˢ Ico (0 : ℝ) a)) =
      c '' (((rim false '' A) ∪ (rim true '' A)) ×ˢ Ico (0 : ℝ) a) := by
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, w, hw, heq⟩
    unfold cqb at heq ⊢
    split_ifs at heq ⊢ with hl hu
    · have hp : (rim false z.2, a * (z.1 + 2)) ∈ K ×ˢ Icc (0 : ℝ) a :=
        ⟨lW false hz.2, by nlinarith [hz.1.1], by nlinarith⟩
      have hh := hc ⟨hw.1, hw.2.1, hw.2.2.le⟩ hp heq
      refine ⟨(rim false z.2, a * (z.1 + 2)), ⟨Or.inl ⟨z.2, hz.2, rfl⟩, ?_⟩, rfl⟩
      exact hh ▸ hw.2
    · have hp : (rim true z.2, a * (2 - z.1)) ∈ K ×ˢ Icc (0 : ℝ) a :=
        ⟨lW true hz.2, by nlinarith [hz.1.2], by nlinarith⟩
      have hh := hc ⟨hw.1, hw.2.1, hw.2.2.le⟩ hp heq
      refine ⟨(rim true z.2, a * (2 - z.1)), ⟨Or.inr ⟨z.2, hz.2, rfl⟩, ?_⟩, rfl⟩
      exact hh ▸ hw.2
    · exact (o8 z ⟨⟨(lt_of_not_ge hl).le, (lt_of_not_ge hu).le⟩, hz.2⟩
        ⟨w, hw, heq⟩).elim
  · rintro ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩
    have hdiv : 0 ≤ s / a ∧ s / a < 1 :=
      ⟨div_nonneg hs.1 ha.le, (div_lt_one ha).mpr hs.2⟩
    rcases hw with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · refine ⟨⟨(s / a - 2, z), ⟨⟨by linarith, by linarith⟩, hz⟩, ?_⟩,
        ⟨(rim false z, s), ⟨lW false hz, hs⟩, rfl⟩⟩
      simp only [cqb, if_pos (show s / a - 2 ≤ -1 by linarith)]
      congr 1
      exact Prod.ext rfl (by field_simp; ring)
    · refine ⟨⟨(2 - s / a, z), ⟨⟨by linarith, by linarith⟩, hz⟩, ?_⟩,
        ⟨(rim true z, s), ⟨lW true hz, hs⟩, rfl⟩⟩
      simp only [cqb, if_neg (show ¬2 - s / a ≤ -1 by linarith),
        if_pos (show 1 ≤ 2 - s / a by linarith)]
      congr 1
      exact Prod.ext rfl (by field_simp; ring)
end PoincareMT.aY
end
section
open Set Geometry
universe u
namespace PoincareMT.aY.aqa
theorem acul
    {E : Type u} [Qb E] [Qd ℝ E]
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (hdim : ∀ s ∈ L.faces, s.card ≤ 2)
    (hno : ∀ x : L.space, ¬IsOpen ({x} : Set L.space)) :
    ∀ v ∈ L.vertices, ∃ s ∈ L.faces, s.card = 2 ∧ v ∈ s := by
  classical
  intro v hv
  by_contra hn
  have cQ (s : Finset E) (hs : s ∈ L.faces) (hvs : v ∈ s) : s = {v} := by
    have hcard : s.card ≠ 2 := fun hc => hn ⟨s, hs, hc, hvs⟩
    have hpos := (L.nonempty_of_mem_faces hs).card_pos
    have hle := hdim s hs
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    rw [hw] at hvs
    simpa only [Finset.mem_singleton.mp hvs] using hw
  let T := hL.toFinset.filter (fun s => v ∉ s)
  let D := ⋃ s ∈ T, convexHull ℝ (s : Set E)
  have hD : IsClosed D :=
    (T.finite_toSet.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hvD : v ∉ D := by
    intro hvD
    obtain ⟨s, hs, hvs⟩ := mem_iUnion₂.mp hvD
    obtain ⟨hsL, hnot⟩ := Finset.mem_filter.mp hs
    exact hnot ((L.vertex_mem_convexHull_iff hv (hL.mem_toFinset.mp hsL)).mp hvs)
  let V : Set L.space := Subtype.val ⁻¹' Dᶜ
  have hV : IsOpen V := hD.isOpen_compl.preimage continuous_subtype_val
  let x : L.space := ⟨v, L.vertices_subset_space hv⟩
  have af9 : V = {x} := by
    ext y
    constructor
    · intro hy
      obtain ⟨s, hs, hys⟩ := L.mem_space_iff.mp y.property
      have hvs : v ∈ s := by
        by_contra cUE
        exact hy (mem_iUnion₂.mpr ⟨s, Finset.mem_filter.mpr ⟨hL.mem_toFinset.mpr hs, cUE⟩, hys⟩)
      rw [cQ s hs hvs, Finset.coe_singleton, convexHull_singleton] at hys
      exact mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp hys))
    · intro hy
      obtain rfl := mem_singleton_iff.mp hy
      exact hvD
  exact hno x (af9 ▸ hV)
theorem acum
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (hdim : ∀ s ∈ L.faces, s.card ≤ 2)
    (u6 : ∀ v ∈ L.vertices, ∃ s ∈ L.faces, s.card = 2 ∧ v ∈ s) :
    ∃ (I : Type u) (_ : Finite I) (a b : I → E),
      (∀ i, a i ≠ b i) ∧
      L.space = ⋃ i, segment ℝ (a i) (b i) ∧
      ∀ i j, i ≠ j → segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j) ⊆ {a i, b i} := by
  classical
  let I := {s : Finset E | s ∈ L.faces ∧ s.card = 2}
  have hIfin : Set.Finite {s : Finset E | s ∈ L.faces ∧ s.card = 2} :=
    hL.subset (fun _ hs => hs.1)
  let : Finite I := hIfin.to_subtype
  have aqI (i : I) : ∃ a b : E, a ≠ b ∧ (i : Finset E) = {a, b} :=
    Finset.card_eq_two.mp i.property.2
  choose a b hab hpair using aqI
  have ahG (i : I) : convexHull ℝ (i.val : Set E) = segment ℝ (a i) (b i) := by
    rw [hpair i, Finset.coe_pair, convexHull_pair]
  refine ⟨I, inferInstance, a, b, hab, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp hx
      have hpos := (L.nonempty_of_mem_faces hs).card_pos
      have hle := hdim s hs
      by_cases hc : s.card = 2
      · exact mem_iUnion.mpr ⟨⟨s, hs, hc⟩, (ahG ⟨s, hs, hc⟩).subset hxs⟩
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
        have hvL : v ∈ L.vertices := by rw [L.mem_vertices, ← hv]; exact hs
        obtain ⟨t, ht, htc, hvt⟩ := u6 v hvL
        rw [hv, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hxs
        subst x
        exact mem_iUnion.mpr ⟨⟨t, ht, htc⟩, (ahG ⟨t, ht, htc⟩).subset
          (subset_convexHull ℝ (t : Set E) hvt)⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact L.convexHull_subset_space i.property.1 ((ahG i).symm.subset hi)
  · intro i j hij x hx
    have hxij : x ∈ convexHull ℝ (((i : Finset E) ∩ j : Finset E) : Set E) := by
      rw [Finset.coe_inter, ← L.convexHull_inter_convexHull i.property.1 j.property.1]
      exact ⟨(ahG i).symm.subset hx.1, (ahG j).symm.subset hx.2⟩
    have hne : (i : Finset E) ∩ j ≠ i := by
      intro heq
      have hsub : (i : Finset E) ⊆ j := heq ▸ Finset.inter_subset_right
      exact hij (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by
        rw [i.property.2, j.property.2])))
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne⟩)
    have hpos := (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxij⟩)).card_pos
    have hc : ((i : Finset E) ∩ j).card = 1 := by have := i.property.2; omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
    have hvi : v ∈ (i : Finset E) := Finset.inter_subset_left
      (by rw [hv]; exact Finset.mem_singleton_self v)
    rw [hv, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hxij
    rw [hxij]
    simpa only [hpair i, Finset.mem_insert, Finset.mem_singleton, mem_insert_iff,
      mem_singleton_iff] using hvi
theorem acun
    {E : Type u} [Qb E] [Qd ℝ E]
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (hdim : ∀ s ∈ L.faces, s.card ≤ 2)
    (hno : ∀ x : L.space, ¬IsOpen ({x} : Set L.space)) :
    ∃ (I : Type u) (_ : Finite I) (a b : I → E),
      (∀ i, a i ≠ b i) ∧
      L.space = ⋃ i, segment ℝ (a i) (b i) ∧
      ∀ i j, i ≠ j → segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j) ⊆ {a i, b i} :=
  acum L hL hdim
    (acul L hL hdim hno)
theorem acuj
    {E : Type u} [Qb E] [Qd ℝ E]
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (hdim : ∀ s ∈ L.faces, s.card ≤ 2) (hacc : Preperfect L.space) :
    ∃ (I : Type u) (_ : Finite I) (a b : I → E),
      (∀ i, a i ≠ b i) ∧
      L.space = ⋃ i, segment ℝ (a i) (b i) ∧
      ∀ i j, i ≠ j → segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j) ⊆ {a i, b i} := by
  apply acun L hL hdim
  intro x hx
  obtain ⟨U, hU, hUx⟩ := isOpen_induced_iff.mp hx
  have hxU : (x : E) ∈ U := by
    change x ∈ (Subtype.val : L.space → E) ⁻¹' U
    rw [hUx]
    exact mem_singleton x
  obtain ⟨y, hy, hyx⟩ := preperfect_iff_nhds.mp hacc x x.property U (hU.mem_nhds hxU)
  have hy' : (⟨y, hy.2⟩ : L.space) ∈ (Subtype.val : L.space → E) ⁻¹' U := hy.1
  rw [hUx, mem_singleton_iff] at hy'
  exact hyx (congrArg Subtype.val hy')
end PoincareMT.aY.aqa
end
section
open Set Metric AffineSubspace
namespace PoincareMT.aY.eEP
local notation "P2" => (ℝ × ℝ)
theorem acuh (a b : P2) : affineSpan ℝ ({a, b} : Set P2) ≠ ⊤ := by
  intro htop
  have hdim := (collinear_pair ℝ a b).finrank_le_one
  rw [← direction_affineSpan, htop, direction_top, finrank_top,
    Module.finrank_prod, Module.finrank_self] at hdim
  norm_num at hdim
theorem rAD
    {a c d v : P2} (h : a ∈ affineSpan ℝ ({c + v, d + v} : Set P2)) :
    v ∈ affineSpan ℝ ({a - c, a - d} : Set P2) := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  have ht' : AffineMap.lineMap c d t + v = a := by
    exact (show AffineMap.lineMap c d t + v = AffineMap.lineMap (c + v) (d + v) t from
      AffineMap.lineMap_vadd c d v t).trans ht
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨t, ?_⟩
  change AffineMap.lineMap (a -ᵥ c) (a -ᵥ d) t = v
  rw [← AffineMap.vsub_lineMap]
  change a - AffineMap.lineMap c d t = v
  rw [← ht']
  abel
theorem rAE
    {a b c v : P2} (h : c + v ∈ affineSpan ℝ ({a, b} : Set P2)) :
    v ∈ affineSpan ℝ ({a - c, b - c} : Set P2) := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨t, ?_⟩
  change AffineMap.lineMap (a -ᵥ c) (b -ᵥ c) t = v
  rw [← AffineMap.lineMap_vsub]
  change AffineMap.lineMap a b t - c = v
  rw [ht]
  abel
theorem act9
    {I J : Type*} [Finite I] [Finite J]
    (a b : I → P2) (c d : J → P2) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : P2, ‖v‖ < ε ∧ ∀ i j,
      a i ∉ affineSpan ℝ ({c j + v, d j + v} : Set P2) ∧
      b i ∉ affineSpan ℝ ({c j + v, d j + v} : Set P2) ∧
      c j + v ∉ affineSpan ℝ ({a i, b i} : Set P2) ∧
      d j + v ∉ affineSpan ℝ ({a i, b i} : Set P2) := by
  let A : ((I × Bool) × J) ⊕ (I × (J × Bool)) → AffineSubspace ℝ P2
    | Sum.inl ((i, r), j) => affineSpan ℝ
        ({(if r then b i else a i) - c j, (if r then b i else a i) - d j} : Set P2)
    | Sum.inr (i, (j, r)) => affineSpan ℝ
        ({a i - (if r then d j else c j), b i - (if r then d j else c j)} : Set P2)
  have hA : ∀ i, A i ≠ ⊤ := by
    intro i
    cases i <;> exact acuh _ _
  obtain ⟨v, hv, hav⟩ := (AffineSubspace.eg1 A hA).inter_open_nonempty
    (ball 0 ε) isOpen_ball ⟨0, mem_ball_self hε⟩
  have kO (i) : v ∉ A i := fun h => hav (mem_iUnion.mpr ⟨i, h⟩)
  refine ⟨v, mem_ball_zero_iff.mp hv, fun i j => ?_⟩
  exact ⟨fun h => kO (Sum.inl ((i, false), j)) (rAD h),
    fun h => kO (Sum.inl ((i, true), j)) (rAD h),
    fun h => kO (Sum.inr (i, (j, false))) (rAE h),
    fun h => kO (Sum.inr (i, (j, true))) (rAE h)⟩
end PoincareMT.aY.eEP
end
section
noncomputable section
open Set Topology
namespace PoincareMT.aY.dO.Annuli.bRq
local notation "I" => Icc (0 : ℝ) 1
theorem acnO
    {X C D : Type} [Qa X] [T2Space X]
    [Qa C] [CompactSpace C]
    [Qa D] [CompactSpace D]
    {N B : Set X}
    (HN : (C × I) ≃ₜ N) (HB : (D × I) ≃ₜ B)
    (biL : ∀ (x : C) (y : D) (s t : I),
      (HN (x,s) : X) = HB (y,t) ↔
        (HN (x,⟨0,by norm_num⟩) : X) = HB (y,⟨0,by norm_num⟩) ∧ s = t) :
    ∃ H : ((range (fun x : C => (HN (x,⟨0,by norm_num⟩) : X)) ∪
        range (fun y : D => (HB (y,⟨0,by norm_num⟩) : X)) : Set X) × I) ≃ₜ
        ((N ∪ B : Set X) : Type),
      (∀ x t, (H (⟨(HN (x,⟨0,by norm_num⟩) : X),
        mem_union_left (range (fun y : D => (HB (y,⟨0,by norm_num⟩) : X)))
          (mem_range_self x)⟩,t) : X) = HN (x,t)) ∧
      ∀ y t, (H (⟨(HB (y,⟨0,by norm_num⟩) : X),
        mem_union_right (range (fun x : C => (HN (x,⟨0,by norm_num⟩) : X)))
          (mem_range_self y)⟩,t) : X) = HB (y,t) := by
  let C' : Bool → Type := fun i => match i with
    | false => C
    | true => D
  letI (i : Bool) : Qa (C' i) := by
    cases i <;> dsimp [C'] <;> infer_instance
  letI (i : Bool) : CompactSpace (C' i) := by
    cases i <;> dsimp [C'] <;> infer_instance
  let b : ∀ i, C' i → X := fun i => match i with
    | false => fun x => (HN (x,⟨0,by norm_num⟩) : X)
    | true => fun y => (HB (y,⟨0,by norm_num⟩) : X)
  let f : ∀ i, C' i × I → X := fun i => match i with
    | false => fun z => (HN (z.1,z.2) : X)
    | true => fun z => (HB (z.1,z.2) : X)
  have hf : ∀ i, Qf (f i) := by
    intro i
    cases i
    · exact continuous_subtype_val.comp HN.continuous
    · exact continuous_subtype_val.comp HB.continuous
  have hzero : ∀ i x, f i (x,⟨0,by norm_num⟩) = b i x := by
    intro i x
    cases i <;> rfl
  have acnQ : ∀ i j (x : C' i) (y : C' j) (s t : I),
      f i (x,s) = f j (y,t) ↔ b i x = b j y ∧ s = t := by
    intro i j x y s t
    cases i <;> cases j
    · apply i2s
      intro p q hpq
      exact HN.injective (Subtype.ext hpq)
    · simpa [b, f, C'] using biL x y s t
    · simpa only [eq_comm] using biL y x t s
    · apply i2s
      intro p q hpq
      exact HB.injective (Subtype.ext hpq)
  obtain ⟨H₀,hH,a6S⟩ :=
    rza C' b f hf hzero acnQ
  have hbase : (⋃ i, range (b i)) =
      range (fun x : C => (HN (x,⟨0,by norm_num⟩) : X)) ∪
        range (fun y : D => (HB (y,⟨0,by norm_num⟩) : X)) := by
    ext z
    simp [b, C']
  have acnR : range (fun z : C × I => (HN z : X)) = N := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact (HN p).property
    · intro hz
      obtain ⟨p,hp⟩ := HN.surjective ⟨z,hz⟩
      exact ⟨p,congrArg Subtype.val hp⟩
  have acnS : range (fun z : D × I => (HB z : X)) = B := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact (HB p).property
    · intro hz
      obtain ⟨p,hp⟩ := HB.surjective ⟨z,hz⟩
      exact ⟨p,congrArg Subtype.val hp⟩
  have htarget : (⋃ i, range (f i)) = N ∪ B := by
    rw [show (⋃ i, range (f i)) =
      range (fun z : C × I => (HN z : X)) ∪
        range (fun z : D × I => (HB z : X)) by
      ext z
      simp [f, C']]
    rw [acnR,acnS]
  let acnT := (Homeomorph.setCongr hbase.symm).prodCongr (Homeomorph.refl I)
  let c7V := Homeomorph.setCongr htarget
  let H := acnT.trans (H₀.trans c7V)
  refine ⟨H,?_,?_⟩
  · intro x t
    change (H₀ (⟨b false x,mem_iUnion.mpr ⟨false,mem_range_self x⟩⟩,t) : X) = f false (x,t)
    exact hH false x t
  · intro y t
    change (H₀ (⟨b true y,mem_iUnion.mpr ⟨true,mem_range_self y⟩⟩,t) : X) = f true (y,t)
    exact hH true y t
end PoincareMT.aY.dO.Annuli.bRq
end
end
section
open Set
namespace AddCircle
theorem acip {E : Type*} [Qa E]
    (p : ℝ) [Fact (0 < p)] {B : Set E} {a b eta delta : ℝ}
    (jh : 0 < eta) (hdelta : 0 ≤ delta)
    (ha : 0 ≤ a - eta) (hab : a + eta ≤ b - eta) (hb : b + eta ≤ p)
    {f : E × ℝ → AddCircle p} (hc : ContinuousOn f (B ×ˢ Icc (-delta) delta))
    (hf : MapsTo f (B ×ˢ Icc (-delta) delta)
      (bw6 p (a - eta) (a + eta) ∪
        bw6 p (b - eta) (b + eta))) :
    ∀ x ∈ B,
      (f (x, 0) = (a : Qc p) →
        MapsTo (fun t => f (x, t)) (Icc (-delta) delta)
          (bw6 p (a - eta) (a + eta))) ∧
      (f (x, 0) = (b : Qc p) →
        MapsTo (fun t => f (x, t)) (Icc (-delta) delta)
          (bw6 p (b - eta) (b + eta))) := by
  intro x hx
  let g : ℝ → Qc p := fun t => f (x, t)
  have hgc : ContinuousOn g (Icc (-delta) delta) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx, ht⟩)
  have hpre : IsPreconnected (g '' Icc (-delta) delta) :=
    isPreconnected_Icc.image g hgc
  have hsub : g '' Icc (-delta) delta ⊆
      bw6 p (a - eta) (a + eta) ∪
        bw6 p (b - eta) (b + eta) := by
    rintro _ ⟨t, ht, rfl⟩
    exact hf ⟨hx, ht⟩
  have hdis := acha p ha hab hb
  have hzero : (0 : ℝ) ∈ Icc (-delta) delta := ⟨by linarith, hdelta⟩
  constructor
  · intro zW
    have hbase : g 0 ∈ bw6 p (a - eta) (a + eta) := by
      change f (x, 0) ∈ _
      rw [zW]
      exact ⟨a, ⟨by linarith, by linarith⟩, rfl⟩
    have hleft := hpre.subset_left_of_subset_union
      (gYR p _ _) (gYR p _ _)
      hdis hsub ⟨g 0, ⟨0, hzero, rfl⟩, hbase⟩
    intro t ht
    exact hleft ⟨t, ht, rfl⟩
  · intro zW
    have hbase : g 0 ∈ bw6 p (b - eta) (b + eta) := by
      change f (x, 0) ∈ _
      rw [zW]
      exact ⟨b, ⟨by linarith, by linarith⟩, rfl⟩
    have hright := hpre.subset_right_of_subset_union
      (gYR p _ _) (gYR p _ _)
      hdis hsub ⟨g 0, ⟨0, hzero, rfl⟩, hbase⟩
    intro t ht
    exact hright ⟨t, ht, rfl⟩
theorem aciq {E : Type*} [Qa E]
    (p : ℝ) [Fact (0 < p)] {S : Set E} {a b eta : ℝ}
    (jh : 0 ≤ eta) (ha : 0 ≤ a - eta)
    (hab : a + eta ≤ b - eta) (hb : b + eta ≤ p)
    {f : E → Qc p} (hc : Qj f S)
    (hf : MapsTo f S (bw6 p (a - eta) (a + eta) ∪
      bw6 p (b - eta) (b + eta))) :
    ∃ v : E → ℝ, Qj v S ∧
      (∀ x ∈ S, (v x : Qc p) = f x) ∧
      (∀ x ∈ S, v x ∈ Ioo (0 : ℝ) p) ∧
      (∀ x ∈ S, f x ∈ bw6 p (a - eta) (a + eta) ↔
        v x ∈ Ioo (a - eta) (a + eta)) ∧
      ∀ x ∈ S, f x ∈ bw6 p (b - eta) (b + eta) ↔
        v x ∈ Ioo (b - eta) (b + eta) := by
  let J := openPartialHomeomorphCoe p 0
  have rwU : a + eta ≤ p := by linarith
  have rwV : 0 ≤ b - eta := by linarith
  have htarget : MapsTo f S J.target := by
    intro x hx
    rcases hf hx with h | h
    · exact rwu p ha rwU h
    · exact rwu p rwV hb h
  let v : E → ℝ := fun x => J.symm (f x)
  have hval (x : E) (hx : x ∈ S) : (v x : Qc p) = f x :=
    J.right_inv (htarget hx)
  have hsource (x : E) (hx : x ∈ S) : v x ∈ Ioo (0 : ℝ) p := by
    have h := J.map_target (htarget hx)
    change v x ∈ Ioo (0 : ℝ) (0 + p) at h
    simpa only [zero_add] using h
  refine ⟨v, J.continuousOn_invFun.comp hc htarget, hval, hsource, ?_, ?_⟩
  · intro x hx
    rw [← hval x hx]
    exact rwt p ha rwU
      ⟨(hsource x hx).1.le, (hsource x hx).2⟩
  · intro x hx
    rw [← hval x hx]
    exact rwt p rwV hb
      ⟨(hsource x hx).1.le, (hsource x hx).2⟩
end AddCircle
end
section
open Set
namespace amA
variable {P X : Type*} [Qa P] [Qa X]
theorem acih
    (q r : Qe (P × ℝ) X) (S : Set X)
    (hq : ∀ z ∈ q.source, q z ∈ S ↔ z.2 = 0)
    (hr : ∀ z ∈ r.source, r z ∈ S ↔ z.2 = 0) :
    ∀ z ∈ (q.trans r.symm).source, ((q.trans r.symm) z).2 = 0 ↔ z.2 = 0 := by
  intro z hz
  have hzq : z ∈ q.source := hz.1
  have hzr : q z ∈ r.target := hz.2
  change (r.symm (q z)).2 = 0 ↔ z.2 = 0
  calc
    _ ↔ r (r.symm (q z)) ∈ S := (hr _ (r.map_target hzr)).symm
    _ ↔ q z ∈ S := by rw [r.right_inv hzr]
    _ ↔ z.2 = 0 := hq z hzq
theorem acii
    (q r : Qe (P × ℝ) X) (x : P)
    (hqx : (x, (0 : ℝ)) ∈ q.source) (hrx : (x, (0 : ℝ)) ∈ r.source)
    (hzero : q (x, 0) = r (x, 0)) :
    (x, (0 : ℝ)) ∈ (q.trans r.symm).source ∧
      (q.trans r.symm) (x, 0) = (x, 0) := by
  constructor
  · refine ⟨hqx, ?_⟩
    change q (x, 0) ∈ r.target
    rw [hzero]
    exact r.map_source hrx
  · change r.symm (q (x, 0)) = (x, 0)
    rw [hzero, r.left_inv hrx]
theorem acil
    (q r t : Qe (P × ℝ) X) (x : P)
    (hbase : (q.trans r.symm) (x, 0) = (x, 0))
    {s₁ s₂ s₃ : SignType}
    (hqr : bwU (q.trans r.symm) x s₁)
    (hrt : bwU (r.trans t.symm) x s₂)
    (hqt : bwU (q.trans t.symm) x s₃) : s₂ * s₁ = s₃ := by
  have hrt' : bwU (r.trans t.symm) ((q.trans r.symm) (x, 0)).1 s₂ := by
    rw [hbase]
    exact hrt
  obtain ⟨hsource, heq⟩ := rdh q.symm r.symm t.symm
  exact ((hqr.trans hrt').rdg hsource heq).unique hqt
end amA
end
section
open Set
namespace PoincareMT.aY
theorem rqn
    {X P : Type*} [Qa X] [Qa P]
    (H : Qe X (P × ℝ)) {R S : Set X} (T : Set P)
    (wD : ∀ y ∈ H.source, y ∈ R ↔ (H y).1 ∈ T)
    (aj9 : ∀ y ∈ H.source, y ∈ S ↔ (H y).1 ∈ T ∧ (H y).2 = 0)
    (x : (Subtype.val : R → X) ⁻¹' S) (hx : ((x : R) : X) ∈ H.source) :
    ∃ q : Qe (((Subtype.val : R → X) ⁻¹' S) × ℝ) R,
      (x, (0 : ℝ)) ∈ q.source ∧
      q.target ⊆ (Subtype.val : R → X) ⁻¹' H.source ∧
      (∀ s, (s, (0 : ℝ)) ∈ q.source → q (s, 0) = (s : R)) ∧
      (∀ z ∈ q.source, (H (q z : X)).2 = z.2) ∧
      ∀ z ∈ q.source, (q z : X) ∈ S ↔ z.2 = 0 := by
  have himage : H.IsImage R (T ×ˢ (univ : Set ℝ)) := by
    intro y hy
    exact ⟨fun ht => (wD y hy).mpr ht.1,
      fun hR => ⟨(wD y hy).mp hR, mem_univ _⟩⟩
  obtain ⟨r, hrS, _, aDn, _⟩ := himage.kfd (x : R) hx
  let c : (T ×ˢ (univ : Set ℝ)) ≃ₜ (T × ℝ) :=
    (Homeomorph.Set.prod T (univ : Set ℝ)).trans
      ((Homeomorph.refl T).prodCongr (Homeomorph.Set.univ ℝ))
  let f := r.transHomeomorph c
  have hnormal (y : R) (hy : y ∈ f.source) : (f y).2 = (H (y : X)).2 := by
    change (r y : P × ℝ).2 = (H (y : X)).2
    exact congrArg Prod.snd (aDn y hy)
  have hsource (y : R) (hy : y ∈ f.source) : (y : X) ∈ H.source := by
    change y ∈ (Subtype.val : R → X) ⁻¹' H.source
    rw [← hrS]
    exact hy
  let S' : Set R := (Subtype.val : R → X) ⁻¹' S
  have hpair : ∀ y ∈ f.source, y ∈ S' ↔ (f y).2 = 0 := by
    intro y hy
    change (y : X) ∈ S ↔ (f y).2 = 0
    rw [hnormal y hy]
    have hT : (H (y : X)).1 ∈ T := (wD y (hsource y hy)).mp y.property
    exact (aj9 y (hsource y hy)).trans
      ⟨And.right, fun hz => ⟨hT, hz⟩⟩
  have hxf : (x : R) ∈ f.source := by
    change (x : R) ∈ r.source
    rw [hrS]
    exact hx
  obtain ⟨q, hxq, hqf, cZY, kpK⟩ :=
    amA.rcW f S' hpair x hxf
  refine ⟨q, hxq, ?_, cZY, ?_, ?_⟩
  · exact fun y hy => hsource y (hqf hy)
  · intro z hz
    exact (hnormal (q z) (hqf (q.map_source hz))).symm.trans (kpK z hz)
  · intro z hz
    change q z ∈ S' ↔ z.2 = 0
    rw [hpair (q z) (hqf (q.map_source hz)), kpK z hz]
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
variable {X : Type*} [Qa X]
structure dvf (R : Set X) where
  overlap : Set X
  positive : Set X
  negative : Set X
  gYP : IsOpen overlap
  dZI : IsOpen positive
  eDS : IsOpen negative
  efB : positive = R ∪ overlap
  eAW : negative = (interior R)ᶜ ∪ overlap
  inter_eq : positive ∩ negative = overlap
  cover : positive ∪ negative = univ
  frontier_subset : frontier R ⊆ overlap
  motion : C(unitInterval × X, X)
  gXV : ∀ x, motion (0, x) = x
  iZ4 : ∀ t, MapsTo (fun x => motion (t, x)) overlap overlap
  gc3 : ∀ t, MapsTo (fun x => motion (t, x)) R R
  kpx : ∀ t, MapsTo (fun x => motion (t, x)) (interior R)ᶜ (interior R)ᶜ
  gc4 : MapsTo (fun x => motion (1, x)) overlap (frontier R)
namespace dvf
variable {R : Set X} (C : dvf R)
theorem dDZ : R ⊆ C.positive := by rw [C.efB]; exact subset_union_left
theorem rpd : (interior R)ᶜ ⊆ C.negative := by
  rw [C.eAW]; exact subset_union_left
end dvf
end PoincareMT.aY
end
section
open Set
namespace FundamentalGroup
variable {X : Type*} [Qa X] {S F T A B : Set X}
theorem e4S (hSF : S ⊆ F)
    (xO : ∀ x ∈ S, connectedComponentIn F x = S) (x : S) :
    Function.Injective (map (ContinuousMap.inclusion hSF) x) := by
  intro p q hpq
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      exact Path.Homotopic.Quotient.eq.mpr
        (Path.Homotopic.re3 hSF xO
          (Path.Homotopic.Quotient.eq.mp hpq))
theorem m8U (hSF : S ⊆ F)
    (hS : IsClopen ((Subtype.val : F → X) ⁻¹' S)) (x : S) :
    Function.Injective (map (ContinuousMap.inclusion hSF) x) := by
  intro p q hpq
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.mp hpq
      have hmem (z : unitInterval × unitInterval) : (H z : X) ∈ S := by
        apply hS.map_mem H.continuous (0, 0) _ z
        have h₀ : (H (0, 0) : X) = (x : X) :=
          congrArg Subtype.val ((H.map_zero_left 0).trans
            (p.map (continuous_inclusion hSF)).source)
        simpa only [mem_preimage, h₀] using x.property
      apply Path.Homotopic.Quotient.eq.mpr
      refine ⟨{
        toFun := fun z => ⟨H z, hmem z⟩
        continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
        map_zero_left := fun t => Subtype.ext
          (congrArg (fun y : F => (y : X)) (H.map_zero_left t))
        map_one_left := fun t => Subtype.ext
          (congrArg (fun y : F => (y : X)) (H.map_one_left t))
        prop' := fun t z hz => Subtype.ext
          (congrArg (fun y : F => (y : X)) (H.prop t z hz)) }⟩
theorem rqI
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hF : F = A ∪ B) (hAF : A ⊆ F) (x : A) :
    Function.Injective (map (ContinuousMap.inclusion hAF) x) := by
  have hcompl : ((Subtype.val : F → X) ⁻¹' A)ᶜ =
      (Subtype.val : F → X) ⁻¹' B := by
    ext y
    have hy : (y : X) ∈ A ∪ B := hF ▸ y.property
    exact ⟨fun h => hy.resolve_left h,
      fun hB hA => Set.disjoint_left.mp hAB hA hB⟩
  apply m8U hAF _ x
  exact ⟨hA.preimage continuous_subtype_val,
    isClosed_compl_iff.mp (hcompl ▸ hB.preimage continuous_subtype_val)⟩
theorem rnK (hSF : S ⊆ F) (hFT : F ⊆ T) (x : S)
    (h₁ : Function.Injective (map (ContinuousMap.inclusion hSF) x))
    (h₂ : Function.Injective (map (ContinuousMap.inclusion hFT)
      ((ContinuousMap.inclusion hSF) x))) :
    Function.Injective (map (ContinuousMap.inclusion (hSF.trans hFT)) x) := by
  have heq : ContinuousMap.inclusion (hSF.trans hFT) =
      (ContinuousMap.inclusion hFT).comp (ContinuousMap.inclusion hSF) := rfl
  rw [heq, map_comp]
  exact h₂.comp h₁
theorem rud
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hF : F = A ∪ B) (hSA : S ⊆ A)
    (xO : ∀ x ∈ S, connectedComponentIn A x = S)
    (hinj : ∀ x : F, Function.Injective
      (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)) x)) (x : S) :
    Function.Injective (map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) x) := by
  have hAF : A ⊆ F := hF.symm ▸ subset_union_left
  have hSF := hSA.trans hAF
  have acbj := e4S hSA xO x
  have i0w := rqI hA hB hAB hF hAF
    ((ContinuousMap.inclusion hSA) x)
  have acbk := rnK hSA hAF x acbj i0w
  have heq : (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)).comp
        (ContinuousMap.inclusion hSF) := rfl
  rw [heq, map_comp]
  exact (hinj ((ContinuousMap.inclusion hSF) x)).comp acbk
end FundamentalGroup
end
section
open Set
namespace FundamentalGroup
variable {X : Type*} [Qa X] {S F T A B : Set X}
theorem rum (hSF : S ⊆ F) (hFT : F ⊆ T)
    (hS : IsClopen ((Subtype.val : F → X) ⁻¹' S)) (x : F) (hx : (x : X) ∈ S)
    (hinj : Function.Injective (map (ContinuousMap.inclusion (hSF.trans hFT))
      (⟨x, hx⟩ : S))) :
    Function.Injective (map (ContinuousMap.inclusion hFT) x) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
  have hmem (c : Path x x) (t : unitInterval) : (c t : X) ∈ S :=
    hS.map_mem c.continuous 0 (by simpa using hx) t
  let lift (c : Path x x) : Path (⟨x, hx⟩ : S) ⟨x, hx⟩ := {
    toFun := fun t => ⟨c t, hmem c t⟩
    continuous_toFun := (continuous_subtype_val.comp c.continuous).subtype_mk _
    source' := Subtype.ext (congrArg (fun y : F => (y : X)) c.source)
    target' := Subtype.ext (congrArg (fun y : F => (y : X)) c.target) }
  have h : Path.Homotopic.Quotient.mk (lift a) = Path.Homotopic.Quotient.mk (lift b) :=
    hinj hab
  exact congrArg (map (ContinuousMap.inclusion hSF) (⟨x, hx⟩ : S)) h
theorem ko4
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hF : F = A ∪ B) (hFT : F ⊆ T)
    (iSQ : ∀ (hAT : A ⊆ T) (x : A),
      Function.Injective (map (ContinuousMap.inclusion hAT) x))
    (gbl : ∀ (hBT : B ⊆ T) (x : B),
      Function.Injective (map (ContinuousMap.inclusion hBT) x)) (x : F) :
    Function.Injective (map (ContinuousMap.inclusion hFT) x) := by
  have hAF : A ⊆ F := hF.symm ▸ subset_union_left
  have hBF : B ⊆ F := hF.symm ▸ subset_union_right
  have hcompl : ((Subtype.val : F → X) ⁻¹' A)ᶜ =
      (Subtype.val : F → X) ⁻¹' B := by
    ext y
    have hy : (y : X) ∈ A ∪ B := by rw [← hF]; exact y.property
    have hn := Set.disjoint_left.mp hAB
    simp only [mem_compl_iff, mem_preimage]
    exact ⟨fun h => hy.resolve_left h, fun hB hA => hn hA hB⟩
  have hclopen : IsClopen ((Subtype.val : F → X) ⁻¹' A) :=
    ⟨hA.preimage continuous_subtype_val,
      isClosed_compl_iff.mp (hcompl ▸ hB.preimage continuous_subtype_val)⟩
  have hx : (x : X) ∈ A ∪ B := by rw [← hF]; exact x.property
  rcases hx with hx | hx
  · exact rum hAF hFT hclopen x hx
      (iSQ (hAF.trans hFT) ⟨x, hx⟩)
  · have acbP : IsClopen ((Subtype.val : F → X) ⁻¹' B) := hcompl ▸ hclopen.compl
    exact rum hBF hFT acbP x hx
      (gbl (hBF.trans hFT) ⟨x, hx⟩)
end FundamentalGroup
end
section
open Set Metric
open scoped unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
theorem nbS (s t : unitInterval)
    (h : acZ s = acZ t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have hxy := congrArg Subtype.val h
  rw [Wall.dYM, Wall.dYM] at hxy
  have hs0 := s.property.1
  have hs1 := s.property.2
  have ht0 := t.property.1
  have ht1 := t.property.2
  split_ifs at hxy <;>
    have hx := congrFun hxy 0 <;>
    have hy := congrFun hxy 1 <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  all_goals
    first
    | exact Or.inl (Subtype.ext (by linarith))
    | exact Or.inr (Or.inl ⟨Subtype.ext (by change (s : ℝ) = 0; linarith),
        Subtype.ext (by change (t : ℝ) = 1; linarith)⟩)
    | exact Or.inr (Or.inr ⟨Subtype.ext (by change (s : ℝ) = 1; linarith),
        Subtype.ext (by change (t : ℝ) = 0; linarith)⟩)
theorem f9b : Function.Surjective acZ := by
  intro x
  have hn : ‖(x : V2)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hx0 : -1 ≤ x.val 0 ∧ x.val 0 ≤ 1 := by
    exact abs_le.mp (by simpa only [Real.norm_eq_abs, hn] using norm_le_pi_norm x.val 0)
  have hx1 : -1 ≤ x.val 1 ∧ x.val 1 ≤ 1 := by
    exact abs_le.mp (by simpa only [Real.norm_eq_abs, hn] using norm_le_pi_norm x.val 1)
  have kH : x.val 1 = -1 ∨ x.val 0 = 1 ∨ x.val 1 = 1 ∨ x.val 0 = -1 := by
    by_contra! kH
    have hlt : ‖x.val‖ < 1 := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr (by
      intro i
      fin_cases i
      · exact abs_lt.mpr ⟨lt_of_le_of_ne hx0.1 kH.2.2.2.symm,
          lt_of_le_of_ne hx0.2 kH.2.1⟩
      · exact abs_lt.mpr ⟨lt_of_le_of_ne hx1.1 kH.1.symm,
          lt_of_le_of_ne hx1.2 kH.2.2.1⟩)
    linarith
  rcases kH with h | h | h | h
  · let t : unitInterval := ⟨(x.val 0 + 1) / 8, ⟨by linarith, by linarith⟩⟩
    refine ⟨t, Subtype.ext ?_⟩
    rw [Wall.dYM, if_pos (show (t : ℝ) ≤ 1 / 4 by dsimp [t]; linarith)]
    ext i
    fin_cases i <;> simp [t, h]
    all_goals ring
  · by_cases acR : x.val 1 = -1
    · let t : unitInterval := ⟨1 / 4, by norm_num⟩
      refine ⟨t, Subtype.ext ?_⟩
      rw [Wall.dYM]
      ext i
      fin_cases i <;> norm_num [t, h, acR]
    · let t : unitInterval := ⟨(x.val 1 + 3) / 8, ⟨by linarith, by linarith⟩⟩
      refine ⟨t, Subtype.ext ?_⟩
      rw [Wall.dYM,
        if_neg (show ¬(t : ℝ) ≤ 1 / 4 by dsimp [t]; intro ht; apply acR; linarith),
        if_pos (show (t : ℝ) ≤ 1 / 2 by dsimp [t]; linarith)]
      ext i
      fin_cases i <;> simp [t, h]
      all_goals ring
  · by_cases hright : x.val 0 = 1
    · let t : unitInterval := ⟨1 / 2, by norm_num⟩
      refine ⟨t, Subtype.ext ?_⟩
      rw [Wall.dYM]
      ext i
      fin_cases i <;> norm_num [t, h, hright]
    · let t : unitInterval := ⟨(5 - x.val 0) / 8, ⟨by linarith, by linarith⟩⟩
      refine ⟨t, Subtype.ext ?_⟩
      rw [Wall.dYM,
        if_neg (show ¬(t : ℝ) ≤ 1 / 4 by dsimp [t]; linarith),
        if_neg (show ¬(t : ℝ) ≤ 1 / 2 by dsimp [t]; intro ht; apply hright; linarith),
        if_pos (show (t : ℝ) ≤ 3 / 4 by dsimp [t]; linarith)]
      ext i
      fin_cases i <;> simp [t, h]
      all_goals ring
  · by_cases htop : x.val 1 = 1
    · let t : unitInterval := ⟨3 / 4, by norm_num⟩
      refine ⟨t, Subtype.ext ?_⟩
      rw [Wall.dYM]
      ext i
      fin_cases i <;> norm_num [t, h, htop]
    · let t : unitInterval := ⟨(7 - x.val 1) / 8, ⟨by linarith, by linarith⟩⟩
      refine ⟨t, Subtype.ext ?_⟩
      rw [Wall.dYM,
        if_neg (show ¬(t : ℝ) ≤ 1 / 4 by dsimp [t]; linarith),
        if_neg (show ¬(t : ℝ) ≤ 1 / 2 by dsimp [t]; linarith),
        if_neg (show ¬(t : ℝ) ≤ 3 / 4 by dsimp [t]; intro ht; apply htop; linarith)]
      ext i
      fin_cases i <;> simp [t, h]
      all_goals ring
theorem kqy : Topology.IsQuotientMap acZ :=
  .of_surjective_continuous f9b acZ.continuous
variable {Y : Type*} [Qa Y]
theorem iSq {y : Y} (p : Path y y) :
    ∃ gamma : C(Q, Y), ∀ t : unitInterval, gamma (acZ t) = p t := by
  have xg : Function.FactorsThrough p.toContinuousMap acZ := by
    intro s t h
    rcases nbS s t h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact p.source.trans p.target.symm
    · exact p.target.trans p.source.symm
  refine ⟨kqy.lift p.toContinuousMap xg, ?_⟩
  intro t
  exact congrArg (fun f : C(unitInterval, Y) => f t)
    (kqy.lift_comp p.toContinuousMap xg)
theorem dYg (gamma : C(Q, Y))
    (h : (acZ.map gamma.continuous).Homotopic
      (Path.refl (gamma ajf))) : gamma.Nullhomotopic := by
  obtain ⟨H⟩ := h
  let P : C(unitInterval, C(unitInterval, Y)) :=
    (H.toHomotopy.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry
  have xg : Function.FactorsThrough P acZ := by
    intro s t h
    rcases nbS s t h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · ext v
      exact (H.source v).trans (H.target v).symm
    · ext v
      exact (H.target v).trans (H.source v).symm
  let L := kqy.lift P xg
  have hL (s t : unitInterval) : L (acZ s) t = H (t, s) :=
    congrArg (fun f : C(unitInterval, C(unitInterval, Y)) => f s t)
      (kqy.lift_comp P xg)
  refine ⟨gamma ajf, ⟨{
    toContinuousMap := L.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro x
    obtain ⟨s, rfl⟩ := f9b x
    exact (hL s 0).trans (H.toHomotopy.apply_zero s)
  · intro x
    obtain ⟨s, rfl⟩ := f9b x
    exact (hL s 1).trans (H.toHomotopy.apply_one s)
theorem rqu
    {Z : Type*} [Qa Z] (i : C(Y, Z)) (y : Y) :
    Function.Injective (FundamentalGroup.map i y) ∨
      ∃ (gamma : C(Q, Y)) (f : C(closedBall (0 : V2) 1, Z)),
        gamma ajf = y ∧
        (∀ x : Q, f ⟨x, sphere_subset_closedBall x.property⟩ = i (gamma x)) ∧
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ≠ 1 := by
  classical
  by_cases hinj : Function.Injective (FundamentalGroup.map i y)
  · exact Or.inl hinj
  right
  have hex : ∃ c : FundamentalGroup Y y, c ≠ 1 ∧ FundamentalGroup.map i y c = 1 := by
    by_contra! h
    apply hinj
    intro v w hvw
    have hc : FundamentalGroup.map i y (v * w⁻¹) = 1 := by
      rw [map_mul, map_inv, hvw, mul_inv_cancel]
    have hunit : v * w⁻¹ = 1 := by
      by_contra hne
      exact h _ hne hc
    exact mul_inv_eq_one.mp hunit
  obtain ⟨c, hc, hci⟩ := hex
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  obtain ⟨gamma, kN⟩ := iSq p
  have hbase : gamma ajf = y := by
    simpa only [Path.source] using kN 0
  have hpi : (p.map i.continuous).Homotopic (Path.refl (i y)) :=
    Path.Homotopic.Quotient.exact hci
  have aM0 : (acZ.map (i.comp gamma).continuous) =
      (p.map i.continuous).cast (congrArg i hbase) (congrArg i hbase) := by
    ext t
    exact congrArg i (kN t)
  have aag : (i.comp gamma).Nullhomotopic := by
    apply dYg
    rw [aM0]
    have href : (Path.refl (i y)).cast (congrArg i hbase) (congrArg i hbase) =
        Path.refl ((i.comp gamma) ajf) := by
      ext t
      exact (congrArg i hbase).symm
    simpa only [href] using hpi.pathCast (congrArg i hbase) (congrArg i hbase)
  obtain ⟨f, hf⟩ := aag.egF (i.comp gamma)
  refine ⟨gamma, f, hbase, hf, ?_⟩
  intro cii
  have hgp : (acZ.map gamma.continuous).Homotopic
      (Path.refl (gamma ajf)) := Path.Homotopic.Quotient.exact cii
  have heq : (acZ.map gamma.continuous).cast hbase.symm hbase.symm = p := by
    ext t
    exact kN t
  have acbc : p.Homotopic (Path.refl y) := by
    have hh := hgp.pathCast hbase.symm hbase.symm
    have href : (Path.refl (gamma ajf)).cast hbase.symm hbase.symm =
        Path.refl y := by
      ext t
      exact hbase
    simpa only [heq, href] using hh
  exact hc (Path.Homotopic.Quotient.eq.mpr acbc)
end PoincareMT.aY.dO
end
section
open Set
namespace ContinuousMap
variable {X Y : Type*} [Qa X] [Qa Y]
  [RegularSpace Y] [T1Space Y]
theorem absn (q : C(X, Y)) (hq : Function.Surjective q)
    (a b : Y) (hab : a ≠ b)
    (abD : ∀ x y, q x = q y ↔ x = y ∨
      (q x = a ∧ q y = a) ∨ (q x = b ∧ q y = b))
    (R : Qe X Y)
    (hRs : R.source = (q ⁻¹' ({a, b} : Set Y))ᶜ) (hRt : R.target = ({a, b} : Set Y)ᶜ)
    (hRq : EqOn R q R.source) (h : Qe Y Y)
    (hhs : h.source = univ) (hb : b ∉ h.target)
    {V : Set Y} (hV : IsOpen V) (ha : a ∈ V) (hfix : EqOn h id V) :
    ∃ (g : C(X, X)) (c : X),
      q c = h b ∧ q c ≠ a ∧ q c ≠ b ∧
      EqOn g id (q ⁻¹' V) ∧
      (∀ x, q x ≠ a → g x = R.symm (h (q x))) ∧
      (∀ x, q (g x) = h (q x)) ∧
      (∀ x y, g x = g y ↔ x = y ∨ (q x = b ∧ q y = b)) ∧
      range g = q ⁻¹' h.target ∧
      ∃ Rg : Qe X X,
        Rg.source = (q ⁻¹' {b})ᶜ ∧ Rg.target = (q ⁻¹' h.target) \ {c} ∧
        EqOn Rg g Rg.source := by
  obtain ⟨g, c, hqc, gWh, gWi, a5W, fwI, hqg, e3M, cDv⟩ :=
    q.absO hq a b hab abD R hRs hRt hRq h hhs hb hV ha hfix
  have b74 (y : Y) : y ∈ h.source := hhs.symm ▸ mem_univ y
  have hha : h a = a := hfix ha
  have klP {y : Y} (hy : y ≠ a) : h y ≠ a := by
    intro he
    exact hy (h.injOn (b74 y) (b74 a) (he.trans hha.symm))
  have hhb (y : Y) : h y ≠ b := fun he => hb (he ▸ h.map_source (b74 y))
  have hVb : b ∉ V := by
    intro hbV
    have hm := h.map_source (b74 b)
    have he : h b = b := hfix hbV
    rw [he] at hm
    exact hb hm
  have hhbV : h b ∉ V := by
    intro hhV
    have he : h (h b) = h b := hfix hhV
    exact hhb b (h.injOn (b74 _) (b74 _) he)
  have bAm (x : X) : x ∈ R.source ↔ q x ≠ a ∧ q x ≠ b := by
    rw [hRs]
    simp only [mem_compl_iff, mem_preimage, mem_insert_iff, mem_singleton_iff, not_or]
  have dZB (y : Y) : y ∈ R.target ↔ y ≠ a ∧ y ≠ b := by
    rw [hRt]
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  have hcR : c ∈ R.source := (bAm c).mpr ⟨gWh, gWi⟩
  have hRc : R c = h b := (hRq hcR).trans hqc
  let e := R.trans (h.trans R.symm)
  have hes : e.source = (q ⁻¹' {b})ᶜ \ (q ⁻¹' {a}) := by
    ext x
    change (x ∈ R.source ∧ R x ∈ h.source ∧ h (R x) ∈ R.target) ↔
      (q x ≠ b ∧ q x ≠ a)
    constructor
    · intro hx
      exact (bAm x).mp hx.1 |>.symm
    · rintro ⟨hxb, hxa⟩
      have hxs : x ∈ R.source := (bAm x).mpr ⟨hxa, hxb⟩
      refine ⟨hxs, b74 _, (dZB _).mpr ⟨?_, hhb _⟩⟩
      exact klP ((dZB _).mp (R.map_source hxs)).1
  have het : e.target = ((q ⁻¹' h.target) \ {c}) \ (q ⁻¹' {a}) := by
    ext y
    change ((y ∈ R.source ∧ R y ∈ h.target) ∧ h.symm (R y) ∈ R.target) ↔
      ((q y ∈ h.target ∧ y ≠ c) ∧ q y ≠ a)
    constructor
    · rintro ⟨⟨hys, hyt⟩, hi⟩
      refine ⟨⟨(hRq hys) ▸ hyt, ?_⟩, ((bAm y).mp hys).1⟩
      intro hyc
      have hineq := ((dZB _).mp hi).2
      rw [hyc, hRc, h.left_inv (b74 b)] at hineq
      exact hineq rfl
    · rintro ⟨⟨hyt, hyc⟩, hya⟩
      have hyb : q y ≠ b := fun he => hb (he ▸ hyt)
      have hys : y ∈ R.source := (bAm y).mpr ⟨hya, hyb⟩
      have hyr : R y ∈ h.target := (hRq hys).symm ▸ hyt
      refine ⟨⟨hys, hyr⟩, (dZB _).mpr ⟨?_, ?_⟩⟩
      · intro he
        have hv := congrArg h he
        rw [h.right_inv hyr, hha] at hv
        exact ((dZB _).mp (R.map_source hys)).1 hv
      · intro he
        have hv : R y = h b := (h.right_inv hyr).symm.trans (congrArg h he)
        exact hyc (R.injOn hys hcR (hv.trans hRc.symm))
  have a4o : EqOn e id ((q ⁻¹' V) \ (q ⁻¹' {a})) := by
    intro x hx
    have hxb : q x ≠ b := fun he => hVb (he ▸ hx.1)
    have hxs : x ∈ R.source := (bAm x).mpr ⟨hx.2, hxb⟩
    have hxV : R x ∈ V := (hRq hxs).symm ▸ hx.1
    change R.symm (h (R x)) = x
    calc
      R.symm (h (R x)) = R.symm (R x) := congrArg R.symm (hfix hxV)
      _ = x := R.left_inv hxs
  obtain ⟨C, hC, hAC, hCV⟩ :=
    OpenPartialHomeomorph.mZY q.continuous a hV ha
  have hCU : C ⊆ (q ⁻¹' {b})ᶜ := by
    intro x hx hxb
    exact hVb (hxb ▸ hCV hx)
  have hCT : C ⊆ (q ⁻¹' h.target) \ {c} := by
    intro x hx
    have hxV := hCV hx
    refine ⟨?_, ?_⟩
    · change q x ∈ h.target
      have hm := h.map_source (b74 (q x))
      simpa only [hfix hxV, id_eq] using hm
    · intro hxc
      have hcV : q c ∈ V := hxc ▸ hxV
      exact hhbV (hqc ▸ hcV)
  have hU : IsOpen (q ⁻¹' {b})ᶜ :=
    (isClosed_singleton.preimage q.continuous).isOpen_compl
  have klQ : EqOn e id (C \ (q ⁻¹' {a})) := by
    intro x hx
    exact a4o ⟨hCV hx.1, hx.2⟩
  obtain ⟨Rg, gWj, iV4, hRgC, m0s⟩ := e.abq2 hU hes het
    hC hAC hCU hCT klQ
  refine ⟨g, c, hqc, gWh, gWi, a5W, fwI, hqg, e3M, cDv,
    Rg, gWj, iV4, ?_⟩
  intro x hx
  have hxb : q x ≠ b := by
    have hxm : x ∈ (q ⁻¹' {b})ᶜ := by simpa only [gWj] using hx
    exact hxm
  by_cases hxC : x ∈ C
  · exact (hRgC hxC).trans (a5W (hCV hxC)).symm
  · have hxa : q x ≠ a := fun he => hxC (interior_subset (hAC he))
    have hxs : x ∈ R.source := (bAm x).mpr ⟨hxa, hxb⟩
    calc
      Rg x = e x := m0s hxC
      _ = R.symm (h (q x)) := by change R.symm (h (R x)) = _; rw [hRq hxs]
      _ = g x := (fwI x hxa).symm
end ContinuousMap
end
section
open Set SignType
namespace amA
variable {X : Type*} [Qa X]
structure bBp (P : Type*) [Qa P] (S : Set X) (ι : Type*) where
  chart : ι → Qe X (P × ℝ)
  pair : ∀ i y, y ∈ (chart i).source → (y ∈ S ↔ (chart i y).2 = 0)
  indexAt : S → ι
  mem_source_at : ∀ x : S, (x : X) ∈ (chart (indexAt x)).source
namespace bBp
variable {P ι : Type*} [Qb P] [Qd ℝ P] {S : Set X}
  (A : bBp P S ι)
def baseSet (i : ι) : Set S := (Subtype.val : S → X) ⁻¹' (A.chart i).source
omit [Qd ℝ P] in
theorem isOpen_baseSet (i : ι) : IsOpen (A.baseSet i) :=
  (A.chart i).open_source.preimage continuous_subtype_val
def coordinate (i : ι) (x : S) : P := (A.chart i (x : X)).1
omit [Qd ℝ P] in
theorem fsO (i : ι) (x : S) (hx : x ∈ A.baseSet i) :
    (A.coordinate i x, (0 : ℝ)) = A.chart i (x : X) := by
  apply Prod.ext
  · rfl
  · exact ((A.pair i x hx).mp x.property).symm
def transition (i j : ι) : Qe (P × ℝ) (P × ℝ) :=
  (A.chart i).symm.trans (A.chart j)
omit [Qd ℝ P] in
theorem klO (i j : ι) :
    ∀ z ∈ (A.transition i j).source, (A.transition i j z).2 = 0 ↔ z.2 = 0 := by
  intro z hz
  change (A.chart j ((A.chart i).symm z)).2 = 0 ↔ z.2 = 0
  calc
    _ ↔ (A.chart i).symm z ∈ S := (A.pair j _ hz.2).symm
    _ ↔ (A.chart i ((A.chart i).symm z)).2 = 0 :=
      A.pair i _ ((A.chart i).map_target hz.1)
    _ ↔ z.2 = 0 := by rw [(A.chart i).right_inv hz.1]
omit [Qd ℝ P] in
theorem cEY (i j : ι) (x : S)
    (hx : x ∈ A.baseSet i ∩ A.baseSet j) :
    (A.coordinate i x, (0 : ℝ)) ∈ (A.transition i j).source := by
  refine ⟨?_, ?_⟩
  · change (A.coordinate i x, (0 : ℝ)) ∈ (A.chart i).target
    rw [A.fsO i x hx.1]
    exact (A.chart i).map_source hx.1
  · change (A.chart i).symm (A.coordinate i x, 0) ∈ (A.chart j).source
    rw [A.fsO i x hx.1, (A.chart i).left_inv hx.1]
    exact hx.2
noncomputable def b3c (i j : ι) (x : S) : SignType := by
  classical
  exact if h : x ∈ A.baseSet i ∩ A.baseSet j then
    e3I (A.transition i j) (A.klO i j)
      ⟨A.coordinate i x, A.cEY i j x h⟩
  else 1
theorem f57 (i j : ι) (x : S)
    (hx : x ∈ A.baseSet i ∩ A.baseSet j) :
    bwU (A.transition i j) (A.coordinate i x) (A.b3c i j x) := by
  rw [b3c, dif_pos hx]
  exact gV6 _ _ _
theorem mEz (i j : ι) (x : S) : A.b3c i j x ≠ 0 := by
  classical
  by_cases hx : x ∈ A.baseSet i ∩ A.baseSet j
  · exact (A.f57 i j x hx).1
  · rw [b3c, dif_neg hx]
    exact one_ne_zero
theorem abqG (i : ι) (x : S) (hx : x ∈ A.baseSet i) :
    A.b3c i i x = 1 := by
  apply (A.f57 i i x ⟨hx, hx⟩).unique
  refine ⟨one_ne_zero, (A.transition i i).source, (A.transition i i).open_source,
    A.cEY i i x ⟨hx, hx⟩, subset_rfl, ?_⟩
  intro z hz
  change sign (A.chart i ((A.chart i).symm z)).2 = 1 * sign z.2
  rw [(A.chart i).right_inv hz.1, one_mul]
theorem abqI (i j k : ι) (x : S)
    (hx : x ∈ A.baseSet i ∩ A.baseSet j ∩ A.baseSet k) :
    A.b3c j k x * A.b3c i j x = A.b3c i k x := by
  exact absr (A.chart i) (A.chart j) (A.chart k) x hx.1.1
    ((A.pair i x hx.1.1).mp x.property)
    (A.f57 i j x hx.1)
    (A.f57 j k x ⟨hx.1.2, hx.2⟩)
    (A.f57 i k x ⟨hx.1.1, hx.2⟩)
theorem rcE (i j : ι) :
    Qj (A.b3c i j) (A.baseSet i ∩ A.baseSet j) := by
  let f : ↥(A.baseSet i ∩ A.baseSet j) →
      {p : P // (p, (0 : ℝ)) ∈ (A.transition i j).source} :=
    fun x => ⟨A.coordinate i x.val, A.cEY i j x.val x.property⟩
  have hf : Qf f := by
    apply Continuous.subtype_mk
    exact ((A.chart i).continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.property.1)).fst
  have hc := (abqX
    (A.transition i j) (A.klO i j)).continuous.comp hf
  rw [continuousOn_iff_continuous_domRestrict]
  convert hc using 1
  funext x
  exact dif_pos x.property
end bBp
end amA
end
section
open Set
namespace amA
variable {B X : Type*} [Qa B] [Qa X]
theorem abss
    (q : Qe (B × ℝ) X) (R : Set X)
    (kF : ∀ z ∈ q.source, q z ∈ R ↔ 0 ≤ z.2)
    (b : B) (hb : (b, (0 : ℝ)) ∈ q.source) :
    ∃ c : Qe (B × Ico (0 : ℝ) 1) R,
      c.source = (fun z : B × Ico (0 : ℝ) 1 => (z.1, (z.2 : ℝ))) ⁻¹' q.source ∧
      c.target = {y : R | (y : X) ∈ q.target ∧ (q.symm (y : X)).2 < 1} ∧
      ∀ z ∈ c.source, (c z : X) = q (z.1, (z.2 : ℝ)) := by
  let F : B × Ico (0 : ℝ) 1 → B × ℝ := fun z => (z.1, z.2)
  have hF : Qf F := continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)
  let D : TopologicalSpace.Opens (B × Ico (0 : ℝ) 1) :=
    ⟨F ⁻¹' q.source, q.open_source.preimage hF⟩
  let T : TopologicalSpace.Opens R :=
    ⟨{y : R | (y : X) ∈ q.target ∧ (q.symm (y : X)).2 < 1}, by
      exact (q.symm.continuousOn.snd.isOpen_inter_preimage q.open_target
        isOpen_Iio).preimage continuous_subtype_val⟩
  have hnonneg (y : T) : 0 ≤ (q.symm (y.val : X)).2 := by
    apply (kF _ (q.map_target y.property.1)).mp
    rw [q.right_inv y.property.1]
    exact y.val.property
  let f : D ≃ₜ T :=
    { toFun := fun z => ⟨⟨q (F z.val),
        (kF _ z.property).mpr z.val.2.property.1⟩, q.map_source z.property, by
          change (q.symm (q (F z.val))).2 < 1
          rw [q.left_inv z.property]
          exact z.val.2.property.2⟩
      invFun := fun y => ⟨((q.symm (y.val : X)).1,
        ⟨(q.symm (y.val : X)).2, hnonneg y, y.property.2⟩),
          q.map_target y.property.1⟩
      left_inv := by
        intro z
        apply Subtype.ext
        have hf : (q.symm (q (F z.val))).1 = z.val.1 :=
          congrArg Prod.fst (q.left_inv z.property)
        have hs : (q.symm (q (F z.val))).2 = (z.val.2 : ℝ) :=
          congrArg Prod.snd (q.left_inv z.property)
        exact Prod.ext hf (Subtype.ext hs)
      right_inv := by
        intro y
        apply Subtype.ext
        apply Subtype.ext
        exact q.right_inv y.property.1
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact q.continuousOn.comp_continuous (hF.comp continuous_subtype_val)
          (fun z => z.property)
      continuous_invFun := by
        have hc : Qf (fun y : T => q.symm (y.val : X)) :=
          q.symm.continuousOn.comp_continuous
            (continuous_subtype_val.comp continuous_subtype_val)
            (fun y => y.property.1)
        apply Continuous.subtype_mk
        exact hc.fst.prodMk (hc.snd.subtype_mk _) }
  let d0 : D := ⟨aeM b, hb⟩
  let id := D.openPartialHomeomorphSubtypeCoe ⟨d0⟩
  let it := T.openPartialHomeomorphSubtypeCoe ⟨f d0⟩
  have hidS : id.source = univ := rfl
  have hidT : id.target = (D : Set (B × Ico (0 : ℝ) 1)) :=
    D.openPartialHomeomorphSubtypeCoe_target ⟨d0⟩
  have m0k : it.source = univ := rfl
  have m0l : it.target = (T : Set R) :=
    T.openPartialHomeomorphSubtypeCoe_target ⟨f d0⟩
  let c := id.symm.trans (f.toOpenPartialHomeomorph.trans it)
  have hcS : c.source = F ⁻¹' q.source := by
    dsimp only [c]
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_source, m0k, preimage_univ, inter_univ, hidT]
    rfl
  have hcT : c.target = (T : Set R) := by
    dsimp only [c]
    simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      Homeomorph.toOpenPartialHomeomorph_target, hidS, preimage_univ, inter_univ, m0l]
  refine ⟨c, hcS, hcT, ?_⟩
  intro z hz
  let d : D := ⟨z, by
    change z ∈ F ⁻¹' q.source
    rw [← hcS]
    exact hz⟩
  have hinv : id.symm z = d := id.left_inv (x := d) (mem_univ d)
  change ((f (id.symm z) : T).val : X) = q (F z)
  rw [hinv]
  rfl
theorem abrh
    (q : Qe (B × ℝ) X) (R : Set X)
    (kF : ∀ z ∈ q.source, q z ∈ R ↔ 0 ≤ z.2)
    (i : B → R) (hbase : ∀ a, (a, (0 : ℝ)) ∈ q.source → q (a, 0) = (i a : X))
    (b : B) (hb : (b, (0 : ℝ)) ∈ q.source) :
    ∃ c : Qe (B × Ico (0 : ℝ) 1) R,
      aeM b ∈ c.source ∧
        ∀ a, aeM a ∈ c.source → c (aeM a) = i a := by
  obtain ⟨c, hcS, _, hc⟩ := abss q R kF b hb
  refine ⟨c, ?_, ?_⟩
  · rw [hcS]
    exact hb
  · intro a ha
    apply Subtype.ext
    rw [hc _ ha]
    change q (a, (0 : ℝ)) = (i a : X)
    apply hbase
    rw [hcS] at ha
    exact ha
end amA
end
section
open Set
namespace amA
variable {B : Type*} [Qa B]
def aT1 (b : B) : B × Ioo (-1 : ℝ) 1 :=
  (b, ⟨0, by constructor <;> norm_num⟩)
noncomputable def dZJ (z : B × Ioo (-1 : ℝ) 1) : B × Ico (0 : ℝ) 1 :=
  (z.1, ⟨max 0 (z.2 : ℝ), le_max_left _ _,
    max_lt (by norm_num) z.2.property.2⟩)
noncomputable def dhx (z : B × Ioo (-1 : ℝ) 1) : B × Ico (0 : ℝ) 1 :=
  (z.1, ⟨max 0 (-(z.2 : ℝ)), le_max_left _ _,
    max_lt (by norm_num) (by linarith [z.2.property.1])⟩)
def duK (z : B × Ico (0 : ℝ) 1) : B × Ioo (-1 : ℝ) 1 :=
  (z.1, ⟨(z.2 : ℝ), by linarith [z.2.property.1], z.2.property.2⟩)
noncomputable def cWq (z : B × Ico (0 : ℝ) 1) : B × Ioo (-1 : ℝ) 1 :=
  (z.1, ⟨-(z.2 : ℝ), by linarith [z.2.property.2], by linarith [z.2.property.1]⟩)
theorem abrY : Qf (dZJ : B × Ioo (-1 : ℝ) 1 → _) :=
  continuous_fst.prodMk ((continuous_const.max
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
theorem abrZ : Qf (dhx : B × Ioo (-1 : ℝ) 1 → _) :=
  continuous_fst.prodMk ((continuous_const.max
    (continuous_subtype_val.comp continuous_snd).neg).subtype_mk _)
theorem absa :
    Qf (duK : B × Ico (0 : ℝ) 1 → _) :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
theorem absb :
    Qf (cWq : B × Ico (0 : ℝ) 1 → _) :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)
omit [Qa B] in
theorem abr2 (z : B × Ico (0 : ℝ) 1) :
    dZJ (duK z) = z := by
  exact Prod.ext rfl (Subtype.ext (max_eq_right z.2.property.1))
omit [Qa B] in
theorem abr4 (z : B × Ico (0 : ℝ) 1) :
    dhx (cWq z) = z := by
  have hs : (dhx (cWq z)).2 = z.2 := by
    apply Subtype.ext
    change max 0 (- -(z.2 : ℝ)) = (z.2 : ℝ)
    rw [neg_neg, max_eq_right z.2.property.1]
  exact Prod.ext rfl hs
omit [Qa B] in
theorem klM (z : B × Ioo (-1 : ℝ) 1)
    (hz : 0 ≤ (z.2 : ℝ)) : duK (dZJ z) = z := by
  exact Prod.ext rfl (Subtype.ext (max_eq_right hz))
omit [Qa B] in
theorem iV1 (z : B × Ioo (-1 : ℝ) 1)
    (hz : (z.2 : ℝ) ≤ 0) : cWq (dhx z) = z := by
  have hs : (cWq (dhx z)).2 = z.2 := by
    apply Subtype.ext
    change -max 0 (-(z.2 : ℝ)) = (z.2 : ℝ)
    rw [max_eq_right (neg_nonneg.mpr hz), neg_neg]
  exact Prod.ext rfl hs
omit [Qa B] in
theorem abr0 (z : B × Ioo (-1 : ℝ) 1) (hz : (z.2 : ℝ) = 0) :
    dZJ z = aeM z.1 := by
  have hs : (dZJ z).2 = (aeM z.1).2 := by
    apply Subtype.ext
    change max 0 (z.2 : ℝ) = 0
    rw [hz, max_self]
  exact Prod.ext rfl hs
omit [Qa B] in
theorem abr1 (z : B × Ioo (-1 : ℝ) 1) (hz : (z.2 : ℝ) = 0) :
    dhx z = aeM z.1 := by
  have hs : (dhx z).2 = (aeM z.1).2 := by
    apply Subtype.ext
    change max 0 (-(z.2 : ℝ)) = 0
    rw [hz, neg_zero, max_self]
  exact Prod.ext rfl hs
omit [Qa B] in
theorem rc9 (b : B) :
    duK (aeM b) = aT1 b := rfl
omit [Qa B] in
theorem rda (b : B) :
    cWq (aeM b) = aT1 b := by
  exact Prod.ext rfl (Subtype.ext (neg_zero : -(0 : ℝ) = 0))
end amA
end
section
open Set
namespace amA
variable {B : Type*} [MetricSpace B]
def cEX (height : B → ℝ) : Set (B × Ico (0 : ℝ) 1) :=
  {z | (z.2 : ℝ) < height z.1}
theorem rcF (height : B → ℝ) (hc : Qf height) :
    IsOpen (cEX height) :=
  isOpen_lt (continuous_subtype_val.comp continuous_snd) (hc.comp continuous_fst)
theorem abqO (height : B → ℝ) (hc : Qf height) :
    IsClosed (ga0 height) :=
  isClosed_le ((hc.comp continuous_fst).div_const 2)
    (continuous_subtype_val.comp continuous_snd)
private theorem abqP (height : B → ℝ) (hc : Qf height)
    (hbounds : ∀ b, height b ∈ Icc (0 : ℝ) 1)
    (N : Set (B × Ico (0 : ℝ) 1)) (hAN : cEX height ⊆ N)
    (z : ga0 height) :
    iVN height hc hbounds z ∈ N ↔ z.val ∈ N := by
  by_cases hz : z.val ∈ cEX height
  · apply iff_of_true _ (hAN hz)
    apply hAN
    exact (rcG z.val.2.property.1).trans_lt hz
  · rw [rcH height hc hbounds z (le_of_not_gt hz)]
noncomputable def rcI (height : B → ℝ) (hc : Qf height)
    (hbounds : ∀ b, height b ∈ Icc (0 : ℝ) 1)
    (N : Set (B × Ico (0 : ℝ) 1)) (hAN : cEX height ⊆ N) :
    ↥(N ∩ ga0 height) ≃ₜ N := by
  let P := iVN height hc hbounds
  have hm := abqP height hc hbounds N hAN
  refine
    { toFun := fun z => ⟨P ⟨z, z.property.2⟩, (hm _).mpr z.property.1⟩
      invFun := fun z => ⟨(P.symm z).val,
        (hm _).mp (by
          change P (P.symm z.val) ∈ N
          rw [P.apply_symm_apply]
          exact z.property), (P.symm z).property⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro z
    apply Subtype.ext
    change (P.symm (P ⟨z.val, z.property.2⟩)).val = z.val
    exact congrArg (fun w : ga0 height => w.val)
      (P.symm_apply_apply ⟨z.val, z.property.2⟩)
  · intro z
    apply Subtype.ext
    change P (P.symm z.val) = z.val
    exact P.apply_symm_apply z.val
  · apply Continuous.subtype_mk
    exact P.continuous.comp (continuous_subtype_val.subtype_mk _)
  · apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (P.symm.continuous.comp continuous_subtype_val)
theorem abqQ
    (height : B → ℝ) (hc : Qf height)
    (hbounds : ∀ b, height b ∈ Icc (0 : ℝ) 1)
    {U : Set B} (hpos : ∀ b, 0 < height b ↔ b ∈ U)
    {N M : Set (B × Ico (0 : ℝ) 1)} (hN : Qk N) (f : N ≃ₜ M)
    (hAN : closure (cEX height) ⊆ N) (hAM : closure (cEX height) ⊆ M)
    (hbase : ∀ z : N, z.val.1 ∈ closure U → (z.val.2 : ℝ) = 0 →
      (f z : B × Ico (0 : ℝ) 1) = z) :
    ∃ g : N ≃ₜ M,
      (∀ z : N, z.val ∈ closure (cEX (fun b => height b / 2)) →
        (g z : B × Ico (0 : ℝ) 1) = z) ∧
      ∀ z : N, z.val ∉ cEX height → (f z : B × Ico (0 : ℝ) 1) ∉ cEX height →
        g z = f z := by
  let A := cEX height
  let V := cEX (fun b => height b / 2)
  let L := closure V
  let C := ga0 height
  have hVA : V ⊆ A := by
    intro z hz
    change (z.2 : ℝ) < height z.1 / 2 at hz
    change (z.2 : ℝ) < height z.1
    have hp := (hbounds z.1).1
    linarith
  have hLN : L ⊆ N := (closure_mono hVA).trans hAN
  have hLM : L ⊆ M := (closure_mono hVA).trans hAM
  have hC : IsClosed C := abqO height hc
  have mvd : L ⊆ (Prod.fst : B × Ico (0 : ℝ) 1 → B) ⁻¹' closure U := by
    apply closure_minimal _ (isClosed_closure.preimage continuous_fst)
    intro z hz
    apply subset_closure ((hpos z.1).mp ?_)
    have hp : 0 < height z.1 / 2 := z.2.property.1.trans_lt hz
    linarith
  have cow : L ⊆ {z : B × Ico (0 : ℝ) 1 | (z.2 : ℝ) ≤ height z.1 / 2} :=
    closure_minimal (by
      intro z hz
      change (z.2 : ℝ) ≤ height z.1 / 2
      exact hz.le)
      (isClosed_le (continuous_subtype_val.comp continuous_snd)
        ((hc.comp continuous_fst).div_const 2))
  let P := iVN height hc hbounds
  let PN := rcI height hc hbounds N (subset_closure.trans hAN)
  let PM := rcI height hc hbounds M (subset_closure.trans hAM)
  let G : ↥(N ∩ C) ≃ₜ ↥(M ∩ C) := (PN.trans f).trans PM.symm
  have rcJ (z : B × Ico (0 : ℝ) 1) (hzL : z ∈ L) (hzC : z ∈ C) :
      P ⟨z, hzC⟩ = aeM z.1 := by
    have ht : (z.2 : ℝ) = height z.1 / 2 := le_antisymm (cow hzL) hzC
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change dJB (height z.1) z.2 = 0
      rw [ht]
      exact abqR (hbounds z.1).1
  have atp (z : ↥(N ∩ C)) (hzL : z.val ∈ L) :
      (G z : B × Ico (0 : ℝ) 1) = z := by
    let w : ↥(M ∩ C) := ⟨z, hLM hzL, z.property.2⟩
    have hzN : (PN z : B × Ico (0 : ℝ) 1) = aeM z.val.1 :=
      rcJ z hzL z.property.2
    have hzM : (PM w : B × Ico (0 : ℝ) 1) = aeM z.val.1 :=
      rcJ z hzL z.property.2
    have hgw : G z = w := by
      apply PM.injective
      change PM (PM.symm (f (PN z))) = PM w
      rw [PM.apply_symm_apply]
      apply Subtype.ext
      calc
        (f (PN z) : B × Ico (0 : ℝ) 1) = PN z := hbase (PN z)
          (by
            rw [hzN]
            change z.val.1 ∈ closure U
            exact mvd (a := z.val) hzL)
          (by simp only [hzN, aeM])
        _ = PM w := hzN.trans hzM.symm
    exact congrArg Subtype.val hgw
  have adq (z : ↥(N ∩ C)) : z.val ∈ L ↔ (G z : B × Ico (0 : ℝ) 1) ∈ L := by
    constructor
    · intro hz
      rwa [atp z hz]
    · intro hz
      let w : ↥(N ∩ C) := ⟨G z, hLN hz, (G z).property.2⟩
      have hgw : G w = G z := Subtype.ext (atp w hz)
      exact congrArg Subtype.val (G.injective hgw) ▸ hz
  obtain ⟨H, hHG, hHL⟩ := Homeomorph.ftN
    (hN.inter_right hC) (hN.of_isClosed_subset isClosed_closure hLN)
    G (Homeomorph.refl L) adq (fun z hz hzL => atp ⟨z, hz⟩ hzL)
  have hNu : (N ∩ C) ∪ L = N := by
    apply Subset.antisymm (union_subset inter_subset_left hLN)
    intro z hz
    by_cases hzC : z ∈ C
    · exact Or.inl ⟨hz, hzC⟩
    · apply Or.inr
      apply subset_closure
      change (z.2 : ℝ) < height z.1 / 2
      exact lt_of_not_ge hzC
  have hMu : (M ∩ C) ∪ L = M := by
    apply Subset.antisymm (union_subset inter_subset_left hLM)
    intro z hz
    by_cases hzC : z ∈ C
    · exact Or.inl ⟨hz, hzC⟩
    · apply Or.inr
      apply subset_closure
      change (z.2 : ℝ) < height z.1 / 2
      exact lt_of_not_ge hzC
  let g : N ≃ₜ M := (Homeomorph.setCongr hNu.symm).trans
    (H.trans (Homeomorph.setCongr hMu))
  refine ⟨g, ?_, ?_⟩
  · intro z hzL
    change (H ⟨z, _⟩ : B × Ico (0 : ℝ) 1) = z
    exact hHL ⟨z, hzL⟩
  · intro z hzA mZT
    have hzC : z.val ∈ C := by
      change height z.val.1 / 2 ≤ (z.val.2 : ℝ)
      have hp := (hbounds z.val.1).1
      have hza : height z.val.1 ≤ (z.val.2 : ℝ) := le_of_not_gt hzA
      linarith
    let w : ↥(N ∩ C) := ⟨z, z.property, hzC⟩
    have hPN : PN w = z := by
      apply Subtype.ext
      exact rcH height hc hbounds
        ⟨z, hzC⟩ (le_of_not_gt hzA)
    apply Subtype.ext
    change (H ⟨z, _⟩ : B × Ico (0 : ℝ) 1) = f z
    rw [hHG w]
    change (PM.symm (f (PN w)) : B × Ico (0 : ℝ) 1) = f z
    rw [hPN]
    exact abqS height hc hbounds
      (f z) (le_of_not_gt mZT)
end amA
end
section
open Set Metric
open scoped OnePoint
namespace cxa
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem eDV (z : sphere (0 : E) 1 × Icc (-1 : ℝ) 1) :
    bux z = ∞ ↔ (z.2 : ℝ) = 1 := by
  by_cases hz : (z.2 : ℝ) = 1 <;> simp [bux, hz]
theorem eDU (z : sphere (0 : E) 1 × Icc (-1 : ℝ) 1) :
    bux z = ((0 : E) : OnePoint E) ↔ (z.2 : ℝ) = -1 := by
  by_cases hz : (z.2 : ℝ) = 1
  · norm_num [bux, hz]
  · have hzt : (z.2 : ℝ) < 1 := lt_of_le_of_ne z.2.property.2 hz
    rw [bux, if_neg hz, OnePoint.coe_eq_coe, ← norm_eq_zero,
      klC z hzt, cML, div_eq_iff (sub_pos.mpr hzt).ne']
    constructor <;> intro h <;> linarith
theorem absY (z : sphere (0 : E) 1 × Icc (-1 : ℝ) 1) :
    bux z ∈ ((↑) : E → OnePoint E) '' sphere (0 : E) 1 ↔
      (z.2 : ℝ) = 0 := by
  by_cases hz : (z.2 : ℝ) = 1
  · simp only [bux, hz, if_true, OnePoint.infty_notMem_image_coe]
    norm_num
  · have hzt : (z.2 : ℝ) < 1 := lt_of_le_of_ne z.2.property.2 hz
    rw [bux, if_neg hz, OnePoint.coe_injective.mem_set_image,
      mem_sphere_zero_iff_norm, klC z hzt,
      cML, div_eq_iff (sub_pos.mpr hzt).ne']
    constructor <;> intro h <;> linarith
theorem absZ (z : sphere (0 : E) 1 × Icc (-1 : ℝ) 1) :
    bux z ∈ ((↑) : E → OnePoint E) '' closedBall (0 : E) 1 ↔
      (z.2 : ℝ) ≤ 0 := by
  by_cases hz : (z.2 : ℝ) = 1
  · simp only [bux, hz, if_true, OnePoint.infty_notMem_image_coe]
    norm_num
  · have hzt : (z.2 : ℝ) < 1 := lt_of_le_of_ne z.2.property.2 hz
    rw [bux, if_neg hz, OnePoint.coe_injective.mem_set_image,
      mem_closedBall_zero_iff, klC z hzt,
      cML, div_le_iff₀ (sub_pos.mpr hzt)]
    constructor <;> intro h <;> linarith
theorem absW (z w : sphere (0 : E) 1 × Icc (-1 : ℝ) 1) :
    bux z = bux w ↔ z = w ∨
      ((z.2 : ℝ) = -1 ∧ (w.2 : ℝ) = -1) ∨
      ((z.2 : ℝ) = 1 ∧ (w.2 : ℝ) = 1) := by
  constructor
  · intro hzw
    by_cases hz1 : (z.2 : ℝ) = 1
    · exact Or.inr (Or.inr ⟨hz1, (eDV w).mp
        (hzw.symm.trans ((eDV z).mpr hz1))⟩)
    by_cases hzm : (z.2 : ℝ) = -1
    · exact Or.inr (Or.inl ⟨hzm, (eDU w).mp
        (hzw.symm.trans ((eDU z).mpr hzm))⟩)
    have hw1 : (w.2 : ℝ) ≠ 1 := fun h => hz1 ((eDV z).mp
      (hzw.trans ((eDV w).mpr h)))
    have hwm : (w.2 : ℝ) ≠ -1 := fun h => hzm ((eDU z).mp
      (hzw.trans ((eDU w).mpr h)))
    let zi : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 :=
      (z.1, ⟨z.2.val, lt_of_le_of_ne z.2.property.1 (Ne.symm hzm),
        lt_of_le_of_ne z.2.property.2 hz1⟩)
    let wi : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 :=
      (w.1, ⟨w.2.val, lt_of_le_of_ne w.2.property.1 (Ne.symm hwm),
        lt_of_le_of_ne w.2.property.2 hw1⟩)
    have he : ((gWl zi : E) : OnePoint E) =
        ((gWl wi : E) : OnePoint E) :=
      (m0p zi).symm.trans (hzw.trans (m0p wi))
    have hzi : zi = wi := gWl.injective
      (Subtype.ext (OnePoint.coe_injective he))
    exact Or.inl (Prod.ext (congrArg (fun v : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 => v.1) hzi)
      (Subtype.ext (congrArg (fun v : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 => (v.2 : ℝ)) hzi)))
  · rintro (rfl | ⟨hz, hw⟩ | ⟨hz, hw⟩)
    · rfl
    · exact ((eDU z).mpr hz).trans
        ((eDU w).mpr hw).symm
    · exact ((eDV z).mpr hz).trans
        ((eDV w).mpr hw).symm
theorem absX [Nonempty (sphere (0 : E) 1)] :
    Function.Surjective (bux (E := E)) := by
  classical
  let u : sphere (0 : E) 1 := Classical.choice inferInstance
  intro y
  induction y using OnePoint.rec with
  | infty =>
      exact ⟨(u, ⟨1, by constructor <;> norm_num⟩),
        (eDV _).mpr rfl⟩
  | coe y =>
      by_cases hy : y = 0
      · subst y
        exact ⟨(u, ⟨-1, by constructor <;> norm_num⟩),
          (eDU _).mpr rfl⟩
      · let v : ↥(({0} : Set E)ᶜ) := ⟨y, hy⟩
        let z := gWl.symm v
        refine ⟨(z.1, ⟨z.2.val, z.2.property.1.le, z.2.property.2.le⟩), ?_⟩
        rw [m0p]
        exact congrArg (fun x : ↥(({0} : Set E)ᶜ) => ((x : E) : OnePoint E))
          (gWl.apply_symm_apply v)
end cxa
end
section
open Set
namespace PoincareMT.aY.Smoothing
variable {n : ℕ} {theta : ℝ}
theorem iZs (w : Fin (n + 3) → ℝ) :
    a9H w (Fin.last (n + 2)) + w (Fin.last (n + 2)) = ∑ i, w i := by
  have hs : Finset.univ = insert (Fin.last (n + 2))
      (Finset.Iio (Fin.last (n + 2))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, true_iff,
      Fin.ext_iff, Fin.lt_def, Fin.val_last]
    omega
  rw [hs, Finset.sum_insert (by simp)]
  exact add_comm _ _
end PoincareMT.aY.Smoothing
end
section
open scoped Manifold ContDiff
namespace PoincareMT.aY
variable {ι M E : Type*} [Qa M]
  [Qb E] [Qd ℝ E]
theorem abS2
    (c : ι → Qe M (Qh ℝ (Fin 3)))
    (hcover : ∀ x : M, ∃ i, x ∈ (c i).source)
    (a : ι → Qh ℝ (Fin 3) →ᴬ[ℝ] E)
    (P : ι → E → E →L[ℝ] Qh ℝ (Fin 3))
    (hP : ∀ i x, x ∈ (c i).target → Qi ℝ ∞ (P i) (a i x))
    (adx : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
      ((P i (a i x)).comp (a j).contLinear).IsInvertible)
    (aSm : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
      P i (a i x) (a j (((c i).symm.trans (c j)) x) - a i x) = 0) :
    ∃ atlas : ChartedSpace (Qh ℝ (Fin 3)) M,
      letI := atlas; IsManifold (𝓡 3) ∞ M := by
  apply abTS c hcover
  intro i j
  have hreg : ContDiffOn ℝ ∞
      (fun x => (a j).koO (P i (a i x)) (a i x))
      ((c i).symm.trans (c j)).source := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    exact (a j).abTU
      ((hP i x hx.1).comp x (a i).contDiff.contDiffAt)
      (a i).contDiff.contDiffAt (adx i j x hx)
  apply hreg.congr
  intro x hx
  exact ((a j).abTV (P i (a i x))
    (adx i j x hx) (a i x) _).mpr (aSm i j x hx) |>.symm
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (ℝ × V2)
local notation "Q" => sphere (0 : V2) 1
local notation "E" => Set.prod (Icc (-1 : ℝ) 1)
  (Set.preimage (norm : V2 → ℝ) (Icc (1 : ℝ) 2))
private theorem abLX
    (A : V ≃ₜ V) (gamma : C(Q, A '' E))
    (zeta : C(ℝ, Q)) (ell : C(Q, ℝ))
    (hangle : ∀ u : Q,
      (A.symm (gamma u)).2 = ‖(A.symm (gamma u)).2‖ • (zeta (ell u) : V2)) :
    ∃ F : C(closedBall (0 : V2) 1, A '' E),
      ∀ u : Q, F ⟨u, sphere_subset_closedBall u.property⟩ = gamma u := by
  let J := Icc (-1 : ℝ) 1
  let R := Icc (1 : ℝ) 2
  let Y := J × (R × ℝ)
  let : ContractibleSpace J :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  let : ContractibleSpace R :=
    (convex_Icc (1 : ℝ) 2).contractibleSpace ⟨1, by norm_num⟩
  let h : C(Q, V) :=
    ⟨fun u => A.symm (gamma u),
      A.symm.continuous.comp (continuous_subtype_val.comp gamma.continuous)⟩
  have hh (u : Q) : h u ∈ E := by
    obtain ⟨x, hx, hxe⟩ := (gamma u).property
    change A.symm (gamma u) ∈ E
    rw [← hxe, A.symm_apply_apply]
    exact hx
  let s : C(Q, J) :=
    ⟨fun u => ⟨(h u).1, (hh u).1⟩, h.continuous.fst.subtype_mk _⟩
  let rad : C(Q, R) :=
    ⟨fun u => ⟨‖(h u).2‖, (hh u).2⟩, h.continuous.snd.norm.subtype_mk _⟩
  let lifted : C(Q, Y) := s.prodMk (rad.prodMk ell)
  obtain ⟨G, hG⟩ := lifted.kl6
  have hnorm (u : Q) : ‖(u : V2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  let polar : C(Y, A '' E) :=
    ⟨fun y => ⟨A ((y.1 : ℝ), (y.2.1 : ℝ) • (zeta y.2.2 : V2)),
      ⟨((y.1 : ℝ), (y.2.1 : ℝ) • (zeta y.2.2 : V2)),
        ⟨y.1.property, by
          change ‖(y.2.1 : ℝ) • (zeta y.2.2 : V2)‖ ∈ Icc (1 : ℝ) 2
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (le_trans (by norm_num) y.2.1.property.1), hnorm, mul_one]
          exact y.2.1.property⟩, rfl⟩⟩,
      (A.continuous.comp (continuous_fst.subtype_val.prodMk
        (continuous_snd.fst.subtype_val.smul
          (continuous_subtype_val.comp (zeta.continuous.comp continuous_snd.snd))))).subtype_mk _⟩
  refine ⟨polar.comp G, ?_⟩
  intro u
  change polar (G ⟨u, sphere_subset_closedBall u.property⟩) = gamma u
  rw [hG]
  apply Subtype.ext
  change A ((A.symm (gamma u)).1,
    ‖(A.symm (gamma u)).2‖ • (zeta (ell u) : V2)) = gamma u
  rw [← hangle]
  exact A.apply_symm_apply _
theorem abKi
    (A : V ≃ₜ V) (E1 : Set V) (hE1 : E1 ⊆ A '' E)
    (r : C(A '' E, E1))
    (hfix : ∀ x : A '' E, (x : V) ∈ E1 → (r x : V) = x)
    (gamma : C(Q, E1)) (zeta : C(ℝ, Q)) (ell : C(Q, ℝ))
    (hangle : ∀ u : Q,
      (A.symm (gamma u)).2 = ‖(A.symm (gamma u)).2‖ • (zeta (ell u) : V2)) :
    ∃ F : C(closedBall (0 : V2) 1, E1),
      ∀ u : Q, F ⟨u, sphere_subset_closedBall u.property⟩ = gamma u := by
  let inc : C(E1, A '' E) :=
    ⟨fun x => ⟨x, hE1 x.property⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨F0, hF0⟩ := abLX A (inc.comp gamma)
    zeta ell hangle
  refine ⟨r.comp F0, ?_⟩
  intro u
  change r (F0 ⟨u, sphere_subset_closedBall u.property⟩) = gamma u
  rw [hF0]
  apply Subtype.ext
  exact hfix (inc (gamma u)) (gamma u).property
end PoincareMT.aY.afP
end
section
open Set Metric unitInterval NormedSpace
namespace PoincareMT.aY.afP
variable {V2 : Type*} [Qb V2] [Qd ℝ V2]
local notation "J" => Icc (-1 : ℝ) 1
local notation "Q" => sphere (0 : V2) 1
theorem e1k
    {X Y : Type*} [Qa X] [Qa Y]
    (s t : Set X) (hs : IsClosed s) (ht : IsClosed t) (hcover : s ∪ t = univ)
    (f : C(s, Y)) (g : C(t, Y))
    (hagree : ∀ (x : X) (hxs : x ∈ s) (hxt : x ∈ t),
      f ⟨x, hxs⟩ = g ⟨x, hxt⟩) :
    ∃ h : C(X, Y), (∀ x : s, h x = f x) ∧ ∀ x : t, h x = g x := by
  classical
  have hmem (x : X) : x ∈ s ∨ x ∈ t := by
    have hx : x ∈ s ∪ t := hcover.symm ▸ mem_univ x
    exact hx
  let h : X → Y := fun x => if hx : x ∈ s then f ⟨x, hx⟩ else
    g ⟨x, (hmem x).resolve_left hx⟩
  have hleft (x : s) : h x = f x := by simp only [h, dif_pos x.property]
  have hright (x : t) : h x = g x := by
    by_cases hx : (x : X) ∈ s
    · simp only [h, dif_pos hx]
      exact hagree x hx x.property
    · simp only [h, dif_neg hx]
  have hcs : Qj h s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr (fun x => (hleft x).symm)
  have hct : Qj h t := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr (fun x => (hright x).symm)
  have hc := hcs.union_of_isClosed hct hs ht
  rw [hcover, continuousOn_univ] at hc
  exact ⟨⟨h, hc⟩, hleft, hright⟩
omit [Qd ℝ V2] in
private theorem abID
    (rho : C(J × Q, Q))
    (aec : ∀ u : Q, rho (⟨-1, by norm_num⟩, u) = u) :
    Nonempty ((ContinuousMap.id (J × Q)).Homotopy
      (⟨fun z => (⟨0, by norm_num⟩, rho z),
        continuous_const.prodMk rho.continuous⟩ : C(J × Q, J × Q))) := by
  let z0 : J := ⟨0, by norm_num⟩
  let middle : C(J × Q, J × Q) :=
    ⟨fun z => (z0, z.2), continuous_const.prodMk continuous_snd⟩
  let last : C(J × Q, J × Q) :=
    ⟨fun z => (z0, rho z), continuous_const.prodMk rho.continuous⟩
  have fO (a : I) (s : J) : (1 - (a : ℝ)) * (s : ℝ) ∈ J := by
    rcases a.property with ⟨ha0, ha1⟩
    rcases s.property with ⟨hs0, hs1⟩
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha1)
        (show 0 ≤ (s : ℝ) + 1 by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hs1)]
  let H1 : (ContinuousMap.id (J × Q)).Homotopy middle :=
    { toFun := fun p => (⟨(1 - (p.1 : ℝ)) * (p.2.1 : ℝ),
        fO p.1 p.2.1⟩, p.2.2)
      continuous_toFun :=
        (((continuous_const.sub continuous_fst.subtype_val).mul
          continuous_snd.fst.subtype_val).subtype_mk _).prodMk continuous_snd.snd
      map_zero_left := by intro z; ext <;> simp
      map_one_left := by intro z; ext <;> simp [middle, z0] }
  have kJ (a : I) (s : J) : -1 + (a : ℝ) * ((s : ℝ) + 1) ∈ J := by
    rcases a.property with ⟨ha0, ha1⟩
    rcases s.property with ⟨hs0, hs1⟩
    have hs : 0 ≤ (s : ℝ) + 1 := by linarith
    constructor
    · nlinarith [mul_nonneg ha0 hs]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hs]
  let shift : C(I × (J × Q), J × Q) :=
    ⟨fun p => (⟨-1 + (p.1 : ℝ) * ((p.2.1 : ℝ) + 1),
        kJ p.1 p.2.1⟩, p.2.2),
      (((continuous_const.add (continuous_fst.subtype_val.mul
        (continuous_snd.fst.subtype_val.add continuous_const))).subtype_mk _).prodMk
          continuous_snd.snd)⟩
  let H2 : middle.Homotopy last :=
    { toFun := fun p => (z0, rho (shift p))
      continuous_toFun := continuous_const.prodMk (rho.continuous.comp shift.continuous)
      map_zero_left := by
        intro z
        change (z0, rho (shift (0, z))) = (z0, z.2)
        apply congrArg (Prod.mk z0)
        change rho (⟨-1 + (0 : ℝ) * ((z.1 : ℝ) + 1), _⟩, z.2) = z.2
        simpa only [zero_mul, add_zero] using aec z.2
      map_one_left := by
        intro z
        change (z0, rho (shift (1, z))) = (z0, rho z)
        apply congrArg (Prod.mk z0)
        congr 1
        apply Prod.ext
        · apply Subtype.ext
          change -1 + (1 : ℝ) * ((z.1 : ℝ) + 1) = (z.1 : ℝ)
          ring
        · rfl }
  exact ⟨H1.trans H2⟩
theorem qVj
    [FiniteDimensional ℝ V2]
    {R : ℝ} (hR : 0 < R)
    (K V : Set (J × closedBall (0 : V2) R)) (hK : Qk K)
    (hVK : V ⊆ K) (hKr : ∀ x ∈ K, ‖(x.2 : V2)‖ < R)
    (rho : C(↥(Vᶜ : Set (J × closedBall (0 : V2) R)), Q))
    (aec : ∀ (u : Q) (x : ↥(Vᶜ : Set (J × closedBall (0 : V2) R))),
      ((x : J × closedBall (0 : V2) R).1 : ℝ) = -1 →
      ((x : J × closedBall (0 : V2) R).2 : V2) = R • (u : V2) → rho x = u) :
    ∃ r : C(↥(Vᶜ : Set (J × closedBall (0 : V2) R)), J × Q),
      ∀ (s : J) (u : Q) (x : ↥(Vᶜ : Set (J × closedBall (0 : V2) R))),
        (x : J × closedBall (0 : V2) R).1 = s →
        ((x : J × closedBall (0 : V2) R).2 : V2) = R • (u : V2) →
          r x = (s, u) := by
  classical
  let M := J × closedBall (0 : V2) R
  let D : Set M := Vᶜ
  let radial : C(M, ℝ) :=
    ⟨fun x => ‖(x.2 : V2)‖, continuous_norm.comp (continuous_subtype_val.comp continuous_snd)⟩
  obtain ⟨b, hb, hbR, hKb⟩ : ∃ b : ℝ, 0 < b ∧ b < R ∧
      ∀ x ∈ K, radial x < b := by
    rcases K.eq_empty_or_nonempty with hKe | hKn
    · refine ⟨R / 2, by linarith, by linarith, ?_⟩
      intro x hx
      exact (hKe ▸ hx).elim
    · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hKn radial.continuous.continuousOn
      obtain ⟨b, hxb, hbR⟩ := exists_between (hKr x hx)
      exact ⟨b, lt_of_le_of_lt (norm_nonneg _) hxb, hbR,
        fun y hy => lt_of_le_of_lt (hmax hy) hxb⟩
  have hnorm (u : Q) : ‖(u : V2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hRu (u : Q) : ‖R • (u : V2)‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hnorm, mul_one]
  have hinc (z : J × Q) :
      (z.1, ⟨R • (z.2 : V2), mem_closedBall_zero_iff.mpr (hRu z.2).le⟩) ∉ V := by
    intro hv
    have hk := hKb (z.1, ⟨R • (z.2 : V2),
      mem_closedBall_zero_iff.mpr (hRu z.2).le⟩) (hVK hv)
    change ‖R • (z.2 : V2)‖ < b at hk
    rw [hRu] at hk
    exact (not_lt_of_ge hbR.le) hk
  let inc : C(J × Q, D) :=
    ⟨fun z => ⟨(z.1, ⟨R • (z.2 : V2), mem_closedBall_zero_iff.mpr (hRu z.2).le⟩),
      hinc z⟩,
      by fun_prop⟩
  have nW (u : Q) : (rho.comp inc) (⟨-1, by norm_num⟩, u) = u :=
    aec                                      u _ rfl rfl
  obtain ⟨H⟩ := abID (rho.comp inc) nW
  let z0 : J := ⟨0, by norm_num⟩
  let radius : C(D, ℝ) := radial.comp ⟨Subtype.val, continuous_subtype_val⟩
  let W : Set D := {x | b ≤ radius x}
  let low : Set D := {x | radius x ≤ b}
  let rw : C(W, ℝ) := radius.comp ⟨Subtype.val, continuous_subtype_val⟩
  let vw : C(W, V2) :=
    ⟨fun x => (((x : D) : M).2 : V2),
      continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val))⟩
  have hrw (x : W) : 0 < rw x := hb.trans_le x.property
  let dir : C(W, Q) :=
    ⟨fun x => ⟨(rw x)⁻¹ • vw x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hrw x)]
      change (rw x)⁻¹ * rw x = 1
      exact inv_mul_cancel₀ (hrw x).ne')⟩,
      ((rw.continuous.inv₀ (fun x => (hrw x).ne')).smul vw.continuous).subtype_mk _⟩
  let boundary : C(W, J × Q) :=
    ⟨fun x => ((((x : D) : M).1), dir x),
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        dir.continuous⟩
  let v : C(W, ℝ) := ⟨fun x => min R (2 * rw x - b),
    continuous_const.min ((continuous_const.mul rw.continuous).sub continuous_const)⟩
  have hvb (x : W) : b ≤ v x := by
    exact le_min hbR.le (by have hx := x.property; change b ≤ rw x at hx; linarith)
  have hvR (x : W) : v x ≤ R := min_le_left _ _
  let moved : C(W, D) :=
    ⟨fun x => ⟨((((x : D) : M).1),
      ⟨v x • (dir x : V2), mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb.le.trans (hvb x)),
          hnorm, mul_one]
        exact hvR x)⟩), fun hx => (not_lt_of_ge (hvb x)) (by
          have hk := hKb _ (hVK hx)
          simpa only [radial, ContinuousMap.coe_mk, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (hb.le.trans (hvb x)), hnorm, mul_one] using hk)⟩,
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        ((v.continuous.smul dir.continuous.subtype_val).subtype_mk _)).subtype_mk _)⟩
  let mid : C(W, J × Q) :=
    ⟨fun x => (z0, rho (moved x)), continuous_const.prodMk (rho.continuous.comp moved.continuous)⟩
  let time : C(W, ℝ) :=
    ⟨fun x => 2 * (R - rw x) / (R - b),
      ((continuous_const.mul (continuous_const.sub rw.continuous)).div_const _)⟩
  let high : C(W, J × Q) := H.extend.uncurry.comp (time.prodMk boundary)
  let a : ℝ := (R + b) / 2
  have ajN (x : W) (hx : rw x = a) : mid x = high x := by
    have hv : v x = R := by dsimp [v]; rw [hx]; dsimp [a]; apply min_eq_left; linarith
    have ht : time x = 1 := by
      dsimp [time]
      rw [hx]
      dsimp [a]
      field_simp [sub_ne_zero.mpr hbR.ne']
      ring
    have hm : moved x = inc (boundary x) := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change v x • (dir x : V2) = R • (dir x : V2)
        rw [hv]
    change (z0, rho (moved x)) = H.extend (time x) (boundary x)
    rw [ht, H.extend_one, hm]
    rfl
  let outer : C(W, J × Q) :=
    ⟨fun x => if rw x ≤ a then mid x else high x,
      mid.continuous.if_le high.continuous rw.continuous continuous_const ajN⟩
  have hbase (x : W) (hx : rw x = b) : outer x = (z0, rho (x : D)) := by
    have hba : b ≤ a := by dsimp [a]; linarith
    have hv : v x = b := by
      dsimp [v]
      rw [hx]
      simp only [two_mul, add_sub_cancel_right]
      exact min_eq_right hbR.le
    have hm : moved x = (x : D) := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change v x • ((rw x)⁻¹ • vw x) = vw x
        rw [hv, hx, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
    change (if rw x ≤ a then mid x else high x) = _
    rw [if_pos (hx ▸ hba)]
    change (z0, rho (moved x)) = _
    rw [hm]
  let inner : C(low, J × Q) :=
    ⟨fun x => (z0, rho (x : D)),
      continuous_const.prodMk (rho.continuous.comp continuous_subtype_val)⟩
  have hcover : low ∪ W = univ := by
    ext x
    exact iff_true_intro (le_total (radius x) b)
  obtain ⟨r, _, hr⟩ := e1k low W
    (isClosed_le radius.continuous continuous_const)
    (isClosed_le continuous_const radius.continuous) hcover inner outer (by
      intro x hx hy
      exact (hbase ⟨x, hy⟩ (le_antisymm hx hy)).symm)
  refine ⟨r, ?_⟩
  intro s u x hxs hxv
  have hrad : radius x = R := by
    change ‖((x : M).2 : V2)‖ = R
    rw [hxv, hRu]
  let xw : W := ⟨x, by change b ≤ radius x; rw [hrad]; exact hbR.le⟩
  have m4J : rw xw = R := hrad
  have hxa : ¬ rw xw ≤ a := by rw [m4J]; dsimp [a]; linarith
  have ht : time xw = 0 := by change 2 * (R - rw xw) / (R - b) = 0; rw [m4J]; simp
  rw [hr xw]
  change (if rw xw ≤ a then mid xw else high xw) = (s, u)
  rw [if_neg hxa]
  change H.extend (time xw) (boundary xw) = (s, u)
  rw [ht, H.extend_zero]
  apply Prod.ext hxs
  apply Subtype.ext
  change (rw xw)⁻¹ • vw xw = (u : V2)
  rw [m4J]
  change R⁻¹ • ((x : M).2 : V2) = (u : V2)
  rw [hxv, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
end PoincareMT.aY.afP
end
section
open Set
namespace PoincareMT.aY
variable {X E : Type*} [Qa X] [Qa E]
  {K D : Set X} {O : Set E} {r : ℝ}
local notation "P" => Set.prod (Ico (0 : ℝ) r) O
local notation "N" => Set.prod (Ioc (-r) (0 : ℝ)) O
local notation "T" => Set.prod (Ioo (-r) r) O
theorem abMZ
    (hK : IsClosed K) (hD : IsClosed D) (hcover : K ∪ D = univ)
    (hO : IsOpen O) (hne : O.Nonempty) (hr : 0 < r)
    (e : P → K) (he : Topology.IsOpenEmbedding e)
    (f : N → D) (hf : Topology.IsOpenEmbedding f)
    (heD : ∀ p : P, (e p : X) ∈ D ↔ (p : ℝ × E).1 = 0)
    (hfK : ∀ p : N, (f p : X) ∈ K ↔ (p : ℝ × E).1 = 0)
    (hzero : ∀ (p : P) (q : N), (p : ℝ × E) = (q : ℝ × E) →
      (e p : X) = (f q : X)) :
    ∃ H : Qe X (ℝ × E),
      H.source = range (fun p : P => (e p : X)) ∪ range (fun p : N => (f p : X)) ∧
      H.target = T ∧
      (∀ p : P, H (e p : X) = (p : ℝ × E)) ∧
      ∀ p : N, H (f p : X) = (p : ℝ × E) := by
  let es : P → X := fun p => e p
  let fs : N → X := fun p => f p
  let A := range es
  let B := range fs
  let U := A ∪ B
  have hes : Topology.IsEmbedding es := Topology.IsEmbedding.subtypeVal.comp he.isEmbedding
  have hfs : Topology.IsEmbedding fs := Topology.IsEmbedding.subtypeVal.comp hf.isEmbedding
  let a : P ≃ₜ A := hes.toHomeomorph
  let b : N ≃ₜ B := hfs.toHomeomorph
  have axv (p : P) : (a p : X) = (e p : X) := rfl
  have atC (p : N) : (b p : X) = (f p : X) := rfl
  have hainv (x : A) : (e (a.symm x) : X) = (x : X) :=
    congrArg Subtype.val (a.apply_symm_apply x)
  have fVE (x : B) : (f (b.symm x) : X) = (x : X) :=
    congrArg Subtype.val (b.apply_symm_apply x)
  have hAK : A ⊆ K := by rintro x ⟨p, rfl⟩; exact (e p).property
  have hBD : B ⊆ D := by rintro x ⟨p, rfl⟩; exact (f p).property
  have hAD : A ∩ D ⊆ B := by
    rintro x ⟨⟨p, rfl⟩, hpD⟩
    have hp0 := (heD p).mp hpD
    let q : N := ⟨p, by
      exact ⟨⟨by simpa only [hp0] using neg_lt_zero.mpr hr, hp0.le⟩, p.property.2⟩⟩
    exact ⟨q, (hzero p q rfl).symm⟩
  have hBK : B ∩ K ⊆ A := by
    rintro x ⟨⟨q, rfl⟩, hqK⟩
    have hq0 := (hfK q).mp hqK
    let p : P := ⟨q, ⟨⟨hq0.ge, by simpa only [hq0] using hr⟩, q.property.2⟩⟩
    exact ⟨p, hzero p q rfl⟩
  have hUK : (Subtype.val : K → X) ⁻¹' U = range e := by
    ext x
    constructor
    · intro hx
      have hxA : (x : X) ∈ A := hx.elim id (fun h => hBK ⟨h, x.property⟩)
      obtain ⟨p, hp⟩ := hxA
      exact ⟨p, Subtype.ext hp⟩
    · rintro ⟨p, rfl⟩
      exact Or.inl ⟨p, rfl⟩
  have hUD : (Subtype.val : D → X) ⁻¹' U = range f := by
    ext x
    constructor
    · intro hx
      have hxB : (x : X) ∈ B := hx.elim (fun h => hAD ⟨h, x.property⟩) id
      obtain ⟨p, hp⟩ := hxB
      exact ⟨p, Subtype.ext hp⟩
    · rintro ⟨p, rfl⟩
      exact Or.inr ⟨p, rfl⟩
  have hU : IsOpen U := by
    apply isClosed_compl_iff.mp
    have hsplit : Uᶜ =
        (Subtype.val : K → X) '' ((Subtype.val : K → X) ⁻¹' Uᶜ) ∪
          (Subtype.val : D → X) '' ((Subtype.val : D → X) ⁻¹' Uᶜ) := by
      rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range,
        Subtype.range_coe, Subtype.range_coe, ← inter_union_distrib_left, hcover, inter_univ]
    rw [hsplit, preimage_compl, preimage_compl, hUK, hUD]
    exact (hK.isClosedEmbedding_subtypeVal.isClosedMap _ he.isOpen_range.isClosed_compl).union
      (hD.isClosedEmbedding_subtypeVal.isClosedMap _ hf.isOpen_range.isClosed_compl)
  have hUA : IsClosed ((Subtype.val : U → X) ⁻¹' A) := by
    have heq : (Subtype.val : U → X) ⁻¹' A = (Subtype.val : U → X) ⁻¹' K := by
      ext x
      exact ⟨fun hx => hAK hx, fun hx => x.property.elim id (fun h => hBK ⟨h, hx⟩)⟩
    rw [heq]
    exact hK.preimage continuous_subtype_val
  have hUB : IsClosed ((Subtype.val : U → X) ⁻¹' B) := by
    have heq : (Subtype.val : U → X) ⁻¹' B = (Subtype.val : U → X) ⁻¹' D := by
      ext x
      exact ⟨fun hx => hBD hx, fun hx => x.property.elim (fun h => hAD ⟨h, hx⟩) id⟩
    rw [heq]
    exact hD.preimage continuous_subtype_val
  have hPN : P ∪ N = T := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
      · exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩
    · intro hz
      by_cases hz0 : 0 ≤ z.1
      · exact Or.inl ⟨⟨hz0, hz.1.2⟩, hz.2⟩
      · exact Or.inr ⟨⟨hz.1.1, (not_le.mp hz0).le⟩, hz.2⟩
  have htP : IsClosed ((Subtype.val : ↥(P ∪ N : Set (ℝ × E)) → ℝ × E) ⁻¹' P) := by
    have heq : (Subtype.val : ↥(P ∪ N : Set (ℝ × E)) → ℝ × E) ⁻¹' P =
        {z : ↥(P ∪ N : Set (ℝ × E)) | 0 ≤ (z : ℝ × E).1} := by
      ext z
      have hz : (z : ℝ × E) ∈ T := hPN ▸ z.property
      exact ⟨fun h => h.1.1, fun h => ⟨⟨h, hz.1.2⟩, hz.2⟩⟩
    rw [heq]
    exact isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)
  have htN : IsClosed ((Subtype.val : ↥(P ∪ N : Set (ℝ × E)) → ℝ × E) ⁻¹' N) := by
    have heq : (Subtype.val : ↥(P ∪ N : Set (ℝ × E)) → ℝ × E) ⁻¹' N =
        {z : ↥(P ∪ N : Set (ℝ × E)) | (z : ℝ × E).1 ≤ 0} := by
      ext z
      have hz : (z : ℝ × E) ∈ T := hPN ▸ z.property
      exact ⟨fun h => h.1.2, fun h => ⟨⟨hz.1.1, h⟩, hz.2⟩⟩
    rw [heq]
    exact isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const
  have adq (x : A) : (x : X) ∈ B ↔ (a.symm x : ℝ × E) ∈ N := by
    constructor
    · intro hx
      have hp0 := (heD (a.symm x)).mp (by rw [hainv]; exact hBD hx)
      exact ⟨⟨by simpa only [hp0] using neg_lt_zero.mpr hr, hp0.le⟩,
        (a.symm x).property.2⟩
    · intro hx
      have hp0 : (a.symm x : ℝ × E).1 = 0 :=
        le_antisymm hx.1.2 (a.symm x).property.1.1
      apply hAD
      refine ⟨x.property, ?_⟩
      rw [← hainv]
      exact (heD _).mpr hp0
  have hagree (x : X) (hxA : x ∈ A) (hxB : x ∈ B) :
      (a.symm ⟨x, hxA⟩ : ℝ × E) = (b.symm ⟨x, hxB⟩ : ℝ × E) := by
    let p := a.symm ⟨x, hxA⟩
    let q := b.symm ⟨x, hxB⟩
    have hpN : (p : ℝ × E) ∈ N := (adq ⟨x, hxA⟩).mp hxB
    let q0 : N := ⟨p, hpN⟩
    have hq : f q0 = f q := by
      apply Subtype.ext
      rw [← hzero p q0 rfl]
      exact (hainv ⟨x, hxA⟩).trans (fVE ⟨x, hxB⟩).symm
    exact congrArg Subtype.val (hf.injective hq)
  obtain ⟨z, hz⟩ := hne
  let p0 : P := ⟨(0, z), ⟨⟨le_rfl, hr⟩, hz⟩⟩
  obtain ⟨H, hHs, hHt, hHa, hHb⟩ := abIY
    hU (hPN.symm ▸ (isOpen_Ioo.prod hO)) ⟨es p0, Or.inl ⟨p0, rfl⟩⟩
    hUA hUB htP htN a.symm b.symm adq hagree
  refine ⟨H, hHs, hHt.trans hPN, ?_, ?_⟩
  · intro p
    have h := hHa (a p)
    rw [a.symm_apply_apply] at h
    exact h
  · intro p
    have h := hHb (b p)
    rw [b.symm_apply_apply] at h
    exact h
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M38
variable {M N : Type*} [Qa M] [Qa N]
  [ChartedSpace (Qh ℝ (Fin 3)) M]
  [ChartedSpace (Qh ℝ (Fin 3)) N]
theorem mAj (e : Qe M N)
    (U : TopologicalSpace.Opens M) (hU : Nonempty U)
    (hsource : e.source ⊆ U) : (e.subtypeRestr hU).target = e.target := by
  apply Set.Subset.antisymm (e.subtypeRestr_target_subset hU)
  intro y hy
  refine ⟨hy, ?_⟩
  simpa only [Set.mem_preimage, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    using hsource (e.map_target hy)
theorem qFT (e : Qe M N)
    (U : TopologicalSpace.Opens M) (hU : Nonempty U)
    (V : TopologicalSpace.Opens N) (hV : Nonempty V)
    (htarget : e.target ⊆ V) :
    ((e.subtypeRestr hU).symm.subtypeRestr hV).symm.source =
      Subtype.val ⁻¹' e.source := by
  rw [OpenPartialHomeomorph.symm_source, mAj _ V hV
    ((e.subtypeRestr_target_subset hU).trans htarget), OpenPartialHomeomorph.symm_target]
  exact e.subtypeRestr_source hU
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
variable {n : ℕ} {M : Type u} [Qa M]
  [ChartedSpace (Qh ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
theorem isPathConnected_ball (g : RiemannianMetric n M) (x : M)
    {r : ℝ} (hr : 0 < r) : IsPathConnected (g.ball x r) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  refine ⟨x, ?_, ?_⟩
  · change Manifold.riemannianEDist (𝓡 n) x x < ENNReal.ofReal r
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr hr
  · intro y hy
    change Manifold.riemannianEDist (𝓡 n) x y < ENNReal.ofReal r at hy
    obtain ⟨γ, hγ0, hγ1, hγ, uj⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt hy
    apply JoinedIn.ofLine hγ.continuousOn hγ0 hγ1
    rintro _ ⟨t, ht, rfl⟩
    change Manifold.riemannianEDist (𝓡 n) x (γ t) < ENNReal.ofReal r
    have hprefix := hγ.mono (Set.Icc_subset_Icc le_rfl ht.2)
    exact (Manifold.riemannianEDist_le_pathELength hprefix hγ0 rfl ht.1).trans_lt
      ((Manifold.pathELength_mono (I := 𝓡 n) le_rfl ht.2).trans_lt uj)
end PoincareMT.M38
end
section
noncomputable section
namespace Poincare.Topology
def dWO (N : Nat) : Real :=
  1 / (4 * (N + 1 : Real) ^ 2 * (dHg N + 1 : Real))
def brC (N r : Nat) : Real :=
  (b2R N * dWO N / 2) *
    (b2R N * dWO N /
      (8 * (N + 1 : Real))) ^ r
end Poincare.Topology
end
end
section
open scoped BigOperators
universe u v
namespace Poincare.Topology
theorem z0x
    {I : Type u} {V : Type v} [Fintype V]
    (c : I → V → Real) (eta : Real) (jh : 0 < eta)
    (t : Finset I) (hc : ∀ i ∈ t, ‖c i‖ ≤ 1)
    (qBw : ∀ (s : Finset I), s ⊆ t → s.Nonempty →
      ∃ i ∈ s, ∃ v : V, eta ≤ |c i v| ∧
        ∀ j ∈ s, j ≠ i → c j v = 0)
    (w : I → Real) :
    ∑ i ∈ t, |w i| ≤ ((1 + eta⁻¹) ^ t.card - 1) * ‖∑ i ∈ t, w i • c i‖ := by
  classical
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨i, hi, v, hvi, abZ⟩ := qBw t (Finset.Subset.refl t) ht
      let z : V → Real := ∑ j ∈ t, w j • c j
      have hzv : z v = w i * c i v := by
        change (∑ j ∈ t, w j • c j) v = _
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_eq_single i
        · intro j hj hji
          rw [abZ j hj hji, mul_zero]
        · exact fun h => (h hi).elim
      have hwi : |w i| ≤ eta⁻¹ * ‖z‖ := by
        have hmul : |w i| * eta ≤ ‖z‖ := calc
          |w i| * eta ≤ |w i| * |c i v| :=
            mul_le_mul_of_nonneg_left hvi (abs_nonneg _)
          _ = |z v| := by rw [hzv, abs_mul]
          _ ≤ ‖z‖ := norm_le_pi_norm z v
        calc
          |w i| ≤ ‖z‖ / eta := (le_div_iff₀ jh).mpr hmul
          _ = eta⁻¹ * ‖z‖ := by ring
      have hdecomp : z = w i • c i + ∑ j ∈ t.erase i, w j • c j := by
        exact (Finset.add_sum_erase _ _ hi).symm
      have hrest : ‖∑ j ∈ t.erase i, w j • c j‖ ≤ (1 + eta⁻¹) * ‖z‖ := by
        have heq : ∑ j ∈ t.erase i, w j • c j = z - w i • c i := by
          rw [hdecomp]
          abel
        rw [heq]
        calc
          ‖z - w i • c i‖ ≤ ‖z‖ + ‖w i • c i‖ := norm_sub_le _ _
          _ = ‖z‖ + |w i| * ‖c i‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖z‖ + |w i| := by
            exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg (w i)) (hc i hi))
          _ ≤ (1 + eta⁻¹) * ‖z‖ := by nlinarith
      have hind := ih (t.erase i) (Finset.erase_ssubset hi)
        (fun j hj => hc j (Finset.mem_of_mem_erase hj))
        (fun s hs hsne => qBw s (hs.trans (Finset.erase_subset _ _)) hsne)
      have hbase : 1 ≤ 1 + eta⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr jh.le)
      have hcoef : 0 ≤ (1 + eta⁻¹) ^ (t.erase i).card - 1 := by
        exact sub_nonneg.mpr (one_le_pow₀ hbase)
      have hcard : (t.erase i).card + 1 = t.card := Finset.card_erase_add_one hi
      calc
        ∑ j ∈ t, |w j| = |w i| + ∑ j ∈ t.erase i, |w j| :=
          (Finset.add_sum_erase _ _ hi).symm
        _ ≤ eta⁻¹ * ‖z‖ +
            ((1 + eta⁻¹) ^ (t.erase i).card - 1) *
              ((1 + eta⁻¹) * ‖z‖) :=
          add_le_add hwi (hind.trans (mul_le_mul_of_nonneg_left hrest hcoef))
        _ = ((1 + eta⁻¹) ^ t.card - 1) * ‖z‖ := by
          rw [← hcard, pow_succ]
          ring
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      simp only [ht0, Finset.sum_empty, Finset.card_empty, pow_zero, sub_self,
        norm_zero, mul_zero, le_refl]
theorem zZ7
    {I : Type u} [PartialOrder I] {V : Type v} [Fintype V]
    (c : I → V → Real) (support : I → Finset V)
    (hc : ∀ i v, c i v ≠ 0 ↔ v ∈ support i)
    (hsupport : ∀ i, (support i).Nonempty)
    (hstrict : ∀ {i j : I}, i < j → support i ⊂ support j)
    (eta : Real) (jh : 0 < eta)
    (o8 : ∀ i v, v ∈ support i → eta ≤ |c i v|)
    (hnorm : ∀ i, ‖c i‖ ≤ 1)
    (t : Finset I) (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i)
    (w : I → Real) :
    ∑ i ∈ t, |w i| ≤ ((1 + eta⁻¹) ^ t.card - 1) * ‖∑ i ∈ t, w i • c i‖ := by
  apply z0x c eta jh t (fun i _ => hnorm i) _ w
  intro s hst hs
  obtain ⟨i, hi, v, hv, hnot⟩ := j82
    support hsupport hstrict s hs (fun i hi j hj => hchain i (hst hi) j (hst hj))
  refine ⟨i, hi, v, o8 i v hv, ?_⟩
  intro j hj hji
  exact not_ne_iff.mp ((hc j v).not.mpr (hnot j hj hji))
end Poincare.Topology
end
section
set_option autoImplicit true
open Set Metric
namespace Poincare.GromovHausdorff
universe u
def kzH (X : axe.{u}) (r : ℝ) (hr : 0 ≤ r) :
    aIy.{u} :=
  { carrier := Metric.closedBall X.base r
    metric := inferInstance
    base := ⟨X.base, Metric.mem_closedBall_self hr⟩
    kzG := by
      refine ⟨2 * r, ?_⟩
      intro p q
      change dist p.1 q.1 ≤ 2 * r
      have hp := Metric.mem_closedBall.mp p.2
      have hq := Metric.mem_closedBall.mp q.2
      calc
        dist p.1 q.1 ≤ dist p.1 X.base + dist X.base q.1 :=
          dist_triangle _ _ _
        _ ≤ r + r := add_le_add hp (by simpa [dist_comm] using hq)
        _ = 2 * r := by ring }
def nwP
    (X : axe.{u}) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s) :
    (kzH X r hr).carrier → (kzH X s hs).carrier :=
  fun p => ⟨p.1, le_trans p.2 hrs⟩
theorem adIR
    (X : axe.{u}) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s) :
    Isometry (nwP X r s hr hs hrs) := by
  intro p q
  rfl
theorem adIT
    (X : axe.{u}) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s) :
    nwP X r s hr hs hrs (kzH X r hr).base =
      (kzH X s hs).base := by
  apply Subtype.ext
  rfl
end Poincare.GromovHausdorff
end
section
set_option autoImplicit true
namespace Poincare.Topology.Plane.anf
namespace bzA
end bzA
noncomputable def ghj (c : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  ghl - AffineMap.const ℝ Plane c
noncomputable def ghk (c : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  ghm - AffineMap.const ℝ Plane c
@[simp] theorem afEx (c : ℝ) (p : Plane) : ghj c p = p 0 - c := by
  rfl
@[simp] theorem afEy (c : ℝ) (p : Plane) : ghk c p = p 1 - c := by
  rfl
noncomputable def r0p (p : Plane) (r : ℝ) : List (Plane →ᵃ[ℝ] ℝ) :=
  [ghj (p 0 - r), ghj (p 0 + r),
    ghk (p 1 - r), ghk (p 1 + r)]
@[simp] theorem afEz {p : Plane} {r : ℝ} {a : Plane →ᵃ[ℝ] ℝ} :
    a ∈ r0p p r ↔
      a = ghj (p 0 - r) ∨ a = ghj (p 0 + r) ∨
      a = ghk (p 1 - r) ∨ a = ghk (p 1 + r) := by
  simp [r0p]
namespace bzA.adFA
end bzA.adFA
end Poincare.Topology.Plane.anf
end
