/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PoincareCore.Part167
import PoincareCore.Part168
import PoincareCore.Part169
import PoincareCore.Part171
import PoincareCore.Part170
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => OpenPartialHomeomorph
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => ChartedSpace
local notation:max "Qi" => IsManifold
local notation:max "Qj" => ContDiffAt
local notation:max "Qk" => MeasurableSpace
local notation:max "Ql" => Continuous
local notation:max "Qm" => IsCompact
local notation:max "Qn" => Diffeomorph
local notation:max "Qo" => BorelSpace
local notation:max "Qp" => ContinuousOn
local notation:max "Qq" => ContMDiff
local notation:max "Qr" => DifferentiableAt
local notation:max "Qs" => MeasurableSet
local notation:max "Qt" => ContMDiffAt
local notation:max "Qu" => DecidableEq
local notation:max "Qv" => ContDiff
local notation:max "Qw" => HasDerivAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
open Set Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M04
end PoincareMT.M04
open PoincareMT.aaH
namespace PoincareMT.Proofs.wI
open PoincareMT.M04
section Algebra
variable {E : Type*} [Qb E] [InnerProductSpace ℝ E]
private theorem l9y
    (A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (fO : ∀ a b c d, A ![a, b, c, d] = -A ![b, a, c, d])
    (hlast : ∀ a b c d, A ![a, b, c, d] = -A ![a, b, d, c])
    (p q : E) (r d s : ℝ) :
    A ![r • p, d • p + s • q, r • p, d • p + s • q] =
      r ^ 2 * s ^ 2 * A ![p, q, p, q] := by
  have hs0 (a b c f : E) (z : ℝ) :
      A ![z • a, b, c, f] = z * A ![a, b, c, f] := by
    simpa only [Matrix.vecCons, smul_eq_mul] using A.cons_smul ![b, c, f] z a
  have hs1 (a b c f : E) (z : ℝ) :
      A ![a, z • b, c, f] = z * A ![a, b, c, f] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons, smul_eq_mul] using
      (A.curryLeft a).cons_smul ![c, f] z b
  have hs2 (a b c f : E) (z : ℝ) :
      A ![a, b, z • c, f] = z * A ![a, b, c, f] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons, smul_eq_mul] using
      ((A.curryLeft a).curryLeft b).cons_smul ![f] z c
  have hs3 (a b c f : E) (z : ℝ) :
      A ![a, b, c, z • f] = z * A ![a, b, c, f] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons, smul_eq_mul] using
      (((A.curryLeft a).curryLeft b).curryLeft c).cons_smul ![] z f
  have ha1 (a b c f z : E) :
      A ![a, b + c, f, z] = A ![a, b, f, z] + A ![a, c, f, z] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
      (A.curryLeft a).cons_add ![f, z] b c
  have ha3 (a b c f z : E) :
      A ![a, b, c, f + z] = A ![a, b, c, f] + A ![a, b, c, z] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
      (((A.curryLeft a).curryLeft b).curryLeft c).cons_add ![] f z
  have hf (a b c : E) : A ![a, a, b, c] = 0 := by
    linarith only [fO a a b c]
  have hl (a b c : E) : A ![a, b, c, c] = 0 := by
    linarith only [hlast a b c c]
  simp only [hs0, hs2, ha1, ha3, hs1, hs3, hf, hl]
  ring
private theorem ykK
    (A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (fO : ∀ a b c d, A ![a, b, c, d] = -A ![b, a, c, d])
    (hlast : ∀ a b c d, A ![a, b, c, d] = -A ![a, b, d, c])
    (hunit : ∀ p q : E, ‖p‖ = 1 → ‖q‖ = 1 → inner ℝ p q = 0 →
      0 ≤ A ![p, q, p, q]) (u v : E) : 0 ≤ A ![u, v, u, v] := by
  by_cases hu : u = 0
  · subst u
    rw [A.map_coord_zero (0 : Fin 4) rfl]
  let r := ‖u‖
  let p := r⁻¹ • u
  have hp : ‖p‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hu
  have hup : u = r • p := by
    simp [p, r, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let d := inner ℝ p v
  let w := v - d • p
  have hvw : v = d • p + w := by dsimp only [w]; abel
  have hpw : inner ℝ p w = 0 := by simp [w, d, inner_sub_right, inner_smul_right, hp]
  by_cases hw : w = 0
  · have hv0 : v = d • p + (0 : ℝ) • (0 : E) := by simpa [hw] using hvw
    rw [congrArg₂ (fun a b => A ![a, b, a, b]) hup hv0,
      l9y A fO hlast p 0 r d 0]
    simp
  let s := ‖w‖
  let q := s⁻¹ • w
  have hq : ‖q‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hw
  have hpq : inner ℝ p q = 0 := by simp [q, inner_smul_right, hpw]
  have hwq : w = s • q := by
    simp [q, s, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hvq : v = d • p + s • q := by rw [← hwq]; exact hvw
  rw [congrArg₂ (fun a b => A ![a, b, a, b]) hup hvq,
    l9y A fO hlast p q r d s]
  exact mul_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg s)) (hunit p q hp hq hpq)
end Algebra
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem l2v (D : aO g) (c y : M)
    (hy : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) c).baseSet) (m : ℝ)
    (hmin : ∀ p ∈ a7S n,
      let e := trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _) c
      m * aj1 g y (e.symmL ℝ y p.1) (e.symmL ℝ y p.2) ≤
        D.jW y (e.symmL ℝ y p.1) (e.symmL ℝ y p.2)
          (e.symmL ℝ y p.1) (e.symmL ℝ y p.2))
    (u v : TangentSpace (𝓡 n) y) : m * aj1 g y u v ≤ D.jW y u v u v := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := trivializationAt E (TangentSpace (𝓡 n) : M → Type _) c
  let f := e.symmL ℝ y
  obtain ⟨R, hR⟩ := (isSmoothCovariantTensor_riemannEvaluation D).1 y
  obtain ⟨G, hG⟩ := (eso g).1 y
  let A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ :=
    (R - m • G).compLinearMap (fun _ => f.toLinearMap)
  have hA (a b c d : E) : A ![a, b, c, d] =
      D.jW y (f a) (f b) (f c) (f d) -
        m * (g.inner y (f a) (f c) * g.inner y (f b) (f d) -
          g.inner y (f a) (f d) * g.inner y (f b) (f c)) := by
    simp only [A, MultilinearMap.compLinearMap_apply, ContinuousLinearMap.coe_coe,
      sub_apply, smul_apply, smul_eq_mul, ← hR, ← hG,
      aO.wX, b5P,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have fO (a b c d : E) : A ![a, b, c, d] = -A ![b, a, c, d] := by
    rw [hA, hA, awa D]
    ring
  have hlast (a b c d : E) : A ![a, b, c, d] = -A ![a, b, d, c] := by
    rw [hA, hA, ayW D]
    ring
  have hdiag (a b : E) : A ![a, b, a, b] =
      D.jW y (f a) (f b) (f a) (f b) - m * aj1 g y (f a) (f b) := by
    rw [hA, g.symm y (f b) (f a)]
    simp only [aj1, pow_two]
  have hall (a b : E) : 0 ≤ A ![a, b, a, b] :=
    ykK A fO hlast (fun p q hp hq hpq => by
      rw [hdiag]
      exact sub_nonneg.mpr (hmin (p, q) ⟨hp, hq, hpq⟩)) a b
  have h := hall (e.continuousLinearMapAt ℝ y u) (e.continuousLinearMapAt ℝ y v)
  rw [hdiag] at h
  simpa only [f, e.symmL_continuousLinearMapAt hy] using sub_nonneg.mp h
set_option backward.isDefEq.respectTransparency false in
theorem lVY {N : Type u} [Qc N]
    [Qh (Qa ℝ (Fin 3)) N] [Qi (𝓡 3) ∞ N]
    {g : RiemannianMetric 3 N} (D : aO g) (x : N) (m : ℝ)
    (hsec : ∀ u v : Qf (𝓡 3) x,
      m * aj1 g x u v ≤ D.jW x u v u v) :
    6 * m ≤ D.aF x := by
  classical
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : N → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hdim : Module.finrank ℝ (Qf (𝓡 3) x) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    exact finrank_euclideanSpace_fin
  have acN (i j : Fin (Module.finrank ℝ (Qf (𝓡 3) x))) :
      aj1 g x (b i) (b j) = if i = j then 0 else 1 := by
    change inner ℝ (b i) (b i) * inner ℝ (b j) (b j) -
      (inner ℝ (b i) (b j)) ^ 2 = _
    simp only [b.inner_eq_one, b.inner_eq_ite]
    split_ifs <;> norm_num
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hsec (b i) (b j)))
  change (∑ i, ∑ j, m * aj1 g x (b i) (b j)) ≤ D.aF x at h
  simp_rw [acN, mul_ite, mul_zero, mul_one] at h
  have hrow (i : Fin (Module.finrank ℝ (Qf (𝓡 3) x))) :
      (∑ j : Fin (Module.finrank ℝ (Qf (𝓡 3) x)),
        if i = j then 0 else m) = 2 * m := by
    calc
      _ = ∑ j : Fin (Module.finrank ℝ (Qf (𝓡 3) x)),
          (m - if i = j then m else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      _ = 3 * m - m := by simp [Finset.sum_sub_distrib, hdim]
      _ = 2 * m := by ring
  simp_rw [hrow] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hdim, nsmul_eq_mul] at h
  norm_num at h
  linarith
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem pE3 {N : Type u} [Qc N]
    [Qh (Qa ℝ (Fin 3)) N] [Qi (𝓡 3) ∞ N]
    {g : RiemannianMetric 3 N} (D : aO g) (x : N)
    (hpos : ∀ a b : Qf (𝓡 3) x,
      aO.afl g x a b → 0 < D.oH x a b)
    (u v : Qf (𝓡 3) x) (hlin : LinearIndependent ℝ ![u, v]) :
    0 < D.jW x u v u v := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : N → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := Qf (𝓡 3) x
  have acN : 0 < inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2 :=
    cAr g x u v hlin
  have hu : u ≠ 0 := by
    intro hu
    simp [hu] at acN
  let r := ‖u‖
  let p : E := r⁻¹ • u
  have hp : ‖p‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hu
  have hpp : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hup : u = r • p := by
    simp [p, r, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let d := inner ℝ p v
  let w := v - d • p
  have hvw : v = d • p + w := by dsimp only [w]; abel
  have hpw : inner ℝ p w = 0 := by simp [w, d, inner_sub_right, inner_smul_right, hp]
  have hw : w ≠ 0 := by
    intro hw0
    have hv : v = d • p := by simpa [hw0] using hvw
    rw [hup, hv] at acN
    simp only [inner_smul_left, inner_smul_right, conj_trivial, hpp, mul_one] at acN
    nlinarith
  let s := ‖w‖
  let q : E := s⁻¹ • w
  have hq : ‖q‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hw
  have hqq : inner ℝ q q = 1 := by rw [real_inner_self_eq_norm_sq, hq]; norm_num
  have hpq : inner ℝ p q = 0 := by simp [q, inner_smul_right, hpw]
  have hwq : w = s • q := by
    simp [q, s, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hvq : v = d • p + s • q := by rw [← hwq]; exact hvw
  have hpair : aO.afl g x p q := ⟨hpp, hqq, hpq⟩
  have ykL : 0 < D.jW x p q p q := by
    have h := hpos p q hpair
    simpa only [aO.oH, hpair.1, hpair.2.1, hpair.2.2,
      one_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, div_one] using h
  obtain ⟨A, hA⟩ := (isSmoothCovariantTensor_riemannEvaluation D).1 x
  have hR (a b c d : E) : D.jW x a b c d = A ![a, b, c, d] := hA ![a, b, c, d]
  have fO (a b c d : E) : A ![a, b, c, d] = -A ![b, a, c, d] := by
    simpa only [← hR] using awa D x b a c d
  have hlast (a b c d : E) : A ![a, b, c, d] = -A ![a, b, d, c] := by
    simpa only [← hR] using ayW D x a b c d
  rw [hR, congrArg₂ (fun a b => A ![a, b, a, b]) hup hvq,
    l9y A fO hlast p q r d s, ← hR]
  exact mul_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hu))
    (sq_pos_of_pos (norm_pos_iff.mpr hw))) ykL
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem xkf (g₀ : k5)
    {K : Set cZ} (hK : Qm K) (m : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
      m ≤ ⌊epsilon⁻¹⌋₊ ∧
      (∀ x ∈ K, aGN g₀ x ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) ∧
      K ⊆ Metric.ball 0 (auy g₀ (apN g₀ epsilon)) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (fmF g₀).continuousOn
  have hden : 0 < |B| + (m : ℝ) + 2 := by positivity
  refine ⟨1 / (|B| + (m : ℝ) + 2), one_div_pos.mpr hden, ?_⟩
  intro epsilon hepsilon cQ
  have hinv := one_div_le_one_div_of_le hepsilon cQ
  simp only [one_div, inv_inv] at hinv
  have ju (x : cZ) (hx : x ∈ K) :
      aGN g₀ x ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    have hb : |aGN g₀ x| ≤ |B| := by
      simpa only [Real.norm_eq_abs] using (hB x hx).trans (le_abs_self B)
    have hab := abs_le.mp hb
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨(Nat.le_floor_iff (inv_pos.mpr hepsilon).le).mpr (by
    linarith [abs_nonneg B]), ju, ?_⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  apply (aRr g₀).lt_iff_lt.mp
  rw [cS0]
  have hh := (ju x hx).1
  dsimp [aGN, apN, aoH] at *
  linarith only [hh]
set_option maxHeartbeats 800000 in
theorem xkg (g₀ : k5)
    (C q : ℝ) {r : ℝ} (hr : 0 < r)
    {K : Set cZ} (hK : Qm K) (m : ℕ)
    {tolerance : ℝ} (a2B : 0 < tolerance) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ {M : Type u} [Qc M] [Qh E₃ M] [Qi (𝓡 3) ∞ M]
        {g : RiemannianMetric 3 M} (N : d9 g)
        (j8 : aoH g₀ < N.epsilon⁻¹), N.epsilon ≤ delta →
      ∀ jh : 0 < 1 - 6 * N.epsilon,
      K ⊆ Metric.ball 0 (auy g₀ (apN g₀ N.epsilon)) ∧
      ∀ j : ℕ, j ≤ m → ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun p => N.connection.aF N.center •
          (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r
            N.aiy jh hr).c7
              (bcF g₀ (apN g₀ N.epsilon)) p -
          g₀.metric.jd p) x‖ ≤ tolerance := by
  let T := K ∩ tsupport (cb0 g₀)
  have hT : Qm T := hK.inter_right (isClosed_tsupport (cb0 g₀))
  obtain ⟨Cn, hCn, ach⟩ := xkh g₀ hT
    (fun x hx => (lVd g₀ hx.2).1)
    (fun x hx => (lVd g₀ hx.2).2) m
  obtain ⟨A, hA, aiL⟩ := xki
    (F := E₃ →L[ℝ] E₃ →L[ℝ] ℝ) g₀ C q hr hK m
  obtain ⟨xkj, hdD, hdomain⟩ := xkf g₀ hK m
  obtain ⟨d, hd, hscalar⟩ := Metric.eventually_nhds_iff.mp
    (xkk g₀ C q hr hK m
      (by linarith only [a2B] : 0 < tolerance / 2))
  have agt : 0 < A := zero_lt_one.trans_le hA
  have xkl : 0 < Cn := zero_lt_one.trans_le hCn
  refine ⟨min xkj (min 1 (min (d / 2) (tolerance / (2 * A * Cn)))),
    lt_min hdD (lt_min zero_lt_one (lt_min (by positivity) (by positivity))), ?_⟩
  intro M _ _ _ g N j8 cQ jh
  have heD := cQ.trans (min_le_left _ _)
  have he1 := cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hed := cQ.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have heb := cQ.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨horder, ju, aSS⟩ := hdomain N.epsilon N.epsilon_pos heD
  have xkm := hscalar (by
    rw [Real.dist_eq, sub_zero, abs_of_pos N.epsilon_pos]
    linarith only [hed, hd] : dist N.epsilon 0 < d)
  let H := a0X g₀ N j8 C q (1 - 6 * N.epsilon) r
    N.aiy jh hr
  let F := fun p => N.connection.aF N.center •
    H.c7 (bcF g₀ (apN g₀ N.epsilon)) p -
      g₀.metric.jd p
  let B := fun p => (aZW N).c7
    (cTl g₀ N) p - g₀.metric.jd p
  let W := fun p =>
    (bcH g₀ C q N.epsilon r p * cb0 g₀ p) • B p
  let S := fWR g₀ C q r N.epsilon
  have aHj (x : cZ) (hx : x ∈ T) : Qj ℝ ∞ B x :=
    ((aZW N).aii
      (xkn g₀ N
        (lVd g₀ hx.2).1 (ju x hx.1))).sub
          (g₀.metric.afL x)
  have c9I (j : ℕ) (hj : j ≤ m) (x : cZ) (hx : x ∈ K) :
      ‖iteratedFDeriv ℝ j W x‖ ≤ tolerance / 2 := by
    apply (aiL N.epsilon ⟨N.epsilon_pos.le, he1⟩ B aHj
      (Cn * N.epsilon) (mul_nonneg xkl.le N.epsilon_pos.le)
      (fun k hk y hy => ach N horder (fun z hz => ju z hz.1)
        y hy k hk) j hj x hx).trans
    have hb := (le_div_iff₀ (by positivity : 0 < 2 * A * Cn)).mp heb
    nlinarith only [hb]
  refine ⟨aSS, ?_⟩
  intro j hj x hx
  have hF : Qj ℝ ∞ F x :=
    ((H.aii
      ((dEP g₀ _ x (aSS hx)).contMDiffAt
        (Metric.isOpen_ball.mem_nhds (aSS hx)))).const_smul
          (N.connection.aF N.center)).sub
            (g₀.metric.afL x)
  have hS : Qj ℝ ∞ S x :=
    ((pDY g₀ C q hr).comp
      (f := fun y : cZ => (N.epsilon, y))
      (contDiff_const.prodMk contDiff_id)).contDiffAt
  have heq : F =ᶠ[nhds x] fun p => W p + S p := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (aSS hx)] with p hp
    exact xkb g₀ N j8 C q r jh hr hp
  have hW : Qj ℝ ∞ W x := (hF.sub hS).congr_of_eventuallyEq (by
    filter_upwards [heq] with p hp
    change W p = F p - S p
    rw [hp, add_sub_cancel_right])
  change ‖iteratedFDeriv ℝ j F x‖ ≤ tolerance
  calc
    ‖iteratedFDeriv ℝ j F x‖ =
        ‖iteratedFDeriv ℝ j (fun p => W p + S p) x‖ := by
      rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    _ ≤ ‖iteratedFDeriv ℝ j W x‖ + ‖iteratedFDeriv ℝ j S x‖ := by
      change ‖iteratedFDeriv ℝ j (W + S) x‖ ≤ _
      rw [iteratedFDeriv_add_apply (i := j)
        (hW.of_le (by exact_mod_cast le_top))
        (hS.of_le (by exact_mod_cast le_top))]
      exact norm_add_le _ _
    _ ≤ tolerance := by
      exact (add_le_add (c9I j hj x hx)
        (xkm j hj x hx).le).trans_eq (by ring)
end PoincareMT.adY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped PoincareMT.dFs
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M32
section Scaling
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem xUD (D : aO g) {Q : ℝ} (hQ : 0 < Q)
    (u : M → ℝ) (x : M) :
    (M13.aol D Q hQ).gradient u x = Q⁻¹ • D.gradient u x := by
  apply (g.akx x).injective
  ext v
  have h := (M13.aol D Q hQ).aha u x v
  change Q * g.inner x ((M13.aol D Q hQ).gradient u x) v =
    mvfderiv (𝓡 n) u x v at h
  simp only [map_smul, smul_apply, smul_eq_mul, D.aha]
  field_simp [hQ.ne'] at h ⊢
  nlinarith
theorem xUE (D : aO g) {Q : ℝ} (hQ : 0 < Q)
    {u : M → ℝ} {x : M} (hu : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ u x) :
    (M13.aol D Q hQ).laplacian u x = D.laplacian u x / Q := by
  have oR : (M13.aol D Q hQ).gradient u = Q⁻¹ • D.gradient u := by
    funext y
    exact xUD D hQ u y
  rw [(M13.aol D Q hQ).eH5 hu,
    D.eH5 hu, oR]
  change LinearMap.trace ℝ (TangentSpace (𝓡 n) x)
    (D.connection (Q⁻¹ • D.gradient u) x).toLinearMap = _
  rw [D.connection.isCovariantDerivativeOn.smul_const Q⁻¹
    ((D.aH7 hu).mdifferentiableAt (by simp))]
  change LinearMap.trace ℝ (TangentSpace (𝓡 n) x)
    (Q⁻¹ • (D.connection (D.gradient u) x).toLinearMap) = _
  simp only [map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
end Scaling
section xUF
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qh (Qa ℝ (Fin n)) M]
  [Qh (Qa ℝ (Fin n)) N]
  [Qi (𝓡 n) ∞ M] [Qi (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem dEn [T2Space N]
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qg (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ a b : Qf (𝓡 n) y,
      g.inner y a b = Q * h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y a)
        (mfderiv (𝓡 n) (𝓡 n) f y b))
    {x : M} (hx : x ∈ U) :
    D.aF x = D'.aF (f x) / Q := by
  have hlocal := D.av9
    (M13.aol D' Q hQ) hU hf d7 hx
  exact hlocal.trans (M13.bgV h (M13.ado h Q hQ)
    (Diffeomorph.refl (𝓡 n) N ∞) Q hQ (M13.aNS h Q hQ)
    D' (M13.aol D' Q hQ) (f x))
theorem lOg
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qg (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ a b : Qf (𝓡 n) y,
      g.inner y a b = Q * h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y a)
        (mfderiv (𝓡 n) (𝓡 n) f y b))
    {x : M} (hx : x ∈ U) {u : N → ℝ}
    (hu : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ u (f x)) :
    D.laplacian (u ∘ f) x = D'.laplacian u (f x) / Q := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  have hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hb := g.aXJ (M13.ado h Q hQ) y
      (fun a b => (d7 y hy a b).symm)
    let : FiniteDimensional ℝ (Qf (𝓡 n) y) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
        (Qf (𝓡 n) : M → Type _) y
    let : FiniteDimensional ℝ (Qf (𝓡 n) (f y)) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
        (Qf (𝓡 n) : N → Type _) (f y)
    exact ⟨(LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) f y).toLinearMap
      hb).toContinuousLinearEquiv, rfl⟩
  have hm : ∀ᶠ y in 𝓝 x, ∀ a b : Qf (𝓡 n) y,
      g.inner y a b = (M13.ado h Q hQ).inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact d7 y hy
  have hlocal := D.b89 (M13.aol D' Q hQ)
    ((hf x hx).contMDiffAt (hU.mem_nhds hx)) hinv hm hu
  exact hlocal.trans (xUE D' hQ hu)
theorem pP3 [T2Space N]
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qg (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ a b : Qf (𝓡 n) y,
      g.inner y a b = Q * h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y a)
        (mfderiv (𝓡 n) (𝓡 n) f y b))
    {x : M} (hx : x ∈ U) :
    D.laplacian D.aF x =
      D'.laplacian D'.aF (f x) / Q ^ 2 := by
  have heq : D.aF =ᶠ[𝓝 x]
      (fun y => Q⁻¹ * D'.aF (f y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simpa only [div_eq_mul_inv, mul_comm] using
      dEn D D' hQ hU hf d7 hy
  rw [D.aUf heq, D.beZ]
  have hlocal := lOg D D' hQ hU hf d7 hx
    (D'.atH (f x))
  change Q⁻¹ * D.laplacian (D'.aF ∘ f) x = _
  rw [hlocal]
  field_simp [hQ.ne']
end xUF
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped PoincareMT.dFs
open Set Filter Function
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
set_option backward.isDefEq.respectTransparency false in
theorem pPz
    {J : Set ℝ} {L : akC.{u} J} {F : uO.{u}}
    {I : mO} {origin scale : ℝ} {U : Set L.rS.carrier}
    (e : abI F L.rS origin scale I.domain U)
    (hU : IsOpen U) (q : L.rS.carrier) (a b : Fin 3) :
    ContDiffOn ℝ ∞ (azQ e q a b)
      (I.domain ×ˢ ((extChartAt (𝓡 3) q).target ∩
        (extChartAt (𝓡 3) q).symm ⁻¹' U)) := by
  classical
  let Uo : TopologicalSpace.Opens L.rS.carrier := ⟨U, hU⟩
  let R := Classical.choice
    (Proofs.M12.l2T F (fOK 3))
  have hI : (Proofs.M12.ap5 origin scale e.iO I).domain ⊆
      F.interval := by
    rintro _ ⟨s, hs, rfl⟩
    exact gIY e ⟨L.base⟩ s hs
  let m := Proofs.M12.eO3 (U := Uo) R e hI
  let c := extChartAt (𝓡 3) q
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) hU
  intro z hz
  let j := Uo.openPartialHomeomorphSubtypeCoe ⟨⟨c.symm z.2, hz.2.2⟩⟩
  let φ : Qa ℝ (Fin 3) → Uo := j.symm ∘ c.symm
  have htarget : j.target = U :=
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target Uo _
  have hval (y : Qa ℝ (Fin 3)) (hy : y ∈ W) :
      (φ y).val = c.symm y := by
    exact j.right_inv (by rw [htarget]; exact hy.2)
  have hφ : Qg (𝓡 3) (𝓡 3) ∞ φ W := by
    intro y hy
    apply (ContMDiffWithinAt.subtypeVal_comp_iff Uo φ W y).mp
    apply ((contMDiffOn_extChartAt_symm (n := ∞) q).mono
      (show W ⊆ c.target from inter_subset_left) y hy).congr_of_mem ?_ hy
    intro w hw
    exact hval w hw
  have hder (y : Qa ℝ (Fin 3)) (hy : y ∈ W) :
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Uo → L.rS.carrier) (φ y)).comp
        (mfderiv (𝓡 3) (𝓡 3) φ y) = mfderiv (𝓡 3) (𝓡 3) c.symm y := by
    have heq : (Subtype.val ∘ φ) =ᶠ[𝓝 y] c.symm := by
      filter_upwards [hW.mem_nhds hy] with w hw
      exact hval w hw
    have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
    rw [mfderiv_comp y
      ((contMDiff_subtype_val (n := ∞) (φ y)).mdifferentiableAt (by simp))
      (((hφ y hy).contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt (by simp))] at hd
    exact hd
  have lB : MapsTo (fun s : ℝ => origin + s / scale) I.domain
      (Proofs.M12.ap5 origin scale e.iO I).domain :=
    fun s hs => ⟨s, hs, rfl⟩
  have hτ : Qv ℝ ∞ (fun s : ℝ => origin + s / scale) :=
    contDiff_const.add (contDiff_id.div_const scale)
  have hcoeff := l3a
    m.smooth hW hφ hτ lB
  have hscalar := (contDiffOn_const (c := scale)).mul
    ((hcoeff.clm_apply (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ a))).clm_apply
      (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ b)))
  apply (hscalar.congr ?_) z hz
  intro p hp
  let sid := Classical.choice (Proofs.M12.l2U F R (origin + p.1 / scale))
  have hm := Proofs.M12.eO4 R e hI m ⟨p.1, hp.1⟩ sid (φ p.2)
    (mfderiv (𝓡 3) (𝓡 3) φ p.2 (EuclideanSpace.basisFun (Fin 3) ℝ a))
    (mfderiv (𝓡 3) (𝓡 3) φ p.2 (EuclideanSpace.basisFun (Fin 3) ℝ b))
  have hda := congrArg (fun A => A (EuclideanSpace.basisFun (Fin 3) ℝ a)) (hder p.2 hp.2)
  have hdb := congrArg (fun A => A (EuclideanSpace.basisFun (Fin 3) ℝ b)) (hder p.2 hp.2)
  dsimp only [ContinuousLinearMap.comp_apply] at hda hdb
  rw [hda, hdb, hval p.2 hp.2] at hm
  simp only [azQ, dif_pos hp.1]
  change _ = scale * (m.metric (origin + p.1 / scale)).inner (φ p.2)
    (mfderiv (𝓡 3) (𝓡 3) φ p.2 (EuclideanSpace.basisFun (Fin 3) ℝ a))
    (mfderiv (𝓡 3) (𝓡 3) φ p.2 (EuclideanSpace.basisFun (Fin 3) ℝ b))
  rw [hm]
  field_simp [e.iO.ne']
  rfl
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped PoincareMT.dFs
open Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
variable {M : ℕ → Type u} [∀ k, Qc (M k)]
  [∀ k, Qh (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qi (𝓡 3) ∞ (M k)] [∀ k, Qk (M k)]
  [∀ k, Qo (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
  [∀ k, SecondCountableTopology (M k)]
  {F : ℕ → uO.{u}} {T : ℕ → ℝ}
  (H : ∀ k, zX (F k) (T k) (M k))
  (Q : ∀ k, arM (H k))
  (x : ∀ k, ((Q k).extension.extended.slice (T k)).carrier)
  (hpos : ∀ k, 0 < ((Q k).extension.extended.connection (T k)).aF (x k))
  (hdiv : Tendsto (fun k =>
    ((Q k).extension.extended.connection (T k)).aF (x k)) atTop atTop)
def a10 : aew.{u} where
  flow k := (Q k).extension.extended
  base k := ⟨T k, x k⟩
  aez := hpos
  bts := hdiv
theorem xXC
    (hbounded : bDu (a10 H Q x hpos hdiv)) :
    bT0 (a10 H Q x hpos hdiv) := by
  intro A hA
  obtain ⟨D, _, hD⟩ := hbounded A hA
  filter_upwards [hD] with k hk
  exact xXo (Q k) _ _ hk
theorem xXu
    (fnZ : RepairedGeneralizedBoundedDistanceTheory.{u})
    {epsilon C : ℝ} (dRN : 0 < epsilon)
    (eVI : epsilon ≤ Classical.choose fnZ.constants) (hC_pos : 0 < C)
    (bXG : GeneralizedBoundedDistanceHypotheses
      (a10 H Q x hpos hdiv) epsilon C) :
    bDu (a10 H Q x hpos hdiv) ∧
      bT0 (a10 H Q x hpos hdiv) := by
  have hb := (Classical.choose_spec fnZ.constants).2.2 epsilon
    dRN eVI C hC_pos (a10 H Q x hpos hdiv) bXG
  exact ⟨hb, xXC H Q x hpos hdiv hb⟩
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.bF2
noncomputable def fob (c a s : ℝ) (B : abl) : abl :=
  fun z v w => ada 0 z v w +
    c * (pullback a s B z v w - pullback a s (ada 0) z v w)
theorem x3U (u : ℝ) (z : e8) (a b : ℝ)
    (v w : aiK z) :
    ada u z (a • v) (b • w) =
      a * b * ada u z v w := by
  change ada u z (a • v.1, a * v.2) (b • w.1, b * w.2) = _
  simp only [ada,
    map_smul, real_inner_smul_left, real_inner_smul_right]
  ring
theorem x3V (c u : ℝ) (q : aZ) {r : ℕ}
    (A : n6 → (Fin r → Fin 3) → ℝ)
    (p : n6) (i : Fin (r + 1) → Fin 3) :
    awk u (chartAt (Qa ℝ (Fin 2)) q)
        (fun p i => c * A p i) p i =
      c * awk u (chartAt (Qa ℝ (Fin 2)) q) A p i := by
  have hd : fderiv ℝ (fun p => c * A p (fun k => i k.succ)) p =
      c • fderiv ℝ (fun p => A p (fun k => i k.succ)) p := by
    change fderiv ℝ (c • fun p => A p (fun k => i k.succ)) p = _
    rw [fderiv_const_smul_field]
    rfl
  unfold awk
  rw [hd]
  simp only [smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem l5u (c a s : ℝ) (ha : a ≠ 0)
    (B : abl)
    (hB : ∀ (z : e8) (c d : ℝ) (v w : aiK z),
      B z (c • v) (d • w) = c * d * B z v w)
    (q : aZ) :
    ∀ k : ℕ, abt 0 (chartAt (Qa ℝ (Fin 2)) q)
        (fob c a s B) k =
      fun p i => c * jWJ a s
        (abt 0 (chartAt (Qa ℝ (Fin 2)) q) B k) p i
  | 0 => by
    funext p i
    change ab6 0 (chartAt (EuclideanSpace ℝ (Fin 2)) q) p (i 0) (i 1) +
        c * (vh (pullback a s B)
          (chartAt (Qa ℝ (Fin 2)) q) p (i 0) (i 1) -
          vh (pullback a s (ada 0))
            (chartAt (Qa ℝ (Fin 2)) q) p (i 0) (i 1)) -
        ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p (i 0) (i 1) = _
    rw [fkk a s B hB,
      fkk a s (ada 0) (x3U 0)]
    simp only [jWJ, chZ, Fin.prod_univ_succ, Fin.prod_univ_zero,
      mul_one, Fin.succ_zero_eq_one, abt, ab6]
    ring
  | k + 1 => by
    change awk 0 (chartAt (EuclideanSpace ℝ (Fin 2)) q)
      (abt 0 (chartAt (Qa ℝ (Fin 2)) q)
        (fob c a s B) k) = _
    rw [l5u c a s ha B hB q k]
    funext p i
    rw [x3V,
      x3W a s ha (by norm_num : (0 : ℝ) ≠ 1)]
    rfl
theorem x3X (c a s : ℝ) (ha : 0 < a) (bTa : a ≤ 1)
    (B : abl)
    (hB : ∀ (z : e8) (c d : ℝ) (v w : aiK z),
      B z (c • v) (d • w) = c * d * B z v w)
    (order : ℕ) (z : e8) :
    ah1 0 (fob c a s B) order z ≤
      c ^ 2 * ah1 0 B order (space a s z) := by
  unfold ah1
  dsimp only [space]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [l5u c a s ha.ne' B hB]
  rw [aho.l5v (by norm_num : (0 : ℝ) ≠ 1)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
  let q := chartAt (Qa ℝ (Fin 2)) z.1
  let p : n6 := (q z.1, z.2)
  let A := abt 0 q B k (coordinates a s p)
  exact x3Y ha.le bTa (by norm_num : (0 : ℝ) < 1) z.1 p A
end PoincareMT.bF2
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
open Set
namespace PoincareMT.nD
theorem w0U (g0 : k5)
    (E0 : aHV g0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 < L)
      (D : aO (dEC g0.s9 hL)),
      ∀ j ≤ k, ∀ q : bJv g0.s9 hL, D.aah j q ≤ C := by
  induction k with
  | zero =>
      obtain ⟨C, hC, hb⟩ := lQr g0 E0 0
      refine ⟨C, hC, fun L hL D j hj q => ?_⟩
      have hj0 : j = 0 := by omega
      subst j
      exact hb L hL D q
  | succ k ih =>
      obtain ⟨C, hC, hb⟩ := ih
      obtain ⟨A, hA, ha⟩ := lQr g0 E0 (k + 1)
      refine ⟨max C A, le_max_of_le_left hC, fun L hL D j hj q => ?_⟩
      by_cases hjk : j ≤ k
      · exact (hb L hL D j hjk q).trans (le_max_left _ _)
      · have hjs : j = k + 1 := by omega
        subst j
        exact (ha L hL D q).trans (le_max_right _ _)
theorem w0V (P : kD.{0})
    (g0 : k5) (E0 : aHV g0)
    {T B : ℝ} (hT : 0 < T) (hB : 0 < B) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 1 < L)
      (F : bY 3 (bJv g0.s9 hL) (Icc 0 T)),
      F.metric 0 = dEC g0.s9 hL →
      (∀ t ∈ Icc 0 T, ∀ q : bJv g0.s9 hL,
        (F.connection t).iQ q ≤ B) →
      ∀ t ∈ Icc 0 T, ∀ q : bJv g0.s9 hL,
        (F.connection t).aah k q ≤ C := by
  obtain ⟨A, _hA, hA⟩ := w0U g0 E0 k
  have hK : 0 < max B A := hB.trans_le (le_max_left _ _)
  obtain ⟨C, hC, hest⟩ := pu4 P 3 k hK hT
  refine ⟨C, hC, fun L hL F hF kL => ?_⟩
  apply hest (bJv g0.s9 hL) F
  · exact fun t ht q => (kL t ht q).trans (le_max_left _ _)
  · have oC : ∀ D : aO (F.metric 0), ∀ j ≤ k,
        ∀ q : bJv g0.s9 hL, D.aah j q ≤ A := by
      rw [hF]
      exact hA L hL
    exact fun j hj q => (oC (F.connection 0) j hj q).trans (le_max_right _ _)
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nD
theorem wN6 (T : c1V.{u}) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (L : akC.{u} (acV ⊤)) {kappa : ℝ}
        (_K : cS4 L kappa),
        letI := L.carrier.topologicalSpace
        letI := L.carrier.chartedSpace
        letI := L.carrier.isManifold
        aje (L.flow.metric 0) (L.flow.connection 0) L.base < A ∧
          |(L.flow.connection 0).laplacian (L.flow.connection 0).aF L.base +
            2 * (L.flow.connection 0).z6 L.base| < A := by
  obtain ⟨epsilon, hepsilon, wN9⟩ := T.jJM
  obtain ⟨A, hA, hbound⟩ := wN9 (epsilon / 2) (half_pos hepsilon)
    (half_lt_self hepsilon)
  refine ⟨A, hA, ?_⟩
  intro L kappa K
  let := L.carrier.topologicalSpace
  let := L.carrier.measurableSpace
  let := L.carrier.borelSpace
  let := L.carrier.chartedSpace
  let := L.carrier.isManifold
  let := L.carrier.t2Space
  let := L.carrier.t3Space
  let := L.carrier.abd
  let := L.connectedSpace
  let S := K.certificate.solution
  obtain ⟨B, _, hBA, hB⟩ := (hbound S).derivatives
  have hpair : (⟨S.flow.metric 0, S.flow.connection 0⟩ :
      Σ g : RiemannianMetric 3 L.carrier.carrier, aO g) =
      ⟨L.flow.metric 0, L.flow.connection 0⟩ :=
    Sigma.ext (K.certificate.ahN 0 le_rfl) (K.a9U 0 le_rfl)
  have hscalar := congrArg (fun gd :
      Σ g : RiemannianMetric 3 L.carrier.carrier, aO g =>
      gd.2.aF L.base) hpair
  have awQ := congrArg (fun gd :
      Σ g : RiemannianMetric 3 L.carrier.carrier, aO g =>
      aje gd.1 gd.2 L.base) hpair
  have ay2 := congrArg (fun gd :
      Σ g : RiemannianMetric 3 L.carrier.carrier, aO g =>
      gd.2.laplacian gd.2.aF L.base + 2 * gd.2.z6 L.base) hpair
  change (S.flow.connection 0).aF L.base =
    (L.flow.connection 0).aF L.base at hscalar
  rw [L.bC9] at hscalar
  obtain ⟨_, hg, d, hd, hdb⟩ := hB 0 le_rfl L.base
  have wOa := S.flow.dQG 0 self_mem_Iic L.base
  have b4M := (uniqueDiffOn_Iic (0 : ℝ) 0 self_mem_Iic).eq_deriv _ hd wOa
  change aje (S.flow.metric 0) (S.flow.connection 0) L.base =
    aje (L.flow.metric 0) (L.flow.connection 0) L.base at awQ
  change (S.flow.connection 0).laplacian (S.flow.connection 0).aF L.base +
    2 * (S.flow.connection 0).z6 L.base = _ at ay2
  rw [awQ, hscalar, Real.one_rpow, mul_one] at hg
  rw [b4M, ay2, hscalar, one_pow, mul_one] at hdb
  exact ⟨hg.trans_lt hBA, hdb.trans_lt hBA⟩
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
private theorem wOS {Q : ℝ} (hQ : 0 < Q) :
    (Q ^ (-1 / 2 : ℝ))⁻¹ ^ 2 = Q := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hQ.le,
    inv_inv, ← Real.sqrt_eq_rpow, Real.sq_sqrt hQ.le]
private local instance {K : Set ℝ} {L : akC.{u} K} :
    Qc L.carrier.carrier := L.carrier.topologicalSpace
private local instance {K : Set ℝ} {L : akC.{u} K} :
    Qh (Qa ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
private local instance {K : Set ℝ} {L : akC.{u} K} :
    Qi (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
variable {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [T3Space M] [Qk M] [Qo M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem wOM
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9
      (bo4 (G) p mo aG4) J)
    (hJ : UniqueDiffOn ℝ J) (hJI : Icc (-1 : ℝ) 0 ⊆ J)
    (N : d9 (C.limit.flow.metric 0)) (hcenter : N.center = C.limit.base)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (irs : epsilon < 1 / 2)
    (hdelta : N.epsilon ≤ epsilon / 4)
    (abE : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun s => oP (C.limit.flow.metric s) N.cO)) :
    ∀ᶠ k : ℕ in atTop,
      ∃ Ns : zS (G) (p (C.subsequence k)).1 epsilon,
        Ns.center = (p (C.subsequence k)).2 := by
  have hstrict : N.epsilon < epsilon := by linarith
  let N' := N.restrict hstrict.le irs
  filter_upwards [wOF R p mo aG4 C
    hJ hJI N hepsilon hdelta abE,
    C.wOE (C.limit.flow.metric 0) N hstrict hJI]
    with k lZ w7
  have hzero : (0 : ℝ) ∈ Icc (-C.exhaustion.time k) 0 :=
    w7.2 ⟨by norm_num, le_rfl⟩
  have hbase : (C.embedding k).aaF 0 hzero N'.center = p (C.subsequence k) := by
    change (C.embedding k).aaF 0 hzero N.center = p (C.subsequence k)
    rw [hcenter]
    exact C.ay7 k hzero
  let Q := (G).scalar (p (C.subsequence k))
  have hQ : 0 < Q := mo (C.subsequence k)
  let sigma := Q ^ (-1 / 2 : ℝ)
  have oO : 0 < sigma := Real.rpow_pos_of_pos hQ _
  have jg : Q = sigma⁻¹ ^ 2 := (wOS hQ).symm
  have hscalar : 0 < (G).scalar ((C.embedding k).aaF 0 hzero N'.center) := by
    rw [hbase]
    exact hQ
  have irt : sigma =
      ((G).scalar ((C.embedding k).aaF 0 hzero N'.center)) ^ (-1 / 2 : ℝ) := by
    rw [hbase]
  obtain ⟨Ns, hNs⟩ := wOT R (C.embedding k)
    (C.exhaustion.ak0 k) (convex_Icc _ _).isPreconnected hzero N'
    w7.1 (fun s hs => w7.2 ⟨hs.1.le, hs.2⟩)
    sigma oO jg hscalar irt lZ
  have hpoint : ∃ Ns : zS (G)
      ((C.embedding k).aaF 0 hzero N'.center).1 epsilon,
      Ns.center = ((C.embedding k).aaF 0 hzero N'.center).2 := ⟨Ns, hNs⟩
  exact hbase ▸ hpoint
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
noncomputable section
variable {n : ℕ} {I : mO}
  {F : bY n (Qa ℝ (Fin n)) I.domain}
set_option backward.isDefEq.respectTransparency false in
theorem w1s
    (R : asF F.metric I)
    (asq : a0G R.aIM)
    {T tau : ℝ} (q : adA F T 0 tau) (A : bGh q)
    {s : ℝ} (hs : s ∈ nU 0 tau)
    (W : (aY6 R asq).Horizontal
      ((lQV R asq q A.path).curve s)) :
    aCy (aY6 R asq)
      (lQV R asq q A.path)
      (jQF R asq q A.path) s W = 0 := by
  let t := (R.product.oZ.interval I).aD4 (T - s ^ 2)
  let x := A.path.curve s
  obtain ⟨w, rfl⟩ := (R.product.aGg.abS t x).surjective W
  have htime : t.val = T - s ^ 2 :=
    (R.product.oZ.interval I).cgb (gGe q hs)
  have hK : UniqueDiffOn ℝ (abF 0 tau) := by
    simpa only [abF, Real.sqrt_zero] using
      (uniqueDiffOn_Icc (Real.sqrt_pos.mpr q.ordered))
  have hind := PoincareMT.Proofs.M09.dp5
    F (fun r => T - r ^ 2) A.path.curve _ (abF 0 tau)
    A.aNZ (itn q A.path) s hs (hK s hs)
    ((A.path.smooth.contMDiffAt
      (A.path.acq.mem_nhds (A.path.adn hs))).mdifferentiableAt (by simp))
  have abx := (itn q A.path).agrees s hs
  change jV (n := n) A.path.curve s =
    acy (n := n) A.path.curve (abF 0 tau) s at abx
  change R.product.e9.q8.inner (R.product.amx.tol9 (t, x))
      (as7 (aY6 R asq)
        (cS6 R.product.amx T A.path.curve)
        (abF 0 tau)
        (gFL R.product.amx
          R.product.aGg T A.path.curve)
        (jQF R asq q A.path) s)
      (R.product.aGg.abS t x w) -
    2 * s ^ 2 * mvfderiv (gI n)
      (fun z : R.product.e9.Point => afA R.aIM z)
      (R.product.amx.tol9 (t, x))
      (R.product.aGg.abS t x w).val +
    4 * s * arB R.aIM (R.product.amx.tol9 (t, x))
      (R.product.aGg.abS t x (jV (n := n) A.path.curve s))
      (R.product.aGg.abS t x w) = 0
  rw [w1r R asq q A.path hs,
    ← lQX R.product t x _ w,
    w1t (F := F) R t x w,
    ← w1u R F.connection t x _ w, htime]
  have heq := A.equation s hs w
  unfold aUN cJL at heq
  rw [hind, ← abx] at heq
  exact heq
end
end PoincareMT.nD
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qh (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem tr0
    (g : RiemannianMetric n M) (D : aO g)
    {e : Qa ℝ (Fin n) → M} {s K : ℝ} (hs : 0 < s)
    (hsK : s ≤ Poincare.ODE.Jacobi.a5b K)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 s))
    (hbound : ∀ x ∈ Metric.ball 0 s, ∀ w : Qa ℝ (Fin n),
      ‖w‖ / 2 ≤ g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x w) ∧
        g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x w) ≤ 3 * ‖w‖ / 2)
    (afr : ∀ x ∈ Metric.ball 0 s, ∀ w,
      g.c7 e x x w = inner ℝ x w)
    (kq : ∀ x ∈ Metric.ball 0 s, D.iQ (e x) ≤ K)
    (oM : ∀ v ∈ Metric.ball 0 s, ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => e (u • v)) t 1) ≤ ‖v‖)
    (N : ℕ) (hN : 0 < N) (v : Qa ℝ (Fin n))
    (hv : v ≠ 0) (aqe : e v = e 0)
    (tO : ‖v‖ ≤ c8N s N) :
    ∃ y : Fin (N + 1) → Qa ℝ (Fin n),
      Injective y ∧ ∀ i, e (y i) = e 0 ∧ ‖y i‖ ≤ 2 * (i : ℝ) * ‖v‖ := by
  let a := c8O s N
  let r := a / 2
  let δ := 2 * (N : ℝ) * ‖v‖
  have ha : 0 < a := oaN hs N
  have hr : 0 < r := by dsimp [r]; positivity
  have hra : r < a := by dsimp [r]; linarith
  have hdom : Metric.closedBall (0 : Qa ℝ (Fin n)) r ⊆
      Metric.ball 0 a := Metric.closedBall_subset_ball hra
  have dOf := oaO hs (norm_nonneg v) N tO
  have b43 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have oaP : v ∈ Metric.ball 0 s := by
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [dOf.1, norm_nonneg v]
  have hbij (x) (hx : x ∈ Metric.ball 0 s) :
      Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e x) :=
    g.jnB x (fun w => (hbound x hx w).1)
  obtain ⟨y, hy0, hy1, hy, aDQ⟩ := tsu g he hbij
    (fun x hx w => (hbound x hx w).1) v aqe (oM v oaP) N hN
    (by nlinarith [dOf.1, norm_nonneg v])
  obtain ⟨d, hd, hdmem, czb, hd0, crV, hfree⟩ :=
    tsv g he hbij (fun x hx w => (hbound x hx w).1)
      oM ⟨v, oaP⟩ aqe
  have adh := kUx hd czb crV N dOf.2
  have hstep := oaQ he hbij hN dOf.1 hd.continuousOn
    hdmem czb hd0 y hy0 hy1 (fun i => (hy i).2) aDQ
  have tsw := oaR d (fun i => (y i : Qa ℝ (Fin n)))
    hy0 hstep
  obtain ⟨G, DG, hag, a1t, oaS, _, epe⟩ :=
    g.tsy D
      (r := s / 2) (by linarith) (by linarith) he hbound afr
  have bvc := tsz hs (norm_nonneg v) N tO
  have hδ : δ < r / 16 := bvc.1
  have zQ : (N : ℝ) * δ ^ 2 < (r / 16) ^ 2 := bvc.2
  have himage (i : ℕ) (hi : i ≤ N) (x : Qa ℝ (Fin n))
      (hx : x ∈ Metric.ball 0 a) : ‖d^[i] x‖ < s / 4 := by
    have hb := (adh i hi).2.2.2 x hx
    have hx' : ‖x‖ < a := by simpa using hx
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi
    have hmul := mul_le_mul_of_nonneg_right hp (add_nonneg (norm_nonneg x) (norm_nonneg v))
    have hstrict := mul_lt_mul_of_pos_left hx' (by positivity : 0 < (2 : ℝ) ^ N)
    have hcap := tsA hs (norm_nonneg v) N tO
    change (2 : ℝ) ^ N * (a + ‖v‖) < s / 4 at hcap
    nlinarith [norm_nonneg v]
  have hpoint (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 a) :
      x ∈ Metric.closedBall 0 (s / 2) := by
    have fG1 := himage 0 (Nat.zero_le N) x hx
    simpa only [Function.iterate_zero, id_eq, Metric.mem_closedBall, dist_zero_right] using
      fG1.le.trans (by linarith : s / 4 ≤ s / 2)
  have kUy (m : ℕ) (hm : 0 < m) (hmN : m ≤ N)
      (p8 : EqOn (d^[m]) id (Metric.ball 0 a)) : False := by
    have cOK : (m : ℝ) * δ ^ 2 < (r / 16) ^ 2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hmN) (sq_nonneg δ)).trans_lt zQ
    apply tso G DG oaS (trL oaS)
      a1t hm (K := K) hr hδ cOK d Metric.isOpen_ball hdom
    · intro i
      exact contMDiffOn_iff_contDiffOn.mpr (adh i (by omega)).1
    · intro i
      have hiN : i.val ≤ N := by omega
      rw [tsw ⟨i.val, by omega⟩]
      exact (hy ⟨i.val, by omega⟩).2.trans
        (by dsimp [δ]; gcongr)
    · exact p8.mono hdom
    · intro x hx
      have hxU := (adh 0 (Nat.zero_le N)).2.1 (hdom hx)
      have hb := crV x hxU
      have ht := norm_add_le (d x - v) v
      rw [sub_add_cancel] at ht
      dsimp [δ]
      nlinarith [norm_nonneg v]
    · intro x hx
      exact hfree hv x ((adh 0 (Nat.zero_le N)).2.1 (hdom hx))
    · intro i x hx b c
      have hxa := hdom (Metric.ball_subset_closedBall hx)
      have hc := adh i (by omega)
      have himem : d^[i.val] x ∈ Metric.closedBall 0 (s / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (himage i (by omega) x hxa).le.trans (by linarith)
      apply trR G g
        ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.closedBall_subset_ball (by linarith : s / 2 < s) himem))).mdifferentiableAt (by simp))
        ((hc.1.contDiffAt (Metric.isOpen_ball.mem_nhds hxa)).differentiableAt (by simp))
        (hc.2.2.1.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hxa))
        ((hag x (hpoint x hxa)).self_of_nhds) ((hag _ himem).self_of_nhds)
    · intro i x hx
      exact (himage i (by omega) x (hdom (Metric.ball_subset_closedBall hx))).le.trans
        (by linarith)
    · intro i x hx t ht
      have fG1 := himage i (by omega) x (hdom (Metric.ball_subset_closedBall hx))
      have a0p : ‖t • d^[i.val] x‖ ≤ s / 4 := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans
          (by simpa using fG1.le)
      have htmem : t • d^[i.val] x ∈ Metric.closedBall 0 (s / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact a0p.trans (by linarith)
      rw [epe _ htmem]
      exact kq _ (Metric.closedBall_subset_ball (by linarith : s / 2 < s) htmem)
  refine ⟨fun i => y i, ?_, hy⟩
  exact tsB he hbij hN dOf.1 ha dOf.2
    hd hdmem czb hd0 crV kUy y hy0 hy1 (fun i => (hy i).2) aDQ
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal
namespace PoincareMT
def gqo (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((n.factorial : ℝ) * (3 / 2 : ℝ) ^ n) *
    volume (Metric.ball (0 : Qa ℝ (Fin n)) s)
theorem tsD (n : ℕ) (s : ℝ) : gqo n s ≠ ∞ := by
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top
def dlp (n : ℕ) (s w : ℝ) : ℕ :=
  ⌈(gqo n s).toReal / w⌉₊ + 1
theorem tr3 (n : ℕ) (s w : ℝ) : 0 < dlp n s w := by
  unfold dlp
  omega
theorem tr6 (n : ℕ) (s : ℝ) {w : ℝ} (hw : 0 < w) :
    gqo n s < ((dlp n s w + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal w := by
  have cOq := Nat.le_ceil ((gqo n s).toReal / w)
  have hcount : (gqo n s).toReal / w < (dlp n s w + 1 : ℕ) := by
    unfold dlp
    push_cast
    linarith
  have hreal : (gqo n s).toReal < ((dlp n s w + 1 : ℕ) : ℝ) * w :=
    (div_lt_iff₀ hw).mp hcount
  apply (ENNReal.toReal_lt_toReal (tsD n s)
    (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hw.le] using hreal
def d4Q (n : ℕ) (s w : ℝ) : ℝ :=
  min (s / 8) (c8N s (dlp n s w) / 2)
theorem oaB (n : ℕ) {s : ℝ} (hs : 0 < s) (w : ℝ) :
    0 < d4Q n s w := by
  unfold d4Q
  exact lt_min (by positivity) (div_pos (tsE hs _) (by norm_num))
theorem oaC (n : ℕ) {s : ℝ} (hs : 0 < s) (w : ℝ) :
    d4Q n s w < s := by
  have h := min_le_left (s / 8) (c8N s (dlp n s w) / 2)
  change d4Q n s w ≤ s / 8 at h
  linarith
theorem trY (n : ℕ) {s : ℝ} (hs : 0 < s) (w : ℝ) :
    2 * d4Q n s w < s := by
  have h := min_le_left (s / 8) (c8N s (dlp n s w) / 2)
  change d4Q n s w ≤ s / 8 at h
  linarith
theorem tsF (n : ℕ) (s w : ℝ) :
    2 * d4Q n s w ≤ c8N s (dlp n s w) := by
  have h := min_le_right (s / 8) (c8N s (dlp n s w) / 2)
  change d4Q n s w ≤ c8N s (dlp n s w) / 2 at h
  linarith
theorem trZ
    (n : ℕ) {s w : ℝ} {v : Qa ℝ (Fin n)}
    (hv : ‖v‖ ≤ d4Q n s w) :
    ‖(2 : ℝ) • v‖ ≤ c8N s (dlp n s w) := by
  have h := tsF n s w
  rw [norm_smul]
  norm_num
  linarith
theorem tr5
    {E : Type*} [Qb E] {s ell : ℝ}
    (hs : 0 < s) (hell : 0 ≤ ell) (N : ℕ)
    (tO : ell ≤ c8N s N)
    (i : ℕ) (hi : i ≤ N) (y : E) (hy : ‖y‖ ≤ 2 * (i : ℝ) * ell) :
    ‖y‖ + 2 * (s / 4) < s := by
  have aby := (oaO hs hell N tO).1
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
  have hmul := mul_le_mul_of_nonneg_right hi' hell
  nlinarith
end PoincareMT
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m : ℕ} {M : Type*} [Qc M] [T3Space M] [PreconnectedSpace M]
  [Qh (Qa ℝ (Fin (m + 1))) M] [Qi (𝓡 (m + 1)) ∞ M]
theorem tqO
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    (p q x : M) {e : Qa ℝ (Fin (m + 1)) → M} {R k : ℝ}
    (he : Qg (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e (Metric.ball 0 R))
    (d7 : ∀ a b, g.c7 e 0 a b = inner ℝ a b)
    (ow : ∀ w ∈ Metric.ball 0 R,
      g.og (fun s : ℝ => e (s • w)) {s | s • w ∈ Metric.ball 0 R})
    (hbound : ∀ w ∈ Metric.ball 0 R, g.edist q (e w) ≤ ENNReal.ofReal ‖w‖)
    (hk : 0 ≤ k)
    (m5 : ∀ y : M, ∀ w : Qf (𝓡 (m + 1)) y,
      -(m : ℝ) * k ^ 2 * g.inner y w w ≤ D.e4 y w w)
    {v : Qa ℝ (Fin (m + 1))} (hv : v ∈ Metric.ball 0 R)
    (hv0 : v ≠ 0) (hx : e v = x)
    (hsplit : (g.edist p q).toReal + ‖v‖ = (g.edist p x).toReal)
    (kF : (g.edist p x).toReal / 2 ≤ ‖v‖)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1,
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (s • v)).IsInvertible) :
    ∃ (U : Set M) (rho : M → ℝ), IsOpen U ∧ x ∈ U ∧
      Qg (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ rho U ∧
      rho x = (g.edist p x).toReal ∧
      (∀ y ∈ U, (g.edist p y).toReal ≤ rho y) ∧
      g.inner x (D.gradient rho x) (D.gradient rho x) = 1 ∧
      D.laplacian rho x ≤ 2 * (m : ℝ) / (g.edist p x).toReal + (m : ℝ) * k := by
  let θ := ‖v‖⁻¹ • v
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hθ : ‖θ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hnorm (s : ℝ) (hs : 0 ≤ s) : ‖s • θ‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs, hθ, mul_one]
  have hR : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hsub : ∀ s ∈ Icc 0 ‖v‖, s • θ ∈ Metric.ball 0 R := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right, hnorm s hs.1]
    exact hs.2.trans_lt hR
  have hi' : ∀ s ∈ Icc 0 ‖v‖,
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (s • θ)).IsInvertible := by
    intro s hs
    have hst : s / ‖v‖ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hn.le, (div_le_one hn).mpr hs.2⟩
    rw [show s • θ = (s / ‖v‖) • v by simp only [θ, smul_smul, div_eq_mul_inv]]
    exact hi (s / ‖v‖) hst
  obtain ⟨b, hnb, dyT, hbi⟩ := oae
    Metric.isOpen_ball he θ hn.le hsub hi'
  obtain ⟨B, hvB, hBU, heB, hB, hBi, hzero, _⟩ :=
    jnp Metric.isOpen_ball he hv hv0
      (by have h := hi 1 (by simp); rw [one_smul] at h; exact h)
  have htθ : ‖v‖ • θ = v := by
    dsimp only [θ]
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have afr := g.djP D he d7 ow
  have kUb : ∀ᶠ y in 𝓝 (‖v‖ • θ), ∀ w,
      g.inner (e y) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e y y)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e y w) = inner ℝ y w := by
    rw [htθ]
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with y hy
    exact afr y hy
  have ab7 := g.oaf D hm Metric.isOpen_ball
    (by simpa using hn.trans hR) he ow d7 θ hθ (hn.trans hnb)
    ⟨hn, hnb⟩ hk dyT (fun s hs => (hbi s hs).injective)
    (fun s _ w => m5 (e (s • θ)) w) B heB hB hBi
    (by simpa only [htθ] using hvB) kUb
  rw [htθ, hx] at ab7
  exact g.tqP D p q x hbound B hBU heB hB hBi
    hzero hvB hx hsplit kF (afr v hv) ab7
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [ConnectedSpace M] [Qh (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
theorem jfC
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g)
    (p x : M) (hpx : p ≠ x) {δ : ℝ} (hδ : 0 < δ) (aqE : δ ≤ 1 / 2) :
    ∃ (ε : ℝ) (γ : ℝ → M) (R : ℝ)
      (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
      (e : Qa ℝ (Fin n) → M)
      (v : Qa ℝ (Fin n))
      (B : Qe (Qa ℝ (Fin n)) M),
      0 < ε ∧
      g.og γ (Ioo (-ε) (1 + ε)) ∧
      γ 0 = p ∧ γ 1 = x ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p x) ∧
      0 < R ∧ (g.edist p x).toReal < R ∧
      (∀ a b, g.c7 (extChartAt (𝓡 n) (γ δ)).symm
        (extChartAt (𝓡 n) (γ δ) (γ δ)) (L a) (L b) = inner ℝ a b) ∧
      (∀ a b, g.c7 e 0 a b = inner ℝ a b) ∧
      Qg (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R) ∧
      e 0 = γ δ ∧
      HasFDerivAt (fun w => extChartAt (𝓡 n) (γ δ) (e w))
        L.toContinuousLinearMap 0 ∧
      (∀ w ∈ Metric.ball 0 R,
        g.og (fun t : ℝ => e (t • w))
          {t : ℝ | t • w ∈ Metric.ball 0 R} ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          g.cV (e (t • w))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • w)) t 1) = ‖w‖ ∧
          g.edist (γ δ) (e (t • w)) ≤
            ENNReal.ofReal ‖w‖ * ENNReal.ofReal t) ∧
      v ∈ Metric.ball 0 R ∧ v ≠ 0 ∧ e v = x ∧
      ‖v‖ = (1 - δ) * (g.edist p x).toReal ∧
      (g.edist p (γ δ)).toReal + ‖v‖ = (g.edist p x).toReal ∧
      (g.edist p (e 0)).toReal = δ * (g.edist p x).toReal ∧
      g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖ ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        (mfderiv (𝓡 n) (𝓡 n) e (s • v)).IsInvertible) ∧
      v ∈ B.source ∧ B.source ⊆ Metric.ball 0 R ∧
      EqOn e B B.source ∧
      Qg (𝓡 n) (𝓡 n) ∞ B B.source ∧
      Qg (𝓡 n) (𝓡 n) ∞ B.symm B.target ∧
      (∀ y ∈ B.target, B.symm y ≠ 0) ∧
      Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => ‖B.symm y‖) B.target ∧
      (∀ y ∈ B.target,
        (g.edist p y).toReal ≤ δ * (g.edist p x).toReal + ‖B.symm y‖) := by
  have akF : 0 < g.edist p x := by
    let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
        (Qf (𝓡 n) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    exact edist_pos.mpr hpx
  have aeZ3 : 0 < (g.edist p x).toReal :=
    ENNReal.toReal_pos akF.ne' (g.edist_ne_top p x)
  let R := (g.edist p x).toReal + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
    g.bzJ hcomplete p x
  obtain ⟨L, e, hL, he, he0, hed, hrad⟩ :=
    g.fGW hcomplete (γ δ) hR
  have ow := fun w hw => (hrad w hw).1
  have oM := fun w hw t ht => ((hrad w hw).2 t ht).1
  have d7 := g.bZM (γ δ)
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds
      (show (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 R by simpa using hR)))
    he0 hed hL
  obtain ⟨v, hv, hnorm, hx, hsplit, hmatch⟩ := ocm
    g hε hγ hγ0 hγ1 hmin hδ aqE
    (by dsimp [R]; linarith) L e hL he0 hed ow
  have aBe : δ < 1 := by linarith
  have hden : 0 < 1 - δ := by linarith
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; positivity)
  have epb := he.contMDiffAt (Metric.isOpen_ball.mem_nhds
    (show (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 R by simpa using hR))
  have oC := gqi
    (epb.mdifferentiableAt (by simp)) he0 hed
  let β : ℝ := δ / (1 - δ)
  have hβ : 0 < β := by dsimp [β]; exact div_pos hδ hden
  have fHf : β ≤ 1 := by
    dsimp [β]
    exact (div_le_iff₀ hden).2 (by linarith [aqE])
  have gqA : -β ∈ Icc (-δ / (1 - δ)) (1 : ℝ) := by
    dsimp [β]
    constructor
    · simp [div_eq_mul_inv]
    · have := div_nonneg hδ.le hden.le
      linarith
  have wL : e ((-β) • v) = p := by
    have h := (hmatch (-β) gqA).self_of_nhds
    have harg : (1 - δ) * (-β) + δ = 0 := by
      dsimp [β]
      field_simp [ne_of_gt hden]
      ring
    change e ((-β) • v) = γ ((1 - δ) * (-β) + δ) at h
    rw [harg] at h
    exact h.trans hγ0
  have fGX : g.edist (e ((-β) • v)) (e v) =
      ENNReal.ofReal ((1 + β) * ‖v‖) := by
    have hcoef : (1 + β) * ((1 - δ) * (g.edist p x).toReal) =
        (g.edist p x).toReal := by
      dsimp [β]
      field_simp [ne_of_gt hden]
      ring
    rw [wL, hx, hnorm, hcoef,
      ENNReal.ofReal_toReal (g.edist_ne_top p x)]
  have j6 := ock
    g D he oC ow oM hv hv0 hβ fHf fGX
  have ocn : g.edist (γ δ) (e v) = ENNReal.ofReal ‖v‖ := by
    have h := hmin δ (by constructor <;> linarith [hδ, aqE]) 1 (by norm_num)
    rw [hx]
    rw [hγ1] at h
    rw [abs_of_nonpos (by linarith [aqE])] at h
    have hcoef : -(δ - 1) = 1 - δ := by ring
    rw [hcoef] at h
    rw [h, hnorm, ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 1 - δ),
      ENNReal.ofReal_toReal (g.edist_ne_top p x)]
  have gqj : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖ := by
    simpa only [he0] using ocn
  have hi := kT9 g D
    he he0 oC ow oM hv hv0 ocn j6
  have hi1 : (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := by
    have h := hi 1 (by simp)
    rw [one_smul] at h
    exact h
  obtain ⟨B, hvB, hBU, heB, hB, hBi, hzero, ceo⟩ :=
    jnp Metric.isOpen_ball he hv hv0
      hi1
  have hbound : ∀ w ∈ Metric.ball 0 R,
      g.edist (γ δ) (e w) ≤ ENNReal.ofReal ‖w‖ := by
    intro w hw
    simpa only [one_smul, ENNReal.ofReal_one, mul_one] using
      ((hrad w hw).2 1 (by simp)).2
  have arJ := kUa g p (γ δ)
    hbound B hBU heB (left := δ * (g.edist p x).toReal)
  have oco : (g.edist p (γ δ)).toReal = δ * (g.edist p x).toReal := by
    have h := hmin 0 (by norm_num) δ (by constructor <;> linarith [hδ, aqE])
    rw [hγ0] at h
    have hreal := congrArg ENNReal.toReal h
    have habs : |(0 : ℝ) - δ| = δ := by
      have atw : (0 : ℝ) - δ ≤ 0 := by linarith
      rw [abs_of_nonpos atw]
      ring
    rw [habs] at hreal
    simpa only [ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_mul] using hreal
  have hleft : (g.edist p (e 0)).toReal = δ * (g.edist p x).toReal := by
    simpa only [he0] using oco
  refine ⟨ε, γ, R, L, e, v, B, hε, hγ, hγ0, hγ1, hmin, hR,
    (by dsimp [R]; linarith), hL, d7, he, he0, hed, hrad, hv, hv0, hx, hnorm,
    hsplit, hleft, gqj, hi, hvB, hBU, heB, hB, hBi, hzero, ceo, ?_⟩
  intro y hy
  exact arJ oco hy
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qh (Qa ℝ (Fin (m + 1))) M] [Qi (𝓡 (m + 1)) ∞ M]
open Poincare.aCt
theorem tu7
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    {p : M} {R κ : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ)
    {L : Qa ℝ (Fin (m + 1)) ≃L[ℝ] Qa ℝ (Fin (m + 1))}
    {e : Qa ℝ (Fin (m + 1)) → M}
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 (m + 1)) p).symm
      (extChartAt (𝓡 (m + 1)) p p) (L v) (L w) = inner ℝ v w)
    (he : Qg (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e (Metric.ball 0 R))
    (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 (m + 1)) p (e v))
      L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t | t • v ∈ Metric.ball 0 R})
    (oM : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun s : ℝ => e (s • v)) t 1) = ‖v‖)
    (hdist : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t)
    (m5 : ∀ x ∈ g.ball p R, ∀ v : Qf (𝓡 (m + 1)) x,
      -(m : ℝ) * κ * g.inner x v v ≤ D.e4 x v v)
    (θ : Qa ℝ (Fin (m + 1))) (hθ : ‖θ‖ = 1)
    {t s : ℝ} (ht : t ∈ Ioo 0 R) (hs : s ∈ Ioo 0 R) (hts : t ≤ s)
    (hsS : s • θ ∈ aC2 (fun v => g.edist p (e v)) R \
      aVz (aC2 (fun v => g.edist p (e v)) R) R) :
    (s ^ m * g.zR e (s • θ)) * aI6 κ t ^ m ≤
      (t ^ m * g.zR e (t • θ)) * aI6 κ s ^ m := by
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • θ‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr, hθ, mul_one]
  have hθ0 : θ ≠ 0 := by
    intro h
    simp only [h, norm_zero, zero_ne_one] at hθ
  obtain ⟨q, hq, hqR, hqS⟩ : ∃ q : ℚ, 1 < (q : ℝ) ∧ (q : ℝ) * ‖s • θ‖ < R ∧
      (q : ℝ) • (s • θ) ∈ aC2 (fun v => g.edist p (e v)) R := by
    by_contra h
    exact hsS.2 ⟨hsS.1, smul_ne_zero hs.1.ne' hθ0,
      mem_iInter.mpr (fun q hq => h ⟨q, hq⟩)⟩
  rw [hnorm s hs.1.le] at hqR
  have hsq : s < (q : ℝ) * s := by nlinarith [hs.1]
  obtain ⟨b, hsb, hbq⟩ := exists_between hsq
  have hb : 0 < b := hs.1.trans hsb
  have hbR : b < R := hbq.trans hqR
  have hsub (r : ℝ) (hr : r ∈ Icc 0 b) : r • θ ∈ Metric.ball 0 R := by
    simpa only [Metric.mem_ball, dist_zero_right, hnorm r hr.1] using hr.2.trans_lt hbR
  have as4 : Qt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e 0 :=
    he.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hR))
  have oC := gqi
    (as4.mdifferentiableAt (by simp)) he0 hed
  have hi (r : ℝ) (hr : r ∈ Icc 0 b) :
      Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (r • θ)) := by
    by_cases hr0 : r = 0
    · subst r
      erw [zero_smul]
      exact oC.injective
    have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    apply (g.kUn D he he0 oC ow oM
      (hsub r hr) (smul_ne_zero hr0 hθ0)
      (q := (q : ℝ) * s / r) ((one_lt_div hrpos).mpr (hr.2.trans_lt hbq)) ?_ ?_).injective
    · simpa only [hnorm r hr.1, div_mul_cancel₀ _ hr0] using hqR
    · simpa only [mem_ofPred_eq, smul_smul, div_mul_cancel₀ _ hr0, hnorm r hr.1,
        norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith : 0 ≤ (q : ℝ)) hs.1.le),
        hθ, mul_one]
        using hqS.2
  have awc (r : ℝ) (hr : r ∈ Ioo 0 b) :
      ∀ v : Qf (𝓡 (m + 1)) (e (r • θ)),
        -(m : ℝ) * κ * g.inner (e (r • θ)) v v ≤ D.e4 (e (r • θ)) v v := by
    apply m5
    have hd := hdist (r • θ) (hsub r ⟨hr.1.le, hr.2.le⟩) 1 (by simp)
    simp only [one_smul, ENNReal.ofReal_one, mul_one, hnorm r hr.1.le] at hd
    exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (hr.2.trans hbR))
  exact g.kUc D hm Metric.isOpen_ball
    (by simpa using hR) he ow
    (g.hhm as4 he0 hed hL)
    θ hθ hb hκ hsub hi awc ⟨ht.1, hts.trans_lt hsb⟩ ⟨hs.1, hsb⟩ hts
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric Poincare.Riemannian.aVo
open scoped ContDiff Topology BigOperators Manifold
namespace PoincareMT.abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem sZy
    (n : ℕ) (r : ℝ) (C : ℕ → ℝ) (hC : ∀ l, 0 ≤ C l)
    (m N : ℕ) (hm : m ≤ N) :
    ∃ A B : ℝ, ∃ K : ℕ → ℝ, 0 ≤ A ∧ 0 ≤ B ∧ (∀ l, 0 ≤ K l) ∧
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g)
        (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n))),
      (∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w) →
      (∀ x : Qa ℝ (Fin n), ∀ t : ℝ,
        aaZ g.jd (t • x) x x = 0) →
      ∀ T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n),
      Qv ℝ ∞ T → (∀ x, (T x).IsInvertible) →
      (∀ x v, T x v = field (aaZ g.jd) v x) →
      (∀ l ≤ N, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
        D.aah l x ≤ C l) →
      (∀ q ≤ m, ∀ l, l + m ≤ N → ∀ J : Fin (4 + l) → Fin n,
        ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
          ‖iteratedFDeriv ℝ q (bu7 D l (fun i => b (J i))) x‖ ≤ K l) ∧
      (∀ q ≤ m, ∀ a u, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
        ‖iteratedFDeriv ℝ q (fun y => ceS b T a y u) x‖ ≤ A * ‖u‖) ∧
      (∀ q ≤ m, ∀ j a u, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
        ‖iteratedFDeriv ℝ q (fun y => dNn b
          (aaZ g.jd) T j a y u) x‖ ≤ B * ‖u‖) := by
  induction m with
  | zero =>
    let A := eoo n 0 r (fun _ => C 0)
    let B := gop n 0 r A (fun _ => C 0)
    refine ⟨A, B, C, jjQ .., jjR .., hC, ?_⟩
    intro g D b h0 ow T hT hTi hTv kq
    have hK (q : ℕ) (hq : q ≤ 0) (l : ℕ) (hl : l + 0 ≤ N)
        (J : Fin (4 + l) → Fin n) (x : Qa ℝ (Fin n)) (hx : x ∈ ball 0 r) :
        ‖iteratedFDeriv ℝ q (bu7 D l (fun i => b (J i))) x‖ ≤ C l := by
      have hq0 : q = 0 := Nat.eq_zero_of_le_zero hq
      subst q
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have hh := nYN
        D l (fun i => b (J i)) x (kq l hl x hx)
      simpa only [jjN h0, b.norm_eq_one,
        Finset.prod_const_one, mul_one] using hh
    exact ⟨hK,
      fun q hq a u x hx => hhM D b h0 ow hT hTi hTv 0
        (fun _ => C 0) (fun k hk => hK k hk 0 (by omega)) q hq a u hx,
      fun q hq j a u x hx => jjS D b h0 ow hT hTi hTv 0
        (fun _ => C 0) (fun k hk => hK k hk 0 (by omega)) q hq j a u hx⟩
  | succ m ih =>
    obtain ⟨A, B, K, hA, hB, hK, aeH⟩ := ih (by omega)
    let K' : ℕ → ℝ := fun l => max (K l)
      (goq n l m (fun _ => A) (fun _ => B)
        (fun _ => K l) (fun _ => K (l + 1)))
    let A' := eoo n (m + 1) r (fun _ => K' 0)
    let B' := gop n (m + 1) r A' (fun _ => K' 0)
    refine ⟨A', B', K', jjQ .., jjR ..,
      (fun l => (hK l).trans (le_max_left ..)), ?_⟩
    intro g D b h0 ow T hT hTi hTv kq
    obtain ⟨fFf, kOC, kOD⟩ := aeH g D b h0 ow T hT hTi hTv kq
    have hnext (q : ℕ) (hq : q ≤ m + 1) (l : ℕ) (hl : l + (m + 1) ≤ N)
        (J : Fin (4 + l) → Fin n) (x : Qa ℝ (Fin n)) (hx : x ∈ ball 0 r) :
        ‖iteratedFDeriv ℝ q (bu7 D l (fun i => b (J i))) x‖ ≤ K' l := by
      by_cases hqm : q ≤ m
      · exact (fFf q hqm l (by omega) J x hx).trans (le_max_left ..)
      · have hqeq : q = m + 1 := by omega
        subst q
        exact (nY7 D b hT hTi hTv l m
          (fun _ => A) (fun _ => B) (fun _ => K l) (fun _ => K (l + 1)) x
          (fun k hk a u => kOC k hk a u x hx)
          (fun k hk j a u => kOD k hk j a u x hx)
          (fun k hk J => fFf k hk l (by omega) J x hx)
          (fun k hk J => fFf k hk (l + 1) (by omega) J x hx) J).trans (le_max_right ..)
    exact ⟨hnext,
      fun q hq a u x hx => hhM D b h0 ow hT hTi hTv (m + 1)
        (fun _ => K' 0) (fun k hk => hnext k hk 0 (by omega)) q hq a u hx,
      fun q hq j a u x hx => jjS D b h0 ow hT hTi hTv (m + 1)
        (fun _ => K' 0) (fun k hk => hnext k hk 0 (by omega)) q hq j a u hx⟩
end PoincareMT.abq
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric
open scoped ContDiff Topology BigOperators Manifold
namespace PoincareMT.abq
section Calculus
variable {P E F : Type*} [Qb P] [Qd ℝ P]
  [Qb E] [Qd ℝ E] [Qb F] [Qd ℝ F]
theorem nZd
    {f : P → E →L[ℝ] F} (hf : Qv ℝ ∞ f) (m : ℕ) {x : P} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u, ‖iteratedFDeriv ℝ m (fun y => f y u) x‖ ≤ C * ‖u‖) :
    ‖iteratedFDeriv ℝ m f x‖ ≤ C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (Finset.prod_nonneg (by simp)))
  intro u
  have he := iteratedFDerivWithin_clm_apply_const_apply uniqueDiffOn_univ hf.contDiffOn
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m) (mem_univ x) (u := u) (m := v)
  rw [iteratedFDerivWithin_of_isOpen m isOpen_univ (mem_univ x),
    iteratedFDerivWithin_of_isOpen m isOpen_univ (mem_univ x)] at he
  rw [← he]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (h u) (Finset.prod_nonneg (by simp))).trans_eq (by ring))
theorem sZv (m : ℕ) (A B : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    bB8 m A (fun q => B q * s) = bB8 m A B * s := by
  simp only [bB8, abs_mul, abs_of_nonneg hs, Finset.sum_mul, mul_assoc]
end Calculus
open Poincare.Riemannian.aVo
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem sZw
    (D : aO g)
    (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
    (h0 : ∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w)
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (x u v : Qa ℝ (Fin n)) :
    g.jd x u v =
      ∑ a, ceS b T a x u * ceS b T a x v := by
  have h := gof D x ((T x).inverse u) ((T x).inverse v)
  rw [← hTv, ← hTv, (hTi x).self_apply_inverse, (hTi x).self_apply_inverse, h0] at h
  change g.inner x u v = _
  rw [h, ← b.sum_inner_mul_inner ((T x).inverse u) ((T x).inverse v)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ceS, OrthonormalBasis.repr_apply_apply]
  rw [real_inner_comm ((T x).inverse u) (b a)]
theorem nZe
    (D : aO g)
    (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
    (h0 : ∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w)
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hT : Qv ℝ ∞ T) (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (m : ℕ) (A : ℕ → ℝ) (x : Qa ℝ (Fin n))
    (hA : ∀ q ≤ m, ∀ a u,
      ‖iteratedFDeriv ℝ q (fun y => ceS b T a y u) x‖ ≤ A q * ‖u‖) :
    ‖iteratedFDeriv ℝ m g.jd x‖ ≤ n * bB8 m A A := by
  have d7 : Qv ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  have hC : 0 ≤ (n : ℝ) * bB8 m A A :=
    mul_nonneg (Nat.cast_nonneg _) (eJp ..)
  apply nZd d7 m hC
  intro u
  apply nZd (d7.clm_apply contDiff_const) m
    (mul_nonneg hC (norm_nonneg u))
  intro v
  have hm : (m : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hf (a) (w : Qa ℝ (Fin n)) :
      Qv ℝ m (fun y => ceS b T a y w) :=
    (kOA b hT hTi a w).of_le hm
  have hb (a : Fin n) :
      ‖iteratedFDeriv ℝ m (fun y => ceS b T a y u *
        ceS b T a y v) x‖ ≤ bB8 m A A * ‖u‖ * ‖v‖ := by
    have hh := gok isOpen_univ (hf a u).contDiffOn
      (hf a v).contDiffOn (mem_univ x) A (fun q => A q * ‖v‖) (norm_nonneg u)
      (fun q hq => hA q hq a u) (fun q hq => hA q hq a v)
    rw [sZv m A A (norm_nonneg v)] at hh
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hh
  have hh := cyM
    (fun a => ((hf a u).mul (hf a v)).contDiffAt) hb
  have he : (fun y => ∑ a, ceS b T a y u * ceS b T a y v) =
      fun y => g.jd y u v :=
    funext fun y => (sZw D b h0 hTi hTv y u v).symm
  rw [he] at hh
  simpa only [Fintype.card_fin, mul_assoc] using hh
theorem sZe
    (n : ℕ) (r : ℝ) (C : ℕ → ℝ) (hC : ∀ l, 0 ≤ C l) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g),
      (∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w) →
      (∀ x : Qa ℝ (Fin n), ∀ t : ℝ,
        aaZ g.jd (t • x) x x = 0) →
      (∀ l, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r, D.aah l x ≤ C l) →
      ∀ m, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
        ‖iteratedFDeriv ℝ m g.jd x‖ ≤ B m := by
  choose A B K hA hB hK hbound using sZp n r C hC
  refine ⟨fun m => n * bB8 m (fun _ => A m) (fun _ => A m),
    fun m => mul_nonneg (Nat.cast_nonneg _) (eJp ..), ?_⟩
  intro g D h0 ow kq m x hx
  have hΓ : Qv ℝ ∞ (aaZ g.jd) := by
    rw [contDiff_iff_contDiffAt]
    exact fun y => aOg (g.afL y)
      (g.akx y)
  obtain ⟨T, hT, _, hTv, hTi, _⟩ := jjJ hΓ
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h := (hbound m g D b h0 ow T hT hTi hTv kq).2.1
  exact nZe D b h0 hT hTi hTv m (fun _ => A m) x
    (fun q hq a u => h q hq a u x hx)
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem kL2
    (hn : 2 ≤ n) {K : ℝ} (hK : 0 < K) :
    ∃ r C H : ℝ, 0 < r ∧ 1 ≤ C ∧ 0 < H ∧
      ∀ {M : Type u} [Qc M]
        [Qh (Qa ℝ (Fin n)) M]
        [Qi (𝓡 n) ∞ M] [T3Space M]
        (g : RiemannianMetric n M) (D : aO g),
        mC g →
        (∀ x (v w : Qf (𝓡 n) x),
          |D.oH x v w| ≤ K) →
        ∀ p : M, Nonempty (ceD g p r C H) := by
  obtain ⟨R, hR, ads⟩ := s0l (n := n) hK.le
  obtain ⟨r, C, H, hr, hC, hH, c7H⟩ := nZV hn hR
    (show 0 ≤ 4 * (n : ℝ) ^ 2 * K by positivity)
  refine ⟨r, C, H, hr, hC, hH, ?_⟩
  intro M _ _ _ _ g D hcomplete hsec p
  obtain ⟨e, h, D', he, he0, _, bEK, hbound, afr, kq, _⟩ :=
    ads g D hcomplete hsec p
  obtain ⟨F, hmap⟩ := c7H h D' hbound afr kq
  exact ⟨F.comp hr (lt_of_lt_of_le zero_lt_one hC) g Metric.isOpen_ball
    (he.mono (Metric.ball_subset_ball (by linarith))) he0 bEK hmap⟩
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace PoincareMT.aO.Dirichlet.Boundary
variable {n : ℕ} [NeZero n] {M : Type*} [Qc M]
  [Qk M] [Qo M] [T3Space M]
  [Qh (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
  (D : aO g) (S : Poincare.Manifold.auB n Ω)
theorem jmW (φ : aep D Ω) (F : ℝ → (M →ᵇ ℝ))
    (hpos : ∀ t : ℝ, 0 < t → F t =
      bCi D S 0 t (toDomainL2 D Ω (φ : aeI D Ω)))
    (t : ℝ) (ht : 0 < t) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F t : M → ℝ) Ω := by
  rw [hpos t ht, crP D S 0 ht]
  exact fbT D S 0 t ht _
theorem jmX (φ : aep D Ω) (F : ℝ → (M →ᵇ ℝ))
    (hpos : ∀ t : ℝ, 0 < t → F t =
      bCi D S 0 t (toDomainL2 D Ω (φ : aeI D Ω)))
    (t : ℝ) (ht : 0 < t) (x : M) (hx : x ∈ Ω) :
    Qw (fun s : ℝ => F s x) (D.laplacian (F t : M → ℝ) x) t := by
  let f := toDomainL2 D Ω (φ : aeI D Ω)
  have hT := gp1 D S 0 ht
  have hd : Qw (fun s : ℝ => bCi D S 0 s f x)
      (-bCi D S 1 t f x) t := by
    have h := (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t
      (hT.clm_apply (hasDerivAt_const t f))
    convert! h using 1
    simp
  have heq : (fun s : ℝ => F s x) =ᶠ[𝓝 t]
      fun s => bCi D S 0 s f x := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [hpos s hs]
  have bgJ : D.laplacian (F t : M → ℝ) x =
      -bCi D S 1 t f x := by
    rw [hpos t ht, crP D S 0 ht,
      crP D S 1 ht]
    exact jmB D S 0 t ht f x hx
  rw [bgJ]
  exact hd.congr_of_eventuallyEq heq
theorem n8Q (φ : aep D Ω) (C : ℝ) (hC : 0 ≤ C)
    (hφ : ∀ x : M, φ x ≤ C) (t : ℝ) (ht : 0 < t) (x : M) :
    av1 D S 0 t ht (toDomainL2 D Ω (φ : aeI D Ω)) x ≤ C := by
  obtain ⟨F, hF, oC, hpos⟩ := hC9 D S φ
  have hFc : Ql (fun p : M × ℝ => F p.2 p.1) :=
    continuous_eval.comp ((hF.comp continuous_snd).prodMk continuous_fst)
  have hzero (y : M) (hy : y ∉ Ω) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : F s y = 0 := by
    by_cases hsp : 0 < s
    · rw [hpos s hsp, crP D S 0 hsp,
        eKj D S 0 s hsp _ y hy]
    · have hs0 : s = 0 := le_antisymm (not_lt.mp hsp) hs.1
      rw [hs0, oC]
      exact image_eq_zero_of_notMem_tsupport (fun h => hy (φ.support_subset h))
  have hle := n8C D S.isOpen S.isCompact_closure
    (F := fun y s => F s y) (G := fun _ _ => C)
    (F' := fun y s => D.laplacian (F s : M → ℝ) y) (G' := fun _ _ => 0)
    (a := 0) (b := t) hFc.continuousOn continuousOn_const
    (fun s hs => jmW D S φ F hpos s hs.1)
    (fun _ _ => contMDiff_const.contMDiffOn)
    (fun y hy s hs => (jmX D S φ F hpos s hs.1 y hy).hasDerivWithinAt)
    (fun _ _ s _ => (hasDerivAt_const s C).hasDerivWithinAt)
    (fun _ _ _ _ => le_rfl)
    (fun y _ _ _ => D.laplacian_nonpos_of_isLocalMax contMDiff_const
      (Eventually.of_forall fun _ => le_rfl))
    (fun y _ hy s hs => by rw [hzero y hy s hs]; exact hC)
    (fun y _ => by rw [oC]; exact hφ y)
  by_cases hx : x ∈ Ω
  · have h := hle x (subset_closure hx) t ⟨ht.le, le_rfl⟩
    rw [hpos t ht, crP D S 0 ht] at h
    exact h
  · rw [eKj D S 0 t ht _ x hx]
    exact hC
theorem kS0 (φ : aep D Ω)
    (hφ : ∀ x : M, 0 ≤ φ x) (t : ℝ) (ht : 0 < t) (x : M) :
    0 ≤ av1 D S 0 t ht (toDomainL2 D Ω (φ : aeI D Ω)) x := by
  have h := n8Q D S (-φ) 0 le_rfl
    (fun y => neg_nonpos.mpr (hφ y)) t ht x
  simpa only [UniformSpace.Completion.coe_neg, map_neg,
    BoundedContinuousFunction.neg_apply, neg_nonpos] using h
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology InnerProductSpace BoundedContinuousFunction
namespace PoincareMT.aO.Dirichlet
open Boundary Poincare.Analysis.Dirichlet.Kernel
variable {n : ℕ} [NeZero n] {M : Type*} [Qc M]
  [Qk M] [Qo M] [T3Space M]
  [Qh (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
  (D : aO g) (S : Poincare.Manifold.auB n Ω)
private theorem n8O (a : ℝ) (ha : 0 < a)
    (s : ℝ) (has : a < s) (x y : M) :
    aC1 D S s x y =
      bCi D S 0 (s - a)
        (aOk (av1 D S 0 a ha) y) x := by
  rw [cfb D S (ha.trans has),
    crP D S 0 (sub_pos.mpr has)]
  simpa only [sub_add_cancel] using
    n8K D S (s - a) a (sub_pos.mpr has) ha x y
private theorem tmM (t : ℝ) (ht : 0 < t) (x y : M) :
    Qw (fun s => aC1 D S s x y)
      (-bCi D S 1 (t - t / 2)
        (aOk (av1 D S 0 (t / 2) (half_pos ht)) y) x) t := by
  let a := t / 2
  have ha : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  have hta : 0 < t - a := sub_pos.mpr hat
  let w := aOk (av1 D S 0 a ha) y
  have hT : Qw (fun s : ℝ => bCi D S 0 (s - a))
      (-bCi D S 1 (t - a)) t := by
    have h := gp1 D S 0 hta
    convert! h.scomp (F := Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] (M →ᵇ ℝ)) t
      ((hasDerivAt_id t).sub_const a) using 1
    simp only [one_smul]
  have hd : Qw (fun s : ℝ => bCi D S 0 (s - a) w x)
      (-bCi D S 1 (t - a) w x) t := by
    have h := (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t
      (hT.clm_apply (hasDerivAt_const t w))
    convert! h using 1
    simp
  have heq : (fun s => aC1 D S s x y) =ᶠ[𝓝 t]
      fun s => bCi D S 0 (s - a) w x := by
    filter_upwards [Ioi_mem_nhds hat] with s hs
    exact n8O D S a ha s hs x y
  exact hd.congr_of_eventuallyEq heq
theorem tmi
    (t : ℝ) (ht : 0 < t) (x y : M) (hx : x ∈ Ω) :
    Qw (fun s => aC1 D S s x y)
      (D.laplacian (fun z => aC1 D S t z y) x) t := by
  have ha : 0 < t / 2 := half_pos ht
  have hta : 0 < t - t / 2 := sub_pos.mpr (half_lt_self ht)
  have hfun : (fun z => aC1 D S t z y) =
      fun z => av1 D S 0 (t - t / 2) hta
        (aOk (av1 D S 0 (t / 2) ha) y) z := by
    funext z
    rw [n8O D S (t / 2) ha t (half_lt_self ht) z y,
      crP D S 0 hta]
  rw [hfun, jmB D S 0 (t - t / 2) hta _ x hx]
  have hd := tmM D S t ht x y
  rw [crP D S 1 hta] at hd
  exact hd
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology InnerProductSpace BoundedContinuousFunction
namespace PoincareMT.aO.Dirichlet
open Boundary Poincare.Analysis.Dirichlet.Kernel
variable {n : ℕ} [NeZero n] {M : Type*} [Qc M]
  [Qk M] [Qo M] [T3Space M]
  [Qh (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
omit [NeZero n] [Qk M] [Qo M] [T3Space M] in
private theorem tmG
    {H : Type*} [Qb H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : M → H} (hU : IsOpen Ω) (hFc : Qp F Ω)
    (hF : ∀ v : H, Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => inner ℝ (F x) v) Ω) :
    Qg (𝓡 n) 𝓘(ℝ, H) ∞ F Ω := by
  apply contMDiffOn_iff.mpr
  refine ⟨hFc, ?_⟩
  intro x y
  simp only [mfld_simps]
  apply Poincare.Analysis.tmH
  · exact (chartAt (Qa ℝ (Fin n)) x).isOpen_inter_preimage_symm hU
  · intro v
    have h := (contMDiffOn_iff.mp (hF v)).2 x (0 : ℝ)
    simpa only [mfld_simps, Function.comp_def] using h
variable (D : aO g) (S : Poincare.Manifold.auB n Ω)
theorem jmL (k : ℕ) (t : ℝ) (ht : 0 < t) :
    Qg (𝓡 n) 𝓘(ℝ, Lp ℝ 2 (g.e6.restrict Ω)) ∞
      (aOk (av1 D S k t ht)) Ω := by
  apply tmG S.isOpen
  · exact (kTb _
      (kTc D S k t ht)).continuousOn
  · intro f
    simpa only [cGS] using fbT D S k t ht f
private theorem kSP (k : ℕ) :
    ContDiffOn ℝ ∞
      (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure k) (Ioi 0) := by
  let P := a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure
  have hder (j : ℕ) {t : ℝ} (ht : 0 < t) :
      Qw (P j) (-P (j + 1) t) t :=
    Poincare.Analysis.Dirichlet.Spectral.jmN
      (aWc D Ω (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure)
      (fGE D Ω (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure) j ht
  have hall : ∀ m : ℕ, ∀ j : ℕ, ContDiffOn ℝ m (P j) (Ioi 0) := by
    intro m
    induction m with
    | zero =>
      intro j
      simp only [Nat.cast_zero, contDiffOn_zero]
      exact fun t ht => (hder j ht).continuousAt.continuousWithinAt
    | succ m ih =>
      intro j
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun t ht => (hder j ht).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      exact (ih (j + 1)).neg.congr (fun t ht => (hder j ht).deriv)
  exact contDiffOn_infty.mpr (fun m => hall m k)
private theorem tmI (k : ℕ) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (x : M) :
    aOk (av1 D S k (s + t) (add_pos hs ht)) x =
      a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure 0 t
        (aOk (av1 D S k s hs) x) := by
  rw [d4K D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure ht]
  apply ext_inner_right ℝ
  intro f
  rw [cGS, fGF D S k s t hs ht]
  rw [(hA8 D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure t.toNNReal).isSymmetric.apply_clm]
  exact (cGS (av1 D S k s hs) x _).symm
private theorem n8M (k : ℕ)
    (p : M × ℝ) (hx : p.1 ∈ Ω) (ht : 0 < p.2) :
    Qt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Lp ℝ 2 (g.e6.restrict Ω)) ∞
      (fun q : M × ℝ => aOk (bCi D S k q.2) q.1) p := by
  let a : ℝ := p.2 / 2
  have ha : 0 < a := half_pos ht
  have hat : a < p.2 := half_lt_self ht
  let P := a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure 0
  let r := aOk (av1 D S k a ha)
  have hP : Qt ((𝓡 n).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ]
        Lp ℝ 2 (g.e6.restrict Ω)) ∞
      (fun q : M × ℝ => P (q.2 - a)) p := by
    have hPa : Qj ℝ ∞ P (p.2 - a) :=
      (kSP D S 0).contDiffAt
        (isOpen_Ioi.mem_nhds (sub_pos.mpr hat))
    exact hPa.contMDiffAt.comp p
      ((contDiff_id.sub (contDiff_const (c := a))).contMDiff.contMDiffAt.comp p
        contMDiffAt_snd)
  have hr : Qt ((𝓡 n).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, Lp ℝ 2 (g.e6.restrict Ω)) ∞ (fun q : M × ℝ => r q.1) p :=
    (jmL D S k a ha).contMDiffAt
      (S.isOpen.mem_nhds hx) |>.comp p contMDiffAt_fst
  have heq : (fun q : M × ℝ => aOk (bCi D S k q.2) q.1)
      =ᶠ[𝓝 p] (fun q : M × ℝ => P (q.2 - a) (r q.1)) := by
    filter_upwards [(continuous_snd.tendsto p) (Ioi_mem_nhds hat)] with q hq
    have hqa : 0 < q.2 - a := sub_pos.mpr hq
    have hsum : a + (q.2 - a) = q.2 := by ring
    have hqpos : 0 < q.2 := ha.trans hq
    rw [crP D S k hqpos]
    have h := tmI D S k a (q.2 - a) ha hqa q.1
    simpa only [hsum, P, r] using h
  exact (hP.clm_apply hr).congr_of_eventuallyEq heq
theorem n8c :
    Qg (((𝓡 n).prod (𝓡 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : (M × M) × ℝ => aC1 D S p.2 p.1.1 p.1.2)
      ((Ω ×ˢ Ω) ×ˢ Ioi 0) := by
  intro p hp
  have htime : Qt (((𝓡 n).prod (𝓡 n)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (M × M) × ℝ => q.2 / 2) p :=
    (contDiff_id.div_const (2 : ℝ)).contMDiff.contMDiffAt.comp p contMDiffAt_snd
  have hleft : Qt (((𝓡 n).prod (𝓡 n)).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞
      (fun q : (M × M) × ℝ => q.1.1) p := contMDiffAt_fst.fst
  have hright : Qt (((𝓡 n).prod (𝓡 n)).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞
      (fun q : (M × M) × ℝ => q.1.2) p := contMDiffAt_fst.snd
  have hx := (n8M D S 0
    (p.1.1, p.2 / 2) hp.1.1 (half_pos hp.2)).comp p (hleft.prodMk htime)
  have hy := (n8M D S 0
    (p.1.2, p.2 / 2) hp.1.2 (half_pos hp.2)).comp p (hright.prodMk htime)
  exact (contDiff_inner.contMDiff.contMDiffAt.comp p (hx.prodMk_space hy)).contMDiffWithinAt
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
private theorem tkS {X : Type*} [Qk X]
    {μ : Measure X} {f q : X → ℝ} (hf : MemLp f 2 μ) (hq : MemLp q 2 μ) :
    (∫ x, f x * q x ∂μ) ≤ (eLpNorm f 2 μ).toReal * (eLpNorm q 2 μ).toReal := by
  have he : (∫ x, f x * q x ∂μ) = ⟪hf.toLp f, hq.toLp q⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hq.coeFn_toLp] with x hx hy
    simp [hx, hy, mul_comm]
  rw [he, ← Lp.norm_toLp, ← Lp.norm_toLp]
  exact real_inner_le_norm _ _
private theorem n8r {X : Type*} [Qk X]
    {μ : Measure X} {A : Set X} (hA : Qs A) (kSX : μ A ≠ ⊤)
    {ψ : X → ℝ} {a : ℝ} (ha : ∀ x ∈ A, ψ x ≤ a) :
    (eLpNorm (A.indicator (fun x => Real.exp (ψ x))) 2 μ).toReal ≤
      Real.exp a * Real.sqrt (μ.real A) := by
  have hC := memLp_indicator_const (μ := μ) 2 hA (Real.exp a) (Or.inr kSX)
  have hm : eLpNorm (A.indicator (fun x => Real.exp (ψ x))) 2 μ ≤
      eLpNorm (A.indicator (fun _ => Real.exp a)) 2 μ := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (ha x hx)
    · simp [hx]
  have h := ENNReal.toReal_mono hC.eLpNorm_lt_top.ne hm
  rw [eLpNorm_indicator_const hA (by norm_num) (by norm_num)] at h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_rpow, Real.sqrt_eq_rpow,
    Measure.real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
private theorem n8s {X : Type*} [Qk X]
    {μ : Measure X} {A Ω : Set X} (hA : Qs A) (hΩ : Qs Ω)
    {f : X → ℝ} (hf : ∀ x ∉ Ω, f x = 0) :
    (∫ x in A, f x ∂μ.restrict Ω) = ∫ x in A, f x ∂μ := by
  rw [Measure.restrict_restrict hA, inter_comm A Ω, ← Measure.restrict_restrict hΩ]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hf
universe u
variable {n : ℕ} [NeZero n] {M : Type u} [Qc M]
  [Qk M] [Qo M] [T3Space M]
  [Qh (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
theorem tkG
    (D : aO g) (S : Poincare.Manifold.auB n Ω)
    {A B : Set M} (hA : Qs A) (hB : Qs B)
    (kSX : g.e6 A ≠ ⊤) (tkT : g.e6 B ≠ ⊤)
    (ψ : M → ℝ) (hψ : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (L : ℝ) (hL : 0 ≤ L)
    (oR : ∀ x ∈ Ω, g.inner x (D.gradient ψ x) (D.gradient ψ x) ≤ L ^ 2)
    {a b t : ℝ} (ha : ∀ x ∈ A, ψ x ≤ a) (hb : ∀ y ∈ B, b ≤ ψ y)
    (ht : 0 < t) :
    (∫ x in A, ∫ y in B, aC1 D S t x y
      ∂g.e6 ∂g.e6) ≤
      Real.sqrt (g.e6.real A) * Real.sqrt (g.e6.real B) *
        Real.exp (L ^ 2 * t + a - b) := by
  let ν := g.e6.restrict Ω
  let : IsFiniteMeasure ν := tkU Ω S.isCompact_closure
  let hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hf : MemLp (B.indicator (fun _ : M => (1 : ℝ))) 2 ν :=
    memLp_indicator_const 2 hB 1 (Or.inr (measure_ne_top _ _))
  let f := hf.toLp (B.indicator (fun _ : M => (1 : ℝ)))
  let P := bEY D Ω hn S.isOpen S.isCompact_closure t.toNNReal f
  let U := Boundary.av1 D S 0 t ht f
  have hU : (U : M → ℝ) =ᵐ[ν] (P : M → ℝ) := by
    have h := Boundary.eo1 D S 0 t ht f
    rw [d4K D Ω hn S.isOpen S.isCompact_closure ht] at h
    exact h
  have hrow (x : M) : (∫ y in B, aC1 D S t x y ∂g.e6) = U x := by
    simp only [cfb D S ht]
    rw [← n8s hB S.isOpen.measurableSet
      (fun y hy => jmS D S t ht x y (Or.inr hy))]
    rw [← integral_indicator hB, ← n8t D S t ht x f]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with y hy
    change B.indicator (aEs D S t ht x) y =
      aEs D S t ht x y * f y
    rw [hy]
    by_cases hyB : y ∈ B <;> simp [hyB]
  have o9 : (∫ x in A, U x ∂g.e6) = ∫ x in A, P x ∂ν := by
    rw [← n8s hA S.isOpen.measurableSet
      (fun x hx => Boundary.eKj D S 0 t ht f x hx)]
    exact integral_congr_ae (ae_restrict_of_ae hU)
  have hneg (x : M) : D.gradient (fun y => -ψ y) x = -D.gradient ψ x := by
    apply (g.akx x).injective
    ext v
    rw [D.aha]
    rw [show (fun y => -ψ y) = (-ψ) by rfl, mvfderiv_neg]
    simp [D.aha]
  have ckC : ∀ x ∈ Ω, g.inner x (D.gradient (fun y => -ψ y) x)
      (D.gradient (fun y => -ψ y) x) ≤ L ^ 2 := by
    intro x hx
    simpa only [hneg, map_neg, neg_apply, neg_neg] using oR x hx
  let q := fun x => Real.exp (-ψ x) * P x
  have hq : MemLp q 2 ν :=
    tkV S.isOpen S.isCompact_closure _
      (Real.continuous_exp.comp hψ.continuous.neg) P
  let w := A.indicator (fun x => Real.exp (ψ x))
  have hw : MemLp w 2 ν := by
    have hC := memLp_indicator_const (μ := ν) 2 hA (Real.exp a)
      (Or.inr (measure_ne_top _ _))
    refine hC.of_le ((Real.continuous_exp.comp hψ.continuous).aestronglyMeasurable.indicator hA) ?_
    filter_upwards with x
    by_cases hx : x ∈ A
    · simp only [w, Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (ha x hx)
    · simp [w, hx]
  have hpair : (∫ x in A, P x ∂ν) = ∫ x, w x * q x ∂ν := by
    rw [← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ A
    · simp only [w, q, Set.indicator_of_mem hx]
      rw [← mul_assoc, ← Real.exp_add]
      simp
    · simp [w, hx]
  have aqO := tkW D Ω hn S.isOpen S.isCompact_closure
    (fun y => -ψ y) hψ.neg L hL ckC f t ht
  have anc : (fun x => Real.exp (-ψ x) * f x) =ᵐ[ν]
      B.indicator (fun x => Real.exp (-ψ x)) := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
    by_cases hxB : x ∈ B <;> simp [hxB]
  rw [eLpNorm_congr_ae anc] at aqO
  have a8M := n8r (μ := ν) hA (measure_ne_top _ _) ha
  have aDS := n8r (μ := ν) hB (measure_ne_top _ _)
    (fun y hy => neg_le_neg (hb y hy))
  have tkX : ν A ≤ g.e6 A := by
    rw [show ν = g.e6.restrict Ω by rfl, Measure.restrict_apply hA]
    exact measure_mono inter_subset_left
  have tkY : ν B ≤ g.e6 B := by
    rw [show ν = g.e6.restrict Ω by rfl, Measure.restrict_apply hB]
    exact measure_mono inter_subset_left
  have hνA : ν.real A ≤ g.e6.real A := ENNReal.toReal_mono kSX tkX
  have hνB : ν.real B ≤ g.e6.real B := ENNReal.toReal_mono tkT tkY
  have hqb : (eLpNorm q 2 ν).toReal ≤
      Real.exp (L ^ 2 * t) * (Real.exp (-b) * Real.sqrt (ν.real B)) :=
    aqO.trans (mul_le_mul_of_nonneg_left aDS (Real.exp_nonneg _))
  calc
    (∫ x in A, ∫ y in B, aC1 D S t x y
        ∂g.e6 ∂g.e6) = ∫ x in A, P x ∂ν := by
      simp_rw [hrow]
      exact o9
    _ = ∫ x, w x * q x ∂ν := hpair
    _ ≤ (eLpNorm w 2 ν).toReal * (eLpNorm q 2 ν).toReal := tkS hw hq
    _ ≤ (Real.exp a * Real.sqrt (ν.real A)) *
        (Real.exp (L ^ 2 * t) * (Real.exp (-b) * Real.sqrt (ν.real B))) :=
      mul_le_mul a8M hqb ENNReal.toReal_nonneg
        (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))
    _ = Real.sqrt (ν.real A) * Real.sqrt (ν.real B) * Real.exp (L ^ 2 * t + a - b) := by
      rw [show L ^ 2 * t + a - b = a + (L ^ 2 * t + -b) by ring]
      simp only [Real.exp_add]
      ring
    _ ≤ Real.sqrt (g.e6.real A) * Real.sqrt (g.e6.real B) *
        Real.exp (L ^ 2 * t + a - b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt hνA)
        (Real.sqrt_le_sqrt hνB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Real.exp_nonneg _)
end PoincareMT.aO.Dirichlet
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nRA
    {M : Type u} [Qc M] [T2Space M]
    [Qh lQ M] [Qi (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {gamma : yW (M := M)}
    (D : aok g gamma) :
    ∃ D' : aok g gamma,
      (∀ z : q9, D'.map z = gamma z) ∧ D'.area = D.area := by
  obtain ⟨H, hlift, _⟩ := sGK D.reparameterization
  rcases sGM D.reparameterization H hlift with hpos | hneg
  · exact nRC g D H hpos.1.monotone hpos.2 hlift
  · let N : ℝ ≃ₜ ℝ := (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toHomeomorph
    let H' : ℝ ≃ₜ ℝ := N.trans H
    have hmono : Monotone H' := by
      intro s t hst
      exact hneg.1.antitone (neg_le_neg hst)
    have p8 (t : ℝ) : H' (t + acA) = H' t + acA := by
      change H (-(t + acA)) = H (-t) + acA
      have h := hneg.2 (-t - acA)
      rw [sub_add_cancel] at h
      rw [show -(t + acA) = -t - acA by ring]
      linarith
    have sHv (t : ℝ) :
        (⟨Proofs.lT.lO (H' t), Proofs.lT.amC (H' t)⟩ : q9) =
          (kKd g D).reparameterization.map
            ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩ := by
      have hr : jgI.map
          ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩ =
          ⟨Proofs.lT.lO (-t), Proofs.lT.amC (-t)⟩ :=
        Subtype.ext (sG5 t)
      change (⟨Proofs.lT.lO (H (-t)), Proofs.lT.amC (H (-t))⟩ :
        q9) = D.reparameterization.map (jgI.map _)
      rw [hr]
      exact hlift (-t)
    obtain ⟨D', fq, aeW⟩ :=
      nRC g (kKd g D) H' hmono p8 sHv
    exact ⟨D', fq, aeW.trans (sHg g D)⟩
end PoincareMT
end
section
open Set MeasureTheory Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT
open Proofs.lT
theorem sF1
    {M : Type u} [Qc M]
    [Qh lQ M] [Qi (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (C : ℝ × (M × M) → M)
    (γ₀ γ₁ : yW (M := M))
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : q9,
      Qt (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (s, γ₁ z, γ₀ z))
    {A B H : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (htime : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      g.cV (C (s, qo γ₁ t, qo γ₀ t))
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
          (s, qo γ₁ t, qo γ₀ t) (1, 0, 0)) ≤ A)
    (fO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, ∀ v : Qf (𝓡 3) (qo γ₁ t),
      g.cV (C (s, qo γ₁ t, qo γ₀ t))
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
          (s, qo γ₁ t, qo γ₀ t) (0, v, 0)) ≤
            B * g.cV (qo γ₁ t) v)
    (hlast : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, ∀ v : Qf (𝓡 3) (qo γ₀ t),
      g.cV (C (s, qo γ₁ t, qo γ₀ t))
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
          (s, qo γ₁ t, qo γ₀ t) (0, 0, v)) ≤
            B * g.cV (qo γ₀ t) v)
    (aDT : ∀ r ∈ Icc (0 : ℝ) 1, |deriv ay0 r| ≤ H) :
    (∫ z in (closedBall (0 : aW) (1 / 2 : ℝ))ᶜ ∩ n7,
      abV g (b4u C γ₀ γ₁) z) ≤
        H * A * B * (ayZ g γ₁ + ayZ g γ₀) := by
  let ell := fun t =>
    g.cV (qo γ₁ t) (jV (qo γ₁) t) +
    g.cV (qo γ₀ t) (jV (qo γ₀) t)
  have hi (γ : yW (M := M)) : IntegrableOn (fun t =>
      g.cV (qo γ t) (jV (qo γ) t))
      (Ioo (-Real.pi) Real.pi) volume :=
    ((dxo g γ).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hell : (∫ t in Ioo (-Real.pi) Real.pi, ell t) =
      ayZ g γ₁ + ayZ g γ₀ := by
    rw [show ell = (fun t => g.cV (qo γ₁ t)
      (jV (qo γ₁) t) + g.cV (qo γ₀ t)
      (jV (qo γ₀) t)) from rfl,
      integral_add (hi γ₁) (hi γ₀), jgp, jgp]
  rw [← hell]
  apply sG8 g _ (mul_nonneg (mul_nonneg hH hA) hB) ell
    ((dxo g γ₁).add (dxo g γ₀))
    (fun _ => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  intro r hr t _
  have hr0 : 0 < r := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr.1
  have hχ : 1 - ay0 r ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h0, h1⟩ := d3l r
    exact ⟨sub_nonneg.mpr h1, by linarith⟩
  have hz : r • lO t ≠ 0 := norm_pos_iff.mp (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, amC, mul_one]
    exact hr0)
  let q : q9 := ⟨lO t, amC t⟩
  have hq (γ : yW (M := M)) : qo γ t = γ q := γ.boundary q
  have hc := hC _ hχ q
  rw [← hq γ₁, ← hq γ₀] at hc
  exact sHm g C γ₀ γ₁ hr0 t hA hH
    ((nRr C γ₀ γ₁ hC hz).mdifferentiableAt one_ne_zero)
    (hc.mdifferentiableAt one_ne_zero) (htime _ hχ t) (fO _ hχ t) (hlast _ hχ t)
    (aDT r ⟨hr0.le, hr.2⟩)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
noncomputable section
namespace PoincareMT.q6
local instance {E : Type*} [Qb E] [Qd ℝ E] :
    Qb (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance {E : Type*} [Qb E] [Qd ℝ E] :
    Qd ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance {E : Type*} [Qb E] [Qd ℝ E] :
    Qb (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance {E : Type*} [Qb E] [Qd ℝ E] :
    Qd ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance {E : Type*} [Qb E] [Qd ℝ E] :
    Qb ((E × E) →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance {E : Type*} [Qb E] [Qd ℝ E] :
    Qd ℝ ((E × E) →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance {E : Type*} [Qb E] [Qd ℝ E] :
    Qb ((E × E) →L[ℝ] (E × E) →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance {E : Type*} [Qb E] [Qd ℝ E] :
    Qd ℝ ((E × E) →L[ℝ] (E × E) →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem sSS
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E] :
    Qm {q : ℝ × E | 0 ≤ q.1 ∧ q.1 ^ 2 + ‖q.2‖ ^ 2 = 1} := by
  have hc : IsClosed {q : ℝ × E | 0 ≤ q.1 ∧ q.1 ^ 2 + ‖q.2‖ ^ 2 = 1} :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)) continuous_const)
  apply ((isCompact_Icc : Qm (Icc (0 : ℝ) 1)).prod
    (isCompact_closedBall (0 : E) 1)).of_isClosed_subset hc
  intro q hq
  refine ⟨⟨hq.1, ?_⟩, ?_⟩
  · nlinarith [hq.2, sq_nonneg ‖q.2‖]
  · rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [hq.2, sq_nonneg q.1, norm_nonneg q.2]
theorem nV6
    {E : Type*} [Qb E] [Qd ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) {c kappa t : ℝ} {v : E}
    (hB : kappa * ‖v‖ ^ 2 ≤ B v v) (hunit : t ^ 2 + ‖v‖ ^ 2 = 1) :
    min c kappa ≤ t ^ 2 * c + B v v := by
  calc
    _ = min c kappa * t ^ 2 + min c kappa * ‖v‖ ^ 2 := by
      rw [← mul_add, hunit, mul_one]
    _ ≤ c * t ^ 2 + kappa * ‖v‖ ^ 2 := add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    _ ≤ _ := by linarith
theorem nV7
    {E : Type*} [Qb E] [Qd ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, 0 ≤ B v v)
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (alpha : ℝ) (v : E) :
    bVX B c alpha v =
      t ^ (1 - 2 * alpha) • bVX B (t ^ 2 * c) alpha (t • v) := by
  have hbase : 0 ≤ c + B v v := add_nonneg hc.le (hB v)
  have afR : t ^ 2 * c + B (t • v) (t • v) = t ^ 2 * (c + B v v) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hpow : (t ^ 2) ^ (alpha - 1) = t ^ (2 * (alpha - 1)) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    norm_num
  have aiL : (t ^ 2 * c + B (t • v) (t • v)) ^ (alpha - 1) =
      t ^ (2 * (alpha - 1)) * (c + B v v) ^ (alpha - 1) := by
    rw [afR, Real.mul_rpow (sq_nonneg _) hbase, hpow]
  have htone : t ^ (1 - 2 * alpha) * t ^ (2 * (alpha - 1)) * t = 1 := by
    rw [← Real.rpow_add ht, show 1 - 2 * alpha + 2 * (alpha - 1) = -1 by ring,
      Real.rpow_neg_one, inv_mul_cancel₀ ht.ne']
  ext w
  change 2 * alpha * (c + B v v) ^ (alpha - 1) * B v w =
    t ^ (1 - 2 * alpha) *
      (2 * alpha * (t ^ 2 * c + B (t • v) (t • v)) ^ (alpha - 1) * B (t • v) w)
  rw [aiL]
  simp only [map_smul, smul_apply, smul_eq_mul]
  calc
    _ = (t ^ (1 - 2 * alpha) * t ^ (2 * (alpha - 1)) * t) *
        (2 * alpha * (c + B v v) ^ (alpha - 1) * B v w) := by rw [htone, one_mul]
    _ = _ := by ring
theorem nV8
    {E : Type*} [Qb E] [Qd ℝ E] (v : E) :
    ∃ t : ℝ, 0 < t ∧ t ^ 2 + ‖t • v‖ ^ 2 = 1 ∧ t ≤ 1 := by
  let t := (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹
  have hs : 0 < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have ht : 0 < t := inv_pos.mpr hs
  have hs2 := Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖v‖ ^ 2)
  have heq : t ^ 2 + ‖t • v‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
    dsimp only [t]
    field_simp
    nlinarith
  refine ⟨t, ht, heq, ?_⟩
  nlinarith [sq_nonneg ‖t • v‖]
theorem nV9
    {P E F : Type*} [Qb P] [Qd ℝ P]
    [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qd ℝ F]
    {K : Set P} (hK : Qm K) (A : P × (ℝ × E) → F)
    (hA : ∀ z ∈ K ×ˢ {q : ℝ × E | 0 ≤ q.1 ∧ q.1 ^ 2 + ‖q.2‖ ^ 2 = 1},
      Qj ℝ 1 A z) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ t : ℝ, ∀ v : E,
      0 ≤ t → t ^ 2 + ‖v‖ ^ 2 = 1 → ‖fderiv ℝ A (x, t, v)‖ ≤ C := by
  have hc := hK.prod (sSS (E := E))
  have hd : Qp (fderiv ℝ A)
      (K ×ˢ {q : ℝ × E | 0 ≤ q.1 ∧ q.1 ^ 2 + ‖q.2‖ ^ 2 = 1}) :=
    fun z hz => ((hA z hz).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨C, hC⟩ := hc.bddAbove_image hd.norm
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro x hx t v ht hunit
  exact (hC (mem_image_of_mem _ ⟨hx, ht, hunit⟩)).trans
    ((le_max_left C 0).trans (by linarith))
theorem sST
    {P E F : Type*} [Qb P] [Qd ℝ P]
    [Qb E] [Qd ℝ E]
    [Qb F] [Qd ℝ F]
    (A : P × (ℝ × E) → F) (x : P) (v : E) {t C : ℝ} (ht : 0 < t)
    (degree : ℝ) (hA : Qr ℝ A (x, t, t • v))
    (hC : ‖fderiv ℝ A (x, t, t • v)‖ ≤ C) :
    Qr ℝ (fun w => t ^ degree • A (x, t, t • w)) v ∧
      ‖fderiv ℝ (fun w => t ^ degree • A (x, t, t • w)) v‖ ≤
        C * t ^ (degree + 1) := by
  let L : E →L[ℝ] P × (ℝ × E) :=
    (0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] ℝ).prod (t • ContinuousLinearMap.id ℝ E))
  have hL : ‖L‖ ≤ t := by
    apply L.opNorm_le_bound ht.le
    intro w
    simpa [L, Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
      mul_nonneg ht.le (norm_nonneg w)
  have harg : HasFDerivAt (fun w : E => (x, t, t • w)) L v :=
    (hasFDerivAt_const x v).prodMk
      ((hasFDerivAt_const t v).prodMk ((hasFDerivAt_id v).const_smul t))
  have hd := (hA.hasFDerivAt.comp v harg).const_smul (t ^ degree)
  change HasFDerivAt (fun w => t ^ degree • A (x, t, t • w))
    (t ^ degree • (fderiv ℝ A (x, t, t • v)).comp L) v at hd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  have hpow := Real.rpow_pos_of_pos ht degree
  calc
    _ = t ^ degree * ‖(fderiv ℝ A (x, t, t • v)).comp L‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpow]
    _ ≤ t ^ degree * (‖fderiv ℝ A (x, t, t • v)‖ * ‖L‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hpow.le
    _ ≤ t ^ degree * (C * t) := mul_le_mul_of_nonneg_left
      (mul_le_mul hC hL (norm_nonneg L) ((norm_nonneg _).trans hC)) hpow.le
    _ = C * t ^ (degree + 1) := by rw [Real.rpow_add ht, Real.rpow_one]; ring
theorem sSU
    {P E F : Type*} [Qb P] [Qd ℝ P]
    [Qb E] [Qd ℝ E]
    [Qb F] [Qd ℝ F]
    {K : Set P} (hK : Convex ℝ K) (A : P × (ℝ × E) → F)
    (v : E) {t C : ℝ} (ht : 0 < t) (degree : ℝ)
    (hA : ∀ x ∈ K, Qr ℝ A (x, t, v))
    (hC : ∀ x ∈ K, ‖fderiv ℝ A (x, t, v)‖ ≤ C)
    {x y : P} (hx : x ∈ K) (hy : y ∈ K) :
    ‖t ^ degree • A (y, t, v) - t ^ degree • A (x, t, v)‖ ≤
      C * t ^ degree * ‖y - x‖ := by
  let L : P →L[ℝ] P × (ℝ × E) := (ContinuousLinearMap.id ℝ P).prod 0
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound (by norm_num)
    intro w
    simp [L, Prod.norm_def]
  have hd (z : P) (hz : z ∈ K) : HasFDerivAt (fun w => A (w, t, v))
      ((fderiv ℝ A (z, t, v)).comp L) z := by
    have harg : HasFDerivAt (fun w : P => (w, t, v)) L z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const (t, v) z)
    exact (hA z hz).hasFDerivAt.comp z harg
  have hb (z : P) (hz : z ∈ K) : ‖fderiv ℝ (fun w => A (w, t, v)) z‖ ≤ C := by
    rw [(hd z hz).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left hL (norm_nonneg _)).trans (by simpa using hC z hz))
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hd z hz).differentiableAt) hb hK hx hy
  rw [← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht degree)]
  exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.le degree)).trans_eq (by ring)
theorem nWa
    {P E : Type*} [Qb P] [Qd ℝ P]
    [Qb E] [Qd ℝ E]
    (B : P → E →L[ℝ] E →L[ℝ] ℝ) (c : P → ℝ) (alpha : ℝ)
    {x : P} {t : ℝ} {v : E} (hB : Qj ℝ 1 B x)
    (hc : Qj ℝ 1 c x) (hpos : 0 < t ^ 2 * c x + B x v v) :
    Qj ℝ 1
      (fun z : P × (ℝ × E) => bVX (B z.1) (z.2.1 ^ 2 * c z.1) alpha z.2.2)
      (x, t, v) := by
  have d7 : Qj ℝ 1 (fun z : P × (ℝ × E) => B z.1) (x, t, v) :=
    hB.comp _ contDiffAt_fst
  have hconstant : Qj ℝ 1 (fun z : P × (ℝ × E) => c z.1) (x, t, v) :=
    hc.comp _ contDiffAt_fst
  have hbase : Qj ℝ 1
      (fun z : P × (ℝ × E) => z.2.1 ^ 2 * c z.1 + B z.1 z.2.2 z.2.2)
      (x, t, v) := by fun_prop
  have aiL := hbase.rpow_const_of_ne (p := alpha - 1) hpos.ne'
  exact (contDiffAt_const.mul aiL).smul (d7.clm_apply (by fun_prop))
theorem nWb
    {P E F : Type*} [Qb P] [Qd ℝ P]
    [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qd ℝ F]
    {K : Set P} (hK : Qm K) (hconv : Convex ℝ K)
    (A : P → E → F) (N : P × (ℝ × E) → F) (degree : ℝ)
    (hN : ∀ z ∈ K ×ˢ {q : ℝ × E | 0 ≤ q.1 ∧ q.1 ^ 2 + ‖q.2‖ ^ 2 = 1},
      Qj ℝ 1 N z)
    (jg : ∀ x ∈ K, ∀ t : ℝ, 0 < t → ∀ v : E,
      A x v = t ^ degree • N (x, t, t • v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E, ∃ t : ℝ, 0 < t ∧ t ^ 2 + ‖t • v‖ ^ 2 = 1 ∧
      (∀ x ∈ K, Qr ℝ (A x) v ∧
        ‖fderiv ℝ (A x) v‖ ≤ C * t ^ (degree + 1)) ∧
      ∀ x ∈ K, ∀ y ∈ K,
        ‖A y v - A x v‖ ≤ C * t ^ degree * ‖y - x‖ := by
  obtain ⟨C, hC, hbound⟩ := nV9 hK N hN
  refine ⟨C, hC, fun v => ?_⟩
  obtain ⟨t, ht, hunit, _⟩ := nV8 v
  refine ⟨t, ht, hunit, ?_, ?_⟩
  · intro x hx
    have heq : A x = fun w => t ^ degree • N (x, t, t • w) :=
      funext (jg x hx t ht)
    rw [heq]
    exact sST N x v ht degree
      ((hN (x, t, t • v) ⟨hx, ht.le, hunit⟩).differentiableAt (by norm_num))
      (hbound x hx t (t • v) ht.le hunit)
  · intro x hx y hy
    rw [jg x hx t ht v, jg y hy t ht v]
    exact sSU hconv N (t • v) ht degree
      (fun z hz => (hN (z, t, t • v) ⟨hz, ht.le, hunit⟩).differentiableAt (by norm_num))
      (fun z hz => hbound z hz t (t • v) ht.le hunit) hx hy
theorem sSV
    {P E : Type*} [Qb P] [Qd ℝ P]
    [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {K : Set P} (hK : Qm K) (hconv : Convex ℝ K)
    (B : P → E →L[ℝ] E →L[ℝ] ℝ) (c a : P → ℝ) (alpha : ℝ)
    {kappa : ℝ} (hk : 0 < kappa)
    (hB : ∀ x ∈ K, Qj ℝ 1 B x)
    (hc : ∀ x ∈ K, Qj ℝ 1 c x)
    (ha : ∀ x ∈ K, Qj ℝ 1 a x)
    (mo : ∀ x ∈ K, kappa ≤ c x ∧ ∀ v, kappa * ‖v‖ ^ 2 ≤ B x v v) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E, ∃ t : ℝ, 0 < t ∧ t ^ 2 + ‖t • v‖ ^ 2 = 1 ∧
      (∀ x ∈ K, Qr ℝ (fun w => a x • bVX (B x) (c x) alpha w) v ∧
        ‖fderiv ℝ (fun w => a x • bVX (B x) (c x) alpha w) v‖ ≤
          C * t ^ (1 - 2 * alpha + 1)) ∧
      ∀ x ∈ K, ∀ y ∈ K,
        ‖a y • bVX (B y) (c y) alpha v -
          a x • bVX (B x) (c x) alpha v‖ ≤
            C * t ^ (1 - 2 * alpha) * ‖y - x‖ := by
  let N (z : P × (ℝ × E)) :=
    a z.1 • bVX (B z.1) (z.2.1 ^ 2 * c z.1) alpha z.2.2
  apply nWb hK hconv _ N (1 - 2 * alpha)
  · rintro ⟨x, t, v⟩ ⟨hx, _, hunit⟩
    have hcx := (mo x hx).1
    have hpos : 0 < t ^ 2 * c x + B x v v :=
      (lt_min (hk.trans_le hcx) hk).trans_le
        (nV6 (B x) ((mo x hx).2 v) hunit)
    exact ((ha x hx).comp _ contDiffAt_fst).smul
      (nWa B c alpha (hB x hx) (hc x hx) hpos)
  · intro x hx t ht v
    have hnonneg (w : E) : 0 ≤ B x w w :=
      (mul_nonneg hk.le (sq_nonneg _)).trans ((mo x hx).2 w)
    rw [nV7 (B x) hnonneg
      (hk.trans_le (mo x hx).1) ht alpha v]
    simp only [N, smul_smul, mul_comm]
def dM5 {E F : Type*} [Qb E] [Qd ℝ E]
    [Qb F] [Qd ℝ F]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (D : E →L[ℝ] E →L[ℝ] F) (c alpha : ℝ) (v : E) : F :=
  (-alpha * (c + B v v) ^ (alpha - 1)) • D v v
theorem sSW
    {E F : Type*} [Qb E] [Qd ℝ E]
    [Qb F] [Qd ℝ F]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (D : E →L[ℝ] E →L[ℝ] F)
    (hB : ∀ v, 0 ≤ B v v) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (alpha : ℝ) (v : E) :
    dM5 B D c alpha v =
      t ^ (-2 * alpha) • dM5 B D (t ^ 2 * c) alpha (t • v) := by
  have hbase : 0 ≤ c + B v v := add_nonneg hc.le (hB v)
  have afR : t ^ 2 * c + B (t • v) (t • v) = t ^ 2 * (c + B v v) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hpow : (t ^ 2) ^ (alpha - 1) = t ^ (2 * (alpha - 1)) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    norm_num
  have aiL : (t ^ 2 * c + B (t • v) (t • v)) ^ (alpha - 1) =
      t ^ (2 * (alpha - 1)) * (c + B v v) ^ (alpha - 1) := by
    rw [afR, Real.mul_rpow (sq_nonneg _) hbase, hpow]
  have htone : t ^ (-2 * alpha) * t ^ (2 * (alpha - 1)) * t ^ 2 = 1 := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht, ← Real.rpow_add ht]
    convert Real.rpow_zero t using 1
    congr 1
    ring
  unfold dM5
  rw [aiL]
  simp only [map_smul, smul_apply, smul_smul]
  congr 1
  calc
    _ = (t ^ (-2 * alpha) * t ^ (2 * (alpha - 1)) * t ^ 2) *
        (-alpha * (c + B v v) ^ (alpha - 1)) := by rw [htone, one_mul]
    _ = _ := by ring
theorem sSX
    {P E F : Type*} [Qb P] [Qd ℝ P]
    [Qb E] [Qd ℝ E]
    [Qb F] [Qd ℝ F]
    (B : P → E →L[ℝ] E →L[ℝ] ℝ) (D : P → E →L[ℝ] E →L[ℝ] F)
    (c : P → ℝ) (alpha : ℝ) {x : P} {t : ℝ} {v : E}
    (hB : Qj ℝ 1 B x) (hD : Qj ℝ 1 D x)
    (hc : Qj ℝ 1 c x) (hpos : 0 < t ^ 2 * c x + B x v v) :
    Qj ℝ 1 (fun z : P × (ℝ × E) =>
      dM5 (B z.1) (D z.1) (z.2.1 ^ 2 * c z.1) alpha z.2.2) (x, t, v) := by
  have d7 : Qj ℝ 1 (fun z : P × (ℝ × E) => B z.1) (x, t, v) :=
    hB.comp _ contDiffAt_fst
  have hsource : Qj ℝ 1 (fun z : P × (ℝ × E) => D z.1) (x, t, v) :=
    hD.comp _ contDiffAt_fst
  have hconstant : Qj ℝ 1 (fun z : P × (ℝ × E) => c z.1) (x, t, v) :=
    hc.comp _ contDiffAt_fst
  have hbase : Qj ℝ 1
      (fun z : P × (ℝ × E) => z.2.1 ^ 2 * c z.1 + B z.1 z.2.2 z.2.2)
      (x, t, v) := by fun_prop
  have aiL := hbase.rpow_const_of_ne (p := alpha - 1) hpos.ne'
  exact (contDiffAt_const.mul aiL).smul
    ((hsource.clm_apply (by fun_prop)).clm_apply (by fun_prop))
theorem sSY
    {P E F : Type*} [Qb P] [Qd ℝ P]
    [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qd ℝ F]
    {K : Set P} (hK : Qm K) (hconv : Convex ℝ K)
    (B : P → E →L[ℝ] E →L[ℝ] ℝ) (D : P → E →L[ℝ] E →L[ℝ] F)
    (c a : P → ℝ) (alpha : ℝ) {kappa : ℝ} (hk : 0 < kappa)
    (hB : ∀ x ∈ K, Qj ℝ 1 B x)
    (hD : ∀ x ∈ K, Qj ℝ 1 D x)
    (hc : ∀ x ∈ K, Qj ℝ 1 c x)
    (ha : ∀ x ∈ K, Qj ℝ 1 a x)
    (mo : ∀ x ∈ K, kappa ≤ c x ∧ ∀ v, kappa * ‖v‖ ^ 2 ≤ B x v v) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E, ∃ t : ℝ, 0 < t ∧ t ^ 2 + ‖t • v‖ ^ 2 = 1 ∧
      (∀ x ∈ K,
        Qr ℝ (fun w => a x • dM5 (B x) (D x) (c x) alpha w) v ∧
        ‖fderiv ℝ (fun w => a x • dM5 (B x) (D x) (c x) alpha w) v‖ ≤
          C * t ^ (-2 * alpha + 1)) ∧
      ∀ x ∈ K, ∀ y ∈ K,
        ‖a y • dM5 (B y) (D y) (c y) alpha v -
          a x • dM5 (B x) (D x) (c x) alpha v‖ ≤
            C * t ^ (-2 * alpha) * ‖y - x‖ := by
  let N (z : P × (ℝ × E)) :=
    a z.1 • dM5 (B z.1) (D z.1) (z.2.1 ^ 2 * c z.1) alpha z.2.2
  apply nWb hK hconv _ N (-2 * alpha)
  · rintro ⟨x, t, v⟩ ⟨hx, _, hunit⟩
    have hpos : 0 < t ^ 2 * c x + B x v v :=
      (lt_min (hk.trans_le (mo x hx).1) hk).trans_le
        (nV6 (B x) ((mo x hx).2 v) hunit)
    exact ((ha x hx).comp _ contDiffAt_fst).smul
      (sSX B D c alpha
        (hB x hx) (hD x hx) (hc x hx) hpos)
  · intro x hx t ht v
    have hnonneg (w : E) : 0 ≤ B x w w :=
      (mul_nonneg hk.le (sq_nonneg _)).trans ((mo x hx).2 w)
    rw [sSW (B x) (D x) hnonneg
      (hk.trans_le (mo x hx).1) ht alpha v]
    simp only [N, smul_smul, mul_comm]
theorem jiy
    {E : Type*} [Qb E] [Qd ℝ E]
    {v : E} {t : ℝ} (ht : 0 < t) (hunit : t ^ 2 + ‖t • v‖ ^ 2 = 1) (degree : ℝ) :
    t ^ degree = (1 + ‖v‖ ^ 2) ^ (-degree / 2) := by
  have hbase : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have heq : t ^ 2 * (1 + ‖v‖ ^ 2) = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow] at hunit
    nlinarith [hunit]
  have ht2 : t ^ 2 = (1 + ‖v‖ ^ 2)⁻¹ := by
    apply (mul_left_injective₀ hbase.ne')
    simpa only [mul_inv_cancel₀ hbase.ne', mul_comm] using heq
  calc
    _ = (t ^ 2) ^ (degree / 2) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
      congr 1
      ring
    _ = _ := by
      rw [ht2, Real.inv_rpow hbase.le, ← Real.rpow_neg hbase.le]
      congr 1
      ring
theorem sSZ
    {E : Type*} [Qb E] [Qd ℝ E]
    {q r z : E} (hz : z ∈ segment ℝ q r) {p : ℝ} (hp : 0 ≤ p) :
    (1 + ‖z‖ ^ 2) ^ p ≤ (1 + ‖q‖ ^ 2) ^ p + (1 + ‖r‖ ^ 2) ^ p := by
  have hn : ‖z‖ ≤ max ‖q‖ ‖r‖ := mem_closedBall_zero_iff.mp
    ((convex_closedBall (0 : E) (max ‖q‖ ‖r‖)).segment_subset
      (mem_closedBall_zero_iff.mpr (le_max_left _ _))
      (mem_closedBall_zero_iff.mpr (le_max_right _ _)) hz)
  rcases le_total ‖q‖ ‖r‖ with hqr | hrq
  · rw [max_eq_right hqr] at hn
    exact (Real.rpow_le_rpow (by positivity)
      (by nlinarith [norm_nonneg z]) hp).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _))
  · rw [max_eq_left hrq] at hn
    exact (Real.rpow_le_rpow (by positivity)
      (by nlinarith [norm_nonneg z]) hp).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _))
theorem nWc
    {E F : Type*} [Qb E] [Qd ℝ E]
    [Qb F] [Qd ℝ F]
    (A : E → F) (hA : Differentiable ℝ A) {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hbound : ∀ z, ‖fderiv ℝ A z‖ ≤ C * (1 + ‖z‖ ^ 2) ^ p) (q r : E) :
    ‖A q - A r‖ ≤ C * ((1 + ‖q‖ ^ 2) ^ p + (1 + ‖r‖ ^ 2) ^ p) * ‖q - r‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hA z) _ (convex_segment r q)
    (left_mem_segment ℝ r q) (right_mem_segment ℝ r q)
  intro z hz
  apply (hbound z).trans
  apply mul_le_mul_of_nonneg_left _ hC
  simpa only [add_comm] using sSZ hz hp
theorem sS3
    {E : Type*} [Qb E] [Qd ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) {c alpha kappa : ℝ}
    (hk : 0 < kappa) (hc : kappa ≤ c) (ha : 1 ≤ alpha)
    (hB : ∀ v, kappa * ‖v‖ ^ 2 ≤ B v v)
    (hsymm : ∀ v w, B v w = B w v) (q r : E) :
    (alpha * kappa * kappa ^ (alpha - 1)) *
      ((1 + ‖q‖ ^ 2) ^ (alpha - 1) + (1 + ‖r‖ ^ 2) ^ (alpha - 1)) *
      ‖q - r‖ ^ 2 ≤ (bVX B c alpha q - bVX B c alpha r) (q - r) := by
  have hnonneg (v : E) : 0 ≤ B v v :=
    (mul_nonneg hk.le (sq_nonneg _)).trans (hB v)
  have aiL (v : E) : kappa ^ (alpha - 1) * (1 + ‖v‖ ^ 2) ^ (alpha - 1) ≤
      (c + B v v) ^ (alpha - 1) := by
    rw [← Real.mul_rpow hk.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [hB v]) (by linarith)
  have hw := add_le_add (aiL q) (aiL r)
  calc
    _ = (alpha * (kappa ^ (alpha - 1) * (1 + ‖q‖ ^ 2) ^ (alpha - 1) +
        kappa ^ (alpha - 1) * (1 + ‖r‖ ^ 2) ^ (alpha - 1))) *
        (kappa * ‖q - r‖ ^ 2) := by ring
    _ ≤ (alpha * ((c + B q q) ^ (alpha - 1) + (c + B r r) ^ (alpha - 1))) *
        B (q - r) (q - r) := mul_le_mul
          (mul_le_mul_of_nonneg_left hw (by linarith)) (hB _) (by positivity)
          (mul_nonneg (by linarith) (add_nonneg
            (Real.rpow_nonneg (add_nonneg (hk.le.trans hc) (hnonneg q)) _)
            (Real.rpow_nonneg (add_nonneg (hk.le.trans hc) (hnonneg r)) _)))
    _ ≤ _ := sS4 B hnonneg hsymm (hk.le.trans hc) ha q r
theorem sS5
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (alpha : ℝ) (q r : E) :
    let W := (1 + ‖q‖ ^ 2) ^ (alpha - 1) + (1 + ‖r‖ ^ 2) ^ (alpha - 1)
    let H := (1 + ‖q‖ ^ 2) ^ alpha + (1 + ‖r‖ ^ 2) ^ alpha
    ((1 + ‖q‖ ^ 2) ^ (alpha - 1 / 2) + (1 + ‖r‖ ^ 2) ^ (alpha - 1 / 2)) ^ 2 ≤
        2 * W * H ∧
      ((1 + ‖r‖ ^ 2) ^ (alpha - 1 / 2)) ^ 2 ≤ W * H := by
  have aoK (t : ℝ) (ht : 0 < t) :
      (t ^ (alpha - 1 / 2)) ^ 2 = t ^ (alpha - 1) * t ^ alpha := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1
    ring
  have hq := aoK (1 + ‖q‖ ^ 2) (by positivity)
  have hr := aoK (1 + ‖r‖ ^ 2) (by positivity)
  have hqw : 0 ≤ (1 + ‖q‖ ^ 2) ^ (alpha - 1) := Real.rpow_nonneg (by positivity) _
  have hrw : 0 ≤ (1 + ‖r‖ ^ 2) ^ (alpha - 1) := Real.rpow_nonneg (by positivity) _
  have hqh : 0 ≤ (1 + ‖q‖ ^ 2) ^ alpha := Real.rpow_nonneg (by positivity) _
  have hrh : 0 ≤ (1 + ‖r‖ ^ 2) ^ alpha := Real.rpow_nonneg (by positivity) _
  dsimp only
  constructor
  · nlinarith [sq_nonneg ((1 + ‖q‖ ^ 2) ^ (alpha - 1 / 2) -
      (1 + ‖r‖ ^ 2) ^ (alpha - 1 / 2)), mul_nonneg hqw hrh, mul_nonneg hrw hqh]
  · rw [hr]
    exact mul_le_mul (le_add_of_nonneg_left hqw) (le_add_of_nonneg_left hqh) hrh
      (add_nonneg hqw hrw)
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Uniformity
open scoped Manifold ContDiff Topology Bundle BoundedContinuousFunction ENNReal
noncomputable section
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
namespace q6
def aWe {E : Type*} [Qb E] [Qd ℝ E]
    (u : aW → E) (z : aW) : E × E :=
  (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ 0),
    fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
theorem nVT {E : Type*} [Qb E] [Qd ℝ E]
    {rho : aW → ℝ} {u v : aW → E} {z : aW}
    (jD : Qr ℝ rho z) (hu : Qr ℝ u z)
    (hv : Qr ℝ v z) :
    aWe (fun y => (1 - rho y) • u y + rho y • v y) z =
      (1 - rho z) • aWe u z + rho z • aWe v z +
        (fderiv ℝ rho z (EuclideanSpace.basisFun (Fin 2) ℝ 0) • (v z - u z),
          fderiv ℝ rho z (EuclideanSpace.basisFun (Fin 2) ℝ 1) • (v z - u z)) := by
  have hd := ((jD.hasFDerivAt.const_sub 1).smul hu.hasFDerivAt).add
    (jD.hasFDerivAt.smul hv.hasFDerivAt)
  have hderiv : fderiv ℝ (fun y => (1 - rho y) • u y + rho y • v y) z =
      (1 - rho z) • fderiv ℝ u z + (-fderiv ℝ rho z).smulRight (u z) +
        (rho z • fderiv ℝ v z + (fderiv ℝ rho z).smulRight (v z)) := hd.fderiv
  unfold aWe
  rw [hderiv]
  ext <;> simp only [add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    neg_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  all_goals module
theorem d3D (p : aZ) :
    (chartAt aW p).target = univ := by
  let : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
  change (stereographic' 2 (-p)).target = univ
  simp
theorem aTh (p : aZ) :
    Qq (𝓡 2) (𝓡 2) ∞ (chartAt aW p).symm :=
  contMDiffOn_univ.mp (d3D p ▸ contMDiffOn_chart_symm (I := 𝓡 2))
theorem nVU (p : aZ) (z v w : aW) :
    auC.inner ((chartAt aW p).symm z)
      (mfderiv (𝓡 2) (𝓡 2) (chartAt aW p).symm z v)
      (mfderiv (𝓡 2) (𝓡 2) (chartAt aW p).symm z w) =
        (16 / (‖z‖ ^ 2 + 4) ^ 2) * inner ℝ v w :=
  M36.gmu p z v w
theorem nVV (p : aZ) (z : aW) :
    auC.zR (chartAt aW p).symm z =
      16 / (‖z‖ ^ 2 + 4) ^ 2 := by
  unfold RiemannianMetric.zR
  have acN : (Matrix.of (fun i j : Fin 2 =>
      auC.inner ((chartAt aW p).symm z)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt aW p).symm z
          (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (mfderiv (𝓡 2) (𝓡 2) (chartAt aW p).symm z
          (EuclideanSpace.basisFun (Fin 2) ℝ j)))) =
      Matrix.diagonal (fun _ : Fin 2 => 16 / (‖z‖ ^ 2 + 4) ^ 2) := by
    ext i j
    simp only [Matrix.of_apply, nVU, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;>
      simp [EuclideanSpace.basisFun, EuclideanSpace.inner_single_left]
  rw [acN, Matrix.det_diagonal, Fin.prod_univ_two, Real.sqrt_mul_self (by positivity)]
theorem kLk (p : aZ)
    (phi : aZ → ℝ) (jw : Ql phi) :
    (∫ x, phi x ∂auC.e6) =
      ∫ z : aW, phi ((chartAt aW p).symm z) *
        (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
  have hs : (chartAt aW p).source = {-p}ᶜ := by
    let : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
    change (stereographic' 2 (-p)).source = {-p}ᶜ
    simp
  have aag : auC.e6 ((chartAt aW p).source)ᶜ = 0 := by
    rw [hs, compl_compl]
    exact kMV _
  have hi := auC.dki
    (chartAt aW p).symm contMDiffOn_chart_symm contMDiffOn_chart jw.continuousOn
  have hae : ∀ᵐ x ∂auC.e6, x ∈ (chartAt aW p).source := by
    rw [ae_iff]
    exact aag
  change (∫ x in (chartAt aW p).source, phi x
      ∂auC.e6) =
    ∫ z in (chartAt aW p).target, phi ((chartAt aW p).symm z) *
      auC.zR (chartAt aW p).symm z at hi
  rw [← integral_eq_setIntegral hae phi, d3D,
    setIntegral_univ] at hi
  simpa only [nVV] using hi
theorem kLj (p : aZ)
    (phi : aZ → ℝ) (jw : Ql phi) :
    Integrable (fun z : aW => phi ((chartAt aW p).symm z) *
      (16 / (‖z‖ ^ 2 + 4) ^ 2)) := by
  obtain ⟨C, hC⟩ := (isCompact_range jw).isBounded.exists_norm_le
  have xg : Ql (fun z : aW => 16 / (‖z‖ ^ 2 + 4) ^ 2) :=
    continuous_const.div₀ (((continuous_norm.pow 2).add continuous_const).pow 2)
      (fun _ => by positivity)
  apply (kK3.const_mul C).mono'
    ((jw.comp (aTh p).continuous).mul xg).aestronglyMeasurable
  filter_upwards [] with z
  change ‖phi ((chartAt aW p).symm z) * (16 / (‖z‖ ^ 2 + 4) ^ 2)‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ 16 / (‖z‖ ^ 2 + 4) ^ 2 by positivity)]
  exact mul_le_mul_of_nonneg_right (hC _ (mem_range_self _)) (by positivity)
theorem enC
    (g : RiemannianMetric n M) (f : aZ → M)
    (hf : Qq (𝓡 2) (𝓡 n) 1 f) (p : aZ) (z : aW) :
    agl g (f ∘ (chartAt aW p).symm) z =
      aPv g f ((chartAt aW p).symm z) *
        (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 2) : aZ → Type) :=
    ⟨auC.toRiemannianMetric⟩
  let q := (chartAt aW p).symm z
  let w := fun i : Fin 2 => mfderiv (𝓡 2) (𝓡 2) (chartAt aW p).symm z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let B := (aGB (n := 2) g f q).toBilinForm
  let : FiniteDimensional ℝ (Qf (𝓡 2) q) := by
    unfold TangentSpace
    infer_instance
  have hw (i j : Fin 2) : inner ℝ (w i) (w j) =
      (16 / (‖z‖ ^ 2 + 4) ^ 2) * (if i = j then 1 else 0) := by
    change auC.inner q (w i) (w j) = _
    rw [nVU, (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_ite]
  have htrace := e9Y B
    (auC.orthonormalBasis q) w
    (by change 2 = Module.finrank ℝ aW; simp) (by positivity) hw
  have hleft : agl g (f ∘ (chartAt aW p).symm) z =
      (1 / 2 : ℝ) * ∑ i, B (w i) (w i) := by
    unfold agl
    rw [Matrix.trace_fin_two]
    unfold xZ
    rw [mfderiv_comp z (hf.mdifferentiable (by simp) _)
      ((aTh p).mdifferentiable (by simp) _)]
    simp only [B, ContinuousLinearMap.toBilinForm_apply, bEG,
      w, q, Fin.sum_univ_two]
    rfl
  rw [hleft, htrace]
  simp only [B, ContinuousLinearMap.toBilinForm_apply, bEG,
    aPv, q]
  ring
def bu4
    (g : RiemannianMetric n M) (alpha : ℝ) (p : aZ)
    (f : aZ → M) (z : aW) : ℝ :=
  (1 + 2 * agl g (f ∘ (chartAt aW p).symm) z /
    (16 / (‖z‖ ^ 2 + 4) ^ 2)) ^ alpha * (16 / (‖z‖ ^ 2 + 4) ^ 2)
theorem sSt
    (g : RiemannianMetric n M) (alpha : ℝ) (p : aZ) (b : M)
    (f : aZ → M) (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f) (z : aW)
    (hz : f ((chartAt aW p).symm z) ∈ (extChartAt (𝓡 n) b).source) :
    let c := extChartAt (𝓡 n) b
    let u := c ∘ f ∘ (chartAt aW p).symm
    bu4 g alpha p f z =
      (1 + (∑ i : Fin 2, g.c7 c.symm (u z)
        (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i))) /
          (16 / (‖z‖ ^ 2 + 4) ^ 2)) ^ alpha * (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
  dsimp only
  rw [bu4, enP g b
    ((hf.comp (aTh p)).mdifferentiable (by simp) z) hz]
  simp only [Function.comp_apply]
  congr 2
  ring
theorem kMW
    (g : RiemannianMetric n M) (alpha : ℝ) (p : aZ) (b : M)
    (f : aZ → M) (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f) (z : aW)
    (hz : f ((chartAt aW p).symm z) ∈ (extChartAt (𝓡 n) b).source) :
    let u := (extChartAt (𝓡 n) b) ∘ f ∘ (chartAt aW p).symm
    let B := bu3 (g.c7 (extChartAt (𝓡 n) b).symm (u z))
    let lambda := 16 / (‖z‖ ^ 2 + 4) ^ 2
    bu4 g alpha p f z =
      lambda ^ (1 - alpha) * a8K B lambda alpha (aWe u z) := by
  let u := (extChartAt (𝓡 n) b) ∘ f ∘ (chartAt aW p).symm
  let B := bu3 (g.c7 (extChartAt (𝓡 n) b).symm (u z))
  let q := B (aWe u z) (aWe u z)
  let lambda : ℝ := 16 / (‖z‖ ^ 2 + 4) ^ 2
  have hl : 0 < lambda := by dsimp only [lambda]; positivity
  have hq : 0 ≤ q := by
    have h := ckr g (f ∘ (chartAt aW p).symm) z
    rw [enP g b
      ((hf.comp (aTh p)).mdifferentiable (by simp) z) hz] at h
    simp only [Fin.sum_univ_two, Function.comp_apply] at h
    change 0 ≤ (1 / 2 : ℝ) * q at h
    linarith
  rw [sSt g alpha p b f hf z hz]
  simp only [Fin.sum_univ_two]
  change (1 + q / lambda) ^ alpha * lambda = lambda ^ (1 - alpha) * (lambda + q) ^ alpha
  rw [one_add_div hl.ne', Real.div_rpow (add_nonneg hl.le hq) hl.le,
    Real.rpow_sub hl, Real.rpow_one]
  ring
theorem gnn
    (g : RiemannianMetric n M) {alpha : ℝ} (ha : 0 ≤ alpha) (p : aZ)
    (f : aZ → M) (hf : Qq (𝓡 2) (𝓡 n) ∞ f) :
    Integrable (bu4 g alpha p f) ∧
      aMi g alpha f = ∫ z, bu4 g alpha p f z := by
  let P : aZ → ℝ := fun q => (1 + 2 * aPv g f q) ^ alpha
  have hP : Ql P := (Real.continuous_rpow_const ha).comp
    (continuous_const.add (continuous_const.mul
      (e9X g f hf).continuous))
  have heq : bu4 g alpha p f =
      fun z => P ((chartAt aW p).symm z) * (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
    funext z
    dsimp only [bu4, P]
    rw [enC g f (hf.of_le (by simp)) p z]
    congr 2
    field_simp
  rw [heq]
  exact ⟨kLj p P hP, kLk p P hP⟩
theorem nVW
    [CompactSpace M] {F : Type*} [Qb F] [InnerProductSpace ℝ F]
    (g : RiemannianMetric n M) (e : M → F)
    (he : Qq (𝓡 n) 𝓘(ℝ, F) ∞ e) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ alpha : ℝ, 1 ≤ alpha →
      ∀ (f : aZ → M), Qq (𝓡 2) (𝓡 n) ∞ f → ∀ p : aZ,
        MemLp (fun z => fderiv ℝ (e ∘ f ∘ (chartAt aW p).symm) z)
          (ENNReal.ofReal (2 * alpha)) volume ∧
        (eLpNorm (fun z => fderiv ℝ (e ∘ f ∘ (chartAt aW p).symm) z)
          (ENNReal.ofReal (2 * alpha)) volume).toReal ≤
            (B ^ alpha * aMi g alpha f) ^ (2 * alpha)⁻¹ ∧
        (∫ z, ‖fderiv ℝ (e ∘ f ∘ (chartAt aW p).symm) z‖ ^ (2 * alpha)) ≤
          B ^ alpha * aMi g alpha f := by
  obtain ⟨B, hB, hb⟩ := gmM g e (he.of_le (by simp))
  refine ⟨4 * B, by positivity, fun alpha ha f hf p => ?_⟩
  let u := e ∘ f ∘ (chartAt aW p).symm
  let P : aZ → ℝ := fun q => (1 + 2 * aPv g f q) ^ alpha
  let Q : aW → ℝ := fun z => P ((chartAt aW p).symm z) *
    (16 / (‖z‖ ^ 2 + 4) ^ 2)
  have ha0 : 0 ≤ alpha := by linarith
  have hap : 0 < 2 * alpha := by linarith
  have hu : Qv ℝ ∞ u :=
    contMDiff_iff_contDiff.mp (he.comp (hf.comp (aTh p)))
  have hdc := hu.continuous_fderiv (by simp)
  have hP : Ql P := (Real.continuous_rpow_const ha0).comp
    (continuous_const.add (continuous_const.mul
      (e9X g f hf).continuous))
  have hQ : Integrable Q := kLj p P hP
  have hpoint (z : aW) : ‖fderiv ℝ u z‖ ^ (2 * alpha) ≤ (4 * B) ^ alpha * Q z := by
    have hcomp := (hf.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).comp
      ((aTh p).of_le (by simp))
    have h0 := hb (f ∘ (chartAt aW p).symm) hcomp z 0
    have h1 := hb (f ∘ (chartAt aW p).symm) hcomp z 1
    have aek : ‖fderiv ℝ u z‖ ^ 2 ≤
        (4 * B) * (aPv g f ((chartAt aW p).symm z) *
          (16 / (‖z‖ ^ 2 + 4) ^ 2)) := by
      rw [← enC g f (hf.of_le (by simp)) p z]
      have h := jhx (fderiv ℝ u z)
      linarith
    have xg : 16 / (‖z‖ ^ 2 + 4) ^ 2 ≤ (1 : ℝ) := by
      apply (div_le_one (by positivity)).mpr
      nlinarith [sq_nonneg ‖z‖]
    have hr := sR0 (norm_nonneg _) (by positivity) (by positivity)
      xg (e96 g f _) ha aek
    simpa only [Q, P, mul_assoc] using hr
  have hint : Integrable (fun z => ‖fderiv ℝ u z‖ ^ (2 * alpha)) :=
    (hQ.const_mul ((4 * B) ^ alpha)).mono'
      ((Real.continuous_rpow_const hap.le).comp hdc.norm).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hpoint z)
  have hp : MemLp (fun z => fderiv ℝ u z) (ENNReal.ofReal (2 * alpha)) volume := by
    apply (integrable_norm_rpow_iff hdc.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hap).ne' ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hap.le] using hint
  have hi : (∫ z, ‖fderiv ℝ u z‖ ^ (2 * alpha)) ≤
      (4 * B) ^ alpha * aMi g alpha f := by
    calc
      _ ≤ ∫ z, (4 * B) ^ alpha * Q z :=
        integral_mono hint (hQ.const_mul _) hpoint
      _ = _ := by
        rw [integral_const_mul, ← kLk p P hP]
        rfl
  refine ⟨hp, ?_, hi⟩
  change (eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal (2 * alpha)) volume).toReal ≤ _
  rw [hp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hap).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hap.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun z =>
      Real.rpow_nonneg (norm_nonneg _) _) _)]
  exact Real.rpow_le_rpow (integral_nonneg fun z =>
    Real.rpow_nonneg (norm_nonneg _) _) hi (inv_nonneg.mpr hap.le)
theorem sSu
    [CompactSpace M] (g : RiemannianMetric n M) (e : M → ℝ)
    (he : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ e) {alpha C : ℝ} (ha : 1 < alpha)
    (f : ℕ → aZ → M) (hf : ∀ j, Qq (𝓡 2) (𝓡 n) ∞ (f j))
    (hbound : ∀ j, aMi g alpha (f j) ≤ C) :
    Equicontinuous (fun j => e ∘ f j) := by
  obtain ⟨B, hB, hb⟩ := nVW g e he
  let T := (B ^ alpha * C) ^ (2 * alpha)⁻¹
  have hap : 0 < 2 * alpha := by linarith
  have hexp : 0 < 1 - 2 / (2 * alpha) := by
    rw [sub_pos, div_lt_one hap]
    linarith
  intro p
  let c := chartAt aW p
  obtain ⟨K, hK, kMX⟩ :=
    Poincare.Analysis.Sobolev.dM4.sSv
      (d := 2) (show 2 < 2 * alpha by linarith) (x₀ := c p) (show 0 < (4 : ℝ) by norm_num)
  have hLp (j : ℕ) :
      (eLpNorm (fun z => ‖fderiv ℝ (e ∘ f j ∘ c.symm) z‖)
        (ENNReal.ofReal (2 * alpha)) (volume.restrict (Metric.ball (c p) 4))).toReal ≤ T := by
    obtain ⟨hm, hn, _⟩ := hb alpha ha.le (f j) (hf j) p
    rw [eLpNorm_norm]
    exact (ENNReal.toReal_mono hm.eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans
      (hn.trans (Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg hB _) (g9F g alpha _))
        (mul_le_mul_of_nonneg_left (hbound j) (Real.rpow_nonneg hB _))
        (inv_nonneg.mpr hap.le)))
  have hcp : ContinuousAt c p := c.continuousAt (mem_chart_source aW p)
  have hmod : Tendsto (fun y => K * T * dist (c p) (c y) ^ (1 - 2 / (2 * alpha)))
      (𝓝 p) (𝓝 0) := by
    have hd : Tendsto (fun y => dist (c p) (c y)) (𝓝 p) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c p)).dist hcp
    have hr := ((Real.continuous_rpow_const hexp.le).continuousAt (x := 0)).tendsto.comp hd
    simpa [Real.zero_rpow hexp.ne'] using hr.const_mul (K * T)
  apply Metric.equicontinuousAt_of_continuity_modulus _ hmod
  have hs : ∀ᶠ y in 𝓝 p, y ∈ c.source := c.open_source.mem_nhds (mem_chart_source aW p)
  have hy : ∀ᶠ y in 𝓝 p, c y ∈ Metric.ball (c p) 2 :=
    hcp (Metric.ball_mem_nhds (c p) (by norm_num))
  filter_upwards [hs, hy] with y hys hyp j
  have hu : Qv ℝ ∞ (e ∘ f j ∘ c.symm) :=
    contMDiff_iff_contDiff.mp (he.comp ((hf j).comp (aTh p)))
  have hm := kMX hu (show c p ∈ Metric.ball (c p) (4 / 2) by simp)
    (show c y ∈ Metric.ball (c p) (4 / 2) by norm_num; exact hyp)
  have ht := mul_le_mul_of_nonneg_left (hLp j)
    (mul_nonneg hK (Real.rpow_nonneg
      (dist_nonneg (x := c p) (y := c y)) (1 - 2 / (2 * alpha))))
  have hh := hm.trans ht
  simpa only [Function.comp_apply, c.left_inv (mem_chart_source aW p), c.left_inv hys,
    dist_eq_norm, mul_assoc, mul_left_comm, mul_comm] using hh
theorem sRP
    {n k : ℕ} {M : Type u} [Qc M]
    [Qh (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    [CompactSpace M] (g : RiemannianMetric n M) (e : M → Qa ℝ (Fin k))
    (he : Qq (𝓡 n) (𝓡 k) ∞ e) {alpha C : ℝ} (ha : 1 < alpha)
    (f : ℕ → aZ → M) (hf : ∀ j, Qq (𝓡 2) (𝓡 n) ∞ (f j))
    (hbound : ∀ j, aMi g alpha (f j) ≤ C) :
    Equicontinuous (fun j => e ∘ f j) := by
  have hpi := (PiLp.uniformEquiv 2 (fun _ : Fin k => ℝ)).isUniformEmbedding.isUniformInducing
  apply hpi.equicontinuous_iff.mpr
  change Equicontinuous (fun j p i => e (f j p) i)
  rw [Pi.uniformSpace_eq, equicontinuous_iInf_rng]
  intro i
  let : UniformSpace (Fin k → ℝ) := UniformSpace.comap (fun v => v i) inferInstance
  have hi : IsUniformInducing (fun v : Fin k → ℝ => v i) := ⟨rfl⟩
  apply hi.equicontinuous_iff.mpr
  exact sSu g (fun x => e x i)
    ((PiLp.proj 2 (fun _ : Fin k => ℝ) i).contDiff.contMDiff.comp he) ha f hf hbound
end q6
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle BoundedContinuousFunction
noncomputable section
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem sJj [T2Space M] [SecondCountableTopology M]
    (g : RiemannianMetric n M) (alpha : ℝ) (x : M)
    (hpi : Nontrivial (HomotopyGroup.Pi 2 M x)) :
    ∃ f : ℕ → aZ → M,
      (∀ j, Qq (𝓡 2) (𝓡 n) ∞ (f j)) ∧
      (∀ j, ¬ aFp (f j)) ∧
      Antitone (fun j => aMi g alpha (f j)) ∧
      Tendsto (fun j => aMi g alpha (f j)) atTop
        (𝓝 (sInf (bZV g alpha))) := by
  obtain ⟨f0, hf0, hn0⟩ := nS7 (n := n) x hpi
  have hne : (bZV g alpha).Nonempty :=
    ⟨_, f0, hf0, hn0, rfl⟩
  obtain ⟨e, he, hlim, hmem⟩ := exists_seq_tendsto_sInf hne
    (jhi g alpha)
  choose f hf hn zQ using hmem
  refine ⟨f, hf, hn, ?_, ?_⟩
  · simpa only [zQ] using he
  · simpa only [zQ] using hlim
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Topology
universe u
namespace PoincareMT.q6
open aO.Dirichlet
variable {n : ℕ} {M : Type u} [Qc M]
  [Qk M] [Qo M] [T3Space M]
  [Qh (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : _root_.PoincareMT.aO g} {Omega : Set M}
private theorem g8D {K : Set (Qa ℝ (Fin n))}
    (hK : Qm K) {F : Qa ℝ (Fin n) → ℝ} (hF : Qp F K) :
    MemLp F 2 (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF
  exact MemLp.of_bound (hF.aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono fun x hx => hC x hx)
theorem sOt
    (e : Qe (Qa ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K) (hKs : K ⊆ e.source)
    (u : aeI D Omega)
    {phi : Qa ℝ (Fin n) → ℝ} (jw : Qv ℝ ∞ phi)
    (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ e.source ∩ e ⁻¹' Omega)
    (jhZ : tsupport phi ⊆ K) :
    (∫ x in K, ∑ i, ∑ j, as3 g e x i j *
      bl6 e he hei hK hKs (EuclideanSpace.single j 1) u x *
      fderiv ℝ phi x (EuclideanSpace.single i 1)) =
      ⟪u, (aep.dj7 (D := D) e hei phi jw hc hs : aeI D Omega)⟫_ℝ -
        ⟪toL2 D Omega u, aEN D Omega
          (aep.dj7 e hei phi jw hc hs)⟫_ℝ := by
  let T (j : Fin n) := bl6 (D := D) (Ω := Omega) e he hei hK hKs
    (EuclideanSpace.single j 1)
  let psi (i j : Fin n) (x : Qa ℝ (Fin n)) :=
    as3 g e x i j * fderiv ℝ phi x (EuclideanSpace.single i 1)
  have aad (i j : Fin n) : MemLp (psi i j) 2 (volume.restrict K) :=
    g8D hK (((b4z e he hei i j).continuousOn.mono
      hKs).mul (((jw.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn))
  have hint (w : aeI D Omega) (i j : Fin n) :
      Integrable (fun x => T j w x * psi i j x) (volume.restrict K) :=
    (Lp.memLp (T j w)).integrable_mul (aad i j)
  have heq (w : aeI D Omega) :
      (∫ x in K, ∑ i, ∑ j, as3 g e x i j * T j w x *
        fderiv ℝ phi x (EuclideanSpace.single i 1)) =
      ∑ i, ∑ j, ∫ x in K, T j w x * psi i j x := by
    calc
      _ = ∫ x in K, ∑ i, ∑ j, T j w x * psi i j x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          dsimp [psi]
          ring
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint w i j))]
        exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hint w i j)
  obtain ⟨f, hf, -⟩ := gmq u
  have hlim (i j : Fin n) := Poincare.Analysis.Elliptic.gmr
    ((T j).continuous.continuousAt.tendsto.comp hf) (aad i j)
  have hsum := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hlim i j
  let h : aep D Omega := aep.dj7 e hei phi jw hc hs
  have hh : tsupport (h : M → ℝ) ⊆ e '' K :=
    (dj8 e hc (hs.trans inter_subset_left)).trans
      (image_mono jhZ)
  have hseq (k : ℕ) :
      (∫ x in K, ∑ i, ∑ j, as3 g e x i j * T j (f k) x *
        fderiv ℝ phi x (EuclideanSpace.single i 1)) =
      ∫ y, g.inner y (D.gradient (f k) y) (D.gradient h y) ∂g.e6 := by
    rw [jg7 e he hei hK hKs (f k) h hh]
    have hae : ∀ᵐ x ∂volume.restrict K, ∀ j : Fin n,
        T j (f k) x = fderiv ℝ (fun y => f k (e y)) x (EuclideanSpace.single j 1) := by
      apply ae_all_iff.mpr
      intro j
      change (bl6 (D := D) (Ω := Omega) e he hei hK hKs _
        (f k : aeI D Omega) : Qa ℝ (Fin n) → ℝ) =ᵐ[volume.restrict K] _
      rw [gmo]
      exact aep.d3u e he hK hKs _ (f k)
    apply integral_congr_ae
    filter_upwards [hae, ae_restrict_mem hK.measurableSet] with x hx hxK
    simp_rw [hx]
    have hd := (aep.jg8 (D := D)
      e hei phi jw hc hs (hKs hxK)).fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (fun y => h (e y)) x = fderiv ℝ phi x at hd
    rw [← hd, ← jg5 e he hei
      (f k) h (hKs hxK), mul_comm]
  have hsum' : Tendsto (fun k =>
      ∫ y, g.inner y (D.gradient (f k) y) (D.gradient h y) ∂g.e6) atTop
      (𝓝 (∫ x in K, ∑ i, ∑ j, as3 g e x i j * T j u x *
        fderiv ℝ phi x (EuclideanSpace.single i 1))) := by
    rw [heq]
    exact hsum.congr' (Eventually.of_forall fun k => (heq (f k)).symm.trans (hseq k))
  have aCX : Tendsto (fun k => aEN D Omega (f k)) atTop (𝓝 (toL2 D Omega u)) := by
    simpa only [Function.comp_def, toL2_coe] using
      (toL2 D Omega).continuous.continuousAt.tendsto.comp hf
  have zQ := (hf.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (h : aeI D Omega)))).sub
    (aCX.inner (𝕜 := ℝ) (tendsto_const_nhds (x := aEN D Omega h)))
  have hident (k) : ⟪(f k : aeI D Omega), (h : aeI D Omega)⟫_ℝ -
      ⟪aEN D Omega (f k), aEN D Omega h⟫_ℝ =
      ∫ x, g.inner x (D.gradient (f k) x) (D.gradient h x) ∂g.e6 := by
    rw [UniformSpace.Completion.inner_coe, aep.inner_eq, bHM,
      d3v, add_sub_cancel_left]
  simp only [hident] at zQ
  exact tendsto_nhds_unique hsum' zQ
theorem sOu
    (e : Qe (Qa ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K) (hKs : K ⊆ e.source)
    (u : aeI D Omega) (F : Lp ℝ 2 g.e6)
    (ayH : ∀ v : aeI D Omega,
      ⟪u, v⟫_ℝ - ⟪toL2 D Omega u, toL2 D Omega v⟫_ℝ = ⟪F, toL2 D Omega v⟫_ℝ)
    {phi : Qa ℝ (Fin n) → ℝ} (jw : Qv ℝ ∞ phi)
    (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ e.source ∩ e ⁻¹' Omega)
    (jhZ : tsupport phi ⊆ K) :
    (∫ x in K, ∑ i, ∑ j, as3 g e x i j *
      bl6 e he hei hK hKs (EuclideanSpace.single j 1) u x *
      fderiv ℝ phi x (EuclideanSpace.single i 1)) =
      ∫ x in K, phi x * F (e x) * g.zR e x := by
  let h : aep D Omega := aep.dj7 e hei phi jw hc hs
  have hh : tsupport (h : M → ℝ) ⊆ e '' K :=
    (dj8 e hc (hs.trans inter_subset_left)).trans
      (image_mono jhZ)
  rw [sOt e he hei hK hKs u jw hc hs jhZ]
  change ⟪u, (h : aeI D Omega)⟫_ℝ - ⟪toL2 D Omega u, aEN D Omega h⟫_ℝ = _
  rw [← toL2_coe, ayH, toL2_coe, ← e9V,
    kKS e he hei hK hKs F h hh]
  apply setIntegral_congr_fun hK.measurableSet
  intro x hx
  dsimp only
  rw [show h (e x) = phi x from aep.jg9 e hei phi jw hc hs (hKs hx)]
theorem nTy
    (e : Qe (Qa ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K O : Set (Qa ℝ (Fin n))} (hK : Qm K)
    (hKs : K ⊆ e.source) (hOK : O ⊆ K) (jhY : e '' O ⊆ Omega)
    (u : aeI D Omega) (F : Lp ℝ 2 g.e6)
    (ayH : ∀ v : aeI D Omega,
      ⟪u, v⟫_ℝ - ⟪toL2 D Omega u, toL2 D Omega v⟫_ℝ = ⟪F, toL2 D Omega v⟫_ℝ)
    {phi : Qa ℝ (Fin n) → ℝ} (jw : Qv ℝ ∞ phi)
    (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ O) :
    (∫ x in O, ∑ i, ∑ j, as3 g e x i j *
      bR4 e he hei hK hKs hOK (EuclideanSpace.single j 1) u x *
      fderiv ℝ phi x (EuclideanSpace.single i 1)) =
      ∫ x in O, (g.zR e x * F (e x)) * phi x := by
  have hs' : tsupport phi ⊆ e.source ∩ e ⁻¹' Omega :=
    fun x hx => ⟨hKs (hOK (hs hx)), jhY (mem_image_of_mem e (hs hx))⟩
  have hcompact := sOu e he hei hK hKs u F ayH
    jw hc hs' (hs.trans hOK)
  have hleft : (∫ x in K, ∑ i, ∑ j, as3 g e x i j *
      bl6 e he hei hK hKs (EuclideanSpace.single j 1) u x *
      fderiv ℝ phi x (EuclideanSpace.single i 1)) =
      ∫ x in O, ∑ i, ∑ j, as3 g e x i j *
        bR4 e he hei hK hKs hOK (EuclideanSpace.single j 1) u x *
        fderiv ℝ phi x (EuclideanSpace.single i 1) := by
    calc
      _ = ∫ x in O, ∑ i, ∑ j, as3 g e x i j *
          bl6 e he hei hK hKs (EuclideanSpace.single j 1) u x *
          fderiv ℝ phi x (EuclideanSpace.single i 1) := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.measurableSet hOK
        intro x hx
        have hd (i : Fin n) : fderiv ℝ phi x (EuclideanSpace.single i 1) = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y => fderiv ℝ phi y (EuclideanSpace.single i 1))
            (fun ht => hx.2 (hs (tsupport_fderiv_apply_subset ℝ _ ht)))
        simp only [hd, mul_zero, Finset.sum_const_zero]
      _ = _ := by
        have hae : ∀ᵐ x ∂volume.restrict O, ∀ j : Fin n,
            bR4 e he hei hK hKs hOK (EuclideanSpace.single j 1) u x =
              bl6 e he hei hK hKs (EuclideanSpace.single j 1) u x := by
          apply ae_all_iff.mpr
          intro j
          exact Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
            (by simpa only [one_smul] using Measure.restrict_mono hOK (le_refl volume)) _
        apply integral_congr_ae
        filter_upwards [hae] with x hx
        simp only [hx]
  have hright : (∫ x in K, phi x * F (e x) * g.zR e x) =
      ∫ x in O, phi x * F (e x) * g.zR e x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.measurableSet hOK
    intro x hx
    simp only [image_eq_zero_of_notMem_tsupport (fun ht => hx.2 (hs ht)), zero_mul]
  rw [hleft, hright] at hcompact
  rw [hcompact]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring
end PoincareMT.q6
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter PoincareMT
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Geometry.Riemannian.akh
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem sBJ
    {k : ajl n → ajl n} {U : Set (ajl n)}
    (hU : IsOpen U) (hk : Qg (𝓡 n) (𝓡 n) ∞ k U)
    (hkm : ∀ x ∈ U, ∀ v w : Qf (𝓡 n) x,
      (ady n).inner x v w = (ady n).inner (k x)
        (mfderiv (𝓡 n) (𝓡 n) k x v) (mfderiv (𝓡 n) (𝓡 n) k x w))
    {p : ajl n} (hp : p ∈ U) :
    ∃ L : Qa ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] Qa ℝ (Fin (n + 1)),
      av0 L =ᶠ[𝓝 p] k := by
  let : FiniteDimensional ℝ (Qf (𝓡 n) p) := by
    unfold TangentSpace
    infer_instance
  have hbij := (ady n).aXJ
    (ady n) p (fun v w => (hkm p hp v w).symm)
  let A : Qf (𝓡 n) p ≃L[ℝ] Qf (𝓡 n) (k p) :=
    (LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) k p).toLinearMap
      hbij).toContinuousLinearEquiv
  obtain ⟨L, hLp, hLd⟩ := jfH p (k p) A
    (fun v w => (hkm p hp v w).symm)
  refine ⟨L, PoincareMT.akh.kIt
    (ady n) (ady n) hU
    (av0 L).contMDiff.contMDiffOn hk
    (fun x _ v w => (fDf L x v w).symm) hkm hp hLp ?_⟩
  ext v
  exact hLd v
theorem sBH
    (g : RiemannianMetric n M) {k : ajl n → M} {U : Set (ajl n)}
    (hU : IsOpen U) (hk : Qg (𝓡 n) (𝓡 n) ∞ k U)
    (hkm : ∀ x ∈ U, ∀ v w : Qf (𝓡 n) x,
      (ady n).inner x v w = g.inner (k x)
        (mfderiv (𝓡 n) (𝓡 n) k x v) (mfderiv (𝓡 n) (𝓡 n) k x w))
    {p : ajl n} (hp : p ∈ U)
    (F : Qe M (ajl n)) (hpF : k p ∈ F.source)
    (hF : Qg (𝓡 n) (𝓡 n) ∞ F F.source)
    (hFi : Qg (𝓡 n) (𝓡 n) ∞ F.symm F.target)
    (hFm : ∀ x ∈ F.source, ∀ v w : Qf (𝓡 n) x,
      g.inner x v w = (ady n).inner (F x)
        (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w))
    {r : ℝ} (hball : Metric.ball (F (k p)) r ⊆ F.target) :
    ∃ f : ajl n → M,
      Qg (𝓡 n) (𝓡 n) ∞ f (Metric.ball p r) ∧
      (∀ x ∈ Metric.ball p r, ∀ v w : Qf (𝓡 n) x,
        (ady n).inner x v w = g.inner (f x)
          (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)) ∧
      f =ᶠ[𝓝 p] k := by
  let W := U ∩ k ⁻¹' F.source
  have hW : IsOpen W := hk.continuousOn.isOpen_inter_preimage hU F.open_source
  have hpW : p ∈ W := ⟨hp, hpF⟩
  have hFk : Qg (𝓡 n) (𝓡 n) ∞ (F ∘ k) W :=
    hF.comp (hk.mono inter_subset_left) (fun _ hx => hx.2)
  have sBL (x : ajl n) (hx : x ∈ W) (v w : Qf (𝓡 n) x) :
      (ady n).inner x v w = (ady n).inner ((F ∘ k) x)
        (mfderiv (𝓡 n) (𝓡 n) (F ∘ k) x v)
        (mfderiv (𝓡 n) (𝓡 n) (F ∘ k) x w) := by
    rw [mfderiv_comp x
      ((hF.contMDiffAt (F.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp))
      ((hk.contMDiffAt (hU.mem_nhds hx.1)).mdifferentiableAt (by simp))]
    exact (hkm x hx.1 v w).trans (hFm (k x) hx.2 _ _)
  obtain ⟨L, hL⟩ := sBJ hW hFk sBL hpW
  have hLp : av0 L p = F (k p) := hL.self_of_nhds
  have hmap : MapsTo (av0 L) (Metric.ball p r) F.target := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, ← hLp, (sBF L).dist_eq]
    exact hx
  let f : ajl n → M := F.symm ∘ av0 L
  have hf : Qg (𝓡 n) (𝓡 n) ∞ f (Metric.ball p r) :=
    hFi.comp (av0 L).contMDiff.contMDiffOn hmap
  refine ⟨f, hf, ?_, ?_⟩
  · intro x hx v w
    have hInv := kIp g (ady n) F hF hFi hFm
      (av0 L x) (hmap hx)
      (mfderiv (𝓡 n) (𝓡 n) (av0 L) x v)
      (mfderiv (𝓡 n) (𝓡 n) (av0 L) x w)
    change (ady n).inner x v w = g.inner (F.symm (av0 L x))
      (mfderiv (𝓡 n) (𝓡 n) (F.symm ∘ av0 L) x v)
      (mfderiv (𝓡 n) (𝓡 n) (F.symm ∘ av0 L) x w)
    rw [mfderiv_comp x
      ((hFi.contMDiffAt (F.open_target.mem_nhds (hmap hx))).mdifferentiableAt (by simp))
      ((av0 L).contMDiffAt.mdifferentiableAt (by simp))]
    exact (fDf L x v w).symm.trans hInv
  · filter_upwards [hL, hW.mem_nhds hpW] with x hx hxW
    change F.symm (av0 L x) = k x
    rw [hx]
    exact F.left_inv hxW.2
end Poincare.Geometry.Riemannian.akh
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Poincare.bRN Poincare.EuclideanSpace
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
private theorem sWu
    {X Y : Type*} [Qc X] [Qc Y]
    [Qk X] [Qo X] [Qk Y] [Qo Y]
    (c : Qe X Y) {s : Set Y}
    (hs : Qs s) (hsc : s ⊆ c.target) :
    Qs (c.symm '' s) := by
  have h := c.open_source.measurableSet.subtype_image
    (c.continuousOn.domRestrict.measurable hs)
  convert h using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨c.symm y, c.map_target (hsc hy)⟩, by
      simpa only [mem_preimage, domRestrict_apply, c.right_inv (hsc hy)] using hy, rfl⟩
  · rintro ⟨⟨x, hx⟩, hy, rfl⟩
    exact ⟨c x, hy, c.left_inv hx⟩
variable {n : ℕ} {N M : Type*} [Qc N] [Qc M]
  [T3Space N] [T3Space M] [Qk N] [Qo N]
  [Qk M] [Qo M]
  [Qh (Qa ℝ (Fin n)) N]
  [Qh (Qa ℝ (Fin (n + 1))) M]
  [Qi (𝓡 n) ∞ N] [Qi (𝓡 (n + 1)) ∞ M]
  (h : RiemannianMetric n N) (g : RiemannianMetric (n + 1) M)
  (e : (N × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M)
  (d7 : ∀ (z : N × ℝ) (v w : Qf ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
    g.inner (e z) (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z v)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z w) =
        h.inner z.1 v.1 w.1 + v.2 * w.2)
include d7
theorem sWv
    (c : Qe (Qa ℝ (Fin n)) N)
    (hc : Qg (𝓡 n) (𝓡 n) ∞ c c.source)
    (hci : Qg (𝓡 n) (𝓡 n) ∞ c.symm c.target)
    {s : Set N} {t : Set ℝ} (hs : Qs s) (ht : Qs t)
    (hsc : s ⊆ c.target) :
    g.e6 (e '' (s ×ˢ t)) = h.e6 s * volume t := by
  let a := c.symm '' s
  have ha : Qs a := sWu c hs hsc
  have hac : a ⊆ c.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact c.map_target (hsc hy)
  have hca : c '' a = s := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [c.right_inv (hsc hz)] using hz
    · intro hy
      exact ⟨c.symm y, ⟨y, hy, rfl⟩, c.right_inv (hsc hy)⟩
  let b := eoc n '' (t ×ˢ a)
  have hb : Qs b := (eoc n).measurableSet_image.mpr (ht.prod ha)
  have hbc : b ⊆ (ceN e c).source := by
    rintro _ ⟨⟨t', y⟩, hy, rfl⟩
    simpa using hac hy.2
  have hdb : ceN e c '' b = e '' (s ×ˢ t) := by
    ext x
    constructor
    · rintro ⟨_, ⟨⟨t', y⟩, hy, rfl⟩, rfl⟩
      refine ⟨(c y, t'), ⟨?_, hy.1⟩, ?_⟩
      · rw [← hca]
        exact mem_image_of_mem c hy.2
      · simp
    · rintro ⟨⟨y, t'⟩, hy, rfl⟩
      refine ⟨eoc n (t', c.symm y),
        ⟨(t', c.symm y), ⟨hy.2, ⟨y, hy.1, rfl⟩⟩, rfl⟩, ?_⟩
      simp [c.right_inv (hsc hy.1)]
  rw [← hdb, g.cYg
    (ceN e c) (nXR e c hc)
    (nXS e c hci) hb hbc]
  have hdensity : (∫⁻ x in b, ENNReal.ofReal (g.zR (ceN e c) x)) =
      ∫⁻ x in b, ENNReal.ofReal (h.zR c (aYw x)) := by
    apply setLIntegral_congr_fun hb
    intro x hx
    exact congrArg ENNReal.ofReal
      (sWw h g e d7 c hc (hbc hx))
  rw [hdensity]
  have hρ : AEMeasurable (fun y => ENNReal.ofReal (h.zR c y))
      (volume.restrict a) := by
    apply ContinuousOn.aemeasurable _ ha
    intro y hy
    apply ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
    exact (h.aFq
      (hc.contMDiffAt (c.open_source.mem_nhds (hac hy)))
      (OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
        ⟨hc.mdifferentiableOn (by simp), hci.mdifferentiableOn (by simp)⟩ (hac hy))).1.continuousAt.continuousWithinAt
  rw [sWx hρ,
    ← h.cYg c hc hci ha hac, hca]
theorem g6n [SecondCountableTopology N] :
    MeasurePreserving e (h.e6.prod volume) g.e6 := by
  have hmap : g.e6.map e.symm = h.e6.prod volume := by
    apply sWy _ _ _
      (fun y => (chartAt (Qa ℝ (Fin n)) y).source)
      (fun y => (chartAt (Qa ℝ (Fin n)) y).open_source)
      (fun y => mem_chart_source _ y)
    intro y s t hs ht hsc
    rw [Measure.map_apply e.symm.contMDiff.continuous.measurable (hs.prod ht)]
    have heq : e.symm ⁻¹' (s ×ˢ t) = e '' (s ×ˢ t) := by
      ext x
      constructor
      · exact fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩
      · rintro ⟨z, hz, rfl⟩
        simpa using hz
    rw [heq]
    exact sWv h g e d7
      (chartAt (Qa ℝ (Fin n)) y).symm
      contMDiffOn_chart_symm contMDiffOn_chart hs ht hsc
  refine ⟨e.contMDiff.continuous.measurable, ?_⟩
  rw [← hmap, Measure.map_map e.contMDiff.continuous.measurable
    e.symm.contMDiff.continuous.measurable]
  have heq : (e ∘ e.symm : M → M) = id := funext e.apply_symm_apply
  rw [heq, Measure.map_id]
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qc S]
  [Qh (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S]
private theorem tgB {φ : ℝ → ℝ}
    (hc : Qp φ (Icc (0 : ℝ) 1))
    (hb : BijOn φ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) :
    (φ 0 = 0 ∧ φ 1 = 1 ∧ StrictMonoOn φ (Icc (0 : ℝ) 1)) ∨
      (φ 0 = 1 ∧ φ 1 = 0 ∧ StrictAntiOn φ (Icc (0 : ℝ) 1)) := by
  rcases hc.strictMonoOn_of_injOn_Icc' zero_le_one hb.injOn with hm | hm
  · have he := (hc.image_Icc_of_monotoneOn zero_le_one hm.monotoneOn).symm.trans hb.image_eq
    have rP := (Icc_eq_Icc_iff (hm.monotoneOn (by simp) (by simp) zero_le_one)).mp he
    exact Or.inl ⟨rP.1, rP.2, hm⟩
  · have he := (hc.image_Icc_of_antitoneOn zero_le_one hm.antitoneOn).symm.trans hb.image_eq
    have rP := (Icc_eq_Icc_iff (hm.antitoneOn (by simp) (by simp) zero_le_one)).mp he
    exact Or.inr ⟨rP.2, rP.1, hm⟩
omit [Qi (𝓡 2) ∞ S] in
theorem n7d
    (e f : OpenPartialHomeomorph S (ℝ × ℝ))
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hfi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f.symm f.target)
    (het : ∀ s ∈ Icc (0 : ℝ) 1, (0, s) ∈ e.target)
    (hft : ∀ s ∈ Icc (0 : ℝ) 1, (0, s) ∈ f.target)
    (himage : (fun s : ℝ => f.symm (0, s)) '' Icc (0 : ℝ) 1 =
      (fun s : ℝ => e.symm (0, s)) '' Icc (0 : ℝ) 1) :
    let φ := fun t : ℝ => (e (f.symm (0, t))).2
    (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ φ t) ∧
      BijOn φ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∧
      MapsTo φ (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, e.symm (0, φ t) = f.symm (0, t)) := by
  let φ := fun t : ℝ => (e (f.symm (0, t))).2
  have jU (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      e (f.symm (0, t)) = (0, φ t) ∧ φ t ∈ Icc (0 : ℝ) 1 ∧
        e.symm (0, φ t) = f.symm (0, t) := by
    obtain ⟨s, hs, hst⟩ := himage.subset (mem_image_of_mem _ ht)
    have hrec : e (f.symm (0, t)) = (0, s) := by rw [← hst, e.right_inv (het s hs)]
    have hφ : φ t = s := congrArg Prod.snd hrec
    exact ⟨by rw [hφ, hrec], hφ ▸ hs, by rw [hφ]; exact hst⟩
  have hsource (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f.symm (0, t) ∈ e.source := by
    rw [← (jU t ht).2.2]
    exact e.map_target (het _ (jU t ht).2.1)
  have hsmooth (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ φ t := by
    have w8 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ => ((0 : ℝ), s)) t :=
      (show ContDiff ℝ ∞ (fun s : ℝ => ((0 : ℝ), s)) from
        contDiff_const.prodMk contDiff_id).contDiffAt.contMDiffAt
    have aak := (hfi.contMDiffAt (f.open_target.mem_nhds (hft t ht))).comp t w8
    have adx := (he.contMDiffAt (e.open_source.mem_nhds (hsource t ht))).comp t aak
    exact (contMDiffAt_iff_contDiffAt.mp adx).snd
  have hbij : BijOn φ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    refine ⟨fun t ht => (jU t ht).2.1, ?_, ?_⟩
    · intro s hs t ht hst
      have hp : f.symm (0, s) = f.symm (0, t) := by
        rw [← (jU s hs).2.2, ← (jU t ht).2.2, hst]
      exact congrArg Prod.snd (f.symm.injOn (hft s hs) (hft t ht) hp)
    · intro s hs
      obtain ⟨t, ht, hts⟩ := himage.symm.subset (mem_image_of_mem _ hs)
      refine ⟨t, ht, ?_⟩
      change (e (f.symm (0, t))).2 = s
      change f.symm (0, t) = e.symm (0, s) at hts
      rw [hts, e.right_inv (het s hs)]
  refine ⟨hsmooth, hbij, ?_, fun t ht => (jU t ht).2.2⟩
  have hc : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    fun t ht => (hsmooth t ht).continuousAt.continuousWithinAt
  intro t ht
  rcases tgB hc hbij with ⟨h0, h1, hm⟩ | ⟨h0, h1, hm⟩
  · exact ⟨by simpa only [h0] using hm (by simp) (Ioo_subset_Icc_self ht) ht.1,
      by simpa only [h1] using hm (Ioo_subset_Icc_self ht) (by simp) ht.2⟩
  · exact ⟨by simpa only [h1] using hm (Ioo_subset_Icc_self ht) (by simp) ht.2,
      by simpa only [h0] using hm (by simp) (Ioo_subset_Icc_self ht) ht.1⟩
omit [Qi (𝓡 2) ∞ S] in
theorem tgC
    (e f : Qe S (ℝ × ℝ))
    (he : Qg (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hfi : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f.symm f.target)
    {t : ℝ} (ht : (0, t) ∈ f.target) (hx : f.symm (0, t) ∈ e.source) :
    Qw (fun s : ℝ => (e (f.symm (0, s))).2)
      (fderiv ℝ (fun p : ℝ × ℝ => e (f.symm p)) (0, t) (0, 1)).2 t := by
  have adx := (he.contMDiffAt (e.open_source.mem_nhds hx)).comp (0, t)
    (hfi.contMDiffAt (f.open_target.mem_nhds ht))
  have hL := ((contMDiffAt_iff_contDiffAt.mp adx).differentiableAt (by simp)).hasFDerivAt
  have h := hL.comp_hasDerivAt t ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
theorem tgi
    (g : RiemannianMetric 2 S) (e f : OpenPartialHomeomorph S (ℝ × ℝ))
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    (hf : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ f f.source)
    (hfi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f.symm f.target)
    (Q : RiemannianMetric.a5j g e) (R : RiemannianMetric.a5j g f)
    (het : ∀ s ∈ Icc (0 : ℝ) 1, (0, s) ∈ e.target)
    (hft : ∀ s ∈ Icc (0 : ℝ) 1, (0, s) ∈ f.target)
    (himage : (fun s : ℝ => f.symm (0, s)) '' Icc (0 : ℝ) 1 =
      (fun s : ℝ => e.symm (0, s)) '' Icc (0 : ℝ) 1)
    (hdisjoint : Disjoint
      (e.symm '' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1})
      (f.symm '' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1})) :
    let φ := fun t : ℝ => (e (f.symm (0, t))).2
    ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g.bV2 (f.symm (0, t))
        (Q.first (f.symm (0, t))) (Q.second (f.symm (0, t)))
        (R.first (f.symm (0, t))) (R.second (f.symm (0, t))) = δ) ∧
      ((δ = -1 ∧ φ 0 = 0 ∧ φ 1 = 1) ∨ (δ = 1 ∧ φ 0 = 1 ∧ φ 1 = 0)) := by
  let φ := fun t : ℝ => (e (f.symm (0, t))).2
  obtain ⟨hsmooth, hbij, hinner, hpoint⟩ := n7d e f he hfi het hft himage
  have hsource (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f.symm (0, t) ∈ e.source := by
    rw [← hpoint t ht]
    exact e.map_target (het _ (hbij.mapsTo ht))
  have hc : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    fun t ht => (hsmooth t ht).continuousAt.continuousWithinAt
  have aak : ContinuousOn (fun t : ℝ => f.symm (0, t)) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((f.symm.continuousAt (hft t ht)).comp
      (f := fun t : ℝ => (0, t)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨δ, hδ, hsign⟩ := g.n3J
    (Q.fbk.mono inter_subset_left) (Q.fF1.mono inter_subset_left)
    (R.fbk.mono inter_subset_right) (R.fF1.mono inter_subset_right)
    (fun x hx => Q.dNH x hx.1) (fun x hx => Q.dNI x hx.1)
    (fun x hx => Q.orthogonal x hx.1) (fun x hx => R.dNH x hx.2)
    (fun x hx => R.dNI x hx.2) (fun x hx => R.orthogonal x hx.2)
    isPreconnected_Icc aak (fun t ht => ⟨hsource t ht, f.map_target (hft t ht)⟩)
  have abH (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : δ * deriv φ t < 0 := by
    have ht' := Ioo_subset_Icc_self ht
    have h := tgA g e f he hei hf hfi Q R
      (hinner ht) ht (het _ (hbij.mapsTo ht')) (hft t ht') (hpoint t ht') hdisjoint
      (tgr e f het himage.subset ht)
    dsimp only at h
    rw [hsign t ht'] at h
    change δ * deriv (fun s : ℝ => (e (f.symm (0, s))).2) t < 0
    rw [(tgC e f he hfi (hft t ht') (hsource t ht')).deriv]
    exact h
  refine ⟨δ, hδ, hsign, ?_⟩
  rcases hδ with hδ | hδ
  · have hm : StrictAntiOn φ (Icc (0 : ℝ) 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hc (fun t ht => by
        rw [interior_Icc] at ht
        simpa only [hδ, one_mul] using abH t ht)
    have heq := (hc.image_Icc_of_antitoneOn zero_le_one hm.antitoneOn).symm.trans hbij.image_eq
    have rP := (Icc_eq_Icc_iff (hm.antitoneOn (by simp) (by simp) zero_le_one)).mp heq
    exact Or.inr ⟨hδ, rP.2, rP.1⟩
  · have hm : StrictMonoOn φ (Icc (0 : ℝ) 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (fun t ht => by
        rw [interior_Icc] at ht
        have hn := abH t ht
        rw [hδ, neg_one_mul] at hn
        exact neg_neg_iff_pos.mp hn)
    have heq := (hc.image_Icc_of_monotoneOn zero_le_one hm.monotoneOn).symm.trans hbij.image_eq
    have rP := (Icc_eq_Icc_iff (hm.monotoneOn (by simp) (by simp) zero_le_one)).mp heq
    exact Or.inl ⟨hδ, rP.1, rP.2⟩
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology Interval
namespace PoincareMT.RiemannianMetric
variable {S : Type*} [Qc S]
  [Qh (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S]
theorem kSi (g : RiemannianMetric 2 S) (x : S)
    (v : Qf (𝓡 2) x) {c : ℝ} (hc : 0 < c) :
    (Real.sqrt (g.inner x (c • v) (c • v)))⁻¹ • (c • v) =
      (Real.sqrt (g.inner x v v))⁻¹ • v := by
  have hinner : g.inner x (c • v) (c • v) = c ^ 2 * g.inner x v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hinner, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  simp [smul_smul, mul_inv_rev, hc.ne']
theorem tgv (g : RiemannianMetric 2 S) (x : S)
    (v : Qf (𝓡 2) x) {c : ℝ} (hc : c < 0) :
    (Real.sqrt (g.inner x (c • v) (c • v)))⁻¹ • (c • v) =
      -((Real.sqrt (g.inner x v v))⁻¹ • v) := by
  have h := g.kSi x (-v) (neg_pos.mpr hc)
  simpa only [neg_smul, smul_neg, neg_neg, map_neg, neg_apply] using h
end PoincareMT.RiemannianMetric
namespace PoincareMT.aO
variable {S : Type*} [Qc S]
  [Qh (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
theorem tgw
    {T W V Z : (x : S) → Qf (𝓡 2) x}
    {γ : ℝ → S} {φ φ' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hφ : ∀ s ∈ I, Qw φ (φ' s) s) (hφ' : Qp φ' I)
    (hγ : ∀ s ∈ I, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ (φ s))
    (hV : ∀ s ∈ I, V (γ (φ s)) = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ (φ s) 1)
    (hZ : ∀ s ∈ I, Z (γ (φ s)) = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ φ) s 1)
    (l7 : ∀ s ∈ I, Z (γ (φ s)) ≠ 0)
    (hT : ∀ s ∈ I, T (γ (φ s)) =
      (Real.sqrt (g.inner (γ (φ s)) (V (γ (φ s))) (V (γ (φ s)))))⁻¹ • V (γ (φ s)))
    (hW : ∀ s ∈ I, W (γ (φ s)) =
      (Real.sqrt (g.inner (γ (φ s)) (Z (γ (φ s))) (Z (γ (φ s)))))⁻¹ • Z (γ (φ s)))
    {t : ℝ} (ht : t ∈ I) :
    (∀ᶠ s in 𝓝 t, W (γ (φ s)) = T (γ (φ s))) ∨
      (∀ᶠ s in 𝓝 t, W (γ (φ s)) = -T (γ (φ s))) := by
  have jg (s : ℝ) (hs : s ∈ I) : Z (γ (φ s)) = φ' s • V (γ (φ s)) := by
    rw [hZ s hs, dym (hγ s hs) (hφ s hs), hV s hs]
  have hnz : φ' t ≠ 0 := by
    intro hzero
    apply l7 t ht
    rw [jg t ht, hzero, zero_smul]
  have hcont := hφ'.continuousAt (hI.mem_nhds ht)
  rcases lt_or_gt_of_ne hnz with hneg | hpos
  · right
    have hsign : ∀ᶠ s in 𝓝 t, φ' s < 0 := hcont.eventually (gt_mem_nhds hneg)
    filter_upwards [hI.mem_nhds ht, hsign] with s hs hsign
    rw [hW s hs, hT s hs, jg s hs]
    exact g.tgv _ _ hsign
  · left
    have hsign : ∀ᶠ s in 𝓝 t, 0 < φ' s := hcont.eventually (lt_mem_nhds hpos)
    filter_upwards [hI.mem_nhds ht, hsign] with s hs hsign
    rw [hW s hs, hT s hs, jg s hs]
    exact g.kSi _ _ hsign
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology Interval
namespace PoincareMT.aO
variable {S : Type*} [Qc S]
  [Qh (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S]
private theorem tgy {v : ℝ × ℝ} (hv : v ≠ 0) :
    ∃ L : (ℝ × ℝ) →L[ℝ] ℝ, L v = 1 := by
  by_cases h₁ : v.1 = 0
  · have h₂ : v.2 ≠ 0 := by
      intro h₂
      exact hv (Prod.ext h₁ h₂)
    refine ⟨v.2⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_⟩
    simp [h₂]
  · refine ⟨v.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ, ?_⟩
    simp [h₁]
omit [Qi (𝓡 2) ∞ S] in
theorem jk6
    (e : Qe S (ℝ × ℝ))
    (he : Qg (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (p v : ℝ × ℝ) (hv : v ≠ 0) {I J : Set ℝ}
    (htarget : ∀ s ∈ J, p + s • v ∈ e.target)
    {η : ℝ → S} (hη : ∀ t ∈ I, Qt 𝓘(ℝ, ℝ) (𝓡 2) ∞ η t)
    (himage : MapsTo η I ((fun s : ℝ => e.symm (p + s • v)) '' J)) :
    ∃ φ : ℝ → ℝ, (∀ t ∈ I, Qj ℝ ∞ φ t) ∧ MapsTo φ I J ∧
      (∀ t ∈ I, η t = e.symm (p + φ t • v)) ∧
      (∀ t ∈ I, ∀ s ∈ J, η t = e.symm (p + s • v) → φ t = s) := by
  obtain ⟨L, hL⟩ := tgy hv
  let φ := fun t => L (e (η t) - p)
  have aMW (t : ℝ) (s : ℝ) (hs : s ∈ J)
      (ht : η t = e.symm (p + s • v)) : φ t = s := by
    dsimp only [φ]
    rw [ht, e.right_inv (htarget s hs), add_sub_cancel_left, map_smul, hL, smul_eq_mul,
      mul_one]
  have hsource (t : ℝ) (ht : t ∈ I) : η t ∈ e.source := by
    obtain ⟨s, hs, hst⟩ := himage ht
    rw [← hst]
    exact e.map_target (htarget s hs)
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hc : Qt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (e ∘ η) t :=
      (he.contMDiffAt (e.open_source.mem_nhds (hsource t ht))).comp t (hη t ht)
    have hlin : Qv ℝ ∞ (fun z : ℝ × ℝ => L (z - p)) :=
      L.contDiff.comp (contDiff_id.sub contDiff_const)
    exact contMDiffAt_iff_contDiffAt.mp (hlin.contDiffAt.comp_contMDiffAt hc)
  · intro t ht
    obtain ⟨s, hs, hst⟩ := himage ht
    rw [aMW t s hs hst.symm]
    exact hs
  · intro t ht
    obtain ⟨s, hs, hst⟩ := himage ht
    rw [aMW t s hs hst.symm]
    exact hst.symm
  · intro t _ s hs ht
    exact aMW t s hs ht
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qc M] [Qk M] [Qo M]
  [T3Space M] [CompactSpace M]
  [Qh (Qa ℝ (Fin 2)) M] [Qi (𝓡 2) ∞ M]
omit [Qk M] [Qo M] [T3Space M] [CompactSpace M] in
theorem tfW (g : RiemannianMetric 2 M)
    (e : Qe (Qa ℝ (Fin 2)) M)
    (he0 : 0 ∈ e.source)
    (he : Qg (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qg (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    {f : M → ℝ} (hf : Qj ℝ ∞ (f ∘ e) 0)
    (hdf : fderiv ℝ (f ∘ e) 0 = 0) {a : ℝ} (ha : 0 < a)
    (agQ : ∀ v, fderiv ℝ (fderiv ℝ (f ∘ e)) 0 v v = a * ‖v‖ ^ 2)
    (hρ : g.zR e 0 = 1) {K : ℝ≥0} (hK : 1 < K) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball 0 r ⊆ e.source ∧
      ∀ v ∈ Metric.ball 0 r,
        a / (2 * K) * ‖v‖ ^ 2 ≤ f (e v) - f (e 0) ∧
        f (e v) - f (e 0) ≤ (a * K / 2) * ‖v‖ ^ 2 ∧
        (K : ℝ)⁻¹ ≤ g.zR e v ∧ g.zR e v ≤ K := by
  have hK0 : 0 < (K : ℝ) := zero_lt_one.trans hK
  let ε : ℝ := a * (1 - (K : ℝ)⁻¹)
  have hε : 0 < ε := mul_pos ha (sub_pos.mpr ((inv_lt_one₀ hK0).mpr hK))
  have nW : a - ε = a / K := by dsimp [ε]; ring
  have apz : a + ε ≤ a * K := by
    have h := sq_nonneg ((K : ℝ) - 1)
    have hi := mul_inv_cancel₀ hK0.ne'
    dsimp [ε]
    nlinarith [mul_nonneg ha.le h]
  have hdiff : e.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρc := (g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds he0)) (hdiff.mfderiv_injective he0)).1.continuousAt
  have hdensity : ∀ᶠ v in 𝓝 (0 : Qa ℝ (Fin 2)),
      (K : ℝ)⁻¹ ≤ g.zR e v ∧ g.zR e v ≤ K := by
    have hl : (K : ℝ)⁻¹ < g.zR e 0 := by
      rw [hρ]; exact (inv_lt_one₀ hK0).mpr hK
    have hu : g.zR e 0 < K := by rwa [hρ]
    filter_upwards [hρc.eventually (lt_mem_nhds hl), hρc.eventually (gt_mem_nhds hu)] with v hv hv'
    exact ⟨hv.le, hv'.le⟩
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds he0)
      ((Poincare.Analysis.tfU hf hdf agQ hε).and hdensity))
  refine ⟨r, hr, fun v hv => (hb hv).1, fun v hv => ?_⟩
  obtain ⟨_, ⟨hl, hu⟩, hρl, hρu⟩ := hb hv
  refine ⟨?_, ?_, hρl, hρu⟩
  · simpa only [nW, Function.comp_apply, div_mul_eq_mul_div,
      div_div, mul_comm (K : ℝ) 2] using hl
  · have h := mul_le_mul_of_nonneg_right apz (sq_nonneg ‖v‖)
    dsimp only [Function.comp_apply] at hu
    nlinarith
omit [CompactSpace M] in
theorem tfZ (g : RiemannianMetric 2 M)
    (e : Qe (Qa ℝ (Fin 2)) M)
    (he : Qg (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qg (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    {r s : ℝ} (hball : Metric.ball 0 r ⊆ e.source) (hs : s ≤ r)
    {K : ℝ≥0} (hK : 0 < K) (hρ : ∀ v ∈ Metric.ball 0 r,
      (K : ℝ)⁻¹ ≤ g.zR e v ∧ g.zR e v ≤ K) :
    (K : ℝ≥0∞)⁻¹ * volume (Metric.ball (0 : Qa ℝ (Fin 2)) s) ≤
        g.e6 (e '' Metric.ball 0 s) ∧
      g.e6 (e '' Metric.ball 0 s) ≤
        (K : ℝ≥0∞) * volume (Metric.ball (0 : Qa ℝ (Fin 2)) s) := by
  rw [g.cYg e he hei measurableSet_ball
    ((ball_subset_ball hs).trans hball)]
  have hl := setLIntegral_mono' (μ := volume) measurableSet_ball
    (fun v hv => ENNReal.ofReal_le_ofReal (hρ v (ball_subset_ball hs hv)).1)
  have hu := setLIntegral_mono' (μ := volume) measurableSet_ball
    (fun v hv => ENNReal.ofReal_le_ofReal (hρ v (ball_subset_ball hs hv)).2)
  constructor
  · simpa only [lintegral_const, Measure.restrict_apply_univ,
      ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < K from hK), ENNReal.ofReal_coe_nnreal] using hl
  · simpa only [lintegral_const, Measure.restrict_apply_univ,
      ENNReal.ofReal_coe_nnreal] using hu
theorem n68 (g : RiemannianMetric 2 M)
    (e : Qe (Qa ℝ (Fin 2)) M)
    (he : Qg (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qg (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    {r s : ℝ} (hball : Metric.ball 0 r ⊆ e.source) (hs : s ≤ r) (hs0 : 0 ≤ s)
    {K : ℝ≥0} (hK : 0 < K) (hρ : ∀ v ∈ Metric.ball 0 r,
      (K : ℝ)⁻¹ ≤ g.zR e v ∧ g.zR e v ≤ K) :
    (K : ℝ)⁻¹ * (s ^ 2 * Real.pi) ≤ (g.e6 (e '' Metric.ball 0 s)).toReal ∧
      (g.e6 (e '' Metric.ball 0 s)).toReal ≤ (K : ℝ) * (s ^ 2 * Real.pi) := by
  obtain ⟨hl, hu⟩ := g.tfZ e he hei hball hs hK hρ
  have hm : g.e6 (e '' Metric.ball 0 s) ≠ ⊤ := measure_ne_top _ _
  have j4 : (K : ℝ≥0∞) * volume (Metric.ball (0 : Qa ℝ (Fin 2)) s) ≠ ⊤ := by
    finiteness
  have hl' := ENNReal.toReal_mono hm hl
  have hu' := ENNReal.toReal_mono j4 hu
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal,
    EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs0,
    ENNReal.toReal_ofReal Real.pi_pos.le] at hl' hu'
  exact ⟨hl', hu'⟩
theorem s6Y (g : RiemannianMetric 2 M)
    (e : Qe (Qa ℝ (Fin 2)) M)
    (he0 : 0 ∈ e.source)
    (he : Qg (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qg (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    {f : M → ℝ} (hfc : Ql f) (hf : Qj ℝ ∞ (f ∘ e) 0)
    (hdf : fderiv ℝ (f ∘ e) 0 = 0) {a : ℝ} (ha : 0 < a)
    (agQ : ∀ v, fderiv ℝ (fderiv ℝ (f ∘ e)) 0 v v = a * ‖v‖ ^ 2)
    (hρ : g.zR e 0 = 1)
    (hmin : ∀ x, f (e 0) ≤ f x) (huniq : ∀ x, f x = f (e 0) → x = e 0)
    {K : ℝ≥0} (hK : 1 < K) :
    ∀ᶠ t in 𝓝[>] f (e 0),
      (2 * Real.pi / a) / (K : ℝ) ^ 2 ≤
          (g.e6 {x | f x < t}).toReal / (t - f (e 0)) ∧
        (g.e6 {x | f x < t}).toReal / (t - f (e 0)) ≤
          (K : ℝ) ^ 2 * (2 * Real.pi / a) := by
  have hK0 : 0 < (K : ℝ) := zero_lt_one.trans hK
  obtain ⟨r, hr, hball, hb⟩ := g.tfW e he0 he hei hf hdf ha agQ hρ hK
  have hU : e '' Metric.ball 0 r ∈ 𝓝 (e 0) :=
    e.image_mem_nhds he0 (Metric.ball_mem_nhds _ hr)
  have hloc := Poincare.Topology.tfV hfc hmin huniq hU
  have yT : ContinuousAt (fun t : ℝ => Real.sqrt (2 * K * (t - f (e 0)) / a)) (f (e 0)) := by
    fun_prop
  have cQ : ∀ᶠ t in 𝓝[>] f (e 0), Real.sqrt (2 * K * (t - f (e 0)) / a) < r :=
    (yT.eventually (gt_mem_nhds (by simpa using hr))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hloc, cQ, self_mem_nhdsWithin] with t tf0 e9c ht
  have hd : 0 < t - f (e 0) := sub_pos.mpr ht
  let u := Real.sqrt (2 * K * (t - f (e 0)) / a)
  let l := Real.sqrt (2 * (t - f (e 0)) / (a * K))
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 2 * K * (t - f (e 0)) / a := Real.sq_sqrt (by positivity)
  have hl2 : l ^ 2 = 2 * (t - f (e 0)) / (a * K) := Real.sq_sqrt (by positivity)
  have hlu : l ≤ u := by
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (mul_pos ha hK0) ha).mpr
    have hK1 : 1 ≤ (K : ℝ) ^ 2 := by have hk : (1 : ℝ) < K := hK; nlinarith
    nlinarith [mul_nonneg (mul_nonneg ha.le hd.le) (sub_nonneg.mpr hK1)]
  have hlr : l ≤ r := hlu.trans e9c.le
  have hul : (a / (2 * K)) * u ^ 2 = t - f (e 0) := by
    rw [hu2]; field_simp
  have hll : (a * K / 2) * l ^ 2 = t - f (e 0) := by
    rw [hl2]; field_simp
  have hinner : e '' Metric.ball 0 l ⊆ {x | f x < t} := by
    rintro _ ⟨v, hv, rfl⟩
    have hvn : ‖v‖ < l := by simpa only [Metric.mem_ball, dist_zero_right] using hv
    have dyC : ‖v‖ ^ 2 < l ^ 2 := (sq_lt_sq₀ (norm_nonneg _) hl0).mpr hvn
    have h := (hb v (Metric.ball_subset_ball hlr hv)).2.1
    have hstrict := mul_lt_mul_of_pos_left dyC (show 0 < a * K / 2 by positivity)
    rw [hll] at hstrict
    have hlt := h.trans_lt hstrict
    exact (sub_lt_sub_iff_right _).mp hlt
  have o9 : {x | f x < t} ⊆ e '' Metric.ball 0 u := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := tf0 hx
    refine ⟨v, ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) hu0).mp
    have h := (hb v hv).1
    have hlt : (a / (2 * K)) * ‖v‖ ^ 2 < (a / (2 * K)) * u ^ 2 := by
      rw [hul]; exact lt_of_le_of_lt h (by exact sub_lt_sub_right hx _)
    exact (mul_lt_mul_iff_right₀ (show 0 < a / (2 * K) by positivity)).mp hlt
  have tf1 := (g.n68 e he hei hball hlr hl0
    hK0 (fun v hv => (hb v hv).2.2)).1
  have tf2 := (g.n68 e he hei hball e9c.le hu0
    hK0 (fun v hv => (hb v hv).2.2)).2
  have jmv := ENNReal.toReal_mono (measure_ne_top g.e6 _) (measure_mono hinner)
  have cYj := ENNReal.toReal_mono (measure_ne_top g.e6 _) (measure_mono o9)
  constructor
  · apply (le_div_iff₀ hd).mpr
    have heq : (2 * Real.pi / a) / (K : ℝ) ^ 2 * (t - f (e 0)) =
        (K : ℝ)⁻¹ * (l ^ 2 * Real.pi) := by
      rw [hl2]; field_simp
    rw [heq]
    exact tf1.trans jmv
  · apply (div_le_iff₀ hd).mpr
    have heq : (K : ℝ) * (u ^ 2 * Real.pi) =
        (K : ℝ) ^ 2 * (2 * Real.pi / a) * (t - f (e 0)) := by
      rw [hu2]; ring
    exact (cYj.trans tf2).trans_eq heq
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qc M]
  [Qh (Qa ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qk M] [Qo M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
omit [T2Space M] in
theorem adtE (C : nJ g)
    {S : Set M} (hS : IsConnected S)
    (hin : (S ∩ C.carrier).Nonempty) (hout : (S \ C.carrier).Nonempty) :
    (S ∩ frontier C.carrier).Nonempty := by
  by_contra h
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS
  have hd : Disjoint S (frontier C.carrier) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
  have hclopen := isClopen_preimage_val C.rO hd.symm
  obtain ⟨x, hx, aJB⟩ := hin
  have heq := hclopen.eq_univ ⟨⟨x, hx⟩, aJB⟩
  obtain ⟨y, hy, aoF⟩ := hout
  apply aoF
  have hmem : (⟨y, hy⟩ : S) ∈ Subtype.val ⁻¹' C.carrier := by
    rw [heq]
    exact mem_univ _
  exact hmem
omit [T2Space M] in
theorem adtF (C D : nJ g)
    (hCD : C.carrier ⊆ D.carrier) {δ : ℝ≥0∞}
    (hsep : ∀ x ∈ frontier C.carrier, ∀ y ∉ D.carrier, δ ≤ g.edist x y)
    {p : M} (hp : p ∈ C.carrier) :
    (⨅ z ∈ C.carrierᶜ, g.edist p z) + δ ≤ ⨅ y ∈ D.carrierᶜ, g.edist p y := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  refine le_iInf fun y => le_iInf fun hy => ?_
  by_contra h
  have tO : Manifold.riemannianEDist (𝓡 3) p y <
      (⨅ z ∈ C.carrierᶜ, g.edist p z) + δ := lt_of_not_ge h
  obtain ⟨γ, h0, h1, hγ, uj⟩ := Manifold.exists_lt_of_riemannianEDist_lt tO
  have hconn : IsConnected (γ '' Icc (0 : ℝ) 1) :=
    (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).image γ hγ.continuousOn
  obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := C.adtE hconn
    ⟨p, ⟨0, by simp, h0⟩, hp⟩
    ⟨y, ⟨1, by simp, h1⟩, fun hc => hy (hCD hc)⟩
  have hout : γ t ∈ C.carrierᶜ := (C.rO.frontier_eq ▸ hz).2
  have hleft : (⨅ z ∈ C.carrierᶜ, g.edist p z) ≤
      Manifold.pathELength (𝓡 3) γ 0 t :=
    (iInf_le_of_le (γ t) (iInf_le _ hout)).trans
      (Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc_right ht.2)) h0 rfl ht.1)
  have hright : δ ≤ Manifold.pathELength (𝓡 3) γ t 1 :=
    (hsep (γ t) hz y hy).trans
      (Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc_left ht.1)) rfl h1 ht.2)
  exact (not_lt_of_ge ((add_le_add hleft hright).trans_eq
    (Manifold.pathELength_add ht.1 ht.2))) uj
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT
variable {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qk M] [Qo M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem d9.adtY (N N' : d9 g)
    (hpos : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ N'.carrier)
    (hneg : N'.region (-N'.epsilon⁻¹) (-N'.epsilon⁻¹ / 2) ⊆ N.carrier)
    (ars : N.carrier ∩ N'.carrier ⊆
      N.region (-N.epsilon⁻¹ / 2) N.epsilon⁻¹ ∩
        N'.region (-N'.epsilon⁻¹) (N'.epsilon⁻¹ / 2)) :
    closure (N'.region (-N'.epsilon⁻¹) (-N'.epsilon⁻¹ / 2)) \ N'.carrier ⊆
      N.carrier := by
  have h := N'.reversed.rWJ N.reversed
    (by simpa only [d9.b1u, d9.a26,
      d9.bkQ, neg_div] using hneg)
    (by simpa only [d9.b1u, d9.a26,
      d9.bkQ, neg_div, neg_neg] using hpos)
    (by simpa only [d9.b1u, d9.a26,
      d9.bkQ, neg_div, neg_neg, inter_comm] using ars)
  simpa only [d9.b1u, d9.a26,
    d9.bkQ, neg_div] using h
namespace aaz
end aaz
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Manifold Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qk M] [Qo M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem rWK {p x : M} {r : ℝ}
    (hp : p ∈ N.carrier) (hr : 0 ≤ r) (hrL : r < N.epsilon⁻¹)
    (mJ : |(N.dD p).2| ≤ r) (hx : x ∉ N.carrier) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * (N.epsilon⁻¹ - r)) ≤
      g.edist p x := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have xg : 0 ≤ N.scale * Real.sqrt (1 - N.epsilon) :=
    mul_nonneg N.iO.le (Real.sqrt_nonneg _)
  have hbound (s : ℝ) (hs : s ∈ Ioo r N.epsilon⁻¹) :
      ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * (s - r)) ≤
        g.edist p x := by
    by_contra h
    have hdist : Manifold.riemannianEDist (𝓡 3) p x <
        ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * (s - r)) :=
      lt_of_not_ge h
    obtain ⟨γ, hγ0, hγ1, hγ, uj, -, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hdist (show (0 : ℝ) < 1 by norm_num)
    have hleft : -N.epsilon⁻¹ < -s := neg_lt_neg hs.2
    have hstart : γ 0 ∈ N.region (-s) s := by
      rw [hγ0]
      exact ⟨hp, by linarith [(abs_le.mp mJ).1, hs.1],
        by linarith [(abs_le.mp mJ).2, hs.1]⟩
    have hout : γ 1 ∉ N.cO '' (univ ×ˢ Icc (-s) s) := by
      rw [hγ1]
      exact fun hmem => hx ((N.bPx hleft hs.2).mp hmem).1
    obtain ⟨t, ht, o7, fq, -⟩ := N.dCd
      (show (0 : ℝ) ≤ 1 by norm_num) hleft hs.2 hγ.continuous.continuousOn hstart hout
    have hvalue : s - r ≤ |(N.dD (γ t)).2 -
        (N.dD (γ 0)).2| := by
      rw [hγ0]
      have hb : |(N.dD (γ t)).2| = s := by
        rcases fq with hneg | hpos
        · rw [hneg, abs_neg, abs_of_nonneg (hr.trans hs.1.le)]
        · rw [hpos, abs_of_nonneg (hr.trans hs.1.le)]
      have adp := abs_sub_abs_le_abs_sub
        (N.dD (γ t)).2 (N.dD p).2
      rw [hb] at adp
      linarith
    have hax := (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hvalue xg)).trans
      (N.fTj ht.1.le hγ o7)
    have hmono : g.pathELength γ 0 t ≤ g.pathELength γ 0 1 :=
      Manifold.pathELength_mono le_rfl ht.2
    exact (not_lt_of_ge (hax.trans hmono)) uj
  have hclosed : IsClosed {s : ℝ |
      ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * (s - r)) ≤ g.edist p x} :=
    isClosed_le (ENNReal.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.sub continuous_const))) continuous_const
  have hclosure := hclosed.closure_subset_iff.mpr (show Ioo r N.epsilon⁻¹ ⊆
      {s : ℝ | ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * (s - r)) ≤
        g.edist p x} from hbound)
  rw [closure_Ioo hrL.ne] at hclosure
  exact hclosure ⟨hrL.le, le_rfl⟩
theorem l4V {p x : M}
    (hp : p ∈ N.region (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2))
    (hx : x ∉ N.carrier) :
    ENNReal.ofReal (N.scale * N.epsilon⁻¹ / 4) ≤ g.edist p x := by
  have hi := inv_pos.mpr N.epsilon_pos
  have hroot : (1 / 2 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith [N.aiJ])
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon), N.aiJ]
  have mJ : |(N.dD p).2| ≤ N.epsilon⁻¹ / 2 :=
    abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2.le⟩
  apply (ENNReal.ofReal_le_ofReal ?_).trans
    (N.rWK hp.1 (by positivity)
      (by linarith) mJ hx)
  have h := mul_le_mul_of_nonneg_left hroot (mul_nonneg N.iO.le hi.le)
  nlinarith
theorem adtZ {ι : Type*}
    (N : ι → d9 g) {epsilon : ℝ} (hε : ∀ i, (N i).epsilon = epsilon)
    {r : ℝ} (hr : 0 ≤ r) (hrL : r < epsilon⁻¹) :
    closure (⋃ i, (N i).region (-r) r) ⊆
      ⋃ i, (N i).carrier := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    let i₀ : ι := Classical.choice h
    let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
        (Qf (𝓡 3) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
    let : LocallyCompactSpace M :=
      ChartedSpace.locallyCompactSpace (Qa ℝ (Fin 3)) M
    intro x hx
    by_contra hout
    have hroot : 0 < Real.sqrt (1 - epsilon) := Real.sqrt_pos.mpr (by
      have cQ := (N i₀).aiJ
      rw [hε i₀] at cQ
      linarith)
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
    obtain ⟨ρ, hρ, hbound⟩ :=
      rWL (N i₀).connection epsilon hK
    have aao : 0 < ENNReal.ofReal (ρ * Real.sqrt (1 - epsilon) * (epsilon⁻¹ - r)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨p, a5s, adt0⟩ := mem_closure_iff_nhds.mp hx
      (Metric.eball x (ENNReal.ofReal (ρ * Real.sqrt (1 - epsilon) * (epsilon⁻¹ - r))) ∩ K)
      (inter_mem (Metric.eball_mem_nhds x aao) hxK)
    obtain ⟨i, hi⟩ := mem_iUnion.mp adt0
    have jg : ρ ≤ (N i).scale := hbound (N i) (hε i) ⟨p, hi.1, a5s.2⟩
    have hnot : x ∉ (N i).carrier := fun hxi => hout (mem_iUnion.mpr ⟨i, hxi⟩)
    have mJ : |((N i).dD p).2| ≤ r := abs_le.mpr ⟨hi.2.1.le, hi.2.2.le⟩
    have jG := (N i).rWK hi.1 hr
      (by rwa [hε i]) mJ hnot
    rw [hε i] at jG
    have hle : ENNReal.ofReal (ρ * Real.sqrt (1 - epsilon) * (epsilon⁻¹ - r)) ≤
        g.edist p x := by
      apply (ENNReal.ofReal_le_ofReal ?_).trans jG
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right jg hroot.le)
        (sub_nonneg.mpr hrL.le)
    exact (not_lt_of_ge hle) a5s.1
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem advt (A B : d9 g)
    (f : aZ → ℝ) (hf : Ql f)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    {s : ℝ} (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (r7 : range (fun q : aZ => B.cO (q, s)) =
      range (fun q => A.cO (q, f q)))
    (kH : ∀ x ∈ A.carrier ∩ B.carrier,
      s < (B.dD x).2 ↔
        f (A.dD x).1 < (A.dD x).2)
    (K : Set M) (r : ℝ) (hr : 0 < r)
    (ad6 : ∀ x ∈ A.carrier,
      f (A.dD x).1 - r < (A.dD x).2 →
      (A.dD x).2 ≤ f (A.dD x).1 → x ∈ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ B.carrier,
      s - δ < (B.dD x).2 →
      (B.dD x).2 ≤ s → x ∈ K := by
  let V := A.a9l (fun q => f q - r)
  have hV : IsOpen V := A.kyx _ (hf.sub continuous_const)
  have hc (q : aZ) : B.cO (q, s) ∈ V := by
    have hx : B.cO (q, s) ∈ range
        (fun q => A.cO (q, f q)) := r7 ▸ mem_range_self q
    have hx' := (A.dcq f hdom).mp hx
    exact ⟨hx'.1, by rw [hx'.2]; exact sub_lt_self _ hr⟩
  obtain ⟨δ, hδ, hδV⟩ := B.jEa hs V hV hc
  refine ⟨δ, hδ, ?_⟩
  intro x hx nW apz
  have habs : |(B.dD x).2 - s| < δ := abs_lt.mpr (by
    constructor <;> linarith)
  have hxV : x ∈ V := by
    have h := (hδV (B.dD x).1
      ((B.dD x).2 - s) habs).2
    have heq : s + ((B.dD x).2 - s) = (B.dD x).2 := by ring
    rw [heq, Prod.mk.eta, B.aif hx] at h
    exact h
  apply ad6 x hxV.1 hxV.2
  exact le_of_not_gt (fun h => apz.not_gt ((kH x ⟨hxV.1, hx⟩).mpr h))
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [T2Space M] {g : RiemannianMetric 3 M}
theorem advs (A B : d9 g)
    (f : aZ → ℝ)
    {s : ℝ} (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (hsq : s < -B.epsilon⁻¹ / 2)
    (hneg : B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier)
    (kH : ∀ x ∈ A.carrier ∩ B.carrier,
      s < (B.dD x).2 ↔
        f (A.dD x).1 < (A.dD x).2)
    (K S : Set M) (hK : Qm K)
    (cW : frontier K ⊆ S ∪ range (fun q : aZ => B.cO (q, s)))
    (kO : Disjoint B.carrier S)
    (j4 : Disjoint (A.a9l f) K) :
    Disjoint K (B.region s B.epsilon⁻¹) := by
  let X := B.region s B.epsilon⁻¹
  have hX : IsConnected X := B.aXh hs.1.le le_rfl hs.2
  have lsm : Disjoint X
      (S ∪ range (fun q : aZ => B.cO (q, s))) := by
    apply disjoint_left.mpr
    rintro x hx (hxS | ⟨q, rfl⟩)
    · exact disjoint_left.mp kO hx.1 hxS
    · have heq := congrArg Prod.snd
        (B.aib (z := (q, s)) ⟨mem_univ _, hs⟩)
      exact (ne_of_gt hx.2.1) heq
  have nZ : (X ∩ Kᶜ).Nonempty := by
    obtain ⟨x, hx⟩ := (B.aXh (a := s) (b := -B.epsilon⁻¹ / 2)
      hs.1.le (by linarith [inv_pos.mpr B.epsilon_pos]) hsq).1
    have hxA := hneg ⟨hx.1, hs.1.trans hx.2.1, hx.2.2⟩
    refine ⟨x, ⟨hx.1, hx.2.1, (B.aa3 x hx.1).2.2⟩, ?_⟩
    exact fun hxK => disjoint_left.mp j4
      ⟨hxA, (kH x ⟨hxA, hx.1⟩).mp hx.2.1⟩ hxK
  have hsub : X ⊆ Kᶜ := by
    apply hX.2.subset_of_closure_inter_subset hK.isClosed.isOpen_compl nZ
    rintro x ⟨hc, hx⟩
    by_contra hn
    have hb : x ∈ frontier Kᶜ :=
      ⟨hc, by rwa [hK.isClosed.isOpen_compl.interior_eq]⟩
    rw [frontier_compl] at hb
    exact disjoint_left.mp lsm hx (cW hb)
  exact disjoint_left.mpr (fun x hxK hxX => hsub hxX hxK)
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped ContDiff Manifold Topology
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type*} [Qc M]
  [Qh (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [T2Space M] {g : RiemannianMetric 3 M} (N : d9 g)
omit [T2Space M] in
theorem adu3
    (T : Qn CylModel (𝓡 3) e8 N.aeb ∞)
    (hfst : ∀ p : e8, (N.dD (T p)).1 = p.1)
    (b : ℝ) {r : ℝ} (hr : 0 < r)
    (axC : ∀ p : e8, |p.2| < r →
      N.dD (T p) = (p.1, b + p.2)) :
    ∀ q : aZ, StrictMono (fun t : ℝ => (N.dD (T (q, t))).2) := by
  intro q
  have hcont : Ql (fun t : ℝ => (N.dD (T (q, t))).2) :=
    continuous_snd.comp ((contMDiff_subtype_val.comp
      (N.exW.symm.contMDiff.comp T.contMDiff)).continuous.comp
        (continuous_const.prodMk continuous_id))
  have hinj : Function.Injective (fun t : ℝ => (N.dD (T (q, t))).2) := by
    intro s t hst
    have jU : N.dD (T (q, s)) = N.dD (T (q, t)) :=
      Prod.ext ((hfst (q, s)).trans (hfst (q, t)).symm) hst
    have heq := T.injective (N.exW.symm.injective (Subtype.ext jU))
    exact congrArg Prod.snd heq
  rcases hcont.strictMono_of_inj hinj with hmono | hanti
  · exact hmono
  · have hzero : (N.dD (T (q, 0))).2 = b := by
      simpa only [add_zero] using congrArg Prod.snd (axC (q, 0) (by simpa using hr))
    have kF : (N.dD (T (q, r / 2))).2 = b + r / 2 :=
      congrArg Prod.snd (axC (q, r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith))
    have h := hanti (half_pos hr)
    dsimp only at h
    rw [hzero, kF] at h
    linarith
theorem jXC (U : Opens M) (hNU : N.carrier ⊆ U)
    (D : Qn CylModel (𝓡 3) e8 U ∞)
    (T : Qn CylModel (𝓡 3) e8 N.aeb ∞)
    (b : ℝ) (hb : b ∈ Ioo (-N.epsilon⁻¹) 0)
    (alI : ∀ p : e8, p.2 ≤ 0 → (D p : M) = T p)
    (hfst : ∀ p : e8, (N.dD (T p)).1 = p.1)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (axC : ∀ p : e8, |p.2| < r₀ →
      N.dD (T p) = (p.1, b + p.2)) :
    ∃ (D' : Qn CylModel (𝓡 3) e8 U ∞) (r : ℝ),
      0 < r ∧
      (∀ p : e8, |p.2| < r → (D' p : M) = N.cO p) ∧
      (fun p : e8 => (D' p : M)) '' {p | p.2 ≤ 0} =
        {x : M | x ∈ N.carrier ∧ (N.dD x).2 ≤ 0} := by
  have hmono := N.adu3 T hfst b hr₀ axC
  let η := min (r₀ / 4) ((b + N.epsilon⁻¹) / 4)
  have hη : 0 < η := lt_min (by positivity) (by linarith [hb.1])
  have hηr : η < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hηb : η ≤ (b + N.epsilon⁻¹) / 4 := min_le_right _ _
  let c := b - η
  have hc : c ∈ Ioo (-N.epsilon⁻¹) 0 := by
    dsimp [c]
    constructor <;> linarith [hb.1, hb.2]
  have j8 (q : aZ) : N.dD (T (q, -η)) = (q, c) := by
    simpa only [c, sub_eq_add_neg] using axC (q, -η)
      (by simpa only [abs_neg, abs_of_pos hη] using hηr)
  let τ : Qn CylModel CylModel e8 e8 ∞ := {
    toFun := fun p => (p.1, p.2 - η)
    invFun := fun p => (p.1, p.2 + η)
    left_inv := fun p => by simp only [sub_add_cancel, Prod.eta]
    right_inv := fun p => by simp only [add_sub_cancel_right, Prod.eta]
    contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)
    contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const) }
  let D₀ := τ.trans D
  have adu4 : (fun p : e8 => (D₀ p : M)) '' {p | p.2 ≤ 0} =
      {x : M | x ∈ N.carrier ∧ (N.dD x).2 ≤ c} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      change p.2 ≤ 0 at hp
      have hpt : (τ p).2 ≤ 0 := by change p.2 - η ≤ 0; linarith
      change (D (τ p) : M) ∈ _
      rw [alI (τ p) hpt]
      refine ⟨(T (τ p)).property, ?_⟩
      have h := (hmono p.1).monotone (show p.2 - η ≤ -η by linarith)
      rw [j8] at h
      exact h
    · intro hx
      let z := T.symm ⟨x, hx.1⟩
      have hTz : (T z : M) = x := congrArg Subtype.val (T.apply_symm_apply _)
      have hz : z.2 ≤ -η := by
        apply (hmono z.1).le_iff_le.mp
        rw [j8]
        simpa only [Prod.eta, hTz] using hx.2
      let p : e8 := (z.1, z.2 + η)
      have hτp : τ p = z := by
        change (z.1, z.2 + η - η) = z
        simp only [add_sub_cancel_right, Prod.eta]
      refine ⟨p, (show z.2 + η ≤ 0 by linarith), ?_⟩
      change (D (τ p) : M) = x
      rw [hτp, alI z (by linarith)]
      exact hTz
  have hi := inv_pos.mpr N.epsilon_pos
  obtain ⟨ρ, A, hρ, adu5, mx3, iaN⟩ := N.pbs
    (show c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from ⟨hc.1, hc.2.trans hi⟩)
    (show (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from ⟨neg_neg_of_pos hi, hi⟩) hc.2
  let AU := A.izi U hNU adu5
  let D' := D₀.trans AU
  let r := min (η / 2) (min ((r₀ - η) / 2) ρ)
  have hr : 0 < r := lt_min (half_pos hη) (lt_min (by linarith) hρ)
  refine ⟨D', r, hr, ?_, ?_⟩
  · intro p hp
    have hpη : |p.2| < η / 2 := hp.trans_le (min_le_left _ _)
    have hpr : |p.2| < (r₀ - η) / 2 :=
      hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hpρ : |p.2| < ρ := hp.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hpt : (τ p).2 ≤ 0 := by
      change p.2 - η ≤ 0
      linarith [le_abs_self p.2]
    have dyQ : |(τ p).2| < r₀ := by
      change |p.2 - η| < r₀
      have hbound := abs_sub_le p.2 0 η
      simp only [sub_zero, zero_sub, abs_neg, abs_of_pos hη] at hbound
      linarith
    have rW0 : N.dD (T (τ p)) = (p.1, c + p.2) := by
      rw [axC (τ p) dyQ]
      refine Prod.ext ?_ ?_
      · rfl
      · change b + (p.2 - η) = c + p.2
        dsimp [c]
        ring
    have hz : (p.1, c + p.2) ∈ N.acG :=
      rW0 ▸ N.aa3 (T (τ p)) (T (τ p)).property
    have adu7 : (T (τ p) : M) = N.cO (p.1, c + p.2) := by
      rw [← rW0]
      exact (N.aif (T (τ p)).property).symm
    change A (D (τ p)) = N.cO p
    rw [alI (τ p) hpt, adu7, mx3 _ hz (by simpa only [add_sub_cancel_left] using hpρ)]
    congr 1
    refine Prod.ext ?_ ?_
    · rfl
    · dsimp
      ring
  · change (A ∘ (fun p : e8 => (D₀ p : M))) '' {p | p.2 ≤ 0} = _
    rw [image_comp, adu4, iaN]
end PoincareMT.d9
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E3 := Qa Real (Fin 3)
theorem j7H
    {v : E3} (hv : ‖v‖ = 1) (c s : Real) (hs : s ≠ 0)
    (A : Qn 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    {a : Real} (ha : 0 < a) (ha1 : a < 1) :
    ∃ φ : Real ≃ₘ[Real] Real, StrictMono φ ∧
      (∀ t, t ≤ (1+a)/2 → φ t = t-a) ∧
      (∀ t, 1 ≤ t → φ t = t) ∧
      ∃ F : Qn (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y : E3, F y = (c+s*a+s*φ ((inner Real v y-c)/s)) • v +
          ((Hemisphere.Plane v).orthogonalProjectionOnto y : E3)) ∧
        (∀ y : E3, (Hemisphere.Plane v).orthogonalProjectionOnto (F y) =
          (Hemisphere.Plane v).orthogonalProjectionOnto y) ∧
        (∀ y : E3, (inner Real v y-c)/s ≤ (1+a)/2 → F y = y) ∧
        (∀ y : E3, 1 ≤ (inner Real v y-c)/s → F y = y+(s*a) • v) ∧
        F '' ((agE hv c s hs A '' ah3 v) ∩
          {y : E3 | a ≤ (inner Real v y-c)/s}) =
            agE hv (c+s*a) s hs A '' ah3 v := by
  obtain ⟨φ, hmono, nW, tW⟩ := eZb.zQ6 ha ha1
  have hzero : φ a = 0 := by rw [nW a (by linarith)]; ring
  let G := eZb.eAC hv φ
  let L := agE hv c s hs A
  let L' := agE hv (c+s*a) s hs A
  let F := (L.symm.trans G).trans L'
  have hFL (z : E3) : F (L z) = L' (G z) := by
    change L' (G (L.symm (L z))) = _
    rw [L.symm_apply_apply]
  have hnorm (z : E3) : (inner Real v (L z)-c)/s = inner Real v z := by
    change (inner Real v (agE hv c s hs A z)-c)/s = _
    rw [bKP, add_sub_cancel_left, mul_div_cancel_left₀ _ hs]
  have hpoint (y : E3) : F y = (c+s*a+s*φ ((inner Real v y-c)/s)) • v +
      ((Hemisphere.Plane v).orthogonalProjectionOnto y : E3) := by
    obtain ⟨z, rfl⟩ := L.surjective y
    change F (L z) = (c+s*a+s*φ ((inner Real v (L z)-c)/s)) • v +
      ((Hemisphere.Plane v).orthogonalProjectionOnto (L z) : E3)
    rw [hFL, hnorm]
    change agE hv (c+s*a) s hs A (eZb.eAC hv φ z) = _
    rw [bgG, eZb.mv0,
      eZb.qyu]
    rw [show (Hemisphere.Plane v).orthogonalProjectionOnto (L z) =
      A ((Hemisphere.Plane v).orthogonalProjectionOnto z) from
        dxg hv c s hs A z]
  refine ⟨φ, hmono, nW, tW, F, hpoint, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [hpoint]
    simp [Hemisphere.Plane,
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
  · intro y hy
    rw [hpoint, nW _ hy]
    have hh : c+s*a+s*((inner Real v y-c)/s-a) = inner Real v y := by
      field_simp
      ring
    rw [hh]
    exact (aDg hv).apply_symm_apply y
  · intro y hy
    rw [hpoint, tW _ hy]
    have hh : c+s*a+s*((inner Real v y-c)/s) = inner Real v y+s*a := by
      field_simp
      ring
    rw [hh, add_smul]
    have hsplit : inner Real v y • v +
        ((Hemisphere.Plane v).orthogonalProjectionOnto y : E3) = y :=
      (aDg hv).apply_symm_apply y
    calc
      _ = (inner Real v y • v +
          ((Hemisphere.Plane v).orthogonalProjectionOnto y : E3)) + (s*a) • v := by abel
      _ = y + (s*a) • v := by rw [hsplit]
  · have hsource : (L '' ah3 v) ∩
        {y : E3 | a ≤ (inner Real v y-c)/s} =
        L '' (ah3 v ∩ {z : E3 | a ≤ inner Real v z}) := by
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, ht⟩
        have ht' : a ≤ (inner Real v (L z)-c)/s := ht
        rw [hnorm] at ht'
        exact ⟨z, ⟨hz, ht'⟩, rfl⟩
      · rintro ⟨z, ⟨hz, ht⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, by change a ≤ (inner Real v (L z)-c)/s; rw [hnorm]; exact ht⟩
    change F '' ((L '' ah3 v) ∩ _) = L' '' ah3 v
    rw [hsource, ← image_comp, show F ∘ L = L' ∘ G from funext hFL, image_comp]
    rw [eZb.zQ7 hv ha ha1 φ hmono hzero tW]
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
open Saddle.Wall.Smoothing.Exterior.af4
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem zNY
    {v : E3} (hv : ‖v‖ = 1) (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2)
    (r₀ r₁ : S2 → Real)
    (hr₀ : Qq (𝓡 2) 𝓘(Real, Real) ∞ r₀)
    (hr₁ : Qq (𝓡 2) 𝓘(Real, Real) ∞ r₁)
    (cqN : ∀ p, 0 < r₀ p) (hpos₁ : ∀ p, 0 < r₁ p)
    {ε : Real} (hε : 0 < ε)
    (heq : ∀ p : S2, inner Real v (p : E3) ∈ Icc (-ε) 0 → r₀ p = r₁ p) :
    ∃ (η : Real) (F : Qn (𝓡 3) (𝓡 3) E3 E3 ∞),
      0 < η ∧ (∀ x, -η ≤ inner Real v x → F x = x) ∧
      (∃ K : Set E3, Qm K ∧ ∀ x ∉ K, F x = x) ∧
      ∀ p : S2, inner Real v (p : E3) ≤ 0 →
        F (r₀ p • (p : E3)) = r₁ p • (p : E3) := by
  let R := (Hemisphere.Plane v).reflection
  have hRh (x : E3) : inner Real v (R x) = -inner Real v x := by
    have hR : R x = x - (2 * inner Real v x) • v := by
      change (Real ∙ v)ᗮ.reflection x = _
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hv]
      module
    rw [hR]
    simp [inner_sub_right, inner_smul_right, hv]
    ring
  let P := (dHa hv J).trans R.toContinuousLinearEquiv.toDiffeomorph
  have hPn (x : E3) : ‖P x‖ = ‖x‖ := by
    change ‖R (dHa hv J x)‖ = _
    rw [R.norm_map, zMJ]
  have hPh (x : E3) : inner Real v (P x) = -x 2 := by
    change inner Real v (R (dHa hv J x)) = _
    rw [hRh, zMI]
  have hPs (s : Real) (x : E3) : P (s • x) = s • P x := by
    change R (dHa hv J (s • x)) = _
    rw [zMK, map_smul]
    rfl
  let f : S2 → S2 := fun p => ⟨P p, by rw [mem_sphere_zero_iff_norm, hPn, norm_eq_of_mem_sphere]⟩
  have hf : Qq (𝓡 2) (𝓡 2) ∞ f :=
    (P.contMDiff.comp (fun p => contMDiff_coe_sphere (n := 2) p)).codRestrict_sphere _
  obtain ⟨η, E, hη, hfix, ⟨K, hK, cDa⟩, hmap⟩ :=
    zMM (r₀ ∘ f) (r₁ ∘ f)
      (hr₀.comp hf) (hr₁.comp hf) (fun p => cqN (f p)) (fun p => hpos₁ (f p)) hε
      (fun p hp => heq (f p) (by change inner Real v (P p) ∈ _; rw [hPh]; constructor <;> linarith [hp.1, hp.2]))
  let F := (P.symm.trans E).trans P
  refine ⟨η, F, hη, ?_, ⟨P '' K, hK.image P.continuous, ?_⟩, ?_⟩
  · intro x hx
    have hh := hPh (P.symm x)
    rw [P.apply_symm_apply] at hh
    change P (E (P.symm x)) = x
    rw [hfix _ (by linarith), P.apply_symm_apply]
  · intro x hx
    have hn : P.symm x ∉ K := fun h => hx ⟨P.symm x, h, P.apply_symm_apply x⟩
    change P (E (P.symm x)) = x
    rw [cDa _ hn, P.apply_symm_apply]
  · intro p hp
    let q : S2 := ⟨P.symm p, by
      rw [mem_sphere_zero_iff_norm, ← hPn, P.apply_symm_apply, norm_eq_of_mem_sphere]⟩
    have hfp : f q = p := Subtype.ext (P.apply_symm_apply p)
    have hh := hPh q
    have hPq : P q = p := P.apply_symm_apply p
    rw [hPq] at hh
    have hm := hmap q (by linarith)
    simp only [Function.comp_apply, hfp] at hm
    have hpre : P.symm (r₀ p • (p : E3)) = r₀ p • (q : E3) := by
      apply P.injective
      change P (P.symm (r₀ p • (p : E3))) = P (r₀ p • (q : E3))
      rw [P.apply_symm_apply, hPs, hPq]
    change P (E (P.symm (r₀ p • (p : E3)))) = _
    rw [hpre, hm, hPs, hPq]
theorem zNZ
    {v : E3} (hv : ‖v‖ = 1) (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2) :
    ∃ (η : Real) (F : Qn (𝓡 3) (𝓡 3) E3 E3 ∞),
      0 < η ∧ (∀ x, -η ≤ inner Real v x → F x = x) ∧
      (∃ K : Set E3, Qm K ∧ ∀ x ∉ K, F x = x) ∧
      F '' f3I v =
        (fun p : S2 => aKu v p • (p : E3)) ''
          {p | inner Real v (p : E3) ≤ 0} := by
  obtain ⟨η, F, hη, hfix, hsupport, hmap⟩ :=
    zNY hv J
      (dG9 v) (aKu v)
      (qur hv) (gOv v)
      (qum hv) (ciu v)
      (show (0 : Real) < 1 / 4 by norm_num) (fun p hp => by
        rw [qup p ⟨by linarith [hp.1], by linarith [hp.2]⟩,
          gOu v p (abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩)])
  refine ⟨η, F, hη, hfix, hsupport, ?_⟩
  rw [← quC hv, image_image]
  exact image_congr hmap
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
private theorem zTm
    {X ι : Type*} [Qc X] {U : ι → Set X}
    (hopen : ∀ i, IsOpen (U i)) (hdisj : Pairwise (Disjoint on U))
    (hcover : ⋃ i, U i = univ) (i : ι) : IsClopen (U i) := by
  refine ⟨?_, hopen i⟩
  rw [← isOpen_compl_iff]
  have heq : (U i)ᶜ = ⋃ j : {j : ι // j ≠ i}, U j.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hcover x
      have hji : j ≠ i := by rintro rfl; exact hx hj
      exact mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩
    · intro hx hi
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact disjoint_left.mp (hdisj j.property) hj hi
  rw [heq]
  exact isOpen_iUnion fun j => hopen j.val
private theorem zTn
    {X : Type*} [Qc X] (p : X) {U V : Set X}
    (hC : IsOpen (connectedComponent p)) (hU : IsOpen U) (hV : IsOpen V)
    (hCU : Disjoint (connectedComponent p) U) (hCV : Disjoint (connectedComponent p) V)
    (hUV : Disjoint U V) (hcover : connectedComponent p ∪ U ∪ V = univ) :
    IsClopen U ∧ IsClopen V ∧
      (∀ x, x ∉ connectedComponent p →
        Xor (connectedComponent x ⊆ U) (connectedComponent x ⊆ V)) ∧
      ∃ E : ConnectedComponents X ≃ Option (ConnectedComponents U ⊕ ConnectedComponents V),
        E (ConnectedComponents.mk p) = none ∧
        (∀ x : U, E (ConnectedComponents.mk x.val) =
          some (Sum.inl (ConnectedComponents.mk x))) ∧
        ∀ x : V, E (ConnectedComponents.mk x.val) =
          some (Sum.inr (ConnectedComponents.mk x)) := by
  let W : Option Bool → Set X
    | none => connectedComponent p
    | some false => U
    | some true => V
  have amu (i : Option Bool) : IsOpen (W i) := by
    rcases i with _ | (_ | _) <;> assumption
  have dsv : Pairwise (Disjoint on W) := by
    intro i j hij
    rcases i with _ | (_ | _) <;> rcases j with _ | (_ | _)
      <;> try exact (hij rfl).elim
    all_goals
      first
      | exact hCU
      | exact hCU.symm
      | exact hCV
      | exact hCV.symm
      | exact hUV
      | exact hUV.symm
  have b2P : ⋃ i, W i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    rcases hcover.symm ▸ mem_univ x with (hc | hu) | hv
    · exact ⟨none, hc⟩
    · exact ⟨some false, hu⟩
    · exact ⟨some true, hv⟩
  have dfo := zTm amu dsv b2P
  have hUc : IsClopen U := dfo (some false)
  have hVc : IsClopen V := dfo (some true)
  let : ConnectedSpace (W none) := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : Unique (ConnectedComponents (W none)) := (nonempty_unique _).some
  let Q : (Σ i, ConnectedComponents (W i)) ≃
      Option (ConnectedComponents U ⊕ ConnectedComponents V) := {
    toFun := fun z => match z with
      | ⟨none, _⟩ => none
      | ⟨some false, y⟩ => some (Sum.inl y)
      | ⟨some true, y⟩ => some (Sum.inr y)
    invFun := fun z => match z with
      | none => ⟨none, default⟩
      | some (Sum.inl y) => ⟨some false, y⟩
      | some (Sum.inr y) => ⟨some true, y⟩
    left_inv := by
      rintro ⟨i, y⟩
      rcases i with _ | (_ | _)
      · exact congrArg (fun z : ConnectedComponents (W none) =>
          (⟨none, z⟩ : Σ i, ConnectedComponents (W i)))
          (Subsingleton.elim _ _)
      · rfl
      · rfl
    right_inv := by rintro (_ | (y | y)) <;> rfl }
  let E := (ConnectedComponents.equivOfIsClopen dfo dsv b2P).trans Q
  refine ⟨hUc, hVc, ?_, E, ?_, ?_, ?_⟩
  · intro x hx
    have hmem : x ∈ U ∨ x ∈ V := by
      have := hcover.symm ▸ mem_univ x
      rcases this with (hc | hu) | hv
      · exact (hx hc).elim
      · exact Or.inl hu
      · exact Or.inr hv
    have hnot (hxu : connectedComponent x ⊆ U) (hxv : connectedComponent x ⊆ V) : False :=
      disjoint_left.mp hUV (hxu mem_connectedComponent) (hxv mem_connectedComponent)
    rcases hmem with hxu | hxv
    · exact Or.inl ⟨hUc.connectedComponent_subset hxu, fun hxv =>
        hnot (hUc.connectedComponent_subset hxu) hxv⟩
    · exact Or.inr ⟨hVc.connectedComponent_subset hxv, fun hxu =>
        hnot hxu (hVc.connectedComponent_subset hxv)⟩
  · change Q (ConnectedComponents.equivOfIsClopen dfo dsv b2P
      (ConnectedComponents.mk p)) = none
    rw [ConnectedComponents.equivOfIsClopen_mk (i := none) dfo dsv b2P p
      (show p ∈ W none from mem_connectedComponent)]
    rfl
  · intro x
    change Q (ConnectedComponents.equivOfIsClopen dfo dsv b2P
      (ConnectedComponents.mk x.val)) = _
    rw [ConnectedComponents.equivOfIsClopen_mk (i := some false) dfo dsv b2P x.val
      (show x.val ∈ W (some false) from x.property)]
    rfl
  · intro x
    change Q (ConnectedComponents.equivOfIsClopen dfo dsv b2P
      (ConnectedComponents.mk x.val)) = _
    rw [ConnectedComponents.equivOfIsClopen_mk (i := some true) dfo dsv b2P x.val
      (show x.val ∈ W (some true) from x.property)]
    rfl
theorem zTo
    {h : S2 → Real} {c ε a : Real} (ha : 0 < a) (haε : a < ε)
    (T : OpenPartialHomeomorph (S1 × Real) S2)
    (hsource : T.source = univ ×ˢ Ioo (-ε) ε)
    (ju : ∀ q t, t ∈ Ioo (-ε) ε → h (T (q, t)) = c + t)
    (p : S2) (hp : h p = c)
    (hcenter : range (fun q : S1 => T (q, 0)) = connectedComponentIn (h ⁻¹' {c}) p)
    (ap9 apw : OpenPartialHomeomorph E2 S2)
    (dWr : closedBall 0 1 ⊆ ap9.source) (dsj : closedBall 0 1 ⊆ apw.source)
    (hdisjoint : Disjoint (ap9 '' closedBall 0 1) (apw '' closedBall 0 1))
    (abC : T '' (univ ×ˢ Icc (-a) a) =
      (ap9 '' ball 0 1 ∪ apw '' ball 0 1)ᶜ) :
    let L := h ⁻¹' {c}
    let bge : Set L := Subtype.val ⁻¹' (ap9 '' ball 0 1)
    let bBf : Set L := Subtype.val ⁻¹' (apw '' ball 0 1)
    L \ connectedComponentIn L p =
      (L ∩ ap9 '' ball 0 1) ∪ (L ∩ apw '' ball 0 1) ∧
      IsClopen bge ∧ IsClopen bBf ∧
      (∀ x : L, x ∉ connectedComponent (⟨p, hp⟩ : L) →
        Xor (connectedComponent x ⊆ bge) (connectedComponent x ⊆ bBf)) ∧
      ∃ E : ConnectedComponents L ≃
          Option (ConnectedComponents bge ⊕ ConnectedComponents bBf),
        E (ConnectedComponents.mk (⟨p, hp⟩ : L)) = none ∧
        (∀ x : bge, E (ConnectedComponents.mk x.val) =
          some (Sum.inl (ConnectedComponents.mk x))) ∧
        ∀ x : bBf, E (ConnectedComponents.mk x.val) =
          some (Sum.inr (ConnectedComponents.mk x)) := by
  let L := h ⁻¹' {c}
  let pL : L := ⟨p, hp⟩
  let U : Set L := Subtype.val ⁻¹' (ap9 '' ball 0 1)
  let V : Set L := Subtype.val ⁻¹' (apw '' ball 0 1)
  have hε : 0 < ε := ha.trans haε
  have hzero : (0 : Real) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hC : (Subtype.val : L → S2) ⁻¹' range (fun q : S1 => T (q, 0)) =
      connectedComponent pL := by
    rw [hcenter, connectedComponentIn_eq_image (show p ∈ h ⁻¹' {c} from hp),
      preimage_image_eq _ Subtype.val_injective]
  have d77 (x : L) : x ∈ connectedComponent pL ↔
      x.val ∈ connectedComponentIn L p := by
    rw [← hC, hcenter]
    rfl
  have htarget : (Subtype.val : L → S2) ⁻¹' range (fun q : S1 => T (q, 0)) =
      Subtype.val ⁻¹' T.target := by
    ext x
    constructor
    · rintro ⟨q, hq⟩
      change x.val ∈ T.target
      rw [← hq]
      exact T.map_source (hsource ▸ ⟨mem_univ _, hzero⟩)
    · intro hx
      have hz := T.map_target hx
      rw [hsource] at hz
      have ht : (T.symm x.val).2 = 0 := by
        have heq := ju (T.symm x.val).1 (T.symm x.val).2 hz.2
        change h (T (T.symm x.val)) = c + (T.symm x.val).2 at heq
        rw [T.right_inv hx] at heq
        have bEx : h x.val = c := x.property
        linarith
      refine ⟨(T.symm x.val).1, ?_⟩
      have heq : ((T.symm x.val).1, 0) = T.symm x.val := Prod.ext rfl ht.symm
      change T ((T.symm x.val).1, 0) = x.val
      rw [heq, T.right_inv hx]
  have hCopen : IsOpen (connectedComponent pL) := by
    rw [← hC, htarget]
    exact T.open_target.preimage continuous_subtype_val
  have hU : IsOpen U :=
    (ap9.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans dWr)).preimage
      continuous_subtype_val
  have hV : IsOpen V :=
    (apw.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans dsj)).preimage
      continuous_subtype_val
  have mwK (x : L) : x.val ∈ T '' (univ ×ˢ Icc (-a) a) ↔
      x ∈ connectedComponent pL := by
    rw [← hC]
    constructor
    · rintro ⟨⟨q, t⟩, ht, hTx⟩
      have htε : t ∈ Ioo (-ε) ε := ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
      have heq := ju q t htε
      rw [hTx] at heq
      have bEx : h x.val = c := x.property
      have ht0 : t = 0 := by linarith
      exact ⟨q, ht0 ▸ hTx⟩
    · rintro ⟨q, hq⟩
      exact ⟨(q, 0), ⟨mem_univ _, ⟨by linarith, ha.le⟩⟩, hq⟩
  have hCU : Disjoint (connectedComponent pL) U := by
    apply disjoint_left.mpr
    intro x hx hu
    have hs := (mwK x).mpr hx
    rw [abC] at hs
    exact hs (Or.inl hu)
  have hCV : Disjoint (connectedComponent pL) V := by
    apply disjoint_left.mpr
    intro x hx hv
    have hs := (mwK x).mpr hx
    rw [abC] at hs
    exact hs (Or.inr hv)
  have hUV : Disjoint U V := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp hdisjoint
      (image_mono ball_subset_closedBall hx) (image_mono ball_subset_closedBall hy)
  have hcover : connectedComponent pL ∪ U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ connectedComponent pL
    · exact Or.inl (Or.inl hx)
    · have hnot : x.val ∉ T '' (univ ×ˢ Icc (-a) a) := fun hs => hx ((mwK x).mp hs)
      rw [abC] at hnot
      rcases not_not.mp hnot with hu | hv
      · exact Or.inl (Or.inr hu)
      · exact Or.inr hv
  refine ⟨?_, zTn pL hCopen hU hV hCU hCV hUV hcover⟩
  ext x
  constructor
  · rintro ⟨hx, hxc⟩
    have hc : (⟨x, hx⟩ : L) ∈ connectedComponent pL ∪ U ∪ V := hcover.symm ▸ mem_univ _
    rcases hc with (hc | hu) | hv
    · exact (hxc ((d77 ⟨x, hx⟩).mp hc)).elim
    · exact Or.inl ⟨hx, hu⟩
    · exact Or.inr ⟨hx, hv⟩
  · rintro (⟨hx, hu⟩ | ⟨hx, hv⟩)
    · exact ⟨hx, fun hc => disjoint_left.mp hCU ((d77 ⟨x, hx⟩).mpr hc) hu⟩
    · exact ⟨hx, fun hc => disjoint_left.mp hCV ((d77 ⟨x, hx⟩).mpr hc) hv⟩
theorem zTg
    {h : S2 → Real} {c ε a : Real} (ha : 0 < a) (haε : a < ε)
    (T : OpenPartialHomeomorph (S1 × Real) S2)
    (hsource : T.source = univ ×ˢ Ioo (-ε) ε)
    (ju : ∀ q t, t ∈ Ioo (-ε) ε → h (T (q, t)) = c + t)
    (p : S2) (hp : h p = c)
    (hcenter : range (fun q : S1 => T (q, 0)) = connectedComponentIn (h ⁻¹' {c}) p)
    (ap9 apw : OpenPartialHomeomorph E2 S2)
    (dWr : closedBall 0 1 ⊆ ap9.source) (dsj : closedBall 0 1 ⊆ apw.source)
    (hdisjoint : Disjoint (ap9 '' closedBall 0 1) (apw '' closedBall 0 1))
    (abC : T '' (univ ×ˢ Icc (-a) a) =
      (ap9 '' ball 0 1 ∪ apw '' ball 0 1)ᶜ)
    [Finite (ConnectedComponents (h ⁻¹' {c}))] :
    let L := h ⁻¹' {c}
    let bge : Set L := Subtype.val ⁻¹' (ap9 '' ball 0 1)
    let bBf : Set L := Subtype.val ⁻¹' (apw '' ball 0 1)
    Finite (ConnectedComponents bge) ∧ Finite (ConnectedComponents bBf) ∧
      Nat.card (ConnectedComponents bge) + Nat.card (ConnectedComponents bBf) + 1 =
        Nat.card (ConnectedComponents L) ∧
      Nat.card (ConnectedComponents bge) + Nat.card (ConnectedComponents bBf) <
        Nat.card (ConnectedComponents L) := by
  let L := h ⁻¹' {c}
  let U : Set L := Subtype.val ⁻¹' (ap9 '' ball 0 1)
  let V : Set L := Subtype.val ⁻¹' (apw '' ball 0 1)
  obtain ⟨_, _, _, _, E, _⟩ := zTo ha haε T hsource ju
    p hp hcenter ap9 apw dWr dsj hdisjoint abC
  let : Finite (Option (ConnectedComponents U ⊕ ConnectedComponents V)) :=
    Finite.of_equiv (ConnectedComponents L) E
  let : Finite (ConnectedComponents U ⊕ ConnectedComponents V) :=
    Finite.of_injective (fun x : ConnectedComponents U ⊕ ConnectedComponents V => some x)
      (Option.some_injective _)
  let : Finite (ConnectedComponents U) := Finite.of_injective
    (Sum.inl : ConnectedComponents U → ConnectedComponents U ⊕ ConnectedComponents V)
    Sum.inl_injective
  let : Finite (ConnectedComponents V) := Finite.of_injective
    (Sum.inr : ConnectedComponents V → ConnectedComponents U ⊕ ConnectedComponents V)
    Sum.inr_injective
  have heq : Nat.card (ConnectedComponents U) + Nat.card (ConnectedComponents V) + 1 =
      Nat.card (ConnectedComponents L) := by
    simpa only [Finite.card_option, Nat.card_sum] using (Nat.card_congr E).symm
  refine ⟨inferInstance, inferInstance, heq, ?_⟩
  change Nat.card (ConnectedComponents U) + Nat.card (ConnectedComponents V) <
    Nat.card (ConnectedComponents L)
  omega
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Reverse
open Poincare.Geometry.Euclidean
private abbrev E3 := Qa Real (Fin 3)
theorem qzJ
    {v : E3} (hv : ‖v‖ = 1) (b s : Real) (hs : s ≠ 0)
    (A : Qn 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    {d k : Real} (hd : 0 ≤ d) (hk : 0 < k)
    (P : Set E3) (hP : IsClosed P)
    (kO : ∀ q : Hemisphere.Plane v, ‖q‖ ≤ 1 →
      ∀ z ∈ Icc (1 / 4 : Real) 2, ∀ t ∈ Icc (0 : Real) 1,
        (b + s * ((1 - t) * z + t * (d + k * z))) • v + (A q : E3) ∉ P) :
    ∃ J : Set E3, Qm J ∧ Disjoint J P ∧
      ∃ F : Qn (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ J, F y = y) ∧ (∀ y ∈ P, F y = y) ∧
        F '' (agE hv b s hs A '' ah3 v) =
          (agE hv (b + s * d) (s * k) (mul_ne_zero hs hk.ne') A ''
            ah3 v) ∪
          {y | (inner Real v y - b) / s ∈ Icc 0 d ∧
            (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' sphere 0 1} := by
  let H := frE hv b s hs A
  obtain ⟨J, hJ, hJP, F, hfix, ec1, hcap⟩ := zUY
    H (frF hv) (zU0 hv)
    (sphere (0 : Hemisphere.Plane v) 1) (b := 1 / 4) (by norm_num) hd hk
    (fun _ hp => (mwV hv hp).1)
    (fun q _ hz => zU1 hv q hz) P hP
    (by
      intro p hp hpz t ht
      rw [show H = frE hv b s hs A from rfl, mwW]
      exact kO p.1 (mwV hv hp).2.2 p.2
        ⟨hpz, (mwV hv hp).2.1⟩ t ht)
  have hsource : H '' frF hv =
      agE hv b s hs A '' ah3 v :=
    qzK hv b s hs A
  have aWW : H '' ((fun p : Hemisphere.Plane v × Real => (p.1, d + k * p.2)) ''
      frF hv) =
      agE hv (b + s * d) (s * k) (mul_ne_zero hs hk.ne') A ''
        ah3 v := by
    rw [← qzK hv (b + s * d) (s * k) (mul_ne_zero hs hk.ne') A,
      ← image_comp]
    apply image_congr
    intro p _
    change frE hv b s hs A (p.1, d + k * p.2) = _
    rw [mwW, mwW]
    congr 2
    ring
  have aAA : H '' (sphere (0 : Hemisphere.Plane v) 1 ×ˢ Icc 0 d) =
      {y | (inner Real v y - b) / s ∈ Icc 0 d ∧
        (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' sphere 0 1} := by
    have ju (p : Hemisphere.Plane v × Real) : (inner Real v (H p) - b) / s = p.2 := by
      rw [show H = frE hv b s hs A from rfl, zU2]
      field_simp
      ring
    have r8 (p : Hemisphere.Plane v × Real) :
        (Hemisphere.Plane v).orthogonalProjectionOnto (H p) = A p.1 :=
      zU3 hv b s hs A p
    ext y
    have hHs : Surjective (H : Hemisphere.Plane v × Real -> E3) := H.surjective
    obtain ⟨p, rfl⟩ := hHs y
    have hHi : Injective (H : Hemisphere.Plane v × Real -> E3) := H.injective
    have hAi : Injective (A : Hemisphere.Plane v -> Hemisphere.Plane v) := A.injective
    rw [hHi.mem_set_image]
    change (p.1 ∈ sphere 0 1 ∧ p.2 ∈ Icc 0 d) ↔ _
    simp only [mem_ofPred_eq, ju, r8, hAi.mem_set_image, and_comm]
  refine ⟨J, hJ, hJP, F, hfix, ec1, ?_⟩
  rwa [hsource, aWW, aAA] at hcap
end Poincare.Manifold.kG.Reverse
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Nested
private abbrev E2 := Qa Real (Fin 2)
private theorem qpD {X : Type*} [Qc X] {G C : Set X}
    (hG : IsPreconnected G) (hC : IsClosed C) (kO : Disjoint G (frontier C)) :
    G ⊆ interior C ∨ G ⊆ Cᶜ := by
  apply hG.subset_or_subset isOpen_interior hC.isOpen_compl
    (disjoint_left.mpr fun _ hx hy => hy (interior_subset hx))
  intro x hx
  by_cases hin : x ∈ interior C
  · exact Or.inl hin
  · right
    intro hxC
    exact disjoint_left.mp kO hx (by rw [hC.frontier_eq]; exact ⟨hxC, hin⟩)
theorem zyF
    {X : Type*} [Qc X] {C₀ C₁ : Set X}
    (hC₀ : IsClosed C₀) (hC₁ : IsClosed C₁) (ake : C₁ ⊆ interior C₀)
    {β : Real → X} (hβ : Qp β (Icc 0 1))
    (hβ₀ : β 0 ∈ frontier C₀) (hβ₁ : β 1 ∈ C₁)
    (kO : Disjoint (β '' Ioo 0 1) (frontier C₀ ∪ frontier C₁)) :
    β '' Ioo 0 1 ⊆ interior C₀ \ C₁ := by
  let G := β '' Ioo 0 1
  have hG : IsPreconnected G := isPreconnected_Ioo.image β (hβ.mono Ioo_subset_Icc_self)
  have j6 {t : Real} (ht : t ∈ Icc 0 1) : β t ∈ closure G := by
    have hc : closure (Ioo (0 : Real) 1) = Icc 0 1 := closure_Ioo zero_ne_one
    exact (hc.symm ▸ hβ).image_closure (mem_image_of_mem β (hc.symm ▸ ht))
  have hin : G ⊆ interior C₀ := by
    rcases qpD hG hC₀ (kO.mono_right subset_union_left) with h | h
    · exact h
    · have hh := closure_mono h (j6 (show (1 : Real) ∈ Icc 0 1 by simp))
      rw [closure_compl] at hh
      exact (hh (ake hβ₁)).elim
  have hout : G ⊆ C₁ᶜ := by
    rcases qpD hG hC₁ (kO.mono_right subset_union_right) with h | h
    · have hh := closure_minimal (h.trans interior_subset) hC₁
        (j6 (show (0 : Real) ∈ Icc 0 1 by simp))
      exact (hβ₀.2 (ake hh)).elim
    · exact h
  exact fun x hx => ⟨hin hx, hout hx⟩
theorem iG8
    (A B : Qn (𝓡 2) (𝓡 2) E2 E2 ∞)
    (ake : B '' closedBall 0 1 ⊆ A '' ball 0 1)
    {β : Real → E2} (hβ : Qp β (Icc 0 1))
    (hβ₀ : β 0 ∈ A '' sphere (0 : E2) 1)
    (hβ₁ : β 1 ∈ B '' closedBall (0 : E2) 1)
    (kO : Disjoint (β '' Ioo 0 1)
      ((A '' sphere (0 : E2) 1) ∪ (B '' sphere (0 : E2) 1))) :
    β '' Ioo 0 1 ⊆ (A '' ball (0 : E2) 1) \ (B '' closedBall (0 : E2) 1) := by
  have hi : interior (A '' closedBall (0 : E2) 1) = A '' ball (0 : E2) 1 := by
    have h := A.toHomeomorph.image_interior (closedBall (0 : E2) 1)
    rw [interior_closedBall _ (by norm_num : (1 : Real) ≠ 0)] at h
    exact h.symm
  have hf (D : Qn (𝓡 2) (𝓡 2) E2 E2 ∞) :
      frontier (D '' closedBall (0 : E2) 1) = D '' sphere (0 : E2) 1 := by
    have h := D.toHomeomorph.image_frontier (closedBall (0 : E2) 1)
    rw [frontier_closedBall _ (by norm_num : (1 : Real) ≠ 0)] at h
    exact h.symm
  rw [← hi]
  exact zyF
    ((isCompact_closedBall _ _).image A.continuous).isClosed
    ((isCompact_closedBall _ _).image B.continuous).isClosed
    (hi.symm ▸ ake) hβ ((hf A).symm ▸ hβ₀) hβ₁
    (by simpa only [hf A, hf B] using kO)
theorem qpE
    (A B : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (ake : B '' closedBall 0 1 ⊆ A '' ball 0 1)
    (R : E2 → E2) (hR : Continuous R) (a : Real)
    (hstart : ∀ s ∈ Icc (-a) a,
      R (WithLp.toLp 2 ![s, 0]) ∈ A '' sphere (0 : E2) 1)
    (ax8 : ∀ s ∈ Icc (-a) a,
      R (WithLp.toLp 2 ![s, 1]) ∈ B '' closedBall (0 : E2) 1)
    (kO : ∀ s ∈ Icc (-a) a,
      Disjoint ((fun t : Real => R (WithLp.toLp 2 ![s, t])) '' Ioo 0 1)
        ((A '' sphere (0 : E2) 1) ∪ (B '' sphere (0 : E2) 1))) :
    let P := (fun z : Real × Real => R (WithLp.toLp 2 ![z.1, z.2])) ''
      (Icc (-a) a ×ˢ Icc 0 1)
    IsCompact P ∧ P ⊆ A '' closedBall (0 : E2) 1 ∧
      (B '' closedBall (0 : E2) 1) ∩ P =
        (fun s : Real => R (WithLp.toLp 2 ![s, 1])) '' Icc (-a) a := by
  have wD (s : Real) (hs : s ∈ Icc (-a) a) :=
    iG8 A B ake
      (hR.comp (by fun_prop : Continuous (fun t : Real =>
        (WithLp.toLp 2 ![s, t] : E2)))).continuousOn
      (hstart s hs) (ax8 s hs) (kO s hs)
  refine ⟨(isCompact_Icc.prod isCompact_Icc).image (hR.comp (by fun_prop)), ?_, ?_⟩
  · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    by_cases ht0 : t = 0
    · subst t
      exact image_mono sphere_subset_closedBall (hstart s hs)
    · by_cases ht1 : t = 1
      · subst t
        exact image_mono ball_subset_closedBall (ake (ax8 s hs))
      · exact image_mono ball_subset_closedBall
          (wD s hs (mem_image_of_mem _
            ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩)).1
  · apply Subset.antisymm
    · rintro x ⟨hxB, ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩⟩
      by_cases ht1 : t = 1
      · subst t
        exact ⟨s, hs, rfl⟩
      · by_cases ht0 : t = 0
        · subst t
          obtain ⟨x, hx, hxe⟩ := hstart s hs
          obtain ⟨y, hy, hye⟩ := ake hxB
          have hxy : x = y := A.injective (hxe.trans hye.symm)
          have hbad : (1 : Real) < 1 := by
            calc
              1 = ‖x‖ := (mem_sphere_zero_iff_norm.mp hx).symm
              _ = ‖y‖ := congrArg norm hxy
              _ < 1 := mem_ball_zero_iff.mp hy
          exact (lt_irrefl _ hbad).elim
        · exact ((wD s hs (mem_image_of_mem _
            ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩)).2 hxB).elim
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨ax8 s hs, ⟨(s, 1), ⟨hs, by simp⟩, rfl⟩⟩
private def zyG (s : Real) (i : Fin 2) :
    Qn (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun x := WithLp.toLp 2 ![s + x 0, if i = 0 then x 1 else 1 - x 1]
  invFun x := WithLp.toLp 2 ![x 0 - s, if i = 0 then x 1 else 1 - x 1]
  left_inv x := by ext j; fin_cases j <;> split_ifs <;> simp
  right_inv x := by ext j; fin_cases j <;> split_ifs <;> simp
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro j
    fin_cases j
    · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
    · split_ifs
      · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
      · exact contDiff_const.sub (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro j
    fin_cases j
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.sub contDiff_const
    · split_ifs
      · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
      · exact contDiff_const.sub (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
theorem qpF
    (A B : Fin 2 → Qn (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hA : A 1 '' closedBall 0 1 ⊆ A 0 '' ball 0 1)
    (hB : B 1 '' closedBall 0 1 ⊆ B 0 '' ball 0 1)
    (R : Qn (𝓡 2) (𝓡 2) E2 E2 ∞)
    {w : Real}
    (u6 : ∀ i : Fin 2, ∀ s ∈ Ioo (-w) w,
      R (WithLp.toLp 2 ![s, (i : Real)]) ∈
        (A i '' sphere (0 : E2) 1) ∩ (B i '' sphere (0 : E2) 1))
    (kO : ∀ s ∈ Ioo (-w) w,
      Disjoint ((fun t : Real => R (WithLp.toLp 2 ![s, t])) '' Ioo 0 1)
        (((A 0 '' sphere (0 : E2) 1) ∪ (A 1 '' sphere (0 : E2) 1)) ∪
          ((B 0 '' sphere (0 : E2) 1) ∪ (B 1 '' sphere (0 : E2) 1)))) :
    ∀ i : Fin 2, ∃ V : Set E2, IsOpen V ∧
      (fun s : Real => R (WithLp.toLp 2 ![s, (i : Real)])) '' Ioo (-w) w ⊆ V ∧
      V ∩ (A i '' closedBall 0 1) = V ∩ (B i '' closedBall 0 1) ∧
      V ∩ (A i '' ball 0 1) = V ∩ (B i '' ball 0 1) := by
  classical
  have hlocal (s : Ioo (-w) w) (i : Fin 2) : ∃ V : Set E2, IsOpen V ∧
      R (WithLp.toLp 2 ![(s : Real), (i : Real)]) ∈ V ∧
      V ∩ (A i '' closedBall 0 1) = V ∩ (B i '' closedBall 0 1) ∧
      V ∩ (A i '' ball 0 1) = V ∩ (B i '' ball 0 1) := by
    let β : Real → E2 := fun t => R (WithLp.toLp 2 ![(s : Real), t])
    have hβ : Continuous β := R.continuous.comp (by fun_prop)
    have fqU := iG8 (A 0) (A 1) hA
      hβ.continuousOn (by simpa [β] using (u6 0 s s.property).1)
      (by simpa [β] using image_mono sphere_subset_closedBall (u6 1 s s.property).1)
      ((kO s s.property).mono_right subset_union_left)
    have dWg := iG8 (B 0) (B 1) hB
      hβ.continuousOn (by simpa [β] using (u6 0 s s.property).2)
      (by simpa [β] using image_mono sphere_subset_closedBall (u6 1 s s.property).2)
      ((kO s s.property).mono_right subset_union_right)
    let ε := min ((s : Real) + w) (w - s)
    have hε : 0 < ε := lt_min (by linarith [s.property.1]) (by linarith [s.property.2])
    have hshift {u : Real} (hu : u ∈ Ioo (-ε) ε) :
        (s : Real) + u ∈ Ioo (-w) w := by
      have hl := min_le_left ((s : Real) + w) (w - s)
      have hr := min_le_right ((s : Real) + w) (w - s)
      change -ε < u ∧ u < ε at hu
      constructor <;> dsimp [ε] at hu <;> linarith
    let T (j : Fin 2) := (zyG s j).trans R
    have qpG (j : Fin 2) (u : Real) (hu : u ∈ Ioo (-ε) ε) :
        T j (WithLp.toLp 2 ![u, 0]) ∈
          (A j '' sphere (0 : E2) 1) ∩ (B j '' sphere (0 : E2) 1) := by
      fin_cases j
      · change R (WithLp.toLp 2 ![(s : Real) + u, 0]) ∈ _
        simpa using u6 0 _ (hshift hu)
      · change R (WithLp.toLp 2 ![(s : Real) + u, 1 - 0]) ∈ _
        simpa using u6 1 _ (hshift hu)
    have zyH (j : Fin 2) : ∀ᶠ t in 𝓝[>] (0 : Real),
        T j (WithLp.toLp 2 ![0, t]) ∈
          ((A 0 '' ball (0 : E2) 1) \ (A 1 '' closedBall (0 : E2) 1)) ∩
          ((B 0 '' ball (0 : E2) 1) \ (B 1 '' closedBall (0 : E2) 1)) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : Real) < 1 by norm_num)] with t ht
      fin_cases j
      · change R (WithLp.toLp 2 ![(s : Real) + 0, t]) ∈ _
        simpa only [add_zero, β, mem_inter_iff] using
          And.intro (fqU (mem_image_of_mem β ht)) (dWg (mem_image_of_mem β ht))
      · have ht' : 1 - t ∈ Ioo (0 : Real) 1 := by constructor <;> linarith [ht.1, ht.2]
        change R (WithLp.toLp 2 ![(s : Real) + 0, 1 - t]) ∈ _
        simpa only [add_zero, β, mem_inter_iff] using
          And.intro (fqU (mem_image_of_mem β ht')) (dWg (mem_image_of_mem β ht'))
    obtain ⟨V, hV, hpV, hc, ho⟩ := zyI A B T hε
      (fun j u hu => (qpG j u hu).1) (fun j u hu => (qpG j u hu).2) zyH i
    have aGz : T i 0 = R (WithLp.toLp 2 ![(s : Real), (i : Real)]) := by
      fin_cases i <;> change R (WithLp.toLp 2 ![(s : Real) + (0 : E2) 0, _]) = _
      all_goals congr 1; ext j; fin_cases j <;> simp
    exact ⟨V, hV, aGz ▸ hpV, hc, ho⟩
  intro i
  choose V hV hpV hc ho using fun s => hlocal s i
  refine ⟨⋃ s, V s, isOpen_iUnion hV, ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hpV ⟨s, hs⟩⟩
  · ext x
    simp only [iUnion_inter]
    simp only [hc]
  · ext x
    simp only [iUnion_inter]
    simp only [ho]
end Poincare.Manifold.kG.akl.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
private instance : LocallyConnectedSpace S2 := ChartedSpace.locallyConnectedSpace E2 S2
theorem qq5
    {C : S1 → S2} (hC : Qq (𝓡 1) (𝓡 2) ∞ C)
    (hCi : Injective C) (hCd : ∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) C q))
    {W : Set S2} (hW : IsOpen W) (kZ : closure W ≠ univ)
    (cW : frontier W ⊆ range C) (hne : (W \ range C).Nonempty) :
    ∃ d : Qe E2 S2,
      closedBall 0 1 ⊆ d.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ d d.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ d.symm d.target ∧
      d '' closedBall 0 1 = closure W ∧ d '' ball 0 1 = W ∧
      d '' sphere (0 : E2) 1 = range C := by
  obtain ⟨d, hs, hd, hdi, hc, hb⟩ :=
    iHI hC hCi hCd
      isClosed_closure kZ (frontier_closure_subset.trans cW)
      (hne.mono (by
        intro x hx
        exact ⟨hW.subset_interior_iff.mpr subset_closure hx.1, hx.2⟩))
  have hopen : d '' ball (0 : E2) 1 = W := by
    apply Subset.antisymm
    · rintro x ⟨u, hu, rfl⟩
      have hx : d u ∈ closure W := hc ▸ mem_image_of_mem d (ball_subset_closedBall hu)
      by_contra hn
      have hxf : d u ∈ frontier W := ⟨hx, by simpa only [hW.interior_eq] using hn⟩
      obtain ⟨v, hv, hvu⟩ := hb.symm ▸ cW hxf
      have heq := d.injOn (hs (sphere_subset_closedBall hv))
        (hs (ball_subset_closedBall hu)) hvu
      rw [heq, mem_sphere_zero_iff_norm] at hv
      have hlt := mem_ball_zero_iff.mp hu
      linarith
    · rw [d.cbD hs hc]
      exact hW.subset_interior_iff.mpr subset_closure
  exact ⟨d, hs, hd, hdi, hc, hopen, hb⟩
private theorem zBT
    {h : S2 → Real} (hh : Ql h) (b : Real) (p : S2) :
    frontier (connectedComponentIn (h ⁻¹' Iio b) p) ⊆ {q | h q = b} := by
  intro q hq
  have hf := hh.frontier_preimage_subset _
    (Poincare.Topology.gI1
      (isOpen_Iio.preimage hh) p hq)
  simpa only [frontier_Iio, mem_preimage, mem_singleton_iff, mem_ofPred_eq] using hf
private theorem zBU
    {h : S2 → Real} (hh : Ql h) (b : Real) (p : S2) :
    closure (connectedComponentIn (h ⁻¹' Iio b) p) ⊆ h ⁻¹' Iic b :=
  closure_minimal
    ((connectedComponentIn_subset _ _).trans (fun _ hx => le_of_lt (show h _ < b from hx)))
    (isClosed_Iic.preimage hh)
theorem mrd
    {h : S2 → Real} (hh : Ql h) {b : Real}
    (C : Fin 2 → S1 → S2) (hC : ∀ i, Qq (𝓡 1) (𝓡 2) ∞ (C i))
    (hCi : ∀ i, Injective (C i))
    (hCd : ∀ i q, Injective (mfderiv (𝓡 1) (𝓡 2) (C i) q))
    (oW : {q | h q = b} = range (C 0) ∪ range (C 1))
    (l : S2 → Real) (hl : Ql l)
    (hzero : ∀ q, h q ≤ b → l q ≠ 0)
    (hneg : ∀ q, l (C 0 q) < 0) (hpos : ∀ q, 0 < l (C 1 q))
    (habove : ∃ q, b < h q) {p : S2} (hp : h p < b) :
    ∃ i : Fin 2, ∃ d : Qe E2 S2,
      closedBall 0 1 ⊆ d.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ d d.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ d.symm d.target ∧
      d '' closedBall 0 1 = closure (connectedComponentIn (h ⁻¹' Iio b) p) ∧
      d '' ball 0 1 = connectedComponentIn (h ⁻¹' Iio b) p ∧
      d '' sphere (0 : E2) 1 = range (C i) := by
  let W := connectedComponentIn (h ⁻¹' Iio b) p
  have hW : IsOpen W := (isOpen_Iio.preimage hh).connectedComponentIn
  have hcl : closure W ⊆ h ⁻¹' Iic b := zBU hh b p
  have kZ : closure W ≠ univ := by
    intro heq
    obtain ⟨q, hq⟩ := habove
    exact (not_le_of_gt hq) (hcl (heq.symm ▸ mem_univ q))
  have hf : frontier W ⊆ range (C 0) ∪ range (C 1) :=
    (zBT hh b p).trans oW.subset
  have aqU := isPreconnected_iff_subset_of_disjoint_closed.mp
    (isPreconnected_connectedComponentIn : IsPreconnected W)
    {q | l q ≤ 0} {q | 0 ≤ l q}
    (isClosed_le hl continuous_const) (isClosed_le continuous_const hl)
    (fun q _ => le_total (l q) 0) (by
      rw [eq_empty_iff_forall_notMem]
      rintro q ⟨hq, hle, hge⟩
      exact hzero q (hcl (subset_closure hq)) (le_antisymm hle hge))
  have hne (i : Fin 2) : (W \ range (C i)).Nonempty := by
    refine ⟨p, mem_connectedComponentIn hp, ?_⟩
    intro hpi
    have hpl : p ∈ range (C 0) ∪ range (C 1) := by
      fin_cases i
      · exact Or.inl hpi
      · exact Or.inr hpi
    have heq : p ∈ {q | h q = b} := oW.symm ▸ hpl
    exact (ne_of_lt hp) heq
  rcases aqU with hn | hp'
  · have hclosed := closure_minimal hn (isClosed_le hl continuous_const)
    refine ⟨0, ?_⟩
    apply qq5 (hC 0) (hCi 0) (hCd 0)
      hW kZ ?_ (hne 0)
    intro q hq
    rcases hf hq with hq0 | ⟨z, rfl⟩
    · exact hq0
    · exact (not_le_of_gt (hpos z) (hclosed hq.1)).elim
  · have hclosed := closure_minimal hp' (isClosed_le continuous_const hl)
    refine ⟨1, ?_⟩
    apply qq5 (hC 1) (hCi 1) (hCd 1)
      hW kZ ?_ (hne 1)
    intro q hq
    rcases hf hq with ⟨z, rfl⟩ | hq1
    · exact (not_le_of_gt (hneg z) (hclosed hq.1)).elim
    · exact hq1
theorem qq6
    {X : Type*} [Qc X] {h : X → Real} (hh : Ql h)
    {a b : Real} (hab : a ≤ b) {p : X} (hp : h p < a) :
    connectedComponentIn {q | h q ∉ Icc a b} p =
      connectedComponentIn (h ⁻¹' Iio a) p := by
  have hpO : p ∈ {q | h q ∉ Icc a b} := fun hx => hp.not_ge hx.1
  have hsub : connectedComponentIn {q | h q ∉ Icc a b} p ⊆ h ⁻¹' Iio a := by
    intro x hx
    have hconn : IsPreconnected (connectedComponentIn {q | h q ∉ Icc a b} p) :=
      isPreconnected_connectedComponentIn
    exact hconn.gt_of_ne hh.continuousOn
      (fun y hy he => (connectedComponentIn_subset {q | h q ∉ Icc a b} p hy)
        (he ▸ ⟨le_rfl, hab⟩))
      ⟨p, mem_connectedComponentIn hpO, hp⟩ hx
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hpO) hsub
  · apply connectedComponentIn_mono
    exact fun x hx hi => hx.not_ge hi.1
theorem zBV
    {X : Type*} [Qc X] {h : X → Real} (hh : Ql h)
    {a b : Real} (hab : a ≤ b) {p : X} (hp : b < h p) :
    connectedComponentIn {q | h q ∉ Icc a b} p =
      connectedComponentIn (h ⁻¹' Ioi b) p := by
  have heq : {q : X | h q ∉ Icc a b} = {q | (-h) q ∉ Icc (-b) (-a)} := by
    ext q
    simp only [Pi.neg_apply, mem_ofPred_eq, mem_Icc, neg_le_neg_iff, and_comm]
  rw [heq]
  simpa only [preimage, Pi.neg_apply, mem_Iio, mem_Ioi, neg_lt_neg_iff] using
    qq6 hh.neg (neg_le_neg hab) (neg_lt_neg hp)
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abyA
    {E X : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qu E] [Qc X]
    {C L : Set X} (hL : IsClosed L) (hLC : L ⊆ interior C)
    (K A D : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype D.faces]
    (hAK : A ≤ K) (hDK : D ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ D.vertices) → s ∈ D.faces)
    (hfinite : (A.space ∩ D.space).Finite)
    (F : X → E) (H : (C \ interior L : Set X) ≃ₜ K.space)
    (g : E → (C \ interior L : Set X))
    (hHF : ∀ x : (C \ interior L : Set X), (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hD : D.space = F '' frontier L)
    {q : ℝ → X} (hzero : q 0 ∈ frontier L) (hone : q 1 ∈ frontier L)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, q t ∉ L)
    (hqC : MapsTo q (Icc (0 : ℝ) 1) (interior C))
    (fw5 : MapsTo (fun z => (g z : X)) A.space (q '' Icc (0 : ℝ) 1))
    (ac6 : ∀ p ∈ A.vertices, ∃ B : Qe X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      B.source ⊆ interior C ∧
      (B.source ⊆ Lᶜ ∨ ∃ (ell : V3 →L[ℝ] ℝ) (v : V3),
        ell v = 1 ∧ ∀ y ∈ B.source, y ∈ L ↔ 0 ≤ ell (B y))) :
    (∀ p ∈ A.vertices,
      c8 V3 (K.m6 {p}).space
        (((K.m6 {p}).link p).space ∪
          (D.m6 {p}).space) ∧
      (p ∈ D.vertices →
        c8 (ℝ × ℝ) ((K.m6 {p}).link p).space
          (((K.m6 {p}).link p).space ∩
            (D.m6 {p}).space) ∧
        c8 (ℝ × ℝ) (D.m6 {p}).space
          (((K.m6 {p}).link p).space ∩
            (D.m6 {p}).space))) ∧
    ∀ s ∈ A.faces, s.card = 2 →
      c8 (ℝ × ℝ) (K.m6 s).space
        ((K.m6 s).link (s.centroid ℝ id)).space ∧
      Disjoint (K.m6 s).space D.space := by
  have bBl : frontier L ⊆ C \ interior L :=
    fun _ hx => ⟨interior_subset (hLC (hL.frontier_subset hx)), hx.2⟩
  have hgF (x : X) (hx : x ∈ C \ interior L) : (g (F x) : X) = x := by
    have h := hg (H ⟨x, hx⟩)
    rw [H.symm_apply_apply] at h
    simpa only [hHF] using h
  have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
    rw [hg ⟨z, hz⟩]
    exact (hHF (H.symm ⟨z, hz⟩)).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply ⟨z, hz⟩))
  have hmark (z : E) (hz : z ∈ K.space) :
      (g z : X) ∈ frontier L ↔ z ∈ D.space := by
    rw [hD]
    constructor
    · intro hzb
      exact ⟨g z, hzb, hFg z hz⟩
    · rintro ⟨x, hxb, hxz⟩
      rw [← hxz, hgF x (bBl hxb)]
      exact hxb
  have hinterior (p : E) (hpA : p ∈ A.vertices) (hpD : p ∉ D.vertices) :
      (g p : X) ∈ interior (C \ interior L) := by
    have m1Z : p ∈ A.space := A.vertices_subset_space hpA
    have hnot : (g p : X) ∉ frontier L := by
      intro h
      exact hpD (dZA hAK hDK hfinite
        m1Z ((hmark p (zV hAK m1Z)).mp h)).2
    obtain ⟨t, ht, hgt⟩ := fw5 m1Z
    change q t = (g p : X) at hgt
    have ht0 : t ≠ 0 := by
      intro he
      apply hnot
      rw [← hgt, he]
      exact hzero
    have ht1 : t ≠ 1 := by
      intro he
      apply hnot
      rw [← hgt, he]
      exact hone
    have abY : (g p : X) ∉ L := by
      rw [← hgt]
      exact kZ t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    have hopen : IsOpen (interior C \ L) := isOpen_interior.sdiff hL
    have hsub : interior C \ L ⊆ C \ interior L :=
      fun _ hx => ⟨interior_subset hx.1, fun hy => hx.2 (interior_subset hy)⟩
    exact interior_maximal hsub hopen ⟨hgt ▸ hqC ht, abY⟩
  constructor
  · intro p hpA
    obtain ⟨B, hsource, n8, lU, wD⟩ := ac6 p hpA
    by_cases hpD : p ∈ D.vertices
    · have hpK : p ∈ K.vertices := hDK hpD
      have aJo : p ∈ (K.jZ p).space := by
        apply (K.jZ p).vertices_subset_space
        change {p} ∈ K.faces ∧ insert p {p} ∈ K.faces
        have hins : insert p ({p} : Finset E) = {p} :=
          Finset.insert_eq_of_mem (Finset.mem_singleton_self p)
        refine ⟨hpK, ?_⟩
        rw [hins]
        exact hpK
      have m1X : (g p : X) ∈ L := hL.frontier_subset
        ((hmark p (K.vertices_subset_space hpK)).mpr (D.vertices_subset_space hpD))
      obtain ⟨ell, v, hv, kF⟩ : ∃ (ell : V3 →L[ℝ] ℝ) (v : V3),
          ell v = 1 ∧ ∀ y ∈ B.source, y ∈ L ↔ 0 ≤ ell (B y) := by
        rcases wD with hout | kF
        · exact False.elim (hout (hsource aJo) m1X)
        · exact kF
      obtain ⟨G, ace, bSu⟩ := abyB
        hL hLC K D hDK F H g hHF hg hD hpD B lU hsource n8 ell v hv kF
      exact ⟨G.ball, fun _ => ⟨ace, bSu⟩⟩
    · have hball := mYm K H g hg
        (hAK hpA) (hinterior p hpA hpD) B hsource n8
      have hempty := D.bh1
        (Finset.singleton_nonempty p) hpD
      refine ⟨?_, fun h => (hpD h).elim⟩
      simpa only [hempty, union_empty] using hball
  · intro s hs hcard
    obtain ⟨p, hps, hpR⟩ := abyw hL
      hzero hone kZ hqC K A D hAK hDK kL hfinite (fun z => (g z : X))
      fw5 (fun z hz => (hmark z (zV hAK hz)).mp) hs hcard
    obtain ⟨B, hsource, n8, _⟩ := ac6 p (A.ala hs hps)
    exact ⟨kjG K H g hg
      (hAK hs) hcard hps hpR B hsource n8,
      (K.iVq A D hAK hDK kL hfinite hs hcard).1⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qu E] {T : azB E}
open Classical in
structure reB (P : dZQ T)
    (p : (T.marked 2).vertices) where
  map : (E) × ℝ → (E)
  afd : fF map
    ((T.aCI {(p : E)} ∩ (T.marked 1).space) ×ˢ I)
  injective : InjOn map
    ((T.aCI {(p : E)} ∩ (T.marked 1).space) ×ˢ I)
  image_eq : map ''
      ((T.aCI {(p : E)} ∩ (T.marked 1).space) ×ˢ I) =
    (T.aiQ p).space ∩ (T.marked 1).space
  central : ∀ x ∈ T.aCI {(p : E)} ∩ (T.marked 1).space,
    map (x, 0) = x
  rim : ∀ x ∈ (T.aCI {(p : E)} ∩ (T.marked 1).space) ×ˢ I,
    map x ∈ ((T.aiQ p).link p).space ↔
      x.1 ∈ ((T.aiQ p).link p).space ∨ x.2 ∈ ({-1, 1} : Set ℝ)
  positive : ∀ x ∈ (T.aCI {(p : E)} ∩ (T.marked 1).space) ×ˢ I,
    0 ≤ T.height p (map x) ↔ 0 ≤ x.2
  negative : ∀ x ∈ (T.aCI {(p : E)} ∩ (T.marked 1).space) ×ˢ I,
    T.height p (map x) ≤ 0 ↔ x.2 ≤ 0
  dYB : ∀ s ∈ (T.marked 2).faces, s ∈ (T.marked 1).faces →
    (p : E) ∈ s → s.card = 2 → ∀ t ∈ I,
      map (s.centroid ℝ id, t) = P.map s (s.centroid ℝ id, t)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qu E] (T : azB E)
local notation "I" => Icc (-1 : ℝ) 1
theorem iWM : Nonempty (dZQ T) := by
  classical
  obtain ⟨F⟩ := T.iWt
  let S := {s : Finset E // s ∈ (T.marked 2).faces ∧ 2 ≤ s.card}
  have aiE (s : S) : ∃ P : kmf T s,
      (∀ t ∈ (T.marked 2).faces, t.card = 3 → (s : Finset E) ⊆ t →
        ∀ x ∈ T.aCI t ×ˢ I, P.map x = F.map t x.2) ∧
      ((s : Finset E).card = 2 →
        (s : Finset E) ∈ (T.marked 1).faces →
        (fun r : ℝ => P.map ((s : Finset E).centroid ℝ id, r)) '' I =
          T.ad3 s ∩ (T.marked 1).space) := by
    have hbound := T.gWv s.property.1
    by_cases hc : (s : Finset E).card = 2
    · obtain ⟨P, hP, hPB⟩ := F.ft4 s.property.1 hc
      exact ⟨P, hP, fun _ => hPB⟩
    · have hsc : (s : Finset E).card = 3 := by omega
      obtain ⟨P, hP⟩ := F.iWz s.property.1 hsc
      refine ⟨P, ?_, fun h => False.elim (hc h)⟩
      intro t _ htc hst x _
      have he : (s : Finset E) = t :=
        Finset.eq_of_subset_of_card_le hst (by omega)
      exact (hP x).trans
        (congrArg (fun v : Finset E => F.map v x.2) he)
  choose P htri cW using aiE
  let g : Finset E → E × ℝ → E :=
    fun s => if h : s ∈ (T.marked 2).faces ∧ 2 ≤ s.card then (P ⟨s, h⟩).map else fun _ => 0
  have hval (s : S) : g s = (P s).map := by
    simp only [g, dif_pos s.property]
    rfl
  have arT {s t : Finset E}
      (hs : s ∈ (T.marked 2).faces) (hsc : 2 ≤ s.card)
      (ht : t ∈ (T.marked 2).faces) (hst : s ⊆ t) :
      EqOn (g s) (g t) (T.aCI t ×ˢ I) := by
    have htc : 2 ≤ t.card := hsc.trans (Finset.card_le_card hst)
    by_cases he : s = t
    · subst t
      exact fun _ _ => rfl
    · have hc3 : t.card = 3 := by
        have hstrict := Finset.card_lt_card (hst.ssubset_of_ne he)
        have hbound := T.gWv ht
        omega
      intro x hx
      rw [hval ⟨s, hs, hsc⟩, hval ⟨t, ht, htc⟩]
      exact (htri ⟨s, hs, hsc⟩ t ht hc3 hst x hx).trans
        (htri ⟨t, ht, htc⟩ t ht hc3 Subset.rfl x hx).symm
  have fwV (s t : Finset E) :
      T.aCI s ∩ T.aCI t = T.aCI (s ∪ t) := by
    change (T.ad3 s ∩ (T.marked 2).space) ∩
      (T.ad3 t ∩ (T.marked 2).space) = T.ad3 (s ∪ t) ∩ (T.marked 2).space
    rw [← T.duU]
    ext x
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩⟩
  have hempty {s t : Finset E}
      (hs : s ∈ (T.marked 2).faces) (ht : t ∈ (T.marked 2).faces)
      (hu : s ∪ t ∉ (T.marked 2).faces) : T.ad3 (s ∪ t) = ∅ := by
    apply T.m1m
      (((T.marked 2).nonempty_of_mem_faces hs).mono Finset.subset_union_left) ?_ hu
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (T.marked 2).ala hs hx
    · exact (T.marked 2).ala ht hx
  have fwW {s t : Finset E}
      (hs : s ∈ (T.marked 2).faces) (ht : t ∈ (T.marked 2).faces)
      (hu : s ∪ t ∉ (T.marked 2).faces) : T.aCI (s ∪ t) = ∅ := by
    change T.ad3 (s ∪ t) ∩ (T.marked 2).space = ∅
    rw [hempty hs ht hu, empty_inter]
  refine ⟨⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).afd
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).injective
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).image_eq
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).central
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).proper
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).rim
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).positive
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).negative
  · intro s hs hc t ht hst x hx
    exact arT hs hc ht hst hx
  · intro s hs hsc t ht htc x hx
    have hxU : x ∈ T.aCI (s ∪ t) ×ˢ I :=
      ⟨(fwV s t).subset hx.1, hx.2⟩
    by_cases hu : s ∪ t ∈ (T.marked 2).faces
    · exact (arT hs hsc hu Finset.subset_union_left hxU).trans
        (arT ht htc hu Finset.subset_union_right hxU).symm
    · exact False.elim ((fwW hs ht hu).subset hxU.1)
  · intro s hs hsc t ht htc
    rw [fwV, T.duU]
    by_cases hu : s ∪ t ∈ (T.marked 2).faces
    · have huc : 2 ≤ (s ∪ t).card :=
        hsc.trans (Finset.card_le_card Finset.subset_union_left)
      calc
        g s '' (T.aCI (s ∪ t) ×ˢ I) =
            g (s ∪ t) '' (T.aCI (s ∪ t) ×ˢ I) :=
          image_congr (arT hs hsc hu Finset.subset_union_left)
        _ = T.ad3 (s ∪ t) := by
          rw [hval ⟨s ∪ t, hu, huc⟩]
          exact (P ⟨s ∪ t, hu, huc⟩).image_eq
    · rw [fwW hs ht hu, empty_prod, image_empty, hempty hs ht hu]
  · intro s hs hc hsB
    have hsc : 2 ≤ s.card := by omega
    rw [hval ⟨s, hs, hsc⟩]
    exact cW ⟨s, hs, hsc⟩ hc hsB
end Geometry.SimplicialComplex.azB
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qu E]
local notation "I" => Icc (-1 : ℝ) 1
structure iWS (T : azB E) where
  map : (T.marked 2).vertices → E × ℝ → E
  afd : ∀ p : (T.marked 2).vertices,
    fF (map p) (T.aCI {(p : E)} ×ˢ I)
  injective : ∀ p : (T.marked 2).vertices,
    InjOn (map p) (T.aCI {(p : E)} ×ˢ I)
  image_eq : ∀ p : (T.marked 2).vertices,
    map p '' (T.aCI {(p : E)} ×ˢ I) =
      T.ad3 {(p : E)}
  central : ∀ (p : (T.marked 2).vertices) x,
    x ∈ T.aCI {(p : E)} → map p (x, 0) = x
  proper : ∀ (p : (T.marked 2).vertices) x,
    x ∈ T.aCI {(p : E)} ×ˢ I →
    (map p x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space)
  positive : ∀ (p : (T.marked 2).vertices) x,
    x ∈ T.aCI {(p : E)} ×ˢ I →
    (0 ≤ T.height p (map p x) ↔ 0 ≤ x.2)
  negative : ∀ (p : (T.marked 2).vertices) x,
    x ∈ T.aCI {(p : E)} ×ˢ I →
    (T.height p (map p x) ≤ 0 ↔ x.2 ≤ 0)
  agrees : ∀ (p q : (T.marked 2).vertices) x,
    x ∈ (T.aCI {(p : E)} ∩
      T.aCI {(q : E)}) ×ˢ I → map p x = map q x
  cEu : ∀ p q : (T.marked 2).vertices,
    map p '' ((T.aCI {(p : E)} ∩
      T.aCI {(q : E)}) ×ˢ I) =
        T.ad3 {(p : E)} ∩ T.ad3 {(q : E)}
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qu E]
variable {T : azB E}
local notation "I" => Icc (-1 : ℝ) 1
structure kmn (P : dZQ T)
    (p : (T.marked 2).vertices) where
  map : E × ℝ → E
  afd : fF map
    ((T.ak6 {(p : E)} ∩ (T.marked 2).space) ×ˢ I)
  injective : InjOn map
    ((T.ak6 {(p : E)} ∩ (T.marked 2).space) ×ˢ I)
  inside : MapsTo map
    ((T.ak6 {(p : E)} ∩ (T.marked 2).space) ×ˢ I)
    (T.ak6 {(p : E)})
  central : ∀ x ∈ T.ak6 {(p : E)} ∩ (T.marked 2).space,
    map (x, 0) = x
  positive : ∀ x ∈ (T.ak6 {(p : E)} ∩ (T.marked 2).space) ×ˢ I,
    0 ≤ T.height p (map x) ↔ 0 ≤ x.2
  negative : ∀ x ∈ (T.ak6 {(p : E)} ∩ (T.marked 2).space) ×ˢ I,
    T.height p (map x) ≤ 0 ↔ x.2 ≤ 0
  proper : ∀ x ∈ (T.ak6 {(p : E)} ∩ (T.marked 2).space) ×ˢ I,
    map x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space
  fwX : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card → (p : E) ∈ s →
    ∀ x ∈ T.aCI s ×ˢ I, map x = P.map s x
  fwY : (T.aiQ p).space ∩ (T.marked 1).space ⊆
    map '' ((T.ak6 {(p : E)} ∩ (T.marked 2).space) ×ˢ I)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex.azB
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qu E] (T : azB E)
theorem iWB (p : (T.marked 2).vertices) :
    ∃ (boundary : Bool) (C : Set C3) (L : (Fin 3 ⊕ Fin 3) → C3 →ₗ[ℝ] ℝ)
      (G : (T.aiQ p).space ≃ₜ C),
      Qm C ∧ Convex ℝ C ∧ (0 : C3) ∈ interior C ∧
      C = {x | ∀ i, L i x ≤ 1} ∧ G.f8 ∧
      (boundary = true ↔ (p : E) ∈ (T.marked 1).space) ∧
      (∀ x : (T.aiQ p).space,
        (x : E) ∈ ((T.aiQ p).link p).space ↔
          (G x : C3) ∈ frontier C) ∧
      (∀ x : (T.aiQ p).space,
        ((G x : C3).2 = 0 ↔ T.height p x = 0) ∧
          (0 ≤ (G x : C3).2 ↔ 0 ≤ T.height p x)) ∧
      (∀ x : (T.aiQ p).space,
        (x : E) ∈ (T.marked 0).space ↔
          (boundary = true → 0 ≤ (G x : C3).1.1)) ∧
      (∀ x : (T.aiQ p).space,
        (x : E) ∈ (T.marked 2).space ↔
          (boundary = true → 0 ≤ (G x : C3).1.1) ∧ (G x : C3).2 = 0) ∧
      ∀ x : (T.aiQ p).space,
        (x : E) ∈ (T.marked 1).space ↔
          boundary = true ∧ (G x : C3).1.1 = 0 := by
  classical
  let N := T.aiQ p
  obtain ⟨hN, hpN, ab8, _⟩ := T.kmo p
  obtain ⟨boundary, f, hf, hinj, hfp, hint, ju, wD, aj9, fq⟩ :=
    T.gbs p 1 one_ne_zero
  simp only [one_mul] at ju
  let J := hf.afc hinj
  have hJ : J.faces.Finite := hf.apx hinj hN
  have hJs : J.space = f '' N.space := hf.akX hinj
  have bpr : (J.jZ 0).space = f '' N.space := by
    have h := hf.df7 hinj hpN
    simpa only [hfp, ab8] using h
  have a2e : (J.link 0).space = f '' (N.link p).space := by
    have h := hf.blI hinj hpN
    simpa only [hfp] using h
  have hzJ : (0 : C3) ∈ J.vertices := by
    rw [hf.aTS hinj]
    exact ⟨p, hpN, hfp⟩
  let c : C3 ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod])
  let A : Bool → C3 →ₗ[ℝ] ℝ := fun k => if k then LinearMap.snd ℝ P2 ℝ else
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ P2 ℝ)
  obtain ⟨C, L, H, hC, hcv, hz, _, hrep, hH, m1q, ahw⟩ :=
    J.fuw hJ hzJ
      (hJs.symm ▸ hint) c A
  let u : N.space ≃ₜ (J.jZ 0).space :=
    (hf.homeomorphImage hN hinj).trans (Homeomorph.setCongr bpr.symm)
  have hu : u.f8 := ⟨f, hf.afb hN, fun _ => rfl⟩
  let G := u.trans H
  have hG : G.f8 := hu.trans hH
  have bc1 : (N.link p).space ⊆ N.space :=
    SimplicialComplex.zV (show N.link p ≤ N from fun _ hs => hs.1)
  have ace (x : N.space) : (x : E) ∈ (N.link p).space ↔
      (G x : C3) ∈ frontier C := by
    have hfx : f x ∈ (J.link 0).space ↔ (x : E) ∈ (N.link p).space := by
      rw [a2e]
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hyx := hinj (bc1 hy) x.property hxy
        simpa only [hyx] using hy
      · exact fun hx => mem_image_of_mem f hx
    exact hfx.symm.trans (m1q (u x))
  have hnormal (x : N.space) : (G x : C3).2 = 0 ↔ (f x).2 = 0 :=
    (ahw true (u x)).1
  have m1r (x : N.space) : 0 ≤ (G x : C3).2 ↔ 0 ≤ (f x).2 :=
    (ahw true (u x)).2
  have iW2 (x : N.space) : (G x : C3).1.1 = 0 ↔ (f x).1.1 = 0 :=
    (ahw false (u x)).1
  have gbt (x : N.space) : 0 ≤ (G x : C3).1.1 ↔ 0 ≤ (f x).1.1 :=
    (ahw false (u x)).2
  have m1s : boundary = true ↔
      (p : E) ∈ (T.marked 1).space := by
    have h := fq p (N.vertices_subset_space hpN)
    simpa only [hfp, Prod.zero_eq_mk, and_true] using h.symm
  refine ⟨boundary, C, L, G, hC, hcv, hz, hrep, hG, m1s, ace, ?_, ?_, ?_, ?_⟩
  · intro x
    have h0 := hnormal x
    have hpos := m1r x
    rw [ju] at h0 hpos
    exact ⟨h0, hpos⟩
  · intro x
    rw [wD x x.property, gbt x]
  · intro x
    rw [aj9 x x.property, gbt x, hnormal x]
  · intro x
    rw [fq x x.property, iW2 x]
end Geometry.SimplicialComplex.azB
end
section
open Set Metric Geometry
namespace Geometry.SimplicialComplex.azB
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qu E] (T : azB E)
open Classical in
theorem m1o (p : (T.marked 2).vertices) (w : ℝ) (hw : w ≠ 0) :
    let N := T.aiQ p
    let Z : Set E :=
      {x | 0 ≤ w * (T.chart p x).2}
    let O := ((N.link p).space ∩ (T.marked 0).space) ∩ Z
    let C := ((N.space ∩ (T.marked 1).space) ∩ Z) ∪ (N.space ∩ (T.marked 2).space)
    c8 C3 ((N.space ∩ (T.marked 0).space) ∩ Z) (O ∪ C) ∧
      c8 (ℝ × ℝ) O (O ∩ C) ∧ (O \ C).Nonempty := by
  classical
  let N := T.aiQ p
  let Z : Set E :=
    {x | 0 ≤ w * (T.chart p x).2}
  let O := ((N.link p).space ∩ (T.marked 0).space) ∩ Z
  let C := ((N.space ∩ (T.marked 1).space) ∩ Z) ∪ (N.space ∩ (T.marked 2).space)
  change c8 C3 ((N.space ∩ (T.marked 0).space) ∩ Z) (O ∪ C) ∧
    c8 (ℝ × ℝ) O (O ∩ C) ∧ (O \ C).Nonempty
  obtain ⟨hN, hpN, ab8, _, _⟩ := T.kmo p
  obtain ⟨boundary, g, hg, hgi, hgp, hgint, hnormal, wD, aj9, cW⟩ :=
    T.gbs p w hw
  let c : C3 ≃L[ℝ] (Fin 3 → ℝ) := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod])
  obtain ⟨kF, hcap⟩ :=
    hg.m1p hN hgi hpN ab8 hgp hgint c boundary
  have bc1 : (N.link p).space ⊆ N.space :=
    SimplicialComplex.zV (show N.link p ≤ N from fun _ hs => hs.1)
  have hbody : SimplicialComplex.dhC N.space g boundary =
      (N.space ∩ (T.marked 0).space) ∩ Z := by
    ext x
    change (x ∈ N.space ∧ (boundary = true → 0 ≤ (g x).1.1) ∧ 0 ≤ (g x).2) ↔
      ((x ∈ N.space ∧ x ∈ (T.marked 0).space) ∧
        0 ≤ w * (T.chart p x).2)
    by_cases hxN : x ∈ N.space
    · rw [← wD x hxN, hnormal]
      tauto
    · tauto
  have hout : SimplicialComplex.cWx (N.link p).space g boundary = O := by
    ext x
    change (x ∈ (N.link p).space ∧
        (boundary = true → 0 ≤ (g x).1.1) ∧ 0 ≤ (g x).2) ↔
      ((x ∈ (N.link p).space ∧ x ∈ (T.marked 0).space) ∧
        0 ≤ w * (T.chart p x).2)
    by_cases hxL : x ∈ (N.link p).space
    · rw [← wD x (bc1 hxL), hnormal]
      tauto
    · tauto
  have aaD : SimplicialComplex.duW N.space g boundary = C := by
    ext x
    constructor
    · rintro ⟨hxN, hr, hn, hF | hD⟩
      · have hn' : x ∈ Z := by
          change 0 ≤ w * (T.chart p x).2
          rwa [hnormal x] at hn
        exact Or.inl ⟨⟨hxN, (cW x hxN).mpr hF⟩, hn'⟩
      · exact Or.inr ⟨hxN, (aj9 x hxN).mpr ⟨hr, hD⟩⟩
    · rintro (⟨⟨hxN, hxF⟩, hn⟩ | ⟨hxN, hxD⟩)
      · have hxG := (cW x hxN).mp hxF
        refine ⟨hxN, ?_, (hnormal x).symm ▸ hn, Or.inl hxG⟩
        intro _
        exact hxG.2.ge
      · obtain ⟨hr, hz⟩ := (aj9 x hxN).mp hxD
        exact ⟨hxN, hr, hz.ge, Or.inr hz⟩
  rw [hbody, hout, aaD] at kF
  rw [hout, aaD] at hcap
  obtain ⟨x, hx, hnot⟩ := hcap.sdiff_nonempty
  exact ⟨kF, hcap, x, hx, fun hC => hnot ⟨hx, hC⟩⟩
end Geometry.SimplicialComplex.azB
end
section
open Set Metric Geometry unitInterval
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abBc
    {X ι κ ν : Type*} [Qc X] [Finite κ]
    {e : ι → Qe X V3} {N Y F : Set X}
    (hN : j3 e N) (hY : IsOpen Y) (j8 : Y ∩ frontier N = F)
    (B : κ → Qe X V3) (src dst : κ → ν) (f : ν → X)
    (lV : ∀ k i, (e i).symm.trans (B k) ∈ jz V3)
    (hfY : ∀ v, f v ∈ Y) (U : κ → Set X) (hU : ∀ k, IsOpen (U k))
    (hsrc : ∀ k, f (src k) ∈ (B k).source)
    (hdst : ∀ k, f (dst k) ∈ (B k).source)
    (u6 : ∀ k, segment ℝ (B k (f (src k))) (B k (f (dst k))) ⊆
      (B k).target ∩ (B k).symm ⁻¹' U k) :
    ∃ (p : ν → C(I, X)) (H : κ → C(I × I, X)),
      (∀ v, p v 0 = f v) ∧ (∀ v t, p v t ∈ Y) ∧
      (∀ v, f v ∉ F → ∀ t, p v t = f v) ∧
      (∀ v (t : I), 0 < (t : ℝ) → p v t ∉ F) ∧
      (∀ k z, H k z ∈ U k) ∧
      (∀ k t, H k (t, 0) = p (src k) t ∧ H k (t, 1) = p (dst k) t) ∧
      (∀ k t s, H k (t, s) = (B k).symm
        (AffineMap.lineMap (B k (p (src k) t)) (B k (p (dst k) t)) (s : ℝ))) ∧
      (∀ k t s, B k (H k (t, s)) =
        AffineMap.lineMap (B k (p (src k) t)) (B k (p (dst k) t)) (s : ℝ)) ∧
      (∀ k, e5 e
        ((B k).symm ∘ AffineMap.lineMap (B k (p (src k) 1)) (B k (p (dst k) 1)))
        (Icc (0 : ℝ) 1)) ∧
      ∀ k s, H k (0, s) = (B k).symm
        (AffineMap.lineMap (B k (f (src k))) (B k (f (dst k))) (s : ℝ)) := by
  classical
  obtain ⟨O, V, hO, hV, adh⟩ :=
    OpenPartialHomeomorph.abBd B src dst f U hU hsrc hdst u6
  choose p hp0 hpO bM6 c5L using fun v =>
    hN.rgt hY j8 (hO v).1 (hfY v) (hO v).2
  have iXX (t : I) (k : κ) := adh (fun v => p v t) (fun v => (hpO v t).1) k
  let A : κ → I × I → V3 := fun k z =>
    AffineMap.lineMap (B k (p (src k) z.1)) (B k (p (dst k) z.1)) (z.2 : ℝ)
  have hAV (k : κ) (z : I × I) : A k z ∈ V k :=
    (iXX z.1 k).2.2 (lineMap_mem_segment ℝ _ _ z.2.property)
  have hAc (k : κ) : Ql (A k) := by
    have hl : Ql (fun z : I × I => B k (p (src k) z.1)) :=
      (B k).continuousOn.comp_continuous ((p (src k)).continuous.comp continuous_fst)
        (fun z => (iXX z.1 k).1)
    have hr : Ql (fun z : I × I => B k (p (dst k) z.1)) :=
      (B k).continuousOn.comp_continuous ((p (dst k)).continuous.comp continuous_fst)
        (fun z => (iXX z.1 k).2.1)
    simp only [A, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    exact ((continuous_subtype_val.comp continuous_snd).smul (hr.sub hl)).add hl
  let H : κ → C(I × I, X) := fun k => ⟨(B k).symm ∘ A k,
    (B k).symm.continuousOn.comp_continuous (hAc k)
      (fun z => (hV k).2.2.1 (hAV k z))⟩
  refine ⟨p, H, hp0, fun v t => (hpO v t).2, bM6, c5L,
    fun k z => (hV k).2.2.2 (hAV k z), ?_, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro k t
    constructor
    · change (B k).symm (AffineMap.lineMap _ _ (0 : ℝ)) = _
      rw [AffineMap.lineMap_apply_zero, (B k).left_inv (iXX t k).1]
    · change (B k).symm (AffineMap.lineMap _ _ (1 : ℝ)) = _
      rw [AffineMap.lineMap_apply_one, (B k).left_inv (iXX t k).2.1]
  · intro k t s
    exact (B k).right_inv ((hV k).2.2.1 (hAV k (t, s)))
  · intro k
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ :=
      aa2 (show (0 : ℝ) < 1 from zero_lt_one)
    let L : ℝ →ᴬ[ℝ] V3 :=
      ContinuousAffineMap.lineMap (B k (p (src k) 1)) (B k (p (dst k) 1))
    have hL := (K.wY L).afb hK
    have hmap : MapsTo L K.space (B k).target := by
      intro s hs
      have hsI : s ∈ I := by change s ∈ Icc (0 : ℝ) 1; rwa [← hKI]
      exact (hV k).2.2.1 (hAV k (1, ⟨s, hsI⟩))
    have hPL := f6s e (B k)
      (fun x _ => hN.cover x) (lV k) K hK hL hmap
    simpa only [L, ContinuousAffineMap.coe_lineMap_eq, hKI] using hPL
  · intro k s
    change (B k).symm (AffineMap.lineMap _ _ (s : ℝ)) = _
    rw [hp0, hp0]
end PoincareMT.aY
end
section
open Set Geometry Geometry.SimplicialComplex unitInterval
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abA4
    {E X ι : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [Qu E] [Qc X]
    {e : ι → Qe X V3} {N Y F : Set X}
    (hN : j3 e N) (hY : IsOpen Y) (j8 : Y ∩ frontier N = F)
    (B : Qe X V3)
    (lV : ∀ i, (e i).symm.trans B ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {S : Set E} (hS : Qm S) (b3H : Convex ℝ S)
    (c : E) (hc : c ∈ interior S) (hKS : K.space = frontier S)
    (f b : E → X) (A : E →ᴬ[ℝ] V3)
    (bq6 : MapsTo f S B.source) (dw4 : EqOn (B ∘ f) A S)
    (hb : K.n9 (B ∘ b))
    {W : Set V3} (amu : IsOpen W) (m2D : Convex ℝ W)
    (b87 : W ⊆ B.target) (hWY : MapsTo B.symm W Y)
    (hfW : MapsTo A S W)
    (D : C(I × frontier S, X))
    (bkJ : ∀ z, D z ∈ B.source) (hDW : ∀ z, B (D z) ∈ W)
    (hD0 : ∀ u : frontier S, D (0, u) = f u)
    (hD1 : ∀ u : frontier S, D (1, u) = b u) :
    ∃ (L : SimplicialComplex ℝ E) (g : E → X) (H : C(I × S, X)),
      L.faces.Finite ∧ L.space = S ∧ K ≤ L ∧ L.vertices = insert c K.vertices ∧
      (∀ s ∈ K.faces, insert c s ∈ L.faces) ∧
      (∀ s, s ∈ L.faces ↔ s.Nonempty ∧ (s.erase c = ∅ ∨ s.erase c ∈ K.faces)) ∧
      L.n9 (B ∘ g) ∧ e5 e g S ∧
      g c ∉ F ∧ EqOn g b (frontier S) ∧
      (∀ x ∈ S, g x ∈ B.source ∧ B (g x) ∈ W ∧ g x ∈ Y) ∧
      (∀ z, H z ∈ B.source ∧ B (H z) ∈ W ∧ H z ∈ Y) ∧
      (∀ u ∈ frontier S, ∀ r ∈ Icc (0 : ℝ) 1,
        B (g ((1 - r) • c + r • u)) =
          (1 - r) • B (g c) + r • B (b u)) ∧
      (∀ x : S, H (0, x) = f x) ∧ (∀ x : S, H (1, x) = g x) ∧
      ∀ (t : I) (u : frontier S),
        H (t, ⟨u, hS.isClosed.frontier_subset u.property⟩) = D (t, u) := by
  classical
  have hcS : c ∈ S := interior_subset hc
  have hfc : B (f c) ∈ W := by
    change (B ∘ f) c ∈ W
    rw [dw4 hcS]
    exact hfW hcS
  have hfcY : f c ∈ Y := by
    simpa only [B.left_inv (bq6 hcS)] using hWY hfc
  have hO : IsOpen (B.source ∩ B ⁻¹' W) :=
    B.continuousOn.isOpen_inter_preimage B.open_source amu
  obtain ⟨p, hp0, hpO, bM6, c5L⟩ :=
    hN.rgt hY j8 hO hfcY ⟨bq6 hcS, hfc⟩
  have hpa : B (p 1) ∈ W := (hpO 1).1.2
  let C : C(I × frontier S, W) :=
    ⟨fun z => ⟨B (D z), hDW z⟩,
      (B.continuousOn.comp_continuous D.continuous bkJ).subtype_mk _⟩
  have hC0 (u : frontier S) : (C (0, u) : V3) = A u := by
    change B (D (0, u)) = A u
    rw [hD0]
    exact dw4 (hS.isClosed.frontier_subset u.property)
  have hC1 (u : frontier S) : (C (1, u) : V3) = (B ∘ b) u := by
    change B (D (1, u)) = B (b u)
    rw [hD1]
  obtain ⟨L, q, Hq, hL, hLS, hKL, hLv, hcone, q7, hq, akv, hqc, hqb,
    hqW, m2E, hH0, hH1, hHB⟩ :=
    hb.abA6 hK hS b3H c hc hKS
      m2D A hfW C hC0 hC1 (B (p 1)) hpa
  let g : E → X := B.symm ∘ q
  have kmR : EqOn (B ∘ g) q S := fun x hx => B.right_inv (b87 (hqW hx))
  let H : C(I × S, X) :=
    ⟨fun z => B.symm (Hq z),
      B.symm.continuousOn.comp_continuous
        (continuous_subtype_val.comp Hq.continuous) (fun z => b87 (Hq z).property)⟩
  have hgc : g c = p 1 := by
    change B.symm (q c) = p 1
    rw [hqc, B.left_inv (hpO 1).1.1]
  have abw : e5 e g S := by
    have h := f6s e B
      (fun x _ => hN.cover x) lV L hL (hLS.symm ▸ akv)
      (fun x hx => b87 (hqW (hLS.subset hx)))
    simpa only [hLS] using h
  refine ⟨L, g, H, hL, hLS, hKL, hLv, hcone, q7, ?_, abw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hq.congr (hLS.symm ▸ kmR.symm)
  · rw [hgc]
    exact c5L 1 zero_lt_one
  · intro u hu
    change B.symm (q u) = b u
    rw [hqb hu]
    exact B.left_inv (hD1 ⟨u, hu⟩ ▸ bkJ (1, ⟨u, hu⟩))
  · intro x hx
    refine ⟨B.map_target (b87 (hqW hx)), ?_, hWY (hqW hx)⟩
    change (B ∘ g) x ∈ W
    rw [kmR hx]
    exact hqW hx
  · intro z
    refine ⟨B.map_target (b87 (Hq z).property), ?_, hWY (Hq z).property⟩
    change B (B.symm (Hq z)) ∈ W
    rw [B.right_inv (b87 (Hq z).property)]
    exact (Hq z).property
  · intro u hu r hr
    have hxu : (1 - r) • c + r • u ∈ S :=
      b3H hcS (hS.isClosed.frontier_subset hu) (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
    change (B ∘ g) ((1 - r) • c + r • u) = (1 - r) • (B ∘ g) c + r • B (b u)
    rw [kmR hxu, kmR hcS, m2E u hu r hr, hqc]
    rfl
  · intro x
    change B.symm (Hq (0, x)) = f x
    rw [hH0, ← dw4 x.property]
    exact B.left_inv (bq6 x.property)
  · intro x
    change B.symm (Hq (1, x)) = B.symm (q x)
    rw [hH1]
  · intro t u
    change B.symm (Hq (t, ⟨u, hS.isClosed.frontier_subset u.property⟩)) = D (t, u)
    rw [hHB]
    exact B.left_inv (bkJ (t, u))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X ι : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qu E] [Qc X]
theorem abCA
    (e : ι → OpenPartialHomeomorph X V3)
    (K J : SimplicialComplex ℝ E) (hJK : J ≤ K) (g : E → X) (N : Set X)
    (hgi : InjOn g K.space) (cW : MapsTo g J.space (frontier N))
    (ac6 : ∀ p ∈ K.vertices, ∃ C : OpenPartialHomeomorph X V3,
      (∀ i, (e i).symm.trans C ∈ jz V3) ∧
      MapsTo g (K.jZ p).space C.source ∧
      (K.jZ p).n9 (C ∘ g) ∧
      (C.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ C.source, y ∈ N ↔ 0 ≤ ell (C y)))
    (b : Module.Basis (Fin 3) ℝ V3)
    (t : Finset E) (ht : t ∈ J.faces) (p : Fin 3 → E)
    (hp : AffineIndependent ℝ p) (hpt : ∀ k, p k ∈ t) :
    let charts := {H : OpenPartialHomeomorph X V3 |
      ∀ i, (e i).symm.trans H ∈ jz V3}
    let q : charts → OpenPartialHomeomorph X V3 := Subtype.val
    ∀ (hq : ∀ H D, (q H).symm.trans (q D) ∈ jz V3)
      (label : ∀ H, LocallyConstant {z : J.space | g z ∈ (q H).source} buv),
      (∀ H D (z : J.space) (hH : g z ∈ (q H).source) (hD : g z ∈ (q D).source),
        (label D ⟨z, hD⟩).val =
          a8o q hq H D ⟨g z, hH, hD⟩ * (label H ⟨z, hH⟩).val) →
      ∃ s : SignType, s ≠ 0 ∧
        ∀ (H : charts) (ell : V3 →ᴬ[ℝ] ℝ) (n : V3)
          (_hn : ell.contLinear n = 1)
          (hH : MapsTo g (convexHull ℝ (range p)) (q H).source)
          (_hside : ∀ y ∈ (q H).source, y ∈ N ↔ 0 ≤ ell (q H y))
          (D : E →ᴬ[ℝ] V3) (_hD : EqOn (q H ∘ g) D (convexHull ℝ (range p)))
          (z : convexHull ℝ (range p)),
          s = (label H ⟨⟨z, J.convexHull_subset_space ht
            (convexHull_mono (by rintro _ ⟨k, rfl⟩; exact hpt k) z.property)⟩,
              hH z.property⟩).val *
            SignType.sign (b.det ![q H (g (p 1)) - q H (g (p 0)),
              q H (g (p 2)) - q H (g (p 0)), n]) := by
  intro charts q hq label apo
  have oD : convexHull ℝ (range p) ⊆ J.space :=
    fun _ hx => J.convexHull_subset_space ht
      (convexHull_mono (by rintro _ ⟨k, rfl⟩; exact hpt k) hx)
  have hp0 : p 0 ∈ J.vertices := J.mem_vertices.mpr
    (J.down_closed ht (Finset.singleton_subset_iff.mpr (hpt 0)) (Finset.singleton_nonempty _))
  obtain ⟨C, ell, n, hC, hsource, aWW, hi, hn, kH, adH⟩ :=
    rgP e K J hJK g N hgi cW ac6 (p 0) hp0
  let H : charts := ⟨C, hC⟩
  have bcP : t ∈ (J.jZ (p 0)).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hpt 0)] using ht⟩
  have aJQ : convexHull ℝ (range p) ⊆ (J.jZ (p 0)).space :=
    fun _ hx => (J.jZ (p 0)).convexHull_subset_space bcP
      (convexHull_mono (by rintro _ ⟨k, rfl⟩; exact hpt k) hx)
  have hHs : MapsTo g (convexHull ℝ (range p)) (q H).source :=
    fun _ hx => hsource (aJQ hx)
  obtain ⟨A, hA⟩ := aWW t bcP
  have hAp : EqOn (q H ∘ g) A (convexHull ℝ (range p)) :=
    fun _ hx => hA (convexHull_mono (by rintro _ ⟨k, rfl⟩; exact hpt k) hx)
  let z0 : convexHull ℝ (range p) := ⟨p 0, subset_convexHull ℝ _ (mem_range_self 0)⟩
  let s := (label H ⟨⟨z0, oD z0.property⟩, hHs z0.property⟩).val *
    SignType.sign (b.det ![C (g (p 1)) - C (g (p 0)), C (g (p 2)) - C (g (p 0)), n])
  have rg0 : InjOn g J.space := hgi.mono (Geometry.SimplicialComplex.zV hJK)
  have hdet := abCv J g N rg0 cW b p hp oD
    C ell n hn hHs kH A hAp
  refine ⟨s, ?_, ?_⟩
  · apply mul_ne_zero
    · exact (label H ⟨⟨z0, oD z0.property⟩, hHs z0.property⟩).property
    · exact sign_ne_zero.mpr hdet
  · intro D m n' hn' hDs km4 B hB w
    exact abCs J g N q hq label apo b p hp oD
      rg0 cW H D ell m n n' hn hn' hHs hDs kH km4 A B hAp hB z0 w
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abCm
    {E X ι : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qu E] [Qc X]
    (e : ι → Qe X V3)
    (K A : SimplicialComplex ℝ E) (hAK : A ≤ K) (g : E → X) (N : Set X)
    (hgi : InjOn g K.space) (cW : MapsTo g A.space (frontier N))
    (ac6 : ∀ p ∈ K.vertices, ∃ C : Qe X V3,
      (∀ i, (e i).symm.trans C ∈ jz V3) ∧
      MapsTo g (K.jZ p).space C.source ∧
      (K.jZ p).n9 (C ∘ g) ∧
      (C.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ C.source, y ∈ N ↔ 0 ≤ ell (C y)))
    (b : Module.Basis (Fin 3) ℝ V3)
    {s t u : Finset E} (hs : s ∈ A.faces) (ht : t ∈ A.faces) (hu : u ∈ A.faces)
    (hsc : s.card = 2) (htc : t.card = 3) (huc : u.card = 3)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (p : Fin 3 → E) (hp : AffineIndependent ℝ p)
    (hp0 : p 0 ∈ s) (hpt : ∀ i, p i ∈ t)
    (hsp : ∀ x ∈ s, x = p 0 ∨ x = p 1) :
    ∃ (C : Qe X V3) (ell : V3 →ᴬ[ℝ] ℝ) (n : V3) (q : E),
      (∀ i, (e i).symm.trans C ∈ jz V3) ∧
      MapsTo g (A.jZ (p 0)).space C.source ∧
      (A.jZ (p 0)).n9 (C ∘ g) ∧
      ell.contLinear n = 1 ∧
      (∀ y ∈ C.source, y ∈ N ↔ 0 ≤ ell (C y)) ∧
      q ∉ s ∧ u = insert q s ∧
      b.det ![C (g (p 1)) - C (g (p 0)), C (g (p 2)) - C (g (p 0)), n] *
        b.det ![C (g (p 1)) - C (g (p 0)), C (g q) - C (g (p 0)), n] < 0 := by
  have hpA : p 0 ∈ A.vertices := A.mem_vertices.mpr
    (A.down_closed hs (Finset.singleton_subset_iff.mpr hp0) (Finset.singleton_nonempty _))
  obtain ⟨C, ell, n, lV, hsource, aWW, hi, hn, kH, adH⟩ :=
    rgP e K A hAK g N hgi cW ac6 (p 0) hpA
  have hs' : s ∈ (A.jZ (p 0)).faces :=
    ⟨hs, by simpa only [Finset.insert_eq_of_mem hp0] using hs⟩
  have ht' : t ∈ (A.jZ (p 0)).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hp0)] using ht⟩
  have hu' : u ∈ (A.jZ (p 0)).faces :=
    ⟨hu, by simpa only [Finset.insert_eq_of_mem (hsu hp0)] using hu⟩
  obtain ⟨q, hqs, hqu, hdet⟩ := aWW.abCn
    (A.jZ (p 0)) (C ∘ g) hi b ell n hn adH
    hs' ht' hu' hsc htc huc hst hsu htu p hp hpt hsp
  refine ⟨C, ell, n, q, lV, hsource, aWW, hn, kH, hqs, ?_, hdet⟩
  convert! hqu
end PoincareMT.aY
end
section
namespace Geometry
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem rgS
    (b : Module.Basis (Fin 3) ℝ E) (p : Fin 3 → E) (n : E) (i : Fin 3) :
    b.det ![p (i.succAbove 1) - p (i.succAbove 0),
        p i - p (i.succAbove 0), n] =
      (-1 : ℝ) ^ i.val * b.det ![p 1 - p 0, p 2 - p 0, n] := by
  fin_cases i
  all_goals
    simp [Fin.succAbove, Module.Basis.det_apply, Module.Basis.toMatrix_apply, Matrix.det_fin_three]
    <;> ring
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abDc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K A D : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype D.faces]
    (hAK : A ≤ K) (hDK : D ≤ K)
    (dht : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    (iX3 : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ D.vertices) → s ∈ D.faces)
    {n : ℕ} (p : Fin (n + 2) → E) (hinj : Function.Injective p)
    (am4 : A.vertices = range p)
    (u6 : ∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ A.faces)
    (hcover : A.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ))
    (kS : A.space ∩ D.space = {p 0, p (Fin.last (n + 1))})
    (ahJ : ∀ v ∈ A.vertices,
      c8 (Fin 3 → ℝ) (K.m6 {v}).space
        (((K.m6 {v}).link v).space ∪
          (D.m6 {v}).space))
    (a5d : ∀ s ∈ A.faces, s.card = 2 →
      c8 (ℝ × ℝ) (K.m6 s).space
        ((K.m6 s).link (s.centroid ℝ id)).space) :
    let T := fun i : Fin (n + 2) =>
      ((K.m6 {p i}).link (p i)).space ∪
        (D.m6 {p i}).space
    let J := fun i : Fin (n + 1) => (K.m6 {p i.castSucc, p i.succ}).space
    let Q := fun i : Fin (n + 1) =>
      ((K.m6 {p i.castSucc, p i.succ}).link
        (({p i.castSucc, p i.succ} : Finset E).centroid ℝ id)).space
    c8 ((ℝ × ℝ) × ℝ) (K.ai9 A).space
        ((⋃ i, T i) \ ⋃ i, J i \ Q i) ∧
      (D.m6 {p 0}).space ⊆ ((⋃ i, T i) \ ⋃ i, J i \ Q i) ∧
      (D.m6 {p (Fin.last (n + 1))}).space ⊆
        ((⋃ i, T i) \ ⋃ i, J i \ Q i) ∧
      (K.ai9 A).space ∩ D.space =
        (D.m6 {p 0}).space ∪
          (D.m6 {p (Fin.last (n + 1))}).space := by
  let B := fun i : Fin (n + 2) => (K.m6 {p i}).space
  let T := fun i : Fin (n + 2) =>
    ((K.m6 {p i}).link (p i)).space ∪
      (D.m6 {p i}).space
  let J := fun i : Fin (n + 1) => (K.m6 {p i.castSucc, p i.succ}).space
  let Q := fun i : Fin (n + 1) =>
    ((K.m6 {p i.castSucc, p i.succ}).link
      (({p i.castSucc, p i.succ} : Finset E).centroid ℝ id)).space
  have hp (i : Fin (n + 2)) : p i ∈ A.vertices := by
    rw [am4]
    exact mem_range_self i
  have hpne : p 0 ≠ p (Fin.last (n + 1)) := by
    intro he
    have hv := congrArg Fin.val (hinj he)
    change 0 = n + 1 at hv
    omega
  obtain ⟨bnG, f7W, hne₁, _⟩ := K.m0Q
    A D hAK hDK dht hpne kS
  have hfinite : (A.space ∩ D.space).Finite := by
    rw [kS]
    exact (finite_singleton _).insert _
  have hcard (i : Fin (n + 1)) : ({p i.castSucc, p i.succ} : Finset E).card = 2 := by
    have hne : p i.castSucc ≠ p i.succ := by
      intro he
      have hv := congrArg Fin.val (hinj he)
      change i.val = i.val + 1 at hv
      omega
    simp [hne]
  obtain ⟨axW, abz, acH, eiD⟩ :=
    K.mYW A hAK dht p hinj hp u6 hcover
  let c : (Fin 3 → ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  have hB (i : Fin (n + 2)) : c8 ((ℝ × ℝ) × ℝ) (B i) (T i) :=
    (ahJ (p i) (hp i)).blH c
  have hJ (i : Fin (n + 1)) : c8 (ℝ × ℝ) (J i) (Q i) :=
    a5d _ (u6 i) (hcard i)
  have fq (i : Fin (n + 1)) : J i ⊆ T i.castSucc ∧ J i ⊆ T i.succ :=
    ⟨(abz i).1.trans subset_union_left, (abz i).2.trans subset_union_left⟩
  have e3x (v : E) : (D.m6 {v}).space ⊆ D.space :=
    fun _ hx => D.azA.aaN.subset
      (zV (D.bbp {v}) hx)
  have kO (i : Fin (n + 1)) :
      Disjoint (D.m6 {p 0}).space (J i) ∧
        Disjoint (D.m6 {p (Fin.last (n + 1))}).space (J i) := by
    have hd := (K.iVq A D hAK hDK iX3 hfinite
      (u6 i) (hcard i)).1
    exact ⟨hd.symm.mono (e3x _) Subset.rfl, hd.symm.mono (e3x _) Subset.rfl⟩
  have hchain := abDE B T J Q hB hJ axW fq
    acH eiD subset_union_right subset_union_right f7W hne₁ kO
  have oL : (K.ai9 A).space = ⋃ i, B i := by
    rw [K.cVy, am4]
    ext x
    constructor
    · intro hx
      obtain ⟨v, ⟨i, rfl⟩, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨i, hxi⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨p i, mem_range_self i, hxi⟩
  rw [← oL] at hchain
  exact ⟨hchain.1, hchain.2.1, hchain.2.2, bnG⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem iXp
    {E X ι : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qu E] [Qc X] [T2Space X]
    {e : ι → Qe X V3}
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space)
    (C : A.lJ.pZ.ConnectedComponent)
    (hcount : Nat.card (A.abX C).vertices +
      Nat.card (Triangle
        (A.abX C).lJ.toPreAbstractSimplicialComplex) =
      Nat.card (Edge
        (A.abX C).lJ.toPreAbstractSimplicialComplex) + 2) :
    Nonempty (oG e (g '' (A.abX C).space)) := by
  obtain ⟨b, hb⟩ := A.abxc
    (hK.subset hAK) C hpure k9 abz hcount
  exact eBz K hg hgi
    (SimplicialComplex.zV ((A.aqj C).trans hAK)) b hb
end PoincareMT.aY
end
section
open Set Geometry Metric wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Square" => _root_.dO.aeD 8 0
private theorem mTr : m9 8 0 ⊆ Square := by
  intro x hx
  exact (_root_.dO.a0d 8 0 x).mpr
    (by simpa using (arO.mp hx).1)
private theorem mN0 :
    m9 8 0 = frontier Square := by
  ext x
  rw [arO, _root_.dO.bey]
  simp only [neg_zero, mem_Icc]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
theorem mLd :
    ∃ (j : Circle ≃ₜ Q2) (f : P2 → V2),
      fF f Square ∧
      (∀ z, (j z : V2) = f (aen 8 (by norm_num) (z, 0))) ∧
      fF
        (fun s : ℝ ↦ (j ((32 * s : ℝ) : Circle) : V2)) (Icc 0 1) := by
  classical
  obtain ⟨e, he, heb⟩ := (_root_.dO.brN
    (L := 8) (u := 0) (by norm_num)).aXz
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  obtain ⟨f, hf, hev⟩ := he
  have heb' (x : Square) : (x : P2) ∈ m9 8 0 ↔ (e x : V2) ∈ Q2 := by
    rw [mN0]
    simpa only [frontier_closedBall _ one_ne_zero] using heb x
  let b : m9 8 0 ≃ₜ Q2 :=
    { toFun := fun x ↦ ⟨e ⟨x, mTr x.property⟩,
        (heb' _).mp x.property⟩
      invFun := fun y ↦ ⟨e.symm ⟨y, sphere_subset_closedBall y.property⟩,
        (heb' _).mpr (by simpa only [e.apply_symm_apply] using y.property)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change (e.symm (e ⟨x, mTr x.property⟩) : P2) = x
        exact congrArg Subtype.val (e.symm_apply_apply _)
      right_inv := by
        intro y
        apply Subtype.ext
        change (e (e.symm ⟨y, sphere_subset_closedBall y.property⟩) : V2) = y
        exact congrArg Subtype.val (e.apply_symm_apply _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨a, ha⟩ := cEp (L := 8) (d := 0)
    (by norm_num) (by norm_num) (by norm_num)
  let a₀ : Circle ≃ₜ m9 8 0 :=
    { toFun := fun z ↦ a (z, ⟨0, by norm_num⟩)
      invFun := fun x ↦ (a.symm x).1
      left_inv := by intro z; exact congrArg Prod.fst (a.symm_apply_apply _)
      right_inv := by
        intro x
        have hz : (a.symm x).2 = ⟨0, by norm_num⟩ := by
          apply Subtype.ext
          exact le_antisymm (a.symm x).2.property.2
            (by simpa only [neg_zero] using (a.symm x).2.property.1)
        change a ((a.symm x).1, ⟨0, by norm_num⟩) = x
        rw [← hz]
        exact a.apply_symm_apply x
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let j := a₀.trans b
  have hj (z : Circle) : (j z : V2) = f (aen 8 (by norm_num) (z, 0)) := by
    exact (hev _).trans (congrArg f (ha (z, ⟨0, by norm_num⟩)))
  refine ⟨j, f, hf, hj, ?_⟩
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  let scale : ℝ →ᴬ[ℝ] P2 :=
    ((32 : ℝ) • ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ 0)
  have jg : fF scale (Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKI, K.wY scale⟩
  have z8 := (cpr
    (L := 8) (d := 1) (by norm_num) (by norm_num)).comp jg (by
      intro s hs
      change (32 * s, (0 : ℝ)) ∈ rectangle (4 * 8) 1
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by norm_num⟩)
  have q4E (s : ℝ) (hs : s ∈ Icc 0 1) :
      aRz 8 (scale s) = aen 8 (by norm_num)
        (((32 * s : ℝ) : Circle), 0) := by
    exact (bBr (L := 8) (t := 0) (s := 32 * s) (by norm_num) (by norm_num)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩).symm
  have hmap : MapsTo (aRz 8 ∘ scale) (Icc 0 1) Square := by
    intro s hs
    rw [Function.comp_apply, q4E s hs]
    apply mTr
    rw [← ha (((32 * s : ℝ) : Circle), ⟨0, by norm_num⟩)]
    exact (a (((32 * s : ℝ) : Circle), ⟨0, by norm_num⟩)).property
  exact (hf.comp z8 hmap).congr (fun s hs ↦ by
    dsimp only [Function.comp_apply]
    rw [q4E s hs, hj])
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "I" => Icc (0 : ℝ) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
private theorem aa95 (positive : Bool)
    (a : Bool → ℝ) (ha : ∀ b, a b ∈ Icc 0 32)
    (e : Bool → I ≃ₜ I) (he : ∀ b, (e b).f8)
    (h0 : ∀ b, (e b ⟨0, by norm_num⟩ : ℝ) = 0)
    (h1 : ∀ b, (e b ⟨1, by norm_num⟩ : ℝ) = 1) :
    ∃ H : Ann ≃ₜ Ann, H.f8 ∧ ∀ (b : Bool) (s : I),
      H (ab3 b ((32 * (s : ℝ) : ℝ) : Circle)) =
        ab3 b (((a b +
          (if positive then 32 * (e b s : ℝ) else -(32 * (e b s : ℝ)))) : ℝ) : Circle) := by
  obtain ⟨A, hA, hAv⟩ := aa92 e he h0 h1
  have kiX (b : Bool) (s : I) :
      A (ab3 b ((32 * (s : ℝ) : ℝ) : Circle)) =
        ab3 b ((32 * (e b s : ℝ) : ℝ) : Circle) := Subtype.ext (hAv b s)
  obtain ⟨S, hS, hSv⟩ := aa9U a ha
  cases positive
  · obtain ⟨R, hR, hRv⟩ := aa9S
    refine ⟨A.trans (R.trans S), hA.trans (hR.trans hS), ?_⟩
    intro b s
    change S (R (A _)) = _
    rw [kiX, hRv, hSv]
    simp only [Bool.false_eq_true, ↓reduceIte, AddCircle.coe_add, AddCircle.coe_neg, add_comm]
  · refine ⟨A.trans S, hA.trans hS, ?_⟩
    intro b s
    change S (A _) = _
    rw [kiX, hSv]
    simp only [↓reduceIte, AddCircle.coe_add, add_comm]
theorem kiW (q : Bool → Circle ≃ₜ Circle)
    (H : (⟨q false, (q false).continuous⟩ : C(Circle, Circle)).Homotopy
      ⟨q true, (q true).continuous⟩)
    (hq : ∀ b, fF (fun s : ℝ ↦ aen 8 (by norm_num)
      (q b ((32 * s : ℝ) : Circle), if b then 1 else -1)) I) :
    ∃ A : Ann ≃ₜ Ann, A.f8 ∧
      ∀ (b : Bool) (z : Circle), A (ab3 b z) = ab3 b (q b z) := by
  classical
  have hi (b : Bool) := aa9V (q b)
    (u := if b then 1 else -1) (by cases b <;> norm_num) (hq b)
  choose a positive e ha he h0 h1 hv using hi
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  have hsign : positive false = positive true :=
    AddCircle.aa96
      ⟨q false, (q false).continuous⟩ ⟨q true, (q true).continuous⟩ H
      (a false) (a true) (positive false) (positive true)
      ⟨e false, (e false).continuous⟩ ⟨e true, (e true).continuous⟩
      (h0 false) (h1 false) (h0 true) (h1 true)
      (by intro s; convert hv false s using 1 <;> norm_num)
      (by intro s; convert hv true s using 1 <;> norm_num)
  obtain ⟨A, hA, hAv⟩ := aa95 (positive false) a
    (fun b ↦ ⟨(ha b).1, (ha b).2.le⟩) e he h0 h1
  refine ⟨A, hA, ?_⟩
  intro b z
  let t : ℝ := AddCircle.equivIco (4 * (8 : ℝ)) 0 z
  have ht : t ∈ Icc 0 32 := by
    have hh := (AddCircle.equivIco (4 * (8 : ℝ)) 0 z).property
    change 0 ≤ t ∧ t < 0 + 4 * 8 at hh
    norm_num at hh
    exact ⟨hh.1, hh.2.le⟩
  have htz : (t : Circle) = z := AddCircle.coe_equivIco
  let s : I := ⟨t / 32, by constructor <;> linarith [ht.1, ht.2]⟩
  have hs : 32 * (s : ℝ) = t := by dsimp [s]; ring
  have hsb : positive false = positive b := by cases b; rfl; exact hsign
  have hh := hAv b s
  rw [hsb, ← hv b s, hs, htz] at hh
  exact hh
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval wZ
namespace PoincareMT.aY.dO
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
noncomputable def bYZ : C(I × Circle, Ann) where
  toFun z := ⟨aen 8 (by norm_num) (z.2, 2 * (z.1 : ℝ) - 1),
    _root_.dO.ax1 (by norm_num) (by norm_num) z.2
      ⟨2 * (z.1 : ℝ) - 1, by constructor <;> linarith [z.1.property.1, z.1.property.2]⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (kiU (L := 8) (d := 1) (by norm_num) (by norm_num)).comp
      (continuous_snd.prodMk (Continuous.subtype_mk (by fun_prop)
        (fun z ↦ by constructor <;> linarith [z.1.property.1, z.1.property.2])))
@[simp] theorem gUA (z : Circle) :
    bYZ (0, z) = ab3 false z := by
  apply Subtype.ext
  change aen 8 (by norm_num) (z, 2 * (0 : ℝ) - 1) =
    aen 8 (by norm_num) (z, -1)
  norm_num
@[simp] theorem gUB (z : Circle) :
    bYZ (1, z) = ab3 true z := by
  apply Subtype.ext
  change aen 8 (by norm_num) (z, 2 * (1 : ℝ) - 1) =
    aen 8 (by norm_num) (z, 1)
  norm_num
noncomputable def mTp
    {X : Type*} [Qc X] (c : C(Ann, X)) (radial : C(X, Circle))
    (q : Bool → C(Circle, Circle))
    (apy : ∀ b z, radial (c (ab3 b z)) = q b z) :
    (q false).Homotopy (q true) where
  toFun z := radial (c (bYZ z))
  continuous_toFun := radial.continuous.comp (c.continuous.comp bYZ.continuous)
  map_zero_left z := by rw [gUA, apy]
  map_one_left z := by rw [gUB, apy]
noncomputable def q4D
    (q : Bool → Circle ≃ₜ Circle)
    (H : (⟨(q false).symm, (q false).symm.continuous⟩ : C(Circle, Circle)).Homotopy
      ⟨(q true).symm, (q true).symm.continuous⟩) :
    (⟨q false, (q false).continuous⟩ : C(Circle, Circle)).Homotopy
      ⟨q true, (q true).continuous⟩ where
  toFun z := q true (H.symm (z.1, q false z.2))
  continuous_toFun := (q true).continuous.comp
    (H.symm.continuous.comp (continuous_fst.prodMk ((q false).continuous.comp continuous_snd)))
  map_zero_left z := by simp only [H.symm.apply_zero, ContinuousMap.coe_mk,
    Homeomorph.apply_symm_apply]
  map_one_left z := by simp only [H.symm.apply_one, ContinuousMap.coe_mk,
    Homeomorph.symm_apply_apply]
end PoincareMT.aY.dO
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qe (lY (Fin 1) (Fin 2) L) V3}
  {h : Qe (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
  {S : SimplicialComplex ℝ (V1 × V2)}
  {f : (V1 × V2) → aIU L retained}
  {r : aIU L retained → ℝ} {C : Set (aIU L retained)}
  (st : Geometry.aaU.Stage (fun _ : Unit ↦
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
      (aIU L retained) (b7R L retained)) S f r C)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
end PoincareMT.aY.dO.afx
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem b3t (b : Bool) : Ql (ab3 b) := by
  apply Continuous.subtype_mk
  have h := kiU (L := 8) (d := 1) (by norm_num) (by norm_num)
  exact h.comp (continuous_id.prodMk
    (continuous_const (y := (⟨if b then 1 else -1, by cases b <;> norm_num⟩ : Icc (-1 : ℝ) 1))))
theorem fvv (b : Bool) : Function.Injective (ab3 b) := by
  intro z w h
  exact congrArg Prod.fst (cVJ (L := 8) (d := 1)
    (by norm_num) (by norm_num)
    (a₁ := (z, ⟨if b then 1 else -1, by cases b <;> norm_num⟩))
    (a₂ := (w, ⟨if b then 1 else -1, by cases b <;> norm_num⟩))
    (congrArg Subtype.val h))
theorem bcZ (b : Bool) (z : Circle) :
    depth 8 (ab3 b z : P2) = if b then 1 else -1 := by
  exact bpu (by norm_num) (by cases b <;> norm_num) z
theorem beC (b : Bool) :
    range (ab3 b) = {x : Ann | depth 8 (x : P2) = if b then 1 else -1} := by
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact bcZ b z
  · intro x hx
    obtain ⟨s, hs, hv⟩ := a4R (L := 8) (d := 1)
      (by norm_num) (by norm_num) x
    refine ⟨(s : Circle), Subtype.ext ?_⟩
    change aen 8 (by norm_num) ((s : Circle), if b then 1 else -1) = (x : P2)
    rw [← hx]
    exact hv.symm
theorem mTn (b : Bool) :
    ∃ R : Circle ≃ₜ {x : Ann | depth 8 (x : P2) = if b then 1 else -1},
      ∀ z, (R z : Ann) = ab3 b z := by
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  have h := (b3t b).isClosedEmbedding (fvv b)
  exact ⟨h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (beC b)),
    fun _ ↦ rfl⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open Classical in
theorem abdq
    {E X ι : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qc X] [T2Space X]
    {e : ι → Qe X (Fin 3 → ℝ)} {f : E → X} {R : Set X}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz (Fin 3 → ℝ))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hf : e5 e f K.space) (hR : MapsTo f K.space R)
    (hclosed : IsClosed (aac f K.space))
    (hinterior : MapsTo f (aac f K.space) (interior R))
    (mD : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y →
      Nonempty (arZ e f K.space R x y))
    (hunique : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space,
      x ≠ y → x ≠ z → f x = f y → f x = f z → y = z) :
    ∃ (G : SimplicialComplex ℝ E) (ae4 : G.space ≃ₜ G.space),
      G.faces.Finite ∧ G.space = aac f K.space ∧
      ae4.f8 ∧ ae4.symm.f8 ∧ Function.Involutive ae4 ∧
      (∀ x : G.space, (ae4 x : E) ≠ x) ∧
      (∀ x : G.space, f (ae4 x) = f x) ∧
      (∀ (x : G.space) (y : E), y ∈ K.space → (x : E) ≠ y →
        f x = f y → y = (ae4 x : E)) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      (∀ v : G.vertices, (G.lJ.pZ.neighborSet v).ncard = 2) ∧
      ∃ (n : G.lJ.pZ.ConnectedComponent → ℕ)
        (P : ∀ A, Polygon E (n A + 3))
        (mate : Equiv.Perm G.lJ.pZ.ConnectedComponent),
        Finite G.lJ.pZ.ConnectedComponent ∧
        (∀ A, Function.Injective (P A) ∧ (P A).vH ∧
          (P A).boundary ℝ =
            A.toSimpleGraph.akK (fun v ↦ (v.val : E))) ∧
        G.space = ⋃ A, (P A).boundary ℝ ∧
        Pairwise (fun A B ↦ Disjoint ((P A).boundary ℝ) ((P B).boundary ℝ)) ∧
        (∀ A, Qm ((P A).boundary ℝ) ∧ IsConnected ((P A).boundary ℝ) ∧
          IsClopen ((Subtype.val : G.space → E) ⁻¹' (P A).boundary ℝ)) ∧
        Function.Involutive mate ∧
        (∀ A (x : G.space), (x : E) ∈ (P A).boundary ℝ ↔
          (ae4 x : E) ∈ (P (mate A)).boundary ℝ) ∧
        (∀ A, f '' (P (mate A)).boundary ℝ = f '' (P A).boundary ℝ) ∧
        ∀ A B, A ≠ B → mate A ≠ B →
          Disjoint (f '' (P A).boundary ℝ) (f '' (P B).boundary ℝ) := by
  obtain ⟨G, ae4, hG, hGs, hp, bO3, hp2, hfree, hvalue, avi, hcard, hdegree⟩ :=
    abdh he K hK hf hR hclosed hinterior mD hunique
  refine ⟨G, ae4, hG, hGs, hp, bO3, hp2, hfree, hvalue, avi, hcard, hdegree, ?_⟩
  exact abdr G hG (fun _ hx ↦ (hGs.subset hx).1)
    hcard hdegree ae4 hp hp2 hvalue avi
theorem eDk
    {E X : Type*} [Qc X] {f : E → X} {S B : Set E} {R : Set X}
    (hR : MapsTo f S R)
    (kZ : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ B)
    (hdis : Disjoint (aac f S) B) :
    MapsTo f (aac f S) (interior R) := by
  intro x hx
  have hnot : f x ∉ frontier R := fun h ↦
    disjoint_left.mp hdis hx ((kZ x hx.1).mp h)
  have hcl : f x ∈ closure R := subset_closure (hR hx.1)
  by_contra hni
  exact hnot ⟨hcl, hni⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Topology
namespace PoincareMT.aY.dO.Annuli
theorem mTU
    {E X Y ι : Type*} [Qc E] [Qc X] [Qc Y]
    {e : ι → Qe X (Fin 3 → ℝ)} {S : Set E}
    {d : E → Y} {p : Y → X} {R : Set X} {x y : E}
    (hd : IsEmbedding (fun z : S ↦ d z)) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : p (d x) = p (d y)) (C : b3w e p d S R x y) :
    Nonempty (arZ e (p ∘ d) S R x y) :=
  q5q d p hd hx hy hxy C.window C.chart
    C.labels C.point C.source C.compatible C.blR C.blS C.region
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry wZ
open PoincareMT.aY.dO.aef
namespace dO
theorem abh1
    {X : Type*} {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (τ : ((ℝ × ℝ) × ℝ) → X) (g : (ℝ × ℝ) → X)
    (j6 : τ ((-d, d), 2 * L) = τ ((-d, -d), 0))
    (aak : ∀ s ∈ Icc 0 (4 * L),
      g (aen L (by linarith) ((s : AddCircle (4 * L)), -d)) =
        if s ≤ 2 * L then τ ((-d, d), s) else τ ((-d, -d), s - 2 * L)) :
    ∀ s ∈ Icc 0 (4 * L),
      g (aen L (by linarith) (((s + 2 * L : ℝ) : AddCircle (4 * L)), -d)) =
        if s ≤ 2 * L then τ ((-d, -d), s) else τ ((-d, d), s - 2 * L) := by
  intro s hs
  have hL : 0 < L := by linarith
  by_cases hle : s ≤ 2 * L
  · rw [if_pos hle, aak (s + 2 * L) ⟨by linarith [hs.1], by linarith⟩]
    by_cases hz : s = 0
    · subst s
      simpa only [zero_add, if_pos le_rfl] using j6
    · have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hz)
      rw [if_neg (by linarith), add_sub_cancel_right]
  · have ht : s - 2 * L ∈ Icc 0 (4 * L) := ⟨by linarith, by linarith [hs.2]⟩
    have hcoe : ((s + 2 * L : ℝ) : AddCircle (4 * L)) =
        ((s - 2 * L : ℝ) : AddCircle (4 * L)) := by
      have hreal : s + 2 * L = (s - 2 * L) + 4 * L := by ring
      rw [hreal, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [hcoe, aak _ ht, if_neg hle, if_pos (by linarith [hs.2])]
end dO
end
section
open Set Geometry wZ
namespace dO
local notation "P2" => (ℝ × ℝ)
theorem qXi {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) (side : Bool) :
    IsPreconnected (m9 L d \ {p | depth L p = if side then d else -d}) := by
  let J : Set ℝ := if side then Ico (-d) d else Ioc (-d) d
  have hJ (u : ℝ) : u ∈ J ↔ u ∈ Icc (-d) d ∧ u ≠ if side then d else -d := by
    cases side
    · change (-d < u ∧ u ≤ d) ↔ (-d ≤ u ∧ u ≤ d) ∧ u ≠ -d
      exact ⟨fun h => ⟨⟨h.1.le, h.2⟩, h.1.ne'⟩,
        fun h => ⟨lt_of_le_of_ne h.1.1 h.2.symm, h.1.2⟩⟩
    · change (-d ≤ u ∧ u < d) ↔ (-d ≤ u ∧ u ≤ d) ∧ u ≠ d
      exact ⟨fun h => ⟨⟨h.1, h.2.le⟩, h.2.ne⟩,
        fun h => ⟨h.1.1, lt_of_le_of_ne h.1.2 h.2⟩⟩
  have bze : Convex ℝ J := by
    cases side
    · exact convex_Ioc _ _
    · exact convex_Ico _ _
  have hsub : Icc (0 : ℝ) (4 * L) ×ˢ J ⊆ rectangle (4 * L) d :=
    fun _ hx => ⟨hx.1, (hJ _).mp hx.2 |>.1⟩
  have ahb (p : P2) (hp : p ∈ rectangle (4 * L) d) :
      depth L (aRz L p) = p.2 := by
    have ht : 4 * |p.2| < L := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) oT
    rw [← bBr (by linarith) ht hp.1]
    exact bpu (by linarith) ht _
  have himage : aRz L '' (Icc (0 : ℝ) (4 * L) ×ˢ J) =
      m9 L d \ {p | depth L p = if side then d else -d} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨arO.mpr ?_, ?_⟩
      · rw [ahb q (hsub hq)]
        exact (hJ q.2).mp hq.2 |>.1
      · change depth L (aRz L q) ≠ _
        rw [ahb q (hsub hq)]
        exact (hJ q.2).mp hq.2 |>.2
    · rintro ⟨hp, hne⟩
      obtain ⟨s, hs, hsp⟩ := a4R hd oT ⟨p, hp⟩
      have hu := arO.mp hp
      refine ⟨(s, depth L p), ⟨hs, (hJ _).mpr ⟨hu, hne⟩⟩, ?_⟩
      rw [← bBr (by linarith)
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (by norm_num)) oT) hs]
      exact hsp.symm
  rw [← himage]
  exact ((convex_Icc _ _).prod bze).isPreconnected.image _
    ((cpr hd oT).continuousOn.mono hsub)
theorem q9e {T q : Set P2} {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) (side : Bool)
    (c : m9 L d ≃ₜ T) (hc : c.f8)
    (hq : ∀ p : m9 L d, (c p : P2) ∈ q ↔
      depth L p = if side then d else -d) : IsPreconnected (T \ q) := by
  obtain ⟨f, hf, hcf⟩ := hc
  have himage : f '' (m9 L d \ {p | depth L p = if side then d else -d}) = T \ q := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hcf ⟨x, hx.1⟩]
      exact ⟨(c ⟨x, hx.1⟩).property, fun h => hx.2 ((hq ⟨x, hx.1⟩).mp h)⟩
    · rintro ⟨hy, hyq⟩
      let x := c.symm ⟨y, hy⟩
      have hcx : (c x : P2) = y := congrArg Subtype.val (c.apply_symm_apply _)
      refine ⟨x, ⟨x.property, ?_⟩, (hcf x).symm.trans hcx⟩
      intro hx
      exact hyq (hcx ▸ (hq x).mpr hx)
  rw [← himage]
  exact (qXi hd oT side).image _
    (hf.continuousOn.mono sdiff_subset)
theorem abiP {T : Set P2} {m n : ℕ}
    (P : Polygon P2 (m + 3)) (Q : Polygon P2 (n + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (hPT : P.boundary ℝ ⊆ T) (hQT : Q.boundary ℝ ⊆ T)
    (hdis : Disjoint (P.boundary ℝ) (Q.boundary ℝ))
    (abiY : IsPreconnected (T \ P.boundary ℝ))
    (abiZ : IsPreconnected (T \ Q.boundary ℝ)) :
    closure P.inside ∩ T = P.boundary ℝ ∨ closure Q.inside ∩ T = Q.boundary ℝ := by
  have mXK : T \ P.boundary ℝ ⊆ P.inside ∨ T \ P.boundary ℝ ⊆ P.outside := by
    apply abiY.subset_or_subset (P.aP6 hP amM)
      (P.c4H hP amM) P.bjK
    rw [← P.cwy]
    exact sdiff_subset_compl _ _
  have abi0 : T \ Q.boundary ℝ ⊆ Q.inside ∨ T \ Q.boundary ℝ ⊆ Q.outside := by
    apply abiZ.subset_or_subset (Q.aP6 hQ aOO)
      (Q.c4H hQ aOO) Q.bjK
    rw [← Q.cwy]
    exact sdiff_subset_compl _ _
  have cLb (h : T \ P.boundary ℝ ⊆ P.outside) :
      closure P.inside ∩ T = P.boundary ℝ := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxT⟩
      by_contra hxb
      rw [P.dgE hP amM] at hx
      exact hx (h ⟨hxT, hxb⟩)
    · intro x hx
      exact ⟨(P.aK1 hP amM).1 hx, hPT hx⟩
  have byT (h : T \ Q.boundary ℝ ⊆ Q.outside) :
      closure Q.inside ∩ T = Q.boundary ℝ := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxT⟩
      by_contra hxb
      rw [Q.dgE hQ aOO] at hx
      exact hx (h ⟨hxT, hxb⟩)
    · intro x hx
      exact ⟨(Q.aK1 hQ aOO).1 hx, hQT hx⟩
  rcases mXK with b0E | aKQ
  · rcases abi0 with bkF | bDc
    · have hQP : Q.boundary ℝ ⊆ P.inside := fun x hx =>
        b0E ⟨hQT hx, fun hp => Set.disjoint_left.mp hdis hp hx⟩
      have ake := P.ef8 Q
        hP amM hQ aOO hQP
      obtain ⟨x, hx⟩ := (P.cvZ hP amM).nonempty
      have hxQ := bkF ⟨hPT hx, Set.disjoint_left.mp hdis hx⟩
      exact ((ake (subset_closure hxQ)).1 hx).elim
    · exact Or.inr (byT bDc)
  · exact Or.inl (cLb aKQ)
end dO
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
theorem abjk
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (W rim : Set E) (f : E → V3)
    (C0 : Set V3) (hC : Qm C0) (hcv : Convex ℝ C0)
    (hC0 : (0 : V3) ∈ interior C0) (L : (Fin 3 ⊕ Fin 3) → V3 →ₗ[ℝ] ℝ)
    (hrep : C0 = {x | ∀ j, L j x ≤ 1})
    (theta : W ≃ₜ C0) (lX : theta.f8)
    (ace : ∀ z : W, (z : E) ∈ rim ↔ (theta z : V3) ∈ frontier C0)
    (hmarks : ∀ j (z : W), ((theta z : V3) j = 0 ↔ f z j = 0) ∧
      (0 ≤ (theta z : V3) j ↔ 0 ≤ f z j)) :
    c8 ℝ {z | z ∈ W ∧ f z 0 = 0 ∧ f z 1 = 0}
      {z | z ∈ W ∧ f z 0 = 0 ∧ f z 1 = 0 ∧ z ∈ rim} := by
  classical
  let ax : ℝ →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun j : Fin 3 =>
    if j = 2 then ContinuousLinearMap.id ℝ ℝ else 0).toContinuousAffineMap
  let az : V3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj (2 : Fin 3)).toContinuousAffineMap
  have hleft : Function.LeftInverse az ax := by intro t; simp [ax, az]
  have ha0 : ax 0 = 0 := by ext j; fin_cases j <;> simp [ax]
  have hax (x : V3) : ax (az x) = x ↔ x 0 = 0 ∧ x 1 = 0 := by
    simp [ax, az, funext_iff, Fin.forall_fin_succ, eq_comm]
  have adi := q9p C0 hC hcv hC0 L hrep
    ax az hleft ha0 (fun e : Empty => nomatch e) ⟨0, fun e => nomatch e⟩
  have hb : c8 ℝ {t | ax t ∈ C0} {t | ax t ∈ C0 ∧ ax t ∈ frontier C0} := by
    simpa using adi
  have himage (A : Set V3) : ax '' {t | ax t ∈ A} = {x | x ∈ A ∧ x 0 = 0 ∧ x 1 = 0} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, (hax _).mp (by rw [hleft])⟩
    · rintro ⟨hx, h0, h1⟩
      exact ⟨az x, by change ax (az x) ∈ A; rwa [(hax x).mpr ⟨h0, h1⟩],
        (hax x).mpr ⟨h0, h1⟩⟩
  have eCM : ax '' {t | ax t ∈ C0 ∧ ax t ∈ frontier C0} =
      {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0 ∧ x ∈ frontier C0} := by
    have h := himage (C0 ∩ frontier C0)
    convert h using 1 <;> ext x <;> simp only [mem_ofPred_eq, mem_inter_iff] <;> tauto
  have mJ : c8 ℝ {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0}
      {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0 ∧ x ∈ frontier C0} := by
    simpa only [himage, eCM] using hb.affine_image ax hleft.injective.injOn
  obtain ⟨t, ht, a2E⟩ := lX
  have hpre := (show theta.f8 from ⟨t, ht, a2E⟩).dHT mJ
    (fun _ hz => hz.1) a2E
  have hbody : W ∩ t ⁻¹' {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0} =
      {z | z ∈ W ∧ f z 0 = 0 ∧ f z 1 = 0} := by
    ext z
    by_cases hz : z ∈ W
    · have htz : t z ∈ C0 := a2E ⟨z, hz⟩ ▸ (theta ⟨z, hz⟩).property
      have h0 := (hmarks 0 ⟨z, hz⟩).1
      have h1 := (hmarks 1 ⟨z, hz⟩).1
      simp only [a2E] at h0 h1
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hz, htz, true_and, h0, h1]
    · simp [hz]
  have lW : W ∩ t ⁻¹' {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0 ∧ x ∈ frontier C0} =
      {z | z ∈ W ∧ f z 0 = 0 ∧ f z 1 = 0 ∧ z ∈ rim} := by
    ext z
    by_cases hz : z ∈ W
    · have htz : t z ∈ C0 := a2E ⟨z, hz⟩ ▸ (theta ⟨z, hz⟩).property
      have h0 := (hmarks 0 ⟨z, hz⟩).1
      have h1 := (hmarks 1 ⟨z, hz⟩).1
      have hl := ace ⟨z, hz⟩
      simp only [a2E] at h0 h1 hl
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hz, htz, true_and, h0, h1, ← hl]
    · simp [hz]
  simpa only [hbody, lW] using hpre
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "A2" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
theorem q3N
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite) (L : ℝ) :
    fF (depth L) K.space := by
  have hx := (K.wY
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  have hy := (K.wY
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  have hx' := (K.wY
    (ContinuousAffineMap.const ℝ P2 L -
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap)).afb hK
  have hy' := (K.wY
    (ContinuousAffineMap.const ℝ P2 L -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap)).afb hK
  exact (hx.min hy).min (hx'.min hy')
noncomputable def buu (upper : Bool) (p : P2) : ℝ :=
  if upper then (3 + depth 8 p) / 8 else (1 - depth 8 p) / 8
theorem dIV (upper : Bool) (p : A2) :
    buu upper p ∈ I ∧
      (if upper then
        buu upper p ∈ Icc (1 / 4 : ℝ) (1 / 2)
      else buu upper p ∈ Icc (0 : ℝ) (1 / 4)) := by
  have hd := arO.mp p.property
  cases upper <;> simp only [buu, Bool.false_eq_true, if_false, if_true]
    <;> constructor <;> constructor <;> linarith [hd.1, hd.2]
theorem aa8N (upper : Bool) :
    fF (buu upper) A2 := by
  obtain ⟨K, hK, hKs⟩ := _root_.dO.c4T
    (show (0 : ℝ) < 1 by norm_num) (show (4 : ℝ) * 1 < 8 by norm_num)
  have hd := q3N K hK 8
  let f : ℝ →ᴬ[ℝ] ℝ := if upper then
    (1 / 8 : ℝ) • (ContinuousAffineMap.const ℝ ℝ 3 + ContinuousAffineMap.id ℝ ℝ)
    else (1 / 8 : ℝ) • (ContinuousAffineMap.const ℝ ℝ 1 - ContinuousAffineMap.id ℝ ℝ)
  have hf : fF (f ∘ depth 8) A2 := hKs ▸ hd.postcomp f
  apply hf.congr
  intro p _
  cases upper <;> simp only [Function.comp_apply, f, buu,
    Bool.false_eq_true, if_false, if_true, ContinuousAffineMap.smul_apply,
    ContinuousAffineMap.add_apply, ContinuousAffineMap.sub_apply,
    ContinuousAffineMap.coe_const, ContinuousAffineMap.coe_id, Function.const_apply,
    id_eq, smul_eq_mul] <;> ring
variable {E F : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qd ℝ F]
  [FiniteDimensional ℝ F]
omit [FiniteDimensional ℝ F] in
theorem kiG
    {L : SimplicialComplex ℝ E} {c : E × ℝ → F}
    (hc : fF c (L.space ×ˢ I)) (hi : InjOn c (L.space ×ˢ I))
    {S : Set E} (hSL : S ⊆ L.space) (a : A2 ≃ₜ S) (ha : a.f8) (upper : Bool) :
    ∃ (T : Set F) (b : A2 ≃ₜ T), b.f8 ∧
      ∀ p : A2, (b p : F) = c ((a p : E), buu upper p) := by
  obtain ⟨f, hf, hfv⟩ := ha
  let g : P2 → E × ℝ := fun p ↦ (f p, buu upper p)
  have hg : fF g A2 :=
    hf.prod_mk (aa8N upper)
  have aQG : MapsTo g A2 (L.space ×ˢ I) := by
    intro p hp
    refine ⟨?_, (dIV upper ⟨p, hp⟩).1⟩
    change f p ∈ L.space
    rw [← hfv ⟨p, hp⟩]
    exact hSL (a ⟨p, hp⟩).property
  have hk : fF (c ∘ g) A2 := hc.comp hg aQG
  have hki : InjOn (c ∘ g) A2 := by
    intro p hp q hq heq
    have hpair := hi (aQG hp) (aQG hq) heq
    have fO := congrArg Prod.fst hpair
    have hval : (a ⟨p, hp⟩ : E) = (a ⟨q, hq⟩ : E) :=
      (hfv ⟨p, hp⟩).trans (fO.trans (hfv ⟨q, hq⟩).symm)
    exact congrArg Subtype.val (a.injective (Subtype.ext hval))
  obtain ⟨b, hb, atC⟩ := hk.akI hki
  refine ⟨_, b, hb, ?_⟩
  intro p
  rw [atC]
  change c (f p, buu upper p) = _
  rw [← hfv p]
omit [FiniteDimensional ℝ E] [Qb F] [Qd ℝ F]
  [FiniteDimensional ℝ F] in
theorem kiH
    {L : SimplicialComplex ℝ E} {c : E × ℝ → F}
    (hi : InjOn c (L.space ×ˢ I))
    (a b : A2 → E) (ha : ∀ p, a p ∈ L.space) (hb : ∀ p, b p ∈ L.space)
    (p q : A2) :
    c (a p, buu true p) = c (b q, buu false q) ↔
      a p = b q ∧ depth 8 p = -1 ∧ depth 8 q = -1 := by
  have hp := arO.mp p.property
  have hq := arO.mp q.property
  constructor
  · intro heq
    have hpair := hi ⟨ha p, (dIV true p).1⟩
      ⟨hb q, (dIV false q).1⟩ heq
    have fO := congrArg Prod.fst hpair
    have hh := congrArg Prod.snd hpair
    change (3 + depth 8 p) / 8 = (1 - depth 8 q) / 8 at hh
    exact ⟨fO, by linarith [hp.1, hq.1], by linarith [hp.1, hq.1]⟩
  · rintro ⟨hab, dHP, kiQ⟩
    simp only [buu, Bool.false_eq_true, if_false, if_true,
      dHP, kiQ, hab]
    norm_num
omit [FiniteDimensional ℝ E] [Qb F] [Qd ℝ F]
  [FiniteDimensional ℝ F] in
theorem kiI
    {L : SimplicialComplex ℝ E} {c : E × ℝ → F} {D : Set F}
    (hD : ∀ z ∈ L.space ×ˢ I, c z ∈ D ↔ (1 / 2 : ℝ) ≤ z.2)
    (a : A2 → E) (ha : ∀ p, a p ∈ L.space) (p : A2) :
    (c (a p, buu true p) ∈ D ↔ depth 8 p = 1) ∧
      c (a p, buu false p) ∉ D := by
  have hp := arO.mp p.property
  have hu := hD (a p, buu true p)
    ⟨ha p, (dIV true p).1⟩
  have hl := hD (a p, buu false p)
    ⟨ha p, (dIV false p).1⟩
  constructor
  · exact hu.trans ⟨fun h ↦ by change 1 / 2 ≤ (3 + depth 8 p) / 8 at h; linarith [hp.2],
      fun h ↦ by change 1 / 2 ≤ (3 + depth 8 p) / 8; linarith⟩
  · intro h
    have hh := hl.mp h
    change 1 / 2 ≤ (1 - depth 8 p) / 8 at hh
    linarith [hp.1]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Qd ℝ F] in
theorem q3q
    {L : SimplicialComplex ℝ E} {c : E × ℝ → F} {R : Set F}
    (cW : ∀ z ∈ L.space ×ˢ I, c z ∈ frontier R ↔ z.2 = 0)
    (a : A2 → E) (ha : ∀ p, a p ∈ L.space) (p : A2) :
    c (a p, buu true p) ∉ frontier R ∧
      (c (a p, buu false p) ∈ frontier R ↔ depth 8 p = 1) := by
  have hp := arO.mp p.property
  have hu := cW (a p, buu true p)
    ⟨ha p, (dIV true p).1⟩
  have hl := cW (a p, buu false p)
    ⟨ha p, (dIV false p).1⟩
  constructor
  · intro h
    have hh := hu.mp h
    change (3 + depth 8 p) / 8 = 0 at hh
    linarith [hp.1]
  · exact hl.trans ⟨fun h ↦ by change (1 - depth 8 p) / 8 = 0 at h; linarith,
      fun h ↦ by change (1 - depth 8 p) / 8 = 0; linarith⟩
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
variable {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
theorem kgd {D A q r : Set E} {L d : ℝ}
    (hD : c8 P2 D q) (kS : D ∩ A = q)
    (hd : 0 < d) (oT : 2 * d < L)
    (c : m9 L d ≃ₜ A) (hc : c.f8)
    (hinner : ∀ z : m9 L d, depth L z = d ↔ (c z : E) ∈ q)
    (hrA : r ⊆ A)
    (o9 : ∀ z : m9 L d, depth L z = -d ↔ (c z : E) ∈ r) :
    c8 P2 (D ∪ A) r := by
  obtain ⟨asY, hinter, lW⟩ := dO.kcn (L := L) hd
  have hs : c8 P2
      (dO.aeD L d ∪ m9 L d)
      (frontier (dO.aeD L (-d))) :=
    asY.symm ▸ dO.brN (show 2 * (-d) < L by linarith)
  have ha := dO.brN oT
  have hmem (z : m9 L d) :
      (z : P2) ∈ frontier (dO.aeD L d) ↔ (c z : E) ∈ q :=
    (dO.bey L d z).trans (hinner z)
  obtain ⟨f, asx, hf⟩ := hc
  have fq : f '' frontier (dO.aeD L (-d)) = r := by
    apply Subset.antisymm
    · rintro z ⟨w, hw, rfl⟩
      rw [← hf ⟨w, lW hw⟩]
      exact (o9 ⟨w, lW hw⟩).mp
        ((dO.bey L (-d) w).mp hw)
    · intro z hz
      let w := c.symm ⟨z, hrA hz⟩
      have hw : (w : P2) ∈ frontier (dO.aeD L (-d)) := by
        apply (dO.bey L (-d) w).mpr
        apply (o9 w).mpr
        simpa only [w, Homeomorph.apply_symm_apply] using hz
      refine ⟨w, hw, ?_⟩
      rw [← hf w]
      exact congrArg Subtype.val (c.apply_symm_apply ⟨z, hrA hz⟩)
  obtain ⟨hball, _⟩ := hs.kco ha hD hinter kS lW c
    ⟨f, asx, hf⟩ hmem hf
  exact fq ▸ hball
theorem q3n {D A q r : Set E} {L d : ℝ}
    (hD : c8 P2 D q) (kS : D ∩ A = q)
    (hd : 0 < d) (oT : 4 * d < L)
    (c : m9 L d ≃ₜ A) (hc : c.f8)
    (o9 : ∀ z : m9 L d, depth L z = -d ↔ (c z : E) ∈ q)
    (hrA : r ⊆ A)
    (hinner : ∀ z : m9 L d, depth L z = d ↔ (c z : E) ∈ r) :
    c8 P2 (D ∪ A) r := by
  obtain ⟨s, hs, ahb, _⟩ := dO.gUj hd oT
  apply kgd hD kS hd (by linarith)
    (s.trans c) (hs.trans hc) ?_ hrA ?_
  · intro z
    have h := o9 (s z)
    rw [ahb] at h
    simpa only [Homeomorph.trans_apply, neg_inj] using h
  · intro z
    have h := hinner (s z)
    rw [ahb] at h
    exact (show depth L z = -d ↔ -depth L z = d by constructor <;> intro h <;> linarith).trans h
end PoincareMT.aY.dO
end
section
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO
open _root_.dO
local notation "P2" => (ℝ × ℝ)
local notation "Q2" => sphere (0 : Fin 2 → ℝ) 1
theorem kit
    {n : ℕ} (P : Polygon P2 (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) {L d : ℝ}
    (fq : ∀ p ∈ P.boundary ℝ, -d < depth L p ∧ depth L p < d)
    (gamma : C(Q2, m9 L d))
    (kN : ∀ x, (gamma x : P2) ∈ P.boundary ℝ)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ≠ 1) :
    aeD L d ⊆ P.inside ∧
      closure P.inside ⊆ interior (aeD L (-d)) := by
  have hcv : Convex ℝ (aeD L (-d)) := (convex_Icc _ _).prod (convex_Icc _ _)
  have o9 : closure P.inside ⊆ interior (aeD L (-d)) :=
    P.c4B hP hinj hcv.interior (by
      rintro p ⟨i, rfl⟩
      exact (bgn L (-d) _).mpr
        (fq _ (P.aWK i)).1)
  have aa72 : Convex ℝ (aeD L d) := (convex_Icc _ _).prod (convex_Icc _ _)
  have kH : aeD L d ⊆ P.inside ∨ aeD L d ⊆ P.outside := by
    apply aa72.isPreconnected.subset_or_subset
      (P.aP6 hP hinj) (P.c4H hP hinj) P.bjK
    rw [← P.cwy]
    intro p hp hpb
    have hge := (a0d L d p).mp hp
    exact (not_lt_of_ge hge) (fq p hpb).2
  rcases kH with hinner | hout
  · exact ⟨hinner, o9⟩
  · have aRG : closure P.inside ⊆ m9 L d := by
      intro p hp
      have aKQ := (bgn L (-d) p).mp (o9 hp)
      have aSL : p ∉ aeD L d := by
        intro izo
        have hpo := hout izo
        rw [P.dgE hP hinj] at hp
        exact hp hpo
      have dHP : depth L p < d := lt_of_not_ge (fun h ↦
        aSL ((a0d L d p).mpr h))
      exact arO.mpr ⟨aKQ.le, dHP.le⟩
    have hb : P.boundary ℝ ⊆ closure P.inside := by
      rw [← P.aDc hP hinj]
      exact frontier_subset_closure
    exact (anv (aa7I P hP hinj aRG
      gamma (fun x ↦ hb (kN x)))).elim
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem dYu {S T : Set P2} {L d : ℝ}
    (hS : c8 P2 S (frontier S))
    (hT : c8 P2 T (frontier T)) (hST : S ⊆ interior T)
    (hd : 0 < d) (oT : 2 * d < L) :
    ∃ H : m9 L d ≃ₜ (T \ interior S : Set P2), H.f8 ∧
      (∀ z : m9 L d, depth L (z : P2) = -d ↔ (H z : P2) ∈ frontier T) ∧
      (∀ z : m9 L d, depth L (z : P2) = d ↔ (H z : P2) ∈ frontier S) := by
  have o9 := dO.brN (show 2 * (-d) < L by linarith)
  have hinner := dO.brN oT
  have hsub : dO.aeD L d ⊆ interior (dO.aeD L (-d)) := by
    intro z hz
    rw [dO.a0d] at hz
    rw [dO.bgn]
    linarith
  have heq : dO.aeD L (-d) \ interior (dO.aeD L d) =
      m9 L d := by
    ext z
    rw [mem_sdiff, dO.a0d, dO.bgn,
      arO, mem_Icc]
    exact and_congr_right (fun _ ↦ not_lt)
  obtain ⟨H, hH, ho, hi⟩ := aa7X hinner o9 hsub hS hT hST
  let G := (Homeomorph.setCongr heq.symm).trans
    (H.trans (Homeomorph.setCongr (rfl : T \ interior S = T \ interior S)))
  refine ⟨G, hH.setCongr heq rfl, ?_, ?_⟩
  · intro z
    exact (dO.bey L (-d) z).symm.trans (ho ⟨z, heq.symm ▸ z.property⟩)
  · intro z
    exact (dO.bey L d z).symm.trans (hi ⟨z, heq.symm ▸ z.property⟩)
end PoincareMT.aY.dO
end
section
open Set Metric Geometry aDv
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "i0" => (0 : unitInterval)
local notation "i1" => (1 : unitInterval)
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
theorem aa38
    {EA EM EC F X ι : Type*}
    [Qb EA] [Qd ℝ EA] [FiniteDimensional ℝ EA]
    [Qb EM] [Qd ℝ EM] [FiniteDimensional ℝ EM]
    [Qb EC] [Qd ℝ EC] [FiniteDimensional ℝ EC]
    [Qb F] [Qd ℝ F] [FiniteDimensional ℝ F]
    [Qc X] (e : ι → Qe X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {SA QA WA : Set EA} {SM QM LM RM : Set EM} {SC QC WC : Set EC}
    {aA bA : EA} {aL bL aR bR : EM} {aC bC : EC}
    (hSA : c8 P2 SA QA) (hSM : c8 P2 SM QM)
    (hSC : c8 P2 SC QC)
    (hWA : c8 ℝ WA {aA, bA})
    (hLM : c8 ℝ LM {aL, bL})
    (hRM : c8 ℝ RM {aR, bR})
    (hWC : c8 ℝ WC {aC, bC})
    (cVV : WA ⊆ QA) (fu1 : LM ⊆ QM) (dt8 : RM ⊆ QM) (dIQ : WC ⊆ QC)
    (hdisj : Disjoint LM RM) (c5f : aA ≠ bA) (c2i : aL ≠ bL) (bnf : aC ≠ bC)
    (pA : I01 ≃ₜ WA) (pL : I01 ≃ₜ LM) (pR : I01 ≃ₜ RM) (pC : I01 ≃ₜ WC)
    (hpA : pA.f8) (hpL : pL.f8)
    (hpR : pR.f8) (hpC : pC.f8)
    (cpD : (pA i0 : EA) = aA) (cMn : (pA i1 : EA) = bA)
    (dIR : (pL i0 : EM) = aL) (dIS : (pL i1 : EM) = bL)
    (ehz : (pR i0 : EM) = aR) (ehA : (pR i1 : EM) = bR)
    (dIT : (pC i0 : EC) = aC) (czo : (pC i1 : EC) = bC)
    {fA : EA → X} {fM : EM → X} {fC : EC → X} {τ : C3 → X}
    (hfA : e5 e fA SA) (hfM : e5 e fM SM)
    (hfC : e5 e fC SC) (hτ : e5 e τ iG)
    (hA : ∀ t : I01, fA (pA t) = τ (((-1, 1), (t : ℝ)) : C3))
    (hL : ∀ t : I01, fM (pL t) = τ (((-1, -1), (t : ℝ)) : C3))
    (hR : ∀ t : I01, fM (pR t) = τ (((1, -1), (t : ℝ)) : C3))
    (hC : ∀ t : I01, fC (pC t) = τ (((1, 1), (t : ℝ)) : C3))
    (Z : Set X) (hτZ : ∀ z ∈ iG, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    (hQA : QA = (SA ∩ fA ⁻¹' Z) ∪ WA)
    (hQM : QM = ((SM ∩ fM ⁻¹' Z) ∪ RM) ∪ LM)
    (hQC : QC = (SC ∩ fC ⁻¹' Z) ∪ WC)
    (eCT : WA ∩ fA ⁻¹' Z = {aA, bA})
    (fu2 : LM ∩ fM ⁻¹' Z = {aL, bL})
    (fu3 : RM ∩ fM ⁻¹' Z = {aR, bR})
    (eCU : WC ∩ fC ⁻¹' Z = {aC, bC}) :
    ∃ (d0 : b7V Z τ (1 / 4) 0)
      (d1 : b7V Z τ (1 / 4) 1)
      (J K : Set EM) (qA : I01 ≃ₜ (SA ∩ fA ⁻¹' Z : Set EA))
      (qC : I01 ≃ₜ (SC ∩ fC ⁻¹' Z : Set EC)) (qD : I01 ≃ₜ J) (qB : I01 ≃ₜ K)
      (a : Path d0.a d1.a) (c : Path d1.c d0.c) (g : V2 → X) (R : Path d0.c d0.c),
      Nonempty (c5c SA SM SC source
        (fun t ↦ pA t) (fun t ↦ pL t) (fun t ↦ pR t) (fun t ↦ pC t)
        (fun t ↦ ⟨((t : ℝ), -1), t.property, by norm_num⟩)
        (fun t ↦ ⟨((t : ℝ), 1), t.property, by norm_num⟩)
        fA (τ ∘ alternate (1 / 4) false) fM (τ ∘ alternate (1 / 4) true) fC g) ∧
      qA.f8 ∧ qC.f8 ∧ qD.f8 ∧ qB.f8 ∧
      (qA i0 : EA) = aA ∧ (qA i1 : EA) = bA ∧
      (qC i0 : EC) = aC ∧ (qC i1 : EC) = bC ∧
      (qD i0 : EM) = aL ∧ (qB i1 : EM) = bL ∧
      Disjoint J K ∧ J ∪ K = SM ∩ fM ⁻¹' Z ∧
      (∀ t : I01, (a t : X) = fA (qA t)) ∧
      (∀ t : I01, (c.symm t : X) = fC (qC t)) ∧
      e5 e g D ∧
      g '' D = (((fA '' SA ∪ τ '' (alternate (1 / 4) false '' source)) ∪
        fM '' SM) ∪ τ '' (alternate (1 / 4) true '' source)) ∪ fC '' SC ∧
      (∀ x ∈ D, g x ∈ Z ↔ x ∈ Q) ∧
      (∀ t : I01, (R t : X) = g (acZ t)) ∧
      ((∃ (d : Path d0.l d0.r) (β : Path d1.r d1.l),
        (qD i1 : EM) = aR ∧ (qB i0 : EM) = bR ∧
        (∀ t : I01, (d t : X) = fM (qD t)) ∧
        (∀ t : I01, (β t : X) = fM (qB t)) ∧
        R.Homotopic (((((((d0.R.symm.trans d.symm).trans d0.L).trans a).trans
          d1.L.symm).trans β.symm).trans d1.R).trans c)) ∨
      (∃ (d : Path d0.l d1.r) (β : Path d0.r d1.l),
        (qD i1 : EM) = bR ∧ (qB i0 : EM) = aR ∧
        (∀ t : I01, (d t : X) = fM (qD t)) ∧
        (∀ t : I01, (β t : X) = fM (qB t)) ∧
        R.Homotopic (((((((d0.R.symm.trans β).trans d1.L).trans a.symm).trans
          d0.L.symm).trans d).trans d1.R).trans c))) := by
  have hb : (1 / 4 : ℝ) < 1 := by norm_num
  have bQ4 := fun z hz ht ↦ (hτZ z hz).mpr ht
  obtain ⟨d0⟩ := gUc τ hτ.continuousOn bQ4 hb 0 (by simp)
  obtain ⟨d1⟩ := gUc τ hτ.continuousOn bQ4 hb 1 (by simp)
  have hAI := f8Q (hQA ▸ hSA) hWA c5f eCT
  have hCI := f8Q (hQC ▸ hSC) hWC bnf eCU
  obtain ⟨qA, hqA, c5g, c5h⟩ := hAI.aDH c5f
  obtain ⟨qC, hqC, dg1, cQk⟩ := hCI.aDH bnf
  have hAa : fA aA = (d0.a : X) := by
    rw [d0.fvb]
    simpa only [cpD] using hA i0
  have hAb : fA bA = (d1.a : X) := by
    rw [d1.fvb]
    simpa only [cMn] using hA i1
  have hCa : fC aC = (d0.c : X) := by
    rw [d0.fvc]
    simpa only [dIT] using hC i0
  have hCb : fC bC = (d1.c : X) := by
    rw [d1.fvc]
    simpa only [czo] using hC i1
  have hLa : fM aL = (d0.l : X) := by
    rw [d0.fvd]
    simpa only [dIR] using hL i0
  have hLb : fM bL = (d1.l : X) := by
    rw [d1.fvd]
    simpa only [dIS] using hL i1
  have hRa : fM aR = (d0.r : X) := by
    rw [d0.gUd]
    simpa only [ehz] using hR i0
  have hRb : fM bR = (d1.r : X) := by
    rw [d1.gUd]
    simpa only [ehA] using hR i1
  let a : Path d0.a d1.a :=
    { toFun t := ⟨fA (qA t), (qA t).property.2⟩
      continuous_toFun := (hfA.continuousOn.comp_continuous
        (continuous_subtype_val.comp qA.continuous) (fun t ↦ (qA t).property.1)).subtype_mk _
      source' := Subtype.ext ((congrArg fA c5g).trans hAa)
      target' := Subtype.ext ((congrArg fA c5h).trans hAb) }
  let f8W : Path d0.c d1.c :=
    { toFun t := ⟨fC (qC t), (qC t).property.2⟩
      continuous_toFun := (hfC.continuousOn.comp_continuous
        (continuous_subtype_val.comp qC.continuous) (fun t ↦ (qC t).property.1)).subtype_mk _
      source' := Subtype.ext ((congrArg fC dg1).trans hCa)
      target' := Subtype.ext ((congrArg fC cQk).trans hCb) }
  have afm : c8 P2 source bKc :=
    (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
      (aa2 (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨aec, bgp, iRu, cEF⟩ := cVw (-1)
  obtain ⟨aeB, bc3, iRv, cEG⟩ := cVw 1
  have gT0 : arm (-1) ⊆ bKc := fun _ hx ↦ Or.inr ⟨hx.1, Or.inl hx.2⟩
  have gT1 : arm 1 ⊆ bKc := fun _ hx ↦ Or.inr ⟨hx.1, Or.inr hx.2⟩
  have q2p : arm (-1) ∩ arm 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hn : x.2 = -1 := hx.1.2
    have hp : x.2 = 1 := hx.2.2
    linarith
  have rP (u : ℝ) : ((0, u) : P2) ≠ (1, u) := by
    intro heq
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst heq
    norm_num at h01
  have aa9 (positive : Bool) :
      e5 e (τ ∘ alternate (1 / 4) positive) source := by
    have hs := (iRw (1 / 4) positive).2
    have hcopy := hs
    obtain ⟨K, hK, hKs, _⟩ := hcopy
    have hr : fF (alternate (1 / 4) positive) K.space := by
      simpa only [hKs] using hs
    have hm : MapsTo (alternate (1 / 4) positive) K.space iG := by
      simpa only [hKs] using (b3q hb.le positive).2
    simpa only [hKs] using hτ.afH K hK hr hm
  have lW (positive : Bool) : bKc =
      ((source ∩ (τ ∘ alternate (1 / 4) positive) ⁻¹' Z) ∪ arm (-1)) ∪ arm 1 := by
    have hpre := q1M τ hτZ hb.le true positive
    simp only [resolutionMap, ↓reduceIte] at hpre
    rw [hpre]
    exact mQT
  have hmark (positive : Bool) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
      arm u ∩ (τ ∘ alternate (1 / 4) positive) ⁻¹' Z = {(0, u), (1, u)} :=
    mQU τ hτZ hb.le hu true positive
  have kie (positive : Bool) (t : I01) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1)
      (s : I01) : (τ ∘ alternate (1 / 4) positive) (cVY t s) ∈ Z :=
    mRO τ bQ4 hb.le true positive t ht s
  have mQW (t : I01) : fA (pA t) =
      (τ ∘ alternate (1 / 4) false) (bc3 t) := by
    change fA (pA t) = τ (alternate (1 / 4) false (bc3 t))
    rw [cEG, (b7W hb (t : ℝ)).2.2.2.2.2.2.2]
    exact hA t
  let αL := ((cVY 0).map continuous_subtype_val).cast rfl (cEG 0)
  let βA := (cwV qA).cast (cpD.trans c5g.symm) (cMn.trans c5h.symm)
  let γL := ((cVY 1).symm.map continuous_subtype_val).cast (cEG 1) rfl
  obtain ⟨gAL, V1, q1, PAL, hgAL, aa5D, aa5E, hV1, hq1, aa5F, cQY,
    aa5G, q2r, q2s, q2t, hsAL⟩ :=
    mRQ e lV hSA afm hWA aeB cVV gT1
      c5f (rP 1) pA bc3 hpA iRv cpD cMn (cEG 0) (cEG 1)
      hfA (aa9 false) mQW Z hQA eCT (hmark false 1 (by norm_num))
      aec gT0 (by rw [inter_comm]; exact q2p)
      bgp iRu (cEF 0) (cEF 1) (lW false)
      (hmark false (-1) (by norm_num)) 0 1 αL βA γL
      (fun t ↦ (cVY 0 t).property) (fun t ↦ (qA t).property.1)
      (fun t ↦ ((cVY 1).symm t).property)
      (kie false 0 (by simp)) (fun t ↦ (qA t).property.2)
      (fun t ↦ kie false 1 (by simp) _)
      d0.L a d1.L.symm (fun t ↦ d0.mRR t) (fun _ ↦ rfl) (fun t ↦ d1.mRR _)
  let UAL := (d0.L.trans a).trans d1.L.symm
  have aa5I (t : I01) : gAL (q1 t) = fM (pL t) := by
    rw [aa5G]
    change τ (alternate (1 / 4) false (bgp t)) = fM (pL t)
    rw [cEF, (b7W hb (t : ℝ)).2.2.2.2.2.2.1]
    exact (hL t).symm
  have ax8 (s t : I01) (P : Path (q1 s : P2) (q1 t : P2))
      (hPS : ∀ r : I01, P r ∈ T) (hPZ : ∀ r : I01, gAL (P r) ∈ Z)
      {z1 z2 : Z} (B : Path z1 z2) (hB : ∀ r : I01, (B r : X) = gAL (P r))
      (αM : Path aR (pL s : EM)) (γM : Path (pL t : EM) bR)
      (hαS : ∀ r : I01, αM r ∈ SM) (hγS : ∀ r : I01, γM r ∈ SM)
      (hαZ : ∀ r : I01, fM (αM r) ∈ Z) (hγZ : ∀ r : I01, fM (γM r) ∈ Z)
      (A : Path d0.r z1) (C : Path z2 d1.r)
      (a53 : ∀ r : I01, (A r : X) = fM (αM r))
      (aMK : ∀ r : I01, (C r : X) = fM (γM r)) :
      ∃ (g : V2 → X) (R : Path d0.c d0.c),
        Nonempty (c5c SA SM SC source
          (fun t ↦ pA t) (fun t ↦ pL t) (fun t ↦ pR t) (fun t ↦ pC t)
          (fun t ↦ ⟨((t : ℝ), -1), t.property, by norm_num⟩)
          (fun t ↦ ⟨((t : ℝ), 1), t.property, by norm_num⟩)
          fA (τ ∘ alternate (1 / 4) false) fM (τ ∘ alternate (1 / 4) true) fC g) ∧
        e5 e g D ∧
        g '' D = (((fA '' SA ∪ τ '' (alternate (1 / 4) false '' source)) ∪
          fM '' SM) ∪ τ '' (alternate (1 / 4) true '' source)) ∪ fC '' SC ∧
        (∀ x ∈ D, g x ∈ Z ↔ x ∈ Q) ∧
        (∀ r : I01, (R r : X) = g (acZ r)) ∧
        R.Homotopic (((d0.R.symm.trans ((A.trans B).trans C)).trans d1.R).trans
          f8W.symm) := by
    obtain ⟨mQX, VM, qM, PM, mQ6, mQ7, khX, hVM, hqM, aa5J,
      aa5K, aa5L, hPMS, hPMZ, aa5O, hsM⟩ :=
      mRQ e lV aa5E hSM hV1 hLM
        subset_union_right fu1 aa5F c2i q1 pL hq1 hpL rfl rfl dIR dIS
        hgAL hfM aa5I Z rfl cQY fu2 hRM dt8
        (Set.disjoint_iff_inter_eq_empty.mp hdisj) pR hpR ehz ehA hQM fu3
        s t αM P γM hαS hPS hγS hαZ hPZ hγZ A B C a53 hB aMK
    have iRy (r : I01) : mQX (qM r) =
        (τ ∘ alternate (1 / 4) true) (bgp r) := by
      rw [aa5L]
      change fM (pR r) = τ (alternate (1 / 4) true (bgp r))
      rw [cEF, (b7W hb (r : ℝ)).2.2.2.2.1]
      exact hR r
    have iPA : bKc =
        ((source ∩ (τ ∘ alternate (1 / 4) true) ⁻¹' Z) ∪ arm 1) ∪ arm (-1) := by
      rw [lW true]
      ac_rfl
    let αR := ((cVY 0).symm.map continuous_subtype_val).cast
      rfl (cEF 0)
    let γR := ((cVY 1).map continuous_subtype_val).cast (cEF 1) rfl
    obtain ⟨aa5Q, VC, q2u, aa5R, aa5S, aa5T, aa5U, hVC, aa5V,
      aa5W, aa5X, aa5Y, aa5Z, aa50, aa51, hsR⟩ :=
      mRQ e lV khX afm hVM aec
        subset_union_right gT0 aa5J (rP (-1)) qM bgp hqM iRu rfl rfl
        (cEF 0) (cEF 1) mQ6 (aa9 true) iRy Z rfl aa5K
        (hmark true (-1) (by norm_num)) aeB gT1 q2p bc3 iRv
        (cEG 0) (cEG 1) iPA (hmark true 1 (by norm_num))
        0 1 αR PM γR (fun r ↦ ((cVY 0).symm r).property) hPMS
        (fun r ↦ (cVY 1 r).property)
        (fun r ↦ kie true 0 (by simp) _) hPMZ (kie true 1 (by simp))
        d0.R.symm ((A.trans B).trans C) d1.R
        (fun r ↦ d0.mRT _) aa5O (fun r ↦ d1.mRT r)
    have iRz (r : I01) : aa5Q (q2u r) = fC (pC r) := by
      rw [aa5Y]
      change τ (alternate (1 / 4) true (bc3 r)) = fC (pC r)
      rw [cEG, (b7W hb (r : ℝ)).2.2.2.2.2.1]
      exact (hC r).symm
    obtain ⟨g, R, hg, him, kZ, eC2, e2y, hsC⟩ :=
      q2v e lV aa5U hSC hVC hWC
        subset_union_right dIQ aa5W bnf q2u pC aa5V hpC rfl rfl dIT czo
        aa5S hfC iRz Z rfl hQC aa5X eCU aa5R
        ((cwV qC).cast dg1.symm cQk.symm)
        aa5Z (fun r ↦ (qC r).property.1) aa50 (fun r ↦ (qC r).property.2)
        d0.c d1.c ((d0.R.symm.trans ((A.trans B).trans C)).trans d1.R) f8W
        aa51 (fun _ ↦ rfl)
    refine ⟨g, R, ?_, hg, ?_, kZ, eC2, e2y⟩
    · obtain ⟨nA, nL, pAL, hnA, hnL, _, _, _, _, _, _, cVZ, e2z,
        mQ5, _, _, aa52⟩ := hsAL
      obtain ⟨mL, nM, pM, hmL, hnM, _, _, _, _, _, _, q2w, cV0,
        aa53, _, _, aa54⟩ := hsM
      obtain ⟨aPn, nR, pR', iRA, hnR, _, _, _, _, _, _, mRU, ehI,
        mRh, _, _, aa55⟩ := hsR
      obtain ⟨mR, nC, H, pC', hsC⟩ := hsC
      dsimp only at hsC
      obtain ⟨hmR, hnC, hH, _, _, _, _, _, _, kig, fvg, iRB, _⟩ := hsC
      refine ⟨⟨nA, nL, mL, nM, aPn, nR, mR, nC, H,
        hnA, hnL, hmL, hnM, iRA, hnR, hmR, hnC, hH,
        fun t ↦ hSM.1 (dt8 (pR t).property),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fvg⟩⟩
      · intro x y
        simpa only [cEG, Subtype.ext_iff] using mQ5 x y
      · intro x y
        simpa only [aa52, cEF] using aa53 x y
      · intro x y
        simpa only [aa54, cEF, Subtype.ext_iff] using mRh x y
      · intro x y
        have heq : (H.symm (aBs mR x) : V2) =
            H.symm (a2i nC y) ↔ (mR x : P2) = nC y := by
          constructor
          · intro h
            exact congrArg Subtype.val (H.symm.injective (Subtype.ext h))
          · intro h
            exact congrArg (fun z : T ↦ (H.symm z : V2)) (Subtype.ext h)
        rw [← heq]
        simpa only [aBs, a2i, aa55, cEG] using iRB x y
      · intro x
        dsimp only [aBs, a2i]
        rw [kig, mRU, q2w, cVZ]
      · intro x
        dsimp only [aBs, a2i]
        rw [kig, mRU, q2w, e2z]
      · intro x
        dsimp only [aBs, a2i]
        rw [kig, mRU, cV0]
      · intro x
        dsimp only [aBs, a2i]
        rw [kig, ehI]
    · rw [him, aa5T, mQ7, aa5D]
      simp only [image_image, Function.comp_def]
  have f8X : aR ≠ bR := by
    intro heq
    have h01 := congrArg (fun t : I01 ↦ (t : ℝ))
      (pR.injective (Subtype.ext (ehz.trans (heq.trans ehA.symm))))
    norm_num at h01
  have hSM' : c8 P2 SM (((SM ∩ fM ⁻¹' Z) ∪ LM) ∪ RM) := by
    have h := hQM ▸ hSM
    convert h using 1
    ac_rfl
  obtain ⟨J, K, u, v, mRV, huv, hJ, hK, q2x, hJK, _, _, _, _⟩ :=
    q2f hSM' hLM hRM c2i f8X hdisj fu2 fu3
  have huR : u ∈ RM := hRM.1 (mRV.subset (Or.inl rfl))
  have hvR : v ∈ RM := hRM.1 (mRV.subset (Or.inr rfl))
  have haLu : aL ≠ u := fun heq ↦
    Set.disjoint_left.mp hdisj (hLM.1 (Or.inl rfl)) (heq.symm ▸ huR)
  have hvbL : v ≠ bL := fun heq ↦
    Set.disjoint_left.mp hdisj (hLM.1 (Or.inr rfl)) (heq ▸ hvR)
  obtain ⟨qD, hqD, dg2, dt9⟩ := hJ.aDH haLu
  obtain ⟨qB, hqB, dYU, dg3⟩ := hK.aDH hvbL
  have a5X : J ⊆ SM ∩ fM ⁻¹' Z := subset_union_left.trans hJK.subset
  have fvh : K ⊆ SM ∩ fM ⁻¹' Z := subset_union_right.trans hJK.subset
  rcases Set.pair_eq_pair_iff.mp mRV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let d : Path d0.l d0.r :=
      { toFun t := ⟨fM (qD t), (a5X (qD t).property).2⟩
        continuous_toFun := (hfM.continuousOn.comp_continuous
          (continuous_subtype_val.comp qD.continuous)
          (fun t ↦ (a5X (qD t).property).1)).subtype_mk _
        source' := Subtype.ext ((congrArg fM dg2).trans hLa)
        target' := Subtype.ext ((congrArg fM dt9).trans hRa) }
    let β : Path d1.r d1.l :=
      { toFun t := ⟨fM (qB t), (fvh (qB t).property).2⟩
        continuous_toFun := (hfM.continuousOn.comp_continuous
          (continuous_subtype_val.comp qB.continuous)
          (fun t ↦ (fvh (qB t).property).1)).subtype_mk _
        source' := Subtype.ext ((congrArg fM dYU).trans hRb)
        target' := Subtype.ext ((congrArg fM dg3).trans hLb) }
    let αM := (cwV qD).symm.cast dt9.symm (dIR.trans dg2.symm)
    let γM := (cwV qB).symm.cast (dIS.trans dg3.symm) dYU.symm
    obtain ⟨g, R, dnY, hg, him, kZ, eC2, e2y⟩ :=
      ax8 0 1 PAL q2r q2s UAL q2t αM γM
        (fun t ↦ (a5X (qD _).property).1) (fun t ↦ (fvh (qB _).property).1)
        (fun t ↦ (a5X (qD _).property).2) (fun t ↦ (fvh (qB _).property).2)
        d.symm β.symm (fun _ ↦ rfl) (fun _ ↦ rfl)
    refine ⟨d0, d1, J, K, qA, qC, qD, qB, a, f8W.symm, g, R,
      dnY, hqA, hqC, hqD, hqB, c5g, c5h, dg1, cQk, dg2, dg3,
      q2x, hJK, fun _ ↦ rfl, ?_, hg, him, kZ, eC2,
      Or.inl ⟨d, β, dt9, dYU, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩⟩
    · intro t
      simp only [Path.symm_symm]
      rfl
    · apply e2y.trans
      apply Path.Homotopic.Quotient.eq.mp
      simp only [UAL, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  · let d : Path d0.l d1.r :=
      { toFun t := ⟨fM (qD t), (a5X (qD t).property).2⟩
        continuous_toFun := (hfM.continuousOn.comp_continuous
          (continuous_subtype_val.comp qD.continuous)
          (fun t ↦ (a5X (qD t).property).1)).subtype_mk _
        source' := Subtype.ext ((congrArg fM dg2).trans hLa)
        target' := Subtype.ext ((congrArg fM dt9).trans hRb) }
    let β : Path d0.r d1.l :=
      { toFun t := ⟨fM (qB t), (fvh (qB t).property).2⟩
        continuous_toFun := (hfM.continuousOn.comp_continuous
          (continuous_subtype_val.comp qB.continuous)
          (fun t ↦ (fvh (qB t).property).1)).subtype_mk _
        source' := Subtype.ext ((congrArg fM dYU).trans hRa)
        target' := Subtype.ext ((congrArg fM dg3).trans hLb) }
    let αM := (cwV qB).cast dYU.symm (dIS.trans dg3.symm)
    let γM := (cwV qD).cast (dIR.trans dg2.symm) dt9.symm
    obtain ⟨g, R, dnY, hg, him, kZ, eC2, e2y⟩ :=
      ax8 1 0 PAL.symm (fun t ↦ q2r _) (fun t ↦ q2s _) UAL.symm
        (fun t ↦ q2t _) αM γM
        (fun t ↦ (fvh (qB t).property).1) (fun t ↦ (a5X (qD t).property).1)
        (fun t ↦ (fvh (qB t).property).2) (fun t ↦ (a5X (qD t).property).2)
        β d (fun _ ↦ rfl) (fun _ ↦ rfl)
    refine ⟨d0, d1, J, K, qA, qC, qD, qB, a, f8W.symm, g, R,
      dnY, hqA, hqC, hqD, hqB, c5g, c5h, dg1, cQk, dg2, dg3,
      q2x, hJK, fun _ ↦ rfl, ?_, hg, him, kZ, eC2,
      Or.inr ⟨d, β, dt9, dYU, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩⟩
    · intro t
      simp only [Path.symm_symm]
      rfl
    · apply e2y.trans
      apply Path.Homotopic.Quotient.eq.mp
      simp only [UAL, Path.trans_symm, Path.symm_symm,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
end PoincareMT.aY.dO.aef
end
section
open Set Metric Geometry aDv
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
theorem aa4h
    {EA EC F X ι : Type*}
    [Qb EA] [Qd ℝ EA] [FiniteDimensional ℝ EA]
    [Qb EC] [Qd ℝ EC] [FiniteDimensional ℝ EC]
    [Qb F] [Qd ℝ F] [FiniteDimensional ℝ F]
    [Qc X] (e : ι → Qe X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {SA QA WA : Set EA} {SC QC WC : Set EC} {aA bA : EA} {aC bC : EC}
    (hSA : c8 P2 SA QA) (hSC : c8 P2 SC QC)
    (hWA : c8 ℝ WA {aA, bA})
    (hWC : c8 ℝ WC {aC, bC})
    (cVV : WA ⊆ QA) (dIQ : WC ⊆ QC) (c5f : aA ≠ bA) (bnf : aC ≠ bC)
    (pA : I01 ≃ₜ WA) (pC : I01 ≃ₜ WC) (hpA : pA.f8) (hpC : pC.f8)
    (cpD : (pA (0 : unitInterval) : EA) = aA)
    (cMn : (pA (1 : unitInterval) : EA) = bA)
    (dIT : (pC (0 : unitInterval) : EC) = aC)
    (czo : (pC (1 : unitInterval) : EC) = bC)
    {fA : EA → X} {fC : EC → X} {τ : C3 → X}
    (hfA : e5 e fA SA) (hfC : e5 e fC SC)
    (hτ : e5 e τ iG)
    (hleft : ∀ t : I01, fA (pA t) = τ ((-1, 1), t))
    (hright : ∀ t : I01, fC (pC t) = τ ((1, 1), t))
    (Z : Set X) (hτZ : ∀ z ∈ iG, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    (hQA : QA = (SA ∩ fA ⁻¹' Z) ∪ WA) (hQC : QC = (SC ∩ fC ⁻¹' Z) ∪ WC)
    (eCT : WA ∩ fA ⁻¹' Z = {aA, bA}) (eCU : WC ∩ fC ⁻¹' Z = {aC, bC}) :
    ∃ (d0 : b7V Z τ (1 / 4) 0)
      (d1 : b7V Z τ (1 / 4) 1)
      (qA : I01 ≃ₜ (SA ∩ fA ⁻¹' Z : Set EA))
      (qC : I01 ≃ₜ (SC ∩ fC ⁻¹' Z : Set EC))
      (a : Path d0.a d1.a) (c : Path d1.c d0.c) (g : V2 → X) (R : Path d0.c d0.c),
      Nonempty (dgZ SA SC source (fun t ↦ pA t) (fun t ↦ pC t)
        (fun t ↦ ⟨((t : ℝ), -1), t.property, by norm_num⟩)
        (fun t ↦ ⟨((t : ℝ), 1), t.property, by norm_num⟩)
        fA (τ ∘ strip (1 / 4) true) fC g) ∧
      qA.f8 ∧ qC.f8 ∧
      (qA (0 : unitInterval) : EA) = aA ∧ (qA (1 : unitInterval) : EA) = bA ∧
      (qC (0 : unitInterval) : EC) = aC ∧ (qC (1 : unitInterval) : EC) = bC ∧
      (∀ t : I01, (a t : X) = fA (qA t)) ∧
      (∀ t : I01, (c.symm t : X) = fC (qC t)) ∧
      e5 e g D ∧
      g '' D = (fA '' SA ∪ τ '' (strip (1 / 4) true '' source)) ∪ fC '' SC ∧
      (∀ x ∈ D, g x ∈ Z ↔ x ∈ Q) ∧
      (∀ t : I01, (R t : X) = g (acZ t)) ∧
      R.Homotopic (((d0.U.symm.trans a).trans d1.U).trans c) := by
  have hb : (1 / 4 : ℝ) < 1 := by norm_num
  have bQ4 := fun z hz ht ↦ (hτZ z hz).mpr ht
  obtain ⟨d0⟩ := gUc τ hτ.continuousOn bQ4 hb 0 (by simp)
  obtain ⟨d1⟩ := gUc τ hτ.continuousOn bQ4 hb 1 (by simp)
  have hSA' : c8 P2 SA ((SA ∩ fA ⁻¹' Z) ∪ WA) := hQA ▸ hSA
  have eAM : c8 P2 SC ((SC ∩ fC ⁻¹' Z) ∪ WC) := hQC ▸ hSC
  have hAI := f8Q hSA' hWA c5f eCT
  have hCI := f8Q eAM hWC bnf eCU
  obtain ⟨qA, hqA, c5g, c5h⟩ := hAI.aDH c5f
  obtain ⟨qC, hqC, dg1, cQk⟩ := hCI.aDH bnf
  have hAa : fA aA = (d0.a : X) := by
    rw [d0.fvb]
    simpa only [cpD] using hleft 0
  have hAb : fA bA = (d1.a : X) := by
    rw [d1.fvb]
    simpa only [cMn] using hleft 1
  have hCa : fC aC = (d0.c : X) := by
    rw [d0.fvc]
    simpa only [dIT] using hright 0
  have hCb : fC bC = (d1.c : X) := by
    rw [d1.fvc]
    simpa only [czo] using hright 1
  let a : Path d0.a d1.a :=
    { toFun := fun t ↦ ⟨fA (qA t), (qA t).property.2⟩
      continuous_toFun := (hfA.continuousOn.comp_continuous
        (continuous_subtype_val.comp qA.continuous) (fun t ↦ (qA t).property.1)).subtype_mk _
      source' := Subtype.ext ((congrArg fA c5g).trans hAa)
      target' := Subtype.ext ((congrArg fA c5h).trans hAb) }
  let f8W : Path d0.c d1.c :=
    { toFun := fun t ↦ ⟨fC (qC t), (qC t).property.2⟩
      continuous_toFun := (hfC.continuousOn.comp_continuous
        (continuous_subtype_val.comp qC.continuous) (fun t ↦ (qC t).property.1)).subtype_mk _
      source' := Subtype.ext ((congrArg fC dg1).trans hCa)
      target' := Subtype.ext ((congrArg fC cQk).trans hCb) }
  have afm : c8 P2 source bKc :=
    (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
      (aa2 (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨hL, pL, hpL, c5m⟩ := cVw (-1)
  obtain ⟨hR, pR, hpR, dYV⟩ := cVw 1
  have hLQ : arm (-1) ⊆ bKc := fun _ hx => Or.inr ⟨hx.1, Or.inl hx.2⟩
  have hRQ : arm 1 ⊆ bKc := fun _ hx => Or.inr ⟨hx.1, Or.inr hx.2⟩
  have hdisj : arm (-1) ∩ arm 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hn : x.2 = -1 := hx.1.2
    have hp : x.2 = 1 := hx.2.2
    linarith
  have rP : ((0, -1) : P2) ≠ (1, -1) := by
    intro h
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst h
    norm_num at h01
  have hs := (iRw (1 / 4) true).1
  have aa60 := hs
  obtain ⟨K, hK, hKs, _⟩ := aa60
  have hfS : e5 e (τ ∘ strip (1 / 4) true) source := by
    have hreg : fF (strip (1 / 4) true) K.space := by
      simpa only [hKs] using hs
    have hmap : MapsTo (strip (1 / 4) true) K.space iG := by
      simpa only [hKs] using (b3q hb.le true).1
    simpa only [hKs] using hτ.afH K hK hreg hmap
  have iRx (t : I01) : fA (pA t) = (τ ∘ strip (1 / 4) true) (pL t) := by
    change fA (pA t) = τ (strip (1 / 4) true (pL t))
    rw [c5m, (b7W hb (t : ℝ)).1]
    exact hleft t
  have hQS : bKc =
      ((source ∩ (τ ∘ strip (1 / 4) true) ⁻¹' Z) ∪ arm 1) ∪ arm (-1) := by
    have hpre : source ∩ (τ ∘ strip (1 / 4) true) ⁻¹' Z = cMo :=
      q1M τ hτZ hb.le false true
    rw [hpre, mQT]
    ac_rfl
  have fu2 := mQU τ hτZ hb.le
    (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) false true
  have fu3 := mQU τ hτZ hb.le
    (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) false true
  obtain ⟨nA, nS, p, gAS, V, q, hnA, hnS, _, _, _, kik, kil,
      q2T, cVZ, eC5, aa61, _, q2U, _, hV, hq, abR, kS⟩ :=
    q1H e lV hSA afm hWA hL cVV hLQ
      c5f rP pA pL hpA hpL cpD cMn (c5m 0) (c5m 1)
      hfA hfS iRx Z hQA eCT fu2 hR hRQ hdisj pR hpR
      (dYV 0) (dYV 1) hQS fu3
  let a0 : SA := ⟨pA 0, hSA.1 (cVV (pA 0).property)⟩
  let a1 : SA := ⟨pA 1, hSA.1 (cVV (pA 1).property)⟩
  let β : Path a0 a1 :=
    { toFun := fun t ↦ ⟨qA t, (qA t).property.1⟩
      continuous_toFun := (continuous_subtype_val.comp qA.continuous).subtype_mk _
      source' := Subtype.ext (c5g.trans cpD.symm)
      target' := Subtype.ext (c5h.trans cMn.symm) }
  have hβ : ∀ t : I01, fA (β t) ∈ Z := fun t ↦ (qA t).property.2
  have guK : (nS (c5o 0 false) : P2) = nA a0 := by
    have heq : (⟨pL 0, afm.1 (hLQ (pL 0).property)⟩ : source) =
        c5o 0 false := Subtype.ext (c5m 0)
    rw [← heq]
    exact (kil 0).trans (kik 0).symm
  have mRt : (nA a1 : P2) = nS (c5o 1 false) := by
    have heq : (⟨pL 1, afm.1 (hLQ (pL 1).property)⟩ : source) =
        c5o 1 false := Subtype.ext (c5m 1)
    rw [← heq]
    exact (kik 1).trans (kil 1).symm
  have f8Y (t : I01) : (q t : P2) = nS (c5o t true) := by
    rw [abR]
    exact congrArg (fun x : source ↦ (nS x : P2)) (Subtype.ext (dYV t))
  have eoJ : (q (0 : unitInterval) : P2) ≠ q (1 : unitInterval) := by
    intro h
    have h01 := congrArg (fun t : I01 ↦ (t : ℝ)) (q.injective (Subtype.ext h))
    norm_num at h01
  have hV' : c8 ℝ V
      {(nS (c5o 0 true) : P2), (nS (c5o 1 true) : P2)} := by
    simpa only [f8Y] using hV
  have eOc : (nS (c5o 0 true) : P2) ≠ nS (c5o 1 true) := by
    simpa only [f8Y] using eoJ
  have bcj : V ∩ gAS ⁻¹' Z =
      {(nS (c5o 0 true) : P2), (nS (c5o 1 true) : P2)} := by
    simpa only [f8Y] using kS
  have hα (t : I01) : (τ ∘ strip (1 / 4) true) ((cVY 0).symm t) ∈ Z :=
    mRO τ bQ4 hb.le false true 0 (by simp) _
  have hγ (t : I01) : (τ ∘ strip (1 / 4) true) (cVY 1 t) ∈ Z :=
    mRO τ bQ4 hb.le false true 1 (by simp) t
  obtain ⟨hB, uB, aB, bB, vB, αB, βB, γB, P, hu, ha, hbB, hv,
    mR0, mR1, evN, hP, afzq, afzr, muM, _, _⟩ :=
    q15 nA nS q2T.continuousOn cVZ eC5
      guK mRt (cVY 0).symm β (cVY 1)
      hα hβ hγ q2U hV' eOc bcj
  have hq0u : (q (0 : unitInterval) : P2) = uB := (f8Y 0).trans hu.symm
  have hq1v : (q (1 : unitInterval) : P2) = vB := (f8Y 1).trans hv.symm
  let P0 := (P.map continuous_subtype_val).cast hq0u hq1v
  let P1 := (cwV qC).cast dg1.symm cQk.symm
  let U := (d0.U.symm.trans a).trans d1.U
  have hvalue (t : I01) : (U t : X) = gAS (P0 t) := by
    change (U t : X) = gAS (P t)
    rw [hP]
    dsimp only [U]
    simp only [Path.trans_apply]
    split_ifs
    · rw [mR0, eC5]
      exact (d0.mR7 _)
    · rw [mR1, cVZ]
      rfl
    · rw [evN, eC5]
      exact d1.mR7 _
  have iRz (t : I01) : gAS (q t) = fC (pC t) := by
    rw [f8Y, eC5]
    change τ (strip (1 / 4) true ((t : ℝ), 1)) = fC (pC t)
    rw [(b7W hb (t : ℝ)).2.1]
    exact (hright t).symm
  obtain ⟨g, R, hg, him, kZ, eC2, e2y, dnY⟩ :=
    q2v e lV q2U hSC hV hWC
      subset_union_right dIQ eoJ bnf q pC hq hpC rfl rfl dIT czo
      q2T hfC iRz Z rfl hQC kS eCU
      P0 P1 (fun t ↦ (P t).property.1) (fun t ↦ (qC t).property.1)
      (fun t ↦ (P t).property.2) (fun t ↦ (qC t).property.2)
      d0.c d1.c U f8W hvalue (fun _ ↦ rfl)
  refine ⟨d0, d1, qA, qC, a, f8W.symm, g, R,
    ?_, hqA, hqC, c5g, c5h, dg1, cQk, fun _ ↦ rfl, ?_, hg, ?_,
    kZ, eC2, e2y⟩
  · obtain ⟨m, nC, H, pC', dnY⟩ := dnY
    dsimp only at dnY
    obtain ⟨hm, hnC, hH, _, _, _, _, _, _, q2V, fvg, iRB, _⟩ := dnY
    refine ⟨⟨nA, nS, m, nC, H, ?_, ?_, hm, hnC, hH, ?_, ?_, ?_, ?_, fvg⟩⟩
    · assumption
    · assumption
    · intro x y
      have aiS := e2s
        (cVV.trans hSA.1) (hLQ.trans afm.1) nA nS pA pL p kik kil x y
      constructor
      · intro hxy
        have huniq := mQL
          (cVV.trans hSA.1) (hLQ.trans afm.1) nA nS pA pL p kik kil x y hxy
        simpa only [c5m, Subtype.ext_iff] using huniq
      · rintro ⟨t, ht, _⟩
        apply aiS.mpr
        refine ⟨t, ht.1, ?_⟩
        simpa only [c5m] using congrArg Subtype.val ht.2
    · intro x y
      have heq : (H.symm (aBs m x) : V2) = H.symm (a2i nC y) ↔
          (m x : P2) = nC y := by
        constructor
        · intro h
          exact congrArg Subtype.val (H.symm.injective (Subtype.ext h))
        · intro h
          exact congrArg (fun z : T ↦ (H.symm z : V2)) (Subtype.ext h)
      rw [← heq]
      simpa only [aBs, a2i, f8Y, c5o, ↓reduceIte] using
        iRB x y
    · intro x
      dsimp only [aBs]
      rw [q2V, cVZ]
    · intro x
      dsimp only [aBs, a2i]
      rw [q2V, eC5]
  · intro t
    simp only [Path.symm_symm]
    rfl
  · rw [him, aa61]
    simp only [image_image, Function.comp_def]
end PoincareMT.aY.dO.aef
end
section
open Set
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem abl4
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (m : E) (a : Fin 2 → Bool → E) (rad : Fin 2 → Bool → Set E)
    (Q : Bool → Bool → Set E) (q target : Set E)
    (e20 : ∀ i sign, c8 ℝ (rad i sign) {m, a i sign})
    (eDO : ∀ i sign, a i sign ≠ m)
    (bpD : ∀ eps delta,
      c8 P2 (Q eps delta) ((Q eps delta ∩ q) ∪ (rad 0 delta ∪ rad 1 eps)) ∧
      c8 ℝ (Q eps delta ∩ q) {a 0 delta, a 1 eps} ∧
      (rad 0 delta ∪ rad 1 eps) ∩ (Q eps delta ∩ q) = {a 0 delta, a 1 eps} ∧
      rad 0 delta ∩ rad 1 eps = {m})
    (aDG : ∀ eps delta,
      Q eps delta ∩ Q eps (!delta) = rad 1 eps ∧
      Q eps delta ∩ Q (!eps) delta = rad 0 delta ∧
      Q eps delta ∩ Q (!eps) (!delta) = {m})
    (hcover : (⋃ eps, ⋃ delta, Q eps delta) = target) :
    ∃ G : oN ≃ₜ target, G.f8 ∧
      ∃ (quarter : ∀ eps delta, ahI eps delta ≃ₜ Q eps delta)
        (radius : ∀ i sign, afy i sign ≃ₜ rad i sign),
        (∀ eps delta, (quarter eps delta).f8) ∧
        (∀ i sign, (radius i sign).f8) ∧
        (∀ eps delta (x : ahI eps delta),
          (G ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) =
            quarter eps delta x) ∧
        (∀ i sign (x : afy i sign),
          (G ⟨x, axu i sign x.property⟩ : E) = radius i sign x) ∧
        (∀ eps delta (x : oN),
          (x : P2) ∈ ahI eps delta ↔ (G x : E) ∈ Q eps delta) ∧
        (∀ i sign (x : oN),
          (x : P2) ∈ afy i sign ↔ (G x : E) ∈ rad i sign) ∧
        (∀ i sign (x : afy i sign),
          (radius i sign x : E) = m ↔ (x : P2) = (0, 0)) ∧
        (∀ i sign (x : afy i sign),
          (radius i sign x : E) = a i sign ↔ (x : P2) = aoj i sign) ∧
        ∀ eps delta (x : ahI eps delta),
          (x : P2) ∈ bU5 eps delta ↔
            (quarter eps delta x : E) ∈ Q eps delta ∩ q := by
  classical
  choose er her eiz gax using fun (i : Fin 2) (sign : Bool) =>
    (fvo i sign).e0f
      (e20 i sign) (dY1 i sign).symm (eDO i sign).symm
  have mYE (eps delta : Bool) := abl5
    m a rad Q q eps delta (bpD eps delta).1 (bpD eps delta).2.1
      (bpD eps delta).2.2.1 (bpD eps delta).2.2.2 er her eiz gax
  choose f hf aYq aWN o9 ads using mYE
  have dhp (eps delta : Bool) : afy 0 delta ⊆ ahI eps delta :=
    fun _ hx => (bgr eps delta).1 (Or.inr (Or.inl hx))
  have dZs (eps delta : Bool) : afy 1 eps ⊆ ahI eps delta :=
    fun _ hx => (bgr eps delta).1 (Or.inr (Or.inr hx))
  have e3u (eps delta : Bool) : rad 0 delta ⊆ Q eps delta :=
    fun _ hx => (bpD eps delta).1.1 (Or.inr (Or.inl hx))
  have e3v (eps delta : Bool) : rad 1 eps ⊆ Q eps delta :=
    fun _ hx => (bpD eps delta).1.1 (Or.inr (Or.inr hx))
  have gay (eps delta : Bool) (x : ahI eps delta) :
      (x : P2) ∈ afy 0 delta ↔ (f eps delta x : E) ∈ rad 0 delta :=
    (f eps delta).aH0 (er 0 delta)
      (dhp eps delta) (e3u eps delta)
      (fun z => Subtype.ext (aYq eps delta z)) x
  have gaz (eps delta : Bool) (x : ahI eps delta) :
      (x : P2) ∈ afy 1 eps ↔ (f eps delta x : E) ∈ rad 1 eps :=
    (f eps delta).aH0 (er 1 eps)
      (dZs eps delta) (e3v eps delta)
      (fun z => Subtype.ext (aWN eps delta z)) x
  have dzJ (eps delta : Bool) : (0, 0) ∈ ahI eps delta :=
    dhp eps delta (left_mem_segment ℝ _ _)
  have dZu (eps delta : Bool) :
      (f eps delta ⟨(0, 0), dzJ eps delta⟩ : E) = m :=
    (aYq eps delta ⟨(0, 0), left_mem_segment ℝ _ _⟩).trans
      ((eiz 0 delta ⟨(0, 0), left_mem_segment ℝ _ _⟩).mpr rfl)
  have eiA (eps delta : Bool) (x : ahI eps delta) :
      (x : P2) = (0, 0) ↔ (f eps delta x : E) = m := by
    constructor
    · intro hx
      exact (congrArg (fun z : ahI eps delta => (f eps delta z : E))
        (show x = ⟨(0, 0), dzJ eps delta⟩ from Subtype.ext hx)).trans (dZu eps delta)
    · intro hx
      exact congrArg Subtype.val ((f eps delta).injective
        (Subtype.ext (hx.trans (dZu eps delta).symm)))
  have adq (u v : Bool × Bool) (x : ahI u.1 u.2) :
      (x : P2) ∈ ahI v.1 v.2 ↔ (f u.1 u.2 x : E) ∈ Q v.1 v.2 := by
    rcases u with ⟨eps, delta⟩
    rcases v with ⟨bNC, aNH⟩
    dsimp only at x ⊢
    by_cases oQ : eps = bNC
    · subst bNC
      by_cases hdelta : delta = aNH
      · subst aNH
        exact iff_of_true x.property (f eps delta x).property
      · have hn : aNH = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst aNH
        have hs : (x : P2) ∈ ahI eps (!delta) ↔
            (x : P2) ∈ afy 1 eps := by
          rw [← eiB eps delta]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f eps delta x : E) ∈ Q eps (!delta) ↔
            (f eps delta x : E) ∈ rad 1 eps := by
          rw [← (aDG eps delta).1]
          simp only [mem_inter_iff, (f eps delta x).property, true_and]
        exact hs.trans ((gaz eps delta x).trans ht.symm)
    · have hn : bNC = !eps := Bool.eq_not_of_ne (Ne.symm oQ)
      subst bNC
      by_cases hdelta : delta = aNH
      · subst aNH
        have hs : (x : P2) ∈ ahI (!eps) delta ↔
            (x : P2) ∈ afy 0 delta := by
          rw [← eiC eps delta]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f eps delta x : E) ∈ Q (!eps) delta ↔
            (f eps delta x : E) ∈ rad 0 delta := by
          rw [← (aDG eps delta).2.1]
          simp only [mem_inter_iff, (f eps delta x).property, true_and]
        exact hs.trans ((gay eps delta x).trans ht.symm)
      · have hn : aNH = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst aNH
        have hs : (x : P2) ∈ ahI (!eps) (!delta) ↔
            (x : P2) = (0, 0) := by
          rw [← mem_singleton_iff, ← e3w eps delta]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f eps delta x : E) ∈ Q (!eps) (!delta) ↔
            (f eps delta x : E) = m := by
          rw [← mem_singleton_iff, ← (aDG eps delta).2.2]
          simp only [mem_inter_iff, (f eps delta x).property, true_and]
        exact hs.trans ((eiA eps delta x).trans ht.symm)
  have hagree (u v : Bool × Bool) (x : P2)
      (hx : x ∈ ahI u.1 u.2) (hy : x ∈ ahI v.1 v.2) :
      (f u.1 u.2 ⟨x, hx⟩ : E) = f v.1 v.2 ⟨x, hy⟩ := by
    rcases u with ⟨eps, delta⟩
    rcases v with ⟨bNC, aNH⟩
    dsimp only at hx hy ⊢
    by_cases oQ : eps = bNC
    · subst bNC
      by_cases hdelta : delta = aNH
      · subst aNH
        rfl
      · have hn : aNH = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst aNH
        have hr : x ∈ afy 1 eps :=
          (eiB eps delta).subset ⟨hx, hy⟩
        exact (aWN eps delta ⟨x, hr⟩).trans (aWN eps (!delta) ⟨x, hr⟩).symm
    · have hn : bNC = !eps := Bool.eq_not_of_ne (Ne.symm oQ)
      subst bNC
      by_cases hdelta : delta = aNH
      · subst aNH
        have hr : x ∈ afy 0 delta :=
          (eiC eps delta).subset ⟨hx, hy⟩
        exact (aYq eps delta ⟨x, hr⟩).trans (aYq (!eps) delta ⟨x, hr⟩).symm
      · have hn : aNH = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst aNH
        have hz : x = (0, 0) :=
          (e3w eps delta).subset ⟨hx, hy⟩
        exact ((eiA eps delta ⟨x, hx⟩).mp hz).trans
          ((eiA (!eps) (!delta) ⟨x, hy⟩).mp hz).symm
  obtain ⟨G, hG, cDx⟩ := Homeomorph.cwF
    (fun u : Bool × Bool => ahI u.1 u.2)
    (fun u : Bool × Bool => Q u.1 u.2)
    (fun u => f u.1 u.2) (fun u => hf u.1 u.2) adq hagree
  have axH : (⋃ u : Bool × Bool, ahI u.1 u.2) = oN := by
    ext x
    simp only [oN, mem_iUnion, Prod.exists]
  have bGD : (⋃ u : Bool × Bool, Q u.1 u.2) = target := by
    calc
      (⋃ u : Bool × Bool, Q u.1 u.2) = ⋃ eps, ⋃ delta, Q eps delta := by
        ext x
        simp only [mem_iUnion, Prod.exists]
      _ = target := hcover
  let G' : oN ≃ₜ target :=
    (Homeomorph.setCongr axH.symm).trans (G.trans (Homeomorph.setCongr bGD))
  have hG' : G'.f8 := hG.setCongr axH bGD
  have br1 (eps delta : Bool) (x : ahI eps delta) :
      (G' ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) =
        f eps delta x := cDx (eps, delta) x
  have cJm (eps delta : Bool) : Q eps delta ⊆ target := by
    intro z hz
    exact hcover.subset (mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hz⟩⟩)
  have dZB (i : Fin 2) (sign : Bool) : rad i sign ⊆ target := by
    fin_cases i
    · exact fun z hz => cJm false sign (e3u false sign hz)
    · exact fun z hz => cJm sign false (e3v sign false hz)
  have gVR (i : Fin 2) (sign : Bool) (x : afy i sign) :
      (G' ⟨x, axu i sign x.property⟩ : E) = er i sign x := by
    fin_cases i
    · exact (br1 false sign ⟨x, dhp false sign x.property⟩).trans (aYq false sign x)
    · exact (br1 sign false ⟨x, dZs sign false x.property⟩).trans (aWN sign false x)
  refine ⟨G', hG', f, er, hf, her, br1, gVR, ?_, ?_, eiz, gax, o9⟩
  · intro eps delta x
    exact G'.aH0 (f eps delta)
      (fun _ hx => mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hx⟩⟩)
      (cJm eps delta) (fun z => Subtype.ext (br1 eps delta z)) x
  · intro i sign x
    exact G'.aH0 (er i sign) (axu i sign)
      (dZB i sign) (fun z => Subtype.ext (gVR i sign z)) x
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
theorem mUM
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {s r : Set E} (G : oN ≃ₜ s) (hG : G.f8)
    (i : Fin 2) (sign : Bool) (hr : r ⊆ s)
    (hmem : ∀ x : oN,
      (x : ℝ × ℝ) ∈ afy i sign ↔ (G x : E) ∈ r) :
    ∃ e : afy i sign ≃ₜ r, e.f8 ∧
      ∀ x, (e x : E) = G ⟨x, axu i sign x.property⟩ := by
  let e := G.aqz (axu i sign) hr hmem
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := fvo i sign
  exact ⟨e, hG.aqz (axu i sign) hr hmem K hK hKs,
    fun _ => rfl⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
def cMx (eps delta : Bool) (α β : ℝ) : Set (P2 × ℝ) :=
  (bQ9 eps delta ×ˢ Icc α β) ∪
    (ahI eps delta ×ˢ {α, β})
def e3A (eps delta : Bool) (α β : ℝ) : Set (P2 × ℝ) :=
  (({aoj 0 delta, aoj 1 eps} : Set P2) ×ˢ Icc α β) ∪
    (bU5 eps delta ×ˢ {α, β})
theorem abny (eps delta : Bool) (α β : ℝ) (hαβ : α < β) :
    c8 (P2 × ℝ) (ahI eps delta ×ˢ Icc α β)
      ((bU5 eps delta ×ˢ Icc α β) ∪
        cMx eps delta α β) ∧
    c8 P2 (bU5 eps delta ×ˢ Icc α β)
      (e3A eps delta α β) ∧
    c8 P2 (cMx eps delta α β)
      (e3A eps delta α β) ∧
    (bU5 eps delta ×ˢ Icc α β) ∩
      cMx eps delta α β =
        e3A eps delta α β := by
  classical
  let Q := ahI eps delta
  let O := bU5 eps delta
  let R := bQ9 eps delta
  let ends : Set P2 := {aoj 0 delta, aoj 1 eps}
  let S := (O ×ˢ Icc α β) ∪ cMx eps delta α β
  have hQ := bgr eps delta
  have hOQ : O ⊆ Q := subset_union_left.trans hQ.1
  have hRQ : R ⊆ Q := subset_union_right.trans hQ.1
  have rP : O ∩ R = ends := kkO eps delta
  have abnz : c8 ℝ O ends := by
    have hne : aoj 1 eps ≠ aoj 0 delta :=
      kkN 1 eps 0 delta (by simp)
    simpa only [O, ends, bU5, pair_comm] using
      kkM _ _ hne
  have kH := abnz.prod (aa2 hαβ)
  change c8 P2 (O ×ˢ Icc α β)
    (e3A eps delta α β) at kH
  have hball : c8 (P2 × ℝ) (Q ×ˢ Icc α β) S := by
    have h := hQ.prod (aa2 hαβ)
    have heq : ((O ∪ R) ×ˢ Icc α β) ∪ (Q ×ˢ {α, β}) = S := by
      ext x
      simp only [S, cMx, O, R, Q, mem_union, mem_prod]
      tauto
    rwa [heq] at h
  have nZ : (O ×ˢ Icc α β) ∩ cMx eps delta α β =
      e3A eps delta α β := by
    ext x
    have hm := Set.ext_iff.mp rP x.1
    change (x.1 ∈ O ∧ x.1 ∈ R) ↔ x.1 ∈ ends at hm
    have ho := hOQ (a := x.1)
    have ht : x.2 ∈ ({α, β} : Set ℝ) → x.2 ∈ Icc α β := by
      rintro (rfl | rfl)
      · exact ⟨le_rfl, hαβ.le⟩
      · exact ⟨hαβ.le, le_rfl⟩
    change ((x.1 ∈ O ∧ x.2 ∈ Icc α β) ∧
      ((x.1 ∈ R ∧ x.2 ∈ Icc α β) ∨ (x.1 ∈ Q ∧ x.2 ∈ ({α, β} : Set ℝ)))) ↔
      ((x.1 ∈ ends ∧ x.2 ∈ Icc α β) ∨ (x.1 ∈ O ∧ x.2 ∈ ({α, β} : Set ℝ)))
    tauto
  have hzR : (0, 0) ∈ R := Or.inl (left_mem_segment ℝ _ _)
  have hzO : (0, 0) ∉ O := by
    intro hz
    have h := rP.subset ⟨hz, hzR⟩
    rcases h with h | h
    · exact dY1 0 delta h.symm
    · exact dY1 1 eps h.symm
  have hout : (S \ (O ×ˢ Icc α β)).Nonempty := by
    refine ⟨((0, 0), α), Or.inr (Or.inl ⟨hzR, le_rfl, hαβ.le⟩), ?_⟩
    exact fun h => hzO h.1
  have hcomp := hball.cc1 (by simp [Module.finrank_prod])
    kH subset_union_left hout
  have heq : S \ ((O ×ˢ Icc α β) \ e3A eps delta α β) =
      cMx eps delta α β := by
    ext x
    have hm := Set.ext_iff.mp nZ x
    change (x ∈ O ×ˢ Icc α β ∧ x ∈ cMx eps delta α β) ↔
      x ∈ e3A eps delta α β at hm
    change ((x ∈ O ×ˢ Icc α β ∨ x ∈ cMx eps delta α β) ∧
      ¬(x ∈ O ×ˢ Icc α β ∧ x ∉ e3A eps delta α β)) ↔
        x ∈ cMx eps delta α β
    constructor
    · rintro ⟨hx | hx, hn⟩
      · by_contra hnot
        exact hn ⟨hx, fun hr => hnot (hm.mpr hr).2⟩
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, fun h => h.2 (hm.mp ⟨h.1, hx⟩)⟩
  exact ⟨hball, kH, heq ▸ hcomp, nZ⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem iSl
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (i : Fin 2) (sign : Bool) (α β : ℝ) (hαβ : α < β)
    {F Axis Outer : Set E} (D : Bool → Set E) (A C : Bool → E)
    (hF : c8 P2 F (Axis ∪ Outer))
    (aIK : c8 ℝ Axis {A false, A true})
    (hOuter : c8 ℝ Outer {A false, A true})
    (aDG : Axis ∩ Outer = {A false, A true})
    (hD : ∀ j, c8 ℝ (D j) {A j, C j})
    (hDO : ∀ j, D j ⊆ Outer)
    (hA : A false ≠ A true) (hAC : ∀ j, A j ≠ C j)
    (bc2 : Disjoint (D false) (D true))
    (z : Icc α β ≃ₜ Axis) (hz : z.f8)
    (hz0 : (z ⟨α, le_rfl, hαβ.le⟩ : E) = A false)
    (hz1 : (z ⟨β, hαβ.le, le_rfl⟩ : E) = A true)
    (e : ∀ j, afy i sign ≃ₜ D j)
    (he : ∀ j, (e j).f8)
    (hea : ∀ j, (e j ⟨(0, 0), left_mem_segment ℝ _ _⟩ : E) = A j)
    (hec : ∀ j, (e j ⟨aoj i sign, right_mem_segment ℝ _ _⟩ : E) = C j) :
    ∃ H : ↥(afy i sign ×ˢ Icc α β) ≃ₜ F, H.f8 ∧
      (∀ t : Icc α β,
        (H ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) = z t) ∧
      (∀ j (x : afy i sign),
        (H ⟨(x, if j then β else α), x.property,
          by cases j <;> simp [hαβ.le]⟩ : E) = e j x) ∧
      (∀ x : ↥(afy i sign ×ˢ Icc α β),
        (x : P2 × ℝ) ∈ cpF α β ↔ (H x : E) ∈ Axis) ∧
      (∀ x : ↥(afy i sign ×ˢ Icc α β),
        (x : P2 × ℝ) ∈ dJe i sign α β ↔ (H x : E) ∈ Outer) ∧
      ∀ j (x : ↥(afy i sign ×ˢ Icc α β)),
        (x : P2 × ℝ) ∈ afy i sign ×ˢ {if j then β else α} ↔
        (H x : E) ∈ D j := by
  let r := afy i sign
  let corner := aoj i sign
  let time := fun j : Bool => if j then β else α
  let d := fun j : Bool => r ×ˢ {time j}
  let a := fun j : Bool => (((0, 0) : P2), time j)
  let c := fun j : Bool => (corner, time j)
  have htime (j : Bool) : time j ∈ Icc α β := by
    cases j <;> simp [time, hαβ.le]
  have hd (j : Bool) : c8 ℝ (d j) {a j, c j} :=
    q97 i sign (time j)
  have hdo (j : Bool) : d j ⊆ dJe i sign α β := by
    rintro x ⟨hx, ht⟩
    refine Or.inr ⟨hx, ?_⟩
    cases j
    · exact Or.inl ht
    · exact Or.inr ht
  have ha : a false ≠ a true := fun h => hαβ.ne (congrArg Prod.snd h)
  have hac (j : Bool) : a j ≠ c j := fun h =>
    dY1 i sign (congrArg Prod.fst h).symm
  have hdis : Disjoint (d false) (d true) := disjoint_left.mpr
    (fun x hx hy => hαβ.ne (hx.2.symm.trans hy.2))
  let z' := (q98 α β).trans z
  let e' := fun j : Bool => (q99 i sign (time j)).trans (e j)
  have hz' : z'.f8 := (ablj α β hαβ).trans hz
  have he' (j : Bool) : (e' j).f8 :=
    (ablk i sign (time j)).trans (he j)
  have mJ : c8 ℝ (cpF α β) {a false, a true} :=
    mYk α β hαβ
  have hza (j : Bool) : (z' ⟨a j, mJ.1 (by cases j <;> simp)⟩ : E) = A j := by
    cases j
    · exact hz0
    · exact hz1
  have hea' (j : Bool) : (e' j ⟨a j, (hd j).1 (Or.inl rfl)⟩ : E) = A j := hea j
  have iVj (j : Bool) : (e' j ⟨c j, (hd j).1 (Or.inr rfl)⟩ : E) = C j := hec j
  obtain ⟨b26, o9, hinter⟩ := abll i sign α β hαβ
  obtain ⟨H, hH, ablm, abln, cV8, dJd, f9p⟩ :=
    ablo d D a c A C b26 hF mJ aIK o9 hOuter
      hinter aDG hd hD hdo hDO ha hA hac hAC hdis bc2 z' hz' hza e' he' hea' iVj
  refine ⟨H, hH, ?_, ?_, cV8, dJd, f9p⟩
  · intro t
    exact ablm ⟨((0, 0), t), rfl, t.property⟩
  · intro j x
    exact abln j ⟨(x, time j), x.property, rfl⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qc M]
  {e : ι → Qe M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem Step.abma
    {s t : Stage e S f r C} (step : Step s t)
    {K : SimplicialComplex ℝ V2} (hK : K.faces.Finite)
    (A : SimplicialComplex ℝ V2) (hA : A.space = Metric.sphere (0 : V2) 1)
    {n : ℕ} (order : Fin n → K.faces) (horder : Function.Bijective order)
    (aeP : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (zW : ∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces)
    (P : ℕ → SimplicialComplex ℝ V2)
    (hP : ∀ k, P k ≤ K ∧
      (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    (hsucc : ∀ i : Fin n, (P (i.val + 1)).space = (P i.val).space ∪
      convexHull ℝ ((order i).val : Set V2))
    (boundary : Fin n → Bool)
    (fq : ∀ i, boundary i = true ↔ (order i).val ∈ A.faces)
    (Q : Fin n → Qe t.Carrier V3)
    (B : Fin n → Qe s.Carrier V3)
    (J : Fin n → SimplicialComplex ℝ V3)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ jz V3)
    (hB : ∀ i k, (s.charts k).symm.trans (B i) ∈ jz V3)
    (hval : ∀ i z, Q i z = B i (step.projection (step.inclusion z)))
    (hmaps : ∀ i, MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source)
    (U : K.faces → Set t.Carrier) (hUQ : ∀ i, U (order i) ⊆ (Q i).source)
    {R wS : Set M} (states : ℕ → e2h t K U R wS)
    (motions : ∀ i : Fin n,
      bBs step K (P i.val) (P (i.val + 1)) (states i.val).map
        (Q i) (B i) (J i) U R wS (boundary i))
    (bW0 : ∀ i : Fin n,
      (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map)
    (aBd : ∀ i k, i ≤ k → k ≤ n →
      EqOn (states k).map (states i).map (P i).space)
    (hcell : ∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
      (convexHull ℝ (a.val : Set V2))) :
    ∃ (L : SimplicialComplex ℝ (V2 × V2)) (G : SimplicialComplex ℝ V2)
      (H : L.space ≃ₜ G.space),
      L.faces.Finite ∧ G.faces.Finite ∧
      L.space = {z | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧
        step.projection (step.inclusion ((states n).map z.1)) =
          step.projection (step.inclusion ((states n).map z.2)) ∧ z.1 ≠ z.2} ∧
      G.space = {x | x ∈ K.space ∧ ∃ y ∈ K.space, x ≠ y ∧
        step.projection (step.inclusion ((states n).map x)) =
          step.projection (step.inclusion ((states n).map y))} ∧
      (∀ a ∈ L.faces, a.card ≤ 2) ∧ (∀ a ∈ G.faces, a.card ≤ 2) ∧
      H.f8 ∧ H.symm.f8 ∧ ∀ z : L.space, (H z : V2) = z.val.1 := by
  obtain ⟨T, hT, hcover⟩ := step.abhD hK A hA
    order horder aeP zW P hP hsucc boundary fq Q B J hQ hB hval hmaps
    U hUQ states motions bW0 aBd hcell
  obtain ⟨L, G, H, hL, hG, hLs, hGs, hH, hHi, anh⟩ :=
    step.kkZ K hK (states n).bnz (states n).embedding
  have b7P : ∀ z ∈ L.space, ∃ A' ∈ T, z ∈ A' := by
    intro z hz
    have h := hLs.subset hz
    exact hcover z h.1 h.2.1 h.2.2.2 h.2.2.1
  have aIs : ∀ a ∈ L.faces, a.card ≤ 2 :=
    fun a ha => L.cLB T hT b7P ha
  let first : V2 × V2 →ᴬ[ℝ] V2 := (ContinuousLinearMap.fst ℝ V2 V2).toContinuousAffineMap
  have fO := (L.wY first).afb hL
  obtain ⟨T', hT', asK⟩ :=
    fO.mXt (C := L.space) Subset.rfl T hT b7P
  have eAH : ∀ x ∈ G.space, ∃ A' ∈ T', x ∈ A' := by
    intro x hx
    obtain ⟨hxK, y, hyK, hne, hxy⟩ := hGs.subset hx
    exact asK x ⟨(x, y), hLs.symm.subset ⟨hxK, hyK, hxy, hne⟩, rfl⟩
  have hGcard : ∀ a ∈ G.faces, a.card ≤ 2 :=
    fun a ha => G.cLB T' hT' eAH ha
  exact ⟨L, G, H, hL, hG, hLs, hGs, aIs, hGcard, hH, hHi, anh⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qc M]
  {e : ι → Qe M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem Step.aa1A
    {s t : Stage e S f r C} (step : Step s t)
    {K : SimplicialComplex ℝ V2} (hK : K.faces.Finite)
    (A : SimplicialComplex ℝ V2) (hA : A.space = Metric.sphere (0 : V2) 1)
    {n : ℕ} (order : Fin n → K.faces) (horder : Function.Bijective order)
    (aeP : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (zW : ∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces)
    (P : ℕ → SimplicialComplex ℝ V2)
    (hP : ∀ k, P k ≤ K ∧
      (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    (hsucc : ∀ i : Fin n, (P (i.val + 1)).space = (P i.val).space ∪
      convexHull ℝ ((order i).val : Set V2))
    (boundary : Fin n → Bool)
    (fq : ∀ i, boundary i = true ↔ (order i).val ∈ A.faces)
    (Q : Fin n → Qe t.Carrier V3)
    (B : Fin n → Qe s.Carrier V3)
    (J : Fin n → SimplicialComplex ℝ V3)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ jz V3)
    (hval : ∀ i z, Q i z = B i (step.projection (step.inclusion z)))
    (hmaps : ∀ i, MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source)
    (U : K.faces → Set t.Carrier) (hUQ : ∀ i, U (order i) ⊆ (Q i).source)
    {R wS : Set M} (states : ℕ → e2h t K U R wS)
    (motions : ∀ i : Fin n,
      bBs step K (P i.val) (P (i.val + 1)) (states i.val).map
        (Q i) (B i) (J i) U R wS (boundary i))
    (bW0 : ∀ i : Fin n,
      (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map)
    (aBd : ∀ i k, i ≤ k → k ≤ n →
      EqOn (states k).map (states i).map (P i).space)
    (hcell : ∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
      (convexHull ℝ (a.val : Set V2))) :
    {z : V2 × V2 | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧ z.1 ≠ z.2 ∧
      step.projection (step.inclusion ((states n).map z.1)) =
        step.projection (step.inclusion ((states n).map z.2)) ∧
      ∃ a ∈ K.faces, a.card ≤ 2 ∧
        (z.1 ∈ convexHull ℝ (a : Set V2) ∨ z.2 ∈ convexHull ℝ (a : Set V2))}.Finite := by
  let p : V2 → s.Carrier := (step.projection ∘ step.inclusion) ∘ (states n).map
  let ordered (i k : Fin n) : Set (V2 × V2) :=
    {z | k < i ∧ ((order i).val.card ≤ 2 ∨ (order k).val.card ≤ 2) ∧
      z.1 ∈ intrinsicInterior ℝ (convexHull ℝ ((order i).val : Set V2)) ∧
      z.1 ∉ (P i.val).space ∧
      z.2 ∈ convexHull ℝ ((order k).val : Set V2) ∧ p z.1 = p z.2}
  have hinj (l : ℕ) : InjOn (states l).map K.space := by
    intro x hx y hy hxy
    have heq : (⟨x, hx⟩ : K.space) = ⟨y, hy⟩ := (states l).embedding.injective hxy
    exact congrArg Subtype.val heq
  have hfinite (i k : Fin n) : (ordered i k).Finite := by
    by_cases hki : k < i
    · by_cases cQ : (order i).val.card ≤ 2 ∨ (order k).val.card ≤ 2
      · have dFk : (order k).val ∈ (P i.val).faces :=
          (hP i.val).2.symm.subset ⟨k, hki, rfl⟩
        let old : (P i.val).faces := ⟨(order k).val, dFk⟩
        have hmarked : boundary i = true →
            (order i).val ∈ A.faces ∧ old.val ∈ A.faces := by
          intro hb
          have hiA := (fq i).mp hb
          exact ⟨hiA, zW i k hki hiA⟩
        have hnext : EqOn (states n).map ((motions i).ambient 1 ∘ (states i.val).map)
            (P (i.val + 1)).space := by
          intro x hx
          exact (aBd (i.val + 1) n (by omega) le_rfl hx).trans
            (congrFun (bW0 i) x)
        have mPs := (motions i).mOT hK (hP i.val).1
          (order i).property (hsucc i) (states i.val).bnz (hinj i.val) (hinj n)
          (hQ i) (fun x hx => hUQ i ((states i.val).retained (order i) hx))
          (hval i) (hmaps i) (aBd i.val n i.isLt.le le_rfl) hnext
          A hA old hmarked (Or.inr cQ) (hcell (order k))
        apply mPs.subset
        intro z hz
        exact ⟨intrinsicInterior_subset hz.2.2.1,
          hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2⟩
      · exact finite_empty.subset (fun _ hz => False.elim (cQ hz.2.1))
    · exact finite_empty.subset (fun _ hz => False.elim (hki hz.1))
  have hunion : (⋃ i, ⋃ k, ordered i k ∪ Prod.swap '' ordered i k).Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun k =>
      (hfinite i k).union ((hfinite i k).image Prod.swap)
  apply hunion.subset
  intro z hz
  obtain ⟨i, k, x, y, hki, hswap, hx, hy, ajL, _, hpair⟩ :=
    SimplicialComplex.gTF hK order horder aeP P
      (fun l => (hP l).2) hcell hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1
  have cQ : (order i).val.card ≤ 2 ∨ (order k).val.card ≤ 2 := by
    obtain ⟨a, ha, cLP, hza⟩ := hz.2.2.2.2
    have hbound {l : Fin n} {w : V2}
        (hw : w ∈ intrinsicInterior ℝ (convexHull ℝ ((order l).val : Set V2)))
        (hwa : w ∈ convexHull ℝ (a : Set V2)) : (order l).val.card ≤ 2 :=
      (Finset.card_le_card
        (K.aIr (order l).property ha hw hwa)).trans cLP
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hza.elim (fun h => Or.inl (hbound hx h)) (fun h => Or.inr (hbound hy h))
    · exact hza.elim (fun h => Or.inr (hbound hy h)) (fun h => Or.inl (hbound hx h))
  have aj4 : (x, y) ∈ ordered i k :=
    ⟨hki, cQ, hx, ajL, intrinsicInterior_subset hy, hpair⟩
  refine mem_iUnion₂.mpr ⟨i, k, ?_⟩
  rcases hswap with ⟨hxz, hyz⟩ | ⟨hxz, hyz⟩
  · exact Or.inl ((show (x, y) = z from Prod.ext hxz hyz) ▸ aj4)
  · exact Or.inr ⟨(x, y), aj4, Prod.ext hyz hxz⟩
end Geometry.aaU
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
structure cV2 {E X : Type*}
    [Qb E] [Qd ℝ E] [Qc X]
    (wS : Set X) (f : E → X) (W : Set E) (a b : E) where
  chart : I01 ≃ₜ W
  bG9 : chart.f8
  cvM : (chart (0 : unitInterval) : E) = a
  ehP : (chart (1 : unitInterval) : E) = b
  initial : wS
  terminal : wS
  gUy : (initial : X) = f a
  gUz : (terminal : X) = f b
  path : Path initial terminal
  e2F : ∀ t : I01, (path t : X) = f (chart t)
  aa9n : range (fun t : I01 ↦ (path t : X)) = f '' W
theorem kiS
    {E X : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qc X]
    {S Q W : Set E} {a b : E} {wS : Set X} (f : E → X)
    (hf : Qp f S) (aZ8 : MapsTo f Q wS)
    (hW : c8 ℝ W {a, b}) (hab : a ≠ b)
    (hWS : W ⊆ S) (hWQ : W ⊆ Q) :
    Nonempty (cV2 wS f W a b) := by
  obtain ⟨p, hp, hp0, hp1⟩ := hW.aDH hab
  let x : wS := ⟨f a, aZ8 (hWQ (hW.1 (by simp)))⟩
  let y : wS := ⟨f b, aZ8 (hWQ (hW.1 (by simp)))⟩
  let r : Path x y :=
    { toFun := fun t ↦ ⟨f (p t), aZ8 (hWQ (p t).property)⟩
      continuous_toFun := (hf.comp_continuous
        (continuous_subtype_val.comp p.continuous) (fun t ↦ hWS (p t).property)).subtype_mk _
      source' := Subtype.ext (congrArg f hp0)
      target' := Subtype.ext (congrArg f hp1) }
  refine ⟨{
    chart := p, bG9 := hp, cvM := hp0, ehP := hp1
    initial := x, terminal := y, gUy := rfl, gUz := rfl
    path := r, e2F := fun _ ↦ rfl, aa9n := ?_ }⟩
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨p t, (p t).property, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := p.surjective ⟨w, hw⟩
    exact ⟨t, congrArg f (congrArg Subtype.val ht)⟩
theorem aa89
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {S Q : Set E} (hS : c8 P2 S Q) (c : Bool → P2 → E)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source S)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    {wS : Set X} (f : E → X) (hf : ContinuousOn f S) (aZ8 : MapsTo f Q wS) :
    ∃ (A M C L R : Set E) (s0 s1 : Bool) (u v : E),
      let a0 := c false (0, adl (!s0))
      let a1 := c false (1, adl (!s0))
      let l0 := c false (0, adl s0)
      let l1 := c false (1, adl s0)
      let r0 := c true (0, adl s1)
      let r1 := c true (1, adl s1)
      let c0 := c true (0, adl (!s1))
      let c1 := c true (1, adl (!s1))
      let WA := c false '' arm (adl (!s0))
      let WL := c false '' arm (adl s0)
      let WR := c true '' arm (adl s1)
      let WC := c true '' arm (adl (!s1))
      ∃ (_pA : cV2 wS f (A ∩ Q) a0 a1)
        (_pC : cV2 wS f (C ∩ Q) c1 c0)
        (_pL : cV2 wS f L l0 u)
        (_pR : cV2 wS f R v l1),
        c8 P2 A ((A ∩ Q) ∪ WA) ∧
        c8 P2 M (((M ∩ Q) ∪ WL) ∪ WR) ∧
        c8 P2 C ((C ∩ Q) ∪ WC) ∧
        Disjoint A M ∧ Disjoint M C ∧ Disjoint A C ∧
        ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S ∧
        (c false '' source) ∩ A = WA ∧ (c false '' source) ∩ M = WL ∧
        (c true '' source) ∩ M = WR ∧ (c true '' source) ∩ C = WC ∧
        Disjoint A (c true '' source) ∧ Disjoint C (c false '' source) ∧
        c8 ℝ (A ∩ Q) {a0, a1} ∧
        c8 ℝ (C ∩ Q) {c0, c1} ∧
        ((u = r0 ∧ v = r1) ∨ (u = r1 ∧ v = r0)) ∧ u ≠ v ∧
        c8 ℝ L {l0, u} ∧ c8 ℝ R {v, l1} ∧
        Disjoint L R ∧ L ∪ R = M ∩ Q ∧
        L ∩ WL = {l0} ∧ R ∩ WL = {l1} ∧ L ∩ WR = {u} ∧ R ∩ WR = {v} := by
  obtain ⟨A, M, C, L, R, s0, s1, u, v, hA, hM, hC, hAM, hMC, hAC, hcover,
    h0A, h0M, h1M, h1C, hA1, hC0, hAI, hCI, hpair, huv,
    hL, hR, hLR, dYW, hLW, hRW, hLZ, hRZ⟩ :=
    aa7b hS c apZ hci hcS hcQ hdisj
  have acH (s : Bool) : adl s ∈ Icc (-1 : ℝ) 1 := by
    cases s <;> norm_num [adl]
  have hpoint (i s : Bool) (t : I01) :
      c i ((t : ℝ), adl s) ∈ c i '' source :=
    ⟨((t : ℝ), adl s), ⟨t.property, acH s⟩, rfl⟩
  have hu : u ∈ c true '' source := by
    rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hpoint true s1 0
    · exact hpoint true s1 1
  have hv : v ∈ c true '' source := by
    rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hpoint true s1 1
    · exact hpoint true s1 0
  have efs : c false (0, adl s0) ≠ u := by
    intro heq
    exact Set.disjoint_left.mp hdisj (heq ▸ hpoint false s0 0) hu
  have hrne : v ≠ c false (1, adl s0) := by
    intro heq
    exact Set.disjoint_left.mp hdisj (hpoint false s0 1) (heq ▸ hv)
  obtain ⟨_, hane, _⟩ := c5l
    (c false) (apZ false) (hci false) (adl (!s0)) (acH (!s0))
  obtain ⟨_, hcne, _⟩ := c5l
    (c true) (apZ true) (hci true) (adl (!s1)) (acH (!s1))
  have hLQ : L ⊆ Q := (subset_union_left.trans dYW.subset).trans inter_subset_right
  have hRQ : R ⊆ Q := (subset_union_right.trans dYW.subset).trans inter_subset_right
  obtain ⟨pA⟩ := kiS f hf aZ8 hAI hane
    (inter_subset_right.trans hS.1) inter_subset_right
  have hCI' : c8 ℝ (C ∩ Q)
      {c true (1, adl (!s1)), c true (0, adl (!s1))} := by
    rwa [pair_comm]
  obtain ⟨pC⟩ := kiS f hf aZ8 hCI' hcne.symm
    (inter_subset_right.trans hS.1) inter_subset_right
  obtain ⟨pL⟩ := kiS f hf aZ8 hL efs (hLQ.trans hS.1) hLQ
  obtain ⟨pR⟩ := kiS f hf aZ8 hR hrne (hRQ.trans hS.1) hRQ
  exact ⟨A, M, C, L, R, s0, s1, u, v, pA, pC, pL, pR,
    hA, hM, hC, hAM, hMC, hAC, hcover, h0A, h0M, h1M, h1C, hA1, hC0,
    hAI, hCI, hpair, huv, hL, hR, hLR, dYW, hLW, hRW, hLZ, hRZ⟩
end PoincareMT.aY.dO.aef
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
theorem aa9w
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S Q A M C : Set E} (hS : c8 P2 S Q)
    (c : Bool → P2 → E)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hAM : Disjoint A M) (hAC : Disjoint A C)
    (hcover : ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S)
    (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1)
    (h0A : (c false '' source) ∩ A = c false '' arm u)
    (hA1 : Disjoint A (c true '' source))
    (hAI : c8 ℝ (A ∩ Q) {c false (0, u), c false (1, u)})
    (hab : c false (0, u) ≠ c false (1, u)) :
    let V := ((M ∩ Q) ∪ (C ∩ Q)) ∪ ((c false '' cMo) ∪ (c true '' cMo))
    c8 ℝ V {c false (0, u), c false (1, u)} ∧
      (A ∩ Q) ∪ V = Q ∧
      (A ∩ Q) ∩ V = {c false (0, u), c false (1, u)} := by
  let U := A ∩ Q
  let V := ((M ∩ Q) ∪ (C ∩ Q)) ∪ ((c false '' cMo) ∪ (c true '' cMo))
  have j6 (i : Bool) : (c i '' source) ∩ Q = c i '' cMo :=
    aa9J (c i) (hcQ i)
  have frT : U ∪ V = Q := by
    ext x
    constructor
    · rintro (hx | (hx | hx) | hx | hx)
      · exact hx.2
      · exact hx.2
      · exact hx.2
      · exact ((j6 false).symm.subset hx).2
      · exact ((j6 true).symm.subset hx).2
    · intro hx
      have hxS := hS.1 hx
      rw [← hcover] at hxS
      rcases hxS with ((hxA | hxM) | hxC) | hx0 | hx1
      · exact Or.inl ⟨hxA, hx⟩
      · exact Or.inr (Or.inl (Or.inl ⟨hxM, hx⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨hxC, hx⟩))
      · exact Or.inr (Or.inr (Or.inl ((j6 false).subset ⟨hx0, hx⟩)))
      · exact Or.inr (Or.inr (Or.inr ((j6 true).subset ⟨hx1, hx⟩)))
  have mTe : U ∩ V = {c false (0, u), c false (1, u)} := by
    have q4s := fu4 (c false) (hcQ false) u hu
    ext x
    constructor
    · rintro ⟨hxU, (hx | hx) | hx | hx⟩
      · exact (Set.disjoint_left.mp hAM hxU.1 hx.1).elim
      · exact (Set.disjoint_left.mp hAC hxU.1 hx.1).elim
      · exact q4s.subset ⟨h0A.subset ⟨((j6 false).symm.subset hx).1, hxU.1⟩,
          hxU.2⟩
      · exact (Set.disjoint_left.mp hA1 hxU.1 ((j6 true).symm.subset hx).1).elim
    · intro hx
      have hxU := hAI.1 hx
      have aa9K := (q4s.symm.subset hx).1
      exact ⟨hxU, Or.inr (Or.inl ((j6 false).subset
        ⟨(h0A.symm.subset aa9K).1, hxU.2⟩))⟩
  obtain ⟨W, hW, hUW, q4t⟩ :=
    hS.bG2 hAI inter_subset_right hab
  have hWV : W = V := by
    apply Subset.antisymm
    · intro x hxW
      have hxQ := hUW.subset (Or.inr hxW)
      rcases frT.symm.subset hxQ with hxU | hxV
      · exact (mTe.symm.subset (q4t.subset ⟨hxU, hxW⟩)).2
      · exact hxV
    · intro x hxV
      have hxQ := frT.subset (Or.inr hxV)
      rcases hUW.symm.subset hxQ with hxU | hxW
      · exact (q4t.symm.subset (mTe.subset ⟨hxU, hxV⟩)).2
      · exact hxW
  refine ⟨?_, frT, mTe⟩
  simpa only [hWV] using hW
end PoincareMT.aY.dO.aef
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
def bYX (sign : Bool) (s : unitInterval) : ℝ :=
  (1 - (s : ℝ)) * adl (!sign) + (s : ℝ) * adl sign
theorem fvt (sign : Bool) (s : unitInterval) :
    bYX sign s ∈ Icc (-1 : ℝ) 1 := by
  cases sign <;> simp only [bYX, adl, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, mul_one] <;>
    constructor <;> linarith [s.property.1, s.property.2]
@[simp] theorem afzs (sign : Bool) :
    bYX sign 0 = adl (!sign) := by
  simp [bYX]
@[simp] theorem afzt (sign : Bool) :
    bYX sign 1 = adl sign := by
  simp [bYX]
def bU4 {E : Type*} [Qc E]
    (c : P2 → E) (hc : Qp c source) (t : unitInterval) (sign : Bool) :
    Path (c (t, adl (!sign))) (c (t, adl sign)) where
  toFun s := c (t, bYX sign s)
  continuous_toFun := hc.comp_continuous (by
    dsimp [bYX]
    fun_prop) (fun s ↦ ⟨t.property, fvt sign s⟩)
  source' := by simp
  target' := by simp
theorem q4c {E : Type*} [Qc E]
    (c : P2 → E) (hc : Qp c source) (t : unitInterval) (sign : Bool)
    (s : unitInterval) :
    bU4 c hc t sign s = c (t, bYX sign s) := rfl
theorem q4d {E : Type*} [Qc E]
    (c : P2 → E) (hc : Qp c source) (t : unitInterval) (sign : Bool)
    (s : unitInterval) :
    bU4 c hc t sign s ∈ c '' dIZ t :=
  ⟨(t, bYX sign s),
    ⟨rfl, fvt sign s⟩, rfl⟩
theorem q4e {E : Type*} [Qc E]
    (c : P2 → E) (hc : Qp c source) (t : unitInterval) (sign : Bool)
    (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) (s : unitInterval) :
    bU4 c hc t sign s ∈ c '' cMo :=
  ⟨(t, bYX sign s),
    ⟨ht, fvt sign s⟩, rfl⟩
end PoincareMT.aY.dO.aef
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q3" => sphere (0 : V3) 1
theorem aa0U
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) {S : Set E}
    (b : Q3 ≃ₜ S) (hb : b.f8) {p : E} (hp : p ∈ S) :
    ∃ H : Qe E ((ℝ × ℝ) × ℝ),
      p ∈ H.source ∧ H p = 0 ∧
      k7 H H.source ∧ k7 H.symm H.target ∧
      ∀ x ∈ H.source, x ∈ S ↔ (H x).2 = 0 := by
  classical
  let C := closedBall (0 : V3) 1
  let e : S ≃ₜ frontier C := b.symm.trans
    (Homeomorph.setCongr (frontier_closedBall (0 : V3) one_ne_zero).symm)
  obtain ⟨f, ⟨K, hK, hKS, hf⟩, hfb⟩ := hb.symm
  have he : e.f8 := ⟨f, ⟨K, hK, hKS, hf⟩, hfb⟩
  have hlocal (x : K.space) : ∃ d q : Set E,
      c8 (ℝ × ℝ) d q ∧ d ⊆ K.space ∧ (x : E) ∈ d \ q ∧
        IsOpen ((Subtype.val : K.space → E) ⁻¹' (d \ q)) := by
    obtain ⟨d, q, hd, hdS, hx, hopen⟩ :=
      he.iMW (isCompact_closedBall _ _)
        (convex_closedBall _ _)
        ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
        (V := ℝ × ℝ) (by simp) ⟨x, hKS.subset x.property⟩
    exact ⟨d, q, hd, hdS.trans hKS.symm.subset, hx,
      hopen.preimage (Homeomorph.setCongr hKS).continuous⟩
  obtain ⟨H, hpH, hHp, _, hH, hHi, adH⟩ :=
    afP.q0p hdim K hK hlocal (hKS.symm ▸ hp)
  exact ⟨H, hpH, hHp, hH, hHi, fun x hx => by simpa only [hKS] using adH x hx⟩
theorem q0m {S : Set V3}
    (b : Q3 ≃ₜ S) (hb : b.f8) : Nonempty (bh0 S) := by
  let q : ((ℝ × ℝ) × ℝ) ≃L[ℝ] V3 :=
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ)).trans
        ((ContinuousLinearEquiv.prodComm ℝ V2 ℝ).trans
          (Fin.consEquivL ℝ (fun _ : Fin 3 => ℝ)))
  refine ⟨⟨b, ?_⟩⟩
  intro p hp
  obtain ⟨H, hpH, _, _, _, adH⟩ := aa0U (by simp) b hb hp
  let B := H.transHomeomorph q.toHomeomorph
  refine ⟨B, hpH, ?_⟩
  intro x hx
  exact adH x hx
end PoincareMT.aY.dO
namespace PoincareMT.aY.bh0
local notation "V3" => (Fin 3 → ℝ)
noncomputable def image {S : Set V3} (s : bh0 S)
    (c : Qe V3 V3) (hsource : S ⊆ c.source) :
    bh0 (c '' S) where
  parametrization := s.parametrization.trans (c.homeomorphOfImageSubsetSource hsource rfl)
  flatten := by
    rintro p ⟨z, hz, rfl⟩
    obtain ⟨B, hzB, adH⟩ := s.flatten z hz
    let D := c.symm.trans B
    refine ⟨D, ⟨c.mapsTo (hsource hz), ?_⟩, ?_⟩
    · change c.symm (c z) ∈ B.source
      rwa [c.left_inv (hsource hz)]
    · intro x hx
      have hmem : x ∈ c '' S ↔ c.symm x ∈ S := by
        constructor
        · rintro ⟨y, hy, rfl⟩
          rwa [c.left_inv (hsource hy)]
        · intro hy
          exact ⟨c.symm x, hy, c.right_inv hx.1⟩
      exact hmem.trans (adH (c.symm x) hx.2)
theorem q0n
    {E : Type*} [Qb E] [Qd ℝ E]
    {S : Set V3} (s : bh0 S)
    (h : Qe E V3) (a : E ≃L[ℝ] V3) (htarget : S ⊆ h.target) :
    Nonempty (bh0 (a '' (h.symm '' S))) := by
  let c := h.symm.transHomeomorph a.toHomeomorph
  have hsource : S ⊆ c.source := htarget
  have himage : c '' S = a '' (h.symm '' S) := (image_image a h.symm S).symm
  exact ⟨himage ▸ s.image c hsource⟩
end PoincareMT.aY.bh0
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem aaUu
    {E ι : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] (hcard : Nat.card ι = 2)
    {B S U : Set E} (hB : c8 (Fin 3 → ℝ) B S)
    (A a : ι → Set E) (hA : ∀ i, c8 (ℝ × ℝ) (A i) (a i))
    (hdis : Pairwise fun i j => Disjoint (A i) (A j)) (hU : IsClosed U)
    (kS : ∀ i, U ∩ A i = a i) (hcover : U ∪ (⋃ i, A i) = S) :
    IsConnected U := by
  classical
  let := Fintype.ofFinite ι
  let e : Bool ≃ ι := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_bool,Nat.card_eq_fintype_card] using hcard.symm)
  have asK : (U ∪ A (e false)) ∪ A (e true) = S := by
    rw [←hcover,union_assoc]
    congr 1
    ext x
    constructor
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨e false,hx⟩
      · exact mem_iUnion.mpr ⟨e true,hx⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨b,rfl⟩ := e.surjective i
      cases b
      · exact Or.inl hi
      · exact Or.inr hi
  exact aaUs hB (A ∘ e) (a ∘ e) (fun b => hA (e b))
    (hdis (e.injective.ne (by decide))) hU (fun b => kS (e b)) asK
end PoincareMT.aY.aeQ
end
