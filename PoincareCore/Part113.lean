/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Path
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Order.WellFoundedSet
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.Order.Compact
import PoincareCore.Part108
import PoincareCore.Part109
import PoincareCore.Part110
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => NormedSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => DecidableEq
local notation:max "Qg" => Continuous
local notation:max "Qh" => ContDiff
local notation:max "Qi" => HasCompactSupport
local notation:max "Qj" => HasDerivAt
local notation:max "Qk" => Diffeomorph
local notation:max "Ql" => EuclideanSpace
local notation:max "Qm" => StrictMono
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Rounding
variable {E : Type*} [Qa E] [Qb Real E]
  [FiniteDimensional Real E]
theorem mp4
    (b : E → Real) (hb : Qh Real ∞ b) (hbc : Qi b)
    {O : Set (E × Real)} (hO : IsOpen O)
    (htrace : ∀ x ∈ tsupport b, ∀ t ∈ Icc (0 : Real) 1, (x, t * b x) ∈ O) :
    ∃ K : Set (E × Real), Qe K ∧ K ⊆ O ∧
      ∃ F : Qk 𝓘(Real, E × Real) 𝓘(Real, E × Real)
          (E × Real) (E × Real) ∞,
        (∀ p, (F p).1 = p.1) ∧
        (∀ p ∉ K, F p = p) ∧
        (∀ x, F (x, 0) = (x, b x)) ∧
        F '' {p : E × Real | p.2 ≤ 0} = {p | p.2 ≤ b p.1} := by
  let T : Set (E × Real) :=
    (fun p : E × Real => (p.1, p.2 * b p.1)) '' (tsupport b ×ˢ Icc 0 1)
  have hT : Qe T := (hbc.prod isCompact_Icc).image
    (continuous_fst.prodMk (continuous_snd.mul (hb.continuous.comp continuous_fst)))
  have hTO : T ⊆ O := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact htrace x hx t ht
  obtain ⟨K, hK, hTK, hKO⟩ := exists_compact_between hT hO hTO
  obtain ⟨oF, alb, c7N, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(Real, E × Real)
      hT.isClosed hTK (n := ⊤)
  let V : E × Real → E × Real := fun p => (0, oF p * b p.1)
  have hV : Qh Real ∞ V :=
    contDiff_const.prodMk (oF.contMDiff.contDiff.mul (hb.comp contDiff_fst))
  have bWj (p : E × Real) (hp : p ∉ K) : V p = 0 := by
    simp [V, c7N p hp]
  have iHi (x : E) (t : Real) (ht : t ∈ Icc (0 : Real) 1) :
      V (x, t * b x) = (0, b x) := by
    by_cases hx : x ∈ tsupport b
    · have hmem : (x, t * b x) ∈ T := ⟨(x, t), ⟨hx, ht⟩, rfl⟩
      simp only [V, alb.self_of_nhdsSet _ hmem, one_mul]
    · simp [V, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨dQ, hi, hs, ho, hfix⟩ :=
    dr6
      (fun p : Real × (E × Real) => V p.2) (hV.comp contDiff_snd) hK
      (fun _ p hp => bWj p hp)
  have fO (s t : Real) (p : E × Real) : (dQ s t p).1 = p.1 := by
    have hd (r : Real) : Qj (fun r => (dQ s r p).1) 0 r := by
      exact (ContinuousLinearMap.fst Real E Real).hasFDerivAt.comp_hasDerivAt r
        (ho s p r)
    have he := is_const_of_deriv_eq_zero
      (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t s
    simpa only [hi] using he
  have hVc : Qi V := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra hn
    exact hp (bWj p hn)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hVc hV (by simp)
  have r7 (x : E) : dQ 0 1 (x, 0) = (x, b x) := by
    have hd (t : Real) : Qj (fun r : Real => (x, r * b x)) (0, b x) t := by
      simpa using (hasDerivAt_const t x).prodMk ((hasDerivAt_id t).mul_const (b x))
    have he := ODE_solution_unique (v := fun _ => V) (fun _ => hL)
      (f := fun t => dQ 0 t (x, 0)) (g := fun t : Real => (x, t * b x))
      ((hs 0).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun t _ => (ho 0 (x, 0) t).hasDerivWithinAt)
      (continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn
      (fun t ht => by
        rw [iHi x t ⟨ht.1, ht.2.le⟩]
        exact (hd t).hasDerivWithinAt)
      (by simp only [hi, zero_mul])
    simpa only [one_mul] using he (show (1 : Real) ∈ Icc 0 1 by simp)
  exact ⟨K, hK, hKO, dQ 0 1, fO 0 1, hfix 0 1, r7,
    zHP (dQ 0 1).toHomeomorph
      (fO 0 1) hK (hfix 0 1) b r7⟩
end Poincare.Manifold.kG.Rounding
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
variable {E : Type*} [Qa E] [Qb Real E]
  [FiniteDimensional Real E]
theorem zGk
    {r R c : Real} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ F : Real -> Qk 𝓘(Real, E) 𝓘(Real, E) E E ∞,
      (∀ x, F 0 x = x) ∧
      Qh Real ∞ (fun p : Real × E => F p.1 p.2) ∧
      (∀ t x, x ∉ closedBall (0 : E) R -> F t x = x) ∧
      ∀ t ∈ Icc (0 : Real) 1, ∀ x ∈ closedBall (0 : E) r,
        F t x = Real.exp (t * Real.log c) • x := by
  let oF : ContDiffBump (0 : E) := ⟨r, R, hr, hrR⟩
  let V : E -> E := fun x => (Real.log c * oF x) • x
  have hV : Qh Real ∞ V := (contDiff_const.mul oF.contDiff).smul contDiff_id
  have hzero (x : E) (hx : x ∉ closedBall (0 : E) R) : V x = 0 := by
    have he : oF x = 0 := oF.zero_of_le_dist (le_of_lt (not_le.mp hx))
    simp [V, he]
  have hK : Qe (closedBall (0 : E) R) := isCompact_closedBall 0 R
  obtain ⟨dQ, hi, hs, ho, hfix⟩ :=
    dr6
      (fun p : Real × E => V p.2) (hV.comp contDiff_snd) hK (fun _ => hzero)
  have hVc : Qi V := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (hzero x hn)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hVc hV (by simp)
  refine ⟨dQ 0, hi 0, hs 0, hfix 0, ?_⟩
  intro t ht x hx
  let g : Real -> E := fun t => Real.exp (t * Real.log c) • x
  have zGl (t : Real) (ht : t ∈ Icc (0 : Real) 1) : g t ∈ closedBall (0 : E) r := by
    have hlog : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
    have he : Real.exp (t * Real.log c) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ht.1 hlog)
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    calc
      ‖g t‖ = Real.exp (t * Real.log c) * ‖x‖ := by
        simp [g, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
      _ ≤ r := by simpa using hx
  have cCG (t : Real) : Qj g
      ((Real.exp (t * Real.log c) * Real.log c) • x) t := by
    simpa only [g, id_eq, one_mul] using
      (((hasDerivAt_id t).mul_const (Real.log c)).exp).smul_const x
  have heq := ODE_solution_unique (v := fun _ => V) (fun _ => hL)
    (f := fun t => dQ 0 t x) (g := g)
    ((hs 0).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t _ => (ho 0 x t).hasDerivWithinAt)
    ((continuous_id.mul continuous_const).rexp.smul continuous_const).continuousOn
    (fun t ht => by
      have alb : oF (g t) = 1 := oF.one_of_mem_closedBall
        (zGl t (Ico_subset_Icc_self ht))
      have abx : V (g t) = (Real.exp (t * Real.log c) * Real.log c) • x := by
        simp only [V, alb, g, smul_smul, mul_comm, one_mul]
      rw [abx]
      exact (cCG t).hasDerivWithinAt)
    (by simp [hi, g])
  exact heq ht
end Poincare.Manifold.kG
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
variable {E : Type*} [Qa E] [Qb Real E]
  [FiniteDimensional Real E]
theorem gOq
    {a b : Real} {K : Set E} (hK : Qe K)
    (G : Real × E -> E) (hG : Qh Real ∞ G)
    (e : Qc (Real × E) (Real × E))
    (he : Icc a b ×ˢ K ⊆ e.source)
    (hei : ContMDiffOn 𝓘(Real, Real × E) 𝓘(Real, Real × E) ∞ e.symm e.target)
    (hagree : ∀ t ∈ Icc a b, ∀ x ∈ K, e (t, x) = (t, G (t, x))) :
    ∃ W : Real × E -> E, Qh Real ∞ W ∧ Qi W ∧
      ∀ t ∈ Icc a b, ∀ x ∈ K,
        W (t, G (t, x)) = fderiv Real G (t, x) (1, 0) := by
  let S := (fun p : Real × E => (p.1, G p)) '' (Icc a b ×ˢ K)
  have hS : Qe S := (isCompact_Icc.prod hK).image
    (continuous_fst.prodMk hG.continuous)
  have dNr : S ⊆ e.target := by
    rintro p ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    change (t, G (t, x)) ∈ e.target
    rw [← hagree t ht x hx]
    exact e.map_source (he ⟨ht, hx⟩)
  let V : Real × E -> E := fun p => fderiv Real G p (1, 0)
  have hV : ContDiff Real ∞ V := (hG.fderiv_right (by simp)).clm_apply contDiff_const
  have hu : ContDiffOn Real ∞ (V ∘ e.symm) e.target := by
    intro p hp
    exact ((hV.contMDiff (e.symm p)).comp p
      ((hei p hp).contMDiffAt (e.open_target.mem_nhds hp))).contDiffAt.contDiffWithinAt
  obtain ⟨H, _, hH, _, hSH, _, heq⟩ :=
    Poincare.Analysis.do3 hS e.open_target dNr
      (V ∘ e.symm) hu
  obtain ⟨r, hr, hSr⟩ := hS.isBounded.subset_ball_lt 0 (0 : Real × E)
  let oF : ContDiffBump (0 : Real × E) := ⟨r, r + 1, hr, lt_add_one r⟩
  refine ⟨fun p => oF p • H p, oF.contDiff.smul hH,
    oF.hasCompactSupport.smul_right, ?_⟩
  intro t ht x hx
  change oF (t, G (t, x)) • H (t, G (t, x)) = fderiv Real G (t, x) (1, 0)
  have hp : (t, G (t, x)) ∈ S := ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  rw [oF.one_of_mem_closedBall (ball_subset_closedBall (hSr hp)), one_smul,
    heq (hSH hp)]
  change V (e.symm (t, G (t, x))) = V (t, x)
  rw [← hagree t ht x hx, e.left_inv (he ⟨ht, hx⟩)]
theorem j5A
    {a b : Real} {K : Set E} (hK : Qe K)
    (G : Real × E -> E) (hG : Qh Real ∞ G)
    (e : Qc (Real × E) (Real × E))
    (he : Icc a b ×ˢ K ⊆ e.source)
    (hei : ContMDiffOn 𝓘(Real, Real × E) 𝓘(Real, Real × E) ∞ e.symm e.target)
    (hagree : ∀ t ∈ Icc a b, ∀ x ∈ K, e (t, x) = (t, G (t, x))) :
    ∃ dQ : Real -> Qk 𝓘(Real, E) 𝓘(Real, E) E E ∞,
      (∀ x, dQ a x = x) ∧
      Qh Real ∞ (fun p : Real × E => dQ p.1 p.2) ∧
      (∃ S : Set E, Qe S ∧ ∀ t x, x ∉ S -> dQ t x = x) ∧
      ∀ t ∈ Icc a b, ∀ x ∈ K, dQ t (G (a, x)) = G (t, x) := by
  obtain ⟨W, hW, hWc, cIi⟩ :=
    gOq hK G hG e he hei hagree
  have hzero : ∀ t x, x ∉ Prod.snd '' tsupport W -> W (t, x) = 0 := by
    intro t x hx
    apply image_eq_zero_of_notMem_tsupport
    exact fun hp => hx ⟨(t, x), hp, rfl⟩
  obtain ⟨dQ, hi, hs, ho, hfix⟩ := dr6
    W hW (hWc.isCompact.image continuous_snd) hzero
  refine ⟨dQ a, hi a, hs a,
    ⟨Prod.snd '' tsupport W, hWc.isCompact.image continuous_snd, hfix a⟩, ?_⟩
  intro t ht x hx
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hWc hW (by simp)
  have zO (s : Real) : LipschitzWith L (fun y => W (s, y)) := by
    convert! hL.comp (LipschitzWith.prodMk_left s) using 1
    simp
  have abf (s : Real) : Qj (fun r => G (r, x))
      (fderiv Real G (s, x) (1, 0)) s := by
    exact (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have heq := ODE_solution_unique zO
    (HasDerivAt.continuousOn (fun s _ => ho a (G (a, x)) s))
    (fun s _ => (ho a (G (a, x)) s).hasDerivWithinAt)
    (hG.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun s hs => by
      change HasDerivWithinAt (fun r => G (r, x)) (W (s, G (s, x))) (Ici s) s
      rw [cIi s (Ico_subset_Icc_self hs) x hx]
      exact (abf s).hasDerivWithinAt)
    (hi a (G (a, x)))
  exact heq ht
end Poincare.Manifold.kG
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
theorem zGv
    {E : Type*} [Qa E] [Qb Real E]
    [FiniteDimensional Real E]
    (a h : E → Real) (ha : Qh Real ∞ a) (hh : Qh Real ∞ h)
    {K : Set E} (hK : Qe K) {U : Set (E × Real)} (hU : IsOpen U)
    (htrace : ∀ t ∈ Icc (0 : Real) 1, ∀ x ∈ K, (x, a x + t * h x) ∈ U) :
    ∃ S : Set (E × Real), Qe S ∧ S ⊆ U ∧
      ∃ F : Qk 𝓘(Real, E × Real) 𝓘(Real, E × Real)
          (E × Real) (E × Real) ∞,
        (∀ y ∉ S, F y = y) ∧
        (∀ y, (F y).1 = y.1) ∧
        (∀ x z, h x = 0 → F (x, z) = (x, z)) ∧
        ∀ x ∈ K, F (x, a x) = (x, a x + h x) := by
  let q : Real × E → E × Real := fun z => (z.2, a z.2 + z.1 * h z.2)
  have hq : Qg q := continuous_snd.prodMk
    ((ha.continuous.comp continuous_snd).add
      (continuous_fst.mul (hh.continuous.comp continuous_snd)))
  let T := q '' (Icc (0 : Real) 1 ×ˢ K)
  have hT : Qe T := (isCompact_Icc.prod hK).image hq
  have hTU : T ⊆ U := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact htrace t ht x hx
  obtain ⟨χ, hχ, hχc, hχU, hχT⟩ :=
    Poincare.acI.Interior.iIu hT hU hTU
  let V : E × Real → E × Real := fun y => χ y • (0, h y.1)
  have hV : Qh Real ∞ V := hχ.smul
    (contDiff_const.prodMk (hh.comp contDiff_fst))
  have hVc : Qi V := hχc.smul_right
  obtain ⟨dQ, hi, hs, ho, hfix⟩ :=
    dr6
      (fun z : Real × (E × Real) => V z.2) (hV.comp contDiff_snd)
      hχc.isCompact (fun _ y hy => by
        change χ y • (0, h y.1) = 0
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul])
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hVc hV (by simp)
  have fO (y : E × Real) : (dQ 0 1 y).1 = y.1 := by
    have hd (t : Real) : Qj (fun t => (dQ 0 t y).1) 0 t := by
      have hd := (ContinuousLinearMap.fst Real E Real).hasFDerivAt.comp_hasDerivAt t (ho 0 y t)
      change Qj (fun t => (dQ 0 t y).1) (χ (dQ 0 t y) • (0 : E)) t at hd
      simpa only [smul_zero] using hd
    have he := is_const_of_deriv_eq_zero
      (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
    simpa only [hi] using he
  have aX7 (y : E × Real) (hy : h y.1 = 0) : dQ 0 1 y = y := by
    have hVy : V y = 0 := by simp [V, hy]
    have heq := ODE_solution_unique (a := 0) (b := 1) (v := fun _ => V) (fun _ => hL)
      (f := fun t => dQ 0 t y) (g := fun _ => y)
      ((hs 0).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun t _ => (ho 0 y t).hasDerivWithinAt)
      continuous_const.continuousOn
      (fun t _ => by rw [hVy]; exact (hasDerivAt_const t y).hasDerivWithinAt)
      (hi 0 y)
    exact heq (by simp)
  refine ⟨tsupport χ, hχc.isCompact, hχU, dQ 0 1, hfix 0 1, fO,
    fun x z hx => aX7 (x, z) hx, ?_⟩
  intro x hx
  have abx (t : Real) (ht : t ∈ Icc (0 : Real) 1) : V (q (t, x)) = (0, h x) := by
    have hmem : q (t, x) ∈ T := mem_image_of_mem q ⟨ht, hx⟩
    change χ (q (t, x)) • (0, h x) = (0, h x)
    rw [(hχT _ hmem).eq_of_nhds, one_smul]
  have hder (t : Real) : Qj (fun t => q (t, x)) (0, h x) t := by
    simpa [q] using (hasDerivAt_const t x).prodMk
      ((hasDerivAt_const t (a x)).add ((hasDerivAt_id t).mul_const (h x)))
  have heq := ODE_solution_unique (v := fun _ => V) (fun _ => hL)
    (f := fun t => dQ 0 t (x, a x)) (g := fun t => q (t, x))
    ((hs 0).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t _ => (ho 0 (x, a x) t).hasDerivWithinAt)
    (hq.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t ht => by rw [abx t (Ico_subset_Icc_self ht)]; exact (hder t).hasDerivWithinAt)
    (by simp [hi, q])
  simpa [q] using heq (show (1 : Real) ∈ Icc 0 1 by simp)
theorem zGw
    {E : Type*} [Qa E] [Qb Real E]
    [FiniteDimensional Real E]
    (a : E → Real) {V : Set E} (hV : IsOpen V) (ha : ContDiffOn Real ∞ a V)
    {K : Set E} (hK : Qe K) (hKV : K ⊆ V)
    {U : Set (E × Real)} (hU : IsOpen U)
    (htrace : ∀ t ∈ Icc (0 : Real) 1, ∀ x ∈ K, (x, (1 - t) * a x) ∈ U) :
    ∃ S : Set (E × Real), Qe S ∧ S ⊆ U ∧
      ∃ F : Qk 𝓘(Real, E × Real) 𝓘(Real, E × Real)
          (E × Real) (E × Real) ∞,
        (∀ y ∉ S, F y = y) ∧
        (∀ y, (F y).1 = y.1) ∧
        (∀ x z, a x = 0 → F (x, z) = (x, z)) ∧
        ∀ x ∈ K, F (x, a x) = (x, 0) := by
  obtain ⟨χ, hχ, _, hχV, hχK⟩ :=
    Poincare.acI.Interior.iIu hK hV hKV
  let b : E → Real := fun x => χ x • a x
  have hb : Qh Real ∞ b :=
    Poincare.acI.Interior.msP hV ha hχ hχV
  have hbK (x : E) (hx : x ∈ K) : b x = a x := by
    simp [b, (hχK x hx).eq_of_nhds]
  obtain ⟨S, hS, hSU, F, hfix, fO, hzero, hmap⟩ :=
    zGv b (fun x => -b x) hb hb.neg hK hU
      (fun t ht x hx => by
        rw [hbK x hx]
        convert htrace t ht x hx using 1
        congr 1
        ring)
  refine ⟨S, hS, hSU, F, hfix, fO, ?_, ?_⟩
  · intro x z hx
    exact hzero x z (by simp [b, hx])
  · intro x hx
    simpa only [hbK x hx, add_neg_cancel] using hmap x hx
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Ql Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem zGn
    (a : S2 -> Real) (ha : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ a) :
    ∃ dQ : Real -> Qk (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ x, dQ 0 x = x) ∧
      Qh Real ∞ (fun z : Real × E3 => dQ z.1 z.2) ∧
      (∃ K : Set E3, Qe K ∧ ∀ t x, x ∉ K -> dQ t x = x) ∧
      ∀ t ∈ Icc (0 : Real) 1, ∀ p : S2,
        dQ t p = Real.exp (t * a p) • (p : E3) := by
  let U : TopologicalSpace.Opens E3 := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let radial : U -> S2 := fun x =>
    ⟨‖x.val‖⁻¹ • x.val, by simp [norm_smul, norm_ne_zero_iff.mpr x.property]⟩
  have hn : ContMDiff (𝓡 3) 𝓘(Real, Real) ∞ (fun x : U => ‖x.val‖) := by
    intro x
    exact (contDiffAt_norm Real x.property).contMDiffAt.comp x (contMDiff_subtype_val x)
  have hr : ContMDiff (𝓡 3) (𝓡 2) ∞ radial :=
    ((hn.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul
      contMDiff_subtype_val).codRestrict_sphere _
  let V : E3 -> E3 := fun x => if hx : x = 0 then 0 else a (radial ⟨x, hx⟩) • x
  have hV : ContDiffOn Real ∞ V U := by
    intro x hx
    have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : U => V y.val) := by
      convert (ha.comp hr).smul contMDiff_subtype_val using 1
      funext y
      exact dif_neg y.property
    exact (contMDiffAt_subtype_iff.mp (hs ⟨x, hx⟩)).contDiffAt.contDiffWithinAt
  let g : Real × S2 -> E3 := fun z => Real.exp (z.1 * a z.2) • (z.2 : E3)
  have hg : Qg g :=
    (continuous_fst.mul (ha.continuous.comp continuous_snd)).rexp.smul
      (continuous_subtype_val.comp continuous_snd)
  let K := g '' (Icc (0 : Real) 1 ×ˢ (univ : Set S2))
  have hK : Qe K := (isCompact_Icc.prod isCompact_univ).image hg
  have hgne (t : Real) (p : S2) : g (t, p) ≠ 0 :=
    smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere p)
  have hKU : K ⊆ U := by
    rintro x ⟨⟨t, p⟩, _, rfl⟩
    exact hgne t p
  obtain ⟨W, hW, hWc, aTi⟩ :=
    Poincare.Analysis.zGo hK U.isOpen hKU V hV
  obtain ⟨dQ, hi, hs, ho, hfix⟩ :=
    dr6
      (fun z : Real × E3 => W z.2) (hW.comp contDiff_snd) hWc.isCompact
      (fun _ _ hx => image_eq_zero_of_notMem_tsupport hx)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hWc hW (by simp)
  refine ⟨dQ 0, hi 0, hs 0, ⟨tsupport W, hWc.isCompact, hfix 0⟩, ?_⟩
  intro t ht p
  have ads (s : Real) : radial ⟨g (s, p), hgne s p⟩ = p := by
    apply Subtype.ext
    change ‖Real.exp (s * a p) • (p : E3)‖⁻¹ •
      (Real.exp (s * a p) • (p : E3)) = (p : E3)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      norm_eq_of_mem_sphere p, mul_one, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
  have abx (s : Real) (hs : s ∈ Icc (0 : Real) 1) :
      W (g (s, p)) = (Real.exp (s * a p) * a p) • (p : E3) := by
    rw [aTi ⟨(s, p), ⟨hs, mem_univ _⟩, rfl⟩]
    change (if hx : g (s, p) = 0 then 0 else a (radial ⟨g (s, p), hx⟩) • g (s, p)) = _
    rw [dif_neg (hgne s p), ads]
    simp only [g, smul_smul, mul_comm]
  have hder (s : Real) : Qj (fun s => g (s, p))
      ((Real.exp (s * a p) * a p) • (p : E3)) s := by
    simpa only [g, id_eq, one_mul] using
      (((hasDerivAt_id s).mul_const (a p)).exp).smul_const (p : E3)
  have heq := ODE_solution_unique (v := fun _ => W) (fun _ => hL)
    (f := fun s => dQ 0 s p) (g := fun s => g (s, p))
    ((hs 0).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun s _ => (ho 0 p s).hasDerivWithinAt)
    (hg.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun s hs => by rw [abx s (Ico_subset_Icc_self hs)]; exact (hder s).hasDerivWithinAt)
    (by simp [hi, g])
  exact heq ht
theorem qs7
    (r : sphere (0 : Ql Real (Fin 3)) 1 -> Real)
    (hr : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ r)
    (hpos : ∀ p, 0 < r p) :
    ∃ F : Qk (𝓡 3) (𝓡 3)
        (Ql Real (Fin 3)) (Ql Real (Fin 3)) ∞,
      (∃ K : Set (Ql Real (Fin 3)), Qe K ∧
        ∀ x ∉ K, F x = x) ∧
      ∀ p : sphere (0 : Ql Real (Fin 3)) 1,
        F p = r p • (p : Ql Real (Fin 3)) := by
  have hlog : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ (fun p => Real.log (r p)) := by
    intro p
    exact (Real.contDiffAt_log.mpr (hpos p).ne').contMDiffAt.comp p (hr p)
  obtain ⟨dQ, _, _, ⟨K, hK, hfix⟩, aR1⟩ :=
    zGn (fun p => Real.log (r p)) hlog
  refine ⟨dQ 1, ⟨K, hK, hfix 1⟩, fun p => ?_⟩
  simpa [Real.exp_log (hpos p)] using aR1 1 (by simp) p
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
theorem zG6
    {E : Type*} [Qa E] [Qb Real E]
    [FiniteDimensional Real E]
    (F : Real → Qk 𝓘(Real, E) 𝓘(Real, E) E E ∞)
    (hF : Qh Real ∞ (fun z : Real × E => F z.1 z.2))
    (hFi : Qh Real ∞ (fun z : Real × E => (F z.1).symm z.2))
    {K P U : Set E} (hK : Qe K) (hU : IsOpen U)
    (htrace : ∀ t ∈ Icc (0 : Real) 1, ∀ x ∈ K, F t x ∈ U)
    (oC : EqOn (F 0) id K)
    (aX7 : ∀ t, EqOn (F t) id P)
    (l : E →L[Real] Real) (oW : ∀ t x, l (F t x) = l x) :
    ∃ S : Set E, Qe S ∧ S ⊆ U ∧
      ∃ G : Qk 𝓘(Real, E) 𝓘(Real, E) E E ∞,
        (∀ x ∉ S, G x = x) ∧ EqOn G id P ∧
        (∀ x, l (G x) = l x) ∧ EqOn G (F 1) K := by
  let f : Real × E → E := fun z => F z.1 z.2
  let W : Real × E → E := fun z =>
    fderiv Real f (z.1, (F z.1).symm z.2) (1, 0)
  have hW : Qh Real ∞ W :=
    ((hF.fderiv_right (by simp)).clm_apply contDiff_const).comp
      (contDiff_fst.prodMk hFi)
  have abf (t : Real) (x : E) : Qj (fun s => F s x)
      (fderiv Real f (t, x) (1, 0)) t := by
    have hf : Qh Real ∞ f := hF
    exact (hf.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have aRb (t : Real) (x : E) (hx : x ∈ P) : W (t, x) = 0 := by
    have hinv : (F t).symm x = x := by
      apply (F t).injective
      change F t ((F t).symm x) = F t x
      rw [(F t).apply_symm_apply, aX7 t hx]
      rfl
    change fderiv Real f (t, (F t).symm x) (1, 0) = 0
    rw [hinv]
    have hc : (fun s => F s x) = fun _ : Real => x :=
      funext fun s => aX7 s hx
    have hd := abf t x
    rw [hc] at hd
    exact hd.unique (hasDerivAt_const t x)
  have zG7 (t : Real) (x : E) : l (W (t, x)) = 0 := by
    have hd := l.hasFDerivAt.comp_hasDerivAt t (abf t ((F t).symm x))
    have hc : (fun s => l (F s ((F t).symm x))) =
        fun _ : Real => l ((F t).symm x) := funext fun s => oW s _
    simp only [Function.comp_def] at hd
    rw [hc] at hd
    exact hd.unique (hasDerivAt_const t _)
  let T : Set (Real × E) :=
    (fun z : Real × E => (z.1, F z.1 z.2)) '' (Icc (0 : Real) 1 ×ˢ K)
  have hT : Qe T :=
    (isCompact_Icc.prod hK).image (continuous_fst.prodMk hF.continuous)
  have hTU : T ⊆ (univ : Set Real) ×ˢ U := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact ⟨mem_univ _, htrace t ht x hx⟩
  obtain ⟨χ, hχ, hχc, hχU, hχT⟩ :=
    Poincare.acI.Interior.iIu hT
      (isOpen_univ.prod hU) hTU
  let V : Real × E → E := fun z => χ z • W z
  have hV : Qh Real ∞ V := hχ.smul hW
  have hVc : Qi V := hχc.smul_right
  let S : Set E := Prod.snd '' tsupport χ
  have hS : Qe S := hχc.isCompact.image continuous_snd
  have hSU : S ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hχU hz).2
  have hzero (t : Real) (x : E) (hx : x ∉ S) : V (t, x) = 0 := by
    have hn : (t, x) ∉ tsupport χ := fun hz => hx ⟨(t, x), hz, rfl⟩
    simp only [V, image_eq_zero_of_notMem_tsupport hn, zero_smul]
  obtain ⟨Φ, hi, hs, ho, hfix⟩ :=
    dr6 V hV hS hzero
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hVc hV (by simp)
  have zO (t : Real) : LipschitzWith L (fun x => V (t, x)) := by
    convert! hL.comp (LipschitzWith.prodMk_left t) using 1
    simp
  refine ⟨S, hS, hSU, Φ 0 1, hfix 0 1, ?_, ?_, ?_⟩
  · intro x hx
    have hv (t : Real) : V (t, x) = 0 := by simp [V, aRb t x hx]
    have heq := ODE_solution_unique (a := 0) (b := 1) zO
      (f := fun t => Φ 0 t x) (g := fun _ => x)
      ((hs 0).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun t _ => (ho 0 x t).hasDerivWithinAt)
      continuous_const.continuousOn
      (fun t _ => by rw [hv]; exact (hasDerivAt_const t x).hasDerivWithinAt)
      (hi 0 x)
    exact heq (by simp)
  · intro x
    have hd (t : Real) : Qj (fun t => l (Φ 0 t x)) 0 t := by
      have hd := l.hasFDerivAt.comp_hasDerivAt t (ho 0 x t)
      convert! hd using 1
      simp only [V, map_smul, zG7, smul_zero]
    have heq := is_const_of_deriv_eq_zero
      (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
    simpa only [hi] using heq
  · intro x hx
    have abx (t : Real) (ht : t ∈ Icc (0 : Real) 1) :
        V (t, F t x) = fderiv Real f (t, x) (1, 0) := by
      have htT : (t, F t x) ∈ T := ⟨(t, x), ⟨ht, hx⟩, rfl⟩
      simp only [V, (hχT _ htT).eq_of_nhds, one_smul, W,
        (F t).symm_apply_apply]
    have heq := ODE_solution_unique (a := 0) (b := 1) zO
      (f := fun t => Φ 0 t x) (g := fun t => F t x)
      ((hs 0).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun t _ => (ho 0 x t).hasDerivWithinAt)
      (hF.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun t ht => by
        rw [abx t (Ico_subset_Icc_self ht)]
        exact (abf t x).hasDerivWithinAt)
      ((hi 0 x).trans (oC hx).symm)
    exact heq (by simp)
end Poincare.Manifold.kG
end
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {f : E → E}
private theorem aby1
    (hi : InjOn f K.space) {t : Finset E} (ht : t ∈ K.faces)
    (htc : t.card = Module.finrank ℝ E + 1) (A : E →ᴬ[ℝ] E)
    (hA : EqOn f A (convexHull ℝ (t : Set E))) :
    LinearMap.det A.toAffineMap.linear ≠ 0 := by
  let b := (K.indep ht).bY5 htc
  have hspan : affineSpan ℝ (t : Set E) = ⊤ := by
    simpa [b] using b.tot
  have dmc : Function.Injective A := by
    have aJQ : InjOn A (convexHull ℝ (t : Set E)) := by
      intro x hx y hy hxy
      exact hi (K.convexHull_subset_space ht hx) (K.convexHull_subset_space ht hy)
        ((hA hx).trans (hxy.trans (hA hy).symm))
    have hall := A.toAffineMap.bYI
      (convex_convexHull ℝ (t : Set E))
      (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces ht)).convexHull aJQ
    rw [affineSpan_convexHull, hspan] at hall
    exact fun x y hxy => hall (by simp) (by simp) hxy
  have aj7 : Function.Injective A.toAffineMap.linear :=
    A.toAffineMap.linear_injective_iff.mpr dmc
  intro hzero
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero) (LinearMap.ker_eq_bot.mpr aj7)
private theorem rfG
    {t : Finset E} (ht : t ∈ K.faces)
    (htc : t.card = Module.finrank ℝ E + 1) (A B : E →ᴬ[ℝ] E)
    (hA : EqOn f A (convexHull ℝ (t : Set E)))
    (hB : EqOn f B (convexHull ℝ (t : Set E))) : A = B := by
  let b := (K.indep ht).bY5 htc
  have hspan : affineSpan ℝ (t : Set E) = ⊤ := by
    simpa [b] using b.tot
  apply ContinuousAffineMap.toAffineMap_injective
  apply AffineMap.ext_on hspan
  intro x hx
  exact (hA (subset_convexHull ℝ _ hx)).symm.trans (hB (subset_convexHull ℝ _ hx))
theorem n9.kl5
    (hf : K.n9 f) (hi : InjOn f K.space) (hK : K.faces.Finite)
    {U : Set E} (hU : IsOpen U) (hcv : Convex ℝ U) (hne : U.Nonempty)
    (hUK : U ⊆ K.space) (t u : K.b3E U) (A B : E →ᴬ[ℝ] E)
    (hA : EqOn f A (convexHull ℝ (t.val : Set E)))
    (hB : EqOn f B (convexHull ℝ (u.val : Set E))) :
    LinearMap.det A.toAffineMap.linear ≠ 0 ∧
      LinearMap.det B.toAffineMap.linear ≠ 0 ∧
      0 < LinearMap.det A.toAffineMap.linear * LinearMap.det B.toAffineMap.linear := by
  classical
  choose C hC using fun v : K.b3E U => hf v.val v.property.1
  have hn (v : K.b3E U) : LinearMap.det (C v).toAffineMap.linear ≠ 0 :=
    aby1 hi v.property.1 v.property.2.1 (C v) (hC v)
  have hadj {v w : K.b3E U} (hvw : (K.kmy U).Adj v w) :
      (0 < LinearMap.det (C v).toAffineMap.linear ↔
        0 < LinearMap.det (C w).toAffineMap.linear) := by
    obtain ⟨aby2, s, hs, hsc, hsv, hsw, _⟩ := hvw
    have rfH : v.val ≠ w.val := fun he => aby2 (Subtype.ext he)
    have hp := (hf.rfh hi hs v.property.1 w.property.1
      hsc v.property.2.1 w.property.2.1 hsv hsw rfH (C v) (C w) (hC v) (hC w)).2.2
    rcases mul_pos_iff.mp hp with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact iff_of_true hv hw
    · exact iff_of_false (not_lt_of_ge hv.le) (not_lt_of_ge hw.le)
  have coW {v w : K.b3E U} (p : (K.kmy U).Walk v w) :
      (0 < LinearMap.det (C v).toAffineMap.linear ↔
        0 < LinearMap.det (C w).toAffineMap.linear) := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  obtain ⟨p⟩ := (K.abx7 hK hU hcv hne hUK).preconnected t u
  have hIh := rfG t.property.1 t.property.2.1 A (C t) hA (hC t)
  have e9B := rfG u.property.1 u.property.2.1 B (C u) hB (hC u)
  rw [hIh, e9B]
  refine ⟨hn t, hn u, ?_⟩
  by_cases htpos : 0 < LinearMap.det (C t).toAffineMap.linear
  · exact mul_pos htpos ((coW p).mp htpos)
  · have iXz : ¬0 < LinearMap.det (C u).toAffineMap.linear :=
      fun hu => htpos ((coW p).mpr hu)
    exact mul_pos_of_neg_of_neg ((lt_or_gt_of_ne (hn t)).resolve_right htpos)
      ((lt_or_gt_of_ne (hn u)).resolve_right iXz)
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem aes.abv9
    {X E ι : Type*} [Qd X]
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qc X V3} {R S T D : Set X} {y : X}
    {j : V2 → X} (hD : j '' Disk ⊆ D)
    (B : aes e D T y true)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source) (σ : ℝ)
    (hS : ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ S ↔ (B.coordinates z).1.2 = 0)
    (cW : ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔
      ((B.coordinates z).1.2 = 0 ∧ 0 ≤ σ * (B.coordinates z).1.1) ∨
      ((B.coordinates z).1.1 = 0 ∧ 0 ≤ (B.coordinates z).1.2))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E → X} (hp : e5 e p K.space) (hpi : InjOn p K.space)
    (hps : MapsTo p K.space B.chart.source)
    (hpc : MapsTo (B.chart ∘ p) K.space B.coordinates.source)
    (hpD : MapsTo p K.space (j '' Disk)) (ah0 : MapsTo p K.space (frontier R)) :
    ∃ F : E × ℝ → X, e5 e F (K.space ×ˢ I) ∧
      InjOn F (K.space ×ˢ I) ∧ MapsTo F (K.space ×ˢ I) (frontier R) ∧
      (∀ x ∈ K.space, F (x, 0) = p x) ∧
      (∀ z ∈ K.space ×ˢ I, F z ∈ j '' Disk ↔ z.2 = 0) ∧
      ∀ z ∈ K.space ×ˢ I, (F z ∈ S ↔ p z.1 ∈ S) ∧ (F z ∈ T ↔ p z.1 ∈ T) := by
  obtain ⟨δ, F, _, _, hF, hFi, hFs, hFc, hcenter, aM4, hFD, hFT⟩ :=
    B.abv4 hcover K hK hp hpi hps hpc (fun x hx => hD (hpD hx))
  have fO (z) (hz : z ∈ K.space ×ˢ I) :
      (B.coordinates (B.chart (F z))).1 = (B.coordinates (B.chart (p z.1))).1 := by
    simpa only using congrArg Prod.fst (aM4 z hz)
  have dfZ (z) (hz : z ∈ K.space ×ˢ I) : F z ∈ S ↔ p z.1 ∈ S := by
    have h0 := hS (B.chart (F z)) (hFc hz)
    have h1 := hS (B.chart (p z.1)) (hpc hz.1)
    rw [B.chart.left_inv (hFs hz)] at h0
    rw [B.chart.left_inv (hps hz.1)] at h1
    rw [fO z hz] at h0
    exact h0.trans h1.symm
  refine ⟨F, hF, hFi, ?_, hcenter, ?_, fun z hz => ⟨dfZ z hz, hFT z hz⟩⟩
  · intro z hz
    have h0 := cW (B.chart (F z)) (hFc hz)
    have h1 := cW (B.chart (p z.1)) (hpc hz.1)
    rw [B.chart.left_inv (hFs hz)] at h0
    rw [B.chart.left_inv (hps hz.1)] at h1
    rw [fO z hz] at h0
    exact h0.mpr (h1.mp (ah0 hz.1))
  · intro z hz
    constructor
    · intro h
      exact (hFD z hz).mp (hD h)
    · intro h
      have heq : z = (z.1, 0) := Prod.ext rfl h
      rw [heq, hcenter z.1 hz.1]
      exact hpD hz.1
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry
theorem e5.iOO
    {F X ι : Type*} [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F] [Qd X]
    {e : ι → Qc X F} {f : ℝ → X}
    (hf : e5 e f (Icc (0 : ℝ) 1))
    (hi : InjOn f (Icc (0 : ℝ) 1))
    (B : Qc X F)
    (lV : ∀ i, (e i).symm.trans B ∈ jz F)
    (hxB : f 0 ∈ B.source) (aQp : B (f 0) = 0) :
    ∃ d : F, d ≠ 0 ∧ ∃ δ ∈ Ioo (0 : ℝ) 1,
      MapsTo f (Icc 0 δ) B.source ∧
      ∀ t ∈ Icc 0 δ, B (f t) = t • d := by
  classical
  let p : Path (f 0) (f 1) := Path.ofLine hf.continuousOn rfl rfl
  have hN : p.extend ⁻¹' B.source ∈ nhds (0 : ℝ) :=
    (B.open_source.preimage p.continuous_extend).mem_nhds (by
      change p.extend 0 ∈ B.source
      rw [p.extend_zero]
      exact hxB)
  obtain ⟨c0, hc0, hc0B⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds hN)
  let c : ℝ := min c0 (1 / 2)
  have hc : 0 < c := lt_min hc0 (by norm_num)
  have abyM : c ≤ c0 := min_le_left _ _
  have rfC : c ≤ 1 / 2 := min_le_right _ _
  have hcI : Icc (0 : ℝ) c ⊆ Icc 0 1 :=
    fun _ ht => ⟨ht.1, ht.2.trans (by linarith)⟩
  have hfB : MapsTo f (Icc (0 : ℝ) c) B.source := by
    intro t ht
    have h := hc0B ⟨ht.1, ht.2.trans abyM⟩
    change p.extend t ∈ B.source at h
    rw [p.extend_apply (hcI ht)] at h
    exact h
  have hI := aa2 hc
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hI
  have hfinite : fF (B ∘ f) (Icc (0 : ℝ) c) := by
    rw [← hKs]
    exact hf.gVk B lV K hK
      (hKs.subset.trans hcI) (fun _ ht => hfB (hKs.subset ht))
  let a : ℝ →ᴬ[ℝ] ℝ := c • ContinuousAffineMap.id ℝ ℝ
  have ha : MapsTo a (Icc (0 : ℝ) 1) (Icc 0 c) := by
    intro t ht
    change c * t ∈ Icc (0 : ℝ) c
    exact ⟨mul_nonneg hc.le ht.1, mul_le_of_le_one_right hc.le ht.2⟩
  obtain ⟨ε, hε, A, hA⟩ := hfinite.khH a ha
  have hA0 : A 0 = 0 := by
    have h := hA ⟨le_rfl, hε.1.le⟩
    change B (f (c * 0)) = A 0 at h
    rw [mul_zero, aQp] at h
    exact h.symm
  have abyN (t : ℝ) : A t = t • A 1 := by
    have h := A.toAffineMap.apply_lineMap (0 : ℝ) 1 t
    change A (AffineMap.lineMap 0 1 t) = AffineMap.lineMap (A 0) (A 1) t at h
    simpa [AffineMap.lineMap_apply_ring', AffineMap.lineMap_apply_module', hA0] using h
  let δ : ℝ := c * ε
  let d : F := c⁻¹ • A 1
  have hδ : 0 < δ := mul_pos hc hε.1
  have hδc : δ ≤ c := mul_le_of_le_one_right hc.le hε.2
  have hδ1 : δ < 1 := by linarith
  have hδB : MapsTo f (Icc 0 δ) B.source :=
    fun _ ht => hfB ⟨ht.1, ht.2.trans hδc⟩
  have oA (t : ℝ) (ht : t ∈ Icc 0 δ) : B (f t) = t • d := by
    have htε : t / c ∈ Icc (0 : ℝ) ε :=
      ⟨div_nonneg ht.1 hc.le, (div_le_iff₀ hc).mpr (by
        simpa only [δ, mul_comm] using ht.2)⟩
    have h := hA htε
    change B (f (c * (t / c))) = A (t / c) at h
    rw [mul_div_cancel₀ _ hc.ne', abyN] at h
    simpa only [d, smul_smul, div_eq_mul_inv] using h
  have hd : d ≠ 0 := by
    intro hd0
    have hval : B (f δ) = B (f 0) := by
      rw [oA δ ⟨hδ.le, le_rfl⟩, hd0, smul_zero, aQp]
    have heq := hi ⟨hδ.le, hδ1.le⟩ ⟨le_rfl, zero_le_one⟩
      (B.injOn (hδB ⟨hδ.le, le_rfl⟩) hxB hval)
    exact hδ.ne' heq
  exact ⟨d, hd, δ, ⟨hδ, hδ1⟩, hδB, oA⟩
end Geometry
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem dO.khJ.abvt
    {X ι : Type*} [Qd X] {Y F K : Set X}
    {e : ι → Qc X V3}
    (hK : j3 e K) (j8 : Y ∩ frontier K = F) (hFY : F ⊆ Y)
    {d : ι × Y → Qc Y V3}
    (hsource : ∀ k, MapsTo (Subtype.val : Y → X) (d k).source (e k.1).source)
    (hval : ∀ k, (d k : Y → V3) = (e k.1) ∘ Subtype.val)
    {P : Set Y} (cW : frontier P = (Subtype.val : Y → X) ⁻¹' F)
    {base : (Subtype.val : Y → X) ⁻¹' F}
    (b : dO.khJ d P ((Subtype.val : Y → X) ⁻¹' F) base ⊥) :
    ∃ gamma : C(Q, F),
      e5 e (fun z => (b.map z : X)) D ∧
      Topology.IsEmbedding (fun z : D => (b.map z : X)) ∧
      MapsTo (fun z => (b.map z : X)) D Y ∧
      (∀ z : Q, (b.map z : X) = (gamma z : X)) ∧
      (∀ z : D, (b.map z : X) ∈ F ↔ (z : V2) ∈ Q) ∧
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1 ∧
      ((MapsTo (fun z => (b.map z : X)) D K ∧
          MapsTo (fun z => (b.map z : X)) (ball (0 : V2) 1) (interior K)) ∨
        (MapsTo (fun z => (b.map z : X)) D (interior K)ᶜ ∧
          MapsTo (fun z => (b.map z : X)) (ball (0 : V2) 1) Kᶜ)) := by
  obtain ⟨H, hH, hPL, hemb, hY, lW, kZ⟩ :=
    abuV hFY hsource hval cW b.afd
      b.embedding b.rim b.brW b.bYU
  let gamma : C(Q, F) := (⟨H, H.continuous⟩ : C(_, F)).comp b.rim
  have hnontrivial : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map b.rim.continuous)) ≠ 1 := by
    intro h
    apply b.outside
    have hh := (b.aFh.f8I
      (dO.acZ.map b.rim.continuous)).mpr h
    exact Subgroup.mem_bot.mpr hh
  have abf : dO.acZ.map gamma.continuous =
      (dO.acZ.map b.rim.continuous).map H.continuous := by
    ext t
    rfl
  refine ⟨gamma, hPL, hemb, hY, lW, kZ, ?_,
    hK.m0X j8 hPL.continuousOn hY kZ⟩
  rw [abf]
  exact fun h => hnontrivial ((H.kis _).mp h)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem j3.abve
    {X ι : Type*} [Qd X]
    {e : ι → Qc X V3} {K Y F : Set X}
    (hK : j3 e K) (hY : IsOpen Y) (j8 : Y ∩ frontier K = F)
    {g : V2 → X} (hg : ContinuousOn g D) (hgY : MapsTo g D Y)
    (kZ : ∀ z : D, g z ∈ F ↔ (z : V2) ∈ Q)
    (gamma : C(Q, F)) (lW : ∀ z : Q, g z = (gamma z : X))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1) :
    ∃ (d : ι × Y → Qc Y V3) (P : Set Y),
      j3 d P ∧
      (P = (Subtype.val : Y → X) ⁻¹' K ∨
        P = (Subtype.val : Y → X) ⁻¹' (interior K)ᶜ) ∧
      frontier P = (Subtype.val : Y → X) ⁻¹' F ∧
      (∀ k, MapsTo (Subtype.val : Y → X) (d k).source (e k.1).source) ∧
      (∀ k, (d k : Y → V3) = (e k.1) ∘ Subtype.val) ∧
      ∃ (f : C(D, P)) (rim : C(Q, ((Subtype.val : Y → X) ⁻¹' F))),
        (∀ z : D, ((f z : Y) : X) = g z) ∧
        (∀ z : Q, ((rim z : Y) : X) = (gamma z : X)) ∧
        (∀ z : Q, (f ⟨z, sphere_subset_closedBall z.property⟩ : Y) = (rim z : Y)) ∧
        (∀ z : D, (f z : Y) ∈ frontier P ↔ (z : V2) ∈ Q) ∧
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1 := by
  obtain ⟨d, aeB, aec, hsource, _, hval, _, dfP, c2O, _⟩ :=
    rd4 hK hY j8
  let G : C(D, Y) := ⟨fun z => ⟨g z, hgY z.property⟩,
    hg.domRestrict.subtype_mk _⟩
  have kH : ∃ P : Set Y, j3 d P ∧
      (P = (Subtype.val : Y → X) ⁻¹' K ∨
        P = (Subtype.val : Y → X) ⁻¹' (interior K)ᶜ) ∧
      frontier P = (Subtype.val : Y → X) ⁻¹' F ∧ ∀ z : D, G z ∈ P := by
    rcases hK.m0X j8 hg hgY kZ with hp | hm
    · exact ⟨_, aeB, Or.inl rfl, dfP, fun z => hp.1 z.property⟩
    · exact ⟨_, aec, Or.inr rfl, c2O, fun z => hm.1 z.property⟩
  obtain ⟨P, hP, m0Y, bpA, hGP⟩ := kH
  let f : C(D, P) := ⟨fun z => ⟨G z, hGP z⟩, G.continuous.subtype_mk _⟩
  have hFY : F ⊆ Y := j8.symm.subset.trans inter_subset_left
  let rim : C(Q, ((Subtype.val : Y → X) ⁻¹' F)) :=
    ⟨fun z => ⟨⟨gamma z, hFY (gamma z).property⟩, (gamma z).property⟩,
      ((continuous_subtype_val.comp gamma.continuous).subtype_mk _).subtype_mk _⟩
  have hrange : F ⊆ _root_.Set.range (Subtype.val : Y → X) := by
    simpa only [Subtype.range_coe] using hFY
  let H : ((Subtype.val : Y → X) ⁻¹' F) ≃ₜ F :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hrange
  have abf : (dO.acZ.map rim.continuous).map H.continuous =
      dO.acZ.map gamma.continuous := by
    ext t
    rfl
  refine ⟨d, P, hP, m0Y, bpA, hsource, hval, f, rim,
    fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro z
    exact Subtype.ext (lW z)
  · intro z
    rw [bpA]
    exact kZ z
  · intro h
    have hh := (H.kis (dO.acZ.map rim.continuous)).mpr h
    rw [abf] at hh
    exact anv hh
end PoincareMT.aY
end
section
open Set unitInterval
namespace Geometry.SimplicialComplex
variable {E V X : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
  [Qa V] [Qb ℝ V] [Qd X]
theorem abBm
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : Module.finrank ℝ E = 2) (R T : SimplicialComplex ℝ E)
    (L C : {s : K.faces // s.val.card = 3} → SimplicialComplex ℝ E)
    (Q : {s : K.faces // s.val.card = 2} → SimplicialComplex ℝ E)
    (hLR : ∀ s, L s ≤ R)
    (hLS : ∀ s, (L s).space = frontier (convexHull ℝ (s.val.val : Set E)))
    (hQR : ∀ s, Q s ≤ R)
    (hQS : ∀ s, (Q s).space = convexHull ℝ (s.val.val : Set E))
    (hC : ∀ s, (C s).faces.Finite)
    (hCS : ∀ s, (C s).space = convexHull ℝ (s.val.val : Set E))
    (hLC : ∀ s, L s ≤ C s)
    (aeu : ∀ s, (C s).vertices = insert (s.val.val.centroid ℝ id) (L s).vertices)
    (q7 : ∀ s z, z ∈ (C s).faces ↔ z.Nonempty ∧
      (z.erase (s.val.val.centroid ℝ id) = ∅ ∨
        z.erase (s.val.val.centroid ℝ id) ∈ (L s).faces))
    (hTS : T.space = K.space) (du1 : T.faces = ⋃ s, (C s).faces)
    (g0 g : E → X) (N F : Set X)
    (fq : ∀ s : {s : K.faces // s.val.card = 3},
      EqOn g g0 (frontier (convexHull ℝ (s.val.val : Set E))))
    (m2I : ∀ x ∈ K.vertices, g0 x ∉ F)
    (rgz : ∀ s : {s : K.faces // s.val.card = 3}, g (s.val.val.centroid ℝ id) ∉ F)
    (o9 : ∀ x ∈ frontier K.space, g x ∉ F)
    (a b : {s : K.faces // s.val.card = 2} → K.vertices)
    (hab : ∀ e, (a e : E) ≠ b e)
    (hpair : ∀ e, ({(a e : E), (b e : E)} : Finset E) = e.val.val)
    (B : {s : K.faces // s.val.card = 2} → Qc X V)
    (bBJ : ∀ e, MapsTo g0 (segment ℝ (a e : E) (b e : E)) (B e).source)
    (w8 : ∀ e (r : I), B e (g0 (AffineMap.lineMap (a e : E) (b e : E) (r : ℝ))) =
      AffineMap.lineMap (B e (g0 (a e))) (B e (g0 (b e))) (r : ℝ))
    (ayi : ∀ e, Disjoint (B e).source F ∨ ∃ ell : V →ᴬ[ℝ] ℝ,
      (∀ y ∈ (B e).source, y ∈ N ↔ 0 ≤ ell (B e y)) ∧
      ∀ y ∈ (B e).source, y ∈ F ↔ ell (B e y) = 0)
    (D : {s : K.faces // s.val.card = 3} → Qc X V)
    (ell : {s : K.faces // s.val.card = 3} → V →ᵃ[ℝ] ℝ)
    (A : Finset E → E →ᵃ[ℝ] ℝ)
    (bkJ : ∀ s, MapsTo g (C s).space (D s).source)
    (hDF : ∀ s y, y ∈ (D s).source → (y ∈ F ↔ ell s (D s y) = 0))
    (hDN : ∀ s, ¬ Disjoint (D s).source F →
      ∀ y ∈ (D s).source, y ∈ N ↔ 0 ≤ ell s (D s y))
    (oA : ∀ s z, z ∈ (C s).faces → z.card = 3 →
      ∀ x ∈ convexHull ℝ (z : Set E), A z x = ell s (D s (g x)))
    {q : E} (hq : q ∈ T.vertices) (hqF : g q ∈ F) :
    ∃ c d u v : E,
      ({q, c, u} : Finset E) ∈ T.faces ∧ ({q, c, u} : Finset E).card = 3 ∧
      ({q, c, v} : Finset E) ∈ T.faces ∧ ({q, c, v} : Finset E).card = 3 ∧
      ({q, d, u} : Finset E) ∈ T.faces ∧ ({q, d, u} : Finset E).card = 3 ∧
      ({q, d, v} : Finset E) ∈ T.faces ∧ ({q, d, v} : Finset E).card = 3 ∧
      (∀ z ∈ T.faces, z.card = 3 → q ∈ z →
        z = {q, c, u} ∨ z = {q, c, v} ∨ z = {q, d, u} ∨ z = {q, d, v}) ∧
      c ≠ d ∧
      A {q, c, u} c ≠ 0 ∧ A {q, c, u} c = A {q, c, v} c ∧
      A {q, d, u} d ≠ 0 ∧ A {q, d, u} d = A {q, d, v} d ∧
      A {q, c, u} u < 0 ∧ 0 < A {q, c, v} v ∧
      A {q, d, u} u < 0 ∧ 0 < A {q, d, v} v := by
  classical
  let Faces := {s : K.faces // s.val.card = 3}
  have hCT (s : Faces) : C s ≤ T := by
    intro z hz
    change z ∈ T.faces
    rw [du1]
    exact mem_iUnion.mpr ⟨s, hz⟩
  have bon : Disjoint K.vertices (g ⁻¹' F) := by
    apply disjoint_left.mpr
    intro x hx hxF
    have hxT : x ∈ T.space := hTS.symm.subset (K.vertices_subset_space hx)
    obtain ⟨z, hz, hxz⟩ := mem_space_iff.mp hxT
    rw [du1] at hz
    obtain ⟨s, hzs⟩ := mem_iUnion.mp hz
    have hxs := (hCS s).subset ((C s).convexHull_subset_space hzs hxz)
    have hxm := (K.vertex_mem_convexHull_iff hx s.val.property).mp hxs
    have kZ : ({x} : Finset E) ⊂ s.val.val :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hxm, by
        intro he
        have hc := s.property
        rw [← he] at hc
        simp at hc⟩
    have hxf := intrinsicFrontier_subset_frontier
      ((K.indep s.val.property).bGV kZ
        (subset_convexHull ℝ _ (by simp : x ∈ (({x} : Finset E) : Set E))))
    exact m2I x hx ((fq s hxf) ▸ hxF)
  obtain ⟨e, s, t, u, v, hqe, hst, hes, het, hqu, hqv, huv, hcne, rgA,
    hsu, gbF, hsv, kmW, htu, gbG, htv, gbH, ahv, _⟩ :=
    K.abBn hK hdim R T L C Q hLR hLS hQR hQS hC hCS
      hLC aeu q7 hTS du1 (g ⁻¹' F) bon rgz
      (disjoint_left.mpr o9) hq hqF
  have m2J : (Q e).space = segment ℝ (a e : E) (b e : E) := by
    rw [hQS, ← hpair e, Finset.coe_pair, convexHull_pair]
  have hqQ : q ∈ (Q e).space := (hQS e).symm.subset (intrinsicInterior_subset hqe)
  have fxh : ({q, u} : Finset E) ∈ (Q e).faces := by
    have hh : ({q, u} : Finset E) ∈
        {z : Finset E | z ∈ (Q e).faces ∧ z.card = 2 ∧ q ∈ z} := by
      rw [rgA]
      simp
    exact hh.1
  have gbI : ({q, v} : Finset E) ∈ (Q e).faces := by
    have hh : ({q, v} : Finset E) ∈
        {z : Finset E | z ∈ (Q e).faces ∧ z.card = 2 ∧ q ∈ z} := by
      rw [rgA]
      simp
    exact hh.1
  have huQ : u ∈ (Q e).space := (Q e).convexHull_subset_space fxh
    (subset_convexHull ℝ _ (by simp))
  have hvQ : v ∈ (Q e).space := (Q e).convexHull_subset_space gbI
    (subset_convexHull ℝ _ (by simp))
  have f2M (i : Faces) (hei : e.val.val ⊆ i.val.val) :
      (Q e).space ⊆ frontier (convexHull ℝ (i.val.val : Set E)) := by
    have kZ : e.val.val ⊂ i.val.val := Finset.ssubset_iff_subset_ne.mpr ⟨hei, by
      intro he
      have hc := e.property
      rw [he, i.property] at hc
      contradiction⟩
    intro x hx
    exact intrinsicFrontier_subset_frontier
      ((K.indep i.val.property).bGV kZ ((hQS e).subset hx))
  have heq (i : Faces) (hei : e.val.val ⊆ i.val.val) {x : E} (hx : x ∈ (Q e).space) :
      g x = g0 x := fq i (f2M i hei hx)
  have rgB : g0 q ∈ F := heq s hes hqQ ▸ hqF
  have hB (x : E) (hx : x ∈ (Q e).space) : g0 x ∈ (B e).source :=
    bBJ e (m2J.subset hx)
  obtain ⟨m, hmN, hmF⟩ : ∃ m : V →ᴬ[ℝ] ℝ,
      (∀ y ∈ (B e).source, y ∈ N ↔ 0 ≤ m (B e y)) ∧
      ∀ y ∈ (B e).source, y ∈ F ↔ m (B e y) = 0 := by
    rcases ayi e with hd | hm
    · exact (disjoint_left.mp hd (hB q hqQ) rgB).elim
    · exact hm
  have ha : m (B e (g0 (a e))) ≠ 0 := fun hz => m2I _ (a e).property
    ((hmF _ (bBJ e (left_mem_segment ℝ _ _))).mpr hz)
  have hb : m (B e (g0 (b e))) ≠ 0 := fun hz => m2I _ (b e).property
    ((hmF _ (bBJ e (right_mem_segment ℝ _ _))).mpr hz)
  obtain ⟨r, hr, hrq⟩ := (segment_eq_image_lineMap ℝ (a e : E) (b e : E)).subset
    (m2J.subset hqQ)
  have ajv := (Q e).abBo (hab e) m2J.subset fxh gbI
    hqu hqv huv ⟨r, hr⟩ hrq (B e) g0 m (w8 e) ha hb ((hmF _ (hB q hqQ)).mp rgB)
  have h9B (i : Faces) (hei : e.val.val ⊆ i.val.val) {x : E}
      (hx : x ∈ (Q e).space) : g x ∈ (D i).source := by
    apply bkJ i
    rw [hCS i]
    exact convexHull_mono hei ((hQS e).subset hx)
  have abBp (i : Faces) (hei : e.val.val ⊆ i.val.val) : ¬ Disjoint (D i).source F :=
    fun h => disjoint_left.mp h (h9B i hei hqQ) hqF
  have aeF (i : Faces) (hei : e.val.val ⊆ i.val.val) {x : E}
      (hx : x ∈ (Q e).space) :
      (m (B e (g0 x)) < 0 ↔ ell i (D i (g x)) < 0) ∧
      (0 < m (B e (g0 x)) ↔ 0 < ell i (D i (g x))) := by
    have hN : 0 ≤ m (B e (g0 x)) ↔ 0 ≤ ell i (D i (g x)) :=
      (hmN _ (hB x hx)).symm.trans
        ((by rw [heq i hei hx] : g0 x ∈ N ↔ g x ∈ N).trans
          (hDN i (abBp i hei) _ (h9B i hei hx)))
    have hF : m (B e (g0 x)) = 0 ↔ ell i (D i (g x)) = 0 :=
      (hmF _ (hB x hx)).symm.trans
        ((by rw [heq i hei hx] : g0 x ∈ F ↔ g x ∈ F).trans
          (hDF i _ (h9B i hei hx)))
    refine ⟨by simpa only [not_le] using hN.not, ?_⟩
    constructor
    · intro h
      exact lt_of_le_of_ne (hN.mp h.le) (fun he => h.ne' (hF.mpr he.symm))
    · intro h
      exact lt_of_le_of_ne (hN.mpr h.le) (fun he => h.ne' (hF.mp he.symm))
  have hvalue (i : Faces) {z : Finset E} (hz : z ∈ (C i).faces) (hc : z.card = 3)
      {x : E} (hx : x ∈ z) : A z x = ell i (D i (g x)) :=
    oA i z hz hc x (subset_convexHull ℝ _ hx)
  have hcenter (i : Faces) : ell i (D i (g (i.val.val.centroid ℝ id))) ≠ 0 := by
    apply mt (hDF i _ ?_).mpr (rgz i)
    apply bkJ i
    rw [hCS i]
    exact interior_subset (K.gbE hdim i.val.property i.property)
  have m2K := hvalue s hsu gbF (by simp : s.val.val.centroid ℝ id ∈
    ({q, s.val.val.centroid ℝ id, u} : Finset E))
  have m2L := hvalue s hsv kmW (by simp : s.val.val.centroid ℝ id ∈
    ({q, s.val.val.centroid ℝ id, v} : Finset E))
  have m2M := hvalue t htu gbG (by simp : t.val.val.centroid ℝ id ∈
    ({q, t.val.val.centroid ℝ id, u} : Finset E))
  have m2N := hvalue t htv gbH (by simp : t.val.val.centroid ℝ id ∈
    ({q, t.val.val.centroid ℝ id, v} : Finset E))
  have rgC := hvalue s hsu gbF (by simp : u ∈ ({q, s.val.val.centroid ℝ id, u} : Finset E))
  have rgD := hvalue s hsv kmW (by simp : v ∈ ({q, s.val.val.centroid ℝ id, v} : Finset E))
  have rgE := hvalue t htu gbG (by simp : u ∈ ({q, t.val.val.centroid ℝ id, u} : Finset E))
  have rgF := hvalue t htv gbH (by simp : v ∈ ({q, t.val.val.centroid ℝ id, v} : Finset E))
  have aJ2 {z : Finset E} (hz : z ∈ T.faces) (hc : z.card = 3) (hqz : q ∈ z) :
      z = {q, s.val.val.centroid ℝ id, u} ∨ z = {q, s.val.val.centroid ℝ id, v} ∨
      z = {q, t.val.val.centroid ℝ id, u} ∨ z = {q, t.val.val.centroid ℝ id, v} := by
    have hh : z ∈ {z : Finset E | z ∈ T.faces ∧ z.card = 3 ∧ q ∈ z} := ⟨hz, hc, hqz⟩
    rw [ahv] at hh
    simpa only [mem_insert_iff, mem_singleton_iff] using hh
  rcases ajv with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · refine ⟨_, _, u, v, hCT s hsu, gbF, hCT s hsv, kmW, hCT t htu, gbG,
      hCT t htv, gbH, fun _ hz hc hqz => aJ2 hz hc hqz, hcne,
      m2K ▸ hcenter s, m2K.trans m2L.symm,
      m2M ▸ hcenter t, m2M.trans m2N.symm, ?_, ?_, ?_, ?_⟩
    · exact rgC ▸ (aeF s hes huQ).1.mp hu
    · exact rgD ▸ (aeF s hes hvQ).2.mp hv
    · exact rgE ▸ (aeF t het huQ).1.mp hu
    · exact rgF ▸ (aeF t het hvQ).2.mp hv
  · refine ⟨_, _, v, u, hCT s hsv, kmW, hCT s hsu, gbF, hCT t htv, gbH,
      hCT t htu, gbG, ?_, hcne,
      m2L ▸ hcenter s, m2L.trans m2K.symm,
      m2N ▸ hcenter t, m2N.trans m2M.symm, ?_, ?_, ?_, ?_⟩
    · intro z hz hc hqz
      rcases aJ2 hz hc hqz with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    · exact rgD ▸ (aeF s hes hvQ).1.mp hv
    · exact rgC ▸ (aeF s hes huQ).2.mp hu
    · exact rgF ▸ (aeF t het hvQ).1.mp hv
    · exact rgE ▸ (aeF t het huQ).2.mp hu
end Geometry.SimplicialComplex
end
section
namespace PreAbstractSimplicialComplex.aAa
variable {V : Type*} [Qf V] {A : AbstractSimplicialComplex V}
theorem abAX
    (c : A.toPreAbstractSimplicialComplex.aAa)
    (e : Sym2 V) {u v : V} (w : A.pZ.Walk u v)
    (hvalue : ∀ {x y : V} (_h : A.pZ.Adj x y), s(x, y) ∈ w.edges →
      c.value x y = if s(x, y) = e then 1 else 0) :
    c.dZL w = (w.edges.count e : ZMod 2) := by
  classical
  induction w with
  | nil => simp [dZL]
  | @cons u v w h p ih =>
    rw [dZL, hvalue h (by simp)]
    rw [ih (fun h' hh => hvalue h' (List.mem_cons_of_mem _ hh))]
    by_cases he : s(u, v) = e <;>
      simp [SimpleGraph.Walk.edges_cons, he, add_comm]
end PreAbstractSimplicialComplex.aAa
open PreAbstractSimplicialComplex.afK
namespace AbstractSimplicialComplex
theorem abtU
    {V : Type*} [Fintype V] [Qf V] (A : AbstractSimplicialComplex V)
    (k9 : ∀ e : Edge A.toPreAbstractSimplicialComplex,
      (azV A.toPreAbstractSimplicialComplex e).card = 2)
    (P : SimpleGraph V) (hP : P ≤ A.pZ) (hPc : P.Connected)
    (D : SimpleGraph (Triangle A.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq A.toPreAbstractSimplicialComplex P)
    (hDc : D.Connected)
    (s : (ayq A.toPreAbstractSimplicialComplex P).edgeSet)
    (hs : s.val ∉ D.edgeSet) :
    ∃ (z : Edge A.toPreAbstractSimplicialComplex → ZMod 2)
      (hz : ak5 A.toPreAbstractSimplicialComplex z = 0)
      (v : V) (c : A.pZ.Walk v v), c.IsCycle ∧
      (ci9 A.toPreAbstractSimplicialComplex z hz).dZL c = 1 := by
  classical
  let Q := A.toPreAbstractSimplicialComplex
  let q := br2 Q P k9
  let e := (q s).val
  obtain ⟨v, c, t, d, hc, hd, ⟨p, hpc, hpe⟩, hsd, hcs, _, _⟩ :=
    A.abAU k9 P hP hPc D hD hDc s hs
  let z := dJI Q P k9 d
  have hz : ak5 Q z = 0 := abAY Q P k9 d
  have hze : z e = 1 := by
    exact abAZ Q P k9 d hd.isTrail s hsd
  have hvalue : ∀ {x y : V} (h : A.pZ.Adj x y), s(x, y) ∈ c.edges →
      (ci9 Q z hz).value x y = if s(x, y) = p then 1 else 0 := by
    intro x y h hxy
    change b3u Q z x y = _
    have n8 := e2n Q h.2 (Finset.mem_insert_self x {y})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rw [fvx Q z x y n8 h.1]
    let f := cEC Q x y n8 h.1
    by_cases hp : s(x, y) = p
    · have hfe : f = e := by
        apply Subtype.ext
        ext a
        rw [← hpe]
        simp only [f, cEC, Finset.mem_insert, Finset.mem_singleton, Sym2.mem_toFinset]
        rw [← hp]
        exact Sym2.mem_iff.symm
      change z f = _
      rw [hfe, hze, if_pos hp]
    · rw [if_neg hp]
      have hfP : bEb Q P f := by
        rcases hcs s(x, y) hxy with m1Y | heq
        · refine ⟨x, y, P.mem_edgeSet.mp m1Y, ?_⟩
          ext a
          simp [f, cEC]
        · exact False.elim (hp (Sym2.toFinset_injective (heq.trans hpe.symm)))
      exact abA0 Q P k9 d f hfP
  refine ⟨z, hz, v, c, hc, ?_⟩
  rw [PreAbstractSimplicialComplex.aAa.abAX
    _ p c hvalue, hc.isTrail.count_edges_eq_one hpc]
  rfl
end AbstractSimplicialComplex
end
section
namespace AbstractSimplicialComplex
theorem km1
    {V : Type*} [Qf V] (number : V ↪ ℕ) (s : Finset V) (hs : s.card = 3) :
    ∃ p : Fin 3 → V, Function.Injective p ∧ Finset.univ.image p = s ∧
      Qm (number ∘ p) := by
  let : LinearOrder V := LinearOrder.lift' number number.injective
  let p := s.orderEmbOfFin hs
  refine ⟨p, p.injective, ?_, ?_⟩
  · convert! s.image_orderEmbOfFin_univ hs
  · exact p.strictMono
theorem m2X
    {V : Type*} [Qf V] (p : Fin 3 → V) (hp : Function.Injective p)
    (s t : Finset V) (ht : Finset.univ.image p = t) (hst : s ⊆ t) (hs : s.card = 2) :
    ∃ i : Fin 3, (Finset.univ.erase i).image p = s := by
  have htc : t.card = 3 := by
    rw [← ht, Finset.card_image_iff.mpr hp.injOn]
    rfl
  obtain ⟨v, hvs, hv⟩ := Finset.exists_eq_insert_iff.mpr ⟨hst, by omega⟩
  have hvt : v ∈ t := hv ▸ Finset.mem_insert_self v s
  rw [← ht] at hvt
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvt
  refine ⟨i, ?_⟩
  rw [Finset.image_erase hp, ht, ← hv, Finset.erase_insert hvs]
theorem rgT
    {V : Type*} [Qf V] (number : V ↪ ℕ) (p q : Fin 3 → V)
    (hp : Qm (number ∘ p)) (hq : Qm (number ∘ q))
    (i j : Fin 3)
    (u6 : (Finset.univ.erase i).image p = (Finset.univ.erase j).image q) :
    p ∘ i.succAbove = q ∘ j.succAbove := by
  let : LinearOrder V := LinearOrder.lift' number number.injective
  have hpi : Function.Injective p := fun a b he => hp.injective (congrArg number he)
  let e := (Finset.univ.erase i).image p
  have bgi : e.card = 2 := by
    dsimp only [e]
    rw [Finset.card_image_iff.mpr hpi.injOn]
    simp
  have abCk (k : Fin 2) : p (i.succAbove k) ∈ e := by
    exact Finset.mem_image.mpr ⟨i.succAbove k,
      Finset.mem_erase.mpr ⟨Fin.succAbove_ne i k, Finset.mem_univ _⟩, rfl⟩
  have abCl (k : Fin 2) : q (j.succAbove k) ∈ e := by
    change q (j.succAbove k) ∈ (Finset.univ.erase i).image p
    rw [u6]
    exact Finset.mem_image.mpr ⟨j.succAbove k,
      Finset.mem_erase.mpr ⟨Fin.succAbove_ne j k, Finset.mem_univ _⟩, rfl⟩
  have hpm : Qm (p ∘ i.succAbove) := hp.comp (Fin.strictMono_succAbove i)
  have hqm : Qm (q ∘ j.succAbove) := hq.comp (Fin.strictMono_succAbove j)
  exact (Finset.orderEmbOfFin_unique bgi abCk hpm).trans
    (Finset.orderEmbOfFin_unique bgi abCl hqm).symm
theorem gWM
    {V : Type*} [Qf V] (number : V → ℕ) (p : Fin 3 → V)
    (hp : Function.Injective p) (aBt : Qm (number ∘ p)) (i : Fin 3) :
    aqM number (Finset.univ.image p) ((Finset.univ.erase i).image p) =
      (i.val : ZMod 2) := by
  have hdiff : Finset.univ.image p \ (Finset.univ.erase i).image p = {p i} := by
    rw [← Finset.image_sdiff _ _ hp]
    have he : (Finset.univ : Finset (Fin 3)) \ Finset.univ.erase i = {i} := by
      ext j
      simp
    rw [he, Finset.image_singleton]
  have hfilter : (Finset.univ.image p).filter (fun w => number w < number (p i)) =
      (Finset.Iio i).image p := by
    rw [Finset.filter_image]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact aBt.lt_iff_lt
  simp only [aqM, hdiff, Finset.sum_singleton, hfilter]
  rw [Finset.card_image_iff.mpr hp.injOn, Fin.card_Iio]
end AbstractSimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abDd
    {E X ι : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qf E] [Qd X] [T2Space X]
    {e : ι → Qc X V3} {N B F : Set X}
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    (H : N ≃ₜ K.space) (g : E → N)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (HB : A.space ≃ₜ frontier N) (hHB : ∀ z : A.space, (HB z : X) = (g z : X))
    (hB : IsClosed B) (hF : IsClosed F) (hBF : Disjoint B F)
    (cW : frontier N = B ∪ F) (hFne : F.Nonempty) :
    ∃ (n : ℕ) (pick : Fin n ↪ A.lJ.pZ.ConnectedComponent)
      (S : Fin n → Set X), 0 < n ∧
      (∀ i, S i = (fun z => (g z : X)) '' (A.abX (pick i)).space) ∧
      (⋃ i, S i) = F ∧ (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      ∀ i, Qe (S i) ∧ IsConnected (S i) ∧ S i ⊆ F ∧
        (∀ x ∈ S i, connectedComponentIn F x = S i) ∧
        e5 e (fun z => (g z : X))
          (A.abX (pick i)).space ∧
        ∃ HC : (A.abX (pick i)).space ≃ₜ S i,
          ∀ z, (HC z : X) = (g z : X) := by
  classical
  have hA : A.faces.Finite := hK.subset hAK
  let : Finite A.vertices := (A.asy hA).to_subtype
  let q : E → X := fun z => g z
  let S0 (c : A.lJ.pZ.ConnectedComponent) : Set X :=
    q '' (A.abX c).space
  have hsub (c : A.lJ.pZ.ConnectedComponent) :
      (A.abX c).space ⊆ K.space :=
    SimplicialComplex.zV ((A.aqj c).trans hAK)
  have hfinite (c : A.lJ.pZ.ConnectedComponent) :
      (A.abX c).faces.Finite := hA.subset (A.aqj c)
  have hcompact (c : A.lJ.pZ.ConnectedComponent) :
      Qe (S0 c) :=
    ((A.abX c).adC (hfinite c)).image_of_continuousOn
      (abw.continuousOn.mono (hsub c))
  have hconn (c : A.lJ.pZ.ConnectedComponent) :
      IsConnected (S0 c) :=
    (A.bD4 c).isConnected.image q
      (abw.continuousOn.mono (hsub c))
  have hinj : InjOn q K.space := by
    intro x hx y hy hxy
    have hinv : H.symm ⟨x, hx⟩ = H.symm ⟨y, hy⟩ :=
      Subtype.ext ((hg ⟨x, hx⟩).symm.trans (hxy.trans (hg ⟨y, hy⟩)))
    exact congrArg Subtype.val (H.symm.injective hinv)
  have hdisjoint : Pairwise fun c d => Disjoint (S0 c) (S0 d) := by
    intro c d hcd
    apply disjoint_left.mpr
    rintro x ⟨u, hu, hux⟩ ⟨v, hv, hvx⟩
    have huv := hinj (hsub c hu) (hsub d hv) (hux.trans hvx.symm)
    exact disjoint_left.mp (A.c4W hcd)
      hu (huv.symm ▸ hv)
  have fq : q '' A.space = frontier N := by
    apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      change (g z : X) ∈ frontier N
      rw [← hHB ⟨z, hz⟩]
      exact (HB ⟨z, hz⟩).property
    · intro x hx
      obtain ⟨z, hz⟩ := HB.surjective ⟨x, hx⟩
      exact ⟨z, z.property, (hHB z).symm.trans (congrArg Subtype.val hz)⟩
  have hunion : (⋃ c, S0 c) = frontier N := by
    change (⋃ c, q '' (A.abX c).space) = frontier N
    rw [← image_iUnion, A.eCq, fq]
  obtain ⟨n, pick, hn, aeG, aqt⟩ :=
    rht S0 (fun c => (hcompact c).isClosed)
      hconn hdisjoint hB hF hBF (hunion.trans cW) hFne
  refine ⟨n, pick, fun i => S0 (pick i), hn, fun _ => rfl, aeG,
    fun _ _ hij => hdisjoint (fun h => hij (pick.injective h)), ?_⟩
  intro i
  have hSi : S0 (pick i) ⊆ F :=
    fun _ hx => aeG.subset (mem_iUnion.mpr ⟨i, hx⟩)
  have hPL := abw.restrict_finite (A.abX (pick i))
    (hfinite (pick i)) (hsub (pick i))
  let T := (A.abX (pick i)).space
  let : CompactSpace T := isCompact_iff_compactSpace.mp
    ((A.abX (pick i)).adC (hfinite (pick i)))
  let HC0 : T ≃ q '' T := Equiv.Set.imageOfInjOn q T (hinj.mono (hsub (pick i)))
  have fxm : Qg HC0 :=
    (abw.continuousOn.mono (hsub (pick i))).domRestrict.subtype_mk _
  let HC : T ≃ₜ q '' T := HC0.toHomeomorphOfContinuousClosed fxm fxm.isClosedMap
  exact ⟨hcompact (pick i), hconn (pick i), hSi, aqt i, hPL, HC, fun _ => rfl⟩
end PoincareMT.aY
end
section
open Set
namespace ContinuousAffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem abhS (A : ℝ →ᴬ[ℝ] E) :
    Function.Injective A ∨ ∀ t : ℝ, A t = A 0 := by
  have oA (t : ℝ) : A t = AffineMap.lineMap (A 0) (A 1) t := by
    simpa only [AffineMap.lineMap_apply_module, sub_zero, add_zero, smul_eq_mul,
      mul_one, mul_zero, zero_add]
      using A.apply_lineMap (0 : ℝ) 1 t
  by_cases h : A 0 = A 1
  · right
    intro t
    rw [oA, ← h, AffineMap.lineMap_same_apply]
  · left
    intro t u htu
    apply AffineMap.lineMap_injective ℝ h
    rw [← oA, ← oA]
    exact htu
end ContinuousAffineMap
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qf E]
  (K : SimplicialComplex ℝ E)
theorem abhT
    (hK : K.faces.Finite) (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    (A : ℝ →ᴬ[ℝ] E) (hinj : Function.Injective A)
    {l u : ℝ} (hlu : l < u) (hA : MapsTo A (Icc l u) K.space)
    (hl : A l ∈ K.vertices) (hu : A u ∈ K.vertices) :
    ∃ (n : ℕ) (t : Fin (n + 2) → ℝ), Qm t ∧ t 0 = l ∧
      t (Fin.last (n + 1)) = u ∧ (∀ i, A (t i) ∈ K.vertices) ∧
      ∀ i : Fin (n + 1), ({A (t i.castSucc), A (t i.succ)} : Finset E) ∈ K.faces := by
  classical
  have hfinite : (A ⁻¹' K.vertices ∩ Icc l u).Finite :=
    ((K.asy hK).preimage hinj.injOn).subset inter_subset_left
  let T := hfinite.toFinset
  have hT : (T : Set ℝ) ⊆ Icc l u := fun _ hx => (hfinite.mem_toFinset.mp hx).2
  have hlT : l ∈ T := hfinite.mem_toFinset.mpr ⟨hl, le_rfl, hlu.le⟩
  have huT : u ∈ T := hfinite.mem_toFinset.mpr ⟨hu, hlu.le, le_rfl⟩
  obtain ⟨n, t, ht, ht0, ht1, fuc, o8⟩ := T.iUL hlu hT hlT huT
  have htmem (i : Fin (n + 2)) : t i ∈ T := fuc.subset (mem_range_self i)
  have aeu (i : Fin (n + 2)) : A (t i) ∈ K.vertices :=
    (hfinite.mem_toFinset.mp (htmem i)).1
  refine ⟨n, t, ht, ht0, ht1, aeu, fun i => ?_⟩
  have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
  have hlocal : Icc (t i.castSucc) (t i.succ) ⊆ Icc l u := fun x hx =>
    ⟨(hT (htmem _)).1.trans hx.1, hx.2.trans (hT (htmem _)).2⟩
  have hclosed : A '' Icc (t i.castSucc) (t i.succ) =
      segment ℝ (A (t i.castSucc)) (A (t i.succ)) := by
    rw [← segment_eq_Icc hlt.le]
    exact image_segment ℝ A.toAffineMap _ _
  have hopen : A '' Ioo (t i.castSucc) (t i.succ) =
      openSegment ℝ (A (t i.castSucc)) (A (t i.succ)) := by
    rw [← openSegment_eq_Ioo hlt]
    exact image_openSegment ℝ A.toAffineMap _ _
  apply K.abhU hK hdim (aeu _) (aeu _)
  · rw [← hclosed]
    rintro _ ⟨x, hx, rfl⟩
    exact hA (hlocal hx)
  · apply disjoint_left.mpr
    intro x hx hxv
    obtain ⟨y, hy, rfl⟩ := hopen.symm ▸ hx
    exact disjoint_left.mp (o8 i) hy
      (hfinite.mem_toFinset.mpr ⟨hxv, hlocal ⟨hy.1.le, hy.2.le⟩⟩)
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable (L : Submodule ℤ V2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "pi" => awr (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
def mTv : Set X :=
  univ ×ˢ ((QuotientAddGroup.mk : V2 → V2 ⧸ L.toAddSubgroup) ''
    {y : V2 | 1 < ‖y‖ ∧ ‖y‖ < 2})
theorem abao : IsOpen (mTv L) :=
  isOpen_univ.prod (QuotientAddGroup.isOpenMap_coe _
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)))
theorem f79 :
    eCC ⊆ closedBall (0 : V1) 1 ×ˢ closedBall (0 : V2) 2 :=
  fun _ hx ↦ ⟨hx.1, mem_closedBall_zero_iff.mpr hx.2.2.le⟩
variable {α : Type*}
  {e : α → Qc (lY (Fin 1) (Fin 2) L) V3}
  {h : Qc (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
def aIU : TopologicalSpace.Opens V3 :=
  ⟨(e retained.index).target ∩ (e retained.index).symm ⁻¹' mTv L,
    (e retained.index).symm.continuousOn.isOpen_inter_preimage
      (e retained.index).open_target (abao L)⟩
theorem iQz :
    (aIU L retained : Set V3) ⊆ (e retained.index).target := inter_subset_left
theorem gTw {x : V1 × V2} (hx : x ∈ eCC) :
    (e retained.index).symm (h x) = pi x := by
  rw [← retained.formula x (f79 hx)]
  exact (e retained.index).left_inv (retained.contains x (f79 hx))
theorem kiZ : shell h ⊆ (aIU L retained : Set V3) := by
  rintro z ⟨x, hx, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← retained.formula x (f79 hx)]
    exact (e retained.index).mapsTo (retained.contains x (f79 hx))
  · change (e retained.index).symm (h x) ∈ mTv L
    rw [gTw L retained hx]
    exact ⟨mem_univ _, x.2, hx.2, rfl⟩
theorem b7R : Nonempty (aIU L retained) := by
  let x : source := ⟨(endpoint false, ajf),
    sphere_subset_closedBall (aOb false), ajf.property⟩
  exact ⟨⟨h (coordinates x), kiZ L retained
    ⟨coordinates x, dtY x.property, rfl⟩⟩⟩
def aNW : Set (aIU L retained) :=
  {z | (e retained.index).symm (z : V3) ∈ R}
theorem q0j :
    (Subtype.val : aIU L retained → V3) '' aNW L retained = shell h := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, hve⟩ := y.property.2.2
    let x : V1 × V2 := (((e retained.index).symm y).1, v)
    have hx : x ∈ eCC := ⟨hy.1, hv⟩
    have r8 : pi x = (e retained.index).symm y := Prod.ext rfl hve
    refine ⟨x, hx, ?_⟩
    rw [← retained.formula x (f79 hx), r8]
    exact (e retained.index).right_inv y.property.1
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨h x, kiZ L retained ⟨x, hx, rfl⟩⟩, ?_, rfl⟩
    change (e retained.index).symm (h x) ∈ R
    rw [gTw L retained hx]
    exact ⟨hx.1, mem_univ _⟩
theorem kg9 (he : j3 e R) :
    j3 (fun _ : Unit ↦ (aIU L retained).openPartialHomeomorphSubtypeCoe
      (b7R L retained)) (aNW L retained) :=
  he.ie7 retained.index (aIU L retained)
    (b7R L retained) (iQz L retained)
theorem abae
    (hsource : closedBall (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ h.source)
    (z : aIU L retained) (hz : (z : V3) ∈ shell h) :
    z ∈ frontier (aNW L retained) ↔
      h.symm (z : V3) ∈ frontier (closedBall (0 : V1) 1 ×ˢ (univ : Set V2)) := by
  rw [show frontier (aNW L retained) =
      {y : aIU L retained | (e retained.index).symm (y : V3) ∈ frontier R} from
    kha (e retained.index) (aIU L retained)
      (b7R L retained) (iQz L retained) R]
  obtain ⟨x, hx, hxy⟩ := hz
  change (e retained.index).symm (z : V3) ∈ frontier R ↔ _
  rw [← hxy, gTw L retained hx,
    h.left_inv (eCD h hsource hx)]
  simp only [p7, frontier_prod_univ_eq,
    frontier_closedBall _ one_ne_zero, mem_prod, mem_univ, and_true]
  rfl
end PoincareMT.aY.dO.afx
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "I" => Icc (0 : ℝ) 1
local notation "P2" => (ℝ × ℝ)
theorem aa9Z
    (e₀ e₁ : I ≃ₜ I) (he₀ : e₀.f8) (he₁ : e₁.f8)
    (h₀₀ : (e₀ ⟨0, by norm_num⟩ : ℝ) = 0)
    (h₀₁ : (e₀ ⟨1, by norm_num⟩ : ℝ) = 1)
    (h₁₀ : (e₁ ⟨0, by norm_num⟩ : ℝ) = 0)
    (h₁₁ : (e₁ ⟨1, by norm_num⟩ : ℝ) = 1) :
    ∃ H : (I ×ˢ I : Set P2) ≃ₜ (I ×ˢ I : Set P2), H.f8 ∧
      (∀ t : I, (H ⟨(t, 0), t.property, by norm_num⟩ : P2) = ((e₀ t : ℝ), 0)) ∧
      (∀ t : I, (H ⟨(t, 1), t.property, by norm_num⟩ : P2) = ((e₁ t : ℝ), 1)) ∧
      (∀ t : I, (H ⟨(0, t), by norm_num, t.property⟩ : P2) = (0, (t : ℝ))) ∧
      (∀ t : I, (H ⟨(1, t), by norm_num, t.property⟩ : P2) = (1, (t : ℝ))) := by
  have hI := aa2 zero_lt_one
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ := hI
  have hid : (Homeomorph.refl I).f8 :=
    ⟨id, ⟨K, hK, hKI, K.wY (ContinuousAffineMap.id ℝ ℝ)⟩,
      fun _ ↦ rfl⟩
  have horizontal (c : ℝ) : ∃ j : I ≃ₜ (I ×ˢ {c} : Set P2), j.f8 ∧
      ∀ t : I, (j t : P2) = ((t : ℝ), c) := by
    obtain ⟨j, hj, hv⟩ := hid.mTi c
    refine ⟨j.symm, hj.symm, fun t ↦ Prod.ext ?_ (j.symm t).property.2⟩
    exact (hv (j.symm t)).symm.trans (congrArg Subtype.val (j.apply_symm_apply t))
  have vertical (c : ℝ) : ∃ j : I ≃ₜ ({c} ×ˢ I : Set P2), j.f8 ∧
      ∀ t : I, (j t : P2) = (c, (t : ℝ)) := by
    obtain ⟨j, hj, hv⟩ := hid.mTj c
    refine ⟨j.symm, hj.symm, fun t ↦ Prod.ext (j.symm t).property.1 ?_⟩
    exact (hv (j.symm t)).symm.trans (congrArg Subtype.val (j.apply_symm_apply t))
  obtain ⟨b, hb, hbv⟩ := horizontal 0
  obtain ⟨t, ht, htv⟩ := horizontal 1
  obtain ⟨l, hl, hlv⟩ := vertical 0
  obtain ⟨r, hr, hrv⟩ := vertical 1
  have agg : c8 P2 (I ×ˢ I : Set P2)
      (((I ×ˢ {0}) ∪ (I ×ˢ {1})) ∪ (({0} ×ˢ I) ∪ ({1} ×ˢ I))) := by
    have hh := (aa2 zero_lt_one).prod
      (aa2 zero_lt_one)
    convert hh using 1
    ext z
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  obtain ⟨H, hH, hB, hT, hL, hR⟩ := mSE agg
    (a := (0, 0)) (b := (1, 0)) (c := (0, 1)) (d := (1, 1))
    (e₀.trans b) (e₁.trans t) l r (he₀.trans hb) (he₁.trans ht) hl hr
    ((hbv (e₀ ⟨0, by norm_num⟩)).trans (Prod.ext h₀₀ rfl))
    ((hbv (e₀ ⟨1, by norm_num⟩)).trans (Prod.ext h₀₁ rfl))
    ((htv (e₁ ⟨0, by norm_num⟩)).trans (Prod.ext h₁₀ rfl))
    ((htv (e₁ ⟨1, by norm_num⟩)).trans (Prod.ext h₁₁ rfl))
    (hlv ⟨0, by norm_num⟩) (hlv ⟨1, by norm_num⟩)
    (hrv ⟨0, by norm_num⟩) (hrv ⟨1, by norm_num⟩)
    (by apply disjoint_left.mpr; rintro z ⟨_, hz⟩ ⟨_, hz'⟩; exact zero_ne_one (hz.symm.trans hz'))
    (by apply disjoint_left.mpr; rintro z ⟨hz, _⟩ ⟨hz', _⟩; exact zero_ne_one (hz.symm.trans hz'))
    (by ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_singleton_iff, Prod.mk.injEq]; aesop)
    (by ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_singleton_iff, Prod.mk.injEq]; aesop)
    (by ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_singleton_iff, Prod.mk.injEq]; aesop)
    (by ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_singleton_iff, Prod.mk.injEq]; aesop)
  exact ⟨H, hH, fun x ↦ (hB x).trans (hbv (e₀ x)),
    fun x ↦ (hT x).trans (htv (e₁ x)), fun x ↦ (hL x).trans (hlv x),
    fun x ↦ (hR x).trans (hrv x)⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
open PoincareMT.aY.dO
namespace Geometry.SimplicialComplex
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem abaw
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    (γ : V2 → E) (hγ : fF γ Q2)
    (hinj : InjOn γ Q2) (hγK : MapsTo γ Q2 K.space) :
    ∃ (R B L : SimplicialComplex ℝ E) (n : ℕ) (P : Polygon E (n + 3)),
      R.faces.Finite ∧ R.aqi K ∧ B ≤ R ∧ B.space = A.space ∧
      (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ B.vertices) → s ∈ B.faces) ∧
      L ≤ R ∧ L.space = γ '' Q2 ∧
      (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) ∧
      P.vH ∧ Function.Injective P ∧ P.boundary ℝ = L.space := by
  classical
  obtain ⟨n, P, hPi, hP, hPs⟩ := aK2.brO
    a7i fvl hγ
    bD9.subset (bD9.symm ▸ hinj)
  have aZv : P.boundary ℝ = γ '' Q2 := by rwa [bD9] at hPs
  let C := P.aSn hP
  have hC : C.faces.Finite := P.bew hP
  have hCs : C.space = γ '' Q2 := (P.a69 hP).trans aZv
  let marks : Bool → SimplicialComplex ℝ E := fun b => if b then C else A
  have hmarks (b : Bool) : (marks b).faces.Finite := by
    cases b
    · exact hK.subset hAK
    · exact hC
  have hsub (b : Bool) : (marks b).space ⊆ K.space := by
    cases b
    · exact zV hAK
    · exact hCs.subset.trans (image_subset_iff.mpr hγK)
  obtain ⟨R, M, hR, hRK, hM⟩ :=
    K.b27 hK marks hmarks hsub
  exact ⟨R, M false, M true, n, P, hR, hRK, (hM false).1, (hM false).2.1,
    (hM false).2.2, (hM true).1, (hM true).2.1.trans hCs, (hM true).2.2,
    hP, hPi, aZv.trans ((hM true).2.1.trans hCs).symm⟩
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
open scoped unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
def cwV {E : Type*} [Qd E] {U : Set E}
    (p : I01 ≃ₜ U) : Path (p (0 : unitInterval) : E) (p (1 : unitInterval) : E) where
  toFun t := p t
  continuous_toFun := continuous_subtype_val.comp p.continuous
  source' := rfl
  target' := rfl
theorem q1R
    {E : Type*} [Qa E] [Qb ℝ E]
    {U V : Set E} {a b : E} (_hab : a ≠ b) (hUV : U ∩ V = {a, b})
    (p0 : I01 ≃ₜ U) (p1 : I01 ≃ₜ V)
    (hp0 : p0.f8) (hp1 : p1.f8)
    (bBu : (p0 (0 : unitInterval) : E) = a)
    (bvx : (p0 (1 : unitInterval) : E) = b)
    (bwh : (p1 (0 : unitInterval) : E) = a)
    (bGo : (p1 (1 : unitInterval) : E) = b) :
    ∃ H : Q ≃ₜ (U ∪ V : Set E), H.f8 ∧
      (∀ t : I01, (H (acZ (bNm false t)) : E) = p0 t) ∧
      (∀ t : I01, (H (acZ (bNm true t)) : E) = p1 t) ∧
      ∃ hbase : (H ajf : E) = a,
        ((acZ.map (continuous_subtype_val.comp H.continuous)).cast
          hbase.symm hbase.symm) =
          ((cwV p0).cast bBu.symm bvx.symm).trans
            ((cwV p1).cast bwh.symm bGo.symm).symm := by
  obtain ⟨G, hG, hG0, hG1⟩ := mXo
    mJm hUV (gSd false) (gSd true)
    p0 p1 (q8H false) (q8H true) hp0 hp1
    (by simp) (by simp) (by simp) (by simp) bBu bvx bwh bGo
  let H := (Homeomorph.setCongr mJo.symm).trans G
  have hH : H.f8 := by
    obtain ⟨f, hf, hGf⟩ := hG
    refine ⟨f, ?_, fun x ↦ hGf _⟩
    simpa only [mJo] using hf
  have h0 (t : I01) :
      (H (acZ (bNm false t)) : E) = p0 t := hG0 t
  have h1 (t : I01) :
      (H (acZ (bNm true t)) : E) = p1 t := hG1 t
  have hbase : (H ajf : E) = a := by
    have heq : acZ (bNm false 0) = ajf :=
      Subtype.ext (gSt false)
    simpa only [heq, bBu] using h0 0
  refine ⟨H, hH, h0, h1, hbase, ?_⟩
  apply Path.ext
  funext t
  change (H (acZ t) : E) =
    (((cwV p0).cast bBu.symm bvx.symm).trans
      ((cwV p1).cast bwh.symm bGo.symm).symm) t
  rw [Path.trans_apply]
  split_ifs with ht
  · let s : I01 := ⟨2 * (t : ℝ), ⟨by linarith [t.property.1], by linarith⟩⟩
    have hs : bNm false s = t := by
      apply Subtype.ext
      change (2 * (t : ℝ)) / 2 = (t : ℝ)
      ring
    change (H (acZ t) : E) = p0 s
    rw [← hs]
    exact h0 s
  · let s : I01 := ⟨1 - (2 * (t : ℝ) - 1),
      ⟨by linarith [t.property.2], by linarith⟩⟩
    have hs : bNm true s = t := by
      apply Subtype.ext
      change 1 - (1 - (2 * (t : ℝ) - 1)) / 2 = (t : ℝ)
      ring
    change (H (acZ t) : E) = p1 s
    rw [← hs]
    exact h1 s
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace Homeomorph.f8
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F] {S : Set E} {T : Set F} {c : S ≃ₜ T}
private theorem q8X (hc : c.f8)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (p : S) (hp : (p : E) ∈ interior S) : (c p : F) ∈ interior T := by
  obtain ⟨f, hf, aeh⟩ := hc
  have hinj : InjOn f S := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (c.injective (Subtype.ext
      ((aeh ⟨x, hx⟩).trans (hxy.trans (aeh ⟨y, hy⟩).symm))))
  have hsub : f '' S ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← aeh ⟨x, hx⟩]
    exact (c ⟨x, hx⟩).property
  rw [aeh]
  exact interior_mono hsub (hf.ciM hdim hinj hp)
theorem mVw (hc : c.f8)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (p : S) :
    (c p : F) ∈ interior T ↔ (p : E) ∈ interior S := by
  constructor
  · intro hp
    simpa only [c.symm_apply_apply] using q8X hc.symm hdim.symm (c p) hp
  · exact q8X hc hdim p
theorem mVs (hc : c.f8)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (p : S) :
    (c p : F) ∈ frontier T ↔ (p : E) ∈ frontier S := by
  have hmem := hc.mVw hdim p
  obtain ⟨_, hg, _⟩ := hc.symm
  obtain ⟨_, hf, _⟩ := hc
  rw [frontier, frontier, hf.isCompact.isClosed.closure_eq,
    hg.isCompact.isClosed.closure_eq, mem_sdiff, mem_sdiff,
    and_iff_right (c p).property, and_iff_right p.property]
  exact not_congr hmem
end Homeomorph.f8
end
section
open Set
namespace Polygon
theorem mTM {m n : ℕ}
    (P : Polygon (ℝ × ℝ) (m + 3)) (Q : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (hdisj : Disjoint (P.boundary ℝ) (Q.boundary ℝ)) :
    closure P.inside ⊆ Q.inside ∨ closure Q.inside ⊆ P.inside ∨
      Disjoint (closure P.inside) (closure Q.inside) := by
  rcases P.iPa Q hP amM hQ aOO hdisj
      with hQP | hQP
  · exact Or.inr (Or.inl
      (P.ef8 Q hP amM hQ aOO hQP))
  rcases Q.iPa P hQ aOO hP amM hdisj.symm
      with hPQ | hPQ
  · exact Or.inl
      (Q.ef8 P hQ aOO hP amM hPQ)
  have hsplit : P.inside ⊆ Q.inside ∨ P.inside ⊆ Q.outside := by
    apply (P.q9c hP amM).isPreconnected.subset_or_subset
      (Q.aP6 hQ aOO) (Q.c4H hQ aOO) Q.bjK
    rw [← Q.cwy]
    intro x hx hxb
    exact Set.disjoint_left.mp P.bjK hx (hQP hxb)
  have lU : Disjoint P.inside Q.inside := by
    rcases hsplit with hsub | hsub
    · obtain ⟨x, hxb⟩ := (P.cvZ hP amM).nonempty
      have an3 : x ∈ closure P.inside := by
        rw [← P.aDc hP amM] at hxb
        exact frontier_subset_closure hxb
      have hx := closure_mono hsub an3
      rw [Q.dgE hQ aOO] at hx
      exact (hx (hPQ hxb)).elim
    · exact Set.disjoint_left.mpr fun x hx hy =>
        Set.disjoint_left.mp Q.bjK hy (hsub hx)
  apply Or.inr ∘ Or.inr
  rw [Set.disjoint_iff_inter_eq_empty,
    P.mXH Q hP amM hQ aOO lU]
  exact Set.disjoint_iff_inter_eq_empty.mp hdisj
end Polygon
namespace dO
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem cET {n : ℕ} (P : Polygon E (n + 3))
    (e : E ≃L[ℝ] (ℝ × ℝ))
    (hP : P.vH) (hinj : Function.Injective P)
    {U : Set E} (hU : Convex ℝ U) (hPU : P.boundary ℝ ⊆ U) :
    c8 (ℝ × ℝ) (closure P.inside) (P.boundary ℝ) ∧
      interior (closure P.inside) = P.inside ∧
      frontier (closure P.inside) = P.boundary ℝ ∧
      closure P.inside ⊆ U := by
  let Q := P.aUZ e.toLinearEquiv.toAffineEquiv.toAffineMap
  have hQ := P.cLE hP hinj
    e.toLinearEquiv.toAffineEquiv.toAffineMap
    e.symm.toLinearEquiv.toAffineEquiv.toAffineMap (fun _ _ => e.symm_apply_apply _)
  have hcl : closure Q.inside = e '' closure P.inside := P.c5E e
  have hb : Q.boundary ℝ = e '' P.boundary ℝ := P.bYD _
  have hi : Q.inside = e '' P.inside := P.dZp e
  have hd := (Q.aK1 hQ.2.1 hQ.1).affine_image
    e.symm.toContinuousLinearMap.toContinuousAffineMap e.symm.injective.injOn
  have hball : c8 (ℝ × ℝ) (closure P.inside) (P.boundary ℝ) := by
    simpa only [hcl, hb, image_image, ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, image_id'] using hd
  refine ⟨hball, ?_, ?_, ?_⟩
  · apply e.injective.image_injective
    have hei : e '' interior (closure P.inside) = interior (e '' closure P.inside) :=
      e.toHomeomorph.image_interior _
    rw [hei, ← hcl, ← hi]
    exact Q.bF3 hQ.2.1 hQ.1
  · apply e.injective.image_injective
    have hef : e '' frontier (closure P.inside) = frontier (e '' closure P.inside) :=
      e.toHomeomorph.image_frontier _
    rw [hef, ← hcl, ← hb]
    exact Q.bJb hQ.2.1 hQ.1
  · have aRG : closure Q.inside ⊆ e '' U :=
      Q.c4B hQ.2.1 hQ.1
        (hU.linear_image e.toLinearMap) (by
          rintro _ ⟨i, rfl⟩
          exact ⟨P i, hPU (P.aWK i), rfl⟩)
    intro x hx
    exact e.injective.mem_set_image.mp (aRG (hcl ▸ mem_image_of_mem e hx))
end dO
end
section
open Set Geometry
namespace Polygon
theorem abj2 {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.vH)
    (amM : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    {f : (ℝ × ℝ) → (ℝ × ℝ)}
    (hf : fF f (Icc (-r) r ×ˢ Icc a b))
    (hinj : InjOn f (Ioo (-r) r ×ˢ Ioo a b))
    (mJ : ∀ x ∈ Icc (-r) r ×ˢ Icc a b, f x ∈ P.boundary ℝ ↔ x.1 = 0) :
    Disjoint (f '' (Ioc 0 r ×ˢ Icc a b)) (f '' (Ico (-r) 0 ×ˢ Icc a b)) := by
  let S := Icc (-r) r ×ˢ Icc a b
  let A := Ioc 0 r ×ˢ Icc a b
  let B := Ico (-r) 0 ×ˢ Icc a b
  have hAS : A ⊆ S := fun x hx =>
    ⟨⟨(neg_nonpos.mpr hr.le).trans hx.1.1.le, hx.1.2⟩, hx.2⟩
  have hBS : B ⊆ S := fun x hx =>
    ⟨⟨hx.1.1, hx.1.2.le.trans hr.le⟩, hx.2⟩
  have hA : IsPreconnected (f '' A) :=
    (isPreconnected_Ioc.prod isPreconnected_Icc).image f (hf.continuousOn.mono hAS)
  have hB : IsPreconnected (f '' B) :=
    (isPreconnected_Ico.prod isPreconnected_Icc).image f (hf.continuousOn.mono hBS)
  have hcomp : f '' A ∪ f '' B ⊆ (P.boundary ℝ)ᶜ := by
    rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hy
    · exact hx.1.1.ne' ((mJ x (hAS hx)).mp hy)
    · exact hx.1.2.ne ((mJ x (hBS hx)).mp hy)
  let q : ℝ × ℝ := (0, (a + b) / 2)
  have hq : q ∈ Ioo (-r) r ×ˢ Ioo a b := by
    dsimp [q]
    constructor <;> constructor <;> linarith
  obtain ⟨K, hK, hconv, hqK, hKsub⟩ :=
    (isOpen_Ioo.prod isOpen_Ioo).bYC hq
  have hKS : K.space ⊆ S := fun x hx =>
    ⟨⟨(hKsub hx).1.1.le, (hKsub hx).1.2.le⟩,
      (hKsub hx).2.1.le, (hKsub hx).2.2.le⟩
  have hqU : f q ∈ interior (f '' K.space) :=
    (hf.restrict K hK hKS).kkG hconv rfl
      (hinj.mono hKsub) hqK
  have hqP : f q ∈ P.boundary ℝ :=
    (mJ q (hKS (interior_subset hqK))).mpr rfl
  have hcover : interior (f '' K.space) \ P.boundary ℝ ⊆ f '' A ∪ f '' B := by
    rintro y ⟨hy, hyP⟩
    obtain ⟨x, hxK, rfl⟩ := interior_subset hy
    have hx := hKS hxK
    have hx0 : x.1 ≠ 0 := fun heq => hyP ((mJ x hx).mpr heq)
    rcases lt_or_gt_of_ne hx0 with hn | hp
    · exact Or.inr ⟨x, ⟨⟨hx.1.1, hn⟩, hx.2⟩, rfl⟩
    · exact Or.inl ⟨x, ⟨⟨hp, hx.1.2⟩, hx.2⟩, rfl⟩
  apply Set.disjoint_left.mpr
  intro y hyA hyB
  have hconnected : IsPreconnected (f '' A ∪ f '' B) := hA.union y hyA hyB hB
  have ao6 := hconnected.subset_or_subset (P.aP6 hP amM)
    (P.c4H hP amM) P.bjK
    (hcomp.trans P.cwy.subset)
  rcases ao6 with lU | abY
  · have bH5 : f q ∈ closure P.outside :=
      frontier_subset_closure ((P.iU3 hP amM).symm ▸ hqP)
    obtain ⟨z, hzU, hzO⟩ := mem_closure_iff.mp bH5 _ isOpen_interior hqU
    exact Set.disjoint_left.mp P.bjK
      (lU (hcover ⟨hzU, hzO.1⟩)) hzO
  · have bH5 : f q ∈ closure P.inside :=
      frontier_subset_closure ((P.aDc hP amM).symm ▸ hqP)
    obtain ⟨z, hzU, hzI⟩ := mem_closure_iff.mp bH5 _ isOpen_interior hqU
    exact Set.disjoint_left.mp P.bjK hzI
      (abY (hcover ⟨hzU, hzI.1⟩))
theorem mVh {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.vH)
    (amM : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    {f : (ℝ × ℝ) → (ℝ × ℝ)}
    (hf : fF f (Icc (-r) r ×ˢ Icc a b))
    (hinj : InjOn f (Ioo (-r) r ×ˢ Ioo a b))
    (mJ : ∀ x ∈ Icc (-r) r ×ˢ Icc a b, f x ∈ P.boundary ℝ ↔ x.1 = 0)
    (sign : Bool) (lZ : f (r, a) = f ((if sign then r else -r), b)) :
    sign = true := by
  cases sign with
  | true => rfl
  | false =>
    have hd := P.abj2 hP amM hr hab hf hinj mJ
    apply False.elim
    apply Set.disjoint_left.mp hd (mem_image_of_mem f (show (r, a) ∈
      Ioc 0 r ×ˢ Icc a b from ⟨⟨hr, le_rfl⟩, le_rfl, hab.le⟩))
    rw [lZ]
    exact mem_image_of_mem f (show (-r, b) ∈ Ico (-r) 0 ×ˢ Icc a b from
      ⟨⟨le_rfl, neg_lt_zero.mpr hr⟩, hab.le, le_rfl⟩)
theorem q9q
    {E : Type*} [Qa E] [Qb ℝ E]
    (e : E ≃L[ℝ] (ℝ × ℝ)) {n : ℕ}
    (P : Polygon E (n + 3)) (hP : P.vH)
    (amM : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    {f : (ℝ × ℝ) → E}
    (hf : fF f (Icc (-r) r ×ˢ Icc a b))
    (hinj : InjOn f (Ioo (-r) r ×ˢ Ioo a b))
    (mJ : ∀ x ∈ Icc (-r) r ×ˢ Icc a b, f x ∈ P.boundary ℝ ↔ x.1 = 0)
    (sign : Bool) (lZ : f (r, a) = f ((if sign then r else -r), b)) :
    sign = true := by
  let Q := P.aUZ e.toLinearEquiv.toAffineEquiv.toAffineMap
  have hQ := P.cLE hP amM
    e.toLinearEquiv.toAffineEquiv.toAffineMap
    e.symm.toLinearEquiv.toAffineEquiv.toAffineMap (fun _ _ => e.symm_apply_apply _)
  apply Q.mVh hQ.2.1 hQ.1 hr hab
    (hf.postcomp e.toContinuousLinearMap.toContinuousAffineMap)
    (fun _ hx _ hy hxy => hinj hx hy (e.injective hxy)) ?_ sign (congrArg e lZ)
  intro x hx
  change e (f x) ∈ (P.aUZ _).boundary ℝ ↔ x.1 = 0
  rw [P.bYD]
  exact (e.injective.mem_set_image).trans (mJ x hx)
end Polygon
end
section
open Set
namespace Geometry
theorem e5.q77
    {E F X ι : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F] [Qd X] [T2Space X]
    {e : ι → Qc X F}
    (K K₀ : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {f : E → X} (hf : e5 e f K.space)
    {S : Set E} (hsource : K.space = K₀.space ∪ S)
    (Q : Qc X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target)
    (hfree : ∀ x ∈ S, x ∉ K₀.space → Q (f x) ∈ interior J.space) :
    ∃ P P₀ : SimplicialComplex ℝ F,
      P.faces.Finite ∧ P₀.faces.Finite ∧
      P.space = Q '' (f '' K.space ∩ Q.source) ∩ J.space ∧
      P₀.space = Q '' (f '' K₀.space ∩ Q.source) ∩ J.space ∧
      P₀.space ⊆ P.space ∧ P.space ⊆ J.space ∧
      P.space ∩ frontier J.space ⊆ P₀.space := by
  have brl : K₀.space ⊆ K.space := SimplicialComplex.zV hK₀
  have gVl : K₀.faces.Finite := hK.subset hK₀
  have hf₀ := hf.restrict_finite K₀ gVl brl
  obtain ⟨P, hP, hPs⟩ := hf.gRM K hK Q hQ J hJ hJQ
  obtain ⟨P₀, hP₀, a55⟩ :=
    hf₀.gRM K₀ gVl Q hQ J hJ hJQ
  refine ⟨P, P₀, hP, hP₀, hPs, a55, ?_, hPs.subset.trans inter_subset_right, ?_⟩
  · rw [a55, hPs]
    exact inter_subset_inter_left _ (image_mono (inter_subset_inter_left _
      (image_mono brl)))
  · intro z hz
    obtain ⟨⟨y, ⟨⟨x, hx, rfl⟩, hfx⟩, rfl⟩, hzJ⟩ := hPs.subset hz.1
    have hx₀ : x ∈ K₀.space := by
      by_contra hn
      have hxS : x ∈ S := (hsource.subset hx).resolve_left hn
      exact hz.2.2 (hfree x hxS hn)
    exact a55.symm.subset ⟨⟨f x, ⟨mem_image_of_mem f hx₀, hfx⟩, rfl⟩, hzJ⟩
end Geometry
namespace OpenPartialHomeomorph
theorem mV6
    {E X : Type*} [Qd E] [Qd X]
    (Q : Qc E X) {C P : Set E} {T : Set X} {g : X → X}
    (hCQ : C ⊆ Q.source)
    (hP : P = Q.symm '' (T ∩ Q.target) ∩ C)
    (nT : EqOn g id (Q '' P)) (hout : EqOn g id (Q '' C)ᶜ) :
    EqOn g id T := by
  intro x hx
  by_cases hxC : x ∈ Q '' C
  · obtain ⟨z, hz, rfl⟩ := hxC
    have hzP : z ∈ P := hP.symm.subset
      ⟨⟨Q z, ⟨hx, Q.map_source (hCQ hz)⟩, Q.left_inv (hCQ hz)⟩, hz⟩
    exact nT (mem_image_of_mem Q hzP)
  · exact hout hxC
end OpenPartialHomeomorph
end
section
open Set
namespace Geometry
theorem e5.egd
    {E F X ι : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F] [Qd X] [T2Space X]
    {e : ι → Qc X F}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space) (hinj : InjOn f K.space)
    (Q : Qc X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite) (hJQ : J.space ⊆ Q.target) :
    ∃ (L : SimplicialComplex ℝ F) (g : F → E), L.faces.Finite ∧
      L.space = Q '' (f '' K.space ∩ Q.source) ∩ J.space ∧
      fF g L.space ∧ MapsTo g L.space K.space ∧
      (∀ w ∈ L.space, f (g w) ∈ Q.source ∧ Q (f (g w)) = w) ∧
      ∀ x ∈ K.space, f x ∈ Q.source → Q (f x) ∈ J.space → g (Q (f x)) = x := by
  let : CompactSpace K.space :=
    isCompact_iff_compactSpace.mp (K.adC hK)
  let A : Set K.space := (fun x => f x) ⁻¹' (Q.symm '' J.space)
  let O : Set K.space := (fun x => f x) ⁻¹' Q.source
  have hcompact : Qe (Q.symm '' J.space) :=
    (J.adC hJ).image_of_continuousOn
      (Q.symm.continuousOn.mono hJQ)
  have hA : Qe A :=
    (hcompact.isClosed.preimage hf.continuousOn.domRestrict).isCompact
  have hO : IsOpen O := Q.open_source.preimage hf.continuousOn.domRestrict
  have hAO : A ⊆ O := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hx
    change Q.symm y = f x at heq
    change f x ∈ Q.source
    rw [← heq]
    exact Q.map_target (hJQ hy)
  obtain ⟨N, V, hN, hNK, _, hAV, hVN, hNO⟩ :=
    K.kdB hK hA hO hAO
  have hNQ : MapsTo f N.space Q.source := by
    intro x hx
    exact hNO (show (⟨x, hNK hx⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hx)
  have hsource {x : E} (hx : x ∈ K.space) (hfx : f x ∈ Q.source)
      (jU : Q (f x) ∈ J.space) : x ∈ N.space := by
    have hxA : (⟨x, hx⟩ : K.space) ∈ A := ⟨Q (f x), jU, Q.left_inv hfx⟩
    exact hVN (mem_image_of_mem Subtype.val (hAV hxA))
  have hfN := hf.restrict_finite N hN hNK
  have aae := hfN.c4F N hN Q hQ hNQ
  have abhC : InjOn (Q ∘ f) N.space := by
    intro x hx y hy heq
    exact hinj (hNK hx) (hNK hy) (Q.injOn (hNQ hx) (hNQ hy) heq)
  obtain ⟨H, hH, anh⟩ := aae.akI abhC
  obtain ⟨g, hg, ag6⟩ := hH.symm
  have hleft {x : E} (hx : x ∈ N.space) : g (Q (f x)) = x := by
    have h := ag6 (H ⟨x, hx⟩)
    rw [H.symm_apply_apply] at h
    change x = g ((H ⟨x, hx⟩ : F)) at h
    rw [anh] at h
    exact h.symm
  obtain ⟨L, hL, hLs⟩ := hf.gRM K hK Q hQ J hJ hJQ
  have hsub : L.space ⊆ (Q ∘ f) '' N.space := by
    intro w hw
    rw [hLs] at hw
    obtain ⟨⟨y, ⟨⟨x, hx, rfl⟩, hfx⟩, rfl⟩, jU⟩ := hw
    exact ⟨x, hsource hx hfx jU, rfl⟩
  refine ⟨L, g, hL, hLs, hg.restrict L hL hsub, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := hsub hw
    change g (Q (f x)) ∈ K.space
    rw [hleft hx]
    exact hNK hx
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := hsub hw
    change f (g (Q (f x))) ∈ Q.source ∧ Q (f (g (Q (f x)))) = Q (f x)
    rw [hleft hx]
    exact ⟨hNQ hx, rfl⟩
  · intro x hx hfx jU
    exact hleft (hsource hx hfx jU)
end Geometry
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qf E] [Qd X]
theorem abhv
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card < 3)
    {p : E} (hps : p ∈ s) (ah0 : (g p : X) ∉ frontier R)
    (B : Qc X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (wD : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    IsConnected (K.aaQ s).space := by
  classical
  have hp : p ∈ K.vertices := K.down_closed hs
    (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  let a : E → V3 := fun z => B (g z)
  let S := K.jZ p
  have hsS : s ∈ S.faces := ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  have hpS : p ∈ S.space := S.subset_space hsS hps
  obtain ⟨hinj, V, hV, hpV, hcase⟩ :=
    kdA K hK H g hg hp B hsource wD
  have hint : a p ∈ interior (a '' S.space) := by
    rcases hcase with lU | ⟨ell, v, hv, amm, kF, cW⟩
    · exact interior_maximal lU hV hpV
    · have hnonneg : 0 ≤ ell (a p) := kF (mem_image_of_mem a hpS)
      have hne : ell (a p) ≠ 0 := fun h => ah0 ((cW p hpS).mpr h)
      have hpos : 0 < ell (a p) := lt_of_le_of_ne hnonneg (Ne.symm hne)
      exact interior_maximal
        (fun z hz => amm ⟨hz.1, (show 0 < ell z from hz.2).le⟩)
        (hV.inter (isOpen_lt continuous_const ell.continuous)) ⟨hpV, hpos⟩
  let J := n8.afc hinj
  have hS : S.faces.Finite := hK.subset (fun _ ht => ht.1)
  have hJ : J.faces.Finite := n8.apx hinj hS
  have hsJ : s.image a ∈ J.faces :=
    (n8.aNm hinj (S.subset_space hsS)).mpr hsS
  have dtr : (s.image a).card = s.card :=
    Finset.card_image_iff.mpr (hinj.mono (S.subset_space hsS))
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨p, hps⟩
  have hdim : Module.finrank ℝ (affineSpan ℝ (s.image a : Set V3)).direction =
      s.card - 1 := J.bzb hsJ (by omega)
  have hcodim : Module.finrank ℝ (affineSpan ℝ (s.image a : Set V3)).direction + 1 <
      Module.finrank ℝ V3 := by
    have e0l : Module.finrank ℝ V3 = 3 := by simp
    rw [hdim, e0l]
    omega
  have cEc : a p ∈ interior J.space := by
    rw [n8.akX hinj]
    exact hint
  have ace := J.kkr hJ hsJ hcodim
    ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), cEc⟩
  have iUE := n8.iN0 hinj hS hsS ace
  have hSl : S.aaQ s = K.aaQ s := by
    change (K.jZ p).aaQ s = K.aaQ s
    rw [← K.bUL]
    exact K.coZ (Finset.singleton_subset_iff.mpr hps)
  rwa [hSl] at iUE
theorem abhw
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {s : Finset E} (hs : s ∈ K.faces)
    (cQN : ∀ q ∈ s, (g q : X) ∈ frontier R)
    {p : E} (hps : p ∈ s) (B : Qc X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (wD : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    IsConnected (K.aaQ s).space := by
  classical
  have hp : p ∈ K.vertices := K.down_closed hs
    (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  let a : E → V3 := fun z => B (g z)
  let S := K.jZ p
  have hsS : s ∈ S.faces := ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  have hpS : p ∈ S.space := S.subset_space hsS hps
  rcases wD with hinterior | ⟨ell, v, hv, kF⟩
  · exact False.elim ((cQN p hps).2
      (interior_maximal hinterior B.open_source (hsource hpS)))
  obtain ⟨hinj, O, hO, hpO, hOB, hOR⟩ :=
    K.gRz hK H g hg hp B hsource
  let J := n8.afc hinj
  have hS : S.faces.Finite := hK.subset (fun _ ht => ht.1)
  have hJ : J.faces.Finite := n8.apx hinj hS
  have hsJ : s.image a ∈ J.faces :=
    (n8.aNm hinj (S.subset_space hsS)).mpr hsS
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    exact zero_ne_one hval
  have cW := B.aN7 ell hell kF
  have hzero : ∀ z ∈ affineSpan ℝ (s.image a : Set V3), ell z = 0 := by
    have crn : EqOn ell.toAffineMap (AffineMap.const ℝ V3 0) (s.image a : Set V3) := by
      rintro z hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      exact (cW.apply_mem_iff (hsource (S.subset_space hsS hq))).mpr (cQN q hq)
    exact fun z hz => AffineMap.eqOn_affineSpan crn hz
  have ace : IsConnected (J.aaQ (s.image a)).space := by
    apply J.mG1 hJ hsJ ell hell
      (V := B '' O)
    · rw [n8.akX hinj]
      rintro _ ⟨z, hz, rfl⟩
      exact (kF (g z) (hsource hz)).mp (g z).property
    · exact hzero
    · exact B.isOpen_image_of_subset_source hO hOB
    · rw [n8.akX hinj]
      rintro z ⟨⟨x, xQ, rfl⟩, e0g⟩
      obtain ⟨y, hy, hyx⟩ := hOR ⟨xQ, (kF x (hOB xQ)).mpr e0g⟩
      exact ⟨y, hy, congrArg B hyx⟩
    · exact ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩),
        mem_image_of_mem B hpO⟩
  have iUE := n8.iN0 hinj hS hsS ace
  have hSl : S.aaQ s = K.aaQ s := by
    change (K.jZ p).aaQ s = K.aaQ s
    rw [← K.bUL]
    exact K.coZ (Finset.singleton_subset_iff.mpr hps)
  rwa [hSl] at iUE
theorem mNz
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A : SimplicialComplex ℝ E) (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (fq : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qc X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    ∀ s ∈ K.faces, s.card < 3 → IsConnected (K.aaQ s).space := by
  intro s hs hscard
  by_cases hsA : s ∈ A.faces
  · obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
    have hp : p ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
    obtain ⟨B, hsource, n8, wD⟩ := ac6 p hp
    exact abhw K hK H g hg hs
      (fun q hq => (fq q (K.subset_space hs hq)).mpr (A.subset_space hsA hq))
      hps B hsource n8 wD
  · obtain ⟨p, hps, hpA⟩ :=
      SimplicialComplex.gRA hAK kL hs hsA
    have hp : p ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
    obtain ⟨B, hsource, n8, wD⟩ := ac6 p hp
    exact abhv K hK H g hg hs hscard hps
      (fun h => hpA ((fq p (K.subset_space hs hps)).mp h)) B hsource n8 wD
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
def cMl (t : I01) : source := ⟨(t, -1), t.property, by norm_num⟩
def cMm (t : I01) : source := ⟨(t, 1), t.property, by norm_num⟩
theorem iRP : Function.Injective cMl := by
  intro s t h
  exact Subtype.ext (congrArg (fun x : source ↦ x.val.1) h)
theorem iRQ : Function.Injective cMm := by
  intro s t h
  exact Subtype.ext (congrArg (fun x : source ↦ x.val.1) h)
theorem e2x
    {E X : Type*} {S A B0 B1 W0 W1 : Set E} {f : E → X} {U : Set X}
    (kL : S ∩ f ⁻¹' U = B0 ∪ B1) (hAS : A ⊆ S)
    (h0 : A ∩ B0 = W0) (h1 : A ∩ B1 = W1) :
    A ∩ f ⁻¹' U = W0 ∪ W1 := by
  calc
    A ∩ f ⁻¹' U = A ∩ (S ∩ f ⁻¹' U) := by rw [← inter_assoc, inter_eq_left.mpr hAS]
    _ = A ∩ (B0 ∪ B1) := by rw [kL]
    _ = W0 ∪ W1 := by rw [inter_union_distrib_left, h0, h1]
theorem gUb {X : Type*} {τ : C3 → X}
    (hτ : InjOn τ iG) {b : ℝ} (hb : b ≤ 1) (positive : Bool) :
    Function.Injective (fun p : source ↦ τ (strip b positive p)) ∧
      Function.Injective (fun p : source ↦ τ (alternate b positive p)) := by
  constructor
  · intro p q h
    exact Subtype.ext ((mRA b positive).1.injective
      (hτ ((b3q hb positive).1 p.property)
        ((b3q hb positive).1 q.property) h))
  · intro p q h
    exact Subtype.ext ((mRA b positive).2.injective
      (hτ ((b3q hb positive).2 p.property)
        ((b3q hb positive).2 q.property) h))
theorem mRB {X : Type*} {τ : C3 → X}
    (hτ : InjOn τ iG) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    Disjoint (range (fun p : source ↦ τ (alternate b false p)))
      (range (fun p : source ↦ τ (alternate b true p))) := by
  apply disjoint_left.mpr
  rintro z ⟨p, rfl⟩ ⟨q, hq⟩
  have heq := hτ ((b3q hb1 true).2 q.property)
    ((b3q hb1 false).2 p.property) hq
  exact disjoint_left.mp (aa5d hb0).2.2 ⟨q, rfl⟩ ⟨p, heq.symm⟩
theorem kh6
    {E X Y : Type*} {A : Set E} {f : E → X} {τ : C3 → X}
    {r : Y → C3} {p : I01 → E} {arm : I01 → Y}
    (hpre : A ∩ f ⁻¹' (τ '' iG) = range p)
    (hr : ∀ y, r y ∈ iG) (hinj : Function.Injective (τ ∘ r))
    (harm : Function.Injective arm) (hp : ∀ t, f (p t) = τ (r (arm t)))
    (x : A) (y : Y) : f x = τ (r y) ↔
    ∃! t : I01, (x : E) = p t ∧ y = arm t := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := hpre.subset ⟨x.property, ⟨r y, hr y, h.symm⟩⟩
    have hy : arm t = y := hinj ((hp t).symm.trans ((congrArg f ht).trans h))
    exact ⟨t, ⟨ht.symm, hy.symm⟩, fun u hu ↦ harm (hu.2.symm.trans hy.symm)⟩
  · rintro ⟨t, ht, _⟩
    rw [ht.1, ht.2, hp]
theorem kh7
    {E X Y Y' : Type*} {A : Set E} {f : E → X} {τ : C3 → X}
    {r : Y → C3} {r' : Y' → C3} {p q : I01 → E}
    {arm : I01 → Y} {iRR : I01 → Y'}
    (hpre : A ∩ f ⁻¹' (τ '' iG) = range p ∪ range q)
    (hr : ∀ y, r y ∈ iG) (hinj : Function.Injective (τ ∘ r))
    (harm : Function.Injective arm) (hp : ∀ t, f (p t) = τ (r (arm t)))
    (hq : ∀ t, f (q t) = τ (r' (iRR t)))
    (hdisj : Disjoint (range (τ ∘ r)) (range (τ ∘ r')))
    (x : A) (y : Y) : f x = τ (r y) ↔
    ∃! t : I01, (x : E) = p t ∧ y = arm t := by
  constructor
  · intro h
    rcases hpre.subset ⟨x.property, ⟨r y, hr y, h.symm⟩⟩ with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hy : arm t = y := hinj ((hp t).symm.trans ((congrArg f ht).trans h))
      exact ⟨t, ⟨ht.symm, hy.symm⟩, fun u hu ↦ harm (hu.2.symm.trans hy.symm)⟩
    · exact False.elim (disjoint_left.mp hdisj ⟨y, rfl⟩
        ⟨iRR t, (hq t).symm.trans ((congrArg f ht).trans h)⟩)
  · rintro ⟨t, ht, _⟩
    rw [ht.1, ht.2, hp]
theorem kh8
    {E X Y Y' : Type*} {A : Set E} {f : E → X} {τ : C3 → X}
    {r : Y → C3} {r' : Y' → C3} {q : I01 → E} {iRR : I01 → Y'}
    (hpre : A ∩ f ⁻¹' (τ '' iG) = range q) (hr : ∀ y, r y ∈ iG)
    (hq : ∀ t, f (q t) = τ (r' (iRR t)))
    (hdisj : Disjoint (range (τ ∘ r)) (range (τ ∘ r')))
    (x : A) (y : Y) : f x ≠ τ (r y) := by
  intro h
  obtain ⟨t, ht⟩ := hpre.subset ⟨x.property, ⟨r y, hr y, h.symm⟩⟩
  exact disjoint_left.mp hdisj ⟨y, rfl⟩
    ⟨iRR t, (hq t).symm.trans ((congrArg f ht).trans h)⟩
end PoincareMT.aY.dO.aef
end
section
open Set
namespace PoincareMT.aY.dO
theorem abpT
    {E I : Type*} [Qd E] {S G A M C B0 B1 : Set E}
    (U : I → Set E) (a b : I)
    (hA : IsClosed A) (hM : IsClosed M) (hC : IsClosed C)
    (hAM : Disjoint A M) (hMC : Disjoint M C) (hAC : Disjoint A C)
    (hcover : ((A ∪ M) ∪ C) ∪ (B0 ∪ B1) = S)
    (hG : ⋃ i, U i = G) (hGS : G ⊆ S)
    (hconn : ∀ i, IsConnected (U i))
    (hdisj : Pairwise (fun i l ↦ Disjoint (U i) (U l)))
    (aa9 : G ∩ (B0 ∪ B1) ⊆ U a ∪ U b)
    (ha : Disjoint (U a) ((A ∪ M) ∪ C))
    (hb : Disjoint (U b) ((A ∪ M) ∪ C)) :
    (∀ i, U i ⊆ A ∪ C ∨ Disjoint (U i) (A ∪ C)) ∧
      (∀ i, U i ⊆ (A ∪ M) ∪ C ∨ Disjoint (U i) ((A ∪ M) ∪ C)) := by
  have hsub (i : I) : U i ⊆ G := by
    rw [← hG]
    exact subset_iUnion U i
  have cQ : A ∪ C ⊆ (A ∪ M) ∪ C := by
    rintro x (hx | hx)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
  have hcases (i : I) :
      (Disjoint (U i) ((A ∪ M) ∪ C)) ∨
      ((U i ⊆ A ∧ Disjoint (U i) M ∧ Disjoint (U i) C) ∨
        (U i ⊆ M ∧ Disjoint (U i) A ∧ Disjoint (U i) C) ∨
        (U i ⊆ C ∧ Disjoint (U i) A ∧ Disjoint (U i) M)) := by
    by_cases hia : i = a
    · subst i
      exact Or.inl ha
    by_cases hib : i = b
    · subst i
      exact Or.inl hb
    have hoff : Disjoint (U i) (B0 ∪ B1) := by
      apply disjoint_left.mpr
      intro x hx hxB
      rcases aa9 ⟨hsub i hx, hxB⟩ with hxa | hxb
      · exact disjoint_left.mp (hdisj hia) hx hxa
      · exact disjoint_left.mp (hdisj hib) hx hxb
    exact Or.inr (abpK hA hM hC hAM hMC hAC
      hcover (hconn i) ((hsub i).trans hGS) hoff)
  constructor
  · intro i
    rcases hcases i with h | ⟨h, _, _⟩ | ⟨_, hA', hC'⟩ | ⟨h, _, _⟩
    · exact Or.inr (h.mono_right cQ)
    · exact Or.inl (h.trans subset_union_left)
    · exact Or.inr (disjoint_union_right.mpr ⟨hA', hC'⟩)
    · exact Or.inl (h.trans subset_union_right)
  · intro i
    rcases hcases i with h | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact Or.inr h
    · exact Or.inl (h.trans (subset_union_left.trans subset_union_left))
    · exact Or.inl (h.trans (subset_union_right.trans subset_union_left))
    · exact Or.inl (h.trans subset_union_right)
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry
theorem e5.abpm
    {E F X ι : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F] [Qd X]
    {e : ι → Qc X F}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    (x y : K.space) (hxy : f x = f y) (hne : x ≠ y) :
    ∃ (L : SimplicialComplex ℝ (E × E)) (W : Set (K.space × K.space)),
      L.faces.Finite ∧ IsOpen W ∧ (x, y) ∈ W ∧
      L.space ⊆ {z | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧
        f z.1 = f z.2 ∧ z.1 ≠ z.2} ∧
      ∀ z ∈ W, f z.1 = f z.2 → ((z.1 : E), (z.2 : E)) ∈ L.space := by
  obtain ⟨i, N, V, _, _, _, hxV, hVN, hNi, _⟩ := hf.coordinates x
  have hxi : f x ∈ (e i).source := hNi (hVN (mem_image_of_mem Subtype.val hxV))
  have hyi : f y ∈ (e i).source := hxy ▸ hxi
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
    t2_separation (show (x : E) ≠ (y : E) from fun h => hne (Subtype.ext h))
  let O : Set K.space := (fun z => f z) ⁻¹' (e i).source
  have hO : IsOpen O := (e i).open_source.preimage hf.continuousOn.domRestrict
  obtain ⟨P, W₁, hP, hPK, hW₁, mnD, hW₁P, hPO⟩ :=
    K.a7f hK x
      ((hU.preimage continuous_subtype_val).inter hO) ⟨hxU, hxi⟩
  obtain ⟨Q, W₂, hQ, hQK, hW₂, hyW₂, hW₂Q, hQO⟩ :=
    K.a7f hK y
      ((hV.preimage continuous_subtype_val).inter hO) ⟨hyV, hyi⟩
  have bam {z : E} (hz : z ∈ P.space) : z ∈ U ∧ f z ∈ (e i).source :=
    hPO (show (⟨z, hPK hz⟩ : K.space) ∈ Subtype.val ⁻¹' P.space from hz)
  have b1h {z : E} (hz : z ∈ Q.space) : z ∈ V ∧ f z ∈ (e i).source :=
    hQO (show (⟨z, hQK hz⟩ : K.space) ∈ Subtype.val ⁻¹' Q.space from hz)
  have abpq := hf.restrict_finite P hP hPK
  have hfP := abpq.c4F P hP (e i)
      (fun k => he k i) (fun z hz => (bam hz).2)
  have abpr := hf.restrict_finite Q hQ hQK
  have hfQ := abpr.c4F Q hQ (e i)
      (fun k => he k i) (fun z hz => (b1h hz).2)
  obtain ⟨L, hL, hLs⟩ := hfP.q09 hfQ
  refine ⟨L, W₁ ×ˢ W₂, hL, hW₁.prod hW₂, ⟨mnD, hyW₂⟩, ?_, ?_⟩
  · intro z hz
    rw [hLs] at hz
    refine ⟨hPK hz.1, hQK hz.2.1,
      (e i).injOn (bam hz.1).2 (b1h hz.2.1).2 hz.2.2, ?_⟩
    intro heq
    exact Set.disjoint_left.mp hUV (bam hz.1).1
      (heq.symm ▸ (b1h hz.2.1).1)
  · intro z hz heq
    rw [hLs]
    exact ⟨hW₁P (mem_image_of_mem Subtype.val hz.1),
      hW₂Q (mem_image_of_mem Subtype.val hz.2), congrArg (e i) heq⟩
end Geometry
end
section
open Set Geometry
namespace ContinuousLinearMap
local notation "V2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem abpv
    {u v : V2} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ t : ℝ, 0 < t → u ≠ t • v) :
    ∃ H : C3 ≃ₜ C3,
      H.toOpenPartialHomeomorph ∈ jz C3 ∧ H 0 = 0 ∧
      (∀ x : C3, (H x).2 = x.2) ∧
      ∀ x : C3,
        ((∃ t : ℝ, 0 ≤ t ∧ x.1 = t • u) ∨
          (∃ t : ℝ, 0 ≤ t ∧ x.1 = t • v)) ↔ (H x).1.1 = 0 := by
  obtain ⟨w, F, hw, akw, avB, mZq, mZr⟩ :=
    abh0 hu hv hne
  let P := (Submodule.span ℝ ({w} : Set V2)).toAffineSubspace
  have hdim : Module.finrank ℝ P.direction + 1 = Module.finrank ℝ V2 := by
    have hdir : P.direction = Submodule.span ℝ ({w} : Set V2) :=
      Submodule.toAffineSubspace_direction _
    rw [hdir, finrank_span_singleton hw]
    simp only [Module.finrank_prod, Module.finrank_self]
  have hzero : (0 : V2) ∈ P := Submodule.zero_mem _
  obtain ⟨ell, hell, oW⟩ := P.mOk hdim hzero
  have w8 (x : V2) : (∃ t : ℝ, x = t • w) ↔ ell x = 0 := by
    have hx : x ∈ P ↔ ell x = 0 := by simpa only [sub_zero] using oW x
    rw [← hx]
    change (∃ t : ℝ, x = t • w) ↔ x ∈ Submodule.span ℝ {w}
    simp only [Submodule.mem_span_singleton, eq_comm]
  have hnonzero : ∃ x : V2, ell x ≠ 0 := by
    by_contra h
    apply hell
    apply LinearMap.ext
    intro x
    by_contra hx
    exact h ⟨x, hx⟩
  let B : C3 →ₗ[ℝ] ℝ := ell.comp (LinearMap.fst ℝ V2 ℝ)
  have hB : ∃ x : C3, x.2 = 0 ∧ B x ≠ 0 := by
    obtain ⟨x, hx⟩ := hnonzero
    exact ⟨(x, 0), rfl, hx⟩
  obtain ⟨e, c63, abpy⟩ := B.rcn hB
  let A := e.toAffineEquiv.toContinuousAffineEquiv
  let H := F.trans A.symm.toHomeomorph
  have yI (x : C3) : H x = e.symm (F x) := rfl
  have hF : k7 F univ ∧
      k7 F.symm univ := akw
  have apQ : H.toOpenPartialHomeomorph ∈ jz C3 := by
    constructor
    · change k7 (A.symm ∘ F) univ
      simpa only [preimage_univ, inter_univ,
        ContinuousAffineEquiv.coe_toContinuousAffineMap] using
        (adV A.symm.toContinuousAffineMap isOpen_univ).comp hF.1
    · change k7 (F.symm ∘ A) univ
      simpa only [preimage_univ, inter_univ,
        ContinuousAffineEquiv.coe_toContinuousAffineMap] using hF.2.comp
        (adV A.toContinuousAffineMap isOpen_univ)
  refine ⟨H, apQ, ?_, ?_, ?_⟩
  · rw [yI, avB, map_zero]
  · intro x
    have h := abpy (e.symm (F x))
    rw [e.apply_symm_apply] at h
    exact h.symm.trans (mZq x)
  · intro x
    have h : ell (F x).1 = (H x).1.1 := by
      rw [yI]
      have h := c63 (e.symm (F x))
      rw [e.apply_symm_apply] at h
      exact h
    exact (mZr x).trans ((w8 (F x).1).trans (by rw [h]))
end ContinuousLinearMap
end
section
open Set Metric Geometry Topology Filter unitInterval
open scoped Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem iQL (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (hzero : (0 : V3) ∈ K.vertices) (ell : V3 →ₗ[ℝ] ℝ)
    (H : Qc V3 C3) (hsource : (0 : V3) ∈ H.source)
    (hcenter : H 0 = 0) (yQ : k7 H.symm H.target)
    (adi : ∀ x ∈ H.source, x ∈ K.space ∩ {z | ell z = 0} ↔
      (H x).1.1 = 0 ∧ (H x).2 = 0) :
    ((K.link 0).space ∩ {x | ell x = 0}).ncard = 2 := by
  have htarget : (0 : C3) ∈ H.target := hcenter ▸ H.map_source hsource
  have mQc : H.symm 0 = 0 := by
    rw [← hcenter]
    exact H.left_inv hsource
  obtain ⟨N, hN, dbS, hNH, aa2G⟩ := yQ 0 htarget
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 dbS
  let d := r / 2
  have hd : 0 < d := half_pos hr
  have hdr : d < r := half_lt_self hr
  let axis : ℝ →L[ℝ] C3 :=
    { toLinearMap :=
        { toFun := fun z => ((0, z), 0)
          map_add' := by intros; ext <;> simp
          map_smul' := by intros; ext <;> simp }
      cont := by fun_prop }
  have hnorm (z : ℝ) : ‖axis z‖ = |z| := by
    simp [axis, Prod.norm_def, Real.norm_eq_abs]
  have small (k : ℝ) (hk : |k| = d) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      axis (k * u) ∈ N.space := by
    apply interior_subset (hball ?_)
    rw [mem_ball, dist_zero_right, hnorm, abs_mul, hk, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right hd.le hu.2).trans_lt hdr
  have initial (k : ℝ) (hk : |k| = d) :
      ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ v : V3, v ≠ 0 ∧
        ∀ u ∈ Icc (0 : ℝ) 1,
          u • v ∈ H.source ∧ H (u • v) = axis (k * δ * u) := by
    let a : ℝ →ᴬ[ℝ] C3 :=
      axis.toContinuousAffineMap.comp (k • ContinuousAffineMap.id ℝ ℝ)
    have ha : MapsTo a (Icc (0 : ℝ) 1) N.space := fun _ hu => small k hk hu
    obtain ⟨δ, hδ, A, hA⟩ :=
      (aa2G.afb hN).khH a ha
    have hA0 : A 0 = 0 := by
      have h := hA ⟨le_rfl, hδ.1.le⟩
      change H.symm (axis (k * 0)) = A 0 at h
      rw [mul_zero, map_zero, mQc] at h
      exact h.symm
    have hlin (u : ℝ) : A u = u • A 1 := by
      have h := A.toAffineMap.apply_lineMap (0 : ℝ) 1 u
      change A (AffineMap.lineMap 0 1 u) = AffineMap.lineMap (A 0) (A 1) u at h
      simpa [AffineMap.lineMap_apply_ring', AffineMap.lineMap_apply_module', hA0] using h
    let v := δ • A 1
    have hmap (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        u • v ∈ H.source ∧ H (u • v) = axis (k * δ * u) := by
      have hdu : δ * u ∈ Icc (0 : ℝ) δ :=
        ⟨mul_nonneg hδ.1.le hu.1, mul_le_of_le_one_right hδ.1.le hu.2⟩
      have hdu1 : δ * u ∈ Icc (0 : ℝ) 1 := ⟨hdu.1, hdu.2.trans hδ.2⟩
      have hval : H.symm (axis (k * δ * u)) = u • v := by
        have h := (hA hdu).trans (hlin (δ * u))
        change H.symm (axis (k * (δ * u))) = (δ * u) • A 1 at h
        simpa only [v, smul_smul, mul_assoc, mul_comm δ u] using h
      have hpoint : axis (k * δ * u) ∈ H.target := by
        apply hNH
        simpa only [mul_assoc] using small k hk hdu1
      exact ⟨hval ▸ H.map_target hpoint, by rw [← hval]; exact H.right_inv hpoint⟩
    have hv : v ≠ 0 := by
      intro hv0
      have h := (hmap 1 (by simp)).2
      rw [one_smul, hv0, hcenter, mul_one] at h
      have hkδ : k * δ = 0 := (congrArg (fun x : C3 => x.1.2) h).symm
      have hk0 : k ≠ 0 := by
        intro hk0
        have hd0 : d = 0 := by simpa only [hk0, abs_zero] using hk.symm
        exact hd.ne' hd0
      exact (mul_ne_zero hk0 hδ.1.ne') hkδ
    exact ⟨δ, hδ, v, hv, hmap⟩
  obtain ⟨a, ha, u, hu, aeB⟩ := initial d (abs_of_pos hd)
  obtain ⟨b, hb, v, hv, aec⟩ := initial (-d) (by rw [abs_neg, abs_of_pos hd])
  have hda : 0 < d * a := mul_pos hd ha.1
  have hdb : 0 < d * b := mul_pos hd hb.1
  have radial (w : V3) {x : V3} (hx : x ∈ segment ℝ 0 w) :
      ∃ u ∈ Icc (0 : ℝ) 1, u • w = x := by
    obtain ⟨u, hu, hux⟩ := (segment_eq_image_lineMap ℝ (0 : V3) w).subset hx
    exact ⟨u, hu, by simpa [AffineMap.lineMap_apply_module] using hux⟩
  have hinter : segment ℝ 0 u ∩ segment ℝ 0 v ⊆ {0} := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := radial u hx.1
    obtain ⟨j, hj, hjx⟩ := radial v hx.2
    have heq : H (i • u) = H (j • v) := congrArg H (hix.trans hjx.symm)
    rw [(aeB i hi).2, (aec j hj).2] at heq
    have hcoeff : d * a * i = -d * b * j := congrArg (fun z : C3 => z.1.2) heq
    have hprod : d * a * i = 0 := by
      apply le_antisymm
      · rw [hcoeff]
        simp only [neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hdb.le hj.1)
      · exact mul_nonneg hda.le hi.1
    have hi0 := (mul_eq_zero.mp hprod).resolve_left hda.ne'
    exact hix.symm.trans (by rw [hi0, zero_smul])
  let O : Set C3 := {x | -(d * b) < x.1.2 ∧ x.1.2 < d * a}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).inter
      (isOpen_lt (continuous_snd.comp continuous_fst) continuous_const)
  have dgP : H 0 ∈ O := by
    rw [hcenter]
    exact ⟨neg_neg_of_pos hdb, hda⟩
  have hlocal : ∀ᶠ x in 𝓝 (0 : V3), x ∈ K.space ∩ {z | ell z = 0} ↔
      x ∈ segment ℝ 0 u ∪ segment ℝ 0 v := by
    filter_upwards [(H.isOpen_inter_preimage hO).mem_nhds ⟨hsource, dgP⟩] with x hx
    constructor
    · intro aa2I
      have aQm := (adi x hx.1).mp aa2I
      have bSi : H x = axis (H x).1.2 := Prod.ext (Prod.ext aQm.1 rfl) aQm.2
      by_cases hn : 0 ≤ (H x).1.2
      · let t := (H x).1.2 / (d * a)
        have ht : t ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hn hda.le, (div_le_one hda).mpr hx.2.2.le⟩
        have htx : t • u = x := H.injOn (aeB t ht).1 hx.1 (by
          rw [(aeB t ht).2, bSi]
          dsimp only [t]
          rw [mul_div_cancel₀ _ hda.ne'])
        exact Or.inl (htx ▸ (convex_segment (0 : V3) u).smul_mem_of_zero_mem
          (left_mem_segment ℝ 0 u) (right_mem_segment ℝ 0 u) ht)
      · have hn' : (H x).1.2 ≤ 0 := le_of_not_ge hn
        let t := -(H x).1.2 / (d * b)
        have ht : t ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (neg_nonneg.mpr hn') hdb.le,
            (div_le_one hdb).mpr (by linarith [hx.2.1])⟩
        have htx : t • v = x := H.injOn (aec t ht).1 hx.1 (by
          rw [(aec t ht).2, bSi]
          dsimp only [t]
          rw [neg_mul, neg_mul, mul_div_cancel₀ _ hdb.ne', neg_neg])
        exact Or.inr (htx ▸ (convex_segment (0 : V3) v).smul_mem_of_zero_mem
          (left_mem_segment ℝ 0 v) (right_mem_segment ℝ 0 v) ht)
    · intro ahG
      apply (adi x hx.1).mpr
      rcases ahG with hxu | hxv
      · obtain ⟨i, hi, rfl⟩ := radial u hxu
        rw [(aeB i hi).2]
        exact ⟨rfl, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := radial v hxv
        rw [(aec i hi).2]
        exact ⟨rfl, rfl⟩
  exact K.ftd hK hzero ell hu hv hinter hlocal
theorem eCH (K : SimplicialComplex ℝ V3) (ell : V3 →L[ℝ] ℝ)
    (w : V3) (hw : ell w = 1) (H : Qc V3 C3)
    (hsource : (0 : V3) ∈ H.source) (hcenter : H 0 = 0)
    (hflat : ∀ x ∈ H.source, ell x = 0 ↔ (H x).2 = 0)
    (aer : ∀ x ∈ H.source, x ∈ K.space ↔ (H x).1.1 = 0) :
    (0 : V3) ∈ closure (K.space ∩ {x | 0 < ell x}) ∧
      (0 : V3) ∈ closure (K.space ∩ {x | ell x < 0}) := by
  have htarget : (0 : C3) ∈ H.target := hcenter ▸ H.map_source hsource
  have mQc : H.symm 0 = 0 := by
    rw [← hcenter]
    exact H.left_inv hsource
  have positive (L : V3 →L[ℝ] ℝ) (w : V3) (hw : L w = 1)
      (hflat : ∀ x ∈ H.source, L x = 0 ↔ (H x).2 = 0) :
      (0 : V3) ∈ closure (K.space ∩ {x | 0 < L x}) := by
    apply _root_.mem_closure_iff.mpr
    intro N hN dbS
    have hN' := H.symm.isOpen_inter_preimage hN
    have aa2J : (0 : C3) ∈ H.target ∩ H.symm ⁻¹' N := by
      refine ⟨htarget, ?_⟩
      change H.symm 0 ∈ N
      rw [mQc]
      exact dbS
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hN' 0 aa2J
    let I₀ := Ioo (-r) r
    let P := (I₀ ×ˢ I₀) ×ˢ I₀
    have b0D : IsOpen P := (isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo
    have dIO : (0 : C3) ∈ P := by
      have hz : (0 : ℝ) ∈ I₀ := ⟨neg_neg_of_pos hr, hr⟩
      exact ⟨⟨hz, hz⟩, hz⟩
    have hP (z : C3) (hz : z ∈ P) : z ∈ H.target ∩ H.symm ⁻¹' N := by
      apply hball
      rw [mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def]
      simp only [Real.norm_eq_abs, max_lt_iff, abs_lt]
      exact hz
    have hpre : H.source ∩ H ⁻¹' P ∈ 𝓝 (0 : V3) := by
      apply (H.isOpen_inter_preimage b0D).mem_nhds
      refine ⟨hsource, ?_⟩
      change H 0 ∈ P
      rw [hcenter]
      exact dIO
    obtain ⟨a, ha, haw⟩ := Set.eBU hpre w
    have q1k : 0 < L (a • w) := by rw [map_smul, hw, smul_eq_mul, mul_one]; exact ha.1
    let f : C3 → ℝ := L ∘ H.symm
    have hf : ContinuousOn f P :=
      L.continuous.comp_continuousOn (H.continuousOn_symm.mono fun z hz => (hP z hz).1)
    have hfv : 0 < f (H (a • w)) := by
      change 0 < L (H.symm (H (a • w)))
      rw [H.left_inv haw.1]
      exact q1k
    have hnz : (H (a • w)).2 ≠ 0 := fun h =>
      q1k.ne' ((hflat _ haw.1).mpr h)
    have nonzero (z : C3) (hz : z ∈ P) (hz0 : z.2 ≠ 0) : f z ≠ 0 := by
      intro heq
      have h := (hflat _ (H.map_target (hP z hz).1)).mp heq
      rw [H.right_inv (hP z hz).1] at h
      exact hz0 h
    rcases lt_or_gt_of_ne hnz with hneg | hpos
    · let z : C3 := ((0, 0), -(r / 2))
      have hz : z ∈ (I₀ ×ˢ I₀) ×ˢ Ioo (-r) 0 := by
        dsimp only [z, I₀]
        exact ⟨dIO.1, ⟨by linarith, by linarith⟩⟩
      have hsub : (I₀ ×ˢ I₀) ×ˢ Ioo (-r) 0 ⊆ P :=
        fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hr⟩
      have hzpos : 0 < f z :=
        ((isPreconnected_Ioo.prod isPreconnected_Ioo).prod isPreconnected_Ioo).lt_of_ne
          (hf.mono hsub) (fun z hz => nonzero z (hsub hz) hz.2.2.ne)
          ⟨H (a • w), ⟨haw.2.1, haw.2.2.1, hneg⟩, hfv⟩ hz
      refine ⟨H.symm z, (hP z (hsub hz)).2, ?_, hzpos⟩
      apply (aer _ (H.map_target (hP z (hsub hz)).1)).mpr
      rw [H.right_inv (hP z (hsub hz)).1]
    · let z : C3 := ((0, 0), r / 2)
      have hz : z ∈ (I₀ ×ˢ I₀) ×ˢ Ioo 0 r := by
        dsimp only [z, I₀]
        exact ⟨dIO.1, ⟨half_pos hr, half_lt_self hr⟩⟩
      have hsub : (I₀ ×ˢ I₀) ×ˢ Ioo 0 r ⊆ P :=
        fun z hz => ⟨hz.1, (neg_neg_of_pos hr).trans hz.2.1, hz.2.2⟩
      have hzpos : 0 < f z :=
        ((isPreconnected_Ioo.prod isPreconnected_Ioo).prod isPreconnected_Ioo).lt_of_ne
          (hf.mono hsub) (fun z hz => nonzero z (hsub hz) hz.2.1.ne')
          ⟨H (a • w), ⟨haw.2.1, hpos, haw.2.2.2⟩, hfv⟩ hz
      refine ⟨H.symm z, (hP z (hsub hz)).2, ?_, hzpos⟩
      apply (aer _ (H.map_target (hP z (hsub hz)).1)).mpr
      rw [H.right_inv (hP z (hsub hz)).1]
  have hpos := positive ell w hw hflat
  have hneg := positive (-ell) (-w)
    (by simp only [neg_apply, map_neg, neg_neg, hw])
    (fun x hx => by simpa only [neg_apply, neg_eq_zero] using hflat x hx)
  exact ⟨hpos, by simpa only [neg_apply, neg_pos] using hneg⟩
end Geometry.aaU
end
section
open Set
open scoped BigOperators
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] {f g : E → ℝ} {U : Set E}
theorem k7.neg (hf : k7 f U) :
    k7 (fun x => -f x) U := by
  let a := (-ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  have h := (adV a isOpen_univ).comp hf
  rw [preimage_univ, inter_univ] at h
  exact h.congr (fun _ _ => rfl)
theorem k7.add (hf : k7 f U)
    (hg : k7 g U) :
    k7 (fun x => f x + g x) U := by
  let a := (ContinuousLinearMap.fst ℝ ℝ ℝ +
    ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have h := (adV a isOpen_univ).comp (hf.prod_mk hg)
  rw [preimage_univ, inter_univ] at h
  exact h.congr (fun _ _ => rfl)
theorem k7.min (hf : k7 f U)
    (hg : k7 g U) :
    k7 (fun x => min (f x) (g x)) U := by
  apply (hf.neg.max hg.neg).neg.congr
  intro x _
  change -Max.max (-f x) (-g x) = Min.min (f x) (g x)
  rcases le_total (f x) (g x) with h | h
  · rw [max_eq_left (neg_le_neg h), neg_neg, min_eq_left h]
  · rw [max_eq_right (neg_le_neg h), neg_neg, min_eq_right h]
theorem mPZ {ι : Type*} (s : Finset ι)
    (hU : IsOpen U) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, k7 (f i) U) :
    k7 (fun x => ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (adV
      (ContinuousAffineMap.const ℝ E (0 : ℝ)) hU).congr (fun _ _ => rfl)
  | @insert i s hi ih =>
    have mP0 := hf i (Finset.mem_insert_self i s)
    have iPG := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using mP0.add iPG
end Geometry
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qf E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem aa80
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (T : SimpleGraph K.vertices) (hT : T ≤ K.lJ.pZ)
    (dg9 : T.IsTree)
    (ays : (ayq
      K.lJ.toPreAbstractSimplicialComplex T).IsTree) :
    ∃ S : Finset K.aaB.vertices,
      (K.aaB.lJ.pZ.induce
        (S : Set K.aaB.vertices)).IsTree ∧
      (K.aaB.lJ.pZ.induce
        (S : Set K.aaB.vertices)ᶜ).IsTree := by
  classical
  let : Fintype K.vertices := (K.asy (Set.toFinite _)).fintype
  let : Fintype K.aaB.vertices :=
    (K.aaB.asy
      K.buk).fintype
  let A := K.lJ
  have aKZ (e : Edge A.toPreAbstractSimplicialComplex) :
      (azV A.toPreAbstractSimplicialComplex e).card = 2 := by
    rw [K.cwO e]
    apply k9 _ e.property.1
    simpa only [Finset.card_map] using e.property.2
  have hsize (s : Finset K.vertices) (hs : s ∈ A.faces) : s.card ≤ 3 := by
    have h := hbound (s.map (Function.Embedding.subtype _)) hs
    simpa only [Finset.card_map] using h
  let phi := K.cME
  let p : T.bHc ↪g
      K.aaB.lJ.pZ :=
    (A.q8m T hT).trans phi.toEmbedding
  let d : (ayq A.toPreAbstractSimplicialComplex T).bHc ↪g
      K.aaB.lJ.pZ :=
    (q8d A.toPreAbstractSimplicialComplex T aKZ).trans phi.toEmbedding
  have mYi : Set.range d = (Set.range p)ᶜ := by
    change Set.range (phi.toEquiv ∘ cWg A.toPreAbstractSimplicialComplex T aKZ) =
      (Set.range (phi.toEquiv ∘ A.cMF T hT))ᶜ
    rw [Set.range_comp, Set.range_comp, A.q8k T hT aKZ hsize]
    exact phi.toEquiv.image_compl _
  let S := (Set.toFinite (Set.range p)).toFinset
  have hS : (S : Set K.aaB.vertices) = Set.range p :=
    (Set.toFinite (Set.range p)).coe_toFinset
  refine ⟨S, ?_, ?_⟩
  · rw [hS]
    exact (SimpleGraph.Embedding.isoInduceRange p).isTree_iff.mp
      (SimpleGraph.IsTree.bHc T dg9)
  · rw [hS, ← mYi]
    exact (SimpleGraph.Embedding.isoInduceRange d).isTree_iff.mp
      (SimpleGraph.IsTree.bHc _ ays)
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.ehe
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
def transverse (b : Bool) : Set V1 :=
  {y | if b then y 0 ∈ Ioo 1 2 else y 0 ∈ Ioo (-2) (-1)}
noncomputable def height (b : Bool) : V1 := fun _ => if b then (3 / 2 : ℝ) else -(3 / 2 : ℝ)
theorem aa0c (b : Bool) : IsOpen (transverse b) := by
  cases b <;> exact isOpen_Ioo.preimage (continuous_apply 0)
theorem iQx (b : Bool) : height b ∈ transverse b := by
  cases b <;> norm_num [height, transverse]
theorem mOn {b : Bool} {y : V1} (hy : y ∈ transverse b) :
    1 < ‖y‖ ∧ ‖y‖ < 2 := by
  have heq : y = fun _ : Fin 1 => y 0 := funext (fun i => congrArg y (Fin.eq_zero i))
  rw [heq, pi_norm_const, Real.norm_eq_abs]
  cases b
  · change -2 < y 0 ∧ y 0 < -1 at hy
    rw [abs_of_neg (by linarith : y 0 < 0)]
    constructor <;> linarith
  · change 1 < y 0 ∧ y 0 < 2 at hy
    rw [abs_of_pos (by linarith : 0 < y 0)]
    exact hy
theorem aa0e : Disjoint (transverse false) (transverse true) := by
  apply disjoint_left.mpr
  intro y hy hz
  change -2 < y 0 ∧ y 0 < -1 at hy
  change 1 < y 0 ∧ y 0 < 2 at hz
  linarith
def wQ (b : Bool) : Set (V2 × V1) := D2 ×ˢ transverse b
def slab (h : Qc (V2 × V1) V3) (b : Bool) : Set V3 :=
  h '' wQ b
noncomputable def bUY (h : Qc (V2 × V1) V3) (b : Bool) (x : V2) : V3 :=
  h (x, height b)
variable (h : Qc (V2 × V1) V3)
  (hsource : D2 ×ˢ (univ : Set V1) ⊆ h.source)
include hsource
theorem aa0k (b : Bool) : InjOn (bUY h b) D2 := by
  intro x hx y hy heq
  exact congrArg Prod.fst (h.injOn (hsource ⟨hx, mem_univ _⟩)
    (hsource ⟨hy, mem_univ _⟩) heq)
noncomputable def rim (b : Bool) : Q2 ≃ₜ (bUY h b '' Q2) := by
  let f : Q2 → V3 := fun x => bUY h b x
  have hf : Qg f := h.continuousOn.comp_continuous
    (continuous_subtype_val.prodMk continuous_const)
    (fun x => hsource ⟨sphere_subset_closedBall x.property, mem_univ _⟩)
  have hfi : Function.Injective f := fun x y hxy => Subtype.ext
    (aa0k h hsource b (sphere_subset_closedBall x.property)
      (sphere_subset_closedBall y.property) hxy)
  let : CompactSpace Q2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V2) 1)
  have hrange : range f = bUY h b '' Q2 := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  exact (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
theorem aa0l {N : Set (V2 × V1)}
    (fq : frontier (D2 ×ˢ (univ : Set V1)) ⊆ N)
    (hPL : k7 h (h.source ∩ N)) (b : Bool) :
    fF (bUY h b) Q2 := by
  let f : V2 →ᴬ[ℝ] (V2 × V1) :=
    (ContinuousLinearMap.id ℝ V2).toContinuousAffineMap.prod
      (ContinuousAffineMap.const ℝ V2 (height b))
  have hf : fF f Q2 :=
    ⟨aK2.aSn a7i,
      aK2.bew a7i,
      (aK2.a69 a7i).trans
        bD9,
      (aK2.aSn a7i).wY f⟩
  apply hPL.afH hf
  intro x hx
  refine ⟨hsource ⟨sphere_subset_closedBall hx, mem_univ _⟩, fq ?_⟩
  rw [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
  exact ⟨hx, mem_univ _⟩
theorem aaZ6 {N : Set (V2 × V1)}
    (fq : frontier (D2 ×ˢ (univ : Set V1)) ⊆ N)
    (hPL : k7 h (h.source ∩ N)) (b : Bool) :
    (rim h hsource b).f8 :=
  ⟨bUY h b, aa0l h hsource fq hPL b, fun _ => rfl⟩
end PoincareMT.aY.dO.ehe
end
section
open Set Metric Topology
namespace PoincareMT.aY
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {L : Submodule ℤ (κ → ℝ)} {α : Type*}
local notation "V" => ((ι → ℝ) × (κ → ℝ))
local notation "X" => lY ι κ L
local notation "pi" => awr ι κ L
local notation "R0" => Set.prod (closedBall (0 : ι → ℝ) 1) (univ : Set (κ → ℝ))
local notation "R" => p7 ι κ L
local notation "W" => Set.prod (univ : Set (ι → ℝ)) (ball (0 : κ → ℝ) 2)
omit [Fintype ι] [Fintype κ] in
theorem iQB : Qg pi :=
  continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp continuous_snd)
omit [Fintype ι] [Fintype κ] in
theorem q0q : IsOpenMap pi :=
  IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe
namespace aQR
variable {e : α → Qc (lY ι κ L) (Fin 3 → ℝ)}
  {h : Qc ((ι → ℝ) × (κ → ℝ)) (Fin 3 → ℝ)}
  (retained : aQR ι κ L e h)
include retained
theorem khf : InjOn pi W := by
  intro x hx y hy hxy
  have hz : (0 : ι → ℝ) ∈ closedBall (0 : ι → ℝ) 1 := mem_closedBall_self zero_le_one
  have hq : (QuotientAddGroup.mk x.2 : (κ → ℝ) ⧸ L.toAddSubgroup) =
      QuotientAddGroup.mk y.2 := congrArg (fun z : X ↦ z.2) hxy
  have heq : pi (0, x.2) = pi (0, y.2) := by
    change ((0 : ι → ℝ), QuotientAddGroup.mk x.2) = (0, QuotientAddGroup.mk y.2)
    exact Prod.ext rfl hq
  have hx0 : ((0 : ι → ℝ), x.2) ∈
      closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2 :=
    ⟨hz, ball_subset_closedBall hx.2⟩
  have hy0 : ((0 : ι → ℝ), y.2) ∈
      closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2 :=
    ⟨hz, ball_subset_closedBall hy.2⟩
  have adx := retained.cEw hx0 hy0 heq
  have hsnd := congrArg (fun z : V ↦ z.2) adx
  exact Prod.ext (congrArg (fun z : X ↦ z.1) hxy) hsnd
noncomputable def cVM : Qc V X :=
  OpenPartialHomeomorph.ofContinuousOpen
    (retained.khf.toPartialEquiv pi W)
    iQB.continuousOn
    q0q (isOpen_univ.prod isOpen_ball)
@[simp] theorem aa0V (x : V) : retained.cVM x = pi x := rfl
@[simp] theorem afzf : retained.cVM.source = W := rfl
@[simp] theorem afzg : retained.cVM.target = pi '' W := rfl
theorem aa0W {P : Set V} (hPW : P ⊆ W) :
    retained.cVM.IsImage P (pi '' P) := by
  intro x hx
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact retained.khf (hPW hy) hx hyx ▸ hy
  · intro hp
    exact mem_image_of_mem pi hp
theorem aa0R [DiscreteTopology L] {P : Set V}
    (hP : Qe P) (hPW : P ⊆ W) :
    frontier (pi '' P) = pi '' frontier P := by
  have hFP : frontier P ⊆ retained.cVM.source :=
    hP.isClosed.frontier_subset.trans hPW
  have himage : Qe (pi '' P) := hP.image iQB
  have hFT : frontier (pi '' P) ⊆ retained.cVM.target := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := himage.isClosed.frontier_subset hx
    exact ⟨y, hPW hy, rfl⟩
  have hf := (retained.aa0W hPW).frontier.image_eq
  rw [inter_eq_right.mpr hFP, inter_eq_right.mpr hFT] at hf
  exact hf.symm
end aQR
def khe (x : R0) : R := ⟨pi x, x.property⟩
omit [Fintype κ] in
theorem aa0X :
    Qg (khe (ι := ι) (κ := κ) (L := L)) :=
  (iQB.comp continuous_subtype_val).subtype_mk _
omit [Fintype κ] in
theorem aa0Y :
    IsOpenMap (khe (ι := ι) (κ := κ) (L := L)) :=
  q0q.restrictPreimage R
namespace aQR
variable {e : α → Qc (lY ι κ L) (Fin 3 → ℝ)}
  {h : Qc ((ι → ℝ) × (κ → ℝ)) (Fin 3 → ℝ)}
  (retained : aQR ι κ L e h)
include retained
local notation "Wr" => ((Subtype.val : R0 → V) ⁻¹' W)
local notation "pir" => (khe (ι := ι) (κ := κ) (L := L))
theorem aa0Z : InjOn pir Wr := by
  intro x hx y hy hxy
  exact Subtype.ext (retained.khf hx hy (congrArg Subtype.val hxy))
noncomputable def mOH : Qc R0 R := by
  have : Nonempty R0 := ⟨⟨0, mem_closedBall_self zero_le_one, mem_univ _⟩⟩
  exact OpenPartialHomeomorph.ofContinuousOpen
    (retained.aa0Z.toPartialEquiv pir Wr)
    aa0X.continuousOn aa0Y
    ((isOpen_univ.prod isOpen_ball).preimage continuous_subtype_val)
@[simp] theorem afzh (x : R0) :
    retained.mOH x = pir x := rfl
@[simp] theorem afzi :
    retained.mOH.source = Wr := rfl
theorem aa00 {P : Set V} (hPW : P ⊆ W) :
    retained.mOH.IsImage
      ((Subtype.val : R0 → V) ⁻¹' P) ((Subtype.val : R → X) ⁻¹' (pi '' P)) := by
  intro x hx
  change pi (x : V) ∈ pi '' P ↔ (x : V) ∈ P
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact retained.khf (hPW hy) hx hyx ▸ hy
  · intro hp
    exact mem_image_of_mem pi hp
theorem aa0S {P : Set V} (hPW : P ⊆ W)
    (x : R0) (hx : (x : V) ∈ W) :
    pir x ∈ interior ((Subtype.val : R → X) ⁻¹' (pi '' P)) ↔
      x ∈ interior ((Subtype.val : R0 → V) ⁻¹' P) :=
  (retained.aa00 hPW).interior hx
end aQR
omit [Fintype κ] in
theorem mOC [Nonempty ι] (x : V) :
    pi x ∈ frontier R ↔ x ∈ frontier R0 := by
  change pi x ∈ frontier (closedBall (0 : ι → ℝ) 1 ×ˢ
    (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup))) ↔
    x ∈ frontier (closedBall (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ)))
  simp only [frontier_prod_univ_eq]
  rfl
omit [Fintype κ] in
theorem aa0T [Nonempty ι] (P : Set V) :
    (pi '' P) ∩ frontier R = pi '' (P ∩ frontier R0) := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, cW⟩
    exact ⟨y, ⟨hy, (mOC y).mp cW⟩, rfl⟩
  · rintro ⟨y, ⟨hy, cW⟩, rfl⟩
    exact ⟨mem_image_of_mem pi hy, (mOC y).mpr cW⟩
end PoincareMT.aY
end
section
open Set Geometry
open PreAbstractSimplicialComplex.afK
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {G X : Type*} [Qa G] [Qb ℝ G]
  [FiniteDimensional ℝ G] [Qf G] [Qd X]
  (K : SimplicialComplex ℝ G) (hK : K.faces.Finite) [Fintype K.vertices]
  (L : SimplicialComplex ℝ G) (hLK : L ≤ K)
  (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ L.vertices) → s ∈ L.faces)
  {N : Set X} (hN : IsClosed N) (J : N ≃ₜ K.space) (F : X → G) (g : G → N)
  (hJF : ∀ x : N, (J x : G) = F x)
  (hg : ∀ z : K.space, (g z : X) = (J.symm z : X))
  (hLs : L.space = F '' frontier N)
  (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
  (ac6 : ∀ p ∈ K.vertices, ∃ B : Qc X V3,
    MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
    (K.jZ p).n9 (fun z => B (g z)) ∧
    (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
include hK hLK kL hN J F g hJF hg hLs hpure ac6
open Classical in
theorem q7G :
    ∀ t : Triangle K.lJ.toPreAbstractSimplicialComplex,
      (cED K.lJ.toPreAbstractSimplicialComplex t).card =
        if t.val.map (Function.Embedding.subtype _) ∈ L.faces then 1 else 2 := by
  classical
  have fq (z : G) (hz : z ∈ K.space) :
      (g z : X) ∈ frontier N ↔ z ∈ L.space := by
    rw [hLs]
    exact PoincareMT.aY.bUK J F g hJF hg
      hN.frontier_subset ⟨z, hz⟩
  have hinc := PoincareMT.aY.iNW
    K hK L hLK kL J g hg fq hpure ac6
  intro t
  let s : Finset G := t.val.map (Function.Embedding.subtype _)
  have hs : s ∈ K.faces := t.property.1
  have hsc : s.card = 3 := by
    dsimp only [s]
    rw [Finset.card_map]
    exact t.property.2
  have hcount : (K.aaQ s).vertices.ncard =
      {q : Finset G | q ∈ K.faces ∧ q.card = 4 ∧ s ⊆ q}.ncard := by
    simpa only [hsc] using K.a7d s
  rw [K.abgQ t]
  change {q : Finset G | q ∈ K.faces ∧ q.card = 4 ∧ s ⊆ q}.ncard =
    if s ∈ L.faces then 1 else 2
  rw [← hcount]
  by_cases h : s ∈ L.faces
  · rw [if_pos h]
    exact (hinc s hs hsc).1 h
  · rw [if_neg h]
    exact (hinc s hs hsc).2 h
end Geometry.aaU
end
section
open Set
namespace Geometry.SimplicialComplex
theorem fv9
    {E : Type*} [Qa E] [Qb ℝ E]
    (K : SimplicialComplex ℝ E) {σ : Finset E} (hσ : σ ∈ K.faces) :
    (K.ayT (σ : Set E)).space = convexHull ℝ (σ : Set E) := by
  ext x
  constructor
  · intro hx
    obtain ⟨τ, hτ, hxτ⟩ := mem_space_iff.mp hx
    exact convexHull_mono (fun v hv => hτ.2 v hv) hxτ
  · intro hx
    exact mem_space_iff.mpr ⟨σ, ⟨hσ, fun _ hv => hv⟩, hx⟩
end Geometry.SimplicialComplex
namespace Geometry
theorem e5.gRN
    {E F X ι : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F] [Qd X] [T2Space X]
    {e : ι → Qc X F}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    {σ : Finset E} (hσ : σ ∈ K.faces)
    (Q : Qc X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) :
    ∃ L : SimplicialComplex ℝ F, L.faces.Finite ∧
      L.space = Q '' (f '' convexHull ℝ (σ : Set E) ∩ Q.source) ∩ J.space ∧
      ∀ τ ∈ L.faces, τ.card ≤ σ.card := by
  classical
  let Kσ := K.ayT (σ : Set E)
  have hKσ : Kσ.faces.Finite := K.bUR (σ : Set E) hK
  have mXd : Kσ.space = convexHull ℝ (σ : Set E) := K.fv9 hσ
  have q8y : Kσ.space ⊆ K.space :=
    SimplicialComplex.zV (K.ciX (σ : Set E))
  have hfσ := hf.restrict_finite Kσ hKσ q8y
  let : CompactSpace Kσ.space := isCompact_iff_compactSpace.mp
    (Kσ.adC hKσ)
  let A : Set Kσ.space := (fun x => f x) ⁻¹' (Q.symm '' J.space)
  let O : Set Kσ.space := (fun x => f x) ⁻¹' Q.source
  have hcompact : Qe (Q.symm '' J.space) :=
    (J.adC hJ).image_of_continuousOn
      (Q.symm.continuousOn.mono hJQ)
  have hA : Qe A :=
    (hcompact.isClosed.preimage hfσ.continuousOn.domRestrict).isCompact
  have hO : IsOpen O := Q.open_source.preimage hfσ.continuousOn.domRestrict
  have hAO : A ⊆ O := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hx
    change Q.symm y = f x at heq
    change f x ∈ Q.source
    rw [← heq]
    exact Q.map_target (hJQ hy)
  obtain ⟨N, V, hN, kkp, _, hAV, hVN, hNO⟩ :=
    Kσ.kdB hKσ hA hO hAO
  have hNQ : MapsTo f N.space Q.source := by
    intro x hx
    exact hNO (show (⟨x, kkp hx⟩ : Kσ.space) ∈ Subtype.val ⁻¹' N.space from hx)
  have hfN := hf.restrict_finite N hN (kkp.trans q8y)
  obtain ⟨T, hT, hTs, aae⟩ :=
    hfN.c4F N hN Q hQ hNQ
  have iUy (τ : Finset E) (hτ : τ ∈ T.faces) : τ.card ≤ σ.card := by
    apply (T.indep hτ).card_le_card_of_subset_affineSpan
    intro x hx
    have hxN : x ∈ N.space := hTs.subset (T.subset_space hτ hx)
    exact convexHull_subset_affineSpan (s := (σ : Set E)) (mXd.subset (kkp hxN))
  obtain ⟨B, hB, hBs, abhf⟩ := aae.a9z hT
  have cLZ (τ : Finset F) (hτ : τ ∈ B.faces) : τ.card ≤ σ.card := by
    obtain ⟨s, hs, _, hcard⟩ := abhf τ hτ
    exact hcard.trans (iUy s hs)
  obtain ⟨L, hL, hLs⟩ := B.a2f J hB hJ
  have abhg : L.space =
      Q '' (f '' convexHull ℝ (σ : Set E) ∩ Q.source) ∩ J.space := by
    rw [hLs, hBs, hTs]
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨⟨f x, ⟨mem_image_of_mem f (mXd.subset (kkp hx)), hNQ hx⟩, rfl⟩, hz⟩
    · rintro ⟨⟨y, ⟨⟨x, hx, rfl⟩, hfx⟩, rfl⟩, hz⟩
      have hxKσ : x ∈ Kσ.space := mXd.symm.subset hx
      have hxA : (⟨x, hxKσ⟩ : Kσ.space) ∈ A :=
        ⟨Q (f x), hz, Q.left_inv hfx⟩
      have hxN : x ∈ N.space :=
        hVN (mem_image_of_mem Subtype.val (hAV hxA))
      exact ⟨⟨x, hxN, rfl⟩, hz⟩
  have hLB : L.space ⊆ B.space := hLs.subset.trans inter_subset_left
  obtain ⟨R, P, hR, hRB, hP⟩ :=
    B.b27 hB (fun _ : Unit => L)
      (fun _ => hL) (fun _ => hLB)
  refine ⟨P (), hR.subset (hP ()).1, (hP ()).2.1.trans abhg, ?_⟩
  intro τ hτ
  obtain ⟨s, hs, hτs⟩ := hRB.bDU τ ((hP ()).1 hτ)
  have hspan : (τ : Set F) ⊆ affineSpan ℝ (s : Set F) :=
    (subset_convexHull ℝ _).trans (hτs.trans (convexHull_subset_affineSpan _))
  exact (((P ()).indep hτ).card_le_card_of_subset_affineSpan hspan).trans (cLZ s hs)
end Geometry
end
section
open Set Geometry
namespace ContinuousAffineMap
theorem gWF
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E]
    (a b : E →ᴬ[ℝ] ℝ) (v w : E)
    (hav : a.contLinear v = 1) (hbv : b.contLinear v = 0)
    (haw : a.contLinear w = 0) (hbw : b.contLinear w = 1) :
    ∃ H : E ≃ₜ E, H.toOpenPartialHomeomorph ∈ jz E ∧
      (∀ y, a (H y) = min (a y) (b y)) ∧
      (∀ y, b (H y) = b y - a y) ∧
      (∀ y, a y = 0 → b y = 0 → H y = y) ∧
      (∀ y, (0 ≤ a y ∧ 0 ≤ b y) ↔ 0 ≤ a (H y)) ∧
      (∀ y, (a y = 0 ∧ 0 ≤ b y) ↔ (a (H y) = 0 ∧ 0 ≤ b (H y))) ∧
      ∀ y, (b y = 0 ∧ 0 ≤ a y) ↔ (a (H y) = 0 ∧ b (H y) ≤ 0) := by
  let q : E → ℝ := fun y => max 0 (a y - b y)
  let r : E → ℝ := fun y => max 0 (-b y)
  let F : E → E := fun y => (-q y) • v + ((-a y) • w + y)
  let G : E → E := fun y => r y • v + ((a y + r y) • w + y)
  have haF (y : E) : a (F y) = a y - q y := by
    change a ((-q y) • v +ᵥ ((-a y) • w +ᵥ y)) = _
    rw [map_vadd, map_vadd, map_smul, map_smul, hav, haw]
    change (-q y) * 1 + ((-a y) * 0 + a y) = a y - q y
    ring
  have hbF (y : E) : b (F y) = b y - a y := by
    change b ((-q y) • v +ᵥ ((-a y) • w +ᵥ y)) = _
    rw [map_vadd, map_vadd, map_smul, map_smul, hbv, hbw]
    change (-q y) * 0 + ((-a y) * 1 + b y) = b y - a y
    ring
  have haG (y : E) : a (G y) = a y + r y := by
    change a (r y • v +ᵥ ((a y + r y) • w +ᵥ y)) = _
    rw [map_vadd, map_vadd, map_smul, map_smul, hav, haw]
    change r y * 1 + ((a y + r y) * 0 + a y) = a y + r y
    ring
  have hbG (y : E) : b (G y) = b y + a y + r y := by
    change b (r y • v +ᵥ ((a y + r y) • w +ᵥ y)) = _
    rw [map_vadd, map_vadd, map_smul, map_smul, hbv, hbw]
    change r y * 0 + ((a y + r y) * 1 + b y) = b y + a y + r y
    ring
  have hrF (y : E) : r (F y) = q y := by
    change max 0 (-b (F y)) = max 0 (a y - b y)
    rw [hbF]
    congr 1
    ring
  have hqG (y : E) : q (G y) = r y := by
    change max 0 (a (G y) - b (G y)) = max 0 (-b y)
    rw [haG, hbG]
    congr 1
    ring
  have hleft : Function.LeftInverse G F := by
    intro y
    change r (F y) • v + ((a (F y) + r (F y)) • w + F y) = y
    rw [hrF, haF, sub_add_cancel]
    dsimp only [F]
    simp only [neg_smul]
    abel
  have hright : Function.RightInverse G F := by
    intro y
    change (-q (G y)) • v + ((-a (G y)) • w + G y) = y
    rw [hqG, haG]
    dsimp only [G]
    simp only [neg_smul]
    abel
  have hqc : Qg q := continuous_const.max (a.continuous.sub b.continuous)
  have hrc : Qg r := continuous_const.max b.continuous.neg
  let H : E ≃ₜ E :=
    { toFun := F
      invFun := G
      left_inv := hleft
      right_inv := hright
      continuous_toFun := (hqc.neg.smul continuous_const).add
        ((a.continuous.neg.smul continuous_const).add continuous_id)
      continuous_invFun := (hrc.smul continuous_const).add
        (((a.continuous.add hrc).smul continuous_const).add continuous_id) }
  let V := ((ContinuousLinearMap.id ℝ ℝ).smulRight v).toContinuousAffineMap
  let W := ((ContinuousLinearMap.id ℝ ℝ).smulRight w).toContinuousAffineMap
  have akv : k7 q univ :=
    (adV (0 : E →ᴬ[ℝ] ℝ) isOpen_univ).max
      (adV (a - b) isOpen_univ)
  have aYp : k7 r univ :=
    (adV (0 : E →ᴬ[ℝ] ℝ) isOpen_univ).max
      (adV (-b) isOpen_univ)
  have akw : k7 F univ := by
    intro x hx
    obtain ⟨K, hK, hxK, hKU, hqK⟩ := akv x hx
    refine ⟨K, hK, hxK, hKU, ?_⟩
    intro s hs
    obtain ⟨d, hd⟩ := hqK s hs
    refine ⟨-(V.comp d) + (-(W.comp a) + ContinuousAffineMap.id ℝ E), ?_⟩
    intro y hy
    change (-q y) • v + ((-a y) • w + y) = -(d y • v) + (-(a y • w) + y)
    rw [hd hy, neg_smul, neg_smul]
  have anu : k7 G univ := by
    intro x hx
    obtain ⟨K, hK, hxK, hKU, hrK⟩ := aYp x hx
    refine ⟨K, hK, hxK, hKU, ?_⟩
    intro s hs
    obtain ⟨d, hd⟩ := hrK s hs
    refine ⟨V.comp d + (W.comp (a + d) + ContinuousAffineMap.id ℝ E), ?_⟩
    intro y hy
    change r y • v + ((a y + r y) • w + y) = d y • v + ((a y + d y) • w + y)
    rw [hd hy]
  have hmin (y : E) : a (H y) = min (a y) (b y) := by
    change a (F y) = _
    rw [haF]
    dsimp only [q]
    by_cases hab : a y ≤ b y
    · rw [max_eq_left (sub_nonpos.mpr hab), min_eq_left hab, sub_zero]
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hab)),
        min_eq_right (le_of_not_ge hab)]
      ring
  have hbH (y : E) : b (H y) = b y - a y := hbF y
  refine ⟨H, ⟨akw, anu⟩, hmin, hbH, ?_, ?_, ?_, ?_⟩
  · intro y hay hby
    change F y = y
    simp only [F, q, hay, hby, sub_self, max_self, neg_zero, zero_smul, zero_add]
  · intro y
    rw [hmin]
    exact le_min_iff.symm
  · intro y
    rw [hmin, hbH]
    constructor
    · rintro ⟨hay, hby⟩
      rw [hay, min_eq_left hby, sub_zero]
      exact ⟨rfl, hby⟩
    · rintro ⟨hzero, hdiff⟩
      have hab : a y ≤ b y := sub_nonneg.mp hdiff
      rw [min_eq_left hab] at hzero
      exact ⟨hzero, by linarith⟩
  · intro y
    rw [hmin, hbH]
    constructor
    · rintro ⟨hby, hay⟩
      rw [hby, min_eq_right hay, zero_sub]
      exact ⟨rfl, neg_nonpos.mpr hay⟩
    · rintro ⟨hzero, hdiff⟩
      have hba : b y ≤ a y := sub_nonpos.mp hdiff
      rw [min_eq_right hba] at hzero
      exact ⟨hzero, by linarith⟩
end ContinuousAffineMap
end
section
open Set AffineMap alF
namespace AffineSubspace
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem rM5 (P Q : AffineSubspace ℝ E)
    {U : Set E} (hU : IsOpen U) {a : E} (haP : a ∈ P) (haU : a ∈ U)
    (hPQ : (P : Set E) ∩ U ⊆ Q) : P ≤ Q := by
  have haQ : a ∈ Q := hPQ ⟨haP, haU⟩
  intro x hx
  let l : ℝ → E := lineMap a x
  have hl : Qg l := (ContinuousAffineMap.lineMap a x).continuous
  have hV : IsOpen (l ⁻¹' U) := hU.preimage hl
  have hzero : (0 : ℝ) ∈ l ⁻¹' U := by
    simpa only [l, mem_preimage, lineMap_apply_zero] using haU
  have hclosure : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨t, htU, ht⟩ := mem_closure_iff.mp hclosure (l ⁻¹' U) hV hzero
  have htQ : lineMap a x t ∈ Q := hPQ ⟨lineMap_mem t haP hx, htU⟩
  have hxQ := lineMap_mem t⁻¹ haQ htQ
  simpa only [lineMap_lineMap_right, inv_mul_cancel₀ ht.1.ne', lineMap_apply_one] using hxQ
theorem ac1R (P Q : AffineSubspace ℝ E)
    {U : Set E} (hU : IsOpen U) {a : E} (haP : a ∈ P) (haU : a ∈ U)
    (hPQ : (P : Set E) ∩ U = (Q : Set E) ∩ U) : P = Q := by
  have haQ : a ∈ Q := (hPQ.subset ⟨haP, haU⟩).1
  exact le_antisymm
    (P.rM5 Q hU haP haU (hPQ.subset.trans inter_subset_left))
    (Q.rM5 P hU haQ haU (hPQ.symm.subset.trans inter_subset_left))
end AffineSubspace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem rG6
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 3)
    {a : E} (ha : a ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (hf0 : f 0 = a)
    {r : ℝ} (hr : 0 < r)
    (o7 : ∀ x ∈ box r, f x ∈ K.space ↔ x.2 = 0)
    (e : E ≃L[ℝ] ((ℝ × ℝ) × ℝ))
    (hlast : ∀ x : (ℝ × ℝ) × ℝ, (e (f x)).2 = x.2) :
    ∀ x : E, x ∈ affineSpan ℝ (s : Set E) ↔ (e x).2 = 0 := by
  let P := affineSpan ℝ (s : Set E)
  let Q := ((LinearMap.snd ℝ (ℝ × ℝ) ℝ).comp e.toLinearMap).ker.toAffineSubspace
  have hQ (x : E) : x ∈ Q ↔ (e x).2 = 0 := Iff.rfl
  have haP : a ∈ P := convexHull_subset_affineSpan _ (intrinsicInterior_subset ha)
  obtain ⟨U, hU, haU, hKU⟩ :=
    K.fta hK hbound hs hcard ha
  have ac1S : a ∈ interior (f '' box r) := by
    change a ∈ interior (f.toHomeomorph '' box r)
    rw [← f.toHomeomorph.image_interior]
    exact ⟨0, fxO hr, hf0⟩
  let W := U ∩ interior (f '' box r)
  have hW : IsOpen W := hU.inter isOpen_interior
  have haW : a ∈ W := ⟨haU, ac1S⟩
  have hlocal (x : E) (hxW : x ∈ W) : x ∈ P ↔ x ∈ Q := by
    have fzj : f.symm x ∈ box r := by
      obtain ⟨y, hy, hfy⟩ := interior_subset hxW.2
      have heq : f.symm x = y := by rw [← hfy, f.symm_apply_apply]
      rwa [heq]
    have hPK : x ∈ P ↔ x ∈ K.space :=
      ⟨fun hx => (hKU.symm.subset ⟨hx, hxW.1⟩).1,
        fun hx => (hKU.subset ⟨hx, hxW.1⟩).1⟩
    have adH : x ∈ K.space ↔ (f.symm x).2 = 0 := by
      simpa only [f.apply_symm_apply] using o7 (f.symm x) fzj
    have ac1T : (e x).2 = (f.symm x).2 := by
      simpa only [f.apply_symm_apply] using hlast (f.symm x)
    rw [hQ, ac1T]
    exact hPK.trans adH
  have hPQ : P = Q := by
    apply P.ac1R Q hW haP haW
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      exact ⟨(hlocal x hxW).mp hx, hxW⟩
    · rintro ⟨hx, hxW⟩
      exact ⟨(hlocal x hxW).mpr hx, hxW⟩
  intro x
  change x ∈ P ↔ (e x).2 = 0
  rw [hPQ]
  exact hQ x
end Geometry.SimplicialComplex
end
section
open Set NormedSpace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [Qf E]
theorem gW9
    (K : SimplicialComplex ℝ E) {C : Set E}
    (hC : IsClosed C) (hcv : Convex ℝ C) (hzero : (0 : E) ∈ interior C)
    (hdisj : Disjoint C (K.link 0).space) :
    (frontier C ∩ (NormedSpace.normalize ⁻¹'
      (NormedSpace.normalize '' (K.link 0).space)) : Set E) =
        (K.jZ 0).space ∩ frontier C := by
  ext z
  constructor
  · rintro ⟨hzC, y, hy, hdir⟩
    have hz0 : z ≠ 0 := fun he => hzC.2 (he ▸ hzero)
    have hy0 : y ≠ 0 := fun he => K.fsN (he ▸ hy)
    let r := ‖z‖ / ‖y‖
    have hr : 0 < r := div_pos (norm_pos_iff.mpr hz0) (norm_pos_iff.mpr hy0)
    have hzy : z = r • y := by
      calc
        z = ‖z‖ • NormedSpace.normalize z := (norm_smul_normalize z).symm
        _ = ‖z‖ • NormedSpace.normalize y := by rw [hdir]
        _ = r • y := by rw [NormedSpace.normalize, smul_smul]; rfl
    have hrlt : r < 1 := by
      by_contra hn
      have hrinv : r⁻¹ ∈ Icc (0 : ℝ) 1 :=
        ⟨inv_nonneg.mpr hr.le, (inv_le_one₀ hr).mpr (le_of_not_gt hn)⟩
      have hyC := hcv.smul_mem_of_zero_mem (interior_subset hzero)
        (hC.frontier_subset hzC) hrinv
      rw [hzy, inv_smul_smul₀ hr.ne'] at hyC
      exact disjoint_left.mp hdisj hyC hy
    have hys : y ∈ (K.jZ 0).space :=
      zV (K.c4x 0) hy
    exact ⟨hzy.symm ▸ K.kdP hys ⟨hr.le, hrlt.le⟩, hzC⟩
  · rintro ⟨cje, hzC⟩
    have hz0 : z ≠ 0 := fun he => hzC.2 (he ▸ hzero)
    obtain ⟨y, hy, r, hr, hzy⟩ := dts cje hz0
    refine ⟨hzC, y, hy, ?_⟩
    rw [hzy, normalize_smul_of_pos hr.1]
variable [FiniteDimensional ℝ E]
theorem rMT
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (hdisj : Disjoint C (K.link 0).space)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ e : (K.link 0).space ≃ₜ ((K.jZ 0).space ∩ frontier C : Set E),
      e.f8 := by
  obtain ⟨e, he⟩ := (K.link 0).acZ0
    (bGT hK 0) (fun _ hs => cLt hs)
    (K.ciF) hC hcv hzero L hL hrep
  have heq := K.gW9 hC.isClosed hcv hzero hdisj
  exact ⟨e.trans (Homeomorph.setCongr heq), he.setCongr rfl heq⟩
theorem knp
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (cws : P.boundary ℝ = (K.link 0).space)
    {C : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (hdisj : Disjoint C (K.link 0).space)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ (N : ℕ) (Q : Polygon E (N + 3)), Function.Injective Q ∧ Q.vH ∧
      Q.boundary ℝ = (K.jZ 0).space ∩ frontier C := by
  obtain ⟨e, ⟨f, hf, hef⟩⟩ :=
    K.rMT hK hC hcv hzero hdisj L hL hrep
  have hfi : InjOn f (K.link 0).space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hef ⟨x, hx⟩).trans (hxy.trans (hef ⟨y, hy⟩).symm))))
  obtain ⟨N, Q, hQi, hQe, hQb⟩ :=
    P.brO hP hinj hf cws.subset (hfi.mono cws.subset)
  refine ⟨N, Q, hQi, hQe, hQb.trans ?_⟩
  rw [cws]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hef ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  · intro hy
    refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
    rw [← hef, e.apply_symm_apply]
end Geometry.SimplicialComplex
end
section
open Set
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem rJq [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι]
    (L : ι → E →ₗ[ℝ] ℝ) (hL : ∀ i, L i ≠ 0) :
    interior {x | ∀ i, L i x ≤ 1} = {x | ∀ i, L i x < 1} := by
  let A : ι → E →ᵃ[ℝ] ℝ := fun i => (L i).toAffineMap - AffineMap.const ℝ E 1
  have hA : ∀ i, (A i).linear ≠ 0 := by
    intro i
    simpa [A] using hL i
  simpa only [A, AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
    AffineMap.const_apply, sub_nonpos, sub_neg] using
      eCy A hA
theorem ac09 [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι]
    (L : ι → E →ₗ[ℝ] ℝ) (hL : ∀ i, L i ≠ 0) {Q : Set E}
    (hQ : Q = {x | ∀ i, L i x ≤ 1}) {x : E} (hx : x ∉ interior Q) :
    ∃ i, 1 ≤ L i x := by
  rw [hQ, rJq L hL] at hx
  obtain ⟨i, hi⟩ := not_forall.mp hx
  exact ⟨i, not_lt.mp hi⟩
theorem Convex.ac06 {Q : Set E}
    (hcv : Convex ℝ Q) (h0 : (0 : E) ∈ interior Q) {x : E} (hx : x ∈ Q)
    {r : ℝ} (hr : 0 < r)
    (hf : r • (x, (1 : ℝ)) ∈ frontier (Q ×ˢ Icc (-1 : ℝ) 2)) : 1 ≤ r := by
  by_contra h
  have hr1 : r < 1 := lt_of_not_ge h
  have hri : r • x ∈ interior Q := by
    simpa only [smul_zero, zero_add] using hcv.combo_interior_self_mem_interior
      h0 hx (sub_pos.mpr hr1) hr.le (sub_add_cancel (1 : ℝ) r)
  apply hf.2
  rw [interior_prod_eq, interior_Icc]
  refine ⟨hri, ?_, ?_⟩
  · change -1 < r * 1
    linarith
  · change r * 1 < 2
    linarith
theorem LinearMap.ac1a (L : E →ₗ[ℝ] ℝ)
    {x : E} {r t : ℝ} (hr : 0 ≤ r) (ht : t ≤ 1)
    (hx : 1 ≤ L x) (himage : L (r • x) ≤ 1) : r * t ≤ 1 := by
  have hr1 : r ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hx hr
    rw [map_smul, smul_eq_mul] at himage
    nlinarith
  calc
    r * t ≤ r * 1 := mul_le_mul_of_nonneg_left ht hr
    _ = r := mul_one r
    _ ≤ 1 := hr1
theorem Set.ac07 {Q C : Set E}
    (hQC : Q ⊆ interior C) {q : E × ℝ}
    (hq : q ∈ frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior Q ×ˢ {1}) :
    q.2 = -1 ∨ q.1 ∉ interior Q := by
  have cW : q ∈ (closure C ×ˢ {(-1 : ℝ), 1}) ∪
      (frontier C ×ˢ closure (Icc (-1 : ℝ) 1)) := by
    simpa only [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] using
      (frontier_prod_eq           C (Icc (-1 : ℝ) 1)).subset hq.1
  rcases cW with htop | kH
  · have ht : q.2 = -1 ∨ q.2 = 1 := by
      simpa only [mem_insert_iff, mem_singleton_iff] using htop.2
    rcases ht with ht | ht
    · exact Or.inl ht
    · exact Or.inr (fun hx => hq.2 ⟨hx, ht⟩)
  · exact Or.inr (fun hx => kH.1.2 (hQC (interior_subset hx)))
namespace LinearMap
noncomputable def i41 {ι : Type*} (L : ι → E →ₗ[ℝ] ℝ) :
    ι ⊕ Bool → (E × ℝ) →ₗ[ℝ] ℝ
  | Sum.inl i => (L i).comp (LinearMap.fst ℝ E ℝ)
  | Sum.inr false => -(LinearMap.snd ℝ E ℝ)
  | Sum.inr true => (1 / 2 : ℝ) • (LinearMap.snd ℝ E ℝ)
theorem ac04 {ι : Type*} (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (i : ι ⊕ Bool) : i41 L i ≠ 0 := by
  intro h
  cases i with
  | inl i =>
    apply hL i
    ext x
    exact congrArg (fun M : (E × ℝ) →ₗ[ℝ] ℝ => M (x, 0)) h
  | inr i =>
    cases i <;>
      have he := congrArg (fun M : (E × ℝ) →ₗ[ℝ] ℝ => M (0, 2)) h <;>
      norm_num [i41] at he
theorem rMM {ι : Type*} (L : ι → E →ₗ[ℝ] ℝ)
    {Q : Set E} (hQ : Q = {x | ∀ i, L i x ≤ 1}) :
    Q ×ˢ Icc (-1 : ℝ) 2 = {q | ∀ i, i41 L i q ≤ 1} := by
  ext q
  constructor
  · intro hq i
    cases i with
    | inl i =>
      exact (hQ.subset hq.1) i
    | inr i =>
      cases i
      · change -q.2 ≤ 1
        linarith [hq.2.1]
      · change (1 / 2 : ℝ) * q.2 ≤ 1
        linarith [hq.2.2]
  · intro hq
    refine ⟨hQ.symm.subset (fun i => hq (Sum.inl i)), ?_, ?_⟩
    · have h := hq (Sum.inr false)
      change -q.2 ≤ 1 at h
      linarith
    · have h := hq (Sum.inr true)
      change (1 / 2 : ℝ) * q.2 ≤ 1 at h
      linarith
end LinearMap
end
section
open Set Geometry
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem iXr (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : Qe s) (hcv : Convex ℝ s)
    (hne : (interior s).Nonempty) (oD : K.space = frontier s)
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : E ≃L[ℝ] (ι → ℝ))
    (p : frontier s) :
    ∃ e : frontier s ≃ₜ frontier (Metric.closedBall (0 : ι → ℝ) 1),
      e.f8 ∧ (e p : ι → ℝ) = fun _ => 1 := by
  classical
  obtain ⟨q, hq⟩ := hne
  let b : E ≃ᴬ[ℝ] (ι → ℝ) :=
    (ContinuousAffineEquiv.constVAdd ℝ E (-q)).trans c.toContinuousAffineEquiv
  have hbq : b q = 0 := by change c (-q + q) = 0; simp
  have hbp : b p ≠ 0 := by
    intro he
    have hpq : (p : E) = q := b.injective (he.trans hbq.symm)
    exact p.property.2 (hpq.symm ▸ hq)
  obtain ⟨u, hu⟩ := ContinuousLinearEquiv.ac1l hbp
  let a : E ≃ᴬ[ℝ] (ι → ℝ) := b.trans u.toContinuousAffineEquiv
  have hap : a p = fun _ => 1 := hu
  have haq : a q = 0 := by change u (b q) = 0; rw [hbq, map_zero]
  let C := a '' s
  have hC : Qe C := hs.image a.continuous
  have a3t : Convex ℝ C := hcv.affine_image a.toAffineEquiv.toAffineMap
  have hC0 : (0 : ι → ℝ) ∈ interior C := by
    change (0 : ι → ℝ) ∈ interior (a.toHomeomorph '' s)
    rw [← a.toHomeomorph.image_interior]
    exact ⟨q, hq, haq⟩
  have hfa : a '' frontier s = frontier C := a.toHomeomorph.image_frontier s
  have aWW : K.n9 a := K.wY a.toContinuousAffineMap
  let J := aWW.afc a.injective.injOn
  have hJ : J.faces.Finite := aWW.apx _ hK
  have hJC : J.space = frontier C := by
    rw [aWW.akX, oD, hfa]
  let T := Metric.closedBall (0 : ι → ℝ) 1
  have hT : Qe T := isCompact_closedBall _ _
  have bun : Convex ℝ T := convex_closedBall _ _
  have hT0 : (0 : ι → ℝ) ∈ interior T :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)
  have ac1I : (fun _ : ι => (1 : ℝ)) ∈ frontier C := by
    rw [← hfa]
    exact ⟨p, p.property, hap⟩
  obtain ⟨e, he, hem⟩ := J.rM3 hJ hC hT
    a3t bun hC0 hT0 hJC bwR gYE
    gb5 {fun _ => 1} (by simpa using ac1I)
  have lpK : (fun _ : ι => (1 : ℝ)) ∈ frontier T := by
    change (fun _ : ι => (1 : ℝ)) ∈ frontier (Metric.closedBall (0 : ι → ℝ) 1)
    rw [gb5,
      eEE (bwR (ι := ι))
        (gYE (ι := ι))]
    refine ⟨?_, .inl (Classical.arbitrary ι), rfl⟩
    intro i
    cases i <;> norm_num [bwR]
  have hgauge : gauge T (fun _ : ι => (1 : ℝ)) = 1 :=
    (gauge_eq_one_iff_mem_frontier bun (mem_interior_iff_mem_nhds.mp hT0)).mpr lpK
  let ea := (a.toHomeomorph.image (frontier s)).trans (Homeomorph.setCongr hfa)
  have hea : ea.f8 := by
    have h : (a.toHomeomorph.image (frontier s)).f8 :=
      ⟨a, ⟨K, hK, oD, aWW⟩, fun _ => rfl⟩
    exact h.setCongr rfl hfa
  refine ⟨ea.trans e, hea.trans he, ?_⟩
  have rM4 : (ea p : ι → ℝ) = fun _ => 1 := hap
  have hepm := hem (ea p) (by simp only [rM4, Finset.mem_singleton])
  change (e (ea p) : ι → ℝ) = fun _ => 1
  rw [hepm, rM4, hgauge, inv_one, one_smul]
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem k7.rgR
    {f g : E → F} {U : Set E} (hf : k7 f U)
    (hg : k7 g U) (a : E →ᵃ[ℝ] ℝ)
    (hagree : ∀ x ∈ U, a x = 0 → f x = g x) :
    k7 (fun x => if 0 ≤ a x then f x else g x) U := by
  classical
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  obtain ⟨L, hL, hxL, _, hgL⟩ := hg x hx
  obtain ⟨R, hR, hxR, eku⟩ :=
    SimplicialComplex.a3s isCompact_singleton
      (isOpen_interior.inter isOpen_interior) (singleton_subset_iff.mpr ⟨hxK, hxL⟩)
  have hRU : R.space ⊆ U := fun y hy => hKU (interior_subset (eku hy).1)
  have hfR := (hfK.afb hK).restrict R hR
    (fun _ hy => interior_subset (eku hy).1)
  have hgR := (hgL.afb hL).restrict R hR
    (fun _ hy => interior_subset (eku hy).2)
  let h : E → F := fun y => if 0 ≤ a y then f y else g y
  have hpos : fF h (R.space ∩ {y | 0 ≤ a y}) := by
    obtain ⟨T, hT, hTs⟩ := R.bKa hR {-a}
    have kF : {y | ∀ b ∈ ({-a} : Finset (E →ᵃ[ℝ] ℝ)), b y ≤ 0} =
        {y | 0 ≤ a y} := by
      ext y
      simp only [Finset.mem_singleton, forall_eq, AffineMap.coe_neg, Pi.neg_apply,
        neg_nonpos]
    rw [kF] at hTs
    have hfT := hfR.restrict T hT (hTs.subset.trans inter_subset_left)
    rw [hTs] at hfT
    exact hfT.congr (fun y hy => (if_pos hy.2).symm)
  have hneg : fF h (R.space ∩ {y | a y ≤ 0}) := by
    obtain ⟨T, hT, hTs⟩ := R.bKa hR {a}
    have kF : {y | ∀ b ∈ ({a} : Finset (E →ᵃ[ℝ] ℝ)), b y ≤ 0} =
        {y | a y ≤ 0} := by
      ext y
      simp only [Finset.mem_singleton, forall_eq]
    rw [kF] at hTs
    have hgT := hgR.restrict T hT (hTs.subset.trans inter_subset_left)
    rw [hTs] at hgT
    apply hgT.congr
    intro y hy
    by_cases hay : 0 ≤ a y
    · simpa only [h, if_pos hay] using (hagree y (hRU hy.1) (hy.2.antisymm hay)).symm
    · simp only [h, if_neg hay]
  have hcover : (R.space ∩ {y | 0 ≤ a y}) ∪
      (R.space ∩ {y | a y ≤ 0}) = R.space := by
    ext y
    constructor
    · rintro (hy | hy) <;> exact hy.1
    · intro hy
      rcases le_total 0 (a y) with ha | ha
      · exact Or.inl ⟨hy, ha⟩
      · exact Or.inr ⟨hy, ha⟩
  have ajC := bJZ hpos hneg
  rw [hcover] at ajC
  obtain ⟨T, hT, hTs, hmap⟩ := ajC
  exact ⟨T, hT, hTs.symm ▸ hxR (mem_singleton x), hTs.subset.trans hRU, hmap⟩
end Geometry
end
section
open Set Metric Geometry
namespace Set
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
theorem IsOpen.knq
    {U : Set E} (hU : IsOpen U) (hzero : (0 : E) ∈ U)
    (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ (C : Set E) (L : (ι ⊕ ι) → E →ₗ[ℝ] ℝ)
      (K : SimplicialComplex ℝ E),
      Qe C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧ C ⊆ U ∧
      (∀ i, L i ≠ 0) ∧ C = {x | ∀ i, L i x ≤ 1} ∧
      K.faces.Finite ∧ K.space = frontier C := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hV : IsOpen (c '' U) := c.toHomeomorph.isOpenMap U hU
  have h0V : (0 : ι → ℝ) ∈ c '' U := ⟨0, hzero, map_zero c⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV 0 h0V
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  let C : Set E := c ⁻¹' closedBall (0 : ι → ℝ) r
  have hC : Qe C := c.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hcv : Convex ℝ C := (convex_closedBall (0 : ι → ℝ) r).linear_preimage c.toLinearMap
  have h0C : (0 : E) ∈ interior C := by
    change (0 : E) ∈ interior (c.toHomeomorph ⁻¹' closedBall (0 : ι → ℝ) r)
    rw [← c.toHomeomorph.preimage_interior]
    change c 0 ∈ interior (closedBall (0 : ι → ℝ) r)
    simpa only [map_zero] using
      (ball_subset_interior_closedBall (Metric.mem_ball_self (x := (0 : ι → ℝ)) hr))
  have hCU : C ⊆ U := by
    intro x hx
    have hnorm : ‖c x‖ ≤ r := by
      change c x ∈ closedBall (0 : ι → ℝ) r at hx
      simpa only [mem_closedBall, dist_zero_right] using hx
    have iJ : c x ∈ ball (0 : ι → ℝ) ε := by
      rw [mem_ball, dist_zero_right]
      exact hnorm.trans_lt (half_lt_self hε)
    obtain ⟨y, hy, hyx⟩ := hball iJ
    exact (c.injective hyx) ▸ hy
  let L : (ι ⊕ ι) → E →ₗ[ℝ] ℝ := fun i =>
    r⁻¹ • (bwR i).comp c.toLinearMap
  have hL (i : ι ⊕ ι) : L i ≠ 0 := by
    intro he
    apply gYE i
    apply LinearMap.ext
    intro y
    have h := congrArg (fun f : E →ₗ[ℝ] ℝ => f (c.symm y)) he
    change r⁻¹ * bwR i (c (c.symm y)) = 0 at h
    rw [c.apply_symm_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hr.ne')
  have hrep : C = {x | ∀ i, L i x ≤ 1} := by
    ext x
    change ‖c x - 0‖ ≤ r ↔ ∀ i, L i x ≤ 1
    rw [sub_zero]
    have zF (i : ι ⊕ ι) : L i x ≤ 1 ↔ bwR i (c x) ≤ r := by
      change r⁻¹ * bwR i (c x) ≤ 1 ↔ _
      rw [← div_eq_inv_mul, div_le_one hr]
    simp_rw [zF]
    constructor
    · exact fun hx i => (eg8 i (c x)).trans hx
    · intro hx
      apply (pi_norm_le_iff_of_nonneg hr.le).mpr
      intro i
      rw [Real.norm_eq_abs]
      have hp : c x i ≤ r := hx (.inl i)
      have hn : -c x i ≤ r := hx (.inr i)
      exact abs_le.mpr ⟨by linarith, hp⟩
  let A : (ι ⊕ ι) → E →ᵃ[ℝ] ℝ := fun i =>
    (L i).toAffineMap - AffineMap.const ℝ E 1
  let H := Finset.univ.image A
  have nma : C = {x | ∀ a ∈ H, a x ≤ 0} := by
    rw [hrep]
    ext x
    simp only [H, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, A, AffineMap.coe_sub, Pi.sub_apply,
      LinearMap.coe_toAffineMap, AffineMap.const_apply, sub_nonpos]
  obtain ⟨J, hJ, hJC⟩ := hC.b3f H nma
  exact ⟨C, L, J.aVZ C, hC, hcv, h0C, hCU, hL, hrep,
    J.a8i C hJ,
    J.a8j hC.isClosed hcv ⟨0, h0C⟩ hJC⟩
end Set
end
section
open Set Geometry
namespace cwG
def aZg (a b c d : ℝ) : Set (ℝ × ℝ) :=
  ({a} ×ˢ uIcc c d) ∪ (uIcc a b ×ˢ {c})
private theorem rMl (a c d : ℝ) :
    segment ℝ (a, c) (a, d) = {a} ×ˢ uIcc c d := by
  let f : ℝ →ᵃ[ℝ] ℝ × ℝ := (AffineMap.const ℝ ℝ a).prod (AffineMap.id ℝ ℝ)
  have h := image_segment ℝ f c d
  change f '' segment ℝ c d = segment ℝ (a, c) (a, d) at h
  rw [← h, segment_eq_uIcc]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨hx, hy⟩
    exact ⟨p.2, hy, Prod.ext hx.symm rfl⟩
private theorem rMm (a b c : ℝ) :
    segment ℝ (a, c) (b, c) = uIcc a b ×ˢ {c} := by
  let f : ℝ →ᵃ[ℝ] ℝ × ℝ := (AffineMap.id ℝ ℝ).prod (AffineMap.const ℝ ℝ c)
  have h := image_segment ℝ f a b
  change f '' segment ℝ a b = segment ℝ (a, c) (b, c) at h
  rw [← h, segment_eq_uIcc]
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, hy⟩
    exact ⟨p.1, hx, Prod.ext rfl hy.symm⟩
private theorem rMn {a b : ℝ} (hab : a ≠ b) :
    c8 ℝ (uIcc a b) {a, b} := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [uIcc_of_le h.le]
    exact aa2 h
  · rw [uIcc_of_ge h.le, pair_comm]
    exact aa2 h
theorem mLL {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d) :
    c8 ℝ (aZg a b c d) {(a, d), (b, c)} := by
  have fO : (a, d) ≠ (a, c) := fun h => hcd (congrArg Prod.snd h).symm
  have kJ : (a, c) ≠ (b, c) := fun h => hab (congrArg Prod.fst h)
  have hinter : segment ℝ (a, d) (a, c) ∩ segment ℝ (a, c) (b, c) = {(a, c)} := by
    rw [rMl, rMm, uIcc_comm d c]
    ext p
    constructor
    · rintro ⟨hp, hq⟩
      exact Prod.ext hp.1 hq.2
    · rintro rfl
      exact ⟨⟨rfl, left_mem_uIcc⟩, left_mem_uIcc, rfl⟩
  have h := e3t fO kJ hinter
  rw [rMl, rMm, uIcc_comm d c] at h
  exact h
theorem i3J (a b c d : ℝ) :
    aZg a b c d ⊆ uIcc a b ×ˢ uIcc c d := by
  rintro p (⟨hx, hy⟩ | ⟨hx, hy⟩)
  · refine ⟨?_, hy⟩
    rw [hx]
    exact left_mem_uIcc
  · refine ⟨hx, ?_⟩
    rw [hy]
    exact left_mem_uIcc
theorem acZc (a b c d : ℝ) :
    aZg a b c d ∪ aZg b a d c =
      ({a, b} ×ˢ uIcc c d) ∪ (uIcc a b ×ˢ {c, d}) := by
  ext p
  simp only [aZg, uIcc_comm b a, uIcc_comm d c, mem_union, mem_prod,
    mem_insert_iff, mem_singleton_iff]
  tauto
theorem rGv {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d) :
    aZg a b c d ∩ aZg b a d c = {(a, d), (b, c)} := by
  ext p
  constructor
  · rintro ⟨(hx | hx), (hy | hy)⟩
    · exact (hab (hx.1.symm.trans hy.1)).elim
    · exact Or.inl (Prod.ext hx.1 hy.2)
    · exact Or.inr (Prod.ext hy.1 hx.2)
    · exact (hcd (hx.2.symm.trans hy.2)).elim
  · rintro (rfl | rfl)
    · exact ⟨Or.inl ⟨rfl, right_mem_uIcc⟩, Or.inr ⟨right_mem_uIcc, rfl⟩⟩
    · exact ⟨Or.inr ⟨right_mem_uIcc, rfl⟩, Or.inl ⟨rfl, right_mem_uIcc⟩⟩
theorem kkK {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d) :
    c8 (ℝ × ℝ) (uIcc a b ×ˢ uIcc c d)
      (aZg a b c d ∪ aZg b a d c) := by
  rw [acZc]
  exact (rMn hab).prod (rMn hcd)
end cwG
end
section
open Set
namespace wZ
def g0A (L d : ℝ) : Set (ℝ × ℝ) :=
  {p | L - p.1 ∈ Icc (-d) d ∧ p.2 ∈ Icc (L - p.1) p.1}
def g0B (L d : ℝ) : Set (ℝ × ℝ) :=
  {p | L - p.2 ∈ Icc (-d) d ∧ p.1 ∈ Icc (L - p.2) p.2}
def g0C (L d : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (-d) d ∧ p.2 ∈ Icc p.1 (L - p.1)}
def m9 (L d : ℝ) : Set (ℝ × ℝ) :=
  (Icc (-d) (L + d) ×ˢ Icc (-d) (L + d)) \ (Ioo d (L - d) ×ˢ Ioo d (L - d))
theorem acb2 {L d : ℝ} (oT : 2 * d < L) :
    trapezoid L d ∩ g0A L d =
      (fun t : ℝ => (L - t, t)) '' Icc (-d) d := by
  ext p
  constructor
  · rintro ⟨⟨ht, hx⟩, ⟨_, hy⟩⟩
    refine ⟨p.2, ht, Prod.ext ?_ rfl⟩
    linarith [hx.2, hy.1]
  · rintro ⟨t, ht, rfl⟩
    change (t ∈ Icc (-d) d ∧ L - t ∈ Icc t (L - t)) ∧
      (L - (L - t) ∈ Icc (-d) d ∧ t ∈ Icc (L - (L - t)) (L - t))
    constructor
    · exact ⟨ht, by constructor <;> linarith [ht.2]⟩
    · constructor
      · simpa only [sub_sub_cancel] using ht
      · constructor <;> linarith [ht.2]
theorem acb5 {L d : ℝ} (oT : 2 * d < L) :
    g0B L d ∩ g0A L d =
      (fun t : ℝ => (L - t, L - t)) '' Icc (-d) d := by
  ext p
  constructor
  · rintro ⟨⟨ht, hx⟩, ⟨_, hy⟩⟩
    refine ⟨L - p.2, ht, Prod.ext ?_ ?_⟩ <;> linarith [hx.2, hy.2]
  · rintro ⟨t, ht, rfl⟩
    change (L - (L - t) ∈ Icc (-d) d ∧ L - t ∈ Icc (L - (L - t)) (L - t)) ∧
      (L - (L - t) ∈ Icc (-d) d ∧ L - t ∈ Icc (L - (L - t)) (L - t))
    have h : L - (L - t) ∈ Icc (-d) d ∧
        L - t ∈ Icc (L - (L - t)) (L - t) := by
      constructor
      · simpa only [sub_sub_cancel] using ht
      · constructor <;> linarith [ht.2]
    exact ⟨h, h⟩
theorem acb3 {L d : ℝ} (oT : 2 * d < L) :
    g0B L d ∩ g0C L d =
      (fun t : ℝ => (t, L - t)) '' Icc (-d) d := by
  ext p
  constructor
  · rintro ⟨⟨_, hx⟩, ⟨ht, hy⟩⟩
    refine ⟨p.1, ht, Prod.ext rfl ?_⟩
    linarith [hx.1, hy.2]
  · rintro ⟨t, ht, rfl⟩
    change (L - (L - t) ∈ Icc (-d) d ∧ t ∈ Icc (L - (L - t)) (L - t)) ∧
      (t ∈ Icc (-d) d ∧ L - t ∈ Icc t (L - t))
    constructor
    · constructor
      · simpa only [sub_sub_cancel] using ht
      · constructor <;> linarith [ht.2]
    · exact ⟨ht, by constructor <;> linarith [ht.2]⟩
theorem acb4 {L d : ℝ} (oT : 2 * d < L) :
    trapezoid L d ∩ g0C L d =
      (fun t : ℝ => (t, t)) '' Icc (-d) d := by
  ext p
  constructor
  · rintro ⟨⟨ht, hx⟩, ⟨_, hy⟩⟩
    refine ⟨p.2, ht, Prod.ext ?_ rfl⟩
    linarith [hx.1, hy.1]
  · rintro ⟨t, ht, rfl⟩
    change (t ∈ Icc (-d) d ∧ t ∈ Icc t (L - t)) ∧
      (t ∈ Icc (-d) d ∧ t ∈ Icc t (L - t))
    have h : t ∈ Icc (-d) d ∧ t ∈ Icc t (L - t) :=
      ⟨ht, by constructor <;> linarith [ht.2]⟩
    exact ⟨h, h⟩
theorem acb6 {L d : ℝ} (oT : 2 * d < L) :
    Disjoint (trapezoid L d) (g0B L d) := by
  apply disjoint_left.mpr
  intro p hp hq
  linarith [hp.1.2, hq.1.2]
theorem acb7 {L d : ℝ} (oT : 2 * d < L) :
    Disjoint (g0A L d) (g0C L d) := by
  apply disjoint_left.mpr
  intro p hp hq
  linarith [hp.1.2, hq.1.2]
theorem gaj {L d : ℝ} (hd : 0 ≤ d) (oT : 2 * d < L) :
    ((trapezoid L d ∪ g0A L d) ∪ g0B L d) ∪ g0C L d =
      m9 L d := by
  classical
  have hL : 0 < L := by linarith
  ext p
  constructor
  · rintro (((hp | hp) | hp) | hp)
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      · constructor <;> linarith [hp.1.1, hp.1.2]
      · intro h
        linarith [hp.1.2, h.2.1]
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · constructor <;> linarith [hp.1.1, hp.1.2]
      · constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      · intro h
        linarith [hp.1.2, h.1.2]
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      · constructor <;> linarith [hp.1.1, hp.1.2]
      · intro h
        linarith [hp.1.2, h.2.2]
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · constructor <;> linarith [hp.1.1, hp.1.2]
      · constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      · intro h
        linarith [hp.1.2, h.1.1]
  · intro hp
    let a : Fin 4 → ℝ := ![p.2, L - p.1, L - p.2, p.1]
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
    have h₀ : a i ≤ p.2 := hi 0 (Finset.mem_univ _)
    have h₁ : a i ≤ L - p.1 := hi 1 (Finset.mem_univ _)
    have h₂ : a i ≤ L - p.2 := hi 2 (Finset.mem_univ _)
    have h₃ : a i ≤ p.1 := hi 3 (Finset.mem_univ _)
    have nW : -d ≤ a i := by
      fin_cases i <;> dsimp [a] <;>
        linarith [hp.1.1.1, hp.1.1.2, hp.1.2.1, hp.1.2.2]
    have apz : a i ≤ d := by
      by_contra h
      have hlt : d < a i := lt_of_not_ge h
      apply hp.2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    fin_cases i <;> dsimp [a] at nW apz h₀ h₁ h₂ h₃
    · exact Or.inl (Or.inl (Or.inl ⟨⟨nW, apz⟩, ⟨h₃, by linarith⟩⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨nW, apz⟩, ⟨h₀, by linarith⟩⟩))
    · exact Or.inl (Or.inr ⟨⟨nW, apz⟩, ⟨h₃, by linarith⟩⟩)
    · exact Or.inr ⟨⟨nW, apz⟩, ⟨h₀, by linarith⟩⟩
end wZ
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [Qf E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
omit [Qf E] in
theorem blJ
    {s : Finset E} (hs : s ∈ K.faces) :
    s.centroid ℝ id ∈ (K.m6 s).vertices := by
  refine ⟨(K.cEE _).mpr ⟨s, hs, rfl⟩, ?_⟩
  intro x hx
  have hx' := Finset.mem_singleton.mp hx
  exact ⟨s, hs, Subset.rfl, hx'.symm⟩
theorem bpt
    {s : Finset E} (hs : s ∈ K.faces) :
    (K.m6 s).jZ (s.centroid ℝ id) =
      K.m6 s := by
  classical
  ext f
  constructor
  · exact fun hf => hf.1
  · intro hf
    obtain ⟨a, ha, hchain, hfa⟩ := (K.dhs f).mp hf.1
    have aEF (i : K.faces) (hi : i ∈ a) : s ⊆ i.val := by
      obtain ⟨t, ht, hst, hti⟩ := hf.2 _
        (hfa.symm ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      have he' : (⟨t, ht⟩ : K.faces) = i := K.aGt hti
      exact congrArg Subtype.val he' ▸ hst
    refine ⟨hf, ⟨?_, ?_⟩⟩
    · apply (K.dhs _).mpr
      refine ⟨insert ⟨s, hs⟩ a, Finset.insert_nonempty _ _, ?_, ?_⟩
      · intro i hi j hj
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact Or.inl le_rfl
          · exact Or.inl (aEF j hj)
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact Or.inr (aEF i hi)
          · exact hchain i hi j hj
      · rw [Finset.image_insert, ← hfa]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨s, hs, Subset.rfl, rfl⟩
      · exact hf.2 x hx
variable [FiniteDimensional ℝ E]
theorem abGP
    (h3 : Module.finrank ℝ E = 3) {s : Finset E}
    (hs : s ∈ K.faces) (hscard : s.card = 2)
    (nZ : (convexHull ℝ (s : Set E) ∩ interior K.space).Nonempty) :
    c8 (ℝ × ℝ) (K.m6 s).space
      ((K.m6 s).link (s.centroid ℝ id)).space := by
  obtain ⟨n, P, hPi, hP, hPs⟩ := K.rqe
    (Set.toFinite K.faces) h3 hs hscard nZ
  obtain ⟨_, e, ⟨g, hg, heg⟩, _, _⟩ := K.kgL hs
  have hginj : InjOn g (K.aaQ s).space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [heg] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  have hgs : g '' (K.aaQ s).space =
      ((K.m6 s).link (s.centroid ℝ id)).space := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← heg ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← heg, e.apply_symm_apply]
  obtain ⟨m, Q, hQi, hQ, hQb⟩ := P.brO hP hPi hg
    hPs.subset (hginj.mono hPs.subset)
  have hQs : Q.boundary ℝ =
      ((K.m6 s).link (s.centroid ℝ id)).space := by
    rw [hQb, hPs, hgs]
  have hball := (K.m6 s).khO
    (K.cwl s) (K.blJ hs)
    Q hQ hQi hQs
  simpa only [K.bpt hs] using hball
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
omit [FiniteDimensional ℝ E] in
private theorem ac3B [Qf E]
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ⊆ t) :
    {s.centroid ℝ id, t.centroid ℝ id} ∈ K.aaB.faces := by
  apply (K.bD8 _).mpr
  refine ⟨{s, t}, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hs
    · exact Finset.mem_singleton.mp hu ▸ ht
  · intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inl Subset.rfl
    · exact Or.inl hst
    · exact Or.inr hst
    · exact Or.inl Subset.rfl
  · simp only [Finset.image_insert, Finset.image_singleton]
theorem dgQ
    {n : ℕ} (hcard : ∀ t ∈ K.faces, t.card ≤ n + 1)
    {s t u : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hscard : s.card = n) (htcard : t.card = n + 1) (hucard : u.card = n + 1)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (k9 : ∀ v ∈ K.faces, s ⊆ v → v.card = n + 1 → v = t ∨ v = u) :
    c8 ℝ (K.m6 s).space
      {t.centroid ℝ id, u.centroid ℝ id} ∧
      s.centroid ℝ id ∈ (K.m6 s).space \
        {t.centroid ℝ id, u.centroid ℝ id} := by
  classical
  let c : Finset E → E := fun v => v.centroid ℝ id
  have ac3C : s ≠ t := by intro h; rw [h] at hscard; omega
  have mLY : s ≠ u := by intro h; rw [h] at hscard; omega
  have bbZ {a b : Finset E} (ha : a ∈ K.faces) (hb : b ∈ K.faces)
      (hab : c a = c b) : a = b := by
    have h : (⟨a, ha⟩ : K.faces) = ⟨b, hb⟩ := K.aGt hab
    exact congrArg Subtype.val h
  have hcst : c s ≠ c t := fun h => ac3C (bbZ hs ht h)
  have rNP : c s ≠ c u := fun h => mLY (bbZ hs hu h)
  have hctu : c t ≠ c u := fun h => htu (bbZ ht hu h)
  have u6 (v : Finset E) (hv : v ∈ K.faces) (hsv : s ⊆ v) :
      ({c s, c v} : Finset E) ∈ (K.m6 s).faces := by
    refine ⟨K.ac3B hs hv hsv, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨s, hs, Subset.rfl, rfl⟩
    · exact ⟨v, hv, hsv, Finset.mem_singleton.mp hz |>.symm⟩
  have o7 : (K.m6 s).space =
      segment ℝ (c t) (c s) ∪ segment ℝ (c s) (c u) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
      obtain ⟨b, hb, q7, hchain, heq⟩ :=
        (K.bD8 a).mp ha.1
      have fzf (v : Finset E) (hv : v ∈ b) : s ⊆ v := by
        have hcv : c v ∈ a := heq.symm ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
        obtain ⟨w, hw, hsw, hwv⟩ := ha.2 _ hcv
        exact bbZ hw (q7 v hv) hwv ▸ hsw
      obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal hb
      have hvm (v : Finset E) (hv : v ∈ b) : v ⊆ m := by
        rcases hchain v hv m hm with h | h
        · exact h
        · exact hmax hv h
      have alR (v : Finset E) (hv : v ∈ b) : v = s ∨ v = t ∨ v = u := by
        by_cases hvs : v = s
        · exact Or.inl hvs
        · have hlt := Finset.card_lt_card
            ((fzf v hv).ssubset_of_ne (fun h => hvs h.symm))
          have hle := hcard v (q7 v hv)
          exact Or.inr (k9 v (q7 v hv) (fzf v hv) (by omega))
      have hsub (v : Finset E) (hv : v ∈ b) : v = s ∨ v = m := by
        rcases alR v hv with hvs | hvt | hvu
        · exact Or.inl hvs
        · exact Or.inr (Finset.eq_of_subset_of_card_le (hvm v hv)
            (by have h := hcard m (q7 m hm); rw [hvt, htcard]; exact h))
        · exact Or.inr (Finset.eq_of_subset_of_card_le (hvm v hv)
            (by have h := hcard m (q7 m hm); rw [hvu, hucard]; exact h))
      have aPP : x ∈ segment ℝ (c s) (c m) := by
        rw [← convexHull_pair]
        apply convexHull_mono (s := (a : Set E)) ?_ hxa
        intro z hz
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (heq ▸ hz)
        rcases hsub v hv with h | h
        · exact Or.inl (congrArg c h)
        · exact Or.inr (congrArg c h)
      rcases alR m hm with hms | hmt | hmu
      · have hxs : x = c s := by simpa only [hms, segment_same, mem_singleton_iff] using aPP
        exact Or.inl (hxs.symm ▸ right_mem_segment ℝ (c t) (c s))
      · exact Or.inl (by simpa only [hmt, segment_symm] using aPP)
      · exact Or.inr (by simpa only [hmu] using aPP)
    · rintro (hx | hx)
      · apply (K.m6 s).convexHull_subset_space (u6 t ht hst)
        simpa only [Finset.coe_pair, convexHull_pair, segment_symm] using hx
      · apply (K.m6 s).convexHull_subset_space (u6 u hu hsu)
        simpa only [Finset.coe_pair, convexHull_pair] using hx
  have hinter : segment ℝ (c t) (c s) ∩ segment ℝ (c s) (c u) = {c s} := by
    apply Subset.antisymm
    · intro x hx
      have agh := K.aaB.inter_subset_convexHull
        (u6 t ht hst).1 (u6 u hu hsu).1
        ⟨by simpa only [Finset.coe_pair, convexHull_pair, segment_symm] using hx.1,
          by simpa only [Finset.coe_pair, convexHull_pair] using hx.2⟩
      have hpair : ({c s, c t} : Set E) ∩ {c s, c u} = {c s} := by
        ext y
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨h | h, k | k⟩
          · exact h
          · exact h
          · exact k
          · exact (hctu (h.symm.trans k)).elim
        · intro h
          exact ⟨Or.inl h, Or.inl h⟩
      simpa only [Finset.coe_pair, hpair, convexHull_singleton] using agh
    · rintro x rfl
      exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  rw [o7]
  exact ⟨Set.e3t hcst.symm rNP hinter,
    Or.inl (right_mem_segment ℝ _ _), fun h => h.elim hcst rNP⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.aml
variable {E ι : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]
theorem acSB
    {S s₀ s₁ d : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {c β γ : ℝ}
    (M : aml S (A - AffineMap.const ℝ E c) q β)
    (bby : aml S (-(A - AffineMap.const ℝ E c)) q γ)
    (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁) (hunion : s₀ ∪ s₁ = S)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKs : K.space = s₀)
    (j8 : s₀ ∩ s₁ ⊆ {x | A x = 0}) (hd : d ⊆ {x | A x = 0})
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    (kL : S ∩ {x | A x = c} = ⋃ i, (P i).boundary ℝ)
    (hpair : Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}))
    {δ : ℝ} (hδ : 0 < δ) (hc : δ < |c|)
    (H : E ≃ₜ E) (hfix : ∀ x, δ ≤ |A x| → H x = x)
    {a : ℕ} (aGe : aP9
      ((H '' (s₀ ∪ d)) ∩ {x | A x = c}) a) (ha : a ≠ 0) :
    (H '' (s₀ ∪ d)) ∩ {x | A x = c} = s₀ ∩ {x | A x = c} ∧
      ∃ (m : ℕ) (N : Fin m → ℕ) (Q : ∀ i, Polygon E (N i + 3)),
        0 < m ∧
        (∀ i, Function.Injective (Q i) ∧ (Q i).vH) ∧
        (H '' (s₀ ∪ d)) ∩ {x | A x = c} = ⋃ i, (Q i).boundary ℝ ∧
        Pairwise (fun i j => (Q i).boundary ℝ ∩ (Q j).boundary ℝ ⊆ {q}) ∧
        (¬ Pairwise (fun i j => Disjoint ((Q i).boundary ℝ) ((Q j).boundary ℝ))) ∧
        aJW (fun i => (Q i).boundary ℝ) = a ∧
        q ∈ s₀ ∧ q ∈ closure (((H '' (s₀ ∪ d)) ∩ {x | A x = c}) \ {q}) ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ β' : ℝ, β' ∈ Ioo 0 ε ∧ ∃ γ' : ℝ, γ' ∈ Ioo 0 ε ∧
            ((H '' (s₀ ∪ d)) ∩ {x | (A - AffineMap.const ℝ E c) x ∈ Icc 0 β'} =
              s₀ ∩ {x | (A - AffineMap.const ℝ E c) x ∈ Icc 0 β'}) ∧
            ((H '' (s₀ ∪ d)) ∩ {x | (-(A - AffineMap.const ℝ E c)) x ∈ Icc 0 γ'} =
              s₀ ∩ {x | (-(A - AffineMap.const ℝ E c)) x ∈ Icc 0 γ'}) ∧
            Nonempty (aml (H '' (s₀ ∪ d))
              (A - AffineMap.const ℝ E c) q β') ∧
            Nonempty (aml (H '' (s₀ ∪ d))
              (-(A - AffineMap.const ℝ E c)) q γ') := by
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hc
    exact (not_lt_of_ge hδ.le) hc
  have fPJ : Disjoint d {x | A x = c} := by
    apply disjoint_left.mpr
    intro x hxd hx
    exact hc0 (hx.symm.trans (hd hxd))
  have oW := H.ku5 (s := s₀)
    (V := {x | A x = c}) (fun x hx => hfix x (by
      change A x = c at hx
      rw [hx]
      exact hc.le)) fPJ
  have hsS : s₀ ⊆ S := subset_union_left.trans hunion.subset
  have hsub : (H '' (s₀ ∪ d)) ∩ {x | A x = c} ⊆ S ∩ {x | A x = c} :=
    fun x hx => ⟨hsS (oW.subset hx).1, (oW.subset hx).2⟩
  obtain ⟨m, N, Q, hm, hQ, gft, b1I, ajQ, hcount, hq, hacc⟩ :=
    aGe.rHT ha hsub n P hP
      (r := ∅) (empty_subset _) (by simpa only [empty_union] using kL) hpair
  have hqs : q ∈ s₀ := (oW.subset hq).1
  refine ⟨oW, m, N, Q, hm, hQ, gft, b1I, ajQ, hcount, hqs, hacc, ?_⟩
  intro ε hε
  obtain ⟨β', hβ', _, mo⟩ := M.rJS
    hs₀ hs₁ hunion hqs K hK hKs A hδ hc (fun _ => rfl) j8 hd hε
  have acSC (x : E) : |(-(A - AffineMap.const ℝ E c)) x| = |A x - c| := by
    change |-(A x - c)| = |A x - c|
    exact abs_neg _
  obtain ⟨γ', hγ', _, abH⟩ := bby.rJS
    hs₀ hs₁ hunion hqs K hK hKs A hδ hc acSC j8 hd hε
  obtain ⟨acSD, hpos⟩ := mo H hfix
  obtain ⟨acSE, hneg⟩ := abH H hfix
  exact ⟨β', hβ', γ', hγ', acSD, acSE, hpos, hneg⟩
end Geometry.aml
end
section
open Set
namespace Geometry
variable {E ι : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]
theorem acSR
    {S s T : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β γ : ℝ}
    (hs : s ⊆ S) (adi : T ∩ {x | A x = 0} ⊆ s ∩ {x | A x = 0})
    (aMH : q ∈ s →
      Nonempty (aml T A q β) ∧
      Nonempty (aml T (-A) q γ))
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    (kL : S ∩ {x | A x = 0} = ⋃ i, (P i).boundary ℝ)
    (hpair : Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}))
    {a : ℕ} (aGe : aP9 (T ∩ {x | A x = 0}) a)
    (ha : a ≠ 0) :
    ∃ (m : ℕ) (N : Fin m → ℕ) (Q : ∀ i, Polygon E (N i + 3)),
      0 < m ∧
      (∀ i, Function.Injective (Q i) ∧ (Q i).vH) ∧
      T ∩ {x | A x = 0} = ⋃ i, (Q i).boundary ℝ ∧
      Pairwise (fun i j => (Q i).boundary ℝ ∩ (Q j).boundary ℝ ⊆ {q}) ∧
      (¬ Pairwise (fun i j => Disjoint ((Q i).boundary ℝ) ((Q j).boundary ℝ))) ∧
      aJW (fun i => (Q i).boundary ℝ) = a ∧
      q ∈ s ∧ q ∈ closure ((T ∩ {x | A x = 0}) \ {q}) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ β' : ℝ, β' ∈ Ioo 0 ε ∧ ∃ γ' : ℝ, γ' ∈ Ioo 0 ε ∧
          Nonempty (aml T A q β') ∧
          Nonempty (aml T (-A) q γ') := by
  have hsub : T ∩ {x | A x = 0} ⊆ S ∩ {x | A x = 0} :=
    fun x hx => ⟨hs (adi hx).1, (adi hx).2⟩
  obtain ⟨m, N, Q, hm, hQ, gft, b1I, ajQ, hcount, hq, hacc⟩ :=
    aGe.rHT ha hsub n P hP
      (r := ∅) (empty_subset _) (by simpa only [empty_union] using kL) hpair
  have hqs : q ∈ s := (adi hq).1
  obtain ⟨⟨M⟩, ⟨bby⟩⟩ := aMH hqs
  refine ⟨m, N, Q, hm, hQ, gft, b1I, ajQ, hcount, hqs, hacc, ?_⟩
  intro ε hε
  let β' := min β ε / 2
  let γ' := min γ ε / 2
  have dTy : 0 < min β ε := lt_min M.anr hε
  have bgH : 0 < min γ ε := lt_min bby.anr hε
  have hβ' : β' ∈ Ioo 0 ε :=
    ⟨half_pos dTy, (half_lt_self dTy).trans_le (min_le_right _ _)⟩
  have hγ' : γ' ∈ Ioo 0 ε :=
    ⟨half_pos bgH, (half_lt_self bgH).trans_le (min_le_right _ _)⟩
  have hβ'β : β' ≤ β := (half_lt_self dTy).le.trans (min_le_left _ _)
  have hγ'γ : γ' ≤ γ := (half_lt_self bgH).le.trans (min_le_left _ _)
  obtain ⟨M', _, _, _⟩ := M.iZm hβ'.1 hβ'β
  obtain ⟨koG, _, _, _⟩ := bby.iZm hγ'.1 hγ'γ
  exact ⟨β', hβ', γ', hγ', ⟨M'⟩, ⟨koG⟩⟩
end Geometry
end
section
open Set Geometry
namespace aoI
def eE3 (t : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ t * avx p.1}
theorem acS9 {t : ℝ} (ht : 0 < t) :
    c8 ((ℝ × ℝ) × ℝ) (eE3 t) (cap t ∪ disk) := by
  let a : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap.prod
      (t • (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap)
  have hinj : InjOn a (aqr 1) := by
    intro x _ y _ hxy
    change (x.1, t * x.2) = (y.1, t * y.2) at hxy
    have fO := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1) hxy
    have kJ := congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) hxy
    exact Prod.ext fO (mul_left_cancel₀ ht.ne' kJ)
  have o7 : a '' aqr 1 = eE3 t := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      change 0 ≤ (1 : ℝ) * x.2 ∧ (1 : ℝ) * x.2 ≤ avx x.1 at hx
      simp only [one_mul] at hx
      change 0 ≤ t * x.2 ∧ t * x.2 ≤ t * avx x.1
      exact ⟨mul_nonneg ht.le hx.1, mul_le_mul_of_nonneg_left hx.2 ht.le⟩
    · intro hp
      change 0 ≤ p.2 ∧ p.2 ≤ t * avx p.1 at hp
      refine ⟨(p.1, p.2 / t), ?_, ?_⟩
      · change 0 ≤ (1 : ℝ) * (p.2 / t) ∧ (1 : ℝ) * (p.2 / t) ≤ avx p.1
        simp only [one_mul]
        exact ⟨div_nonneg hp.1 ht.le, (div_le_iff₀ ht).mpr (by simpa [mul_comm] using hp.2)⟩
      · apply Prod.ext
        · rfl
        · change t * (p.2 / t) = p.2
          field_simp [ht.ne']
  have hcap : a '' cap 1 = cap t := by
    rw [cap, image_image]
    apply image_congr
    intro x _
    apply Prod.ext
    · rfl
    · change t * ((1 : ℝ) * avx x) = t * avx x
      rw [one_mul]
  have aj9 : a '' disk = disk := by
    rw [disk, image_image]
    apply image_congr
    intro x _
    apply Prod.ext
    · rfl
    · change t * (0 : ℝ) = 0
      exact mul_zero t
  have hpair := (eBN (h := 1) (Or.inl rfl)).affine_image a hinj
  rwa [image_union, o7, hcap, aj9] at hpair
theorem acS7 {t : ℝ} (ht : 0 < t) (htone : t ≤ 1) :
    eE3 t ⊆ aqr 1 := by
  intro p hp
  change 0 ≤ p.2 ∧ p.2 ≤ t * avx p.1 at hp
  change 0 ≤ (1 : ℝ) * p.2 ∧ (1 : ℝ) * p.2 ≤ avx p.1
  simp only [one_mul]
  have hr : 0 ≤ avx p.1 := by nlinarith [hp.1, hp.2]
  exact ⟨hp.1, hp.2.trans (by nlinarith)⟩
theorem acS8 {t : ℝ} (htone : t < 1) :
    eE3 t ∩ cap 1 = rim := by
  ext p
  rw [mem_inter_iff, i4m, kuN]
  constructor
  · rintro ⟨hp, hb, hz⟩
    change 0 ≤ p.2 ∧ p.2 ≤ t * avx p.1 at hp
    simp only [one_mul] at hz
    have hr := (b76 p.1).mpr hb
    have bBO : avx p.1 = 0 := by nlinarith [hp.2]
    exact ⟨bBO, hz.trans bBO⟩
  · rintro ⟨hr, hz⟩
    have hb := (b76 p.1).mp hr.ge
    exact ⟨by change 0 ≤ p.2 ∧ p.2 ≤ t * avx p.1; simp [hr, hz],
      hb, by simp [hr, hz]⟩
end aoI
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem f8.acSO
    {B : Set E} {T₀ T₁ : Set F} {fzm fzn upper : E → ℝ}
    {C₀ : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (fzm p.1) (upper p.1)} ≃ₜ T₀}
    {C₁ : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (fzn p.1) (upper p.1)} ≃ₜ T₁}
    (hC₀ : C₀.f8) (hC₁ : C₁.f8) (A : F →ᵃ[ℝ] ℝ)
    (dGR : ∀ p, A (C₀ p) = (p : E × ℝ).2)
    (dBZ : ∀ p, A (C₁ p) = (p : E × ℝ).2)
    {a b : ℝ} (dtl : ∀ x ∈ B, fzm x ≤ a)
    (eEN : ∀ x ∈ B, fzn x ≤ a) :
    ∃ D₀ : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc a b ∧ p.2 ≤ upper p.1} ≃ₜ
        (T₀ ∩ {y | A y ∈ Icc a b} : Set F),
      ∃ D₁ : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc a b ∧ p.2 ≤ upper p.1} ≃ₜ
          (T₁ ∩ {y | A y ∈ Icc a b} : Set F),
        D₀.f8 ∧ D₁.f8 ∧
        (∀ p, A (D₀ p) = (p : E × ℝ).2) ∧
        (∀ p, A (D₁ p) = (p : E × ℝ).2) ∧
        (∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc a b ∧ p.2 ≤ upper p.1},
          (D₀ p : F) = C₀ ⟨p, p.property.1,
            (dtl _ p.property.1).trans p.property.2.1.1, p.property.2.2⟩) ∧
        ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc a b ∧ p.2 ≤ upper p.1},
          (D₁ p : F) = C₁ ⟨p, p.property.1,
            (eEN _ p.property.1).trans p.property.2.1.1, p.property.2.2⟩ := by
  let W : Set (E × ℝ) := {p | p.1 ∈ B ∧ p.2 ∈ Icc a b ∧ p.2 ≤ upper p.1}
  let L : E × ℝ →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ E ℝ).toAffineMap
  have heq {lower : E → ℝ} (hbound : ∀ x ∈ B, lower x ≤ a) :
      ({p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)} ∩
        {p | L p ∈ Icc a b}) = W := by
    ext p
    constructor
    · exact fun hp => ⟨hp.1.1, hp.2, hp.1.2.2⟩
    · exact fun hp => ⟨⟨hp.1, (hbound p.1 hp.1).trans hp.2.1.1, hp.2.2⟩, hp.2.1⟩
  obtain ⟨G₀, hG₀, acTi, acTj⟩ :=
    hC₀.nko L A dGR a b
  obtain ⟨G₁, hG₁, acTk, acTl⟩ :=
    hC₁.nko L A dBZ a b
  let D₀ := (Homeomorph.setCongr (heq dtl).symm).trans
    (G₀.trans (Homeomorph.setCongr rfl))
  let D₁ := (Homeomorph.setCongr (heq eEN).symm).trans
    (G₁.trans (Homeomorph.setCongr rfl))
  exact ⟨D₀, D₁, hG₀.setCongr (heq dtl) rfl,
    hG₁.setCongr (heq eEN) rfl,
    fun p => acTj ⟨p, (heq dtl).symm ▸ p.property⟩,
    fun p => acTl ⟨p, (heq eEN).symm ▸ p.property⟩,
    fun p => acTi ⟨p, (heq dtl).symm ▸ p.property⟩,
    fun p => acTk ⟨p, (heq eEN).symm ▸ p.property⟩⟩
end Homeomorph
end
section
open Set Geometry
namespace AffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem acS1 (A : E →ᵃ[ℝ] ℝ) {q u v : E}
    (hi : AffineIndependent ℝ ![q, u, v]) (hq : A q = 0)
    (hu : A u < 0) (hv : 0 < A v) {β : ℝ} (hβ : 0 < β) (hβv : β < A v) :
    ∃ H : aKz.domain β ≃ₜ
        convexHull ℝ (insert q ({A.aHA u v,
          A.as1 (A.aHA u v) v β} : Set E)),
      H.f8 ∧
        (∀ p, (H p : E) = A.bZf q (A.aHA u v) v p) ∧
        (∀ p, A (H p) = (p : ℝ × ℝ).2) ∧
        (convexHull ℝ (insert q ({A.aHA u v,
          A.as1 (A.aHA u v) v β} : Set E)) ⊆
          convexHull ℝ (insert q ({u, v} : Set E))) ∧
        (convexHull ℝ (insert q ({u, v} : Set E)) ∩ {x | A x = 0} =
          segment ℝ q (A.aHA u v)) ∧
        (∀ p, (H p : E) ∈ segment ℝ u v ↔ (p : ℝ × ℝ).1 = 1) ∧
        (∀ p, (H p : E) ∈ segment ℝ q u ↔ (p : ℝ × ℝ) = (0, 0)) ∧
        ∀ p, (H p : E) ∈ segment ℝ q v ↔ (p : ℝ × ℝ) = (0, 0) := by
  let w := A.aHA u v
  have hw : A w = 0 := A.e0W (hu.trans hv).ne
  have eYK : w ∈ segment ℝ u v :=
    openSegment_subset_segment ℝ u v (A.fs7 hu hv)
  have efu : w ∈ affineSpan ℝ ({u, v} : Set E) :=
    convexHull_subset_affineSpan _ (by rwa [convexHull_pair])
  have bEZ : q ∉ affineSpan ℝ ({u, v} : Set E) := by
    intro h
    have hset : (![q, u, v] : Fin 3 → E) '' ({1, 2} : Set (Fin 3)) = {u, v} := by
      rw [image_insert_eq, image_singleton]
      rfl
    have hmem : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) :=
      (hi.mem_affineSpan_iff (0 : Fin 3) ({1, 2} : Set (Fin 3))).mp
        (by rw [hset]; exact h)
    exact (by decide : (0 : Fin 3) ∉ ({1, 2} : Set (Fin 3))) hmem
  have hqw : q ≠ w := fun h => bEZ (by rw [h]; exact efu)
  have hwv : w ≠ v := by
    intro h
    exact hv.ne' (h ▸ hw)
  have aRR : affineSpan ℝ ({w, v} : Set E) = affineSpan ℝ ({u, v} : Set E) :=
    affineSpan_pair_eq_of_left_mem_of_ne efu hwv
  obtain ⟨H, hH, hval, ju⟩ := A.acS2 hqw hq hw hv.ne' hβ
  have cQ := A.acS3 q hw hv hβ hβv.le
  have abo : convexHull ℝ (insert q ({w, v} : Set E)) ⊆
      convexHull ℝ (insert q ({u, v} : Set E)) := by
    apply convexHull_min ?_ (convex_convexHull ℝ _)
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (by simp)
    · exact convexHull_mono (subset_insert q ({u, v} : Set E))
        (by rwa [convexHull_pair])
    · exact subset_convexHull ℝ _ (by simp)
  refine ⟨H, hH, hval, ju, cQ.trans abo,
    A.f6A hq hu hv, ?_, ?_, ?_⟩
  · intro p
    rw [hval]
    constructor
    · intro hm
      have hspan : A.bZf q w v p ∈ affineSpan ℝ ({w, v} : Set E) := by
        rw [aRR]
        exact convexHull_subset_affineSpan _ (by rwa [convexHull_pair])
      have hvw : A v ≠ A w := by rw [hw]; exact hv.ne'
      have hpoint := A.eEX hvw hspan
        (A.fy5 hq hw hv.ne' p)
      have u7 := A.e5M hqw hq hw hv.ne'
        (hpoint.trans (A.ekm q w v hw (p : ℝ × ℝ).2).symm)
      exact congrArg Prod.fst u7
    · intro hp
      have hm := (A.acS4 hqw hq hw hv hβv.le p.property).mpr hp
      exact (convex_segment u v).segment_subset eYK (right_mem_segment ℝ u v) hm
  · intro p
    constructor
    · intro hm
      have atw : segment ℝ q u ⊆ {x | A x ≤ 0} := by
        rw [← convexHull_pair]
        apply convexHull_min ?_ ((convex_Iic (0 : ℝ)).affine_preimage A)
        intro x hx
        rcases hx with rfl | rfl
        · exact hq.le
        · exact hu.le
      have ht : (p : ℝ × ℝ).2 = 0 := by
        have hle : A (H p) ≤ 0 := atw hm
        rw [ju] at hle
        exact le_antisymm hle p.property.2.1
      have hqu : A u ≠ A q := by rw [hq]; exact hu.ne
      have heq : (H p : E) = q := A.ku9 hqu
        (convexHull_subset_affineSpan _ (by rwa [convexHull_pair]))
        (left_mem_affineSpan_pair ℝ q u) ((ju p).trans (ht.trans hq.symm))
      have hzero : A.bZf q w v (0, 0) = q := by
        rw [ekv, lineMap_apply_zero]
      exact A.e5M hqw hq hw hv.ne'
        ((hval p).symm.trans (heq.trans hzero.symm))
    · intro hp
      rw [hval, hp, ekv, lineMap_apply_zero]
      exact left_mem_segment ℝ q u
  · intro p
    rw [hval]
    exact A.acS5 hqw hq hw hv hβv p.property
end AffineMap
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qa E] [Qb ℝ E]
omit [Qb ℝ E] in
theorem mM1
    {α β : ℝ} {T S : Set E}
    (G : (Icc (0 : ℝ) 1 ×ˢ Icc α β : Set (ℝ × ℝ)) ≃ₜ T)
    (k : Icc (0 : ℝ) 1) (d : Icc α β ≃ₜ S)
    (kH : ∀ t : Icc α β,
      (G ⟨(k, t), ⟨k.property, t.property⟩⟩ : E) = d t)
    (p : (Icc (0 : ℝ) 1 ×ˢ Icc α β : Set (ℝ × ℝ))) :
    (G p : E) ∈ S ↔ (p : ℝ × ℝ).1 = k := by
  constructor
  · intro hp
    let t := d.symm ⟨G p, hp⟩
    have heq : G ⟨(k, t), ⟨k.property, t.property⟩⟩ = G p :=
      Subtype.ext ((kH t).trans (congrArg Subtype.val (d.apply_symm_apply _)))
    exact (congrArg Prod.fst (congrArg Subtype.val (G.injective heq))).symm
  · intro hp
    let t : Icc α β := ⟨(p : ℝ × ℝ).2, p.property.2⟩
    have heq : p = ⟨(k, t), ⟨k.property, t.property⟩⟩ :=
      Subtype.ext (Prod.ext hp rfl)
    rw [heq, kH]
    exact (d t).property
theorem f8.acTa
    [FiniteDimensional ℝ E] {ι : Type*}
    {α β : ℝ} (hαβ : α < β) {T : Set E}
    {G : (Icc (0 : ℝ) 1 ×ˢ Icc α β : Set (ℝ × ℝ)) ≃ₜ T}
    (hG : G.f8) (A : E → ℝ)
    (ju : ∀ p, A (G p) = (p : ℝ × ℝ).2)
    (S : ι → Set E) (k : ι → Icc (0 : ℝ) 1)
    (d : ∀ i, Icc α β ≃ₜ S i)
    (kH : ∀ i (t : Icc α β),
      (G ⟨(k i, t), ⟨(k i).property, t.property⟩⟩ : E) = d i t) :
    ∃ C : ((T ∩ {x | A x = α}) ×ˢ Icc α β : Set (E × ℝ)) ≃ₜ T,
      C.f8 ∧ (∀ p, A (C p) = (p : E × ℝ).2) ∧
      (∀ (x : E) (hx : x ∈ T ∩ {x | A x = α}),
        (C ⟨(x, α), ⟨hx, ⟨le_rfl, hαβ.le⟩⟩⟩ : E) = x) ∧
      ∀ i (p : ((T ∩ {x | A x = α}) ×ˢ Icc α β : Set (E × ℝ))),
        (C p : E) ∈ S i ↔ (p : E × ℝ).1 ∈ S i := by
  obtain ⟨C, hC, hCA, hbase, oA⟩ :=
    hG.qYe hαβ A ju
  refine ⟨C, hC, hCA, hbase, ?_⟩
  intro i p
  let p₀ := G.symm ⟨(p : E × ℝ).1, p.property.1.1⟩
  have hp₀ : (G p₀ : E) = (p : E × ℝ).1 :=
    congrArg Subtype.val (G.apply_symm_apply _)
  have acTb : (p₀ : ℝ × ℝ).2 = α :=
    (ju p₀).symm.trans ((congrArg A hp₀).trans p.property.1.2)
  let u : Icc (0 : ℝ) 1 := ⟨(p₀ : ℝ × ℝ).1, p₀.property.1⟩
  have heq : p₀ = ⟨(u, α), ⟨u.property, ⟨le_rfl, hαβ.le⟩⟩⟩ :=
    Subtype.ext (Prod.ext rfl acTb)
  have hu : (G ⟨(u, α), ⟨u.property, ⟨le_rfl, hαβ.le⟩⟩⟩ : E) =
      (p : E × ℝ).1 := by
    rwa [heq] at hp₀
  calc
    (C p : E) ∈ S i ↔
        (G ⟨(u, (p : E × ℝ).2), ⟨u.property, p.property.2⟩⟩ : E) ∈ S i := by
      rw [oA p u hu]
    _ ↔ (u : ℝ) = k i := mM1 G (k i) (d i) (kH i) _
    _ ↔ (G ⟨(u, α), ⟨u.property, ⟨le_rfl, hαβ.le⟩⟩⟩ : E) ∈ S i :=
      (mM1 G (k i) (d i) (kH i)
        ⟨(u, α), ⟨u.property, ⟨le_rfl, hαβ.le⟩⟩⟩).symm
    _ ↔ (p : E × ℝ).1 ∈ S i := by rw [hu]
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F]
theorem f8.rG0
    {B : Set E} {T R : Set F} {upper : E → ℝ}
    (j4 : ∀ x ∈ B, 0 ≤ upper x)
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : F →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (kS : ∀ p, (C p : F) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    {g : F → ℝ} (hg : fF g T)
    (cFp : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → g (C p) = 0)
    (hgtop : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = upper (p : E × ℝ).1 → g (C p) = 0)
    (v : F) (hv : A.linear v = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → ∀ H : F ≃ₜ F,
      fF (H : F → F) T →
      (∀ y ∈ T, H y = y + (ε * g y) • v) →
      ∃ D : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ (H '' T),
        D.f8 ∧ (∀ p, A (D p) = (p : E × ℝ).2) ∧
        (∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
          (p : E × ℝ).2 = 0 ∨ (p : E × ℝ).2 = upper (p : E × ℝ).1 →
            (D p : F) = C p) ∧
        ∀ p, (D p : F) ∈ H '' R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1 := by
  let S : Set (E × ℝ) := {p | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)}
  have hcopy := hC
  obtain ⟨f, hf, hval⟩ := hcopy
  have hmap : MapsTo f S T := by
    intro p hp
    rw [← hval ⟨p, hp⟩]
    exact (C ⟨p, hp⟩).property
  have hgf : fF (g ∘ f) S := hg.comp hf hmap
  obtain ⟨δ, hδ, sW⟩ := hgf.njW j4
  refine ⟨δ, hδ, fun ε hε H hH oA => ?_⟩
  obtain ⟨K, hK, njX⟩ := sW ε hε
  have hbot (x : E) (hx : x ∈ B) : (g ∘ f) (x, 0) = 0 := by
    change g (f (x, 0)) = 0
    rw [← hval ⟨(x, 0), hx, le_rfl, j4 x hx⟩]
    exact cFp _ rfl
  have htop (x : E) (hx : x ∈ B) : (g ∘ f) (x, upper x) = 0 := by
    change g (f (x, upper x)) = 0
    rw [← hval ⟨(x, upper x), hx, j4 x hx, le_rfl⟩]
    exact hgtop _ rfl
  have i4a : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈
      Icc (0 + ε * (g ∘ f) (p.1, 0))
        (upper p.1 + ε * (g ∘ f) (p.1, upper p.1))} = S := by
    ext p
    constructor
    · intro hp
      have hp' := hp.2
      rw [hbot p.1 hp.1, htop p.1 hp.1, mul_zero, add_zero, add_zero] at hp'
      exact ⟨hp.1, hp'⟩
    · intro hp
      refine ⟨hp.1, ?_⟩
      rw [hbot p.1 hp.1, htop p.1 hp.1, mul_zero, add_zero, add_zero]
      exact hp.2
  let K' : S ≃ₜ S := (Homeomorph.setCongr (rfl : S = S)).trans
    (K.trans (Homeomorph.setCongr i4a))
  have hK' : K'.f8 := hK.setCongr rfl i4a
  have gfg (p : S) : (K' p : E × ℝ) =
      ((p : E × ℝ).1, (p : E × ℝ).2 + ε * g (C p)) := by
    change (K p : E × ℝ) = _
    rw [njX, hval p]
    rfl
  have g0e (p : S) : (K' p : E × ℝ).1 = (p : E × ℝ).1 := by
    simpa only using congrArg (fun w : E × ℝ => w.1) (gfg p)
  have nl4 (p : S) (hp : (p : E × ℝ).2 = 0 ∨
      (p : E × ℝ).2 = upper (p : E × ℝ).1) : K' p = p := by
    apply Subtype.ext
    rw [gfg]
    have hz : g (C p) = 0 := hp.elim (cFp p) (hgtop p)
    rw [hz, mul_zero, add_zero]
  have njY (p : S) :
      (K' p : E × ℝ).2 = upper (K' p : E × ℝ).1 ↔
        (p : E × ℝ).2 = upper (p : E × ℝ).1 := by
    constructor
    · intro hp
      let z : S := ⟨((p : E × ℝ).1, upper (p : E × ℝ).1),
        p.property.1, j4 _ p.property.1, le_rfl⟩
      have hz : K' z = z := nl4 z (Or.inr rfl)
      have heq : K' p = K' z := by
        rw [hz]
        apply Subtype.ext
        apply Prod.ext
        · exact g0e p
        · exact hp.trans (congrArg upper (g0e p))
      exact congrArg (fun w : S => (w : E × ℝ).2) (K'.injective heq)
    · intro hp
      rw [nl4 p (Or.inr hp)]
      exact hp
  let D : S ≃ₜ (H '' T) := K'.symm.trans (C.trans (H.image T))
  have hD : D.f8 := hK'.symm.trans (hC.trans ⟨H, hH, fun _ => rfl⟩)
  refine ⟨D, hD, ?_, ?_, ?_⟩
  · intro p
    let z := K'.symm p
    have aVM : (p : E × ℝ).2 = (z : E × ℝ).2 + ε * g (C z) := by
      have h := congrArg Prod.snd (gfg z)
      simpa only [z, K'.apply_symm_apply] using h
    change A (H (C z)) = (p : E × ℝ).2
    rw [oA (C z) (C z).property, add_comm (C z : F)]
    change A ((ε * g (C z)) • v +ᵥ (C z : F)) = _
    rw [A.map_vadd, map_smul, hv, ju z, aVM]
    change (ε * g (C z)) * 1 + (z : E × ℝ).2 =
      (z : E × ℝ).2 + ε * g (C z)
    ring
  · intro p hp
    have hfix : K'.symm p = p := by
      apply K'.injective
      rw [K'.apply_symm_apply, nl4 p hp]
    change H (C (K'.symm p)) = C p
    rw [hfix, oA (C p) (C p).property, hp.elim (cFp p) (hgtop p),
      mul_zero, zero_smul, add_zero]
  · intro p
    change H (C (K'.symm p)) ∈ H '' R ↔ _
    rw [H.injective.mem_set_image, kS]
    have h := njY (K'.symm p)
    simpa only [K'.apply_symm_apply] using h.symm
end Homeomorph
end
section
open Set Geometry
namespace Geometry
private theorem du8 {E : Type*} [Qa E] [Qb ℝ E]
    {f : E → ℝ} (hf : k7 f univ) :
    k7 (fun y => -f y) univ := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  refine ⟨K, hK, hxK, hKU, ?_⟩
  intro s hs
  obtain ⟨a, ha⟩ := hfK s hs
  exact ⟨-a, fun y hy => congrArg Neg.neg (ha hy)⟩
private theorem i0c {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] {f g : E → ℝ}
    (hf : k7 f univ) (hg : k7 g univ) :
    k7 (fun y => min (f y) (g y)) univ := by
  apply (du8 ((du8 hf).max (du8 hg))).congr
  intro y _
  change -max (-f y) (-g y) = min (f y) (g y)
  by_cases h : f y ≤ g y
  · rw [max_eq_left (neg_le_neg h), min_eq_left h, neg_neg]
  · rw [max_eq_right (neg_le_neg (le_of_not_ge h)),
      min_eq_right (le_of_not_ge h), neg_neg]
private theorem ac0n
    {E ι : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] (I : Finset ι) (hI : I.Nonempty)
    (a : ι → E →ᴬ[ℝ] ℝ) :
    ∃ f : E → ℝ, k7 f univ ∧
      (∀ y, ∃ i ∈ I, f y = a i y) ∧
      ∀ y, 0 ≤ f y ↔ ∀ i ∈ I, 0 ≤ a i y := by
  classical
  induction I using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hI).elim
  | @insert i I hi ih =>
    by_cases hne : I.Nonempty
    · obtain ⟨f, hf, ao3, hnonneg⟩ := ih hne
      refine ⟨fun y => min (a i y) (f y),
        i0c (adV (a i) isOpen_univ) hf, ?_, ?_⟩
      · intro y
        by_cases hle : a i y ≤ f y
        · exact ⟨i, Finset.mem_insert_self _ _, min_eq_left hle⟩
        · obtain ⟨j, hj, hfj⟩ := ao3 y
          exact ⟨j, Finset.mem_insert_of_mem hj, (min_eq_right (le_of_not_ge hle)).trans hfj⟩
      · intro y
        simp only [le_min_iff, hnonneg y, Finset.mem_insert, forall_eq_or_imp]
    · have afB6 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst I
      refine ⟨a i, adV (a i) isOpen_univ, ?_, ?_⟩
      · intro y
        exact ⟨i, Finset.mem_insert_self _ _, rfl⟩
      · intro y
        simp
theorem knl
    {ι : Type*} [Fintype ι] (J : Finset ι) {x : ι → ℝ}
    (hx : x ∈ frontier (ap1 J)) :
    ∃ (ell : (ι → ℝ) →ᴬ[ℝ] ℝ) (w : ι → ℝ)
      (H : Qc (ι → ℝ) (ι → ℝ)),
      ell.contLinear w = 1 ∧ x ∈ H.source ∧ H x = x ∧ ell x = 0 ∧
      H ∈ jz (ι → ℝ) ∧
      ∀ y ∈ H.source, y ∈ ap1 J ↔ 0 ≤ ell (H y) := by
  classical
  have hxD : x ∈ ap1 J := (fxK J).frontier_subset hx
  have aaD : ∃ i ∈ J, |x i| = 1 := by
    by_contra hn
    push Not at hn
    let U : Set (ι → ℝ) := ⋂ i ∈ J, {y | |y i| < 1}
    have hU : IsOpen U := isOpen_biInter_finset fun i _ =>
      isOpen_lt (continuous_apply i).abs continuous_const
    have hxU : x ∈ U := by
      simp only [U, mem_iInter, mem_ofPred_eq]
      exact fun i hi => lt_of_le_of_ne (hxD i hi) (hn i hi)
    have hUD : U ⊆ ap1 J := by
      intro y hy i hi
      exact (mem_iInter₂.mp hy i hi).le
    exact hx.2 (mem_interior.mpr ⟨U, hUD, hU, hxU⟩)
  let I := J.filter (fun i => |x i| = 1)
  have hI : I.Nonempty := by
    obtain ⟨i, hi, hxi⟩ := aaD
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
  have hsign (i : ι) (hi : i ∈ I) : x i = 1 ∨ x i = -1 :=
    (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (Finset.mem_filter.mp hi).2
  let a : ι → (ι → ℝ) →ᴬ[ℝ] ℝ := fun i =>
    ContinuousAffineMap.const ℝ (ι → ℝ) 1 -
      x i • (ContinuousLinearMap.proj i).toContinuousAffineMap
  have ha (i : ι) (y : ι → ℝ) : a i y = 1 - x i * y i := rfl
  have haw (i : ι) (hi : i ∈ I) : (a i).contLinear (-x) = 1 := by
    change 0 - x i * (-x i) = 1
    rcases hsign i hi with h | h <;> rw [h] <;> norm_num
  have hax (i : ι) (hi : i ∈ I) : a i x = 0 := by
    rw [ha]
    rcases hsign i hi with h | h <;> rw [h] <;> norm_num
  obtain ⟨f, hf, ao3, hnonneg⟩ := ac0n I hI a
  obtain ⟨i0, hi0⟩ := hI
  have hfx : f x = a i0 x := by
    obtain ⟨i, hi, hfi⟩ := ao3 x
    rw [hfi, hax i hi, hax i0 hi0]
  obtain ⟨H, hxH, hHx, _, _, apQ, _, _, ju⟩ :=
    OpenPartialHomeomorph.mJE hf convex_univ
      (fun i : {i // i ∈ I} => a i) (-x) (fun i => haw i i.property)
      (fun y _ => by obtain ⟨i, hi, hfi⟩ := ao3 y; exact ⟨⟨i, hi⟩, hfi⟩)
      (a i0) (haw i0 hi0) (mem_univ x) hfx
  let U : Set (ι → ℝ) :=
    (⋂ i ∈ J \ I, {y | |y i| < 1}) ∩
      (⋂ i ∈ I, {y | -1 < x i * y i})
  have hU : IsOpen U :=
    (isOpen_biInter_finset fun i _ =>
      isOpen_lt (continuous_apply i).abs continuous_const).inter
    (isOpen_biInter_finset fun i _ =>
      isOpen_lt continuous_const (continuous_const.mul (continuous_apply i)))
  have hxU : x ∈ U := by
    constructor
    · simp only [mem_iInter, mem_ofPred_eq]
      intro i hi
      have hiJ := (Finset.mem_sdiff.mp hi).1
      have hni := (Finset.mem_sdiff.mp hi).2
      exact lt_of_le_of_ne (hxD i hiJ) (fun he => hni (Finset.mem_filter.mpr ⟨hiJ, he⟩))
    · simp only [mem_iInter, mem_ofPred_eq]
      intro i hi
      rcases hsign i hi with h | h <;> rw [h] <;> norm_num
  have hmem (y : ι → ℝ) (hy : y ∈ U) :
      y ∈ ap1 J ↔ 0 ≤ f y := by
    rw [hnonneg]
    constructor
    · intro hyD i hi
      rw [ha]
      have hib := hyD i (Finset.mem_filter.mp hi).1
      rcases hsign i hi with h | h
      · rw [h, one_mul]
        linarith [(abs_le.mp hib).2]
      · rw [h, neg_one_mul]
        linarith [(abs_le.mp hib).1]
    · intro bZQ i hiJ
      by_cases hi : i ∈ I
      · have hp := bZQ i hi
        rw [ha] at hp
        have hn : -1 < x i * y i := mem_iInter₂.mp hy.2 i hi
        rcases hsign i hi with h | h
        · rw [h, one_mul] at hp hn
          exact abs_le.mpr ⟨hn.le, by linarith⟩
        · rw [h, neg_one_mul] at hp hn
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact (mem_iInter₂.mp hy.1 i (Finset.mem_sdiff.mpr ⟨hiJ, hi⟩)).le
  refine ⟨a i0, -x, H.restr U, haw i0 hi0,
    ⟨hxH, by simpa only [hU.interior_eq] using hxU⟩, hHx, hax i0 hi0,
    closedUnderRestriction' apQ hU, ?_⟩
  intro y hy
  change y ∈ ap1 J ↔ 0 ≤ a i0 (H y)
  rw [ju y hy.1]
  exact hmem y (interior_subset hy.2)
end Geometry
end
section
open Set
namespace alF
noncomputable def cdH : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ)
theorem g0n (x : (ℝ × ℝ) × ℝ) :
    cdH x = ((x.1.1, -x.1.2), x.2) := rfl
theorem acZV : Function.Involutive cdH := by
  intro x
  simp only [g0n, neg_neg]
theorem acZW : cdH 0 = 0 := by
  exact map_zero cdH
theorem ku7 (r : ℝ) (x : (ℝ × ℝ) × ℝ) :
    cdH x ∈ box r ↔ x ∈ box r := by
  simp only [bUT, Metric.mem_closedBall, dist_zero_right,
    g0n, Prod.norm_def, norm_neg]
theorem acZX (r : ℝ) : cdH '' box r = box r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (ku7 r y).mpr hy
  · intro hx
    exact ⟨cdH x, (ku7 r x).mpr hx,
      acZV x⟩
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem acZY (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (r : ℝ) :
    (cdH.toContinuousAffineEquiv.trans f) '' box r = f '' box r := by
  change (f ∘ cdH) '' box r = f '' box r
  rw [image_comp, acZX]
theorem acZZ
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (x : E) :
    (cdH.toContinuousAffineEquiv.trans f).symm x =
      cdH (f.symm x) := rfl
end alF
end
section
open Set Geometry
namespace alF
noncomputable def aYr (r a b : ℝ) :
    ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  ((ContinuousAffineMap.id ℝ ℝ).prodMap
    (((b - a) / (2 * r)) • ContinuousAffineMap.id ℝ ℝ +
      ContinuousAffineMap.const ℝ ℝ ((a + b) / 2))).prodMap
        (ContinuousAffineMap.id ℝ ℝ)
theorem i4u (r a b : ℝ) (x : (ℝ × ℝ) × ℝ) :
    aYr r a b x =
      ((x.1.1, (b - a) / (2 * r) * x.1.2 + (a + b) / 2), x.2) := rfl
theorem e4q {r a b : ℝ}
    (hr : 0 < r) (hab : a < b) :
    Function.Injective (aYr r a b) ∧
      aYr r a b '' box r =
        (Icc (-r) r ×ˢ Icc a b) ×ˢ Icc (-r) r ∧
      (∀ t z, aYr r a b ((t, -r), z) = ((t, a), z)) ∧
      ∀ t z, aYr r a b ((t, r), z) = ((t, b), z) := by
  let k : ℝ := (b - a) / (2 * r)
  let m : ℝ := (a + b) / 2
  have hk : 0 < k := div_pos (sub_pos.mpr hab) (mul_pos (by norm_num) hr)
  have hleft : k * (-r) + m = a := by
    dsimp [k, m]
    field_simp [hr.ne']
    <;> ring
  have hright : k * r + m = b := by
    dsimp [k, m]
    field_simp [hr.ne']
    <;> ring
  have hmem (s : ℝ) : s ∈ Icc (-r) r ↔ k * s + m ∈ Icc a b := by
    constructor
    · intro hs
      constructor
      · have h := mul_le_mul_of_nonneg_left hs.1 hk.le
        linarith
      · have h := mul_le_mul_of_nonneg_left hs.2 hk.le
        linarith
    · intro hs
      constructor
      · apply (mul_le_mul_iff_right₀ hk).mp
        linarith [hs.1]
      · apply (mul_le_mul_iff_right₀ hk).mp
        linarith [hs.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have ht : x.1.1 = y.1.1 := by
      simpa only [i4u] using
        congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) hxy
    have hz : x.2 = y.2 := by
      simpa only [i4u] using
        congrArg (fun z : (ℝ × ℝ) × ℝ => z.2) hxy
    have hs : k * x.1.2 + m = k * y.1.2 + m :=
      congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2) hxy
    exact Prod.ext (Prod.ext ht (mul_left_cancel₀ hk.ne' (add_right_cancel hs))) hz
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨hx.1.1, (hmem x.1.2).mp hx.1.2⟩, hx.2⟩
    · intro hy
      let s : ℝ := (y.1.2 - m) / k
      have c9u : k * s + m = y.1.2 := by
        dsimp [s]
        rw [mul_div_cancel₀ _ hk.ne']
        ring
      have hs : s ∈ Icc (-r) r := (hmem s).mpr (c9u.symm ▸ hy.1.2)
      refine ⟨((y.1.1, s), y.2), ⟨⟨hy.1.1, hs⟩, hy.2⟩, ?_⟩
      exact Prod.ext (Prod.ext rfl c9u) rfl
  · intro t z
    exact Prod.ext (Prod.ext rfl hleft) rfl
  · intro t z
    exact Prod.ext (Prod.ext rfl hright) rfl
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem acMW {r a b : ℝ}
    (hr : 0 < r) (hab : a < b) {g : ((ℝ × ℝ) × ℝ) → E}
    (hg : fF g ((Icc (-r) r ×ˢ Icc a b) ×ˢ Icc (-r) r))
    (hinj : InjOn g ((Icc (-r) r ×ˢ Icc a b) ×ˢ Icc (-r) r)) :
    fF (g ∘ aYr r a b) (box r) ∧
      InjOn (g ∘ aYr r a b) (box r) ∧
      (g ∘ aYr r a b) '' box r =
        g '' ((Icc (-r) r ×ˢ Icc a b) ×ˢ Icc (-r) r) ∧
      c8 ((ℝ × ℝ) × ℝ)
        ((g ∘ aYr r a b) '' box r)
        ((g ∘ aYr r a b) '' cpZ r) := by
  obtain ⟨iPW, dsp, _, _⟩ := e4q hr hab
  have hmap : MapsTo (aYr r a b) (box r)
      ((Icc (-r) r ×ˢ Icc a b) ×ˢ Icc (-r) r) := by
    intro x hx
    exact dsp.subset (mem_image_of_mem _ hx)
  have hcopy := ei1 hr
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hN : fF (aYr r a b) (box r) :=
    ⟨K, hK, hKs, K.wY (aYr r a b)⟩
  have hcomp := hg.comp hN hmap
  have rMB : InjOn (g ∘ aYr r a b) (box r) := by
    intro x hx y hy hxy
    exact iPW (hinj (hmap hx) (hmap hy) hxy)
  refine ⟨hcomp, rMB, ?_, (ei1 hr).image hcomp rMB⟩
  calc
    (g ∘ aYr r a b) '' box r =
        g '' (aYr r a b '' box r) :=
      (image_image g (aYr r a b) (box r)).symm
    _ = _ := congrArg (g '' ·) dsp
end alF
end
section
open Set
namespace Polygon
theorem qU7 {ι : Type*} [Finite ι] [Nonempty ι]
    (n : ι → ℕ) (P : ∀ i, Polygon (ℝ × ℝ) (n i + 3))
    (hP : ∀ i, (P i).vH) (hinj : ∀ i, Function.Injective (P i))
    (hdisj : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))) :
    ∃ i, ∀ j, i ≠ j → Disjoint (closure (P i).inside) ((P j).boundary ℝ) := by
  obtain ⟨s, hs⟩ := (finite_range (fun i => closure (P i).inside)).isPWO.exists_minimal
    (range_nonempty (fun i => closure (P i).inside))
  obtain ⟨i, rfl⟩ := hs.1
  refine ⟨i, fun j hij => ?_⟩
  rcases (P i).iPa (P j)
    (hP i) (hinj i) (hP j) (hinj j) (hdisj hij) with lU | abY
  · have hsub := (P i).ef8 (P j)
      (hP i) (hinj i) (hP j) (hinj j) lU
    have wL : closure (P i).inside ⊆ closure (P j).inside :=
      hs.2 (mem_range_self j) (hsub.trans subset_closure)
    obtain ⟨x, hxb⟩ := ((P i).cvZ (hP i) (hinj i)).nonempty
    have an3 : x ∈ closure (P i).inside := by
      rw [← (P i).aDc (hP i) (hinj i)] at hxb
      exact frontier_subset_closure hxb
    exact ((hsub (wL an3)).1 hxb).elim
  · apply Set.disjoint_left.mpr
    intro x hx hxj
    rw [(P i).dgE (hP i) (hinj i)] at hx
    exact hx (abY hxj)
theorem iNo {ι : Type*} [Finite ι] [Nonempty ι]
    (n : ι → ℕ) (P : ∀ i, Polygon (ℝ × ℝ) (n i + 3))
    (hP : ∀ i, (P i).vH) (hinj : ∀ i, Function.Injective (P i))
    (hdisj : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))) :
    ∃ i, c8 (ℝ × ℝ) (closure (P i).inside) ((P i).boundary ℝ) ∧
      closure (P i).inside ∩ (⋃ j, (P j).boundary ℝ) = (P i).boundary ℝ ∧
      Disjoint (P i).inside (⋃ j, (P j).boundary ℝ) := by
  classical
  obtain ⟨i, hi⟩ := qU7 n P hP hinj hdisj
  have heq : closure (P i).inside ∩ (⋃ j, (P j).boundary ℝ) = (P i).boundary ℝ := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxb⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxb
      by_cases hij : i = j
      · subst j
        exact hxj
      · exact (Set.disjoint_left.mp (hi j hij) hx hxj).elim
    · intro x hx
      refine ⟨?_, mem_iUnion.mpr ⟨i, hx⟩⟩
      rw [← (P i).aDc (hP i) (hinj i)] at hx
      exact frontier_subset_closure hx
  refine ⟨i, (P i).aK1 (hP i) (hinj i), heq, ?_⟩
  apply Set.disjoint_left.mpr
  intro x hx hxb
  exact hx.1 (heq ▸ (show x ∈ closure (P i).inside ∩ (⋃ j, (P j).boundary ℝ) from
    ⟨subset_closure hx, hxb⟩))
end Polygon
end
section
open Set
namespace Polygon
theorem acQi {ι : Type*} [Finite ι] [Nonempty ι]
    (n : ι → ℕ) (P : ∀ i, Polygon (ℝ × ℝ) (n i + 3))
    (hP : ∀ i, (P i).vH) (hinj : ∀ i, Function.Injective (P i))
    (q : ℝ × ℝ)
    (hinter : Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q})) :
    ∃ i, ∀ j, Disjoint (P i).inside ((P j).boundary ℝ) := by
  obtain ⟨s, hs⟩ := (finite_range (fun i => (P i).inside)).isPWO.exists_minimal
    (range_nonempty (fun i => (P i).inside))
  obtain ⟨i, rfl⟩ := hs.1
  refine ⟨i, fun j => ?_⟩
  by_cases hij : i = j
  · subst j
    exact Set.disjoint_left.mpr (fun _ hx hxb => hx.1 hxb)
  rcases (P i).acQj (P j)
      (hP i) (hinj i) (hP j) (hinj j) q (hinter hij) with hsub | hdisj
  · have wL : (P i).inside ⊆ (P j).inside := hs.2 (mem_range_self j) hsub
    have heq : (P i).inside = (P j).inside := Subset.antisymm wL hsub
    have hbound : (P i).boundary ℝ = (P j).boundary ℝ := by
      rw [← (P i).aDc (hP i) (hinj i),
        ← (P j).aDc (hP j) (hinj j), heq]
    obtain ⟨x, hx, hxq⟩ := ((P i).rJj (hP i) (hinj i) q).nonempty
    exact (hxq (hinter hij ⟨hx, hbound ▸ hx⟩)).elim
  · exact hdisj
theorem acQk {ι : Type*}
    [Finite ι] [Nonempty ι] (n : ι → ℕ) (P : ∀ i, Polygon (ℝ × ℝ) (n i + 3))
    (hP : ∀ i, (P i).vH) (hinj : ∀ i, Function.Injective (P i))
    (q : ℝ × ℝ)
    (hinter : Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q})) :
    ∃ i, c8 (ℝ × ℝ) (closure (P i).inside) ((P i).boundary ℝ) ∧
      closure (P i).inside ∩ (⋃ j, (P j).boundary ℝ) = (P i).boundary ℝ ∧
      Disjoint (P i).inside (⋃ j, (P j).boundary ℝ) := by
  obtain ⟨i, hi⟩ := acQi n P hP hinj q hinter
  have hd : Disjoint (P i).inside (⋃ j, (P j).boundary ℝ) := Set.disjoint_iUnion_right.mpr hi
  refine ⟨i, (P i).aK1 (hP i) (hinj i), ?_, hd⟩
  apply Subset.antisymm
  · rintro x ⟨hx, hxb⟩
    rw [closure_eq_self_union_frontier, (P i).aDc (hP i) (hinj i)] at hx
    rcases hx with aJB | hxbound
    · exact (Set.disjoint_left.mp hd aJB hxb).elim
    · exact hxbound
  · intro x hx
    refine ⟨?_, mem_iUnion.mpr ⟨i, hx⟩⟩
    rw [← (P i).aDc (hP i) (hinj i)] at hx
    exact frontier_subset_closure hx
end Polygon
end
section
open Set Metric
namespace Polygon
theorem kfu {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) :
    aPk (ℝ × ℝ) (closure P.inside) (P.boundary ℝ) := by
  obtain ⟨hb, C, hC, hcv, hne, e, _, fq⟩ :=
    P.aK1 hP hinj
  exact (mHc hC hcv hne).bnm hb e fq
theorem qVe {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) :
    ∃ e : closure P.inside ≃ₜ closedBall (0 : ℝ × ℝ) 1,
      ∀ x : closure P.inside, (x : ℝ × ℝ) ∈ P.boundary ℝ ↔
        (e x : ℝ × ℝ) ∈ sphere (0 : ℝ × ℝ) 1 :=
  (P.kfu hP hinj).2
end Polygon
end
section
open Set Geometry alF
namespace alF
theorem rI9 (r : ℝ) : base r = Metric.closedBall 0 r := by
  ext p
  simp only [base, mem_prod, mem_Icc, Metric.mem_closedBall, dist_zero_right,
    Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
end alF
namespace Geometry.SimplicialComplex
theorem acPS
    (H : Finset (((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ))
    (hp : ∀ A ∈ H, A ((0 : ℝ × ℝ), (1 : ℝ)) ≤ 1)
    (aaD : ∃ A ∈ H, A ((0 : ℝ × ℝ), (1 : ℝ)) = 1)
    {U : Set ((ℝ × ℝ) × ℝ)} (hU : IsOpen U)
    (hpU : ((0 : ℝ × ℝ), (1 : ℝ)) ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : (ℝ × ℝ) → ℝ) (V : Set ((ℝ × ℝ) × ℝ)) (r : ℝ),
      Qg f ∧ f 0 = 1 ∧ IsOpen V ∧ ((0 : ℝ × ℝ), (1 : ℝ)) ∈ V ∧
      V ⊆ U ∧ r ∈ Ioo 0 ε ∧
      fF f (base r) ∧
      (fun x => (x, f x)) '' base r ⊆ V ∧
      c8 (ℝ × ℝ)
        ((fun x => (x, f x)) '' base r)
        ((fun x => (x, f x)) '' bgk r) ∧
      (∀ T ⊆ base r,
        (frontier {p | ∀ A ∈ H, A p ≤ 1} ∩ V) ∩ Prod.fst ⁻¹' T =
          (fun x => (x, f x)) '' T) ∧
      (∃ O : Set ((ℝ × ℝ) × ℝ), IsOpen O ∧ ((0 : ℝ × ℝ), (1 : ℝ)) ∈ O ∧
        frontier {p | ∀ A ∈ H, A p ≤ 1} ∩ O ⊆ (fun x => (x, f x)) '' base r) ∧
      ∀ a b d e : ℝ, a < b → d < e → (Icc a b ×ˢ Icc d e) ⊆ base r →
        c8 (ℝ × ℝ)
          ((fun x => (x, f x)) '' (Icc a b ×ˢ Icc d e))
          ((fun x => (x, f x)) '' (({a, b} ×ˢ Icc d e) ∪ (Icc a b ×ˢ {d, e}))) := by
  obtain ⟨f, V, hf, hf0, hV, hpV, hVU, _, cW, asx⟩ :=
    acPT H hp aaD hU hpU
  have hpre : IsOpen ((fun x => (x, f x)) ⁻¹' V) :=
    hV.preimage (continuous_id.prodMk hf)
  have hzero : (0 : ℝ × ℝ) ∈ (fun x => (x, f x)) ⁻¹' V := by
    change (0, f 0) ∈ V
    rw [hf0]
    exact hpV
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hpre 0 hzero
  let r := min (ε / 2) (δ / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hδ)
  have hrε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hrδ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have kuQ : (fun x => (x, f x)) '' base r ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    apply hδV
    rw [rI9] at hx
    exact Metric.closedBall_subset_ball hrδ hx
  have hbase := b22 hr
  have hcopy := hbase
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have bo8 : fF f (base r) := by
    rw [← hKs]
    exact asx K hK
  have adD (T : Set (ℝ × ℝ)) (hT : T ⊆ base r) :
      (frontier {p | ∀ A ∈ H, A p ≤ 1} ∩ V) ∩ Prod.fst ⁻¹' T =
        (fun x => (x, f x)) '' T := by
    ext p
    constructor
    · rintro ⟨hpF, hpT⟩
      have cs7 := cW.subset hpF
      exact ⟨p.1, hpT, Prod.ext rfl cs7.1.symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hxV := kuQ ⟨x, hT hx, rfl⟩
      exact ⟨cW.symm.subset ⟨rfl, hxV⟩, hx⟩
  refine ⟨f, V, r, hf, hf0, hV, hpV, hVU, ⟨hr, hrε⟩, bo8, kuQ,
    hbase.graph bo8, adD, ?_, ?_⟩
  · let O := V ∩ Prod.fst ⁻¹' interior (base r)
    have acPU : (0 : ℝ × ℝ) ∈ interior (base r) := by
      rw [rI9]
      exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)
    refine ⟨O, hV.inter (isOpen_interior.preimage continuous_fst),
      ⟨hpV, acPU⟩, ?_⟩
    intro x hx
    exact (adD (base r) Subset.rfl).subset
      ⟨⟨hx.1, hx.2.1⟩, (show x.1 ∈ base r from interior_subset hx.2.2)⟩
  · intro a b d e hab hde hsub
    have afm := (aa2 hab).prod (aa2 hde)
    exact afm.aqT bo8.graph hsub
      (fun _ _ _ _ h => congrArg Prod.fst h)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Polygon
variable {E F ι : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem njh (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hPe : ∀ i, (P i).vH) (hPi : ∀ i, Function.Injective (P i))
    {s r : Set E} {t : Set F} (hcover : s = r ∪ ⋃ i, (P i).boundary ℝ)
    (hpair : Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ r))
    (e : s ≃ₜ t) (he : e.f8) :
    ∃ (f : E → F) (N : ι → ℕ) (Q : ∀ i, Polygon F (N i + 3)),
      fF f s ∧ (∀ x : s, (e x : F) = f x) ∧
      (∀ i, Function.Injective (Q i) ∧ (Q i).vH ∧
        (Q i).boundary ℝ = f '' (P i).boundary ℝ) ∧
      t = f '' r ∪ ⋃ i, (Q i).boundary ℝ ∧
      Pairwise (fun i j => (Q i).boundary ℝ ∩ (Q j).boundary ℝ ⊆ f '' r) := by
  classical
  obtain ⟨f, hf, hef⟩ := he
  have aFO (i : ι) : (P i).boundary ℝ ⊆ s := by
    intro x hx
    rw [hcover]
    exact Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
  have hfi : InjOn f s := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  have himage : f '' s = t := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have bYG (i : ι) := (P i).brO (hPe i) (hPi i)
    hf (aFO i) (hfi.mono (aFO i))
  choose N Q hQi hQe hQb using bYG
  refine ⟨f, N, Q, hf, hef, fun i => ⟨hQi i, hQe i, hQb i⟩, ?_, ?_⟩
  · rw [← himage, hcover, image_union, image_iUnion]
    simp only [hQb]
  · intro i j hij y hy
    rw [hQb i, hQb j] at hy
    obtain ⟨x, hxi, hxy⟩ := hy.1
    obtain ⟨z, hzj, hzy⟩ := hy.2
    have hxz : x = z := hfi (aFO i hxi) (aFO j hzj) (hxy.trans hzy.symm)
    exact ⟨x, hpair hij ⟨hxi, hxz.symm ▸ hzj⟩, hxy⟩
end Polygon
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F]
theorem f8.rGD
    {B : Set E} {T : Set F} {upper bottom : E → ℝ}
    (j4 : ∀ x ∈ B, 0 ≤ upper x)
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : F →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    {g : F → ℝ} (hg : fF g T)
    (cFp : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → g (C p) = bottom (p : E × ℝ).1)
    (hgtop : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = upper (p : E × ℝ).1 → g (C p) = 0)
    (v : F) (hv : A.linear v = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ H : F ≃ₜ F,
      fF (H : F → F) T →
      (∀ y ∈ T, H y = y + (t * g y) • v) →
      ∃ D : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (t * bottom p.1) (upper p.1)} ≃ₜ
          (H '' T), D.f8 ∧ (∀ p, A (D p) = (p : E × ℝ).2) ∧
        (∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (t * bottom p.1) (upper p.1)},
          (p : E × ℝ).2 = upper (p : E × ℝ).1 →
          (D p : F) = C ⟨((p : E × ℝ).1, upper (p : E × ℝ).1),
            p.property.1, j4 _ p.property.1, le_rfl⟩) ∧
        ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (t * bottom p.1) (upper p.1)},
          ∃ z : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
            (z : E × ℝ).1 = (p : E × ℝ).1 ∧ (D p : F) = H (C z) ∧
              ((p : E × ℝ).2 = upper (p : E × ℝ).1 ↔
                (z : E × ℝ).2 = upper (z : E × ℝ).1) := by
  let S : Set (E × ℝ) := {p | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)}
  have hcopy := hC
  obtain ⟨f, hf, hval⟩ := hcopy
  have hmap : MapsTo f S T := by
    intro p hp
    rw [← hval ⟨p, hp⟩]
    exact (C ⟨p, hp⟩).property
  have hgf : fF (g ∘ f) S := hg.comp hf hmap
  obtain ⟨δ, hδ, sW⟩ := hgf.njW j4
  refine ⟨δ, hδ, fun t ht H hH oA => ?_⟩
  obtain ⟨K, hK, njX⟩ := sW t ht
  let U : Set (E × ℝ) := {p | p.1 ∈ B ∧ p.2 ∈ Icc (t * bottom p.1) (upper p.1)}
  have hbot (x : E) (hx : x ∈ B) : (g ∘ f) (x, 0) = bottom x := by
    change g (f (x, 0)) = bottom x
    rw [← hval ⟨(x, 0), hx, le_rfl, j4 x hx⟩]
    exact cFp _ rfl
  have htop (x : E) (hx : x ∈ B) : (g ∘ f) (x, upper x) = 0 := by
    change g (f (x, upper x)) = 0
    rw [← hval ⟨(x, upper x), hx, j4 x hx, le_rfl⟩]
    exact hgtop _ rfl
  have i4a : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈
      Icc (0 + t * (g ∘ f) (p.1, 0))
        (upper p.1 + t * (g ∘ f) (p.1, upper p.1))} = U := by
    ext p
    constructor
    · intro hp
      have hh := hp.2
      rw [hbot p.1 hp.1, htop p.1 hp.1, mul_zero, add_zero, zero_add] at hh
      exact ⟨hp.1, hh⟩
    · intro hp
      refine ⟨hp.1, ?_⟩
      rw [hbot p.1 hp.1, htop p.1 hp.1, mul_zero, add_zero, zero_add]
      exact hp.2
  let K' : S ≃ₜ U := (Homeomorph.setCongr (rfl : S = S)).trans
    (K.trans (Homeomorph.setCongr i4a))
  have hK' : K'.f8 := hK.setCongr rfl i4a
  have gfg (p : S) : (K' p : E × ℝ) =
      ((p : E × ℝ).1, (p : E × ℝ).2 + t * g (C p)) := by
    change (K p : E × ℝ) = _
    rw [njX, hval p]
    rfl
  have g0e (p : S) : (K' p : E × ℝ).1 = (p : E × ℝ).1 := by
    have h := congrArg (fun z : E × ℝ => z.1) (gfg p)
    exact h
  have rHW (p : S) (hp : (p : E × ℝ).2 = upper (p : E × ℝ).1) :
      (K' p : E × ℝ) = (p : E × ℝ) := by
    rw [gfg, hgtop p hp, mul_zero, add_zero]
  have njY (p : S) :
      (K' p : E × ℝ).2 = upper (K' p : E × ℝ).1 ↔
        (p : E × ℝ).2 = upper (p : E × ℝ).1 := by
    constructor
    · intro hp
      let z : S := ⟨((p : E × ℝ).1, upper (p : E × ℝ).1),
        p.property.1, j4 _ p.property.1, le_rfl⟩
      have heq : K' p = K' z := by
        apply Subtype.ext
        rw [rHW z rfl]
        exact Prod.ext (g0e p) (hp.trans (congrArg upper (g0e p)))
      exact congrArg (fun w : S => (w : E × ℝ).2) (K'.injective heq)
    · intro hp
      rw [rHW p hp]
      exact hp
  let D : U ≃ₜ (H '' T) := K'.symm.trans (C.trans (H.image T))
  have hD : D.f8 := hK'.symm.trans (hC.trans ⟨H, hH, fun _ => rfl⟩)
  have hbase (p : U) : (K'.symm p : E × ℝ).1 = (p : E × ℝ).1 := by
    have h := g0e (K'.symm p)
    simpa only [K'.apply_symm_apply] using h.symm
  have aZf (p : U) : (p : E × ℝ).2 = upper (p : E × ℝ).1 ↔
      (K'.symm p : E × ℝ).2 = upper (K'.symm p : E × ℝ).1 := by
    simpa only [K'.apply_symm_apply] using njY (K'.symm p)
  refine ⟨D, hD, ?_, ?_, fun p => ⟨K'.symm p, hbase p, rfl, aZf p⟩⟩
  · intro p
    let z := K'.symm p
    have aVM : (p : E × ℝ).2 = (z : E × ℝ).2 + t * g (C z) := by
      have h := congrArg Prod.snd (gfg z)
      simpa only [z, K'.apply_symm_apply] using h
    change A (H (C z)) = (p : E × ℝ).2
    rw [oA (C z) (C z).property, add_comm (C z : F)]
    change A ((t * g (C z)) • v +ᵥ (C z : F)) = _
    rw [A.map_vadd, map_smul, hv, ju z, aVM]
    change (t * g (C z)) * 1 + (z : E × ℝ).2 =
      (z : E × ℝ).2 + t * g (C z)
    ring
  · intro p hp
    let z : S := ⟨((p : E × ℝ).1, upper (p : E × ℝ).1),
      p.property.1, j4 _ p.property.1, le_rfl⟩
    have hzero : K'.symm p = z := Subtype.ext (Prod.ext (hbase p)
      (((aZf p).mp hp).trans (congrArg upper (hbase p))))
    change H (C (K'.symm p)) = C z
    rw [hzero, oA (C z) (C z).property, hgtop z rfl,
      mul_zero, zero_smul, add_zero]
end Homeomorph
end
section
open Set Geometry
open scoped BigOperators
namespace Geometry
variable {ι : Type*} [Fintype ι]
theorem acNk {x : ι → ℝ}
    (hx : x ∈ Metric.closedBall (0 : ι → ℝ) 1) (hne : x ≠ fun _ => 1) :
    ∑ i, x i < (Fintype.card ι : ℝ) := by
  have hn : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hle (i : ι) : x i ≤ 1 :=
    (eg8 (.inl i) x).trans hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hlt : x i < 1 := lt_of_le_of_ne (hle i) hi
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hle j)
      ⟨i, Finset.mem_univ i, hlt⟩
theorem abGR [Nonempty ι] {s : Set (ι → ℝ)}
    (hs : Qe s) (hsub : s ⊆ Metric.closedBall (0 : ι → ℝ) 1)
    (hp : (fun _ : ι => (1 : ℝ)) ∉ s) :
    ∃ r : ℝ, -(Fintype.card ι : ℝ) < r ∧ r < Fintype.card ι ∧
      ∀ x ∈ s, ∑ i, x i < r := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hne : s.Nonempty
  · obtain ⟨x, hx, hmax⟩ := hs.exists_isMaxOn hne
      (by fun_prop : Continuous (fun y : ι → ℝ => ∑ i, y i)).continuousOn
    have bLi := acNk (hsub hx) (fun he => hp (he ▸ hx))
    have hlt : max (∑ i, x i) (-(Fintype.card ι : ℝ)) < Fintype.card ι :=
      max_lt bLi (by linarith)
    obtain ⟨r, hr, hrn⟩ := exists_between hlt
    exact ⟨r, (le_max_right _ _).trans_lt hr, hrn,
      fun y hy => (hmax hy).trans_lt ((le_max_left _ _).trans_lt hr)⟩
  · refine ⟨0, by linarith, hcard, fun x hx => ?_⟩
    exact (hne ⟨x, hx⟩).elim
end Geometry
end
section
open Set Geometry
namespace ayp
abbrev Ambient := (ℝ × ℝ) × ℝ
def coordinate (i : Fin 3) : Ambient →L[ℝ] ℝ :=
  ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ),
    ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ] i
def vector (v : Fin 3 → ℝ) : Ambient := ((v 0, v 1), v 2)
theorem f7Z (v : Fin 3 → ℝ) (i : Fin 3) :
    coordinate i (vector v) = v i := by
  fin_cases i <;> rfl
theorem mNo (x : Ambient) : vector (fun i => coordinate i x) = x := rfl
theorem norm_le_iff (x : Ambient) (r : ℝ) :
    ‖x‖ ≤ r ↔ ∀ i : Fin 3, |coordinate i x| ≤ r := by
  change max (max |x.1.1| |x.1.2|) |x.2| ≤ r ↔ _
  rw [max_le_iff, max_le_iff]
  constructor
  · intro h i
    fin_cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  · intro h
    exact ⟨⟨h 0, h 1⟩, h 2⟩
theorem gTi (x : Ambient) (i : Fin 3) :
    |coordinate i x| ≤ ‖x‖ := (norm_le_iff x ‖x‖).mp le_rfl i
theorem rF1 (x : Ambient) :
    ∃ i : Fin 3, |coordinate i x| = ‖x‖ := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image
    (fun j : Fin 3 => |coordinate j x|) Finset.univ_nonempty
  exact ⟨i, le_antisymm (gTi x i)
    ((norm_le_iff x _).mpr (fun j => hi j (Finset.mem_univ j)))⟩
def kul (i : Fin 3 ⊕ Fin 3) : Ambient →L[ℝ] ℝ :=
  match i with
  | .inl j => coordinate j
  | .inr j => -coordinate j
theorem acLw (x : Ambient) (i : Fin 3 ⊕ Fin 3) :
    kul i x ≤ ‖x‖ := by
  cases i with
  | inl j => exact (le_abs_self _).trans (gTi x j)
  | inr j => exact (neg_le_abs _).trans (gTi x j)
theorem acLx (x : Ambient) :
    ∃ i : Fin 3 ⊕ Fin 3, kul i x = ‖x‖ := by
  obtain ⟨i, hi⟩ := rF1 x
  rcases le_total 0 (coordinate i x) with h | h
  · exact ⟨.inl i, (abs_of_nonneg h).symm.trans hi⟩
  · exact ⟨.inr i, (abs_of_nonpos h).symm.trans hi⟩
theorem acI4 (K : SimplicialComplex ℝ Ambient)
    (hK : K.faces.Finite) : fF (norm : Ambient → ℝ) K.space := by
  have habs (i : Fin 3) : fF (fun x => |coordinate i x|) K.space := by
    have hpos := (K.wY
      (coordinate i).toContinuousAffineMap).afb hK
    have hneg := (K.wY
      (-coordinate i).toContinuousAffineMap).afb hK
    exact (hpos.max hneg).congr (fun x _ => (abs_eq_max_neg (a := coordinate i x)).symm)
  apply (((habs 0).max (habs 1)).max (habs 2)).congr
  intro x _
  rfl
def shell (a b : ℝ) : Set Ambient := {x | ‖x‖ ∈ Icc a b}
theorem kgH (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ K : SimplicialComplex ℝ Ambient, K.faces.Finite ∧ K.space = shell a b := by
  obtain ⟨_, C, _, _, _, e, he, _⟩ := alF.ei1 hb
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := he
  have rHe : K.space = Metric.closedBall (0 : Ambient) b :=
    hKs.trans (alF.bUT b)
  have hex (i : Fin 3 ⊕ Fin 3) := K.fs5 hK
    (kul i).toLinearMap.toAffineMap a b
  choose J hJ hJs using hex
  obtain ⟨L, hL, hLs, _⟩ :=
    SimplicialComplex.bcW J hJ
  refine ⟨L, hL, hLs.trans ?_⟩
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    rw [hJs i, rHe] at hi
    exact ⟨hi.2.1.trans (acLw x i),
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hi.1⟩
  · intro hx
    obtain ⟨i, hi⟩ := acLx x
    refine ⟨i, ?_⟩
    rw [hJs i, rHe]
    refine ⟨?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2
    · change kul i x ∈ Icc a b
      rwa [hi]
end ayp
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
  {S : Set E} {T : Set F} {e : S ≃ₜ T}
theorem f8.mem_interior (he : e.f8)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {x : S} (hx : (x : E) ∈ interior S) : (e x : F) ∈ interior T := by
  obtain ⟨f, hf, hef⟩ := he
  have hinj : InjOn f S := by
    intro y hy z hz hyz
    have h : e ⟨y, hy⟩ = e ⟨z, hz⟩ := by
      apply Subtype.ext
      simpa only [hef] using hyz
    exact congrArg Subtype.val (e.injective h)
  have himage : f '' S = T := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← hef ⟨z, hz⟩]
      exact (e ⟨z, hz⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have h := hf.ciM hdim hinj hx
  rwa [himage, ← hef x] at h
theorem f8.mem_interior_iff (he : e.f8)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (x : S) :
    (e x : F) ∈ interior T ↔ (x : E) ∈ interior S := by
  constructor
  · intro hx
    simpa only [e.symm_apply_apply] using he.symm.mem_interior hdim.symm hx
  · exact he.mem_interior hdim
end Homeomorph
end
section
open Set alF
namespace Geometry
theorem rGz
    {E : Type*} (F₀ F₁ f : ((ℝ × ℝ) × ℝ) → E) {r : ℝ} (hr : 0 < r)
    (b2m : InjOn F₀ (box r)) (b5E : InjOn F₁ (box r))
    (e4g : ∀ u z, u ∈ Icc (-r) r → z ∈ Icc (-r) r →
      F₀ ((u, r), z) = f ((u, 0), z))
    (fxq : ∀ u z, u ∈ Icc (-r) r → z ∈ Icc (-r) r →
      F₁ ((u, -r), z) = f ((u, 0), z))
    (kS : (F₀ '' box r) ∩ (F₁ '' box r) =
      f '' ((Icc (-r) r ×ˢ {0}) ×ˢ Icc (-r) r))
    {x y : (ℝ × ℝ) × ℝ} (hx : x ∈ box r) (hy : y ∈ box r) :
    F₀ x = F₁ y ↔
      (F₀ ((0, x.1.2), 0), (x.1.1, x.2)) =
        (F₁ ((0, y.1.2), 0), (y.1.1, y.2)) := by
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  have hneg : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hpos : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have biL (v w : (ℝ × ℝ) × ℝ) (hv : v ∈ box r) (hw : w ∈ box r)
      (heq : F₀ v = F₁ w) :
      ∃ u z : ℝ, u ∈ Icc (-r) r ∧ z ∈ Icc (-r) r ∧
        v = ((u, r), z) ∧ w = ((u, -r), z) := by
    obtain ⟨⟨⟨u, s⟩, z⟩, ⟨⟨hu, hs⟩, hz⟩, aeh⟩ :=
      kS.subset ⟨mem_image_of_mem F₀ hv, ⟨w, hw, heq.symm⟩⟩
    have hs0 : s = 0 := hs
    subst s
    refine ⟨u, z, hu, hz, ?_, ?_⟩
    · exact b2m hv ⟨⟨hu, hpos⟩, hz⟩
        (aeh.symm.trans (e4g u z hu hz).symm)
    · exact b5E hw ⟨⟨hu, hneg⟩, hz⟩
        (heq.symm.trans (aeh.symm.trans (fxq u z hu hz).symm))
  constructor
  · intro h
    obtain ⟨u, z, _, _, rfl, rfl⟩ := biL x y hx hy h
    exact Prod.ext ((e4g 0 0 hzero hzero).trans
      (fxq 0 0 hzero hzero).symm) rfl
  · intro h
    have lP := congrArg Prod.fst h
    change F₀ ((0, x.1.2), 0) = F₁ ((0, y.1.2), 0) at lP
    obtain ⟨u, z, _, _, hxc, hyc⟩ := biL ((0, x.1.2), 0) ((0, y.1.2), 0)
      ⟨⟨hzero, hx.1.2⟩, hzero⟩ ⟨⟨hzero, hy.1.2⟩, hzero⟩ lP
    have hxs := congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.2) hxc
    change x.1.2 = r at hxs
    have hys := congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.2) hyc
    change y.1.2 = -r at hys
    have aae := congrArg Prod.snd h
    change (x.1.1, x.2) = (y.1.1, y.2) at aae
    have dA2 := e4g x.1.1 x.2 hx.1.1 hx.2
    have f9P := fxq y.1.1 y.2 hy.1.1 hy.2
    have eDb : x = ((x.1.1, r), x.2) := Prod.ext (Prod.ext rfl hxs) rfl
    have eDc : y = ((y.1.1, -r), y.2) := Prod.ext (Prod.ext rfl hys) rfl
    have hu := congrArg (fun q : ℝ × ℝ => q.1) aae
    change x.1.1 = y.1.1 at hu
    have hz := congrArg (fun q : ℝ × ℝ => q.2) aae
    change x.2 = y.2 at hz
    have aLO : ((x.1.1, (0 : ℝ)), x.2) = ((y.1.1, (0 : ℝ)), y.2) :=
      Prod.ext (Prod.ext hu rfl) hz
    calc
      F₀ x = F₀ ((x.1.1, r), x.2) := congrArg F₀ eDb
      _ = f ((x.1.1, 0), x.2) := dA2
      _ = f ((y.1.1, 0), y.2) := congrArg f aLO
      _ = F₁ ((y.1.1, -r), y.2) := f9P.symm
      _ = F₁ y := (congrArg F₁ eDc).symm
end Geometry
end
section
open Set Geometry
namespace AffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem acKk (A : E →ᵃ[ℝ] ℝ) {q w v : E}
    (hqw : q ≠ w) (hq : A q = 0) (hw : A w = 0) (hv : A v ≠ 0) (p : ℝ × ℝ) :
    A.bZf q w v p ∈ affineSpan ℝ ({w, v} : Set E) ↔ p.1 = 1 := by
  have hvw : A v ≠ A w := by rwa [hw]
  constructor
  · intro hp
    have heq := A.eEX hvw hp
      (A.fy5 hq hw hv p)
    have jU := A.e5M hqw hq hw hv
      (heq.trans (A.ekm q w v hw p.2).symm)
    exact congrArg Prod.fst jU
  · intro hp
    have a5m : p = (1, p.2) := Prod.ext hp rfl
    rw [a5m, A.ekm q w v hw p.2, d0W]
    exact lineMap_mem_affineSpan_pair _ w v
theorem acKl (A : E →ᵃ[ℝ] ℝ) {q w v : E}
    (hqw : q ≠ w) (hq : A q = 0) (hw : A w = 0)
    {β : ℝ} (hβ : 0 < β) (hβv : β < A v) :
    convexHull ℝ (insert q ({A.as1 w v β, A.as1 q v β} : Set E)) ∩
        affineSpan ℝ ({w, v} : Set E) = {A.as1 w v β} := by
  rw [← A.kud hq hw hβ hβv]
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, w8⟩
    have hs := (A.acKk hqw hq hw
      (hβ.trans hβv).ne' p).mp w8
    have ht : p.2 = β := le_antisymm hp.2.1.2 (by
      simpa only [hs, mul_one] using hp.2.1.1)
    have a5m : p = (1, β) := Prod.ext hs ht
    exact mem_singleton_iff.mpr (by rw [a5m, A.ekm q w v hw β])
  · rintro rfl
    refine ⟨⟨(1, β), ?_, A.ekm q w v hw β⟩, ?_⟩
    · simp [aKz.cXh, hβv.le]
    · rw [d0W]
      exact lineMap_mem_affineSpan_pair _ w v
theorem rGL (A : E →ᵃ[ℝ] ℝ) {q u v : E}
    (hq : A q = 0) (hu : A u < 0) {β : ℝ} (hβ : 0 < β) (hβv : β < A v)
    (hqw : q ≠ A.aHA u v) :
    convexHull ℝ (insert q ({A.as1 (A.aHA u v) v β,
        A.as1 q v β} : Set E)) ∩ segment ℝ u v =
      {A.as1 (A.aHA u v) v β} := by
  let w := A.aHA u v
  have hv : 0 < A v := hβ.trans hβv
  have hw : A w = 0 := A.e0W (hu.trans hv).ne
  have eYK : w ∈ segment ℝ u v :=
    openSegment_subset_segment ℝ u v (A.fs7 hu hv)
  have aRR : affineSpan ℝ ({w, v} : Set E) = affineSpan ℝ ({u, v} : Set E) :=
    affineSpan_pair_eq_of_left_mem_of_ne
      (convexHull_subset_affineSpan _ (by rwa [convexHull_pair]))
      (fun h => hv.ne' (h ▸ hw))
  have hinter := A.acKl hqw hq hw hβ hβv
  have hz : A.as1 w v β ∈ segment ℝ u v :=
    (convex_segment u v).segment_subset eYK (right_mem_segment ℝ u v)
      (openSegment_subset_segment ℝ w v
        (A.njd (by rw [hw]; exact hβ) hβv))
  ext x
  constructor
  · intro hx
    rw [← hinter]
    refine ⟨hx.1, ?_⟩
    rw [aRR]
    exact convexHull_subset_affineSpan _ (by simpa only [convexHull_pair] using hx.2)
  · rintro rfl
    exact ⟨(show A.as1 w v β ∈
      convexHull ℝ (insert q ({A.as1 w v β, A.as1 q v β} : Set E)) ∩
        affineSpan ℝ ({w, v} : Set E) from hinter.symm ▸ mem_singleton _).1, hz⟩
end AffineMap
end
section
open Set
namespace Set
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [Qa X] [Qb ℝ X]
theorem c8.rHM
    {s b d R B T : Set X} (hs : c8 E s b)
    {upper A : X → ℝ}
    (C : {p : X × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T)
    (ju : ∀ p, A (C p) = (p : X × ℝ).2)
    (acR : ∀ p : {p : X × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : X × ℝ).2 = 0 → (C p : X) = (p : X × ℝ).1)
    (hbB : b ⊆ B) (hbd : b ⊆ d) (hA : ContinuousOn A s)
    (aiW : d ⊆ {x | A x = 0}) (gfb : d ∩ s ⊆ b)
    (q : X) (cxe : IsConnected (b \ {q}))
    (hR : IsClosed R) (hbR : b ∩ R ⊆ {q})
    (aUI : (s ∩ {x | A x = 0}) \ b ⊆ R)
    (hpos : ∀ x ∈ b, x ≠ q → 0 < upper x)
    (aeG : ∀ p : {p : X × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : X × ℝ).1 ∈ b → (C p : X) ∈ s) :
    d ∩ closure ((s ∪ d) ∩ {x | A x < 0}) ⊆ {q} := by
  rcases hs.acM2 A hA (fun x hx => aiW (hbd hx))
      (fun x hx => aiW hx) gfb q cxe.isPreconnected hR hbR aUI with hn | hp
  · exact hn
  · obtain ⟨x, hxb, hxq⟩ := cxe.nonempty
    have hcl : x ∈ closure (s ∩ {y | 0 < A y}) :=
      C.kuy ju acR (hbB hxb) (hpos x hxb hxq)
        (fun p heq _ => aeG p (heq.symm ▸ hxb))
    have iud : x ∈ closure ((s ∪ d) ∩ {y | 0 < A y}) :=
      closure_mono (inter_subset_inter_left _ subset_union_left) hcl
    exact (hxq (hp ⟨hbd hxb, iud⟩)).elim
end Set
end
section
open Set Geometry
namespace aJT
noncomputable def aZl (a b c d r : ℝ) : ℝ :=
  c + ((d - c) / (b - a)) * (r - a)
theorem f72 {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Qm (aZl a b c d) := by
  have hpos : 0 < (d - c) / (b - a) := div_pos (sub_pos.mpr hcd) (sub_pos.mpr hab)
  intro r s hrs
  dsimp [aZl]
  simpa only [add_comm] using
    add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right hrs a) hpos) c
theorem eg7 {a b c d : ℝ} (hab : a < b) :
    aZl a b c d a = c ∧ aZl a b c d b = d := by
  constructor
  · simp [aZl]
  · unfold aZl
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    ring
theorem rG9 {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    aZl a b c d '' Icc a b = Icc c d := by
  have hc : Continuous (aZl a b c d) := by unfold aZl; fun_prop
  rw [hc.continuousOn.image_Icc_of_monotoneOn hab.le
    ((f72 hab hcd).monotone.monotoneOn _),
    (eg7 (c := c) (d := d) hab).1,
    (eg7 (c := c) (d := d) hab).2]
theorem acLm {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    ∃ D : ekp a b ≃ₜ ekp c d,
      D.f8 ∧ ∀ p, (D p : ℝ × ℝ) =
        ((p : ℝ × ℝ).1, aZl a b c d (p : ℝ × ℝ).2) := by
  let x := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let y := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let G : (ℝ × ℝ) →ᴬ[ℝ] (ℝ × ℝ) :=
    x.prod (ContinuousAffineMap.const ℝ (ℝ × ℝ) c +
      ((d - c) / (b - a)) • (y - ContinuousAffineMap.const ℝ (ℝ × ℝ) a))
  have axV (p : ℝ × ℝ) : G p = (p.1, aZl a b c d p.2) := rfl
  have bqU : Function.Injective G := by
    intro p q he
    have hs := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    change p.1 = q.1 at hs
    change aZl a b c d p.2 = aZl a b c d q.2 at hr
    exact Prod.ext hs ((f72 hab hcd).injective hr)
  have a15 : G '' ekp a b = ekp c d := by
    change Prod.map id (aZl a b c d) '' (Icc 0 1 ×ˢ Icc a b) = Icc 0 1 ×ˢ Icc c d
    rw [prodMap_image_prod, image_id, rG9 hab hcd]
  have hex := bD2.kut
    (show (0 : ℝ) ≠ 1 by norm_num) hab
  rw [segment_eq_Icc zero_le_one] at hex
  obtain ⟨D, hD, _⟩ := hex
  obtain ⟨_, ⟨K, hK, hKS, _⟩, _⟩ := hD.symm
  have hPL : fF G (ekp a b) :=
    ⟨K, hK, hKS, K.wY G⟩
  have he := hPL.akI bqU.injOn
  rw [a15] at he
  obtain ⟨E, hE, aZA⟩ := he
  exact ⟨E, hE, fun p => (aZA p).trans (axV p)⟩
end aJT
end
section
open Set Geometry
namespace bjR
abbrev Circle := AddCircle (4 * (16 : ℝ))
def arc (r : ℝ) : Set Circle := ((↑) : ℝ → Circle) '' Ioo (-r) r
def cFq (r : ℝ) : Set (Circle × Circle) :=
  (arc r ×ˢ univ) ∪ (univ ×ˢ arc r)
def d0Y (r : ℝ) : Set ((Circle × Circle) × Circle) :=
  (cFq r ×ˢ univ) ∪ (univ ×ˢ arc r)
theorem kuz {r R : ℝ} (hrR : r ≤ R) : arc r ⊆ arc R := by
  rintro z ⟨s, hs, rfl⟩
  exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
theorem kuA {r : ℝ} (hr : r < 32) : IsOpen (arc r) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  rw [show arc r = (AddCircle.br6 (4 * (16 : ℝ)) r).target from
    (AddCircle.eEt (4 * (16 : ℝ)) (by norm_num; exact hr)).symm]
  exact (AddCircle.br6 (4 * (16 : ℝ)) r).open_target
theorem njQ {r : ℝ} (hr : r < 32) : IsOpen (cFq r) :=
  ((kuA hr).prod isOpen_univ).union (isOpen_univ.prod (kuA hr))
theorem acM8 {r : ℝ} (hr : r < 32) : IsOpen (d0Y r) :=
  ((njQ hr).prod isOpen_univ).union (isOpen_univ.prod (kuA hr))
theorem njR {r R : ℝ} (hrR : r ≤ R) : cFq r ⊆ cFq R := by
  intro z hz
  rcases hz with hx | hy
  · exact Or.inl ⟨kuz hrR hx.1, mem_univ _⟩
  · exact Or.inr ⟨mem_univ _, kuz hrR hy.2⟩
theorem rHN {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 32) :
    letI : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
    ∃ w : Circle → ℝ, Continuous w ∧ (∀ z, w z ∈ Icc 0 1) ∧
      (∀ z, z ∉ arc R → w z = 0) ∧ (∀ z ∈ arc r, w z = 1) ∧
      ∀ a, k7 (w ∘ AddCircle.bBB (4 * (16 : ℝ)) a)
        (AddCircle.bBB (4 * (16 : ℝ)) a).source := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨w, hc, hw, lP, hout, hPL⟩ :=
    AddCircle.acM9 (4 * (16 : ℝ)) hr hrR (by norm_num; exact hR)
  refine ⟨w, hc, hw, hout, ?_, hPL⟩
  rintro z ⟨s, hs, rfl⟩
  exact lP s (abs_lt.mpr hs).le
theorem rHO {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 32) :
    letI : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
    let Q := AddCircle.bBB (4 * (16 : ℝ))
    ∃ w : Circle × Circle → ℝ, Continuous w ∧ (∀ z, w z ∈ Icc 0 1) ∧
      (∀ z, z ∉ cFq R → w z = 0) ∧ (∀ z ∈ cFq r, w z = 1) ∧
      ∀ a, k7 (w ∘ aAJ Q Q a) (aAJ Q Q a).source := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨v, hc, hv, hout, lP, hPL⟩ := rHN hr hrR hR
  obtain ⟨hcw, hw, hwo, hwc⟩ := gfc.rHP v v hc hc hv hv
    (arc R) (arc r) (arc R) (arc r) hout hout lP lP
  refine ⟨gfc.fzb v v, hcw, hw, hwo, hwc, ?_⟩
  intro a
  exact gfc.rHQ v v _ _ (hPL a.1) (hPL a.2)
theorem acNa {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 32) :
    letI : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
    let Q := AddCircle.bBB (4 * (16 : ℝ))
    let T := aAJ (aAJ Q Q) Q
    ∃ w : (Circle × Circle) × Circle → ℝ, Continuous w ∧ (∀ z, w z ∈ Icc 0 1) ∧
      (∀ z, z ∉ d0Y R → w z = 0) ∧ (∀ z ∈ d0Y r, w z = 1) ∧
      ∀ a, k7 (w ∘ T a) (T a).source := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨v, hcv, hv, hvo, hvc, bY1⟩ := rHO hr hrR hR
  obtain ⟨u, hcu, hu, huo, huc, cEn⟩ := rHN hr hrR hR
  obtain ⟨hcw, hw, hwo, hwc⟩ := gfc.rHP v u hcv hcu hv hu
    (cFq R) (cFq r) (arc R) (arc r) hvo huo hvc huc
  refine ⟨gfc.fzb v u, hcw, hw, hwo, hwc, ?_⟩
  intro a
  exact gfc.rHQ v u _ _ (bY1 a.1) (cEn a.2)
end bjR
end
section
open Set Geometry AffineMap
namespace aKz
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem e5T {q w : E} {β : ℝ} (hβ : 0 < β) {p : E × ℝ} :
    p ∈ cdE q w β ↔ ∃ s ∈ Icc (0 : ℝ) 1,
      p.1 = lineMap q w s ∧ p.2 ∈ Icc 0 (β * s) := by
  rw [← i4b q w hβ]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [bD2.i4c, sub_zero, one_mul, zero_add]
    exact ⟨z.1, hz.1, rfl, hz.2⟩
  · rintro ⟨s, hs, hbase, ht⟩
    refine ⟨(s, p.2), ⟨hs, ht⟩, ?_⟩
    rw [bD2.i4c]
    simp only [sub_zero, one_mul, zero_add]
    exact Prod.ext hbase.symm rfl
theorem rIu {q w : E} {β : ℝ} (hβ : 0 < β) :
    cdE q w β ⊆ segment ℝ q w ×ˢ Icc 0 β := by
  intro p hp
  obtain ⟨s, hs, hbase, ht⟩ := (e5T hβ).mp hp
  refine ⟨?_, ht.1, ht.2.trans ?_⟩
  · rw [hbase]
    exact lineMap_mem_segment ℝ q w hs
  · exact mul_le_of_le_one_right hβ.le hs.2
theorem rIv {q w x : E} {β : ℝ} (hβ : 0 < β) :
    (x, 0) ∈ cdE q w β ↔ x ∈ segment ℝ q w := by
  constructor
  · exact fun h => (rIu hβ h).1
  · intro hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨s, hs, w8⟩ := hx
    exact (e5T hβ).mpr
      ⟨s, hs, w8.symm, le_rfl, mul_nonneg hβ.le hs.1⟩
theorem rIw {q w : E} (hqw : q ≠ w)
    {β t : ℝ} (hβ : 0 < β) : (q, t) ∈ cdE q w β ↔ t = 0 := by
  constructor
  · intro hp
    obtain ⟨s, _, w8, ht⟩ := (e5T hβ).mp hp
    have hs : s = 0 := (lineMap_injective ℝ hqw) (by simpa using w8.symm)
    rw [hs, mul_zero] at ht
    exact le_antisymm ht.2 ht.1
  · rintro rfl
    exact (rIv hβ).mpr (left_mem_segment ℝ q w)
end aKz
end
section
open Set Geometry
namespace aoI
def fze : Set ((ℝ × ℝ) × ℝ) := {p | |p.2| ≤ avx p.1}
def gfn : (Bool × Fin 3) → ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ := fun i =>
  (if i.1 then (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
    else -(LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap) -
      (coordinates i.2).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ).toAffineMap
private theorem acOM (p : ℝ × ℝ) (r : ℝ) :
    r ≤ avx p ↔ ∀ i, r ≤ coordinates i p := by
  simp [avx, coordinates, Fin.forall_fin_succ]
private theorem acON (p : ℝ × ℝ) (r : ℝ) :
    r < avx p ↔ ∀ i, r < coordinates i p := by
  simp [avx, coordinates, Fin.forall_fin_succ]
theorem rID : fze = {p | ∀ i, gfn i p ≤ 0} := by
  ext p
  change |p.2| ≤ avx p.1 ↔ ∀ i, gfn i p ≤ 0
  simp only [Prod.forall, Bool.forall_bool]
  change |p.2| ≤ avx p.1 ↔
    (∀ i, -p.2 - coordinates i p.1 ≤ 0) ∧ (∀ i, p.2 - coordinates i p.1 ≤ 0)
  simp only [sub_nonpos, ← acOM, abs_le]
  constructor <;> rintro ⟨hm, hp⟩ <;> exact ⟨by linarith, hp⟩
theorem acOO (i : Bool × Fin 3) :
    (gfn i).linear ≠ 0 := by
  intro hz
  have hv := LinearMap.congr_fun hz (((0, 0), 1) : (ℝ × ℝ) × ℝ)
  rcases i with ⟨b, i⟩
  have hz0 : ((0, 0) : ℝ × ℝ) = 0 := rfl
  cases b <;> simp [gfn, hz0] at hv
theorem rIE : interior fze = {p | |p.2| < avx p.1} := by
  rw [rID, eCy _ acOO]
  ext p
  change (∀ i, gfn i p < 0) ↔ |p.2| < avx p.1
  simp only [Prod.forall, Bool.forall_bool]
  change ((∀ i, -p.2 - coordinates i p.1 < 0) ∧ (∀ i, p.2 - coordinates i p.1 < 0)) ↔
    |p.2| < avx p.1
  simp only [sub_lt_zero, ← acON, abs_lt]
  constructor <;> rintro ⟨hm, hp⟩ <;> exact ⟨by linarith, hp⟩
theorem rmU : fze = aqr 1 ∪ aqr (-1) := by
  ext p
  change |p.2| ≤ avx p.1 ↔
    (0 ≤ 1 * p.2 ∧ 1 * p.2 ≤ avx p.1) ∨ (0 ≤ -1 * p.2 ∧ -1 * p.2 ≤ avx p.1)
  simp only [one_mul, neg_one_mul]
  constructor
  · intro hp
    by_cases hz : 0 ≤ p.2
    · exact Or.inl ⟨hz, by rwa [abs_of_nonneg hz] at hp⟩
    · have hz' := (not_le.mp hz).le
      exact Or.inr ⟨neg_nonneg.mpr hz', by rwa [abs_of_nonpos hz'] at hp⟩
  · rintro (⟨hz, hp⟩ | ⟨hz, hp⟩)
    · rwa [abs_of_nonneg hz]
    · rwa [abs_of_nonpos (neg_nonneg.mp hz)]
theorem m7k : aqr 1 ∩ aqr (-1) = disk := by
  ext p
  rw [mem_inter_iff, gXu]
  change ((0 ≤ 1 * p.2 ∧ 1 * p.2 ≤ avx p.1) ∧
    (0 ≤ -1 * p.2 ∧ -1 * p.2 ≤ avx p.1)) ↔ p.1 ∈ base ∧ p.2 = 0
  simp only [one_mul, neg_one_mul]
  constructor
  · rintro ⟨hp, hq⟩
    exact ⟨(b76 p.1).mp (hp.1.trans hp.2), by linarith [hp.1, hq.1]⟩
  · rintro ⟨hb, hz⟩
    have hr := (b76 p.1).mpr hb
    simpa [hz] using And.intro hr hr
theorem rIF : Qe fze := by
  rw [rmU]
  exact (cMf (Or.inl rfl)).union (cMf (Or.inr rfl))
theorem acOP : frontier fze = cap 1 ∪ cap (-1) := by
  rw [frontier, rIF.isClosed.closure_eq, rIE]
  ext p
  change (|p.2| ≤ avx p.1 ∧ ¬ |p.2| < avx p.1) ↔ p ∈ cap 1 ∪ cap (-1)
  rw [mem_union, i4m, i4m]
  simp only [one_mul, neg_one_mul]
  constructor
  · rintro ⟨hp, hn⟩
    have heq := le_antisymm hp (not_lt.mp hn)
    have hb := (b76 p.1).mp ((abs_nonneg p.2).trans hp)
    by_cases hz : 0 ≤ p.2
    · exact Or.inl ⟨hb, by rwa [abs_of_nonneg hz] at heq⟩
    · right
      refine ⟨hb, ?_⟩
      rw [abs_of_nonpos (not_le.mp hz).le] at heq
      linarith
  · rintro (⟨hb, hz⟩ | ⟨hb, hz⟩)
    · have heq : |p.2| = avx p.1 := by
        rw [hz, abs_of_nonneg ((b76 p.1).mpr hb)]
      exact ⟨heq.le, not_lt.mpr heq.ge⟩
    · have heq : |p.2| = avx p.1 := by
        rw [hz, abs_neg, abs_of_nonneg ((b76 p.1).mpr hb)]
      exact ⟨heq.le, not_lt.mpr heq.ge⟩
theorem acOQ : (interior fze).Nonempty := by
  refine ⟨((1 / 3, 1 / 3), 0), ?_⟩
  rw [rIE]
  norm_num [avx]
theorem abSn :
    c8 ((ℝ × ℝ) × ℝ) fze (cap 1 ∪ cap (-1)) := by
  classical
  let H := Finset.univ.image gfn
  have hrep : fze = {p | ∀ A ∈ H, A p ≤ 0} := by
    rw [rID]
    ext p
    constructor
    · intro hp A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact hp i
    · intro hp i
      exact hp (gfn i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hpair := e11 rIF
    H hrep acOQ
  rwa [acOP] at hpair
end aoI
end
section
open Set Geometry
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.acLP
    {g : E × ℝ → ℝ} {B : Set E} {lower upper : E → ℝ}
    (hlu : ∀ x ∈ B, lower x ≤ upper x)
    (hg : fF g
      {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → ∀ c : ℝ,
      ∃ H : {x : E | x ∈ B ∧ c ∈ Icc (lower x + ε * g (x, lower x))
          (upper x + ε * g (x, upper x))} ≃ₜ
        ({p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)} ∩
          {p : E × ℝ | p.2 + ε * g p = c} : Set (E × ℝ)),
        H.f8 ∧ (∀ x, (H x : E × ℝ).1 = (x : E)) ∧
          (∀ x : {x : E | x ∈ B ∧ c ∈ Icc (lower x + ε * g (x, lower x))
              (upper x + ε * g (x, upper x))},
            lower x + ε * g (x, lower x) = c ↔ (H x : E × ℝ).2 = lower x) ∧
          ∀ x : {x : E | x ∈ B ∧ c ∈ Icc (lower x + ε * g (x, lower x))
              (upper x + ε * g (x, upper x))},
            upper x + ε * g (x, upper x) = c ↔ (H x : E × ℝ).2 = upper x := by
  obtain ⟨δ₁, hδ₁, abp⟩ := hg.acLQ hlu
  obtain ⟨δ₂, hδ₂, hmono⟩ := hg.kup
  refine ⟨_root_.Min.min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε c => ?_⟩
  have hε₁ : |ε| < δ₁ := hε.trans_le (min_le_left _ _)
  have hε₂ : |ε| < δ₂ := hε.trans_le (min_le_right _ _)
  obtain ⟨H, hH, hbase⟩ := abp ε hε₁ c
  have ju (x : {x : E | x ∈ B ∧ c ∈ Icc (lower x + ε * g (x, lower x))
      (upper x + ε * g (x, upper x))}) :
      (H x : E × ℝ).2 + ε * g ((x : E), (H x : E × ℝ).2) = c := by
    have hpair : ((x : E), (H x : E × ℝ).2) = (H x : E × ℝ) :=
      Prod.ext (hbase x).symm rfl
    rw [hpair]
    exact (H x).property.2
  have hdomain (x : {x : E | x ∈ B ∧ c ∈ Icc (lower x + ε * g (x, lower x))
      (upper x + ε * g (x, upper x))}) :
      (H x : E × ℝ).2 ∈ Icc (lower x) (upper x) := by
    have h := (H x).property.1.2
    rwa [hbase x] at h
  refine ⟨H, hH, hbase, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      exact (hmono ε hε₂ x x.property.1).injOn (hdomain x)
        ⟨le_rfl, hlu x x.property.1⟩ ((ju x).trans hx.symm)
    · intro hx
      simpa only [hx] using ju x
  · intro x
    constructor
    · intro hx
      exact (hmono ε hε₂ x x.property.1).injOn (hdomain x)
        ⟨hlu x x.property.1, le_rfl⟩ ((ju x).trans hx.symm)
    · intro hx
      simpa only [hx] using ju x
end Geometry
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E ι : Type*} [Qd M] [T2Space M]
  [LocallyCompactSpace M] [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem mY0
    (e : ι → Qc M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {A W : Set M} (hA : Qe A) (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ (s : Finset A) (c : s → ι) (Q : s → Set M) (F : M → (s → ℝ × E)),
      (∀ i, Qe (Q i)) ∧ (∀ i, Q i ⊆ (e (c i)).source ∩ W) ∧
      A ⊆ ⋃ i, interior (Q i) ∧ Qg F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      (∀ i, EqOn (fun x => F x i) (fun x => (1, e (c i) x)) (Q i)) ∧
      ∀ x ∈ ⋃ i, Q i, ∀ y : M, F x = F y → x = y := by
  classical
  have hchoose (x : A) : ∃ (i : ι) (Q : Set M),
      Qe Q ∧ (x : M) ∈ interior Q ∧ Q ⊆ (e i).source ∩ W := by
    obtain ⟨i, hxi⟩ := hcover x
    obtain ⟨Q, hQ, hxQ, hQi⟩ := exists_compact_subset
      ((e i).open_source.inter hW) ⟨hxi, hAW x.property⟩
    exact ⟨i, Q, hQ, hxQ, hQi⟩
  choose i Q hQ hxQ hQi using hchoose
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover (fun x : A => interior (Q x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxQ ⟨x, hx⟩⟩)
  let c : s → ι := fun a => i a
  let Q' : s → Set M := fun a => Q a
  choose f C hC hCe hfcont hfzero hfeq aDS nmB asx using
    fun a : s => (e (c a)).nkJ
      (hQ a) (fun _ hx => (hQi a hx).1)
  let F : M → (s → ℝ × E) := fun x a => f a x
  refine ⟨s, c, Q', F, fun a => hQ a, fun a => hQi a, ?_,
    continuous_pi hfcont, ?_, hfeq, ?_⟩
  · intro x hx
    obtain ⟨a, has, hxQ'⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨a, has⟩, hxQ'⟩
  · intro j
    exact k7.pi (e j).open_target
      (fun a => asx a (e j) (lV j (c a)))
  · intro x hx y hxy
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
    have aPN : f a x = f a y := congrFun hxy a
    have hfx : f a x = (1, e (c a) x) := hfeq a hxa
    have hfy : (f a y).1 = 1 := by rw [← aPN, hfx]
    obtain ⟨hye, bHz⟩ := nmB a y hfy
    apply (e (c a)).injOn (hQi a hxa).1 hye
    have jU := congrArg Prod.snd aPN
    simpa only [hfx, bHz] using jU
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace Set
variable {V E F : Type*}
  [Qa V] [Qb ℝ V] [FiniteDimensional ℝ V]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem c8.acQh
    {ι : Type*} [Finite ι] (S B : ι → Set E) (T C : ι → Set F)
    (hS : ∀ i, c8 V (S i) (B i))
    (hT : ∀ i, c8 V (T i) (C i))
    {g : Set E} {h : Set F}
    (b3V : ∀ i, S i ∩ g = B i) (cKQ : ∀ i, T i ∩ h = C i)
    (e50 : Pairwise (fun i j => S i ∩ S j ⊆ g))
    (bTd : Pairwise (fun i j => T i ∩ T j ⊆ h))
    (ekz : g ⊆ ⋃ i, S i) (e51 : h ⊆ ⋃ i, T i)
    (e : g ≃ₜ h) (he : e.f8)
    (hmem : ∀ i (x : g), (x : E) ∈ B i ↔ (e x : F) ∈ C i) :
    ∃ H : (⋃ i, S i) ≃ₜ (⋃ i, T i), H.f8 ∧
      (∀ x : g, H ⟨x, ekz x.property⟩ =
        ⟨e x, e51 (e x).property⟩) ∧
      (∀ i (x : ⋃ i, S i), (x : E) ∈ S i ↔ (H x : F) ∈ T i) := by
  classical
  have hbG (i : ι) : B i ⊆ g := by
    rw [← b3V i]
    exact inter_subset_right
  have hcH (i : ι) : C i ⊆ h := by
    rw [← cKQ i]
    exact inter_subset_right
  have hex (i : ι) : ∃ f : S i ≃ₜ T i, f.f8 ∧
      (∀ x : B i, (f ⟨x, (hS i).1 x.property⟩ : F) = e ⟨x, hbG i x.property⟩) ∧
      (∀ x : S i, (x : E) ∈ B i ↔ (f x : F) ∈ C i) := by
    have hcopy := hS i
    have bjN := he
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKS, _⟩, _⟩, _⟩ := hcopy
    obtain ⟨_, ⟨J, hJ, hJg, _⟩, _⟩ := bjN
    obtain ⟨L, hL, hLB⟩ := K.a2f J hK hJ
    rw [hKS, hJg, b3V i] at hLB
    let eb := e.aqz (hbG i) (hcH i) (hmem i)
    have heb : eb.f8 :=
      he.aqz (hbG i) (hcH i) (hmem i) L hL hLB
    obtain ⟨f, hf, hfb, fq⟩ := (hS i).exists_extension (hT i) eb heb
    exact ⟨f, hf, fun x => congrArg Subtype.val (hfb x), fq⟩
  choose f hf aas fq using hex
  have adq (i j : ι) (x : S i) : (x : E) ∈ S j ↔ (f i x : F) ∈ T j := by
    by_cases hij : i = j
    · subst j
      exact iff_of_true x.property (f i x).property
    constructor
    · intro hxj
      have hxg : (x : E) ∈ g := e50 hij ⟨x.property, hxj⟩
      have cXk : (x : E) ∈ B i := (b3V i).subset ⟨x.property, hxg⟩
      have gfH : (x : E) ∈ B j := (b3V j).subset ⟨hxj, hxg⟩
      have hye : (f i x : F) = e ⟨x, hxg⟩ := aas i ⟨x, cXk⟩
      rw [hye]
      exact (hT j).1 ((hmem j ⟨x, hxg⟩).mp gfH)
    · intro hyj
      have hyh : (f i x : F) ∈ h := bTd hij ⟨(f i x).property, hyj⟩
      have nmD : (f i x : F) ∈ C i := (cKQ i).subset ⟨(f i x).property, hyh⟩
      have i44 : (f i x : F) ∈ C j := (cKQ j).subset ⟨hyj, hyh⟩
      have cXk : (x : E) ∈ B i := (fq i x).mpr nmD
      have hxg : (x : E) ∈ g := hbG i cXk
      have hye : (f i x : F) = e ⟨x, hxg⟩ := aas i ⟨x, cXk⟩
      rw [hye] at i44
      exact (hS j).1 ((hmem j ⟨x, hxg⟩).mpr i44)
  have hagree (i j : ι) (x : E) (hi : x ∈ S i) (hj : x ∈ S j) :
      (f i ⟨x, hi⟩ : F) = f j ⟨x, hj⟩ := by
    by_cases hij : i = j
    · subst j
      rfl
    have hxg : x ∈ g := e50 hij ⟨hi, hj⟩
    have cXk : x ∈ B i := (b3V i).subset ⟨hi, hxg⟩
    have gfH : x ∈ B j := (b3V j).subset ⟨hj, hxg⟩
    exact (aas i ⟨x, cXk⟩).trans (aas j ⟨x, gfH⟩).symm
  obtain ⟨H, hH, bNs⟩ := Homeomorph.cwF S T f hf adq hagree
  refine ⟨H, hH, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ekz x.property)
    have cXk : (x : E) ∈ B i := (b3V i).subset ⟨hi, x.property⟩
    exact Subtype.ext ((bNs i ⟨x, hi⟩).trans (aas i ⟨x, cXk⟩))
  · intro i x
    exact H.aH0 (f i)
      (fun y hy => mem_iUnion.mpr ⟨i, hy⟩)
      (fun y hy => mem_iUnion.mpr ⟨i, hy⟩)
      (fun y => Subtype.ext (bNs i y)) x
end Set
end
section
open Set Geometry
namespace ChartedSpace
variable {M E : Type*} [Qd M] [T2Space M]
  [CompactSpace M] [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M]
theorem ac3V
    (hlocal : OpenPartialHomeomorph.fxM
      (M := M) (E := E)) :
    ∃ (s : Finset (Qc M E))
      (Q : s → Set M),
      (∀ i j : s, (i : Qc M E).symm.trans
        (j : Qc M E) ∈ jz E) ∧
      (∀ i, Qe (Q i)) ∧ (∀ i, Q i ⊆ (i : Qc M E).source) ∧
      (∀ x : M, ∃ i, x ∈ interior (Q i)) := by
  classical
  obtain ⟨s, lV, hcover⟩ :=
    acTT (E := E) hlocal
  let u : s → Set M := fun i => (i : Qc M E).source
  have hu : ∀ i, IsOpen (u i) := fun i => (i : Qc M E).open_source
  have huf (x : M) (_ : x ∈ (univ : Set M)) : {i : s | x ∈ u i}.Finite :=
    Set.toFinite _
  have huU : (univ : Set M) ⊆ ⋃ i : s, u i := by
    intro x _
    obtain ⟨i, hi⟩ := hcover x
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨v, hvU, hv, hvcl⟩ :=
    exists_subset_iUnion_closure_subset (s := (univ : Set M)) isClosed_univ hu huf huU
  let Q : ∀ i : s, Set M := fun i => closure (v i)
  have hQ (i : s) : Qe (Q i) := isClosed_closure.isCompact
  have hQs (i : s) : Q i ⊆ u i := hvcl i
  refine ⟨s, Q, lV, hQ, hQs, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hvU (mem_univ x))
  exact ⟨i, (hv i).subset_interior_iff.mpr subset_closure hi⟩
end ChartedSpace
end
section
open Set Geometry Metric
namespace Set
theorem arl {ι : Type*} [Fintype ι] :
    c8 (ι → ℝ) (closedBall (0 : ι → ℝ) 1)
      (sphere (0 : ι → ℝ) 1) := by
  classical
  let A : ι ⊕ ι → (ι → ℝ) →ᵃ[ℝ] ℝ := fun i =>
    (bwR i).toAffineMap - AffineMap.const ℝ (ι → ℝ) 1
  let H := Finset.univ.image A
  have hrep : closedBall (0 : ι → ℝ) 1 = {x | ∀ a ∈ H, a x ≤ 0} := by
    rw [gb5]
    ext x
    constructor
    · intro hx a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      change bwR i x - 1 ≤ 0
      exact sub_nonpos.mpr (hx i)
    · intro hx i
      have h := hx (A i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      exact sub_nonpos.mp h
  have hball := e11 (isCompact_closedBall _ _) H hrep
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
  simpa only [frontier_closedBall _ one_ne_zero] using hball
end Set
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acNF
    {S b : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    {g : E → ℝ} (hg : fF g M.collar)
    (hgb : ∀ x ∈ b, g x = 1) (v : E) (hv : A.linear v = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ H : E → E,
      (∀ x ∈ M.collar, H x = x + (t * g x) • v) →
      ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
          p.2 ∈ Icc 0 (M.upper p.1)},
        (p : E × ℝ).1 ∈ b → t ≤ A (H (M.chart p)) ∧
          (0 < (p : E × ℝ).2 → t < A (H (M.chart p))) := by
  let D : Set (E × ℝ) := {p | p.1 ∈ S ∩ {x | A x = 0} ∧
    p.2 ∈ Icc 0 (M.upper p.1)}
  obtain ⟨f, hf, hval⟩ := M.bG9
  have hmap : MapsTo f D M.collar := by
    intro p hp
    rw [← hval ⟨p, hp⟩]
    exact (M.chart ⟨p, hp⟩).property
  have hgf : fF (g ∘ f) D := hg.comp hf hmap
  obtain ⟨δ, hδ, hmono⟩ := hgf.kup
    (B := S ∩ {x | A x = 0}) (lower := fun _ => 0) (upper := M.upper)
  refine ⟨δ, hδ, fun t ht H oA p hpb => ?_⟩
  have acR : (g ∘ f) ((p : E × ℝ).1, 0) = 1 := by
    change g (f ((p : E × ℝ).1, 0)) = 1
    let z : D := ⟨((p : E × ℝ).1, 0), p.property.1,
      le_rfl, (M.bzr _ p.property.1).1⟩
    rw [← hval z, M.bottom z rfl]
    exact hgb _ hpb
  have hA : A (H (M.chart p)) = (p : E × ℝ).2 + t * g (M.chart p) := by
    rw [oA (M.chart p) (M.chart p).property, add_comm (M.chart p : E)]
    change A ((t * g (M.chart p)) • v +ᵥ (M.chart p : E)) = _
    rw [A.map_vadd, map_smul, hv, M.height p]
    change t * g (M.chart p) * 1 + (p : E × ℝ).2 =
      (p : E × ℝ).2 + t * g (M.chart p)
    ring
  rw [hA]
  have hz : (0 : ℝ) ∈ Icc 0 (M.upper (p : E × ℝ).1) :=
    ⟨le_rfl, (M.bzr _ p.property.1).1⟩
  have hm := hmono t ht _ p.property.1
  constructor
  · have h := hm.monotoneOn hz p.property.2 p.property.2.1
    change 0 + t * (g ∘ f) ((p : E × ℝ).1, 0) ≤
      (p : E × ℝ).2 + t * (g ∘ f) (p : E × ℝ) at h
    rwa [acR, mul_one, zero_add, Function.comp_apply, ← hval p] at h
  · intro hp
    have h := hm hz p.property.2 hp
    change 0 + t * (g ∘ f) ((p : E × ℝ).1, 0) <
      (p : E × ℝ).2 + t * (g ∘ f) (p : E × ℝ) at h
    rwa [acR, mul_one, zero_add, Function.comp_apply, ← hval p] at h
end Geometry
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E ι : Type*} [Qd M] [T2Space M]
  [LocallyCompactSpace M] [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem gUe
    (e : ι → Qc M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {A W : Set M} (hA : Qe A) (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ (w : M → ℝ) (C V : Set M),
      Qe C ∧ C ⊆ W ∧ IsOpen V ∧ A ⊆ V ∧ Qg w ∧
      (∀ x, w x ∈ Icc 0 1) ∧ EqOn w (fun _ => 1) V ∧
      (∀ x, x ∉ C → w x = 0) ∧
      ∀ i, k7 (w ∘ (e i).symm) (e i).target := by
  classical
  have hchoose (x : A) : ∃ (i : ι) (Q : Set M),
      Qe Q ∧ (x : M) ∈ interior Q ∧ Q ⊆ (e i).source ∩ W := by
    obtain ⟨i, hxi⟩ := hcover x
    obtain ⟨Q, hQ, hxQ, hQi⟩ := exists_compact_subset
      ((e i).open_source.inter hW) ⟨hxi, hAW x.property⟩
    exact ⟨i, Q, hQ, hxQ, hQi⟩
  choose i Q hQ hxQ hQi using hchoose
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover (fun x : A => interior (Q x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxQ ⟨x, hx⟩⟩)
  have aPN (a : A) : ∃ (w : M → ℝ) (C : Set M),
      Qe C ∧ C ⊆ W ∧ Qg w ∧ (∀ x, w x ∈ Icc 0 1) ∧
      EqOn w (fun _ => 1) (Q a) ∧ (∀ x, x ∉ C → w x = 0) ∧
      ∀ j, k7 (w ∘ (e j).symm) (e j).target := by
    let d := (e (i a)).restr W
    have hQd : Q a ⊆ d.source := by
      simpa only [d, restr_source' _ _ hW] using hQi a
    obtain ⟨f, C, hC, hCd, hfc, hfzero, acRb, ckq, _, asx⟩ :=
      d.nkJ (hQ a) hQd
    refine ⟨fun x => (f x).1, C, hC, ?_, hfc.fst, ckq,
      fun x hx => congrArg Prod.fst (acRb hx), ?_, ?_⟩
    · intro x hx
      have hxd := hCd hx
      rw [show d.source = (e (i a)).source ∩ W from restr_source' _ _ hW] at hxd
      exact hxd.2
    · intro x hx
      simp [hfzero x hx]
    · intro j
      have hjd : (e j).symm.trans d ∈ jz E := by
        apply (amL _).mpr
        have hji := ((aTW E _).mp (lV j (i a))).1
        apply hji.mono ((e j).symm.trans d).open_source
        intro x hx
        refine ⟨hx.1, ?_⟩
        have hx' : (e j).symm x ∈ d.source := hx.2
        rw [show d.source = (e (i a)).source ∩ W from restr_source' _ _ hW] at hx'
        exact hx'.1
      have hfst := adV
        (ContinuousLinearMap.fst ℝ ℝ E).toContinuousAffineMap isOpen_univ
      have hcomp := hfst.comp (asx (e j) hjd)
      rw [preimage_univ, inter_univ] at hcomp
      exact hcomp.congr (fun _ _ => rfl)
  choose g C hC hCW hgc hgu m3h aLD abw using aPN
  have hfinite (t : Finset A) : ∃ (w : M → ℝ) (D : Set M),
      Qe D ∧ D ⊆ W ∧ Qg w ∧ (∀ x, w x ∈ Icc 0 1) ∧
      (∀ a ∈ t, EqOn w (fun _ => 1) (Q a)) ∧
      (∀ x, x ∉ D → w x = 0) ∧
      ∀ j, k7 (w ∘ (e j).symm) (e j).target := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, ∅, isCompact_empty, empty_subset _, continuous_const,
        fun _ => ⟨le_rfl, by norm_num⟩, ?_, fun _ _ => rfl, ?_⟩
      · simp
      · intro j
        exact adV (ContinuousAffineMap.const ℝ E 0)
          (e j).open_target
    | @insert a t _ ih =>
      obtain ⟨w, D, hD, hDW, hwc, hwu, cl4, ara, blT⟩ := ih
      refine ⟨fun x => max (g a x) (w x), C a ∪ D, (hC a).union hD,
        union_subset (hCW a) hDW, (hgc a).max hwc, ?_, ?_, ?_, ?_⟩
      · intro x
        exact ⟨(hgu a x).1.trans (le_max_left _ _), max_le (hgu a x).2 (hwu x).2⟩
      · intro b hb x hx
        change max (g a x) (w x) = 1
        rcases Finset.mem_insert.mp hb with hba | hbt
        · subst b
          rw [m3h a hx]
          exact max_eq_left (hwu x).2
        · rw [cl4 b hbt hx]
          exact max_eq_right (hgu a x).2
      · intro x hx
        change max (g a x) (w x) = 0
        rw [aLD a x (fun h => hx (Or.inl h)), ara x (fun h => hx (Or.inr h)),
          max_self]
      · intro j
        exact (abw a j).max (blT j)
  obtain ⟨w, D, hD, hDW, hwc, hwu, cl4, ara, blT⟩ := hfinite s
  refine ⟨w, D, ⋃ a ∈ s, interior (Q a), hD, hDW,
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior,
    hs, hwc, hwu, ?_, ara, blT⟩
  intro x hx
  obtain ⟨a, has, hxQ⟩ := mem_iUnion₂.mp hx
  exact cl4 a has (interior_subset hxQ)
omit [LocallyCompactSpace M] in
theorem acRc
    {w : M → ℝ} {A C W : Set M} (hw : Qg w)
    (hC : Qe C) (hCW : C ⊆ W)
    (hzero : ∀ x, x ∉ C → w x = 0) (hone : EqOn w (fun _ => 1) A)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Qe {x | t ≤ w x} ∧ A ⊆ interior {x | t ≤ w x} ∧
      {x | t ≤ w x} ⊆ W := by
  have hKC : {x | t ≤ w x} ⊆ C := by
    intro x hx
    by_contra hxc
    have hx' : t ≤ w x := hx
    rw [hzero x hxc] at hx'
    exact (not_le_of_gt ht0) hx'
  refine ⟨hC.of_isClosed_subset (isClosed_le continuous_const hw) hKC, ?_, hKC.trans hCW⟩
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset ((isOpen_lt continuous_const hw).mem_nhds ?_)
    (show {y | t < w y} ⊆ {y | t ≤ w y} from
      fun y hy => (show t < w y from hy).le)
  change t < w x
  rw [hone hx]
  exact ht1
end OpenPartialHomeomorph
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem f8.rJI
    {N : Set E} {a b α β : ℝ} {d : Icc a b ≃ₜ N} (hd : d.f8)
    (A : E →ᵃ[ℝ] ℝ) (ju : ∀ t, A (d t) = (t : ℝ))
    (hsub : Icc α β ⊆ Icc a b) :
    ∃ c : Icc α β ≃ₜ (N ∩ {x | A x ∈ Icc α β} : Set E),
      c.f8 ∧ (∀ t, A (c t) = (t : ℝ)) ∧
      ∀ t, (c t : E) = d ⟨t, hsub t.property⟩ := by
  obtain ⟨C, hC, aMK, hCA⟩ :=
    hd.nko (AffineMap.id ℝ ℝ) A ju α β
  have hsource : Icc a b ∩ {x | (AffineMap.id ℝ ℝ) x ∈ Icc α β} = Icc α β := by
    ext x
    change (x ∈ Icc a b ∧ x ∈ Icc α β) ↔ x ∈ Icc α β
    exact ⟨And.right, fun hx => ⟨hsub hx, hx⟩⟩
  let c := (Homeomorph.setCongr hsource.symm).trans (C.trans (Homeomorph.setCongr rfl))
  exact ⟨c, hC.setCongr hsource rfl, fun t => hCA ⟨t, hsource.symm.subset t.property⟩,
    fun t => aMK ⟨t, hsource.symm.subset t.property⟩⟩
end Homeomorph
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.rJo
    {f : E → ℝ} {s : Set E} (hf : fF f s)
    (a : ℝ →ᴬ[ℝ] E) (ha : MapsTo a (Icc (0 : ℝ) 1) s)
    (hzero : f (a 0) = 0) (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < f (a t)) :
    ∃ η : ℝ, 0 < η ∧ ∃ m : ℝ, 0 < m ∧
      ∀ c ∈ Icc 0 η, c / m ∈ Ico (0 : ℝ) 1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          (f (a t) ≤ c ↔ t ≤ c / m) ∧
          (f (a t) = c ↔ t = c / m) ∧
          (c ≤ f (a t) ↔ c / m ≤ t) := by
  obtain ⟨δ, hδ, m, hm, oA⟩ := hf.acKq a ha hzero hpos
  have hcont : ContinuousOn (f ∘ a) (Icc (0 : ℝ) 1) :=
    hf.continuousOn.comp a.continuous.continuousOn ha
  obtain ⟨b, hb, hbound⟩ := isCompact_Icc.exists_forall_le'
    (hcont.mono (Icc_subset_Icc hδ.1.le le_rfl))
    (fun t (ht : t ∈ Icc δ 1) => hpos t ⟨hδ.1.trans_le ht.1, ht.2⟩)
  let η := _root_.Min.min (δ * m) b / 2
  have hmin : 0 < _root_.Min.min (δ * m) b := lt_min (mul_pos hδ.1 hm) hb
  have hη : 0 < η := half_pos hmin
  have hηδ : η < δ * m := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hηb : η < b := (half_lt_self hmin).trans_le (min_le_right _ _)
  refine ⟨η, hη, m, hm, fun c hc => ?_⟩
  have hcm : c / m * m = c := div_mul_cancel₀ c hm.ne'
  have hcδ : c / m < δ := (div_lt_iff₀ hm).mpr (hc.2.trans_lt hηδ)
  refine ⟨⟨div_nonneg hc.1 hm.le, hcδ.trans_le hδ.2⟩, fun t ht => ?_⟩
  by_cases htδ : t ≤ δ
  · rw [oA t ⟨ht.1, htδ⟩]
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> nlinarith
  · have hct : c / m < t := hcδ.trans (lt_of_not_ge htδ)
    have hcf : c < f (a t) :=
      (hc.2.trans_lt hηb).trans_le (hbound t ⟨(lt_of_not_ge htδ).le, ht.2⟩)
    exact ⟨iff_of_false hcf.not_ge hct.not_ge, iff_of_false hcf.ne' hct.ne',
      iff_of_true hcf.le hct.le⟩
end Geometry
end
section
open Set Geometry
namespace gVE
def rectangle (r a b : ℝ) : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc a b
def acQs (r a b : ℝ) : Set (ℝ × ℝ) :=
  ({-r, r} ×ˢ Icc a b) ∪ (Icc (-r) r ×ˢ {a, b})
theorem kkK {r a b : ℝ} (hr : 0 < r) (hab : a < b) :
    c8 (ℝ × ℝ) (rectangle r a b) (acQs r a b) :=
  (aa2 (show -r < r by linarith)).prod (aa2 hab)
noncomputable def aTH (t : ℝ) : (ℝ × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  ((ContinuousAffineMap.const ℝ (ℝ × ℝ) t).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
theorem acQt (t : ℝ) : Function.Injective (aTH t) := by
  intro x y h
  exact Prod.ext (congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) h)
    (congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) h)
def slice (r a b t : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  ({t} ×ˢ Icc (-r) r) ×ˢ Icc a b
theorem acQu (r a b t : ℝ) :
    aTH t '' rectangle r a b = slice r a b t := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨rfl, hq.1⟩, hq.2⟩
  · rintro ⟨⟨hp, hs⟩, hz⟩
    refine ⟨(p.1.2, p.2), ⟨hs, hz⟩, ?_⟩
    exact Prod.ext (Prod.ext hp.symm rfl) rfl
end gVE
end
section
open Set Filter AffineMap
open scoped Topology
namespace Polygon
variable {E : Type*} [Qa E] [Qb ℝ E] {n : ℕ}
theorem acQp (P : Polygon E n) (t : Fin n → ℝ) (i : Fin n) :
    IsClosed (P.aT2 t i) := by
  change IsClosed ((lineMap (P i) (P (finRotate n i)) '' Icc (t i) 1) ∪
    (lineMap (P (finRotate n i)) (P (finRotate n (finRotate n i))) ''
      Icc 0 (t (finRotate n i))))
  exact ((isCompact_Icc.image (ContinuousAffineMap.lineMap (P i)
    (P (finRotate n i))).continuous).union
      (isCompact_Icc.image (ContinuousAffineMap.lineMap (P (finRotate n i))
        (P (finRotate n (finRotate n i)))).continuous)).isClosed
theorem acQq
    (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (t : Fin (n + 3) → ℝ)
    (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) (i : Fin (n + 3)) :
    ∀ᶠ x in 𝓝 (P (finRotate (n + 3) i)), x ∈ P.boundary ℝ ↔
      x ∈ segment ℝ (P (finRotate (n + 3) i)) (P.atc t i) ∪
        segment ℝ (P (finRotate (n + 3) i)) (P.atc t (finRotate (n + 3) i)) := by
  have hlocal (k : Fin (n + 3)) :
      ∀ᶠ x in 𝓝 (P (finRotate (n + 3) i)), x ∈ P.aT2 t k → k = i := by
    by_cases hki : k = i
    · exact Eventually.of_forall fun _ _ => hki
    · have hnot : P (finRotate (n + 3) i) ∉ P.aT2 t k := by
        intro h
        have hnext := (P.nkB hP hinj t ht (finRotate (n + 3) i) k).mp h
        exact hki ((finRotate (n + 3)).injective hnext).symm
      filter_upwards [(P.acQp t k).isOpen_compl.mem_nhds hnot] with x hx
      exact fun h => (hx h).elim
  have htc (k : Fin (n + 3)) : t k ∈ Icc (0 : ℝ) 1 := ⟨(ht k).1.le, (ht k).2.le⟩
  have hcover := P.i4t t htc
  filter_upwards [Filter.eventually_all.mpr hlocal] with x hx
  have hiff : x ∈ P.boundary ℝ ↔ x ∈ P.aT2 t i := by
    constructor
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover.symm.subset h)
      exact (hx k hk) ▸ hk
    · intro h
      exact hcover.subset (mem_iUnion.mpr ⟨i, h⟩)
  rw [hiff, P.gca t htc i,
    segment_symm ℝ (P.atc t i) (P (finRotate (n + 3) i))]
end Polygon
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [Qf E] {n : ℕ}
theorem acQr
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (A : E →ₗ[ℝ] ℝ)
    (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P)
    (adi : P.boundary ℝ = K.space ∩ {x | A x = 0})
    (t : Fin (n + 3) → ℝ) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
    (i : Fin (n + 3)) (agu : P (finRotate (n + 3) i) = 0) :
    (NormedSpace.normalize '' ((K.link 0).space ∩ {x | A x = 0}) =
      {NormedSpace.normalize (P.atc t i),
        NormedSpace.normalize (P.atc t (finRotate (n + 3) i))}) ∧
      ((K.link 0).space ∩ {x | A x = 0}).ncard = 2 := by
  have hnonzero (k : Fin (n + 3)) : P.atc t k ≠ 0 := by
    intro h
    exact P.kuV hP hinj t (ht k)
      ⟨finRotate (n + 3) i, agu.trans h.symm⟩
  have hlocal : ∀ᶠ x in 𝓝 (0 : E), x ∈ K.space ∩ {x | A x = 0} ↔
      x ∈ segment ℝ 0 (P.atc t i) ∪
        segment ℝ 0 (P.atc t (finRotate (n + 3) i)) := by
    simpa only [agu, adi] using
      P.acQq hP hinj t ht i
  have hinter : segment ℝ 0 (P.atc t i) ∩
      segment ℝ 0 (P.atc t (finRotate (n + 3) i)) ⊆ {0} := by
    have h := P.rJn hP hinj t
      (fun k => ⟨(ht k).1.le, (ht k).2.le⟩) i
    rw [agu] at h
    exact h.subset
  exact ⟨K.iPp hK hzero A
    (hnonzero i) (hnonzero (finRotate (n + 3) i)) hlocal,
    K.ftd hK hzero A
      (hnonzero i) (hnonzero (finRotate (n + 3) i)) hinter hlocal⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.rJK
    {B T d b k R s₀ s₁ : Set E} {upper g r : E → ℝ} {q : E}
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (aiW : d ⊆ {x | A x = 0}) (hcap : d ∩ T = b)
    (aVp : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (C p : E) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    (hs₀ : c8 (ℝ × ℝ) s₀ b) (hs₁ : IsClosed s₁)
    (hcover : T ⊆ s₀ ∪ s₁) (hinter : s₀ ∩ s₁ ⊆ b)
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).1 ∈ b → (C p : E) ∈ s₀)
    (H : E ≃ₜ E) (hfix : ∀ x ∈ R, H x = x)
    (hB : B = b ∪ k) (ayF : b ∩ k ⊆ {q}) (ajO : upper q = 0)
    (hgk : ∀ x ∈ k, g x = 0)
    {t m c : ℝ} (ht : 0 < t) (hc : 0 < c) (hmc : t * m ≤ c)
    (hbound : ∀ x ∈ d, r x ≤ m) (hmax : ∀ x ∈ d, r x = m → x ∈ b)
    (hgB : ∀ x ∈ B, g x ≤ m) (bqD : ∀ x ∈ d, A (H x) = t * r x)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R)
    {L : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)} ≃ₜ
      ((H '' T) ∩ {x | A x = c} : Set E)} (hL : L.f8)
    (cjF : ∀ x : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)},
      (L x : E) ∈ R ↔ upper x = c)
    (hLp : ∀ x : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)},
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H (C p) ∧
        (upper x = c ↔ (p : E × ℝ).2 = upper x)) :
    ∃ G : (((T ∩ s₀) ∪ (R ∩ s₀)) ∩ {x | A x = c} : Set E) ≃ₜ
        (((H '' (d ∪ (T ∩ s₀))) ∪ (R ∩ s₀)) ∩ {x | A x = c} : Set E),
      G.f8 ∧ ∀ x : ((R ∩ s₀) ∩ {x | A x = c} : Set E),
        (G ⟨x, ⟨Or.inr x.property.1, x.property.2⟩⟩ : E) = x := by
  obtain ⟨F, hF, hFR, cbN⟩ := hC.acRF
    A ju hcap aVp H hfix ht hc.le hmc hbound hmax hgB bqD J hJ hJR hL cjF hLp
  obtain ⟨f, _, aeh⟩ := hL
  have hfp (x : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)}) :
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = (x : E) ∧ f x = H (C p) := by
    obtain ⟨p, hbase, hval, _⟩ := hLp x
    exact ⟨p, hbase, (aeh x).symm.trans hval⟩
  have i4w (p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)})
      (hpb : (p : E × ℝ).1 ∈ b) (hpz : (p : E × ℝ).2 = c) :
      (F ⟨C p, ⟨Or.inl (C p).property, (ju p).trans hpz⟩⟩ : E) ∈ H '' (s₀ ∪ d) := by
    have aZf : c ≤ upper (p : E × ℝ).1 := hpz ▸ p.property.2.2
    obtain ⟨y, hy, hFy⟩ := cbN (p : E × ℝ).1 p.property.1 aZf
    have dAt : y = ⟨C p, ⟨Or.inl (C p).property, (ju p).trans hpz⟩⟩ := by
      apply Subtype.ext
      exact hy.trans (congrArg (fun p => (C p : E)) (Subtype.ext (Prod.ext rfl hpz.symm)))
    rw [dAt] at hFy
    let x : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)} :=
      ⟨(p : E × ℝ).1, p.property.1,
        (mul_le_mul_of_nonneg_left (hgB _ p.property.1) ht.le).trans hmc, aZf⟩
    obtain ⟨p', hbase, hval, _⟩ := hLp x
    rw [hFy, hval]
    exact mem_image_of_mem H (Or.inl (aeG p' (hbase.symm ▸ hpb)))
  have dJt (x : E) (hxk : x ∈ k) (hxu : c ≤ upper x) :
      ∃ z : ((T ∪ R) ∩ {x | A x = c} : Set E),
        (z : E) = C ⟨(x, c), hB.symm.subset (Or.inr hxk), hc.le, hxu⟩ ∧
        (F z : E) = f x := by
    obtain ⟨z, hz, hFz⟩ := cbN x (hB.symm.subset (Or.inr hxk)) hxu
    exact ⟨z, hz, hFz.trans (aeh _)⟩
  have hmem := C.rJE ju acR aiW hcap
    hs₀.isCompact.isClosed hs₁ hcover hinter
    (fun _ hx => aiW (hcap.symm.subset hx).1) aeG H hfix
    hB ayF ajO hgk hc f hfp F hFR i4w dJt
  have hcopy := hs₀
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨N, hN, hNs, _⟩, _⟩, _⟩ := hcopy
  exact hF.rJF H hfix aiW hc.ne' hmem hFR N hN hNs
end Homeomorph
end
section
open Set AffineMap
namespace Polygon
variable {E : Type*} [Qa E] [Qb ℝ E] {n : ℕ}
noncomputable def c5Q (P : Polygon E n) : Polygon E (n * 2) :=
  P.bNB (fun j : Fin 3 => (j.val : ℝ) / 2)
private theorem nlv :
    Qm (fun j : Fin 3 => (j.val : ℝ) / 2) := by
  intro i j hij
  apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  exact_mod_cast hij
theorem knA (P : Polygon E n) (i : Fin n) :
    P.c5Q (finProdFinEquiv (i, (0 : Fin 2))) = P i := by
  change P.bNB _ _ = _
  rw [P.duC]
  norm_num
theorem kny (P : Polygon E n) (i : Fin n) :
    P.c5Q (finProdFinEquiv (i, (1 : Fin 2))) =
      lineMap (P i) (P (finRotate n i)) (1 / 2 : ℝ) := by
  change P.bNB _ _ = _
  rw [P.duC]
  norm_num
theorem knx (i : Fin n) :
    finRotate (n * 2) (finProdFinEquiv (i, (0 : Fin 2))) =
      finProdFinEquiv (i, (1 : Fin 2)) := by
  simpa using rK5 i (0 : Fin 1)
theorem knz (i : Fin n) :
    finRotate (n * 2) (finProdFinEquiv (i, (1 : Fin 2))) =
      finProdFinEquiv (finRotate n i, (0 : Fin 2)) := by
  simpa using rK6 (m := 1) i
theorem abHE (P : Polygon E n) :
    P.c5Q.boundary ℝ = P.boundary ℝ := by
  exact P.gVj _ nlv (by norm_num) (by norm_num)
theorem ri3 (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) :
    P.c5Q.vH ∧
      Function.Injective P.c5Q := by
  exact ⟨P.gVh hP hinj _ nlv
    (by norm_num) (by norm_num),
    P.gVi hP hinj _ nlv (by norm_num) (by norm_num)⟩
def cWI (α β : Fin n → ℝ) : Fin (n * 2) → ℝ := fun k =>
  let ij := finProdFinEquiv.symm k
  if ij.2 = 0 then 2 * α ij.1 else 2 * β ij.1 - 1
theorem acVH (α β : Fin n → ℝ) (i : Fin n) :
    cWI α β (finProdFinEquiv (i, (0 : Fin 2))) = 2 * α i := by
  simp [cWI]
theorem acVI (α β : Fin n → ℝ) (i : Fin n) :
    cWI α β (finProdFinEquiv (i, (1 : Fin 2))) = 2 * β i - 1 := by
  simp [cWI]
theorem iYG (α β : Fin n → ℝ)
    (hα : ∀ i, α i ∈ Ioo (0 : ℝ) (1 / 2))
    (hβ : ∀ i, β i ∈ Ioo (1 / 2 : ℝ) 1) :
    ∀ k, cWI α β k ∈ Ioo (0 : ℝ) 1 := by
  intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  fin_cases j
  · simpa [cWI] using
      (show 2 * α i ∈ Ioo (0 : ℝ) 1 from
        ⟨by linarith [(hα i).1], by linarith [(hα i).2]⟩)
  · simpa [cWI] using
      (show 2 * β i - 1 ∈ Ioo (0 : ℝ) 1 from
        ⟨by linarith [(hβ i).1], by linarith [(hβ i).2]⟩)
theorem iYH (P : Polygon E n)
    (α β : Fin n → ℝ) (i : Fin n) :
    P.c5Q.atc (cWI α β)
        (finProdFinEquiv (i, (0 : Fin 2))) = P.atc α i := by
  unfold atc
  rw [knx, knA,
    kny, acVH, lineMap_lineMap_right]
  congr 1
  ring
theorem iYI (P : Polygon E n)
    (α β : Fin n → ℝ) (i : Fin n) :
    P.c5Q.atc (cWI α β)
        (finProdFinEquiv (i, (1 : Fin 2))) = P.atc β i := by
  unfold atc
  rw [knz, kny,
    knA, acVI, lineMap_lineMap_left]
  congr 1
  ring
private theorem nlw (a b : E) {u v : ℝ} (huv : u ≤ v) :
    segment ℝ (lineMap a b u) (lineMap a b v) = lineMap a b '' Icc u v := by
  rw [← image_segment ℝ, segment_eq_Icc huv]
theorem acSe (P : Polygon E n)
    (α β : Fin n → ℝ) (hα : ∀ i, α i ∈ Ioo (0 : ℝ) (1 / 2))
    (hβ : ∀ i, β i ∈ Ioo (1 / 2 : ℝ) 1) (i : Fin n) :
    P.c5Q.aT2 (cWI α β)
        (finProdFinEquiv (i, (0 : Fin 2))) =
      segment ℝ (P.atc α i) (P.atc β i) := by
  have ht (k) : cWI α β k ∈ Icc (0 : ℝ) 1 :=
    ⟨(iYG α β hα hβ k).1.le,
      (iYG α β hα hβ k).2.le⟩
  rw [gca _ _ ht, knx,
    iYH, kny,
    iYI]
  change segment ℝ (lineMap _ _ (α i)) (lineMap _ _ (1 / 2 : ℝ)) ∪
    segment ℝ (lineMap _ _ (1 / 2 : ℝ)) (lineMap _ _ (β i)) =
      segment ℝ (lineMap _ _ (α i)) (lineMap _ _ (β i))
  rw [nlw _ _ (hα i).2.le,
    nlw _ _ (hβ i).1.le,
    nlw _ _ ((hα i).2.trans (hβ i).1).le,
    ← image_union, Icc_union_Icc_eq_Icc (hα i).2.le (hβ i).1.le]
end Polygon
end
section
open Set Geometry
namespace AffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem rHj (A : E →ᵃ[ℝ] ℝ) {q u v : E}
    (hq : A q = 0) (hu : A u < 0) {β : ℝ} (hβ : 0 < β) (hβv : β < A v)
    (hqw : q ≠ A.aHA u v) :
    (convexHull ℝ (insert q ({A.aHA u v,
          A.as1 (A.aHA u v) v β} : Set E)) ∪
        convexHull ℝ (insert q ({A.as1 (A.aHA u v) v β,
          A.as1 q v β} : Set E)) =
      convexHull ℝ (insert q ({u, v} : Set E)) ∩ {x | A x ∈ Icc 0 β}) ∧
    (convexHull ℝ (insert q ({A.aHA u v,
          A.as1 (A.aHA u v) v β} : Set E)) ∩
        convexHull ℝ (insert q ({A.as1 (A.aHA u v) v β,
          A.as1 q v β} : Set E)) =
      segment ℝ q (A.as1 (A.aHA u v) v β)) := by
  have hv : 0 < A v := hβ.trans hβv
  have hw : A (A.aHA u v) = 0 := A.e0W (hu.trans hv).ne
  obtain ⟨hunion, hinter⟩ := A.acUX hqw hq hw hβ hβv
  refine ⟨hunion.trans ?_, hinter⟩
  rw [← A.acN5 hq hu hv]
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
  tauto
end AffineMap
end
section
open Set Filter
open scoped Topology
namespace Polygon
variable {E : Type*} [Qa E] [Qb ℝ E] {n : ℕ}
theorem rLe
    (P : Polygon E (n + 3)) (hP : P.vH) (hinj : Function.Injective P)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hq : q ∈ P.boundary ℝ) (hAq : A q = 0)
    (hpos : q ∈ closure (P.boundary ℝ ∩ {x | 0 < A x}))
    (hneg : q ∈ closure (P.boundary ℝ ∩ {x | A x < 0})) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      ∃ N : Set E, N ⊆ P.boundary ℝ ∧
        ∃ d : Icc a b ≃ₜ N, d.f8 ∧
          (∀ t, A (d t) = (t : ℝ)) ∧
          (∀ hzero : (0 : ℝ) ∈ Icc a b, (d ⟨0, hzero⟩ : E) = q) ∧
          ∀ᶠ x in 𝓝 q, x ∈ P.boundary ℝ ↔ x ∈ N := by
  obtain ⟨u, v, _, _, _, hpair, hlocal⟩ := P.fwl hP hinj hq
  have bUS (B : E →ᵃ[ℝ] ℝ) (hBq : B q = 0)
      (am1 : q ∈ closure (P.boundary ℝ ∩ {x | 0 < B x})) :
      0 < B u ∨ 0 < B v := by
    by_contra h
    have hu : B u ≤ 0 := le_of_not_gt (fun hu => h (Or.inl hu))
    have hv : B v ≤ 0 := le_of_not_gt (fun hv => h (Or.inr hv))
    have kF : Convex ℝ {x : E | B x ≤ 0} := (convex_Iic (0 : ℝ)).affine_preimage B
    obtain ⟨x, hx, iJ⟩ :=
      ((mem_closure_iff_frequently.mp am1).and_eventually hlocal).exists
    have atw : B x ≤ 0 := by
      rcases iJ.mp hx.1 with hxu | hxv
      · exact kF.segment_subset hBq.le hu hxu
      · exact kF.segment_subset hBq.le hv hxv
    exact hx.2.not_ge atw
  have hp := bUS A hAq hpos
  have hn : A u < 0 ∨ A v < 0 := by
    have cev : q ∈ closure (P.boundary ℝ ∩ {x | 0 < (-A) x}) := by
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hneg
    have hq' : (-A) q = 0 := by simp only [AffineMap.coe_neg, Pi.neg_apply, hAq, neg_zero]
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using bUS (-A) hq' cev
  have ajv : (A u < 0 ∧ 0 < A v) ∨ (A v < 0 ∧ 0 < A u) := by
    rcases hp with hp | hp <;> rcases hn with hn | hn
    · exact (hp.not_gt hn).elim
    · exact Or.inr ⟨hn, hp⟩
    · exact Or.inl ⟨hn, hp⟩
    · exact (hp.not_gt hn).elim
  obtain ⟨u', v', hu', hv', hsub, iJ⟩ :
      ∃ u' v' : E, A u' < 0 ∧ 0 < A v' ∧
        segment ℝ u' q ∪ segment ℝ q v' ⊆ P.boundary ℝ ∧
        ∀ᶠ x in 𝓝 q, x ∈ P.boundary ℝ ↔ x ∈ segment ℝ u' q ∪ segment ℝ q v' := by
    rcases ajv with h | h
    · refine ⟨u, v, h.1, h.2, ?_, ?_⟩
      · rw [segment_symm ℝ u q]
        exact hpair
      · rw [segment_symm ℝ u q]
        exact hlocal
    · refine ⟨v, u, h.1, h.2, ?_, ?_⟩
      · rw [segment_symm ℝ v q, union_comm]
        exact hpair
      · rw [segment_symm ℝ v q, union_comm]
        exact hlocal
  obtain ⟨d, hd, hdA, _, hdq, _⟩ := A.acVM hu' hAq hv'
  exact ⟨A u', A v', hu', hv', _, hsub, d, hd, hdA, fun _ => hdq, iJ⟩
end Polygon
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.abQS {d q : Set E}
    (hd : c8 (ℝ × ℝ) d q) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (hsub : P.boundary ℝ ⊆ d \ q) :
    ∃ D : Set E, c8 (ℝ × ℝ) D (P.boundary ℝ) ∧ D ⊆ d \ q ∧
      interior ((Subtype.val : d → E) ⁻¹' D) =
        (Subtype.val : d → E) ⁻¹' (D \ P.boundary ℝ) := by
  obtain ⟨_, C, _, a3t, _, e, he, heb⟩ := hd
  have bjN := he
  obtain ⟨f, hf, heval⟩ := bjN
  obtain ⟨g, hg, ag6⟩ := he.symm
  have hgf : LeftInvOn g f d := by
    intro x hx
    rw [← heval ⟨x, hx⟩, ← ag6, e.symm_apply_apply]
  have hfg : LeftInvOn f g C := by
    intro y hy
    rw [← ag6 ⟨y, hy⟩, ← heval, e.apply_symm_apply]
  have aEP (x : E) (hx : x ∈ d) : f x ∈ C := by
    rw [← heval ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have aQG (y : ℝ × ℝ) (hy : y ∈ C) : g y ∈ d := by
    rw [← ag6 ⟨y, hy⟩]
    exact (e.symm ⟨y, hy⟩).property
  have aFO : P.boundary ℝ ⊆ d := hsub.trans sdiff_subset
  obtain ⟨N, R, hRi, hRs, hRb⟩ := P.brO hP hinj hf aFO
    (hgf.injOn.mono aFO)
  have fxY : R.boundary ℝ ⊆ interior C := by
    rw [hRb]
    rintro _ ⟨x, hx, rfl⟩
    by_contra hnot
    have cW : f x ∈ frontier C := ⟨subset_closure (aEP x (aFO hx)), hnot⟩
    have hq := (heb ⟨x, aFO hx⟩).mpr (by rwa [heval])
    exact (hsub hx).2 hq
  have blO : closure R.inside ⊆ interior C := R.c4B hRs hRi
    a3t.interior (by
      rintro _ ⟨i, rfl⟩
      exact fxY (mem_iUnion.mpr ⟨i, left_mem_affineSegment ℝ _ _⟩))
  have hDC : closure R.inside ⊆ C := blO.trans interior_subset
  obtain ⟨J, hJ⟩ := R.d7h hRs hRi
  have hgD : fF g (closure R.inside) := by
    rw [← hJ.aaN]
    exact hg.restrict J hJ.e0D (hJ.aaN.subset.trans hDC)
  have fq : g '' R.boundary ℝ = P.boundary ℝ := by
    rw [hRb]
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      rw [hgf (aFO hy)] at hxy
      exact hxy ▸ hy
    · intro hx
      exact ⟨f x, mem_image_of_mem f hx, hgf (aFO hx)⟩
  have hpair := (R.aK1 hRs hRi).image hgD (hfg.injOn.mono hDC)
  rw [fq] at hpair
  refine ⟨g '' closure R.inside, hpair, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨aQG y (hDC hy), ?_⟩
    intro hq
    have cW := (heb ⟨g y, aQG y (hDC hy)⟩).mp hq
    rw [heval, hfg (hDC hy)] at cW
    exact cW.2 (blO hy)
  · have himage {b : Set (ℝ × ℝ)} (hb : b ⊆ C) :
        (Subtype.val : d → E) ⁻¹' (g '' b) = e ⁻¹' ((Subtype.val : C → (ℝ × ℝ)) ⁻¹' b) := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hexy : (e x : ℝ × ℝ) = y := by
          rw [heval, ← hyx, hfg (hb hy)]
        change (e x : ℝ × ℝ) ∈ b
        rwa [hexy]
      · intro hx
        refine ⟨e x, hx, ?_⟩
        rw [← ag6 (e x), e.symm_apply_apply]
    have hBC : R.boundary ℝ ⊆ C :=
      (R.aK1 hRs hRi).1.trans hDC
    have wD : closure R.inside \ R.boundary ℝ = R.inside := by
      rw [← R.bJb hRs hRi, self_sdiff_frontier,
        R.bF3 hRs hRi]
    calc
      interior ((Subtype.val : d → E) ⁻¹' (g '' closure R.inside)) =
          e ⁻¹' ((Subtype.val : C → (ℝ × ℝ)) ⁻¹' R.inside) := by
        rw [himage hDC, ← e.preimage_interior,
          niZ blO, R.bF3 hRs hRi]
      _ = (Subtype.val : d → E) ⁻¹' (g '' closure R.inside \ P.boundary ℝ) := by
        rw [preimage_sdiff, ← fq, himage hDC, himage hBC,
          ← preimage_sdiff, ← preimage_sdiff, wD]
end Set
end
section
open Set
namespace Polygon
theorem acUw {m n k : ℕ}
    (u : Fin (m + 2) → ℝ × ℝ) (v : Fin (n + 2) → ℝ × ℝ)
    (w : Fin (k + 2) → ℝ × ℝ)
    (huv : u (Fin.last (m + 1)) = v 0)
    (hvu : v (Fin.last (n + 1)) = u 0)
    (hwu : w 0 = u 0) (hwv : w (Fin.last (k + 1)) = v 0)
    (q : ℝ × ℝ) :
    (bcV u v).aV3 q =
      (bcV u (fun i => w i.rev)).aV3 q +
        (bcV w v).aV3 q := by
  exact Fin.acNp (fun a b => bbn.b8l a b q)
    (fun a b => bbn.rKy a b q) u v w huv hvu hwu hwv
theorem acUx {m n k : ℕ}
    (u : Fin (m + 4) → ℝ × ℝ) (v : Fin (n + 4) → ℝ × ℝ)
    (w : Fin (k + 4) → ℝ × ℝ)
    (huv : u (Fin.last (m + 3)) = v 0)
    (hvu : v (Fin.last (n + 3)) = u 0)
    (hwu : w 0 = u 0) (hwv : w (Fin.last (k + 3)) = v 0)
    (hP : (bcV u v).vH) (hiP : Function.Injective (bcV u v))
    (hQ : (bcV u (fun i => w i.rev)).vH)
    (hiQ : Function.Injective (bcV u (fun i => w i.rev)))
    (hR : (bcV w v).vH) (hiR : Function.Injective (bcV w v))
    (hwP : auJ w ⊆ closure (bcV u v).inside)
    (hinter : auJ u ∩ auJ v ⊆ auJ w) :
    Disjoint (bcV u (fun i => w i.rev)).inside (bcV w v).inside ∧
      closure (bcV u v).inside =
        closure (bcV u (fun i => w i.rev)).inside ∪ closure (bcV w v).inside ∧
      closure (bcV u (fun i => w i.rev)).inside ∩ closure (bcV w v).inside =
        auJ w := by
  let P := bcV u v
  let Q := bcV u (fun i => w i.rev)
  let R := bcV w v
  have huv' : u (Fin.last (m + 3)) = (fun i : Fin (k + 4) => w i.rev) 0 := by
    simpa only [Fin.rev_zero] using huv.trans hwv.symm
  have bW7 : (fun i => w i.rev) (Fin.last (k + 3)) = u 0 := by
    simpa only [Fin.rev_last] using hwu
  have hPb : P.boundary ℝ = auJ u ∪ auJ v := fs6 u v huv hvu
  have hQb : Q.boundary ℝ = auJ u ∪ auJ w := by
    dsimp only [Q]
    rw [fs6 u (fun i => w i.rev) huv' bW7, kvi]
  have hRb : R.boundary ℝ = auJ w ∪ auJ v :=
    fs6 w v hwv (hvu.trans hwu.symm)
  have hBP : P.boundary ℝ ⊆ closure P.inside := by
    rw [← P.aDc hP hiP]
    exact frontier_subset_closure
  have hQP : Q.boundary ℝ ⊆ closure P.inside := by
    rw [hQb]
    exact union_subset (fun x hx => hBP (hPb.symm ▸ Or.inl hx)) hwP
  have hRP : R.boundary ℝ ⊆ closure P.inside := by
    rw [hRb]
    exact union_subset hwP (fun x hx => hBP (hPb.symm ▸ Or.inr hx))
  have hcover : P.boundary ℝ ⊆ Q.boundary ℝ ∪ R.boundary ℝ := by
    rw [hPb, hQb, hRb]
    exact fun x hx => hx.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inr h))
  have agh : Q.boundary ℝ ∩ R.boundary ℝ = auJ w := by
    rw [hQb, hRb]
    ext x
    constructor
    · rintro ⟨hu | hw, hw' | hv⟩
      · exact hw'
      · exact hinter ⟨hu, hv⟩
      · exact hw
      · exact hw
    · exact fun hx => ⟨Or.inr hx, Or.inl hx⟩
  have hfinite := (finite_range P).union ((finite_range Q).union (finite_range R))
  obtain ⟨e, he⟩ := hfinite.nkh
  let f := e.toLinearEquiv.toAffineEquiv.toAffineMap
  have hnv {l : ℕ} (S : Polygon (ℝ × ℝ) (l + 3)) (hiS : Function.Injective S)
      (hS : range S ⊆ range P ∪ (range Q ∪ range R)) :
      (S.aUZ f).cjG := by
    apply rKz _ (by omega)
    intro i j hij
    exact hiS (he (hS (mem_range_self i)) (hS (mem_range_self j)) hij)
  have hmap {a b : ℕ} (s : Fin (a + 1) → ℝ × ℝ) (t : Fin (b + 1) → ℝ × ℝ) :
      bcV (e ∘ s) (e ∘ t) = (bcV s t).aUZ f := by
    change mk (Fin.append (Fin.init (e ∘ s)) (Fin.init (e ∘ t))) =
      mk (e ∘ Fin.append (Fin.init s) (Fin.init t))
    apply congrArg mk
    funext i
    induction i using Fin.addCases <;> simp [Fin.init, Function.comp_def]
  have hsum (q : ℝ × ℝ) : (P.aUZ f).aV3 q =
      (Q.aUZ f).aV3 q + (R.aUZ f).aV3 q := by
    rw [show P = bcV u v from rfl, show Q = bcV u (fun i => w i.rev) from rfl,
      show R = bcV w v from rfl, ← hmap, ← hmap, ← hmap]
    exact acUw (e ∘ u) (e ∘ v) (e ∘ w)
      (congrArg e huv) (congrArg e hvu) (congrArg e hwu) (congrArg e hwv) q
  obtain ⟨hdis, oL⟩ := rKA
    (P.aUZ f) (Q.aUZ f) (R.aUZ f)
    (P.dXC hP f e.injective) (e.injective.comp hiP)
    (hnv P hiP subset_union_left)
    (Q.dXC hQ f e.injective) (e.injective.comp hiQ)
    (hnv Q hiQ (subset_union_left.trans subset_union_right))
    (R.dXC hR f e.injective) (e.injective.comp hiR)
    (hnv R hiR (subset_union_right.trans subset_union_right))
    (by rw [bYD, c5E]; exact image_mono hQP)
    (by rw [bYD, c5E]; exact image_mono hRP)
    (by simp only [bYD, ← image_union]; exact image_mono hcover) hsum
  rw [dZp, dZp] at hdis
  have aKY : Disjoint Q.inside R.inside := (disjoint_image_iff e.injective).mp hdis
  refine ⟨aKY, ?_, ?_⟩
  · apply (image_injective.mpr e.injective)
    rw [P.c5E e, Q.c5E e,
      R.c5E e] at oL
    simpa only [image_union] using oL
  · rw [Q.mXH R hQ hiQ hR hiR aKY, agh]
end Polygon
end
section
open Set Geometry bD2
namespace AffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem acS0 (A : E →ᵃ[ℝ] ℝ) {v u w : E} {α β : ℝ}
    (hi : AffineIndependent ℝ ![v, u, w])
    (hv : β < A v) (hαβ : α < β) (hu : A u < α) (hw : A w < α) :
    ∃ e : square ≃ₜ (convexHull ℝ (insert v ({u, w} : Set E)) ∩
        {x | A x ∈ Icc α β} : Set E),
      e.f8 ∧
      (∀ p : square, A (e p) = α + (β - α) * (p : ℝ × ℝ).2) ∧
      (∀ (t : ℝ) (ht : t ∈ Icc 0 1),
        (e ⟨(0, t), ⟨⟨le_rfl, zero_le_one⟩, ht⟩⟩ : E) =
          A.as1 v u (α + (β - α) * t) ∧
        (e ⟨(1, t), ⟨⟨zero_le_one, le_rfl⟩, ht⟩⟩ : E) =
          A.as1 v w (α + (β - α) * t)) ∧
      ∀ (s : ℝ) (hs : s ∈ Icc 0 1),
        (e ⟨(s, 0), ⟨hs, ⟨le_rfl, zero_le_one⟩⟩⟩ : E) =
          lineMap (A.as1 v u α) (A.as1 v w α) s ∧
        (e ⟨(s, 1), ⟨hs, ⟨zero_le_one, le_rfl⟩⟩⟩ : E) =
          lineMap (A.as1 v u β) (A.as1 v w β) s := by
  obtain ⟨e, he, _, ju, kH, rP⟩ := (-A).rJV hi
    (neg_lt_neg hv) (neg_lt_neg hαβ) (neg_lt_neg hu) (neg_lt_neg hw)
  have hset : (convexHull ℝ (insert v ({u, w} : Set E)) ∩
        {x | (-A) x ∈ Icc (-β) (-α)}) =
      convexHull ℝ (insert v ({u, w} : Set E)) ∩ {x | A x ∈ Icc α β} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, coe_neg, Pi.neg_apply, neg_le_neg_iff]
    tauto
  let g := (dvL.trans e).trans (Homeomorph.setCongr hset)
  have hg : g.f8 := by
    obtain ⟨f, hf, hfe⟩ := acLk.trans he
    exact ⟨f, hf, fun p => hfe p⟩
  have huu : A u ≠ A v := ne_of_lt (hu.trans (hαβ.trans hv))
  have hww : A w ≠ A v := ne_of_lt (hw.trans (hαβ.trans hv))
  have aCw (s t : ℝ) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
      (ht' : 1 - t ∈ Icc (0 : ℝ) 1) :
      dvL ⟨(s, t), ⟨hs, ht⟩⟩ = ⟨(s, 1 - t), ⟨hs, ht'⟩⟩ := rfl
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · intro p
    have ht := ju (dvL p)
    change -A (e (dvL p)) = -β + (-α - -β) * (1 - (p : ℝ × ℝ).2) at ht
    change A (e (dvL p)) = α + (β - α) * (p : ℝ × ℝ).2
    nlinarith [ht]
  · intro t ht
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
    have hc : -β + (-α - -β) * (1 - t) = -(α + (β - α) * t) := by ring
    constructor
    · change (e (dvL ⟨(0, t), _⟩) : E) = _
      rw [aCw 0 t ⟨le_rfl, zero_le_one⟩ ht ht', (kH (1 - t) ht').1,
        hc, A.fzo huu]
    · change (e (dvL ⟨(1, t), _⟩) : E) = _
      rw [aCw 1 t ⟨zero_le_one, le_rfl⟩ ht ht', (kH (1 - t) ht').2,
        hc, A.fzo hww]
  · intro s hs
    constructor
    · change (e (dvL ⟨(s, 0), _⟩) : E) = _
      have hf : dvL ⟨(s, 0), ⟨hs, ⟨le_rfl, zero_le_one⟩⟩⟩ =
          ⟨(s, 1), ⟨hs, ⟨zero_le_one, le_rfl⟩⟩⟩ := by
        apply Subtype.ext
        simp [dvL]
      rw [hf, (rP s hs).2, A.fzo huu, A.fzo hww]
    · change (e (dvL ⟨(s, 1), _⟩) : E) = _
      have hf : dvL ⟨(s, 1), ⟨hs, ⟨zero_le_one, le_rfl⟩⟩⟩ =
          ⟨(s, 0), ⟨hs, ⟨le_rfl, zero_le_one⟩⟩⟩ := by
        apply Subtype.ext
        simp [dvL]
      rw [hf, (rP s hs).1, A.fzo huu, A.fzo hww]
end AffineMap
end
section
open Set Geometry
namespace aKz
theorem acU3 {β γ : ℝ} (hβ : 0 < β) (hβγ : β < γ) :
    ∃ K : SimplicialComplex ℝ (ℝ × ℝ), K.faces.Finite ∧ K.space = cXh β γ := by
  classical
  obtain ⟨K, hK, hKs⟩ := nj0 (hβ.trans hβγ)
  let X := (LinearMap.fst ℝ ℝ ℝ).toAffineMap
  let Y := (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  let C : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ (ℝ × ℝ) β
  obtain ⟨J, hJ, hJs⟩ := K.bKa hK {Y - C, β • X - Y}
  refine ⟨J, hJ, hJs.trans ?_⟩
  rw [hKs]
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]
  change ((p.1 ∈ Icc 0 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ γ * p.1) ∧
      p.2 - β ≤ 0 ∧ β * p.1 - p.2 ≤ 0) ↔
    (p.1 ∈ Icc 0 1 ∧ (β * p.1 ≤ p.2 ∧ p.2 ≤ β) ∧ p.2 ≤ γ * p.1)
  simp only [sub_nonpos]
  constructor
  · rintro ⟨⟨hs, _, hγ⟩, hi, hlo⟩
    exact ⟨hs, ⟨hlo, hi⟩, hγ⟩
  · rintro ⟨hs, ⟨hlo, hi⟩, hγ⟩
    exact ⟨⟨hs, (mul_nonneg hβ.le hs.1).trans hlo, hγ⟩, hi, hlo⟩
end aKz
namespace AffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem acUd (A : E →ᵃ[ℝ] ℝ) {q w v : E}
    (hqw : q ≠ w) (hq : A q = 0) (hw : A w = 0)
    {β : ℝ} (hβ : 0 < β) (hβv : β < A v) :
    ∃ H : aKz.cXh β (A v) ≃ₜ
        convexHull ℝ (insert q ({A.as1 w v β, A.as1 q v β} : Set E)),
      H.f8 ∧ (∀ p, (H p : E) = A.bZf q w v p) ∧
        ∀ p, A (H p) = (p : ℝ × ℝ).2 := by
  obtain ⟨K, hK, hKs⟩ := aKz.acU3 hβ hβv
  have hf : fF (A.bZf q w v)
      (aKz.cXh β (A v)) :=
    ⟨K, hK, hKs, K.wY _⟩
  obtain ⟨G, hG, axV⟩ := hf.akI
    (A.e5M hqw hq hw (hβ.trans hβv).ne').injOn
  have himage := A.kud hq hw hβ hβv
  let H := (Homeomorph.setCongr (rfl : aKz.cXh β (A v) =
    aKz.cXh β (A v))).trans (G.trans (Homeomorph.setCongr himage))
  refine ⟨H, hG.setCongr rfl himage, axV, fun p => ?_⟩
  change A (G p) = (p : ℝ × ℝ).2
  rw [axV]
  exact A.fy5 hq hw (hβ.trans hβv).ne' p
end AffineMap
end
section
open Set alF
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem acUr
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    (hdim : Module.finrank ℝ E = 3)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 3)
    (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A K.vertices)
    {p : E} (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    {W : Set E} (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (r : ℝ),
      0 < r ∧ f 0 = p ∧ f '' box r ⊆ W ∧
      p ∈ interior (f '' box r) ∧
      (∀ x, A (f x) = A p + x.1.1) ∧
      ∀ x ∈ box r, f x ∈ K.space ↔ x.2 = 0 := by
  classical
  let P := affineSpan ℝ (s : Set E)
  have acUs : Module.finrank ℝ P.direction = 2 := K.bzb hs hcard
  have hpP : p ∈ P := convexHull_subset_affineSpan _ (intrinsicInterior_subset hp)
  have hAP : ∃ u ∈ P, ∃ v ∈ P, A u ≠ A v := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
    have huK : u ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u)
    have hvK : v ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    exact ⟨u, mem_affineSpan ℝ hu, v, mem_affineSpan ℝ hv,
      fun h => huv (hA huK hvK h)⟩
  obtain ⟨f, hf0, hfA, hfP⟩ :=
    P.eBV hdim acUs A hAP hpP
  obtain ⟨U, hU, hpU, hKU⟩ :=
    K.fta hK hbound hs hcard hp
  have hpre : IsOpen (f ⁻¹' (U ∩ W)) := (hU.inter hW).preimage f.continuous
  have hzero : (0 : (ℝ × ℝ) × ℝ) ∈ f ⁻¹' (U ∩ W) := by
    change f 0 ∈ U ∩ W
    rw [hf0]
    exact ⟨hpU, hpW⟩
  obtain ⟨r, hr, rKw⟩ := iOS hpre hzero
  have gbm : p ∈ interior (f '' box r) := by
    change p ∈ interior (f.toHomeomorph '' box r)
    rw [← f.toHomeomorph.image_interior]
    exact ⟨0, fxO hr, hf0⟩
  refine ⟨f, r, hr, hf0, ?_, gbm, hfA, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (rKw hx).2
  · intro x hx
    have hxU := (rKw hx).1
    have hlocal : f x ∈ K.space ↔ f x ∈ P :=
      ⟨fun h => (hKU.subset ⟨h, hxU⟩).1,
        fun h => (hKU.symm.subset ⟨h, hxU⟩).1⟩
    exact hlocal.trans (hfP x)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem abQU (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : Qe s) (hcv : Convex ℝ s)
    (hs0 : (0 : E) ∈ interior s) (oD : K.space = s) (L : E →ₗ[ℝ] ℝ) :
    ∃ e : (frontier s ∩ {x | 1 ≤ L x} : Set E) ≃ₜ (s ∩ {x | L x = 1} : Set E),
      e.f8 ∧
      (∀ x : (frontier s ∩ {x | 1 ≤ L x} : Set E),
        L (x : E) = 1 → (e x : E) = x) ∧
      (∀ x : (frontier s ∩ {x | 1 ≤ L x} : Set E),
        L (x : E) = 1 ↔ (e x : E) ∈ frontier s) := by
  classical
  let A : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 - L.toAffineMap
  obtain ⟨J, hJ, hJs⟩ := (K.aVZ s).bKa
    (K.a8i s hK) {A}
  rw [K.a8j hs.isClosed hcv ⟨0, hs0⟩ oD] at hJs
  have heq : {x | ∀ B ∈ ({A} : Finset (E →ᵃ[ℝ] ℝ)), B x ≤ 0} = {x | 1 ≤ L x} := by
    ext x
    simp only [Finset.mem_singleton, forall_eq, A, AffineMap.coe_sub, Pi.sub_apply,
      AffineMap.const_apply, LinearMap.coe_toAffineMap, sub_nonpos, mem_ofPred_eq]
  rw [heq] at hJs
  exact J.acWW hJ hs hcv hs0 L hJs
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acKa
    {S : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    {g : E → ℝ} (hg : fF g M.collar)
    (v : E) (hv : A.linear v = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ H : E → E,
      (∀ x ∈ M.collar, H x = x + (t * g x) • v) →
      ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
          p.2 ∈ Icc 0 (M.upper p.1)},
        t * g (p : E × ℝ).1 ≤ A (H (M.chart p)) ∧
          (0 < (p : E × ℝ).2 → t * g (p : E × ℝ).1 < A (H (M.chart p))) := by
  let D : Set (E × ℝ) := {p | p.1 ∈ S ∩ {x | A x = 0} ∧
    p.2 ∈ Icc 0 (M.upper p.1)}
  obtain ⟨f, hf, hval⟩ := M.bG9
  have hmap : MapsTo f D M.collar := by
    intro p hp
    rw [← hval ⟨p, hp⟩]
    exact (M.chart ⟨p, hp⟩).property
  have hgf : fF (g ∘ f) D := hg.comp hf hmap
  obtain ⟨δ, hδ, hmono⟩ := hgf.kup
    (B := S ∩ {x | A x = 0}) (lower := fun _ => 0) (upper := M.upper)
  refine ⟨δ, hδ, fun t ht H oA p => ?_⟩
  have acR : (g ∘ f) ((p : E × ℝ).1, 0) = g (p : E × ℝ).1 := by
    change g (f ((p : E × ℝ).1, 0)) = g (p : E × ℝ).1
    let z : D := ⟨((p : E × ℝ).1, 0), p.property.1,
      le_rfl, (M.bzr _ p.property.1).1⟩
    rw [← hval z, M.bottom z rfl]
  have hA : A (H (M.chart p)) = (p : E × ℝ).2 + t * g (M.chart p) := by
    rw [oA (M.chart p) (M.chart p).property, add_comm (M.chart p : E)]
    change A ((t * g (M.chart p)) • v +ᵥ (M.chart p : E)) = _
    rw [A.map_vadd, map_smul, hv, M.height p]
    change t * g (M.chart p) * 1 + (p : E × ℝ).2 =
      (p : E × ℝ).2 + t * g (M.chart p)
    ring
  rw [hA]
  have hz : (0 : ℝ) ∈ Icc 0 (M.upper (p : E × ℝ).1) :=
    ⟨le_rfl, (M.bzr _ p.property.1).1⟩
  have hm := hmono t ht _ p.property.1
  constructor
  · have h := hm.monotoneOn hz p.property.2 p.property.2.1
    change 0 + t * (g ∘ f) ((p : E × ℝ).1, 0) ≤
      (p : E × ℝ).2 + t * (g ∘ f) (p : E × ℝ) at h
    rwa [acR, zero_add, Function.comp_apply, ← hval p] at h
  · intro hp
    have h := hm hz p.property.2 hp
    change 0 + t * (g ∘ f) ((p : E × ℝ).1, 0) <
      (p : E × ℝ).2 + t * (g ∘ f) (p : E × ℝ) at h
    rwa [acR, zero_add, Function.comp_apply, ← hval p] at h
end Geometry
end
section
open Set
namespace Set
variable {X : Type*} [Qd X]
theorem abQN {u Q C d : Set X}
    (huQ : u ⊆ Q) (hQC : Q ⊆ C) (kS : u ∩ frontier Q = d) :
    (u ×ˢ {(1 : ℝ)}) ∩
        (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior Q ×ˢ {1}) = d ×ˢ {1} := by
  ext x
  constructor
  · intro hx
    have hxf : x.1 ∈ frontier Q :=
      ⟨subset_closure (huQ hx.1.1), fun hi => hx.2.2 ⟨hi, hx.1.2⟩⟩
    exact ⟨kS.subset ⟨hx.1.1, hxf⟩, hx.1.2⟩
  · intro hx
    have hxd := kS.symm.subset hx.1
    have htop : x ∈ u ×ˢ {(1 : ℝ)} := ⟨hxd.1, hx.2⟩
    exact ⟨htop, dgS (huQ.trans hQC) htop,
      fun hi => hxd.2.2 hi.1⟩
theorem abQO {Q C b u d l : Set X}
    (hQC : Q ⊆ C) (hunion : b ∪ u = Q) (hinter : b ∩ u = l)
    (cW : frontier b = d ∪ l) (hd : d ⊆ frontier Q) :
    frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior b ×ˢ {(1 : ℝ)} =
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior Q ×ˢ {1}) ∪ (u ×ˢ {1}) := by
  have hbQ : b ⊆ Q := fun _ hx => hunion.subset (Or.inl hx)
  have huQ : u ⊆ Q := fun _ hx => hunion.subset (Or.inr hx)
  have hibQ : interior b ⊆ interior Q := interior_mono hbQ
  apply Subset.antisymm
  · intro x hx
    by_cases ci3 : x ∈ interior Q ×ˢ {(1 : ℝ)}
    · have hxQ : x.1 ∈ Q := interior_subset ci3.1
      rcases hunion.symm.subset hxQ with hxb | hxu
      · have hxfb : x.1 ∈ frontier b :=
          ⟨subset_closure hxb, fun hi => hx.2 ⟨hi, ci3.2⟩⟩
        rcases cW.subset hxfb with hxd | hxl
        · exact ((hd hxd).2 ci3.1).elim
        · exact Or.inr ⟨(hinter.symm.subset hxl).2, ci3.2⟩
      · exact Or.inr ⟨hxu, ci3.2⟩
    · exact Or.inl ⟨hx.1, ci3⟩
  · intro x hx
    rcases hx with hx | hx
    · exact ⟨hx.1, fun hi => hx.2 ⟨hibQ hi.1, hi.2⟩⟩
    · refine ⟨dgS (huQ.trans hQC) hx, ?_⟩
      intro hi
      have hxl : x.1 ∈ l := hinter.subset ⟨interior_subset hi.1, hx.1⟩
      exact (cW.symm.subset (Or.inr hxl)).2 hi.1
end Set
end
section
open Set Geometry alF
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem acTt
    (F : ((ℝ × ℝ) × ℝ) → E) {r : ℝ} (hr : 0 < r)
    (hF : fF F (box r)) (hinj : InjOn F (box r))
    {C : Set E} (lP : F '' (({0} ×ˢ Icc (-r) r) ×ˢ {0}) = C) :
    ∃ e : (C ×ˢ base r : Set (E × (ℝ × ℝ))) ≃ₜ (F '' box r),
      e.f8 ∧
      ∀ x : box r,
        (e.symm ⟨F x, mem_image_of_mem F x.property⟩ : E × (ℝ × ℝ)) =
          (F ((0, (x : (ℝ × ℝ) × ℝ).1.2), 0),
            ((x : (ℝ × ℝ) × ℝ).1.1, (x : (ℝ × ℝ) × ℝ).2)) := by
  let p : ((ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) :=
    ((0 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))).prod 0
  let q : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  let α : ((ℝ × ℝ) × ℝ) → E × (ℝ × ℝ) := fun x => (F (p x), q x)
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  have gbm (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box r) : p x ∈ box r :=
    ⟨⟨hzero, hx.1.2⟩, hzero⟩
  have bX1 (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box r) : F (p x) ∈ C :=
    lP.subset ⟨p x, ⟨⟨rfl, hx.1.2⟩, rfl⟩, rfl⟩
  have iQu := hF
  obtain ⟨K, hK, hKs, _⟩ := iQu
  have bG1 : fF p (box r) :=
    ⟨K, hK, hKs, K.wY p.toContinuousAffineMap⟩
  have hFp := hF.comp bG1 gbm
  obtain ⟨J, hJ, hJs, hJf⟩ := hFp
  have hα : fF α (box r) := by
    refine ⟨J, hJ, hJs, ?_⟩
    intro s hs
    obtain ⟨a, ha⟩ := hJf s hs
    exact ⟨a.prod q.toContinuousAffineMap, fun x hx => Prod.ext (ha hx) rfl⟩
  have lfU : InjOn α (box r) := by
    intro x hx y hy hxy
    have dYl := congrArg Prod.fst hxy
    change F (p x) = F (p y) at dYl
    have agG := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2)
      (hinj (gbm x hx) (gbm y hy) dYl)
    change x.1.2 = y.1.2 at agG
    have evw := congrArg Prod.snd hxy
    change q x = q y at evw
    have fO := congrArg Prod.fst evw
    change x.1.1 = y.1.1 at fO
    have hlast := congrArg Prod.snd evw
    change x.2 = y.2 at hlast
    exact Prod.ext (Prod.ext fO agG) hlast
  have rNz : α '' box r = C ×ˢ base r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨bX1 x hx, hx.1.1, hx.2⟩
    · intro hy
      obtain ⟨x, hx, hFx⟩ := lP.symm.subset hy.1
      have gZh : x.1.1 = 0 := hx.1.1
      have fth : x.2 = 0 := hx.2
      have hpx : p ((y.2.1, x.1.2), y.2.2) = x :=
        Prod.ext (Prod.ext gZh.symm rfl) fth.symm
      refine ⟨((y.2.1, x.1.2), y.2.2), ⟨⟨hy.2.1, hx.1.2⟩, hy.2.2⟩, ?_⟩
      exact Prod.ext ((congrArg F hpx).trans hFx) rfl
  obtain ⟨a, ha, axv⟩ := hα.akI lfU
  obtain ⟨b, hb, atC⟩ := hF.akI hinj
  let e := (Homeomorph.setCongr rNz.symm).trans
    ((a.symm.trans b).trans (Homeomorph.setCongr rfl))
  have he : e.f8 := (ha.symm.trans hb).setCongr rNz rfl
  refine ⟨e, he, ?_⟩
  intro x
  have hbx : b x = ⟨F x, mem_image_of_mem F x.property⟩ := Subtype.ext (atC x)
  change (a (b.symm ⟨F x, mem_image_of_mem F x.property⟩) : E × (ℝ × ℝ)) = _
  rw [← hbx, b.symm_apply_apply]
  exact axv x
end Geometry
end
section
open Set
namespace alF
variable {E : Type*} [Qd E] [T2Space E]
theorem ac2B
    {F G : ((ℝ × ℝ) × ℝ) → E} {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hF : ContinuousOn F (box R)) (hG : ContinuousOn G (box S))
    {U : Set E} (hU : IsOpen U)
    (lP : (F '' (({0} ×ˢ Icc (-R) R) ×ˢ {0})) ∩
      (G '' (({0} ×ˢ Icc (-S) S) ×ˢ {0})) ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, r ∈ Ioo 0 ε ∧ r < R ∧ r < S ∧
      ∀ δ : ℝ, δ ≤ r →
        (F '' ((Icc (-δ) δ ×ˢ Icc (-R) R) ×ˢ Icc (-δ) δ)) ∩
          (G '' ((Icc (-δ) δ ×ˢ Icc (-S) S) ×ˢ Icc (-δ) δ)) ⊆ U := by
  let : CompactSpace (box R) :=
    isCompact_iff_compactSpace.mp ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  let : CompactSpace (box S) :=
    isCompact_iff_compactSpace.mp ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  let X : Type := (box R) × (box S)
  let B : Set X := {q | F (q.1 : (ℝ × ℝ) × ℝ) = G (q.2 : (ℝ × ℝ) × ℝ) ∧
    F (q.1 : (ℝ × ℝ) × ℝ) ∉ U}
  have hFc : Qg (fun q : X => F (q.1 : (ℝ × ℝ) × ℝ)) :=
    hF.domRestrict.comp continuous_fst
  have hGc : Qg (fun q : X => G (q.2 : (ℝ × ℝ) × ℝ)) :=
    hG.domRestrict.comp continuous_snd
  have hB : IsClosed B :=
    (isClosed_eq hFc hGc).inter (hU.isClosed_compl.preimage hFc)
  let w (q : X) : ℝ :=
    max ‖((q.1 : (ℝ × ℝ) × ℝ).1.1, (q.1 : (ℝ × ℝ) × ℝ).2)‖
      ‖((q.2 : (ℝ × ℝ) × ℝ).1.1, (q.2 : (ℝ × ℝ) × ℝ).2)‖
  have hw : Qg w := by
    have hx : Qg (fun q : X => (q.1 : (ℝ × ℝ) × ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hy : Qg (fun q : X => (q.2 : (ℝ × ℝ) × ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact ((hx.fst.fst).prodMk hx.snd).norm.max
      (((hy.fst.fst).prodMk hy.snd).norm)
  have ar3 (q : X) (hq : q ∈ B) : 0 < w q := by
    by_contra h
    have hmax : w q ≤ 0 := le_of_not_gt h
    have hxnorm : ‖((q.1 : (ℝ × ℝ) × ℝ).1.1, (q.1 : (ℝ × ℝ) × ℝ).2)‖ = 0 :=
      le_antisymm ((le_max_left _ _).trans hmax) (norm_nonneg _)
    have cRs : ‖((q.2 : (ℝ × ℝ) × ℝ).1.1, (q.2 : (ℝ × ℝ) × ℝ).2)‖ = 0 :=
      le_antisymm ((le_max_right _ _).trans hmax) (norm_nonneg _)
    have amE := norm_eq_zero.mp hxnorm
    have hyzero := norm_eq_zero.mp cRs
    have aj8 : (q.1 : (ℝ × ℝ) × ℝ) ∈ ({0} ×ˢ Icc (-R) R) ×ˢ {0} :=
      ⟨⟨congrArg Prod.fst amE, q.1.property.1.2⟩, congrArg Prod.snd amE⟩
    have aMC : (q.2 : (ℝ × ℝ) × ℝ) ∈ ({0} ×ˢ Icc (-S) S) ×ˢ {0} :=
      ⟨⟨congrArg Prod.fst hyzero, q.2.property.1.2⟩, congrArg Prod.snd hyzero⟩
    exact hq.2 (lP ⟨mem_image_of_mem F aj8, ⟨q.2, aMC, hq.1.symm⟩⟩)
  obtain ⟨m, hm, hbound⟩ := hB.isCompact.exists_forall_le' hw.continuousOn ar3
  obtain ⟨r, hr, azm⟩ := exists_between (lt_min hε (lt_min hR (lt_min hS hm)))
  have hrε : r < ε := azm.trans_le (min_le_left _ _)
  have hrR : r < R :=
    azm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrS : r < S :=
    azm.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hrm : r < m :=
    azm.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have ahM {a b : ℝ} (hab : a ≤ b) : Icc (-a) a ⊆ Icc (-b) b := by
    intro x hx
    exact ⟨(neg_le_neg hab).trans hx.1, hx.2.trans hab⟩
  refine ⟨r, ⟨hr, hrε⟩, hrR, hrS, ?_⟩
  intro δ hδ y hy
  obtain ⟨⟨x, hx, rfl⟩, z, hz, hzx⟩ := hy
  have hxR : x ∈ box R :=
    ⟨⟨ahM (hδ.trans hrR.le) hx.1.1, hx.1.2⟩,
      ahM (hδ.trans hrR.le) hx.2⟩
  have hzS : z ∈ box S :=
    ⟨⟨ahM (hδ.trans hrS.le) hz.1.1, hz.1.2⟩,
      ahM (hδ.trans hrS.le) hz.2⟩
  let q : X := (⟨x, hxR⟩, ⟨z, hzS⟩)
  have hxnorm : ‖(x.1.1, x.2)‖ ≤ δ := by
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
    exact ⟨hx.1.1, hx.2⟩
  have eYQ : ‖(z.1.1, z.2)‖ ≤ δ := by
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
    exact ⟨hz.1.1, hz.2⟩
  have hwδ : w q ≤ δ := max_le hxnorm eYQ
  by_contra hnot
  have hm' : m ≤ w q := hbound q ⟨hzx.symm, hnot⟩
  exact (not_le_of_gt hrm) (hm'.trans (hwδ.trans hδ))
end alF
end
section
open Set Geometry
namespace Set
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa X] [Qb ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.aYn
    {s b : Set X} (hs : c8 E s b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X) : interior s = s \ b := by
  apply Subset.antisymm _ (hs.qZl hdim)
  obtain ⟨_, C, _, _, _, e, he, heb⟩ := hs
  obtain ⟨f, hf, hfv⟩ := he
  have hinj : InjOn f s := by
    intro x hx y hy hxy
    have h : e ⟨x, hx⟩ = e ⟨y, hy⟩ :=
      Subtype.ext ((hfv ⟨x, hx⟩).trans (hxy.trans (hfv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (e.injective h)
  have hmap : f '' s ⊆ C := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hfv ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  intro x hx
  refine ⟨interior_subset hx, ?_⟩
  intro hxb
  have hfx : f x ∈ interior C :=
    interior_mono hmap (hf.ciM hdim.symm hinj hx)
  have fq := (heb ⟨x, interior_subset hx⟩).mp hxb
  rw [hfv] at fq
  exact fq.2 hfx
theorem c8.aGR
    {s b : Set X} (hs : c8 E s b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X) : frontier s = b := by
  rw [frontier, hs.isCompact.isClosed.closure_eq, hs.aYn hdim]
  ext x
  change (x ∈ s ∧ ¬ (x ∈ s ∧ x ∉ b)) ↔ x ∈ b
  constructor
  · intro hx
    by_contra hxb
    exact hx.2 ⟨hx.1, hxb⟩
  · intro hx
    exact ⟨hs.1 hx, fun h => h.2 hx⟩
theorem c8.bJ9
    {s b : Set X} (hs : c8 E s b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X) : closure (interior s) = s := by
  rw [hs.aYn hdim]
  exact hs.closure_sdiff
theorem c8.dIt
    {s b : Set X} (hs : c8 E s b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X) : IsConnected (interior s) := by
  rw [hs.aYn hdim]
  exact hs.bnp
theorem c8.dYC
    {s b : Set X} (hs : c8 E s b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X) :
    frontier (interior s) = b := by
  rw [frontier, hs.bJ9 hdim, interior_interior]
  have cW := hs.aGR hdim
  rwa [frontier, hs.isCompact.isClosed.closure_eq] at cW
end Set
end
section
open Set Geometry
namespace Set
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa X] [Qb ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.aXz {s b : Set X}
    (hs : c8 E s b) {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ e : s ≃ₜ Metric.closedBall (0 : ι → ℝ) 1, e.f8 ∧
      ∀ x : s, (x : X) ∈ b ↔
        (e x : ι → ℝ) ∈ frontier (Metric.closedBall (0 : ι → ℝ) 1) := by
  obtain ⟨_, C, hC, hcv, hne, e, he, heb⟩ := hs
  have hcopy := he.symm
  obtain ⟨_, ⟨K, hK, oD, _⟩, _⟩ := hcopy
  obtain ⟨H, hH, hHb⟩ := hC.rmp hcv hne K hK oD c
  exact ⟨e.trans H, he.trans hH, fun x => (heb x).trans (hHb (e x))⟩
theorem c8.buh [Nontrivial E]
    {Y : Type*} [Qa Y] [Qb ℝ Y] [FiniteDimensional ℝ Y]
    {s b : Set X} {t d : Set Y} (hs : c8 E s b)
    (ht : c8 E t d) :
    ∃ e : s ≃ₜ t, e.f8 ∧ ∀ x : s, (x : X) ∈ b ↔ (e x : Y) ∈ d := by
  let n := Module.finrank ℝ E
  have hn : 0 < n := Module.finrank_pos
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let c : E ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  obtain ⟨e, he, heb⟩ := hs.aXz c
  obtain ⟨f, hf, hfd⟩ := ht.aXz c
  refine ⟨e.trans f.symm, he.trans hf.symm, fun x => ?_⟩
  have h := hfd (f.symm (e x))
  rw [f.apply_symm_apply] at h
  exact (heb x).trans h.symm
end Set
end
section
open Set Filter Geometry alF
open scoped Topology
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem Convex.ac5c
    {C P O : Set E} (hcv : Convex ℝ C) (hzero : (0 : E) ∈ interior C)
    {p : E} (hp : p ∈ frontier C) (hO : IsOpen O) (hpO : p ∈ O)
    (hOP : frontier C ∩ O ⊆ P) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t • p ∈ interior C ∧ t • p ∈ interior (convexJoin ℝ {0} P) := by
  have hnhds : C ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hzero
  have hgp : gauge C p = 1 := (gauge_eq_one_iff_mem_frontier hcv hnhds).mpr hp
  have hgt : gauge C (t • p) = t := by
    rw [gauge_smul_of_nonneg ht.1.le, smul_eq_mul, hgp, mul_one]
  have hgc : Qg (gauge C) := continuous_gauge hcv hnhds
  let R : E → E := fun y => (gauge C y)⁻¹ • y
  have hRt : R (t • p) = p := by
    dsimp only [R]
    rw [hgt, inv_smul_smul₀ ht.1.ne']
  have hRc : ContinuousAt R (t • p) :=
    (hgc.continuousAt.inv₀ (by rw [hgt]; exact ht.1.ne')).smul continuousAt_id
  have hRO : R ⁻¹' O ∈ 𝓝 (t • p) :=
    hRc.preimage_mem_nhds (hO.mem_nhds (hRt.symm ▸ hpO))
  have ko : (gauge C) ⁻¹' Ioo (0 : ℝ) 1 ∈ 𝓝 (t • p) :=
    hgc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hgt.symm ▸ ht))
  refine ⟨(gauge_lt_one_iff_mem_interior hcv hnhds).mp (by rw [hgt]; exact ht.2),
    mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [ko, hRO] with y hy hyO
  have auv : R y ∈ frontier C := by
    apply (gauge_eq_one_iff_mem_frontier hcv hnhds).mp
    dsimp only [R]
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hy.1.le), smul_eq_mul,
      inv_mul_cancel₀ hy.1.ne']
  apply (aTU P y).mpr
  refine ⟨R y, hOP ⟨auv, hyO⟩, gauge C y, ⟨hy.1.le, hy.2.le⟩, ?_⟩
  dsimp only [R]
  rw [smul_inv_smul₀ hy.1.ne']
theorem Convex.ac5d
    {C P O : Set E} (hcv : Convex ℝ C) (hzero : (0 : E) ∈ interior C)
    {p q : E} (hq : q ∈ frontier C) {ρ : ℝ} (hρ : 1 < ρ) (hqp : q = ρ • p)
    (hO : IsOpen O) (hqO : q ∈ O) (hOP : frontier C ∩ O ⊆ P) :
    p ∈ interior C ∧ p ∈ interior (convexJoin ℝ {0} P) := by
  have aLe : 0 < ρ := zero_lt_one.trans hρ
  have hpq : ρ⁻¹ • q = p := by rw [hqp, inv_smul_smul₀ aLe.ne']
  have h := hcv.ac5c hzero hq hO hqO hOP
    ⟨inv_pos.mpr aLe, (inv_lt_one₀ aLe).mpr hρ⟩
  rwa [hpq] at h
theorem ContinuousAffineEquiv.acWc
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    {C P O : Set E} (hcv : Convex ℝ C) (hzero : (0 : E) ∈ interior C)
    {p q : E} (hf0 : f 0 = p) (hq : q ∈ frontier C)
    {ρ : ℝ} (hρ : 1 < ρ) (hqp : q = ρ • p)
    (hO : IsOpen O) (hqO : q ∈ O) (hOP : frontier C ∩ O ⊆ P) :
    ∃ r : ℝ, 0 < r ∧ f '' box r ⊆ interior C ∩ convexJoin ℝ {0} P := by
  have hp := hcv.ac5d
    hzero hq hρ hqp hO hqO hOP
  let U := f ⁻¹' (interior C ∩ interior (convexJoin ℝ {0} P))
  have hU : IsOpen U := (isOpen_interior.inter isOpen_interior).preimage f.continuous
  have h0U : (0 : (ℝ × ℝ) × ℝ) ∈ U := by
    change f 0 ∈ interior C ∩ interior (convexJoin ℝ {0} P)
    rw [hf0]
    exact hp
  obtain ⟨r, hr, agg⟩ := iOS hU h0U
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(agg hx).1, interior_subset (agg hx).2⟩
end
section
open Set Geometry
namespace Geometry
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa X] [Qb ℝ X]
  [FiniteDimensional ℝ X]
theorem fF.acYd
    {f : E → X × ℝ} {S : Set E} {D : Set X}
    (hf : fF f S)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X) (hinj : InjOn f S)
    (hmap : MapsTo f S (frontier (D ×ˢ Icc (-1 : ℝ) 1)))
    {x : E} (hx : x ∈ interior S) (hxD : (f x).1 ∈ interior D)
    (ci3 : (f x).2 = 1) :
    ∃ U : Set X, IsOpen U ∧ (f x).1 ∈ U ∧ U ⊆ interior D ∧
      U ×ˢ {(1 : ℝ)} ⊆ f '' S := by
  let V := interior S ∩ f ⁻¹' (interior D ×ˢ Ioi (0 : ℝ))
  have hV : IsOpen V := (hf.continuousOn.mono interior_subset).isOpen_inter_preimage
    isOpen_interior (isOpen_interior.prod isOpen_Ioi)
  have hxV : x ∈ V := ⟨hx, hxD, by rw [ci3]; norm_num⟩
  obtain ⟨K, hK, hcv, hxK, hKV⟩ := hV.bYC hxV
  have hKS : K.space ⊆ S := fun y hy => interior_subset (hKV hy).1
  have htop (y : E) (hy : y ∈ K.space) : (f y).2 = 1 := by
    let z : frontier (D ×ˢ Icc (-1 : ℝ) 1) := ⟨f y, hmap (hKS hy)⟩
    have sW := Set.ext_iff.mp
      (nk2 (Subset.rfl : interior D ⊆ interior D)) z
    exact ((sW.mpr (hKV hy).2).2 : (f y).2 ∈ ({1} : Set ℝ))
  let a := (ContinuousLinearMap.fst ℝ X ℝ).toContinuousAffineMap
  have hfst : fF (a ∘ f) K.space := (hf.restrict K hK hKS).postcomp a
  have acYe : InjOn (a ∘ f) K.space := by
    intro y hy z hz he
    apply hinj (hKS hy) (hKS hz)
    exact Prod.ext he ((htop y hy).trans (htop z hz).symm)
  have hxi : (f x).1 ∈ interior ((a ∘ f) '' K.space) :=
    hfst.kkG hcv hdim acYe hxK
  let U := interior ((a ∘ f) '' K.space) ∩ interior D
  refine ⟨U, isOpen_interior.inter isOpen_interior, ⟨hxi, hxD⟩,
    inter_subset_right, ?_⟩
  rintro ⟨y, t⟩ ⟨hy, ht⟩
  have ht' : t = 1 := ht
  obtain ⟨z, hz, hzy⟩ := interior_subset hy.1
  exact ⟨z, hKS hz, Prod.ext hzy ((htop z hz).trans ht'.symm)⟩
end Geometry
namespace Set
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa X] [Qb ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.rKb
    {s b : Set (X × ℝ)} {D : Set X} (hs : c8 E s b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X)
    (hsub : s ⊆ frontier (D ×ˢ Icc (-1 : ℝ) 1))
    (p : frontier (D ×ˢ Icc (-1 : ℝ) 1)) (hp : (p : X × ℝ) ∈ s \ b)
    (hpD : (p : X × ℝ).1 ∈ interior D) (hptop : (p : X × ℝ).2 = 1) :
    p ∈ interior ((Subtype.val : frontier (D ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹' s) := by
  obtain ⟨_, C, _, _, _, e, he, heb⟩ := hs
  obtain ⟨f, hf, hfv⟩ := he.symm
  have hinj : InjOn f C := by
    intro x hx y hy hxy
    have h : e.symm ⟨x, hx⟩ = e.symm ⟨y, hy⟩ :=
      Subtype.ext ((hfv ⟨x, hx⟩).trans (hxy.trans (hfv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (e.symm.injective h)
  have hmap : MapsTo f C (frontier (D ×ˢ Icc (-1 : ℝ) 1)) := by
    intro x hx
    rw [← hfv ⟨x, hx⟩]
    exact hsub (e.symm ⟨x, hx⟩).property
  let y : C := e ⟨p, hp.1⟩
  have hy : (y : E) ∈ interior C := by
    by_contra hnot
    exact hp.2 ((heb ⟨p, hp.1⟩).mpr ⟨subset_closure y.property, hnot⟩)
  have hfy : f y = (p : X × ℝ) := by
    rw [← hfv y]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨p, hp.1⟩)
  obtain ⟨U, hU, hpU, hUD, b7a⟩ := hf.acYd hdim hinj hmap
    hy (hfy.symm ▸ hpD) (hfy.symm ▸ hptop)
  have hUs : U ×ˢ {(1 : ℝ)} ⊆ s := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := b7a hx
    rw [← hzx, ← hfv ⟨z, hz⟩]
    exact (e.symm ⟨z, hz⟩).property
  apply interior_maximal (preimage_mono hUs) (gTs hU hUD)
  exact ⟨by simpa only [hfy] using hpU, hptop⟩
end Set
end
section
open Set
namespace Set
variable {X : Type*} [Qd X]
theorem rKc {A D : Set X} (hAD : A ⊆ interior D) :
    interior ((Subtype.val : frontier (D ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
      (A ×ˢ {1})) =
      (Subtype.val : frontier (D ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
        (interior A ×ˢ {1}) := by
  apply Subset.antisymm
  · intro p hp
    have hps := interior_subset hp
    change (p : X × ℝ) ∈ A ×ˢ {(1 : ℝ)} at hps
    obtain ⟨v, hvA, hv, hpv⟩ := mem_interior.mp hp
    obtain ⟨O, hO, hOv⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hv
    let f : X → X × ℝ := fun x => (x, 1)
    let T : Set X := f ⁻¹' O ∩ interior D
    have hf : Qg f := continuous_id.prodMk continuous_const
    have hT : IsOpen T := (hO.preimage hf).inter isOpen_interior
    have hTA : T ⊆ A := by
      intro x hx
      let y : frontier (D ×ˢ Icc (-1 : ℝ) 1) :=
        ⟨(x, 1), dgS
          (Subset.rfl : D ⊆ D) ⟨interior_subset hx.2, rfl⟩⟩
      have hyv : y ∈ v := hOv.subset hx.1
      exact (hvA hyv).1
    have hpO : (p : X × ℝ) ∈ O := hOv.symm.subset hpv
    have hfp : f (p : X × ℝ).1 = (p : X × ℝ) := Prod.ext rfl hps.2.symm
    exact ⟨interior_maximal hTA hT ⟨hfp.symm ▸ hpO, hAD hps.1⟩, hps.2⟩
  · exact interior_maximal
      (preimage_mono (prod_mono interior_subset Subset.rfl))
      (gTs isOpen_interior (interior_subset.trans hAD))
theorem kfB {B s : Set X}
    (hB : closure (interior B) = B) (hs : IsClosed s) :
    closure (B \ s) = closure (interior B \ s) := by
  apply Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    intro x hx
    change x ∈ closure (interior B ∩ sᶜ)
    exact hs.isOpen_compl.closure_inter ⟨hB.symm ▸ hx.1, hx.2⟩
  · exact closure_mono (fun _ hx => ⟨interior_subset hx.1, hx.2⟩)
theorem acTY {u v : Set X}
    (hu : interior (closure u) = u) (hv : IsClosed v) :
    closure (uᶜ \ v) = (interior (closure u ∪ v))ᶜ := by
  have hreg : closure (interior uᶜ) = uᶜ := by
    rw [interior_compl, closure_compl, hu]
  rw [kfB hreg hv, interior_compl,
    sdiff_eq, ← compl_union, closure_compl]
theorem abSo {U V D : Set X}
    (hU : interior (closure U) = U)
    (hUD : closure U ⊆ interior D) (hVD : closure V ⊆ interior D) :
    closure ((frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) \
      closure V ×ˢ {1}) =
      frontier (D ×ˢ Icc (-1 : ℝ) 1) \
        interior (closure U ∪ closure V) ×ˢ {1} := by
  let S := frontier (D ×ˢ Icc (-1 : ℝ) 1)
  let a : S → X × ℝ := Subtype.val
  let u : Set S := a ⁻¹' (U ×ˢ {1})
  let v : Set S := a ⁻¹' (closure V ×ˢ {1})
  have rKe : closure u = a ⁻¹' (closure U ×ˢ {1}) :=
    rKf ((subset_closure.trans hUD).trans interior_subset)
  have hu : interior (closure u) = u := by
    rw [rKe, rKc hUD, hU]
  have hv : IsClosed v := (isClosed_closure.prod isClosed_singleton).preimage
    continuous_subtype_val
  have hUnion : closure u ∪ v = a ⁻¹' ((closure U ∪ closure V) ×ˢ {1}) := by
    rw [rKe, union_prod, preimage_union]
  have hcomp := acTY hu hv
  rw [hUnion, rKc (union_subset hUD hVD)] at hcomp
  have z8 : a '' (uᶜ \ v) = (S \ U ×ˢ {1}) \ closure V ×ˢ {1} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p.property, hp.1⟩, hp.2⟩
    · rintro ⟨⟨hxS, hxU⟩, hxV⟩
      exact ⟨⟨x, hxS⟩, ⟨hxU, hxV⟩, rfl⟩
  calc
    closure ((S \ U ×ˢ {1}) \ closure V ×ˢ {1}) = closure (a '' (uᶜ \ v)) :=
      congrArg closure z8.symm
    _ = a '' closure (uᶜ \ v) := isClosed_frontier.isClosedEmbedding_subtypeVal.closure_image_eq _
    _ = S \ interior (closure U ∪ closure V) ×ˢ {1} := by
      rw [hcomp]
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.property, hp⟩
      · rintro ⟨hxS, hx⟩
        exact ⟨⟨x, hxS⟩, hx, rfl⟩
end Set
end
section
open Set
namespace Set
variable {X : Type*} [Qd X]
theorem kon {U D : Set X} (hUD : closure U ⊆ D) :
    (closure U ×ˢ {(1 : ℝ)}) ∪
        (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) =
      frontier (D ×ˢ Icc (-1 : ℝ) 1) := by
  apply Subset.antisymm
    (union_subset (dgS hUD) sdiff_subset)
  intro x hx
  by_cases hxU : x ∈ U ×ˢ {(1 : ℝ)}
  · exact Or.inl ⟨subset_closure hxU.1, hxU.2⟩
  · exact Or.inr ⟨hx, hxU⟩
theorem kom {U D : Set X}
    (hU : IsOpen U) (hUD : closure U ⊆ D) :
    (closure U ×ˢ {(1 : ℝ)}) ∩
        (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) =
      frontier U ×ˢ {1} := by
  have hUS := dgS hUD
  rw [show frontier U = closure U \ U from by rw [frontier, hU.interior_eq]]
  ext x
  constructor
  · rintro ⟨hxU, _, hxnot⟩
    exact ⟨⟨hxU.1, fun hx => hxnot ⟨hx, hxU.2⟩⟩, hxU.2⟩
  · rintro ⟨⟨hxU, hxnot⟩, bTG⟩
    exact ⟨⟨hxU, bTG⟩, hUS ⟨hxU, bTG⟩, fun hx => hxnot hx.1⟩
end Set
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem qQe
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 2 ∧ s ⊆ t)
    (hconn : K.lJ.pZ.Connected)
    (hdegree : ∀ v, (K.lJ.pZ.neighborSet v).ncard ≤ 2)
    (aSm : ∃ v, (K.lJ.pZ.neighborSet v).ncard = 1) :
    c8 ℝ K.space
      (Subtype.val '' {v : K.vertices |
        (K.lJ.pZ.neighborSet v).ncard = 1}) := by
  classical
  let : Finite K.vertices := (K.asy hK).to_subtype
  let G := K.lJ.pZ
  have u6 {v w : K.vertices} (hvw : G.Adj v w) :
      ({(v : E), (w : E)} : Finset E) ∈ K.faces := by
    have h := hvw.2
    change ({v, w} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces at h
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
      using h
  have hinter {v w a b : K.vertices} (hvw : G.Adj v w) (hab : G.Adj a b) :
      segment ℝ (v : E) (w : E) ∩ segment ℝ (a : E) (b : E) ⊆
        convexHull ℝ (({(v : E), (w : E)} : Set E) ∩ {(a : E), (b : E)}) := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      K.inter_subset_convexHull (u6 hvw) (u6 hab)
  have o7 : G.akK ((↑) : K.vertices → E) = K.space := by
    apply Subset.antisymm
    · rintro x ⟨v, w, hvw, hx⟩
      apply K.convexHull_subset_space (u6 hvw)
      simpa only [Finset.coe_pair, convexHull_pair] using hx
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      obtain ⟨t, ht, htc, hst⟩ := hpure s hs
      obtain ⟨v, w, hvw, a2E⟩ := Finset.card_eq_two.mp htc
      subst t
      have hv : v ∈ K.vertices := K.down_closed ht
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
        (Finset.singleton_nonempty v)
      have hw : w ∈ K.vertices := K.down_closed ht
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (Finset.singleton_nonempty w)
      have hadj : G.Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
        refine ⟨fun h => hvw (congrArg Subtype.val h), ?_⟩
        change ({(⟨v, hv⟩ : K.vertices), ⟨w, hw⟩} : Finset K.vertices).map
          (Function.Embedding.subtype _) ∈ K.faces
        simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
          using ht
      refine ⟨⟨v, hv⟩, ⟨w, hw⟩, hadj, ?_⟩
      simpa only [Finset.coe_pair, convexHull_pair] using convexHull_mono hst hxs
  have hball := G.kdC
    ((↑) : K.vertices → E) hconn hdegree aSm Subtype.val_injective
    (fun {_ _ _ _} hvw hab => hinter hvw hab)
  rwa [o7] at hball
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem mEf
    {X Y : Type*} [Qd X] [Qd Y]
    {R S : Set X} {P : Set Y} (H : R ≃ₜ P) (f : X → Y)
    (hH : ∀ x : R, (H x : Y) = f x) (hSR : S ⊆ R)
    (hS : IsOpen ((Subtype.val : R → X) ⁻¹' S)) :
    IsOpen ((Subtype.val : P → Y) ⁻¹' (f '' S)) := by
  have heq : (Subtype.val : P → Y) ⁻¹' (f '' S) =
      H '' ((Subtype.val : R → X) ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, hSR hx⟩, hx, Subtype.ext ((hH _).trans hxy)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hH x).symm⟩
  rw [heq]
  exact H.isOpenMap _ hS
theorem qNn
    {X E F ι : Type*} [Qd X]
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qc X V3} {R : Set X}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (c : E × ℝ → X) (hc : e5 e c (K.space ×ˢ I))
    (hci : InjOn c (K.space ×ˢ I)) (hcR : MapsTo c (K.space ×ˢ I) R)
    (f : X → F)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f R) :
    ∃ D : (((fun x => f (c (x, 0))) '' K.space) ×ˢ I : Set (F × ℝ)) ≃ₜ
        (f ∘ c) '' (K.space ×ˢ I),
      D.f8 ∧
      (∀ x : (fun x => f (c (x, 0))) '' K.space,
        (D ⟨((x : F), 0), ⟨x.property, le_rfl, zero_le_one⟩⟩ : F) = x) ∧
      (∀ (x : K.space) (r : I),
        (D ⟨(f (c ((x : E), 0)), (r : ℝ)),
          ⟨mem_image_of_mem _ x.property, r.property⟩⟩ : F) =
          f (c ((x : E), (r : ℝ)))) ∧
      ∀ J : Set ℝ,
        (fun z => (D z : F)) '' {z | (z : F × ℝ).2 ∈ J} =
          f '' (c '' (K.space ×ˢ (I ∩ J))) := by
  classical
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨KI, hKI, aXA, _⟩, _⟩, _⟩ :=
    aa2 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨KP, hKP, gQ5, _⟩ := K.bwJ KI hK hKI
  rw [aXA] at gQ5
  have hfc : fF (f ∘ c) (K.space ×ˢ I) := by
    have h : e5 e c KP.space := gQ5.symm ▸ hc
    exact gQ5 ▸ h.aQN KP hKP hf
  have qNo : InjOn (f ∘ c) (K.space ×ˢ I) := by
    intro x hx y hy hxy
    exact hci hx hy (hfi (hcR hx) (hcR hy) hxy)
  obtain ⟨C, hC, hCv⟩ := hfc.akI qNo
  let a : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have ha : fF a K.space :=
    ⟨K, hK, rfl, K.wY a⟩
  have hb : fF (fun x => f (c (x, 0))) K.space :=
    hfc.comp ha (fun x hx => ⟨hx, le_rfl, zero_le_one⟩)
  have hbi : InjOn (fun x => f (c (x, 0))) K.space := by
    intro x hx y hy hxy
    exact congrArg Prod.fst (qNo ⟨hx, le_rfl, zero_le_one⟩
      ⟨hy, le_rfl, zero_le_one⟩ hxy)
  obtain ⟨b, _, hbv⟩ := hb.akI hbi
  have hCb (x : K.space) :
      (C ⟨((x : E), 0), ⟨x.property, le_rfl, zero_le_one⟩⟩ : F) = b x :=
    (hCv _).trans (hbv x).symm
  obtain ⟨D, hD, hD0, hDb, hDJ⟩ := hC.qNp K hK rfl b hCb
  refine ⟨D, hD, hD0, ?_, ?_⟩
  · intro x r
    have h := (hDb x r).trans (hCv _)
    simpa only [hbv x, Function.comp_apply] using h
  · intro J
    rw [hDJ]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨c z, ⟨z, ⟨z.property.1, z.property.2, hz⟩, rfl⟩, (hCv z).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨z, ⟨hz.1, hz.2.1⟩⟩, hz.2.2, hCv _⟩
theorem aaqv
    {X E F ι : Type*} [Qd X]
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qc X V3} {R : Set X} {P : Set F}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (c : E × ℝ → X) (hc : e5 e c (K.space ×ˢ I))
    (hci : InjOn c (K.space ×ˢ I)) (hcR : MapsTo c (K.space ×ˢ I) R)
    (f : X → F)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f R) (H : R ≃ₜ P) (hH : ∀ x : R, (H x : F) = f x)
    {δ : ℝ} (hδ : δ ≤ 1)
    (hopen : ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (K.space ×ˢ Ico 0 ε)))) :
    ∃ D : (((fun x => f (c (x, 0))) '' K.space) ×ˢ I : Set (F × ℝ)) ≃ₜ
        (f ∘ c) '' (K.space ×ˢ I),
      D.f8 ∧
      (∀ x : (fun x => f (c (x, 0))) '' K.space,
        (D ⟨((x : F), 0), ⟨x.property, le_rfl, zero_le_one⟩⟩ : F) = x) ∧
      (∀ (x : K.space) (r : I),
        (D ⟨(f (c ((x : E), 0)), (r : ℝ)),
          ⟨mem_image_of_mem _ x.property, r.property⟩⟩ : F) =
          f (c ((x : E), (r : ℝ)))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        IsOpen ((Subtype.val : P → F) ⁻¹'
          ((fun z => (D z : F)) '' {z | (z : F × ℝ).2 < ε})) := by
  obtain ⟨D, hD, hD0, hDx, hDJ⟩ :=
    qNn K hK c hc hci hcR f hf hfi
  refine ⟨D, hD, hD0, hDx, ?_⟩
  intro ε hε hεδ
  have aa9 := hDJ {r : ℝ | r < ε}
  simp only [mem_ofPred_eq] at aa9
  rw [aa9]
  have htime : I ∩ {r : ℝ | r < ε} = Ico 0 ε := by
    ext r
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, h.2.le.trans (hεδ.trans hδ)⟩, h.2⟩
  rw [htime]
  apply mEf H f hH _ (hopen ε hε hεδ)
  rintro _ ⟨z, hz, rfl⟩
  exact hcR ⟨hz.1, hz.2.1, hz.2.2.le.trans (hεδ.trans hδ)⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {E V X ι κ : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qf E]
  [Qa V] [Qb ℝ V] [FiniteDimensional ℝ V]
  [Qd X] [Finite κ]
  {e : ι → Qc X V}
theorem e5.egu
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    (G : K.space → Qc X V)
    (lV : ∀ q i, (e i).symm.trans (G q) ∈ jz V)
    (hpoint : ∀ q : K.space, f q ∈ (G q).source)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ a, (J a).faces.Finite)
    (hJK : ∀ a, (J a).space ⊆ K.space) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      (∀ a, L a ≤ R ∧ (L a).space = (J a).space ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L a).vertices) → s ∈ (L a).faces) ∧
      ∀ p ∈ R.vertices, ∃ q : K.space,
        MapsTo f (R.jZ p).space (G q).source ∧
        (R.jZ p).n9 (G q ∘ f) := by
  classical
  choose N W _ hNK hW hxW hWN hNG aae using fun q : K.space =>
    hf.eBY K hK (G q) (lV q) q (hpoint q)
  let : CompactSpace K.space :=
    isCompact_iff_compactSpace.mp (K.adC hK)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun q _ => mem_iUnion.mpr ⟨q, hxW q⟩)
  obtain ⟨R, L, hR, hRK, hL, ac6⟩ :=
    K.mHy hK J hJ hJK
      (fun q : t => N q) (fun q => hNK q) (fun q : t => W q) (fun q => hW q)
      (by
        intro x
        obtain ⟨q, hqt, hq⟩ := mem_iUnion₂.mp (ht (mem_univ x))
        exact ⟨⟨q, hqt⟩, hq⟩)
      (fun q => hWN q) (fun q : t => G q ∘ f) (fun q => aae q)
  refine ⟨R, L, hR, hRK, hL, ?_⟩
  intro p hp
  obtain ⟨q, _, hsub, n8⟩ := ac6 p hp
  exact ⟨q, fun _ hx => hNG q (hsub hx), n8⟩
end Geometry
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
private theorem qQB
    {E F : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F] {f : E → F} {U : Set E}
    (hf : k7 f U)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hinj : InjOn f U) {x : E} (hx : x ∈ U) : f x ∈ interior (f '' U) := by
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  exact interior_mono (image_mono hKU)
    ((hfK.afb hK).ciM hdim (hinj.mono hKU) hxK)
private noncomputable def cEe : P2 →ᴬ[ℝ] V3 :=
  (ContinuousLinearMap.pi (fun i : Fin 3 =>
    if i = 0 then 0 else if i = 1 then ContinuousLinearMap.fst ℝ ℝ ℝ
      else ContinuousLinearMap.snd ℝ ℝ ℝ)).toContinuousAffineMap
private noncomputable def dXQ : V3 →ᴬ[ℝ] P2 :=
  ((ContinuousLinearMap.proj (1 : Fin 3)).prod
    (ContinuousLinearMap.proj (2 : Fin 3))).toContinuousAffineMap
private theorem aayV (x : P2) :
    dXQ (cEe x) = x := by
  ext <;> simp [dXQ, cEe]
private theorem kdK {x : V3} (hx : x 0 = 0) :
    cEe (dXQ x) = x := by
  ext i
  fin_cases i <;> simp [dXQ, cEe, hx]
theorem _root_.OpenPartialHomeomorph.aayW
    (B : Qc V3 V3)
    (hB : B ∈ jz V3) {S : Set V3}
    (hS : IsClosed S)
    (hdim : Module.finrank ℝ (affineSpan ℝ S).direction = 2)
    (kF : ∀ x ∈ B.source, x ∈ S ↔ B x 0 = 0 ∧ 0 ≤ B x 2)
    {x : V3} (hx : x ∈ B.source) :
    x ∈ intrinsicFrontier ℝ S ↔ B x 0 = 0 ∧ B x 2 = 0 := by
  classical
  by_cases hxS : x ∈ S
  swap
  · have hnot : x ∉ intrinsicFrontier ℝ S := by
      rw [← closure_sdiff_intrinsicInterior, hS.closure_eq]
      exact fun h => hxS h.1
    exact iff_of_false hnot (fun h => hxS ((kF x hx).mpr ⟨h.1, h.2.ge⟩))
  let L := affineSpan ℝ S
  let p : L := ⟨x, subset_affineSpan ℝ S hxS⟩
  let : Nonempty L := ⟨p⟩
  let a := L.f6K p
  let e := AffineIsometryEquiv.vaddConst ℝ p
  have hspan (z : V3) (hz : z ∈ S) : z ∈ range a := by
    rw [AffineSubspace.qQC]
    exact subset_affineSpan ℝ S hz
  have hinter (u : L.direction) :
      a u ∈ intrinsicInterior ℝ S ↔ u ∈ interior (a ⁻¹' S) := by
    rw [mem_intrinsicInterior]
    constructor
    · rintro ⟨v, hv, heq⟩
      have hvu : v = e u := Subtype.ext heq
      rw [hvu] at hv
      change u ∈ interior (e.toHomeomorph ⁻¹' ((Subtype.val : L → V3) ⁻¹' S))
      rw [← e.toHomeomorph.preimage_interior]
      exact hv
    · intro hu
      refine ⟨e u, ?_, rfl⟩
      change u ∈ interior (e.toHomeomorph ⁻¹' ((Subtype.val : L → V3) ⁻¹' S)) at hu
      rwa [← e.toHomeomorph.preimage_interior] at hu
  let i := a.linearIsometry.toLinearMap
  obtain ⟨r₀, hr₀⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr a.linearIsometry.injective)
  let rA : V3 →ᵃ[ℝ] L.direction :=
    r₀.toAffineMap - AffineMap.const ℝ V3 (r₀ (a 0))
  let r : V3 →ᴬ[ℝ] L.direction := ⟨rA, rA.continuous_of_finiteDimensional⟩
  have ha (u : L.direction) : a u = i u + a 0 := by
    simpa only [i, LinearIsometry.coe_toLinearMap, vadd_eq_add, add_zero]
      using a.map_vadd 0 u
  have hra (u : L.direction) : r (a u) = u := by
    change r₀ (a u) - r₀ (a 0) = u
    rw [ha, map_add, add_sub_cancel_right]
    exact LinearMap.congr_fun hr₀ u
  have har (z : V3) (hz : z ∈ S) : a (r z) = z := by
    obtain ⟨u, rfl⟩ := hspan z hz
    rw [hra]
  have bsr : Module.finrank ℝ L.direction = Module.finrank ℝ P2 := by
    simpa [Module.finrank_prod] using hdim
  have aXD := (aTW V3 B).mp hB
  have yI : x ∈ intrinsicInterior ℝ S → 0 < B x 2 := by
    intro hxi
    let U := a ⁻¹' B.source ∩ interior (a ⁻¹' S)
    have hU : IsOpen U := (B.open_source.preimage a.continuous).inter isOpen_interior
    let f : L.direction → P2 := dXQ ∘ B ∘ a
    have hf : k7 f U := by
      apply ((adV dXQ isOpen_univ).comp
        (aXD.1.comp (adV a.toContinuousAffineMap isOpen_univ))).mono hU
      intro u hu
      exact ⟨⟨mem_univ _, hu.1⟩, mem_univ _⟩
    have hinj : InjOn f U := by
      intro u hu v hv huv
      have huS : a u ∈ S := (interior_subset hu.2 : u ∈ a ⁻¹' S)
      have hvS : a v ∈ S := (interior_subset hv.2 : v ∈ a ⁻¹' S)
      apply a.injective
      apply B.injOn hu.1 hv.1
      have heq := congrArg cEe huv
      change cEe (dXQ (B (a u))) =
        cEe (dXQ (B (a v))) at heq
      rwa [kdK ((kF _ hu.1).mp huS).1,
        kdK ((kF _ hv.1).mp hvS).1] at heq
    have hru : r x ∈ U := by
      refine ⟨?_, ?_⟩
      · change a (r x) ∈ B.source
        rwa [har x hxS]
      · exact (hinter _).mp (by rwa [har x hxS])
    have himage : f '' U ⊆ (univ : Set ℝ) ×ˢ Ici (0 : ℝ) := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨mem_univ _, ((kF _ hu.1).mp
        (interior_subset hu.2 : u ∈ a ⁻¹' S)).2⟩
    have hout := interior_mono himage (qQB hf bsr hinj hru)
    rw [interior_prod_eq, interior_univ, interior_Ici] at hout
    have hpos : 0 < B (a (r x)) 2 := hout.2
    rwa [har x hxS] at hpos
  have aEm : 0 < B x 2 → x ∈ intrinsicInterior ℝ S := by
    intro hxpos
    let V := cEe ⁻¹' B.target ∩ {z : P2 | 0 < z.2}
    have hV : IsOpen V := (B.open_target.preimage cEe.continuous).inter
      (isOpen_lt continuous_const continuous_snd)
    let g : P2 → L.direction := r ∘ B.symm ∘ cEe
    have hg : k7 g V := by
      apply ((adV r isOpen_univ).comp
        (aXD.2.comp (adV cEe isOpen_univ))).mono hV
      intro u hu
      exact ⟨⟨mem_univ _, hu.1⟩, mem_univ _⟩
    have hmem (z : P2) (hz : z ∈ V) : B.symm (cEe z) ∈ S := by
      apply (kF _ (B.map_target hz.1)).mpr
      rw [B.right_inv hz.1]
      exact ⟨by simp [cEe], by simpa [cEe] using hz.2.le⟩
    have hinj : InjOn g V := by
      intro u hu v hv huv
      have heq := congrArg a huv
      change a (r (B.symm (cEe u))) = a (r (B.symm (cEe v))) at heq
      rw [har _ (hmem u hu), har _ (hmem v hv)] at heq
      have hh := B.symm.injOn hu.1 hv.1 heq
      have hh' := congrArg dXQ hh
      simpa only [aayV] using hh'
    have hy : dXQ (B x) ∈ V := by
      refine ⟨?_, hxpos⟩
      change cEe (dXQ (B x)) ∈ B.target
      rw [kdK ((kF x hx).mp hxS).1]
      exact B.map_source hx
    have hsub : g '' V ⊆ a ⁻¹' S := by
      rintro _ ⟨z, hz, rfl⟩
      change a (r (B.symm (cEe z))) ∈ S
      rw [har _ (hmem z hz)]
      exact hmem z hz
    have hout := interior_mono hsub (qQB hg bsr.symm hinj hy)
    have hh := (hinter _).mpr hout
    change a (r (B.symm (cEe (dXQ (B x))))) ∈
      intrinsicInterior ℝ S at hh
    rwa [kdK ((kF x hx).mp hxS).1,
      B.left_inv hx, har x hxS] at hh
  rw [← closure_sdiff_intrinsicInterior, hS.closure_eq]
  have jU := (kF x hx).mp hxS
  constructor
  · intro hf
    exact ⟨jU.1, le_antisymm (le_of_not_gt (fun h => hf.2 (aEm h))) jU.2⟩
  · intro hz
    exact ⟨hxS, fun hi => by simpa only [hz.2, lt_self_iff_false] using yI hi⟩
theorem _root_.OpenPartialHomeomorph.aapY
    (B : Qc V3 V3)
    (hB : B ∈ jz V3) (t : Finset V3)
    (ht : AffineIndependent ℝ ((↑) : t → V3)) (ht3 : t.card = 3)
    (kF : ∀ x ∈ B.source,
      x ∈ convexHull ℝ (t : Set V3) ↔ B x 0 = 0 ∧ 0 ≤ B x 2)
    {x : V3} (hx : x ∈ B.source) :
    x ∈ intrinsicFrontier ℝ (convexHull ℝ (t : Set V3)) ↔
      B x 0 = 0 ∧ B x 2 = 0 := by
  apply B.aayW hB
    (t.finite_toSet.isCompact_convexHull ℝ).isClosed _ kF hx
  rw [affineSpan_convexHull, direction_affineSpan]
  have hrange : range ((↑) : t → V3) = (t : Set V3) := by ext y; simp
  have hh := ht.finrank_vectorSpan (n := 2) (by simpa using ht3)
  rwa [hrange] at hh
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY.a2b
local notation "V3" => (Fin 3 → ℝ)
theorem aam6
    {X V I ι : Type*} [Qd X]
    [Fintype V] [Fintype I] [Qf V] [Qf I]
    {e : ι → Qc X V3}
    (R : Set X) (D : V → Set X) (C : I → Set X)
    (hD : ∀ v, j3 e (D v)) (hconn : ∀ v, IsConnected (D v))
    (hDR : ∀ v, D v ⊆ R) (hCR : ∀ i, C i ⊆ R)
    (Y : I → Type*) [∀ i, Qd (Y i)] [∀ i, Nonempty (Y i)]
    (W : ∀ i, (Y i × unitInterval) ≃ₜ C i) (ends : I → Bool → V)
    (bza : ∀ i b y, (W i (y, if b then 1 else 0) : X) ∈ D (ends i b))
    (q : C(R, carrier ends))
    (hqD : ∀ v (x : R), (x : X) ∈ D v → (q x : Ambient V I) = vertex v)
    (hqC : ∀ i (x : R) (hi : (x : X) ∈ C i),
      q x = edgePath ends i (((W i).symm ⟨x, hi⟩).2)) :
    ∃ s : C(carrier ends, R), (q.comp s).Homotopic (ContinuousMap.id (carrier ends)) := by
  obtain ⟨p, y, s, hsv, hsa, hsk⟩ := aam7 R D C hD hconn
    hDR hCR Y W ends bza
  refine ⟨s, aam8 ends (q.comp s) ?_ ?_ ?_⟩
  · intro v x hx
    apply hqD v (s x)
    rw [hsv v x hx]
    exact (p v).property
  · intro i b x hx
    exact hqD (ends i b) (s x) (hsa i b x hx)
  · intro i x hx
    let t := cwg (J := Coordinate V I)
      {Sum.inr (i, false), Sum.inr (i, true)} (Sum.inr (i, true))
      ⟨(x : Ambient V I), hx⟩
    have he : (s x : X) = W i (y i, t) := hsk i x hx
    have hi : (s x : X) ∈ C i := he ▸ (W i (y i, t)).property
    change q (s x) = edgePath ends i t
    rw [hqC i (s x) hi]
    have he' : (⟨s x, hi⟩ : C i) = W i (y i, t) := Subtype.ext he
    rw [he', (W i).symm_apply_apply]
end PoincareMT.aY.a2b
end
section
open Set Module unitInterval
namespace Geometry.SimplicialComplex
theorem aaoH
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 3)
    (J P T : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hT : T.faces.Finite)
    (hcv : Convex ℝ J.space) (hPJ : P.space ⊆ J.space)
    (hcard : ∀ s ∈ P.faces, s.card ≤ 3)
    (aeu : Disjoint P.space T.vertices)
    (alO : ∀ a ∈ T.faces, a.card = 2 →
      (P.space ∩ convexHull ℝ (a : Set E)).Finite)
    {t : Finset E} (ht : t ∈ T.faces) (htc : t.card ≤ 3)
    {Z : Set E} (hZ : IsClosed Z) (cW : frontier J.space ⊆ Z)
    {Ω : Set E} (hΩ : IsOpen Ω)
    (hZΩ : P.space ∩ Z ∩ convexHull ℝ (t : Set E) ⊆ Ω)
    (height : E →ᵃ[ℝ] ℝ)
    (hlocal : ∀ x ∈ P.space ∩ Z ∩ convexHull ℝ (t : Set E),
      ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
        ∃ Q : Finset (AffineSubspace ℝ E),
          (∀ L ∈ Q, finrank ℝ L.direction ≤ 1) ∧
          ∀ y ∈ P.space ∩ convexHull ℝ (t : Set E) ∩ U, ∃ L ∈ Q, y ∈ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P₀ K K₀ : SimplicialComplex ℝ E) (H : aCl J.space P₀.space ε)
      (A G : SimplicialComplex ℝ E) (W : Set E),
      P₀.faces.Finite ∧ P₀.space ⊆ P.space ∧
      P₀.space ∩ convexHull ℝ (t : Set E) ⊆ Ω ∧
      K.faces.Finite ∧ K.space = P.space ∧
      (∀ s ∈ K.faces, s.card ≤ 3) ∧
      K₀ ≤ K ∧ K₀.space = P₀.space ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      K.n9 (H.map 1) ∧
      (∀ τ v, v ∈ K.vertices →
        (height v < 0 → height (H.map τ v) < 0) ∧
        (0 < height v → 0 < height (H.map τ v))) ∧
      A.faces.Finite ∧ A.space = H.map 1 '' P.space ∧
      (∀ a ∈ A.faces, a.card ≤ 3) ∧
      G.faces.Finite ∧ G.space = A.space ∩ convexHull ℝ (t : Set E) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      IsOpen W ∧ Z ⊆ W ∧
      (∀ τ, EqOn (H.map τ) id W) ∧
      (∀ τ, H.map τ '' P.space ∩ W = P.space ∩ W) ∧
      Disjoint A.space T.vertices ∧
      (∀ a ∈ T.faces, a.card ≤ 2 →
        (A.space ∩ convexHull ℝ (a : Set E)).Finite) ∧
      (∀ a ∈ A.faces,
        convexHull ℝ (a : Set E) ⊆ P₀.space ∨
          affineSpan ℝ ((a : Set E) ∪ (t : Set E)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (a : Set E)))
              (convexHull ℝ (t : Set E))) := by
  obtain ⟨P₀, V, Q, hP₀, aGq, hV, hZV, kcd, hQ, hcover, kca⟩ :=
    P.aao3 hP t hZ hΩ hZΩ hlocal
  have iJ (x : P.space) (hx : (x : E) ∈ Z) :
      (Subtype.val ⁻¹' P₀.space : Set P.space) ∈ nhds x := by
    exact Filter.mem_of_superset (hV.mem_nhds (hZV hx))
      (fun y hy => kcd ⟨y, hy, rfl⟩)
  have fq : P.space ∩ frontier J.space ⊆ P₀.space := by
    rintro x ⟨hx, hxJ⟩
    exact kcd ⟨⟨x, hx⟩, hZV (cW hxJ), rfl⟩
  have aao4 (a : Finset E) (ha : a ∈ T.faces) (hac : a.card = 2) :
      (P₀.space ∩ convexHull ℝ (a : Set E)).Finite :=
    (alO a ha hac).subset (inter_subset_inter_left _ aGq)
  obtain ⟨K, K₀, H, A, hK, hKs, hKc, brl, aw5, kL, hHK, hsign,
      hA, hAs, hAc, hpos, hAv, hAe, _, _, W, hW, hZW, nT⟩ :=
    qMv hdim J P P₀ T hJ hP hP₀ hT
      hcv aGq hPJ fq hZ iJ height hcard (aeu.mono_left aGq) aao4 hε
  have aeG := fun a ha => (hpos a ha).imp_right (fun h => h t ht)
  obtain ⟨G, hG, hGs, hGc⟩ :=
    A.aao5 hA hdim hAc
      (T.nonempty_of_mem_faces ht) htc Q hQ hcover aeG
  refine ⟨P₀, K, K₀, H, A, G, W, hP₀, aGq, kca,
    hK, hKs, hKc, brl, aw5, kL, hHK, hsign, hA, hAs, hAc,
    hG, hGs, hGc, hW, hZW, nT, ?_, hAv, hAe, aeG⟩
  intro τ
  ext x
  constructor
  · rintro ⟨⟨y, hy, hyx⟩, hxW⟩
    have hyx' : y = x := (H.map τ).injective (hyx.trans (nT τ hxW).symm)
    exact ⟨hyx' ▸ hy, hxW⟩
  · rintro ⟨hx, hxW⟩
    exact ⟨⟨x, hx, nT τ hxW⟩, hxW⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qf E]
theorem ftf (J : SimplicialComplex ℝ E)
    {v w a b : J.vertices}
    (hvw : J.lJ.pZ.Adj v w)
    (hab : J.lJ.pZ.Adj a b) :
    segment ℝ (v : E) (w : E) ∩ segment ℝ (a : E) (b : E) ⊆
      convexHull ℝ (({(v : E), (w : E)} : Set E) ∩ {(a : E), (b : E)}) := by
  have u6 {x y : J.vertices} (h : J.lJ.pZ.Adj x y) :
      ({(x : E), (y : E)} : Finset E) ∈ J.faces := by
    have hxy := h.2
    change ({x, y} : Finset J.vertices).map (Function.Embedding.subtype _) ∈ J.faces at hxy
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
      using hxy
  simpa only [Finset.coe_pair, convexHull_pair] using
    J.inter_subset_convexHull (u6 hvw) (u6 hab)
theorem fsP (J : SimplicialComplex ℝ E)
    (hdim : ∀ s ∈ J.faces, s.card ≤ 2)
    (hne : ∀ v : J.vertices, (J.lJ.pZ.neighborSet v).Nonempty) :
    J.lJ.pZ.akK ((↑) : J.vertices → E) = J.space := by
  classical
  let G := J.lJ.pZ
  have u6 {v w : J.vertices} (h : G.Adj v w) :
      ({(v : E), (w : E)} : Finset E) ∈ J.faces := by
    have h' := h.2
    change ({v, w} : Finset J.vertices).map (Function.Embedding.subtype _) ∈ J.faces at h'
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
      using h'
  have agu (v : J.vertices) : (v : E) ∈ G.akK ((↑) : J.vertices → E) := by
    obtain ⟨w, hw⟩ := hne v
    exact ⟨v, w, hw, left_mem_segment ℝ _ _⟩
  apply Subset.antisymm
  · rintro x ⟨v, w, hvw, hx⟩
    apply J.convexHull_subset_space (u6 hvw)
    simpa only [Finset.coe_pair, convexHull_pair] using hx
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    have hpos := Finset.card_pos.mpr (J.nonempty_of_mem_faces hs)
    have hcard := hdim s hs
    by_cases hone : s.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
      have hxv : x = v := by simpa only [Finset.coe_singleton, convexHull_singleton,
        mem_singleton_iff] using hxs
      subst x
      exact agu ⟨v, hs⟩
    · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
      have hv : v ∈ J.vertices := J.ala hs (Finset.mem_insert_self _ _)
      have hw : w ∈ J.vertices := J.ala hs
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hadj : G.Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
        refine ⟨fun h => hvw (congrArg Subtype.val h), ?_⟩
        change ({(⟨v, hv⟩ : J.vertices), ⟨w, hw⟩} : Finset J.vertices).map
          (Function.Embedding.subtype _) ∈ J.faces
        simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
          using hs
      exact ⟨⟨v, hv⟩, ⟨w, hw⟩, hadj, by
        simpa only [Finset.coe_pair, convexHull_pair] using hxs⟩
end Geometry.SimplicialComplex
end
section
open Set Filter Geometry
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem aaMF
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ K.vertices) (A : E →ᵃ[ℝ] ℝ) (hpA : A p = 0)
    (hcount : ((K.link p).space ∩ {x | A x = 0}).ncard = 2) :
    ∃ u v : E, u ≠ p ∧ v ≠ p ∧
      segment ℝ p u ∩ segment ℝ p v ⊆ {p} ∧
      ∀ᶠ x in 𝓝 p, x ∈ K.space ∩ {y | A y = 0} ↔
        x ∈ segment ℝ p u ∪ segment ℝ p v := by
  let e : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have hep : e p = 0 := by change -p + p = 0; exact neg_add_cancel p
  have ju (x : E) : A.linear (e x) = A x := by
    change A.linear (-p + x) = A x
    have h : A.linear (-p + x) = A x - A p := by
      simpa only [vsub_eq_sub, sub_eq_add_neg, add_comm] using A.linearMap_vsub x p
    simpa only [hpA, sub_zero] using h
  let hf := K.wY e.toContinuousAffineMap
  let R := hf.afc e.injective.injOn
  have hR : R.faces.Finite := hf.apx e.injective.injOn hK
  have hRs : R.space = e '' K.space := hf.akX e.injective.injOn
  have aFu : (0 : E) ∈ R.vertices := by
    rw [hf.aTS e.injective.injOn]
    exact ⟨p, hp, hep⟩
  have mHe : (R.link 0).space = e '' (K.link p).space := by
    have h := hf.blI e.injective.injOn hp
    change (R.link (e p)).space = e '' (K.link p).space at h
    simpa only [hep] using h
  have adi : (R.link 0).space ∩ {x | A.linear x = 0} =
      e '' ((K.link p).space ∩ {x | A x = 0}) := by
    rw [mHe]
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzA⟩
      exact ⟨z, ⟨hz, (ju z).symm.trans hzA⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzA⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (ju z).trans hzA⟩
  have fCV : ((R.link 0).space ∩ {x | A.linear x = 0}).ncard = 2 := by
    rw [adi, Set.ncard_image_of_injective _ e.injective]
    exact hcount
  obtain ⟨u, v, hu, hv, hinter, hlocal⟩ :=
    R.aaL8 hR aFu A.linear fCV
  have acW (w : E) : e '' segment ℝ p (e.symm w) = segment ℝ 0 w := by
    have h := image_segment ℝ e.toAffineEquiv.toAffineMap p (e.symm w)
    change e '' segment ℝ p (e.symm w) = segment ℝ (e p) (e (e.symm w)) at h
    simpa only [hep, e.apply_symm_apply] using h
  have hmem (S : Set E) (x : E) : e x ∈ e '' S ↔ x ∈ S := e.injective.mem_set_image
  refine ⟨e.symm u, e.symm v, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hu ((e.apply_symm_apply u).symm.trans ((congrArg e h).trans hep))
  · intro h
    exact hv ((e.apply_symm_apply v).symm.trans ((congrArg e h).trans hep))
  · intro x hx
    have hu' : e x ∈ segment ℝ 0 u := (acW u).subset (mem_image_of_mem e hx.1)
    have hv' : e x ∈ segment ℝ 0 v := (acW v).subset (mem_image_of_mem e hx.2)
    exact e.injective ((hinter ⟨hu', hv'⟩).trans hep.symm)
  · have hc : Tendsto e (𝓝 p) (𝓝 0) := by
      simpa only [hep] using e.continuous.tendsto p
    filter_upwards [hc.eventually hlocal] with x hx
    rw [hRs, ← acW u, ← acW v, mem_union, hmem, hmem,
      mem_inter_iff, hmem, mem_ofPred_eq, ju] at hx
    exact hx
theorem aaMG
    (K G : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hG : G.faces.Finite)
    {p : E} (hpK : p ∈ K.vertices) (hpG : p ∈ G.vertices)
    (hbound : ∀ a ∈ G.faces, a.card ≤ 2) (A : E →ᵃ[ℝ] ℝ) (hpA : A p = 0)
    (hcount : ((K.link p).space ∩ {x | A x = 0}).ncard = 2)
    (hlocal : ∀ᶠ x in 𝓝 p, x ∈ G.space ↔ x ∈ K.space ∩ {y | A y = 0}) :
    (G.lJ.pZ.neighborSet ⟨p, hpG⟩).ncard = 2 := by
  obtain ⟨u, v, hu, hv, hinter, adi⟩ :=
    K.aaMF hK hpK A hpA hcount
  apply G.f7q hG hbound hpG hu hv hinter
  filter_upwards [hlocal, adi] with x hx hs
  exact hx.trans hs
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
theorem qUV
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qf E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p u : E} (hp : p ∈ K.vertices) (hu : u ≠ p)
    (hlocal : ∀ᶠ x in 𝓝 p, x ∈ K.space ↔ x ∈ segment ℝ p u) :
    (K.lJ.pZ.neighborSet ⟨p, hp⟩).ncard = 1 := by
  let A : E →ᴬ[ℝ] E := ContinuousAffineMap.id ℝ E - ContinuousAffineMap.const ℝ E p
  have hAi : Function.Injective A := by
    intro x y h
    change x - p = y - p at h
    simpa only [sub_add_cancel] using congrArg (fun z => z + p) h
  have hf : K.n9 A := K.wY A
  let R := hf.afc hAi.injOn
  have hR : R.faces.Finite := hf.apx hAi.injOn hK
  have hAp : A p = 0 := by simp [A]
  have hzero : (0 : E) ∈ R.vertices := by
    change {0} ∈ R.faces
    have h := (hf.aNm hAi.injOn (K.subset_space hp)).mpr hp
    simpa only [Finset.image_singleton, hAp] using h
  have hRs : R.space = (fun x => x - p) '' K.space := hf.akX hAi.injOn
  have hmem (T : Set E) (x : E) : x ∈ (fun t => t - p) '' T ↔ x + p ∈ T := by
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa only [sub_add_cancel] using ht
    · intro hx
      exact ⟨x + p, hx, add_sub_cancel_right x p⟩
  have acW : (fun x => x - p) '' segment ℝ p u = segment ℝ 0 (u - p) := by
    have h := image_segment ℝ A.toAffineMap p u
    change (fun x => x - p) '' segment ℝ p u = segment ℝ (p - p) (u - p) at h
    simpa only [sub_self] using h
  have hc : Tendsto (fun x : E => x + p) (𝓝 0) (𝓝 p) := by
    have hc' : Qg (fun x : E => x + p) := continuous_id.add continuous_const
    simpa only [zero_add] using hc'.tendsto (0 : E)
  have egs : ∀ᶠ x in 𝓝 (0 : E), x ∈ R.space ↔ x ∈ segment ℝ 0 (u - p) := by
    filter_upwards [hc.eventually hlocal] with x hx
    rw [hRs, ← acW, hmem, hmem]
    exact hx
  have hcount := R.aaMe hR hzero
    (sub_ne_zero.mpr hu) egs
  rw [R.cpl] at hcount
  have ace := hf.bYK hAi.injOn hp
  simp only [Finset.image_singleton] at ace
  rw [hAp] at ace
  rw [K.cpl]
  exact ace.symm.trans hcount
theorem aaMf
    {E : Type*} [Qa E] [Qb ℝ E] [Qf E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ K.vertices) (hcount : (K.aaQ {p}).vertices.ncard = 1) :
    ∃ u : E, u ≠ p ∧ ∀ᶠ x in 𝓝 p, x ∈ K.space ↔ x ∈ segment ℝ p u := by
  obtain ⟨u, hset⟩ := ncard_eq_one.mp hcount
  have hu : u ∈ (K.aaQ {p}).vertices := hset.symm ▸ mem_singleton u
  have hpu : p ≠ u := by simpa using hu.2.1
  have huf : ({p, u} : Finset E) ∈ K.faces := by
    simpa only [Finset.union_singleton, Finset.pair_comm] using hu.2.2
  have huK : segment ℝ p u ⊆ K.space := by
    simpa only [Finset.coe_pair, convexHull_pair] using K.convexHull_subset_space huf
  refine ⟨u, hpu.symm, ?_⟩
  obtain ⟨r, hr, ab8⟩ := K.b3e hK hp
  filter_upwards [Metric.ball_mem_nhds p hr] with x apn
  refine ⟨?_, fun hx => huK hx⟩
  intro hx
  obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp (ab8 ⟨hx, apn⟩)
  have hsub : (a : Set E) ⊆ {p, u} := by
    intro w hw
    by_cases hwp : w = p
    · exact Or.inl hwp
    · have cEo : ({p, w} : Finset E) ∈ K.faces :=
        K.down_closed ha.2 (by simp only [Finset.insert_subset_iff, Finset.mem_insert,
          true_or, Finset.singleton_subset_iff]; exact ⟨trivial, Or.inr hw⟩)
          (Finset.insert_nonempty _ _)
      have iNY : w ∈ (K.aaQ {p}).vertices :=
        ⟨K.down_closed ha.1 (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty _),
          by simpa using (Ne.symm hwp),
          by simpa only [Finset.union_singleton, Finset.pair_comm] using cEo⟩
      exact Or.inr (hset.subset iNY)
  simpa only [convexHull_pair] using convexHull_mono hsub hxa
end Geometry.SimplicialComplex
namespace Set
open Geometry
theorem c8.gSE
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {d rim : Set E} (hd : c8 ℝ d rim) {p : E} (hp : p ∈ rim) :
    ∃ u : E, u ≠ p ∧ ∀ᶠ x in 𝓝 p, x ∈ d ↔ x ∈ segment ℝ p u := by
  classical
  obtain ⟨lW, C, hC, hcv, hne, e, he, fq⟩ := hd
  obtain ⟨f, ⟨K, hK, hKs, hfK⟩, hef⟩ := he.symm
  let z : ℝ := e ⟨p, lW hp⟩
  have hzC : z ∈ C := (e ⟨p, lW hp⟩).property
  have avH : z ∈ frontier C := (fq ⟨p, lW hp⟩).mp hp
  have hCI : C = Icc (sInf C) (sSup C) :=
    eq_Icc_of_connected_compact (hcv.isConnected (hne.mono interior_subset)) hC
  have hlt : sInf C < sSup C := by
    rw [hCI, interior_Icc] at hne
    exact nonempty_Ioo.mp hne
  have cW : frontier C = {sInf C, sSup C} :=
    (congrArg frontier hCI).trans (frontier_Icc hlt.le)
  have ahG : ∃ u : ℝ, u ≠ z ∧ C = segment ℝ z u := by
    rw [cW] at avH
    rcases avH with hz | hz
    · exact ⟨sSup C, hz ▸ hlt.ne', by rw [hz, segment_eq_Icc hlt.le]; exact hCI⟩
    · exact ⟨sInf C, hz ▸ hlt.ne,
        by rw [hz, segment_symm, segment_eq_Icc hlt.le]; exact hCI⟩
  have hfz : f z = p := by rw [← hef, e.symm_apply_apply]
  have hfi : InjOn f C := by
    intro x hx y hy hxy
    rw [← hef ⟨x, hx⟩, ← hef ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext hxy))
  have hfs : f '' C = d := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e.symm ⟨x, hx⟩).property
    · intro x hx
      exact ⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).property, by rw [← hef, e.symm_apply_apply]⟩
  obtain ⟨R, hR, hRK, hzR⟩ := K.e1E hK {z}
    (by simpa only [Finset.coe_singleton, singleton_subset_iff, hKs] using hzC)
  have hRs : R.space = C := hRK.aaN.trans hKs
  have hzv : z ∈ R.vertices := hzR (by simp)
  have hfR : R.n9 f := hRK.a50 hfK
  have dtK : InjOn f R.space := hRs ▸ hfi
  let M := hfR.afc dtK
  have hM : M.faces.Finite := hfR.apx dtK hR
  have hMs : M.space = d := by rw [hfR.akX dtK, hRs, hfs]
  have hpM : p ∈ M.vertices := by
    change {p} ∈ M.faces
    have hh := (hfR.aNm dtK (R.subset_space hzv)).mpr hzv
    simpa only [Finset.image_singleton, hfz] using hh
  have fCV : (R.aaQ {z}).vertices.ncard = 1 := by
    obtain ⟨u, hu, hCu⟩ := ahG
    have hh := R.qUV hR hzv hu
      (Filter.Eventually.of_forall (fun x => by rw [hRs, hCu]))
    rwa [R.cpl] at hh
  have iPo : (M.aaQ {p}).vertices.ncard = 1 := by
    have hh := hfR.bYK dtK hzv
    simpa only [Finset.image_singleton, hfz] using hh.trans fCV
  obtain ⟨u, hu, hlocal⟩ := M.aaMf hM hpM iPo
  exact ⟨u, hu, by simpa only [hMs] using hlocal⟩
end Set
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qf E]
theorem aayU
    (G : SimplicialComplex ℝ E) (hG : G.faces.Finite)
    (hbound : ∀ a ∈ G.faces, a.card ≤ 2) {p : E} (hp : p ∈ G.space)
    (hdegree : ∀ hpv : p ∈ G.vertices,
      (G.lJ.pZ.neighborSet ⟨p, hpv⟩).ncard = 2) :
    ∃ u v : E, u ≠ p ∧ v ≠ p ∧
      segment ℝ p u ∩ segment ℝ p v ⊆ {p} ∧
      ∀ᶠ x in 𝓝 p, x ∈ G.space ↔ x ∈ segment ℝ p u ∪ segment ℝ p v := by
  by_cases hpv : p ∈ G.vertices
  · apply G.qUZ hG hbound hpv
    exact (G.cpl ⟨p, hpv⟩).symm.trans (hdegree hpv)
  obtain ⟨s, hs, hps⟩ := G.aYl hG hp
  have hs2 : s.card = 2 := by
    have hpos := Finset.card_pos.mpr (G.nonempty_of_mem_faces hs)
    have hle := hbound s hs
    have hnot : s.card ≠ 1 := by
      intro hc
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      have c4G : p = v := by
        simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff]
          using intrinsicInterior_subset hps
      exact hpv (c4G ▸ hs)
    omega
  have hmax : ∀ t ∈ G.faces, s ⊆ t → t = s := by
    intro t ht hst
    exact (Finset.eq_of_subset_of_card_le hst (by simpa only [hs2] using hbound t ht)).symm
  obtain ⟨U, hU, hpU, hlocal⟩ :=
    G.qU0 hG hs hmax hps
  have acP : ∀ᶠ x in 𝓝 p, x ∈ G.space ↔ x ∈ convexHull ℝ (s : Set E) := by
    filter_upwards [hU.mem_nhds hpU,
      Set.fsL hps] with x hxU hx
    have hmem : x ∈ G.space ↔ x ∈ (affineSpan ℝ (s : Set E) : Set E) := by
      constructor
      · intro hxG
        exact (hlocal.subset ⟨hxG, hxU⟩).1
      · intro cEa
        exact (hlocal.symm.subset ⟨cEa, hxU⟩).1
    rw [affineSpan_convexHull] at hx
    exact hmem.trans hx.symm
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs2
  have hu : u ≠ p := by
    intro heq
    apply hpv
    subst u
    exact G.down_closed hs (by simp) (Finset.singleton_nonempty p)
  have hv : v ≠ p := by
    intro heq
    apply hpv
    subst v
    exact G.down_closed hs (by simp) (Finset.singleton_nonempty p)
  have b7h : p ∈ segment ℝ u v := by
    simpa only [Finset.coe_pair, convexHull_pair] using intrinsicInterior_subset hps
  have hbt : Wbtw ℝ u p v := mem_segment_iff_wbtw.mp b7h
  have hsplit : segment ℝ p u ∪ segment ℝ p v = segment ℝ u v := by
    rw [segment_symm ℝ p u, hbt.iMu]
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · rw [segment_symm ℝ p u, hbt.mK2]
  · simpa only [hsplit, Finset.coe_pair, convexHull_pair] using acP
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem dtL
    {E X : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qf E] [Qd X]
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    {R : Set X} (hFR : frontier R ⊆ R) (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (fq : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qc X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    (∀ s ∈ A.faces, ∃ t ∈ A.faces, s ⊆ t ∧ t.card = 3) ∧
      (∀ s ∈ A.faces, s.card = 2 → (A.aaQ s).vertices.ncard = 2) ∧
      ∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space := by
  obtain ⟨HB, hHB, _⟩ := mNs
    (SimplicialComplex.zV hAK) hFR H g hg fq
  have hA : A.faces.Finite := hK.subset hAK
  have apm := qQx K A hA hAK g HB hHB ac6
  refine ⟨?_, ?_, ?_⟩
  · simpa using A.gRE hA apm
  · intro s hs hscard
    apply A.gRF hA apm s hs
    simpa using hscard
  · intro p hp
    apply A.iQg hA apm {p} hp
    simp
end PoincareMT.aY
end
