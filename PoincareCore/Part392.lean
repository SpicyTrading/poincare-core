/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import PoincareCore.Part390
import PoincareCore.Part391
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => ContDiffOn
local notation:max "Qf" => IsManifold
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => IsCompact
local notation:max "Qi" => ConnectedSpace
local notation:max "Qj" => TendstoUniformlyOn
local notation:max "Qk" => OpenPartialHomeomorph
local notation:max "Ql" => NormedAddCommGroup
local notation:max "Qm" => ContinuousOn
local notation:max "Qn" => MeasurableSpace
local notation:max "Qo" => ContDiff
local notation:max "Qp" => Continuous
local notation:max "Qq" => BorelSpace
local notation:max "Qr" => AbsolutelyContinuousOnInterval
local notation:max "Qs" => PartialDiffeomorph
local notation:max "Qt" => HasFDerivAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff SchwartzMap
namespace PoincareMT
open Proofs.lT
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
private theorem lbt {X : Type*} [Qb X]
    [T2Space X] [Qn X] [Qq X] {mu : Measure X}
    [IsFiniteMeasureOnCompacts mu] {K : Set X} (hK : Qh K)
    {f : X → ℝ} (hf : Qp f) : MemLp f 2 (mu.restrict K) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    ((hf.pow 2).continuousOn.integrableOn_compact hK)
theorem oyZ {epsilon R H : ℝ}
    (hepsilon : 0 < epsilon) (hRH : R ≤ H)
    (u : aW → ℝ) (V : Fin 2 → aW → ℝ) (b : ℝ → ℝ)
    (hu : MemLp u 2 (volume.restrict (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})))
    (hV : ∀ i, MemLp (V i) 2
      (volume.restrict (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})))
    (hb : MemLp b 2 (volume.restrict (Icc (-H) H)))
    (f : ℕ → aW → ℝ) (hf : ∀ j, Qo ℝ 1 (f j))
    (hval : Tendsto (fun j => eLpNorm (f j - u) 2
      (volume.restrict (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}))) atTop (𝓝 0))
    (hcol : ∀ i : Fin 2, Tendsto (fun j => eLpNorm
      (fun z => fderiv ℝ (f j) z (basis i) - V i z) 2
        (volume.restrict (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}))) atTop (𝓝 0))
    (htrace : Tendsto (fun j => eLpNorm (fun s => f j (s • basis 0) - b s)
      2 (volume.restrict (Icc (-H) H))) atTop (𝓝 0)) :
    ∀ᵐ r ∂volume.restrict (Icc epsilon R),
      MemLp (fun theta => u (r • lO theta))
        2 (volume.restrict (Icc (0 : ℝ) Real.pi)) ∧
      (∀ (test : 𝓢(aW, ℝ)) (i : Fin 2),
        (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
          V i z * test z + u z * fderiv ℝ test z (basis i)) =
          r * (∫ theta in (0 : ℝ)..Real.pi,
            u (r • lO theta) * test (r • lO theta) * lO theta i) -
          (basis 1) i * ∫ s in (-r)..r, b s * test (s • basis 0)) ∧
      MemLp (fun theta => -r * Real.sin theta * V 0 (r • lO theta) +
        r * Real.cos theta * V 1 (r • lO theta))
          2 (volume.restrict (Icc (0 : ℝ) Real.pi)) ∧
      ∃ v : ℝ → ℝ, Qr v 0 Real.pi ∧
        (v =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)]
          fun theta => u (r • lO theta)) ∧
        v 0 = b r ∧ v Real.pi = b (-r) ∧
        ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
          v t - v s = ∫ theta in s..t,
            -r * Real.sin theta * V 0 (r • lO theta) +
              r * Real.cos theta * V 1 (r • lO theta) := by
  let K := closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}
  let mu := volume.restrict K
  let nu := volume.restrict (Icc (-H) H)
  have hK : Qh K := (isCompact_closedBall (0 : aW) H).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have hfm (j : ℕ) : MemLp (f j) 2 mu := lbt hK (hf j).continuous
  have hDm (j : ℕ) (i : Fin 2) : MemLp (fun z => fderiv ℝ (f j) z (basis i)) 2 mu :=
    lbt hK
      (((hf j).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hBm (j : ℕ) : MemLp (fun s => f j (s • basis 0)) 2 nu :=
    lbt isCompact_Icc
      ((hf j).continuous.comp (continuous_id.smul continuous_const))
  let A := fun j => (hfm j).toLp (f j)
  let W := fun j i => (hDm j i).toLp (fun z => fderiv ℝ (f j) z (basis i))
  let B := fun j => (hBm j).toLp (fun s => f j (s • basis 0))
  let U := hu.toLp u
  let D := fun i => (hV i).toLp (V i)
  let beta := hb.toLp b
  have hAU : Tendsto A atTop (𝓝 U) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hfm u hu).mpr hval
  have hWD (i : Fin 2) : Tendsto (fun j => W j i) atTop (𝓝 (D i)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun j z => fderiv ℝ (f j) z (basis i)) (fun j => hDm j i) (V i) (hV i)).mpr (hcol i)
  have hBb : Tendsto B atTop (𝓝 beta) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun j s => f j (s • basis 0)) hBm b hb).mpr htrace
  have alh := avb.opC hepsilon hRH f hf A W U D B beta
    (fun j => (hfm j).coeFn_toLp) (fun j i => (hDm j i).coeFn_toLp)
    (fun j => (hBm j).coeFn_toLp) hAU hWD hBb
  have hac := avb.opD hepsilon hRH f hf A W U D B beta
    (fun j => (hfm j).coeFn_toLp) (fun j i => (hDm j i).coeFn_toLp)
    (fun j => (hBm j).coeFn_toLp) hAU hWD hBb
  have uz8 := jvB hepsilon hRH hu.coeFn_toLp
  have oCO (i : Fin 2) := jvB hepsilon hRH (hV i).coeFn_toLp
  have hmem : ∀ᵐ r ∂volume.restrict (Icc epsilon R), r ∈ Icc (-H) H ∧ -r ∈ Icc (-H) H := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hr0 := hepsilon.trans_le hr.1
    have hrH := hr.2.trans hRH
    exact ⟨⟨by linarith, hrH⟩, by constructor <;> linarith⟩
  have hbpos := h7O (MeasurePreserving.id volume)
    measurableSet_Icc (hmem.mono fun _ h => h.1) hb.coeFn_toLp
  have bl4 := h7O (Measure.measurePreserving_neg volume)
    measurableSet_Icc (hmem.mono fun _ h => h.2) hb.coeFn_toLp
  filter_upwards [alh, hac, uz8, oCO 0, oCO 1, hbpos, bl4,
    ae_restrict_mem measurableSet_Icc] with r hgr har lbu hd0 hd1 uz9 uAa hr
  have hr0 : 0 < r := hepsilon.trans_le hr.1
  have hrH : r ≤ H := hr.2.trans hRH
  have gts : closedBall (0 : aW) r ∩ {z | 0 ≤ z 1} ⊆ K :=
    inter_subset_inter (closedBall_subset_closedBall hrH) Subset.rfl
  have cyy : (fun theta => -r * Real.sin theta * D 0 (r • lO theta) +
      r * Real.cos theta * D 1 (r • lO theta))
      =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)] fun theta =>
        -r * Real.sin theta * V 0 (r • lO theta) +
          r * Real.cos theta * V 1 (r • lO theta) := by
    filter_upwards [hd0, hd1] with theta h0 h1
    rw [h0, h1]
  refine ⟨hgr.1.ae_eq lbu, ?_, har.1.ae_eq cyy, ?_⟩
  · intro test i
    have hl : (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        D i z * test z + U z * fderiv ℝ test z (basis i)) =
        ∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
          V i z * test z + u z * fderiv ℝ test z (basis i) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset gts hu.coeFn_toLp,
        ae_restrict_of_ae_restrict_of_subset gts (hV i).coeFn_toLp] with z hz hzi
      rw [hz, hzi]
    have hs : (∫ theta in (0 : ℝ)..Real.pi,
        U (r • lO theta) * test (r • lO theta) * lO theta i) =
        ∫ theta in (0 : ℝ)..Real.pi,
          u (r • lO theta) * test (r • lO theta) * lO theta i := by
      apply intervalIntegral.integral_congr_ae_restrict
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (uIoc_subset_uIcc.trans (uIcc_subset_Icc
          ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩)) lbu] with theta lX
      rw [lX]
    have dmK : (∫ s in (-r)..r, beta s * test (s • basis 0)) =
        ∫ s in (-r)..r, b s * test (s • basis 0) := by
      apply intervalIntegral.integral_congr_ae_restrict
      have hsub : uIoc (-r) r ⊆ Icc (-H) H :=
        uIoc_subset_uIcc.trans (uIcc_subset_Icc
          ⟨by linarith, by linarith⟩ ⟨by linarith, hrH⟩)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hb.coeFn_toLp] with s hs
      rw [hs]
    simpa only [hl, hs, dmK] using hgr.2 test i
  · obtain ⟨v, hv, hvU, hv0, k9E, hinc⟩ := har.2
    refine ⟨v, hv, hvU.trans lbu, hv0.trans uz9, k9E.trans uAa, ?_⟩
    intro s hs t ht
    rw [hinc s hs t ht]
    apply intervalIntegral.integral_congr_ae_restrict
    exact ae_restrict_of_ae_restrict_of_subset
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) cyy
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric Complex MeasureTheory
open scoped Topology ContDiff BigOperators
namespace PoincareMT.M64
open ak2 atB
set_option maxHeartbeats 1600000 in
theorem uwt {n : ℕ} {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (g : Bool → ℝ → RiemannianMetric n (Qa ℝ (Fin n)))
    (D : ∀ u x, aO (g u x)) (H : Bool → ℝ → ℂ → Qa ℝ (Fin n))
    (V : Bool → ℝ → ℂ → Qa ℝ (Fin n) × Qa ℝ (Fin n))
    (R e C : Bool → ℝ → ℝ) (B : Bool → ℝ → ℝ) (L : Bool → ℝ → ℝ → ℝ)
    (he : ∀ u x, 0 < e u x) (heR : ∀ u x, 2 * e u x < R u x)
    (hR1 : ∀ u x, R u x < 1) (hC : ∀ u x, 0 ≤ C u x)
    (hH : ∀ u x, Qe ℝ 1 (H u x)
      (closedBall (0 : ℂ) (R u x) ∩ {z | 0 ≤ z.im}))
    (hV : ∀ u x, Qm (V u x)
      (closedBall (0 : ℂ) (R u x) ∩ {z | 0 ≤ z.im}))
    (hVi : ∀ u x, Qe ℝ 1 (V u x)
      (ball (0 : ℂ) (R u x) ∩ {z | 0 < z.im}))
    (hDV : ∀ u x, MemLp (fun z => fderiv ℝ (V u x) z 1)
      2 (volume.restrict (ball (0 : ℂ) (R u x) ∩ {z | 0 < z.im})))
    (aru : ∀ u x, ∀ z ∈ closedBall (0 : ℂ) (R u x) ∩ {z | 0 ≤ z.im},
      ∀ w ∈ closedBall (0 : ℂ) (R u x) ∩ {z | 0 ≤ z.im},
        ‖V u x z - V u x w‖ ≤ C u x * Real.sqrt ‖z - w‖)
    (lU : ∀ u x, ∀ z ∈ ball (0 : ℂ) (R u x) ∩ {z | 0 < z.im},
      (g u x).inner (H u x z)
        (awK (D u x) (H u x) (fun w => (V u x w).1) z 1)
        (V u x z).2 = L u z.im (x + r * z.re))
    (fq : ∀ u x, ∀ t ∈ Icc (-(e u x)) (e u x),
      ContDiffAt ℝ 1 (fun s : ℝ => (V u x (s : ℂ)).1) t ∧
      (g u x).inner (H u x (t : ℂ))
        (deriv (fun s : ℝ => (V u x (s : ℂ)).1) t +
          ajw (D u x) (H u x (t : ℂ))
            (fderivWithin ℝ (H u x)
              (closedBall (0 : ℂ) (R u x) ∩ {z | 0 ≤ z.im}) (t : ℂ) 1)
              (V u x (t : ℂ)).1) (V u x (t : ℂ)).2 = B u (x + r * t)) :
    (∀ u, IntervalIntegrable (B u) volume 0 p) ∧
      ∃ h : ℕ → ℝ, (∀ k, h k ∈ Ioo (0 : ℝ) (1 / 2)) ∧ Tendsto h atTop (𝓝 0) ∧
        (∀ u k, IntervalIntegrable (L u (h k)) volume 0 p) ∧
        ∀ u, Tendsto (fun k => ∫ theta in (0 : ℝ)..p, L u (h k) theta) atTop
          (𝓝 (∫ theta in (0 : ℝ)..p, B u theta)) := by
  classical
  let width := fun x => min (e false x) (e true x)
  have oT (x : ℝ) : 0 < width x := lt_min (he false x) (he true x)
  have oBm (u : Bool) (x : ℝ) : width x ≤ e u x := by
    cases u
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨N, hN, tag, cx6⟩ := uvI hp hr width oT
  let v := fun k : ℕ => p * (k : ℝ) / N
  let a := fun i : Fin N => (v i - tag i) / r
  let b := fun i : Fin N => (v (i.val + 1) - tag i) / r
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hv0 : v 0 = 0 := by simp only [v, Nat.cast_zero, mul_zero, zero_div]
  have hvN : v N = p := by simp only [v, mul_div_cancel_right₀ _ hNR.ne']
  have hvmono (k : ℕ) : v k ≤ v (k + 1) := by
    dsimp only [v]
    apply div_le_div_of_nonneg_right _ hNR.le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ k) hp.le
  have hab (i : Fin N) : a i ≤ b i :=
    div_le_div_of_nonneg_right (sub_le_sub_right (hvmono i) _) hr.le
  have hcell (u : Bool) (i : Fin N) : Icc (a i) (b i) ⊆ Icc (-(e u (tag i))) (e u (tag i)) := by
    have hh : Icc (a i) (b i) ⊆ Icc (-(width (tag i))) (width (tag i)) := by
      simpa only [a, b, v, sub_zero, zero_add, Nat.cast_add, Nat.cast_one] using cx6 i
    exact hh.trans (Icc_subset_Icc (neg_le_neg (oBm u (tag i))) (oBm u (tag i)))
  let K := fun u x => closedBall (0 : ℂ) (R u x) ∩ {z | 0 ≤ z.im}
  let W := fun u x => ball (0 : ℂ) (R u x) ∩ {z | 0 < z.im}
  have hR (u : Bool) (x : ℝ) : 0 < R u x := by linarith [he u x, heR u x]
  have hWK (u : Bool) (x : ℝ) : W u x ⊆ K u x := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  obtain ⟨delta, hdelta, hde, h, hh, hlim, aeS⟩ := uwr
    (fun j : Bool × Fin N => g j.1 (tag j.2)) (fun j => D j.1 (tag j.2))
    (fun j => H j.1 (tag j.2)) (fun j => V j.1 (tag j.2)) (fun _ _ => r)
    (fun j => R j.1 (tag j.2)) (fun j => e j.1 (tag j.2)) (fun j => C j.1 (tag j.2))
    (fun j => a j.2) (fun j => b j.2) (fun j => he j.1 (tag j.2))
    (fun j => heR j.1 (tag j.2)) (fun j => hC j.1 (tag j.2))
    (fun j => hab j.2) (fun j => hcell j.1 j.2) (fun j => hH j.1 (tag j.2))
    (fun _ => contDiffOn_const) (fun j => hV j.1 (tag j.2)) (fun j => hVi j.1 (tag j.2))
    (fun j => hDV j.1 (tag j.2))
    (fun j t ht => (fq j.1 (tag j.2) t ht).1) (fun j => aru j.1 (tag j.2))
  have a8Z : delta < 1 / 2 := by
    have hd := hde (false, ⟨0, hN⟩)
    have he' := heR false (tag ⟨0, hN⟩)
    have hR' := hR1 false (tag ⟨0, hN⟩)
    linarith
  let J := fun (u : Bool) (i : Fin N) (h t : ℝ) =>
    let z := (t : ℂ) + (h : ℂ) * I
    (g u (tag i)).inner (H u (tag i) z)
      (awK (D u (tag i)) (H u (tag i))
        (fun w => (V u (tag i) w).1) z 1) (V u (tag i) z).2
  let J0 := fun (u : Bool) (i : Fin N) (t : ℝ) =>
    (g u (tag i)).inner (H u (tag i) (t : ℂ))
      (deriv (fun s : ℝ => (V u (tag i) (s : ℂ)).1) t +
        ajw (D u (tag i)) (H u (tag i) (t : ℂ))
          (fderivWithin ℝ (H u (tag i)) (K u (tag i)) (t : ℂ) 1)
          (V u (tag i) (t : ℂ)).1) (V u (tag i) (t : ℂ)).2
  have afm (u : Bool) (i : Fin N) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) (k : ℕ) :
      (t : ℂ) + (h k : ℂ) * I ∈ W u (tag i) := by
    refine ⟨mem_ball_zero_iff.mpr (laG (heR u (tag i)) (hcell u i ht)
      ⟨(hh k).1.le, ((hh k).2.trans (hde (u, i))).le⟩), ?_⟩
    simpa using (hh k).1
  have hJ (u : Bool) (i : Fin N) (k : ℕ) :
      Qm (J u i (h k)) (Icc (a i) (b i)) :=
    (uv3 (D u (tag i)) (bsY (hR u (tag i))).1
      ((hH u (tag i)).mono (hWK u (tag i))) (hVi u (tag i)).fst
      ((hV u (tag i)).snd.mono (hWK u (tag i)))).comp
        (continuous_ofReal.add continuous_const).continuousOn (fun t ht => afm u i t ht k)
  have hJ0 (u : Bool) (i : Fin N) : Qm (J0 u i) (Icc (a i) (b i)) :=
    (uv4 (D u (tag i)) (hR u (tag i))
      (by linarith [he u (tag i), heR u (tag i)]) (hH u (tag i)) (hV u (tag i))
      (fun t ht => (fq u (tag i) t ht).1)).mono (hcell u i)
  have guY (u : Bool) (i : Fin N) (k : ℕ) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      J u i (h k) t = L u (h k) (tag i + r * t) := by
    simpa only [J, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re,
      mul_one, zero_mul, add_zero, zero_add, add_re, mul_re, mul_zero, sub_zero] using
        lU u (tag i) _ (afm u i t ht k)
  have oBn (u : Bool) (i : Fin N) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      J0 u i t = B u (tag i + r * t) := (fq u (tag i) t (hcell u i ht)).2
  have hBL (u : Bool) (i : Fin N) : IntervalIntegrable (B u) volume (v i) (v (i.val + 1)) :=
    oBo (hvmono i) hr (hJ0 u i) (oBn u i)
  have hLL (u : Bool) (i : Fin N) (k : ℕ) :
      IntervalIntegrable (L u (h k)) volume (v i) (v (i.val + 1)) :=
    oBo (hvmono i) hr (hJ u i k) (guY u i k)
  have uwu (u : Bool) (i : Fin N) :
      Tendsto (fun k => ∫ t in (a i)..(b i), r * L u (h k) (tag i + r * t)) atTop
        (𝓝 (∫ t in (a i)..(b i), r * B u (tag i + r * t))) := by
    have hj : Tendsto (fun k => ∫ t in (a i)..(b i), r * J u i (h k) t) atTop
      (𝓝 (∫ t in (a i)..(b i), r * J0 u i t)) := aeS (u, i)
    have cra (k : ℕ) : (∫ t in (a i)..(b i), r * J u i (h k) t) =
        ∫ t in (a i)..(b i), r * L u (h k) (tag i + r * t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact congrArg (fun z : ℝ => r * z)
        (guY u i k t (by simpa only [uIcc_of_le (hab i)] using ht))
    have uwv : (∫ t in (a i)..(b i), r * J0 u i t) =
        ∫ t in (a i)..(b i), r * B u (tag i + r * t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact congrArg (fun z : ℝ => r * z)
        (oBn u i t (by simpa only [uIcc_of_le (hab i)] using ht))
    simpa only [cra, uwv] using hj
  have enF (u : Bool) : (∑ i : Fin N, ∫ t in (a i)..(b i), r * B u (tag i + r * t)) =
      ∫ t in (0 : ℝ)..p, B u t := by
    simpa only [hv0, hvN] using oBb v tag hr.ne' (B u)
      (fun k hk => hBL u ⟨k, hk⟩)
  have jr6 (u : Bool) (k : ℕ) :
      (∑ i : Fin N, ∫ t in (a i)..(b i), r * L u (h k) (tag i + r * t)) =
        ∫ t in (0 : ℝ)..p, L u (h k) t := by
    simpa only [hv0, hvN] using oBb v tag hr.ne' (L u (h k))
      (fun j hj => hLL u ⟨j, hj⟩ k)
  refine ⟨?_, h, fun k => ⟨(hh k).1, (hh k).2.trans a8Z⟩, hlim, ?_, ?_⟩
  · intro u
    simpa only [hv0, hvN] using oBp v (B u)
      (fun k hk => hBL u ⟨k, hk⟩)
  · intro u k
    simpa only [hv0, hvN] using oBp v (L u (h k))
      (fun j hj => hLL u ⟨j, hj⟩ k)
  · intro u
    have hs := tendsto_finsetSum Finset.univ (fun i _ => uwu u i)
    simpa only [enF, jr6] using hs
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.bgM
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "nu" => volume.restrict (Icc (0 : ℝ) c9)
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem uq4
    (u : ℕ → aW → ℝ) (V : ℕ → Fin 2 → aW → ℝ)
    (b0 b1 : ℕ → ℝ → ℝ)
    (hu : ∀ j, MemLp (u j) 2 mu) (hV : ∀ j i, MemLp (V j i) 2 mu)
    (hw : ∀ j i, aaK i (V j i) (u j) S)
    (hm0 : ∀ j, Monotone (b0 j)) (hm1 : ∀ j, Monotone (b1 j)) {D B C : ℝ}
    (hp0 : ∀ j x, b0 j (x + c9) = b0 j x + D)
    (hp1 : ∀ j x, b1 j (x + c9) = b1 j x + D)
    (hB : ∀ j, |b0 j 0| ≤ B)
    (hC : ∀ j i, (∫ p in S, (V j i p) ^ 2) ≤ C)
    (ajN : ∀ j, ∀ phi : aW → ℝ, Qo ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V j 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u j p) =
        D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s))
    (alh : ∀ j, ∀ phi : aW → ℝ, Qo ℝ 1 phi →
      (∫ p in S, phi p * V j 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u j p) =
        ∫ x in Icc (0 : ℝ) c9,
          phi (g8 x 1) * b1 j x - phi (g8 x 0) * b0 j x) :
    ∃ (k : ℕ → ℕ) (U : Lp ℝ 2 mu) (W : Fin 2 → Lp ℝ 2 mu) (L0 L1 : ℝ → ℝ),
      StrictMono k ∧ aLL (fun j => (hu (k j)).toLp (u (k j))) U ∧
      (∀ i, aLL (fun j => (hV (k j) i).toLp (V (k j) i)) (W i)) ∧
      (∀ᵐ p ∂mu, Tendsto (fun j => u (k j) p) atTop (𝓝 (U p))) ∧
      (∀ i, aaK i (W i) U S) ∧
      Monotone L0 ∧ Qp L0 ∧ Monotone L1 ∧ Qp L1 ∧
      (∀ x, L0 (x + c9) = L0 x + D) ∧
      (∀ x, L1 (x + c9) = L1 x + D) ∧ |L0 0| ≤ B ∧
      (∀ x, Tendsto (fun j => b0 (k j) x) atTop (𝓝 (L0 x))) ∧
      (∀ x, Tendsto (fun j => b1 (k j) x) atTop (𝓝 (L1 x))) ∧
      (∀ phi : aW → ℝ, Qo ℝ 1 phi →
        (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
        (∫ p in S, phi p * W 0 p) + (∫ p in S, fderiv ℝ phi p e0 * U p) =
          D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s)) ∧
      ∀ phi : aW → ℝ, Qo ℝ 1 phi →
        (∫ p in S, phi p * W 1 p) + (∫ p in S, fderiv ℝ phi p e1 * U p) =
          ∫ x in Icc (0 : ℝ) c9,
            phi (g8 x 1) * L1 x - phi (g8 x 0) * L0 x := by
  let B1 := B + |D| + (volume.real S + C) / (2 * c9)
  have hB1 (j : ℕ) : |b1 j 0| ≤ B1 := ozn
    (u j) (V j 1) (b0 j) (b1 j) (hV j 1) (hm0 j) (hm1 j)
    (hp0 j) (hp1 j) (hB j) (hC j 1) (alh j)
  have hbounded := oAi b1 hm1 hp1 hB1
  obtain ⟨k0, L1, hk0, hL1, fKE, k96, uuh⟩ :=
    M64.ozw b1 hm1 hbounded
  have bLF (x : ℝ) : L1 (x + c9) = L1 x + D := by
    obtain ⟨lo, hi, hbound⟩ := hbounded x
    have hbelow : IsBoundedUnder (· ≥ ·) atTop (fun j => b1 (k0 j) x) :=
      isBoundedUnder_of ⟨lo, fun j => (hbound (k0 j)).1⟩
    have habove : IsBoundedUnder (· ≤ ·) atTop (fun j => b1 (k0 j) x) :=
      isBoundedUnder_of ⟨hi, fun j => (hbound (k0 j)).2⟩
    rw [fKE, fKE]
    simp_rw [hp1]
    exact liminf_add_const atTop (fun j => b1 (k0 j) x) D habove.isCobounded_ge hbelow
  have jG (j : ℕ) (phi : aW → ℝ) (hp : Qo ℝ 1 phi)
      (htop : ∀ x : ℝ, phi (g8 x 1) = 0) :
      (∫ p in S, phi p * V j 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u j p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b0 j x) := by
    simpa only [htop, zero_mul, zero_sub, integral_neg] using alh j phi hp
  obtain ⟨k1, U, W, L0, hk1, hU, hW, ha, aaj, hL0, hc0, bO1, hzero,
      dOw, hs, -⟩ := us6
    (fun j => u (k0 j)) (fun j => V (k0 j)) (fun j => b0 (k0 j))
    (fun j => hu (k0 j)) (fun j => hV (k0 j)) (fun j => hw (k0 j))
    (fun j => hm0 (k0 j)) (fun j => hp0 (k0 j)) (fun j => hB (k0 j))
    (fun j => hC (k0 j)) (fun j => ajN (k0 j)) (fun j => jG (k0 j))
  let k := k0 ∘ k1
  have uui (j : ℕ) : ∀ᵐ x ∂nu, ‖b0 j x‖ ≤ B + |D| := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact k98 (b0 j) (hm0 j) (hp0 j) (hB j) hx
  have uuj (j : ℕ) : ∀ᵐ x ∂nu, ‖b1 j x‖ ≤ B1 + |D| := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact k98 (b1 j) (hm1 j) (hp1 j) (hB1 j) hx
  have h8e (phi : aW → ℝ) (jw : Qo ℝ 1 phi) :
      (∫ p in S, phi p * W 1 p) + (∫ p in S, fderiv ℝ phi p e1 * U p) =
        ∫ x in Icc (0 : ℝ) c9,
          phi (g8 x 1) * L1 x - phi (g8 x 0) * L0 x := by
    have hph (s : ℝ) : Qp (fun x => phi (g8 x s)) :=
      jw.continuous.comp (by unfold g8; fun_prop)
    have ht : Tendsto (fun j => ∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 1) * b1 (k j) x - phi (g8 x 0) * b0 (k j) x)
        atTop (𝓝 (∫ x in Icc (0 : ℝ) c9,
          phi (g8 x 1) * L1 x - phi (g8 x 0) * L0 x)) := by
      apply tendsto_integral_of_dominated_convergence
        (fun x => ‖phi (g8 x 1)‖ * (B1 + |D|) +
          ‖phi (g8 x 0)‖ * (B + |D|))
      · intro j
        exact ((hph 1).aestronglyMeasurable.mul (hm1 (k j)).measurable.aestronglyMeasurable).sub
          ((hph 0).aestronglyMeasurable.mul (hm0 (k j)).measurable.aestronglyMeasurable)
      · exact (((hph 1).norm.mul continuous_const).add
          ((hph 0).norm.mul continuous_const)).integrableOn_Icc
      · intro j
        filter_upwards [uuj (k j), uui (k j)] with x hx1 hx0
        apply (norm_sub_le _ _).trans
        simp only [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hx1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hx0 (norm_nonneg _))
      · filter_upwards [ae_restrict_of_ae uuh] with x hx
        exact (tendsto_const_nhds.mul (hx.comp hk1.tendsto_atTop)).sub
          (tendsto_const_nhds.mul (dOw x))
    let azE := fun p : aW => fderiv ℝ phi p e1
    have hp : MemLp phi 2 mu := by
      apply (memLp_two_iff_integrable_sq jw.continuous.aestronglyMeasurable).mpr
      exact (jw.continuous.pow 2).continuousOn.integrableOn_compact
        aR3 |>.mono_set interior_subset
    have hdc : Continuous azE := (jw.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdp : MemLp azE 2 mu := by
      apply (memLp_two_iff_integrable_sq hdc.aestronglyMeasurable).mpr
      exact (hdc.pow 2).continuousOn.integrableOn_compact
        aR3 |>.mono_set interior_subset
    simpa only [dmu, smul_eq_mul, azE] using
      M64.k9F hU (hW 1) (bqv (F := ℝ) phi hp)
        (bqv azE hdp) ht (fun j => by
          simpa only [dPN, smul_eq_mul, azE, k, Function.comp_def]
            using alh (k j) phi jw)
  have hc1 : Qp L1 := by
    apply ozr U (fun i => W i) L1 D
      (fun i => Lp.memLp (W i)) hL1 bLF hs
    intro phi jw acR
    simpa only [acR, zero_mul, sub_zero] using h8e phi jw
  have hX8 (x : ℝ) : Tendsto (fun j => b1 (k j) x) atTop (𝓝 (L1 x)) :=
    (k96 x hc1.continuousAt).comp hk1.tendsto_atTop
  exact ⟨k, U, W, L0, L1, hk0.comp hk1, hU, hW, ha, aaj, hL0, hc0, hL1, hc1,
    bO1, bLF, hzero, dOw, hX8, hs, h8e⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT.M64
open Proofs.lT
local notation "S" => interior pJ
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem ozx {x rho : ℝ}
    (hx : rho < x) (hP : x + rho < c9) (hr : rho < 1) :
    d6C x rho ⊆ S := by
  intro p hp
  have hd := Metric.mem_closedBall.mp hp.1
  rw [dist_eq_norm] at hd
  have h0 := (PiLp.norm_apply_le (p - g8 x 0) 0).trans hd
  have h1 := (PiLp.norm_apply_le (p - g8 x 0) 1).trans hd
  change ‖p 0 - x‖ ≤ rho at h0
  change ‖p 1 - 0‖ ≤ rho at h1
  rw [Real.norm_eq_abs] at h0 h1
  apply (aZJ p).mpr
  have ha0 := abs_le.mp h0
  have ha1 := abs_le.mp h1
  exact ⟨by linarith [ha0.1], by linarith [ha0.2], hp.2, by linarith [ha1.2]⟩
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local notation "S" => pJ
structure aZI where
  map : ℝ → ℝ
  monotone : Monotone map
  bz4 : ∀ x : ℝ, map (x + c9) = map x + c9
  axD : ℝ
  aLK : 0 ≤ axD
  dmq : ∀ x y : ℝ,
    |map x - map y| ≤ axD * |x - y|
def oub
    (g : RiemannianMetric n M) (c0 c1 : ℝ → M) : Prop :=
  ∀ (aie ajd : aZI)
    (A : agw g (c0 ∘ aie.map) (c1 ∘ ajd.map)),
    ∃ B : agw g c0 c1, B.area = A.area
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem ovj
    (P : oY.ac5 F circumference) (time : ℝ)
    (f : aW → P.charts.Point) (z : aW)
    (hf : MDifferentiableAt (𝓡 2) (𝓡 (n + 1)) f z) (i : Fin 2) :
    xZ (F.metric time) (fun p => (f p).1) z i i ≤
      xZ (P.flow.metric time) f z i i := by
  let := P.charts.chartedSpace
  have hfst : ContMDiff (𝓡 (n + 1)) (𝓡 n) ∞
      (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have hcomp : mfderiv (𝓡 2) (𝓡 n) (fun p => (f p).1) z
      (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      (P.charts.split (f z) (mfderiv (𝓡 2) (𝓡 (n + 1)) f z
        (EuclideanSpace.basisFun (Fin 2) ℝ i))).1 := by
    rw [P.charts.bmo]
    exact mfderiv_comp_apply (f := f) (g := (Prod.fst : P.charts.Point → M)) z
      (hfst.mdifferentiableAt (by simp)) hf (EuclideanSpace.basisFun (Fin 2) ℝ i)
  dsimp only [xZ]
  erw [hcomp]
  rw [P.ahN]
  exact le_add_of_nonneg_right
    ((P.circle.abN.toRiemannianMetric.toCore (f z).2).re_inner_nonneg _)
theorem ugb [T2Space M] [CompactSpace M]
    (P : oY.ac5 F circumference) (time : ℝ)
    {c0 c1 : ℝ → P.charts.Point} (A : agw (P.flow.metric time) c0 c1)
    {r : ℝ} (hr : 0 < r) :
    ∃ D : agw (F.metric time) (fun x => (c0 x).1) (fun x => (c1 x).1),
      D.map = (fun p => (A.map p).1) ∧
        cav (F.metric time) D r ≤
          cav (P.flow.metric time) A r := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  obtain ⟨-, D, hmap, -, -, -⟩ := gtV P time c0 c1 A
  refine ⟨D, hmap, ?_⟩
  apply integral_mono_ae (D.fJ6 r) (A.fJ6 r)
  filter_upwards [ae_restrict_mem cZR,
    ae_restrict_of_ae A.beY] with z hz hdiff
  rw [hmap]
  have h0 := ovj P time A.map z (hdiff hz) 0
  have h1 := ovj P time A.map z (hdiff hz) 1
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left h0 hr.le)
      (mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hr).le)) (by norm_num)
end PoincareMT.M64
end
end
section
noncomputable section
open Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
local notation "Band" => Set.prod (Ioo (1 : ℝ) 2) (Ioo (0 : ℝ) 1)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem owu {H : Plane → ℝ} {V : Cover → ℝ}
    (hHs : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hdV : ∀ z ∈ ajY, Qt V (aVH D H z) z)
    (P : ℝ) {z : Cover} (hz : z ∈ ajY) :
    (fderiv ℝ (a1C H V P) z).det = b5y D H z / P := by
  have hU := ((eq9 hHs).contDiffAt
    (bO2.mem_nhds hz)).differentiableAt (by simp)
  have dNs : Qt (fun y => V y / P) (P⁻¹ • aVH D H z) z := by
    convert! (hdV z hz).const_smul P⁻¹ using 1
    ext y
    simp [div_eq_mul_inv, mul_comm]
  have hF := hU.hasFDerivAt.prodMk dNs
  change HasFDerivAt (a1C H V P) _ z at hF
  rw [hF.fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ)]
  simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply, Basis.finTwoProd_zero,
    Basis.finTwoProd_one, Basis.coe_finTwoProd_repr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_coe, smul_apply, smul_eq_mul]
  simp only [b5y, div_eq_mul_inv]
  ring
theorem oxu {H : Plane → ℝ} {V : Cover → ℝ}
    (hHs : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hdV : ∀ z ∈ ajY, Qt V (aVH D H z) z)
    {P : ℝ} (hP : 0 < P) {z : Cover} (hz : z ∈ ajY) :
    |(fderiv ℝ (a1C H V P) z).det| =
      b5y D H z / P := by
  rw [owu D hHs hdV P hz]
  exact abs_of_nonneg (div_nonneg (h7l D hHs hz) hP.le)
theorem owI {H : Plane → ℝ} {V : Cover → ℝ}
    (hHs : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hdV : ∀ z ∈ ajY, Qt V (aVH D H z) z)
    {P : ℝ} (hP : 0 < P) (hJ : IntegrableOn (b5y D H) Band) :
    IntegrableOn (fun z => |(fderiv ℝ (a1C H V P) z).det|) Band := by
  apply (hJ.div_const P).congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
  exact (oxu D hHs hdV hP hz.1).symm
theorem owJ (w : aeI D aaP)
    {H : Plane → ℝ} {V : Cover → ℝ} (hHc : Qp H)
    (hHs : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP bcb
        bqx bs5 w : Plane → ℝ))
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, Qt V (aVH D H z) z) :
    (∫ z in Band,
      |(fderiv ℝ (a1C H V (bmD D H (3 / 2))) z).det|) = 1 := by
  have hP := guo D w hHc hHs aXS ab7 hinner o9
    (by norm_num : (3 / 2 : ℝ) ∈ Ioo 1 2)
  obtain ⟨hJ, -, -⟩ := ju1 D w hHs aXS
  calc
    _ = ∫ z in Band, b5y D H z / bmD D H (3 / 2) := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro z hz
      exact oxu D hHs hdV hP hz.1
    _ = (∫ z in Band, b5y D H z) / bmD D H (3 / 2) := by
      simp only [div_eq_mul_inv, integral_mul_const]
    _ = 1 := by
      erw [ui7 D hHc hHs ab7
        (ju3 D w hHs aXS) hJ hinner o9,
        div_self hP.ne']
theorem ujX (w : aeI D aaP)
    {H : Plane → ℝ} {V : Cover → ℝ} (hHc : Qp H)
    (hHs : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP bcb
        bqx bs5 w : Plane → ℝ))
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, Qt V (aVH D H z) z) :
    volume (a1C H V (bmD D H (3 / 2)) '' Band) ≤ 1 := by
  let P := bmD D H (3 / 2)
  let F := a1C H V P
  have hP : 0 < P := guo D w hHc hHs aXS ab7 hinner o9
    (by norm_num : (3 / 2 : ℝ) ∈ Ioo 1 2)
  have hJ := (ju1 D w hHs aXS).1
  have hint := owI D hHs hdV hP hJ
  have al5 : (∫⁻ z in Band, ENNReal.ofReal |(fderiv ℝ F z).det|) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => abs_nonneg _)]
    rw [owJ D w hHc hHs aXS ab7 hinner o9 hdV]
    norm_num
  have hdiff (z : Cover) (hz : z ∈ Band) : DifferentiableAt ℝ F z := by
    have hU := ((eq9 hHs).contDiffAt
      (bO2.mem_nhds hz.1)).differentiableAt (by simp)
    have dNs : DifferentiableAt ℝ (fun y => V y / P) z := by
      convert! ((hdV z hz.1).const_smul P⁻¹).differentiableAt using 1
      ext y
      simp [div_eq_mul_inv, mul_comm]
    exact hU.prodMk dNs
  exact (addHaar_image_le_lintegral_abs_det_fderiv volume
    (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun z hz => (hdiff z hz).hasFDerivAt.hasFDerivWithinAt)).trans_eq al5
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
namespace PoincareMT
theorem uM1
    {e : d6 → d6} (he : Qo ℝ ∞ e)
    {a T : ℝ} (hinj : InjOn (fun t => e !₂[a, t]) (Icc 0 T))
    (hreg : ∀ t ∈ Icc 0 T, Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, t])) :
    ∃ F : Qk d6 d6,
      (fun t => !₂[a, t]) '' Icc 0 T ⊆ F.source ∧
      (fun t => e !₂[a, t]) '' Icc 0 T ⊆ F.target ∧
      EqOn F e F.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ F F.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ F.symm F.target := by
  let S : Set d6 := (fun t => !₂[a, t]) '' Icc 0 T
  have w8 : Continuous (fun t : ℝ => (!₂[a, t] : d6)) := by fun_prop
  have hS : Qh S := isCompact_Icc.image w8
  have hSi : InjOn e S := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    exact congrArg (fun u : ℝ => (!₂[a, u] : d6)) (hinj hs ht hst)
  have hlocal : ∀ x ∈ S, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e x := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨F, hxF, _, hF, hFs, hFi⟩ :=
      d6W isOpen_univ
        (contMDiff_iff_contDiff.mpr he).contMDiffOn (mem_univ _) (hreg t ht)
    refine ⟨{ toPartialEquiv := F.toPartialEquiv
              open_source := F.open_source
              open_target := F.open_target
              contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.mpr hFs
              contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr hFi }, hxF, ?_⟩
    intro x _
    exact (congrFun hF x).symm
  obtain ⟨F, hsource, htarget, hF, hFs, hFi⟩ :=
    Poincare.c0q hS hSi hlocal
  refine ⟨F, hsource, ?_, hF, hFs, hFi⟩
  rintro _ ⟨t, ht, rfl⟩
  exact htarget ⟨!₂[a, t], ⟨t, ht, rfl⟩, rfl⟩
theorem uM2
    {e : d6 → d6} (he : Qo ℝ ∞ e)
    {a T : ℝ} (hinj : InjOn (fun t => e !₂[a, t]) (Icc 0 T))
    (hreg : ∀ t ∈ Icc 0 T, Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, t])) :
    ∃ W : Set ℝ, IsOpen W ∧ a ∈ W ∧
      InjOn e {z : d6 | z 0 ∈ W ∧ z 1 ∈ Icc 0 T} := by
  obtain ⟨F, hsource, _, hF, _, _⟩ :=
    uM1 he hinj hreg
  have hpair : Qp (fun p : ℝ × ℝ => (!₂[p.1, p.2] : d6)) := by
    fun_prop
  have hopen : IsOpen {p : ℝ × ℝ | !₂[p.1, p.2] ∈ F.source} :=
    F.open_source.preimage hpair
  have hsub : ({a} : Set ℝ) ×ˢ Icc 0 T ⊆
      {p : ℝ × ℝ | !₂[p.1, p.2] ∈ F.source} := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    have hpa : p = a := hp
    subst p
    exact hsource (mem_image_of_mem _ ht)
  obtain ⟨W, J, hW, _, haW, hTJ, hWJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  have aUu : {z : d6 | z 0 ∈ W ∧ z 1 ∈ Icc 0 T} ⊆ F.source := by
    intro z hz
    have h := hWJ (show (z 0, z 1) ∈ W ×ˢ J from ⟨hz.1, hTJ hz.2⟩)
    have jh : !₂[z 0, z 1] = z := by ext i; fin_cases i <;> rfl
    change !₂[z 0, z 1] ∈ F.source at h
    simpa only [jh] using h
  refine ⟨W, hW, haW (mem_singleton a), ?_⟩
  intro x hx y hy hxy
  exact F.injOn (aUu hx) (aUu hy)
    ((hF (aUu hx)).trans (hxy.trans (hF (aUu hy)).symm))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem uIT
    {e : d6 → d6} {Omega : Set d6}
    (aoV : IsOpen Omega) (he : Qg (𝓡 2) (𝓡 2) ∞ e Omega)
    {v : d6}
    (hsub : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Omega)
    (hinj : InjOn (fun t : ℝ => e (t • v)) (Icc (0 : ℝ) 1))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Injective (mfderiv (𝓡 2) (𝓡 2) e (t • v))) :
    ∃ F : Qk d6 d6,
      (fun t : ℝ => t • v) '' Icc (0 : ℝ) 1 ⊆ F.source ∧
      (fun t : ℝ => e (t • v)) '' Icc (0 : ℝ) 1 ⊆ F.target ∧
      EqOn F e F.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ F F.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ F.symm F.target := by
  let S : Set d6 := (fun t : ℝ => t • v) '' Icc (0 : ℝ) 1
  have hS : Qh S := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hSi : InjOn e S := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ heq
    exact congrArg (fun a : ℝ => a • v) (hinj hs ht heq)
  have hlocal : ∀ x ∈ S, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e x := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨F, hxF, _, hF, hFs, hFi⟩ :=
      d6W aoV he (hsub t ht) (hreg t ht)
    refine ⟨{ toPartialEquiv := F.toPartialEquiv
              open_source := F.open_source
              open_target := F.open_target
              contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.mpr hFs
              contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr hFi }, hxF, ?_⟩
    intro x _
    exact (congrFun hF x).symm
  obtain ⟨F, hsource, htarget, hF, hFs, hFi⟩ :=
    Poincare.c0q hS hSi hlocal
  refine ⟨F, hsource, ?_, hF, hFs, hFi⟩
  rintro _ ⟨t, ht, rfl⟩
  exact htarget ⟨t • v, ⟨t, ht, rfl⟩, rfl⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oFS
    (N : ajz) {K kappa : ℝ} (hK : N.aW9 K)
    (aaS : 0 < kappa) (b0O : K ≤ kappa ^ 2)
    {e : d6 → d6} {Omega : Set d6}
    (aoV : IsOpen Omega) (hzero : (0 : d6) ∈ Omega)
    (he : Qg (𝓡 2) (𝓡 2) ∞ e Omega)
    (d7 : ∀ u w : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 u)
        (mfderiv (𝓡 2) (𝓡 2) e 0 w) = inner ℝ u w)
    (ow : ∀ v ∈ Omega, N.metric.og (fun t : ℝ => e (t • v))
      {t : ℝ | t • v ∈ Omega})
    (ab8 : ∀ v ∈ Omega, ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Omega)
    {v : d6} (hv : v ∈ Omega) (tO : kappa * ‖v‖ < Real.pi)
    (abP : ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ ap4) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Injective (mfderiv (𝓡 2) (𝓡 2) e (t • v)) := by
  by_cases hz : v = 0
  · subst v
    intro t _
    have hi0 := oFU N
      (he.contMDiffAt (aoV.mem_nhds hzero)) (by
        rw [N.metric.hL8 e d7]
        exact zero_lt_one)
    simpa only [TangentSpace, mfderiv_eq_fderiv, smul_zero] using hi0
  have hell : 0 < ‖v‖ := norm_pos_iff.mpr hz
  let theta : d6 := ‖v‖⁻¹ • v
  have lX : ‖theta‖ = 1 := by
    dsimp only [theta]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hell.le),
      inv_mul_cancel₀ hell.ne']
  have jg (s : ℝ) : s • theta = (s / ‖v‖) • v := by
    simp only [theta, smul_smul, div_eq_mul_inv]
  have htime (s : ℝ) (hs : s ∈ Icc 0 ‖v‖) : s / ‖v‖ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hell.le, (div_le_one hell).mpr hs.2⟩
  have hsub : ∀ s ∈ Icc 0 ‖v‖, s • theta ∈ Omega := by
    intro s hs
    rw [jg]
    exact ab8 v hv _ (htime s hs)
  have hmap : ∀ s ∈ Ioo 0 ‖v‖, e (s • theta) ∈ ap4 := by
    intro s hs
    rw [jg]
    exact abP _ (htime s (Ioo_subset_Icc_self hs))
  have hi := jxw N K kappa
    hK aaS b0O aoV hzero he ow d7 theta lX hell tO hsub hmap
  intro t ht
  have htl : t * ‖v‖ ∈ Icc 0 ‖v‖ := by
    refine ⟨mul_nonneg ht.1 hell.le, ?_⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 hell.le
  have hi' : Function.Injective (fderiv ℝ e ((t * ‖v‖) • theta)) := by
    simpa only [TangentSpace, mfderiv_eq_fderiv] using hi (t * ‖v‖) htl
  rw [jg, mul_div_cancel_right₀ _ hell.ne'] at hi'
  simpa only [TangentSpace, mfderiv_eq_fderiv] using hi'
theorem uIZ
    (N : ajz) {K kappa : ℝ} (hK : N.aW9 K)
    (aaS : 0 < kappa) (b0O : K ≤ kappa ^ 2)
    {e : d6 → d6} {Omega : Set d6}
    (aoV : IsOpen Omega) (hzero : (0 : d6) ∈ Omega)
    (he : Qg (𝓡 2) (𝓡 2) ∞ e Omega)
    (d7 : ∀ u w : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 u)
        (mfderiv (𝓡 2) (𝓡 2) e 0 w) = inner ℝ u w)
    (ow : ∀ v ∈ Omega, N.metric.og (fun t : ℝ => e (t • v))
      {t : ℝ | t • v ∈ Omega})
    (ab8 : ∀ v ∈ Omega, ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Omega)
    {v : d6} (hv : v ∈ Omega) (tO : kappa * ‖v‖ < Real.pi)
    (abP : ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ ap4) :
    ∃ F : Qk d6 d6,
      v ∈ F.source ∧ F.source ⊆ Omega ∧ (F : d6 → d6) = e ∧
      Qe ℝ ∞ F F.source ∧ Qe ℝ ∞ F.symm F.target := by
  have hi : Function.Injective (mfderiv (𝓡 2) (𝓡 2) e v) := by
    simpa only [TangentSpace, mfderiv_eq_fderiv, one_smul] using
      oFS N hK aaS b0O
        aoV hzero he d7 ow ab8 hv tO abP 1 ⟨zero_le_one, le_rfl⟩
  exact d6W aoV he hv hi
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uLg
    {e : d6 → d6} {U : Set d6}
    (hU : IsOpen U) (he : Qg (𝓡 2) (𝓡 2) ∞ e U)
    {u : ℝ → d6} {J : Set ℝ} {radius : ℝ}
    (hu : Qm u J) (azI : MapsTo u J U)
    (fq : ∀ s ∈ J, e (u s) = r9 radius s)
    (hi : ∀ s ∈ J, Function.Injective (mfderiv (𝓡 2) (𝓡 2) e (u s))) :
    Qe ℝ ∞ u J := by
  intro s hs
  obtain ⟨F, hsF, _, hF, _, hFi⟩ :=
    d6W hU he (azI hs) (hi s hs)
  have htarget : r9 radius s ∈ F.target := by
    rw [← fq s hs, ← hF]
    exact F.map_source hsF
  have hlocal : ContDiffAt ℝ ∞ (F.symm ∘ r9 radius) s :=
    (hFi.contDiffAt (F.open_target.mem_nhds htarget)).comp s
      (bqB radius).contDiffAt
  have hsource : ∀ᶠ t in 𝓝[J] s, u t ∈ F.source :=
    (hu s hs).preimage_mem_nhdsWithin (F.open_source.mem_nhds hsF)
  have heq : u =ᶠ[𝓝[J] s] F.symm ∘ r9 radius := by
    filter_upwards [hsource, self_mem_nhdsWithin] with t ht htJ
    change u t = F.symm (r9 radius t)
    rw [← fq t htJ, ← hF, F.left_inv ht]
  apply hlocal.contDiffWithinAt.congr_of_eventuallyEq heq
  change u s = F.symm (r9 radius s)
  rw [← fq s hs, ← hF, F.left_inv hsF]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem lcH
    {α β : ℝ → d6} {Jα Jβ : Set ℝ}
    (hJα : IsOpen Jα) (hJβ : IsOpen Jβ) (h0α : 0 ∈ Jα) (h0β : 0 ∈ Jβ)
    (hα : Qe ℝ ∞ α Jα) (hβ : Qe ℝ ∞ β Jβ)
    (hbase : β 0 = α 0)
    (hind : LinearIndependent ℝ (![deriv α 0, deriv β 0] : Fin 2 → d6)) :
    ∃ H : Qk d6 d6,
      (0 : d6) ∈ H.source ∧ H 0 = α 0 ∧
      Qg (𝓡 2) (𝓡 2) ∞ H H.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ H.symm H.target ∧
      (∀ s : ℝ, H !₂[s, 0] = α s) ∧ (∀ s : ℝ, H !₂[0, s] = β s) ∧
      mfderiv (𝓡 2) (𝓡 2) H 0 !₂[1, 0] = deriv α 0 ∧
      mfderiv (𝓡 2) (𝓡 2) H 0 !₂[0, 1] = deriv β 0 := by
  let e (z : d6) := α (z 0) + β (z 1) - α 0
  let U : Set d6 := {z | z 0 ∈ Jα ∧ z 1 ∈ Jβ}
  have hU : IsOpen U :=
    (hJα.preimage (by fun_prop : Continuous fun z : d6 => z 0)).inter
      (hJβ.preimage (by fun_prop : Continuous fun z : d6 => z 1))
  have h0 : (0 : d6) ∈ U := ⟨h0α, h0β⟩
  have r8 (i : Fin 2) : Qo ℝ ∞ (fun z : d6 => z i) := by
    fun_prop
  have he : Qe ℝ ∞ e U :=
    ((hα.comp (r8 0).contDiffOn (fun _ hz => hz.1)).add
      (hβ.comp (r8 1).contDiffOn (fun _ hz => hz.2))).sub contDiffOn_const
  let D : d6 →L[ℝ] d6 :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (deriv α 0) +
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight (deriv β 0)
  have hαd := ((hα.contDiffAt (hJα.mem_nhds h0α)).differentiableAt (by simp)).hasDerivAt
  have hβd := ((hβ.contDiffAt (hJβ.mem_nhds h0β)).differentiableAt (by simp)).hasDerivAt
  have hαD : HasFDerivAt (𝕜 := ℝ) (fun z : d6 => α (z 0))
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (deriv α 0))
      (0 : d6) := by
    convert! hαd.hasFDerivAt.comp (0 : d6)
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : d6) 0) using 1
  have hβD : HasFDerivAt (𝕜 := ℝ) (fun z : d6 => β (z 1))
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).smulRight (deriv β 0))
      (0 : d6) := by
    convert! hβd.hasFDerivAt.comp (0 : d6)
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : d6) 1) using 1
  have heD : Qt e D 0 := by
    exact (hαD.add hβD).sub_const (α 0)
  have eLD : Function.Injective D := by
    intro z w hzw
    have heq : (fun i : Fin 2 => z i) = (fun i : Fin 2 => w i) :=
      hind.fintypeLinearCombination_injective (by
        simpa [D, Fintype.linearCombination_apply, Fin.sum_univ_two] using hzw)
    ext i
    exact congrFun heq i
  have hei : Function.Injective (mfderiv (𝓡 2) (𝓡 2) e 0) := by
    rw [mfderiv_eq_fderiv, heD.fderiv]
    exact eLD
  obtain ⟨H, hH0, _, hHe, hH, hHi⟩ := d6W
    hU (contMDiffOn_iff_contDiffOn.mpr he) h0 hei
  refine ⟨H, hH0, ?_, contMDiffOn_iff_contDiffOn.mpr hH,
    contMDiffOn_iff_contDiffOn.mpr hHi, ?_, ?_, ?_, ?_⟩
  · rw [hHe]
    simp [e, hbase]
  · intro s
    rw [hHe]
    simp [e, hbase]
  · intro s
    rw [hHe]
    change α 0 + β s - α 0 = β s
    abel
  · rw [hHe, mfderiv_eq_fderiv, heD.fderiv]
    change (1 : ℝ) • deriv α 0 + (0 : ℝ) • deriv β 0 = deriv α 0
    simp
  · rw [hHe, mfderiv_eq_fderiv, heD.fderiv]
    change (0 : ℝ) • deriv α 0 + (1 : ℝ) • deriv β 0 = deriv β 0
    simp
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
theorem uDU
    (G : RiemannianMetric 2 d6)
    {normal : ℝ → d6} {u : ℝ × ℝ → d6}
    (uDV : Function.Periodic normal acA)
    (j6 : ∀ z : ℝ × ℝ, ∃ epsilon : ℝ, 0 < epsilon ∧
      ∃ gamma : ℝ → d6,
        G.og gamma (Ioo (-epsilon) (1 + epsilon)) ∧
        gamma 0 = r9 1 z.1 ∧
        HasDerivAt gamma (z.2 • normal z.1) 0 ∧ gamma 1 = u z)
    (t : ℝ) : Function.Periodic (fun a => u (a, t)) acA := by
  intro a
  obtain ⟨epsilon, hepsilon, gamma, kN, oC, hderiv, hlast⟩ := j6 (a, t)
  obtain ⟨eta, jh, sigma, oO, hstart, aev, ao4⟩ :=
    j6 (a + acA, t)
  have dk8 : G.og gamma (Icc (0 : ℝ) 1) := by
    intro s hs
    exact kN s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have fLb : G.og sigma (Icc (0 : ℝ) 1) := by
    intro s hs
    exact oO s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hzero : sigma 0 = gamma 0 := by
    rw [hstart, oC, cs4 1 a]
  have abx : deriv (fun s => extChartAt (𝓡 2) (sigma 0) (sigma s)) 0 =
      deriv (fun s => extChartAt (𝓡 2) (sigma 0) (gamma s)) 0 := by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    rw [aev.deriv, hderiv.deriv, uDV a]
  have heq := fLb.b4f dk8
    (convex_Icc (0 : ℝ) 1).isPreconnected (t₀ := 0) (by simp)
    (sigma 0) (by simp) hzero abx
  simpa only [ao4, hlast] using (heq 1 (by simp)).self_of_nhds
theorem uDW
    {u : ℝ × ℝ → d6} {height : ℝ → ℝ} {R : ℝ}
    (hu : ∀ t, Function.Periodic (fun a => u (a, t)) acA)
    (ju : ∀ a : ℝ, 0 < height a ∧ height a ≤ R ∧
      (∀ t ∈ Ioo (0 : ℝ) (height a), 1 < ‖u (a, t)‖ ∧ ‖u (a, t)‖ < 2) ∧
      (height a = R ∨ ‖u (a, height a)‖ = 1 ∨ ‖u (a, height a)‖ = 2)) :
    Function.Periodic height acA := by
  intro a
  apply uDX (q := fun t => u (a, t))
    (ju (a + acA)).1 (ju a).1
    (ju (a + acA)).2.1 (ju a).2.1
  · intro t ht
    simpa only [hu t a] using (ju (a + acA)).2.2.1 t ht
  · exact (ju a).2.2.1
  · simpa only [hu (height (a + acA)) a] using
      (ju (a + acA)).2.2.2
  · exact (ju a).2.2.2
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Matrix ENNReal
namespace PoincareMT
theorem uHK
    (N : ajz) (e : d6 → d6)
    (he : Differentiable ℝ e) {height : ℝ → ℝ} (hh : Measurable height)
    {l u delta r alpha R rho kappa : ℝ}
    (hlu : l < u) (p8 : u ≤ l + acA)
    (uj : aki N.metric 1 l u = r)
    (hdelta : 0 < delta) (aGb : delta < 1 / 100) (hr : 0 < r)
    (aqn : N.bdL delta r) (aal : 100 * delta / r ≤ alpha)
    (hR : 0 < R) (jD : 0 < rho) (aaS : 0 < kappa)
    (hangle : kappa * rho ≤ Real.pi / 4) (cll : rho ≤ r / (400 * delta))
    (aeW : aAU N.metric < (1 - delta) ^ 2 * R * (r / 10))
    (ju : ∀ a ∈ Ioo l u,
      aD1 N.metric N.connection 1 a ≤ alpha → 0 ≤ height a)
    (acX : ∀ a ∈ Ioo l u,
      aD1 N.metric N.connection 1 a ≤ alpha →
      InjOn (fun t => e !₂[a, t]) (Icc 0 (height a)))
    (hfocus : ∀ a ∈ Ioo l u,
      aD1 N.metric N.connection 1 a ≤ alpha →
      ∀ b ∈ Ioo l u,
        aD1 N.metric N.connection 1 b ≤ alpha → a < b →
        (∃ t ∈ Icc 0 (height a), ∃ s ∈ Icc 0 (height b), e !₂[a, t] = e !₂[b, s]) →
        Real.cos (kappa * rho) * aki N.metric 1 a b ≤
          (Real.sin (kappa * rho) / kappa) *
            aMs N.metric N.connection 1 a b)
    (d7 : ∀ x : d6, x 0 ∈ Ioo l u →
      aD1 N.metric N.connection 1 (x 0) ≤ alpha →
      x 1 ∈ Icc 0 (height (x 0)) → ∀ v : d6,
        (1 - delta) ^ 2 *
          (aot N.metric 1 (x 0) ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
          N.metric.inner (e x) (mfderiv (𝓡 2) (𝓡 2) e x v) (mfderiv (𝓡 2) (𝓡 2) e x v))
    (himage : ∀ x : d6, x 0 ∈ Ioo l u →
      aD1 N.metric N.connection 1 (x 0) ≤ alpha →
      x 1 ∈ Icc 0 (height (x 0)) → e x ∈ ap4) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc l u ∧
      (∫ s in E, aot N.metric 1 s) < r / 50 ∧
      let S := (Ioo l u ∩
        {s | aD1 N.metric N.connection 1 s ≤ alpha}) \ E
      let Z := S ∩ {s | height s < R}
      MeasurableSet S ∧ MeasurableSet Z ∧
      InjOn e {z : d6 | z 0 ∈ S ∧ z 1 ∈ Icc 0 (height (z 0))} ∧
      InjOn (fun a => e !₂[a, height a]) Z ∧
      eNR N alpha l u < r / 100 ∧
      dmV N S height R < r / 10 ∧
      87 * r / 100 < ∫ s in Z, aot N.metric 1 s := by
  let X := Ioo l u ∩
    {s | aD1 N.metric N.connection 1 s ≤ alpha}
  have hX : X ⊆ Ioo l u := inter_subset_left
  have hXm : MeasurableSet X := measurableSet_Ioo.inter (measurableSet_le
    (fKZ N (by norm_num : (1 : ℝ) ≠ 0)).measurable
    measurable_const)
  obtain ⟨E, hE, bai, uHL, hinj⟩ :=
    uHM N e height hlu hX
      jD aaS hangle (fun a ha => acX a ha.1 ha.2)
      (fun a ha b hb hab nZ => hfocus a ha.1 ha.2 b hb.1 hb.2 hab nZ)
  have h9s : aMs N.metric N.connection 1 l u < delta :=
    aqn l u hlu.le p8 uj.le
  have h9I : (∫ s in E, aot N.metric 1 s) < r / 50 := by
    have hstrict := uHL.trans_lt (mul_lt_mul_of_pos_left h9s
      (by positivity : 0 < 8 * rho))
    have jg := (le_div_iff₀ (by positivity : 0 < 400 * delta)).mp cll
    apply hstrict.trans_le
    nlinarith only [jg]
  let S := X \ E
  let Z := S ∩ {s | height s < R}
  have hS : MeasurableSet S := hXm.diff hE
  have hZ : MeasurableSet Z := hS.inter (measurableSet_lt hh measurable_const)
  have hSsub : S ⊆ Icc l u := sdiff_subset.trans (hX.trans Ioo_subset_Icc_self)
  have aqO : ENNReal.ofReal ((1 - delta) ^ 2) *
      (∫⁻ s in S, ENNReal.ofReal (aot N.metric 1 s) *
        ENNReal.ofReal (height s)) ≤ ENNReal.ofReal (aAU N.metric) := by
    apply oE6 N.metric he hS hh
      (bWE N (by norm_num : (1 : ℝ) ≠ 0)).continuous.measurable
      hinj
    · intro x hx ht v
      exact d7 x hx.1.1 hx.1.2 ht v
    · rintro _ ⟨x, hx, rfl⟩
      exact himage x hx.1.1.1 hx.1.1.2 hx.2
  have hc : 0 < 1 - delta := by linarith
  have atN := uHI N hS hSsub hh hc hR hr
    aqO aeW
  have tW := uHG N
    hdelta hr hlu.le uj p8 aqn aal
  have uHN : InjOn (fun a => e !₂[a, height a]) Z := by
    intro a ha b hb hab
    have hpair : !₂[a, height a] = !₂[b, height b] := by
      apply hinj
      · exact ⟨ha.1, ⟨ju a ha.1.1.1 ha.1.1.2, le_rfl⟩⟩
      · exact ⟨hb.1, ⟨ju b hb.1.1.1 hb.1.1.2, le_rfl⟩⟩
      · exact hab
    have jU := congrArg (fun z : d6 => z 0) hpair
    simpa only [Matrix.cons_val_zero] using jU
  refine ⟨E, hE, bai, h9I, hS, hZ, hinj, uHN, tW, atN, ?_⟩
  have b0R := uHC N hlu.le hE bai hh
    (alpha := alpha) (R := R)
  dsimp only at b0R
  change aki N.metric 1 l u -
      eNR N alpha l u -
      (∫ s in E, aot N.metric 1 s) -
      dmV N S height R ≤
    ∫ s in Z, aot N.metric 1 s at b0R
  rw [uj] at b0R
  change 87 * r / 100 < ∫ s in Z, aot N.metric 1 s
  linarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uOu
    (G : RiemannianMetric 2 d6)
    {u : ℝ × ℝ → d6} {a t c speed : ℝ}
    (hu : DifferentiableAt ℝ u (a, t))
    (hbound : ∀ v : ℝ × ℝ, c ^ 2 * (speed ^ 2 * v.1 ^ 2 + v.2 ^ 2) ≤
      G.inner (u (a, t)) (fderiv ℝ u (a, t) v) (fderiv ℝ u (a, t) v)) :
    c ^ 2 * speed ≤ G.zR
      (fun z : d6 => u (z 0, z 1)) !₂[a, t] := by
  let P : d6 → ℝ × ℝ := fun z => (z 0, z 1)
  have hP : Qt P
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).prod
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)) !₂[a, t] :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 !₂[a, t] 0).prodMk
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 !₂[a, t] 1)
  have hchain := hu.hasFDerivAt.comp !₂[a, t] hP
  have hd (v : d6) :
      mfderiv (𝓡 2) (𝓡 2) (fun z : d6 => u (z 0, z 1)) !₂[a, t] v =
        fderiv ℝ u (a, t) (v 0, v 1) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (u ∘ P) !₂[a, t] v = fderiv ℝ u (a, t) (v 0, v 1)
    rw [hchain.fderiv]
    rfl
  apply oHn G
  intro v
  rw [hd]
  exact hbound (v 0, v 1)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem iap
    {I : Type*} (face : I → auq d6)
    (F : I → Qk d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (i : I) (k : Fin 3) :
    (fun t : ℝ => F i (AffineMap.lineMap (b i (k + 1)) (b i ((k + 1) + 1)) t)) ''
      Icc (0 : ℝ) 1 = ((face i).boundary k).map '' Icc (0 : ℝ) 1 := by
  rw [go5, fq, image_comp]
  congr 1
  unfold affineSegment
  apply image_congr
  intro t _
  simp only [adz, AffineMap.lineMap_apply_module]
  module
theorem oGo
    {I : Type*} (N : ajz)
    (face : I → auq d6)
    (F : I → Qk d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, Qg (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qg (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (Q : ∀ i, RiemannianMetric.a5j N.metric (awf (F i) (b i)))
    {a b0 : ℝ} (hab : a ≤ b0)
    (bte : InjOn (r9 1) (Icc a b0))
    (T : Finset (I × Fin 3))
    (dak : ∀ p ∈ T, ∀ q : I × Fin 3,
      au9 face q.1 q.2 = au9 face p.1 p.2 → q = p)
    (himage : ∀ p ∈ T, ((face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆
      r9 1 '' Icc a b0) :
    (∑ p ∈ T, |a31 N.connection (F p.1) (b p.1) (Q p.1)
      (p.2 + 1) ((p.2 + 1) + 1)|) ≤
        aMs N.metric N.connection 1 a b0 := by
  classical
  have hex (p : I × Fin 3) : ∃ lo hi : ℝ, p ∈ T →
      a ≤ lo ∧ lo < hi ∧ hi ≤ b0 ∧
      ((face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 =
        r9 1 '' Icc lo hi ∧
      |a31 N.connection (F p.1) (b p.1) (Q p.1)
        (p.2 + 1) ((p.2 + 1) + 1)| ≤
          aMs N.metric N.connection 1 lo hi := by
    by_cases hp : p ∈ T
    · have hne : p.2 + 1 ≠ (p.2 + 1) + 1 := by
        have h (k : Fin 3) : k + 1 ≠ (k + 1) + 1 := by fin_cases k <;> decide
        exact h p.2
      obtain ⟨lo, hi, hlo, hlt, hhi, kH, aqn⟩ :=
        uKv N (F p.1) (b p.1)
          (hF p.1) (hFi p.1) (hsource p.1) (Q p.1) hne (by norm_num : (1 : ℝ) ≠ 0)
          bte (by rw [iap face F b fq]; exact himage p hp)
      rw [iap face F b fq] at kH
      exact ⟨lo, hi, fun _ => ⟨hlo, hlt, hhi, kH, aqn⟩⟩
    · exact ⟨0, 0, fun hp' => (hp hp').elim⟩
  choose lo hi z4 using hex
  have hsum := (uJT
    N face F b hsource fq hinj hinter hab (r9 1)
    (bqB 1).continuous.continuousOn bte T lo hi
    (fun p hp => ⟨(z4 p hp).1, (z4 p hp).2.1, (z4 p hp).2.2.1⟩)
    dak (fun p hp => (z4 p hp).2.2.2.1)).2
  exact (Finset.sum_le_sum fun p hp => (z4 p hp).2.2.2.2).trans hsum
open Classical in
theorem uKw
    {I : Type*} [Fintype I] (N : ajz)
    (face : I → auq d6)
    (F : I → Qk d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, Qg (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qg (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (Q : ∀ i, RiemannianMetric.a5j N.metric (awf (F i) (b i)))
    {a b0 : ℝ} (hab : a ≤ b0)
    (bte : InjOn (r9 1) (Icc a b0))
    {gamma : ℝ → d6} (hg : Qo ℝ ∞ gamma) {c d : ℝ}
    (ow : N.metric.og gamma (Icc c d)) (dQe : InjOn gamma (Icc c d))
    (hunit : ∀ p ∈ Icc c d,
      N.metric.inner (gamma p) (deriv gamma p) (deriv gamma p) = 1)
    (alR : ∀ p : I × Fin 3,
      (∀ q : I × Fin 3,
        au9 face q.1 q.2 = au9 face p.1 p.2 → q = p) →
      ((face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆
        r9 1 '' Icc a b0 ∨
      ((face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆ gamma '' Icc c d) :
    (∑ p : I × Fin 3, if ∀ q : I × Fin 3,
        au9 face q.1 q.2 = au9 face p.1 p.2 → q = p then
      a31 N.connection (F p.1) (b p.1) (Q p.1)
        (p.2 + 1) ((p.2 + 1) + 1) else 0) ≤
      aMs N.metric N.connection 1 a b0 := by
  classical
  let turn (p : I × Fin 3) := a31 N.connection
    (F p.1) (b p.1) (Q p.1) (p.2 + 1) ((p.2 + 1) + 1)
  let unpaired (p : I × Fin 3) := ∀ q : I × Fin 3,
    au9 face q.1 q.2 = au9 face p.1 p.2 → q = p
  let onCircle (p : I × Fin 3) := ((face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆
    r9 1 '' Icc a b0
  let T := Finset.univ.filter (fun p => unpaired p ∧ onCircle p)
  have hbound : (∑ p ∈ T, |turn p|) ≤
      aMs N.metric N.connection 1 a b0 :=
    oGo N face F b hF hFi hsource fq
      hinj hinter Q hab bte T
      (fun p hp => (Finset.mem_filter.mp hp).2.1)
      (fun p hp => (Finset.mem_filter.mp hp).2.2)
  change (∑ p : I × Fin 3, if unpaired p then turn p else 0) ≤ _
  have acM (p : I × Fin 3) : (if unpaired p then turn p else 0) ≤
      if p ∈ T then |turn p| else 0 := by
    by_cases hu : unpaired p
    · by_cases hc : onCircle p
      · have hp : p ∈ T := by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hu, hc⟩
        simpa only [if_pos hu, if_pos hp] using le_abs_self (turn p)
      · have hp : p ∉ T := by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun h => hc h.2
        have himage := (alR p hu).resolve_left hc
        have hzero : turn p = 0 := by
          apply jxc N.connection
            (F p.1) (b p.1) (hF p.1) (hFi p.1) (hsource p.1) (Q p.1)
            (by have h (k : Fin 3) : k + 1 ≠ (k + 1) + 1 := by fin_cases k <;> decide
                exact h p.2) hg ow dQe hunit
          rw [iap face F b fq]
          exact himage
        simp only [if_pos hu, if_neg hp, hzero, le_refl]
    · have hp : p ∉ T := by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => hu h.1
      simp only [if_neg hu, if_neg hp, le_refl]
  calc
    _ ≤ ∑ p : I × Fin 3, if p ∈ T then |turn p| else 0 :=
      Finset.sum_le_sum fun p _ => acM p
    _ = ∑ p ∈ T, |turn p| := by simp
    _ ≤ _ := hbound
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uMi
    (e : d6 → d6) (he : Qo ℝ ∞ e)
    (F : Qk d6 d6)
    (hF : (F : d6 → d6) = e)
    (hFi : Qe ℝ ∞ F.symm F.target)
    {target : ℝ → d6} (htarget : Qo ℝ ∞ target) :
    volume {a : ℝ | ∃ t s : ℝ,
      !₂[a, t] ∈ F.source ∧ e !₂[a, t] = target s ∧
      Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, t]) ∧
      ¬ LinearIndependent ℝ
        (![deriv target s, fderiv ℝ e !₂[a, t] !₂[0, 1]] :
          Fin 2 → d6)} = 0 := by
  classical
  let J := target ⁻¹' F.target
  let q : ℝ → d6 := F.symm ∘ target
  let f : ℝ → ℝ := fun s => q s 0
  have hJ : IsOpen J := F.open_target.preimage htarget.continuous
  have hq : Qe ℝ ∞ q J :=
    hFi.comp htarget.contDiffOn (fun _ hs => hs)
  have hdq (s : ℝ) (hs : s ∈ J) : DifferentiableAt ℝ q s :=
    (hq.contDiffAt (hJ.mem_nhds hs)).differentiableAt (by simp)
  have hdf (s : ℝ) (hs : s ∈ J) : HasDerivAt f (deriv q s 0) s :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (q s) 0).comp_hasDerivAt s
      (hdq s hs).hasDerivAt
  have hf : DifferentiableOn ℝ f J := fun s hs =>
    (hdf s hs).differentiableAt.differentiableWithinAt
  apply measure_mono_null ?_
    (Poincare.Analysis.oHg hJ hf)
  rintro a ⟨t, s, hsource, hpoint, l7, azZ⟩
  have hs : s ∈ J := by
    change target s ∈ F.target
    rw [← hpoint, ← hF]
    exact F.map_source hsource
  have hqs : q s = !₂[a, t] := by
    change F.symm (target s) = !₂[a, t]
    rw [← hpoint, ← hF]
    exact F.left_inv hsource
  have hlift : (e ∘ q) =ᶠ[𝓝 s] target := by
    filter_upwards [hJ.mem_nhds hs] with z hz
    change e (F.symm (target z)) = target z
    rw [← hF]
    exact F.right_inv hz
  have hchain : HasDerivAt (e ∘ q)
      (fderiv ℝ e (q s) (deriv q s)) s :=
    (he.differentiable (by simp) (q s)).hasFDerivAt.comp_hasDerivAt s
      (hdq s hs).hasDerivAt
  have hd : fderiv ℝ e !₂[a, t] (deriv q s) = deriv target s := by
    rw [← hqs]
    exact (hchain.congr_of_eventuallyEq hlift.symm).deriv.symm
  have hinj : Function.Injective (fderiv ℝ e !₂[a, t]) := by
    simpa only [TangentSpace, mfderiv_eq_fderiv] using l7
  have aJ1 : (!₂[0, 1] : d6) ≠ 0 := by
    intro hz
    have h := congrArg (fun v : d6 => v 1) hz
    norm_num at h
  have hnonzero : fderiv ℝ e !₂[a, t] !₂[0, 1] ≠ 0 := by
    intro hz
    apply aJ1
    apply hinj
    simpa only [map_zero] using hz
  rw [linearIndependent_fin2] at azZ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at azZ
  have hscalar : ∃ c : ℝ,
      c • fderiv ℝ e !₂[a, t] !₂[0, 1] = deriv target s := by
    by_contra hn
    push Not at hn
    exact azZ ⟨hnonzero, hn⟩
  obtain ⟨c, hc⟩ := hscalar
  have uMj : deriv q s = c • (!₂[0, 1] : d6) := by
    apply hinj
    rw [map_smul, hd, hc]
  refine ⟨s, ⟨hs, ?_⟩, ?_⟩
  · rw [(hdf s hs).deriv, uMj]
    simp only [PiLp.smul_apply, Matrix.cons_val_zero, smul_zero]
  · change q s 0 = a
    rw [hqs]
    rfl
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Metric Complex
open scoped ContDiff ENNReal Topology
namespace PoincareMT.M64.aES
open amO
open Poincare.Analysis.Sobolev.Euclidean (ac4)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {m n : ℕ}
local notation "Source" => EuclideanSpace ℝ (Fin m)
local notation "Target" => EuclideanSpace ℝ (Fin n)
theorem uyX
    {R : ℝ} (hR : 0 < R) {H : ℂ → Source} {F : Source → Target} {T : Set Source}
    (hT : IsOpen T) (hF : Qe ℝ ∞ F T)
    (hc : Qe ℝ 1 H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}))
    (hs : Qe ℝ ∞ H (ball (0 : ℂ) R ∩ {z | 0 < z.im}))
    (hHT : MapsTo H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) T)
    (h1 : MemLp (fun z => fderiv ℝ (amD H) z 1) 2
      (volume.restrict (ball (0 : ℂ) R ∩ {z | 0 < z.im})))
    (hI : MemLp (fun z => fderiv ℝ (amD H) z I) 2
      (volume.restrict (ball (0 : ℂ) R ∩ {z | 0 < z.im}))) :
    ∀ j, ac4 2 2 (fun p => (F (H (aDC p))) j) (cQG R) := by
  let K := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
  let W := ball (0 : ℂ) R ∩ {z | 0 < z.im}
  have hK : Qh K := (isCompact_closedBall (0 : ℂ) R).inter_right
    (isClosed_le continuous_const continuous_im)
  have hW : IsOpen W := (atB.bsY hR).1
  have hWK : W ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  have hKD : UniqueDiffOn ℝ K := (atB.bsY hR).2.2.1
  have hfinite : volume W < ⊤ := lt_of_le_of_lt (measure_mono hWK) hK.measure_lt_top
  let : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hfinite.ne
  have hD : Qm (fderivWithin ℝ H K) K := hc.continuousOn_fderivWithin hKD le_rfl
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hD
  have hXg (z : ℂ) (hz : z ∈ W) : fderiv ℝ H z = fderivWithin ℝ H K z := by
    rw [fderivWithin_of_mem_nhds (mem_of_superset (hW.mem_nhds hz) hWK)]
  have oCD (v : ℂ) (hv : ‖v‖ = 1) (z : ℂ) (hz : z ∈ W) :
      ‖fderiv ℝ H z v‖ ≤ A := by
    rw [hXg z hz]
    exact ((fderivWithin ℝ H K z).le_opNorm v).trans
      (by simpa only [hv, mul_one] using hA z (hWK hz))
  have oCE (v : ℂ) (hv : ‖v‖ = 1) :
      MemLp (fun z => fderiv ℝ H z v) 2 (volume.restrict W) := by
    have hcont : Qm (fun z => fderiv ℝ H z v) W :=
      (hs.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const
    apply MemLp.mono_exponent (q := ⊤) _ le_top
    apply memLp_top_of_bound (hcont.aestronglyMeasurable hW.measurableSet) A
    filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
    exact oCD v hv z hz
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have uzO : MemLp H 2 (volume.restrict W) := by
    apply MemLp.mono_exponent (q := ⊤) _ le_top
    apply memLp_top_of_bound (hs.continuousOn.aestronglyMeasurable hW.measurableSet) C
    filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
    exact hC z (hWK hz)
  have hbase := uzI hW hs uzO
    (oCE 1 (by simp)) (oCE I (by simp)) h1 hI
  have hpre : aDC ⁻¹' W = cQG R :=
    jwy R
  rw [hpre] at hbase
  have hPK (p : Plane) (hp : p ∈ cQG R) : aDC p ∈ K :=
    hWK (show aDC p ∈ W from by rw [← hpre] at hp; exact hp)
  have hPW (p : Plane) (hp : p ∈ cQG R) : aDC p ∈ W := by
    rw [← hpre] at hp
    exact hp
  have hps : Qe ℝ ∞ (H ∘ aDC) (cQG R) := by
    rw [← hpre]
    exact aDC.toContinuousLinearEquiv.contDiffOn_comp_iff.mpr hs
  have ad5 := jwB hR
  have lbj : volume (cQG R) < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure) (by
      rw [ad5.2.2.2.2]
      exact ad5.2.2.1.measure_lt_top)
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn
    (hF.continuousOn.comp hc.continuousOn hHT)
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen hT (by simp)).comp hc.continuousOn hHT)
  have laE : Qe ℝ 1 (fderiv ℝ F) T :=
    hF.fderiv_of_isOpen hT (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn
    ((laE.continuousOn_fderiv_of_isOpen hT le_rfl).comp hc.continuousOn hHT)
  apply uyA (A := A) ad5.1 lbj hT hps hbase hF
    (fun p hp => hHT (hPK p hp))
    (fun p hp => hC0 _ (hPK p hp)) (fun p hp => hC1 _ (hPK p hp))
    (fun p hp => hC2 _ (hPK p hp))
  intro i p hp
  change ‖fderiv ℝ (H ∘ aDC) p (EuclideanSpace.single i 1)‖ ≤ A
  have hd : fderiv ℝ (H ∘ aDC) p =
      (fderiv ℝ H (aDC p)).comp
        aDC.toContinuousLinearEquiv.toContinuousLinearMap :=
    aDC.toContinuousLinearEquiv.comp_right_fderiv
  rw [hd]
  change ‖fderiv ℝ H (aDC p)
    (aDC (EuclideanSpace.single i 1))‖ ≤ A
  exact oCD _ (by simp) _ (hPW p hp)
end PoincareMT.M64.aES
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter Metric Complex
open scoped ContDiff Topology
namespace PoincareMT.M64.aES
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {n : ℕ}
local notation "Target" => EuclideanSpace ℝ (Fin (n + 1))
private theorem lbg (p : Plane) (hp : p 0 = 0) :
    aDC p = (p 1 : ℂ) := by
  simp [aDC, LinearIsometryEquiv.trans_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply, oAJ, hp]
theorem uyW
    {R : ℝ} (hR : 0 < R) {u : ℂ → Target}
    (hc : Qe ℝ 1 u (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}))
    (hs : Qe ℝ ∞ u (ball (0 : ℂ) R ∩ {z | 0 < z.im}))
    (ht : ∀ s : ℝ, |s| ≤ R → ∀ j : Fin (n + 1), j ≠ 0 → u (s : ℂ) j = 0)
    (hn : ∀ s : ℝ, |s| ≤ R →
      (fderivWithin ℝ u (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) (s : ℂ) I) 0 = 0) :
    Qe ℝ 1 (u ∘ aDC) (cfR R) ∧
      Qe ℝ ∞ (u ∘ aDC) (cQG R) ∧
      (∀ j : Fin (n + 1), j ≠ 0 → ∀ p ∈ cfR R,
        p 0 = 0 → (u ∘ aDC) p j = 0) ∧
      ∀ p ∈ cfR R, p 0 = 0 →
        (fderivWithin ℝ (u ∘ aDC) (cfR R) p
          (EuclideanSpace.single 0 1)) 0 = 0 := by
  let e := aDC.toContinuousLinearEquiv
  have hpc : Qe ℝ 1 (u ∘ aDC) (cfR R) := by
    rw [← fKP]
    exact e.contDiffOn_comp_iff.mpr hc
  have hps : Qe ℝ ∞ (u ∘ aDC) (cQG R) := by
    rw [← jwy]
    exact e.contDiffOn_comp_iff.mpr hs
  have oCx (p : Plane) (hp : p ∈ cfR R) (h0 : p 0 = 0) :
      |p 1| ≤ R := by
    have hh : ‖aDC p‖ ≤ R := by
      rw [aDC.norm_map]
      exact mem_closedBall_zero_iff.mp hp.1
    simpa only [lbg p h0, norm_real, Real.norm_eq_abs] using hh
  refine ⟨hpc, hps, ?_, ?_⟩
  · intro j hj p hp h0
    simpa only [Function.comp_apply, lbg p h0] using
      ht (p 1) (oCx p hp h0) j hj
  · intro p hp h0
    have hd : fderivWithin ℝ (u ∘ aDC) (cfR R) p =
        (fderivWithin ℝ u (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im})
          (aDC p)).comp e.toContinuousLinearMap := by
      rw [← fKP]
      exact e.comp_right_fderivWithin (by
        change UniqueDiffWithinAt ℝ
          (aDC ⁻¹' (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im})) p
        rw [fKP]
        exact (jwB hR).2.2.2.1 p hp)
    rw [hd]
    change (fderivWithin ℝ u (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im})
      (aDC p) (aDC (EuclideanSpace.single 0 1))) 0 = 0
    rw [h8D, if_pos rfl, lbg p h0]
    exact hn (p 1) (oCx p hp h0)
theorem uy2
    {R : ℝ} {u : ℂ → Target}
    (hu : Qe ℝ 2 (u ∘ aDC) (cfR R)) :
    Qe ℝ 2 u (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) := by
  rw [← fKP] at hu
  exact aDC.toContinuousLinearEquiv.contDiffOn_comp_iff.mp hu
end PoincareMT.M64.aES
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
structure la4 (F : bY n M (Icc a b)) (time : ℝ)
    (f : aW → M) (r epsilon width : ℝ) : Prop where
  anr : 0 < width
  h8w : width < 1 / 2
  a9X : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => f (g8 x width))
  eNi : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => f (g8 x (1 - width)))
  ux2 : Function.Periodic (fun x => f (g8 x width)) c9
  ux3 : Function.Periodic (fun x => f (g8 x (1 - width))) c9
  h8x : ∀ x, jV (n := n) (fun y => f (g8 y width)) x ≠ 0
  jwk : ∀ x, jV (n := n) (fun y => f (g8 y (1 - width))) x ≠ 0
  jwl : |aik F (fun y _ => f (g8 y width)) time -
    aik F (fun y _ => f (g8 y 0)) time| < epsilon
  jwm : |aik F (fun y _ => f (g8 y (1 - width))) time -
    aik F (fun y _ => f (g8 y 1)) time| < epsilon
  jwi : r / 4 < aik F (fun y _ => f (g8 y width)) time
  jwh : ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
    akH F (fun y _ => f (g8 y width)) time alpha beta ≤ r / 4 →
    aNF F (fun y _ => f (g8 y width)) time alpha beta < (7 / 800 : ℝ)
theorem ux4 [T2Space M] [CompactSpace M]
    (F : bY n M (Icc a b)) {time : ℝ} (htime : time ∈ Icc a b)
    {f : aW → M} (hf : Qg (𝓡 2) (𝓡 n) 2 f S)
    (hi : Qg (𝓡 2) (𝓡 n) ∞ f aHP)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1,
      Function.Periodic (fun x => f (g8 x s)) c9)
    (d5u : ∀ x, jV (n := n) (fun y => f (g8 y 0)) x ≠ 0)
    (jwn : ∀ x, jV (n := n) (fun y => f (g8 y 1)) x ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (uj : r / 2 < aik F (fun y _ => f (g8 y 0)) time)
    (aqn : ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
      akH F (fun y _ => f (g8 y 0)) time alpha beta ≤ r / 2 →
      aNF F (fun y _ => f (g8 y 0)) time alpha beta < (3 / 400 : ℝ))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 4 ∧
      ∀ width : ℝ, 0 < width → width < delta →
        la4 F time f r epsilon width := by
  let : Nonempty M := ⟨f (g8 0 0)⟩
  obtain ⟨dimension, e, he, hemb, hinj⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨U, rho, hU, heU, jD, hre, _hmin, _huniq⟩ :=
    u9.czj e hemb he hinj
  let tolerance := min epsilon (min (r / 8) (1 / 800))
  have a2B : 0 < tolerance := lt_min hepsilon (lt_min (by positivity) (by norm_num))
  have h8y : tolerance ≤ r / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have aR4 : tolerance ≤ (1 / 800 : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨aeY, aPB, dkQ⟩ := oB3
    F he hU heU jD hre htime hf hp (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      d5u a2B
  obtain ⟨awi, bov, eqH⟩ := oB3
    F he hU heU jD hre htime hf hp (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
      jwn hepsilon
  let delta := min (1 / 4) (min aeY awi)
  refine ⟨delta, lt_min (by norm_num) (lt_min aPB bov), min_le_left _ _, ?_⟩
  intro width oT cQ
  have kF : width < 1 / 2 := cQ.trans_le ((min_le_left _ _).trans (by norm_num))
  have nW : width ∈ Ioo (0 : ℝ) 1 := ⟨oT, by linarith⟩
  have apz : 1 - width ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith
  have hd0 : |width - 0| < aeY := by
    simpa only [sub_zero, abs_of_pos oT] using
      cQ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hd1 : |(1 - width) - 1| < awi := by
    rw [show (1 - width) - 1 = -width by ring, abs_neg, abs_of_pos oT]
    exact cQ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ux5, oB4⟩ := dkQ width (Ioo_subset_Icc_self nW) hd0
  obtain ⟨ux6, laX⟩ := eqH (1 - width) (Ioo_subset_Icc_self apz) hd1
  have p8 : 0 ≤ c9 := by unfold c9; positivity
  have hlen0 := (oB4 0 c9 p8 (by simp)).1
  have cOM := (laX 0 c9 p8 (by simp)).1
  refine {
    anr := oT
    h8w := kF
    a9X := jwo le_rfl hi nW
    eNi := jwo le_rfl hi apz
    ux2 := hp width (Ioo_subset_Icc_self nW)
    ux3 := hp (1 - width) (Ioo_subset_Icc_self apz)
    h8x := ux5
    jwk := ux6
    jwl := hlen0.trans_le (min_le_left _ _)
    jwm := cOM
    jwi := ?_
    jwh := ?_ }
  · have yJ := (abs_lt.mp (hlen0.trans_le h8y)).1
    change -(r / 8) < aik F (fun y _ => f (g8 y width)) time -
      aik F (fun y _ => f (g8 y 0)) time at yJ
    linarith
  · intro alpha beta hab hper tO
    have cF3 := oB4 alpha beta hab hper
    have ae1f := (abs_lt.mp (cF3.1.trans_le h8y)).1
    have hsource := aqn alpha beta hab hper (by linarith)
    have ae1g := (abs_lt.mp (cF3.2.trans_le aR4)).2
    linarith
end PoincareMT.M64.aES
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Bundle
open scoped Topology ContDiff Manifold
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
  [Qc lQ M] [Qf (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Icc a b)}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
set_option maxHeartbeats 1600000 in
theorem uaj (aoN : aLi.{u})
    (compact : Qh (univ : Set M)) (V : cln F)
    (C : bmm V.flow.geometry Gamma zeta)
    (circumference : ℕ → ℝ) (h : ∀ k, 0 < circumference k)
    (hlt : ∀ k, circumference k < 1) (hzero : Tendsto circumference atTop (𝓝 0))
    (z : abk) {r s ell : ℝ} (hrs : r ≤ s)
    (hsub : Icc r s ⊆ Ioo a b) (hell : 0 < ell)
    (uj : ∀ k, ell ≤ aik
      (V.flow.geometry.product (circumference k) (h k)).flow
      ((C.solutions (circumference k) (h k)).curve z) r)
    (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i)
    (qO : ∀ k t x, t ∈ Icc r s → ∀ i,
      aiN (V.flow.geometry.product (circumference k) (h k)).flow
        ((C.solutions (circumference k) (h k)).curve z) i t x ≤ B i) :
    ∃ select : ℕ → ℕ, StrictMono select ∧
      ∃ L : bFj F (Ioo r s),
        (∀ t ∈ Ioo r s, ∀ x,
          jV (n := 3) (fun q => qo (L.loops q) x) t =
            adK F (fun y q => qo (L.loops q) y) t x) ∧
        ∀ t : Ioo r s, Tendsto
          (fun k => als (F.metric t)
            ((C.solutions (circumference (select k)) (h (select k))).projected
              ⟨t, Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self t.property))⟩ z))
          atTop (𝓝 (als (F.metric t) (L.loops t))) := by
  classical
  let G := V.flow.geometry
  let P (k : ℕ) := G.product (circumference k) (h k)
  obtain ⟨phi, jw, hc, oC, bCw, dml, b0I, gtK, oM, hj, hslope⟩ :=
    uaa C circumference h hlt hzero z hrs hsub hell
      uj B hB qO
  let c := fun k x t => (C.solutions (circumference k) (h k)).curve z (phi k x) t
  have hC : 0 ≤ (3 : ℝ) ^ 2 * G.K0 := mul_nonneg (sq_nonneg _) G.nonnegative.1
  have hRm (t : ℝ) (ht : t ∈ Icc r s) (p : M) :
      (F.connection t).iQ p ≤ (3 : ℝ) ^ 2 * G.K0 :=
    uai G.bounds G.nonnegative.1
      (Ioo_subset_Icc_self (hsub ht)) p
  obtain ⟨select, ao3, clim, hpoint, hsmooth, p8, ad5, lC⟩ :=
    uak compact P c hc hrs hsub hC hRm
      (fun k => aik (P k).flow
        ((C.solutions (circumference k) (h k)).curve z) r / c9)
      oC ⟨dml, gtK, fun k t x ht => (oM k t x ht).2⟩ hj b0I
      (fun k t x ht => (oM k t x ht).1)
      (fun t ht x => hslope t (Ioo_subset_Icc_self ht) x)
  let Ω : Set (ℝ × ℝ) := Ioo r s ×ˢ univ
  have r8 (k : ℕ) : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞
      (fun w => (c k w.2 w.1).1) Ω := by
    let := (P k).charts.chartedSpace
    have hfst : ContMDiff (𝓡 4) (𝓡 3) ∞ (Prod.fst : (P k).charts.Point → M) :=
      contMDiff_fst.comp (P k).charts.aI7
    have hswap : Qo ℝ ∞ (fun w : ℝ × ℝ => (w.2, w.1)) :=
      contDiff_snd.prodMk contDiff_fst
    exact hfst.comp_contMDiffOn ((hc k).aoa.comp hswap.contMDiff.contMDiffOn
      (fun w hw => ⟨mem_univ _, hsub (Ioo_subset_Icc_self hw.1)⟩))
  let q : C(Ω, M) := ⟨fun w => clim w.1.2 w.1.1, hsmooth.continuousOn.domRestrict⟩
  obtain ⟨B1, hB1, kq⟩ := hj 1
  have hC0 := t9M compact
    (fun k => P (select k)) (fun k => c (select k)) (fun k => hc (select k))
    hrs hsub hC gtK hB1 hRm
    (fun k t x ht => (le_abs_self _).trans (oM (select k) t x ht).2)
    (fun k t x ht => kq (select k) t x ht) q
    (fun w => hpoint w.1.1 w.property.1 w.1.2)
  have hbase (t : ℝ) (ht : t ∈ Ioo r s) (x : ℝ) :
      Tendsto (fun p : ℕ × ℝ => (c (select p.1) p.2 t).1)
        (atTop ×ˢ 𝓝 x) (𝓝 (clim x t)) :=
    t9Z _ q hC0 ht x
  let time (t : Ioo r s) : Icc a b :=
    ⟨t, Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self t.property))⟩
  have cld : r ∈ Icc a b := Ioo_subset_Icc_self (hsub ⟨le_rfl, hrs⟩)
  obtain ⟨loops, hloops⟩ := t9z isOpen_Ioo clim hsmooth p8
    ((C.solutions (circumference 0) (h 0)).projected ⟨r, cld⟩ z)
  have hp (k : ℕ) (t : Ioo r s) : Function.Periodic (fun x => (c k x t).1) c9 :=
    fun x => congrArg Prod.fst ((hc k).periodic t (time t).property x)
  let gtM (k : ℕ) (t : Ioo r s) : yW (M := M) :=
    jt9 (fun x => (c k x t).1)
      (osx isOpen_Ioo (fun x t => (c k x t).1) (r8 k) t.property) (hp k t)
  have heval (k : ℕ) (t : Ioo r s) (x : ℝ) :
      qo (gtM k t) x = (c k x t).1 :=
    k5Z _ _ _ x
  have hconv (t : Ioo r s) : Tendsto (fun k => gtM (select k) t) atTop (𝓝 (loops t)) := by
    apply t90 isOpen_Ioo
      (fun k w => (c (select k) w.2 w.1).1) (fun w => clim w.2 w.1)
      (fun k => r8 (select k)) hsmooth hbase ?_ t.property _ _
      (fun k => heval (select k) t) (hloops t t.property)
    intro w hw
    obtain ⟨p, J, U, hJ, hU, hwJ, hwU, hJU, hsource, nQ⟩ := lC w hw
    exact ⟨p, J, U, hJ, hU, hwJ, hwU, hJU, hsource, nQ 1⟩
  have jqs (k : ℕ) (t : Ioo r s) (v : q9) :
      gtM k t v = (C.solutions (circumference k) (h k)).projected (time t) z
        (h6y (phi k) (jw k).2.1 v) := by
    apply t9U (phi k) (jw k).2.1 _ _ ?_ v
    intro x
    rw [heval]
    exact ((C.solutions (circumference k) (h k)).fHl (time t) z (phi k x)).symm
  have ual (k : ℕ) (t : Ioo r s) :
      Nonempty (aok (F.metric t) (gtM k t)) :=
    (tVN (h6y (phi k) (jw k).2.1)
      (jqs k t)).mpr
        (jsv aoN compact (C.solutions (circumference k) (h k)) (time t) z)
  have aeW (k : ℕ) (t : Ioo r s) : als (F.metric t) (gtM k t) =
      als (F.metric t) ((C.solutions (circumference k) (h k)).projected (time t) z) :=
    tVP (h6y (phi k) (jw k).2.1) (jqs k t)
  have abE (t : Ioo r s) :
      Nonempty (aok (F.metric t) (loops t)) ∧
        Tendsto (fun k => als (F.metric t)
          ((C.solutions (circumference (select k)) (h (select k))).projected (time t) z))
          atTop (𝓝 (als (F.metric t) (loops t))) := by
    have hd := k3d (P 0) t
      (V.disks (circumference 0) (h 0) t (time t).property) compact
      (fun k => gtM (select k) t) (loops t) (hconv t)
      (fun k => ual (select k) t)
    exact ⟨hd.1, hd.2.congr' (Eventually.of_forall (fun k => aeW (select k) t))⟩
  obtain ⟨L, hL, heq⟩ := t9A F isOpen_Ioo clim hsmooth
    (fun t ht x => (ad5 t ht x).2) loops hloops (fun t ht => (abE ⟨t, ht⟩).1)
  refine ⟨select, ao3, L, heq, ?_⟩
  intro t
  rw [hL]
  exact (abE t).2
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff Manifold
namespace PoincareMT.ak2
private theorem tS3 {G : aW → ℝ}
    (hG : IntegrableOn G n7 volume) {R : ℕ → ℝ}
    (hR : ∀ n, R n < 1) (hlim : Tendsto R atTop (𝓝 1)) :
    Tendsto (fun n => ∫ z in closedBall (0 : aW) (R n), G z)
      atTop (𝓝 (∫ z in n7, G z)) := by
  have hsub (n : ℕ) : closedBall (0 : aW) (R n) ⊆ n7 :=
    closedBall_subset_closedBall (hR n).le
  have aag : ∀ᵐ z : aW ∂volume, z ∉ sphere (0 : aW) 1 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using Measure.addHaar_sphere volume (0 : aW) 1
  have hh := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict n7)
    (F := fun n => (closedBall (0 : aW) (R n)).indicator G)
    (f := G) (fun z => ‖G z‖)
    (fun _ => hG.aestronglyMeasurable.indicator measurableSet_closedBall) hG.norm
    (fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _)
    (by
      filter_upwards [ae_restrict_mem (measurableSet_closedBall : MeasurableSet n7),
        ae_restrict_of_ae aag] with z hz hn
      have hz1 : ‖z‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz)
        (by simpa only [mem_sphere_zero_iff_norm] using hn)
      apply tendsto_const_nhds.congr'
      filter_upwards [hlim.eventually (lt_mem_nhds hz1)] with n hnR
      rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hnR.le)])
  have heq (n : ℕ) : (∫ z in n7, (closedBall (0 : aW) (R n)).indicator G z) =
      ∫ z in closedBall (0 : aW) (R n), G z := by
    rw [integral_indicator measurableSet_closedBall,
      Measure.restrict_restrict measurableSet_closedBall, inter_eq_left.mpr (hsub n)]
  simpa only [heq] using hh
end PoincareMT.ak2
namespace PoincareMT.aAy
open ak2
variable {M : Type*} [Qb M] [T2Space M]
  [Qc lQ M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
theorem tRF (S : aAy g connection gamma)
    (hinj : Function.Injective (gamma : q9 → M))
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (qo gamma))
    (l7 : ∀ t : ℝ, jV (n := 3) (qo gamma) t ≠ 0)
    (W : (p : M) → TangentSpace (𝓡 3) p)
    (hW : ∀ s, W (qo gamma s) = bSv.dzK connection gamma s) :
    let G := csu S.aAf
    let B := fun theta => g.inner (S.disk.map (Proofs.lT.lO theta))
      (W (S.disk.map (Proofs.lT.lO theta)))
      (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
        (Proofs.lT.lO theta) (Proofs.lT.lO theta))
    IntegrableOn G n7 volume ∧ IntervalIntegrable B volume (-Real.pi) Real.pi ∧
      2 * Real.pi ≤ (∫ z in n7, G z) - ∫ theta in (-Real.pi)..Real.pi, B theta := by
  have aDY : qo gamma = gamma ∘ al7 := by
    funext t
    exact gamma.boundary (al7 t)
  have hG := S.tS4 hinj
    (aDY ▸ hsmooth) (aDY ▸ l7)
  obtain ⟨hB, h, A, hh, hlim, a0q, hbound⟩ :=
    S.tRy hinj hsmooth l7 W hW
  obtain ⟨R0, _hR0, h4D, d4s⟩ := S.tSf
  let R := fun n => Real.exp (-h n)
  have hR (n : ℕ) : R n < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hh n))
  have dPm : Tendsto R atTop (𝓝 1) := by
    simpa only [neg_zero, Real.exp_zero, Function.comp_def, R] using
      (Real.continuous_exp.tendsto (-0)).comp hlim.neg
  have acn := tS3 hG hR dPm
  have hle : ∀ᶠ n in atTop,
      A n ≤ ∫ z in closedBall (0 : aW) (R n),
        csu S.aAf z := by
    filter_upwards [dPm.eventually (lt_mem_nhds h4D)] with n hn
    exact (hbound n).2.trans (d4s (R n) hn (hR n)).2
  have hfinal := le_of_tendsto_of_tendsto a0q acn hle
  refine ⟨hG, hB, ?_⟩
  linarith
end PoincareMT.aAy
end
end
section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff SchwartzMap ENNReal
namespace PoincareMT.avb
open aqW
def aNK {p : ℂ} (hp : ‖p‖ = 1) (s : ℝ) : q9 :=
  ⟨aoX p (s • EuclideanSpace.basisFun (Fin 2) ℝ 0), by
    rw [d6d hp]
    simp [EuclideanSpace.basisFun_apply]⟩
theorem k4M {H ε R : ℝ} (hε : 0 < ε) (hRH : R ≤ H)
    {Q : aW → Prop}
    (hQ : ∀ᵐ z ∂volume.restrict (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}), Q z) :
    ∀ᵐ r ∂volume.restrict (Icc ε R), ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) Real.pi),
      Q (r • Proofs.lT.lO θ) := by
  let K := closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}
  have hK : MeasurableSet K := isClosed_closedBall.measurableSet.inter
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have ahv : ∀ᵐ z ∂(volume : Measure aW), z ∈ K → Q z :=
    (ae_restrict_iff' hK).mp hQ
  have hangle : Icc (0 : ℝ) Real.pi ⊆ Icc (-Real.pi) Real.pi :=
    Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl
  have hm := (csr (0 : aW)).measurable
  have hdom : Measure.map (ad2 0)
      ((volume.restrict (Icc ε R)).prod (volume.restrict (Icc (0 : ℝ) Real.pi))) ≤
      (ENNReal.ofReal ε)⁻¹ • (volume : Measure aW) :=
    (Measure.map_mono (Measure.prod_mono le_rfl
    (Measure.restrict_mono hangle le_rfl)) hm).trans (eL8 0 hε)
  have hp := Measure.ae_ae_of_ae_prod (ae_of_ae_map hm.aemeasurable
    (ae_mono hdom (Measure.ae_smul_measure ahv (ENNReal.ofReal ε)⁻¹)))
  filter_upwards [hp, ae_restrict_mem measurableSet_Icc] with r hr hrI
  filter_upwards [hr, ae_restrict_mem measurableSet_Icc] with θ hθ hθI
  simp only [ad2, zero_add] at hθ
  apply hθ
  constructor
  · rw [mem_closedBall_zero_iff]
    simpa only [ad2, zero_add, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hε.le.trans hrI.1), Proofs.lT.amC, mul_one]
      using hrI.2.trans hRH
  · change 0 ≤ (r • Proofs.lT.lO θ) 1
    simp only [PiLp.smul_apply, smul_eq_mul, Proofs.lT.lO,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact mul_nonneg (hε.le.trans hrI.1) (Real.sin_nonneg_of_mem_Icc hθI)
private theorem t5j :
    ∃ R : ℝ, 0 < R ∧ ∀ {p : ℂ} (hp : ‖p‖ = 1)
    {u : Lp ℝ 2 (volume.restrict n7)}
    {d : Fin 2 → Lp ℝ 2 (volume.restrict n7)}
    {b : Lp ℝ 2 aER}
    (_htrace : bvq u d (a5q b))
    {u0 : aW → ℝ} {d0 : Fin 2 → aW → ℝ}
    (_hu0 : u =ᵐ[volume.restrict n7] u0)
    (_hd0 : ∀ i, d i =ᵐ[volume.restrict n7] d0 i)
    (b0 : C(q9, ℝ))
    (_hb0 : a5q b =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
      fun t => b0 ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩),
      let P := aoX p
      let D := fun i z => ∑ j : Fin 2,
        (fderiv ℝ P z (EuclideanSpace.basisFun (Fin 2) ℝ i)) j * d0 j (P z)
      ∀ ε : ℝ, 0 < ε → ∀ᵐ r ∂volume.restrict (Icc ε R),
        MemLp (fun θ => -r * Real.sin θ * D 0 (r • Proofs.lT.lO θ) +
          r * Real.cos θ * D 1 (r • Proofs.lT.lO θ))
            2 (volume.restrict (Icc (0 : ℝ) Real.pi)) ∧
        ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 Real.pi ∧
          (v =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)]
            fun θ => u0 (P (r • Proofs.lT.lO θ))) ∧
          v 0 = b0 (aNK hp r) ∧
          v Real.pi = b0 (aNK hp (-r)) ∧
          (∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
            v t - v s = ∫ θ in s..t,
              -r * Real.sin θ * D 0 (r • Proofs.lT.lO θ) +
                r * Real.cos θ * D 1 (r • Proofs.lT.lO θ)) ∧
          ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2),
            (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
              D i z * test z + u0 (P z) *
                fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
              r * (∫ θ in (0 : ℝ)..Real.pi,
                v θ * test (r • Proofs.lT.lO θ) *
                  Proofs.lT.lO θ i) -
                (EuclideanSpace.basisFun (Fin 2) ℝ 1) i *
                  ∫ s in (-r)..r, b0 (aNK hp s) *
                    test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  obtain ⟨R0, hR0, r7⟩ := t2a
  obtain ⟨R1, hR1, apj⟩ := fJG
  let R := min R0 (min R1 Real.pi)
  have hR : 0 < R := lt_min hR0 (lt_min hR1 Real.pi_pos)
  refine ⟨R, hR, ?_⟩
  intro p hp u d b htrace u0 d0 hu0 hd0 b0 hb0
  obtain ⟨U, D, B, hU, hD, hB, hG⟩ := r7 p hp u d b htrace
  obtain ⟨_hleft, _hcap, _hinv, C, _hC, hmap⟩ := apj p hp
  have cHt : R ≤ R0 := min_le_left _ _
  have fJH : R ≤ R1 := (min_le_right _ _).trans (min_le_left _ _)
  have hRπ : R ≤ Real.pi := (min_le_right _ _).trans (min_le_right _ _)
  let P := aoX p
  let K := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
  let D0 := fun i z => ∑ j : Fin 2,
    (fderiv ℝ P z (EuclideanSpace.basisFun (Fin 2) ℝ i)) j * d0 j (P z)
  have hP : Continuous P := (bWn p).continuous
  have asp : K ⊆ closedBall (0 : aW) R0 ∩ {z | 0 ≤ z 1} :=
    inter_subset_inter (closedBall_subset_closedBall cHt) Subset.rfl
  have jtC : K ⊆ closedBall (0 : aW) R1 ∩ {z | 0 ≤ z 1} :=
    inter_subset_inter (closedBall_subset_closedBall fJH) Subset.rfl
  have hpull : ∀ {Q : aW → Prop}, (∀ᵐ z ∂volume.restrict n7, Q z) →
      ∀ᵐ z ∂volume.restrict K, Q (P z) := by
    intro Q hQ
    exact ae_restrict_of_ae_restrict_of_subset jtC (ae_of_ae_map hP.measurable.aemeasurable
      (ae_mono hmap (Measure.ae_smul_measure hQ C)))
  have hU0 : U =ᵐ[volume.restrict K] fun z => u0 (P z) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset asp hU, hpull hu0] with z hz hz'
    exact hz.trans hz'
  have hD0 (i : Fin 2) : D i =ᵐ[volume.restrict K] D0 i := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset asp (hD i),
      ae_all_iff.mpr (fun j => hpull (hd0 j))] with z hz hd
    rw [hz]
    exact Finset.sum_congr rfl (fun j _ => congrArg (_ * ·) (hd j))
  have agL : IsClosed {z : aW | ‖z‖ = 1} :=
    isClosed_eq continuous_norm continuous_const
  obtain ⟨k5l, h6f⟩ := b0.exists_extension' agL.isClosedEmbedding_subtypeVal
  have t5k : b =ᵐ[aER] k5l := by
    have hm : MeasurableSet {z : aW | b z = k5l z} :=
      (isClosed_eq (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
        continuous_snd).measurableSet.preimage
          ((Lp.stronglyMeasurable b).measurable.prodMk k5l.continuous.measurable)
    apply (ae_map_iff Proofs.lT.aDi.continuous.measurable.aemeasurable hm).mpr
    filter_upwards [(d6a b).symm.trans hb0] with t ht
    exact ht.trans (congrFun h6f
      ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩).symm
  let Q := fun s : ℝ => P (s • EuclideanSpace.basisFun (Fin 2) ℝ 0)
  have hQ : Continuous Q := hP.comp (continuous_id.smul continuous_const)
  obtain ⟨C1, _hC1, fd2⟩ := oqH hp hRπ
  have hB0 : B =ᵐ[volume.restrict (Icc (-R) R)]
      fun s => b0 (aNK hp s) := by
    have hBR := ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc (neg_le_neg cHt) cHt) hB
    have hBa := ae_of_ae_map hQ.measurable.aemeasurable
      (ae_mono fd2 (Measure.ae_smul_measure t5k C1))
    filter_upwards [hBR, hBa] with s hs hs'
    exact hs.trans (hs'.trans (congrFun h6f (aNK hp s)))
  have hneg : ∀ᵐ s ∂volume.restrict (Icc (-R) R),
      B (-s) = b0 (aNK hp (-s)) := by
    have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (Icc (-R) R)
    have heq : (fun s : ℝ => -s) ⁻¹' Icc (-R) R = Icc (-R) R := by
      ext s
      simp only [mem_preimage, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    rw [heq] at hm
    exact hm.quasiMeasurePreserving.ae hB0
  dsimp only
  intro ε hε
  have hrad : Icc ε R ⊆ Icc (-R) R := Icc_subset_Icc
    (by linarith [hR]) le_rfl
  have t5l := ae_all_iff.mpr fun i =>
    k4M hε (le_refl R) (hD0 i)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl cHt) (hG ε hε),
    k4M hε (le_refl R) hU0, t5l,
    ae_restrict_of_ae_restrict_of_subset hrad hB0,
    ae_restrict_of_ae_restrict_of_subset hrad hneg,
    ae_restrict_mem measurableSet_Icc] with r hr hu hd hb hn hrI
  obtain ⟨hmd, v, hv, hvU, hv0, hvπ, hvi, hgr⟩ := hr
  have aaL : (fun θ => -r * Real.sin θ * D 0 (r • Proofs.lT.lO θ) +
      r * Real.cos θ * D 1 (r • Proofs.lT.lO θ))
      =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)]
        fun θ => -r * Real.sin θ * D0 0 (r • Proofs.lT.lO θ) +
          r * Real.cos θ * D0 1 (r • Proofs.lT.lO θ) := by
    filter_upwards [hd 0, hd 1] with θ h0 h1
    rw [h0, h1]
  refine ⟨hmd.ae_eq aaL, v, hv, hvU.trans hu, hv0.trans hb, hvπ.trans hn, ?_, ?_⟩
  · intro s hs t ht
    rw [hvi s hs t ht]
    apply intervalIntegral.integral_congr_ae_restrict
    exact ae_restrict_of_ae_restrict_of_subset
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) aaL
  · intro test i
    have hKr : closedBall (0 : aW) r ∩ {z | 0 ≤ z 1} ⊆ K :=
      inter_subset_inter (closedBall_subset_closedBall hrI.2) Subset.rfl
    have hvol : (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        D0 i z * test z + u0 (P z) *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        ∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
          D i z * test z + U z *
            fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hKr (hD0 i),
        ae_restrict_of_ae_restrict_of_subset hKr hU0] with z hz hz'
      rw [hz, hz']
    rw [hvol, hgr test i]
    congr 2
    apply intervalIntegral.integral_congr_ae_restrict
    have hrpos : 0 ≤ r := hε.le.trans hrI.1
    have hsub : uIoc (-r) r ⊆ Icc (-R) R := by
      rw [uIoc_of_le (by linarith)]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc (neg_le_neg hrI.2) hrI.2)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hB0] with s hs
    rw [hs]
def aW7 {M : Type*} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (F : awE e γ) (p : ℂ) (i : Fin 2) (z : aW) :
    Qa ℝ (Fin N) := WithLp.toLp 2 fun l =>
  ∑ k : Fin 2, (fderiv ℝ (aoX p) z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)) k * F.derivative k (aoX p z) l
private theorem k3U {N : ℕ} {S : Set (Qa ℝ (Fin N))}
    (hS : IsClosed S) (hne : S.Nonempty) {v : ℝ → Qa ℝ (Fin N)}
    (hv : Qm v (Icc (0 : ℝ) Real.pi))
    (hmem : ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) Real.pi), v θ ∈ S) :
    MapsTo v (Icc (0 : ℝ) Real.pi) S := by
  have hz : (fun θ => infDist (v θ) S) =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)]
      fun _ => (0 : ℝ) := hmem.mono fun _ h => infDist_zero_of_mem h
  have heq := Measure.eqOn_of_ae_eq hz
    ((continuous_infDist_pt S).comp_continuousOn hv) continuousOn_const
    (closure_interior_Icc Real.pi_pos.ne).symm.subset
  exact fun θ hθ => (hS.mem_iff_infDist_zero hne).mpr (heq hθ)
theorem oqx {M : Type*} [TopologicalSpace M] {N : ℕ}
    {e : M → EuclideanSpace ℝ (Fin N)} {γ : q9 → M}
    (he : Continuous e) (hγ : Continuous γ) (cHu : IsClosed (range e)) :
    ∃ R : ℝ, 0 < R ∧ ∀ (F : awE e γ) {p : ℂ} (hp : ‖p‖ = 1),
      ∀ ε : ℝ, 0 < ε → ∀ᵐ r ∂volume.restrict (Icc ε R),
      let P := aoX p
      let D := aW7 F p
      let d := fun θ => (-r * Real.sin θ) • D 0 (r • Proofs.lT.lO θ) +
        (r * Real.cos θ) • D 1 (r • Proofs.lT.lO θ)
      MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)) ∧
      ∃ v : ℝ → EuclideanSpace ℝ (Fin N),
        AbsolutelyContinuousOnInterval v 0 Real.pi ∧
        (v =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)]
          fun θ => e (F.value (P (r • Proofs.lT.lO θ)))) ∧
        MapsTo v (Icc (0 : ℝ) Real.pi) (range e) ∧
        v 0 = e (γ (F.parameter (aNK hp r))) ∧
        v Real.pi = e (γ (F.parameter (aNK hp (-r)))) ∧
        (∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
          v t - v s = ∫ θ in s..t, d θ) ∧
        ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N),
          (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
            D i z j * test z + e (F.value (P z)) j *
              fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
            r * (∫ θ in (0 : ℝ)..Real.pi,
              v θ j * test (r • Proofs.lT.lO θ) *
                Proofs.lT.lO θ i) -
              (EuclideanSpace.basisFun (Fin 2) ℝ 1) i *
                ∫ s in (-r)..r, e (γ (F.parameter (aNK hp s))) j *
                  test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  obtain ⟨R, hR, hscalar⟩ := t5j
  refine ⟨R, hR, ?_⟩
  intro F p hp
  let b (j : Fin N) : C(q9, ℝ) :=
    ⟨fun q => e (γ (F.parameter q)) j,
      (EuclideanSpace.proj j).continuous.comp (he.comp (hγ.comp F.parameter.continuous))⟩
  have hu (j : Fin N) : bmx F.bAb j
      =ᵐ[volume.restrict n7] fun z => e (F.value z) j := by
    filter_upwards [cHp F.bAb j, F.czJ] with z hz hz'
    exact hz.trans (congrArg (fun w : EuclideanSpace ℝ (Fin N) => w j) hz')
  have hG := fun j => hscalar hp (F.d56 j) (hu j)
    (fun i => cHp (F.derivative i) j) (b j) (F.eqq j)
  intro ε hε
  have hGj (j : Fin N) := hG j ε hε
  filter_upwards [ae_all_iff.mpr hGj] with r hr
  choose v hv hve hv0 hvπ hvi hgr using fun j => (hr j).2
  let V (θ : ℝ) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j => v j θ
  let d (θ : ℝ) := (-r * Real.sin θ) • aW7 F p 0 (r • Proofs.lT.lO θ) +
    (r * Real.cos θ) • aW7 F p 1 (r • Proofs.lT.lO θ)
  have hm : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)) :=
    MemLp.of_eval_piLp fun j => (hr j).1
  have hAC : AbsolutelyContinuousOnInterval V 0 Real.pi := on5 hv
  have hcont : ContinuousOn V (Icc (0 : ℝ) Real.pi) := by
    simpa only [uIcc_of_le Real.pi_pos.le] using hAC.continuousOn
  have hAE : V =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)]
      fun θ => e (F.value (aoX p (r • Proofs.lT.lO θ))) := by
    filter_upwards [ae_all_iff.mpr hve] with θ hθ
    ext j
    exact hθ j
  have hmaps : MapsTo V (Icc (0 : ℝ) Real.pi) (range e) :=
    k3U cHu ⟨e (F.value 0), mem_range_self _⟩ hcont
      (hAE.mono fun θ hθ => hθ ▸ mem_range_self _)
  refine ⟨hm, V, hAC, hAE, hmaps, ?_, ?_, ?_, ?_⟩
  · ext j
    exact hv0 j
  · ext j
    exact hvπ j
  · intro s hs t ht
    have hdi : IntegrableOn d (Icc (0 : ℝ) Real.pi) :=
      hm.integrable (by norm_num : (1 : ENNReal) ≤ 2)
    have hi : IntervalIntegrable d volume s t :=
      (hdi.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable
    ext j
    change v j t - v j s = (EuclideanSpace.proj j) (∫ θ in s..t, d θ)
    rw [← (EuclideanSpace.proj j).intervalIntegral_comp_comm hi]
    exact hvi j s hs t ht
  · intro test i j
    exact hgr j test i
theorem op4 {M : Type*} [TopologicalSpace M] {N : ℕ}
    {e : M → EuclideanSpace ℝ (Fin N)} {γ : q9 → M}
    (F : awE e γ) (he : Continuous e) (hγ : Continuous γ)
    (cHu : IsClosed (range e)) {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∀ᵐ r ∂volume.restrict (Icc ε R),
      let P := aoX p
      let D := aW7 F p
      let d := fun θ => (-r * Real.sin θ) • D 0 (r • Proofs.lT.lO θ) +
        (r * Real.cos θ) • D 1 (r • Proofs.lT.lO θ)
      MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)) ∧
      ∃ v : ℝ → EuclideanSpace ℝ (Fin N),
        AbsolutelyContinuousOnInterval v 0 Real.pi ∧
        (v =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)]
          fun θ => e (F.value (P (r • Proofs.lT.lO θ)))) ∧
        MapsTo v (Icc (0 : ℝ) Real.pi) (range e) ∧
        v 0 = e (γ (F.parameter (aNK hp r))) ∧
        v Real.pi = e (γ (F.parameter (aNK hp (-r)))) ∧
        (∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
          v t - v s = ∫ θ in s..t, d θ) ∧
        ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N),
          (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
            D i z j * test z + e (F.value (P z)) j *
              fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
            r * (∫ θ in (0 : ℝ)..Real.pi,
              v θ j * test (r • Proofs.lT.lO θ) *
                Proofs.lT.lO θ i) -
              (EuclideanSpace.basisFun (Fin 2) ℝ 1) i *
                ∫ s in (-r)..r, e (γ (F.parameter (aNK hp s))) j *
                  test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  obtain ⟨R, hR, h⟩ := oqx he hγ cHu
  exact ⟨R, hR, h F hp⟩
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory Metric
open scoped Topology ContDiff Manifold
namespace PoincareMT.aqW
theorem k3X {E : ℝ → ℝ} {r R K : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hK : 0 < K)
    (hE : Qr E r R)
    (hineq : ∀ᵐ s ∂volume.restrict (Ioo r R), E s ≤ K * s * deriv E s) :
    E r ≤ E R * (r / R) ^ K⁻¹ := by
  have hR : 0 < R := hr.trans_le hrR
  let w (s : ℝ) := s ^ (-K⁻¹)
  have hw : Qe ℝ 1 w (uIcc r R) := by
    apply contDiffOn_id.rpow_const_of_ne
    intro s hs
    exact (hr.trans_le (uIcc_of_le hrR ▸ hs).1).ne'
  have hprod := hE.fun_mul hw.absolutelyContinuousOnInterval
  have tYg : ∀ᵐ s ∂volume.restrict (Icc r R), E s ≤ K * s * deriv E s := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hineq
  have hnonneg : ∀ᵐ s ∂volume.restrict (Icc r R),
      0 ≤ deriv (fun t => E t * w t) s := by
    filter_upwards [tYg, ae_restrict_of_ae hE.ae_differentiableAt,
      ae_restrict_mem measurableSet_Icc] with s hi hs hsmem
    have hs0 : 0 < s := hr.trans_le hsmem.1
    have hsu : s ∈ uIcc r R := by simpa only [uIcc_of_le hrR] using hsmem
    have hd := (hs hsu).hasDerivAt.mul
      (Real.hasDerivAt_rpow_const (p := -K⁻¹) (Or.inl hs0.ne'))
    change 0 ≤ deriv (E * fun t => t ^ (-K⁻¹)) s
    rw [hd.deriv, Real.rpow_sub_one hs0.ne']
    have hi' : K⁻¹ * E s ≤ s * deriv E s := by
      have h := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hK.le)
      simpa only [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul] using h
    have hsign := mul_nonneg
      (div_nonneg (Real.rpow_nonneg hs0.le (-K⁻¹)) hs0.le) (sub_nonneg.mpr hi')
    calc
      0 ≤ (s ^ (-K⁻¹) / s) * (s * deriv E s - K⁻¹ * E s) := hsign
      _ = _ := by
        rw [mul_sub, ← mul_assoc, div_mul_cancel₀ _ hs0.ne']
        ring
  have hi := intervalIntegral.integral_nonneg_of_ae_restrict hrR hnonneg
  rw [hprod.integral_deriv_eq_sub] at hi
  have hmono : E r * w r ≤ E R * w R := sub_nonneg.mp hi
  have hpow : 0 < r ^ K⁻¹ := Real.rpow_pos_of_pos hr _
  calc
    E r = (E r * w r) * r ^ K⁻¹ := by
      dsimp only [w]
      rw [mul_assoc, Real.rpow_neg hr.le, inv_mul_cancel₀ hpow.ne', mul_one]
    _ ≤ (E R * w R) * r ^ K⁻¹ := mul_le_mul_of_nonneg_right hmono hpow.le
    _ = E R * (r / R) ^ K⁻¹ := by
      dsimp only [w]
      rw [Real.div_rpow hr.le hR.le, Real.rpow_neg hR.le]
      ring
theorem tYh
    {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : ContMDiff (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qh (univ : Set M))
    (E0 : ℝ) (hE0 : 0 ≤ E0) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      ∀ (U : Set aW) (F : atO e U), IsOpen U →
        czI g F → ∀ (x : aW) (r R : ℝ),
          0 < r → r ≤ R → closedBall x R ⊆ U →
          (∫ z in closedBall x R, axJ g e F.value F.derivative z) ≤ E0 →
          (∫ z in closedBall x r, axJ g e F.value F.derivative z) ≤
            E0 * (r / R) ^ a := by
  obtain ⟨K, hK, hbound⟩ :=
    oog g e he hinj hemb compact E0 hE0
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine ⟨K⁻¹, inv_pos.mpr hKpos, ?_, ?_⟩
  · exact (inv_le_one₀ hKpos).mpr hK
  intro U F hU hmin x r R hr hrR hRU ajC
  have hR : 0 < R := hr.trans_le hrR
  rcases hrR.eq_or_lt with rfl | hrR
  · simpa only [div_self hr.ne', Real.one_rpow, mul_one] using ajC
  let E (s : ℝ) := ∫ z in closedBall x s,
    axJ g e F.value F.derivative z
  have hE : Qr E r R :=
    (F.k3P g he hinj hemb compact x hR hRU).1.mono (by
      rw [uIcc_of_le hrR.le, uIcc_of_le hR.le]
      exact Icc_subset_Icc hr.le le_rfl)
  have avF := k3X hr hrR.le hKpos hE
    (hbound U F hU hmin x r R hr hrR hRU ajC)
  exact avF.trans (mul_le_mul_of_nonneg_right ajC
    (Real.rpow_nonneg (div_nonneg hr.le hR.le) _))
end PoincareMT.aqW
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Complex
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem t0K
    {M : Type u} [Qb M] [T2Space M]
    [Qc lQ M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {γ : yW (M := M)}
    (a b c : q9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (D : aok g γ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D' : aok g γ, D'.area = D.area ∧
      IntegrableOn (agl g D'.map) n7 volume ∧
      (∫ z in n7, agl g D'.map z) ≤ D.area + ε ∧
      (D'.reparameterization.inverse a).val = orthonormalBasisOneI.repr 1 ∧
      (D'.reparameterization.inverse b).val = orthonormalBasisOneI.repr (-1) ∧
      ((D'.reparameterization.inverse c).val = orthonormalBasisOneI.repr I ∨
        (D'.reparameterization.inverse c).val = orthonormalBasisOneI.repr (-I)) := by
  apply tZ6 ?_ a b c hab hac hbc D ε hε
  intro F η hη
  obtain ⟨F', aeW, hi, hE⟩ := tZb F hη
  exact ⟨F', aeW, hi, hE.le⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PoincareMT.aKP
theorem t8i {N : ℕ} (Bad : Set (Fin N → ℝ))
    (cQm : volume Bad = 0) (r : ℝ) (hr : 0 < r) :
    ∃ p : Fin N → ℝ, ‖p‖ < r ∧ p ∉ Bad := by
  by_contra h
  push Not at h
  have hsub : ball (0 : Fin N → ℝ) r ⊆ Bad := by
    intro p hp
    exact h p (by simpa only [mem_ball, dist_zero_right] using hp)
  have hpos := Metric.measure_ball_pos volume (0 : Fin N → ℝ) hr
  exact (not_le_of_gt hpos) (cQm ▸ measure_mono hsub)
theorem t8j {N : ℕ} (Bad : Set (Fin N → ℝ))
    (cQm : volume Bad = 0) (delta : ℝ) (hdelta : 0 < delta)
    (eta : ℕ → ℝ) (jh : ∀ n, 0 < eta n) :
    ∃ p : ℕ → (Fin N → ℝ),
      (∀ n, ‖p n‖ < min delta (min (eta n) (1 / ((n : ℝ) + 1))) ∧ p n ∉ Bad) ∧
      Tendsto p atTop (𝓝 0) := by
  have hex (n : ℕ) := t8i Bad cQm
    (min delta (min (eta n) (1 / ((n : ℝ) + 1))))
    (lt_min hdelta (lt_min (jh n) (by positivity)))
  choose p hp using hex
  refine ⟨p, hp, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun n => norm_nonneg (p n))
    (fun n => ((hp n).1.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Bundle
open scoped Manifold ContDiff
namespace PoincareMT.aKP
variable {P : Type*} [Ql P] [NormedSpace ℝ P]
  {M : Type*} [Qb M] [Qc lQ M]
  [Qf (𝓡 3) ∞ M]
theorem jt8
    (c : P × (ℝ × ℝ) → M) (U : Set (P × (ℝ × ℝ))) (hU : IsOpen U)
    (hc : Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞ c U) :
    Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3).tangent ∞
      (fun z => (⟨c z,
        jV (n := 3) (fun x => c (z.1, (x, z.2.2))) z.2.1⟩ :
          TangentBundle (𝓡 3) M)) U := by
  let A : (P × ℝ) × ℝ → P × (ℝ × ℝ) := fun z => (z.1.1, (z.2, z.1.2))
  let B : P × (ℝ × ℝ) → (P × ℝ) × ℝ := fun z => ((z.1, z.2.2), z.2.1)
  have hA : Qo ℝ ∞ A :=
    contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)
  have hB : Qo ℝ ∞ B :=
    (contDiff_fst.prodMk contDiff_snd.snd).prodMk contDiff_snd.fst
  have hf := hc.comp hA.contMDiff.contMDiffOn (fun _ hz => hz)
  have hp := (Proofs.M09.fd6 (c ∘ A) (A ⁻¹' U)
    (hU.preimage hA.continuous) hf).comp hB.contMDiff.contMDiffOn
      (fun z hz => show A (B z) ∈ U from hz)
  simpa only [Proofs.M09.h6o, Proofs.M09.aQr, Function.comp_def,
    A, B, Prod.eta] using hp
theorem t8b
    (c : P × (ℝ × ℝ) → M) (U : Set (P × (ℝ × ℝ))) (hU : IsOpen U)
    (hc : Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞ c U) :
    Qg 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3).tangent ∞
      (fun z => (⟨c z,
        jV (n := 3) (fun t => c (z.1, (z.2.1, t))) z.2.2⟩ :
          TangentBundle (𝓡 3) M)) U := by
  let A : (P × ℝ) × ℝ → P × (ℝ × ℝ) := fun z => (z.1.1, (z.1.2, z.2))
  let B : P × (ℝ × ℝ) → (P × ℝ) × ℝ := fun z => ((z.1, z.2.1), z.2.2)
  have hA : Qo ℝ ∞ A :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
  have hB : Qo ℝ ∞ B :=
    (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  have hf := hc.comp hA.contMDiff.contMDiffOn (fun _ hz => hz)
  have hp := (Proofs.M09.fd6 (c ∘ A) (A ⁻¹' U)
    (hU.preimage hA.continuous) hf).comp hB.contMDiff.contMDiffOn
      (fun z hz => show A (B z) ∈ U from hz)
  simpa only [Proofs.M09.h6o, Proofs.M09.aQr, Function.comp_def,
    A, B, Prod.eta] using hp
end PoincareMT.aKP
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem fHn
    [T2Space M] (F : bY n M (Icc a b))
    (hcompact : Qh (univ : Set M)) :
    b46 F := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hne⟩ := F.nontrivial
    by_contra! h
    apply hne
    linarith [hs.1, hs.2, ht.1, ht.2]
  exact
    { kWd := by
        intro gamma p8 hC2 ajq
        obtain ⟨T, haT, hTb, c, hc, hc0, hi⟩ :=
          kX3 F gamma p8 hC2 ajq
        exact ⟨T, haT, hTb.le, c, hc, hc0, hi⟩
      tA1 := by
        intro gamma p8 hsmooth ajq
        obtain ⟨T, haT, hTb, c, hc, hc0, hi, _hjoint⟩ :=
          ogz F gamma p8 hsmooth ajq
        exact ⟨T, haT, hTb.le, c, hc, hc0, hi⟩
      kWe := fun _T _haT _hTb _c _d hc hd oC =>
        fH5 F hcompact hc hd oC
      tA2 := fun _T haT hTb _c _d hc hd oC =>
        tGl F hcompact haT hTb hc hd oC
      odB := fun _T haT hTb _J hJ _c hc =>
        fHY F hcompact haT hTb hJ hc
      odC := fun _T haT hTb _J hJ _c hc z5 =>
        tF9 F hcompact haT hTb hJ hc
          (fHY F hcompact haT hTb hJ hc) z5
      continuation := fun _T haT hTb _c hc _K hK kq =>
        tEV F hcompact haT hTb hc hK kq
      odD := by
        intro Z _ _ gamma kN fO kJ p8 hC2 ajq
        exact tGm F hab hcompact Z gamma
          kN fO kJ p8 hC2 ajq
      eK2 := fun _T haT hTb _J hJ _c hc _tau _s hat hts _hsT abC =>
        jpR F hcompact hc
          (fHY F hcompact haT hTb hJ hc)
          hat hts abC }
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.afq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qn M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
  {K : oz n M} (S : afq K)
theorem yz0
    (P : agf K) :
    ∃ G : ahf S, ∃ l : G.limit.carrier.carrier × ℝ → ℝ,
      Qm l (univ ×ˢ Ioi (0 : ℝ)) ∧
      (∀ z ∈ univ ×ˢ Ioi (0 : ℝ), 0 ≤ l z) ∧
      TendstoLocallyUniformlyOn (fun k z => G.aA5 k z.1 z.2)
        l atTop (univ ×ˢ Ioi (0 : ℝ)) ∧
      (∀ A : Set (G.limit.carrier.carrier × ℝ), Qh A → A ⊆ univ ×ˢ Ioi (0 : ℝ) →
        Qj (fun k z => G.aA5 k z.1 z.2) l atTop A) ∧
      (∀ q : G.limit.carrier.carrier,
        LocallyLipschitzOn ((chartAt (Qa ℝ (Fin n)) q).target ×ˢ Ioi (0 : ℝ))
          (fun z : Qa ℝ (Fin n) × ℝ =>
            l ((chartAt (Qa ℝ (Fin n)) q).symm z.1, z.2))) ∧
      ∃ V : ℝ, 0 ≤ V ∧ V < bFY n ∧ ∀ τ : ℝ, 0 < τ →
        Integrable (fun x => τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)))
          (m7 (G.limit.flow.metric (-τ))) ∧
        (∫ x, τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ))
          ∂m7 (G.limit.flow.metric (-τ))) = V := by
  obtain ⟨G, l, hl, hl0, hlim, hcompact, hlip⟩ := S.yCw P
  exact ⟨G, l, hl, hl0, hlim, hcompact, hlip,
    G.mc1 P hl hlim⟩
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qn M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
  {K : oz n M} {S : afq K}
theorem yCd
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : EuclideanSpace ℝ (Fin n)} {r α β : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαβ : α ≤ β)
    (lC : Metric.closedBall a (2 * r) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) q).target) :
    ∀ᵐ τ ∂volume.restrict (Ioo α β),
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball a (r / 2) → (∀ x, 0 ≤ φ x) →
      let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
      let g := G.limit.flow.metric (-τ)
      let v := fun x => l (e x, τ)
      let B := fun x => g.zR e x * Real.exp (-v x) *
        ((-deriv (fun s => l (e x, s)) τ +
          (G.limit.flow.connection (-τ)).aF (e x) - (n : ℝ) / (2 * τ)) * φ x -
          fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ v x)))
      IntegrableOn B (Metric.ball a (r / 2)) ∧
        (∫ x in Metric.ball a (r / 2), B x) ≤ 0 := by
  have hHJ := Measure.ae_ae_of_ae_prod
    (G.p35 P hσ l hlim q hr hα hαβ lC)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hHJ] with τ hτ yCg
  have bOD : 0 < τ := hα.trans hτ.1
  let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
  let O := Metric.ball a (r / 2)
  have hclosure : closure O = Metric.closedBall a (r / 2) :=
    closure_ball a (half_pos hr).ne'
  have lZ : closure O ⊆ Metric.closedBall a r := by
    rw [hclosure]
    exact Metric.closedBall_subset_closedBall (by linarith)
  have hOs : closure O ⊆ e.source := lZ.trans
    ((Metric.closedBall_subset_closedBall (by linarith)).trans lC)
  obtain ⟨L, hL⟩ := G.iCp
    P hσ l hlim q hr bOD (le_refl τ) lC
  have hu : LipschitzOnWith L (fun x => l (e x, τ)) (Metric.closedBall a r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
      hL.dist_le_mul (x, τ) ⟨hx, le_rfl, le_rfl⟩ (y, τ) ⟨hy, le_rfl, le_rfl⟩
  intro φ hφ hφc hφO hφ0
  apply (G.limit.flow.connection (-τ)).yCh
    e contMDiffOn_chart_symm contMDiffOn_chart Metric.isOpen_ball
    (hclosure ▸ isCompact_closedBall _ _) hOs (hu.mono lZ) τ yCg
    (fun ψ hψ hψc hψO hψ0 =>
      (G.yA7
        P hσ l hlim q hr bOD lC hψ hψc hψO hψ0).2) hφ hφc hφO hφ0
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance afoJ (C : d5.{0} 3) :
    Qi C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {κ : ℝ} (S : ami κ)
  (G : al3 (fun k => (S.term k).carrier)
    (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
def iCR (j : ℕ) : Set ℝ := a9r (j + 1)
theorem p6T (j : ℕ) :
    ∃ a b : ℝ, a < b ∧ iCR j = Icc a b := by
  refine ⟨-(((j + 1 : ℕ) : ℝ) + 1), -(((j + 1 : ℕ) : ℝ) + 1)⁻¹, ?_, rfl⟩
  have hd : 1 < ((j + 1 : ℕ) : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) j
    push_cast
    linarith
  have hi : (((j + 1 : ℕ) : ℝ) + 1)⁻¹ < 1 :=
    (inv_lt_one₀ (by linarith : 0 < ((j + 1 : ℕ) : ℝ) + 1)).2 hd
  linarith
theorem yJh : ⋃ j, iCR j = Iio 0 := by
  apply Subset.antisymm
  · exact iUnion_subset (fun j => f0D (j + 1))
  · intro t ht
    rw [← mcB] at ht
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨j, mcA j hj⟩
theorem yJi
    (F : bY 3 G.f9.carrier (Iic 0))
    (hF : ∀ t : ℝ, t < 0 → F.metric t = G.m4.metric (t + 1))
    (l u : ℝ) (hlu : l < u) (hu : u < 0)
    (q : G.f9.carrier) (j r : ℕ)
    (K : Set (ℝ × Qa ℝ (Fin 3))) (hK : Qh K)
    (hKU : K ⊆ {z | z.1 ∈ Icc l u ∧ z.2 ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm z.2 ∈ G.exhaustion j})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ a b : Fin 3, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ r
          (G.f9.ahT q
            (fun t x v w => bX6 G.f9
              (S.term (G.subsequence k)).carrier
              ((S.term (G.subsequence k)).flow.flow.metric t)
              (G.embedding k) x v w) a b) (Icc l u ×ˢ Set.univ) z -
        iteratedFDerivWithin ℝ r
          (G.f9.ahT q
            (fun t x v w => (F.metric t).inner x v w) a b)
          (Icc l u ×ˢ Set.univ) z‖ < ε := by
  have hg : ∀ k, RiemannianMetric.ahF
      (fun t => (S.term k).flow.flow.metric ((t + 1) - 1)) (Iio (1 - 1 : ℝ)) := by
    intro k
    simp only [add_sub_cancel_right, sub_self]
    exact (S.term k).flow.flow.smooth.mono (prod_mono_left Iio_subset_Iic_self)
  obtain ⟨N, hjN, hN⟩ := (G.translate 1).yFQ
    hg l u hlu (by simpa only [sub_self] using hu) q j r K hK hKU ε hε
  refine ⟨N, hjN, fun k hk a b z hz => ?_⟩
  have hNk := hN k hk a b z hz
  have heq : EqOn
      (G.f9.ahT q
        (fun t x v w => G.f9.aGK (G.m4.metric (t + 1))
          x v w) a b)
      (G.f9.ahT q
        (fun t x v w => (F.metric t).inner x v w) a b)
      (Icc l u ×ˢ (univ : Set (Qa ℝ (Fin 3)))) := by
    intro y hy
    change (G.m4.metric (y.1 + 1)).inner _ _ _ = (F.metric y.1).inner _ _ _
    rw [hF y.1 (hy.1.2.trans_lt hu)]
  have hmem : z ∈ Icc l u ×ˢ (univ : Set (Qa ℝ (Fin 3))) :=
    ⟨(hKU hz).1, mem_univ _⟩
  rw [← iteratedFDerivWithin_congr heq hmem r]
  simpa only [al3.translate, bY.ffB,
    add_sub_cancel_right] using hNk
variable (K : oz 3 G.f9.carrier)
  (hκ : K.kappa = κ)
  (aiA : (K.flow.connection 0).aF G.base = 1)
def mep : awl κ where
  carrier := G.f9
  connectedSpace := inferInstance
  flow := K
  base := G.base
  dct := hκ
  bC9 := aiA
noncomputable def p6U (j : ℕ) (J : Set ℝ) :
    aGJ
      (source := S.term (G.subsequence j))
      (target := S.mep G K hκ aiA) (J ×ˢ G.exhaustion j) :=
  aGJ.cvw (G.ae9 j) (G.embedding j)
    (by
      intro x hx y hy hxy
      have hxy' : (⟨x, hx⟩ : G.exhaustion j) = ⟨y, hy⟩ :=
        (G.bCJ j).injective hxy
      exact congrArg Subtype.val hxy') (G.aRj j) J
noncomputable def mer
    (hK : ∀ t : ℝ, t < 0 → K.flow.metric t = G.m4.metric (t + 1)) :
    aFe S where
  limit := S.mep G K hκ aiA
  subsequence := G.subsequence
  ahP := G.ahP
  exhaustion := G.exhaustion
  ae9 := G.ae9
  bhm := G.bhm
  aWt := G.aWt
  aM9 := G.aM9
  aR6 := G.aR6
  cRl := iCR
  yE2 := p6T
  yE3 := fun j => yz8 (j + 1)
  yE4 := fun j => f0D (j + 1)
  iCd := fun j => mcA (j + 1)
  iCe := yJh
  embedding := fun j => S.p6U G K hκ aiA j
    (iCR j)
  a1H := G.a1H
  ay7 := fun j t _ => congrArg (Prod.mk t) (G.ay7 j)
  aWC := by
    dsimp only
    intro q j r L hL hLU ε hε
    obtain ⟨l, u, hlu, ko⟩ := p6T j
    have hu : u < 0 := f0D (j + 1)
      (by change u ∈ iCR j
          rw [ko]
          exact right_mem_Icc.mpr hlu.le)
    have ec4 : L ⊆ {z | z.1 ∈ Icc l u ∧ z.2 ∈ (extChartAt (𝓡 3) q).target ∧
        (extChartAt (𝓡 3) q).symm z.2 ∈ G.exhaustion j} := by
      simpa only [ko] using hLU
    obtain ⟨N, hjN, hN⟩ := S.yJi
      G K.flow hK l u hlu hu q j r L hL ec4 ε hε
    refine ⟨N, hjN, fun k hk a b z hz => ?_⟩
    rw [ko]
    exact hN k hk a b z hz
theorem yJj
    (hK : ∀ t : ℝ, t < 0 → K.flow.metric t = G.m4.metric (t + 1))
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0)) :
    bdZ (S.mer G K hκ aiA hK) := by
  refine
    { yEW := by
        intro j
        change (0 : ℝ) ≤ 0 ∧ G.base ∈ G.exhaustion j
        exact ⟨le_rfl, G.a1H j⟩
      dTg := ?_
      yEX := K.complete 0 le_rfl
      yEY := K.a72 0 le_rfl
      asd_at_zero := ?_
      yEZ := aiA }
  · refine ⟨fun j => S.p6U G K hκ aiA j (Iic 0),
      ?_, ?_, ?_⟩
    · intro j
      exact ⟨fun _ _ _ _ => rfl, congrArg (Prod.mk 0) (G.ay7 j)⟩
    · intro j s t x _ _ _
      rfl
    · dsimp only [aqw]
      intro q j r L hL hLU ε hε
      exact S.yGi G K.flow hK P adh hcomplete
        q j r L hL hLU ε hε
  · dsimp only [p5H]
    intro r₀ hr₀ p r hr hrr hbound
    exact K.asd r₀ hr₀ 0 le_rfl p r hr hrr
      (by simpa only [zero_sub, mer, mep] using hbound)
include hκ aiA in
theorem yER
    (hK : ∀ t : ℝ, t < 0 → K.flow.metric t = G.m4.metric (t + 1))
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0)) :
    ∃ H : aFe S, bdZ H :=
  ⟨S.mer G K hκ aiA hK,
    S.yJj G K hκ aiA hK
      P adh hcomplete⟩
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bGs
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable (C : ℕ → d5.{0} 3)
  (F : ∀ k, bY 3 (C k).carrier (Iic 0)) (p : ∀ k, (C k).carrier)
theorem yG9
    (P : auG)
    {κ : ℝ} (hκ : 0 < κ)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (hnc : ∀ k, aBl (F k) κ)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
      |((F k).connection t).iQ x| ≤ 4)
    (aiA : ∀ k, ((F k).connection 0).aF (p k) = 1)
    (hbase : ∀ k t, t ≤ 0 → ((F k).connection t).aF (p k) ≤ 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ η ∧
      ∃ G : al3 C
          (fun k t => (F k).metric (t - δ)) p δ,
        (∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) ∧
        (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
          (G.m4.connection t).iQ x ≤ 4) ∧
        (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
          (G.m4.connection t).aaO x) ∧
        (1 : ℝ) / 2 ≤ (G.m4.connection 0).aF G.base := by
  obtain ⟨δ₀, hδ₀, yHa, adr⟩ := j0g C F p
    P hc hop L hL hbound aiA hbase
  let δ := min δ₀ η
  have hδ : 0 < δ := lt_min hδ₀ hη
  have aqC : δ ≤ δ₀ := min_le_left _ _
  have aBe : δ < 1 := aqC.trans_lt yHa
  obtain ⟨G, hcomplete, hnorm, yZ⟩ :=
    mdH C F p P hκ hc hop hnc L hL hbound hδ
  refine ⟨δ, hδ, aBe, min_le_right _ _, G, hcomplete, hnorm, yZ, ?_⟩
  let aeN (k : ℕ) := (F k).bd3 δ
  have htime : ∀ a b : ℝ, b < δ → ∀ᶠ k : ℕ in atTop,
      Icc a b ⊆ (fun t : ℝ => t - δ) ⁻¹' Iic 0 := by
    intro a b hb
    exact Eventually.of_forall fun k t ht => by
      change t - δ ≤ 0
      linarith [ht.2]
  apply ge_of_tendsto
    (G.mdX aeN hδ htime 0 hδ G.base)
  filter_upwards [G.ahP.tendsto_atTop.eventually adr] with k hk
  change (1 : ℝ) / 2 ≤ ((F (G.subsequence k)).connection (0 + -δ)).aF
    (G.embedding k G.base)
  rw [zero_add, G.ay7]
  exact hk (-δ) ⟨by linarith, by linarith⟩
end PoincareMT.bGs
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {kappa : ℝ} (S : ami kappa)
local instance afnJ (k : ℕ) : Qi (S.term k).carrier.carrier :=
  (S.term k).connectedSpace
theorem yED
    (P : auG)
    (hlocal : eyL S) :
    ∃ G : al3 (fun k => (S.term k).carrier)
        (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1,
      (∀ t : ℝ, t < 1 → G.f9.aio (G.m4.metric t)) ∧
      (∀ t : ℝ, t < 1 → ∀ x : G.f9.carrier,
        (G.m4.connection t).aaO x) ∧
      (∃ s ∈ Ioo (0 : ℝ) 1, 0 < (G.m4.connection s).iQ G.base) ∧
      ∀ t : ℝ, t < 1 → ∀ p : G.f9.carrier, ∀ r : ℝ, 0 < r →
        (∀ u ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (G.m4.metric t).ball p r,
          |(G.m4.connection u).iQ x| ≤ r⁻¹ ^ 2) →
        ENNReal.ofReal (kappa * r ^ 3) ≤ m7 (G.m4.metric t)
          ((G.m4.metric t).ball p r) := by
  have adh := mdw S P hlocal
  obtain ⟨G, aZq⟩ := S.gLb P adh
  have hcomplete := S.iCG G P adh aZq
  refine ⟨G, hcomplete, S.gLc G, ?_, ?_⟩
  · obtain ⟨δ, hδ, aBe, adr⟩ := S.j0g P adh
    refine ⟨1 - δ, ⟨by linarith, by linarith⟩, ?_⟩
    apply S.p5B G
      (by linarith : 1 - δ < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    exact Eventually.of_forall fun k => adr k (1 - δ - 1) ⟨by linarith, by linarith⟩
  · intro t ht p r hr kq
    exact S.j0h G hcomplete ht p hr kq
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afnY (C : d5 3) : Qi C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
variable {kappa : ℝ} (S : ami kappa)
theorem yFd
    (P : auG) {B ν : ℝ}
    (hB : 0 ≤ B) (hν : 0 < ν)
    (hbound : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      ∀ t : ℝ, t ≤ 0 → ∀ x ∈ ((S.term k).flow.flow.metric 0).ball (S.term k).base r,
        |((S.term k).flow.flow.connection t).iQ x| ≤ B)
    (z9 : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      ENNReal.ofReal (ν * r ^ 3) ≤ m7 ((S.term k).flow.flow.metric 0)
        (((S.term k).flow.flow.metric 0).ball (S.term k).base r)) : False := by
  have adh := S.mdF P
    (fun r hr ↦ ⟨B, hB, hbound r hr⟩)
  obtain ⟨G, hcomplete, hnorm, yZ, hvol⟩ :=
    S.yFh P hB hbound z9
  obtain ⟨δ, hδpos, aBe, adr⟩ := S.j0g P adh
  let s := 1 - δ
  have agR : 0 < s := by dsimp [s]; linarith
  have hsone : s < 1 := by dsimp [s]; linarith
  have hscalar : ∀ᶠ k in atTop,
      (1 : ℝ) / 2 ≤ ((S.term k).flow.flow.connection (s - 1)).aF (S.term k).base :=
    Eventually.of_forall fun k ↦ adr k (s - 1) ⟨by dsimp [s]; linarith,
      by dsimp [s]; linarith⟩
  have mo := S.p5B
    G hsone (by norm_num : (0 : ℝ) < 1 / 2) hscalar
  have hshift : (fun t : ℝ ↦ t + s) '' Iic 0 ⊆ Iio 1 := by
    rintro _ ⟨t, ht, rfl⟩
    change t + s < 1
    linarith [show t ≤ 0 from ht]
  let F : bY 3 G.f9.carrier (Iic 0) :=
    G.m4.translate s hshift ordConnected_Iic
      ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  have fku : ∀ t ≤ 0, mC (F.metric t) := by
    intro t ht
    exact hcomplete (t + s) (by change t + s < 1; linarith)
  have p5K : ∀ t ≤ 0, ∀ x,
      (F.connection t).aaO x := by
    intro t ht x
    exact yZ (t + s) (by change t + s < 1; linarith) x
  have p5L : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ B := by
    intro t ht x
    exact hnorm (t + s) (by change t + s < 1; linarith) x
  have yFi : ∃ p, 0 < (F.connection 0).aF p := by
    refine ⟨G.base, ?_⟩
    have hp := mo.trans_le
      ((G.m4.connection s).cq0
        (P.acO 3 G.f9.carrier (G.m4.metric s)
          (G.m4.connection s)) G.base (yZ s hsone G.base))
    change 0 < (G.m4.connection (0 + s)).aF G.base
    rw [zero_add]
    exact hp
  have aBm := F.mdE
    P fku p5K hB p5L yFi
  have hnc := S.mdC P G hcomplete
  let K : oz 3 G.f9.carrier := {
    flow := F
    kappa := kappa / 27
    aqS := div_pos S.aqS (by norm_num)
    complete := fku
    au2 := p5K
    a72 := fun t ht ↦ ⟨B, hB, fun x ↦ by
      rw [abs_of_nonneg (show 0 ≤ (F.connection t).iQ x from Real.sqrt_nonneg _)]
      exact p5L t ht x⟩
    a6N := fun t ht ↦ by
      obtain ⟨x, hx⟩ := aBm t ht
      refine ⟨x, ?_⟩
      have h := (F.connection t).b82 x
      norm_num at h
      intro hz
      rw [hz, mul_zero] at h
      exact hx.not_ge h
    asd := by
      intro r₀ hr₀ t ht p r hr cru kq
      apply (hnc (t + s) (by linarith)).2 p r hr
      intro q hq
      exact kq t ⟨by nlinarith [sq_pos_of_pos hr], le_rfl⟩ q hq
  }
  have yFj : aEt (G.m4.metric 0) G.base = 0 := by
    have h := P.iqf G.f9.carrier K (-s) (by linarith) G.base
    change aEt (G.m4.metric (-s + s)) G.base = 0 at h
    simpa only [neg_add_cancel] using h
  have hν' : 0 < ν / Real.exp (27 * B) ^ 6 := by positivity
  have jG : ENNReal.ofReal (ν / Real.exp (27 * B) ^ 6) ≤
      aEt (G.m4.metric 0) G.base := by
    apply le_sInf
    rintro _ ⟨r, rfl⟩
    have h := ENNReal.div_le_div_right (hvol r.1 r.2) (ENNReal.ofReal r.1 ^ 3)
    have hcancel : (ν / Real.exp (27 * B) ^ 6) * r.1 ^ 3 / r.1 ^ 3 =
        ν / Real.exp (27 * B) ^ 6 := mul_div_cancel_right₀ _ (pow_ne_zero _ r.2.ne')
    rw [← ENNReal.ofReal_pow r.2.le,
      ← ENNReal.ofReal_div_of_pos (pow_pos r.2 3), hcancel] at h
    simpa only [cS7, ENNReal.ofReal_pow r.2.le] using h
  rw [yFj] at jG
  exact (ENNReal.ofReal_pos.mpr hν').not_ge jG
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 4000000
set_option maxSynthPendingDepth 32
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance afos (C : d5.{0} 3) :
    Qi C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {κ : ℝ} (S : ami κ)
  (G : al3 (fun k => (S.term k).carrier)
    (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
  (F : bY 3 G.f9.carrier (Iic 0))
  (hF : ∀ t : ℝ, t < 0 → F.metric t = G.m4.metric (t + 1))
  (P : auG)
  (adh : bwv S)
  (hcomplete : G.f9.aio (G.m4.metric 0))
include hF P adh hcomplete
theorem yGs
    (q : G.f9.carrier) {p : Qa ℝ (Fin 3)}
    (hp : p ∈ (extChartAt (𝓡 3) q).target) {t : ℝ} (ht : t ≤ 0)
    (r : ℕ) (a b : Fin 3) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun x =>
      ((S.term (G.subsequence k)).flow.flow.metric t).c7
        (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) x
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) p)
      atTop (𝓝 (iteratedFDeriv ℝ r (fun x =>
        (F.metric t).c7 (extChartAt (𝓡 3) q).symm x
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) p)) := by
  let E := Qa ℝ (Fin 3)
  let f := fun k (z : ℝ × E) =>
    ((S.term (G.subsequence k)).flow.flow.metric z.1).c7
      (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) z.2
  let g := fun z : ℝ × E =>
    (F.metric z.1).c7 (extChartAt (𝓡 3) q).symm z.2
  obtain ⟨ε, hε, hεc⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hp)
  let ρ := ε / 2
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have lC : Metric.closedBall p ρ ⊆ (extChartAt (𝓡 3) q).target :=
    (Metric.closedBall_subset_ball (by dsimp only [ρ]; linarith)).trans hεc
  have a5s : p ∈ Metric.ball p ρ := Metric.mem_ball_self hρ
  have hg : Qe ℝ ∞ g (Iic 0 ×ˢ Metric.closedBall p ρ) :=
    (F.bdY (isOpen_extChartAt_target q)
      (contMDiffOn_extChartAt_symm (n := ∞) q)).mono (prod_mono subset_rfl lC)
  have hf := S.j0k G q lC
  have nQ := S.mdU G F hF P
    adh hcomplete q hρ lC r (K := {(t, p)}) isCompact_singleton
    (singleton_subset_iff.mpr ⟨show t ∈ Iic 0 from ht, Metric.mem_closedBall_self hρ.le⟩)
  let R := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ)
    (fun _ : Fin r => ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin 3)))
  have bZF := R.continuous.continuousAt.tendsto.comp
    (nQ.tendsto_at (mem_singleton (t, p)))
  have ag1 : Tendsto (fun k => iteratedFDeriv ℝ r (fun x => f k (t, x)) p)
      atTop (𝓝 (iteratedFDeriv ℝ r (fun x => g (t, x)) p)) := by
    have htarget := bcx.fSK
      hρ g hg ht a5s r
    change iteratedFDeriv ℝ r (fun x => g (t, x)) p =
      R (iteratedFDerivWithin ℝ r g (Iic 0 ×ˢ Metric.closedBall p ρ) (t, p)) at htarget
    rw [← htarget] at bZF
    apply bZF.congr'
    filter_upwards [hf] with k hk
    exact (bcx.fSK
      hρ (f k) hk ht a5s r).symm
  have yGt : ContDiffAt ℝ ∞ (fun x => g (t, x)) p := by
    have sO : Qe ℝ ∞ (fun x => g (t, x)) (Metric.closedBall p ρ) :=
      hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => ⟨ht, hx⟩)
    exact sO.contDiffAt
      (mem_of_superset (Metric.isOpen_ball.mem_nhds a5s) Metric.ball_subset_closedBall)
  have hr : (r : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤)
  have hscalar := (b2z a b).continuous_postcomp_continuousMultilinearMap
    |>.continuousAt.tendsto.comp ag1
  rw [← (b2z a b).iteratedFDeriv_comp_left yGt hr] at hscalar
  apply hscalar.congr'
  filter_upwards [hf] with k hk
  have sO : Qe ℝ ∞ (fun x => f k (t, x)) (Metric.closedBall p ρ) :=
    hk.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => ⟨ht, hx⟩)
  have yGu := sO.contDiffAt
    (mem_of_superset (Metric.isOpen_ball.mem_nhds a5s) Metric.ball_subset_closedBall)
  exact ((b2z a b).iteratedFDeriv_comp_left yGu hr).symm
theorem yGv
    (t : ℝ) (ht : t ≤ 0) (x : G.f9.carrier) :
    Tendsto (fun k => ((S.term (G.subsequence k)).flow.flow.connection t).iQ
      (G.embedding k x)) atTop (𝓝 ((F.connection t).iQ x)) := by
  classical
  let c := extChartAt (𝓡 3) x
  let p := c x
  have hp : p ∈ c.target := mem_extChartAt_target x
  have hcx : c.symm p = x := c.left_inv (mem_extChartAt_source x)
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ := G.f9.bDa
    (F.metric t) x t p hp
  have hg : ∀ᶠ y in 𝓝 p, ∀ a b : Fin 3,
      g.jd y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      G.f9.ahT x
        (fun _ y v w => G.f9.aGK (F.metric t) y v w) a b (t, y) :=
    Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  obtain ⟨ρ, hρ, hρc⟩ := G.mdK x
  have hφ : ∀ᶠ k : ℕ in atTop, ∀ᶠ y in 𝓝 p,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (G.embedding k ∘ c.symm) y ∧
        Function.Injective (mfderiv (𝓡 3) (𝓡 3) (G.embedding k ∘ c.symm) y) := by
    filter_upwards [S.mdP G x
      (isCompact_closedBall _ _) hρc] with k hk
    filter_upwards [Metric.ball_mem_nhds p (by positivity : 0 < 2 * ρ)] with y hy
    have hd := hk y (Metric.ball_subset_closedBall hy)
    exact ⟨hd.contMDiffAt, (hd.mfderivToContinuousLinearEquiv (by simp)).injective⟩
  have hnorm := aO.fYz
    (fun k => (S.term (G.subsequence k)).flow.flow.connection t)
    (fun k => G.embedding k ∘ c.symm) D (fun _ : ℕ => p) p hφ (by
      intro r _ a b
      rw [G.f9.bXw
        x _ t p g hg r a b]
      exact S.yGs G F hF P adh hcomplete x hp ht r a b)
  have hlim : D.iQ p = (F.connection t).iQ x := by
    have h4R := G.f9.exA
      (F.metric t) (F.connection t) x t p hp g D hg
    change D.iQ p = (F.connection t).iQ (c.symm p) at h4R
    rw [hcx] at h4R
    exact h4R
  rw [hlim] at hnorm
  simpa only [Function.comp_apply, hcx] using hnorm
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 4000000
set_option maxSynthPendingDepth 32
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bcx
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {N : ℕ → Type*} [∀ k, Qb (N k)]
  [∀ k, Qc (Qa ℝ (Fin n)) (N k)]
  [∀ k, Qf (𝓡 n) ∞ (N k)]
private theorem yGp
    (g : RiemannianMetric n M) (h : ∀ k, RiemannianMetric n (N k))
    (e : ∀ k, M → N k) (p : M)
    (c : Qk M (Qa ℝ (Fin n)))
    (hp : p ∈ c.source)
    (hc : IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ c.symm c.target)
    (hsmooth : ∀ A : Set M, Qh A → ∀ᶠ k in atTop,
      ∀ x ∈ A, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (e k) x)
    {r : ℝ} (hr : 0 < r) (hAt : Metric.closedBall (c p) r ⊆ c.target)
    (d7 :
      Qj (fun k => (h k).c7 (e k ∘ c.symm))
        (g.c7 c.symm) atTop (Metric.closedBall (c p) r)) :
    ∃ U ∈ 𝓝 p, ∀ᶠ k in atTop, ∀ x ∈ U, ∀ v : Qd (𝓡 n) x,
      (h k).inner (e k x) (mfderiv (𝓡 n) (𝓡 n) (e k) x v)
          (mfderiv (𝓡 n) (𝓡 n) (e k) x v) ≤ 2 * g.inner x v v := by
  let E := Qa ℝ (Fin n)
  let : Ql (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have hi (x : E) (hx : x ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm x).IsInvertible :=
    ⟨(hc ⟨x, hx⟩).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  let A := Metric.closedBall (c p) r
  have hA : Qh A := isCompact_closedBall _ _
  have hcont : Qm (g.c7 c.symm) A := by
    intro x hx
    exact (g.aii
      (hc ⟨x, hAt hx⟩).contMDiffAt).continuousAt.continuousWithinAt
  have hpos : ∀ x ∈ A, ∀ v : E, v ≠ 0 →
      0 < g.c7 c.symm x v v := by
    intro x hx v hv
    apply g.pos
    intro hz
    apply hv
    apply (hi x (hAt hx)).injective
    rw [map_zero]
    exact hz
  obtain ⟨a, ha, jG⟩ := b4G hA hcont hpos
  have hconv := (Metric.tendstoUniformlyOn_iff
    (α := E →L[ℝ] E →L[ℝ] ℝ)).mp d7 a ha
  have hAc : Qh (c.symm '' A) := hA.image_of_continuousOn
    (c.symm.continuousOn.mono hAt)
  let U := c.source ∩ c ⁻¹' Metric.ball (c p) r
  have hU : U ∈ 𝓝 p := inter_mem (c.open_source.mem_nhds hp)
    ((c.continuousOn.continuousAt (c.open_source.mem_nhds hp)).preimage_mem_nhds
      (Metric.ball_mem_nhds (c p) (by positivity)))
  refine ⟨U, hU, ?_⟩
  filter_upwards [hconv, hsmooth _ hAc] with k hk hks x hx v
  have hxc : c x ∈ A := Metric.ball_subset_closedBall hx.2
  have hxi := hi (c x) (hAt hxc)
  let w : E := (mfderiv (𝓡 n) (𝓡 n) c.symm (c x)).inverse v
  have zL : |(h k).c7 (e k ∘ c.symm) (c x) w w -
      g.c7 c.symm (c x) w w| ≤ a * ‖w‖ ^ 2 := by
    have hd : ‖(h k).c7 (e k ∘ c.symm) (c x) -
        g.c7 c.symm (c x)‖ ≤ a := by
      simpa only [dist_eq_norm, norm_sub_rev] using (hk (c x) hxc).le
    calc
      _ ≤ ‖(h k).c7 (e k ∘ c.symm) (c x) -
          g.c7 c.symm (c x)‖ * ‖w‖ * ‖w‖ := by
        simpa only [sub_apply, Real.norm_eq_abs] using
          ((h k).c7 (e k ∘ c.symm) (c x) -
            g.c7 c.symm (c x)).le_opNorm₂ w w
      _ ≤ a * ‖w‖ ^ 2 := by
        simpa only [pow_two, mul_assoc] using
          mul_le_mul_of_nonneg_right hd (mul_nonneg (norm_nonneg w) (norm_nonneg w))
  have hbound : (h k).c7 (e k ∘ c.symm) (c x) w w ≤
      2 * g.c7 c.symm (c x) w w := by
    have hh := (abs_le.mp zL).2
    linarith [jG (c x) hxc w]
  have hchain := mfderiv_comp (c x)
    ((hks _ (mem_image_of_mem c.symm hxc)).mdifferentiableAt (by simp))
    ((hc ⟨c x, hAt hxc⟩).contMDiffAt.mdifferentiableAt (by simp))
  have aeF := congrArg (fun y : M =>
    (h k).inner (e k y) (mfderiv (𝓡 n) (𝓡 n) (e k) y v)
      (mfderiv (𝓡 n) (𝓡 n) (e k) y v) ≤ 2 * g.inner y v v) (c.left_inv hx.1)
  apply aeF.mp
  change (h k).inner (e k (c.symm (c x)))
      (mfderiv (𝓡 n) (𝓡 n) (e k ∘ c.symm) (c x) w)
      (mfderiv (𝓡 n) (𝓡 n) (e k ∘ c.symm) (c x) w) ≤
    2 * g.inner (c.symm (c x))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w)
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w) at hbound
  rw [hchain] at hbound
  change (h k).inner (e k (c.symm (c x)))
      (mfderiv (𝓡 n) (𝓡 n) (e k) (c.symm (c x))
        (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w))
      (mfderiv (𝓡 n) (𝓡 n) (e k) (c.symm (c x))
        (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w)) ≤
    2 * g.inner (c.symm (c x))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w)
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w) at hbound
  simpa only [w, hxi.self_apply_inverse] using hbound
theorem yGq
    (g : RiemannianMetric n M) (h : ∀ k, RiemannianMetric n (N k))
    (e : ∀ k, M → N k) {K : Set M} (hK : Qh K)
    (hsmooth : ∀ A : Set M, Qh A → ∀ᶠ k in atTop,
      ∀ x ∈ A, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (e k) x)
    (abp : ∀ p ∈ K,
      ∃ c : Qk M (Qa ℝ (Fin n)),
        p ∈ c.source ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ c.symm c.target ∧
        ∃ r : ℝ, 0 < r ∧ Metric.closedBall (c p) r ⊆ c.target ∧
          Qj (fun k => (h k).c7 (e k ∘ c.symm))
            (g.c7 c.symm) atTop (Metric.closedBall (c p) r)) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v : Qd (𝓡 n) x,
      (h k).cV (e k x) (mfderiv (𝓡 n) (𝓡 n) (e k) x v) ≤
        2 * g.cV x v := by
  classical
  have hlocal (p : M) (hp : p ∈ K) : ∃ U ∈ 𝓝 p,
      ∀ᶠ k in atTop, ∀ x ∈ U, ∀ v : Qd (𝓡 n) x,
        (h k).inner (e k x) (mfderiv (𝓡 n) (𝓡 n) (e k) x v)
            (mfderiv (𝓡 n) (𝓡 n) (e k) x v) ≤ 2 * g.inner x v v := by
    obtain ⟨c, hpc, hc, r, hr, hrc, hm⟩ := abp p hp
    exact yGp g h e p c hpc hc hsmooth hr hrc hm
  choose U hU hbound using hlocal
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' U hU
  have hall := (Filter.eventually_all_finite s.finite_toSet).mpr
    (fun (p : K) (_ : p ∈ s) => hbound p p.property)
  filter_upwards [hall] with k hk x hx v
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs hx)
  have hb := hk p hp x hxp v
  have hv : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · subst v; simp
    · exact (g.pos x v hv).le
  have hb' : (h k).inner (e k x) (mfderiv (𝓡 n) (𝓡 n) (e k) x v)
      (mfderiv (𝓡 n) (𝓡 n) (e k) x v) ≤ (2 : ℝ) ^ 2 * g.inner x v v := by
    nlinarith
  have hn := Real.sqrt_le_sqrt hb'
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hn
  exact hn
end PoincareMT.bcx
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance afor (C : d5.{0} 3) :
    Qi C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {κ : ℝ} (S : ami κ)
  (G : al3 (fun k => (S.term k).carrier)
    (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
theorem p52
    {K : Set G.f9.carrier} (hK : Qh K) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (G.embedding k) x := by
  obtain ⟨j, hj⟩ := G.aoZ hK
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  filter_upwards [eventually_ge_atTop j] with k hk x hx
  exact (G.aRj k ⟨x, hmono hk (hj hx)⟩).contMDiffAt
theorem yGr
    (F : bY 3 G.f9.carrier (Iic 0))
    (hF : ∀ t : ℝ, t < 0 → F.metric t = G.m4.metric (t + 1))
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    {K : Set G.f9.carrier} (hK : Qh K) {t : ℝ} (ht : t ≤ 0) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v : G.f9.tangent x,
      ((S.term (G.subsequence k)).flow.flow.metric t).cV (G.embedding k x)
          (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) x v) ≤
        2 * (F.metric t).cV x v := by
  apply bcx.yGq
    (F.metric t) (fun k => (S.term (G.subsequence k)).flow.flow.metric t)
    G.embedding hK
    (fun A hA => S.p52 G hA)
  intro q _
  let E := Qa ℝ (Fin 3)
  let : Ql (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let c := chartAt E q
  let d : Qs (𝓡 3) (𝓡 3) G.f9.carrier E ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  have hcoe : (extChartAt (𝓡 3) q : G.f9.carrier → E) = c := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp, c]
  have hsymm : ((extChartAt (𝓡 3) q).symm : E → G.f9.carrier) = c.symm := by
    simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id, c]
  have htarget : (extChartAt (𝓡 3) q).target = c.target := by
    simp only [extChartAt_target, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, preimage_id, range_id, inter_univ, c]
  obtain ⟨r, hr, hrc⟩ := G.mdK q
  refine ⟨c, mem_chart_source E q, ?_, 2 * r, by positivity, ?_, ?_⟩
  · intro x
    exact d.symm.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ x.property
  · simpa only [hcoe, htarget] using hrc
  have hzero := S.mdU G F hF P
    adh hcomplete q (by positivity : 0 < 2 * r) hrc 0
    (K := {t} ×ˢ Metric.closedBall (extChartAt (𝓡 3) q q) (2 * r))
    (isCompact_singleton.prod (isCompact_closedBall _ _))
    (prod_mono (singleton_subset_iff.mpr (show t ∈ Iic 0 from ht)) subset_rfl)
  have hvalue := (ContinuousMultilinearMap.uniformContinuous_eval_const
    (0 : Fin 0 → ℝ × E)).comp_tendstoUniformlyOn hzero
  change TendstoUniformlyOn
    (fun k (z : ℝ × E) => ((S.term (G.subsequence k)).flow.flow.metric z.1).c7
      (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) z.2)
    (fun z : ℝ × E => (F.metric z.1).c7 (extChartAt (𝓡 3) q).symm z.2)
    atTop ({t} ×ˢ Metric.closedBall (extChartAt (𝓡 3) q q) (2 * r)) at hvalue
  have sO := (hvalue.comp (fun x : E => (t, x))).mono
    (show Metric.closedBall (extChartAt (𝓡 3) q q) (2 * r) ⊆
      (fun x : E => (t, x)) ⁻¹' ({t} ×ˢ Metric.closedBall (extChartAt (𝓡 3) q q) (2 * r))
      from fun x hx => ⟨mem_singleton t, hx⟩)
  simpa only [Function.comp_def, hcoe, hsymm] using sO
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
private theorem yGG
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g h : RiemannianMetric n M} (D : aO g) (E : aO h)
    (heq : g = h) (x : M) : D.aF x = E.aF x := by
  subst h
  exact D.aMm E x
private theorem yGH
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g h : RiemannianMetric n M} (D : aO g) (E : aO h)
    (heq : g = h) (x : M) :
    D.aaO x ↔ E.aaO x := by
  subst h
  simp only [aO.aaO,
    aO.bVG, D.bHY E]
namespace bY
theorem yGI
    (P : auG)
    {M : Type} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    (F : bY 3 M (Iic 0))
    (yZ : ∀ t : ℝ, t < 0 → ∀ x : M,
      (F.connection t).aaO x) (x : M) :
    (F.connection 0).aaO x := by
  classical
  intro A hA
  let e := (F.metric 0).orthonormalBasis x
  have afR : Tendsto (fun t : ℝ => ∑ a, ∑ b, ∑ c, ∑ d,
      A a b * A c d * (F.connection t).jW x (e a) (e b) (e c) (e d))
      (𝓝[<] 0) (𝓝 ((F.connection 0).bVG x A)) := by
    unfold aO.bVG
    apply tendsto_finsetSum
    intro a _
    apply tendsto_finsetSum
    intro b _
    apply tendsto_finsetSum
    intro c _
    apply tendsto_finsetSum
    intro d _
    exact tendsto_const_nhds.mul
      ((P.bSP M (Iic 0) F 0 (by change (0 : ℝ) ≤ 0; exact le_refl 0)
        x (e a) (e b) (e c) (e d)).continuousWithinAt.mono
        Iio_subset_Iic_self)
  apply ge_of_tendsto afR
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (F.connection t).e9l x (yZ t ht x) e A hA
end bY
namespace ami
variable {kappa : ℝ} (S : ami kappa)
local instance afow (k : ℕ) :
    Qi (S.term k).carrier.carrier := (S.term k).connectedSpace
variable (G : al3 (fun k => (S.term k).carrier)
  (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
theorem yGJ
    (P : auG)
    (adh : bwv S)
    (F : bY 3 G.f9.carrier (Iic 0))
    (d7 : ∀ t : ℝ, t < 0 → F.metric t = G.m4.metric (t + 1)) :
    (F.connection 0).aF G.base = 1 := by
  obtain ⟨D, _, hD⟩ := S.p5I P adh
  have htendsto (t : ℝ) (ht : t < 0) :
      Tendsto (fun k => ((S.term (G.subsequence k)).flow.flow.connection t).aF
        (S.term (G.subsequence k)).base) atTop
        (𝓝 ((F.connection t).aF G.base)) := by
    have h := S.mdW G (t + 1) (by linarith) G.base
    rw [← yGG
      (F.connection t) (G.m4.connection (t + 1)) (d7 t ht) G.base] at h
    have hshift : t + 1 - 1 = t := by ring
    change Tendsto (fun k => ((S.term (G.subsequence k)).flow.flow.connection
      (t + 1 - 1)).aF (G.embedding k G.base)) atTop
        (𝓝 ((F.connection t).aF G.base)) at h
    rw [hshift] at h
    simpa only [G.ay7] using h
  have j4 (t : ℝ) (ht : t < 0) : (F.connection t).aF G.base ≤ 1 := by
    apply le_of_tendsto (htendsto t ht)
    exact Eventually.of_forall fun k => by
      have h := P.cS9 (S.term (G.subsequence k)).carrier.carrier
        (S.term (G.subsequence k)).flow t 0 ht.le le_rfl (S.term (G.subsequence k)).base
      simpa only [(S.term (G.subsequence k)).bC9] using h
  have jG (t : ℝ) (ht : t < 0) :
      1 - D * (0 - t) ≤ (F.connection t).aF G.base := by
    apply ge_of_tendsto (htendsto t ht)
    exact Eventually.of_forall fun k => by linarith [hD (G.subsequence k) t ht.le]
  have hreg : Qm (fun t => (F.connection t).aF G.base) (Iic 0) :=
    (P.azp G.f9.carrier (Iic 0) F).continuousOn.comp
      (f := fun t : ℝ => (t, G.base))
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, mem_univ _⟩)
  have hzero : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by simp
  apply le_antisymm
  · exact le_on_closure (s := Iio (0 : ℝ)) j4 (by simpa only [closure_Iio] using hreg)
      continuousOn_const hzero
  · have h := le_on_closure (s := Iio (0 : ℝ)) jG
      (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      (by simpa only [closure_Iio] using hreg) hzero
    simpa only [sub_self, mul_zero, sub_zero] using h
theorem mdV
    (P : auG)
    (F : bY 3 G.f9.carrier (Iic 0))
    (d7 : ∀ t : ℝ, t < 0 → F.metric t = G.m4.metric (t + 1)) :
    ∀ t : ℝ, t ≤ 0 → ∀ x : G.f9.carrier,
      (F.connection t).aaO x := by
  have hinterior (t : ℝ) (ht : t < 0) (x : G.f9.carrier) :
      (F.connection t).aaO x :=
    (yGH
      (F.connection t) (G.m4.connection (t + 1)) (d7 t ht) x).mpr
      (S.gLc G (t + 1) (by linarith) x)
  intro t ht x
  rcases lt_or_eq_of_le ht with ht | rfl
  · exact hinterior t ht x
  · exact F.yGI P hinterior x
end ami
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qn M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
theorem b2k.yyg
    {d : ℕ} (H : b2k.{u} d)
    (K : oz 3 M) (aLq : ¬ aWx K)
    (S : afq K) :
    ∃ L : awI S,
      ENNReal.ofReal fpi ≤
        (L.convergence.limit.flow.metric (-1)).e6
          ((L.convergence.limit.flow.metric (-1)).ball L.convergence.limit.base (1 / 4)) ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        (L.convergence.limit.flow.connection (-1)).aF x = 1 := by
  classical
  obtain ⟨L, hL⟩ := H.ims M K S
  let C := L.convergence.limit.carrier
  let : PreconnectedSpace C.carrier := ⟨C.connected.isPreconnected⟩
  let : Nonempty C.carrier := ⟨Classical.choose C.connected.nonempty⟩
  let : Qi C.carrier := ⟨inferInstance⟩
  obtain ⟨S₀, G, _, an1, ⟨model⟩⟩ := hL.yzF
  have hscalar (x : C.carrier) : (G.flow.connection (-1)).aF x =
      (L.convergence.limit.flow.connection (-1)).aF x :=
    congrArg (fun F : bY 3 C.carrier (Set.Iio 0) =>
      (F.connection (-1)).aF x) an1
  cases model with
  | edK c =>
    exfalso
    apply aLq
    apply bfX.yy6
      H K S L.convergence c.compact
    exact (congrArg (fun F : bY 3 C.carrier (Set.Iio 0) =>
      aC7 (F.metric (-1)) (F.connection (-1))) an1).mp
        (c.gKY (-1) (by norm_num))
  | cSl c =>
    refine ⟨L, ?_, ?_⟩
    · simpa only [an1] using (c.jZE L.convergence.limit.base).ge
    · intro x
      exact (hscalar x).symm.trans (by
        simpa only [neg_div_neg_eq, div_one] using c.aF (-1) (by norm_num) x)
  | edL q =>
    refine ⟨L, ?_, ?_⟩
    · simpa only [an1] using q.yyE L.convergence.limit.base
    · intro x
      exact (hscalar x).symm.trans (by
        simpa only [neg_div_neg_eq, div_one] using q.aF (-1) (by norm_num) x)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.M30.Cylinder
theorem j0N
    {F : uO.{u}} {C : l5.{u}}
    {origin scale : ℝ} {J : mO} {U : TopologicalSpace.Opens C.carrier}
    (e : abI F C origin scale J.domain U)
    {Y : Type v} [Qb Y]
    [Qc (Qa ℝ (Fin 3)) Y] [Qf (𝓡 3) ∞ Y]
    (f : Y → C.carrier) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (himage : ∀ x, f x ∈ U) (G : bY 3 Y J.domain)
    (hG : ∀ s (hs : s ∈ J.domain) (x : Y) (v w : Qd (𝓡 3) x),
      (G.metric s).inner x v w = e.abL s hs (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w))
    (s : ℝ) (hs : s ∈ J.domain) (x : Y) :
    (G.connection s).aF x = F.scalar (e.aaF s hs (f x)) / scale ∧
      (G.connection s).iQ x =
        F.aPX (e.aaF s hs (f x)) / scale ∧
      (G.connection s).agn x =
        (F.connection (e.aaF s hs (f x)).1).agn
          (e.aaF s hs (f x)).2 / scale := by
  let q : Y → (F.slice (origin + s / scale)).carrier := e.forward s hs ∘ f
  let h := M13.ado (F.metric (origin + s / scale)) scale e.iO
  let D := M13.aol (F.connection (origin + s / scale)) scale e.iO
  have hq : ContMDiff (𝓡 3) (𝓡 3) ∞ q := by
    intro y
    exact ((e.aa6 s hs (f y) (himage y)).contMDiffAt
      (U.isOpen.mem_nhds (himage y))).comp y (hf y)
  have d7 : ∀ y ∈ (univ : Set Y), ∀ v w : Qd (𝓡 3) y,
      (G.metric s).inner y v w = h.inner (q y)
        (mfderiv (𝓡 3) (𝓡 3) q y v) (mfderiv (𝓡 3) (𝓡 3) q y w) := by
    intro y _ v w
    have yI := (e.aa6 s hs (f y) (himage y)).contMDiffAt
      (U.isOpen.mem_nhds (himage y))
    have hderiv := mfderiv_comp y (yI.mdifferentiableAt (by simp))
      ((hf y).mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) q y = _ at hderiv
    rw [hG s hs y v w]
    change _ = scale * (F.metric (origin + s / scale)).inner (q y)
      (mfderiv (𝓡 3) (𝓡 3) q y v) (mfderiv (𝓡 3) (𝓡 3) q y w)
    rw [hderiv]
    rfl
  have hscalar := (G.connection s).av9 D
    isOpen_univ hq.contMDiffOn d7 (mem_univ x)
  have hnorm := (G.connection s).bj7 D
    isOpen_univ hq.contMDiffOn d7 (mem_univ x)
  have abH := adY.ddj
    (G.connection s) D isOpen_univ hq.contMDiffOn d7 (mem_univ x)
  have hhom := M13.aNS
    (F.metric (origin + s / scale)) scale e.iO
  have dBE := M13.bgV
    (F.metric (origin + s / scale)) h
    (Diffeomorph.refl (𝓡 3) (F.slice (origin + s / scale)).carrier ∞)
    scale e.iO hhom (F.connection (origin + s / scale)) D (q x)
  have mfS := M13.b4W
    (F.metric (origin + s / scale)) h
    (Diffeomorph.refl (𝓡 3) (F.slice (origin + s / scale)).carrier ∞)
    scale e.iO hhom (F.connection (origin + s / scale)) D (q x)
  have yNe := adY.jSc
    (F.connection (origin + s / scale)) e.iO D (q x)
  refine ⟨hscalar.trans dBE, hnorm.trans mfS, ?_⟩
  change (G.connection s).agn x =
    (F.connection (origin + s / scale)).agn (q x) / scale
  simpa only [div_eq_mul_inv, mul_comm] using abH.trans yNe
end PoincareMT.M30.Cylinder
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem yN9
    (S : aew.{u}) (rho v T B : ℝ)
    (jD : 0 < rho) (hT : 0 < T) (hcompact : bT0 S) :
    let W : ℕ → ℝ := fun k => (k : ℝ) + rho + 2
    let hW : ∀ k, 0 < W k := fun k => by dsimp [W]; positivity
    let C : ℕ → l5.{u} := fun j => (S.flow j).slice (S.base j).1
    let gbar : ∀ j : ℕ, RiemannianMetric 3 (C j).carrier := fun j =>
      M13.ado ((S.flow j).metric (S.base j).1)
        (S.scale j) (S.aez j)
    let U : ∀ j : ℕ, ℕ → TopologicalSpace.Opens (C j).carrier := fun j k =>
      ⟨S.aj2 j (W k), dVH S j (W k)⟩
    let p : ∀ j k : ℕ, U j k := fun j k =>
      ⟨(S.base j).2, (eyP S j (hW k)).1⟩
    (∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta → ∀ᶠ j : ℕ in atTop,
      Nonempty (aJN S j A T B eta)) →
    (∀ᶠ j : ℕ in atTop, ENNReal.ofReal v ≤
      m7 (gbar j) ((gbar j).ball (S.base j).2 rho)) →
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      ∃ E : ∀ k : ℕ,
        aJN S (sigma k) (W k) T B (1 / ((k : ℝ) + 1)),
      ∃ G : ∀ k : ℕ, bY 3 (U (sigma k) k) (Icc (-T) 0),
        (∀ (k : ℕ) (s : ℝ) (hs : s ∈ Icc (-T) 0) (x : U (sigma k) k)
            (z w : TangentSpace (𝓡 3) x),
          ((G k).metric s).inner x z w = (E k).embedding.abL s hs x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (sigma k) k → (C (sigma k)).carrier) x z)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (sigma k) k → (C (sigma k)).carrier) x w)) ∧
        (∀ (k : ℕ) (x : U (sigma k) k) (z w : TangentSpace (𝓡 3) x),
          ((G k).metric 0).inner x z w = (gbar (sigma k)).inner x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (sigma k) k → (C (sigma k)).carrier) x z)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (sigma k) k → (C (sigma k)).carrier) x w)) ∧
        (∀ (k : ℕ) (s : ℝ), s ∈ Icc (-T) 0 → ∀ x : U (sigma k) k,
          ((G k).connection s).iQ x ≤ B) ∧
        (∀ k : ℕ, ((G k).connection 0).aF (p (sigma k) k) = 1) ∧
        (∀ k : ℕ, ENNReal.ofReal v ≤
          ((G k).metric 0).e6 (((G k).metric 0).ball (p (sigma k) k) rho)) ∧
        ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
          IsCompact (closure (((G k).metric 0).ball (p (sigma k) k) A)) := by
  classical
  dsimp only
  let W (k : ℕ) : ℝ := (k : ℝ) + rho + 2
  let L (k : ℕ) : ℝ := (k : ℝ) + rho + 1
  let Gamma (k : ℕ) : ℝ := (L k + W k) / 2
  let C (j : ℕ) := (S.flow j).slice (S.base j).1
  let gbar (j : ℕ) : RiemannianMetric 3 (C j).carrier :=
    M13.ado ((S.flow j).metric (S.base j).1)
      (S.scale j) (S.aez j)
  have hW (k : ℕ) : 0 < W k := by dsimp [W]; positivity
  have mge (k : ℕ) : rho < W k := by
    have hk := Nat.cast_nonneg (α := ℝ) k
    dsimp [W]
    linarith
  have ahj (k : ℕ) : 0 < Gamma k := by dsimp [Gamma, L, W]; positivity
  have mgg (k : ℕ) : L k < Gamma k := by dsimp [Gamma, W, L]; linarith
  have hLW (k : ℕ) : L k < W k := by dsimp [W, L]; linarith
  intro aAA z9
  have hrows (k : ℕ) : ∀ᶠ j : ℕ in atTop,
      Nonempty (aJN S j (W k) T B (1 / ((k : ℝ) + 1))) ∧
        IsCompact (closure (S.aj2 j (Gamma k))) ∧
          ENNReal.ofReal v ≤
            m7 (gbar j) ((gbar j).ball (S.base j).2 rho) :=
    (aAA (W k) (hW k) (1 / ((k : ℝ) + 1)) (by positivity)).and
      ((hcompact (Gamma k) (ahj k)).and z9)
  obtain ⟨sigma, oO, ao3⟩ :=
    Poincare.dBC hrows
  have hrow (k : ℕ) := ao3 k k le_rfl
  let U (k : ℕ) : TopologicalSpace.Opens (C (sigma k)).carrier :=
    ⟨S.aj2 (sigma k) (W k), dVH S (sigma k) (W k)⟩
  let p (k : ℕ) : U k :=
    ⟨(S.base (sigma k)).2, (eyP S (sigma k) (hW k)).1⟩
  let E (k : ℕ) :
      aJN S (sigma k) (W k) T B (1 / ((k : ℝ) + 1)) :=
    Classical.choice (hrow k).1
  have hsource (k : ℕ) := j0J (E k) (hW k) hT
  let G (k : ℕ) : bY 3 (U k) (Icc (-T) 0) := Classical.choose (hsource k)
  have hG (k : ℕ) := (Classical.choose_spec (hsource k)).1
  have d7 (k : ℕ) := (Classical.choose_spec (hsource k)).2.1
  let J : mO := {
    domain := Icc (-T) 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨-T, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩,
      by linarith⟩ }
  have kq (k : ℕ) (s : ℝ) (hs : s ∈ Icc (-T) 0) (x : U k) :
      ((G k).connection s).iQ x ≤ B := by
    rw [(Cylinder.f03 (J := J) (E k).embedding (G k)
      (hG k) s hs x).2]
    apply (div_le_iff₀ (S.aez (sigma k))).mpr
    exact (le_abs_self _).trans ((E k).apC s hs x.val x.property)
  have ahJ (k : ℕ) (r : ℝ) :
      (gbar (sigma k)).ball (S.base (sigma k)).2 r = S.aj2 (sigma k) r :=
    c3A S (sigma k) r
  have hU (k : ℕ) : (U k : Set (C (sigma k)).carrier) =
      (gbar (sigma k)).ball (S.base (sigma k)).2 (W k) := (ahJ k (W k)).symm
  have mgh (k : ℕ) :
      IsCompact (closure ((gbar (sigma k)).ball (S.base (sigma k)).2 (L k))) := by
    have aPA : IsCompact
        (closure ((gbar (sigma k)).ball (S.base (sigma k)).2 (Gamma k))) := by
      rw [ahJ]
      exact (hrow k).2.1
    exact aPA.of_isClosed_subset isClosed_closure
      (closure_mono fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal (mgg k).le))
  have mgi (k : ℕ) :
      closure ((gbar (sigma k)).ball (S.base (sigma k)).2 (L k)) ⊆ U k := by
    let : LocallyCompactSpace (C (sigma k)).carrier :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) (C (sigma k)).carrier
    let : Bundle.RiemannianBundle
        (TangentSpace (𝓡 3) : (C (sigma k)).carrier → Type _) :=
      ⟨(gbar (sigma k)).toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓡 3) : (C (sigma k)).carrier → Type _) :=
      ⟨⟨(gbar (sigma k)).inner, (gbar (sigma k)).toContinuousRiemannianMetric.continuous,
        fun _ _ _ => rfl⟩⟩
    let : EMetricSpace (C (sigma k)).carrier :=
      EMetricSpace.ofRiemannianMetric (𝓡 3) (C (sigma k)).carrier
    have hclosed : IsClosed {y : (C (sigma k)).carrier |
        edist (S.base (sigma k)).2 y ≤ ENNReal.ofReal (L k)} :=
      isClosed_le (continuous_const.edist continuous_id) continuous_const
    have hsub : (gbar (sigma k)).ball (S.base (sigma k)).2 (L k) ⊆
        {y : (C (sigma k)).carrier | edist (S.base (sigma k)).2 y ≤ ENNReal.ofReal (L k)} := by
      intro y hy
      change edist (S.base (sigma k)).2 y < ENNReal.ofReal (L k) at hy
      exact hy.le
    intro y hy
    rw [hU k]
    exact (closure_minimal hsub hclosed hy).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (hW k)).mpr (hLW k))
  have mgj (k : ℕ) :
      IsCompact (closure (((G k).metric 0).ball (p k) (L k))) :=
    p7G (gbar (sigma k)) (U k) ((G k).metric 0)
      (d7 k) (p k) (mgh k) (mgi k)
  refine ⟨sigma, oO, E, G, hG, d7, kq, ?_, ?_, ?_⟩
  · intro k
    have hzero : (0 : ℝ) ∈ Icc (-T) 0 := ⟨by linarith, le_rfl⟩
    rw [(Cylinder.f03 (J := J) (E k).embedding (G k)
      (hG k) 0 hzero (p k)).1, (E k).aL2 hzero (p k).val (p k).property]
    exact div_self (S.aez (sigma k)).ne'
  · intro k
    have mgk :
        (gbar (sigma k)).ball (S.base (sigma k)).2 rho ⊆ U k := by
      rw [hU k]
      exact fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal (mge k).le)
    have mgl := p7H
      (gbar (sigma k)) (U k) ((G k).metric 0) (d7 k) (p k) mgk
    rw [← auP, mgl]
    exact (hrow k).2.2
  · intro A _hA
    obtain ⟨N, hN⟩ := exists_nat_ge A
    filter_upwards [eventually_ge_atTop N] with k hk
    have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hAL : A ≤ L k := by dsimp [L]; linarith
    exact (mgj k).of_isClosed_subset isClosed_closure
      (closure_mono fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal hAL))
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem yOf
    (S : aew.{u}) (rho v : ℝ) (T B : ℕ → ℝ)
    (jD : 0 < rho) (hT : ∀ j, 0 < T j) (ccm : Monotone T)
    (hcompact : bT0 S) :
    let W : ℕ → ℝ := fun k => (k : ℝ) + rho + 2
    let eta : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    let hW : ∀ k, 0 < W k := fun k => by dsimp [W]; positivity
    let C : ℕ → l5.{u} := fun n => (S.flow n).slice (S.base n).1
    let gbar : ∀ n : ℕ, RiemannianMetric 3 (C n).carrier := fun n =>
      M13.ado ((S.flow n).metric (S.base n).1)
        (S.scale n) (S.aez n)
    let U : ∀ n : ℕ, ℕ → TopologicalSpace.Opens (C n).carrier := fun n k =>
      ⟨S.aj2 n (W k), dVH S n (W k)⟩
    let p : ∀ n k : ℕ, U n k := fun n k =>
      ⟨(S.base n).2, (eyP S n (hW k)).1⟩
    (∀ j : ℕ, ∀ A : ℝ, 0 < A → ∀ error : ℝ, 0 < error → ∀ᶠ n : ℕ in atTop,
      Nonempty (aJN S n A (T j) (B j) error)) →
    (∀ᶠ n : ℕ in atTop, ENNReal.ofReal v ≤
      m7 (gbar n) ((gbar n).ball (S.base n).2 rho)) →
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      ∃ E : ∀ k : ℕ,
        aJN S (sigma k) (W k) (T k) (B k) (eta k),
      ∃ F : ∀ k : ℕ, bY 3 (U (sigma k) k) (Icc (-(T k)) 0),
        (∀ (k : ℕ) (s : ℝ) (hs : s ∈ Icc (-(T k)) 0) (x : U (sigma k) k)
            (z w : TangentSpace (𝓡 3) x),
          ((F k).metric s).inner x z w = (E k).embedding.abL s hs x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (sigma k) k → (C (sigma k)).carrier) x z)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (sigma k) k → (C (sigma k)).carrier) x w)) ∧
        (∀ (k : ℕ) (x : U (sigma k) k) (z w : TangentSpace (𝓡 3) x),
          ((F k).metric 0).inner x z w = (gbar (sigma k)).inner x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (sigma k) k → (C (sigma k)).carrier) x z)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (sigma k) k → (C (sigma k)).carrier) x w)) ∧
        (∀ j k : ℕ, j ≤ k → ∀ s : ℝ, s ∈ Icc (-(T j)) 0 →
          ∀ x : U (sigma k) k, ((F k).connection s).iQ x ≤ B j) ∧
        (∀ (k : ℕ) (s : ℝ), s ∈ Icc (-(T k)) 0 → ∀ x : U (sigma k) k,
          0 ≤ ((F k).connection s).agn x ∧
            ((F k).connection s).agn x ≤ eta k) ∧
        (∀ k : ℕ, ((F k).connection 0).aF (p (sigma k) k) = 1) ∧
        (∀ k : ℕ, ENNReal.ofReal v ≤
          ((F k).metric 0).e6 (((F k).metric 0).ball (p (sigma k) k) rho)) ∧
        ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
          IsCompact (closure (((F k).metric 0).ball (p (sigma k) k) A)) := by
  classical
  dsimp only
  let W (k : ℕ) : ℝ := (k : ℝ) + rho + 2
  let eta (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let L (k : ℕ) : ℝ := (k : ℝ) + rho + 1
  let Gamma (k : ℕ) : ℝ := (L k + W k) / 2
  let C (n : ℕ) := (S.flow n).slice (S.base n).1
  let gbar (n : ℕ) : RiemannianMetric 3 (C n).carrier :=
    M13.ado ((S.flow n).metric (S.base n).1)
      (S.scale n) (S.aez n)
  have hW (k : ℕ) : 0 < W k := by dsimp [W]; positivity
  have jh (k : ℕ) : 0 < eta k := by dsimp [eta]; positivity
  have mge (k : ℕ) : rho < W k := by
    have hk := Nat.cast_nonneg (α := ℝ) k
    dsimp [W]
    linarith
  have ahj (k : ℕ) : 0 < Gamma k := by dsimp [Gamma, L, W]; positivity
  have mgg (k : ℕ) : L k < Gamma k := by dsimp [Gamma, W, L]; linarith
  have hLW (k : ℕ) : L k < W k := by dsimp [W, L]; linarith
  intro aAA z9
  have hfinite (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (k + 1),
      Nonempty (aJN S n (W k) (T j) (B j) (eta k)) := by
    apply (Filter.eventually_all_finset (Finset.range (k + 1))).2
    intro j _hj
    exact aAA j (W k) (hW k) (eta k) (jh k)
  have hrows (k : ℕ) : ∀ᶠ n : ℕ in atTop,
      (∀ j : ℕ, j ≤ k →
        Nonempty (aJN S n (W k) (T j) (B j) (eta k))) ∧
        IsCompact (closure (S.aj2 n (Gamma k))) ∧
          ENNReal.ofReal v ≤
            m7 (gbar n) ((gbar n).ball (S.base n).2 rho) := by
    filter_upwards [hfinite k, hcompact (Gamma k) (ahj k), z9] with n hn hball hv
    refine ⟨?_, hball, hv⟩
    intro j hj
    exact hn j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
  obtain ⟨sigma, oO, ao3⟩ :=
    Poincare.dBC hrows
  have hrow (k : ℕ) := ao3 k k le_rfl
  let U (k : ℕ) : TopologicalSpace.Opens (C (sigma k)).carrier :=
    ⟨S.aj2 (sigma k) (W k), dVH S (sigma k) (W k)⟩
  let p (k : ℕ) : U k :=
    ⟨(S.base (sigma k)).2, (eyP S (sigma k) (hW k)).1⟩
  let A (k j : ℕ) (hjk : j ≤ k) :
      aJN S (sigma k) (W k) (T j) (B j) (eta k) :=
    Classical.choice ((hrow k).1 j hjk)
  let E (k : ℕ) :
      aJN S (sigma k) (W k) (T k) (B k) (eta k) := A k k le_rfl
  have hsource (k : ℕ) := j0J (E k) (hW k) (hT k)
  let F (k : ℕ) : bY 3 (U k) (Icc (-(T k)) 0) := Classical.choose (hsource k)
  have hF (k : ℕ) := (Classical.choose_spec (hsource k)).1
  have d7 (k : ℕ) := (Classical.choose_spec (hsource k)).2.1
  let J (k : ℕ) : mO := {
    domain := Icc (-(T k)) 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨-(T k), ⟨le_rfl, by linarith [hT k]⟩,
      0, ⟨by linarith [hT k], le_rfl⟩, by linarith [hT k]⟩ }
  have hzero (k : ℕ) : (0 : ℝ) ∈ Icc (-(T k)) 0 := ⟨by linarith [hT k], le_rfl⟩
  have kq (j k : ℕ) (hjk : j ≤ k) (s : ℝ) (hs : s ∈ Icc (-(T j)) 0)
      (x : U k) : ((F k).connection s).iQ x ≤ B j := by
    have hsk : s ∈ Icc (-(T k)) 0 :=
      ⟨(neg_le_neg (ccm hjk)).trans hs.1, hs.2⟩
    have nZ : (E k).embedding.aaF 0 (hzero k) x.val =
        (A k j hjk).embedding.aaF 0 (hzero j) x.val :=
      ((E k).aL2 (hzero k) x.val x.property).trans
        ((A k j hjk).aL2 (hzero j) x.val x.property).symm
    have hpoint := Cylinder.j0P (E k).embedding (A k j hjk).embedding
      ordConnected_Icc ordConnected_Icc x.property x.property (hzero k) (hzero j) nZ
      s hsk hs
    rw [(Cylinder.f03 (J := J k) (E k).embedding (F k)
      (hF k) s hsk x).2, hpoint]
    apply (div_le_iff₀ (S.aez (sigma k))).mpr
    exact (le_abs_self _).trans ((A k j hjk).apC s hs x.val x.property)
  have aDz (k : ℕ) (s : ℝ) (hs : s ∈ Icc (-(T k)) 0) (x : U k) :
      0 ≤ ((F k).connection s).agn x ∧
        ((F k).connection s).agn x ≤ eta k := by
    constructor
    · exact le_max_right _ _
    · rw [Cylinder.mfZ (J := J k) (E k).embedding
        (F k) (hF k) s hs x]
      apply (div_le_iff₀ (S.aez (sigma k))).mpr
      exact (E k).bA1 s hs x.val x.property
  have ahJ (k : ℕ) (r : ℝ) :
      (gbar (sigma k)).ball (S.base (sigma k)).2 r = S.aj2 (sigma k) r :=
    c3A S (sigma k) r
  have hU (k : ℕ) : (U k : Set (C (sigma k)).carrier) =
      (gbar (sigma k)).ball (S.base (sigma k)).2 (W k) := (ahJ k (W k)).symm
  have mgh (k : ℕ) :
      IsCompact (closure ((gbar (sigma k)).ball (S.base (sigma k)).2 (L k))) := by
    have aPA : IsCompact
        (closure ((gbar (sigma k)).ball (S.base (sigma k)).2 (Gamma k))) := by
      rw [ahJ]
      exact (hrow k).2.1
    exact aPA.of_isClosed_subset isClosed_closure
      (closure_mono fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal (mgg k).le))
  have mgi (k : ℕ) :
      closure ((gbar (sigma k)).ball (S.base (sigma k)).2 (L k)) ⊆ U k := by
    let : LocallyCompactSpace (C (sigma k)).carrier :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) (C (sigma k)).carrier
    let : Bundle.RiemannianBundle
        (TangentSpace (𝓡 3) : (C (sigma k)).carrier → Type _) :=
      ⟨(gbar (sigma k)).toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓡 3) : (C (sigma k)).carrier → Type _) :=
      ⟨⟨(gbar (sigma k)).inner, (gbar (sigma k)).toContinuousRiemannianMetric.continuous,
        fun _ _ _ => rfl⟩⟩
    let : EMetricSpace (C (sigma k)).carrier :=
      EMetricSpace.ofRiemannianMetric (𝓡 3) (C (sigma k)).carrier
    have hclosed : IsClosed {y : (C (sigma k)).carrier |
        edist (S.base (sigma k)).2 y ≤ ENNReal.ofReal (L k)} :=
      isClosed_le (continuous_const.edist continuous_id) continuous_const
    have hsub : (gbar (sigma k)).ball (S.base (sigma k)).2 (L k) ⊆
        {y : (C (sigma k)).carrier | edist (S.base (sigma k)).2 y ≤ ENNReal.ofReal (L k)} := by
      intro y hy
      change edist (S.base (sigma k)).2 y < ENNReal.ofReal (L k) at hy
      exact hy.le
    intro y hy
    rw [hU k]
    exact (closure_minimal hsub hclosed hy).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (hW k)).mpr (hLW k))
  have mgj (k : ℕ) :
      IsCompact (closure (((F k).metric 0).ball (p k) (L k))) :=
    p7G (gbar (sigma k)) (U k) ((F k).metric 0)
      (d7 k) (p k) (mgh k) (mgi k)
  refine ⟨sigma, oO, E, F, hF, d7, kq, aDz, ?_, ?_, ?_⟩
  · intro k
    rw [(Cylinder.f03 (J := J k) (E k).embedding (F k)
      (hF k) 0 (hzero k) (p k)).1,
      (E k).aL2 (hzero k) (p k).val (p k).property]
    exact div_self (S.aez (sigma k)).ne'
  · intro k
    have mgk :
        (gbar (sigma k)).ball (S.base (sigma k)).2 rho ⊆ U k := by
      rw [hU k]
      exact fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal (mge k).le)
    have mgl := p7H
      (gbar (sigma k)) (U k) ((F k).metric 0) (d7 k) (p k) mgk
    rw [← auP, mgl]
    exact (hrow k).2.2
  · intro A _hA
    obtain ⟨N, hN⟩ := exists_nat_ge A
    filter_upwards [eventually_ge_atTop N] with k hk
    have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hAL : A ≤ L k := by dsimp [L]; linarith
    exact (mgj k).of_isClosed_subset isClosed_closure
      (closure_mono fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal hAL))
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yRz
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (q : G.limit.carrier.carrier)
    (r : ℕ) (a b : Fin 3)
    {K : Set (ℝ × Qa ℝ (Fin 3))}
    (hK : Qh K) (hKc : K ⊆ aXr G.limit q) :
    Qj
      (fun k p => iteratedFDeriv ℝ r
        (fun y => azQ (G.embedding k) q a b (p.1, y)) p.2)
      (fun p => iteratedFDeriv ℝ r
        (fun y => (G.limit.flow.metric p.1).c7
          (extChartAt (𝓡 3) q).symm y
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) p.2)
      atTop K := by
  let E := Qa ℝ (Fin 3)
  let : Ql (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Ql (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let c := extChartAt (𝓡 3) q
  let f := fun k => azQ (G.embedding k) q a b
  let g := d5.ahT G.limit.carrier q
    (fun t x v w => (G.limit.flow.metric t).inner x v w) a b
  let W := fun k => Icc (-G.exhaustion.time k) 0
  have hc : Qm c.symm c.target := (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn
  have hmap : Qm (fun p : ℝ × E => c.symm p.2) K :=
    hc.comp continuousOn_snd (fun p hp => (hKc hp).2)
  obtain ⟨j, hj⟩ := edY G (hK.image_of_continuousOn hmap)
  let V := c.target ∩ c.symm ⁻¹' G.exhaustion.space j
  have hV : IsOpen V := hc.isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 3) q) (G.exhaustion.ak0 j)
  have hKV : K ⊆ J ×ˢ V := fun p hp =>
    ⟨(hKc hp).1, (hKc hp).2, hj (mem_image_of_mem _ hp)⟩
  have af3 : K ⊆ {p | p ∈ aXr G.limit q ∧
      c.symm p.2 ∈ G.exhaustion.space j} := fun p hp =>
    ⟨hKc hp, hj (mem_image_of_mem _ hp)⟩
  have kL : Qj
      (fun k => iteratedFDerivWithin ℝ r (f k) (W k ×ˢ c.target))
      (iteratedFDerivWithin ℝ r g (J ×ˢ c.target)) atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro delta hdelta
    obtain ⟨N, _, hN⟩ := G.aWC q j r K hK af3 delta hdelta
    filter_upwards [eventually_ge_atTop N] with k hk p hp
    simpa only [f, g, W, c, aXr, dist_eq_norm, norm_sub_rev]
      using (hN k hk).2 a b p hp
  have nQ : Qj
      (fun k => iteratedFDerivWithin ℝ r (f k) (W k ×ˢ V))
      (iteratedFDerivWithin ℝ r g (J ×ˢ V)) atTop K := by
    apply (kL.congr ?_).congr_right ?_
    · exact Filter.Eventually.of_forall fun k p hp =>
        gxH (f k) r
          (isOpen_extChartAt_target (I := 𝓡 3) q) hV (hKc hp).2 (hKV hp).2
    · intro p hp
      exact gxH g r
        (isOpen_extChartAt_target (I := 𝓡 3) q) hV (hKc hp).2 (hKV hp).2
  have bn8 : ∀ᶠ k in atTop, K ⊆ W k ×ˢ V := by
    obtain ⟨N, _, hN⟩ := G.aWC q j r K hK af3 1 zero_lt_one
    filter_upwards [eventually_ge_atTop N] with k hk p hp
    exact ⟨((hN k hk).1 hp).1, (hKV hp).2⟩
  have hf : ∀ᶠ k in atTop, Qe ℝ ∞ (f k) (W k ×ˢ V) := by
    filter_upwards [eventually_ge_atTop j] with k hk
    apply yRA G k q hV inter_subset_left
    rintro _ ⟨x, hx, rfl⟩
    exact G.exhaustion.avu hk hx.2
  have hcoeff := G.limit.flow.smooth.c0S
    hV ((contMDiffOn_extChartAt_symm q).mono inter_subset_left)
  have hg : Qe ℝ ∞ g (J ×ˢ V) :=
    (hcoeff.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  let fYS : mO := ⟨J, G.limit.flow.interval, G.limit.flow.nontrivial⟩
  exact nQ.yNo
    (Proofs.M11.exE fYS) hV hKV
    (Filter.Eventually.of_forall fun k => uniqueDiffOn_Icc
      (neg_lt_zero.mpr (G.exhaustion.af7 k))) bn8 hf hg
      (by exact_mod_cast le_top)
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
  d5.abd
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem yLr
    (bPi : deh.{0, 0})
    {T τ : ℝ} (hτ : 0 < τ) (hτT : τ < T) (hT1 : T ≤ 1)
    {S : auw 3 (-T / 2) (T / 2)}
    (G : adL S)
    (axR : ∀ k, bY 3 (S.carrier k).carrier (Icc (-T) 0))
    (d7 : ∀ k t, (axR k).metric t =
      (S.flow k).flow.metric (t + T / 2)) :
    let e := fun (q : G.f9.carrier) (k : ℕ) =>
      (fun y => ((G.embedding k).toFun (0, y)).2) ∘
        (extChartAt (𝓡 3) q).symm
    let f := fun (q : G.f9.carrier) (k : ℕ)
        (z : ℝ × EuclideanSpace ℝ (Fin 3)) =>
      ((axR (G.subsequence k)).metric z.1).c7 (e q k) z.2
    (∀ (q : G.f9.carrier)
      (K : Set (EuclideanSpace ℝ (Fin 3))),
      IsCompact K → K ⊆ (extChartAt (𝓡 3) q).target →
      ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
        ∀ t ∈ Icc (-T) 0, ∀ x ∈ K,
          ((axR (G.subsequence k)).connection t).aah j
            (e q k x) ≤ C) →
    ∀ (q : G.f9.carrier) (x₀ : EuclideanSpace ℝ (Fin 3)),
      x₀ ∈ (extChartAt (𝓡 3) q).target →
      ∃ r : ℝ, 0 < r ∧
        Metric.closedBall x₀ r ⊆ (extChartAt (𝓡 3) q).target ∧
        ∃ α : ℝ, 0 < α ∧
          (∀ᶠ k : ℕ in atTop,
            ∀ z ∈ Icc (-τ) 0 ×ˢ Metric.closedBall x₀ r,
            ∀ v : EuclideanSpace ℝ (Fin 3),
              α * ‖v‖ ^ 2 ≤ f q k z v v) ∧
          (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
            ∀ z ∈ Icc (-τ) 0 ×ˢ Metric.closedBall x₀ r,
              ‖iteratedFDerivWithin ℝ m (f q k)
                (Icc (-τ) 0 ×ˢ Metric.closedBall x₀ r) z‖ ≤ C) := by
  classical
  intro e f kq q x₀ hx₀
  have hT : 0 < T := hτ.trans hτT
  have hzero : -T / 2 < 0 ∧ 0 < T / 2 := ⟨by linarith, by linarith⟩
  let c := extChartAt (𝓡 3) q
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_extChartAt_target (I := 𝓡 3) q) x₀ hx₀
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let K := Metric.closedBall x₀ r
  have hK : IsCompact K := isCompact_closedBall x₀ r
  have hKc : K ⊆ c.target :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  obtain ⟨α, β, hα, _hβ, hell, ag1⟩ :=
    yLV hT hT1 G axR d7
      q hK hKc (kq q K hK hKc)
  have cQ : Icc (-τ) (0 : ℝ) ⊆ Icc (-T) 0 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  let ψ (k : ℕ) : G.f9.carrier → (S.carrier (G.subsequence k)).carrier :=
    fun y => ((G.embedding k).toFun (0, y)).2
  let U (k : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
    c.target ∩ c.symm ⁻¹' G.exhaustion k
  have hU (k : ℕ) : IsOpen (U k) :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 3) q) (G.ae9 k)
  have lC {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ c.target) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hmap (k : ℕ) {y : EuclideanSpace ℝ (Fin 3)}
      (hy : c.symm y ∈ G.exhaustion k) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ψ k) (c.symm y) :=
    (G.embedding k).aVQ (G.ae9 k) hzero hy
  have he (k : ℕ) : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (e q k) (U k) := by
    intro y hy
    exact ((hmap k hy.2).comp y (lC hy.1)).contMDiffWithinAt
  have hi (k : ℕ) (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ U k) :
      (mfderiv (𝓡 3) (𝓡 3) (e q k) y).IsInvertible := by
    have hbij := (G.embedding k).dcy
      (G.ae9 k) hzero hy.2
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (ψ k) (c.symm y)
    have hD : D.IsInvertible :=
      ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hbij.1)
        (LinearMap.range_eq_top.mpr hbij.2), rfl⟩
    have hc : (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hy.1
    change (mfderiv (𝓡 3) (𝓡 3) (ψ k ∘ c.symm) y).IsInvertible
    rw [mfderiv_comp y ((hmap k hy.2).mdifferentiableAt (by simp))
      ((lC hy.1).mdifferentiableAt (by simp))]
    exact hD.comp hc
  let V (k : ℕ) := K ∩ U k
  let Ti (k : ℕ) := Ioo (-T) (0 : ℝ) ×ˢ V k
  let Sc (k : ℕ) := Icc (-T) (0 : ℝ) ×ˢ V k
  have hJ : UniqueDiffOn ℝ (Icc (-T) (0 : ℝ)) :=
    uniqueDiffOn_Icc (by linarith)
  have hTi (k : ℕ) : Ti k ⊆ interior (Icc (-T) (0 : ℝ)) ×ˢ U k := by
    intro z hz
    rw [interior_Icc]
    exact ⟨hz.1, hz.2.2⟩
  have hSc (k : ℕ) : Sc k ⊆
      (Icc (-T) (0 : ℝ) ×ˢ U k) ∩ closure (Ti k) := by
    intro z hz
    refine ⟨⟨hz.1, hz.2.2⟩, ?_⟩
    change z ∈ closure (Ioo (-T) (0 : ℝ) ×ˢ V k)
    rw [closure_prod_eq, closure_Ioo (show -T ≠ (0 : ℝ) by linarith)]
    exact ⟨hz.1, subset_closure hz.2⟩
  have hsp : ∀ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
      ∀ z ∈ Ti k, ∀ j ≤ d,
        ‖iteratedFDeriv ℝ j
          (((axR (G.subsequence k)).metric z.1).c7 (e q k))
          z.2‖ ≤ B := by
    intro d
    obtain ⟨B, hB, hb⟩ := ag1 d
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb] with k hk z hz j hj
    exact (hk z.2 hz.2.1 j hj).1 z.1 (Ioo_subset_Icc_self hz.1)
  have yME : ∀ᶠ k : ℕ in atTop, ∀ z ∈ Ti k, ∀ v,
      α * ‖v‖ ^ 2 ≤
        ((axR (G.subsequence k)).metric z.1).c7 (e q k) z.2 v v := by
    filter_upwards [hell] with k hk z hz v
    exact (hk z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2.1 v).1
  have aIE := bPi atTop (fun _ : ℕ => Icc (-T) 0)
    (fun k => axR (G.subsequence k)) U (e q) Ti Sc
    (fun _ => hJ) hU he hi hTi hSc hsp hα yME
  have hcK : ContinuousOn c.symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  obtain ⟨N, hN⟩ := G.aoZ (hK.image_of_continuousOn hcK)
  have hKU (k : ℕ) (hk : N ≤ k) : K ⊆ U k := by
    intro x hx
    exact ⟨hKc hx, G.auQ hk (hN (mem_image_of_mem _ hx))⟩
  let Ω := Icc (-τ) (0 : ℝ) ×ˢ K
  have fIW : UniqueDiffOn ℝ K := uniqueDiffOn_convex (convex_closedBall x₀ r)
    ⟨x₀, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)⟩
  have yMF : UniqueDiffOn ℝ Ω :=
    (uniqueDiffOn_Icc (show -τ < (0 : ℝ) by linarith)).prod fIW
  refine ⟨r, hr, hKc, α, hα, ?_, ?_⟩
  · filter_upwards [hell] with k hk z hz v
    exact (hk z.1 (cQ hz.1) z.2 hz.2 v).1
  · intro m
    obtain ⟨C, hC, hbound⟩ := aIE m
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound, eventually_ge_atTop N] with k hk hkN z hz
    have hΩD : Ω ⊆ Icc (-T) (0 : ℝ) ×ˢ U k :=
      prod_mono cQ (hKU k hkN)
    have yMH := hJ.prod (hU k).uniqueDiffOn
    have hsmooth : ContDiffOn ℝ m (f q k) (Icc (-T) 0 ×ˢ U k) :=
      ((axR (G.subsequence k)).bdY
        (hU k) (he k)).of_le (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)
    rw [iteratedFDerivWithin_subset hΩD yMF yMH hsmooth hz]
    exact hk z ⟨cQ hz.1, hz.2, hKU k hkN hz.2⟩
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem ySK
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (hbound : bDu S) (A : ℝ) (hA : 0 < A) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ x ∈ S.aj2 k A,
      (RiemannianMetric.abj
        (M13.ado ((S.flow k).metric (S.base k).1)
          (S.scale k) (S.aez k))).aah m x ≤ D := by
  let R : ℝ := A + 1
  have hR : 0 < R := by dsimp [R]; linarith
  have hAR : A < R := by dsimp [R]; linarith
  obtain ⟨T, hT, B, _hB, aAA⟩ :=
    mg1 hC H hbound R hR
  let ρ : ℝ := (A + R) / 2
  have hρ : 0 < ρ := div_pos (add_pos hA hR) (by norm_num)
  let r : ℝ := (R - A) / (2 * Real.exp ((3 : ℝ) ^ 3 * max B 1 * T))
  have hr : 0 < r := div_pos (sub_pos.mpr hAR) (by positivity)
  obtain ⟨D, hD, axL⟩ :=
    j0L
      hC.bfE 3 m B T r (T / 2) hT hr (half_pos hT)
  refine ⟨D, hD, ?_⟩
  filter_upwards [aAA 1 (by norm_num), H.bXL ρ hρ] with k he hcompact
  obtain ⟨E⟩ := he
  let C := (S.flow k).slice (S.base k).1
  let g : RiemannianMetric 3 C.carrier := (S.flow k).metric (S.base k).1
  let gbar : RiemannianMetric 3 C.carrier :=
    M13.ado g (S.scale k) (S.aez k)
  let : Nonempty C.carrier := ⟨(S.base k).2⟩
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : C.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qd (𝓡 3) : C.carrier → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace C.carrier := EMetricSpace.ofRiemannianMetric (𝓡 3) C.carrier
  have hopen : IsOpen (S.aj2 k R) := by
    change IsOpen {x : C.carrier |
      edist (S.base k).2 x < ENNReal.ofReal (R / Real.sqrt (S.scale k))}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  let U : TopologicalSpace.Opens C.carrier := ⟨S.aj2 k R, hopen⟩
  let J : mO := {
    domain := Icc (-T) 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨-T, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩,
      by linarith⟩ }
  let e : abI (S.flow k) C (S.base k).1 (S.scale k) J.domain U :=
    E.embedding
  obtain ⟨G, hG⟩ := Cylinder.mfl e (Cylinder.mfm e)
  have h₀ : (0 : ℝ) ∈ J.domain := ⟨by linarith, le_rfl⟩
  have d7 (x : U) (v w : Qd (𝓡 3) x) :
      (G.metric 0).inner x v w = gbar.inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w) := by
    rw [hG 0 h₀ x v w,
      Cylinder.p7I U.isOpen e h₀
        (E.aL2 h₀) x.val x.property]
    rfl
  have kq (s : ℝ) (hs : s ∈ Icc (-T) 0) (x : U) :
      (G.connection s).iQ x ≤ B := by
    rw [(Cylinder.f03 e G hG s hs x).2]
    apply (div_le_iff₀ (S.aez k)).mpr
    exact (le_abs_self _).trans (E.apC s hs x.val x.property)
  have hU : (U : Set C.carrier) = gbar.ball (S.base k).2 R :=
    (c3A S k R).symm
  have ahJ (r' : ℝ) : gbar.ball (S.base k).2 r' = S.aj2 k r' :=
    c3A S k r'
  have bBP : Qh (closure (gbar.ball (S.base k).2 ρ)) := by
    rw [ahJ]
    exact hcompact
  let V : Set U := (Subtype.val : U → C.carrier) ⁻¹' S.aj2 k A
  have d8R (x : U) (hx : x ∈ V) :
      Qh (closure ((G.metric (-T)).ball x r)) := by
    apply mf3 gbar (S.base k).2 U
      hT hA hAR hU G d7 kq bBP x
    rw [ahJ]
    exact hx
  have hderiv := axL U G V d8R kq 0
    (show (0 : ℝ) ∈ Icc (-T + T / 2) 0 from ⟨by linarith, le_rfl⟩)
  have hinv (x : U) :
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x).IsInvertible := by
    have hb := (G.metric 0).aXJ gbar x
      (fun v w => (d7 x v w).symm)
    let : FiniteDimensional ℝ (Qd (𝓡 3) x) := by
      exact inferInstanceAs (FiniteDimensional ℝ (Qa ℝ (Fin 3)))
    let : FiniteDimensional ℝ (Qd (𝓡 3) x.val) := by
      exact inferInstanceAs (FiniteDimensional ℝ (Qa ℝ (Fin 3)))
    let : T2Space (Qd (𝓡 3) x) :=
      inferInstanceAs (T2Space (Qa ℝ (Fin 3)))
    let : T2Space (Qd (𝓡 3) x.val) :=
      inferInstanceAs (T2Space (Qa ℝ (Fin 3)))
    exact ⟨LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x).toLinearMap hb), rfl⟩
  intro x hx
  have hxA : x ∈ gbar.ball (S.base k).2 A := by
    rw [ahJ]
    exact hx
  have hxU : x ∈ U := by
    change x ∈ (U : Set C.carrier)
    rw [hU]
    exact hxA.trans_le (ENNReal.ofReal_le_ofReal hAR.le)
  let y : U := ⟨x, hxU⟩
  have heq := (G.connection 0).ckG
    gbar.abj isOpen_univ contMDiff_subtype_val.contMDiffOn
    (fun z _ => hinv z) (fun z _ v w => d7 z v w) m (mem_univ y)
  exact heq ▸ hderiv y hx
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qn M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
theorem wdc
    (P : aJL.{u})
    (K : oz 3 M) (aLq : ¬ aWx K)
    (S : afq K) (L : awI S) :
    ¬ Qh (Set.univ : Set L.convergence.limit.carrier.carrier) := by
  intro hcompact
  let : CompactSpace L.convergence.limit.carrier.carrier := ⟨hcompact⟩
  apply aLq
  exact wdf P K S L.convergence inferInstance
    (L.jK2 aXQ (-1) (by norm_num))
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
open Poincare.Analysis.Calculus
namespace PoincareMT.bmS
theorem wff
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (B₀ B₁ : abl),
      acF δ 0 B₀ → akJ ε B₁ →
      (∀ z : e8, z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ →
        ∀ j, j ≤ ⌊ε⁻¹⌋₊ → ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh B₁
                (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
              vh B₀
                (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ η) →
      acF ε 0 B₁ := by
  obtain ⟨C, hC, hCb⟩ := gCU
    (J := Icc (-ε⁻¹) ε⁻¹) isCompact_Icc ⌊ε⁻¹⌋₊
  have o8 : 0 < ε ^ 2 - δ ^ 2 := by nlinarith
  let θ := (ε ^ 2 - δ ^ 2) / (2 * δ ^ 2)
  have hθ : 0 < θ := div_pos o8 (by positivity)
  have eqA : θ * (2 * δ ^ 2) = ε ^ 2 - δ ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  let η := Real.sqrt (θ * (ε ^ 2 - δ ^ 2) / (4 * ((1 + θ) * C + 1)))
  have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
  have boi : η ^ 2 = θ * (ε ^ 2 - δ ^ 2) / (4 * ((1 + θ) * C + 1)) :=
    Real.sq_sqrt (by positivity)
  have b8W : (4 * ((1 + θ) * C + 1)) * η ^ 2 = θ * (ε ^ 2 - δ ^ 2) := by
    rw [boi, mul_div_cancel₀ _ (by positivity)]
  refine ⟨η, hη, ?_⟩
  intro B₀ B₁ lZ hsmooth nQ
  have hs₀ : akJ ε B₀ := fun q a b =>
    (lZ.1 q a b).mono (prod_mono subset_rfl (aEd.bC8 hδ hδε.le))
  refine ⟨hsmooth, (3 * ε ^ 2 + δ ^ 2) / 4, by nlinarith, ?_⟩
  intro z hz
  have zL : ah1 0 (cJc 0 B₁ B₀)
      ⌊ε⁻¹⌋₊ z ≤ C * η ^ 2 := by
    apply hCb 0 (by constructor <;> norm_num) _ z ⟨hz.1.le, hz.2.le⟩ η hη.le
    · intro a b
      simp only [dDm]
      have hp : (0, z.2) ∈ (chartAt (Qa ℝ (Fin 2)) z.1).target ×ˢ
          Ioo (-ε⁻¹) ε⁻¹ := by
        rw [bfL]
        exact ⟨mem_univ _, hz⟩
      have hn := ((chartAt (Qa ℝ (Fin 2)) z.1).open_target.prod
        isOpen_Ioo).mem_nhds hp
      exact ((hsmooth z.1 a b).contDiffAt hn).sub ((hs₀ z.1 a b).contDiffAt hn)
    · simpa only [dDm] using nQ z hz
  have abE : ah1 0 B₀ ⌊ε⁻¹⌋₊ z ≤ δ ^ 2 := by
    obtain ⟨_, bound, hb, hbound⟩ := lZ
    exact (aEd.dDj (by norm_num) B₀ z
      (Nat.floor_mono ((inv_le_inv₀ (hδ.trans hδε) hδ).2 hδε.le))).trans
      ((hbound z (aEd.bC8 hδ hδε.le hz)).trans hb.le)
  have aqO := fjZ (by norm_num : (0 : ℝ) < 1)
    B₁ B₀ hsmooth hs₀ ⌊ε⁻¹⌋₊ z hz hθ
  have hbound := aqO.trans (add_le_add
    (mul_le_mul_of_nonneg_left abE (by positivity))
    (mul_le_mul_of_nonneg_left zL (by positivity)))
  apply (mul_le_mul_iff_right₀ hθ).mp
  have jKt : 0 ≤ η ^ 2 := sq_nonneg _
  nlinarith
private theorem peF
    {E : Type*} [Ql E] [NormedSpace ℝ E]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀)) (m : ℕ) (K : Set E) :
    Qj (fun k => iteratedFDeriv ℝ m (fun _ : E => s k))
      (iteratedFDeriv ℝ m (fun _ : E => s₀)) atTop K := by
  cases m with
  | zero =>
    have h := ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.continuous.tendsto s₀).comp hs
    exact h.tendstoUniformlyOn_const K
  | succ m =>
    simp_rw [iteratedFDeriv_succ_const]
    exact tendsto_const_nhds.tendstoUniformlyOn_const K
theorem wfh
    {E F : Type*} [Ql E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Ql F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) {e : ℕ → E → F} {A : E → F}
    (hA : Qe ℝ ∞ A U)
    (loh : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ i in atTop, Qe ℝ ∞ (e i) W)
    (wfj : ∀ m K, Qh K → K ⊆ U → Qj
      (fun i => iteratedFDeriv ℝ m (e i)) (fun _ => 0) atTop K)
    {s : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀)) :
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ i in atTop, Qe ℝ ∞ (fun y => s i • e i y + (s i - s₀) • A y) W) ∧
    ∀ m K, Qh K → K ⊆ U → Qj
      (fun i => iteratedFDeriv ℝ m (fun y => s i • e i y + (s i - s₀) • A y))
      (fun _ => 0) atTop K := by
  obtain ⟨hfl, hfj⟩ := fkf hU
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiffOn_const (c := s₀))
    (contDiffOn_const (c := (0 : F)))
    (fun x _ => ⟨univ, isOpen_univ, mem_univ x,
      Eventually.of_forall fun _ => contDiffOn_const⟩)
    loh (fun m K _ _ => peF hs m K)
    (fun m K hK hKU => (wfj m K hK hKU).congr_right (fun _ _ => by simp))
  have hdelta : Tendsto (fun i => s i - s₀) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using hs.sub_const s₀
  obtain ⟨hgl, hgj⟩ := fkf hU
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiffOn_const (c := (0 : ℝ))) hA
    (fun x _ => ⟨univ, isOpen_univ, mem_univ x,
      Eventually.of_forall fun _ => contDiffOn_const⟩)
    (fun x hx => ⟨U, hU, hx, Eventually.of_forall fun _ => hA⟩)
    (fun m K _ _ => peF hdelta m K)
    (fun m K _ _ => by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε)
  have bmT : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ i in atTop, Qe ℝ ∞ (fun y => s i • e i y) W := by
    intro x hx
    obtain ⟨W, hW, hxW, _, hi⟩ := hfl x hx
    exact ⟨W, hW, hxW, hi⟩
  have bMm : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ i in atTop, Qe ℝ ∞ (fun y => (s i - s₀) • A y) W := by
    intro x hx
    obtain ⟨W, hW, hxW, _, hi⟩ := hgl x hx
    exact ⟨W, hW, hxW, hi⟩
  constructor
  · intro x hx
    obtain ⟨V, hV, hxV, hf⟩ := bmT x hx
    obtain ⟨W, hW, hxW, hg⟩ := bMm x hx
    refine ⟨V ∩ W, hV.inter hW, ⟨hxV, hxW⟩, ?_⟩
    filter_upwards [hf, hg] with i hif hig
    exact (hif.mono inter_subset_left).add (hig.mono inter_subset_right)
  · intro m K hK hKU
    have h := (hfj m K hK hKU).add (hgj m K hK hKU)
    apply (h.congr ?_).congr_right ?_
    · filter_upwards [b6v hK hKU bmT,
        b6v hK hKU bMm] with i hif hig x hx
      exact (iteratedFDeriv_add_apply
        ((hif x hx).of_le (by exact_mod_cast le_top))
        ((hig x hx).of_le (by exact_mod_cast le_top))).symm
    · intro x hx
      simp
end PoincareMT.bmS
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
  (hconv : aqw G e)
  (nT : ∀ j (s t : ℝ) (x : G.limit.carrier.carrier),
    s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion j →
      ((e j).toFun (s, x)).2 = ((e j).toFun (t, x)).2)
include hconv nT
theorem wfk
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    {U : Set E} (hU : IsOpen U) {f : E → G.limit.carrier.carrier}
    (hf : ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ f U)
    {s : ℕ → ℝ} {s₀ : ℝ} (hs : Tendsto s atTop (𝓝 s₀)) :
    let A := fun k y => s k •
      ((S.term (G.subsequence k)).flow.flow.metric 0).aiY
        (fun x => ((e k).toFun (0, f x)).2) y -
      s₀ • (G.limit.flow.flow.metric 0).aiY f y
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (A k) W) ∧
    ∀ m K, IsCompact K → K ⊆ U → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (A k)) (fun _ => 0) atTop K := by
  let B := fun k y => ((S.term (G.subsequence k)).flow.flow.metric 0).aiY
    (fun x => ((e k).toFun (0, f x)).2) y
  let B₀ := (G.limit.flow.flow.metric 0).aiY f
  obtain ⟨hloc, nQ⟩ := hconv.lDn
    nT (J := {0}) isCompact_singleton (by simp) (fun _ => 0) (by simp) d hU hf
  have hB₀ : ContDiffOn ℝ ∞ B₀ U := fun x hx =>
    ((G.limit.flow.flow.metric 0).b4O
      (hf.contMDiffAt (hU.mem_nhds hx))).contDiffWithinAt
  have hc := bmS.wfh hU hB₀ hloc nQ hs
  have heq (k : ℕ) : (fun y => s k • (B k y - B₀ y) + (s k - s₀) • B₀ y) =
      (fun y => s k • B k y - s₀ • B₀ y) := by
    ext y v w
    change s k * (B k y v w - B₀ y v w) + (s k - s₀) * B₀ y v w =
      s k * B k y v w - s₀ * B₀ y v w
    ring
  change (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
    ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (fun y => s k • B k y - s₀ • B₀ y) W) ∧ _
  constructor
  · intro x hx
    obtain ⟨W, hW, hxW, hk⟩ := hc.1 x hx
    refine ⟨W, hW, hxW, hk.mono fun k hks => ?_⟩
    change ContDiffOn ℝ ∞ (fun y => s k • (B k y - B₀ y) + (s k - s₀) • B₀ y) W at hks
    simpa only [heq k] using hks
  · intro m K hK hKU
    exact (hc.2 m K hK hKU).congr (Eventually.of_forall fun k x _ =>
      congrArg (fun f => iteratedFDeriv ℝ m f x) (heq k))
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem weF
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (abE : ∀ x, 0 < (G.limit.flow.flow.connection 0).aF x)
    (hsource : ∀ k x,
      0 < ((S.term (G.subsequence k)).flow.flow.connection 0).aF x)
    {K : Set G.limit.carrier.carrier} (hK : Qh K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ p ∈ K,
      bF4 ((S.term (G.subsequence k)).flow.flow.metric 0)
          ((S.term (G.subsequence k)).flow.flow.connection 0)
          ((S.term (G.subsequence k)).flow.complete 0 le_rfl) (hsource k)
          ((e k).toFun (0, p)).2 ≤
        bF4 (G.limit.flow.flow.metric 0) (G.limit.flow.flow.connection 0)
          (G.limit.flow.complete 0 le_rfl) abE p + δ := by
  let g := G.limit.flow.flow.metric 0
  let D := G.limit.flow.flow.connection 0
  let r := bF4 g D (G.limit.flow.complete 0 le_rfl) abE
  have hr (p : G.limit.carrier.carrier) : 0 < r p :=
    (c10 g D (G.limit.flow.complete 0 le_rfl) abE p).1
  have euJ : Qp r :=
    lFc g D (G.limit.flow.complete 0 le_rfl) abE
  obtain ⟨b, hb⟩ := (hK.image euJ).bddAbove
  let B := max b 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hrB : ∀ p ∈ K, r p ≤ B := fun p hp ↦
    (hb (mem_image_of_mem r hp)).trans (le_max_left _ _)
  let C := 1 + δ / (4 * (B + 1))
  have hC : 1 < C := by
    dsimp [C]
    linarith [div_pos hδ (by positivity : 0 < 4 * (B + 1))]
  have hCpos : 0 < C := zero_lt_one.trans hC
  let η := δ / (4 * C)
  have hη : 0 < η := by dsimp [η]; positivity
  have hCη : C * η = δ / 4 := by dsimp [η]; field_simp
  have hCr : ∀ p ∈ K, C * r p ≤ r p + δ / 4 := by
    intro p hp
    have hmul := mul_le_mul_of_nonneg_left
      (show r p ≤ B + 1 by linarith [hrB p hp])
      (div_nonneg hδ.le (by positivity : 0 ≤ 4 * (B + 1)))
    have hcancel : δ / (4 * (B + 1)) * (B + 1) = δ / 4 := by
      field_simp
    dsimp [C]
    rw [hcancel] at hmul
    nlinarith
  let : MetricSpace G.limit.carrier.carrier := g.toMetricSpace
  let : ProperSpace G.limit.carrier.carrier :=
    g.a0j (G.limit.flow.complete 0 le_rfl)
  obtain ⟨R, _, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 G.limit.base
  let L := Metric.closedBall G.limit.base (R + B + η)
  have hL : Qh L := isCompact_closedBall _ _
  have eSz (p : G.limit.carrier.carrier) (hp : p ∈ K) :
      g.ball p (r p + η) ⊆ L := by
    intro x hx
    have hpR : dist G.limit.base p ≤ R := by
      simpa only [Metric.mem_closedBall, dist_comm] using hKR hp
    have hpx : dist p x < r p + η := by
      simpa only [← g.toMetricSpace_ball, Metric.mem_ball, dist_comm] using hx
    change dist x G.limit.base ≤ R + B + η
    rw [dist_comm]
    linarith [dist_triangle G.limit.base p x, hrB p hp]
  obtain ⟨j, hj⟩ := G.aoZ hL
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  have jg := Metric.tendstoUniformlyOn_iff.mp
    (hconv.weG nT abE hL) δ hδ
  filter_upwards [eventually_ge_atTop j, jg,
    hconv.ino hL hC] with k hk jg d7 p hp
  let E := (e k).baT (mem_Iic.mpr le_rfl) (G.ae9 k)
  let gk := (S.term (G.subsequence k)).flow.flow.metric 0
  let Dk := (S.term (G.subsequence k)).flow.flow.connection 0
  obtain ⟨x, hpx, weH⟩ := weI g D
    (G.limit.flow.complete 0 le_rfl) abE p
  have apn : x ∈ g.ball p (r p + η) := by
    rw [← g.toMetricSpace_ball, Metric.mem_ball, dist_comm,
      RiemannianMetric.toMetricSpace_dist]
    change (g.edist p x).toReal ≤ r p at hpx
    linarith
  have lkO : g.ball p (r p + η) ⊆ E.source :=
    (eSz p hp).trans (hj.trans (hmono hk))
  have hmap := g.evj gk E p hCpos lkO
    (fun z hz ↦ ((e k).eSy (G.ae9 k)
      (mem_Iic.mpr le_rfl) hz).of_le (by simp))
    (fun z hz v ↦ (d7 z (eSz p hp hz) v).1)
  have himage : E x ∈ gk.ball (E p) (C * (r p + η)) :=
    hmap (mem_image_of_mem E apn)
  have azo : (gk.edist (E p) (E x)).toReal < r p + δ := by
    have hdist : (gk.edist (E p) (E x)).toReal < C * (r p + η) :=
      (ENNReal.toReal_lt_toReal (gk.edist_ne_top _ _) ENNReal.ofReal_ne_top).mpr himage |>.trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hCpos.le (add_nonneg (hr p).le hη.le)))
    nlinarith [hCr p hp, hCη]
  have dBE : (Real.sqrt (Dk.aF (E x)))⁻¹ < r p + δ := by
    have hs := jg x (eSz p hp apn)
    change dist (Real.sqrt (D.aF x))⁻¹
      (Real.sqrt (Dk.aF (E x)))⁻¹ < δ at hs
    rw [weH, Real.dist_eq] at hs
    change |r p - (Real.sqrt (Dk.aF (E x)))⁻¹| < δ at hs
    linarith [(abs_lt.mp hs).1]
  exact (weJ gk Dk
    ((S.term (G.subsequence k)).flow.complete 0 le_rfl) (hsource k) (E p) (E x)).trans
      (max_le azo.le dBE.le)
theorem weK
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (abE : ∀ x, 0 < (G.limit.flow.flow.connection 0).aF x)
    (hsource : ∀ k x,
      0 < ((S.term (G.subsequence k)).flow.flow.connection 0).aF x)
    {K : Set G.limit.carrier.carrier} (hK : Qh K)
    {C : ℝ} (hC : 1 < C) :
    ∀ᶠ k in atTop, ∀ p ∈ K,
      bF4 ((S.term (G.subsequence k)).flow.flow.metric 0)
          ((S.term (G.subsequence k)).flow.flow.connection 0)
          ((S.term (G.subsequence k)).flow.complete 0 le_rfl) (hsource k)
          ((e k).toFun (0, p)).2 ≤
        C * bF4 (G.limit.flow.flow.metric 0) (G.limit.flow.flow.connection 0)
          (G.limit.flow.complete 0 le_rfl) abE p := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall (by simp)
  let r := bF4 (G.limit.flow.flow.metric 0) (G.limit.flow.flow.connection 0)
    (G.limit.flow.complete 0 le_rfl) abE
  have hcont : Qp r := lFc _ _ _ _
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hrp : 0 < r p := (c10 _ _ _ _ p).1
  have hδ : 0 < (C - 1) * r p := mul_pos (sub_pos.mpr hC) hrp
  filter_upwards [hconv.weF
    nT abE hsource hK hδ] with k hk q hq
  apply (hk q hq).trans
  have hm := mul_le_mul_of_nonneg_left (hmin hq) (sub_nonneg.mpr hC.le)
  change r q + (C - 1) * r p ≤ C * r q
  linarith
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem pdd
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (A : nJ (G.limit.flow.flow.metric 0)) :
    ∀ᶠ k in atTop,
      m7 ((S.term (G.subsequence k)).flow.flow.metric 0)
          ((fun x ↦ ((e k).toFun (0, x)).2) '' A.carrier) <
        ENNReal.ofReal A.aan *
          ENNReal.ofReal ((aem
            ((S.term (G.subsequence k)).flow.flow.metric 0)
            ((S.term (G.subsequence k)).flow.flow.connection 0)
            ((fun x ↦ ((e k).toFun (0, x)).2) '' A.carrier)) ^ (-3 / 2 : ℝ)) := by
  have jg := (hconv.jKW nT A).rpow_const
    (p := (-3 / 2 : ℝ)) (Or.inl A.c1T.ne')
  have hright := ENNReal.Tendsto.const_mul
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp jg)
    (Or.inr (ENNReal.ofReal_ne_top (r := A.aan)))
  exact (hconv.weY A).eventually_lt hright A.aUB
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance ae5f (C : d5.{0} 3) :
    Qi C.carrier := connectedSpace_iff_univ.mpr C.connected
theorem bdZ.pbR
    {kappa : ℝ} {S : ami kappa}
    {G : aFe S} (yP : bdZ G)
    {δ ε : ℝ} (N : amh G.limit.flow 0 δ)
    (hcenter : N.center = G.limit.base) (hδε : δ < ε) (hε : ε < 1 / 4) :
    ∀ᶠ k in Filter.atTop,
      ∃ Nk : amh (S.term (G.subsequence k)).flow 0 ε,
        Nk.center = (S.term (G.subsequence k)).base ∧
        Nk.duration = 1 ∧ Nk.adU.scale = 1 := by
  obtain ⟨e, he, nT, hconv⟩ := yP.dTg
  have hδ : 0 < δ := by rw [← N.aZU]; exact N.adU.epsilon_pos
  have hεpos : 0 < ε := hδ.trans hδε
  have cQ : N.adU.epsilon < ε := by rw [N.aZU]; exact hδε
  have aC5 : (G.limit.flow.flow.connection 0).aF N.center = 1 := by
    rw [hcenter]
    exact G.limit.bC9
  have lZ : aiP N.adU.epsilon (Ioc (-1 : ℝ) 0)
      (fun u => oP (G.limit.flow.flow.metric u) N.adU.cO) := by
    rw [N.aZU]
    simpa only [aC5, div_one, zero_add, one_mul] using N.aj0
  have hc := hconv.v8P nT
    N.adU.epsilon_pos cQ N.adU.acz lZ
  have agO := N.adU.aay
  rw [N.adU.amF] at agO
  obtain ⟨z, hz, bLH⟩ := agO
  have hq : N.adU.cO (z.1, 0) = G.limit.base := by
    have hz0 : z.2 = 0 := mem_singleton_iff.mp hz.2
    have hz' : z = (z.1, 0) := Prod.ext rfl hz0
    rw [← hz']
    simpa only [N.bhz, hcenter] using bLH
  filter_upwards [hc, G.v82 e N.adU cQ]
    with k pbS hemb
  let f := G.aWz e N.adU ε k
  obtain ⟨hsource, hsmooth, yQ, agO⟩ := hemb
  have fj2 := (S.term (G.subsequence k)).bC9
  have hzero : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  have ink : acF ε 0
      (oP ((S.term (G.subsequence k)).flow.flow.metric 0) f) := by
    obtain ⟨hs, B, hB, hb⟩ := pbS
    exact ⟨hs 0 hzero, B, hB, hb 0 hzero⟩
  let b9 : d9 ((S.term (G.subsequence k)).flow.flow.metric 0) := {
    epsilon := ε
    epsilon_pos := hεpos
    aiJ := by linarith
    scale := 1
    iO := zero_lt_one
    center := (S.term (G.subsequence k)).base
    connection := (S.term (G.subsequence k)).flow.flow.connection 0
    aiy := by rw [fj2]; exact zero_lt_one
    aye := by rw [fj2, Real.one_rpow]
    carrier := f.target
    rO := f.open_target
    coordinate := dS6 f hsource
    cO := f
    cO_eq := fun z => rfl
    acz := hsmooth
    dD := f.symm
    aa3 := fun x hx => eu3 f hsource hx
    dD_left := eR6 f hsource
    dD_right := fjQ f hsource
    afX := yQ
    lK := f '' (univ ×ˢ ({0} : Set ℝ))
    amF := rfl
    aay := ⟨(z.1, 0), ⟨mem_univ _, mem_singleton _⟩,
      G.v83 e (fun k => (he k).2) N.adU ε k z.1 hq⟩
    abQ := agO
    aj0 := ⟨by simpa only [inv_one, one_pow, one_mul] using ink⟩
  }
  refine ⟨{
    agF := le_rfl
    center := (S.term (G.subsequence k)).base
    duration := 1
    cRJ := zero_lt_one
    d92 := by simpa only [one_mul] using fj2
    adU := b9
    bhz := rfl
    aZU := rfl
    bPO := rfl
    aj0 := ?_
  }, rfl, rfl, rfl⟩
  have hmap : b9.cO =
      (fun z => ((e k).toFun (0, N.adU.cO z)).2) := rfl
  simpa only [fj2, div_one, zero_add, one_mul, hmap] using pbS
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.abd
  normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
theorem wjX
    (hC : kD.{u}) {J : Set ℝ} (hJ : IsCompact J) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {a b : ℝ} {S : auw 3 a b}
        (G : adL S), a < 0 ∧ 0 < b →
        G.f9.aio (G.m4.w9 0) →
      ∀ (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
        (C : ℕ → d5.{u} 3) (I : ℕ → Set ℝ)
        (F : ∀ k, bY 3 (C k).carrier (I k))
        (Ψ : ∀ k, (S.carrier k).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (C k).carrier)
        (A radius : ℕ → ℝ),
        Tendsto A atTop atTop → Tendsto radius atTop atTop →
        (∀ k, IsOpen (I k)) →
        (∀ k, Icc (-A k) 0 ⊆ interior (I k)) →
        (∀ k, ∀ t ∈ Icc (-A k) 0, mC ((F k).metric t)) →
        (∀ k, ∀ t ∈ Icc (-A k) 0, ∀ x : (C k).carrier,
          ((F k).connection t).aaO x) →
        (∀ k, ∀ t ∈ Icc (-A k) 0,
          ∀ x ∈ ((F k).metric 0).ball (Ψ k (S.flow k).base) (radius k),
            ((F k).connection t).aF x ≤ 4) →
      ∀ {δ s : ℝ}, 0 < δ → δ ≤ 1 → (1 / 2 : ℝ) ≤ s → s ≤ 1 →
        (∀ k, ∀ (x : (S.carrier k).carrier) (v w : TangentSpace (𝓡 3) x),
          ((S.flow k).w9 0).inner x v w =
            ((F k).metric (-δ)).inner (Ψ k x)
              (mfderiv (𝓡 3) (𝓡 3) (Ψ k) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Ψ k) x w)) →
        (fun z v w => s * oP (G.m4.w9 0) Φ z v w) =
          ada 0 →
        ∀ᶠ i in atTop, ∀ q : aZ, ∀ r ∈ J, ∀ j ≤ d,
          let e : n6 → (C (G.subsequence i)).carrier :=
            fun y => Ψ (G.subsequence i) (((G.embedding i).toFun
              (0, Φ ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm y.1, y.2))).2)
          ‖iteratedFDeriv ℝ j (((F (G.subsequence i)).metric 0).aiY e)
              (0, r) -
            iteratedFDeriv ℝ j (((F (G.subsequence i)).metric (-δ)).aiY e)
              (0, r)‖ ≤ B * δ := by
  classical
  let K : Set n6 := {0} ×ˢ J
  have hK : IsCompact K := isCompact_singleton.prod hJ
  have hKU : K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ×ˢ univ := by
    rintro x ⟨hx, _⟩
    exact ⟨by simpa only [mem_singleton_iff.mp hx] using
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)), mem_univ _⟩
  obtain ⟨Z, hZ, oC⟩ := lF9
    hK hKU (by norm_num : (0 : ℝ) < 1 / 2)
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] n6 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨B, hB, htime⟩ :=
    bY.wj3
      hC (m := 2) (by norm_num) L d Z (a := 1 / 2) (b := 7)
      (by norm_num) (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro a b S G hzero hcomplete Φ C I F Ψ A radius hA aao hopen hI
    fku yZ hscalar δ s hδ aBe hs hsone d7 aeV
  have avE : ∀ᶠ k in atTop, Icc (-δ) 0 ⊆ interior (I k) := by
    filter_upwards [hA.eventually_ge_atTop 1] with k hk
    exact (Icc_subset_Icc (by linarith) le_rfl).trans (hI k)
  have m5 : ∀ᶠ k in atTop, ∀ t ∈ Icc (-δ) 0, ∀ x : (C k).carrier,
      ∀ v : TangentSpace (𝓡 3) x, 0 ≤ ((F k).connection t).e4 x v v := by
    filter_upwards [hA.eventually_ge_atTop 1] with k hk t ht x v
    exact (((F k).connection t).aH9
      (hC.acO 3 (C k).carrier ((F k).metric t) ((F k).connection t))
      x (yZ k t ⟨by linarith [ht.1], ht.2⟩ x) v).1
  have hcompact : IsCompact (Φ '' (univ ×ˢ J)) :=
    (isCompact_univ.prod hJ).image Φ.continuous
  obtain ⟨R, hR, hdist⟩ :=
    G.wj4
      hzero hcomplete hcompact C F Ψ (by linarith : -δ ≤ 0)
      (Eventually.of_forall d7) avE m5
  have yP := htime C I F (fun k => Ψ k (S.flow k).base) A radius hA aao
    hopen hI fku yZ hscalar R hR.le
  have z5 := oC G hzero Φ.contMDiff hzero hs aeV d
  have aBS := G.lGa
    hzero Φ.contMDiff hzero (aSa := 1 / 2) (eax := 1)
    (by norm_num) hs hsone aeV hJ
  filter_upwards [G.ahP.tendsto_atTop.eventually yP,
    z5, aBS, G.pge hzero Φ hK,
    hdist] with i ht hi hell hreg hd q r hr j hj
  obtain ⟨U, hU, b1U, hmap, dDx⟩ := hreg q
  let e₀ : n6 → (S.carrier (G.subsequence i)).carrier :=
    fun y => ((G.embedding i).toFun
      (0, Φ ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm y.1, y.2))).2
  let e := Ψ (G.subsequence i) ∘ e₀
  have hx : (0, r) ∈ U := b1U ⟨rfl, hr⟩
  have hcoeff : ((S.flow (G.subsequence i)).w9 0).aiY e₀ =
      ((F (G.subsequence i)).metric (-δ)).aiY e :=
    RiemannianMetric.kOO _ _ (Ψ (G.subsequence i))
      (d7 (G.subsequence i)) e₀
  have he : ContMDiffOn 𝓘(ℝ, n6) (𝓡 3) ∞ e U := by
    intro x hx
    exact ((Ψ (G.subsequence i)).contMDiff.contMDiffAt.comp x
      (hmap.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt
  have hei : ∀ x ∈ U,
      (mfderiv 𝓘(ℝ, n6) (𝓡 3) e x).IsInvertible := by
    intro x hx
    change (mfderiv 𝓘(ℝ, n6) (𝓡 3)
      (Ψ (G.subsequence i) ∘ e₀) x).IsInvertible
    rw [mfderiv_comp x ((Ψ (G.subsequence i)).mdifferentiable (by simp) (e₀ x))
      ((hmap.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
    exact (show (mfderiv (𝓡 3) (𝓡 3) (Ψ (G.subsequence i)) (e₀ x)).IsInvertible from
      ⟨(Ψ (G.subsequence i)).mfderivToContinuousLinearEquiv (by simp) (e₀ x), rfl⟩).comp
      (dDx x hx)
  have hd' : ((F (G.subsequence i)).metric 0).edist
      (Ψ (G.subsequence i) (S.flow (G.subsequence i)).base) (e (0, r)) ≤
        ENNReal.ofReal R := by
    simpa only [e, e₀, Function.comp_apply,
      Poincare.Geometry.Riemannian.akh.a9O] using
      hd (Φ (q, r)) (mem_image_of_mem Φ ⟨mem_univ _, hr⟩)
  apply ht hδ aBe hU he hei hx hd'
  · intro v
    rw [← hcoeff]
    have hv := hell q r hr v
    norm_num at hv
    exact hv
  · intro l hl
    rw [← hcoeff]
    exact hi l hl q (0, r) ⟨rfl, hr⟩
  · exact hj
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 800000
open Set
open scoped Manifold ContDiff ENNReal Bundle
universe u
namespace PoincareMT
theorem RiemannianMetric.pfw
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (U : Set M) (x y : M) :
    g.edist x y ≤ adk g U x y := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply le_sInf
  rintro L ⟨γ, hγ, h0, h1, _, rfl⟩
  exact Manifold.riemannianEDist_le_pathELength hγ h0 h1 zero_le_one
namespace d9
theorem dnD
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [Qn M] [Qq M] [T3Space M]
    {g : RiemannianMetric 3 M} (N : d9 g) {x y : M}
    (hx : x ∈ N.carrier) (hy : y ∈ N.carrier) :
    g.edist x y ≤ ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) *
      (|(N.dD y).2 - (N.dD x).2| +
        Real.sqrt 2 * (Real.pi + 1))) := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  exact (g.pfw N.carrier x y).trans
    (N.cma hx hy)
theorem whw {L κ : ℝ} (hL : 0 ≤ L) (hκ : κ ∈ Ioc 0 1) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qf (𝓡 3) ∞ M] [Qn M] [Qq M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon ≤ oB → N'.center ∈ N.carrier →
      |(N.dD N'.center).2| ≤ (1 - κ) * N.epsilon⁻¹ →
      univ ×ˢ Icc ((N.dD N'.center).2 - L)
          ((N.dD N'.center).2 + L) ⊆
        N.acG ∩ N.cO ⁻¹' N'.carrier := by
  obtain ⟨εs, hεs, hcap, jg⟩ :=
    oQp.{u} (α := 1 / 2) (by norm_num)
  let D := a7X
  let A := L + Real.sqrt 2 * (Real.pi + 1)
  have hD : 0 < D := dnA
  have hA : 0 < A := by dsimp only [A]; positivity
  have pfy : 0 < 2 * (L + 1) := by positivity
  have hden : 0 < 32 * D * A := by positivity
  refine ⟨min εs (min (κ / (2 * (L + 1))) (1 / (32 * D * A))),
    lt_min hεs (lt_min (div_pos hκ.1 pfy) (div_pos zero_lt_one hden)),
    (min_le_left _ _).trans hcap, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hN' hcenter agG z hz
  let s0 := (N.dD N'.center).2
  change |s0| ≤ (1 - κ) * N.epsilon⁻¹ at agG
  have cQ : N.epsilon ≤ κ / (2 * (L + 1)) :=
    hN.trans ((min_le_right _ _).trans (min_le_left _ _))
  have aby : 2 * (L + 1) ≤ κ * N.epsilon⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ N.epsilon_pos).mpr
    simpa only [mul_comm N.epsilon] using (le_div_iff₀ pfy).mp cQ
  have ju : |z.2 - s0| ≤ L := by
    have hs : z.2 ∈ Icc (s0 - L) (s0 + L) := hz.2
    exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hzN : z ∈ N.acG := by
    refine ⟨mem_univ _, abs_lt.mp ?_⟩
    calc
      |z.2| = |(z.2 - s0) + s0| := by congr 1; ring
      _ ≤ |z.2 - s0| + |s0| := abs_add_le _ _
      _ ≤ L + (1 - κ) * N.epsilon⁻¹ := add_le_add ju agG
      _ < N.epsilon⁻¹ := by nlinarith
  have hy : N.cO z ∈ N.carrier := N.acj hzN
  have hratio := (abs_lt.mp
    (jg N (hN.trans (min_le_left _ _)) N' hcenter)).1
  have bvy : N.scale < 2 * N'.scale := by
    have h := (lt_div_iff₀ N.iO).mp
      (show (1 : ℝ) / 2 < N'.scale / N.scale by linarith)
    linarith
  have aEn : N'.epsilon ≤ 1 / (32 * D * A) :=
    hN'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hinv : 32 * D * A ≤ N'.epsilon⁻¹ := by
    have h := (le_div_iff₀ hden).mp aEn
    have h' : 32 * D * A ≤ 1 / N'.epsilon :=
      (le_div_iff₀ N'.epsilon_pos).mpr (by nlinarith)
    simpa only [one_div] using h'
  have kF : (1 : ℝ) / 2 < Real.sqrt (1 - N'.epsilon) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith [N'.aiJ])
  let R := N'.scale * Real.sqrt (1 - N'.epsilon) * N'.epsilon⁻¹ / (2 * D)
  have hR : 8 * N'.scale * A ≤ R := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hD)).mpr
    calc
      (8 * N'.scale * A) * (2 * D) =
          (N'.scale * (1 / 2)) * (32 * D * A) := by ring
      _ ≤ (N'.scale * (1 / 2)) * N'.epsilon⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (mul_nonneg N'.iO.le (by norm_num))
      _ ≤ N'.scale * Real.sqrt (1 - N'.epsilon) * N'.epsilon⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left kF.le N'.iO.le)
          (inv_nonneg.mpr N'.epsilon_pos.le)
  have yT : Real.sqrt (1 + N.epsilon) ≤ 2 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith [N.aiJ]⟩
  have hdist := N.dnD hcenter hy
  rw [N.aib hzN] at hdist
  have j4 : N.scale * Real.sqrt (1 + N.epsilon) *
      (|z.2 - s0| + Real.sqrt 2 * (Real.pi + 1)) ≤ 2 * N.scale * A := by
    calc
      _ ≤ N.scale * Real.sqrt (1 + N.epsilon) * A :=
        mul_le_mul_of_nonneg_left (add_le_add ju le_rfl)
          (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
      _ ≤ N.scale * 2 * A := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left yT N.iO.le) hA.le
      _ = _ := by ring
  have hc' := (N'.aDr N'.center).mp N'.aay
  refine ⟨hzN, N'.oQq hc'.1 ?_⟩
  rw [hc'.2, abs_zero, sub_zero]
  change g.edist N'.center (N.cO z) < ENNReal.ofReal R
  calc
    _ ≤ ENNReal.ofReal (2 * N.scale * A) :=
      hdist.trans (ENNReal.ofReal_le_ofReal j4)
    _ < ENNReal.ofReal (4 * N'.scale * A) := by
      apply (ENNReal.ofReal_lt_ofReal_iff
        (mul_pos (mul_pos (by norm_num) N'.iO) hA)).mpr
      nlinarith [mul_lt_mul_of_pos_right bvy hA]
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (by
      have hpos : 0 < N'.scale * A := mul_pos N'.iO hA
      linarith)
end d9
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT.aaz
open Classical in
theorem oQo :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon), epsilon ≤ oB →
      (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
      ∀ a b : ℝ, epsilon⁻¹ / 2 < a → a < b → b < epsilon⁻¹ →
        let L := epsilon⁻¹
        let q : ℤ → aZ := fun i =>
          ((C.b9 i).dD (C.b9 i).center).1
        let S : ℤ → ℝ → Set M := fun i t =>
          range (fun v : aZ => (C.b9 i).cO (v, t))
        let A : ℤ → ℝ → Set M := fun i t =>
          connectedComponentIn (S i t)ᶜ
            ((C.b9 i).cO (q i, (t - L) / 2))
        let B : ℤ → ℝ → Set M := fun i t =>
          connectedComponentIn (S i t)ᶜ
            ((C.b9 i).cO (q i, (t + L) / 2))
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        ∃ W : ℤ → Set M,
          (∀ i, i ∉ C.shape.active → W i = ∅) ∧
          (∀ i ∈ C.shape.active,
            W i = ((C.b9 i).carrier ∩
              (if i - 1 ∈ C.shape.active then B (i - 1) a else univ)) ∩
              (if i + 1 ∈ C.shape.active then A i b else univ)) ∧
          (∀ i : ℤ, IsOpen (W i)) ∧
          (∀ i ∈ C.shape.active, (W i).Nonempty) ∧
          (⋃ i : ℤ, W i) = U ∧
          (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
            W i ∩ W (i + 1) = (C.b9 i).region a b) ∧
          (∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, i + 1 < j →
            Disjoint (W i) (W j)) ∧
          LocallyFinite (fun i : {i : ℤ // i ∈ C.shape.active} =>
            {x : U | x.1 ∈ W i.1}) := by
  obtain ⟨oB, he0, cgi, hfinite⟩ := vb4.{u}
  refine ⟨oB, he0, cgi, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C he hsep a b ha hab hb
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let L := epsilon⁻¹
  let K : ℤ → Set M := fun i => connectedComponent (C.b9 i).center
  let q : ℤ → aZ := fun i =>
    ((C.b9 i).dD (C.b9 i).center).1
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun v : aZ => (C.b9 i).cO (v, t))
  let A : ℤ → ℝ → Set M := fun i t => connectedComponentIn (S i t)ᶜ
    ((C.b9 i).cO (q i, (t - L) / 2))
  let B : ℤ → ℝ → Set M := fun i t => connectedComponentIn (S i t)ᶜ
    ((C.b9 i).cO (q i, (t + L) / 2))
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  obtain ⟨i₀, hi₀⟩ := C.aBj
  have aqp : 0 < epsilon := C.aaX i₀ hi₀ ▸ (C.b9 i₀).epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have haL : a ∈ Ioo (L / 2) L := ⟨ha, hab.trans hb⟩
  have hbL : b ∈ Ioo (L / 2) L := ⟨ha.trans hab, hb⟩
  have hret {t : ℝ} (ht : t ∈ Ioo (L / 2) L) : t ∈ Ioo (-L) L :=
    ⟨by linarith [ht.1], ht.2⟩
  have aAb {i j k : ℤ} (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hik : i ≤ k) (hkj : k ≤ j) : k ∈ C.shape.active := by
    cases hs : C.shape <;>
      simp only [hs, ae6.active, mem_Icc, mem_Ici, mem_Iic, mem_univ] at * <;> omega
  obtain ⟨H, _, hH, hK, hnext, ahw, horder⟩ := C.fgI hsep
  change ∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, K i = K j at hK
  change ∀ i ∈ C.shape.active, ∀ t ∈ Ioo (-L) L,
    A i t = K i ∩ (H i) ⁻¹' Iio t ∧ B i t = K i ∩ (H i) ⁻¹' Ioi t ∧
    frontier (A i t) = S i t ∧ frontier (B i t) = S i t ∧
    A i t ∪ S i t ∪ B i t = K i at ahw
  change ∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, i < j →
    ∀ s ∈ Ioo (L / 2) L, ∀ t ∈ Ioo (L / 2) L,
      closure (A i s) ⊆ A j t ∧ closure (B j t) ⊆ B i s at horder
  have hdom (i : ℤ) (hi : i ∈ C.shape.active) {t : ℝ} (ht : t ∈ Ioo (-L) L) :
      t ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ := by
    simpa only [C.aaX i hi] using ht
  have hpoint (i : ℤ) (hi : i ∈ C.shape.active) (v : aZ)
      {t : ℝ} (ht : t ∈ Ioo (-L) L) :
      H i ((C.b9 i).cO (v, t)) = t := by
    rw [(hH i hi).2.1 _ ((C.b9 i).acj ⟨mem_univ _, hdom i hi ht⟩),
      (C.b9 i).aon _ (hdom i hi ht)]
  have hSK (i : ℤ) (hi : i ∈ C.shape.active) {t : ℝ} (ht : t ∈ Ioo (-L) L) :
      S i t ⊆ K i := by
    rintro _ ⟨v, rfl⟩
    exact (C.b9 i).a86
      ((C.b9 i).acj ⟨mem_univ _, hdom i hi ht⟩)
  have oW (i : ℤ) (hi : i ∈ C.shape.active) {t : ℝ} (ht : t ∈ Ioo (-L) L)
      {x : M} (hx : x ∈ K i) : H i x = t ↔ x ∈ S i t := by
    constructor
    · intro heq
      by_cases hc : x ∈ (C.b9 i).carrier
      · have jU := (hH i hi).2.1 x hc
        refine ⟨((C.b9 i).dD x).1, ?_⟩
        rw [heq] at jU
        rw [jU]
        exact (C.b9 i).an7 hc
      · rcases (hH i hi).2.2.1 x ⟨hx, hc⟩ with hn | hp <;> linarith [ht.1, ht.2]
    · rintro ⟨v, rfl⟩
      exact hpoint i hi v ht
  have hclosure (i : ℤ) (hi : i ∈ C.shape.active) (t : ℝ) (ht : t ∈ Ioo (-L) L) :
      closure (A i t) = K i ∩ (H i) ⁻¹' Iic t ∧
      closure (B i t) = K i ∩ (H i) ⁻¹' Ici t := by
    obtain ⟨ha, hb, hfa, hfb, _⟩ := ahw i hi t ht
    constructor
    · rw [closure_eq_self_union_frontier, hfa]
      ext x
      constructor
      · rintro (hx | hx)
        · have hx' := ha ▸ hx
          exact ⟨hx'.1, (show H i x < t from hx'.2).le⟩
        · exact ⟨hSK i hi ht hx, ((oW i hi ht (hSK i hi ht hx)).mpr hx).le⟩
      · rintro ⟨hxK, hxH⟩
        change H i x ≤ t at hxH
        rcases hxH.eq_or_lt with heq | hlt
        · exact Or.inr ((oW i hi ht hxK).mp heq)
        · exact Or.inl (ha.symm ▸ ⟨hxK, hlt⟩)
    · rw [closure_eq_self_union_frontier, hfb]
      ext x
      constructor
      · rintro (hx | hx)
        · have hx' := hb ▸ hx
          exact ⟨hx'.1, (show t < H i x from hx'.2).le⟩
        · exact ⟨hSK i hi ht hx, ((oW i hi ht (hSK i hi ht hx)).mpr hx).ge⟩
      · rintro ⟨hxK, hxH⟩
        change t ≤ H i x at hxH
        rcases hxH.eq_or_lt with heq | hlt
        · exact Or.inr ((oW i hi ht hxK).mp heq.symm)
        · exact Or.inl (hb.symm ▸ ⟨hxK, hlt⟩)
  have hleft {i j : ℤ} (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hij : i < j) {s t : ℝ} (hs : s ∈ Ioo (L / 2) L) (ht : t ∈ Ioo (L / 2) L)
      {x : M} (hxK : x ∈ K i) (hx : H i x ≤ s) : H j x < t := by
    have hc : x ∈ closure (A i s) := (hclosure i hi s (hret hs)).1.symm ▸ ⟨hxK, hx⟩
    exact (show x ∈ K j ∩ (H j) ⁻¹' Iio t from
      (ahw j hj t (hret ht)).1 ▸ (horder i hi j hj hij s hs t ht).1 hc).2
  have hright {i j : ℤ} (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hij : i < j) {s t : ℝ} (hs : s ∈ Ioo (L / 2) L) (ht : t ∈ Ioo (L / 2) L)
      {x : M} (hxK : x ∈ K j) (hx : t ≤ H j x) : s < H i x := by
    have hc : x ∈ closure (B j t) := (hclosure j hj t (hret ht)).2.symm ▸ ⟨hxK, hx⟩
    exact (show x ∈ K i ∩ (H i) ⁻¹' Ioi s from
      (ahw i hi s (hret hs)).2.1 ▸ (horder i hi j hj hij s hs t ht).2 hc).2
  let W : ℤ → Set M := fun i => if i ∈ C.shape.active then
    ((C.b9 i).carrier ∩ (if i - 1 ∈ C.shape.active then B (i - 1) a else univ)) ∩
      (if i + 1 ∈ C.shape.active then A i b else univ) else ∅
  have bzG {i : ℤ} (hi : i ∈ C.shape.active) {x : M} :
      x ∈ W i ↔ x ∈ (C.b9 i).carrier ∧
        (i - 1 ∈ C.shape.active → a < H (i - 1) x) ∧
        (i + 1 ∈ C.shape.active → H i x < b) := by
    rw [show W i = _ from if_pos hi]
    constructor
    · intro hx
      refine ⟨hx.1.1, ?_, ?_⟩
      · intro hp
        have hxB : x ∈ B (i - 1) a := by simpa only [if_pos hp] using hx.1.2
        exact (show x ∈ K (i - 1) ∩ (H (i - 1)) ⁻¹' Ioi a from
          (ahw (i - 1) hp a (hret haL)).2.1 ▸ hxB).2
      · intro hn
        have hxA : x ∈ A i b := by simpa only [if_pos hn] using hx.2
        exact (show x ∈ K i ∩ (H i) ⁻¹' Iio b from
          (ahw i hi b (hret hbL)).1 ▸ hxA).2
    · rintro ⟨hxc, hp, hn⟩
      refine ⟨⟨hxc, ?_⟩, ?_⟩
      · split_ifs with hi₁
        · rw [(ahw (i - 1) hi₁ a (hret haL)).2.1]
          exact ⟨hK i hi (i - 1) hi₁ ▸ (C.b9 i).a86 hxc,
            hp hi₁⟩
        · exact mem_univ _
      · split_ifs with hi₁
        · rw [(ahw i hi b (hret hbL)).1]
          exact ⟨(C.b9 i).a86 hxc, hn hi₁⟩
        · exact mem_univ _
  have fOe {i : ℤ} {x : M} (hx : x ∈ W i) : i ∈ C.shape.active := by
    by_contra hi
    simp only [W, if_neg hi, mem_empty_iff_false] at hx
  have hWsub {i : ℤ} {x : M} (hx : x ∈ W i) : x ∈ (C.b9 i).carrier :=
    ((bzG (fOe hx)).mp hx).1
  have amu (i : ℤ) : IsOpen (W i) := by
    by_cases hi : i ∈ C.shape.active
    · dsimp only [W]
      rw [if_pos hi]
      apply IsOpen.inter
      · apply (C.b9 i).rO.inter
        split_ifs with hp
        · rw [(ahw (i - 1) hp a (hret haL)).2.1]
          exact isOpen_connectedComponent.inter (isOpen_Ioi.preimage (hH (i - 1) hp).1)
        · exact isOpen_univ
      · split_ifs with hn
        · rw [(ahw i hi b (hret hbL)).1]
          exact isOpen_connectedComponent.inter (isOpen_Iio.preimage (hH i hi).1)
        · exact isOpen_univ
    · simpa only [W, if_neg hi] using isOpen_empty
  have ieJ (i : ℤ) (hi : i ∈ C.shape.active) : (W i).Nonempty := by
    let c := (a + b) / 2
    have hc : c ∈ Ioo (-L) L := by constructor <;> dsimp only [c] <;> linarith
    let x := (C.b9 i).cO (q i, c)
    have hxc : x ∈ (C.b9 i).carrier :=
      (C.b9 i).acj ⟨mem_univ _, hdom i hi hc⟩
    have hHx : H i x = c := hpoint i hi _ hc
    refine ⟨x, (bzG hi).mpr ⟨hxc, ?_, ?_⟩⟩
    · intro hp
      apply hright hp hi (by omega) haL haL
        ((C.b9 i).a86 hxc)
      rw [hHx]
      dsimp only [c]
      linarith
    · intro _
      rw [hHx]
      dsimp only [c]
      linarith
  have d70 (i : ℤ) (hi : i ∈ C.shape.active) (hn : i + 1 ∈ C.shape.active) :
      W i ∩ W (i + 1) = (C.b9 i).region a b := by
    ext x
    constructor
    · rintro ⟨hxi, hxn⟩
      obtain ⟨hxc, _, bn4⟩ := (bzG hi).mp hxi
      have a1i := ((bzG hn).mp hxn).2.1 (by simpa only [add_sub_cancel_right] using hi)
      simp only [add_sub_cancel_right] at a1i
      refine ⟨hxc, ?_⟩
      rw [← (hH i hi).2.1 _ hxc]
      exact ⟨a1i, bn4 hn⟩
    · intro hx
      have hxH : a < H i x ∧ H i x < b := by
        rw [(hH i hi).2.1 _ hx.1]
        exact hx.2
      have aUm := (C.aBY i hi hn).1
        (show x ∈ (C.b9 i).region (L / 2) L from
          ⟨hx.1, ha.trans hx.2.1, hx.2.2.trans hb⟩)
      refine ⟨(bzG hi).mpr ⟨hx.1, ?_, fun _ => hxH.2⟩,
        (bzG hn).mpr ⟨aUm, ?_, ?_⟩⟩
      · intro hp
        exact hright hp hi (by omega) haL haL
          ((C.b9 i).a86 hx.1) hxH.1.le
      · intro _
        simpa only [add_sub_cancel_right] using hxH.1
      · intro _
        rw [(hH (i + 1) hn).2.1 _ aUm]
        exact (C.aGi i hi hn ⟨hx.1, aUm⟩).2.2.2.trans hbL.1
  have fOf (i : ℤ) (hi : i ∈ C.shape.active) (j : ℤ) (hj : j ∈ C.shape.active)
      (hij : i + 1 < j) : Disjoint (W i) (W j) := by
    apply disjoint_left.mpr
    intro x hxi hxj
    have hn : i + 1 ∈ C.shape.active := aAb hi hj (by omega) (by omega)
    have hp : j - 1 ∈ C.shape.active := aAb hi hj (by omega) (by omega)
    obtain ⟨lnb, lnc, _⟩ := (bzG hj).mp hxj
    have hxK : x ∈ K (j - 1) :=
      hK j hj (j - 1) hp ▸ (C.b9 j).a86 lnb
    have ePs := hright hi hp (by omega) hbL haL hxK (lnc hp).le
    exact lt_asymm (((bzG hi).mp hxi).2.2 hn) ePs
  have hcover : (⋃ i : ℤ, W i) = U := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i, fOe hxi, hWsub hxi⟩
    · intro x hx
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
      by_cases yI : k + 1 ∈ C.shape.active ∧ b ≤ H k x
      · have hn := yI.1
        have aJB := (C.b9 k).aa3 x hxk
        have aPb := (C.aBY k hk hn).1
          (show x ∈ (C.b9 k).region (L / 2) L from ⟨hxk,
            by rw [← (hH k hk).2.1 _ hxk]; exact hbL.1.trans_le yI.2,
            by simpa only [C.aaX k hk] using aJB.2.2⟩)
        refine mem_iUnion.mpr ⟨k + 1, (bzG hn).mpr ⟨aPb, ?_, ?_⟩⟩
        · intro _
          simpa only [add_sub_cancel_right] using hab.trans_le yI.2
        · intro _
          rw [(hH (k + 1) hn).2.1 _ aPb]
          exact (C.aGi k hk hn ⟨hxk, aPb⟩).2.2.2.trans hbL.1
      · have lnd : k + 1 ∈ C.shape.active → H k x < b := by
          intro hn
          exact lt_of_not_ge (fun h => yI ⟨hn, h⟩)
        let sx := ((C.b9 k).dD x).2
        have hsx : sx ∈ Ioo (-L) L := by
          simpa only [C.aaX k hk] using ((C.b9 k).aa3 x hxk).2
        let P := (C.b9 k).cO '' (univ ×ˢ Icc (min sx b) (max sx b))
        have lnf : univ ×ˢ Icc (min sx b) (max sx b) ⊆ (C.b9 k).acG := by
          rintro z ⟨_, hz⟩
          refine ⟨mem_univ _, hdom k hk ⟨?_, ?_⟩⟩
          · exact (lt_min hsx.1 (hret hbL).1).trans_le hz.1
          · exact hz.2.trans_lt (max_lt hsx.2 hb)
        have gxW : IsCompact P := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
          ((C.b9 k).acz.continuousOn.mono lnf)
        have vb5 : IsConnected P :=
          (isConnected_univ.prod (isConnected_Icc min_le_max)).image _
            ((C.b9 k).acz.continuousOn.mono lnf)
        have aFO : P ⊆ (C.b9 k).carrier := by
          rintro y ⟨z, hz, rfl⟩
          exact (C.b9 k).acj (lnf hz)
        have hxP : x ∈ P :=
          ⟨(C.b9 k).dD x,
            ⟨mem_univ _, min_le_left _ _, le_max_left _ _⟩,
            (C.b9 k).an7 hxk⟩
        let p := (C.b9 k).cO (q k, b)
        have hpP : p ∈ P :=
          ⟨(q k, b), ⟨mem_univ _, min_le_right _ _, le_max_right _ _⟩, rfl⟩
        have hpH : H k p = b := hpoint k hk _ (hret hbL)
        let F : Set ℤ := {i | i ∈ C.shape.active ∧ i < k ∧ H i x ≤ a}
        have gxX : F.Finite := by
          let Z := fun i : {i : ℤ // i ∈ C.shape.active} =>
            (C.b9 i.1).cO '' (univ ×ˢ Icc a a)
          have hloc : LocallyFinite Z := hfinite C he hsep a a ha le_rfl haL.2
          have hfin := hloc.finite_nonempty_inter_compact gxW
          apply (hfin.image (fun i => i.1)).subset
          intro i hi
          refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
          have vb6 : b < H i p := hright hi.1 hk hi.2.1 hbL hbL
            ((C.b9 k).a86 (aFO hpP)) hpH.ge
          obtain ⟨y, hyP, hyH⟩ := vb5.isPreconnected.intermediate_value hxP hpP
            (hH i hi.1).1.continuousOn (show a ∈ Icc (H i x) (H i p) from
              ⟨hi.2.2, (hab.trans vb6).le⟩)
          have hyK : y ∈ K i := hK k hk i hi.1 ▸
            (C.b9 k).a86 (aFO hyP)
          obtain ⟨v, hv⟩ := (oW i hi.1 (hret haL) hyK).mp hyH
          refine ⟨y, ?_, hyP⟩
          exact ⟨(v, a), ⟨mem_univ _, le_rfl, le_rfl⟩, hv⟩
        let Fk : Finset ℤ := gxX.toFinset ∪ {k}
        have oQ1 : k ∈ Fk := Finset.mem_union_right _ (Finset.mem_singleton_self _)
        let j := Fk.min' ⟨k, oQ1⟩
        have vb7 : j ∈ Fk := Finset.min'_mem _ _
        have ieK : j ≤ k := Finset.min'_le _ _ oQ1
        have hmin : ∀ r ∈ Fk, j ≤ r := fun r hr => Finset.min'_le _ _ hr
        have ieL : j ∈ F ∨ j = k := by
          simpa only [Fk, Finset.mem_union, Set.Finite.mem_toFinset,
            Finset.mem_singleton] using vb7
        have hj : j ∈ C.shape.active := ieL.elim (fun h => h.1) (fun h => h ▸ hk)
        have hjH : j < k → H j x ≤ a := by
          intro hjk
          rcases ieL with h | h
          · exact h.2.2
          · omega
        have hrH (r : ℤ) (hjr : j ≤ r) (hrk : r < k) : H r x ≤ a := by
          by_cases heq : j = r
          · subst r
            exact hjH hrk
          · have hr : r ∈ C.shape.active := aAb hj hk hjr hrk.le
            have hxK : x ∈ K j := hK k hk j hj ▸
              (C.b9 k).a86 hxk
            exact (hleft hj hr (by omega) haL haL hxK (hjH (by omega))).le
        have hxj : x ∈ (C.b9 j).carrier := by
          have hdesc : ∀ r (hrk : r ≤ k), j ≤ r → x ∈ (C.b9 r).carrier := by
            refine Int.leInductionDown (m := k)
              (motive := fun r _ => j ≤ r → x ∈ (C.b9 r).carrier)
              (fun _ => hxk) ?_
            intro r hrk ih hjr
            have hrc := ih (by omega)
            have hr : r ∈ C.shape.active := aAb hj hk (by omega) hrk
            have lng : r - 1 ∈ C.shape.active := aAb hj hk hjr (by omega)
            by_contra atQ
            have hex := (hnext (r - 1) lng (by simpa only [sub_add_cancel] using hr)).2 x
              ⟨by simpa only [sub_add_cancel] using hrc, atQ⟩
            have nW := hrH (r - 1) hjr (by omega)
            change H (r - 1) x = L at hex
            linarith [haL.2]
          exact hdesc j ieK le_rfl
        refine mem_iUnion.mpr ⟨j, (bzG hj).mpr ⟨hxj, ?_, ?_⟩⟩
        · intro hp
          by_contra hn
          have hm : j - 1 ∈ F := ⟨hp, by omega, le_of_not_gt hn⟩
          have hmem : j - 1 ∈ Fk := Finset.mem_union_left _ (gxX.mem_toFinset.mpr hm)
          have h := hmin (j - 1) hmem
          omega
        · intro hn
          by_cases heq : j = k
          · rw [heq]
            exact lnd (by simpa only [heq] using hn)
          · exact (hjH (by omega)).trans_lt hab
  have hlocal : LocallyFinite (fun i : {i : ℤ // i ∈ C.shape.active} =>
      {x : U | x.1 ∈ W i.1}) := by
    intro x
    have hxW : (x : M) ∈ ⋃ i : ℤ, W i := hcover.symm ▸ x.property
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxW
    have hk := fOe hxk
    let V : Set U := {y | y.1 ∈ W k}
    have hV : IsOpen V := (amu k).preimage continuous_subtype_val
    refine ⟨V, hV.mem_nhds hxk, ?_⟩
    have cQ : {i : {i : ℤ // i ∈ C.shape.active} |
        ({x : U | x.1 ∈ W i.1} ∩ V).Nonempty} ⊆
        (Subtype.val : {i : ℤ // i ∈ C.shape.active} → ℤ) ⁻¹' Icc (k - 1) (k + 1) := by
      intro i hi
      obtain ⟨y, hyi, hyk⟩ := hi
      change k - 1 ≤ i.1 ∧ i.1 ≤ k + 1
      constructor
      · by_contra hn
        exact (disjoint_left.mp (fOf i.1 i.2 k hk (by omega))) hyi hyk
      · by_contra hn
        exact (disjoint_left.mp (fOf k hk i.1 i.2 (by omega))) hyk hyi
    exact ((Set.finite_Icc (k - 1) (k + 1)).preimage Subtype.val_injective.injOn).subset cQ
  exact ⟨W, fun i hi => if_neg hi, fun i hi => if_pos hi,
    amu, ieJ, hcover, d70, fOf, hlocal⟩
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
def bfO : mO where
  domain := Ioc (-1 : ℝ) 0
  ordConnected := ordConnected_Ioc
  nontrivial := by
    refine ⟨-(1 / 2 : ℝ), ?_, 0, ?_, ?_⟩
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
    · norm_num
def a7Y
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) :
    abI F (F.slice t) t (S.scale⁻¹ ^ 2)
      bfO.domain S.carrier := by
  simpa [bfO] using S.alC
theorem zS.bqX
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) :
    (Proofs.M12.ap5 t (S.scale⁻¹ ^ 2)
      S.alC.iO bfO).domain ⊆ F.interval := by
  intro s hs
  rcases hs with ⟨r, hr, rfl⟩
  simpa only [am6] using S.oSN hr
theorem zS.gys
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon) :
    let U : TopologicalSpace.Opens (F.slice t).carrier :=
      ⟨S.carrier, S.rO⟩
    Nonempty (btv (C := F.slice t) (U := U)
      (J := bfO) (a7Y S)
        (bqX S)) := by
  let U : TopologicalSpace.Opens (F.slice t).carrier :=
    ⟨S.carrier, S.rO⟩
  change Nonempty (btv (C := F.slice t) (U := U)
    (J := bfO) (a7Y S)
      (bqX S))
  exact PoincareMT.nF.gys
    (C := F.slice t) (U := U) (J := bfO)
    (a7Y S) (bqX S)
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem fiC (E : acB G T x) (s : ℝ) :
    IsOpen {Z | (Z, s) ∈ E.domain} := by
  rw [isOpen_iff_mem_nhds]
  intro Z hZ
  obtain ⟨U, hU, hZU, hsub⟩ := E.d8W (Z, s) hZ
  have hcont : Qp (fun W : G.Horizontal x => (W, s)) :=
    continuous_id.prodMk continuous_const
  apply mem_of_superset ((hU.preimage hcont).mem_nhds hZU)
  intro W hW
  exact hsub ⟨hW, (E.cII hZ).1, (E.cII hZ).2⟩
theorem iil (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hs : (Z, s) ∈ E.domain) :
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    ContMDiffAt (𝓘(ℝ, G.Horizontal x)) (gI n) ∞ (fun W => E.gamma W s) Z := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have h : ContMDiffOn (𝓘(ℝ, G.Horizontal x)) (gI n) ∞
      (fun W => E.gamma W s) {W | (W, s) ∈ E.domain} :=
    E.dCi.comp (contMDiff_id.prodMk (contMDiff_const (c := s))).contMDiffOn
      (fun _ hW => hW)
  exact (h Z hs).contMDiffAt ((fiC E s).mem_nhds hs)
theorem vF7
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) :
    ∃ U : Set (G.Horizontal x), IsOpen U ∧ Z ∈ U ∧ U ×ˢ Icc 0 s ⊆ E.domain ∧
      et6 G E.gamma (U ×ˢ Icc 0 s) := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have akt : (Z, s) ∈ aXj G T x := jGa E ▸ hs
  obtain ⟨U, hU, hZU, ajU, _⟩ :=
    gAo jo j5 E.a0H hpos akt
  rw [← jGa E] at ajU
  exact ⟨U, hU, hZU, ajU, E.dCi.mono ajU⟩
theorem vG8
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) :
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    ContMDiffAt (𝓘(ℝ, G.Horizontal x)) (𝓘(ℝ, ℝ)) ∞ (fun W => E.action W s) Z := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have h : ContMDiffOn (𝓘(ℝ, G.Horizontal x)) (𝓘(ℝ, ℝ)) ∞
      (fun W => E.action W s) {W | (W, s) ∈ E.domain} :=
    (ih8 jo j5 E).comp
      (contMDiff_id.prodMk (contMDiff_const (c := s))).contMDiffOn (fun _ hW => ⟨hW, hpos⟩)
  exact (h Z hs).contMDiffAt ((fiC E s).mem_nhds hs)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vF5
    {U : Set (G.Horizontal x)} {C : Set ℝ} (hU : IsOpen U)
    (hC : UniqueDiffOn ℝ C)
    (hsm : et6 G (aNV G T x) (U ×ˢ C))
    (W : G.Horizontal x) :
    let metric := G.e9.q8.toRiemannianMetric
    letI : NormedAddCommGroup (G.Horizontal x) :=
      (metric.toCore x).toNormedAddCommGroupOfTopology
        (metric.continuousAt x) (metric.isVonNBounded x)
    letI : InnerProductSpace ℝ (G.Horizontal x) :=
      .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
    ContMDiffOn ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ)))
      ((gI n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun z : G.Horizontal x × ℝ => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
        (E := G.Horizontal) (aNV G T x z.1 z.2)
          (eQY G T x z.1 z.2 W)) (U ×ˢ C) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  have aks := hsm.vE8 hU hC W (k := ∞) (by simp)
  have r8 : ContMDiff (gI n).tangent
      ((gI n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun v : TangentBundle (gI n) G.Point =>
        Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
          (E := G.Horizontal) v.proj
          (G.e9.aou v.proj v.2)) :=
    G.e9.b5W
  exact r8.comp_contMDiffOn aks
theorem vF6
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) {Z : G.Horizontal x} {s : ℝ}
    (hs : 0 < s) (akt : (Z, s) ∈ aXj G T x) (W : G.Horizontal x) :
    Qg (𝓘(ℝ, ℝ)) ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun r => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) (aNV G T x Z r)
          (eQY G T x Z r W)) (Icc 0 s) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Ql (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  obtain ⟨U, hU, hZU, _, hsm⟩ :=
    gAo jo j5 hbase hs akt
  exact (vF5 hU (uniqueDiffOn_Icc hs) hsm W).comp
    ((contMDiff_const (c := Z)).prodMk contMDiff_id).contMDiffOn (fun _ hr => ⟨hZU, hr⟩)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vxD
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {O : Set G.Point}
    {inv : G.Point → G.Horizontal x × ℝ}
    (hinv : letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
        ⟨G.e9.q8.toRiemannianMetric⟩
      ContMDiffOn (gI n) 𝓘(ℝ, G.Horizontal x × ℝ) ∞ inv O)
    (hmap : ∀ q ∈ O, inv q ∈ E.domain ∧ 0 < (inv q).2) :
    ContMDiffOn (gI n) 𝓘(ℝ) ∞
      (fun q => E.action (inv q).1 (inv q).2) O ∧
    ContMDiffOn (gI n) 𝓘(ℝ) ∞
      (fun q => E.action (inv q).1 (inv q).2 / (2 * (inv q).2)) O := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have hinv' : ContMDiffOn (gI n)
      ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ))) ∞ inv O := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hinv
  have ha := (ih8 jo j5 E).comp hinv' hmap
  have ht := (ContinuousLinearMap.snd ℝ (G.Horizontal x) ℝ).contMDiff.comp_contMDiffOn hinv
  exact ⟨ha, ha.div₀ ((contMDiffOn_const (c := (2 : ℝ))).mul ht)
    (fun q hq => mul_ne_zero (by norm_num) (hmap q hq).2.ne')⟩
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace PoincareMT.RiemannianMetric
theorem wuG
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [PreconnectedSpace M]
    [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : ℕ → RiemannianMetric n M)
    (h : RiemannianMetric n (Qa ℝ (Fin n))) (q : ℕ → M)
    (Φ : ℕ → Qs (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {S : ℝ} (hS : 0 < S)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (htarget : ∀ k, (Φ k).target = (g k).ball (q k) S)
    (ads : ∀ k x, x ∈ Metric.ball 0 S →
      (g k).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    {V : Set (Qa ℝ (Fin n))} (hV : IsOpen V) (hzero : 0 ∈ V)
    (hconv : ∀ K : Set (Qa ℝ (Fin n)), Qh K → K ⊆ V →
      Qj (fun k => (g k).c7 (Φ k))
        h.jd atTop K) :
    ∃ r : ℝ, 0 < r ∧ 2 * r < S ∧ Metric.closedBall 0 (2 * r) ⊆ V ∧
      Qj
        (fun k (z : Qa ℝ (Fin n) × Qa ℝ (Fin n)) =>
          ((g k).edist (Φ k z.1) (Φ k z.2)).toReal)
        (fun z => (h.edist z.1 z.2).toReal) atTop
        (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r) := by
  obtain ⟨W, hWo, aTp, hWV, _, hdist⟩ :=
    lHN g h q Φ hS
      hsource htarget ads hV hzero hconv
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds aTp)
  let r : ℝ := min (δ / 4) (S / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have wuH : 2 * r < δ := by
    have := min_le_left (δ / 4) (S / 4)
    dsimp [r]
    linarith
  have gDX : 2 * r < S := by
    have := min_le_right (δ / 4) (S / 4)
    dsimp [r]
    linarith
  have evK : Metric.closedBall (0 : Qa ℝ (Fin n)) (2 * r) ⊆ W :=
    (Metric.closedBall_subset_ball wuH).trans hδW
  have hrW : Metric.closedBall (0 : Qa ℝ (Fin n)) r ⊆ W :=
    (Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r)).trans evK
  exact ⟨r, hr, gDX, evK.trans hWV, hdist.mono (Set.prod_mono hrW hrW)⟩
end PoincareMT.RiemannianMetric
universe u
namespace PoincareMT.bY
theorem wuI
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
    (hzero : ∀ C : ℝ, 0 < C → ∃ L : ℝ, ∀ x : M,
      L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C)
    (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k) (hQzero : Tendsto Q atTop (𝓝 0))
    (q : ℕ → M)
    (hcenter : Tendsto (fun k => Real.sqrt (Q k) * ((F.metric t₀).edist p (q k)).toReal)
      atTop (𝓝 1)) :
    ∃ S : ℝ, 0 < S ∧ S < 1 / 8 ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ L₀ : ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
      let G := fun k => F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀
      (∀ k, 3 / 4 ≤ (((G k).metric 0).edist p (q (σ k))).toReal) ∧
      Tendsto (fun k => (((G k).metric 0).edist p (q (σ k))).toReal) atTop (𝓝 1) ∧
      (∀ k s, s ≤ 0 → ∀ x ∈ ((G k).metric 0).ball (q (σ k)) (2 * S),
        ((G k).connection s).iQ x ≤ 5) ∧
      (∀ k, (Φ k).source = Metric.ball 0 S ∧
        (Φ k).target = ((G k).metric 0).ball (q (σ k)) S ∧ Φ k 0 = q (σ k) ∧
        (∀ v w, ((G k).metric 0).c7
          (extChartAt (𝓡 n) (q (σ k))).symm (extChartAt (𝓡 n) (q (σ k)) (q (σ k)))
            (L₀ k v) (L₀ k w) = inner ℝ v w) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) (q (σ k)) (Φ k w))
          (L₀ k).toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 S, ((G k).metric 0).og
          (fun t => Φ k (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 S}) ∧
        ∀ w ∈ Metric.ball 0 S,
          ((G k).metric 0).edist (q (σ k)) (Φ k w) = ENNReal.ofReal ‖w‖) ∧
      ∃ (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
        (D : aO g) (r : ℝ), 0 < r ∧ 2 * r < S ∧
        (∀ v w, g.inner 0 v w = inner ℝ v w) ∧
        (∀ m E, IsCompact E → E ⊆ Metric.closedBall 0 (2 * r) → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m (((G k).metric 0).c7 (Φ k)))
          (iteratedFDeriv ℝ m g.jd) atTop E) ∧
        TendstoUniformlyOn
          (fun k (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
            (((G k).metric 0).edist (Φ k z.1) (Φ k z.2)).toReal)
          (fun z => (g.edist z.1 z.2).toReal) atTop
          (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r) ∧
        ∃ C : ℝ≥0, ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
          LipschitzOnWith C f (Metric.closedBall 0 (2 * r)) ∧
          TendstoUniformlyOn
            (fun k x => (((G k).metric 0).edist p (Φ k x)).toReal ^ 2 / 2)
            f atTop (Metric.closedBall 0 (2 * r)) ∧ f 0 = 1 / 2 ∧
          ∀ x ∈ Metric.closedBall 0 (2 * r),
            0 < f x ∧ ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x ∧
              D.iQ x = 0 ∧
              (∀ v w : EuclideanSpace ℝ (Fin n), D.k8 f x v w = g.inner x v w) ∧
              g.inner x (D.gradient f x) (D.gradient f x) = 2 * f x := by
  obtain ⟨S, hS, hSr, σ, hσ, L₀, Φ, aby, kq, abp, g, D, V,
    hVo, aNU, _, hnorm, qO, hflat⟩ :=
    F.wuD hC hcomplete yZ hK hbound
      hκ ark hn t₀ ht₀ p hzero Q hQ hQzero q hcenter
  let G := fun k => F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀
  have jMw : Tendsto (fun k => (((G k).metric 0).edist p (q (σ k))).toReal)
      atTop (𝓝 1) := by
    simpa only [G, evB, Function.comp_def] using
      hcenter.comp hσ.tendsto_atTop
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds aNU)
  let R : ℝ := min (δ / 2) (S / 2)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hRS : R < S := (min_le_right _ _).trans_lt (by linarith)
  have hRV : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ⊆ V :=
    (Metric.closedBall_subset_ball
      ((min_le_left _ _).trans_lt (by linarith : δ / 2 < δ))).trans hδV
  have hcoeff : ∀ E : Set (EuclideanSpace ℝ (Fin n)), IsCompact E → E ⊆ V →
      TendstoUniformlyOn (fun k => ((G k).metric 0).c7 (Φ k))
        g.jd atTop E := by
    intro E hE hEV
    have hh := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → EuclideanSpace ℝ (Fin n))).comp_tendstoUniformlyOn (qO 0 E hE hEV)
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using hh
  obtain ⟨τ, hτ, C, f, zO, aoS, hfzero, _, _⟩ :=
    RiemannianMetric.pjn
      (fun k => (G k).metric 0) p (fun k => q (σ k)) Φ hR hRS.le
      (fun k => (abp k).1) (fun k => (abp k).2.2.1)
      (fun k => (abp k).2.2.2.2.2.2) jMw g.jd
      (fun x _ => (g.afL x).continuousAt.continuousWithinAt)
      (hcoeff _ (isCompact_closedBall _ _) hRV)
  have hf0 : f 0 = 1 / 2 := by simpa only [one_pow] using hfzero
  let ι : ℕ → ℕ := fun k => σ (τ k)
  have hι : StrictMono ι := hσ.comp hτ
  have pkH : ∀ E : Set (EuclideanSpace ℝ (Fin n)), IsCompact E → E ⊆ V →
      TendstoUniformlyOn (fun k => ((G (τ k)).metric 0).c7 (Φ (τ k)))
        g.jd atTop E := by
    intro E hE hEV A hA
    exact hτ.tendsto_atTop.eventually (hcoeff E hE hEV A hA)
  have hsec : (F.connection t₀).ahW := by
    intro x v w
    exact (F.connection t₀).aLF
      x (yZ t₀ ht₀ x) v w
  have jMx : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2) ⊆ V :=
    (fun x hx => hRV (Metric.ball_subset_closedBall
      ((Metric.ball_subset_ball (by linarith : R / 2 ≤ R)) hx)))
  obtain ⟨W, hWo, aTp, d8A, oq⟩ :=
    (F.metric t₀).wuJ
      (F.connection t₀) (hcomplete t₀ ht₀) hsec p g D
      (fun k => q (ι k)) (fun k => Q (ι k)) (fun k => hQ (ι k))
      (hQzero.comp hι.tendsto_atTop) (fun k => Φ (τ k)) hS
      (fun k => (abp (τ k)).1)
      (fun k => by simpa only [cm0, zero_div, add_zero]
        using (abp (τ k)).2.1)
      (fun k => by simpa only [cm0, zero_div, add_zero]
        using (abp (τ k)).2.2.2.2.2.2)
      Metric.isOpen_ball (Metric.mem_ball_self (by positivity : 0 < R / 2))
      (fun E hE hEW => by
        simpa only [G, cm0, zero_div, add_zero] using
          pkH E hE (hEW.trans jMx))
      f (by rw [hf0]; norm_num)
      (Subset.rfl : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 2) ⊆ Metric.ball 0 (R / 2))
      zO (by simpa only [G, cm0, zero_div, add_zero] using
        aoS.mono Metric.ball_subset_closedBall)
  have hWV : W ⊆ V := d8A.trans jMx
  obtain ⟨r, hr, gDX, evK, hdist⟩ :=
    RiemannianMetric.wuG
      (fun k => (G (τ k)).metric 0) g (fun k => q (ι k)) (fun k => Φ (τ k)) hS
      (fun k => (abp (τ k)).1) (fun k => (abp (τ k)).2.1)
      (fun k => (abp (τ k)).2.2.2.2.2.2)
      hWo aTp (fun E hE hEW => pkH E hE (hEW.trans hWV))
  have pkI : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r) ⊆
      Metric.closedBall 0 (R / 2) := evK.trans (d8A.trans Metric.ball_subset_closedBall)
  refine ⟨S, hS, hSr, ι, hι, (fun k => L₀ (τ k)), (fun k => Φ (τ k)),
    (fun k => aby (τ k)), jMw.comp hτ.tendsto_atTop,
    (fun k => kq (τ k)), (fun k => abp (τ k)),
    g, D, r, hr, gDX, hnorm, ?_, hdist, C, f, zO.mono pkI,
    aoS.mono pkI, hf0, ?_⟩
  · intro m E hE hEr A hA
    exact hτ.tendsto_atTop.eventually
      (qO m E hE (hEr.trans (evK.trans hWV)) A hA)
  · intro x hx
    exact ⟨(oq x (evK hx)).1, (oq x (evK hx)).2.1,
      hflat x (hWV (evK hx)), (oq x (evK hx)).2.2.1,
      (oq x (evK hx)).2.2.2⟩
end PoincareMT.bY
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [SecondCountableTopology M] [Qi M] [NoncompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qn M] [Qq M]
theorem wpN
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M) (q : ℕ → M)
    (hQ : ∀ i, 0 < (F.connection t₀).aF (q i))
    (hd : Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal) atTop atTop)
    {A C L : ℝ} (hA : 0 < A) (bdI : 0 ≤ C)
    (hratio : Tendsto (fun i => (F.connection t₀).aF (q i) *
      ((F.metric t₀).edist p (q i)).toReal ^ 2) atTop (𝓝 A))
    (avF : ∀ x, L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C) :
    False := by
  apply F.wpO
    hC hcomplete yZ hK hbound hκ ark hn t₀ ht₀ p q hQ hd
    hA bdI hratio avF
  intro a b ha hb α β hα0 hβ0 hα hβ
  exact (F.metric t₀).evA
    (F.connection t₀) (hcomplete t₀ ht₀)
    (fun x v w => (F.connection t₀).aLF
      x (yZ t₀ ht₀ x) v w) ha hb hα0 hβ0 hα hβ
theorem wpP
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (aBm : ∃ x : M, 0 < (F.connection 0).aF x)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
    (hfinite : ¬ ∀ L A : ℝ, ∃ x : M,
      L < ((F.metric t₀).edist p x).toReal ∧
      A < (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2) :
    ∀ C : ℝ, 0 < C → ∃ L : ℝ, 0 < L ∧ ∀ x : M,
      L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C := by
  obtain ⟨A, hA, q, hQ, hd, hratio, htail⟩ :=
    F.wpM hC hcomplete yZ
      hK hbound aBm t₀ ht₀ p hfinite
  rcases hA.eq_or_lt with hzero | mo
  · intro C hCpos
    exact htail C (by linarith)
  · obtain ⟨L, _hL, avF⟩ := htail (A + 1) (by linarith)
    exact (F.wpN hC hcomplete yZ hK hbound
      hκ ark hn t₀ ht₀ p q hQ hd mo (by linarith : 0 ≤ A + 1)
      hratio avF).elim
end PoincareMT.bY
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qi M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
omit [T3Space M] [Qi M] in
private theorem wxP
    {g : RiemannianMetric n M} {γ : ℝ → M} {I : Set ℝ}
    (hγ : g.og γ I) (h0 : (0 : ℝ) ∈ I)
    {p : M} (hp : γ 0 = p) {v : Qa ℝ (Fin n)}
    (hd : HasDerivAt (fun t => extChartAt (𝓡 n) p (γ t)) v 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1 = v := by
  have hc : MDifferentiableAt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ 0) := by
    rw [hp]
    exact mdifferentiableAt_extChartAt (mem_chart_source _ p)
  have hchain := mfderiv_comp 0 hc ((hγ.contMDiffAt h0).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hchain
  have hv := congrArg (fun L => L (1 : ℝ)) hchain
  change (fderiv ℝ (fun t => extChartAt (𝓡 n) p (γ t)) 0) 1 =
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) at hv
  rw [fderiv_eq_smul_deriv, one_smul, hd.deriv] at hv
  have hid : ∀ w : Qd (𝓡 n) (γ 0),
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ 0) w = w := by
    rw [hp]
    intro w
    rw [mfderiv_extChartAt_self]
    rfl
  exact (hv.trans (hid _)).symm
private theorem plD
    (g : RiemannianMetric n M) {p q : M} {ε : ℝ} {γ : ℝ → M}
    (hε : 0 < ε) (hγ : g.og γ (Ioo (-ε) (1 + ε)))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = q)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p q)
    {v : TangentSpace (𝓡 n) p}
    (hd : HasDerivAt (fun t => extChartAt (𝓡 n) p (γ t))
      ((g.edist p q).toReal • v) 0)
    (ha : 0 < (g.edist p q).toReal) :
    let a := (g.edist p q).toReal
    let η := fun t => γ (a⁻¹ * t)
    g.og η (Icc 0 a) ∧ η 0 = p ∧ η a = q ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η 0 1 = v ∧
      (∀ t ∈ Icc 0 a, g.cV (η t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η t 1) = 1) ∧
      ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a,
        g.edist (η s) (η t) = ENNReal.ofReal |s - t| := by
  let a := (g.edist p q).toReal
  let η := fun t => γ (a⁻¹ * t)
  have ha' : 0 < a := ha
  have u7 {t : ℝ} (ht : t ∈ Icc 0 a) : a⁻¹ * t ∈ Icc (0 : ℝ) 1 := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact ⟨div_nonneg ht.1 ha.le, (div_le_one ha).mpr ht.2⟩
  have ow : g.og η (Icc 0 a) := by
    intro t ht
    apply hγ.comp_mul a⁻¹ t
    have ht' := u7 ht
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hzero : η 0 = p := by simpa only [η, mul_zero] using hγ0
  have j6 : η a = q := by simpa only [η, inv_mul_cancel₀ ha'.ne'] using hγ1
  have hderiv : HasDerivAt (fun t => extChartAt (𝓡 n) p (η t)) v 0 := by
    have hd0 : HasDerivAt (fun t => extChartAt (𝓡 n) p (γ t)) (a • v) (a⁻¹ * 0) := by
      simpa only [mul_zero] using hd
    have h := hd0.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul a⁻¹)
    simpa only [Function.comp_def, mul_one, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul]
      using h
  have abx := wxP ow ⟨le_rfl, ha.le⟩ hzero hderiv
  have hnorm : g.cV p v = 1 := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    have h := congrArg ENNReal.toReal
      (hγ.bxn hε hγ0 hd hmin)
    change (ENNReal.ofReal ‖a • v‖).toReal = a at h
    rw [ENNReal.toReal_ofReal (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_of_pos ha'] at h
    exact (mul_left_cancel₀ ha'.ne' (h.trans (mul_one a).symm))
  refine ⟨ow, hzero, j6, abx, ?_, ?_⟩
  · intro t ht
    rw [Poincare.aCt.enu g ow ht
      ⟨le_rfl, ha.le⟩, abx]
    dsimp only [η]
    rw [mul_zero, hγ0]
    exact hnorm
  · intro s hs t ht
    change g.edist (γ (a⁻¹ * s)) (γ (a⁻¹ * t)) = _
    rw [hmin _ (u7 hs) _ (u7 ht),
      ← ENNReal.ofReal_toReal (g.edist_ne_top p q),
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    rw [show a⁻¹ * s - a⁻¹ * t = a⁻¹ * (s - t) by ring,
      abs_mul, abs_of_pos (inv_pos.mpr ha)]
    change a⁻¹ * |s - t| * a = |s - t|
    rw [mul_right_comm, inv_mul_cancel₀ ha'.ne', one_mul]
theorem wxQ
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    (p x y : M) (ε₁ ε₂ : ℝ) (γ₁ γ₂ : ℝ → M)
    (v w : Qd (𝓡 n) p) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hγ₁ : g.og γ₁ (Ioo (-ε₁) (1 + ε₁)))
    (hγ₂ : g.og γ₂ (Ioo (-ε₂) (1 + ε₂)))
    (hγ₁0 : γ₁ 0 = p) (hγ₁1 : γ₁ 1 = x) (wxR : γ₂ 0 = p) (hγ₂1 : γ₂ 1 = y)
    (g9I : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      g.edist (γ₁ a) (γ₁ b) = ENNReal.ofReal |a - b| * g.edist p x)
    (g9J : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      g.edist (γ₂ a) (γ₂ b) = ENNReal.ofReal |a - b| * g.edist p y)
    (hd₁ : HasDerivAt (fun t => extChartAt (𝓡 n) p (γ₁ t)) ((g.edist p x).toReal • v) 0)
    (hd₂ : HasDerivAt (fun t => extChartAt (𝓡 n) p (γ₂ t)) ((g.edist p y).toReal • w) 0) :
    (g.edist x y).toReal ^ 2 ≤ (g.edist p x).toReal ^ 2 + (g.edist p y).toReal ^ 2 -
      2 * (g.edist p x).toReal * (g.edist p y).toReal * g.inner p v w := by
  have hcomm (x y : M) : (g.edist x y).toReal = (g.edist y x).toReal := by
    let := g.toMetricSpace
    exact dist_comm x y
  by_cases hxp : x = p
  · rw [hxp]
    simp [RiemannianMetric.edist, Manifold.riemannianEDist_self]
  by_cases hyp : y = p
  · rw [hyp, hcomm x p]
    simp [RiemannianMetric.edist, Manifold.riemannianEDist_self]
  have ha : 0 < (g.edist p x).toReal := by
    let := g.toMetricSpace
    exact dist_pos.mpr (Ne.symm hxp)
  have hb : 0 < (g.edist p y).toReal := by
    let := g.toMetricSpace
    exact dist_pos.mpr (Ne.symm hyp)
  obtain ⟨hη₁, dyW, wxS, hv, _, wxT⟩ :=
    plD g hε₁ hγ₁ hγ₁0 hγ₁1 g9I hd₁ ha
  obtain ⟨hη₂, wxU, wxV, hw, wxW, wxX⟩ :=
    plD g hε₂ hγ₂ wxR hγ₂1 g9J hd₂ hb
  simpa only [wxS, wxV, hv, hw] using
    g.n99 D hcomplete hsec ha hb hη₁ hη₂ dyW wxU wxW wxT wxX
set_option maxHeartbeats 800000 in
theorem jMN
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    (p : M) (q : ℕ → M) (r Q : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hQ : ∀ i, 0 < Q i)
    (dTF : Tendsto (fun i => (g.edist p (q i)).toReal) atTop atTop)
    (dDU : Tendsto (fun i => (g.edist p (q i)).toReal * Real.sqrt (Q i)) atTop atTop)
    (dpw : Tendsto (fun i => r i * Real.sqrt (Q i)) atTop atTop)
    (cQ : Tendsto (fun i => r i / (g.edist p (q i)).toReal) atTop (𝓝 0))
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      let G := fun i => ac3 g (Q (σ i)) (hQ (σ i))
      ∃ s : ℕ → ℝ, ∃ minus plus : ℕ → ℝ → M,
        (∀ i, 0 < s i ∧ K * s i ≤ r (σ i) * Real.sqrt (Q (σ i))) ∧
        Tendsto (fun i => s i / (r (σ i) * Real.sqrt (Q (σ i)))) atTop (𝓝 0) ∧
        Tendsto (fun i => s i / 2) atTop atTop ∧
        (∀ i, minus i 0 = q (σ i) ∧ plus i 0 = q (σ i) ∧
          minus i (s i / 2) ∈ (G i).ball (q (σ i)) (s i) ∧
          plus i (s i / 2) ∈ (G i).ball (q (σ i)) (s i)) ∧
        (∀ i, ∀ a ∈ Icc (0 : ℝ) (s i / 2), ∀ b ∈ Icc (0 : ℝ) (s i / 2),
          ((G i).edist (minus i a) (minus i b)).toReal = |a - b|) ∧
        (∀ i, ∀ a ∈ Icc (0 : ℝ) (s i / 2), ∀ b ∈ Icc (0 : ℝ) (s i / 2),
          ((G i).edist (plus i a) (plus i b)).toReal = |a - b|) ∧
        Tendsto (fun i =>
          ((s i / 2) ^ 2 + (s i / 2) ^ 2 -
            ((G i).edist (minus i (s i / 2)) (plus i (s i / 2))).toReal ^ 2) /
              (2 * (s i / 2) * (s i / 2))) atTop (𝓝 (-1)) := by
  have hcomp : ∀ i j (minus plus : ℝ → M) (A B : ℝ), 0 < A → 0 < B →
      minus 0 = q i → minus A = p → plus 0 = q i → plus B = q j →
      (∀ s ∈ Icc (0 : ℝ) A, ∀ t ∈ Icc (0 : ℝ) A,
        ((ac3 g (Q i) (hQ i)).edist (minus s) (minus t)).toReal = |s - t|) →
      (∀ s ∈ Icc (0 : ℝ) B, ∀ t ∈ Icc (0 : ℝ) B,
        ((ac3 g (Q i) (hQ i)).edist (plus s) (plus t)).toReal = |s - t|) →
      ∀ s ∈ Icc (0 : ℝ) A, ∀ t ∈ Icc (0 : ℝ) B,
        s ^ 2 + t ^ 2 - 2 * s * t *
          ((A ^ 2 + B ^ 2 - ((ac3 g (Q i) (hQ i)).edist p (q j)).toReal ^ 2) /
            (2 * A * B)) ≤
          ((ac3 g (Q i) (hQ i)).edist (minus s) (plus t)).toReal ^ 2 := by
    intro i j minus plus A B hA hB hm0 hmA hp0 hpB hm hp
    let gi := ac3 g (Q i) (hQ i)
    let Di := asA g D (Q i) (hQ i)
    have wxY : Di.ahW := by
      intro x v w
      rw [c7x]
      exact mul_nonneg (hQ i).le (hsec x v w)
    have hm' : ∀ s ∈ Icc (0 : ℝ) A, ∀ t ∈ Icc (0 : ℝ) A,
        gi.edist (minus s) (minus t) = ENNReal.ofReal |s - t| := by
      intro s hs t ht
      rw [← ENNReal.ofReal_toReal (gi.edist_ne_top _ _), hm s hs t ht]
    have hp' : ∀ s ∈ Icc (0 : ℝ) B, ∀ t ∈ Icc (0 : ℝ) B,
        gi.edist (plus s) (plus t) = ENNReal.ofReal |s - t| := by
      intro s hs t ht
      rw [← ENNReal.ofReal_toReal (gi.edist_ne_top _ _), hp s hs t ht]
    simpa only [hmA, hpB] using gi.evA
      Di (cj3 g (Q i) (hQ i) hcomplete) wxY
      hA hB hm0 hp0 hm' hp'
  obtain ⟨σ, hσ, _, ε, γ, v, dpu, _, _, _, k, _, _,
      s, minus, plus, hs, aEn, hstop, hbase, aec, aeB, hangle⟩ :=
    g.wxr hcomplete
      p q r Q hr hQ dTF dDU dpw cQ hK
      (g.wxQ D hcomplete hsec p) hcomp
  exact ⟨σ, hσ, s, minus, plus, hs, aEn, hstop, hbase, aec, aeB, hangle⟩
end PoincareMT.RiemannianMetric
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] aK7 aK8 aK9
set_option maxHeartbeats 1000000 in
theorem wxd
    {m : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]
    (hC : ai0.{u}) (hm : 0 < m)
    (F : bY (m + 1) M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (t₀ : ℝ) (ht₀ : t₀ < 0) (p : M) (q : ℕ → M) (r Q : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hQ : ∀ i, 0 < Q i)
    (hscalar : ∀ i, ∀ x ∈ (F.metric t₀).ball (q i) (r i),
      (F.connection t₀).aF x ≤ 4 * Q i)
    (dTF : Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal) atTop atTop)
    (dDU : Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal * Real.sqrt (Q i))
      atTop atTop)
    (dpw : Tendsto (fun i => r i * Real.sqrt (Q i)) atTop atTop)
    (cQ : Tendsto (fun i => r i / ((F.metric t₀).edist p (q i)).toReal) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ)
    (G : al3
      (fun _ => (d5.btL (m + 1) M).shrink)
      (fun i t => (F.eaL (Q i) (hQ i) t₀).shrink.metric (t - δ))
      (fun i => equivShrink M (q i)) δ)
    (azO : G.f9.aio (G.m4.metric 0)) :
    letI := G.f9.aTE (G.m4.metric 0)
    ∃ gamma : ℝ → G.f9.carrier, Isometry gamma ∧ gamma 0 = G.base := by
  let H := fun i => F.eaL (Q i) (hQ i) t₀
  let L := fun i => r i * Real.sqrt (Q i)
  have htime (i : ℕ) (s : ℝ) (hs : s ≤ 0) : t₀ + s / Q i ≤ 0 :=
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (hQ i).le)).trans ht₀.le
  have ko (i : ℕ) (a : ℝ) : Icc a 0 ⊆ interior (Iio (-t₀ * Q i)) := by
    rw [isOpen_Iio.interior_eq]
    intro s hs
    exact hs.2.trans_lt (mul_pos (neg_pos.mpr ht₀) (hQ i))
  have hcH (i : ℕ) (s : ℝ) (hs : s ≤ 0) : mC ((H i).metric s) := by
    exact F.dDO _ _ _ _ _ _ _ (hcomplete _ (htime i s hs))
  have hoH (i : ℕ) (s : ℝ) (hs : s ≤ 0) (x : M) :
      ((H i).connection s).aaO x := by
    exact F.cJk _ _ _ _ _ _ _ _
      (yZ _ (htime i s hs) x)
  have b88 (i : ℕ) : (H i).metric 0 = ac3 (F.metric t₀) (Q i) (hQ i) := by
    change ac3 (F.metric (t₀ + 0 / Q i)) (Q i) (hQ i) = _
    rw [zero_div, add_zero]
  have hball (i : ℕ) : ((H i).metric 0).ball (q i) (L i) =
      (F.metric t₀).ball (q i) (r i) := by
    rw [b88, cJj]
    dsimp only [L]
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (hQ i)).ne']
  have dpr (i : ℕ) (s : ℝ) (hs : s ≤ 0) (x : M)
      (hx : x ∈ ((H i).metric 0).ball (q i) (L i)) :
      ((H i).connection s).aF x ≤ 4 := by
    have hst : t₀ + s / Q i ≤ t₀ :=
      add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (hQ i).le)
    have h := ((F.ioP hC hcomplete
      yZ hK hbound x) (hst.trans ht₀.le) ht₀.le hst).trans
        (hscalar i x ((hball i) ▸ hx))
    dsimp only [H, eaL]
    rw [dDK]
    calc
      _ ≤ (Q i)⁻¹ * (4 * Q i) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hQ i).le)
      _ = 4 := by field_simp [(hQ i).ne']
  have m5 (i : ℕ) (s : ℝ) (hs : s ≤ 0) (x : M)
      (v : TangentSpace (𝓡 (m + 1)) x) : 0 ≤ ((H i).connection s).e4 x v v :=
    (((H i).connection s).aH9
      (hC.acO (m + 1) M ((H i).metric s) ((H i).connection s))
      x (hoH i s hs x) v).1
  have j4 (i : ℕ) (s : ℝ) (hs : s ∈ Icc (-δ) 0) (x : M)
      (hx : x ∈ ((H i).metric 0).ball (q i) (L i)) (v : TangentSpace (𝓡 (m + 1)) x) :
      ((H i).connection s).e4 x v v ≤ 4 * ((H i).metric s).inner x v v := by
    have hn : 0 ≤ ((H i).metric s).inner x v v := by
      let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + 1)) : M → Type _) :=
        ⟨((H i).metric s).toRiemannianMetric⟩
      exact @real_inner_self_nonneg (TangentSpace (𝓡 (m + 1)) x) _ _ v
    exact ((((H i).connection s).aH9
      (hC.acO (m + 1) M ((H i).metric s) ((H i).connection s))
      x (hoH i s hs.2 x) v).2).trans
        (mul_le_mul_of_nonneg_right (dpr i s hs.2 x hx) hn)
  have hsec : (F.connection t₀).ahW := by
    intro x v w
    exact (F.connection t₀).aLF
      x (yZ t₀ ht₀.le x) v w
  obtain ⟨σ, hσ, s, minus, plus, hs, _, hstop, hbase, aec, aeB, hangle⟩ :=
    (F.metric t₀).jMN (F.connection t₀)
      (hcomplete t₀ ht₀.le) hsec p (fun i => q (G.subsequence i))
      (fun i => r (G.subsequence i)) (fun i => Q (G.subsequence i))
      (fun i => hr (G.subsequence i)) (fun i => hQ (G.subsequence i))
      (dTF.comp G.ahP.tendsto_atTop)
      (dDU.comp G.ahP.tendsto_atTop)
      (dpw.comp G.ahP.tendsto_atTop)
      (cQ.comp G.ahP.tendsto_atTop)
      (K := 4 * Real.exp (4 * δ)) (by positivity)
  apply plp hC hm
    (fun i => Iio (-t₀ * Q i)) H hδ (Λ := 4) (by norm_num) (scale := 1) (by norm_num)
    (fun i a => (ko i a).trans interior_subset) (fun i => ko i (-δ))
    (fun i t ht => hcH i t ht.2) (fun i t ht => m5 i t ht.2) q L j4 G azO
    σ hσ s (fun i => (hs i).1) (fun i => (hs i).2) minus plus
    (fun i => s i / 2) (fun i => s i / 2)
    (fun i => half_pos (hs i).1) (fun i => half_pos (hs i).1)
    (fun i => (hbase i).1) (fun i => (hbase i).2.1)
  · intro i a ha b hb
    rw [b88]
    exact aec i a ha b hb
  · intro i a ha b hb
    rw [b88]
    exact aeB i a ha b hb
  · intro i
    rw [b88]
    exact (hbase i).2.2.1
  · intro i
    rw [b88]
    exact (hbase i).2.2.2
  · exact hstop
  · exact hstop
  · simpa only [b88] using hangle
  · intro i α β A B hA hB hα0 hβ0 hα hβ
    let j := G.subsequence (σ i)
    have lJe : ((H j).connection (-δ)).ahW := by
      intro x v w
      exact ((H j).connection (-δ)).aLF
        x (hoH j (-δ) (by linarith) x) v w
    apply ((H j).metric (-δ)).evA
      ((H j).connection (-δ)) (hcH j (-δ) (by linarith)) lJe hA hB hα0 hβ0
    · intro a ha b hb
      rw [← ENNReal.ofReal_toReal (((H j).metric (-δ)).edist_ne_top _ _), hα a ha b hb]
    · intro a ha b hb
      rw [← ENNReal.ofReal_toReal (((H j).metric (-δ)).edist_ne_top _ _), hβ a ha b hb]
end PoincareMT.bY
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] aK7 aK8 aK9
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t3Space d5.abd
theorem wpl
    {m : ℕ} (hC : kD.{u}) (hm : 0 < m)
    (M : ℕ → Type u) [∀ k, Qb (M k)] [∀ k, Qn (M k)]
    [∀ k, Qq (M k)] [∀ k, T3Space (M k)] [∀ k, SecondCountableTopology (M k)]
    [∀ k, Qc (Qa ℝ (Fin (m + 1))) (M k)]
    [∀ k, Qf (𝓡 (m + 1)) ∞ (M k)]
    (J : ℕ → Set ℝ) (F : ∀ k, bY (m + 1) (M k) (J k))
    (p : ∀ k, M k) (A L : ℕ → ℝ)
    (hA : Tendsto A atTop atTop) (hL : Tendsto L atTop atTop)
    (hJ : ∀ k, Icc (-A k) 0 ⊆ interior (J k))
    (hcomplete : ∀ k, ∀ t ∈ Icc (-A k) 0, mC ((F k).metric t))
    (yZ : ∀ k, ∀ t ∈ Icc (-A k) 0, ∀ x : M k,
      ((F k).connection t).aaO x)
    (hscalar : ∀ k, ∀ t ∈ Icc (-A k) 0,
      ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
        ((F k).connection t).aF x ≤ 4)
    (aC5 : ∀ k, ((F k).connection 0).aF (p k) = 1)
    {ν : ℝ} (hν : 0 < ν)
    (cs0 : ∀ r : ℝ, 0 < r → ∃ᶠ k in atTop, ENNReal.ofReal (ν * r ^ (m + 1)) ≤
      ((F k).metric 0).e6 (((F k).metric 0).ball (p k) r)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ G : al3
        (fun k => (gDF (n := m + 1) (p (σ k))).shrink)
        (fun k t => ((F (σ k)).baq (p (σ k))).shrink.metric (t - δ))
        (fun k => equivShrink (gDF (n := m + 1) (p (σ k))).carrier
          (jLW (n := m + 1) (p (σ k)))) δ,
        (∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) ∧
        (0 < (G.m4.connection 0).iQ G.base ∧
         (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
           (G.m4.connection t).iQ x ≤
             ((m + 1 : ℕ) : ℝ) ^ 2 * 4) ∧
         (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
           (G.m4.connection t).aaO x)) ∧
        (∀ r : ℝ, 0 < r → ENNReal.ofReal ((ν / 2 ^ (m + 1)) * r ^ (m + 1)) ≤
          (G.m4.metric 0).e6 ((G.m4.metric 0).ball G.base r)) := by
  apply wpn (ν := ν) hC hm
    (fun k => gDF (n := m + 1) (p k)) J
    (fun k => (F k).baq (p k))
    (fun k => jLW (n := m + 1) (p k)) A L hA hL hJ
    (fun k t ht => (F k).ffz (p k) t (hcomplete k t ht))
    (fun k t ht x => ((F k).er4
      (p k) t x).mpr (yZ k t ht x))
  · intro k t ht x hx
    rw [(F k).c0u]
    apply hscalar k t ht x
    change (((F k).baq (p k)).metric 0).edist
      (jLW (n := m + 1) (p k)) x < ENNReal.ofReal (L k) at hx
    rwa [(F k).oI2] at hx
  · intro k
    rw [(F k).c0u]
    exact aC5 k
  · exact hν
  · intro r hr
    apply (cs0 r hr).mono
    intro k hk
    rwa [(F k).ibi]
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M]
  [Qf (𝓡 2) ∞ M] [Qn M] [Qq M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M]
theorem isw
    (P : fl3 (M := M)) :
    lPr (M := M) := by
  refine {
    zcL := P.zcM
    zcN := zcO
    eT6 := ?_ }
  intro K
  have iFT : Nonempty (afq K) :=
    K.zcP
  obtain ⟨S⟩ := iFT
  exact ⟨P.zcQ K S⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
namespace PoincareMT.je
theorem xBL
    {gamma beta lambda : ℝ}
    (aam : 0 < beta) (j4 : beta ≤ 301 / 300)
    (jG : 1 - 4 * gamma ≤ beta) (aaY : 0 ≤ lambda)
    (jg : beta * lambda ^ 2 = 1)
    (k : ℕ) (horder : (k : ℝ) * gamma ≤ 1 / 6) :
    beta ^ 2 * (max 1 lambda) ^ (2 * (k + 2)) ≤ 3 := by
  by_cases hl : lambda ≤ 1
  · rw [max_eq_left hl, one_pow, mul_one]
    nlinarith only [j4, aam]
  · have hl : 1 ≤ lambda := (lt_of_not_ge hl).le
    rw [max_eq_right hl]
    have xE2 := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ beta) k
    have hmul := mul_le_mul_of_nonneg_left jG
      (show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k)
    have aoK : (1 / 3 : ℝ) ≤ beta ^ k := by
      nlinarith only [xE2, hmul, horder]
    have hid : beta ^ k * (beta ^ 2 * lambda ^ (2 * (k + 2))) = 1 := by
      calc
        _ = (beta * lambda ^ 2) ^ (k + 2) := by rw [mul_pow, pow_add, pow_mul]; ring
        _ = 1 := by rw [jg, one_pow]
    have hf : 0 ≤ beta ^ 2 * lambda ^ (2 * (k + 2)) :=
      mul_nonneg (sq_nonneg beta) (pow_nonneg aaY _)
    nlinarith only [aoK, hid, hf]
theorem xBJ
    {beta lambda : ℝ} (aam : 0 ≤ beta) (j4 : beta ≤ 301 / 300)
    (jg : beta * lambda ^ 2 = 1) :
    beta ^ 2 * (max 1 lambda) ^ 4 ≤ (301 / 300 : ℝ) ^ 2 := by
  by_cases hl : lambda ≤ 1
  · rw [max_eq_left hl, one_pow, mul_one]
    exact (sq_le_sq₀ aam (by norm_num)).mpr j4
  · rw [max_eq_right (lt_of_not_ge hl).le]
    have hid : beta ^ 2 * lambda ^ 4 = 1 := by
      calc
        _ = (beta * lambda ^ 2) ^ 2 := by ring
        _ = 1 := by rw [jg]; norm_num
    rw [hid]
    norm_num
theorem xBM
    {E0 E bound d : ℝ}
    (hE0 : 0 ≤ E0) (hE : E0 ≤ E) (hbound : E ≤ bound)
    (hd : d ^ 2 ≤ (16 / 5 : ℝ) ^ 2 * bound) :
    5 * (301 / 300 : ℝ) ^ 2 * E0 + (5 / 2 : ℝ) * d ^ 2 + 3 * (E - E0) ≤
      36 * bound := by
  have hb0 : 0 ≤ bound := hE0.trans (hE.trans hbound)
  have hzero := mul_le_mul_of_nonneg_left (hE.trans hbound)
    (by norm_num : (0 : ℝ) ≤ 5 * (301 / 300 : ℝ) ^ 2)
  have hscalar := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 5 / 2)
  have htail : 3 * (E - E0) ≤ 3 * bound := by linarith only [hbound, hE0]
  nlinarith only [hzero, hscalar, htail, hb0]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "I" => Fin 3
local notation "V" => EuclideanSpace ℝ I
theorem xCt
    {g0 g1 : RiemannianMetric 3 V} (D0 : aO g0) (D1 : aO g1)
    (x : V) (hzero : ∀ u v : V, D0.aeZ u v x = 0)
    (m5 : g0.acp D0.v9 x ≤ (71 / 100 : ℝ))
    (hX : g0.acp (fun y (v : Fin 2 → V) =>
      g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)) x ≤ (1 / 200 : ℝ))
    (hY : g0.acp (D0.j7 (fun y (v : Fin 2 → V) =>
      g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1))) x ≤ (1 / 200 : ℝ)) :
    let H : r6 3 V 2 :=
      fun y v => g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)
    |D1.aF x - D0.aF x| ≤
      (3 / 4 : ℝ) * g0.acp H x +
        (1 / 10 : ℝ) * g0.acp (D0.j7 H) x +
        (31 / 10 : ℝ) * g0.acp
          (D0.j7 (D0.j7 H)) x := by
  obtain ⟨e, _sigma, _hb, he⟩ := M04.jzh g0 x
  let a := ‖(M04.aSO g1 x e.toContinuousLinearMap).inverse‖
  let b := EuclideanSpace.basisFun I ℝ
  let r := ‖(WithLp.toLp 2 (fun p : I × I => D0.e4 x (e (b p.1)) (e (b p.2))) :
    EuclideanSpace ℝ (I × I))‖
  have hr : r ≤ (71 / 100 : ℝ) := by
    have hn := lYn g0 D0.v9 x
      ((M04.isSmoothCovariantTensor_ricciEvaluation D0).1 x) e he
    exact hn.le.trans m5
  have ha : a ≤ (200 / 199 : ℝ) := by
    have h := pIR g0 g1 x e he
      (by norm_num : (1 / 200 : ℝ) < 1) hX
    norm_num only [sub_eq_add_neg, inv_div, neg_div, Nat.cast_ofNat] at h
    convert! h using 1
  have h := pIS D0 D1 e x he hzero
  exact h.trans (xCR (norm_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg _) ha hX hY hr)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "I" => Fin 3
local notation "V" => EuclideanSpace ℝ I
theorem xzq
    {g0 g1 : RiemannianMetric 3 V} (D0 : aO g0) (D1 : aO g1)
    (x : V) (hzero : ∀ u v : V, D0.aeZ u v x = 0)
    (m5 : g0.acp D0.v9 x ≤ (71 / 100 : ℝ))
    (hX : g0.acp (fun y (v : Fin 2 → V) =>
      g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)) x ≤ (1 / 1200 : ℝ))
    (hY : g0.acp (D0.j7 (fun y (v : Fin 2 → V) =>
      g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1))) x ≤ (1 / 1200 : ℝ)) :
    let H : r6 3 V 2 :=
      fun y v => g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)
    |D1.aF x - D0.aF x| ≤
      (3 / 4 : ℝ) * g0.acp H x +
        (1 / 50 : ℝ) * g0.acp (D0.j7 H) x +
        (31 / 10 : ℝ) * g0.acp
          (D0.j7 (D0.j7 H)) x := by
  let H : r6 3 V 2 :=
    fun y v => g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)
  obtain ⟨e, _sigma, _hb, he⟩ := M04.jzh g0 x
  let a := ‖(M04.aSO g1 x e.toContinuousLinearMap).inverse‖
  let b := EuclideanSpace.basisFun I ℝ
  let r := ‖(WithLp.toLp 2 (fun p : I × I => D0.e4 x (e (b p.1)) (e (b p.2))) :
    EuclideanSpace ℝ (I × I))‖
  have hr : r ≤ (71 / 100 : ℝ) := by
    have hn := lYn g0 D0.v9 x
      ((M04.isSmoothCovariantTensor_ricciEvaluation D0).1 x) e he
    exact hn.le.trans m5
  have ha : a ≤ (1200 / 1199 : ℝ) := by
    have h := pIR g0 g1 x e he
      (by norm_num : (1 / 1200 : ℝ) < 1) hX
    norm_num only [sub_eq_add_neg, inv_div, neg_div, Nat.cast_ofNat] at h
    convert! h using 1
  have h := pIS D0 D1 e x he hzero
  exact h.trans (xzr (norm_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg _) ha hX hY hr)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.je
open M36 rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xCn (P : alX.{u})
    {zeta K : ℝ} (axi : 0 < zeta) (dE7 : zeta ≤ 1 / 8)
    (hK : 0 < K) (m : ℕ) :
    ∃ ecz gH1 : ℝ, 0 < ecz ∧ 0 ≤ gH1 ∧
      ∀ {F : kW.{u}} {C : l5.{u}}
      {g : RiemannianMetric 3 C.carrier} (N : d9 g)
      {T q left R : ℝ}, R + 1 < N.epsilon⁻¹ →
      m ≤ ⌊N.epsilon⁻¹⌋₊ → left ≤ -1 - 4 * zeta →
      ∀ (U : TopologicalSpace.Opens C.carrier),
      (U : Set C.carrier) = N.region (-(R + 1)) (R + 1) →
      (U : Set C.carrier).Nonempty →
      ∀ (D : rJ F C T q (Icc left (-1 / 2)) U)
        (old : rJ F C T q (Ioo (-1 : ℝ) 0) N.carrier),
      (∀ v (hv : v ∈ Icc left (-1 / 2)) (z8 : v ∈ Ioo (-1 : ℝ) 0),
        ∀ x ∈ U, D.forward v hv x = old.forward v z8 x) →
      (∀ v ∈ Ioo (-1 : ℝ) 0,
        acF N.epsilon v (azP old N.cO v)) →
      (∀ v (hv : v ∈ Icc left (-1 / 2)),
        v ∈ Icc (-1 - 4 * zeta) (-1 + zeta) → ∀ x ∈ U,
          (F.connection (T + v / q)).iQ (D.forward v hv x) ≤ K * q) →
      let raw := fun s : ℝ => -1 + zeta + s
      ∃ hmem : MapsTo raw (Icc (-(5 * zeta)) 0) (Icc left (-1 / 2)),
        ∃ G : bY 3 U (Icc (-(5 * zeta)) 0),
          (∀ s (hs : s ∈ Icc (-(5 * zeta)) 0) (x : U),
            (∀ v w : TangentSpace (𝓡 3) x,
              (G.metric s).inner x v w = D.abL (raw s) (hmem hs) x.val
                (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
                (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)) ∧
            (G.connection s).aF x =
              (F.connection (T + raw s / q)).aF
                (D.forward (raw s) (hmem hs) x.val) / q ∧
            (G.connection s).iQ x =
              (F.connection (T + raw s / q)).iQ
                (D.forward (raw s) (hmem hs) x.val) / q) ∧
          (∀ s ∈ Icc (-(5 * zeta)) 0, ∀ x : U,
            (G.connection s).iQ x ≤ K) ∧
          ∀ (theta : aZ) (c : ℝ), |c| ≤ R →
            ∃ dQ : PartialDiffeomorph (𝓡 3) (𝓡 3) E U ∞,
              dQ.source = Metric.ball 0 (1 / 2) ∧
              (∀ p ∈ Metric.ball (0 : E) (1 / 2),
                (dQ p).val = aku N theta c p) ∧
              (∀ s ∈ Ioc (-zeta) 0, ∀ p ∈ Metric.ball (0 : E) (1 / 2),
                (G.metric s).c7 dQ p =
                  amj (azP old N.cO (raw s))
                    theta c p) ∧
              ∀ {omega : ℝ}, 0 ≤ omega → omega ≤ zeta / 2 →
              ∀ s ∈ Icc (-zeta - omega) (-zeta), ∀ j ≤ m,
                ‖iteratedFDeriv ℝ j ((G.metric s).c7 dQ) (0 : E) -
                  iteratedFDeriv ℝ j (apG (raw s)) (0 : E)‖ ≤
                    ecz * N.epsilon + gH1 * omega := by
  classical
  choose Cj Lj hCj hLj yJ using fun j => xAV P.m04
    (R := 1 / 2) (rho := 1 / 8) (a := 1 / 2) (b := 6)
      axi dE7 hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) j
  let ecz := 1 + ∑ j ∈ Finset.range (m + 1), Cj j
  let gH1 := ∑ j ∈ Finset.range (m + 1), Lj j
  have fnp : 0 ≤ ∑ j ∈ Finset.range (m + 1), Cj j :=
    Finset.sum_nonneg fun j _ => (hCj j).le
  have xCo : 0 ≤ gH1 := Finset.sum_nonneg fun j _ => hLj j
  have bpU (j : ℕ) (hj : j ≤ m) : Cj j ≤ ecz := by
    have h := Finset.single_le_sum (fun k _ => (hCj k).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    dsimp only [ecz]
    linarith only [h]
  have biT (j : ℕ) (hj : j ≤ m) : Lj j ≤ gH1 :=
    Finset.single_le_sum (fun k _ => hLj k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨ecz, gH1, by dsimp only [ecz]; linarith only [fnp], xCo, ?_⟩
  intro F C g N T q left R adr horder hleft U hU hne D old bId lZ kq
  let raw := fun s : ℝ => -1 + zeta + s
  obtain ⟨hmem, G, yA, epe⟩ := xCp P axi dE7
    hleft U hne D kq
  refine ⟨hmem, G, yA, epe, ?_⟩
  intro theta c hc
  obtain ⟨dQ, hsource, hmap, _hzero⟩ :=
    xBQ N hc adr U hU theta
  have hdomain : Metric.ball (0 : E) (1 / 2) ⊆ aL0 N c := by
    intro p hp
    have hp' : ‖p‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hp
    have ju : |ahr p| ≤ ‖p‖ := by
      change |p 2| ≤ ‖p‖
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p (2 : Fin 3)
    have hsum : |ahr p + c| < N.epsilon⁻¹ :=
      (abs_add_le _ _).trans_lt (by linarith only [ju, hp', hc, adr])
    exact abs_lt.mp hsum
  have htime (s : ℝ) (hs : s ∈ Ioc (-zeta) 0) : raw s ∈ Ioo (-1 : ℝ) 0 := by
    dsimp only [raw]
    constructor <;> linarith only [hs.1, hs.2, dE7]
  have abC (s : ℝ) (hs : s ∈ Ioc (-zeta) 0) : s ∈ Icc (-(5 * zeta)) 0 :=
    ⟨by linarith only [hs.1, axi], hs.2⟩
  have hcoeff (s : ℝ) (hs : s ∈ Ioc (-zeta) 0) (p : E)
      (hp : p ∈ Metric.ball 0 (1 / 2)) :
      (G.metric s).c7 dQ p =
        amj
          (azP old N.cO (raw s)) theta c p := by
    exact xCq N U D old (raw s) (hmem (abC s hs))
      (htime s hs) (bId _ _ _) (G.metric s) (fun x => (yA s (abC s hs) x).1)
      theta c dQ hsource hmap hdomain hp
  have hzero : (0 : ℝ) ∈ Ioc (-zeta) 0 := ⟨by linarith only [axi], le_rfl⟩
  have yP : ∀ p ∈ Metric.closedBall (0 : E) (2 * (1 / 8 : ℝ)), ∀ v,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (G.metric 0).c7 dQ p v v ∧
        (G.metric 0).c7 dQ p v v ≤ 6 * ‖v‖ ^ 2 := by
    intro p hp v
    have pJX : p ∈ Metric.ball (0 : E) (1 / 2) :=
      Metric.closedBall_subset_ball (by norm_num) hp
    rw [hcoeff 0 hzero p pJX]
    obtain ⟨L, hL⟩ := lZb old N.cO
      (raw 0) (htime 0 hzero) (aw9 theta c p)
    have xCr : ‖p‖ ≤ 2 * (1 / 8 : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hp
    exact xCs N.epsilon_pos N.aiJ.le
      ⟨(htime 0 hzero).1.le, (htime 0 hzero).2.le⟩ (lZ _ (htime 0 hzero)) theta c p
      (hdomain pJX) ((lYw p).trans (by linarith only [xCr])) L hL v
  have baO : c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    apply abs_lt.mp
    linarith only [hc, adr]
  refine ⟨dQ, hsource, hmap, hcoeff, ?_⟩
  intro omega a5f iwC s hs j hj
  have hbound := yJ j G dQ hsource (fun t ht x _ => epe t ht x) yP
    N.epsilon_pos N.aiJ.le (hj.trans horder)
    (fun t => azP old N.cO (raw t)) (theta, c) baO
    (fun t ht => lZ _ (htime t ht))
    (fun t ht => by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with p hp
      exact hcoeff t ht p hp) a5f iwC s hs
  exact hbound.trans (add_le_add
    (mul_le_mul_of_nonneg_right (bpU j hj) N.epsilon_pos.le)
    (mul_le_mul_of_nonneg_right (biT j hj) a5f))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.je
theorem xvt
    (P : alX.{u}) {F : kW.{u}} {T epsilon d b : ℝ}
    (N : bfY F T epsilon)
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hU : (U : Set (F.slice T).carrier) = N.b9.carrier)
    (hd : d < -(N.b9.scale⁻¹ ^ 2)⁻¹) (hb : 0 < b)
    (E : rJ F (F.slice T) T 1 (Icc d b) U)
    (agZ : ∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x)
    (hagree : ∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
      (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc d b), ∀ x ∈ U,
        HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x))
    (q : U) (hq : q.val = N.b9.center) :
    ∀ᶠ p : Icc (T + d) (T + b) × U in
      𝓝 (⟨T, ⟨by linarith [inv_pos.mpr N.cylinder.iO], by linarith⟩⟩, q),
      ∃ S : bfY F p.1.val epsilon,
        ∃ ht : p.1.val - T ∈ Icc d b,
          HEq S.b9.center (E.forward (p.1.val - T) ht p.2.val) := by
  have hd0 : d < 0 := hd.trans (neg_neg_of_pos (inv_pos.mpr N.cylinder.iO))
  have hdb : d < b := hd0.trans hb
  have hzero : (0 : ℝ) ∈ Icc d b := ⟨hd0.le, hb.le⟩
  obtain ⟨G, yA⟩ := ivR P hdb U ⟨q.val, q.property⟩ E
  have yP := gHF U E hzero agZ G
    (fun x v w => (yA 0 hzero x).1 v w)
  obtain ⟨N0, hepsilon, jg, aeS, hcenter, _hcarrier, apV⟩ :=
    gHG N.b9 U hU (G.metric T) (G.connection T) yP
  have bdS : N0.center = q := Subtype.ext (hcenter.trans hq.symm)
  have avE : ∀ s ∈ Ioc (-1 : ℝ) 0, s / (N.b9.scale⁻¹ ^ 2) ∈ Icc d b := by
    intro s hs
    have hp := gHH N hs
    exact ⟨hd.le.trans hp.1.le, hp.2.trans hb.le⟩
  have acg := ivS N U hU E G
    (fun s hs x v w => (yA s hs x).1 v w) avE hagree N0 hepsilon jg apV
  have hscalar : (G.connection T).aF N0.center = N.b9.scale⁻¹ ^ 2 := by
    have hs := iuQ N0
    rw [aeS, jg] at hs
    exact hs.symm
  have cej : aiP N0.epsilon (Ioc (-1 : ℝ) 0)
      (fun s z v w => (G.connection T).aF N0.center *
        oP
          (G.metric (T + s / (G.connection T).aF N0.center))
          N0.cO z v w) := by
    simpa only [jg, hscalar] using acg
  let eU := jTQ U q E
  have d7 : ∀ (s : ℝ) (hs : s ∈ Icc d b) (x : (cJW U).carrier)
      (v w : Qd (𝓡 3) x),
      eU.abL s hs x v w = (G.metric (T + s / 1)).inner x v w := by
    intro s hs x v w
    simpa only [eU, lXZ, one_mul] using
      (yA s hs x).1 v w
  let t0 : Icc (T + d) (T + b) := ⟨T, by constructor <;> linarith only [hd0, hb]⟩
  have acR : T + d < t0.val - ((G.connection t0.val).aF N0.center)⁻¹ := by
    change T + d < T - ((G.connection T).aF N0.center)⁻¹
    rw [hscalar]
    linarith only [hd]
  have htop : t0.val < T + b := by dsimp only [t0]; linarith only [hb]
  have iJ := xvA P.m04 hdb eU G d7 t0 N0
    aeS acR htop cej
  rw [bdS] at iJ
  filter_upwards [iJ] with p hp
  obtain ⟨S, ht, w8⟩ := hp
  have oQ : N0.epsilon = epsilon := hepsilon.trans N.aaX
  refine ⟨{
    b9 := S.b9
    aaX := S.aaX.trans oQ
    a9U := S.a9U
    cylinder := S.cylinder
    dpx := S.dpx
    aj0 := oQ ▸ S.aj0 }, ht, ?_⟩
  exact w8
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.Proofs.je
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem xvy (hC : kD.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M] [Qc E₃ M] [Qf (𝓡 3) ∞ M],
      ∀ {J : Set ℝ} (G : bY 3 M J) (T : ℝ) (N : d9 (G.metric T)),
        N.epsilon ≤ 1 / 200 → ∀ {Q : ℝ}, 0 < Q →
        (∀ s ∈ Icc (-1 : ℝ) 0, T + s / Q ∈ J) →
        aiP N.epsilon (Ioc (-1 : ℝ) 0)
          (fun s z v w => Q * oP
            (G.metric (T + s / Q)) N.cO z v w) →
        ∀ s ∈ Icc (-1 : ℝ) 0, ∀ x ∈ N.carrier,
          |(G.connection (T + s / Q)).aF x| ≤ C * Q := by
  obtain ⟨C, hCpos, hbound⟩ := xvz.{u}
  refine ⟨C, hCpos, ?_⟩
  intro M _ _ _ J G T N cQ Q hQ lB acg s hs x hx
  have hstrict (v : ℝ) (hv : v ∈ Ioc (-1 : ℝ) 0) :
      |(G.connection (T + v / Q)).aF x| ≤ C * Q :=
    hbound N cQ (G.metric (T + v / Q)) (G.connection (T + v / Q)) hQ
      ⟨hv.1.le, hv.2⟩ (acg.fVC hv) x hx
  have hmap : Continuous (fun v : ℝ => (T + v / Q, x)) := by fun_prop
  have hcont : Qm
      (fun v : ℝ => |(G.connection (T + v / Q)).aF x|) (Icc (-1 : ℝ) 0) :=
    (((hC.azp 3 M J G).continuousOn.comp hmap.continuousOn
      (fun v hv => ⟨lB v hv, mem_univ x⟩)).abs)
  have hclosure : closure (Ioc (-1 : ℝ) 0) = Icc (-1 : ℝ) 0 :=
    closure_Ioc (by norm_num)
  exact le_on_closure hstrict (hclosure.symm ▸ hcont) continuousOn_const
    (hclosure.symm ▸ hs)
theorem pHA (P : alX.{u}) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : kW.{u}} {T epsilon : ℝ},
      ∀ (N : bfY F T epsilon), epsilon ≤ 1 / 200 →
      ∀ (U : TopologicalSpace.Opens (F.slice T).carrier),
        (U : Set (F.slice T).carrier) = N.b9.carrier →
      ∀ E : rJ F (F.slice T) T 1
        (Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) U,
        (∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x) →
        (∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
          (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0),
          ∀ x ∈ U,
            HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x)) →
        ∀ s (hs : s ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) (x : U),
          |(F.connection (T + s / 1)).aF (E.forward s hs x.val)| ≤
            C * (N.b9.scale⁻¹ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := xvy P.m04
  refine ⟨C, hC, ?_⟩
  intro F T epsilon N cQ U hU E agZ hagree s hs x
  let Q := N.b9.scale⁻¹ ^ 2
  have hQ : 0 < Q := N.cylinder.iO
  have acR : -Q⁻¹ < (0 : ℝ) := neg_neg_of_pos (inv_pos.mpr hQ)
  have hzero : (0 : ℝ) ∈ Icc (-Q⁻¹) 0 := ⟨acR.le, le_rfl⟩
  have hcenter : N.b9.center ∈ (U : Set (F.slice T).carrier) := by
    rw [hU]
    exact N.b9.abQ N.b9.aay
  obtain ⟨G, yA⟩ := ivR P acR U
    ⟨N.b9.center, hcenter⟩ E
  have yP := gHF U E hzero agZ G
    (fun y v w => (yA 0 hzero y).1 v w)
  obtain ⟨N0, hepsilon, jg, _hconnection, _hcenter0, o7, apV⟩ :=
    gHG N.b9 U hU (G.metric T) (G.connection T) yP
  have avE : ∀ v ∈ Ioc (-1 : ℝ) 0, v / Q ∈ Icc (-Q⁻¹) 0 := by
    intro v hv
    have hp := gHH N hv
    exact ⟨hp.1.le, hp.2⟩
  have acg := ivS N U hU E G
    (fun v hv y w w' => (yA v hv y).1 w w') avE hagree
    N0 hepsilon jg apV
  have cej : aiP N0.epsilon (Ioc (-1 : ℝ) 0)
      (fun v z w w' => Q * oP
        (G.metric (T + v / Q)) N0.cO z w w') := by
    simpa only [jg] using acg
  have lB (v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 0) :
      T + v / Q ∈ Icc (T + -Q⁻¹) (T + 0) := by
    have hlo := div_le_div_of_nonneg_right hv.1 hQ.le
    have hhi : v / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hv.2 hQ.le
    simp only [neg_div, one_div] at hlo
    constructor <;> linarith only [hlo, hhi]
  have u7 : Q * s ∈ Icc (-1 : ℝ) 0 := by
    have hlo := mul_le_mul_of_nonneg_left hs.1 hQ.le
    have hcancel : Q * (-Q⁻¹) = -1 := by field_simp
    rw [hcancel] at hlo
    exact ⟨hlo, mul_nonpos_of_nonneg_of_nonpos hQ.le hs.2⟩
  have cui : T + Q * s / Q = T + s / 1 := by
    rw [mul_div_cancel_left₀ _ hQ.ne', div_one]
  have aY0 : N0.epsilon ≤ 1 / 200 := by
    rw [hepsilon, N.aaX]
    exact cQ
  have hx : x ∈ N0.carrier := o7.symm ▸ mem_univ x
  have h := hbound G T N0 aY0 hQ lB cej (Q * s) u7 x hx
  rw [cui, (yA s hs x).2.1] at h
  exact h
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.Proofs.je
theorem xvm
    (g : RiemannianMetric 3 cZ) (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {epsilon : ℝ} (he : 0 < epsilon) (cQ : epsilon ≤ 1 / 1200)
    {x : cZ} (N : ah5 epsilon⁻¹ x)
    (lZ : acF epsilon 0 (oP g N.coordinate)) :
    (19 / 20 : ℝ) * epsilon⁻¹ ≤ (g.edist 0 x).toReal := by
  have htip := xvn g D nY he cQ N lZ
  have hball := xvo N g he cQ
    (show (0 : ℝ) ∈ Icc (-1) 0 by constructor <;> norm_num) lZ
  have hnot : ¬g.edist x 0 < ENNReal.ofReal ((19 / 20 : ℝ) * epsilon⁻¹) :=
    fun h => htip (hball h)
  have hsymm : g.edist x 0 = g.edist 0 x := by
    let : Bundle.RiemannianBundle (Qd (𝓡 3) : cZ → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact Manifold.riemannianEDist_comm
  rw [hsymm] at hnot
  exact (ENNReal.ofReal_le_iff_le_toReal (g.edist_ne_top 0 x)).mp (le_of_not_gt hnot)
theorem xvp
    (A : a4w) (g : RiemannianMetric 3 cZ)
    (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {epsilon : ℝ} (N : ev2 A g D epsilon)
    (cQ : epsilon ≤ 1 / 1200) :
    (19 / 20 : ℝ) * epsilon⁻¹ ≤
      (g.edist 0 N.center).toReal * Real.sqrt (D.aF N.center) := by
  let Q := D.aF N.center
  let G : RiemannianMetric 3 cZ := M13.ado g Q N.ahx
  let DG := M13.aol D Q N.ahx
  have lZ : acF epsilon 0 (oP G N.patch.coordinate) :=
    N.close
  have alH : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        G.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = G.inner x u v := by
    intro A x u v
    change Q * g.inner (aav A x)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = Q * g.inner x u v
    rw [nY A x u v]
  have hd := xvm G DG alH
    N.epsilon_pos cQ N.patch lZ
  have jg := M13.b0d g G (Diffeomorph.refl (𝓡 3) cZ ∞)
    Q N.ahx (M13.aNS g Q N.ahx) 0 N.center
  change G.edist 0 N.center = _ at jg
  rw [jg, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hd
  simpa only [mul_comm] using hd
theorem pHx
    {g0 : k5} (E : agj g0)
    {t epsilon : ℝ} {x : cZ} {I : Set ℝ}
    (N : a6W E.atlas E.flow t epsilon x I)
    (cQ : epsilon ≤ 1 / 1200) (hzero : (0 : ℝ) ∈ I) :
    (19 / 20 : ℝ) * epsilon⁻¹ ≤
      ((E.flow.metric t).edist 0 x).toReal *
        Real.sqrt ((E.flow.connection t).aF x) := by
  let N0 : ev2 E.atlas (E.flow.metric t) (E.flow.connection t) epsilon := {
    epsilon_pos := N.epsilon_pos
    aiJ := N.aiJ
    center := x
    ahx := N.ahx
    patch := N.patch
    close := by
      have h := N.close.fVC hzero
      unfold fUv
      simpa only [zero_div, add_zero] using h }
  exact xvp E.atlas (E.flow.metric t)
    (E.flow.connection t) (E.apb t N.agF) N0 cQ
theorem pHd
    {g0 : k5} (E : agj g0)
    {t epsilon C : ℝ} {x : cZ}
    (cQ : epsilon ≤ 1 / 1200)
    (ae8 : c2u E.atlas E.flow t x epsilon C)
    (azo : ((E.flow.metric t).edist 0 x).toReal *
      Real.sqrt ((E.flow.connection t).aF x) < (19 / 20 : ℝ) * epsilon⁻¹) :
    Nonempty (bm4 E.atlas E.flow t epsilon C x) := by
  cases ae8 with
  | cap N => exact ⟨N⟩
  | jND N _ =>
    have hzero : (0 : ℝ) ∈ Icc (-t * (E.flow.connection t).aF x) 0 :=
      ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr N.agF.1) N.ahx.le, le_rfl⟩
    exact False.elim ((not_lt_of_ge
      (pHx E N cQ hzero)) azo)
  | jNE N =>
    have hzero : (0 : ℝ) ∈ Ioc (-(1 + epsilon)) 0 := by
      constructor
      · linarith only [N.epsilon_pos]
      · exact le_rfl
    exact False.elim ((not_lt_of_ge
      (pHx E N cQ hzero)) azo)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
noncomputable local instance : Ql (E3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : NormedSpace ℝ (E3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance : Ql Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : NormedSpace ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
private theorem xRc
    {f : ℕ → E3 → Fin 3 → Fin 3 → ℝ} {g : E3 → Fin 3 → Fin 3 → ℝ}
    {U : Set E3}
    (h : ∀ a b, aCh (fun k x => f k x a b)
      (fun x => g x a b) atTop U) :
    aCh
      (fun k x => ContinuousLinearMap.a77
        (p := 2) (q := 2) (𝕜 := ℝ) (f k x))
      (fun x => ContinuousLinearMap.a77
        (p := 2) (q := 2) (𝕜 := ℝ) (g x)) atTop U := by
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Bilin :=
    ContinuousLinearMap.a77
  have hU := (h 0 0).isOpen
  have hg (x : E3) (hx : x ∈ U) :
      ∀ a b, ContDiffAt ℝ ∞ (fun y => g y a b) x :=
    fun a b => (h a b).smooth.contDiffAt (hU.mem_nhds hx)
  have hs (K : Set E3) (hK : Qh K) (hKU : K ⊆ U) :
      ∀ᶠ k in atTop, ∀ a b, ∀ x ∈ K,
        ContDiffAt ℝ ∞ (fun y => f k y a b) x := by
    simp only [eventually_all]
    exact fun a b => (h a b).bMy K hK hKU
  refine ⟨hU, ?_, ?_, ?_⟩
  · intro x hx
    exact (ContDiffAt.a77 (hg x hx)).contDiffWithinAt
  · intro K hK hKU
    filter_upwards [hs K hK hKU] with k hk x hx
    exact ContDiffAt.a77 (fun a b => hk a b x hx)
  · intro m K hK hKU
    obtain ⟨C, hC, hbound⟩ := irb
      (p := 2) (q := 2) (𝕜 := ℝ) (I := Fin 3) (J := Fin 3)
      (F := ℝ) (E := Qa ℝ (Fin 3))
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    let delta := epsilon / (C + 1)
    have hd : 0 < delta := div_pos hepsilon (by positivity)
    have hCd : C * delta < epsilon := by
      dsimp only [delta]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    have hj : ∀ᶠ k in atTop, ∀ a b, ∀ x ∈ K,
        dist (iteratedFDeriv ℝ m (fun y => g y a b) x)
          (iteratedFDeriv ℝ m (fun y => f k y a b) x) < delta := by
      simp only [eventually_all]
      exact fun a b => Metric.tendstoUniformlyOn_iff.mp ((h a b).aX1 m K hK hKU) delta hd
    filter_upwards [hs K hK hKU, hj] with k hk hkj x hx
    have hfk (a b : Fin 3) : ContDiffAt ℝ m (fun y => f k y a b) x :=
      (hk a b x hx).of_le (by exact_mod_cast le_top)
    have hgk (a b : Fin 3) : ContDiffAt ℝ m (fun y => g y a b) x :=
      (hg x (hKU hx) a b).of_le (by exact_mod_cast le_top)
    have hdiff : (fun y => L (f k y) - L (g y)) =
        (fun y => L (fun a b => f k y a b - g y a b)) := by
      funext y
      exact (L.map_sub (f k y) (g y)).symm
    have hb := hbound m (fun y a b => f k y a b - g y a b) x
      (fun a b => (hfk a b).sub (hgk a b)) delta (fun a b => by
        change ‖iteratedFDeriv ℝ m
          ((fun y => f k y a b) - (fun y => g y a b)) x‖ ≤ delta
        have he := iteratedFDeriv_sub_apply (hfk a b) (hgk a b)
        rw [he]
        simpa only [dist_eq_norm, norm_sub_rev] using (hkj a b x hx).le)
    change dist (iteratedFDeriv ℝ m (fun y => L (g y)) x)
      (iteratedFDeriv ℝ m (fun y => L (f k y)) x) < epsilon
    have he := iteratedFDeriv_sub_apply
      (ContDiffAt.a77 (p := 2) (q := 2) hfk)
      (ContDiffAt.a77 (p := 2) (q := 2) hgk)
    rw [dist_eq_norm, norm_sub_rev, ← he]
    change ‖iteratedFDeriv ℝ m (fun y => L (f k y) - L (g y)) x‖ < epsilon
    rw [hdiff]
    exact hb.trans_lt hCd
section xRd
variable (P : alX.{u}) {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qc E3 G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : Qf (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
include P
theorem xRe
    (q : G.limit.rS.carrier) (t : ℝ) (ht : t ∈ J) (a b : Fin 3) :
    aCh
      (fun k y => azQ (G.embedding k) q a b (t, y))
      (fun y => d5.ahT G.limit.carrier q
        (fun s x v w => (G.limit.flow.metric s).inner x v w) a b (t, y))
      atTop (extChartAt (𝓡 3) q).target := by
  let c := extChartAt (𝓡 3) q
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex G.limit.flow.interval.convex
    (G.limit.flow.interval.convex.nontrivial_iff_nonempty_interior.mp G.limit.flow.nontrivial)
  have htJ : ({t} : Set ℝ) ⊆ J := singleton_subset_iff.mpr ht
  refine ⟨isOpen_extChartAt_target q, ?_, ?_, ?_⟩
  · exact (G.limit.flow.dSp q a b).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨ht, hy⟩)
  · intro K hK hKt
    filter_upwards [jVa P G hJ q 0
      isCompact_singleton htJ hK hKt (by norm_num : (0 : ℝ) < 1)] with k hk
    let U : TopologicalSpace.Opens G.limit.rS.carrier :=
      ⟨G.exhaustion.space k, G.exhaustion.ak0 k⟩
    let W := c.target ∩ c.symm ⁻¹' (U : Set G.limit.rS.carrier)
    have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
      (isOpen_extChartAt_target q) U.isOpen
    have hs : Qe ℝ ∞
        (fun y => azQ (G.embedding k) q a b (t, y)) W :=
      (l1W P (G.exhaustion.af7 k)
        U ⟨G.limit.base, G.exhaustion.aKG k⟩ (G.embedding k) q a b).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hk.1 (mem_singleton t), hy⟩)
    intro x hx
    exact hs.contDiffAt (hW.mem_nhds ⟨hKt hx, hk.2.1 (mem_image_of_mem c.symm hx)⟩)
  · intro m K hK hKt
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    filter_upwards [jVa P G hJ q m
      isCompact_singleton htJ hK hKt hepsilon] with k hk x hx
    simpa only [dist_eq_norm, norm_sub_rev] using hk.2.2 t (mem_singleton t) x hx a b
theorem ix5
    (q : G.limit.rS.carrier) (t : ℝ) (ht : t ∈ J) :
    aCh
      (fun k y => ContinuousLinearMap.a77
        (p := 2) (q := 2) (𝕜 := ℝ)
        (fun a b : Fin 3 => azQ (G.embedding k) q a b (t, y)))
      ((G.limit.flow.metric t).c7 (extChartAt (𝓡 3) q).symm)
      atTop (extChartAt (𝓡 3) q).target := by
  have h := xRc
    (fun a b => xRe P G q t ht a b)
  apply h.congr (fun _ _ _ => rfl)
  intro x _hx
  symm
  ext v w
  exact nD.jPh (L := G.limit) q t x v w
end xRd
theorem l2g
    {J : Set ℝ} {L : akC.{u} J} {H : uO.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set L.rS.carrier}
    (e : abI H L.rS origin scale I U) (hU : IsOpen U)
    (q : L.rS.carrier) (t : ℝ) (ht : t ∈ I) (x : E3)
    (hx : x ∈ (extChartAt (𝓡 3) q).target)
    (hxu : (extChartAt (𝓡 3) q).symm x ∈ U) :
    ContinuousLinearMap.a77 (p := 2) (q := 2) (𝕜 := ℝ)
        (fun a b : Fin 3 => azQ e q a b (t, x)) =
      fYy e q t ht x := by
  have heq : (fun a b : Fin 3 => azQ e q a b (t, x)) =
      (fun a b => fYy e q t ht x
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) := by
    funext a b
    exact (xNr e hU q t ht x hx hxu a b).symm
  rw [heq]
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.single] using
    ContinuousLinearMap.fU2
      (fYy e q t ht x)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xO3 (P : alX.{u})
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {C : l5.{u}}
    {base Q b t0 tau K : ℝ} (U : TopologicalSpace.Opens C.carrier)
    {V : Set C.carrier} (hV : IsOpen V) (hUV : (U : Set C.carrier) ⊆ V)
    (hne : (U : Set C.carrier).Nonempty)
    (hbase : base ∈ H.generalized.interval) (ht0 : 0 < t0)
    (kB : 0 < tau) (hb : b < -tau)
    (E : rJ F C base Q (Icc b 0) U)
    (e : abI H.generalized C base Q (Icc (-t0) 0) V)
    (hzero : ∀ (hE0 : 0 ∈ Icc b 0) (he0 : 0 ∈ Icc (-t0) 0), ∀ x ∈ U,
      E.forward 0 hE0 x = H.history.forward (base + 0 / Q)
        ((H.generalized.aXf _).mp ⟨e.forward 0 he0 x⟩)
        (e.forward 0 he0 x))
    (kq : ∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U,
      |(F.connection (base + s / Q)).iQ (E.forward s hs x)| ≤ K * Q) :
    ∃ A : bY 3 U (Icc (-tau) 0),
      (∀ s (hs : s ∈ Icc (-tau) 0) (x : U),
        (∀ v w : Qd (𝓡 3) x,
          (A.metric s).inner x v w = E.abL s ⟨hb.le.trans hs.1, hs.2⟩ x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)) ∧
        (A.connection s).aF x =
          (F.connection (base + s / Q)).aF
            (E.forward s ⟨hb.le.trans hs.1, hs.2⟩ x.val) / Q ∧
        (A.connection s).iQ x =
          (F.connection (base + s / Q)).iQ
            (E.forward s ⟨hb.le.trans hs.1, hs.2⟩ x.val) / Q) ∧
      (∀ s ∈ Icc (-tau) 0, ∀ x : U, |(A.connection s).iQ x| ≤ K) ∧
      (∀ s (_hs : s ∈ Icc (-tau) 0) (hs' : s ∈ Icc (-t0) 0) (x : U),
        ∀ v w : Qd (𝓡 3) x,
          (A.metric s).inner x v w = e.abL s hs' x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)) := by
  have cQ : Icc (0 : ℝ) 0 ⊆ Icc (-t0) 0 :=
    Icc_subset_Icc (neg_nonpos.mpr ht0.le) le_rfl
  let e0 := e.restrict cQ hUV
  have aMu : ∀ s (hs : s ∈ Icc (0 : ℝ) 0) (hs' : s ∈ Icc b 0), ∀ x ∈ U,
      E.forward s hs' x = H.history.forward (base + s / Q)
        ((H.generalized.aXf _).mp ⟨e0.forward s hs x⟩)
        (e0.forward s hs x) := by
    intro s hs hs' x hx
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst s
    exact hzero hs' (cQ hs) x hx
  obtain ⟨A, yA, hbound, _hfutureMetric⟩ :=
    xO4 P H U hne hbase kB hb E e0 aMu kq
  obtain ⟨x0, _hx0⟩ := hne
  have htime (s : ℝ) (hs : s ∈ Icc (-t0) 0) :
      base + s / Q ∈ H.generalized.interval :=
    (H.generalized.aXf _).mp ⟨e.forward s hs x0⟩
  obtain ⟨ep, hep, xO5⟩ := H.ecm C base Q
    (Icc (-t0) 0) V ordConnected_Icc hV htime e
  refine ⟨A, yA, hbound, ?_⟩
  intro s hs hs' x v w
  have hI : Icc s 0 ⊆ Icc b 0 := Icc_subset_Icc (hb.le.trans hs.1) le_rfl
  have hJ : Icc s 0 ⊆ Icc (-t0) 0 := Icc_subset_Icc hs'.1 le_rfl
  have yP : ∀ y ∈ (U : Set C.carrier) ∩ V,
      E.forward 0 (hI ⟨hs.2, le_rfl⟩) y = ep.forward 0 (hJ ⟨hs.2, le_rfl⟩) y := by
    intro y hy
    exact (hzero _ _ y hy.1).trans (hep 0 _ y hy.2).symm
  have heq := l10 E ep U.isOpen hV hs.2 hI hJ yP
    (show x.val ∈ (U : Set C.carrier) ∩ V from ⟨x.property, hUV x.property⟩)
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)
  exact ((yA s hs x).1 v w).trans
    (heq.trans (xO5 s hs' x.val (hUV x.property) _ _))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem ixx
    (P : alX.{u}) {F : kW.{u}}
    {J : Set ℝ} {T kappa r : ℝ}
    (ark : cBJ F J kappa)
    (x : (F.slice T).carrier) (hr : 0 < r) (byH : r ≤ F.parameters.epsilon)
    (e : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
      ((F.metric T).ball x r))
    (agZ : ∀ hs y, y ∈ (F.metric T).ball x r → HEq (e.forward 0 hs y) y)
    (kq : ∀ s hs y, y ∈ (F.metric T).ball x r →
      (F.connection (T + s / 1)).iQ (e.forward s hs y) ≤ r⁻¹ ^ 2)
    {s : ℝ} (hs : s ∈ Icc (-r ^ 2) 0) (iJ : -r ^ 2 / 8 ≤ s)
    (hJ : T + s / 1 ∈ J)
    (cRB : ¬ auT F (T + s / 1) (e.forward s hs x)) :
    ENNReal.ofReal ((kappa / 512) * r ^ 3) ≤
      m7 (F.metric T) ((F.metric T).ball x r) := by
  let q := r / 4
  let R := r / 2
  have hq : 0 < q := by dsimp only [q]; positivity
  have hR : 0 < R := half_pos hr
  have hqr : q < r := by dsimp only [q]; linarith only [hr]
  have hRr : R < r := half_lt_self hr
  have hquot : R / 2 = q := by dsimp only [R, q]; ring
  have xg : Real.exp (6 * r⁻¹ ^ 2 * (-s)) ≤ (2 : ℝ) ^ 2 := by
    have hcancel : r⁻¹ ^ 2 * r ^ 2 = 1 := by field_simp
    have hbound := mul_le_mul_of_nonneg_left
      (show -s ≤ r ^ 2 / 8 by linarith only [iJ])
      (show 0 ≤ 6 * r⁻¹ ^ 2 by positivity)
    have cya : 6 * r⁻¹ ^ 2 * (-s) ≤ 1 := by nlinarith only [hbound, hcancel]
    exact (Real.exp_le_exp.mpr cya).trans
      (Real.exp_one_lt_three.le.trans (by norm_num))
  let U : TopologicalSpace.Opens (F.slice T).carrier :=
    ⟨(F.metric T).ball x r, isOpen_Iio.preimage
      ((M36.cnk (F.metric T)).comp
        (continuous_const.prodMk continuous_id))⟩
  have hxU : x ∈ U := by
    change (F.metric T).edist x x < ENNReal.ofReal r
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hr
  have d7 := pEd P (neg_neg_of_pos (sq_pos_of_pos hr))
    (sq_nonneg r⁻¹) U ⟨x, hxU⟩ e agZ kq hs xg
  let D := rH.aWD e U.isOpen s hs
  have jG (y : (F.slice T).carrier) (hy : y ∈ D.source)
      (v : Qd (𝓡 3) y) :
      (F.metric T).inner y v v ≤ (2 : ℝ) ^ 2 * (F.metric (T + s / 1)).inner (D y)
        (mfderiv (𝓡 3) (𝓡 3) D y v) (mfderiv (𝓡 3) (𝓡 3) D y v) := by
    simpa only [D, rH.aWD, rJ.abL, one_mul]
      using (d7 y hy v).1
  have j4 (y : (F.slice T).carrier) (hy : y ∈ D.source)
      (v : Qd (𝓡 3) y) :
      (F.metric (T + s / 1)).inner (D y)
        (mfderiv (𝓡 3) (𝓡 3) D y v) (mfderiv (𝓡 3) (𝓡 3) D y v) ≤
          (2 : ℝ) ^ 2 * (F.metric T).inner y v v := by
    simpa only [D, rH.aWD, rJ.abL, one_mul]
      using (d7 y hy v).2
  have hT : T ∈ F.vO := by
    simpa only [zero_div, add_zero] using
      e.afN (mem_image_of_mem _ (show (0 : ℝ) ∈ Icc (-r ^ 2) 0 from
        ⟨neg_nonpos.mpr (sq_nonneg r), le_rfl⟩))
  have hcompact : Qh (closure ((F.metric T).ball x R)) :=
    (F.aLV T hT).of_isClosed_subset isClosed_closure (subset_univ _)
  have hsource : closure ((F.metric T).ball x R) ⊆ D.source :=
    (F.metric T).lOo x hr hRr
  have hcover := lVm (F.metric T) (F.metric (T + s / 1))
    D (by norm_num : (0 : ℝ) < 2) jG x hR hcompact hsource
  rw [hquot] at hcover
  let V := (F.metric (T + s / 1)).ball (e.forward s hs x) q
  have hV : V ⊆ e.forward s hs '' (U : Set (F.slice T).carrier) :=
    hcover.trans (image_mono (subset_closure.trans hsource))
  have hrange : ∀ u ∈ Icc (-q ^ 2) 0, s + 1 * u ∈ Icc (-r ^ 2) 0 := by
    intro u hu
    dsimp only [q] at hu
    constructor <;> nlinarith only [hu.1, hu.2, iJ, hs.2, sq_nonneg r]
  obtain ⟨d, iuO, iuP⟩ := jSL e U.isOpen s hs hrange V hV kq
  have af3 : r⁻¹ ^ 2 ≤ q⁻¹ ^ 2 := pow_le_pow_left₀ (inv_pos.mpr hr).le
    ((inv_le_inv₀ hr hq).mpr hqr.le) 2
  have z9 := ark (T + s / 1) hJ (e.afN (mem_image_of_mem _ hs))
    (e.forward s hs x) cRB q hq (hqr.le.trans byH) d iuO
      (fun u hu y hy => (iuP u hu y hy).trans af3)
  have acM := pEe (F.metric T) (F.metric (T + s / 1))
    D (by norm_num : (0 : ℝ) < 2) jG j4 x hR hcompact hsource
  rw [hquot] at acM
  have hball : (F.metric T).ball x R ⊆ (F.metric T).ball x r :=
    subset_closure.trans hsource
  have hbound := z9.trans (acM.trans (mul_le_mul' le_rfl (measure_mono hball)))
  have hcancel : ENNReal.ofReal (1 / 8 : ℝ) * ENNReal.ofReal (2 : ℝ) ^ 3 = 1 := by
    rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    norm_num
  calc
    ENNReal.ofReal ((kappa / 512) * r ^ 3) =
        ENNReal.ofReal (1 / 8 : ℝ) * ENNReal.ofReal (kappa * q ^ 3) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      congr 1
      dsimp only [q]
      ring
    _ ≤ ENNReal.ofReal (1 / 8 : ℝ) * (ENNReal.ofReal (2 : ℝ) ^ 3 *
        m7 (F.metric T) ((F.metric T).ball x r)) :=
      mul_le_mul_right hbound _
    _ = _ := by rw [← mul_assoc, hcancel, one_mul]
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xIN
    (hC : kD.{u})
    {F : kW.{u}} {W : al9 F}
    (R : cnN W)
    {J : Set ℝ} (a5O : aIo F J)
    {T b S : ℝ} (hb : b < 0)
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hcompact : Qh (U : Set (F.slice T).carrier))
    (hconnected : IsConnected (U : Set (F.slice T).carrier)) (x0 : U)
    (e : rJ F (F.slice T) T 1 (Icc b 0) U)
    (ahM : Icc (T + b) T ⊆ R.history.generalized.interval)
    (agZ : ∀ h z, z ∈ U → HEq (e.forward 0 h z) z)
    (hT : T ∈ R.history.generalized.interval)
    (center : (R.history.generalized.slice T).carrier)
    (hcenter : R.history.history.forward T hT center = x0.val)
    (l0g : T + b / 1 ∈ J) (ahL : T + b / 1 ∈ F.lG)
    [Nonempty (F.slice (T + b / 1)).carrier]
    {i : Fin (F.event (T + b / 1) ahL).w6}
    (kS : (connectedComponent (e.forward b ⟨le_rfl, hb.le⟩ x0.val) ∩
      ((F.event (T + b / 1) ahL).caps i).carrier).Nonempty)
    {endpoint : R.geometry.toacL.Point}
    (path : zH R.geometry.toacL T 0 S
      ((R.geometry.ag2 T).identification center).val endpoint)
    {tau : ℝ} (kB : tau ∈ Ioc 0 S) (aeP : T - tau < T + b / 1) :
    ¬ cJ7 R.history.history (path.curve tau) := by
  intro mo
  let B := T + b / 1
  let E := F.event B ahL
  have hBT : B < T := by dsimp [B]; simp only [div_one]; linarith
  let gamma : ℝ → R.history.generalized.point := fun t => path.curve (T - t)
  have hmaps : MapsTo (fun t : ℝ => T - t) (Icc (T - tau) T) (Icc 0 S) := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1, kB.2]⟩
  have hcont : Qm gamma (Icc (T - tau) T) := path.bqM.comp
    (continuous_const.sub continuous_id).continuousOn hmaps
  have lB : ∀ t ∈ Icc (T - tau) T, (gamma t).1 = t := by
    intro t ht
    have h : (path.curve (T - t)).1 = T - (T - t) := path.ay6 (T - t) (hmaps ht)
    simpa only [gamma, sub_sub_cancel] using h
  have a5y : B ∈ Icc (T - tau) T := ⟨aeP.le, hBT.le⟩
  obtain ⟨q, x, pL4, hpoint, _⟩ := pLV
    R.history.generalized gamma hcont a5y (lB B a5y)
  have fnz : gamma B ∈ c2W R.history.generalized ⟨q, x⟩ :=
    ⟨(⟨B, pL4⟩, x), ⟨mem_univ _, mem_connectedComponent⟩, hpoint.symm⟩
  have fYl : ContinuousAt gamma B := (hcont B a5y).continuousAt
    (Icc_mem_nhds aeP hBT)
  have iJ : {t | gamma t ∈ c2W R.history.generalized ⟨q, x⟩} ∈ 𝓝 B :=
    fYl ((jUJ R.history.generalized ⟨q, x⟩).mem_nhds fnz)
  obtain ⟨l, r, ⟨hlB, hBr⟩, agg⟩ := mem_nhds_iff_exists_Ioo_subset.mp iJ
  obtain ⟨v, cZk, hvB⟩ := exists_between
    (max_lt aeP (max_lt E.ag9 hlB))
  have d5x : T - tau < v := (le_max_left _ _).trans_lt cZk
  have l0x : E.kQ < v :=
    (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt cZk)
  have hlv : l < v := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt cZk)
  have chM : v ∈ Icc (T - tau) T := ⟨d5x.le, hvB.le.trans hBT.le⟩
  have bJC : gamma v ∈ c2W R.history.generalized ⟨q, x⟩ :=
    agg ⟨hlv, hvB.trans hBr⟩
  have hpv : cJ7 R.history.history (gamma v) :=
    l0o R path (hmaps chM) ⟨kB.1.le, kB.2⟩
      (by linarith) mo
  obtain ⟨cgu, dUT⟩ := pLW R.history.history
    q x (lB v chM) bJC hpv
  obtain ⟨top, dxS, _htopT, hfree⟩ := rH.dpK F
    (F.aiI ahL) hBT
  obtain ⟨w, hBw, exw⟩ := exists_between (lt_min hBr (lt_min hBT dxS))
  have hwr : w < r := exw.trans_le (min_le_left _ _)
  have hwT : w < T := (exw.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have fYm : w < top := (exw.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have chQ : w ∈ Icc (T - tau) T := ⟨aeP.le.trans hBw.le, hwT.le⟩
  have exx : gamma w ∈ c2W R.history.generalized ⟨q, x⟩ :=
    agg ⟨hlB.trans hBw, hwr⟩
  have pL5 : (path.curve (T - w)).1 = w := lB w chQ
  have pL6 : (path.curve (T - w)).1 ∈ R.history.generalized.interval := by
    rw [pL5]
    apply ahM
    exact ⟨by simpa only [B, div_one] using hBw.le, hwT.le⟩
  have ihQ : b < -(T - w) := by
    change T + b / 1 < w at hBw
    simp only [div_one] at hBw
    linarith
  obtain ⟨s, hs, z, hsa, aar⟩ := pLX R U hcompact e
    ahM agZ hT center x0 hcenter path (hmaps chQ) ihQ pL6
  have hsw : T + s / 1 = w := by rw [hsa]; ring
  have xIO : s ∈ Ioc b 0 := ⟨by rw [hsa]; exact ihQ, hs.2⟩
  obtain ⟨dqL, hpost⟩ := xIP R.history.history
    U hcompact hconnected e q x exx hs (pL5.trans hsw.symm)
      pL6 z.property aar
  have xIQ : Disjoint F.lG (Ioc B w) :=
    hfree.mono_right (Ioc_subset_Ioc le_rfl fYm.le)
  have xIR : Disjoint F.lG (Ioc (T + b / 1) (T + s / 1)) := by
    simpa only [hsw] using xIQ
  exact xIw hC R.history.history a5O U hcompact
    hconnected x0 e hb l0g ahL kS q x pL4
      ⟨v, ⟨l0x.le, hvB⟩⟩ cgu xIO dqL xIR hpost dUT
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xIE
    (hC : kD.{u})
    {F : kW.{u}} {W : al9 F}
    (R : cnN W)
    {J : Set ℝ} (a5O : aIo F J)
    {T S : ℝ} (hTJ : T ∈ J) (cnz : T ∈ F.lG)
    [Nonempty (F.slice T).carrier]
    (hT : T ∈ R.history.generalized.interval)
    (center : (R.history.generalized.slice T).carrier)
    {i : Fin (F.event T cnz).w6}
    (kS : (connectedComponent (R.history.history.forward T hT center) ∩
      ((F.event T cnz).caps i).carrier).Nonempty)
    {endpoint : R.geometry.toacL.Point}
    (path : zH R.geometry.toacL T 0 S
      ((R.geometry.ag2 T).identification center).val endpoint)
    {tau : ℝ} (kB : tau ∈ Ioc 0 S) :
    ¬ cJ7 R.history.history (path.curve tau) := by
  intro mo
  let gamma : ℝ → R.history.generalized.point := fun t => path.curve (T - t)
  have hmaps : MapsTo (fun t : ℝ => T - t) (Icc (T - tau) T) (Icc 0 S) := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1, kB.2]⟩
  have hcont : Qm gamma (Icc (T - tau) T) := path.bqM.comp
    (continuous_const.sub continuous_id).continuousOn hmaps
  have lB : ∀ t ∈ Icc (T - tau) T, (gamma t).1 = t := by
    intro t ht
    have h : (path.curve (T - t)).1 = T - (T - t) := path.ay6 (T - t) (hmaps ht)
    simpa only [gamma, sub_sub_cancel] using h
  have cY9 : T ∈ Icc (T - tau) T := ⟨by linarith [kB.1], le_rfl⟩
  obtain ⟨q, x, exn, hpoint, _⟩ := pLV
    R.history.generalized gamma hcont cY9 (lB T cY9)
  have yP : gamma T = (⟨T, center⟩ : R.history.generalized.point) := by
    change path.curve (T - T) = _
    rw [sub_self, path.aTy]
    exact (R.geometry.ag2 T).b5T center
  have hx : (R.history.generalized.box q).forward T exn x = center := by
    exact eq_of_heq (Sigma.mk.inj (hpoint.symm.trans yP)).2
  have xIF : (connectedComponent
      (R.history.history.forward T (ba0 R.history.generalized q exn)
        ((R.history.generalized.box q).forward T exn x)) ∩
      ((F.event T cnz).caps i).carrier).Nonempty := by
    rw [hx]
    exact kS
  have d2n : gamma T ∈ c2W R.history.generalized ⟨q, x⟩ :=
    ⟨(⟨T, exn⟩, x), ⟨mem_univ _, mem_connectedComponent⟩, hpoint.symm⟩
  have hlim : Tendsto gamma (𝓝[<] T) (𝓝 (gamma T)) :=
    ((hcont T cY9).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE (by linarith [kB.1] : T - tau < T))).mono Iio_subset_Iic_self
  have iJ : ∀ᶠ v in 𝓝[<] T, gamma v ∈
      c2W R.history.generalized ⟨q, x⟩ :=
    hlim ((jUJ R.history.generalized ⟨q, x⟩).mem_nhds d2n)
  have hleft : max (T - tau) (F.event T cnz).kQ < T :=
    max_lt (by linarith [kB.1]) (F.event T cnz).ag9
  have xIG : ∀ᶠ v in 𝓝[<] T,
      v ∈ Ioo (max (T - tau) (F.event T cnz).kQ) T := Ioo_mem_nhdsLT hleft
  obtain ⟨v, hv, bJC⟩ := (xIG.and iJ).exists
  have d5x : T - tau < v := (le_max_left _ _).trans_lt hv.1
  have l0x : (F.event T cnz).kQ < v := (le_max_right _ _).trans_lt hv.1
  have chM : v ∈ Icc (T - tau) T := ⟨d5x.le, hv.2.le⟩
  have hpv : cJ7 R.history.history (gamma v) :=
    l0o R path (hmaps chM) ⟨kB.1.le, kB.2⟩
      (by linarith) mo
  obtain ⟨cgu, dUT⟩ := pLW R.history.history
    q x (lB v chM) bJC hpv
  exact pLI hC R.history.history a5O hTJ cnz
    q x exn ⟨v, ⟨l0x.le, hv.2⟩⟩ cgu xIF dUT
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je
theorem l0O
    (j5 : aaM.{u} 3)
    (acC : avd.{u} 3)
    (bPo : cAx.{u} 3)
    (cH9 : b1b.{u} 3)
    {l0 V : ℝ} (Q : bvJ.{u} 3 1 l0 V)
    {F : kW.{u}} {T a tau r : ℝ} (ha : a < 0)
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    [CompactSpace U] [Qi U]
    (e : rJ F (F.slice T) T 1 (Icc a 0) U)
    (he : ∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y)
    (G : bY 3 U (Icc (T + a) T))
    (d7 : ∀ s (hs : s ∈ Icc a 0) (y : U) (v w : Qd (𝓡 3) y),
      (F.metric (T + s / 1)).inner (e.forward s hs y.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) =
          (G.metric (T + s / 1)).inner y v w)
    (hnorm : ∀ s (hs : s ∈ Icc a 0) (y : U),
      (G.connection (T + s / 1)).iQ y =
        (F.connection (T + s / 1)).iQ (e.forward s hs y.val))
    (x : U) (exu : tau < -a) (hlo : 3 * (-a) / 4 ≤ tau)
    (E : Set U) (hE : IsOpen E)
    (cb4 : ∀ y ∈ E, aat G T x y tau ≤ l0)
    (z9 : ENNReal.ofReal (V * Real.sqrt (-a) ^ 3) ≤
      m7 (G.metric (T - tau)) E)
    (hr : 0 < r) (hsize : r ^ 2 ≤ 8 * (-a))
    (test : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
      ((F.metric T).ball x.val r))
    (agZ : ∀ hs y, y ∈ (F.metric T).ball x.val r → HEq (test.forward 0 hs y) y)
    (kq : ∀ s (hs : s ∈ Icc (-r ^ 2) 0), ∀ y ∈ (F.metric T).ball x.val r,
      (F.connection (T + s / 1)).iQ (test.forward s hs y) ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal ((Q.kappa / 64) * r ^ 3) ≤
      m7 (F.metric T) ((F.metric T).ball x.val r) := by
  have yP := gHF U e ⟨ha.le, le_rfl⟩ he G
    (d7 0 ⟨ha.le, le_rfl⟩)
  have hball := pL2 U (G.metric T) (F.metric T) yP x r
  have fTG : ∀ t ∈ Icc (T + a) T, T - r ^ 2 ≤ t →
      ∀ y ∈ (G.metric T).ball x r, (G.connection t).iQ y ≤ r⁻¹ ^ 2 := by
    intro t ht htr y hy
    have hs : t - T ∈ Icc a 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have fYj : t - T ∈ Icc (-r ^ 2) 0 := ⟨by linarith, hs.2⟩
    have hI : Icc (t - T) 0 ⊆ Icc a 0 := Icc_subset_Icc hs.1 le_rfl
    have hJ : Icc (t - T) 0 ⊆ Icc (-r ^ 2) 0 := Icc_subset_Icc fYj.1 le_rfl
    have fYk : y.val ∈ (F.metric T).ball x.val r := hball ⟨y, hy, rfl⟩
    have hagree : e.forward (t - T) hs y.val = test.forward (t - T) fYj y.val :=
      fXl e test hs.2 hI hJ y.val y.property y.val fYk
        (eq_of_heq ((he _ y.val y.property).trans (agZ _ y.val fYk).symm))
    have hc : T + (t - T) / 1 = t := by simp
    have hn : (G.connection t).iQ y =
        (F.connection (T + (t - T) / 1)).iQ (e.forward (t - T) hs y.val) :=
      (congrArg (fun s => (G.connection s).iQ y) hc).symm.trans
        (hnorm (t - T) hs y)
    rw [hn, hagree]
    exact kq (t - T) fYj y.val fYk
  have aoM : T - (T + a) = -a := by ring
  have hv := xJm j5 acC bPo cH9 Q
    (by linarith : T + a < T) G x (by rwa [aoM]) (by rwa [aoM])
    E hE cb4 (by rwa [aoM]) hr (by rwa [aoM]) fTG
  exact hv.trans (pL3 U (G.metric T) (F.metric T) yP x r)
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem xJ9
    (e : rJ F C origin scale I U) {x : C.carrier} (hx : x ∈ U)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (j6 : ¬ auT F (origin + b / scale) (e.forward b hb x)) :
    ¬ auT F (origin + a / scale) (e.forward a ha x) := by
  intro hpos
  exact j6 (wI.iuZ e hx ha hb hab hpos)
theorem pMy
    (hC : kD.{u}) {J : Set ℝ}
    (a5O : aIo F J)
    (e : rJ F C origin scale I U) {x : C.carrier} (hx : x ∈ U)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    (hTJ : origin + b / scale ∈ J)
    (hT : origin + b / scale ∈ F.lG)
    [Nonempty (F.slice (origin + b / scale)).carrier]
    {i : Fin (F.event (origin + b / scale) hT).w6}
    (kS : (connectedComponent (e.forward b hb x) ∩
      ((F.event (origin + b / scale) hT).caps i).carrier).Nonempty) :
    ¬ auT F (origin + a / scale) (e.forward a ha x) := by
  let E := F.event (origin + b / scale) hT
  have hpre : scale * (E.kQ - origin) < b := by
    have h := (lt_div_iff₀ e.iO).mp
      (show E.kQ - origin < b / scale by linarith [E.ag9])
    nlinarith
  obtain ⟨c, hc, hcb⟩ := exists_between (max_lt hab hpre)
  have hac : a < c := (le_max_left _ _).trans_lt hc
  have hpc : scale * (E.kQ - origin) < c := (le_max_right _ _).trans_lt hc
  have hcI : c ∈ I := e.aJd.out ha hb ⟨hac.le, hcb.le⟩
  have hv : origin + c / scale ∈ Ico E.kQ (origin + b / scale) := by
    constructor
    · have h := (le_div_iff₀ e.iO).mpr
        (show (E.kQ - origin) * scale ≤ c by nlinarith)
      linarith
    · have h := (div_lt_div_iff_of_pos_right e.iO).mpr hcb
      linarith
  let q := (E.abr ⟨origin + c / scale, hv⟩).symm (e.forward c hcI x)
  have ana : q ∈ E.acu :=
    interior_subset (e.aVR b hb hT c hcI hv x hx)
  have aGe : E.abT.map q = e.forward b hb x :=
    e.aY5 b hb hT c hcI hv x hx
  have ao4 : e.forward c hcI x = E.abr ⟨origin + c / scale, hv⟩ q :=
    ((E.abr ⟨origin + c / scale, hv⟩).apply_symm_apply _).symm
  apply aKp.xnq
    hC F a5O hTJ hT e hx ha hcI hac.le hv q ao4 ana
  rwa [aGe]
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
theorem xpz
    {M : Type u} {N : Type v} [Qb M] [Qb N]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qc (Qa ℝ (Fin 3)) N]
    [Qf (𝓡 3) ∞ M] [Qf (𝓡 3) ∞ N]
    {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
    (D : aO g) (E : aO h)
    (projection : N → M) (hcover : IsCoveringMap projection)
    (hlocal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ projection)
    (d7 : ∀ x v w, h.inner x v w = g.inner (projection x)
      (mfderiv (𝓡 3) (𝓡 3) projection x v)
      (mfderiv (𝓡 3) (𝓡 3) projection x w))
    (b9 : d9 g) (cQ : b9.epsilon ≤ 1 / 200)
    (bP7 : aZ) (p0 : N)
    (hp0 : projection p0 = b9.cO (bP7, 0)) :
    ∃ F : aZ → N,
      ContMDiff (𝓡 2) (𝓡 3) ∞ F ∧ F bP7 = p0 ∧
      (∀ theta, projection (F theta) = b9.cO (theta, 0)) ∧
      Qh (range F) ∧ (range F).Nonempty ∧
      ∀ theta, ∃ a b : Qd (𝓡 2) theta,
        0 < E.jW (F theta)
          (mfderiv (𝓡 2) (𝓡 3) F theta a) (mfderiv (𝓡 2) (𝓡 3) F theta b)
          (mfderiv (𝓡 2) (𝓡 3) F theta a) (mfderiv (𝓡 2) (𝓡 3) F theta b) := by
  let : SimplyConnectedSpace aZ :=
    PoincareMT.Proofs.M02.c2N
      (E := EuclideanSpace ℝ (Fin 3)) (by simp)
  let : LocallyPathConnectedSpace aZ :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 2)) aZ
  obtain ⟨F, hF, hF0, r8, hderiv⟩ := xpv
    hcover hlocal (fun theta => b9.cO (theta, 0))
    (xpE b9).1 bP7 p0 hp0
  refine ⟨F, hF, hF0, r8, isCompact_range hF.continuous,
    ⟨F bP7, mem_range_self bP7⟩, ?_⟩
  intro theta
  obtain ⟨a, b, hab⟩ := xoA D b9 cQ theta
  refine ⟨a, b, ?_⟩
  rw [E.bdj D isOpen_univ hlocal.contMDiff.contMDiffOn
    (fun x _ v w => d7 x v w) (mem_univ (F theta))]
  have ha := congrArg (fun L => L a) (hderiv theta)
  have hb := congrArg (fun L => L b) (hderiv theta)
  simp only [ContinuousLinearMap.comp_apply] at ha hb
  rw [ha, hb]
  let va : Qa ℝ (Fin 3) :=
    mfderiv (𝓡 2) (𝓡 3) (fun theta => b9.cO (theta, 0)) theta a
  let vb : Qa ℝ (Fin 3) :=
    mfderiv (𝓡 2) (𝓡 3) (fun theta => b9.cO (theta, 0)) theta b
  have heq := congrArg (fun x : M => D.jW x va vb va vb) (r8 theta)
  exact heq.symm ▸ hab
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xpf
    (S : ℕ → kW.{u}) (C : ℕ → l5.{u})
    (b Q tau : ℕ → ℝ) (kB : ∀ k, 0 < tau k)
    (V : ∀ k, TopologicalSpace.Opens (C k).carrier) (q : ∀ k, V k)
    (e : ∀ k, rJ (S k) (C k) (b k) (Q k) (Icc (-tau k) 0) (V k))
    (F : ∀ k, bY 3 (V k) (Icc (-tau k) 0))
    (d7 : ∀ k (s : ℝ) (hs : s ∈ Icc (-tau k) 0) (y : V k)
      (v w : Qd (𝓡 3) y),
      ((F k).metric s).inner y v w = (e k).abL s hs y.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V k → (C k).carrier) y v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V k → (C k).carrier) y w))
    {X : Type v} [Qb X] [Qc E X] [Qf (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 X)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (hcover : (⋃ k, U k) = univ)
    (phi : ∀ k, Qs (𝓡 3) (𝓡 3) X (V k) ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ℕ → Qs (𝓡 3) (𝓡 3) X E ∞)
    (nQ : ∀ i m K, Qh K → K ⊆ (c i).target → Qj
      (fun k => iteratedFDeriv ℝ m
        (((F k).metric 0).c7 (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop K) :
    ∃ s : ℕ → ℝ, ∃ hs : ∀ k, s k ∈ Ioo (-tau k) 0,
      Tendsto s atTop (𝓝 0) ∧
      (∀ k, b k + s k / Q k ∈ Ico 0 (b k) ∧
        b k + s k / Q k ∈ (S k).vO) ∧
      ∃ psi : ∀ k, Qs (𝓡 3) (𝓡 3)
          X ((S k).slice (b k + s k / Q k)).carrier ∞,
        (∀ k, (psi k).source = U k) ∧
        (∀ k x, psi k x = (e k).forward (s k) ⟨(hs k).1.le, (hs k).2.le⟩ (phi k x).val) ∧
        ∀ i m K, Qh K → K ⊆ (c i).target → Qj
          (fun k => iteratedFDeriv ℝ m
            ((ac3 ((S k).metric (b k + s k / Q k)) (Q k)
              (e k).iO).c7 (psi k ∘ (c i).symm)))
          (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop K := by
  classical
  obtain ⟨s, hs, hs0, qO⟩ := xpg
    tau kB F g U hU hmono hcover phi hsource c nQ
  have cHQ (k : ℕ) : s k ∈ Icc (-tau k) 0 := ⟨(hs k).1.le, (hs k).2.le⟩
  choose oF pFu xph xpi using fun k =>
    xo1 (V k) (e k) (s k) (cHQ k)
      (q k) ((F k).metric (s k)) (d7 k (s k) (cHQ k))
  let psi (k : ℕ) := (phi k).trans (oF k)
  have iu6 (k : ℕ) : (psi k).source = U k :=
    (xo2 (phi k) (oF k) (pFu k)).trans
      (hsource k)
  refine ⟨s, hs, hs0, ?_, psi, iu6, ?_, ?_⟩
  · intro k
    have hdomain : b k + s k / Q k ∈ (S k).vO :=
      (e k).afN (mem_image_of_mem _ (cHQ k))
    have abH : s k / Q k < 0 := div_neg_of_neg_of_pos (hs k).2 (e k).iO
    exact ⟨⟨(S k).ao7 hdomain, by linarith⟩, hdomain⟩
  · intro k x
    exact xph k (phi k x)
  · intro i m K hK aWm
    have ewX := (gHk U hU hmono hcover phi
      hsource (c i) hK aWm).2
    apply (qO i m K hK aWm).congr
    filter_upwards [ewX] with k hk x hx
    exact (xo3 ((F k).metric (s k))
      (ac3 ((S k).metric (b k + s k / Q k)) (Q k) (e k).iO)
      (phi k) (oF k) (pFu k) (xpi k) (c i) m (hk hx)).symm
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
variable {α : Type v} (l : Filter α) (M : α → Type u)
  [∀ k, Qb (M k)] [∀ k, Qc E (M k)]
  [∀ k, Qf (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)]
  [∀ k, SecondCountableTopology (M k)]
theorem xsp
    (P : kD.{u})
    {τ R H ρ : ℝ} (hτ : 0 < τ) (hH : 0 < H) (hρ : 0 < ρ)
    (hρR : 2 * ρ < R)
    (cQ : ∀ s : ℝ, |s| ≤ 2 * ρ →
      (H * s ^ 2) * Real.exp (max 1 (H * s ^ 2)) ≤ 3)
    (F : ∀ k, bY 3 (M k) (Icc (-τ) 0))
    (C : ∀ k, bm7 ((F k).metric 0) R)
    (hG4 : ∀ᶠ k in l, ∀ t ∈ Icc (-τ) 0,
      ∀ y ∈ (C k).chart '' Metric.ball 0 R,
        ((F k).connection t).iQ y ≤ H)
    (b2p : α → ℝ × E → V)
    (adD : ∀ᶠ k in l, EqOn (b2p k)
      (fun p : ℝ × E => ((F k).metric p.1).c7 (C k).chart p.2)
      (Ioo (-τ) 0 ×ˢ Metric.ball 0 R))
    {K : Set E} (hK : K ⊆ Metric.closedBall 0 ρ) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in l,
      ∀ t ∈ Ioo (-(τ / 2)) 0, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (b2p k) (t, x)‖ ≤ B := by
  exact xsq l M P hτ hH hρ hρR
    cQ F C hG4 b2p adD hK m
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
theorem xs6
    {S : kW.{u}} {C : l5.{u}} {b Q τ : ℝ}
    (U : TopologicalSpace.Opens C.carrier) (p0 : U)
    (e : rJ S C b Q (Icc (-τ) 0) U)
    (h0 : (0 : ℝ) ∈ Icc (-τ) 0) (F : bY 3 U (Icc (-τ) 0))
    (d7 : ∀ (x : U) (v w : TangentSpace (𝓡 3) x),
      (F.metric 0).inner x v w = e.abL 0 h0 x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w))
    (hnorm : ∀ x : U, (F.connection 0).iQ x =
      (S.connection (b + 0 / Q)).iQ (e.forward 0 h0 x.val) / Q)
    {A R r K v : ℝ} (hK : 0 ≤ K) (hA : 0 < A) (hr : 0 < r) (hv : 0 < v)
    (hAR : A ≤ R) (hAr : A + r ≤ R) :
    let j := bXS U p0 e h0
    (S.metric b).ball (j p0) (6 * R / Real.sqrt Q) ⊆ range (fun x : U => j x) →
    (∀ z ∈ (S.metric b).ball (j p0) (5 * R / Real.sqrt Q),
      (S.connection b).iQ z ≤ K * Q) →
    ENNReal.ofReal (v / Real.sqrt Q ^ 3) ≤
      m7 (S.metric b) ((S.metric b).ball (j p0) (r / Real.sqrt Q)) →
    let ρ := RiemannianMetric.bz2 3 K R v
    0 < ρ ∧ ρ < R ∧ ∀ p ∈ (F.metric 0).ball p0 A,
      ∃ chart : bm7 (F.metric 0) ρ, chart.centre = p ∧
        ∀ s : ℝ, 0 < s → s ≤ R →
          0 < RiemannianMetric.cza 3 K R v s ∧
          ENNReal.ofReal (RiemannianMetric.cza 3 K R v s) ≤
            m7 (F.metric 0) ((F.metric 0).ball p s) ∧
          m7 (F.metric 0) ((F.metric 0).ball p s) < ⊤ ∧
          m7 (F.metric 0) ((F.metric 0).ball p s) =
            ENNReal.ofReal (Real.sqrt Q ^ 3) * m7 (S.metric b)
              ((S.metric b).ball (j p) (s / Real.sqrt Q)) := by
  let j := bXS U p0 e h0
  change (S.metric b).ball (j p0) (6 * R / Real.sqrt Q) ⊆
      range (fun x : U => j x) →
    (∀ z ∈ (S.metric b).ball (j p0) (5 * R / Real.sqrt Q),
      (S.connection b).iQ z ≤ K * Q) →
    ENNReal.ofReal (v / Real.sqrt Q ^ 3) ≤
      m7 (S.metric b)
        ((S.metric b).ball (j p0) (r / Real.sqrt Q)) →
    let ρ := RiemannianMetric.bz2 3 K R v
    0 < ρ ∧ ρ < R ∧ ∀ p ∈ (F.metric 0).ball p0 A,
      ∃ chart : bm7 (F.metric 0) ρ, chart.centre = p ∧
        ∀ s : ℝ, 0 < s → s ≤ R →
          0 < RiemannianMetric.cza 3 K R v s ∧
          ENNReal.ofReal (RiemannianMetric.cza 3 K R v s) ≤
            m7 (F.metric 0) ((F.metric 0).ball p s) ∧
          m7 (F.metric 0) ((F.metric 0).ball p s) < ⊤ ∧
          m7 (F.metric 0) ((F.metric 0).ball p s) =
            ENNReal.ofReal (Real.sqrt Q ^ 3) * m7 (S.metric b)
              ((S.metric b).ball (j p) (s / Real.sqrt Q))
  intro hcover kq hvol
  have hj := fmT U p0 e h0
  have hm := jTg U p0 e h0 F d7 hnorm
  have hR : 0 < R := hA.trans_le hAR
  have hb : b ∈ S.vO := by
    simpa only [zero_div, add_zero] using e.afN ⟨0, h0, rfl⟩
  have hc := pGB (F.metric 0) (F.connection 0)
    (S.metric b) (S.connection b) j hj.1 e.iO hR (by linarith : r ≤ R)
    hm.1 hm.2 p0 (S.aLV b hb) (hj.2.1.symm ▸ hcover) kq hvol
  have hp0 : p0 ∈ (F.metric 0).ball p0 A := by
    change (F.metric 0).edist p0 p0 < ENNReal.ofReal A
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hA
  have fO := pGG (F.metric 0) (F.connection 0) p0 p0
    hK hA hr hv hAR hAr hp0 hc.1 hc.2.1 hc.2.2
  refine ⟨fO.1, fO.2.1, ?_⟩
  intro p hp
  obtain ⟨_, _, chart, bS1⟩ :=
    pGG (F.metric 0) (F.connection 0) p0 p
      hK hA hr hv hAR hAr hp hc.1 hc.2.1 hc.2.2
  refine ⟨chart, bS1, ?_⟩
  intro s hs hsR
  have z9 := xtc (F.metric 0) (F.connection 0) p0 p
    hK hA hr hv hAR hAr hp hc.1 hc.2.1 hc.2.2 hs hsR
  refine ⟨z9.1, z9.2.1, z9.2.2, ?_⟩
  let h : RiemannianMetric 3 (S.slice b).carrier := M13.ado (S.metric b) Q e.iO
  have hm' (x : U) (v w : TangentSpace (𝓡 3) x) :
      (F.metric 0).inner x v w = h.inner (j x)
        (mfderiv (𝓡 3) (𝓡 3) j x v) (mfderiv (𝓡 3) (𝓡 3) j x w) := hm.1 x v w
  have asK : h.ball (j p0) (6 * R) ⊆ j.target := by
    rw [eUQ, hj.2.1]
    exact hcover
  apply xsQ (F.metric 0) (S.metric b) j hj.1
    e.iO hm.1 p s
  rw [← eUQ (S.metric b) e.iO (j p) s]
  intro z hz
  apply asK
  calc
    h.edist (j p0) z ≤ h.edist (j p0) (j p) + h.edist (j p) z :=
      M36.cuN h _ _ _
    _ < ENNReal.ofReal A + ENNReal.ofReal s := ENNReal.add_lt_add
      ((gHC (F.metric 0) h j hj.1 hm' p0 p).trans_lt hp) hz
    _ = ENNReal.ofReal (A + s) := (ENNReal.ofReal_add hA.le hs.le).symm
    _ ≤ ENNReal.ofReal (6 * R) := ENNReal.ofReal_le_ofReal (by linarith)
end PoincareMT.je
end
section
noncomputable section
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Topology BigOperators InnerProductSpace
namespace PoincareMT.aO
open abq aho.byV
variable {n : ℕ} {g h : RiemannianMetric n (Qa ℝ (Fin n))}
theorem yeV
    (Dg : aO g) (Dh : aO h)
    (x : Qa ℝ (Fin n)) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (eVI : epsilon ≤ 1 / 200)
    (hnormal : g.jd x = innerSL ℝ)
    (hzero : aaZ g.jd x = 0)
    (nQ : ∀ j : ℕ, j ≤ 2 → ∀ v : Fin (2 + j) → Qa ℝ (Fin n),
      |Dg.aaC (chY g h) j x v| ≤
        epsilon * ∏ i, ‖v i‖)
    (aeV : ∀ a b : Qa ℝ (Fin n),
      g.inner x a a = 1 → g.inner x b b = 1 → g.inner x a b = 0 →
        Dg.oH x a b = 1)
    (u v : Qa ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) :
    0 < Dh.jW x u v u v := by
  let H := chY g h
  let q := 3 * epsilon / (2 * (1 - epsilon))
  have fg3 : epsilon < 1 := by linarith
  have d7 (w : Qa ℝ (Fin n)) : |H x ![w, w]| ≤ epsilon * ‖w‖ ^ 2 := by
    have hj := nQ 0 (by omega) ![w, w]
    simpa [aaC, Fin.prod_univ_succ, pow_two, mul_assoc, H] using hj
  have fO (a b c : Qa ℝ (Fin n)) :
      |Dg.j7 H x ![a, b, c]| ≤ epsilon * ‖a‖ * ‖b‖ * ‖c‖ := by
    have hj := nQ 1 (by omega) ![a, b, c]
    simpa [aaC, Fin.prod_univ_succ, mul_assoc, H] using hj
  have kJ (a b c d : Qa ℝ (Fin n)) :
      |Dg.j7 (Dg.j7 H) x ![a, b, c, d]| ≤
        epsilon * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
    have hj := nQ 2 (by omega) ![a, b, c, d]
    simpa [aaC, Fin.prod_univ_succ, mul_assoc, H] using hj
  have yeW (a b : Qa ℝ (Fin n)) :
      ‖Dh.aeZ a b x‖ ≤ q * ‖a‖ * ‖b‖ :=
    Dg.yeT Dh x hepsilon fg3
      hnormal hzero d7 fO a b
  have hpair (a b c d : Qa ℝ (Fin n)) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
      (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
      |h.inner x (Dh.aeZ a b x) (Dh.aeZ c d x)| ≤
        (3 / 2 : ℝ) * epsilon * q := by
    have hp := Dg.pXu Dh x
      hzero fO a b (Dh.aeZ c d x)
    have hn := yeW c d
    simp only [ha, hb, hc, hd, mul_one] at hp hn
    exact hp.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have yeX := abs_le.mp (hpair u v v u hu hv hv hu)
  have yeY := abs_le.mp (hpair v v u u hv hv hu hu)
  have hcoeff (a b : Qa ℝ (Fin n)) : g.inner x a b = inner ℝ a b := by
    change g.jd x a b = _
    rw [hnormal]
    rfl
  have l8p : g.inner x u u = 1 := by rw [hcoeff, real_inner_self_eq_norm_sq, hu]; norm_num
  have l8q : g.inner x v v = 1 := by rw [hcoeff, real_inner_self_eq_norm_sq, hv]; norm_num
  have hguv : g.inner x u v = 0 := by rw [hcoeff, huv]
  have yeZ : g.inner x v u = 0 := by rw [g.symm, hguv]
  have hsec := Dg.cOk x 1 aeV
  have hRv : Dg.curvature x u v v = u := by
    apply (g.akx x).injective
    ext w
    change Dg.jW x u v w v = g.inner x u w
    rw [Dg.kId x 1 hsec]
    simp only [l8q, hguv, mul_one, mul_zero, sub_zero, one_mul]
  have hRu : Dg.curvature x u v u = -v := by
    apply (g.akx x).injective
    ext w
    change Dg.jW x u v w u = g.inner x (-v) w
    rw [Dg.kId x 1 hsec]
    simp only [yeZ, l8p, mul_zero, mul_one, zero_sub, one_mul, map_neg, neg_apply]
  have hR : Dg.jW x u v u v = 1 := by
    have hs := aeV u v l8p l8q hguv
    simpa [oH, l8p, l8q, hguv] using hs
  have hH₁ := abs_le.mp (d7 u)
  have hH₂ : -epsilon ≤ H x ![-v, v] ∧ H x ![-v, v] ≤ epsilon := by
    simpa [aaC, Fin.prod_univ_succ, H, hv] using
      abs_le.mp (nQ 0 (by omega) ![-v, v])
  have hS₁ := abs_le.mp (kJ u v v u)
  have hS₂ := abs_le.mp (kJ u u v v)
  have hS₃ := abs_le.mp (kJ v v u u)
  have hS₄ := abs_le.mp (kJ v u u v)
  simp only [hu, hv, one_pow, mul_one] at hH₁ hS₁ hS₂ hS₃ hS₄
  have oA := Dg.yeP Dh x u v u v hzero
  dsimp only at oA
  rw [hRv, hRu, hR] at oA
  have hq : q ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < 2 * (1 - epsilon))).mpr
    linarith
  have hεq : epsilon * q ≤ epsilon := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hq hepsilon
  nlinarith only [eVI, hεq, oA, hH₁.1, hH₂.2,
    hS₁.1, hS₂.2, hS₃.2, hS₄.1, yeX.1, yeY.2]
theorem ye1
    (D : aO h) (x : Qa ℝ (Fin n))
    (hpos : ∀ u v : Qa ℝ (Fin n),
      ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 → 0 < D.jW x u v u v)
    (u v : Qa ℝ (Fin n)) (hlin : LinearIndependent ℝ ![u, v]) :
    0 < D.jW x u v u v := by
  obtain ⟨a, b, c, d, hdet, hp, hq, hpq⟩ := dxl u v hlin
  have hpn : ‖a • u + b • v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hp
    nlinarith [norm_nonneg (a • u + b • v)]
  have hqn : ‖c • u + d • v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hq
    nlinarith [norm_nonneg (c • u + d • v)]
  have hnum : D.jW x (a • u + b • v) (c • u + d • v)
      (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) ^ 2 * D.jW x u v u v := by
    let u' : Qd (𝓡 n) x := u
    let v' : Qd (𝓡 n) x := v
    change D.jW x (a • u' + b • v') (c • u' + d • v')
      (a • u' + b • v') (c • u' + d • v') =
      (a * d - b * c) ^ 2 * D.jW x u' v' u' v'
    simp only [ceb, cki,
      cx2, b8Z,
      bnX, bxr,
      bN8, bst,
      cec, cGe]
    rw [awa, ayW,
      D.awa x v' u' u' v']
    ring
  have hh := hpos (a • u + b • v) (c • u + d • v) hpn hqn hpq
  rw [hnum] at hh
  exact pos_of_mul_pos_right hh (sq_nonneg _)
theorem yeU
    (Dg : aO g) (Dh : aO h)
    (x : Qa ℝ (Fin n)) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (eVI : epsilon ≤ 1 / 200)
    (hnormal : g.jd x = innerSL ℝ)
    (hzero : aaZ g.jd x = 0)
    (nQ : ∀ j : ℕ, j ≤ 2 → ∀ v : Fin (2 + j) → Qa ℝ (Fin n),
      |Dg.aaC (chY g h) j x v| ≤
        epsilon * ∏ i, ‖v i‖)
    (aeV : ∀ a b : Qa ℝ (Fin n),
      g.inner x a a = 1 → g.inner x b b = 1 → g.inner x a b = 0 →
        Dg.oH x a b = 1)
    (u v : Qa ℝ (Fin n)) (hlin : LinearIndependent ℝ ![u, v]) :
    0 < Dh.jW x u v u v :=
  Dh.ye1 x
    (Dg.yeV Dh x
      hepsilon eVI hnormal hzero nQ aeV) u v hlin
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M51.a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F0 : kW.{u}} {k : ℕ}
  (Q : a0S S N C F0 k)
theorem wDJ (n m : ℕ) (T : ℝ)
    (hTn : T ∈ (Q.flow n).lG) (hTm : T ∈ (Q.flow m).lG)
    [Nonempty ((Q.flow n).slice T).carrier] [Nonempty ((Q.flow m).slice T).carrier] :
    ((Q.flow m).event T hTm).kQ = ((Q.flow n).event T hTn).kQ := by
  let q := max n m
  have hnq : n ≤ q := le_max_left _ _
  have hmq : m ≤ q := le_max_right _ _
  have hTq := (bk2.fkV (Q.b16 n q hnq)
    (Q.b6H n q hnq) T ((Q.flow n).aiI hTn)).mpr hTn
  let : Nonempty ((Q.flow q).slice T).carrier := by
    obtain ⟨x⟩ := ‹Nonempty ((Q.flow n).slice T).carrier›
    exact ⟨Q.bk4 n q hnq T ((Q.flow n).aiI hTn) x⟩
  exact (bk2.jM4 (Q.b16 m q hmq)
    (Q.b6H m q hmq) T hTm hTq).symm.trans
      (bk2.jM4 (Q.b16 n q hnq)
        (Q.b6H n q hnq) T hTn hTq)
theorem wDK (n m : ℕ) (T : ℝ)
    (hTn : T ∈ (Q.flow n).lG) (hTm : T ∈ (Q.flow m).lG)
    [IsEmpty ((Q.flow n).slice T).carrier] [IsEmpty ((Q.flow m).slice T).carrier] :
    ((Q.flow m).aPe T hTm).kQ =
      ((Q.flow n).aPe T hTn).kQ := by
  let q := max n m
  have hnq : n ≤ q := le_max_left _ _
  have hmq : m ≤ q := le_max_right _ _
  have hTq := (bk2.fkV (Q.b16 n q hnq)
    (Q.b6H n q hnq) T ((Q.flow n).aiI hTn)).mpr hTn
  let : IsEmpty ((Q.flow q).slice T).carrier :=
    ⟨fun x => isEmptyElim
      ((Q.bk4 n q hnq T ((Q.flow n).aiI hTn)).symm x)⟩
  exact (bk2.pmO (Q.b16 m q hmq)
    (Q.b6H m q hmq) T hTm hTq).symm.trans
      (bk2.pmO (Q.b16 n q hnq)
        (Q.b6H n q hnq) T hTn hTq)
theorem wDL (n m : ℕ) (T : ℝ)
    (hTn : T ∈ (Q.flow n).lG) (hTm : T ∈ (Q.flow m).lG)
    [Nonempty ((Q.flow n).slice T).carrier] [Nonempty ((Q.flow m).slice T).carrier] :
    Q.compare n m T ((Q.flow n).aiI hTn)
        ((Q.flow m).aiI hTm) '' ((Q.flow n).event T hTn).at5 =
      ((Q.flow m).event T hTm).at5 := by
  let q := max n m
  have hnq : n ≤ q := le_max_left _ _
  have hmq : m ≤ q := le_max_right _ _
  have hTq := (bk2.fkV (Q.b16 n q hnq)
    (Q.b6H n q hnq) T ((Q.flow n).aiI hTn)).mpr hTn
  let : Nonempty ((Q.flow q).slice T).carrier := by
    obtain ⟨x⟩ := ‹Nonempty ((Q.flow n).slice T).carrier›
    exact ⟨Q.bk4 n q hnq T ((Q.flow n).aiI hTn) x⟩
  have hn := bk2.pmL (Q.b16 n q hnq)
    (Q.b6H n q hnq) T hTn hTq
  have hm := bk2.pmL (Q.b16 m q hmq)
    (Q.b6H m q hmq) T hTm hTq
  apply Set.image_injective.mpr
    (Q.bk4 m q hmq T ((Q.flow m).aiI hTm)).injective
  calc
    _ = Q.bk4 n q hnq T ((Q.flow n).aiI hTn) ''
        ((Q.flow n).event T hTn).at5 := by
      rw [Set.image_image]
      congr 1
      funext x
      exact Q.eTr n m q hnq hmq T
        ((Q.flow n).aiI hTn) ((Q.flow m).aiI hTm) x
    _ = ((Q.flow q).event T hTq).at5 := hn
    _ = _ := hm.symm
noncomputable def dTN (n m : ℕ) (T : ℝ)
    (hTn : T ∈ (Q.flow n).lG) (hTm : T ∈ (Q.flow m).lG)
    [Nonempty ((Q.flow n).slice T).carrier] [Nonempty ((Q.flow m).slice T).carrier]
    (t : Ico ((Q.flow n).event T hTn).kQ T) (ht : t.1 ∈ (Q.flow n).vO)
    (ht' : t.1 ∈ Ico ((Q.flow m).event T hTm).kQ T) :
    Diffeomorph (𝓡 3) (𝓡 3)
      ((Q.flow n).slice ((Q.flow n).event T hTn).kQ).carrier
      ((Q.flow m).slice ((Q.flow m).event T hTm).kQ).carrier ∞ :=
  (((Q.flow n).event T hTn).abr t).trans
    ((Q.compare n m t.1 ht ((Q.flow m).dpI T hTm ht')).trans
      (((Q.flow m).event T hTm).abr ⟨t.1, ht'⟩).symm)
theorem pnF (n m : ℕ) (T : ℝ)
    (hTn : T ∈ (Q.flow n).lG) (hTm : T ∈ (Q.flow m).lG)
    [Nonempty ((Q.flow n).slice T).carrier] [Nonempty ((Q.flow m).slice T).carrier]
    (t : Ico ((Q.flow n).event T hTn).kQ T) (ht : t.1 ∈ (Q.flow n).vO)
    (ht' : t.1 ∈ Ico ((Q.flow m).event T hTm).kQ T) :
    Q.dTN n m T hTn hTm t ht ht' ''
        ((Q.flow n).event T hTn).acu =
      ((Q.flow m).event T hTm).acu := by
  let q := max n m
  have hnq : n ≤ q := le_max_left _ _
  have hmq : m ≤ q := le_max_right _ _
  have hTq := (bk2.fkV (Q.b16 n q hnq)
    (Q.b6H n q hnq) T ((Q.flow n).aiI hTn)).mpr hTn
  let : Nonempty ((Q.flow q).slice T).carrier := by
    obtain ⟨x⟩ := ‹Nonempty ((Q.flow n).slice T).carrier›
    exact ⟨Q.bk4 n q hnq T ((Q.flow n).aiI hTn) x⟩
  have href := bk2.jM4 (Q.b16 n q hnq)
    (Q.b6H n q hnq) T hTn hTq
  have htq : t.1 ∈ Ico ((Q.flow q).event T hTq).kQ T := by
    rw [href]
    exact t.2
  have htm := (Q.flow m).dpI T hTm ht'
  let f := (((Q.flow m).event T hTm).abr ⟨t.1, ht'⟩).trans
    ((Q.bk4 m q hmq t.1 htm).trans
      (((Q.flow q).event T hTq).abr ⟨t.1, htq⟩).symm)
  let g := (((Q.flow n).event T hTn).abr t).trans
    ((Q.bk4 n q hnq t.1 ht).trans
      (((Q.flow q).event T hTq).abr ⟨t.1, htq⟩).symm)
  have hf : f '' ((Q.flow m).event T hTm).acu =
      ((Q.flow q).event T hTq).acu :=
    bk2.pmM (Q.b16 m q hmq)
      (Q.b6H m q hmq) T hTm hTq ⟨t.1, ht'⟩ htm htq
  have hg : g '' ((Q.flow n).event T hTn).acu =
      ((Q.flow q).event T hTq).acu :=
    bk2.pmM (Q.b16 n q hnq)
      (Q.b6H n q hnq) T hTn hTq t ht htq
  have hcomp : ∀ x, f (Q.dTN n m T hTn hTm t ht ht' x) = g x := by
    intro x
    simp only [f, g, dTN, Diffeomorph.coe_trans, Function.comp_apply,
      Diffeomorph.apply_symm_apply]
    exact congrArg (((Q.flow q).event T hTq).abr ⟨t.1, htq⟩).symm
      (Q.eTr n m q hnq hmq t.1 ht htm _)
  apply Set.image_injective.mpr f.injective
  calc
    _ = g '' ((Q.flow n).event T hTn).acu := by
      rw [Set.image_image]
      congr 1
      funext x
      exact hcomp x
    _ = ((Q.flow q).event T hTq).acu := hg
    _ = _ := hf.symm
theorem wDM (n m : ℕ) (T : ℝ)
    (hTn : T ∈ (Q.flow n).lG) (hTm : T ∈ (Q.flow m).lG)
    [Nonempty ((Q.flow n).slice T).carrier] [Nonempty ((Q.flow m).slice T).carrier]
    (t : Ico ((Q.flow n).event T hTn).kQ T) (ht : t.1 ∈ (Q.flow n).vO)
    (ht' : t.1 ∈ Ico ((Q.flow m).event T hTm).kQ T)
    (x : ((Q.flow n).slice ((Q.flow n).event T hTn).kQ).carrier)
    (hx : x ∈ ((Q.flow n).event T hTn).acu) :
    Q.compare n m T ((Q.flow n).aiI hTn)
        ((Q.flow m).aiI hTm) (((Q.flow n).event T hTn).abT.map x) =
      ((Q.flow m).event T hTm).abT.map
        (Q.dTN n m T hTn hTm t ht ht' x) := by
  let q := max n m
  have hnq : n ≤ q := le_max_left _ _
  have hmq : m ≤ q := le_max_right _ _
  have hTq := (bk2.fkV (Q.b16 n q hnq)
    (Q.b6H n q hnq) T ((Q.flow n).aiI hTn)).mpr hTn
  let : Nonempty ((Q.flow q).slice T).carrier := by
    obtain ⟨x⟩ := ‹Nonempty ((Q.flow n).slice T).carrier›
    exact ⟨Q.bk4 n q hnq T ((Q.flow n).aiI hTn) x⟩
  have href := bk2.jM4 (Q.b16 n q hnq)
    (Q.b6H n q hnq) T hTn hTq
  have htq : t.1 ∈ Ico ((Q.flow q).event T hTq).kQ T := by
    rw [href]
    exact t.2
  have htm := (Q.flow m).dpI T hTm ht'
  have hxm : Q.dTN n m T hTn hTm t ht ht' x ∈
      ((Q.flow m).event T hTm).acu := by
    rw [← Q.pnF n m T hTn hTm t ht ht']
    exact mem_image_of_mem _ hx
  have hn := bk2.pmN (Q.b16 n q hnq)
    (Q.b6H n q hnq) T hTn hTq t ht htq x hx
  have hm := bk2.pmN (Q.b16 m q hmq)
    (Q.b6H m q hmq) T hTm hTq ⟨t.1, ht'⟩ htm htq
      (Q.dTN n m T hTn hTm t ht ht' x) hxm
  have hmid :
      ((Q.flow q).event T hTq).abT.map
        ((((Q.flow q).event T hTq).abr ⟨t.1, htq⟩).symm
          (Q.bk4 n q hnq t.1 ht (((Q.flow n).event T hTn).abr t x))) =
      ((Q.flow q).event T hTq).abT.map
        ((((Q.flow q).event T hTq).abr ⟨t.1, htq⟩).symm
          (Q.bk4 m q hmq t.1 htm
            (((Q.flow m).event T hTm).abr ⟨t.1, ht'⟩
              (Q.dTN n m T hTn hTm t ht ht' x)))) := by
    apply congrArg ((Q.flow q).event T hTq).abT.map
    apply congrArg (((Q.flow q).event T hTq).abr ⟨t.1, htq⟩).symm
    simp only [dTN, Diffeomorph.coe_trans, Function.comp_apply,
      Diffeomorph.apply_symm_apply]
    exact (Q.eTr n m q hnq hmq t.1 ht htm _).symm
  apply (Q.bk4 m q hmq T ((Q.flow m).aiI hTm)).injective
  exact (Q.eTr n m q hnq hmq T ((Q.flow n).aiI hTn)
    ((Q.flow m).aiI hTm) _).trans (hn.trans (hmid.trans hm.symm))
end PoincareMT.M51.a0S
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.M51.a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F0 : kW.{u}} {k : ℕ}
  (Q : a0S S N C F0 k)
theorem eTp (T : ℝ) (hT : T ∈ Q.a1U) :
    T ∈ (Q.flow (Q.aBG T)).vO :=
  Q.fUl T (Q.lKb hT)
theorem cnc (T : ℝ) (hT : T ∈ Q.a1U) :
    T ∈ (Q.flow (Q.aBG T)).lG :=
  (Q.ipP _ T (Q.eTp T hT)).mp hT
noncomputable def dD7 (T : ℝ) (hT : T ∈ Q.a1U) :
    Diffeomorph (𝓡 3) (𝓡 3)
      ((Q.flow (Q.aBG T)).slice T).carrier
      (Q.aMG T).carrier ∞ :=
  Q.a3h _ T (Q.eTp T hT)
theorem evV (T : ℝ) (hT : T ∈ Q.a1U)
    [Nonempty (Q.aMG T).carrier] :
    Nonempty ((Q.flow (Q.aBG T)).slice T).carrier := by
  obtain ⟨x⟩ := ‹Nonempty (Q.aMG T).carrier›
  exact ⟨(Q.dD7 T hT).symm x⟩
theorem gEo (T : ℝ) (hT : T ∈ Q.a1U)
    [IsEmpty (Q.aMG T).carrier] :
    IsEmpty ((Q.flow (Q.aBG T)).slice T).carrier :=
  ⟨fun x => isEmptyElim (Q.dD7 T hT x)⟩
noncomputable def bm2 (T : ℝ) (hT : T ∈ Q.a1U)
    [Nonempty (Q.aMG T).carrier] :
    amG (Q.flow (Q.aBG T)).n5
      (Q.flow (Q.aBG T)).aj5
      (Q.flow (Q.aBG T)).parameters
      (Q.flow (Q.aBG T)).slice
      (Q.flow (Q.aBG T)).metric T := by
  letI := Q.evV T hT
  exact (Q.flow (Q.aBG T)).event T (Q.cnc T hT)
theorem gEp (T : ℝ) (hT : T ∈ Q.a1U)
    [Nonempty (Q.aMG T).carrier]
    (t : Set.Ico (Q.bm2 T hT).kQ T) :
    t.1 ∈ (Q.flow (Q.aBG T)).vO := by
  let := Q.evV T hT
  exact (Q.flow (Q.aBG T)).dpI T
    (Q.cnc T hT) t.2
noncomputable def ea5 (T : ℝ) (hT : T ∈ Q.a1U)
    [Nonempty (Q.aMG T).carrier]
    (t : Set.Ico (Q.bm2 T hT).kQ T) :
    Diffeomorph (𝓡 3) (𝓡 3)
      ((Q.flow (Q.aBG T)).slice t.1).carrier
      (Q.aMG t.1).carrier ∞ :=
  Q.a3h _ t.1 (Q.gEp T hT t)
noncomputable def cJx (T : ℝ) (hT : T ∈ Q.a1U)
    [Nonempty (Q.aMG T).carrier] :
    Diffeomorph (𝓡 3) (𝓡 3)
      ((Q.flow (Q.aBG T)).slice
        (Q.bm2 T hT).kQ).carrier
      (Q.aMG (Q.bm2 T hT).kQ).carrier ∞ :=
  Q.ea5 T hT
    ⟨(Q.bm2 T hT).kQ, le_rfl, (Q.bm2 T hT).ag9⟩
theorem wCT (T : ℝ) (hT : T ∈ Q.a1U)
    [Nonempty (Q.aMG T).carrier]
    (t : Set.Ico (Q.bm2 T hT).kQ T)
    (x : ((Q.flow (Q.aBG T)).slice t.1).carrier)
    (v w : Qd (𝓡 3) x) :
    (Q.cSQ t.1).inner (Q.ea5 T hT t x)
      (mfderiv (𝓡 3) (𝓡 3) (Q.ea5 T hT t) x v)
      (mfderiv (𝓡 3) (𝓡 3) (Q.ea5 T hT t) x w) =
        ((Q.flow (Q.aBG T)).metric t.1).inner x v w :=
  Q.gEq _ t.1 (Q.gEp T hT t) x v w
theorem wCU (T : ℝ) (hT : T ∈ Q.a1U)
    (x : ((Q.flow (Q.aBG T)).slice T).carrier)
    (v w : Qd (𝓡 3) x) :
    (Q.cSQ T).inner (Q.dD7 T hT x)
      (mfderiv (𝓡 3) (𝓡 3) (Q.dD7 T hT) x v)
      (mfderiv (𝓡 3) (𝓡 3) (Q.dD7 T hT) x w) =
        ((Q.flow (Q.aBG T)).metric T).inner x v w :=
  Q.gEq _ T (Q.eTp T hT) x v w
noncomputable def wCV (T : ℝ) (hT : T ∈ Q.a1U)
    [Nonempty (Q.aMG T).carrier] :
    amG (Q.flow (Q.aBG T)).n5
      (Q.flow (Q.aBG T)).aj5
      (Q.flow (Q.aBG T)).parameters Q.aMG Q.cSQ T :=
  (Q.bm2 T hT).transport (Q.ea5 T hT)
    (Q.dD7 T hT) (Q.wCT T hT)
    (Q.wCU T hT)
    (bTN.ipQ.wCW
      (a0T := Q.aMG) (Q.bm2 T hT) (Q.cJx T hT))
noncomputable def brc (T : ℝ) (hT : T ∈ Q.a1U)
    [Nonempty (Q.aMG T).carrier] :
    amG F0.n5 F0.aj5 F0.parameters
      Q.aMG Q.cSQ T :=
  (Q.wCV T hT).fk2
    (Q.alW _) (Q.aZ0 _) (Q.a1T _)
variable (T : ℝ) (hT : T ∈ Q.a1U)
  [Nonempty (Q.aMG T).carrier]
@[simp] theorem ae7E :
    (Q.brc T hT).kQ = (Q.bm2 T hT).kQ := rfl
@[simp] theorem ae7F :
    (Q.brc T hT).terminal = (Q.bm2 T hT).terminal := rfl
@[simp] theorem ae7G :
    (Q.brc T hT).ani = (Q.bm2 T hT).ani := rfl
@[simp] theorem ae7H :
    (Q.brc T hT).aZZ =
      (Q.bm2 T hT).aZZ := rfl
@[simp] theorem ae7I :
    (Q.brc T hT).w6 = (Q.bm2 T hT).w6 := rfl
@[simp] theorem ae7J :
    (Q.brc T hT).aRp =
      (Q.bm2 T hT).aRp := rfl
@[simp] theorem ae7K :
    (Q.brc T hT).aiO =
      (Q.bm2 T hT).aiO.a5z
        (Q.cJx T hT).symm := rfl
@[simp] theorem jNs
    (t : Set.Ico (Q.bm2 T hT).kQ T)
    (x : (Q.aMG (Q.bm2 T hT).kQ).carrier) :
    (Q.brc T hT).abr t x =
      Q.ea5 T hT t
        ((Q.bm2 T hT).abr t
          ((Q.cJx T hT).symm x)) := rfl
@[simp] theorem ae7L
    (x : (Q.aMG (Q.bm2 T hT).kQ).carrier) :
    (Q.brc T hT).aaA.map x =
      (Q.bm2 T hT).aaA.map
        ((Q.cJx T hT).symm x) := rfl
@[simp] theorem wCS
    (x : (Q.bm2 T hT).terminal.carrier) :
    (Q.brc T hT).aaA.inverse x =
      Q.cJx T hT
        ((Q.bm2 T hT).aaA.inverse x) := rfl
@[simp] theorem wCX
    (x : (Q.aMG (Q.bm2 T hT).kQ).carrier) :
    (Q.brc T hT).abT.map x =
      Q.dD7 T hT ((Q.bm2 T hT).abT.map
        ((Q.cJx T hT).symm x)) := rfl
theorem pnv :
    (Q.brc T hT).acu =
      Q.cJx T hT '' (Q.bm2 T hT).acu :=
  ((Q.cJx T hT).image_eq_preimage_symm _).symm
theorem wCY :
    (Q.brc T hT).at5 =
      Q.dD7 T hT '' (Q.bm2 T hT).at5 :=
  ((Q.dD7 T hT).image_eq_preimage_symm _).symm
@[simp] theorem ae7M (i : Fin (Q.bm2 T hT).w6) :
    ((Q.brc T hT).vP i).b9 = ((Q.bm2 T hT).vP i).b9 := rfl
theorem wCZ : Nonempty (chc (Q.brc T hT)) := by
  apply amG.wC0
  apply amG.wC1
  let := Q.evV T hT
  exact (Q.a6U (Q.aBG T)).nonempty T
    (Q.eTp T hT) (Q.cnc T hT)
end PoincareMT.M51.a0S
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.M51.a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F₀ : kW.{u}} {k : ℕ}
  (Q : a0S S N C F₀ k)
theorem wC3 (t : ℝ) (ht : 0 ≤ t) :
    Qh (univ : Set (Q.aMG t).carrier) := by
  have an1 : Q.evW t = Q.flow (Q.aBG t) := if_pos ht
  exact Eq.mpr (congrArg
    (fun F : kW.{u} => Qh (univ : Set (F.slice t).carrier)) an1)
    ((Q.flow (Q.aBG t)).aLV t (Q.fUl t ht))
theorem wC4 (t : ℝ) (ht : 0 ≤ t) :
    chd (Q.aMG t) := by
  simpa only [aMG, evW, if_pos ht] using
    (Q.flow (Q.aBG t)).cJs t
      (Q.fUl t ht)
theorem wC5 : Nonempty (Q.aMG 0).carrier :=
  (Q.evW 0).daV
theorem wC6 (x : (Q.aMG 0).carrier) :
    (Q.ipS 0).iQ x ≤ 1 ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        ENNReal.ofReal (a3R.toReal * r ^ 3 / 2) ≤
          m7 (Q.cSQ 0) ((Q.cSQ 0).ball x r) :=
  (Q.evW 0).cJt x
theorem wDg (t : ℝ) (ht : 0 ≤ t) :
    aUJ (Q.ipS t) t := by
  have an1 : Q.evW t = Q.flow (Q.aBG t) := if_pos ht
  exact Eq.mpr (congrArg
    (fun F : kW.{u} => aUJ (F.connection t) t) an1)
    (Q.amQ (Q.aBG t) t (Q.fUl t ht))
theorem wDc
    (H13 : avd.{u} 3)
    (a b : ℝ) (ha : a ∈ Ici (0 : ℝ))
    (hstart : a = 0 ∨ a ∈ Q.a1U) (hab : a < b)
    (_hI : Ico a b ⊆ Ici 0) (hfree : Disjoint Q.a1U (Ioo a b))
    [Nonempty (Q.aMG a).carrier]
    (hb : b ∈ Q.a1U ∨ b ∉ Ici (0 : ℝ))
    (L s : ℝ) (hs : s < b) :
    ∃ t ∈ Ioo (max a s) b, ∃ x : (Q.aMG t).carrier,
      L < (Q.ipS t).iQ x := by
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have hbS : b ∈ Q.a1U :=
    hb.resolve_right (fun h => h hb0)
  obtain ⟨n, hH⟩ := Q.ipN b
  have hJ : Icc a b ⊆ (Q.flow n).vO := by
    intro t ht
    exact Q.fUf n (ha0.trans ht.1) (ht.2.trans_lt hH)
  have haF : a ∈ (Q.flow n).vO := hJ ⟨le_rfl, hab.le⟩
  have hbF : b ∈ (Q.flow n).vO := hJ ⟨hab.le, le_rfl⟩
  have lKe : a = 0 ∨ a ∈ (Q.flow n).lG :=
    hstart.imp_right (Q.ipP n a haF).mp
  have hIF : Ico a b ⊆ (Q.flow n).vO := fun t ht => hJ ⟨ht.1, ht.2.le⟩
  have lKf : Disjoint (Q.flow n).lG (Ioo a b) := by
    apply Set.disjoint_left.mpr
    intro t htS htI
    exact Set.disjoint_left.mp hfree (Q.lKg n htS) htI
  let : Nonempty ((Q.flow n).slice a).carrier :=
    Nonempty.map (Q.a3h n a haF).symm inferInstance
  obtain ⟨t, ht, x, hx⟩ := (Q.flow n).cSO a b haF lKe hab hIF lKf
    (Or.inl ((Q.ipP n b hbF).mp hbS)) L s hs
  have htF : t ∈ (Q.flow n).vO :=
    hJ ⟨(le_max_left a s).trans ht.1.le, ht.2.le⟩
  have H := H13.bkE _ _ ((Q.flow n).metric t) (Q.cSQ t)
    (Q.a3h n t htF) 1 (by norm_num) (Q.wDj n t htF)
  refine ⟨t, ht, Q.a3h n t htF x, ?_⟩
  rw [H.bEU ((Q.flow n).connection t) (Q.ipS t), div_one]
  exact hx
theorem wDd (s t : ℝ)
    (hs : s ∈ Ici (0 : ℝ)) (ht : t ∈ Ici (0 : ℝ)) (hst : s ≤ t)
    (hempty : IsEmpty (Q.aMG s).carrier) : IsEmpty (Q.aMG t).carrier := by
  obtain ⟨n, hH⟩ := Q.ipN t
  have hsF := Q.fUf n hs (hst.trans_lt hH)
  have htF := Q.fUf n ht hH
  have wDk : IsEmpty ((Q.flow n).slice s).carrier :=
    ⟨fun x => hempty.false (Q.a3h n s hsF x)⟩
  have wDl := (Q.flow n).bMs s t hsF htF hst wDk
  exact ⟨fun x => wDl.false ((Q.a3h n t htF).symm x)⟩
end PoincareMT.M51.a0S
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M51.a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F0 : kW.{u}} {k : Nat}
  (Q : a0S S N C F0 k)
theorem pnw (n m : Nat) (hnm : n <= m) {a b : Real}
    (hJ : Icc a b ⊆ (Q.flow n).vO)
    (hfree : Disjoint (Q.flow n).lG (Ioc a b)) :
    Disjoint (Q.flow m).lG (Ioc a b) := by
  refine disjoint_left.mpr ?_
  intro t ht hs
  have htF := hJ ⟨hs.1.le, hs.2⟩
  have hiff := bk2.fkV
    (Q.b16 n m hnm) (Q.b6H n m hnm) t htF
  exact disjoint_left.mp hfree (hiff.mp ht) hs
theorem pnx (n m : Nat) (a b c d : Real)
    (hab : a < b) (hJ : Icc a b ⊆ (Q.flow n).vO)
    (hfree : Disjoint (Q.flow n).lG (Ioc a b))
    (hcd : c < d) (hK : Icc c d ⊆ (Q.flow m).vO)
    (aGM : Disjoint (Q.flow m).lG (Ioc c d))
    (s t : Real) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ Icc c d) (ht' : t ∈ Icc c d)
    (x : ((Q.flow n).slice s).carrier) (y : ((Q.flow m).slice s).carrier)
    (hxy : Q.a3h n s (hJ hs) x = Q.a3h m s (hK hs') y) :
    Q.a3h n t (hJ ht)
        (((Q.flow n).am3 a b hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩ x) =
      Q.a3h m t (hK ht')
        (((Q.flow m).am3 c d hcd hK aGM).transport
          ⟨s, hs'⟩ ⟨t, ht'⟩ y) := by
  let q := max n m
  have hnq : n <= q := le_max_left _ _
  have hmq : m <= q := le_max_right _ _
  have hJq : Icc a b ⊆ (Q.flow q).vO :=
    fun _ ht => Q.eTq n q hnq (hJ ht)
  have hKq : Icc c d ⊆ (Q.flow q).vO :=
    fun _ ht => Q.eTq m q hmq (hK ht)
  have lKh := Q.pnw n q hnq hJ hfree
  have jNt := Q.pnw m q hmq hK aGM
  have wDm : Q.bk4 n q hnq s (hJ hs) x =
      Q.bk4 m q hmq s (hK hs') y := by
    apply (Q.a3h q s (hJq hs)).injective
    change Q.a3h q s (hJq hs) (Q.bk4 n q hnq s (hJ hs) x) =
      Q.a3h q s (hKq hs') (Q.bk4 m q hmq s (hK hs') y)
    rw [Q.gEr, Q.gEr]
    exact hxy
  have habq := bk2.pmK
    (Q.b16 n q hnq) (Q.b6H n q hnq)
    a b hab hJ hfree hJq lKh ⟨s, hs⟩ ⟨t, ht⟩ x
  have wDn := bk2.pmK
    (Q.b16 m q hmq) (Q.b6H m q hmq)
    c d hcd hK aGM hKq jNt ⟨s, hs'⟩ ⟨t, ht'⟩ y
  calc
    _ = Q.a3h q t (hJq ht)
        (Q.bk4 n q hnq t (hJ ht)
          (((Q.flow n).am3 a b hab hJ hfree).transport
            ⟨s, hs⟩ ⟨t, ht⟩ x)) := (Q.gEr n q hnq t (hJ ht) _).symm
    _ = Q.a3h q t (hJq ht)
        (((Q.flow q).am3 a b hab hJq lKh).transport
          ⟨s, hs⟩ ⟨t, ht⟩ (Q.bk4 n q hnq s (hJ hs) x)) :=
      congrArg (Q.a3h q t (hJq ht)) habq.symm
    _ = Q.a3h q t (hKq ht')
        (((Q.flow q).am3 c d hcd hKq jNt).transport
          ⟨s, hs'⟩ ⟨t, ht'⟩ (Q.bk4 n q hnq s (hJ hs) x)) := by
      congr 1
      exact (Q.flow q).clT a b c d hab hJq lKh
        hcd hKq jNt s t hs ht hs' ht' _
    _ = Q.a3h q t (hKq ht')
        (((Q.flow q).am3 c d hcd hKq jNt).transport
          ⟨s, hs'⟩ ⟨t, ht'⟩ (Q.bk4 m q hmq s (hK hs') y)) := by rw [wDm]
    _ = Q.a3h q t (hKq ht')
        (Q.bk4 m q hmq t (hK ht')
          (((Q.flow m).am3 c d hcd hK aGM).transport
            ⟨s, hs'⟩ ⟨t, ht'⟩ y)) :=
      congrArg (Q.a3h q t (hKq ht')) wDn
    _ = _ := Q.gEr m q hmq t (hK ht') _
end PoincareMT.M51.a0S
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem p0c (j5 : aaM.{u} 3)
    {T tau : ℝ} (kB : 0 < tau) (gamma : ℝ → G.Point) (kN : Qp gamma)
    (lB : ∀ s ∈ Icc 0 (Real.sqrt tau),
      G.e9.rW (gamma s) = T - s ^ 2)
    (R : cTO gamma 0 (Real.sqrt tau))
    (hfinite : btD G T 0 tau (gamma 0) (gamma (Real.sqrt tau)))
    (hmin : R.action ≤ aMx G T 0 tau (gamma 0) (gamma (Real.sqrt tau)))
    (j : Fin R.count) (hj : R.node j.castSucc < R.node j.succ) :
    Qg (𝓘(ℝ, ℝ)) (gI 3) ∞ gamma
      (Icc (R.node j.castSucc) (R.node j.succ)) := by
  let e := R.gauge j
  let theta (s : ℝ) := (e.lift (gamma s)).1
  let alpha (s : ℝ) := (e.lift (gamma s)).2
  have hsrc : MapsTo gamma (Icc (R.node j.castSucc) (R.node j.succ)) e.source :=
    fun _ hs => R.source j (R.bem j hs)
  have lX : Qg (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ theta
      (Icc (R.node j.castSucc) (R.node j.succ)) :=
    (iBe e gamma T (R.source j)
      (fun s hs => lB s (R.eWj j hs))).mono (R.bem j)
  have ynV (s : ℝ) (hs : s ∈ Icc (R.node j.castSucc) (R.node j.succ)) :
      (theta s).val = T - s ^ 2 :=
    (e.clock (gamma s) (hsrc hs)).trans (lB s (R.eWj j (R.bem j hs)))
  have aal : Qm alpha (Icc (R.node j.castSucc) (R.node j.succ)) :=
    e.smooth.continuousOn.snd.comp kN.continuousOn hsrc
  have hreg := ynW j5 e.index e.center hj theta lX
    ynV alpha aal (R.velocity j) (R.primitive j)
    (fun beta aam hleft hright v anz =>
      ynX j5 kB gamma kN lB R hfinite hmin j beta aam
        hleft hright v anz)
  have ag1 : Qg (𝓘(ℝ, ℝ)) (𝓡 3) ∞ alpha
      (Icc (R.node j.castSucc) (R.node j.succ)) := by
    have hc := (contMDiffOn_chart_symm (I := 𝓡 3) (x := e.center) (n := ∞)).comp
      hreg.contMDiffOn (fun s _ => by
        rw [(G.jN.wA e.index).dov]
        exact (alpha s).property)
    apply hc.congr
    intro s _
    exact ((G.jN.wA e.index).fQb e.center (alpha s)).symm
  have aak := (G.jN.cylinder e.index).smooth.comp_contMDiffOn (lX.prodMk ag1)
  apply aak.congr
  intro s hs
  exact (e.right_inv (gamma s) (hsrc hs)).symm
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
universe u
namespace PoincareMT.aho.aXs
variable {G K : aXs.{u}}
theorem x61 (h : G = K) (x : G.slice.carrier) {C : ℝ}
    (hN : ∃ N : aBD K.metric K.connection C,
      cCF h x ∈ N.carrier) :
    ∃ N : aBD G.metric G.connection C, x ∈ N.carrier := by
  subst K
  exact hN
theorem x62 (h : G = K) (x : G.slice.carrier) {ε : ℝ}
    (hN : ∃ N : amn K.metric ε,
      cCF h x ∈ N.carrier) :
    ∃ N : amn G.metric ε, x ∈ N.carrier := by
  subst K
  exact hN
theorem x6Y (h : G = K) (x : G.slice.carrier) {ε C : ℝ}
    (hN : ∃ N : nJ K.metric, N.epsilon = ε ∧ N.aan ≤ C ∧
      N.connection = K.connection ∧ cCF h x ∈ N.core) :
    ∃ N : nJ G.metric, N.epsilon = ε ∧ N.aan ≤ C ∧
      N.connection = G.connection ∧ x ∈ N.core := by
  subst K
  exact hN
end PoincareMT.aho.aXs
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aho.byV
def c28 : ℝ := min jWD (1 / 200)
theorem x2B : 0 < c28 :=
  lt_min x2y (by norm_num)
theorem l47 : c28 ≤ 1 / 200 := min_le_right _ _
end PoincareMT.aho.byV
namespace PoincareMT.amn
open aho.byV
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {epsilon : ℝ}
theorem flH (N : amn g epsilon)
    (x : N.model.carrier) : Function.Injective (mfderiv (𝓡 3) (𝓡 3) N.forward x) := by
  have hopen : IsOpen N.carrier := N.bPm ▸ N.az5.isOpen_range
  have hx : N.forward x ∈ N.carrier := N.bPm ▸ mem_range_self x
  have hi := N.yF.contMDiffAt (hopen.mem_nhds hx)
  have hchain := mfderiv_comp x (hi.mdifferentiableAt (by simp))
    ((N.aa6 x).mdifferentiableAt (by simp))
  have heq : N.inverse ∘ N.forward = id := funext N.tA
  rw [heq, mfderiv_id] at hchain
  intro v w hvw
  have h := congrArg (fun z => mfderiv (𝓡 3) (𝓡 3) N.inverse (N.forward x) z) hvw
  change ((mfderiv (𝓡 3) (𝓡 3) N.inverse (N.forward x)).comp
    (mfderiv (𝓡 3) (𝓡 3) N.forward x)) v =
    ((mfderiv (𝓡 3) (𝓡 3) N.inverse (N.forward x)).comp
      (mfderiv (𝓡 3) (𝓡 3) N.forward x)) w at h
  rw [← hchain] at h
  exact h
def aOH (N : amn g epsilon) :
    RiemannianMetric 3 N.model.carrier :=
  RiemannianMetric.Induced.aOU (ac3 g N.scale N.iO)
    N.forward N.aa6 N.flH
theorem x2C (N : amn g epsilon)
    (x : N.model.carrier) (v w : Qd (𝓡 3) x) :
    N.aOH.inner x v w = N.scale * g.inner (N.forward x)
      (mfderiv (𝓡 3) (𝓡 3) N.forward x v)
      (mfderiv (𝓡 3) (𝓡 3) N.forward x w) := rfl
theorem x2D (N : amn g epsilon)
    (D : aO g) (x : N.model.carrier) :
    N.aOH.abj.aF x =
      N.scale⁻¹ * D.aF (N.forward x) := by
  have h := N.aOH.abj.av9
    (asA g D N.scale N.iO) isOpen_univ
    N.aa6.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ x)
  simpa only [bnW] using h
theorem l49 (N : amn g epsilon)
    {r : ℕ} (hr : r ≤ ⌊epsilon⁻¹⌋₊) (x : N.model.carrier) :
    N.afY.acp
      (N.aCP.aaC
        (fun y (v : Fin 2 → Qd (𝓡 3) y) =>
          N.aOH.inner y (v 0) (v 1) -
            N.afY.inner y (v 0) (v 1)) r) x < epsilon := by
  obtain ⟨b, hb, hbound⟩ := N.aj0
  have hterm := Finset.single_le_sum
    (s := Finset.range (⌊epsilon⁻¹⌋₊ + 1)) (a := r)
    (f := fun j => (N.afY.acp
      (N.aCP.aaC
        (fun y v => N.scale * bax g N.forward y v -
          N.afY.inner y (v 0) (v 1)) j) x) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
  have hs := hterm.trans_lt ((hbound x).trans_lt hb)
  change (N.afY.acp
    (N.aCP.aaC
      (fun y v => N.aOH.inner y (v 0) (v 1) -
        N.afY.inner y (v 0) (v 1)) r) x) ^ 2 < epsilon ^ 2 at hs
  nlinarith [N.epsilon_pos]
theorem l44 (N : amn g epsilon)
    (D : aO g) (hepsilon : epsilon ≤ c28)
    (x : N.model.carrier) :
    |N.scale⁻¹ * D.aF (N.forward x) - 6| < 1 := by
  let : CompactSpace N.model.carrier := isCompact_univ_iff.mp N.bSX
  have htwo : 2 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply (Nat.le_floor_iff (inv_nonneg.mpr N.epsilon_pos.le)).mpr
    rw [inv_eq_one_div, le_div_iff₀ N.epsilon_pos]
    have he := hepsilon.trans l47
    norm_num
    linarith
  have h := x2z N.aCP
    N.aOH.abj N.bPl x (fun r hr =>
      (N.l49 (hr.trans htwo) x).trans_le
        (hepsilon.trans (min_le_left _ _)))
  rwa [N.x2D D x] at h
theorem x2u (N : amn g epsilon)
    (D : aO g) (hepsilon : epsilon ≤ c28)
    {x y : M} (hx : x ∈ N.carrier) (hy : y ∈ N.carrier) :
    D.aF y ≤ 2 * D.aF x := by
  have hx' := N.l44 D hepsilon (N.inverse x)
  have hy' := N.l44 D hepsilon (N.inverse y)
  rw [N.z7 hx] at hx'
  rw [N.z7 hy] at hy'
  have hlx := (abs_lt.mp hx').1
  have huy := (abs_lt.mp hy').2
  have hh : N.scale⁻¹ * D.aF y ≤
      N.scale⁻¹ * (2 * D.aF x) := by linarith
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr N.iO)).mp hh
end PoincareMT.amn
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
theorem mCI
    {X ι : Type*} [Qb X] [T2Space X] [ParacompactSpace X]
    (e : ι → Qk X (Fin 3 → ℝ)) : b2X e := by
  intro R hR beF hB j6 A hA hAR
  obtain ⟨n, K, S, hKc, a89, hKR, hK, hS, hdisjoint, aVG, cW, aHb⟩ :=
    abtO e hR beF hB j6 hA hAR
  obtain ⟨M, T, hMc, _hMconn, _hKM, hMR, hM, hT, bO7, hBT, iV9,
    iWa, iWb⟩ :=
    abtP hR beF j6 hK hKc a89 hKR
      (hA.union hB).isClosed (union_subset hAR hR.closed.frontier_subset)
      subset_union_right aHb S hS hdisjoint aVG cW
  exact ⟨M, T, hMc, hMR, hM, bO7, hT, hBT, iV9, iWb, iWa⟩
end PoincareMT.aY
end
