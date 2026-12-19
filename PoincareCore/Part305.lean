/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part295
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem iHD
    (d : alJ M P p e)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    {x : E2} (hx : x ∈ closedBall 0 d.aPi) :
    d.model (d.ap8 x) 2 = d.model (d.ap8 0) 2 - x 0 ^ 2 + x 1 ^ 2 := by
  have hm := congrArg (fun y : E3 => inner Real (M.v : E3) y) (d.matching x hx)
  rw [d.bUz, zF _ (d.dsa x hx)] at hm
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow,
    Real.sq_sqrt d.iO.le] at hm
  nlinarith [d.iO]
theorem eeP
    (d : alJ M P p e)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    mfderiv (𝓡 2) 𝓘(Real, Real) (fun q : S2 => d.model q 2) (d.ap8 0) = 0 := by
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ (fun q : S2 => d.model q 2) := by
    exact (EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).contMDiff.comp
      (d.model.contMDiff.comp (contMDiff_coe_sphere (n := 2)))
  let c := d.model (d.ap8 0) 2
  let σ : Fin 2 → Real := ![-1, 1]
  have hlocal : (fun q : S2 => d.model q 2) ∘ d.ap8 =ᶠ[𝓝 (0 : E2)]
      (fun x => c + ∑ i : Fin 2, σ i * x i ^ 2) := by
    filter_upwards [closedBall_mem_nhds (0 : E2) d.cKT] with x hx
    simpa [c, σ, Fin.sum_univ_two, sub_eq_add_neg, add_assoc] using
      iHD d zF hx
  rw [j6a hh d.ap8
    d.c3P d.dsb d.c3Q hlocal]
  exact (Poincare.Analysis.Calculus.Morse.gNY c σ
    (by intro i; fin_cases i <;> norm_num [σ]) 0).mpr rfl
theorem zAc
    (d : alJ M P p e)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    (∃ q : S2, d.model q 2 < d.model (d.ap8 0) 2) ∧
      ∃ q : S2, d.model (d.ap8 0) 2 < d.model q 2 := by
  let u := d.aPi / 2
  have hu : 0 < u := div_pos d.cKT (by norm_num)
  have hmem (i : Fin 2) : EuclideanSpace.single i u ∈ closedBall (0 : E2) d.aPi := by
    rw [mem_closedBall_zero_iff]
    simp only [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hu]
    dsimp [u]
    linarith [d.cKT]
  have hl := iHD d zF (hmem 0)
  have hr := iHD d zF (hmem 1)
  simp at hl hr
  constructor
  · exact ⟨d.ap8 (EuclideanSpace.single 0 u), by nlinarith [sq_pos_of_pos hu]⟩
  · exact ⟨d.ap8 (EuclideanSpace.single 1 u), by nlinarith [sq_pos_of_pos hu]⟩
theorem zAd
    (d : alJ M P p e)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ¬ IsLocalMin (fun q : S2 => d.model q 2) (d.ap8 0) := by
  intro hmin
  have he := (d.c3P.continuousOn.continuousAt
    (d.ap8.open_source.mem_nhds d.c3Q)).tendsto
  have hev := he.eventually hmin
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
  let u := min ε d.aPi / 2
  have hu : 0 < u := div_pos (lt_min hε d.cKT) (by norm_num)
  have hue : u < ε := by have := min_le_left ε d.aPi; dsimp [u] at hu ⊢; linarith
  have hur : u < d.aPi := by
    have := min_le_right ε d.aPi
    dsimp [u] at hu ⊢
    linarith
  have hx : EuclideanSpace.single (0 : Fin 2) u ∈ closedBall (0 : E2) d.aPi := by
    rw [mem_closedBall_zero_iff]
    simpa [abs_of_pos hu] using hur.le
  have hxb : EuclideanSpace.single (0 : Fin 2) u ∈ ball (0 : E2) ε := by
    rw [mem_ball_zero_iff]
    simpa [abs_of_pos hu] using hue
  have hm := hball hxb
  have hh := iHD d zF hx
  simp at hh
  change d.model (d.ap8 0) 2 ≤ d.model (d.ap8 (EuclideanSpace.single 0 u)) 2 at hm
  nlinarith [sq_pos_of_pos hu]
theorem zAe
    (d : alJ M P p e)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ¬ IsLocalMax (fun q : S2 => d.model q 2) (d.ap8 0) := by
  intro hmax
  have he := (d.c3P.continuousOn.continuousAt
    (d.ap8.open_source.mem_nhds d.c3Q)).tendsto
  have hev := he.eventually hmax
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
  let u := min ε d.aPi / 2
  have hu : 0 < u := div_pos (lt_min hε d.cKT) (by norm_num)
  have hue : u < ε := by have := min_le_left ε d.aPi; dsimp [u] at hu ⊢; linarith
  have hur : u < d.aPi := by
    have := min_le_right ε d.aPi
    dsimp [u] at hu ⊢
    linarith
  have hx : EuclideanSpace.single (1 : Fin 2) u ∈ closedBall (0 : E2) d.aPi := by
    rw [mem_closedBall_zero_iff]
    simpa [abs_of_pos hu] using hur.le
  have hxb : EuclideanSpace.single (1 : Fin 2) u ∈ ball (0 : E2) ε := by
    rw [mem_ball_zero_iff]
    simpa [abs_of_pos hu] using hue
  have hm := hball hxb
  have hh := iHD d zF hx
  simp at hh
  change d.model (d.ap8 (EuclideanSpace.single 1 u)) 2 ≤ d.model (d.ap8 0) 2 at hm
  nlinarith [sq_pos_of_pos hu]
theorem fq0
    (d : alJ M P p e) (oq : d.model = Saddle.shear)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    d.ap8 0 = Saddle.bGI := by
  have hc := eeP d zF
  rw [oq] at hc
  change mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.height (d.ap8 0) = 0 at hc
  obtain ⟨⟨qlo, hlo⟩, ⟨qhi, hhi⟩⟩ := zAc d zF
  rw [oq] at hlo hhi
  change Saddle.height qlo < Saddle.height (d.ap8 0) at hlo
  change Saddle.height (d.ap8 0) < Saddle.height qhi at hhi
  have hbound (q : S2) : -(5 / 4 : Real) ≤ Saddle.height q ∧ Saddle.height q ≤ 1 := by
    have hn := EuclideanSpace.norm_sq_eq (q : E3)
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hn
    have hnorm : ‖(q : E3)‖ = 1 := by simp
    rw [hnorm] at hn
    rw [Saddle.bga]
    constructor
    · nlinarith [sq_nonneg ((q : E3) 1), sq_nonneg ((q : E3) 2 + 1 / 2)]
    · nlinarith [sq_nonneg ((q : E3) 0), sq_nonneg ((q : E3) 1),
        sq_nonneg ((q : E3) 2 - 1)]
  have heq : Saddle.height (d.ap8 0) = -1 := by
    rcases Saddle.mqR hc with h | h | h
    · linarith [(hbound qlo).1]
    · exact h
    · linarith [(hbound qhi).2]
  exact (Saddle.mqS (d.ap8 0) (by rw [heq]; norm_num)).mp hc
end Poincare.Manifold.kG.akl.Terminal
end
end
