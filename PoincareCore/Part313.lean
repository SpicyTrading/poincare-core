/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part298
import PoincareCore.Part297
import PoincareCore.Part299
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.Uniqueness
theorem lTD {g₀ : k5}
    (G : ao0 g₀) (p : cZ) (t : ℝ) :
    bAZ G p t p = 1 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : cZ → Type _) :=
    ⟨(G.flow.metric t).toRiemannianMetric⟩
  have hh : (G.flow.metric t).edist p p = 0 := Manifold.riemannianEDist_self
  simp [bAZ, hh]
theorem pyw
    (P : kD.{0}) {g₀ : k5}
    (G : ao0 g₀) {T : ℝ} (hT : 0 ≤ T) (aFN : T < G.lifetime) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc 0 T, ∀ p q : cZ, ∀ ε > 0,
        ∃ ψ : ℝ → cZ → ℝ, ∃ v : ℝ,
          ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ψ t) q ∧
          ψ t q = bAZ G p t q ∧
          (∀ᶠ y in 𝓝 q, bAZ G p t y ≤ ψ t y) ∧
          (∀ s ∈ Icc 0 t, bAZ G p s q ≤ ψ s q) ∧
          HasDerivAt (fun s => ψ s q) v t ∧
          -C * bAZ G p t q - ε ≤
            v - (G.flow.connection t).laplacian (ψ t) q := by
  obtain ⟨K, hK, hsupp⟩ := xew P G hT aFN
  refine ⟨12 * K + 8, by positivity, ?_⟩
  intro t ht p q ε hε
  by_cases hd : 0 < ((G.flow.metric t).edist p q).toReal
  · exact hsupp t ht p q hd ε hε
  have hpq : p = q := by
    let : MetricSpace cZ := Proofs.M09.btR (G.flow.metric t)
    apply dist_eq_zero.mp
    exact le_antisymm (not_lt.mp hd) ENNReal.toReal_nonneg
  subst q
  obtain ⟨u, hu, hup, j4, ab7⟩ := xex
    (G.flow.metric t) (G.flow.connection t) (G.complete P ⟨ht.1, ht.2.trans_lt aFN⟩) p
  refine ⟨fun _ y => 1 + u y, 0, contMDiffAt_const.add hu, ?_, ?_, ?_,
    hasDerivAt_const t (1 + u p), ?_⟩
  · change 1 + u p = bAZ G p t p
    rw [hup, add_zero, lTD]
  · filter_upwards [j4] with y hy
    exact add_le_add (le_refl 1) hy
  · intro s _
    change bAZ G p s p ≤ 1 + u p
    rw [lTD, hup, add_zero]
  · rw [lTD, eob _ hu 1, ab7]
    nlinarith
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
noncomputable def chB
    (g : RiemannianMetric 3 cZ) (r : ℝ) : ℝ :=
  (ai8 g r - aEZ g r) / r ^ 2
theorem lRf
    (g : RiemannianMetric 3 cZ)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {x : cZ} (hx : x ≠ 0) (u v : cZ) :
    g.inner x u v = aEZ g ‖x‖ * inner ℝ u v +
      chB g ‖x‖ * inner ℝ x u * inner ℝ x v := by
  rw [lRm g nY hx]
  unfold chB
  ring
private theorem gGL {x : cZ} (hx : x ≠ 0) :
    HasFDerivAt (fun y : cZ => ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq_eq_abs, abs_norm] at h
  convert! h using 1
  ext w
  simp [smul_eq_mul]
  ring
theorem lTG
    (g : RiemannianMetric 3 cZ)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {x : cZ} (hx : x ≠ 0) (u v w : cZ) :
    fderiv ℝ (fun y => g.inner y v w) x u =
      deriv (aEZ g) ‖x‖ / ‖x‖ * inner ℝ x u * inner ℝ v w +
        deriv (chB g) ‖x‖ / ‖x‖ *
          inner ℝ x u * inner ℝ x v * inner ℝ x w +
        chB g ‖x‖ *
          (inner ℝ u v * inner ℝ x w + inner ℝ x v * inner ℝ u w) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have ha := ((dEG g).differentiable (by simp) ‖x‖).hasDerivAt
  have hc : DifferentiableAt ℝ (chB g) ‖x‖ := by
    exact (((b2l g).differentiable (by simp) ‖x‖).sub
      ((dEG g).differentiable (by simp) ‖x‖)).div
        (differentiableAt_id.pow 2) (pow_ne_zero 2 hn)
  have hA := ha.comp_hasFDerivAt x (gGL hx)
  have hC := hc.hasDerivAt.comp_hasFDerivAt x (gGL hx)
  have hV := (innerSL ℝ v).hasFDerivAt (x := x)
  have hW := (innerSL ℝ w).hasFDerivAt (x := x)
  have hd := (hA.mul_const (inner ℝ v w)).add ((hC.mul hV).mul hW)
  change HasFDerivAt (fun y : cZ =>
    aEZ g ‖y‖ * inner ℝ v w +
      chB g ‖y‖ * inner ℝ v y * inner ℝ w y) _ x at hd
  have heq : (fun y : cZ => g.inner y v w) =ᶠ[𝓝 x]
      (fun y => aEZ g ‖y‖ * inner ℝ v w +
        chB g ‖y‖ * inner ℝ v y * inner ℝ w y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [lRm g nY hy]
    simp only [chB, real_inner_comm v y, real_inner_comm w y]
    ring
  rw [heq.fderiv_eq, hd.fderiv]
  simp only [add_apply, smul_apply, Pi.mul_apply, Function.comp_apply,
    smul_eq_mul, innerSL_apply_apply,
    real_inner_comm v x, real_inner_comm w x, real_inner_comm v u, real_inner_comm w u]
  ring
theorem xeI
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {x : cZ} (hx : x ≠ 0) (u v w : cZ) :
    2 * g.inner x (D.connection (fun _ : cZ => v) x u) w =
      deriv (aEZ g) ‖x‖ / ‖x‖ *
        (inner ℝ x u * inner ℝ v w + inner ℝ x v * inner ℝ u w -
          inner ℝ x w * inner ℝ u v) +
        deriv (chB g) ‖x‖ / ‖x‖ *
          inner ℝ x u * inner ℝ x v * inner ℝ x w +
        2 * chB g ‖x‖ * inner ℝ u v * inner ℝ x w := by
  rw [D.bZK,
    lTG g nY hx,
    lTG g nY hx,
    lTG g nY hx]
  rw [real_inner_comm w u, real_inner_comm v u, real_inner_comm w v]
  ring
end PoincareMT.lN.Uniqueness
end
section
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace PoincareMT.q6
local instance {E : Type*} [Qb E] [Qc ℝ E] :
    Qb (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance {E : Type*} [Qb E] [Qc ℝ E] :
    Qc ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem sUw
    {P E F : Type*} [Qb P] [Qc ℝ P]
    [Qb E] [Qc ℝ E]
    [Qb F] [Qc ℝ F]
    (N : P × (ℝ × E) → F) (x : P) (v : E) {t C : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (degree : ℝ)
    (hN : DifferentiableAt ℝ N (x, t, t • v))
    (hC : ‖fderiv ℝ N (x, t, t • v)‖ ≤ C) :
    DifferentiableAt ℝ (fun z : P × E => t ^ degree • N (z.1, t, t • z.2)) (x, v) ∧
      ‖fderiv ℝ (fun z : P × E => t ^ degree • N (z.1, t, t • z.2)) (x, v)‖ ≤
        C * t ^ degree := by
  let L : (P × E) →L[ℝ] P × (ℝ × E) :=
    (ContinuousLinearMap.fst ℝ P E).prod
      ((0 : (P × E) →L[ℝ] ℝ).prod (t • ContinuousLinearMap.snd ℝ P E))
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound (by norm_num)
    intro z
    change max ‖z.1‖ (max ‖(0 : ℝ)‖ ‖t • z.2‖) ≤ 1 * ‖z‖
    simp only [Prod.norm_def, norm_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht, one_mul]
    exact max_le (le_max_left _ _) (max_le (by positivity)
      ((mul_le_mul_of_nonneg_right ht1 (norm_nonneg z.2)).trans (by simp)))
  have harg : HasFDerivAt (fun z : P × E => (z.1, t, t • z.2)) L (x, v) :=
    hasFDerivAt_fst.prodMk
      ((hasFDerivAt_const t (x, v)).prodMk (hasFDerivAt_snd.const_smul t))
  have hd := (hN.hasFDerivAt.comp (x, v) harg).const_smul (t ^ degree)
  change HasFDerivAt (fun z : P × E => t ^ degree • N (z.1, t, t • z.2))
    (t ^ degree • (fderiv ℝ N (x, t, t • v)).comp L) (x, v) at hd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
  calc
    _ ≤ t ^ degree * (‖fderiv ℝ N (x, t, t • v)‖ * ‖L‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
        (Real.rpow_nonneg ht.le _)
    _ ≤ t ^ degree * (C * 1) := mul_le_mul_of_nonneg_left
      (mul_le_mul hC hL (norm_nonneg L) ((norm_nonneg _).trans hC))
      (Real.rpow_nonneg ht.le _)
    _ = _ := by ring
theorem nWP
    {p : ℕ} {E F : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qc ℝ F]
    {O K : Set (Qa ℝ (Fin p))}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (A : Qa ℝ (Fin p) × E → F)
    (N : Qa ℝ (Fin p) × (ℝ × E) → F)
    {degree : ℝ} (hdegree : -2 ≤ degree)
    (hA : ContDiffOn ℝ 1 A (O ×ˢ Set.univ))
    (hN : ∀ x ∈ O, ∀ t : ℝ, ∀ v : E,
      0 ≤ t → t ^ 2 + ‖v‖ ^ 2 = 1 → ContDiffAt ℝ 1 N (x, t, v))
    (jg : ∀ x ∈ O, ∀ t : ℝ, 0 < t → ∀ v : E,
      A (x, v) = t ^ degree • N (x, t, t • v)) :
    ∃ (G : Qa ℝ (Fin p) × E → F) (C : ℝ),
      ContDiff ℝ 1 G ∧ 0 < C ∧
      (∀ z, ‖fderiv ℝ G z‖ ≤ C * (1 + ‖z‖ ^ 2)) ∧
      ∀ x ∈ K, ∀ v : E, G =ᶠ[𝓝 (x, v)] A := by
  obtain ⟨δ, χ, hδ, _, hχ, hχc, _, awy, hχO⟩ :=
    Poincare.Analysis.Sobolev.Euclidean.gmA hK hO hKO
  let G : Qa ℝ (Fin p) × E → F := fun z => χ z.1 • A z
  let T : Qa ℝ (Fin p) × (ℝ × E) → F := fun z => χ z.1 • N z
  have hG : ContDiff ℝ 1 G := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z.1 ∈ O
    · exact (((hχ.of_le (by simp)).contDiffAt).comp z contDiffAt_fst).smul
        (hA.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩))
    · have hzt : z.1 ∉ tsupport χ := fun ht => hz (hχO ht)
      have he : G =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [continuousAt_fst.preimage_mem_nhds
          ((isClosed_tsupport χ).isOpen_compl.mem_nhds hzt)] with y hy
        simp only [G, image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  obtain ⟨C, hC, hbound⟩ := nV9 hχc.isCompact T (by
    rintro ⟨x, t, v⟩ ⟨hx, ht, hv⟩
    exact (((hχ.of_le (by simp)).contDiffAt).comp _ contDiffAt_fst).smul
      (hN x (hχO hx) t v ht hv))
  refine ⟨G, C, hG, hC, ?_, ?_⟩
  · rintro ⟨x, v⟩
    by_cases hx : x ∈ tsupport χ
    · obtain ⟨t, ht, hu, ht1⟩ := nV8 v
      have he : G =ᶠ[𝓝 (x, v)]
          fun z => t ^ degree • T (z.1, t, t • z.2) := by
        filter_upwards [continuousAt_fst.preimage_mem_nhds (hO.mem_nhds (hχO hx))] with z hz
        dsimp only [G, T]
        rw [jg z.1 hz t ht z.2, smul_smul, smul_smul, mul_comm]
      have hT : DifferentiableAt ℝ T (x, t, t • v) :=
        (((hχ.of_le (by simp)).contDiffAt.comp _ contDiffAt_fst).smul
          (hN x (hχO hx) t (t • v) ht.le hu)).differentiableAt (by norm_num)
      have hb := (sUw T x v ht ht1 degree hT
        (hbound x hx t (t • v) ht.le hu)).2
      have hnorm : t ^ (-2 : ℝ) = 1 + ‖v‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow] at hu
        rw [Real.rpow_neg ht.le, Real.rpow_two]
        field_simp
        nlinarith [hu]
      have a0p : t ^ degree ≤ 1 + ‖v‖ ^ 2 := by
        rw [← hnorm]
        exact Real.rpow_le_rpow_of_exponent_ge ht ht1 hdegree
      have hv : ‖v‖ ≤ ‖(x, v)‖ := le_max_right _ _
      rw [he.fderiv_eq]
      exact hb.trans ((mul_le_mul_of_nonneg_left a0p hC.le).trans
        (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg v]) hC.le))
    · have he : G =ᶠ[𝓝 (x, v)] fun _ => 0 := by
        filter_upwards [continuousAt_fst.preimage_mem_nhds
          ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx)] with z hz
        simp only [G, image_eq_zero_of_notMem_tsupport hz, zero_smul]
      rw [he.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
      positivity
  · intro x hx v
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ K hx))] with z hz
    simp only [G, awy z.1 (Metric.thickening_subset_cthickening δ K hz), one_smul]
theorem sUx
    {p : ℕ} {E : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    {O K : Set (Qa ℝ (Fin p))}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (B : Qa ℝ (Fin p) → E →L[ℝ] E →L[ℝ] ℝ)
    (c a : Qa ℝ (Fin p) → ℝ) {alpha : ℝ} (ha : alpha ≤ 3 / 2)
    (hB : ContDiffOn ℝ 1 B O) (hc : ContDiffOn ℝ 1 c O) (haa : ContDiffOn ℝ 1 a O)
    (hcpos : ∀ x ∈ O, 0 < c x) (am1 : ∀ x ∈ O, ∀ v ≠ 0, 0 < B x v v) :
    ∃ (G : Qa ℝ (Fin p) × E → E →L[ℝ] ℝ) (C : ℝ),
      ContDiff ℝ 1 G ∧ 0 < C ∧
      (∀ z, ‖fderiv ℝ G z‖ ≤ C * (1 + ‖z‖ ^ 2)) ∧
      ∀ x ∈ K, ∀ v : E,
        G =ᶠ[𝓝 (x, v)] fun z => a z.1 • bVX (B z.1) (c z.1) alpha z.2 := by
  let A : Qa ℝ (Fin p) × E → E →L[ℝ] ℝ :=
    fun z => a z.1 • bVX (B z.1) (c z.1) alpha z.2
  let N : Qa ℝ (Fin p) × (ℝ × E) → E →L[ℝ] ℝ :=
    fun z => a z.1 • bVX (B z.1) (z.2.1 ^ 2 * c z.1) alpha z.2.2
  have cF7 (x : Qa ℝ (Fin p)) (hx : x ∈ O) (v : E) : 0 ≤ B x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (am1 x hx v hv).le
  have hNs (x : Qa ℝ (Fin p)) (hx : x ∈ O) (t : ℝ) (v : E)
      (hp : 0 < t ^ 2 * c x + B x v v) : ContDiffAt ℝ 1 N (x, t, v) :=
    ((haa.contDiffAt (hO.mem_nhds hx)).comp _ contDiffAt_fst).smul
      (nWa B c alpha
        (hB.contDiffAt (hO.mem_nhds hx)) (hc.contDiffAt (hO.mem_nhds hx)) hp)
  apply nWP hO hK hKO A N (by linarith : -2 ≤ 1 - 2 * alpha)
  · intro z hz
    have hp : 0 < (1 : ℝ) ^ 2 * c z.1 + B z.1 z.2 z.2 := by
      simpa only [one_pow, one_mul] using add_pos_of_pos_of_nonneg
        (hcpos z.1 hz.1) (cF7 z.1 hz.1 z.2)
    have hd := (hNs z.1 hz.1 1 z.2 hp).comp z
      (show ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin p) × E => (y.1, (1 : ℝ), y.2)) z by
        fun_prop)
    change ContDiffAt ℝ 1
      (fun y => a y.1 • bVX (B y.1) ((1 : ℝ) ^ 2 * c y.1) alpha y.2) z at hd
    simpa only [A, one_pow, one_mul] using hd.contDiffWithinAt
  · intro x hx t v _ hu
    apply hNs x hx t v
    by_cases hv : v = 0
    · have ht2 : t ^ 2 = 1 := by simpa [hv] using hu
      simpa [hv, ht2] using hcpos x hx
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (hcpos x hx).le)
        (am1 x hx v hv)
  · intro x hx t ht v
    dsimp only [A, N]
    rw [nV7 (B x) (cF7 x hx) (hcpos x hx) ht alpha v]
    simp only [smul_smul, mul_comm]
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (Qa ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [CompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local instance aeXv : Qb (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXw : Qc ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeXx :
    Qb (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXy :
    Qc ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 3200000 in
theorem nTE
    (g : RiemannianMetric n M) {d : ℕ} (e : M → EuclideanSpace ℝ (Fin d))
    (he : ContMDiff (𝓡 n) (𝓡 d) ∞ e) (yA : aKE (n := n) e)
    (alpha : ℕ → ℝ) (f : ℕ → aZ → M)
    (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (ha : Tendsto alpha atTop (𝓝 1)) (har : ∀ j, 1 ≤ alpha j ∧ alpha j ≤ 2)
    (heq : ∀ j, dxD g (alpha j) (f j))
    (center : ℕ → aZ) (scale : ℕ → ℝ)
    (hs : ∀ j, 0 < scale j ∧ scale j ≤ 1) {s0 : ℝ}
    (jg : Tendsto scale atTop (𝓝 s0))
    (v0 : C(aW, M)) (hv0 : ContMDiff (𝓡 2) (𝓡 n) 1 v0)
    (hlim : Tendsto (fun j => (⟨(fun z =>
        f j ((chartAt aW (center j)).symm (scale j • z))),
      ((hf j).comp ((aTh (center j)).comp
        (contDiff_id.const_smul (scale j)).contMDiff)).continuous⟩ : C(aW, M)))
      atTop (𝓝 v0))
    (ae5 : TendstoLocallyUniformly (fun j z =>
      e (f j ((chartAt aW (center j)).symm (scale j • z)))) (e ∘ v0) atTop)
    (hderiv : TendstoLocallyUniformly (fun j => fderiv ℝ (fun z =>
      e (f j ((chartAt aW (center j)).symm (scale j • z)))))
      (fderiv ℝ (e ∘ v0)) atTop)
    (zQ : ∀ j z, agl g
      (fun y => f j ((chartAt aW (center j)).symm (scale j • y))) z ≤ 1 / 2)
    (hq : ∀ j z, 2 * agl g
      (fun y => f j ((chartAt aW (center j)).symm (scale j • y))) z /
        alG (scale j • z) ∈ Icc 0 1) (a : aW) :
    ∃ (p : M) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] E) (R : ℝ), 0 < R ∧
      (∀ z ∈ Metric.closedBall a R, v0 z ∈ (extChartAt (𝓡 n) p).source ∧
        (fun q => L (e q)) =ᶠ[𝓝 (v0 z)] extChartAt (𝓡 n) p) ∧
      let u := fun z => L (e (v0 z))
      aRJ g p 1 u (fun i z => fderiv ℝ u z (b i)) a R := by
  let v := fun j z => f j ((chartAt aW (center j)).symm (scale j • z))
  have hv (j : ℕ) : ContMDiff (𝓡 2) (𝓡 n) ∞ (v j) :=
    (hf j).comp ((aTh (center j)).comp
      (contDiff_id.const_smul (scale j)).contMDiff)
  obtain ⟨p, L, r, R, hr, hR, hKt, eIo, htail⟩ := nTF e yA
    (fun j => (⟨v j, (hv j).continuous⟩ : C(aW, M))) v0 hlim a
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let K := Metric.closedBall ((extChartAt (𝓡 n) p) (v0 a)) r
  let U := fun j z => L (e (v (j + N) z))
  let U0 := fun z => L (e (v0 z))
  let lambda := fun j z => alG (scale (j + N) • z)
  let enM := fun z => alG (s0 • z)
  let rho := fun j => scale (j + N)
  let c := fun j => alpha (j + N) - 1
  let G := g.c7 (extChartAt (𝓡 n) p).symm
  have hshift : Tendsto (fun j : ℕ => j + N) atTop atTop :=
    (strictMono_nat_of_lt_succ (fun j => by omega)).tendsto_atTop
  have hU (j : ℕ) : ContDiff ℝ ∞ (U j) :=
    L.contDiff.comp (contMDiff_iff_contDiff.mp (he.comp (hv (j + N))))
  have hU0 : ContDiff ℝ 1 U0 :=
    L.contDiff.comp (contMDiff_iff_contDiff.mp ((he.of_le (by simp)).comp hv0))
  have lC (j : ℕ) (z : aW) (hz : z ∈ Metric.closedBall a R) :=
    hN (j + N) (Nat.le_add_left _ _) z hz
  have htarget (j : ℕ) (z : aW) (hz : z ∈ Metric.closedBall a R) : U j z ∈ K := by
    have hx := lC j z hz
    have heq : U j z = (extChartAt (𝓡 n) p) (v (j + N) z) := hx.2.2.self_of_nhds
    rw [heq]
    exact Metric.ball_subset_closedBall hx.2.1
  have e97 (z : aW) (hz : z ∈ Metric.closedBall a R) : U0 z ∈ K := by
    have hx := eIo z hz
    have heq : U0 z = (extChartAt (𝓡 n) p) (v0 z) := hx.2.2.self_of_nhds
    rw [heq]
    exact Metric.ball_subset_closedBall hx.2.1
  have hdU (j : ℕ) (z : aW) :
      fderiv ℝ (U j) z = L.comp (fderiv ℝ (e ∘ v (j + N)) z) :=
    (L.hasFDerivAt.comp z
      (((contMDiff_iff_contDiff.mp (he.comp (hv (j + N)))).differentiable
        (by simp)) z).hasFDerivAt).fderiv
  have sKW (z : aW) : fderiv ℝ U0 z = L.comp (fderiv ℝ (e ∘ v0) z) :=
    (L.hasFDerivAt.comp z
      ((contMDiff_iff_contDiff.mp ((he.of_le (by simp)).comp hv0)).differentiable_one
        z).hasFDerivAt).fderiv
  have hUl (z : aW) : Tendsto (fun j => U j z) atTop (𝓝 (U0 z)) :=
    (L.continuous.tendsto _).comp
      ((ae5.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)).comp hshift)
  have sKX (z : aW) :
      Tendsto (fun j => fderiv ℝ (U j) z) atTop (𝓝 (fderiv ℝ U0 z)) := by
    have hcomp : Continuous (fun A : aW →L[ℝ] EuclideanSpace ℝ (Fin d) => L.comp A) :=
      continuous_const.clm_comp continuous_id
    have h := (hcomp.tendsto (fderiv ℝ (e ∘ v0) z)).comp
      ((hderiv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)).comp hshift)
    simpa only [hdU, sKW, v, Function.comp_def] using! h
  have aaY (j : ℕ) : ContDiff ℝ ∞ (lambda j) :=
    buW.1.comp (contDiff_id.const_smul (scale (j + N)))
  have hll (z : aW) : Tendsto (fun j => lambda j z) atTop (𝓝 (enM z)) :=
    (buW.1.continuous.tendsto _).comp
      ((jg.comp hshift).smul_const z)
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa only [c, Function.comp_apply, sub_self] using (ha.comp hshift).sub_const 1
  have hG (y : E) (hy : y ∈ K) : ContDiffAt ℝ ∞ G y :=
    (g.apf p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hKt hy))
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (show ContinuousOn G K from fun y hy => (hG y hy).continuousAt.continuousWithinAt)
  obtain ⟨C1, hC1⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ G) K from fun y hy =>
      ((hG y hy).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  let C := max 0 (max C0 C1)
  have hC : 0 ≤ C := le_max_left _ _
  have hcoeff (j : ℕ) (z : aW) (hz : z ∈ Metric.ball a R) :
      ‖G (U j z)‖ ≤ C ∧ ‖fderiv ℝ G (U j z)‖ ≤ C := by
    have hx := htarget j z (Metric.ball_subset_closedBall hz)
    exact ⟨(hC0 _ hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hC1 _ hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨B, hB, hd⟩ := gmM g e (he.of_le (by simp))
  let D := ‖L‖ * Real.sqrt (2 * B)
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have oR (j : ℕ) (z : aW) (i : Fin 2) : ‖fderiv ℝ (U j) z (b i)‖ ≤ D := by
    have h0 := hd (v (j + N)) ((hv (j + N)).of_le (by simp)) z 0
    have h1 := hd (v (j + N)) ((hv (j + N)).of_le (by simp)) z 1
    have hop := jhx (fderiv ℝ (e ∘ v (j + N)) z)
    have hnorm : ‖fderiv ℝ (e ∘ v (j + N)) z‖ ≤ Real.sqrt (2 * B) := by
      have yT := Real.sq_sqrt (show 0 ≤ 2 * B by positivity)
      nlinarith [mul_le_mul_of_nonneg_left (zQ (j + N) z) hB,
        norm_nonneg (fderiv ℝ (e ∘ v (j + N)) z), Real.sqrt_nonneg (2 * B)]
    rw [hdU, ContinuousLinearMap.comp_apply]
    calc
      _ ≤ ‖L‖ * ‖fderiv ℝ (e ∘ v (j + N)) z (b i)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖fderiv ℝ (e ∘ v (j + N)) z‖ * ‖b i‖) := by
        gcongr
        exact (fderiv ℝ (e ∘ v (j + N)) z).le_opNorm _
      _ ≤ D := by simpa only [OrthonormalBasis.norm_eq_one, mul_one] using
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg L)
  have hql (j : ℕ) (z : aW) (hz : z ∈ Metric.ball a R) :
      (∑ i : Fin 2, G (U j z) (fderiv ℝ (U j) z (b i))
        (fderiv ℝ (U j) z (b i))) / lambda j z ∈ Icc 0 1 := by
    have hx := lC j z (Metric.ball_subset_closedBall hz)
    have h := sKY g e p L (v (j + N)) ((hv (j + N)).of_le (by simp))
      z hx.1 hx.2.2
    change 2 * agl g (v (j + N)) z = _ at h
    rw [← h]
    exact hq (j + N) z
  have bVO (j : ℕ) (z : aW) (hz : z ∈ Metric.ball a R) :
      let Gamma := abq.aaZ G
      let w := fun y => ((rho j) ^ 2 + (∑ i : Fin 2,
        G (U j y) (fderiv ℝ (U j) y (b i)) (fderiv ℝ (U j) y (b i))) /
          lambda j y) ^ (c j)
      ∑ i : Fin 2, ah8.aco Gamma (U j)
        (fun y => w y • fderiv ℝ (U j) y (b i)) (b i) z = 0 := by
    have hx := lC j z (Metric.ball_subset_closedBall hz)
    apply nTG g e p L (v (j + N)) ((hv (j + N)).of_le (by simp))
      (lambda j) (rho j) (c j) z hx.1 hx.2.2
    simpa only [v, lambda, rho, c, zero_add] using
      nTH g (hf (j + N)) (heq (j + N))
        (center (j + N)) 0 (scale (j + N)) p z
        (by simpa only [zero_add, v, ContinuousMap.coe_mk] using hx.1)
  refine ⟨p, L, R, hR, (fun z hz => ⟨(eIo z hz).1, (eIo z hz).2.2⟩), ?_⟩
  apply sKZ g p U0 hU0 a hR
    (fun z hz => hKt (e97 z hz))
  intro phi hp bxj hsupport
  exact sK0 g p U U0 lambda enM rho c a hC hD
    (fun j => (hU j).contDiffOn) (fun j => (aaY j).contDiffOn)
    (fun j z hz => hKt (htarget j z (Metric.ball_subset_closedBall hz)))
    (fun z hz => hKt (e97 z (Metric.ball_subset_closedBall hz)))
    (fun z _ => hUl z) (fun z _ => sKX z) (fun z _ => hll z)
    (fun z _ => buW.2 _) (fun j z _ => buW.2 _)
    (jg.comp hshift) (fun j => (hs (j + N)).1) (fun j => (hs (j + N)).2) hc
    (fun j => sub_nonneg.mpr (har (j + N)).1)
    (fun j => by dsimp only [c]; linarith [(har (j + N)).2])
    hcoeff (fun j z _ => oR j z) hql bVO phi hp bxj hsupport
end PoincareMT.q6
end
end
section
noncomputable section
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open adw Poincare.Geometry.Euclidean Poincare.Geometry.Manifold
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
theorem zOh
    {v : E3} {g : S2 → E3} {B : Set Real}
    {D : adw v g B} {C : Set S2} {h : S2 → Real} {a b : Real}
    (A : blD D C h a b)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (hDb : D.center ≤ b) (haD : a < D.center)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q)))
    {w : Real} (hw : 0 < w)
    (hconstant : ∀ t ∈ Icc a (a + w),
      range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
        (g (A.chart (q, t)))) =
      range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
        (g (A.chart (q, a))))) :
    ∃ d u : Real, D.center < d ∧ 0 < u ∧ u < w ∧ a + u < d - u ∧
      ∃ Q : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v),
      ∃ S : Set E3, IsCompact S ∧
      ∃ R : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (D.aBK.trans Q.symm) '' sphere (0 : Hemisphere.Plane v) 1 =
          range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
            (g (A.chart (q, a)))) ∧
        (∀ y ∉ S, R y = y) ∧
        (∀ y, inner Real v y ≤ a + u / 4 → R y = y) ∧
        R '' (g '' A.bGK a) =
          (agE D.avY d D.scale D.aIq
            (D.aBK.trans Q.symm) '' ah3 v) ∪
          (fun x : Real × Hemisphere.Plane v => x.1 • v + (x.2 : E3)) ''
            (Icc a d ×ˢ range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
              (g (A.chart (q, a))))) := by
  let J := arS D.avY
  let g' : S2 → E3 := J ∘ g
  have hg' : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g' := by
    apply bj0 (J.contMDiff.comp hg.contMDiff)
      (J.injective.comp hg.isEmbedding.injective)
    intro p
    rw [mfderiv_comp p (J.contMDiff.mdifferentiable (by simp) _)
      (hg.contMDiff.mdifferentiable (by simp) _)]
    exact (J.mfderivToContinuousLinearEquiv (by simp) (g p)).injective.comp
      (ccE hg p)
  have mve : ∀ p ∈ C,
      (fun q => -h q) =ᶠ[𝓝 p] (fun q => inner Real v (g' q)) := by
    intro p hp
    filter_upwards [acP p hp] with q hq
    change -h q = inner Real v (arS D.avY (g q))
    rw [aWU, hq]
  have hc : ∀ t ∈ Icc (-a - w) (-a),
      range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
        (g' (A.reflected.chart (q, t)))) =
      range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
        (g' (A.reflected.chart (q, -a)))) := by
    intro t ht
    have hh := hconstant (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [g', Function.comp_apply, J, jfx,
      A.f2F, neg_neg] using hh
  obtain ⟨d, u, hd, hu, huw, hsep, Q, S, hS, R₀, hQ, hfix, kF, j6⟩ :=
    qxb A.reflected hg'
      (neg_le_neg hDb) (neg_lt_neg haD) mve hw hc
  change d < -D.center at hd
  let R := (J.trans R₀).trans J
  have hR (y : E3) : R y = J (R₀ (J y)) := rfl
  refine ⟨-d, u, by linarith, hu, huw, by linarith, Q,
    J '' S, hS.image J.contMDiff.continuous, R, ?_, ?_, ?_, ?_⟩
  · simpa only [reflected, g', Function.comp_apply, J,
      A.f2F, jfx] using hQ
  · intro y hy
    have hnot : J y ∉ S := fun hh => hy
      ⟨J y, hh, cF9 D.avY y⟩
    rw [hR, hfix _ hnot]
    exact cF9 D.avY y
  · intro y hy
    have hj : -a - u / 4 ≤ inner Real v (J y) := by
      change -a - u / 4 ≤ inner Real v (arS D.avY y)
      rw [aWU]
      linarith
    rw [hR, kF _ hj]
    exact cF9 D.avY y
  · have himage : R '' (g '' A.bGK a) =
        J '' (R₀ '' (g' '' A.reflected.bGK (-a))) := by
      rw [← A.mrh a]
      simp only [R, Diffeomorph.coe_trans, image_comp, g']
    change R₀ '' (g' '' A.reflected.bGK (-a)) = _ at j6
    rw [himage, j6, image_union]
    have hcap : J '' (agE D.avY d (-D.scale)
        D.reflected.aIq (D.aBK.trans Q.symm) '' ah3 v) =
        agE D.avY (-d) D.scale D.aIq
          (D.aBK.trans Q.symm) '' ah3 v := by
      simpa only [neg_neg] using fC4
        D.avY d (-D.scale) D.reflected.aIq
        (D.aBK.trans Q.symm) (ah3 v)
    change J '' (agE D.avY d (-D.scale)
      D.reflected.aIq (D.aBK.trans Q.symm) '' ah3 v) ∪ _ = _
    rw [hcap]
    congr 1
    simp only [jfx, ← A.f2F]
    rw [image_image]
    ext y
    constructor
    · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
      refine ⟨(-t, x), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hx⟩, ?_⟩
      exact (emV D.avY t x).symm
    · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
      refine ⟨(-t, x), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hx⟩, ?_⟩
      simp only [J, emV, neg_neg]
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
