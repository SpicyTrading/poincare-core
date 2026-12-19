/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import PoincareCore.Part152
import PoincareCore.Part153
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => Diffeomorph
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => TangentSpace
local notation:max "Qh" => Continuous
local notation:max "Qi" => ContMDiff
local notation:max "Qj" => OpenPartialHomeomorph
local notation:max "Qk" => MDifferentiableAt
local notation:max "Ql" => IsCompact
local notation:max "Qm" => ContDiff
local notation:max "Qn" => IsLocalDiffeomorphAt
local notation:max "Qo" => SimplyConnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
open Poincare.Analysis.Calculus
open Poincare.Geometry.Riemannian.akh
universe u
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private noncomputable def dT8 (a b : Fin 3) :
    (n6 →L[ℝ] n6 →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (oK b)).comp
    (ContinuousLinearMap.apply ℝ (n6 →L[ℝ] ℝ)
      (oK a))
private theorem wP6 (a b : Fin 3) :
    ‖dT8 a b‖ ≤ 1 := by
  have hb (i : Fin 3) : ‖oK i‖ = 1 := by
    fin_cases i <;> simp [oK, Prod.norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro B
  simpa only [dT8, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, hb, mul_one, one_mul] using
      B.le_opNorm₂ (oK a) (oK b)
variable {M : Type u} [Qb M]
  [Qd E₃ M] [Qe (𝓡 3) ∞ M]
  [T3Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "OrdinaryFlow" => aza (I := I) (F := F) R
private local instance {K : Set ℝ} {L : akC.{u} K} :
    Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance {K : Set ℝ} {L : akC.{u} K} :
    Qd E₃ L.carrier.carrier := L.carrier.chartedSpace
private local instance {K : Set ℝ} {L : akC.{u} K} :
    Qe (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
theorem wP4
    (p : ℕ → (OrdinaryFlow).point) (mo : ∀ k, 0 < (OrdinaryFlow).scalar (p k))
    (aG4 : Tendsto (fun k => (OrdinaryFlow).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9
      (bo4 (OrdinaryFlow) p mo aG4) J)
    (hJ : UniqueDiffOn ℝ J) (hJI : Icc (-1 : ℝ) 0 ⊆ J)
    (N : d9 (C.limit.flow.metric 0))
    (z₀ : e8) (hz₀ : z₀.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (radius : ℝ) (m : ℕ) (rho : ℝ) (jD : 0 < rho) :
    ∃ V : Set e8, V ∈ 𝓝 z₀ ∧
      ∀ᶠ k : ℕ in atTop, ∀ z ∈ V, z.2 ∈ Icc (-radius) radius →
        ∀ s ∈ Icc (-1 : ℝ) 0, ∀ j ≤ m, ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh
              (avJ (C.embedding k) N.cO s)
              (chartAt E₂ z.1) y a b -
            vh
              (oP (C.limit.flow.metric s) N.cO)
              (chartAt E₂ z.1) y a b) (0, z.2)‖ < rho := by
  classical
  let a : C.limit.rS.carrier := N.cO z₀
  let c := extChartAt (𝓡 3) a
  obtain ⟨H, hH, haH, hHt⟩ := exists_compact_subset
    (isOpen_extChartAt_target (I := 𝓡 3) a) (mem_extChartAt_target (I := 𝓡 3) a)
  obtain ⟨D, hD, fVe⟩ := N.psY
    a z₀.1 z₀.2 radius (m + 1) hz₀ (mem_extChartAt_source a)
  choose B hB hbound using fun j : Fin (m + 1) =>
    dEs
      (E := n6) (F := E₃) (G := ℝ) j hD
  let B₀ : ℝ := ∑ j : Fin (m + 1), B j
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg (fun j _ => hB j)
  let eta := rho / (B₀ + 1)
  have jh : 0 < eta := div_pos jD (by linarith)
  have cQ : B₀ * eta < rho := by
    have jg : (B₀ + 1) * eta = rho := by
      dsimp [eta]
      field_simp
    nlinarith
  have hmap : ContinuousAt N.cO z₀ :=
    (N.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz₀⟩)).continuousAt
  have lC : ∀ᶠ z in 𝓝 z₀, N.cO z ∈ c.source :=
    hmap.tendsto.eventually ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))
  have irB : ∀ᶠ z in 𝓝 z₀, c (N.cO z) ∈ H :=
    ((continuousAt_extChartAt a).comp hmap).tendsto.eventually
      (mem_interior_iff_mem_nhds.mp haH)
  have aIm : ∀ᶠ z : e8 in 𝓝 z₀,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    continuous_snd.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hz₀)
  let V : Set e8 := {z | N.cO z ∈ c.source ∧
    c (N.cO z) ∈ H ∧ z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
    (z.2 ∈ Icc (-radius) radius → ∀ j ≤ m + 1,
      ‖iteratedFDeriv ℝ j (fun y : n6 =>
        c (N.cO ((chartAt E₂ z.1).symm y.1, y.2))) (0, z.2)‖ ≤ D)}
  have hV : V ∈ 𝓝 z₀ := by
    filter_upwards [lC, irB, aIm, fVe] with z hz₁ hz₂ hz₃ hz₄
    exact ⟨hz₁, hz₂, hz₃, hz₄⟩
  have hcompact : Ql (c.symm '' H) :=
    hH.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hHt)
  obtain ⟨j₀, hj₀⟩ := C.aoZ hcompact
  have hdom : Icc (-1 : ℝ) 0 ×ˢ H ⊆ {z | z ∈ aXr C.limit a ∧
      c.symm z.2 ∈ C.exhaustion.space j₀} := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨⟨hJI hs, hHt hy⟩, hj₀ ⟨y, hy, rfl⟩⟩
  obtain ⟨k₀, dp2, hk₀⟩ := lMT
    R p mo aG4 C hJ a j₀ m (Icc (-1 : ℝ) 0 ×ˢ H)
      (isCompact_Icc.prod hH) hdom eta jh
  refine ⟨V, hV, ?_⟩
  filter_upwards [eventually_ge_atTop k₀] with k hk z hz jPf s hs j hj i l
  rcases hz with ⟨eRd, hzH, cmo, irC⟩
  let φ : n6 → C.limit.rS.carrier := fun y =>
    N.cO ((chartAt E₂ z.1).symm y.1, y.2)
  let f : n6 → E₃ := c ∘ φ
  let x : n6 := (0, z.2)
  let T : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ := fun y =>
    bJp (C.embedding k) a s y - bJq C.limit a s y
  have hφx : φ x = N.cO z := by simp only [φ, x, a9O]
  have hfx : f x = c (N.cO z) := congrArg c hφx
  have hsource := (hk₀ k hk).1
    (show (s, c (N.cO z)) ∈ Icc (-1 : ℝ) 0 ×ˢ H from ⟨hs, hzH⟩)
  have w7 : c.symm (f x) ∈ C.exhaustion.space k := by
    rw [hfx]
    exact C.exhaustion.avu (dp2.trans hk) (hj₀ ⟨_, hzH, rfl⟩)
  have hN : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ N.cO
      ((chartAt E₂ z.1).symm x.1, x.2) := by
    simpa only [x, a9O] using
      N.acz.contMDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, cmo⟩)
  have hφ : ContMDiffAt 𝓘(ℝ, n6) (𝓡 3) ∞ φ x :=
    hN.comp x (byl z.1 x)
  have flN : φ x ∈ c.source := by rw [hφx]; exact eRd
  have hf : ContDiffAt ℝ ∞ f x := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_extChartAt (I := 𝓡 3) (x := a) (n := ∞)).contMDiffAt
      (by simpa only [extChartAt_source] using
        (isOpen_extChartAt_source a).mem_nhds flN)).comp x hφ)
  have hT : ContDiffAt ℝ ∞ T (f x) :=
    (lMU R (C.embedding k)
      (C.exhaustion.ak0 k) (convex_Icc _ _).isPreconnected hsource.1 a
      ⟨by rw [hfx]; exact hsource.2, w7⟩).sub
      (jO2 C.limit a (hJI hs)
        (by rw [hfx]; exact hHt hzH))
  have cnu (r : ℕ) (hr : r ≤ j) : ‖iteratedFDeriv ℝ r T (f x)‖ ≤ eta := by
    rw [hfx]
    exact ((hk₀ k hk).2 (s, c (N.cO z)) ⟨hs, hzH⟩ r (hr.trans hj)).le
  let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have bEK := hbound j' f T x hf hT
    (fun r hr => irC jPf r (hr.trans (Nat.add_le_add_right hj 1))) eta jh.le cnu
  let P := fun y => (T (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y)
  have hP : ContDiffAt ℝ ∞ P x := hf.ewk hT
  have heq : (fun y => vh
      (avJ (C.embedding k) N.cO s) (chartAt E₂ z.1) y i l -
      vh
        (oP (C.limit.flow.metric s) N.cO)
        (chartAt E₂ z.1) y i l) =ᶠ[𝓝 x] (dT8 i l) ∘ P := by
    have iJ := hφ.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_source a).mem_nhds flN)
    have wP8 : ∀ᶠ y : n6 in 𝓝 x,
        y.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      continuous_snd.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds cmo)
    filter_upwards [iJ, wP8] with y hy irD
    exact wPN (C.embedding k) N.cO
      z.1 a hsource.1 y ((N.acz.contMDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, irD⟩)).mdifferentiableAt
          (by simp)) hy i l
  rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
  have hpost := (dT8 i l).norm_iteratedFDeriv_comp_left
    hP (by exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j P x‖ := hpost.trans
      ((mul_le_mul_of_nonneg_right (wP6 i l)
        (norm_nonneg _)).trans_eq (one_mul _))
    _ ≤ B j' * eta := bEK
    _ ≤ B₀ * eta := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun r _ => hB r) (Finset.mem_univ j')) jh.le
    _ < rho := cQ
end PoincareMT.nD
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.akh
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M N : Type*} [Qb M] [Qb N]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
omit [Qe (𝓡 n) ∞ M] in
private theorem sBO
    {f k : M → N} {p : M} {γ : ℝ → M} (hγ : Qk 𝓘(ℝ, ℝ) (𝓡 n) γ 0)
    (hγ0 : γ 0 = p) (hf : Qk (𝓡 n) (𝓡 n) f p)
    (hk : Qk (𝓡 n) (𝓡 n) k p) (hpos : f p = k p)
    (hder : mfderiv (𝓡 n) (𝓡 n) f p = mfderiv (𝓡 n) (𝓡 n) k p) :
    deriv (fun t => extChartAt (𝓡 n) (f p) (f (γ t))) 0 =
      deriv (fun t => extChartAt (𝓡 n) (f p) (k (γ t))) 0 := by
  subst p
  let c := extChartAt (𝓡 n) (f (γ 0))
  have hcf : Qk (𝓡 n) (𝓡 n) c (f (γ 0)) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hck : Qk (𝓡 n) (𝓡 n) c (k (γ 0)) := hpos ▸ hcf
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (c ∘ f ∘ γ) 0 =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (c ∘ k ∘ γ) 0 := by
    rw [mfderiv_comp 0 hcf (hf.comp 0 hγ), mfderiv_comp 0 hck (hk.comp 0 hγ),
      mfderiv_comp 0 hf hγ, mfderiv_comp 0 hk hγ, hder]
    simp only [Function.comp_apply]
    erw [hpos]
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at hd
  exact congrArg (fun L => L 1) hd
theorem kIt [T2Space M] [CompactSpace M] [T2Space N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    {f k : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hk : Qf (𝓡 n) (𝓡 n) ∞ k U)
    (cOe : ∀ x ∈ U, ∀ v w : Qg (𝓡 n) x,
      g.inner x v w = h.inner (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w))
    (d26 : ∀ x ∈ U, ∀ v w : Qg (𝓡 n) x,
      g.inner x v w = h.inner (k x)
        (mfderiv (𝓡 n) (𝓡 n) k x v) (mfderiv (𝓡 n) (𝓡 n) k x w))
    {p : M} (hp : p ∈ U) (hpos : f p = k p)
    (hder : mfderiv (𝓡 n) (𝓡 n) f p = mfderiv (𝓡 n) (𝓡 n) k p) :
    f =ᶠ[𝓝 p] k := by
  obtain ⟨L, e, hL, he, he0, hed, ow⟩ :=
    g.dMs p (R := 1)
      (by norm_num) isClosed_closure.isCompact
  have cd9 := he.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simp : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 1))
  have hnorm := g.bZM p cd9 he0 hed hL
  have hbij : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e 0) :=
    (RiemannianMetric.aFI n).aXJ g 0 hnorm
  have hmap : map e (𝓝 0) = 𝓝 p := by
    rw [Poincare.bVy cd9 hbij, he0]
  have iJ : Metric.ball (0 : Qa ℝ (Fin n)) 1 ∩ e ⁻¹' U ∈ 𝓝 0 :=
    inter_mem (Metric.isOpen_ball.mem_nhds (by simp))
      (cd9.continuousAt.preimage_mem_nhds (he0.symm ▸ hU.mem_nhds hp))
  obtain ⟨r, hr, aQe⟩ := Metric.mem_nhds_iff.mp iJ
  rw [← hmap]
  change ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), f (e v) = k (e v)
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with v hv
  have hv1 := (aQe hv).1
  let γ : ℝ → M := fun t => e (t • v)
  have hdomain (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • v ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt (by simpa using hv)
  have hγ : g.og γ (Icc (0 : ℝ) 1) :=
    fun t ht => (ow v hv1).1 t (aQe (hdomain t ht)).1
  have hγU : MapsTo γ (Icc (0 : ℝ) 1) U := fun t ht => (aQe (hdomain t ht)).2
  have hγ0 : γ 0 = p := by simpa [γ] using he0
  have hfg := hγ.gly hU hf cOe hγU
  have hkg := hγ.gly hU hk d26 hγU
  have abx := sBO
    ((hγ.contMDiffAt (by simp : (0 : ℝ) ∈ Icc 0 1)).mdifferentiableAt (by simp))
    hγ0 ((hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hk.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)) hpos hder
  have heq := hfg.b4f hkg (convex_Icc _ _).isPreconnected
    (t₀ := 0) (by simp) (f p)
    (by simpa only [Function.comp_apply, hγ0] using mem_extChartAt_source (f p))
    (by simpa only [Function.comp_apply, hγ0] using hpos) abx
  simpa only [Function.comp_apply, γ, one_smul] using (heq 1 (by simp)).self_of_nhds
omit [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N] in
private theorem sBP
    {f k : M → N} {p : M}
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f p)
    (hk : ContMDiffAt (𝓡 n) (𝓡 n) ∞ k p) (hpos : f p = k p)
    (hfreq : ∃ᶠ x in 𝓝 p, f =ᶠ[𝓝 x] k) :
    mfderiv (𝓡 n) (𝓡 n) f p = mfderiv (𝓡 n) (𝓡 n) k p := by
  let c := extChartAt (𝓡 n) p
  let d := extChartAt (𝓡 n) (f p)
  let F := d ∘ f ∘ c.symm
  let K := d ∘ k ∘ c.symm
  have hF : ContDiffAt ℝ ∞ F (c p) := by
    simpa [F, c, d, writtenInExtChartAt, contDiffWithinAt_univ]
      using (contMDiffAt_iff.mp hf).2
  have hK : ContDiffAt ℝ ∞ K (c p) := by
    simpa [K, c, d, hpos, writtenInExtChartAt, contDiffWithinAt_univ]
      using (contMDiffAt_iff.mp hk).2
  have cxT : map c.symm (𝓝 (c p)) = 𝓝 p := by
    simpa [c] using map_extChartAt_symm_nhdsWithin_range (I := 𝓡 n) p
  have sBQ : ∃ᶠ y in 𝓝 (c p), f =ᶠ[𝓝 (c.symm y)] k := by
    rw [← cxT] at hfreq
    exact hfreq
  have sBR : ∃ᶠ y in 𝓝 (c p), fderiv ℝ F y = fderiv ℝ K y := by
    apply (sBQ.and_eventually
      (extChartAt_target_mem_nhds' (mem_extChartAt_target p))).mono
    intro y hy
    have hc : ContinuousAt c.symm y :=
      (continuousOn_extChartAt_symm p y hy.2).continuousAt
        (extChartAt_target_mem_nhds' hy.2)
    exact ((hy.1.comp_tendsto hc).fun_comp d).fderiv_eq
  have hd := tendsto_nhds_unique_of_frequently_eq
    (hF.fderiv_right (m := ∞) (by simp)).continuousAt
    (hK.fderiv_right (m := ∞) (by simp)).continuousAt sBR
  have hdf : mfderiv (𝓡 n) (𝓡 n) f p = fderiv ℝ F (c p) := by
    rw [mfderiv, if_pos (hf.mdifferentiableAt (by simp))]
    simp [F, c, d, writtenInExtChartAt]
  have hdk : mfderiv (𝓡 n) (𝓡 n) k p = fderiv ℝ K (c p) := by
    rw [mfderiv, if_pos (hk.mdifferentiableAt (by simp))]
    simp [K, c, d, hpos, writtenInExtChartAt]
  exact hdf.trans (hd.trans hdk.symm)
theorem jfI [T2Space M] [CompactSpace M] [T2Space N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    {f k : M → N} {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hk : Qf (𝓡 n) (𝓡 n) ∞ k U)
    (cOe : ∀ x ∈ U, ∀ v w : Qg (𝓡 n) x,
      g.inner x v w = h.inner (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w))
    (d26 : ∀ x ∈ U, ∀ v w : Qg (𝓡 n) x,
      g.inner x v w = h.inner (k x)
        (mfderiv (𝓡 n) (𝓡 n) k x v) (mfderiv (𝓡 n) (𝓡 n) k x w))
    {p : M} (hp : p ∈ U) (hpos : f p = k p)
    (hder : mfderiv (𝓡 n) (𝓡 n) f p = mfderiv (𝓡 n) (𝓡 n) k p) :
    EqOn f k U := by
  let G : Set M := {x | f =ᶠ[𝓝 x] k}
  have hGo : IsOpen G := isOpen_setOfPred_eventually_nhds
  have hpG : p ∈ G := kIt g h hU hf hk cOe d26 hp hpos hder
  have hGc : closure G ∩ U ⊆ G := by
    intro x hx
    have hfreq : ∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] k := mem_closure_iff_frequently.mp hx.1
    have hfx := hf.contMDiffAt (hU.mem_nhds hx.2)
    have hkx := hk.contMDiffAt (hU.mem_nhds hx.2)
    have hval : f x = k x := tendsto_nhds_unique_of_frequently_eq
      hfx.continuousAt hkx.continuousAt (hfreq.mono fun y hy => hy.self_of_nhds)
    exact kIt g h hU hf hk cOe d26 hx.2 hval
      (sBP hfx hkx hval hfreq)
  have hsub := hUc.subset_of_closure_inter_subset hGo ⟨p, hp, hpG⟩ hGc
  exact fun x hx => (hsub hx).self_of_nhds
end PoincareMT.akh
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M] {g : RiemannianMetric (n + 1) M}
theorem nXK
    {D : aO g} {f : M → ℝ} {Φ : ℝ → M → M}
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hu : aJ6 D f) (hz : aIC D f)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
      (fun z : ℝ × M => Φ z.1 z.2))
    (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) (D.gradient f))
    (h0 : ∀ x, Φ 0 x = x) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    let h := arI hf (⊤ : Opens M)
      (fun x _ => awM hu x) 0 g
    let F := fun z : aty f × ℝ => Φ z.2 (aFs f z.1)
    ∀ (z : aty f × ℝ) (v w : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
      g.inner (F z) (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) F z v)
        (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) F z w) =
          h.inner z.1 v.1 w.1 + v.2 * w.2 := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
  letI := ahu hf (⊤ : Opens M) hreg n 0
  letI := alx hf (⊤ : Opens M) hreg n 0
  let h := arI hf (⊤ : Opens M) hreg 0 g
  let F := fun z : aty f × ℝ => Φ z.2 (aFs f z.1)
  have hi := aTb hf (⊤ : Opens M) hreg n 0
  have hFs (s : ℝ) : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (Φ s) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have hF : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ F :=
    hs.comp (contMDiff_snd.prodMk (hi.comp contMDiff_fst))
  change ∀ (z : aty f × ℝ) (v w : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
    g.inner (F z) (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) F z v)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) F z w) =
        h.inner z.1 v.1 w.1 + v.2 * w.2
  intro z v w
  let A := mfderiv (𝓡 n) (𝓡 (n + 1)) (fun y => Φ z.2 (aFs f y)) z.1
  let V := D.gradient f (F z)
  have hd (u : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) z) :
      mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) F z u = A u.1 + u.2 • V := by
    rw [mfderiv_prod_eq_add_apply (hF.mdifferentiable (by simp) z)]
    have ht := (hΦ (aFs f z.1) z.2).mfderiv
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun t => Φ t (aFs f z.1)) z.2 =
      (1 : ℝ →L[ℝ] ℝ).smulRight V at ht
    change A u.1 + mfderiv 𝓘(ℝ, ℝ) (𝓡 (n + 1))
      (fun t => Φ t (aFs f z.1)) z.2 u.2 = _
    rw [ht]
    rfl
  have hA : A = (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (Φ z.2) (aFs f z.1)).comp
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (aFs f) z.1) :=
    mfderiv_comp z.1 (hFs z.2 |>.mdifferentiable (by simp) _) (hi.mdifferentiable (by simp) _)
  have aPC : g.inner (F z) (A v.1) (A w.1) = h.inner z.1 v.1 w.1 := by
    rw [hA]
    exact nXF hf hz hs hΦ h0 z.2 (aFs f z.1) _ _
  have hscalar : (fun y : aty f => f (Φ z.2 (aFs f y))) = fun _ => z.2 := by
    funext y
    rw [kNL hf hu (hΦ _) (h0 _) z.2,
      show f (aFs f y) = 0 from y.2, zero_add]
  have horth (u : TangentSpace (𝓡 n) z.1) : g.inner (F z) V (A u) = 0 := by
    rw [D.aha]
    have hc := mfderiv_comp z.1 (hf.mdifferentiable (by simp) _)
      (((hFs z.2).comp hi).mdifferentiable (by simp) _)
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y : aty f => f (Φ z.2 (aFs f y))) z.1 =
        (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f (F z)).comp A at hc
    rw [hscalar, mfderiv_const] at hc
    exact (congrArg (fun L => L u) hc).symm
  change g.inner (F z) _ _ = h.inner z.1 v.1 w.1 + v.2 * w.2
  rw [hd v, hd w]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  rw [aPC, horth, g.symm (F z) (A v.1) V, horth, hu (F z)]
  ring
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology Interval
namespace PoincareMT.aO
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
omit [Qe (𝓡 2) ∞ S] in
theorem fbz
    (e : Qj S (ℝ × ℝ))
    (he : Qf (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : Qf 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    {v : ℝ × ℝ} (hv : v ≠ 0) {x : S} (hx : x ∈ e.source) :
    mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v) x ≠ 0 := by
  have hD : e.MDifferentiable (𝓡 2) 𝓘(ℝ, ℝ × ℝ) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hinv : (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e x).IsInvertible :=
    ⟨hD.mfderiv hx, rfl⟩
  intro hzero
  have h := congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e x) hzero
  simp only [mpullback, hinv.self_apply_inverse, map_zero] at h
  exact hv h
theorem jls
    (g : RiemannianMetric 2 S) (e : OpenPartialHomeomorph S (ℝ × ℝ))
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    {v : ℝ × ℝ} (hv : v ≠ 0) :
    let V := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v)
    let T := fun x => (Real.sqrt (g.inner x (V x) (V x)))⁻¹ • V x
    ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% T) e.source ∧
      ∀ x ∈ e.source, g.inner x (T x) (T x) = 1 := by
  dsimp only
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hpos (x : S) (hx : x ∈ e.source) :
      0 < g.inner x
        (mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v) x)
        (mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v) x) :=
    real_inner_self_pos.mpr (fbz e he hei hv hx)
  exact ⟨g.hn8
    (fun x hx => (eJ8 e he hei hx v).contMDiffWithinAt) hpos,
    fun x hx => g.fFL x _ (hpos x hx)⟩
omit [Qe (𝓡 2) ∞ S] in
theorem gpd
    (e : Qj S (ℝ × ℝ))
    (he : Qf (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : Qf 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    (p v : ℝ × ℝ) {t : ℝ} (ht : p + t • v ∈ e.target) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun s : ℝ => e.symm (p + s • v)) t ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => e.symm (p + s • v)) t 1 =
        mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v) (e.symm (p + t • v)) := by
  have hc : Qm ℝ ∞ (fun s : ℝ => p + s • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hi := hei.contMDiffAt (e.open_target.mem_nhds ht)
  refine ⟨hi.comp t hc.contMDiff.contMDiffAt, ?_⟩
  rw [hw8 e he hei ht]
  have hd : HasDerivAt (fun s : ℝ => p + s • v) v t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add p
  have h := congrArg (fun L => L 1) (mfderiv_comp t
    (hi.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt)
  dsimp only [TangentSpace] at h
  simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
  exact h
theorem n4B
    {g : RiemannianMetric 2 S} (D : aO g)
    (e : OpenPartialHomeomorph S (ℝ × ℝ))
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    {e₁ e₂ : (x : S) → TangentSpace (𝓡 2) x}
    (he₁ : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) e.source)
    (he₂ : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) e.source)
    (a6p : ∀ x ∈ e.source, g.inner x (e₁ x) (e₁ x) = 1)
    (a8I : ∀ x ∈ e.source, g.inner x (e₂ x) (e₂ x) = 1)
    (horth : ∀ x ∈ e.source, g.inner x (e₁ x) (e₂ x) = 0)
    (p v : ℝ × ℝ) (hv : v ≠ 0) {s t : ℝ}
    (ahG : ∀ r ∈ uIcc s t, p + r • v ∈ e.target)
    (hpos : ∀ x ∈ e.source, 0 < g.inner x
      (mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v) x) (e₂ x)) :
    let V := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v)
    let T := fun x => (Real.sqrt (g.inner x (V x) (V x)))⁻¹ • V x
    let θ := fun x => Real.arccos (g.inner x (T x) (e₁ x))
    let γ := fun r : ℝ => e.symm (p + r • v)
    (∫ r in s..t, D.aLc e₁ e₂ T V (γ r)) =
      (∫ r in s..t, D.bdu e₁ e₂ V (γ r)) + θ (γ t) - θ (γ s) := by
  dsimp only
  let V := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v)
  let T := fun x => (Real.sqrt (g.inner x (V x) (V x)))⁻¹ • V x
  let γ := fun r : ℝ => e.symm (p + r • v)
  have bB7 (x : S) (hx : x ∈ e.source) : 0 < g.inner x (V x) (V x) := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : S → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact real_inner_self_pos.mpr (fbz e he hei hv hx)
  obtain ⟨hT, huT⟩ := jls g e he hei hv
  have hTp (x : S) (hx : x ∈ e.source) : 0 < g.inner x (T x) (e₂ x) := by
    dsimp only [T]
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (bB7 x hx))) (hpos x hx)
  have hθ := g.s6I he₁ hT a6p a8I horth huT hTp
  have hang (x : S) (hx : x ∈ e.source) :=
    (g.kQg x (a6p x hx) (a8I x hx) (horth x hx)
      (huT x hx) (hTp x hx)).2
  have hint := D.s6Z e.open_source he₁ he₂ hT
    a6p a8I horth hθ hang
    (fun r hr => (gpd e he hei p v (ahG r hr)).1)
    (fun r hr => e.map_target (ahG r hr))
  have hdiff : (∫ r in s..t, D.aLc e₁ e₂ T V (γ r) -
      D.bdu e₁ e₂ V (γ r)) =
      Real.arccos (g.inner (γ t) (T (γ t)) (e₁ (γ t))) -
        Real.arccos (g.inner (γ s) (T (γ s)) (e₁ (γ s))) := by
    refine (intervalIntegral.integral_congr (fun r hr => ?_)).trans hint
    rw [(gpd e he hei p v (ahG r hr)).2]
    rfl
  have hV : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% V) e.source :=
    fun x hx => (eJ8 e he hei hx v).contMDiffWithinAt
  have hγ : ContinuousOn γ (uIcc s t) := fun r hr =>
    (gpd e he hei p v (ahG r hr)).1.continuousAt.continuousWithinAt
  have hmaps : MapsTo γ (uIcc s t) e.source := fun r hr => e.map_target (ahG r hr)
  have hκ := ((D.n2u e.open_source he₁ he₂ hT hV).continuousOn.comp
    hγ hmaps).intervalIntegrable (μ := MeasureTheory.volume)
  have hω : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (D.bdu e₁ e₂ V) e.source := by
    intro x hx
    have hn := e.open_source.mem_nhds hx
    exact (D.e9k (hV.contMDiffAt hn)
      (he₁.contMDiffAt hn) (he₂.contMDiffAt hn)).contMDiffWithinAt
  have hiω := (hω.continuousOn.comp hγ hmaps).intervalIntegrable (μ := MeasureTheory.volume)
  have hsub := intervalIntegral.integral_sub
    (f := fun r => D.aLc e₁ e₂ T V (γ r))
    (g := fun r => D.bdu e₁ e₂ V (γ r)) hκ hiω
  rw [hsub] at hdiff
  linarith
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
theorem tgK
    (g : RiemannianMetric 2 S) (x : S)
    {e₁ e₂ : Qg (𝓡 2) x}
    (he₁ : g.inner x e₁ e₁ = 1) (he₂ : g.inner x e₂ e₂ = 1)
    (horth : g.inner x e₁ e₂ = 0) (f₁ f₂ v : Qg (𝓡 2) x) :
    -g.inner x v f₂ • f₁ + g.inner x v f₁ • f₂ =
      (g.inner x f₁ e₁ * g.inner x f₂ e₂ - g.inner x f₁ e₂ * g.inner x f₂ e₁) •
        (-g.inner x v e₂ • e₁ + g.inner x v e₁ • e₂) := by
  have hf₁ := g.enU x he₁ he₂ horth f₁
  have hf₂ := g.enU x he₁ he₂ horth f₂
  conv_lhs => rw [hf₁, hf₂]
  simp only [map_add, map_smul, smul_eq_mul]
  module
end PoincareMT.RiemannianMetric
namespace PoincareMT.aO
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
theorem n3K
    (D : aO g) (e₁ e₂ f₁ f₂ T V : (x : S) → Qg (𝓡 2) x)
    (x : S) (he₁ : g.inner x (e₁ x) (e₁ x) = 1)
    (he₂ : g.inner x (e₂ x) (e₂ x) = 1) (ho : g.inner x (e₁ x) (e₂ x) = 0) :
    D.aLc f₁ f₂ T V x =
      (g.inner x (f₁ x) (e₁ x) * g.inner x (f₂ x) (e₂ x) -
        g.inner x (f₁ x) (e₂ x) * g.inner x (f₂ x) (e₁ x)) *
          D.aLc e₁ e₂ T V x := by
  unfold aLc
  rw [g.tgK x he₁ he₂ ho, map_smul, smul_eq_mul]
theorem n3s
    (D : aO g) (e₁ e₂ T V : (x : S) → Qg (𝓡 2) x)
    (x : S) (hT : Qk (𝓡 2) ((𝓡 2).prod (𝓡 2)) (T% T) x) :
    D.aLc e₁ e₂ (-T) V x = D.aLc e₁ e₂ T V x := by
  have hneg : D.connection (-T) x = -D.connection T x := by
    simpa only [neg_one_smul] using D.connection.isCovariantDerivativeOnUniv.smul_const (-1) hT
  simp only [aLc, hneg, Pi.neg_apply, neg_apply, map_neg, neg_smul,
    neg_neg, map_add, map_smul, smul_eq_mul]
  ring
end PoincareMT.aO
end
section
open VectorField
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
structure a5j (g : RiemannianMetric 2 S)
    (e : Qj S (ℝ × ℝ)) where
  first : (x : S) → Qg (𝓡 2) x
  second : (x : S) → Qg (𝓡 2) x
  fbk : Qf (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% first) e.source
  fF1 : Qf (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% second) e.source
  dNH : ∀ x ∈ e.source, g.inner x (first x) (first x) = 1
  dNI : ∀ x ∈ e.source, g.inner x (second x) (second x) = 1
  orthogonal : ∀ x ∈ e.source, g.inner x (first x) (second x) = 0
  positive : ∀ x ∈ e.source,
    let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0)) x
    let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1)) x
    0 < g.inner x X (first x) * g.inner x Y (second x) -
      g.inner x X (second x) * g.inner x Y (first x)
  aligned : ∀ x ∈ e.source,
    let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0)) x
    first x = (Real.sqrt (g.inner x X X))⁻¹ • X
noncomputable def fbu (g : RiemannianMetric 2 S)
    (e : Qj S (ℝ × ℝ))
    (he : Qf (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : Qf 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target) :
    a5j g e := Classical.choice (by
  obtain ⟨e₁, e₂, h₁, h₂, hu₁, hu₂, ho, hp, ha⟩ :=
    aO.tf3 g e he hei
  exact ⟨⟨e₁, e₂, h₁, h₂, hu₁, hu₂, ho, hp, fun x _ => congrFun ha x⟩⟩)
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
namespace afO.aE6.azF
variable {M : Type*} [Qb M]
  [Qd Plane M] [Qe (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qj Plane M} {a b : ℝ}
  {G : D.aE6 e R C a b} {ua wa ub wb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  {δ ra rb : ℝ} (B : G.azF P δ ra rb)
noncomputable def cGL (t : ℝ) : Plane :=
  G.frame.symm (B.faces.cuts.coordinates B.faces.acq B.faces.ajT
    (t, B.faces.height t))
theorem eoK (t : ℝ) :
    C (B.cGL t) = G.strip P (t, B.faces.height t) := by
  rw [← B.bLe]
  change C (B.cGL t) =
    cy1 C G.frame (m8.symm
      (B.faces.cuts.coordinates B.faces.acq B.faces.ajT
        (m8 (m8.symm (t, B.faces.height t)))))
  rw [d4B, m8.apply_symm_apply,
    m8.apply_symm_apply]
  rfl
theorem ho4 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    B.cGL t ∈ C.source := by
  have sW : m8.symm (t, B.faces.height t) ∈ B.faces.rE := by
    rw [B.faces.a7A]
    simpa only [mem_ofPred_eq, m8.apply_symm_apply] using
      And.intro ht (And.intro (B.faces.height_pos ht).le le_rfl)
  have hs := (B.faces.a2C sW).2.2
  change G.frame.symm (m8 (m8.symm
    (B.faces.cuts.coordinates B.faces.acq B.faces.ajT
      (m8 (m8.symm (t, B.faces.height t)))))) ∈ C.source at hs
  simpa only [cGL, m8.apply_symm_apply] using hs
theorem s81 (i : Fin B.faces.interface.count) {t : ℝ}
    (ht : t ∈ Icc (B.faces.cut i.castSucc) (B.faces.cut i.succ)) :
    B.aEr i (B.cGL t) = 0 := by
  have he := (B.faces.interface.aKJ B.faces.acq B.faces.ajT i).hu8 ht
  change B.faces.crK i (m8.symm
    (G.frame (G.frame.symm (B.faces.cuts.coordinates B.faces.acq
      B.faces.ajT (t, B.faces.height t))))) = 0
  rw [G.frame.apply_symm_apply]
  change (B.faces.cuts.coordinates B.faces.acq B.faces.ajT
      (t, B.faces.height t)).2 - B.faces.interface.piece i
        (B.faces.cuts.coordinates B.faces.acq B.faces.ajT
          (t, B.faces.height t)).1 = 0
  rw [B.faces.ce4 ht, B.faces.cuts.a33, he]
  exact sub_self _
theorem tb0
    (i : Fin B.faces.interface.count) {t : ℝ}
    (ht : t ∈ Ioo (B.faces.cut i.castSucc) (B.faces.cut i.succ)) :
    C.symm '' B.faces.carrier =ᶠ[𝓝 (B.cGL t)]
      {z | B.aEr i z ≤ 0} := by
  have hc : ContinuousAt (fun z : Plane => m8.symm (G.frame z))
      (B.cGL t) :=
    (m8.symm.continuous.comp G.frame.continuous).continuousAt
  have hv : m8.symm (G.frame (B.cGL t)) =
      m8.symm (B.faces.cuts.coordinates B.faces.acq
        B.faces.ajT (t, B.faces.aur i t)) := by
    simp only [cGL, G.frame.apply_symm_apply,
      B.faces.ce4 ⟨ht.1.le, ht.2.le⟩]
  have hlocal := hc.eventually (by
    simpa only [hv] using B.faces.tex i ht)
  filter_upwards [hlocal] with z hz
  apply propext
  change z ∈ C.symm '' B.faces.carrier ↔ B.aEr i z ≤ 0
  rw [jmi C G.frame B.faces.carrier]
  exact hz
end afO.aE6.azF
end PoincareMT.Topology.Surface
end
section
open Set TopologicalSpace Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.dfy
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} [Qb M] [Qd E3 M]
  [T2Space M]
theorem qB2
    (U V : Opens M) {p : akp}
    (S : ata M p (U : Set M))
    (a : vG) (ha : Quotient.mk' a = p)
    (hcompact : IsCompact ((U : Set M) ∪ V)) :
    ∃ (δ : ℝ) (b : OpenPartialHomeomorph E3 vG)
        (c : OpenPartialHomeomorph e8 M),
      0 < δ ∧ b.source = univ ∧ b 0 = a ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ b b.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ b.symm b.target ∧
      Disjoint (b '' Metric.closedBall 0 1) (Neg.neg '' (b '' Metric.closedBall 0 1)) ∧
      c.source = univ ×ˢ Ioo (-δ) δ ∧ c.target ⊆ (U : Set M) ∩ V ∧
      ContMDiffOn CylModel (𝓡 3) ∞ c c.source ∧
      ContMDiffOn (𝓡 3) CylModel ∞ c.symm c.target ∧
      (∀ z ∈ c.source, c z = S.cover (b (Real.exp z.2 • (z.1 : E3)))) ∧
      let K := S.cover '' bYr.a2a b
      let L := ((U : Set M) ∪ V) \ interior K
      IsCompact L ∧ L ⊆ V ∧ closure (interior L) = L ∧
      frontier L = range (fun q : aZ => c (q, 0)) ∧
      (∀ y ∈ c.target, y ∈ L ↔ (c.symm y).2 ≤ 0) ∧
      (∀ y ∈ c.target, y ∈ interior L ↔ (c.symm y).2 < 0) := by
  let A := ((U : Set M) ∪ V) \ V
  have hA : IsCompact A := hcompact.diff V.isOpen
  have hAU : A ⊆ U := fun x hx => hx.1.resolve_right hx.2
  obtain ⟨b, hbs, hb0, hb, hbi, hBB, kO⟩ :=
    S.z1Y a ha hA hAU
  have f2D : A ⊆
      S.cover '' (b '' Metric.closedBall 0 1 ∪ Neg.neg '' (b '' Metric.closedBall 0 1))ᶜ := by
    intro x hx
    obtain ⟨y, hyp, hyx⟩ := S.image_eq.symm.subset (hAU hx)
    have hyb : y ∉ b '' Metric.closedBall 0 1 := fun hy => kO y hy hyp (hyx ▸ hx)
    have qB8 : Quotient.mk' (-y) ≠ p :=
      (bev.antipode ⟨y, hyp⟩).property
    have z1Z : S.cover (-y) = x :=
      ((S.fibers (-y) y qB8 hyp).mpr (Or.inr rfl)).trans hyx
    refine ⟨y, ?_, hyx⟩
    rintro (hy | ⟨z, hz, hzy⟩)
    · exact hyb hy
    · have hny : -y ∈ b '' Metric.closedBall 0 1 := by
        rw [← hzy, neg_neg]
        exact hz
      exact kO (-y) hny qB8 (z1Z ▸ hx)
  have eZq : Metric.closedBall (0 : E3) 1 ⊆ b.source := by rw [hbs]; exact subset_univ _
  obtain ⟨hKcompact, hKi, bSL, _, _, _⟩ :=
    bYr.iJX S a ha b eZq hb0 hBB
  let K := S.cover '' bYr.a2a b
  let Y := (U : Set M) ∪ V
  let L := Y \ interior K
  have hKU : K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact S.image_eq.subset ⟨x,
      bYr.iJY a ha b hb0 hx, rfl⟩
  have hKY : K ⊆ Y := hKU.trans subset_union_left
  have hY : IsClopen Y := ⟨hcompact.isClosed, U.isOpen.union V.isOpen⟩
  obtain ⟨eyK, hLi, drQ, hLf⟩ :=
    Poincare.Topology.j47 hY hcompact hKcompact hKY bSL
  have hLV : L ⊆ V := Poincare.Topology.zuv
    (hKi.symm ▸ f2D)
  obtain ⟨δ, hδ, hsδ, z10⟩ :=
    bUE.qB9 b eZq hBB
  have hball : Metric.ball (0 : E3) (Real.exp δ) ⊆
      Metric.closedBall 0 (Real.exp (2 * δ)) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr (by linarith)))
  obtain ⟨c, hcs, hc, hci, hcf, bJs, dTn, jqk, hct⟩ :=
    bYr.z11 S a ha b hb hbi hb0 hδ
      (hball.trans hsδ) (z10.mono (image_mono hball) (image_mono (image_mono hball)))
  have hzero (q : aZ) : (q, (0 : ℝ)) ∈ c.source :=
    hcs.symm ▸ ⟨mem_univ _, neg_lt_zero.mpr hδ, hδ⟩
  let W : Opens e8 :=
    ⟨c.source ∩ c ⁻¹' (V : Set M),
      c.continuousOn.isOpen_inter_preimage c.open_source V.isOpen⟩
  have aTp (q : aZ) : (q, (0 : ℝ)) ∈ W := by
    refine ⟨hzero q, hLV ?_⟩
    apply eyK.isClosed.frontier_subset
    rw [hLf, bJs]
    exact mem_range_self q
  obtain ⟨η, hη, hηW⟩ := aOB.dn3 W aTp
  let ε := min η δ
  have hε : 0 < ε := lt_min hη hδ
  let d := c.restrOpen (univ ×ˢ Ioo (-ε) ε) (isOpen_univ.prod isOpen_Ioo)
  have abC : univ ×ˢ Ioo (-ε) ε ⊆ c.source := by
    intro z hz
    rw [hcs]
    exact ⟨mem_univ _, abs_lt.mp ((abs_lt.mpr hz.2).trans_le (min_le_right _ _))⟩
  have hds : d.source = univ ×ˢ Ioo (-ε) ε := inter_eq_right.mpr abC
  have hdt : d.target ⊆ (U : Set M) ∩ V := by
    intro y hy
    have hzW := hηW (c.symm y)
      ((abs_lt.mpr hy.2.2).trans_le (min_le_left _ _))
    have hzV : c (c.symm y) ∈ V := hzW.2
    change c (c.symm y) ∈ (V : Set M) at hzV
    rw [c.right_inv hy.1] at hzV
    exact ⟨hct hy.1, hzV⟩
  refine ⟨ε, b, d, hε, hbs, hb0, hb, hbi, hBB, hds, hdt,
    hc.mono inter_subset_left, hci.mono inter_subset_left,
    (fun z hz => hcf z hz.1), eyK, hLV, drQ, ?_, ?_, ?_⟩
  · exact hLf.trans bJs
  · intro y hy
    change (y ∈ Y ∧ y ∉ interior K) ↔ (c.symm y).2 ≤ 0
    rw [and_iff_right (show y ∈ Y from Or.inl (hct hy.1))]
    change (y ∉ interior (S.cover '' bYr.a2a b)) ↔ _
    rw [jqk y hy.1, not_lt]
  · intro y hy
    rw [hLi]
    change (y ∈ Y ∧ y ∉ K) ↔ (c.symm y).2 < 0
    rw [and_iff_right (show y ∈ Y from Or.inl (hct hy.1))]
    change (y ∉ S.cover '' bYr.a2a b) ↔ _
    rw [dTn y hy.1, not_le]
end PoincareMT.dfy
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare
open PoincareMT
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem mxY {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ σ : ℝ → ℝ,
      Qm ℝ ∞ σ ∧ (∀ t, |σ t| < R) ∧
      ∀ t, |t| < r → σ t = t := by
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : 2 * r < R := by dsimp [r]; linarith
  let b : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  refine ⟨r, hr, by linarith, (fun t => t * b t), contDiff_id.mul b.contDiff, ?_, ?_⟩
  · intro t
    by_cases ht : |t| < 2 * r
    · have hle : |t * b t| ≤ |t| := by
        rw [abs_mul, abs_of_nonneg b.nonneg]
        nlinarith [b.le_one (x := t), abs_nonneg t]
      exact hle.trans_lt (ht.trans hrR)
    · have hb : b t = 0 := b.zero_of_le_dist
        (by simpa [Real.dist_eq] using le_of_not_gt ht)
      simpa only [hb, mul_zero, abs_zero] using hR
  · intro t ht
    have hb : b t = 1 := b.one_of_mem_closedBall
      (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht.le)
    simp only [hb, mul_one]
theorem z09
    (f : e8 → e8)
    (hf : Qi CylModel CylModel ∞ f)
    (hzero : ∀ q : aZ, f (q, 0) = (q, 0)) :
    ∃ r : ℝ, 0 < r ∧ ∃ D : Qc CylModel CylModel
        e8 e8 ∞,
      (∀ p, (D p).2 = p.2) ∧
      ∀ p : e8, |p.2| < r → (D p).1 = (f p).1 := by
  let : Nonempty aZ :=
    (NormedSpace.sphere_nonempty.mpr (zero_le_one : (0 : ℝ) ≤ 1)).coe_sort
  let : Nonempty e8 := by
    change Nonempty (aZ × ℝ)
    infer_instance
  have hfa : Qi CylModel (𝓡 2) ∞ (fun z : e8 => (f z).1) :=
    contMDiff_fst.comp hf
  let A : e8 → e8 := fun p => ((f p).1, p.2)
  have hA : Qi CylModel CylModel ∞ A :=
    (contMDiff_fst.comp hf).prodMk contMDiff_snd
  have hA0 (q : aZ) : A (q, 0) = (q, 0) := by simp [A, hzero]
  have mx3 (q : aZ) : Qn CylModel CylModel ∞ A (q, 0) := by
    let L : (Qa ℝ (Fin 2) × ℝ) →L[ℝ]
        (Qa ℝ (Fin 2) × ℝ) := mfderiv CylModel CylModel A (q, 0)
    have hL : L = (mfderiv CylModel (𝓡 2)
        (fun z : e8 => (f z).1) (q, 0)).prod
        (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ) := by
      dsimp [L, A]
      rw [mfderiv_prodMk (hfa.mdifferentiableAt (by simp))
        mdifferentiableAt_snd, mfderiv_snd]
      rfl
    have aTm : (fun z : aZ => (f (z, 0)).1) = id :=
      funext fun z => congrArg Prod.fst (hzero z)
    have hinj : Function.Injective L := by
      intro v w hvw
      rw [hL] at hvw
      have h2 := congrArg Prod.snd hvw
      change v.2 = w.2 at h2
      have h1 := congrArg Prod.fst hvw
      change mfderiv CylModel (𝓡 2) (fun z : e8 => (f z).1) (q, 0) v =
        mfderiv CylModel (𝓡 2) (fun z : e8 => (f z).1) (q, 0) w at h1
      rw [mfderiv_prod_eq_add_apply (hfa.mdifferentiableAt (by simp)),
        mfderiv_prod_eq_add_apply (hfa.mdifferentiableAt (by simp)),
        h2, aTm, mfderiv_id] at h1
      exact Prod.ext (add_right_cancel h1) h2
    have hbij : Function.Bijective L :=
      ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hinj⟩
    let : Qd (Qa ℝ (Fin 2) × ℝ) e8 :=
      prodChartedSpace _ _ _ _
    let : Qe 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) ∞ e8 := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) aZ ℝ
    have hh : Qf CylModel CylModel ∞ A univ := hA.contMDiffOn
    change Function.Bijective (mfderiv CylModel CylModel A (q, 0)) at hbij
    rw [← modelWithCornersSelf_prod] at hh hbij ⊢
    exact mtt
      isOpen_univ hh (mem_univ _) hbij
  let K : Set e8 := univ ×ˢ ({0} : Set ℝ)
  have hK : Ql K := isCompact_univ.prod isCompact_singleton
  have a0F (p : e8) (hp : p ∈ K) : A p = p := by
    rcases p with ⟨q, t⟩
    have ht0 : t = 0 := hp.2
    subst t
    exact hA0 q
  have hKinj : InjOn A K := fun p hp q hq heq =>
    (a0F p hp).symm.trans (heq.trans (a0F q hq))
  obtain ⟨e, hKe, z1n, heq, he, hei⟩ :=
    c0q hK hKinj (by
      rintro ⟨q, t⟩ ⟨_, ht⟩
      have ht0 : t = 0 := ht
      subst t
      exact mx3 q)
  have bmh (q : aZ) : (q, (0 : ℝ)) ∈ e.source := hKe ⟨mem_univ _, rfl⟩
  have e97 (q : aZ) : (q, (0 : ℝ)) ∈ e.target := by
    apply z1n
    exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, hA0 q⟩
  obtain ⟨R, hR, hRe⟩ := aOB.dn3
    ⟨e.source ∩ e.target, e.open_source.inter e.open_target⟩
    (fun q => ⟨bmh q, e97 q⟩)
  obtain ⟨r, hr, _, σ, hσ, b1y, bCU⟩ := mxY hR
  have hes (q : aZ) (t : ℝ) : (q, σ t) ∈ e.source := (hRe _ (b1y t)).1
  have het (q : aZ) (t : ℝ) : (q, σ t) ∈ e.target := (hRe _ (b1y t)).2
  have mx4 (q : aZ) (t : ℝ) : (e.symm (q, σ t)).2 = σ t := by
    have hh := congrArg Prod.snd (heq (e.map_target (het q t)))
    rw [e.right_inv (het q t)] at hh
    exact hh.symm
  let D (t : ℝ) : Qc (𝓡 2) (𝓡 2) aZ aZ ∞ := {
    toFun := fun q => (f (q, σ t)).1
    invFun := fun q => (e.symm (q, σ t)).1
    left_inv := by
      intro q
      have hh := congrArg Prod.fst (e.left_inv (hes q t))
      rw [heq (hes q t)] at hh
      exact hh
    right_inv := by
      intro q
      have hh := congrArg Prod.fst (e.right_inv (het q t))
      rw [heq (e.map_target (het q t))] at hh
      change (f (e.symm (q, σ t))).1 = q at hh
      have hp : ((e.symm (q, σ t)).1, σ t) = e.symm (q, σ t) :=
        Prod.ext rfl (mx4 q t).symm
      change (f ((e.symm (q, σ t)).1, σ t)).1 = q
      rw [hp]
      exact hh
    contMDiff_toFun := contMDiff_fst.comp
      (hf.comp (contMDiff_id.prodMk contMDiff_const))
    contMDiff_invFun := by
      intro q
      exact contMDiffAt_fst.comp q
        ((hei.contMDiffAt (e.open_target.mem_nhds (het q t))).comp q
          (contMDiff_id.prodMk contMDiff_const).contMDiffAt) }
  obtain ⟨F, hF⟩ := aOB.igO D
    (contMDiff_fst.comp (hf.comp
      (contMDiff_fst.prodMk (hσ.contMDiff.comp contMDiff_snd))))
  refine ⟨r, hr, F, ?_, ?_⟩
  · intro p
    rw [hF]
  · intro p hp
    rw [hF]
    change (f (p.1, σ p.2)).1 = (f p).1
    rw [bCU p.2 hp]
end Poincare
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem adsj (C : nJ g)
    {r : ℝ} (hr : 0 < r) (hrB : r < C.tZ.epsilon⁻¹) :
    (C.core \ C.tZ.bTF r).Nonempty := by
  let B := C.tZ
  let t := (r + B.epsilon⁻¹) / 2
  have ht : r < t ∧ t < B.epsilon⁻¹ := by dsimp [t]; constructor <;> linarith
  have htpos : 0 < t := hr.trans ht.1
  have hmem {a b s : ℝ} (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
      (hab : s ∈ Ioo a b) (q : aZ) : B.cO (q, s) ∈ B.region a b := by
    refine ⟨B.acj ⟨mem_univ _, hs⟩, ?_⟩
    rw [B.aib ⟨mem_univ _, hs⟩]
    exact hab
  have sO : ∃ a : ℝ, a ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ ∧ r < |a| ∧
      ∀ q : aZ, B.cO (q, a) ∈ C.core := by
    rcases C.fZX with ⟨hn, _⟩ | ⟨hp, _⟩
    · have ha : -t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by constructor <;> linarith
      refine ⟨-t, ha, ?_, fun q => hn (hmem ha ?_ q)⟩
      · simpa only [abs_neg, abs_of_pos htpos] using ht.1
      · constructor <;> linarith
    · have ha : t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by constructor <;> linarith
      refine ⟨t, ha, ?_, fun q => hp (hmem ha ?_ q)⟩
      · simpa only [abs_of_pos htpos] using ht.1
      · exact ⟨htpos, ht.2⟩
  obtain ⟨a, ha, har, adsk⟩ := sO
  let q : aZ := Classical.choice inferInstance
  refine ⟨B.cO (q, a), adsk q, ?_⟩
  rintro ⟨⟨q', b⟩, ⟨_, hb⟩, heq⟩
  have c9M : b ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
    constructor <;> linarith [hb.1, hb.2]
  have hi := congrArg B.dD heq
  rw [B.aib ⟨mem_univ _, c9M⟩,
    B.aib ⟨mem_univ _, ha⟩] at hi
  have hba : b = a := congrArg Prod.snd hi
  exact (not_lt_of_ge (abs_le.mpr (hba ▸ hb))) har
theorem l7V (C : nJ g)
    {r : ℝ} (hr : 0 < r) (hrB : r < C.tZ.epsilon⁻¹)
    (h : aZ → ℝ) (hh : Qh h) (hbound : ∀ q, |h q| < r)
    (j6 : ∀ q, C.tZ.cO (q, h q) ∈ C.j9.carrier) :
    C.vQ ⊆
      C.tZ.bv1 hr hrB h hh hbound '' C.vQ := by
  let e := C.tZ.bv1 hr hrB h hh hbound
  obtain ⟨p, hp, aKQ⟩ := C.adsj hr hrB
  have hfix : e p = p := C.tZ.bXx hr hrB h hh hbound aKQ
  have fq : e '' C.aa4 =
      range (fun q => C.tZ.cO (q, h q)) := by
    rw [C.ar5]
    exact C.tZ.b1S hr hrB h hh hbound
  have kO : C.core ⊆ (e '' C.aa4)ᶜ := by
    intro x hx aIa
    rw [fq] at aIa
    obtain ⟨q, rfl⟩ := aIa
    exact Set.disjoint_left.mp C.byD (C.aUF hx) (j6 q)
  have l71 : p ∈ C.aa4ᶜ := Set.disjoint_left.mp C.edj hp
  have heq : e '' C.core = connectedComponentIn (e '' C.aa4)ᶜ p := by
    rw [C.iAF hp, e.image_connectedComponentIn l71,
      e.image_compl, hfix]
  have lP : C.core ⊆ e '' C.core := by
    rw [heq]
    exact C.cKi.isPreconnected.subset_connectedComponentIn hp kO
  simpa only [C.dKV, ← e.image_closure] using closure_mono lP
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem lFF
    (f : aZ → M) (hf : Qh f)
    (hmem : ∀ q, f q ∈ N.carrier)
    (hp : IsLocalHomeomorph (fun q => (N.dD (f q)).1)) :
    ∃ h : aZ → ℝ, Qh h ∧
      (∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ∧
      range f = range (fun q => N.cO (q, h q)) := by
  let : Qo aZ := Poincare.Topology.dbA 0
  let : LocallyPathConnectedSpace aZ :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 2)) aZ
  have hcover := isLocalHomeomorph_iff_isCoveringMap.mp hp
  have hbij := Poincare.Topology.d2q hcover
  let e : aZ ≃ₜ aZ := hp.toHomeomorphOfBijective hbij
  let h : aZ → ℝ := fun q => (N.dD (f (e.symm q))).2
  have hh : Qh h :=
    (N.afX.continuousOn.comp_continuous
      (hf.comp e.symm.continuous) (fun q => hmem (e.symm q))).snd
  have r7 (q : aZ) :
      N.cO (q, h q) = f (e.symm q) := by
    have hz : (q, h q) = N.dD (f (e.symm q)) :=
      Prod.ext (e.apply_symm_apply q).symm rfl
    exact (congrArg N.cO hz).trans
      (N.aif (hmem (e.symm q)))
  refine ⟨h, hh, (fun q => (N.aa3 _ (hmem (e.symm q))).2), ?_⟩
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨e p, ?_⟩
    simpa only [e.symm_apply_apply] using r7 (e p)
  · rintro ⟨q, rfl⟩
    exact ⟨e.symm q, (r7 q).symm⟩
theorem pRu
    (N' : d9 g) (hsubset : N'.lK ⊆ N.carrier)
    (hp : IsLocalHomeomorph
      (fun q : aZ => (N.dD (N'.cO (q, 0))).1)) :
    ∃ h : aZ → ℝ, Qh h ∧
      (∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ∧
      N'.lK = range (fun q => N.cO (q, h q)) := by
  obtain ⟨h, hh, hdom, hrange⟩ := N.lFF
    (fun q => N'.cO (q, 0)) N'.iDI.continuous
    (fun q => hsubset (N'.bkT ▸ mem_range_self q)) hp
  exact ⟨h, hh, hdom, N'.bkT.symm.trans hrange⟩
theorem pRv
    (N' : d9 g) (hsubset : N'.lK ⊆ N.carrier)
    (hbij : ∀ q, Function.Bijective
      (mfderiv (𝓡 2) (𝓡 2)
        (fun p : aZ => (N.dD (N'.cO (p, 0))).1) q)) :
    IsLocalHomeomorph
      (fun q : aZ => (N.dD (N'.cO (q, 0))).1) := by
  apply IsLocalDiffeomorph.isLocalHomeomorph (I := 𝓡 2) (J := 𝓡 2) (n := ∞)
  apply Poincare.cd8 (hbij := hbij)
  have hc : Qi (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : aZ => N.dD (N'.cO (q, 0))) := by
    intro q
    exact (N.afX.contMDiffAt
      (N.rO.mem_nhds
        (hsubset (N'.bkT ▸ mem_range_self q)))).comp q
      (N'.iDI q)
  exact contMDiff_fst.comp hc
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped ContDiff Manifold Topology
namespace PoincareMT.aOB
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem adve (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Qc CylModel CylModel e8 e8 ∞,
      (∀ p : e8, (C p).1 = p.1) ∧
      (∀ p : e8, p.2 ≤ a → C p = p) ∧
      (∀ p : e8, p.2 ≤ b → (C p).2 < a + δ) ∧
      (∀ q : aZ, StrictMono (fun t : ℝ => (C (q, t)).2)) := by
  let c : ℝ := |b - a| + 1
  have hc : 0 < c := by dsimp [c]; positivity
  let k : ℝ → ℝ := fun t => t + c * Real.smoothTransition ((t - a) / δ)
  have hk : Qm ℝ ∞ k := contDiff_id.add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const δ)))
  have dU9 : StrictMono k := by
    intro s t hst
    have hstep := Real.smoothTransition.monotone
      ((div_le_div_iff_of_pos_right hδ).mpr (sub_le_sub_right hst.le a))
    dsimp [k]
    exact add_lt_add_of_lt_of_le hst (mul_le_mul_of_nonneg_left hstep hc.le)
  have advf (t : ℝ) (ht : t ≤ a) : k t = t := by
    simp only [k, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le), mul_zero, add_zero]
  have eVQ : Function.Surjective k := by
    intro y
    have hleft : k (y - c) ≤ y := by
      have hstep := mul_le_mul_of_nonneg_left
        (Real.smoothTransition.le_one ((y - c - a) / δ)) hc.le
      dsimp [k]
      linarith
    have hright : y ≤ k y := by
      exact le_add_of_nonneg_right (mul_nonneg hc.le (Real.smoothTransition.nonneg _))
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (sub_le_self y hc.le)
      hk.continuous.continuousOn ⟨hleft, hright⟩
    exact ⟨t, ht⟩
  have czG (t : ℝ) : HasDerivAt k
      (1 + c * (deriv Real.smoothTransition ((t - a) / δ) / δ)) t := by
    have hs := (((Real.smoothTransition.contDiff :
      ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp))
      ((t - a) / δ)).hasDerivAt
    convert (hasDerivAt_id t).add ((hs.comp t
      (((hasDerivAt_id t).sub_const a).div_const δ)).const_mul c) using 1 <;>
      first | rfl | simp [div_eq_mul_inv]
  have hkpos (t : ℝ) :
      0 < 1 + c * (deriv Real.smoothTransition ((t - a) / δ) / δ) := by
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := (t - a) / δ)
    positivity
  obtain ⟨D, hD⟩ := izj (fun p : e8 => k p.2)
    (hk.contMDiff.comp contMDiff_snd) (fun _ => ⟨dU9.injective, eVQ⟩)
    (fun p => ⟨_, (hkpos p.2).ne', czG p.2⟩)
  have yQ (p : e8) :
      (D.symm p).1 = p.1 ∧ k (D.symm p).2 = p.2 := by
    have heq := D.apply_symm_apply p
    rw [hD] at heq
    exact ⟨by simpa only using congrArg Prod.fst heq,
      by simpa only using congrArg Prod.snd heq⟩
  refine ⟨D.symm, fun p => (yQ p).1, ?_, ?_, ?_⟩
  · intro p hp
    apply D.injective
    change D (D.symm p) = D p
    rw [D.apply_symm_apply, hD, advf p.2 hp]
  · intro p hp
    apply dU9.lt_iff_lt.mp
    rw [(yQ p).2]
    have hstep : Real.smoothTransition (((a + δ) - a) / δ) = 1 := by
      rw [add_sub_cancel_left, div_self hδ.ne']
      exact Real.smoothTransition.one
    have aPA : b < k (a + δ) := by
      dsimp [k]
      rw [hstep, mul_one]
      dsimp [c]
      linarith [le_abs_self (b - a)]
    exact hp.trans_lt aPA
  · intro q s t hst
    apply dU9.lt_iff_lt.mp
    rw [(yQ (q, s)).2, (yQ (q, t)).2]
    exact hst
theorem advg (V : Opens e8) (a b : ℝ)
    (hV : ∀ p : e8, p.2 ≤ a → p ∈ V) :
    ∃ C : Qc CylModel CylModel e8 e8 ∞,
      (∀ p : e8, (C p).1 = p.1) ∧
      (∀ p : e8, p.2 ≤ a → C p = p) ∧
      (∀ p : e8, p.2 ≤ b → C p ∈ V) := by
  let W : Opens e8 :=
    ⟨{p | (p.1, p.2 + a) ∈ V}, V.isOpen.preimage
      (continuous_fst.prodMk (continuous_snd.add continuous_const))⟩
  have hW (q : aZ) : (q, (0 : ℝ)) ∈ W := by
    change (q, 0 + a) ∈ V
    exact hV _ (by simp)
  obtain ⟨δ, hδ, hδW⟩ := dn3 W hW
  obtain ⟨C, advh, ntq, cz5, _⟩ := adve a b hδ
  refine ⟨C, advh, ntq, ?_⟩
  intro p hp
  by_cases nW : (C p).2 ≤ a
  · exact hV _ nW
  · have iJ : |(C p).2 - a| < δ := by
      rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge nW))]
      linarith [cz5 p hp]
    have hm := hδW ((C p).1, (C p).2 - a) iJ
    change ((C p).1, (C p).2 - a + a) ∈ V at hm
    simpa only [sub_add_cancel, Prod.eta] using hm
end PoincareMT.aOB
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
def bUg (f : aZ → ℝ) : Set M :=
  {x | x ∈ N.carrier ∧ (N.dD x).2 < f (N.dD x).1}
def a9l (f : aZ → ℝ) : Set M :=
  {x | x ∈ N.carrier ∧ f (N.dD x).1 < (N.dD x).2}
theorem nts (f : aZ → ℝ) (hf : Qh f) :
    IsOpen (N.bUg f) := by
  have hc := N.afX.continuousOn.snd.sub
    (hf.comp_continuousOn N.afX.continuousOn.fst)
  have h := hc.isOpen_inter_preimage N.rO (isOpen_Iio (a := (0 : ℝ)))
  convert h using 1
  ext x
  simp [bUg]
theorem kyx (f : aZ → ℝ) (hf : Qh f) :
    IsOpen (N.a9l f) := by
  have hc := N.afX.continuousOn.snd.sub
    (hf.comp_continuousOn N.afX.continuousOn.fst)
  have h := hc.isOpen_inter_preimage N.rO (isOpen_Ioi (a := (0 : ℝ)))
  convert h using 1
  ext x
  simp [a9l, sub_pos]
theorem dcq (f : aZ → ℝ)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) {x : M} :
    x ∈ range (fun q : aZ => N.cO (q, f q)) ↔
      x ∈ N.carrier ∧ (N.dD x).2 = f (N.dD x).1 := by
  constructor
  · rintro ⟨q, rfl⟩
    have hz : (q, f q) ∈ N.acG := ⟨mem_univ _, hdom q⟩
    exact ⟨N.acj hz, by rw [N.aib hz]⟩
  · rintro ⟨hx, heq⟩
    refine ⟨(N.dD x).1, ?_⟩
    change N.cO ((N.dD x).1,
      f (N.dD x).1) = x
    rw [← heq, Prod.mk.eta, N.aif hx]
theorem l7P (f : aZ → ℝ) (hf : Qh f)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    IsConnected (N.bUg f) := by
  obtain ⟨r, hr, hrN, hbound⟩ := N.bPw f hf hdom
  let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  let T : Set e8 := univ ×ˢ Ioo (-N.epsilon⁻¹) 0
  let F : e8 → M :=
    fun z => N.cO (Homeomorph.Vertical.c1i r f z)
  have hmem (z : e8) (hz : z ∈ T) :
      Homeomorph.Vertical.c1i r f z ∈ N.acG := by
    refine ⟨mem_univ _, ?_⟩
    exact (Homeomorph.Vertical.gzj hr hrN.le (hbound z.1)).mpr
      ⟨hz.2.1, hz.2.2.trans (inv_pos.mpr N.epsilon_pos)⟩
  have hF : ContinuousOn F T := N.acz.continuousOn.comp
    (Homeomorph.Vertical.jEb hf).continuousOn hmem
  have heq : F '' T = N.bUg f := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨N.acj (hmem z hz), ?_⟩
      change (N.dD
        (N.cO (Homeomorph.Vertical.c1i r f z))).2 < _
      rw [N.aib (hmem z hz)]
      change Homeomorph.Vertical.move r (f z.1) z.2 < f z.1
      simpa only [Homeomorph.Vertical.etT hr] using
        Homeomorph.Vertical.fhP hr (hbound z.1) hz.2.2
    · rintro ⟨hx, hbelow⟩
      obtain ⟨t, ht⟩ := Homeomorph.Vertical.lsg
        (r := r) (h := f (N.dD x).1) (N.dD x).2
      have hmono := Homeomorph.Vertical.fhP hr (hbound (N.dD x).1)
      have lsh : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
        (Homeomorph.Vertical.gzj hr hrN.le
          (hbound (N.dD x).1)).mp (ht ▸ (N.aa3 x hx).2)
      have aOw : t < 0 := hmono.lt_iff_lt.mp (by
        rw [ht, Homeomorph.Vertical.etT hr]
        exact hbelow)
      refine ⟨((N.dD x).1, t), ⟨mem_univ _, lsh.1, aOw⟩, ?_⟩
      change N.cO ((N.dD x).1,
        Homeomorph.Vertical.move r (f (N.dD x).1) t) = x
      rw [ht, Prod.mk.eta, N.aif hx]
  rw [← heq]
  exact (isConnected_univ.prod (isConnected_Ioo (neg_lt_zero.mpr
    (inv_pos.mpr N.epsilon_pos)))).image _ hF
theorem advz (f : aZ → ℝ) (hf : Qh f)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    IsConnected (N.a9l f) := by
  have h := N.reversed.l7P (fun q => -f q) hf.neg (by
    intro q
    simp only [a26, mem_Ioo]
    constructor <;> linarith [(hdom q).1, (hdom q).2])
  convert h using 1
  ext x
  simp only [a9l, bUg, mem_ofPred_eq, bkQ,
    bL8, neg_lt_neg_iff]
theorem gJR (f : aZ → ℝ)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (q : aZ) :
    N.cO (q, f q) ∈ closure (N.bUg f) := by
  let F : ℝ → M := fun t => N.cO (q, t)
  have hc : ContinuousWithinAt F (Ioo (-N.epsilon⁻¹) (f q)) (f q) :=
    N.acz.continuousOn.continuousAt
      (N.aJf.mem_nhds ⟨mem_univ _, hdom q⟩) |>.comp_continuousWithinAt
        (continuous_const.prodMk continuous_id).continuousWithinAt
  apply closure_mono (t := N.bUg f) ?_ (hc.mem_closure_image ?_)
  · rintro x ⟨t, ht, rfl⟩
    have hz : (q, t) ∈ N.acG :=
      ⟨mem_univ _, ht.1, ht.2.trans (hdom q).2⟩
    refine ⟨N.acj hz, ?_⟩
    change (N.dD (N.cO (q, t))).2 < _
    rw [N.aib hz]
    exact ht.2
  · rw [closure_Ioo (hdom q).1.ne]
    exact ⟨(hdom q).1.le, le_rfl⟩
theorem advy (f : aZ → ℝ)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (q : aZ) :
    N.cO (q, f q) ∈ closure (N.a9l f) := by
  have h := N.reversed.gJR (fun q => -f q) (by
    intro p
    simp only [a26, mem_Ioo]
    constructor <;> linarith [(hdom p).1, (hdom p).2]) q
  have heq : N.reversed.bUg (fun q => -f q) = N.a9l f := by
    ext x
    simp only [a9l, bUg, mem_ofPred_eq, bkQ,
      bL8, neg_lt_neg_iff]
  simpa only [eQj, neg_neg, heq] using h
theorem advv (f : aZ → ℝ) :
    Disjoint (N.bUg f) (N.a9l f) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact (not_lt_of_ge (le_of_lt hx.2)) hy.2
end PoincareMT.d9
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem lCu : rXe.{u} := by
  intro M _ _ _ _ _ A
  rintro ⟨f, hf⟩
  let X := aSh × Poincare.Topology.Orientation.ProjectivePlane.cJe
  let : Nonempty X := Nonempty.map Poincare.Topology.Orientation.ProjectivePlane.fYQ inferInstance
  let : T2Space X := hf.isEmbedding.t2Space
  let : SecondCountableTopology X := hf.isEmbedding.secondCountableTopology
  let P := Poincare.Topology.Orientation.ProjectivePlane.pO6 f hf
    (Poincare.Topology.pO7 M A)
  let : Qd (Qa Real (Fin 3)) X := P.charts
  let : LocallyCompactSpace X :=
    ChartedSpace.locallyCompactSpace (Qa Real (Fin 3)) X
  obtain ⟨O⟩ := Poincare.Topology.Orientation.ProjectivePlane.jVG P
  exact Poincare.Topology.Orientation.ProjectivePlane.lDF O
theorem advY
    (hM83 : rXe.{u})
    {M : Type u} [Qb M] [T2Space M]
    [SecondCountableTopology M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M]
    (H : gwZ (M := M)) :
    dnf (M := M) := by
  obtain ⟨O⟩ := H.orientation
  exact hM83 M O
theorem advQ
    {M : Type u} [Qb M] [T2Space M]
    [SecondCountableTopology M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [CompactSpace M] [Qo M] :
    dnf (M := M) := by
  obtain ⟨H⟩ := lj3 (M := M)
  exact advY lCu H
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
set_option linter.style.haveILetI false
theorem advK : rXb.{u} := by
  intro M _ _ _ _ _ _ P S
  letI : Qb S.model := S.az6
  letI : Qd (Qa ℝ (Fin 3)) S.model := S.aEV
  letI : Qe (𝓡 3) ∞ S.model := S.aKT
  letI : T2Space S.model := S.mCF
  letI : SecondCountableTopology S.model := S.mCG
  letI : CompactSpace S.model := S.bSX
  have kyy : Qo S.model :=
    S.iLT.symm.toHomotopyEquiv.simplyConnectedSpace
  letI : Qo S.model := kyy
  exact ⟨⟨kyy, lj3⟩⟩
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def f3I (v : E3) : Set E3 :=
  {y | inner Real v y ∈ Icc (-2 : Real) 0 ∧
    ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ ^ 2 =
      bnh (inner Real v y + 2)}
private theorem quB {v : E3} (hv : ‖v‖ = 1) (y : E3) :
    ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ ^ 2 = ‖y‖ ^ 2 - inner Real v y ^ 2 := by
  have hvv : inner Real v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  change ‖((Hemisphere.Plane v).orthogonalProjectionOnto y : E3)‖ ^ 2 = _
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton Real hv, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    hvv, real_inner_comm y v, real_inner_self_eq_norm_sq]
  ring
private theorem mtM {v : E3} (p : S2) (hp : inner Real v (p : E3) ≤ 0) :
    dG9 v p = cUx (inner Real v (p : E3)) := by
  by_cases hn : inner Real v (p : E3) < 0
  · exact if_pos hn
  · have he : inner Real v (p : E3) = 0 := le_antisymm hp (le_of_not_gt hn)
    rw [j7h p (by linarith),
      gOu v p (by rw [he]; norm_num), he]
    norm_num [cUx]
theorem quC {v : E3} (hv : ‖v‖ = 1) :
    (fun p : S2 => dG9 v p • (p : E3)) ''
      {p | inner Real v (p : E3) ≤ 0} = f3I v := by
  apply Subset.antisymm
  · rintro y ⟨p, hp, rfl⟩
    have ht : inner Real v (p : E3) ∈ Icc (-1 : Real) 0 := by
      have hh : |inner Real v (p : E3)| ≤ 1 := by
        simpa [hv] using abs_real_inner_le_norm v (p : E3)
      exact ⟨(abs_le.mp hh).1, hp⟩
    have he := zJC ht
    change _ ∈ Icc (-2 : Real) 0 ∧ _ = _
    rw [inner_smul_right, mtM p hp]
    refine ⟨he.1, ?_⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs, mtM p hp,
      abs_of_pos (qun ht), mul_pow, quB hv]
    simpa only [norm_eq_of_mem_sphere, one_pow] using he.2
  · intro y hy
    obtain ⟨hyh, hyp⟩ := hy
    have hyne : y ≠ 0 := by
      intro he
      subst y
      simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, inner_zero_right, zero_add] at hyp
      rw [cK4 (by norm_num)] at hyp
      norm_num at hyp
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hyne
    let p : S2 := ⟨‖y‖⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']⟩
    have hph : inner Real v (p : E3) = inner Real v y / ‖y‖ := by
      change inner Real v (‖y‖⁻¹ • y) = _
      rw [inner_smul_right]
      ring
    have ht : inner Real v (p : E3) ∈ Icc (-1 : Real) 0 := by
      have hh : |inner Real v (p : E3)| ≤ 1 := by
        simpa [hv] using abs_real_inner_le_norm v (p : E3)
      exact ⟨(abs_le.mp hh).1, by rw [hph]; exact div_nonpos_of_nonpos_of_nonneg hyh.2 hn.le⟩
    have he := zJD ht
      (show inner Real v y + 2 ∈ Icc (0 : Real) 2 by constructor <;> linarith [hyh.1, hyh.2]) hn
      (show ‖y‖ * inner Real v (p : E3) = inner Real v y + 2 - 2 by
        rw [hph]; field_simp; ring)
      (show ‖y‖ ^ 2 * (1 - inner Real v (p : E3) ^ 2) =
        bnh (inner Real v y + 2) by
          rw [hph, ← hyp, quB hv]
          field_simp)
    refine ⟨p, ht.2, ?_⟩
    dsimp only
    rw [mtM p ht.2, he]
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
theorem zJH {v : E3} (hv : ‖v‖ = 1) :
    range (fun p : S2 => dG9 v p • (p : E3)) =
      f3I v ∪ ah3 v := by
  rw [← quC hv]
  apply Subset.antisymm
  · rintro y ⟨p, rfl⟩
    by_cases hp : 0 ≤ inner Real v (p : E3)
    · right
      exact ⟨p, hp, by dsimp only; rw [j7h p hp]⟩
    · exact Or.inl ⟨p, (lt_of_not_ge hp).le, rfl⟩
  · rintro y (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, rfl⟩
    · exact ⟨p, by dsimp only; rw [j7h p hp]⟩
theorem quD {v : E3} (hv : ‖v‖ = 1) :
    f3I v = bYn v (-2) 1 ∪
      (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
        (Icc (-2 + (7 / 8 : Real) ^ 2) 0 ×ˢ sphere (0 : Hemisphere.Plane v) 1) := by
  have a6w (y : E3) :
      y ∈ (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
        (Icc (-2 + (7 / 8 : Real) ^ 2) 0 ×ˢ sphere (0 : Hemisphere.Plane v) 1) ↔
      inner Real v y ∈ Icc (-2 + (7 / 8 : Real) ^ 2) 0 ∧
        ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ = 1 := by
    constructor
    · rintro ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩
      have he := (Poincare.Geometry.Euclidean.aDg hv).symm_apply_apply (t, q)
      exact ⟨by rw [show inner Real v (t • v + (q : E3)) = t from congrArg Prod.fst he]; exact ht,
        by rw [show (Hemisphere.Plane v).orthogonalProjectionOnto (t • v + (q : E3)) = q from
          congrArg Prod.snd he]; exact mem_sphere_zero_iff_norm.mp hq⟩
    · rintro ⟨hh, hq⟩
      exact ⟨(inner Real v y, (Hemisphere.Plane v).orthogonalProjectionOnto y),
        ⟨hh, mem_sphere_zero_iff_norm.mpr hq⟩,
        (Poincare.Geometry.Euclidean.aDg hv).apply_symm_apply y⟩
  ext y
  rw [mem_union, zJn hv (-2) (by norm_num : (0 : Real) < 1), a6w]
  simp only [one_pow, one_mul, mul_one, div_one]
  change (inner Real v y ∈ Icc (-2 : Real) 0 ∧
    ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ ^ 2 =
      bnh (inner Real v y + 2)) ↔ _
  constructor
  · rintro ⟨hh, hq⟩
    by_cases hu : inner Real v y + 2 < 1 / 2
    · have hR := j7f
        (show inner Real v y + 2 ∈ Icc (0 : Real) (1 / 2) from ⟨by linarith [hh.1], hu.le⟩)
        (show (1 / 2 : Real) ∈ Icc (0 : Real) (1 / 2) by norm_num) hu
      rw [cK4 le_rfl, ← hq] at hR
      have hH := quh
        (sq_nonneg ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖) hR
        ⟨by linarith [hh.1], hu⟩ hq.symm
      exact Or.inl (Or.inl ⟨by nlinarith [norm_nonneg ((Hemisphere.Plane v).orthogonalProjectionOnto y)],
        by rw [hH]; ring⟩)
    · rw [cK4 (le_of_not_gt hu)] at hq
      have hn : ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ = 1 := by
        nlinarith [norm_nonneg ((Hemisphere.Plane v).orthogonalProjectionOnto y)]
      by_cases hb : inner Real v y ≤ -2 + (7 / 8 : Real) ^ 2
      · exact Or.inl (Or.inr ⟨hn, by constructor <;> linarith⟩)
      · exact Or.inr ⟨⟨(lt_of_not_ge hb).le, hh.2⟩, hn⟩
  · rintro ((⟨hq, hh⟩ | ⟨hq, hh⟩) | ⟨hh, hq⟩)
    · have hq1 : ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg ((Hemisphere.Plane v).orthogonalProjectionOnto y)]
      obtain ⟨hu, he⟩ := j7g
        (sq_nonneg ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖) hq1
      rw [hh]
      refine ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      convert he.symm using 1
      congr 1
      ring
    · refine ⟨⟨by linarith [hh.1], by norm_num at hh; linarith [hh.2]⟩, ?_⟩
      rw [hq, one_pow, cK4 (by linarith [hh.1])]
    · refine ⟨⟨by norm_num at hh; linarith [hh.1], hh.2⟩, ?_⟩
      rw [hq, one_pow, cK4 (by norm_num at hh; linarith [hh.1])]
theorem zJI {v : E3} (hv : ‖v‖ = 1) :
    ∃ F : Qc (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∃ K : Set E3, Ql K ∧ ∀ y ∉ K, F y = y) ∧
      F '' sphere (0 : E3) 1 =
        bYn v (-2) 1 ∪
          (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
            (Icc (-2 + (7 / 8 : Real) ^ 2) 0 ×ˢ sphere (0 : Hemisphere.Plane v) 1) ∪
          ah3 v := by
  obtain ⟨F, hsupport, hF, _, _⟩ := zJp hv
  refine ⟨F, hsupport, ?_⟩
  have hrange : F '' sphere (0 : E3) 1 =
      range (fun p : S2 => dG9 v p • (p : E3)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hF ⟨x, hx⟩).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, p.property, hF p⟩
  rw [hrange, zJH hv,
    quD hv]
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
local notation "IR2" => 𝓘(Real, Real × Real)
theorem zMu
    {g : S2 → E3}
    (H₁ H₂ F : Qc (𝓡 3) (𝓡 3) E3 E3 ∞)
    (rE aqh : Set E3) (C M : Fin 3 → Set E3)
    (hdecomp : range g = rE ∪ ⋃ i, C i)
    (sW : H₁ '' rE = aqh)
    (hfix : EqOn H₂ id aqh)
    (adJ : ∀ i, H₂ '' (H₁ '' C i) = M i)
    (oq : F '' sphere (0 : E3) 1 = aqh ∪ ⋃ i, M i) :
    ∃ H : Qc (𝓡 3) (𝓡 3) E3 E3 ∞,
      H '' range g = Saddle.shear '' sphere (0 : E3) 1 ∧
      ∃ B : Qc (𝓡 3) (𝓡 3) E3 E3 ∞,
        B '' sphere (0 : E3) 1 = range g := by
  have j7F : H₂ '' aqh = aqh := by
    calc
      H₂ '' aqh = id '' aqh := image_congr hfix
      _ = aqh := image_id aqh
  have dm3 : (H₁.trans H₂) '' range g = F '' sphere (0 : E3) 1 := by
    rw [Diffeomorph.coe_trans, image_comp, hdecomp, oq]
    simp only [image_union, image_iUnion, sW, j7F, adJ]
  let H := (H₁.trans H₂).trans (F.symm.trans Saddle.shear)
  have hH : H '' range g = Saddle.shear '' sphere (0 : E3) 1 := by
    change ((H₁.trans H₂).trans (F.symm.trans Saddle.shear)) '' range g = _
    rw [Diffeomorph.coe_trans, image_comp, dm3, Diffeomorph.coe_trans, image_comp]
    have hcancel : F.symm '' (F '' sphere (0 : E3) 1) = sphere (0 : E3) 1 :=
      F.toEquiv.symm_image_image _
    rw [hcancel]
  exact ⟨H, hH, Saddle.zJR H hH⟩
theorem zMv
    {g : S2 → E3}
    (F : Qc (𝓡 3) (𝓡 3) E3 E3 ∞)
    (Φ : Real → Real → Qc (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hzero : ∀ z x, Φ 0 z x = x)
    (hΦ : Qm Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2))
    (hΦinv : Qm Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2))
    {K : Set E2} (hfix : ∀ t z x, x ∉ K → Φ t z x = x)
    (χ : Real → Real) (hχ : Qm Real ∞ χ)
    (I : Set Real) (A B : Real → Set E2) (C M : Fin 3 → Set E3)
    (awy : ∀ z ∈ I, χ z = 1)
    (apm : ∀ z ∈ I, Φ 1 z '' A z = B z)
    (adD : range g = (⋃ z ∈ I, Saddle.slice (A z) z) ∪ ⋃ i, C i)
    (oq : F '' sphere (0 : E3) 1 =
      (⋃ z ∈ I, Saddle.slice (B z) z) ∪ ⋃ i, M i)
    (bxN : ∀ H₁ : Qc (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y, H₁ y = Saddle.toE3 (Φ (χ (y 2)) (y 2) (Saddle.toE2 y)) (y 2)) →
      ∃ H₂ : Qc (𝓡 3) (𝓡 3) E3 E3 ∞,
        EqOn H₂ id (⋃ z ∈ I, Saddle.slice (B z) z) ∧
        ∀ i, H₂ '' (H₁ '' C i) = M i) :
    ∃ H : Qc (𝓡 3) (𝓡 3) E3 E3 ∞,
      H '' range g = Saddle.shear '' sphere (0 : E3) 1 ∧
      ∃ B : Qc (𝓡 3) (𝓡 3) E3 E3 ∞,
        B '' sphere (0 : E3) 1 = range g := by
  obtain ⟨H₁, hH₁, _, _, sO, _, _⟩ :=
    Saddle.zMw Φ hzero hΦ hΦinv hfix χ hχ
  have sW := Saddle.qwd Φ χ A B H₁
    sO awy apm
  obtain ⟨H₂, zMy, zMz⟩ := bxN H₁ hH₁
  exact zMu H₁ H₂ F _ _ C M
    adD sW zMy zMz oq
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.Wall.Smoothing.Exterior.af4
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem zMM
    (r₀ r₁ : S2 → Real)
    (hr₀ : Qi (𝓡 2) 𝓘(Real, Real) ∞ r₀)
    (hr₁ : Qi (𝓡 2) 𝓘(Real, Real) ∞ r₁)
    (cqN : ∀ p, 0 < r₀ p) (hpos₁ : ∀ p, 0 < r₁ p)
    {ε : Real} (hε : 0 < ε)
    (heq : ∀ p : S2, (p : E3) 2 ∈ Icc (0 : Real) ε → r₀ p = r₁ p) :
    ∃ (η : Real) (E : Qc (𝓡 3) (𝓡 3) E3 E3 ∞),
      0 < η ∧ (∀ x : E3, x 2 ≤ η → E x = x) ∧
      (∃ K : Set E3, Ql K ∧ ∀ x ∉ K, E x = x) ∧
      ∀ p : S2, 0 ≤ (p : E3) 2 → E (r₀ p • (p : E3)) = r₁ p • (p : E3) := by
  let a : S2 → Real := fun p => Real.log (r₁ p) - Real.log (r₀ p)
  have hlog (r : S2 → Real) (hr : Qi (𝓡 2) 𝓘(Real, Real) ∞ r)
      (hp : ∀ p, 0 < r p) : Qi (𝓡 2) 𝓘(Real, Real) ∞ (fun p => Real.log (r p)) := by
    intro p
    exact (Real.contDiffAt_log.mpr (hp p).ne').contMDiffAt.comp p (hr p)
  have ha : Qi (𝓡 2) 𝓘(Real, Real) ∞ a := (hlog _ hr₁ hpos₁).sub (hlog _ hr₀ cqN)
  let b : Real × S2 → Real := fun z => r₀ z.2 * Real.exp (z.1 * a z.2)
  have hb : Qh b := (hr₀.continuous.comp continuous_snd).mul
    (continuous_fst.mul (ha.continuous.comp continuous_snd)).rexp
  have hbpos (t : Real) (p : S2) : 0 < b (t, p) := mul_pos (cqN p) (Real.exp_pos _)
  let p₀ : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩
  obtain ⟨z₀, _, hmin⟩ := (isCompact_Icc.prod (isCompact_univ : Ql (univ : Set S2))).exists_isMinOn
    (show (Icc (0 : Real) 1 ×ˢ (univ : Set S2)).Nonempty from ⟨(0, p₀), by simp⟩)
    hb.continuousOn
  let m := b z₀
  have hm : 0 < m := hbpos z₀.1 z₀.2
  have hmb (t : Real) (ht : t ∈ Icc (0 : Real) 1) (p : S2) : m ≤ b (t, p) :=
    hmin ⟨ht, mem_univ p⟩
  let η := m * ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  let U : TopologicalSpace.Opens E3 := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let radial : U → S2 := fun x =>
    ⟨‖x.val‖⁻¹ • x.val, by simp [norm_smul, norm_ne_zero_iff.mpr x.property]⟩
  have hn : Qi (𝓡 3) 𝓘(Real, Real) ∞ (fun x : U => ‖x.val‖) := by
    intro x
    exact (contDiffAt_norm Real x.property).contMDiffAt.comp x (contMDiff_subtype_val x)
  have hr : Qi (𝓡 3) (𝓡 2) ∞ radial :=
    ((hn.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul
      contMDiff_subtype_val).codRestrict_sphere _
  let V : E3 → E3 := fun x => if hx : x = 0 then 0 else a (radial ⟨x, hx⟩) • x
  have hV : ContDiffOn Real ∞ V U := by
    intro x hx
    have hs : Qi (𝓡 3) (𝓡 3) ∞ (fun y : U => V y.val) := by
      convert (ha.comp hr).smul contMDiff_subtype_val using 1
      funext y
      exact dif_neg y.property
    exact (contMDiffAt_subtype_iff.mp (hs ⟨x, hx⟩)).contDiffAt.contDiffWithinAt
  let g : Real × S2 → E3 := fun z => b z • (z.2 : E3)
  have hg : Qh g := hb.smul (continuous_subtype_val.comp continuous_snd)
  let P : Set S2 := {p | ε / 2 ≤ (p : E3) 2}
  have hP : IsCompact P := (isClosed_le continuous_const (by fun_prop)).isCompact
  let K := g '' (Icc (0 : Real) 1 ×ˢ P)
  have hK : Ql K := (isCompact_Icc.prod hP).image hg
  let O : Set E3 := {x | η < x 2}
  have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
  have hOU : O ⊆ U := by
    intro x hx hzero
    change η < x 2 at hx
    rw [hzero] at hx
    simp only [PiLp.zero_apply] at hx
    linarith
  have hKO : K ⊆ O := by
    rintro x ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩
    change η < b (t, p) * (p : E3) 2
    have hp' : ε / 2 ≤ (p : E3) 2 := hp
    have hm' := hmb t ht p
    have hb' := hbpos t p
    dsimp [η]
    nlinarith
  obtain ⟨χ, hχ, hχc, hχO, hχK⟩ :=
    Poincare.acI.Interior.iIu hK hO hKO
  let W : E3 → E3 := fun x => χ x • V x
  have hW : Qm Real ∞ W :=
    Poincare.acI.Interior.msP hO (hV.mono hOU) hχ hχO
  have hWc : HasCompactSupport W := hχc.smul_right
  obtain ⟨Φ, hi, hs, ho, hfix⟩ :=
    dr6
      (fun z : Real × E3 => W z.2) (hW.comp contDiff_snd) hχc.isCompact
      (fun _ x hx => by change χ x • V x = 0; rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hWc hW (by simp)
  refine ⟨η, Φ 0 1, hη, ?_, ⟨tsupport χ, hχc.isCompact, hfix 0 1⟩, ?_⟩
  · intro x hx
    exact hfix 0 1 x (fun h => (not_lt_of_ge hx) (hχO h))
  · intro p hp
    have hgne (t : Real) : g (t, p) ≠ 0 := smul_ne_zero (hbpos t p).ne' (ne_zero_of_mem_unit_sphere p)
    have ads (t : Real) : radial ⟨g (t, p), hgne t⟩ = p := by
      apply Subtype.ext
      change ‖b (t, p) • (p : E3)‖⁻¹ • (b (t, p) • (p : E3)) = (p : E3)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hbpos t p), norm_eq_of_mem_sphere,
        mul_one, smul_smul, inv_mul_cancel₀ (hbpos t p).ne', one_smul]
    have hVg (t : Real) : V (g (t, p)) = (a p * b (t, p)) • (p : E3) := by
      change (if hx : g (t, p) = 0 then 0 else a (radial ⟨g (t, p), hx⟩) • g (t, p)) = _
      rw [dif_neg (hgne t), ads]
      exact smul_smul _ _ _
    have abx (t : Real) (ht : t ∈ Icc (0 : Real) 1) :
        W (g (t, p)) = (a p * b (t, p)) • (p : E3) := by
      change χ (g (t, p)) • V (g (t, p)) = _
      rw [hVg]
      by_cases hpP : p ∈ P
      · rw [(hχK _ ⟨(t, p), ⟨ht, hpP⟩, rfl⟩).eq_of_nhds, one_smul]
      · have ha0 : a p = 0 := by
          have hp' : ¬ ε / 2 ≤ (p : E3) 2 := hpP
          dsimp [a]
          rw [heq p ⟨hp, by linarith⟩, sub_self]
        rw [ha0, zero_mul, zero_smul, smul_zero]
    have hder (t : Real) : HasDerivAt (fun t => g (t, p))
        ((a p * b (t, p)) • (p : E3)) t := by
      convert! ((((hasDerivAt_id t).mul_const (a p)).exp).const_mul (r₀ p)).smul_const (p : E3) using 1
      dsimp [g, b]
      congr 1
      ring
    have he := ODE_solution_unique (v := fun _ => W) (fun _ => hL)
      (f := fun t => Φ 0 t (r₀ p • (p : E3))) (g := fun t => g (t, p))
      ((hs 0).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun t _ => (ho 0 (r₀ p • (p : E3)) t).hasDerivWithinAt)
      (hg.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun t ht => by rw [abx t (Ico_subset_Icc_self ht)]; exact (hder t).hasDerivWithinAt)
      (by simp [hi, g, b])
    have hb1 : b (1, p) = r₁ p := by
      dsimp [b, a]
      rw [one_mul, Real.exp_sub, Real.exp_log (hpos₁ p), Real.exp_log (cqN p)]
      field_simp [(cqN p).ne']
    simpa only [g, hb1] using he (show (1 : Real) ∈ Icc 0 1 by simp)
end Poincare.Manifold.kG.Saddle.Wall.Smoothing.Exterior.af4
end
end
section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Rounding
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem qwO
    (b : Qc (𝓡 3) (𝓡 3) E3 E3 ∞)
    (g : E2 → S2) (hgi : InjOn g (closedBall 0 1))
    (hgl : ∀ x ∈ closedBall (0 : E2) 1,
      Qn (𝓡 2) (𝓡 2) ∞ g x)
    (W O : Set E3) (hW : IsOpen W) (hO : IsOpen O)
    (hDW : (fun x => b (g x)) '' closedBall (0 : E2) 1 ⊆ W)
    (hBO : (b '' closedBall (0 : E3) 1) \
      ((fun x => b (g x)) '' closedBall (0 : E2) 1) ⊆ O) :
    ∃ K : Set E3, Ql K ∧ K ⊆ O ∧
      Disjoint K ((fun x => b (g x)) '' closedBall (0 : E2) 1) ∧
      ∃ F : Qc (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ x ∉ K, F x = x) ∧
        F '' (b '' closedBall (0 : E3) 1) ⊆
          (b '' closedBall (0 : E3) 1) ∩ W := by
  obtain ⟨C, e, abC, _, _, hzero, u6⟩ :=
    zH3 b g hgi hgl
  obtain ⟨_, _, _, _, K, hK, hKO, hKD, F, hfix, himage, _⟩ :=
    zUF C e
      ((isCompact_closedBall 0 1).image b.continuous) hW hO abC hzero
      (u6.trans (image_mono sphere_subset_closedBall)) hDW hBO
  exact ⟨K, hK, hKO, hKD, F, hfix, himage⟩
end Poincare.Manifold.kG.Rounding
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Reverse
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
theorem zUe
    (B D : Qc (𝓡 3) (𝓡 3) E3 E3 ∞)
    (ake : D '' (B '' closedBall (0 : E3) 1) ⊆ B '' closedBall (0 : E3) 1)
    (g : E2 -> E3) (hg : Qm Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {r : Real} (hr : 1 < r)
    (hsub : g '' closedBall (0 : E2) r ⊆ B '' sphere (0 : E3) 1)
    (hfix : ∀ x ∈ g '' closedBall (0 : E2) r, D x = x) :
    ∃ E : Qc (𝓡 3) (𝓡 3) E3 E3 ∞,
      ∃ W : Set E3, IsOpen W ∧ g '' closedBall (0 : E2) 1 ⊆ W ∧
        (∀ x ∈ W, E x = x) ∧
        E '' (B '' closedBall (0 : E3) 1) = D '' (B '' closedBall (0 : E3) 1) := by
  obtain ⟨ρ, hρ, hρr⟩ := exists_between hr
  have aLe : 0 < ρ := zero_lt_one.trans hρ
  have hrpos : 0 < r := zero_lt_one.trans hr
  let P : Set E3 := g '' closedBall (0 : E2) ρ
  let K : Set E3 := g '' closedBall (0 : E2) 1
  have hP : Ql P := (isCompact_closedBall _ _).image hg.continuous
  have hK : Ql K := (isCompact_closedBall _ _).image hg.continuous
  have hKP : K ⊆ P := image_mono (closedBall_subset_closedBall hρ.le)
  have hPr : P ⊆ g '' closedBall (0 : E2) r :=
    image_mono (closedBall_subset_closedBall hρr.le)
  have fn4 : P ⊆ B '' sphere (0 : E3) 1 := hPr.trans hsub
  obtain ⟨U, hU, hKU, zUL⟩ :=
    qzG B g hg hgi hgd aLe hρ fn4
  obtain ⟨T, hT, hPT, zUM⟩ :=
    qzG B g hg hgi hgd hrpos hρr hsub
  have aUU : ∀ x ∈ P, D x = x := fun x hx => hfix x (hPr hx)
  have hder (t : Real) (ht : t ∈ Icc (0 : Real) 1) (x : E3) (hx : x ∈ P) :
      Function.Bijective (fderiv Real (fun y => (1 - t) • y + t • D y) x) :=
    zUN B D ake hT
      (fun y hy => hfix y (zUM hy)) ⟨hPT hx, fn4 hx⟩ ht
  obtain ⟨S, _, _, V, hV, hKV, F, _, hFD, fZd⟩ :=
    qrY D.contMDiff.contDiff hP hK hKP aUU
      hder hU hKU zUL
  have frd : F '' (B '' sphere (0 : E3) 1) = B '' sphere (0 : E3) 1 := by
    calc
      F '' (B '' sphere (0 : E3) 1) = id '' (B '' sphere (0 : E3) 1) :=
        image_congr fZd
      _ = B '' sphere (0 : E3) 1 := image_id _
  have hdim : 1 < Module.rank Real E3 := by rw [← Module.finrank_eq_rank]; norm_num
  have zUO : (B.trans F).toHomeomorph '' sphere (0 : E3) 1 =
      B.toHomeomorph '' sphere (0 : E3) 1 := by
    change (F ∘ B) '' sphere (0 : E3) 1 = B '' sphere (0 : E3) 1
    rw [image_comp, frd]
  have zUP : F '' (B '' closedBall (0 : E3) 1) = B '' closedBall (0 : E3) 1 := by
    have h := (B.trans F).toHomeomorph.eX9
      B.toHomeomorph hdim zUO
    change (F ∘ B) '' closedBall (0 : E3) 1 = B '' closedBall (0 : E3) 1 at h
    rwa [image_comp] at h
  have zUQ : F.symm '' (B '' closedBall (0 : E3) 1) = B '' closedBall (0 : E3) 1 := by
    calc
      F.symm '' (B '' closedBall (0 : E3) 1) =
          F.symm '' (F '' (B '' closedBall (0 : E3) 1)) := congrArg (image F.symm) zUP.symm
      _ = B '' closedBall (0 : E3) 1 := by
        rw [← image_comp]
        simp only [Function.comp_def, F.symm_apply_apply, image_id']
  refine ⟨F.symm.trans D, F '' V, F.toHomeomorph.isOpenMap V hV, ?_, ?_, ?_⟩
  · intro x hx
    have hxV : x ∈ V := hKV hx
    refine ⟨x, hxV, ?_⟩
    exact (hFD hxV).trans (aUU x (hKP hx))
  · rintro _ ⟨x, hx, rfl⟩
    change D (F.symm (F x)) = F x
    rw [F.symm_apply_apply]
    exact (hFD hx).symm
  · change (D ∘ F.symm) '' (B '' closedBall (0 : E3) 1) = _
    rw [image_comp, zUQ]
end Poincare.Manifold.kG.Reverse
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.cob
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
def bQu : S1 := ⟨EuclideanSpace.single 1 1, by simp⟩
private theorem qoz (c : Real) :
    ContDiffOn Real ∞ (fun x : E2 =>
      WithLp.toLp 2 ![x 0, x 1 + c * Real.sqrt (1-(x 0)^2)] : E2 → E2)
      {x | |x 0| < 1} := by
  have jU (i : Fin 2) : ContDiffOn Real ∞ (fun x : E2 => x i) {x | |x 0| < 1} :=
    (EuclideanSpace.proj (𝕜 := Real) i).contDiff.contDiffOn
  have hs : ContDiffOn Real ∞ (fun x : E2 => Real.sqrt (1-(x 0)^2)) {x | |x 0| < 1} :=
    (contDiffOn_const.sub ((jU 0).pow 2)).sqrt (by
      intro x hx
      change |x 0| < 1 at hx
      have ha := abs_lt.mp hx
      nlinarith)
  apply (contDiffOn_piLp 2).mpr
  intro i
  fin_cases i
  · exact jU 0
  · exact (jU 1).add (contDiffOn_const.mul hs)
def cUk : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun x := WithLp.toLp 2 ![x 0, x 1 - Real.sqrt (1-(x 0)^2)]
  invFun x := WithLp.toLp 2 ![x 0, x 1 + Real.sqrt (1-(x 0)^2)]
  source := {x | |x 0| < 1}
  target := {x | |x 0| < 1}
  map_source' _ hx := hx
  map_target' _ hx := hx
  left_inv' x _ := by ext i; fin_cases i <;> simp
  right_inv' x _ := by ext i; fin_cases i <;> simp
  open_source := isOpen_lt ((EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).continuous.abs)
    continuous_const
  open_target := isOpen_lt ((EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).continuous.abs)
    continuous_const
  contMDiffOn_toFun := by
    simpa only [neg_one_mul, sub_eq_add_neg] using (qoz (-1)).contMDiffOn
  contMDiffOn_invFun := by
    simpa only [one_mul] using (qoz 1).contMDiffOn
theorem qow : (bQu : E2) ∈ cUk.source := by
  norm_num [bQu, cUk]
theorem j5q (t : Real) :
    cUk ((1+t) • (bQu : E2)) = WithLp.toLp 2 ![0, t] := by
  ext i
  fin_cases i <;> simp [cUk, bQu]
theorem qox :
    ∀ᶠ x in 𝓝 (bQu : E2), x ∈ sphere (0 : E2) 1 →
      cUk x = WithLp.toLp 2 ![x 0, 0] := by
  have hpos : ∀ᶠ x : E2 in 𝓝 (bQu : E2), 0 < x 1 :=
    ((EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).continuous.continuousAt).eventually
      (Ioi_mem_nhds (by norm_num [bQu] : 0 < (bQu : E2) 1))
  filter_upwards [hpos] with x hx hs
  have hn : (x 0)^2 + (x 1)^2 = 1 := by
    have hn := EuclideanSpace.norm_sq_eq x
    rw [mem_sphere_zero_iff_norm.mp hs] at hn
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hn.symm
  have hroot : Real.sqrt (1-(x 0)^2) = x 1 := by
    rw [show 1-(x 0)^2 = (x 1)^2 by linarith, Real.sqrt_sq hx.le]
  ext i
  fin_cases i <;> simp [cUk, hroot]
theorem mpm
    (A R : Qc (𝓡 2) (𝓡 2) E2 E2 ∞)
    {w : Real} (hw : 0 < w)
    (u6 : ∀ s ∈ Ioo (-w) w, R (WithLp.toLp 2 ![s, 0]) ∈ A '' sphere (0 : E2) 1)
    (lU : ∀ᶠ t in 𝓝[<] (0 : Real),
      R (WithLp.toLp 2 ![0, t]) ∈ A '' ball (0 : E2) 1) :
    ∃ F : Qc (𝓡 2) (𝓡 2) E2 E2 ∞,
      F '' closedBall (0 : E2) 1 = A '' closedBall (0 : E2) 1 ∧
      F '' ball (0 : E2) 1 = A '' ball (0 : E2) 1 ∧
      F '' sphere (0 : E2) 1 = A '' sphere (0 : E2) 1 ∧
      (F : E2 → E2) =ᶠ[𝓝 (bQu : E2)] (fun x => R (cUk x)) := by
  let P := cUk.trans R.toPartialDiffeomorph
  have jU : ∀ᶠ x : E2 in 𝓝 (bQu : E2), x 0 ∈ Ioo (-w) w :=
    ((EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).continuous.continuousAt).eventually
      (Ioo_mem_nhds (by simpa [bQu] using neg_neg_of_pos hw)
        (by simpa [bQu] using hw))
  apply zv1 A P bQu
    ⟨qow, mem_univ _⟩
  · filter_upwards [qox, jU] with x hx hwx
    intro hs
    change R (cUk x) ∈ A '' sphere (0 : E2) 1
    rw [hx hs]
    exact u6 _ hwx
  · filter_upwards [lU] with t ht
    change R (cUk ((1+t) • (bQu : E2))) ∈ _
    rw [j5q]
    exact ht
end Poincare.Manifold.kG.cob
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.cDe
private abbrev E1 := Qa Real (Fin 1)
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
theorem mqg
    (A B : Qc (𝓡 2) (𝓡 2) E2 E2 ∞)
    {r : Real} (hr : 1 < r)
    (f g : E1 → S1)
    (hfi : InjOn f (closedBall 0 r))
    (hfl : ∀ x ∈ closedBall (0 : E1) r,
      Qn (𝓡 1) (𝓡 1) ∞ f x)
    (hgi : InjOn g (closedBall 0 r))
    (hgl : ∀ x ∈ closedBall (0 : E1) r,
      Qn (𝓡 1) (𝓡 1) ∞ g x)
    (hmark : ∀ x ∈ closedBall (0 : E1) r, A (f x) = B (g x))
    (V : Set E2) (hV : IsOpen V)
    (dGZ : (fun x => A (f x)) '' closedBall (0 : E1) r ⊆ V)
    (kH : V ∩ (A '' closedBall 0 1) = V ∩ (B '' closedBall 0 1))
    (O : Set E2) (hO : IsOpen O)
    (hAO : (A '' closedBall (0 : E2) 1) \
      ((fun x => A (f x)) '' closedBall (0 : E1) 1) ⊆ O)
    (hBO : (B '' closedBall (0 : E2) 1) \
      ((fun x => A (f x)) '' closedBall (0 : E1) 1) ⊆ O) :
    ∃ K : Set E2, Ql K ∧ K ⊆ O ∧
      Disjoint K ((fun x => A (f x)) '' closedBall (0 : E1) 1) ∧
      ∃ Φ : Real → Qc (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Φ 0 x = x) ∧
        Qm Real ∞ (fun z : Real × E2 => Φ z.1 z.2) ∧
        Qm Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2) ∧
        (∀ t x, x ∉ K → Φ t x = x) ∧
        Φ 1 '' (A '' closedBall 0 1) = B '' closedBall 0 1 := by
  obtain ⟨E, hE, W, hW, zDY, hEW⟩ :=
    zDZ A B hr f g hfi hfl hgi hgl
      hmark V hV dGZ kH
  obtain ⟨K, hK, hKO, mqi, Φ, hΦ0, hΦs, hΦi, bJO, hΦ⟩ :=
    Compression.zy9 A E f
      (hfi.mono (closedBall_subset_closedBall hr.le))
      (fun x hx => hfl x (closedBall_subset_closedBall hr.le hx))
      hW hO zDY hEW hAO (by rwa [hE])
  exact ⟨K, hK, hKO, mqi, Φ, hΦ0, hΦs, hΦi, bJO, (image_congr hΦ).trans hE⟩
end Poincare.Manifold.kG.akl.cDe
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open Plane.deX.deY
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
theorem fq4
    (C D : S1 → E2)
    (hC : _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ C)
    (hD : _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ D)
    (hCD : aOI C D) : ¬ aOI D C := by
  intro hDC
  obtain ⟨A, hA⟩ := fqG C hC
  obtain ⟨B, hB⟩ := fqG D hD
  have hAB := (iHx C D A B hA hB).mp hCD
  have hBA := (iHx D C B A hB hA).mp hDC
  let q : E2 := EuclideanSpace.single 0 1
  have hq : q ∈ sphere (0 : E2) 1 := by simp [q]
  have hqA : A q ∈ A '' closedBall 0 1 := mem_image_of_mem A (sphere_subset_closedBall hq)
  have zBW := hBA ((image_mono ball_subset_closedBall) (hAB hqA))
  obtain ⟨x, hx, hxeq⟩ := zBW
  have hxq := A.injective hxeq
  subst x
  exact (ne_of_lt (mem_ball_zero_iff.mp hx)) (mem_sphere_zero_iff_norm.mp hq)
theorem zBI
    (C : Fin 2 → S1 → E2) (D : Fin 3 → Fin 2 → S1 → E2)
    (hC : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C i))
    (hD : ∀ k i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (D k i))
    (hzero : ¬ aOI (D 0 0) (D 0 1))
    (hzero' : ¬ aOI (D 0 1) (D 0 0))
    (hone : aOI (D 1 0) (D 1 1) ∨ aOI (D 1 1) (D 1 0))
    (aCw : (aOI (D 2 0) (D 2 1) ↔ aOI (D 1 1) (D 1 0)) ∧
      (aOI (D 2 1) (D 2 0) ↔ aOI (D 1 0) (D 1 1))) :
    ∃ k : Fin 3, ∀ i j : Fin 2, i ≠ j →
      (aOI (C i) (C j) ↔ aOI (D k i) (D k j)) := by
  classical
  have hCa := fq4 (C 0) (C 1) (hC 0) (hC 1)
  have hCb := fq4 (C 1) (C 0) (hC 1) (hC 0)
  have hDa := fq4 (D 1 0) (D 1 1) (hD 1 0) (hD 1 1)
  have hDb := fq4 (D 1 1) (D 1 0) (hD 1 1) (hD 1 0)
  have hchoose (k : Fin 3)
      (h01 : aOI (C 0) (C 1) ↔ aOI (D k 0) (D k 1))
      (h10 : aOI (C 1) (C 0) ↔ aOI (D k 1) (D k 0)) :
      ∃ k : Fin 3, ∀ i j : Fin 2, i ≠ j →
        (aOI (C i) (C j) ↔ aOI (D k i) (D k j)) := by
    refine ⟨k, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · exact h10
    · exact (hij rfl).elim
  by_cases h01 : aOI (C 0) (C 1)
  · rcases hone with k2N | zBX
    · apply hchoose 1 <;> tauto
    · apply hchoose 2 <;> tauto
  · by_cases h10 : aOI (C 1) (C 0)
    · rcases hone with k2N | zBX
      · apply hchoose 2 <;> tauto
      · apply hchoose 1 <;> tauto
    · apply hchoose 0 <;> tauto
end Poincare.Manifold.kG.akl.Terminal
end
end
