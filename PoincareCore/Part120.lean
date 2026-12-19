/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Data.Sign.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.Basic
import PoincareCore.Part116
import PoincareCore.Part117
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => Continuous
local notation:max "Qg" => DecidableEq
local notation:max "Qh" => LocallyCompactSpace
local notation:max "Qi" => AddCircle
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => ContDiff
local notation:max "Ql" => DiscreteTopology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 2) := ⟨by simp⟩
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
private abbrev coordinates := Complex.orthonormalBasisOneI.repr
open PoincareMT Plane
private theorem zGN (a : Real) :
    InjOn asV (Ico a (a + 1)) := by
  intro s hs t ht heq
  obtain ⟨n, hn⟩ := dG2.mp heq
  have nW : (-1 : Real) < n := by linarith [hs.1, ht.2]
  have tW : (n : Real) < 1 := by linarith [hs.2, ht.1]
  have hl : (-1 : Int) < n := by exact_mod_cast nW
  have hh : n < (1 : Int) := by exact_mod_cast tW
  have : n = 0 := by omega
  simpa [this] using hn
private theorem zGO (s : Real) :
    HasDerivAt (fun t : Real => (asV t : E2))
      ((2 * Real.pi) • coordinates (Complex.I *
        (Circle.exp ((2 * Real.pi) * s) : ℂ))) s := by
  convert! (qoH coordinates ((2 * Real.pi) * s)).scomp s
    ((hasDerivAt_id s).const_mul (2 * Real.pi)) using 1
  simp
theorem qtc
    (L : Real ≃ₘ[Real] Real) (hm : StrictMono L)
    (p8 : ∀ s, L (s + 1) = L s + 1) :
    ∃ G : E2 ≃ₘ[Real] E2,
      (∃ K : Set E2, Qe K ∧ ∀ x ∉ K, G x = x) ∧
      ∀ s, G (asV s) = (asV (L s) : E2) := by
  let B : Real → Real → Real := fun t s => (1 - t) * s + t * L s
  have hB : Qk Real ∞ (fun z : Real × Real => B z.1 z.2) :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (L.contDiff.comp contDiff_snd))
  have hBp (t s : Real) : B t (s + 1) = B t s + 1 := by
    dsimp [B]
    rw [p8]
    ring
  have hBd (t s : Real) : HasDerivAt (B t) ((1 - t) + t * deriv L s) s := by
    convert! ((hasDerivAt_id s).const_mul (1 - t)).add
      (((L.contDiff.differentiable (by simp)) s).hasDerivAt.const_mul t) using 1
    simp
  have am1 (t : Real) (ht : t ∈ Icc 0 1) (s : Real) :
      0 < (1 - t) + t * deriv L s := by
    have hpos : 0 < deriv L s :=
      lt_of_le_of_ne hm.monotone.deriv_nonneg (qo3 L s).symm
    by_cases hzero : t = 0
    · simp [hzero]
    · exact add_pos_of_nonneg_of_pos (by linarith [ht.2])
        (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm hzero)) hpos)
  have hBm (t : Real) (ht : t ∈ Icc 0 1) : StrictMono (B t) :=
    strictMono_of_deriv_pos (fun s => by
      rw [(hBd t s).deriv]
      exact am1 t ht s)
  let γ : Real → Real → E2 := fun t s => asV (B t s)
  have hγ : Qk Real ∞ (fun z : Real × Real => γ z.1 z.2) :=
    ((contMDiff_coe_sphere (E := E2) (n := 1) (m := ∞)).comp
      cvV).contDiff.comp hB
  have hp (t : Real) : Periodic (γ t) 1 := by
    intro s
    dsimp [γ]
    rw [hBp, iIw]
  have hi (t : Real) (ht : t ∈ Icc 0 1) : InjOn (γ t) (Ico 0 1) := by
    intro s hs u hu heq
    apply (hBm t ht).injective
    apply zGN (B t 0)
    · exact ⟨(hBm t ht).monotone hs.1, by
        rw [← hBp, zero_add]; exact (hBm t ht) hs.2⟩
    · exact ⟨(hBm t ht).monotone hu.1, by
        rw [← hBp, zero_add]; exact (hBm t ht) hu.2⟩
    · exact Subtype.ext heq
  have hr (t : Real) (ht : t ∈ Icc 0 1) (s : Real) : deriv (γ t) s ≠ 0 := by
    have hd := (zGO (B t s)).scomp s (hBd t s)
    change HasDerivAt (γ t) _ s at hd
    rw [hd.deriv]
    apply smul_ne_zero (ne_of_gt (am1 t ht s))
    apply smul_ne_zero (ne_of_gt Real.two_pi_pos)
    exact norm_ne_zero_iff.mp (by
      simp only [coordinates.norm_map, norm_mul, Complex.norm_I, Circle.norm_coe, one_mul]
      norm_num)
  let c : Real → S1 → E2 := fun t => dV9 1 coordinates (γ t)
  have hc : ContMDiff (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞
      (fun z : Real × S1 => c z.1 z.2) :=
    j5m (by norm_num) coordinates γ hγ hp
  have zGP (t s : Real) : c t (asV s) = γ t s := by
    change dV9 1 coordinates (γ t)
      (aSl coordinates ((2 * Real.pi) * s)) = γ t s
    rw [f2L (by norm_num) coordinates (hp t)]
    congr 1
    field_simp
  have zGQ (t : Real) : Qk Real ∞ (γ t) :=
    hγ.comp (f := fun s : Real => (t, s))
      (show ContDiff Real ∞ (fun s : Real => (t, s)) from
      contDiff_const.prodMk contDiff_id)
  have hci (t : Real) (ht : t ∈ Icc 0 1) : Injective (c t) :=
    qoQ (by norm_num : (0 : Real) < 1)
      coordinates (hp t) (hi t ht)
  have hcm (t : Real) (ht : t ∈ Icc 0 1) (p : S1) :
      Injective (mfderiv (𝓡 1) (𝓡 2) (c t) p) :=
    qoR (by norm_num : (0 : Real) < 1)
      coordinates (hp t) (zGQ t) (hr t ht) p
  obtain ⟨dQ, bi2, _, hcompact, aR1⟩ :=
    qoS
      (Orientation.map (Fin 2) coordinates.toLinearEquiv Complex.orientation)
      (asV 0) c hc
      (a := 0) (b := 1) (by norm_num)
      hci hcm
  refine ⟨dQ 1, ?_, fun s => ?_⟩
  · obtain ⟨K, hK, hfix⟩ := hcompact
    exact ⟨K, hK, hfix 1⟩
  · have h := aR1 1 (show (1 : Real) ∈ Icc 0 1 by norm_num) (asV s)
    simpa [zGP, γ, B] using h
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def cUv {v : E3} (hv : ‖v‖ = 1)
    (x : Hemisphere.Plane v) : S2 :=
  ⟨-(stereoInvFun hv ((-2 : Real) • x) : E3), by
    rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_of_mem_sphere]⟩
private theorem qt1 {v : E3} (hv : ‖v‖ = 1)
    (x : Hemisphere.Plane v) :
    (cUv hv x : E3) =
      (1 + ‖x‖ ^ 2)⁻¹ • ((2 : Real) • (x : E3) + (1 - ‖x‖ ^ 2) • v) := by
  change -((‖((-2 : Real) • x : Hemisphere.Plane v)‖ ^ 2 + 4)⁻¹ •
    ((4 : Real) • (((-2 : Real) • x : Hemisphere.Plane v) : E3) +
      (‖((-2 : Real) • x : Hemisphere.Plane v)‖ ^ 2 - 4) • v)) = _
  norm_num only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : Real) < 2),
    Submodule.coe_smul]
  have h : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h4 : (2 * ‖x‖) ^ 2 + 4 ≠ 0 := by positivity
  rw [show ((2 * ‖x‖) ^ 2 + 4)⁻¹ = (1 / 4 : Real) * (1 + ‖x‖ ^ 2)⁻¹ by
    field_simp; ring]
  module
private theorem j7a {v : E3} (hv : ‖v‖ = 1)
    (x : Hemisphere.Plane v) :
    inner Real v (cUv hv x : E3) =
      (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := by
  have hx := Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property
  simp [qt1, inner_smul_right, inner_add_right, hx, hv,
    div_eq_mul_inv, mul_comm]
theorem zIT {v : E3} (hv : ‖v‖ = 1) :
    cUv hv '' closedBall (0 : Hemisphere.Plane v) 1 =
      {p : S2 | 0 ≤ inner Real v (p : E3)} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ofPred_eq, j7a]
    apply div_nonneg _ (by positivity)
    have hnx := mem_closedBall_zero_iff.mp hx
    nlinarith [norm_nonneg x]
  · intro hp
    let p' : S2 := ⟨-(p : E3), by simp⟩
    have hp' : p' ∈ {p : S2 | inner Real v (p : E3) ≤ 0} := by
      change inner Real v (-(p : E3)) ≤ 0
      simpa using hp
    rw [← Hemisphere.qs3 hv
      (by norm_num : (-1 : Real) < 0) (by norm_num : (0 : Real) < 1)] at hp'
    obtain ⟨y, hy, hyp⟩ := hp'
    have hy2 : ‖y‖ ≤ 2 := by
      norm_num [mem_closedBall_zero_iff, Hemisphere.gOo] at hy
      have yT : Real.sqrt 4 = 2 := by
        rw [show (4 : Real) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simpa only [yT, Submodule.coe_norm] using hy
    refine ⟨(- (1 / 2) : Real) • y, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul]
      norm_num only [Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : Real) < 1 / 2)]
      linarith
    · apply Subtype.ext
      change -(stereoInvFun hv ((-2 : Real) • ((-(1 / 2) : Real) • y)) : E3) = _
      rw [smul_smul, show (-2 : Real) * (-(1 / 2)) = 1 by norm_num, one_smul, hyp]
      exact neg_neg (p : E3)
private theorem mty {v : E3} (hv : ‖v‖ = 1) :
    Qk Real ∞ (fun x : Hemisphere.Plane v => (cUv hv x : E3)) := by
  have hs : Qk Real ∞ (fun x : Hemisphere.Plane v => ((-2 : Real) • x : E3)) :=
    (Hemisphere.Plane v).subtypeL.contDiff.const_smul (-2 : Real)
  exact ((contDiff_stereoInvFunAux (v := v)).comp hs).neg
private theorem zIU {v : E3} (hv : ‖v‖ = 1) :
    Function.Injective (fun x : Hemisphere.Plane v => (cUv hv x : E3)) := by
  intro x y h
  have h' := congrArg (stereoToFun v) (neg_injective h)
  simp only [stereo_right_inv] at h'
  exact smul_right_injective (Hemisphere.Plane v) (by norm_num : (-2 : Real) ≠ 0) h'
private theorem zIV {v : E3} (hv : ‖v‖ = 1)
    (x : Hemisphere.Plane v) :
    Function.Injective (fderiv Real
      (fun y : Hemisphere.Plane v => (cUv hv y : E3)) x) := by
  let p : Hemisphere.Plane v → E3 := fun y => cUv hv y
  let k : E3 → Hemisphere.Plane v := fun y => (-2 : Real)⁻¹ • stereoToFun v (-y)
  have hkp : k ∘ p = id := by
    funext y
    change (-2 : Real)⁻¹ • stereoToFun v
      (-(-(stereoInvFun hv ((-2 : Real) • y) : E3))) = y
    rw [neg_neg, stereo_right_inv, inv_smul_smul₀ (by norm_num : (-2 : Real) ≠ 0)]
  have hreg : innerSL Real v (-p x) ≠ 1 := by
    change inner Real v (-(-(stereoInvFun hv ((-2 : Real) • x) : E3))) ≠ 1
    rw [neg_neg]
    rw [Hemisphere.qs1]
    intro h
    have hd : 0 < ‖((-2 : Real) • x : Hemisphere.Plane v)‖ ^ 2 + 4 := by positivity
    have := (div_eq_iff (ne_of_gt hd)).mp h
    linarith
  have hk : DifferentiableAt Real k (p x) := by
    have hst : ContDiffAt Real ∞ (stereoToFun v) (-p x) :=
      contDiffOn_stereoToFun.contDiffAt
        ((isOpen_ne.preimage (innerSL Real v).continuous).mem_nhds hreg)
    exact ((hst.comp _ contDiffAt_id.neg).const_smul ((-2 : Real)⁻¹)).differentiableAt
      (by simp)
  have hp := (mty hv).differentiable (by simp) x
  have hd := fderiv_comp x hk hp
  rw [hkp, fderiv_id] at hd
  intro a b hab
  have h := congrArg (fderiv Real k (p x)) hab
  have ha := congrArg (fun L : Hemisphere.Plane v →L[Real] Hemisphere.Plane v => L a) hd
  have hb := congrArg (fun L : Hemisphere.Plane v →L[Real] Hemisphere.Plane v => L b) hd
  exact ha.trans (h.trans hb.symm)
private theorem zIW {v : E3} (hv : ‖v‖ = 1)
    (q : Hemisphere.Plane v) (hq : ‖q‖ = 1)
    {ρ : Real} (hρ : 3 / 4 ≤ ρ) (hρ1 : ρ ≤ 4 / 3) :
    aKu v (cUv hv (ρ • q)) •
        (cUv hv (ρ • q) : E3) =
      (q : E3) + ((1 - ρ ^ 2) / (2 * ρ)) • v := by
  have hρ0 : 0 < ρ := by linarith
  have hn : ‖ρ • q‖ = ρ := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0, hq]
  have hd : 0 < 1 + ρ ^ 2 := by positivity
  have hh0 : -(1 / 2) ≤ (1 - ρ ^ 2) / (1 + ρ ^ 2) := by
    rw [le_div_iff₀ hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hρ1)
      (show 0 ≤ 4 / 3 + ρ by linarith)]
  have hh1 : (1 - ρ ^ 2) / (1 + ρ ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ hd]
    nlinarith [sq_nonneg (ρ - 3 / 4)]
  have hh : |inner Real v (cUv hv (ρ • q) : E3)| ≤ 1 / 2 := by
    rw [j7a, hn]
    exact abs_le.mpr ⟨hh0, hh1⟩
  have hs : 1 - ((1 - ρ ^ 2) / (1 + ρ ^ 2)) ^ 2 =
      (2 * ρ / (1 + ρ ^ 2)) ^ 2 := by
    field_simp
    ring
  have yT : Real.sqrt (1 - ((1 - ρ ^ 2) / (1 + ρ ^ 2)) ^ 2) =
      2 * ρ / (1 + ρ ^ 2) := by
    rw [hs, Real.sqrt_sq (by positivity)]
  rw [gOu v _ hh, j7a,
    qt1, hn, yT, Submodule.coe_smul]
  have ha : (2 * ρ / (1 + ρ ^ 2))⁻¹ * (1 + ρ ^ 2)⁻¹ = (2 * ρ)⁻¹ := by
    field_simp
  rw [smul_smul, ha, smul_add, smul_smul, smul_smul]
  have zIX : (2 * ρ)⁻¹ * 2 * ρ = 1 := by field_simp
  rw [smul_smul, zIX, one_smul]
  congr 1
  congr 1
  rw [div_eq_mul_inv, mul_comm]
theorem zIY (v : E3) (hv : ‖v‖ = 1) :
    ∃ g : Hemisphere.Plane v → E3,
      Qk Real ∞ g ∧ Function.Injective g ∧
      (∀ x, Function.Injective (fderiv Real g x)) ∧
      (∀ x, ‖x‖ = 1 → g x = (x : E3)) ∧
      (∀ x, ‖x‖ < 1 → 0 < inner Real v (g x)) ∧
      (∀ q : Hemisphere.Plane v, ‖q‖ = 1 → ∀ ρ : Real,
        3 / 4 ≤ ρ → ρ ≤ 4 / 3 →
        g (ρ • q) = (q : E3) + ((1 - ρ ^ 2) / (2 * ρ)) • v) ∧
      (∀ x, ‖(Hemisphere.Plane v).orthogonalProjectionOnto (g x)‖ ≤ 1 ∧
        |inner Real v (g x)| ≤ 2) ∧
      g '' closedBall (0 : Hemisphere.Plane v) 1 =
        (fun p : S2 => aKu v p • (p : E3)) ''
          {p : S2 | 0 ≤ inner Real v (p : E3)} := by
  obtain ⟨F, _, hF, zIZ, bph⟩ := qt2 v hv
  let p : Hemisphere.Plane v → E3 := fun x => cUv hv x
  let g : Hemisphere.Plane v → E3 := F ∘ p
  have hgd : Qk Real ∞ g :=
    F.contMDiff.contDiff.comp (mty hv)
  have hgc (q : Hemisphere.Plane v) (hq : ‖q‖ = 1)
      (ρ : Real) (hρ : 3 / 4 ≤ ρ) (hρ1 : ρ ≤ 4 / 3) :
      g (ρ • q) = (q : E3) + ((1 - ρ ^ 2) / (2 * ρ)) • v := by
    change F (cUv hv (ρ • q)) = _
    rw [hF]
    exact zIW hv q hq hρ hρ1
  refine ⟨g, hgd, F.injective.comp (zIU hv), ?_, ?_, ?_, hgc,
    (fun x => ⟨zIZ (cUv hv x), bph (cUv hv x)⟩), ?_⟩
  · intro x
    have hFd : Function.Injective (fderiv Real F (p x)) := by
      have h := (F.mfderivToContinuousLinearEquiv (by simp) (p x)).injective
      change Function.Injective (mfderiv (𝓡 3) (𝓡 3) F (p x)) at h
      simpa only [mfderiv_eq_fderiv, TangentSpace] using h
    rw [show g = F ∘ p from rfl, fderiv_comp x
      (F.contMDiff.contDiff.differentiable (by simp) (p x))
      ((mty hv).differentiable (by simp) x)]
    exact hFd.comp (zIV hv x)
  · intro x hx
    simpa using hgc x hx 1 (by norm_num) (by norm_num)
  · intro x hx
    change 0 < inner Real v (F (cUv hv x))
    rw [hF, inner_smul_right, j7a]
    apply mul_pos (ciu v _)
    apply div_pos _ (by positivity)
    nlinarith [norm_nonneg x]
  · have heq : g = (fun p : S2 => aKu v p • (p : E3)) ∘
        cUv hv := funext fun x => hF (cUv hv x)
    rw [heq, Set.image_comp, zIT]
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Reverse
variable {E : Type*} [Qb E] [Qc Real E]
  [FiniteDimensional Real E]
theorem qwZ
    {K O : Set (E × Real)} (hK : Qe K) (hO : IsOpen O)
    (d k : Real) (hk : 0 < k)
    (htrace : ∀ p ∈ K, ∀ t ∈ Icc (0 : Real) 1,
      (p.1, (1 - t) * p.2 + t * (d + k * p.2)) ∈ O) :
    ∃ J : Set (E × Real), Qe J ∧ J ⊆ O ∧
      ∃ F : Diffeomorph 𝓘(Real, E × Real) 𝓘(Real, E × Real)
          (E × Real) (E × Real) ∞,
        (∀ p ∉ J, F p = p) ∧
        (∀ p, (F p).1 = p.1) ∧
        (∀ p ∈ K, F p = (p.1, d + k * p.2)) ∧
        ∀ x : E, StrictMono (fun z : Real => (F (x, z)).2) := by
  let H : Real × (E × Real) -> E × Real :=
    fun z => (z.2.1, (1 - z.1) * z.2.2 + z.1 * (d + k * z.2.2))
  have hH : ContDiff Real ∞ H := by fun_prop
  have hcoef (t : Real) (ht : t ∈ Icc (0 : Real) 1) : 0 < 1 - t + t * k := by
    by_cases ht0 : t = 0
    · simp [ht0]
    · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have := mul_pos htp hk
      linarith [ht.2]
  have hinj (t : Real) (ht : t ∈ Icc (0 : Real) 1) : Injective (fun p => H (t, p)) := by
    intro p q hpq
    have hf := congrArg Prod.fst hpq
    change p.1 = q.1 at hf
    have hs := congrArg Prod.snd hpq
    change (1 - t) * p.2 + t * (d + k * p.2) = (1 - t) * q.2 + t * (d + k * q.2) at hs
    apply Prod.ext hf
    apply (mul_left_cancel₀ (hcoef t ht).ne')
    nlinarith [hs]
  have hder (t : Real) (ht : t ∈ Icc (0 : Real) 1) (p : E × Real) :
      Bijective (fderiv Real (fun q => H (t, q)) p) := by
    let L : E × Real →L[Real] E × Real :=
      (ContinuousLinearMap.fst Real E Real).prod
        ((1 - t + t * k) • ContinuousLinearMap.snd Real E Real)
    have heq : (fun q => H (t, q)) = fun q => L q + (0, t * d) := by
      funext q
      ext
      · change q.1 = q.1 + 0
        exact (add_zero _).symm
      · change (1 - t) * q.2 + t * (d + k * q.2) = (1 - t + t * k) * q.2 + t * d
        ring
    rw [heq, (L.hasFDerivAt.add_const (0, t * d)).fderiv]
    have hLi : Injective L := by
      intro p q hpq
      have hf := congrArg Prod.fst hpq
      change p.1 = q.1 at hf
      have hs := congrArg Prod.snd hpq
      apply Prod.ext hf
      exact mul_left_cancel₀ (hcoef t ht).ne' hs
    exact ⟨hLi, LinearMap.injective_iff_surjective.mp hLi⟩
  obtain ⟨e, he, heq, _, hei⟩ := f3B
    (a := 0) (b := 1) hK H hH (fun t ht => (hinj t ht).injOn)
    (fun t ht p _ => hder t ht p)
  obtain ⟨W, hW, hWc, cIi⟩ := gOq
    hK H hH e he hei (fun t ht p hp => heq (he ⟨ht, hp⟩))
  let T : Set (E × Real) := H '' (Icc (0 : Real) 1 ×ˢ K)
  have hT : Qe T := (isCompact_Icc.prod hK).image hH.continuous
  have hTO : T ⊆ O := by
    rintro _ ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩
    exact htrace p hp t ht
  obtain ⟨J, hJ, hTJ, hJO⟩ := exists_compact_between hT hO hTO
  obtain ⟨oF, alb, c7N, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(Real, E × Real)
      hT.isClosed hTJ (n := ⊤)
  let Z : Real × (E × Real) -> E × Real := fun p => (0, oF p.2 * (W p).2)
  have hZ : Qk Real ∞ Z :=
    contDiff_const.prodMk ((oF.contMDiff.contDiff.comp contDiff_snd).mul hW.snd)
  have hZc : HasCompactSupport Z := by
    apply hWc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro p hp
    by_contra hn
    exact hp (by simp only [Z, image_eq_zero_of_notMem_tsupport hn, Prod.snd_zero, mul_zero, Prod.mk_zero_zero])
  have hzero (t : Real) (p : E × Real) (hp : p ∉ J) : Z (t, p) = 0 := by
    simp only [Z, c7N p hp, zero_mul, Prod.mk_zero_zero]
  have abf (t : Real) (p : E × Real) : HasDerivAt (fun r => H (r, p))
      (0, d + k * p.2 - p.2) t := by
    have hd := (hasDerivAt_const t p.1).prodMk
      ((((hasDerivAt_const t (1 : Real)).sub (hasDerivAt_id t)).mul_const p.2).add
        ((hasDerivAt_id t).mul_const (d + k * p.2)))
    convert! hd using 1
    simp
    ring
  have htime (t : Real) (p : E × Real) : fderiv Real H (t, p) (1, 0) =
      (0, d + k * p.2 - p.2) := by
    have hd := (hH.differentiable (by simp) (t, p)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
    exact hd.unique (abf t p)
  have mwU (t : Real) (ht : t ∈ Icc (0 : Real) 1) (p : E × Real) (hp : p ∈ K) :
      Z (t, H (t, p)) = (0, d + k * p.2 - p.2) := by
    have hm : H (t, p) ∈ T := ⟨(t, p), ⟨ht, hp⟩, rfl⟩
    simp only [Z, alb.self_of_nhdsSet _ hm, one_mul, cIi t ht p hp, htime]
  obtain ⟨dQ, hi, hs, ho, hfix⟩ :=
    dr6 Z hZ hJ hzero
  have fO (s t : Real) (p : E × Real) : (dQ s t p).1 = p.1 := by
    have hd (r : Real) : HasDerivAt (fun r => (dQ s r p).1) 0 r :=
      (ContinuousLinearMap.fst Real E Real).hasFDerivAt.comp_hasDerivAt r (ho s p r)
    have he := is_const_of_deriv_eq_zero
      (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t s
    simpa only [hi] using he
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hZc hZ (by simp)
  have zO (s : Real) : LipschitzWith L (fun p => Z (s, p)) := by
    convert! hL.comp (LipschitzWith.prodMk_left s) using 1
    simp
  refine ⟨J, hJ, hJO, dQ 0 1, hfix 0 1, fO 0 1, ?_,
    fqV (dQ 0 1).toHomeomorph (fO 0 1) hJ (hfix 0 1)⟩
  intro p hp
  have he := ODE_solution_unique zO
    (f := fun t => dQ 0 t p) (g := fun t => H (t, p))
    ((hs 0).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t _ => (ho 0 p t).hasDerivWithinAt)
    (hH.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t ht => by
      rw [mwU t ⟨ht.1, ht.2.le⟩ p hp]
      exact (abf t p).hasDerivWithinAt)
    (by simp only [hi, H, sub_zero, one_mul, zero_mul, add_zero, Prod.eta])
  simpa only [H, sub_self, zero_mul, one_mul, zero_add]
    using he (show (1 : Real) ∈ Icc 0 1 by simp)
end Poincare.Manifold.kG.Reverse
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
theorem mo1
    (e : ℂ ≃ₗᵢ[ℝ] E) (o : Orientation ℝ E (Fin 2)) {T a b : ℝ}
    (hT : 0 < T) (hab : a ≤ b) (γ : ℝ → ℝ → E)
    (hγ : Qk ℝ ∞ (fun x : ℝ × ℝ => γ x.1 x.2))
    (hper : ∀ t, Periodic (γ t) T)
    (hinj : ∀ t ∈ Icc a b, InjOn (γ t) (Ico 0 T))
    (l7 : ∀ t ∈ Icc a b, ∀ s, deriv (γ t) s ≠ 0) :
    ∃ dQ : ℝ → E ≃ₘ[ℝ] E,
      (∀ x, dQ a x = x) ∧ Qk ℝ ∞ (fun x : ℝ × E => dQ x.1 x.2) ∧
      (∃ K : Set E, Qe K ∧ ∀ t x, x ∉ K → dQ t x = x) ∧
      ∀ t ∈ Icc a b, dQ t '' range (γ a) = range (γ t) := by
  let c : ℝ → sphere (0 : E) 1 → E := fun t => dV9 T e (γ t)
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞
      (fun x : ℝ × sphere (0 : E) 1 => c x.1 x.2) :=
    j5m hT e _ hγ hper
  have hci (t : ℝ) (ht : t ∈ Icc a b) : Injective (c t) :=
    qoQ hT e (hper t) (hinj t ht)
  have hcm (t : ℝ) (ht : t ∈ Icc a b) (q : sphere (0 : E) 1) :
      Injective (mfderiv (𝓡 1) 𝓘(ℝ, E) (c t) q) := by
    have hsmooth : Qk ℝ ∞ (γ t) :=
      hγ.comp (f := fun s : ℝ => (t, s)) (contDiff_const.prodMk contDiff_id)
    exact qoR hT e (hper t) hsmooth (l7 t ht) q
  obtain ⟨dQ, aaV, zwH, hK, aR1⟩ :=
    qoS o (aSl e 0)
      c hc hab hci hcm
  refine ⟨dQ, aaV, zwH, hK, ?_⟩
  intro t ht
  have hrange (s : ℝ) : range (c s) = range (γ s) :=
    zwI hT e (hper s)
  rw [← hrange a, ← hrange t, ← range_comp]
  congr 1
  funext q
  exact aR1 t ht q
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Geometry
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
private theorem m2a (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {O : Set E} (hO : IsOpen O) (hne : O.Nonempty)
    (hOK : O ⊆ K.space) :
    ∃ t : K.b3E O, (O ∩ interior (convexHull ℝ (t.val : Set E))).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  have hxK : x ∈ interior K.space :=
    interior_mono hOK (by simpa only [hO.interior_eq] using hx)
  obtain ⟨t, ht, htc, hxt⟩ := K.dZM hK hxK
  obtain ⟨y, hy, hyO⟩ :=
    (convex_convexHull ℝ (t : Set E)).cwx
      hO ⟨x, hxt, hx⟩
  let b := (K.indep ht).bY5 htc
  have aB5 : y ∈ interior (convexHull ℝ (t : Set E)) := by
    have h : y ∈ interior (convexHull ℝ (range b)) :=
      b.eBW (by simpa [b] using hy)
    simpa [b] using h
  exact ⟨⟨t, ht, htc, x, hxt, hx⟩, y, hyO, aB5⟩
theorem abun
    (h k : Qa E E) (K L M : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hL : L.faces.Finite) (hM : M.faces.Finite)
    (hf : K.n9 h) (hg : L.n9 k)
    (hcomp : M.n9 (h.trans k))
    {U V : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hUK : U ⊆ K.space) (hUM : U ⊆ M.space) (hUs : U ⊆ h.source)
    (hUV : MapsTo h U V) (hVL : V ⊆ L.space) (hVs : V ⊆ k.source) :
    ∃ (t : K.b3E U) (u : L.b3E V) (v : M.b3E U)
      (A B C : E →ᴬ[ℝ] E) (W : Set E),
      EqOn h A (convexHull ℝ (t.val : Set E)) ∧
      EqOn k B (convexHull ℝ (u.val : Set E)) ∧
      EqOn (h.trans k) C (convexHull ℝ (v.val : Set E)) ∧
      IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ W ⊆ (h.trans k).source ∧
      W ⊆ interior (convexHull ℝ (t.val : Set E)) ∧
      MapsTo h W (interior (convexHull ℝ (u.val : Set E))) ∧
      W ⊆ interior (convexHull ℝ (v.val : Set E)) ∧ C = B.comp A := by
  obtain ⟨t, ht⟩ := m2a K hK hU hne hUK
  let W₁ := U ∩ interior (convexHull ℝ (t.val : Set E))
  have hW₁ : IsOpen W₁ := hU.inter isOpen_interior
  have hMY : W₁ ⊆ h.source := fun _ hy => hUs hy.1
  have himage : IsOpen (h '' W₁) := h.isOpen_image_of_subset_source hW₁ hMY
  have cqG : h '' W₁ ⊆ L.space := by
    rintro _ ⟨y, hy, rfl⟩
    exact hVL (hUV hy.1)
  obtain ⟨u, hu⟩ := m2a L hL himage (ht.image h) cqG
  let W₂ := W₁ ∩ (h.source ∩ h ⁻¹' interior (convexHull ℝ (u.val : Set E)))
  have hW₂ : IsOpen W₂ := hW₁.inter (h.isOpen_inter_preimage isOpen_interior)
  have abyY : W₂.Nonempty := by
    obtain ⟨_, ⟨y, hy, rfl⟩, huy⟩ := hu
    exact ⟨y, hy, hMY hy, huy⟩
  have hW₂M : W₂ ⊆ M.space := fun _ hy => hUM hy.1.1
  obtain ⟨v, hv⟩ := m2a M hM hW₂ abyY hW₂M
  let W := W₂ ∩ interior (convexHull ℝ (v.val : Set E))
  have hW : IsOpen W := hW₂.inter isOpen_interior
  have huV : (convexHull ℝ (u.val : Set E) ∩ V).Nonempty := by
    obtain ⟨z, hzu, y, hy, hyz⟩ := u.property.2.2
    exact ⟨z, hzu, hyz ▸ hUV hy.1⟩
  have hvU : (convexHull ℝ (v.val : Set E) ∩ U).Nonempty := by
    obtain ⟨y, hyv, hy⟩ := v.property.2.2
    exact ⟨y, hyv, hy.1.1⟩
  let u' : L.b3E V := ⟨u.val, u.property.1, u.property.2.1, huV⟩
  let v' : M.b3E U := ⟨v.val, v.property.1, v.property.2.1, hvU⟩
  obtain ⟨A, hA⟩ := hf t.val t.property.1
  obtain ⟨B, hB⟩ := hg u.val u.property.1
  obtain ⟨C, hC⟩ := hcomp v.val v.property.1
  have m0N : C = B.comp A := by
    apply ContinuousAffineMap.toAffineMap_injective
    apply AffineMap.ext_on (hW.affineSpan_eq_top hv)
    intro y hy
    change C y = B (A y)
    calc
      C y = k (h y) := (hC (interior_subset hy.2)).symm
      _ = B (h y) := hB (interior_subset hy.1.2.2)
      _ = B (A y) := congrArg B (hA (interior_subset hy.1.1.2))
  refine ⟨t, u', v', A, B, C, W, hA, hB, hC, hW, hv, ?_, ?_, ?_, ?_, ?_, m0N⟩
  · exact fun _ hy => hy.1.1.1
  · exact fun _ hy => ⟨hUs hy.1.1.1, hVs (hUV hy.1.1.1)⟩
  · exact fun _ hy => hy.1.1.2
  · exact fun _ hy => hy.1.2.2
  · exact fun _ hy => hy.2
end Geometry
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abyl
    {X ι : Type*} [Qd X]
    {e : ι → Qa X V3} {L : Set X}
    (hL : j3 e L) {f : ℝ → X}
    (hf : e5 e f (Icc (0 : ℝ) 1))
    (hi : InjOn f (Icc (0 : ℝ) 1)) (cW : f 0 ∈ frontier L)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∉ L) :
    ∃ (G : Qa X V3) (A : V3 →L[ℝ] ℝ) (v : V3),
      f 0 ∈ G.source ∧ G (f 0) = 0 ∧ A v = 1 ∧
      (∀ i, (e i).symm.trans G ∈ jz V3) ∧
      (∀ y ∈ G.source, y ∈ L ↔ 0 ≤ A (G y)) ∧
      (∀ y ∈ G.source, y ∈ frontier L ↔ A (G y) = 0) ∧
      ∃ m : ℝ, m < 0 ∧ ∃ δ ∈ Ioo (0 : ℝ) 1,
        MapsTo f (Icc 0 δ) G.source ∧
        ∀ t ∈ Icc 0 δ, G (f t) = (t * m) • v := by
  obtain ⟨ell, v, B, hv, hxB, hzero, lV, kF⟩ := hL.halfspace _ cW
  obtain ⟨C, hCs, bWl, gWE, fKo⟩ :=
    kmC e B lV (f 0) ell hzero
  have hxC : f 0 ∈ C.source := hCs.symm.subset hxB
  obtain ⟨d, _, δ, hδ, hfC, oA⟩ :=
    hf.iOO hi C gWE hxC bWl
  let A : V3 →L[ℝ] ℝ := ell.contLinear
  have czs (y : X) : A (C y) = ell (B y) := fKo y
  have rfm (y : X) (hy : y ∈ C.source) : y ∈ L ↔ 0 ≤ A (C y) := by
    rw [czs]
    exact kF y (hCs.subset hy)
  have hd : A d < 0 := by
    have hneg : A (C (f δ)) < 0 :=
      lt_of_not_ge (fun h => kZ δ hδ ((rfm _ (hfC ⟨hδ.1.le, le_rfl⟩)).mpr h))
    rw [oA δ ⟨hδ.1.le, le_rfl⟩, map_smul, smul_eq_mul] at hneg
    nlinarith [hδ.1]
  obtain ⟨Q, akn, a4m, hQzero, abym⟩ :=
    A.abuG v d hv hd
  let G := C.trans Q.toOpenPartialHomeomorph
  have hGs : G.source = C.source := by
    change C.source ∩ C ⁻¹' (univ : Set V3) = C.source
    rw [preimage_univ, inter_univ]
  have bgb (y : X) : A (G y) = A (C y) := a4m (C y)
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    norm_num at hval
  refine ⟨G, A, v, hGs.symm.subset hxC, ?_, hv, ?_, ?_, ?_,
    A d, hd, δ, hδ, fun _ ht => hGs.symm.subset (hfC ht), ?_⟩
  · change Q (C (f 0)) = 0
    rw [bWl, hQzero 0 (map_zero A)]
  · intro i
    simpa only [G, ← OpenPartialHomeomorph.trans_assoc] using
      (jz V3).trans (gWE i) akn
  · intro y hy
    rw [bgb]
    exact rfm y (hGs.subset hy)
  · intro y hy
    rw [bgb, czs]
    exact ((B.aN7 ell hell kF).apply_mem_iff
      (hCs.subset (hGs.subset hy))).symm
  · intro t ht
    change Q (C (f t)) = (t * A d) • v
    rw [oA t ht]
    exact abym t ht.1
end PoincareMT.aY
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem abyq
    {E F X ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd X] [T2Space X]
    [Qh X]
    (e : ι → Qa X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hconn : IsConnected K.space) {f : E → X}
    (hf : e5 e f K.space)
    {a b : E} (ha : a ∈ K.space) (hb : b ∈ K.space) (hab : f a ≠ f b) :
    ∃ q : ℝ → X, e5 e q (Icc (0 : ℝ) 1) ∧
      InjOn q (Icc (0 : ℝ) 1) ∧ q 0 = f a ∧ q 1 = f b ∧
      q '' Icc (0 : ℝ) 1 ⊆ f '' K.space := by
  classical
  have hA : Qe (f '' K.space) :=
    (K.adC hK).image_of_continuousOn hf.continuousOn
  obtain ⟨s, Fmap, C, N, H, _, hAC, _, _, hFc, akw, hH, abp⟩ :=
    dgH e lV hcover hA isOpen_univ
      (subset_univ _)
  have hfC : MapsTo f K.space C := fun _ hx =>
    interior_subset (hAC (mem_image_of_mem f hx))
  have hFi : InjOn Fmap C := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((hH ⟨x, hx⟩).trans (hxy.trans (hH ⟨y, hy⟩).symm))))
  have hFf := hf.aQN K hK akw
  obtain ⟨J, hJ, hJs⟩ := hFf.a9z
  have iXx : IsConnected J.space := by
    rw [hJs]
    exact hconn.image _ (hFc.comp_continuousOn hf.continuousOn)
  have haJ : Fmap (f a) ∈ J.space := hJs.symm.subset ⟨a, ha, rfl⟩
  have hbJ : Fmap (f b) ∈ J.space := hJs.symm.subset ⟨b, hb, rfl⟩
  have habF : Fmap (f a) ≠ Fmap (f b) :=
    fun h => hab (hFi (hfC ha) (hfC hb) h)
  obtain ⟨T, P, _, hTJ, ⟨g, hg, hPg⟩, hP0, hP1⟩ :=
    J.abyz hJ iXx haJ hbJ habF
  have hgT : MapsTo g (Icc (0 : ℝ) 1) T := by
    intro x hx
    rw [← hPg ⟨x, hx⟩]
    exact (P ⟨x, hx⟩).property
  have hJN : J.space ⊆ N.space := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hJs.subset hz
    rw [Function.comp_apply, ← hH ⟨f x, hfC hx⟩]
    exact (H ⟨f x, hfC hx⟩).property
  have hgN : MapsTo g (Icc (0 : ℝ) 1) N.space :=
    fun _ hx => hJN (hTJ (hgT hx))
  let q : ℝ → X := fun x => if hx : x ∈ Icc (0 : ℝ) 1 then
    (H.symm ⟨g x, hgN hx⟩ : X) else f a
  have hq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      q x = (H.symm ⟨g x, hgN hx⟩ : X) := by
    dsimp only [q]
    rw [dif_pos hx]
  have hgc : Qf (fun x : Icc (0 : ℝ) 1 =>
      (⟨g x, hgN x.property⟩ : N.space)) :=
    hg.continuousOn.domRestrict.subtype_mk _
  have hqc : Qj q (Icc (0 : ℝ) 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp (H.symm.continuous.comp hgc)).congr
      (fun x => (hq x x.property).symm)
  have hqC : MapsTo q (Icc (0 : ℝ) 1) C := by
    intro x hx
    rw [hq x hx]
    exact (H.symm ⟨g x, hgN hx⟩).property
  have hFq : EqOn (Fmap ∘ q) g (Icc (0 : ℝ) 1) := by
    intro x hx
    change Fmap (q x) = g x
    rw [hq x hx]
    exact (hH (H.symm ⟨g x, hgN hx⟩)).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply ⟨g x, hgN hx⟩))
  have akv : e5 e q (Icc (0 : ℝ) 1) := by
    obtain ⟨L, hL, hLs, hgL⟩ := hg
    rw [← hLs] at hqc hqC hFq ⊢
    exact fuR e Fmap C abp L hL
      hqc hqC (hgL.afb hL) hFq
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨q, akv, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have m1Y : P ⟨x, hx⟩ = P ⟨y, hy⟩ := by
      apply Subtype.ext
      rw [hPg, hPg, ← hFq hx, ← hFq hy]
      exact congrArg Fmap hxy
    exact congrArg Subtype.val (P.injective m1Y)
  · apply hFi (hqC hzero) (hfC ha)
    exact (hFq hzero).trans ((hPg ⟨0, hzero⟩).symm.trans hP0)
  · apply hFi (hqC hone) (hfC hb)
    exact (hFq hone).trans ((hPg ⟨1, hone⟩).symm.trans hP1)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hJs.subset (hTJ (hgT hx))
    refine ⟨y, hy, hFi (hfC hy) (hqC hx) ?_⟩
    exact hyx.trans (hFq hx).symm
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem abyI
    {E X ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X] [T2Space X]
    (e : ι → Qa X E)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    {f : ℝ → X} (hf : e5 e f (Icc (0 : ℝ) 1))
    (hi : InjOn f (Icc (0 : ℝ) 1)) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {W : Set X} (hW : IsOpen W) (hxW : f a ∈ W) :
    ∃ (G : Qa X E) (w : E), w ≠ 0 ∧
      f a ∈ G.source ∧ G.source ⊆ W ∧ G (f a) = 0 ∧
      (∀ i, (e i).symm.trans G ∈ jz E) ∧
      ∀ y ∈ G.source, y ∈ f '' Icc (0 : ℝ) 1 ↔ ∃ r : ℝ, G y = r • w := by
  obtain ⟨i, hix⟩ := hcover (f a)
  obtain ⟨B, hBs, hzero, dtD, _⟩ :=
    kmC e (e i) (fun j => lV j i)
      (f a) (0 : E →ᴬ[ℝ] ℝ) (by rfl)
  have hxB : f a ∈ B.source := hBs.symm.subset hix
  obtain ⟨u, v, hu, hv, hne, δm, hδm, δp, hδp, egI, egJ, egK, egL⟩ :=
    hf.qSS hi ha B dtD hxB hzero
  let fm : ℝ → X := fun t => f (a - a * t)
  let fp : ℝ → X := fun t => f (a + (1 - a) * t)
  have ham : MapsTo (fun t : ℝ => a - a * t) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2, ha.1, ha.2]
  have hap : MapsTo (fun t : ℝ => a + (1 - a) * t) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2, ha.1, ha.2]
  have hcm : Qj fm (Icc (0 : ℝ) 1) :=
    hf.continuousOn.comp
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn ham
  have hcp : Qj fp (Icc (0 : ℝ) 1) :=
    hf.continuousOn.comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hap
  have him : InjOn fm (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have heq := hi (ham hs) (ham ht) hst
    exact (mul_left_cancel₀ ha.1.ne') (by linarith)
  have hip : InjOn fp (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have heq := hi (hap hs) (hap ht) hst
    exact (mul_left_cancel₀ (sub_pos.mpr ha.2).ne') (by linarith)
  have hm0 : fm 0 = f a := by simp [fm]
  have hp0 : fp 0 = f a := by simp [fp]
  obtain ⟨Um, hUm, hxm, iOL, iOM⟩ := B.f7a hcm him
    (by simpa only [hm0] using hxB) (by simpa only [hm0] using hzero)
    hδm.1 hδm.2.le hu egI egK hW (by simpa only [hm0] using hxW)
  obtain ⟨Up, hUp, hxp, _, iON⟩ := B.f7a hcp hip
    (by simpa only [hp0] using hxB) (by simpa only [hp0] using hzero)
    hδp.1 hδp.2.le hv egJ egL hW (by simpa only [hp0] using hxW)
  have hsplit : f '' Icc (0 : ℝ) 1 = fm '' Icc 0 1 ∪ fp '' Icc 0 1 := by
    ext y
    constructor
    · rintro ⟨t, ht, hft⟩
      by_cases hta : t ≤ a
      · have hs : (a - t) / a ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hta) ha.1.le,
            (div_le_iff₀ ha.1).mpr (by nlinarith [ht.1])⟩
        refine Or.inl ⟨(a - t) / a, hs, ?_⟩
        change f (a - a * ((a - t) / a)) = y
        rw [mul_div_cancel₀ _ ha.1.ne', sub_sub_cancel]
        exact hft
      · have hpos : 0 < 1 - a := sub_pos.mpr ha.2
        have hs : (t - a) / (1 - a) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) hpos.le,
            (div_le_iff₀ hpos).mpr (by nlinarith [ht.2])⟩
        refine Or.inr ⟨(t - a) / (1 - a), hs, ?_⟩
        change f (a + (1 - a) * ((t - a) / (1 - a))) = y
        rw [mul_div_cancel₀ _ hpos.ne', show a + (t - a) = t by ring]
        exact hft
    · rintro (⟨t, ht, hft⟩ | ⟨t, ht, hft⟩)
      · exact ⟨a - a * t, ham ht, hft⟩
      · exact ⟨a + (1 - a) * t, hap ht, hft⟩
  obtain ⟨ell, w, dtG, _, hw, H, apQ, a92, _, hHm, hHp⟩ :=
    ContinuousLinearMap.q8R hu hv hne
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, map_zero] at hw
    exact zero_ne_one hw
  let U := Um ∩ Up
  have hU : IsOpen U := hUm.inter hUp
  have hxU : f a ∈ U := ⟨by simpa only [hm0] using hxm, by simpa only [hp0] using hxp⟩
  let G := (B.restrOpen U hU).trans H.toOpenPartialHomeomorph
  have hGs : G.source = B.source ∩ U := by
    change (B.source ∩ U) ∩ B ⁻¹' (univ : Set E) = B.source ∩ U
    rw [preimage_univ, inter_univ]
  refine ⟨G, w, hw0, hGs.symm.subset ⟨hxB, hxU⟩,
    fun _ hy => (iOL (hGs.subset hy).2.1).2, ?_, ?_, ?_⟩
  · change H (B (f a)) = 0
    rw [hzero, a92]
  · intro j
    have hj := (e j).blG B (dtD j) hU
    simpa only [G, ← OpenPartialHomeomorph.trans_assoc] using
      (jz E).trans hj apQ
  · intro y hy
    have hyU := (hGs.subset hy).2
    change y ∈ f '' Icc (0 : ℝ) 1 ↔ ∃ r : ℝ, H (B y) = r • w
    rw [hsplit, mem_union, iOM y hyU.1, iON y hyU.2]
    constructor
    · rintro (⟨t, ht, hyt⟩ | ⟨t, ht, hyt⟩)
      · refine ⟨t * ell u, ?_⟩
        rw [hyt, hHm t ht]
      · refine ⟨t, ?_⟩
        rw [hyt, hHp t ht]
    · rintro ⟨r, hyr⟩
      by_cases hr : r ≤ 0
      · have ht : 0 ≤ r / ell u := div_nonneg_of_nonpos hr dtG.le
        refine Or.inl ⟨r / ell u, ht, H.injective ?_⟩
        rw [hHm _ ht, div_mul_cancel₀ _ dtG.ne]
        exact hyr
      · have hrpos : 0 ≤ r := (lt_of_not_ge hr).le
        exact Or.inr ⟨r, hrpos, H.injective (hyr.trans (hHp r hrpos).symm)⟩
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem abvA
    {E X ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X]
    (e : ι → Qa X E) (Q : Qa X E)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz E)
    (a b : E →ᴬ[ℝ] ℝ) (u w : E)
    (hau : a.contLinear u = 1) (hbw : b.contLinear w = 1)
    (haw : a.contLinear w = 0) {L D : Set X}
    (hL : ∀ y ∈ Q.source, y ∈ L ↔ 0 ≤ a (Q y))
    (hD : ∀ y ∈ Q.source, y ∈ D ↔ a (Q y) ≤ 0 ∧ 0 ≤ b (Q y)) :
    ∃ P U : Qa X E,
      P.source = Q.source ∧ U.source = Q.source ∧
      (∀ i, (e i).symm.trans P ∈ jz E) ∧
      (∀ i, (e i).symm.trans U ∈ jz E) ∧
      (∀ y ∈ P.source, y ∈ D ↔ 0 ≤ (-a) (P y)) ∧
      (∀ y ∈ U.source, y ∈ L ∪ D ↔ 0 ≤ a (U y)) ∧
      (∀ y ∈ Q.source, y ∈ frontier D ↔
        (a (Q y) = 0 ∧ 0 ≤ b (Q y)) ∨ (b (Q y) = 0 ∧ a (Q y) ≤ 0)) ∧
      ∀ y ∈ Q.source, y ∈ frontier (L ∪ D) ↔
        (a (Q y) = 0 ∧ b (Q y) ≤ 0) ∨ (b (Q y) = 0 ∧ a (Q y) ≤ 0) := by
  let v := u - b.contLinear u • w
  have hav : a.contLinear v = 1 := by
    dsimp only [v]
    rw [map_sub, map_smul, hau, haw, smul_zero, sub_zero]
  have hbv : b.contLinear v = 0 := by
    dsimp only [v]
    rw [map_sub, map_smul, hbw]
    change b.contLinear u - b.contLinear u * 1 = 0
    ring
  have kmE : (-a).contLinear (-v) = 1 := by
    change -a.contLinear (-v) = 1
    rw [map_neg, neg_neg, hav]
  have m17 : b.contLinear (-v) = 0 := by rw [map_neg, hbv, neg_zero]
  have m19 : (-a).contLinear w = 0 := by
    change -a.contLinear w = 0
    rw [haw, neg_zero]
  obtain ⟨P0, m1Q, _, _, _, abyU, mFG, rfE⟩ :=
    (-a).gWF b (-v) w kmE m17 m19 hbw
  obtain ⟨U0, abyV, _, _, _, iMd, b5p⟩ :=
    a.qSk b v w hav hbv haw hbw
  let P := Q.trans P0.toOpenPartialHomeomorph
  let U := Q.trans U0.toOpenPartialHomeomorph
  have hPs : P.source = Q.source := by
    change Q.source ∩ Q ⁻¹' (univ : Set E) = Q.source
    rw [preimage_univ, inter_univ]
  have hUs : U.source = Q.source := by
    change Q.source ∩ Q ⁻¹' (univ : Set E) = Q.source
    rw [preimage_univ, inter_univ]
  have cK9 : ∀ y ∈ P.source, y ∈ D ↔ 0 ≤ (-a) (P y) := by
    intro y hy
    rw [hD y (hPs.subset hy)]
    change (a (Q y) ≤ 0 ∧ 0 ≤ b (Q y)) ↔ 0 ≤ (-a) (P0 (Q y))
    simpa only [ContinuousAffineMap.neg_apply, neg_nonneg] using abyU (Q y)
  have dtT : ∀ y ∈ U.source, y ∈ L ∪ D ↔ 0 ≤ a (U y) := by
    intro y hy
    rw [mem_union, hL y (hUs.subset hy), hD y (hUs.subset hy)]
    change (0 ≤ a (Q y) ∨ a (Q y) ≤ 0 ∧ 0 ≤ b (Q y)) ↔ 0 ≤ a (U0 (Q y))
    rw [← iMd]
    constructor
    · rintro (ha | ⟨_, hb⟩)
      · exact Or.inl ha
      · exact Or.inr hb
    · rintro (ha | hb)
      · exact Or.inl ha
      · by_cases ha : 0 ≤ a (Q y)
        · exact Or.inl ha
        · exact Or.inr ⟨(lt_of_not_ge ha).le, hb⟩
  have a35 (z : E) : (-a) (P0 z) = 0 ↔
      (a z = 0 ∧ 0 ≤ b z) ∨ (b z = 0 ∧ a z ≤ 0) := by
    constructor
    · intro hz
      by_cases hb : 0 ≤ b (P0 z)
      · have h := (mFG z).mpr ⟨hz, hb⟩
        exact Or.inl ⟨neg_eq_zero.mp h.1, h.2⟩
      · have h := (rfE z).mpr ⟨hz, (lt_of_not_ge hb).le⟩
        exact Or.inr ⟨h.1, neg_nonneg.mp h.2⟩
    · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
      · exact ((mFG z).mp ⟨by simp only [ContinuousAffineMap.neg_apply, ha, neg_zero], hb⟩).1
      · exact ((rfE z).mp ⟨hb, neg_nonneg.mpr ha⟩).1
  have hane : a.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : a.toAffineMap.linear u = 1 := hau
    rw [h] at hval
    norm_num at hval
  have iWk : (-a).toAffineMap.linear ≠ 0 := by
    intro h
    have hval : (-a).toAffineMap.linear (-v) = 1 := kmE
    rw [h] at hval
    norm_num at hval
  have bpA := P.aN7 (-a) iWk cK9
  have cLr := U.aN7 a hane dtT
  refine ⟨P, U, hPs, hUs, ?_, ?_, cK9, dtT, ?_, ?_⟩
  · intro i
    simpa only [P, ← OpenPartialHomeomorph.trans_assoc] using
      (jz E).trans (hQ i) m1Q
  · intro i
    simpa only [U, ← OpenPartialHomeomorph.trans_assoc] using
      (jz E).trans (hQ i) abyV
  · intro y hy
    exact (bpA.apply_mem_iff (hPs.symm.subset hy)).symm.trans (a35 (Q y))
  · intro y hy
    exact (cLr.apply_mem_iff (hUs.symm.subset hy)).symm.trans (b5p (Q y))
end OpenPartialHomeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abur
    {E : Type*} [Qb E] [Qc ℝ E] [Qg E]
    (K A D : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype D.faces]
    (hDK : D ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    (hfinite : (A.space ∩ D.space).Finite)
    {F : E → E} {h : E → ℝ}
    (hF : K.aaB.n9 F) (hh : K.n9 h)
    (akf : ∀ s : K.faces, F (s.val.centroid ℝ id) = s.val.br3 A.vertices)
    (ae5 : ∀ v ∈ K.vertices,
      (v ∈ A.vertices → h v = 1) ∧ (v ∉ A.vertices → h v = 0))
    (hmarks : ∀ L : SimplicialComplex ℝ E, L ≤ K → F '' L.space = L.space)
    {p : E} (hpA : p ∈ A.vertices) (hpD : p ∈ D.vertices) :
    F '' (((K.m6 {p}).link p).space ∩
        (D.m6 {p}).space) =
      (F '' (D.m6 {p}).space) ∩ {x | h x = (1 / 2 : ℝ)} := by
  classical
  let N := D.m6 {p}
  let k := h ∘ F
  have hk : N.n9 k := by
    intro s hs
    exact K.m0P
      K.aaB K.azA hF hh hmarks s
      (D.c44 hDK hs.1)
  have hpK : p ∈ K.vertices := hDK hpD
  have cMO : k p = 1 := by
    have hc : F p = ({p} : Finset E).br3 A.vertices := by
      simpa only [Finset.centroid_singleton, id_eq] using akf ⟨{p}, hpK⟩
    change h (F p) = 1
    rw [hc]
    apply hh.gWp hpK A.vertices 1
    intro v hv
    have hvp := Finset.mem_singleton.mp hv
    subst v
    exact (ae5 p hpK).1 hpA
  have abZ (v : E) (hv : v ∈ N.vertices) (hvp : v ≠ p) : k v = (1 / 2 : ℝ) := by
    obtain ⟨s, hs, hps, hsv⟩ := hv.2 v (Finset.mem_singleton_self v)
    have hp : p ∈ s := hps (Finset.mem_singleton_self p)
    have hnot : s ≠ {p} := by
      intro he
      subst s
      have hpv : p = v := by simpa only [Finset.centroid_singleton, id_eq] using hsv
      exact hvp hpv.symm
    have hneg : ∃ w ∈ s, w ∉ A.vertices := by
      by_contra hn
      push Not at hn
      have hsA : s ∈ A.faces := kL s (hDK hs) hn
      have hmap : MapsTo id (convexHull ℝ (s : Set E)) (A.space ∩ D.space) :=
        fun _ hx => ⟨A.convexHull_subset_space hsA hx, D.convexHull_subset_space hs hx⟩
      apply hnot
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hp, ?_⟩
      intro w hw
      exact (convex_convexHull ℝ (s : Set E)).isPreconnected.constant_of_mapsTo
        hfinite.isDiscrete continuousOn_id hmap
        (subset_convexHull ℝ _ hw) (subset_convexHull ℝ _ hp)
    rw [← hsv]
    change h (F (s.centroid ℝ id)) = (1 / 2 : ℝ)
    rw [akf ⟨s, hDK hs⟩]
    apply hh.kl1 (hDK hs) A.vertices
    · exact ⟨Finset.filter_nonempty_iff.mpr ⟨p, hp, hpA⟩,
        Finset.filter_nonempty_iff.mpr hneg⟩
    · intro w hw
      exact ae5 w (K.ala (hDK hs) hw)
  have hcone : N.jZ p = N := by
    simpa only [Finset.centroid_singleton, id_eq] using
      D.bpt hpD
  obtain ⟨_, oW⟩ := hk.rdR p (1 / 2 : ℝ) hcone
    (by rw [cMO]; norm_num) abZ
  have lW : ((K.m6 {p}).link p).space ∩ N.space =
      (N.link p).space := by
    simpa only [inter_comm] using
      (cEv (K.m6 {p}) N
        (K.bG0 D hDK {p}) p hcone).symm
  change F '' (((K.m6 {p}).link p).space ∩ N.space) =
    (F '' N.space) ∩ {x | h x = (1 / 2 : ℝ)}
  rw [lW, oW]
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxh⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hxh⟩
  · rintro ⟨⟨x, hx, rfl⟩, hxh⟩
    exact ⟨x, ⟨hx, hxh⟩, rfl⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
theorem rdV
    {E : Type*} [Qb E] [Qc ℝ E] [Qg E]
    (K A : SimplicialComplex ℝ E) [Fintype K.faces] (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    (hcard : ∀ s ∈ A.faces, s.card ≤ 2)
    {F : E → E} {h : E → ℝ}
    (hF : K.aaB.n9 F) (hh : K.n9 h)
    (akf : ∀ s : K.faces, F (s.val.centroid ℝ id) = s.val.br3 A.vertices)
    (ae5 : ∀ v ∈ K.vertices,
      (v ∈ A.vertices → h v = 1) ∧ (v ∉ A.vertices → h v = 0))
    (hmarks : ∀ L : SimplicialComplex ℝ E, L ≤ K → F '' L.space = L.space)
    {p : E} (hpA : p ∈ A.vertices) :
    (K.m6 {p}).space ∩ {x | h (F x) = (1 / 2 : ℝ)} ⊆
        ((K.m6 {p}).link p).space ∧
      ∀ x ∈ ((K.m6 {p}).link p).space,
        (1 / 2 : ℝ) < h (F x) →
        ∃ s ∈ A.faces, s.card = 2 ∧ p ∈ s ∧
          x ∈ (K.m6 s).space \
            ((K.m6 s).link (s.centroid ℝ id)).space := by
  classical
  let N := K.m6 {p}
  let k := h ∘ F
  have hk : K.aaB.n9 k :=
    K.m0P K.aaB
      K.azA hF hh hmarks
  have hkN : N.n9 k := fun s hs => hk s hs.1
  have hpK : p ∈ K.vertices := hAK hpA
  have cMO : k p = 1 := by
    have hc : F p = ({p} : Finset E).br3 A.vertices := by
      simpa only [Finset.centroid_singleton, id_eq] using akf ⟨{p}, hpK⟩
    change h (F p) = 1
    rw [hc]
    apply hh.gWp hpK A.vertices 1
    intro v hv
    have hvp := Finset.mem_singleton.mp hv
    subst v
    exact (ae5 p hpK).1 hpA
  have jG (v : E) (hv : v ∈ N.vertices) : (1 / 2 : ℝ) ≤ k v := by
    obtain ⟨s, hs, hps, hsv⟩ := hv.2 v (Finset.mem_singleton_self v)
    rw [← hsv]
    change (1 / 2 : ℝ) ≤ h (F (s.centroid ℝ id))
    rw [akf ⟨s, hs⟩]
    exact (hh.kl4 hs A.vertices
      (fun w hw => ae5 w (K.ala hs hw))).mpr
      ⟨p, hps (Finset.mem_singleton_self p), hpA⟩
  have hcone : N.jZ p = N := by
    simpa only [Finset.centroid_singleton, id_eq] using
      K.bpt hpK
  refine ⟨hkN.abuw p (1 / 2 : ℝ) hcone
    (by rw [cMO]; norm_num) jG, ?_⟩
  intro x hx tW
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
  have agu : ∃ v ∈ t, (1 / 2 : ℝ) < k v := by
    by_contra hn
    obtain ⟨a, ha⟩ := hk t ht.1.1
    have hbound : (t : Set E) ⊆ a ⁻¹' Iic (1 / 2 : ℝ) := by
      intro v hv
      change a v ≤ (1 / 2 : ℝ)
      rw [← ha (subset_convexHull ℝ _ hv)]
      exact le_of_not_gt (fun hvh => hn ⟨v, hv, hvh⟩)
    have hax : a x ≤ (1 / 2 : ℝ) := convexHull_min hbound
      ((convex_Iic (1 / 2 : ℝ)).affine_preimage a.toAffineMap) hxt
    rw [← ha hxt] at hax
    exact (not_le_of_gt tW) hax
  obtain ⟨v, hv, abux⟩ := agu
  obtain ⟨c, _, q7, hchain, htc⟩ :=
    (K.bD8 t).mp ht.1.1
  have aEF (u : Finset E) (hu : u ∈ c) : ({p} : Finset E) ⊆ u := by
    have hcu : u.centroid ℝ id ∈ t := by
      rw [htc]
      exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hpw, hwu⟩ := ht.1.2 _ hcu
    have he' : (⟨w, hw⟩ : K.faces) = ⟨u, q7 u hu⟩ := K.aGt hwu
    have he : w = u := congrArg Subtype.val he'
    exact he ▸ hpw
  have hnot (u : Finset E) (hu : u ∈ c) : u ≠ {p} := by
    intro he
    subst u
    apply ht.2.1
    rw [htc]
    exact Finset.mem_image.mpr ⟨{p}, hu, Finset.centroid_singleton ℝ id p⟩
  have htwo (u : Finset E) (hu : u ∈ c) : 2 ≤ u.card := by
    have hlt := Finset.card_lt_card ((aEF u hu).ssubset_of_ne (hnot u hu).symm)
    simp only [Finset.card_singleton] at hlt
    omega
  have hv' : v ∈ c.image (fun u => u.centroid ℝ id) := htc ▸ hv
  obtain ⟨s, hs, hsv⟩ := Finset.mem_image.mp hv'
  have aeG : ∀ w ∈ s, w ∈ A.vertices := by
    intro w hw
    by_contra hwA
    have hmid := hh.rdW (q7 s hs) A.vertices
      (fun z hz => ae5 z (K.ala (q7 s hs) hz)) ⟨w, hw, hwA⟩
    have hkv : k v = h (s.br3 A.vertices) := by
      rw [← hsv]
      change h (F (s.centroid ℝ id)) = h (s.br3 A.vertices)
      rw [akf ⟨s, q7 s hs⟩]
    rw [← hkv] at hmid
    exact (not_le_of_gt abux) hmid
  have hsA : s ∈ A.faces := kL s (q7 s hs) aeG
  have hscard : s.card = 2 := le_antisymm (hcard s hsA) (htwo s hs)
  have htJ : t ∈ (K.m6 s).faces := by
    refine ⟨ht.1.1, ?_⟩
    intro z hz
    obtain ⟨u, hu, huz⟩ := Finset.mem_image.mp (htc ▸ hz)
    refine ⟨u, q7 u hu, ?_, huz⟩
    rcases hchain s hs u hu with hsu | hus
    · exact hsu
    · exact (Finset.eq_of_subset_of_card_le hus (by rw [hscard]; exact htwo u hu)).symm.subset
  have hmax : ∀ u ∈ A.faces, s ⊆ u → u = s := by
    intro u hu hsu
    exact (Finset.eq_of_subset_of_card_le hsu (by rw [hscard]; exact hcard u hu)).symm
  have ao2 := K.rdX A hAK kL hF hh akf
    ae5 hmarks hsA hmax
  refine ⟨s, hsA, hscard, aEF s hs (Finset.mem_singleton_self p),
    (K.m6 s).convexHull_subset_space htJ hxt, ?_⟩
  intro hxQ
  have he := (ao2.1.subset ⟨x, hxQ, rfl⟩).2
  exact tW.ne' he
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace Geometry
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
def eiN (h : Qa E E) (x : E) (A : E →ᴬ[ℝ] E) : Prop :=
  ∃ K : SimplicialComplex ℝ E,
    K.faces.Finite ∧ x ∈ interior K.space ∧ K.space ⊆ h.source ∧
    K.n9 h ∧ ∃ t ∈ K.faces,
      t.card = Module.finrank ℝ E + 1 ∧ x ∈ convexHull ℝ (t : Set E) ∧
        EqOn h A (convexHull ℝ (t : Set E))
theorem eDZ (h : Qa E E)
    (hh : h ∈ jz E) {x : E} (hx : x ∈ h.source) :
    ∃ A : E →ᴬ[ℝ] E, eiN h x A := by
  obtain ⟨K, hK, hxK, hsource, hf, _, _⟩ :=
    gWn h hh hx
  obtain ⟨t, ht, htc, hxt⟩ := K.dZM hK hxK
  obtain ⟨A, hA⟩ := hf t ht
  exact ⟨A, K, hK, hxK, hsource, hf, t, ht, htc, hxt, hA⟩
theorem eiN.m0R
    {h g : Qa E E} {x : E} {A B : E →ᴬ[ℝ] E}
    (hA : eiN h x A) (hB : eiN g x B)
    {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) (heq : EqOn h g U) :
    LinearMap.det A.toAffineMap.linear ≠ 0 ∧
      LinearMap.det B.toAffineMap.linear ≠ 0 ∧
      0 < LinearMap.det A.toAffineMap.linear * LinearMap.det B.toAffineMap.linear := by
  obtain ⟨K, hK, hxK, hKs, hf, t, ht, htc, hxt, htA⟩ := hA
  obtain ⟨L, hL, hxL, hLs, hg, u, hu, huc, hxu, huB⟩ := hB
  have hnb : U ∩ (interior K.space ∩ interior L.space) ∈ nhds x :=
    (hU.inter (isOpen_interior.inter isOpen_interior)).mem_nhds ⟨hxU, hxK, hxL⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnb
  have hbK : ball x r ⊆ K.space := fun _ hy => interior_subset (hball hy).2.1
  have hbL : ball x r ⊆ L.space := fun _ hy => interior_subset (hball hy).2.2
  exact hf.abuC hg (h.injOn.mono hKs)
    (g.injOn.mono hLs) hK hL isOpen_ball (convex_ball x r)
    ⟨x, mem_ball_self hr⟩ hbK hbL (fun _ hy => heq (hball hy).1)
    ⟨t, ht, htc, x, hxt, mem_ball_self hr⟩
    ⟨u, hu, huc, x, hxu, mem_ball_self hr⟩ A B htA huB
private theorem m0S {a b : ℝ} (h : 0 < a * b) :
    SignType.sign a = SignType.sign b := by
  rcases mul_pos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [sign_pos ha, sign_pos hb]
  · rw [sign_neg ha, sign_neg hb]
noncomputable def aIV (h : Qa E E)
    (hh : h ∈ jz E) (x : h.source) : SignType :=
  SignType.sign (LinearMap.det
    (Classical.choose (eDZ h hh x.property)).toAffineMap.linear)
theorem e3O (h : Qa E E)
    (hh : h ∈ jz E) (x : h.source) {A : E →ᴬ[ℝ] E}
    (hA : eiN h x A) :
    aIV h hh x = SignType.sign (LinearMap.det A.toAffineMap.linear) := by
  have hc := Classical.choose_spec (eDZ h hh x.property)
  have hp := hc.m0R hA isOpen_univ (mem_univ _) (fun _ _ => rfl)
  exact m0S hp.2.2
theorem iWe (h : Qa E E)
    (hh : h ∈ jz E) (x : h.source) :
    aIV h hh x ≠ 0 := by
  have hc := Classical.choose_spec (eDZ h hh x.property)
  have hp := hc.m0R hc isOpen_univ (mem_univ _) (fun _ _ => rfl)
  exact sign_ne_zero.mpr hp.1
theorem e3h
    (h g : Qa E E) (hh : h ∈ jz E)
    (hg : g ∈ jz E) {x : E}
    (hx : x ∈ h.source) (hxg : x ∈ g.source)
    {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) (heq : EqOn h g U) :
    aIV h hh ⟨x, hx⟩ = aIV g hg ⟨x, hxg⟩ := by
  obtain ⟨A, hA⟩ := eDZ h hh hx
  obtain ⟨B, hB⟩ := eDZ g hg hxg
  rw [e3O h hh _ hA, e3O g hg _ hB]
  exact m0S (hA.m0R hB hU hxU heq).2.2
theorem gWo
    (h : Qa E E) (hh : h ∈ jz E)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hKs : K.space ⊆ h.source) (hf : K.n9 h)
    {U : Set E} (hU : IsOpen U) (hcv : Convex ℝ U) (hUK : U ⊆ K.space)
    (x : h.source) (hxU : (x : E) ∈ U) (t : K.b3E U) (A : E →ᴬ[ℝ] E)
    (hA : EqOn h A (convexHull ℝ (t.val : Set E))) :
    aIV h hh x = SignType.sign (LinearMap.det A.toAffineMap.linear) := by
  have hxK : (x : E) ∈ interior K.space :=
    interior_mono hUK (by simpa only [hU.interior_eq] using hxU)
  obtain ⟨u, hu, huc, hxu⟩ := K.dZM hK hxK
  obtain ⟨B, hB⟩ := hf u hu
  have hw : eiN h x B :=
    ⟨K, hK, hxK, hKs, hf, u, hu, huc, hxu, hB⟩
  rw [e3O h hh x hw]
  exact m0S
    (hf.kl5 (h.injOn.mono hKs) hK hU hcv ⟨x, hxU⟩ hUK
      ⟨u, hu, huc, x, hxu, hxU⟩ t B A hB hA).2.2
theorem iWf (h : Qa E E)
    (hh : h ∈ jz E) : IsLocallyConstant (aIV h hh) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨K, hK, hxK, hKs, hf, _, r, hr, hball, _⟩ :=
    abuD h hh x.property
  obtain ⟨t, ht, htc, hxt⟩ := K.dZM hK hxK
  obtain ⟨A, hA⟩ := hf t ht
  let v : K.b3E (ball (x : E) r) := ⟨t, ht, htc, x, hxt, mem_ball_self hr⟩
  refine ⟨(Subtype.val : h.source → E) ⁻¹' ball (x : E) r,
    isOpen_ball.preimage continuous_subtype_val, mem_ball_self hr, ?_⟩
  intro y hy
  exact (gWo h hh K hK hKs hf isOpen_ball
    (convex_ball (x : E) r) hball y hy v A hA).trans
      (gWo h hh K hK hKs hf isOpen_ball
        (convex_ball (x : E) r) hball x (mem_ball_self hr) v A hA).symm
theorem kkg (x : (OpenPartialHomeomorph.refl E).source) :
    aIV (OpenPartialHomeomorph.refl E) (jz E).id_mem x = 1 := by
  obtain ⟨A, K, hK, hxK, hKs, hf, t, ht, htc, hxt, _⟩ :=
    eDZ (OpenPartialHomeomorph.refl E)
      (jz E).id_mem x.property
  have hw : eiN (OpenPartialHomeomorph.refl E) x
      (ContinuousAffineMap.id ℝ E) :=
    ⟨K, hK, hxK, hKs, hf, t, ht, htc, hxt, fun _ _ => rfl⟩
  rw [e3O _ _ _ hw]
  change SignType.sign (LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)) = 1
  simp
end Geometry
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
theorem abt8
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (C : K.lJ.pZ.ConnectedComponent)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space) :
    let J := K.abX C
    let : Fintype J.vertices :=
      (J.asy (hK.subset (K.aqj C))).fintype
    let A := J.lJ.toPreAbstractSimplicialComplex
    Nat.card J.vertices + Nat.card (Triangle A) < Nat.card (Edge A) + 2 →
      ∃ (z : Edge A → ZMod 2) (hz : ak5 A z = 0)
        (v : J.vertices) (c : J.lJ.pZ.Walk v v),
        c.IsCycle ∧ (ci9 A z hz).dZL c = 1 ∧
        ∃ (n : ℕ) (P : Polygon E (n + 3))
          (hbase : P 0 = (v : E)) (hsub : P.boundary ℝ ⊆ J.space),
          n + 3 = c.length ∧
          (∀ i : Fin (n + 3), P i = (c.getVert i.val : E)) ∧
          Function.Injective P ∧ P.vH ∧
          (∀ i, P.aq4 i ∈ J.faces) ∧
          ¬((P.e1F.map (continuous_inclusion hsub)).cast
            (Subtype.ext (a1 := (⟨v, J.vertices_subset_space v.property⟩ : J.space)) hbase.symm)
            (Subtype.ext (a1 := (⟨v, J.vertices_subset_space v.property⟩ : J.space)) hbase.symm)).Homotopic
              (Path.refl _) := by
  classical
  let J := K.abX C
  let : Fintype J.vertices :=
    (J.asy (hK.subset (K.aqj C))).fintype
  dsimp only
  intro mo
  obtain ⟨z, hz, v, c, hc, hvalue⟩ :=
    K.abtT hK C hpure k9 abz mo
  obtain ⟨n, P, uj, aeu, hbase, hinj, alO, q7, hsub⟩ :=
    J.kfv c hc
  have anv := J.rdQ
    (ci9 J.lJ.toPreAbstractSimplicialComplex z hz)
    c (by rw [hvalue]; exact one_ne_zero)
  have acM := J.iPq c P uj
    aeu hbase hsub
  refine ⟨z, hz, v, c, hc, hvalue, n, P, hbase, hsub, uj, aeu,
    hinj, alO, q7, ?_⟩
  intro aag
  exact anv (acM.symm.trans aag)
end Geometry.SimplicialComplex
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem kjG
    {E X : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qg E] [Qd X]
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 2)
    {p : E} (hps : p ∈ s) (hpR : (g p : X) ∈ interior R)
    (B : Qa X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z))) :
    c8 (ℝ × ℝ) (K.m6 s).space
      ((K.m6 s).link (s.centroid ℝ id)).space := by
  have hp : p ∈ K.vertices := K.ala hs hps
  obtain ⟨hi, _, hint⟩ := K.dgd
    (Set.toFinite K.faces) H g hg hp hpR B hsource
  obtain ⟨n, P, hPi, hP, hPs⟩ := K.m0E
    (Set.toFinite K.faces) (F := V3) (by simp) hs hcard hps
    (fun z => B (g z)) n8 hi hint
  exact K.m0F hs P hPi hP hPs
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abt3
    {X ι : Type*} [Qd X] [T2Space X]
    (e : ι → Qa X V3) {R : Set X}
    (hR : j3 e R) (hB : Qe (frontier R))
    (j6 : bKn R)
    {A : Set X} (hA : Qe A) (hAR : A ⊆ R)
    {C : Set R} (hC : Qe C) :
    ∃ D : Set R, Qe D ∧ C ⊆ interior D ∧ IsConnected Dᶜ ∧
      ∃ K S : Set X, Qe K ∧ A ⊆ K ∧ K ⊆ R ∧ j3 e K ∧
        Qe S ∧ S ⊆ interior R ∧ Disjoint (frontier R) S ∧
        frontier K = frontier R ∪ S ∧
        (Subtype.val : R → X) ⁻¹' (A ∪ frontier R) ⊆
          interior ((Subtype.val : R → X) ⁻¹' K) ∧
        frontier ((Subtype.val : R → X) ⁻¹' K) = (Subtype.val : R → X) ⁻¹' S ∧
        Disjoint ((Subtype.val : R → X) '' D) S ∧
        ∀ (x : R) (p : Path x x),
          (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' S) →
          ∃ H : p.Homotopy (Path.refl x), ∀ z, H z ∉ C := by
  obtain ⟨D, hD, hCD, hconn, hloops⟩ := j6 C hC
  let := ChartedSpace.cwj e hR.cover
  let : Qh X := ChartedSpace.locallyCompactSpace V3 X
  let Z : Set X := (A ∪ frontier R) ∪ (Subtype.val : R → X) '' D
  have hZ : Qe Z := (hA.union hB).union (hD.image continuous_subtype_val)
  obtain ⟨P, hP, hZP, _, kF⟩ :=
    OpenPartialHomeomorph.dfX e hR.compatible
      hR.cover hZ isOpen_univ (subset_univ _)
  have hPi : j3 e P := ⟨hR.cover, hR.compatible, hP.isClosed, kF⟩
  have hBP : frontier R ⊆ interior P := fun _ hx => hZP (Or.inl (Or.inr hx))
  let K : Set X := P ∩ R
  let S : Set X := frontier P ∩ R
  have hS : Qe S :=
    (hP.of_isClosed_subset isClosed_frontier hP.isClosed.frontier_subset).inter_right hR.closed
  have hDS : Disjoint ((Subtype.val : R → X) '' D) S := by
    apply disjoint_left.mpr
    intro x hxD hxS
    exact hxS.1.2 (hZP (Or.inr hxD))
  have gbe : (Subtype.val : R → X) ⁻¹' K = (Subtype.val : R → X) ⁻¹' P := by
    ext x
    exact and_iff_left x.property
  refine ⟨D, hD, hCD, hconn, K, S, hP.inter_right hR.closed, ?_,
    inter_subset_right, hPi.kbS hR hBP, hS,
    Set.m0B hBP,
    Set.rdN hBP,
    Set.f5F hP.isClosed hR.closed hBP,
    ?_, ?_, hDS, ?_⟩
  · intro x hx
    exact ⟨interior_subset (hZP (Or.inl (Or.inl hx))), hAR hx⟩
  · rw [gbe, Set.m0G hBP]
    intro x hx
    exact hZP (Or.inl hx)
  · rw [gbe, Set.rdO hP.isClosed hBP]
    ext x
    exact ⟨fun hx => ⟨hx, x.property⟩, fun hx => hx.1⟩
  · intro x p hp
    apply hloops x p
    intro t htD
    exact disjoint_left.mp hDS (mem_image_of_mem Subtype.val htD) (hp t)
end PoincareMT.aY
end
section
namespace PreAbstractSimplicialComplex.afK
variable {V : Type*} [Fintype V] (A : PreAbstractSimplicialComplex V)
noncomputable def cpU (s : ZMod 2) : Equiv.Perm (Fin 3) :=
  if s = 0 then finRotate 3 else (finRotate 3).symm
theorem abC4 (s : ZMod 2) :
    Equiv.Perm.sign (cpU s) = 1 := by
  by_cases hs : s = 0 <;> simp [cpU, hs]
open Classical in
noncomputable def cxd (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2) : Equiv.Perm (br4 A) :=
  let index := fxi A p hp himage
  (index.symm.trans (Equiv.prodCongrRight fun t => cpU (sigma t))).trans index
open Classical in
theorem rhd (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2) (t : Triangle A) (i : Fin 3) :
    cxd A p hp himage sigma (eD9 A p hp himage t i) =
      eD9 A p hp himage t (cpU (sigma t) i) := by
  let index := fxi A p hp himage
  change index ((Equiv.prodCongrRight fun t => cpU (sigma t))
    (index.symm (index (t, i)))) = index (t, cpU (sigma t) i)
  rw [Equiv.symm_apply_apply]
  rfl
open Classical in
theorem m3b (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2) (d : br4 A) :
    (cxd A p hp himage sigma d).2.val = d.2.val := by
  obtain ⟨⟨t, i⟩, rfl⟩ := e4f A p hp himage d
  rw [rhd]
  rfl
open Classical in
theorem abC5 (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2) :
    Equiv.Perm.sign (cxd A p hp himage sigma) = 1 := by
  let index := fxi A p hp himage
  let rot := Equiv.prodCongrRight fun t => cpU (sigma t)
  have he := Equiv.Perm.sign_eq_sign_of_equiv
    (cxd A p hp himage sigma) rot index.symm (by
      intro d
      simp [cxd, index, rot])
  rw [he, Equiv.Perm.sign_prodCongrRight]
  simp only [abC4, Finset.prod_const_one]
open Classical in
theorem abCQ (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2)
    (k9 : ∀ e : Edge A, (azV A e).card = 2) :
    Equiv.Perm.sign (cxd A p hp himage sigma * bKq A k9) =
      (-1 : ℤˣ) ^ Fintype.card (Edge A) := by
  rw [map_mul, abC5, one_mul, abC3]
end PreAbstractSimplicialComplex.afK
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem km2
    {E₁ E₂ X ι : Type*}
    [Qb E₁] [Qc ℝ E₁] [FiniteDimensional ℝ E₁]
    [Qb E₂] [Qc ℝ E₂] [FiniteDimensional ℝ E₂]
    [Qd X] {e : ι → Qa X V3}
    (J₁ : SimplicialComplex ℝ E₁) (J₂ : SimplicialComplex ℝ E₂)
    (hJ₁ : J₁.faces.Finite) (hJ₂ : J₂.faces.Finite)
    (m2Z : ∀ t ∈ J₁.faces, t.card ≤ 3)
    (m20 : ∀ t ∈ J₂.faces, t.card ≤ 3)
    {S : Set X} (g₁ : E₁ → X) (g₂ : E₂ → X) (dJK : X → E₂)
    (hg₁ : e5 e g₁ J₁.space) (f4q : InjOn g₁ J₁.space)
    (b58 : g₁ '' J₁.space = S) (frv : g₂ '' J₂.space = S)
    (m21 : ∀ i, k7 (dJK ∘ (e i).symm) (e i).target)
    (m22 : InjOn dJK S)
    (km3 : ∀ z ∈ J₂.space, dJK (g₂ z) = z) :
    J₁.aiu = J₂.aiu := by
  have aNA : fF (dJK ∘ g₁) J₁.space :=
    hg₁.aQN J₁ hJ₁ m21
  have hinj : InjOn (dJK ∘ g₁) J₁.space := by
    intro x hx y hy hxy
    exact f4q hx hy (m22
      (b58.subset (mem_image_of_mem g₁ hx))
      (b58.subset (mem_image_of_mem g₁ hy)) hxy)
  have himage : (dJK ∘ g₁) '' J₁.space = J₂.space := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxS : g₁ x ∈ S := b58.subset (mem_image_of_mem g₁ hx)
      obtain ⟨y, hy, hyx⟩ := frv.symm.subset hxS
      change dJK (g₁ x) ∈ J₂.space
      rw [← hyx, km3 y hy]
      exact hy
    · intro hz
      have hzS : g₂ z ∈ S := frv.subset (mem_image_of_mem g₂ hz)
      obtain ⟨x, hx, hxz⟩ := b58.symm.subset hzS
      exact ⟨x, hx, (congrArg dJK hxz).trans (km3 z hz)⟩
  exact aNA.e1V hJ₁ hJ₂ m2Z m20 hinj himage
theorem abz6
    {E₁ E₂ X ι : Type*}
    [Qb E₁] [Qc ℝ E₁] [FiniteDimensional ℝ E₁]
    [Qb E₂] [Qc ℝ E₂] [FiniteDimensional ℝ E₂]
    [Qd X] {e : ι → Qa X V3}
    (J₁ : SimplicialComplex ℝ E₁) (J₂ : SimplicialComplex ℝ E₂)
    (hJ₁ : J₁.faces.Finite) (hJ₂ : J₂.faces.Finite)
    (m2Z : ∀ t ∈ J₁.faces, t.card ≤ 3)
    (m20 : ∀ t ∈ J₂.faces, t.card ≤ 3)
    {S : Set X} (g₁ : E₁ → X) (g₂ : E₂ → X) (dJK : X → E₂)
    (hg₁ : e5 e g₁ J₁.space) (f4q : InjOn g₁ J₁.space)
    (b58 : g₁ '' J₁.space = S) (frv : g₂ '' J₂.space = S)
    (m21 : ∀ i, k7 (dJK ∘ (e i).symm) (e i).target)
    (m22 : InjOn dJK S)
    (km3 : ∀ z ∈ J₂.space, dJK (g₂ z) = z)
    (rgV rgW : ℕ)
    (m23 : Nat.card J₁.vertices +
      Nat.card (Triangle J₁.lJ.toPreAbstractSimplicialComplex) +
      2 * rgV =
      Nat.card (Edge J₁.lJ.toPreAbstractSimplicialComplex) + 2)
    (abCr : Nat.card J₂.vertices +
      Nat.card (Triangle J₂.lJ.toPreAbstractSimplicialComplex) +
      2 * rgW =
      Nat.card (Edge J₂.lJ.toPreAbstractSimplicialComplex) + 2) :
    rgV = rgW := by
  have aCz := km2 J₁ J₂ hJ₁ hJ₂ m2Z m20
    g₁ g₂ dJK hg₁ f4q b58 frv m21 m22 km3
  have h₁ := J₁.kmI m23
  have h₂ := J₂.kmI abCr
  omega
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace Homeomorph
theorem f8.gU5
    {E F : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qc ℝ F]
    [FiniteDimensional ℝ F] {S : Set E} {C : Set F}
    {e : S ≃ₜ frontier C} (he : e.f8)
    (hC : Qe C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : Module.finrank ℝ F = 3) :
    ∃ b : S ≃ₜ sphere (0 : Fin 3 → ℝ) 1, b.f8 := by
  let : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (E := F) (x := (0 : F))).mpr
    (show (0 : ℝ) ≤ 1 from zero_le_one)
  obtain ⟨_, m1M, _⟩ := hC.gUs hcv hne
  let pC : frontier C := m1M.symm ⟨p, hp⟩
  have bjN := he.symm
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := bjN
  let c : F ≃L[ℝ] (Fin 3 → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hdim])
  obtain ⟨b, hb, _⟩ := K.iXr
    hK hC hcv hne hKs c pC
  have htarget : frontier (closedBall (0 : Fin 3 → ℝ) 1) =
      sphere (0 : Fin 3 → ℝ) 1 := frontier_closedBall _ one_ne_zero
  let d := (e.trans b).trans (Homeomorph.setCongr htarget)
  obtain ⟨f, hf, hfeq⟩ := he.trans hb
  exact ⟨d, f, hf, fun x => hfeq x⟩
end Homeomorph
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
open scoped BigOperators
namespace PoincareMT.aY
open Classical in
theorem m2m
    {E G X ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qg E] [Qb G] [Qc ℝ G]
    [FiniteDimensional ℝ G] [Qd X]
    {e : ι → Qa X (Fin 3 → ℝ)} {F : Set X}
    (A : SimplicialComplex ℝ E) (hA : A.faces.Finite)
    (hdim : ∀ s ∈ A.faces, s.card ≤ 3)
    {n : ℕ} (pick : Fin n ↪ A.lJ.pZ.ConnectedComponent)
    (g : E → X) (hg : e5 e g A.space) (hgi : InjOn g A.space)
    (hcover : (⋃ i, g '' (A.abX (pick i)).space) = F)
    (phi : X → G) (jw : InjOn phi F)
    (aDI : ∀ i, k7 (phi ∘ (e i).symm) (e i).target)
    (T : SimplicialComplex ℝ G) (hT : T.faces.Finite) (hTs : T.space = phi '' F) :
    T.aiu = ∑ i, (A.abX (pick i)).aiu := by
  let S := A.fxc (Finset.univ.map pick)
  have hSA : S ≤ A := A.rf0 _
  have hS : S.faces.Finite := hA.subset hSA
  have j1o : S.space = ⋃ i, (A.abX (pick i)).space := by
    rw [show S.space = _ from A.abzX _]
    ext z
    simp
  have hgF : g '' S.space = F := by
    rw [j1o, image_iUnion]
    exact hcover
  have hgS : e5 e g S.space :=
    hg.restrict_finite S hS (SimplicialComplex.zV hSA)
  have hPL : fF (phi ∘ g) S.space :=
    hgS.aQN S hS aDI
  have a5l : (phi ∘ g) '' S.space = T.space := by
    rw [hTs, ← hgF, image_image]
    rfl
  have rf1 : ∀ s ∈ S.faces, s.card ≤ 3 := fun s hs => hdim s (hSA hs)
  have abzY := hPL.f7O hS rf1 T a5l.symm.subset
  have abzZ : InjOn (phi ∘ g) S.space := by
    intro x hx y hy hxy
    apply hgi (SimplicialComplex.zV hSA hx)
      (SimplicialComplex.zV hSA hy)
    exact jw (hgF.subset ⟨x, hx, rfl⟩) (hgF.subset ⟨y, hy, rfl⟩) hxy
  have hcount := hPL.e1V hS hT rf1 abzY abzZ a5l
  exact hcount.symm.trans (A.abz0 hA pick)
open Classical in
theorem rf2
    {E G X ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qg E] [Qb G] [Qc ℝ G]
    [FiniteDimensional ℝ G] [Qd X]
    {e : ι → Qa X (Fin 3 → ℝ)} {F : Set X}
    (A : SimplicialComplex ℝ E) (hA : A.faces.Finite)
    (hdim : ∀ s ∈ A.faces, s.card ≤ 3)
    {n : ℕ} (pick : Fin n ↪ A.lJ.pZ.ConnectedComponent)
    (g : E → X) (hg : e5 e g A.space) (hgi : InjOn g A.space)
    (hcover : (⋃ i, g '' (A.abX (pick i)).space) = F)
    (phi : X → G) (jw : InjOn phi F)
    (aDI : ∀ i, k7 (phi ∘ (e i).symm) (e i).target)
    (T : SimplicialComplex ℝ G) (hT : T.faces.Finite) (hTs : T.space = phi '' F)
    (aAI : Fin n → ℕ)
    (fwK : ∀ i, Nat.card (A.abX (pick i)).vertices +
      Nat.card (Triangle
        (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) +
      2 * aAI i = Nat.card (Edge
        (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) + 2) :
    T.aiu = ∑ i, (2 - 2 * (aAI i : ℤ)) := by
  rw [m2m A hA hdim pick g hg hgi hcover
    phi jw aDI T hT hTs]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    (A.abX (pick i)).kmI (fwK i)
end PoincareMT.aY
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem rd7
    {X E ι : Type*} [Qd X] [T2Space X]
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qa X E)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    {A W : Set X} (hA : Qe A) (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ N : Set X, IsOpen N ∧ A ⊆ N ∧ N ⊆ W ∧
      TopologicalSpace.MetrizableSpace N := by
  let := ChartedSpace.cwj e hcover
  let : Qh X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨s, _, C, J, H, _, hAC, hCW, _, _, _, _, _⟩ :=
    dgH e lV hcover hA hW hAW
  have hH : Topology.IsEmbedding (fun x : C => (H x : s → ℝ × E)) :=
    Topology.IsEmbedding.subtypeVal.comp H.isEmbedding
  have hm := hH.comp
    (Topology.IsEmbedding.inclusion (interior_subset : interior C ⊆ C))
  exact ⟨interior C, isOpen_interior, hAC, interior_subset.trans hCW,
    hm.metrizableSpace⟩
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem re9
    {X ι : Type*} [Qd X] [T2Space X]
    (e : ι → Qa X V3) {R : Set X}
    (hR : j3 e R) (hB : Qe (frontier R))
    {A : Set X} (hA : Qe A) (hAR : A ⊆ R) :
    ∃ K S : Set X, Qe K ∧ A ⊆ K ∧ K ⊆ R ∧ j3 e K ∧
      Qe S ∧ S ⊆ interior R ∧ Disjoint (frontier R) S ∧
      frontier K = frontier R ∪ S ∧
      (Subtype.val : R → X) ⁻¹' (A ∪ frontier R) ⊆
        interior ((Subtype.val : R → X) ⁻¹' K) ∧
      frontier ((Subtype.val : R → X) ⁻¹' K) = (Subtype.val : R → X) ⁻¹' S := by
  let := ChartedSpace.cwj e hR.cover
  let : Qh X := ChartedSpace.locallyCompactSpace V3 X
  obtain ⟨P, hP, hAP, _, kF⟩ :=
    OpenPartialHomeomorph.dfX e hR.compatible
      hR.cover (hA.union hB) isOpen_univ (subset_univ _)
  have hPi : j3 e P := ⟨hR.cover, hR.compatible, hP.isClosed, kF⟩
  have hBP : frontier R ⊆ interior P := fun _ hx => hAP (Or.inr hx)
  let K : Set X := P ∩ R
  let S : Set X := frontier P ∩ R
  have hS : Qe S :=
    (hP.of_isClosed_subset isClosed_frontier hP.isClosed.frontier_subset).inter_right hR.closed
  have gbe : (Subtype.val : R → X) ⁻¹' K = (Subtype.val : R → X) ⁻¹' P := by
    ext x
    exact and_iff_left x.property
  refine ⟨K, S, hP.inter_right hR.closed, ?_, inter_subset_right,
    hPi.kbS hR hBP, hS,
    Set.m0B hBP,
    Set.rdN hBP,
    Set.f5F hP.isClosed hR.closed hBP, ?_, ?_⟩
  · intro x hx
    exact ⟨interior_subset (hAP (Or.inl hx)), hAR hx⟩
  · rw [gbe, Set.m0G hBP]
    intro x hx
    exact hAP hx
  · rw [gbe, Set.rdO hP.isClosed hBP]
    ext x
    exact ⟨fun hx => ⟨hx, x.property⟩, fun hx => hx.1⟩
end PoincareMT.aY
end
section
open Set Metric Geometry Topology
open scoped unitInterval
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aa9L
    (h : Qa (V1 × V2) V3)
    (hsource : closedBall (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ h.source)
    {N : Set (V1 × V2)} (hN : IsOpen N)
    (fq : frontier (closedBall (0 : V1) 1 ×ˢ (univ : Set V2)) ⊆ N)
    (hPL : k7 h (h.source ∩ N)) :
    ∃ g : (V1 × V2) → V3, fF g source ∧
      MapsTo g source (shell h) ∧
      (∀ x ∈ sphere (0 : V1) 1 ×ˢ sphere (0 : V2) 1, g x = h (coordinates x)) ∧
      ∃ H : C(unitInterval × source, shell h),
        (∀ x : source, H (0, x) = toShell h hsource x) ∧
        (∀ x : source, (H (1, x) : V3) = g x) ∧
        (∀ (t : unitInterval) (x : source), (x : V1 × V2).1 ∈ sphere (0 : V1) 1 →
          (H (t, x) : V3) = h (coordinates x)) ∧
        ∀ (t : unitInterval) (x : source),
          h.symm (H (t, x)) ∈
              frontier (closedBall (0 : V1) 1 ×ˢ (univ : Set V2)) ↔
            (x : V1 × V2).1 ∈ sphere (0 : V1) 1 := by
  classical
  obtain ⟨K, hK, hKs⟩ := dIE
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp
    (K.adC hK)
  let Z : Set K.space := {x | (x : V1 × V2).1 ∈ sphere (0 : V1) 1}
  let O : Set K.space := {x | coordinates (x : V1 × V2) ∈ h.source ∩ N}
  have hZ : Qe Z :=
    (isClosed_sphere.preimage (continuous_fst.comp continuous_subtype_val)).isCompact
  have hO : IsOpen O := (h.open_source.inter hN).preimage
    (coordinates.continuous.comp continuous_subtype_val)
  have hZO : Z ⊆ O := by
    intro x hx
    refine ⟨eCD h hsource
      (dtY (hKs ▸ x.property)), fq ?_⟩
    rw [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
    exact ⟨hx, mem_univ _⟩
  obtain ⟨L, V, hL, hLK, hV, hZV, hVL, hLO⟩ :=
    K.q4u hK hZ hO hZO
  let B : Set (V1 × V2) := Subtype.val '' Vᶜ
  have hB : Qe B := hV.isClosed_compl.isCompact.image continuous_subtype_val
  have hBK : B ⊆ K.space := by rintro x ⟨y, _, rfl⟩; exact y.property
  have aa9M (x : V1 × V2) (hx : x ∈ B) : x.1 ∉ sphere (0 : V1) 1 := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact fun hz ↦ hy (hZV hz)
  let a : (V1 × V2) → V3 := h ∘ coordinates
  have aae : MapsTo coordinates K.space h.source := by
    intro x hx
    exact eCD h hsource (dtY (hKs ▸ hx))
  have ha : Qj a K.space :=
    h.continuousOn.comp coordinates.continuous.continuousOn aae
  have a3w : fF a L.space :=
    hPL.afH
      ((L.wY coordinates.toContinuousAffineMap).afb hL)
      (fun x hx ↦ hLO (show (⟨x, hLK hx⟩ : K.space) ∈ Subtype.val ⁻¹' L.space from hx))
  let core : Set (V1 × V2) :=
    ball (0 : V1) 1 ×ˢ {y : V2 | 1 < ‖y‖ ∧ ‖y‖ < 2}
  have lP : IsOpen core := isOpen_ball.prod
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have q4v : core ⊆ h.source := by
    intro x hx
    exact hsource ⟨ball_subset_closedBall hx.1, mem_univ _⟩
  have aa9N : core ⊆ eCC := fun _ hx ↦
    ⟨ball_subset_closedBall hx.1, hx.2⟩
  have aa9O : MapsTo a B (h '' core) := by
    intro x hx
    have hxs : x ∈ source := hKs ▸ hBK hx
    have aF3 : ‖x.1‖ ≠ 1 := fun heq ↦ aa9M x hx (mem_sphere_zero_iff_norm.mpr heq)
    have bLi : ‖x.1‖ < 1 := lt_of_le_of_ne
      (mem_closedBall_zero_iff.mp hxs.1) aF3
    refine ⟨coordinates x, ⟨?_, (dtY hxs).2⟩, rfl⟩
    exact mem_ball_zero_iff.mpr bLi
  have aa9P : MapsTo a K.space h.target := fun _ hx ↦ h.map_source (aae hx)
  obtain ⟨g, hg, hfix, ahG, adh⟩ :=
    K.q4w hK ha hLK a3w
      h.open_target aa9P hB hBK (h.isOpen_image_of_subset_source lP q4v) aa9O
  let j : source → K.space := fun x ↦ ⟨x, hKs.symm ▸ x.property⟩
  have hsplit (x : source) : (x : V1 × V2) ∈ L.space ∨ (x : V1 × V2) ∈ B := by
    by_cases hx : j x ∈ V
    · exact Or.inl (hVL (mem_image_of_mem Subtype.val hx))
    · exact Or.inr ⟨j x, hx, rfl⟩
  let value : unitInterval × source → V3 := fun z ↦
    (1 - (z.1 : ℝ)) • a z.2 + (z.1 : ℝ) • g z.2
  have q4x (t : unitInterval) (x : source) :
      value (t, x) ∈ segment ℝ (a x) (g x) := by
    exact ⟨1 - (t : ℝ), (t : ℝ), by linarith [t.property.2], t.property.1, by ring, rfl⟩
  have mTf (t : unitInterval) (x : source) (hx : (x : V1 × V2) ∈ L.space) :
      value (t, x) = a x := by
    change (1 - (t : ℝ)) • a x + (t : ℝ) • g x = a x
    rw [hfix hx, ← add_smul]
    simp
  have q4y (z : unitInterval × source) : value z ∈ shell h := by
    rcases hsplit z.2 with hx | hx
    · rw [mTf z.1 z.2 hx]
      exact ⟨coordinates z.2, dtY z.2.property, rfl⟩
    · exact image_mono aa9N (adh z.2 hx (q4x z.1 z.2))
  have aa9Q : Qf value := by
    have hac : Qf (fun x : source ↦ a x) :=
      (hKs ▸ ha).comp_continuous continuous_subtype_val (fun x ↦ x.property)
    have hgc : Qf (fun x : source ↦ g x) :=
      (hKs ▸ hg.continuousOn).comp_continuous continuous_subtype_val (fun x ↦ x.property)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hac.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hgc.comp continuous_snd))
  let H : C(unitInterval × source, shell h) :=
    ⟨fun z ↦ ⟨value z, q4y z⟩, aa9Q.subtype_mk _⟩
  have mTg (x : source) : value (1, x) = g x := by simp [value]
  have mTh (t : unitInterval) (x : source)
      (hx : (x : V1 × V2).1 ∈ sphere (0 : V1) 1) : value (t, x) = a x :=
    mTf t x (hVL (mem_image_of_mem Subtype.val (hZV (show j x ∈ Z from hx))))
  refine ⟨g, hKs ▸ hg, ?_, ?_, H, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact mTg ⟨x, hx⟩ ▸ q4y (1, ⟨x, hx⟩)
  · intro x hx
    let x' : source := ⟨x, sphere_subset_closedBall hx.1, hx.2⟩
    exact (mTg x').symm.trans (mTh 1 x' hx.1)
  · intro x
    apply Subtype.ext
    change value (0, x) = a x
    simp [value]
  · exact mTg
  · exact mTh
  · intro t x
    by_cases hx : (x : V1 × V2).1 ∈ sphere (0 : V1) 1
    · change h.symm (value (t, x)) ∈ _ ↔ _
      rw [mTh t x hx]
      exact toShell_old_boundary_iff h hsource x
    · have aa9R : value (t, x) ∈ h '' core := by
        rcases hsplit x with hxl | hxb
        · rw [mTf t x hxl]
          have bLi : ‖(x : V1 × V2).1‖ < 1 := lt_of_le_of_ne
            (mem_closedBall_zero_iff.mp x.property.1)
            (fun heq ↦ hx (mem_sphere_zero_iff_norm.mpr heq))
          exact ⟨coordinates x,
            ⟨mem_ball_zero_iff.mpr bLi, (dtY x.property).2⟩, rfl⟩
        · exact adh x hxb (q4x t x)
      obtain ⟨y, hy, erd⟩ := aa9R
      change h.symm (value (t, x)) ∈ _ ↔ _
      rw [← erd, h.left_inv (q4v hy)]
      simp only [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero, mem_prod,
        mem_univ, and_true]
      exact iff_of_false (fun hs ↦ (ne_of_lt (mem_ball_zero_iff.mp hy.1))
        (mem_sphere_zero_iff_norm.mp hs)) hx
end PoincareMT.aY.dO.afx
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem q4F :
    ∃ K A : SimplicialComplex ℝ (V1 × V2),
      K.faces.Finite ∧ A.faces.Finite ∧ K.space = source ∧
      A.space = sphere (0 : V1) 1 ×ˢ Q2 ∧ A.space ⊆ K.space ∧ K.space.Nonempty := by
  obtain ⟨K, hK, hKs⟩ := dIE
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨I, hI, hIs, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 1)
  let B := I.aVZ (closedBall (0 : V1) 1)
  have hB : B.faces.Finite := I.a8i _ hI
  have hBs : B.space = sphere (0 : V1) 1 := by
    rw [I.a8j isClosed_closedBall (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self zero_lt_one⟩) hIs,
      frontier_closedBall _ one_ne_zero]
  let J := aK2.aSn a7i
  have hJ : J.faces.Finite :=
    aK2.bew a7i
  have hJs : J.space = Q2 :=
    (aK2.a69 a7i).trans
      bD9
  obtain ⟨A, hA, hAs, _⟩ := B.bwJ J hB hJ
  have q4G : A.space = sphere (0 : V1) 1 ×ˢ Q2 := by rw [hAs, hBs, hJs]
  refine ⟨K, A, hK, hA, hKs, q4G, ?_, ?_⟩
  · rw [q4G, hKs]
    exact fun _ hx ↦ ⟨sphere_subset_closedBall hx.1, hx.2⟩
  · rw [hKs]
    exact ⟨(endpoint false, (ajf : V2)),
      sphere_subset_closedBall (aOb false), ajf.property⟩
end PoincareMT.aY.dO.afx
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V1 × V2)
theorem abfY {x : V} (hx : x ∈ source)
    (hxr : x.1 ∉ sphere (0 : V1) 1) :
    ∃ (H : Qa V V) (B : V →ₗ[ℝ] ℝ),
      x ∈ H.source ∧ H x = 0 ∧ B ≠ 0 ∧
      H.source ⊆ ball (0 : V1) 1 ×ˢ (univ : Set V2) ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      ∀ y ∈ H.source, y ∈ source ↔ B (H y) = 0 := by
  obtain ⟨G, B, hxG, hGx, hB, anu, f9S, _, lW⟩ :=
    keL hx.2
  have apn : x.1 ∈ ball (0 : V1) 1 := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx.1)
      (fun h ↦ hxr (mem_sphere_zero_iff_norm.mpr h))
  let a : V1 ≃ᴬ[ℝ] V1 := ContinuousAffineEquiv.constVAdd ℝ V1 (-x.1)
  let G' := a.toHomeomorph.toOpenPartialHomeomorph.prod G
  let H := G'.restrOpen (ball (0 : V1) 1 ×ˢ (univ : Set V2))
    (isOpen_ball.prod isOpen_univ)
  let ell : V →ₗ[ℝ] ℝ := B.comp (LinearMap.snd ℝ V1 V2)
  have hG' : G' ∈ jz V := fv5 _ _
    ⟨adV a.toContinuousAffineMap isOpen_univ,
      adV a.symm.toContinuousAffineMap isOpen_univ⟩
    ⟨anu, f9S⟩
  refine ⟨H, ell, ⟨⟨mem_univ _, hxG⟩, apn, mem_univ _⟩, ?_, ?_,
    fun _ hy ↦ hy.2, hG'.1.mono H.open_source (fun _ hy ↦ hy.1),
    hG'.2.mono H.open_target (fun _ hy ↦ hy.1), ?_⟩
  · change (-x.1 + x.1, G x.2) = (0, 0)
    rw [neg_add_cancel, hGx]
  · intro hell
    apply hB
    apply LinearMap.ext
    intro v
    have h := LinearMap.congr_fun hell ((0 : V1), v)
    exact h
  · intro y hy
    change y.1 ∈ closedBall (0 : V1) 1 ∧ y.2 ∈ sphere (0 : V2) 1 ↔
      B (G y.2) = 0
    exact (and_iff_right (ball_subset_closedBall hy.2.1)).trans (lW y.2 hy.1.2)
end PoincareMT.aY.dO.afx
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
theorem abe1 : interior source = ∅ := by
  change interior (closedBall (0 : V1) 1 ×ˢ sphere (0 : V2) 1) = ∅
  rw [interior_prod_eq, interior_sphere _ one_ne_zero, prod_empty]
theorem q7i (K : SimplicialComplex ℝ (V1 × V2))
    (hK : K.space = source) {a : Finset (V1 × V2)} (ha : a ∈ K.faces) : a.card ≤ 3 := by
  have hdim : Module.finrank ℝ (V1 × V2) = 3 := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun]
  have h := K.fsQ
    (hK ▸ abe1) ha
  rwa [hdim] at h
end PoincareMT.aY.dO.afx
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
open Classical in
theorem q6E (positive : Bool)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hne : K.space.Nonempty)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    ∃ C : SimplicialComplex ℝ (E × ℝ), C.faces.Finite ∧
      C.space = aU5 positive K.space ∧
      (∀ s ∈ C.faces, s.card ≤ 3) ∧ C.aiu = 1 ∧
      (∀ s ∈ K.faces, s.image (fun x : E ↦ (x, (0 : ℝ))) ∈ C.faces) ∧
      (∀ s ∈ C.faces, (∀ x ∈ s, x.2 = 0) →
        ∃ t ∈ K.faces, s = t.image (fun x : E ↦ (x, (0 : ℝ)))) ∧
      ∀ s, s ∈ C.faces ↔
        (∃ t ∈ K.faces, s = t.image (fun x : E ↦ (x, (0 : ℝ)))) ∨
        s = {(0, a6a positive)} ∨
        ∃ t ∈ K.faces, s = insert (0, a6a positive)
          (t.image (fun x : E ↦ (x, (0 : ℝ)))) := by
  classical
  let hf := K.wY (bQ5 (E := E))
  have hi : InjOn (bQ5 : E → E × ℝ) K.space :=
    fun x _ y _ hxy ↦ congrArg Prod.fst hxy
  let J := hf.afc hi
  have hJ : J.faces.Finite := hf.apx hi hK
  have hJs : J.space = bQ5 '' K.space := hf.akX hi
  have bWx : J.space.Nonempty := by rw [hJs]; exact hne.image _
  let ell : (E × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ E ℝ
  have hell (x : E × ℝ) (hx : x ∈ J.space) : ell x = 1 := by
    obtain ⟨y, hy, rfl⟩ := hJs.subset hx
    rfl
  let hlin := J.iMz ell one_ne_zero hell
  let hrad := ell.gQ0 one_ne_zero hell
  let B := J.aNl hlin hrad
  have hB : B.faces.Finite := SimplicialComplex.cU2 hJ hlin hrad
  have hBs : B.space = gU2 K.space := by
    rw [J.coL hlin hrad bWx, hJs]
    rfl
  have f7Q : ∀ s ∈ J.faces, s.card ≤ 2 := by
    intro s hs
    rw [hf.aq0 hi] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact Finset.card_image_le.trans (hdim t ht)
  have erQ : ∀ s ∈ B.faces, s.card ≤ 3 := by
    intro s hs
    have hs0 : (s.erase (0 : E × ℝ)).card ≤ 2 := by
      rcases hs.2 with hs | hs
      · rw [hs]; simp
      · exact f7Q _ hs
    by_cases hz : (0 : E × ℝ) ∈ s
    · rw [Finset.card_erase_of_mem hz] at hs0
      have hpos := Finset.card_pos.mpr hs.1
      omega
    · rw [Finset.erase_eq_of_notMem hz] at hs0
      omega
  let hg := B.wY (dur (E := E) positive)
  let C := hg.afc (mVB positive).injOn
  have etq (x : E) : dur positive (bQ5 x) = (x, (0 : ℝ)) := by
    apply Prod.ext
    · rfl
    · change a6a positive - a6a positive * 1 = 0
      ring
  refine ⟨C, hg.apx _ hB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg.akX, hBs]
    rfl
  · intro s hs
    rw [hg.aq0] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact Finset.card_image_le.trans (erQ t ht)
  · rw [hg.f9E]
    exact J.abdF hlin hrad hJ f7Q
  · intro s hs
    rw [hg.aq0]
    have hsJ : s.image bQ5 ∈ J.faces := by
      rw [hf.aq0]
      exact ⟨s, hs, rfl⟩
    refine ⟨s.image bQ5, J.dhh hlin hrad hsJ, ?_⟩
    simp only [Finset.image_image]
    apply Finset.image_congr
    intro x hx
    exact etq x
  · intro s hs adH
    rw [hg.aq0] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have hzero : (0 : E × ℝ) ∉ t := by
      intro hz
      have hp := adH (dur positive 0) (Finset.mem_image_of_mem _ hz)
      change a6a positive - a6a positive * 0 = 0 at hp
      cases positive <;> norm_num [a6a] at hp
    have htJ : t ∈ J.faces := by
      have q7 := ht.2
      rw [Finset.erase_eq_of_notMem hzero] at q7
      exact q7.resolve_left ht.1.ne_empty
    rw [hf.aq0] at htJ
    obtain ⟨u, hu, rfl⟩ := htJ
    refine ⟨u, hu, ?_⟩
    simp only [Finset.image_image]
    apply Finset.image_congr
    intro x hx
    exact etq x
  · intro s
    have hzero : dur positive (0 : E × ℝ) = (0, a6a positive) := by
      apply Prod.ext
      · rfl
      · change a6a positive - a6a positive * 0 = a6a positive
        ring
    have hbase (t : Finset E) :
        (t.image bQ5).image (dur positive) =
          t.image (fun x : E ↦ (x, (0 : ℝ))) := by
      simp only [Finset.image_image]
      exact Finset.image_congr (fun x _ ↦ etq x)
    rw [hg.aq0]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases (J.abdG hlin hrad t).mp ht with ht | rfl | ⟨u, hu, rfl⟩
      · rw [hf.aq0] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        exact Or.inl ⟨u, hu, hbase u⟩
      · exact Or.inr (Or.inl (by simp only [Finset.image_singleton, hzero]))
      · rw [hf.aq0] at hu
        obtain ⟨a, ha, rfl⟩ := hu
        exact Or.inr (Or.inr ⟨a, ha, by simp only [Finset.image_insert, hzero, hbase]⟩)
    · rintro (⟨t, ht, rfl⟩ | rfl | ⟨t, ht, rfl⟩)
      · refine ⟨t.image bQ5, J.dhh hlin hrad ?_, hbase t⟩
        change t.image bQ5 ∈ (hf.afc hi).faces
        rw [hf.aq0]
        exact ⟨t, ht, rfl⟩
      · exact ⟨{0}, J.dJm hlin hrad, by
          simp only [Finset.image_singleton, hzero]⟩
      · refine ⟨insert 0 (t.image bQ5),
          SimplicialComplex.e29 hlin hrad ?_, ?_⟩
        · rw [hf.aq0]
          exact ⟨t, ht, rfl⟩
        · simp only [Finset.image_insert, hzero, hbase]
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
namespace dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1
theorem gVp {m n : ℕ}
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hI : I.vH) (b71 : Function.Injective I)
    (bh7 : P.boundary ℝ ⊆ ball 0 1)
    (ake : closure I.inside ⊆ P.inside) :
    (closure I.inside ∪ (closure P.inside \ I.inside)) ∪ (D \ P.inside) = D ∧
      closure I.inside ∩ (closure P.inside \ I.inside) = I.boundary ℝ ∧
      (closure P.inside \ I.inside) ∩ (D \ P.inside) = P.boundary ℝ ∧
      Disjoint (closure I.inside) (D \ P.inside) ∧
      IsClosed (closure P.inside \ I.inside) ∧ IsClosed (D \ P.inside) ∧
      R ⊆ D \ P.inside := by
  obtain ⟨_, hiP, hfP, hPD⟩ := cET P
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP amM (convex_ball _ _) bh7
  obtain ⟨_, hiI, hfI, _⟩ := cET I
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hI b71 convex_univ (subset_univ _)
  have hIo : IsOpen I.inside := hiI ▸ isOpen_interior
  have hPo : IsOpen P.inside := hiP ▸ isOpen_interior
  have hIbd : closure I.inside \ I.inside = I.boundary ℝ := by
    rw [← hfI, frontier, isClosed_closure.closure_eq, hiI]
  have mXI : closure P.inside \ P.inside = P.boundary ℝ := by
    rw [← hfP, frontier, isClosed_closure.closure_eq, hiP]
  have hIP : closure I.inside ⊆ closure P.inside := ake.trans subset_closure
  refine ⟨?_, ?_, ?_, ?_, isClosed_closure.sdiff hIo,
    isClosed_closedBall.sdiff hPo, ?_⟩
  · apply Subset.antisymm
    · exact union_subset (union_subset (hIP.trans (hPD.trans ball_subset_closedBall))
        (sdiff_subset.trans (hPD.trans ball_subset_closedBall))) sdiff_subset
    · intro x hx
      by_cases hxP : x ∈ P.inside
      · by_cases hxI : x ∈ I.inside
        · exact Or.inl (Or.inl (subset_closure hxI))
        · exact Or.inl (Or.inr ⟨subset_closure hxP, hxI⟩)
      · exact Or.inr ⟨hx, hxP⟩
  · rw [← hIbd]
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hIP hx.1, hx.2⟩⟩
  · rw [← mXI]
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2.2⟩
    · intro hx
      exact ⟨⟨hx.1, fun hi => hx.2 (ake (subset_closure hi))⟩,
        hPD.trans ball_subset_closedBall hx.1, hx.2⟩
  · exact Set.disjoint_left.mpr fun _ hx hy => hy.2 (ake hx)
  · intro x hx
    exact ⟨sphere_subset_closedBall hx, fun hp => (ne_of_lt (hPD (subset_closure hp))) hx⟩
theorem abiG {m n k : ℕ}
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3)) (Q : Polygon V2 (k + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hI : I.vH) (b71 : Function.Injective I)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (bh7 : P.boundary ℝ ⊆ ball 0 1) (e3q : I.boundary ℝ ⊆ ball 0 1)
    (cpM : Q.boundary ℝ ⊆ ball 0 1)
    (hIP : closure I.inside ⊆ P.inside) (hQI : closure Q.inside ⊆ I.inside)
    (eb : Q.boundary ℝ ≃ₜ I.boundary ℝ) (heb : eb.f8) :
    ∃ (H : closure Q.inside ≃ₜ closure I.inside) (j : V2 → V2),
      H.f8 ∧ fF j (closure Q.inside) ∧
      (∀ x : closure Q.inside, j x = (H x : V2)) ∧
      (∀ x : Q.boundary ℝ, j x = (eb x : V2)) ∧
      j '' closure Q.inside = closure I.inside ∧
      (j '' closure Q.inside ∪ (closure P.inside \ I.inside)) ∪ (D \ P.inside) = D ∧
      j '' closure Q.inside ∩ (closure P.inside \ I.inside) = I.boundary ℝ ∧
      (closure P.inside \ I.inside) ∩ (D \ P.inside) = P.boundary ℝ ∧
      Disjoint (j '' closure Q.inside) (D \ P.inside) ∧
      c8 V2 D R := by
  obtain ⟨H, j, hH, hj, hjH, _, himage, hjb, _⟩ :=
    abh8 I Q hI b71 hQ aOO e3q cpM hQI eb heb
  obtain ⟨hcover, hinner, o9, hdis, _⟩ :=
    gVp P I hP amM hI b71 bh7 hIP
  refine ⟨H, j, hH, hj, hjH, hjb, himage, ?_, ?_, o9, ?_, arl⟩
  · simpa only [himage] using hcover
  · simpa only [himage] using hinner
  · simpa only [himage] using hdis
end dO
end
section
open Set Geometry
namespace dO
theorem iUp
    {V E F : Type*} [Qb V] [Qc ℝ V] [FiniteDimensional ℝ V]
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qc ℝ F] [FiniteDimensional ℝ F]
    {S B : Set E} {T C : Set F}
    (hS : c8 V S B) (hT : c8 V T C)
    (H : S ≃ₜ T) (hH : H.f8) (x : S) :
    (H x : F) ∈ C ↔ (x : E) ∈ B := by
  obtain ⟨f, hf, aeh⟩ := hH
  have hi : InjOn f S := by
    intro y hy z hz he
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((aeh ⟨y, hy⟩).trans (he.trans (aeh ⟨z, hz⟩).symm))))
  have him : f '' S = T := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← aeh ⟨z, hz⟩]
      exact (H ⟨z, hz⟩).property
    · intro hy
      exact ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property,
        (aeh _).symm.trans (congrArg Subtype.val (H.apply_symm_apply _))⟩
  have hb := hS.image hf hi
  rw [him] at hb
  have fq : f '' B = C := hb.fus hT
  rw [aeh, ← fq]
  constructor
  · rintro ⟨y, hy, he⟩
    exact hi (hS.1 hy) x.property he ▸ hy
  · intro hx
    exact mem_image_of_mem f hx
end dO
end
section
open Set Metric Geometry
open scoped unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem aa3x
    {E X : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qg E] [Qd X] (K : SimplicialComplex ℝ E)
    {v : K.vertices} (w : K.lJ.pZ.Walk v v)
    {n : ℕ} (P : Polygon E (n + 3)) (hlen : n + 3 = w.length)
    (aeu : ∀ i : Fin (n + 3), P i = (w.getVert i.val : E))
    (hbase : P 0 = (v : E)) (hP : P.vH)
    (hinj : Function.Injective P) (hsub : P.boundary ℝ ⊆ K.space)
    {b : Set E} (hb : c8 (ℝ × ℝ) b (P.boundary ℝ))
    (mark : C(K.space, X)) {base : X}
    (p : Path base (mark ⟨v, K.vertices_subset_space v.property⟩))
    (J : Subgroup (FundamentalGroup X base))
    (abY : p.auX ((K.bBq w).map mark.continuous) ∉ J) :
    ∃ (e : Q ≃ₜ P.boundary ℝ) (d : V2 → E) (rim : C(Q, X))
      (p' : Path base (rim ajf)),
      e.f8 ∧ fF d D ∧
      Topology.IsEmbedding (fun x : D => d x) ∧ d '' D = b ∧
      (∀ x : Q, d x = (e x : E)) ∧
      (∀ x : D, d x ∈ P.boundary ℝ ↔ (x : V2) ∈ Q) ∧
      (∀ x : Q, rim x = mark ⟨e x, hsub (e x).property⟩) ∧
      (∀ t, p' t = p t) ∧ p'.auX (acZ.map rim.continuous) ∉ J := by
  obtain ⟨e, d, he, hd, hemb, himage, lW, hiff, he0, oA⟩ :=
    aa3L P hP hinj hb
  let incl : C(P.boundary ℝ, K.space) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  let rim : C(Q, X) := mark.comp (incl.comp ⟨e, e.continuous⟩)
  have hq0 : rim ajf = mark ⟨v, K.vertices_subset_space v.property⟩ :=
    congrArg mark (Subtype.ext (he0.trans hbase))
  let p' : Path base (rim ajf) := p.cast rfl hq0
  have heq0 : e ajf = (⟨P 0, P.aWK 0⟩ : P.boundary ℝ) :=
    Subtype.ext he0
  let sigma := (acZ.map e.continuous).cast heq0.symm heq0.symm
  have oO : sigma.Homotopic P.e1F :=
    P.q1C sigma (fun i u s hs => oA i u s hs)
  have bap := K.iPq
    w P hlen aeu hbase hsub
  have hmarked := (((oO.map incl).pathCast
    (Subtype.ext hbase.symm) (Subtype.ext hbase.symm)).trans bap).map mark
  have aM0 : ((acZ.map rim.continuous).cast hq0.symm hq0.symm).Homotopic
      ((K.bBq w).map mark.continuous) := hmarked
  have alR : p'.auX (acZ.map rim.continuous) =
      p.auX ((K.bBq w).map mark.continuous) :=
    Path.Homotopic.Quotient.eq.mpr
      (((Path.Homotopic.refl p).hcomp aM0).hcomp (Path.Homotopic.refl p.symm))
  refine ⟨e, d, rim, p', he, hd, hemb, himage, lW, hiff,
    fun _ => rfl, fun _ => rfl, ?_⟩
  rw [alR]
  exact abY
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E G ι : Type*} [Qd M] [T2Space M]
  [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qb G] [Qc ℝ G] [FiniteDimensional ℝ G]
theorem egO
    (e : ι → Qa M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {F : M → G} (hFc : Qf F)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    {N : Set M} (hN : Qe N) (hinj : InjOn F N)
    (fq : ∀ x ∈ frontier N,
      ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : Qa M E),
        psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y)) :
    ∃ (K L : SimplicialComplex ℝ G) (H : N ≃ₜ K.space),
      K.faces.Finite ∧ L ≤ K ∧ L.faces.Finite ∧
      K.space = F '' N ∧ L.space = F '' frontier N ∧
      (∀ x : N, (H x : G) = F x) ∧
      ∀ x : N, (H x : G) ∈ L.space ↔ (x : M) ∈ frontier N := by
  obtain ⟨K, L, hK, hL, hKs, hLs⟩ :=
    aa2N e hcover hF hN hinj fq
  have hLK : L.space ⊆ K.space := by
    rw [hLs, hKs]
    exact image_mono hN.isClosed.frontier_subset
  obtain ⟨R, S, hR, hRK, hSR, hSL⟩ :=
    K.eCd L hK hL hLK
  have hRs : R.space = F '' N := hRK.aaN.trans hKs
  have hSs : S.space = F '' frontier N := hSL.trans hLs
  let : CompactSpace N := isCompact_iff_compactSpace.mp hN
  let H0 : N ≃ₜ F '' N := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn F N hinj)
    ((hFc.comp continuous_subtype_val).subtype_mk _)
  let H : N ≃ₜ R.space := H0.trans (Homeomorph.setCongr hRs.symm)
  have hHF (x : N) : (H x : G) = F x := rfl
  refine ⟨R, S, H, hR, hSR, hR.subset hSR, hRs, hSs, hHF, ?_⟩
  intro x
  rw [hHF, hSs]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact hinj (hN.isClosed.frontier_subset hy) x.property hyx ▸ hy
  · exact fun hx => mem_image_of_mem F hx
theorem dXB [Qh M]
    (e : ι → Qa M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {N : Set M} (hN : Qe N)
    (fq : ∀ x ∈ frontier N,
      ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : Qa M E),
        psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y)) :
    ∃ (s : Finset N) (F : M → (s → ℝ × E))
      (K L : SimplicialComplex ℝ (s → ℝ × E)) (H : N ≃ₜ K.space),
      Qf F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧ L ≤ K ∧ L.faces.Finite ∧
      K.space = F '' N ∧ L.space = F '' frontier N ∧
      (∀ x : N, (H x : (s → ℝ × E)) = F x) ∧
      (∀ x : N, (H x : (s → ℝ × E)) ∈ L.space ↔ (x : M) ∈ frontier N) ∧
      ∀ x ∈ N, ∃ (i : ι) (V : Set M) (a : (s → ℝ × E) →ᴬ[ℝ] E),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  obtain ⟨s, F, C, J, H, _, hNC, _, _, hFc, akw, hHF, r8⟩ :=
    dgH e lV hcover hN isOpen_univ (subset_univ _)
  have awv : InjOn F C := by
    intro x hx y hy hxy
    have he : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((hHF ⟨x, hx⟩).trans (hxy.trans (hHF ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective he)
  obtain ⟨K, L, T, hK, hLK, hL, hKs, hLs, hTF, hbound⟩ :=
    egO e hcover hFc akw hN
      (awv.mono (hNC.trans interior_subset)) fq
  exact ⟨s, F, K, L, T, hFc, akw, hK, hLK, hL, hKs, hLs, hTF, hbound,
    fun x hx => r8 x (interior_subset (hNC hx))⟩
end OpenPartialHomeomorph
end
section
open Set
open scoped unitInterval
namespace Path
variable {E : Type*} [Qd E]
def gTR (s : Set E) (f : ℝ → E)
    (hc : Qj f (Icc (0 : ℝ) 1))
    (hm : MapsTo f (Icc (0 : ℝ) 1) s) :
    Path (⟨f 0, hm ⟨le_rfl, zero_le_one⟩⟩ : s)
      ⟨f 1, hm ⟨zero_le_one, le_rfl⟩⟩ where
  toFun t := ⟨f t, hm t.property⟩
  continuous_toFun :=
    (hc.comp_continuous continuous_subtype_val (fun t => t.property)).subtype_mk _
  source' := rfl
  target' := rfl
end Path
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E] [Qg E]
  (K : SimplicialComplex ℝ E)
private theorem ablc {a b c d : K.vertices}
    (w : K.lJ.pZ.Walk a b) (ha : a = c) (hb : b = d) :
    K.bBq (w.copy ha hb) =
      (K.bBq w).cast
        (congrArg (fun x : K.vertices =>
          (⟨x, K.vertices_subset_space x.property⟩ : K.space)) ha.symm)
        (congrArg (fun x : K.vertices =>
          (⟨x, K.vertices_subset_space x.property⟩ : K.space)) hb.symm) := by
  subst c
  subst d
  rfl
theorem aa3c
    (hK : K.faces.Finite) (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    (f : ℝ → E) (hc : Qj f (Icc (0 : ℝ) 1))
    (hm : MapsTo f (Icc (0 : ℝ) 1) K.space)
    (hzero : f 0 ∈ K.vertices) (hone : f 1 ∈ K.vertices)
    {n : ℕ} (t : Fin (n + 2) → ℝ) (ht : StrictMono t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (n + 1)) = 1)
    (hv : ∀ i, f (t i) ∈ K.vertices)
    (oA : ∀ i : Fin (n + 1), ∃ A : ℝ →ᴬ[ℝ] E,
      EqOn f A (Icc (t i.castSucc) (t i.succ))) :
    ∃ w : K.lJ.pZ.Walk ⟨f 0, hzero⟩ ⟨f 1, hone⟩,
      (K.bBq w).Homotopic (Path.gTR K.space f hc hm) := by
  classical
  have u7 (i : Fin (n + 2)) : t i ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [← ht0]
      exact ht.monotone (Fin.zero_le i)
    · rw [← ht1]
      exact ht.monotone (Fin.le_last i)
  let τ : Fin (n + 2) → unitInterval := fun i => ⟨t i, u7 i⟩
  let r : Fin (n + 2) → K.vertices := fun i => ⟨f (t i), hv i⟩
  let j : K.vertices → K.space := fun x => ⟨x, K.vertices_subset_space x.property⟩
  let p := Path.gTR K.space f hc hm
  have aqP (i : Fin (n + 1)) :
      ∃ w : K.lJ.pZ.Walk (r i.castSucc) (r i.succ),
        (K.bBq w).Homotopic (p.subpath (τ i.castSucc) (τ i.succ)) := by
    obtain ⟨A, hA⟩ := oA i
    have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
    have hlocal : Icc (t i.castSucc) (t i.succ) ⊆ Icc (0 : ℝ) 1 := fun x hx =>
      ⟨(u7 _).1.trans hx.1, hx.2.trans (u7 _).2⟩
    have hAm : MapsTo A (Icc (t i.castSucc) (t i.succ)) K.space := fun x hx =>
      hA hx ▸ hm (hlocal hx)
    apply K.abhW hK hdim A hlt hAm
      (a := r i.castSucc) (b := r i.succ)
      (hA (left_mem_Icc.mpr hlt.le)) (hA (right_mem_Icc.mpr hlt.le))
      (p.subpath (τ i.castSucc) (τ i.succ))
    intro z
    have hz : ((Icc.convexComb (τ i.castSucc) (τ i.succ) z : unitInterval) : ℝ) ∈
        Icc (t i.castSucc) (t i.succ) :=
      (convex_Icc (t i.castSucc) (t i.succ))
        (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)
        (sub_nonneg.mpr z.property.2) z.property.1 (sub_add_cancel _ _)
    change f (Icc.convexComb (τ i.castSucc) (τ i.succ) z : ℝ) ∈ _
    rw [hA hz]
    have himage := image_segment ℝ A.toAffineMap (t i.castSucc) (t i.succ)
    rw [segment_eq_Icc hlt.le] at himage
    exact himage.subset (mem_image_of_mem A hz)
  choose w hw using aqP
  let W := SimpleGraph.Walk.dJv r w
  have hreal : (K.bBq W).Homotopic
      (Path.concat (j ∘ r) (fun i => K.bBq (w i))) :=
    Path.Homotopic.Quotient.eq.mp
      (SimpleGraph.Walk.mXu j (fun h => K.cVS h) r w)
  have bPs := Path.Homotopic.concat_hcomp (p ∘ τ)
    (fun i => K.bBq (w i))
    (fun i => p.subpath (τ i.castSucc) (τ i.succ)) hw
  have c21 : (K.bBq W).Homotopic
      (p.subpath (τ 0) (τ (Fin.last (n + 1)))) :=
    hreal.trans (bPs.trans (Path.Homotopic.concat_subpath p τ))
  have hr0 : r 0 = ⟨f 0, hzero⟩ := Subtype.ext (congrArg f ht0)
  have hr1 : r (Fin.last (n + 1)) = ⟨f 1, hone⟩ := Subtype.ext (congrArg f ht1)
  refine ⟨W.copy hr0 hr1, ?_⟩
  rw [K.ablc W hr0 hr1]
  have hfinal := c21.pathCast (congrArg j hr0.symm) (congrArg j hr1.symm)
  have heq : (p.subpath (τ 0) (τ (Fin.last (n + 1)))).cast
      (congrArg j hr0.symm) (congrArg j hr1.symm) = p := by
    apply Path.ext
    funext z
    change p (Icc.convexComb (τ 0) (τ (Fin.last (n + 1))) z) = p z
    have hτ0 : τ 0 = 0 := Subtype.ext ht0
    have hτ1 : τ (Fin.last (n + 1)) = 1 := Subtype.ext ht1
    rw [hτ0, hτ1]
    simp
  erw [heq] at hfinal
  exact hfinal
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aa0s
    (L : Submodule ℤ V2) {α : Type*}
    {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
    {h : Qa (V1 × V2) V3}
    (retained : aQR (Fin 1) (Fin 2) L e h)
    {x : V1 × V2} (hx : x ∈ eCC) :
    awr (Fin 1) (Fin 2) L x ∈
        bD1 (Fin 1) (Fin 2) L 2 \
          bD1 (Fin 1) (Fin 2) L 1 ∧
      awr (Fin 1) (Fin 2) L x ∈
        awr (Fin 1) (Fin 2) L ''
          (closedBall (0 : V1) 1 ×ˢ ball (0 : V2) 2) := by
  refine ⟨⟨⟨x, f79 hx, rfl⟩, ?_⟩,
    ⟨x, ⟨hx.1, mem_ball_zero_iff.mpr hx.2.2⟩, rfl⟩⟩
  rintro ⟨y, hy, heq⟩
  have hy2 : y ∈ closedBall (0 : V1) 1 ×ˢ closedBall (0 : V2) 2 :=
    ⟨hy.1, closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) hy.2⟩
  have hxy := retained.cEw hy2 (f79 hx) heq
  have hn : ‖x.2‖ ≤ 1 := mem_closedBall_zero_iff.mp (hxy ▸ hy.2)
  exact (not_lt_of_ge hn) hx.2.1
theorem aa0t
    (L : Submodule ℤ V2) [Ql L] {α : Type*}
    (e : α → Qa (lY (Fin 1) (Fin 2) L) V3)
    (he : j3 e (p7 (Fin 1) (Fin 2) L))
    (h : Qa (V1 × V2) V3)
    (retained : aQR (Fin 1) (Fin 2) L e h)
    (k : (V1 × V2) → aIU L retained)
    (hk : e5
      (fun _ : Unit ↦ (aIU L retained).openPartialHomeomorphSubtypeCoe
        (b7R L retained)) k source)
    (hki : Topology.IsEmbedding (fun x : source ↦ k x))
    (aOh : MapsTo k source (aNW L retained))
    (hkb : ∀ x ∈ sphere (0 : V1) 1 ×ˢ sphere (0 : V2) 1,
      (k x : V3) = h (coordinates x))
    (bbt : ∀ x : source, k x ∈ frontier (aNW L retained) ↔
      x.val.1 ∈ sphere (0 : V1) 1) :
    ∃ T : dID L e,
      (∀ x, T.map x = (e retained.index).symm (k x : V3)) ∧
      Qe T.surface := by
  classical
  let f : (V1 × V2) → V3 := fun x ↦ k x
  obtain ⟨K, hK, hKs⟩ := dIE
  have hf : fF f source := by
    rw [← hKs]
    exact (hKs ▸ hk).dIF
      (kg9 L retained he).compatible K hK () (fun _ _ ↦ mem_univ _)
  let A : Set V3 := range (fun x : source ↦ f x)
  have hfi : Topology.IsEmbedding (fun x : source ↦ f x) :=
    Topology.IsEmbedding.subtypeVal.comp hki
  let p : source ≃ₜ A := hfi.toHomeomorph
  have hAt : A ⊆ (e retained.index).target := by
    rintro z ⟨x, rfl⟩
    exact iQz L retained (k x).property
  let q := (e retained.index).symm.homeomorphOfImageSubsetSource hAt rfl
  let b := p.trans q
  let j := (e retained.index).symm ∘ f
  have hj : e5 e j source := by
    rw [← hKs]
    exact cwN K hK (hKs ▸ hf) retained.index
      (fun x _ ↦ iQz L retained (k x).property)
  have auI (y) (hy : y ∈ (e retained.index).symm '' A) :
      y ∈ bD1 (Fin 1) (Fin 2) L 2 \
          bD1 (Fin 1) (Fin 2) L 1 ∧
        y ∈ awr (Fin 1) (Fin 2) L ''
          (closedBall (0 : V1) 1 ×ˢ ball (0 : V2) 2) := by
    obtain ⟨z, ⟨x, rfl⟩, rfl⟩ := hy
    have hx : (k x : V3) ∈ shell h := by
      rw [← q0j L retained]
      exact ⟨k x, aOh x.property, rfl⟩
    obtain ⟨u, hu, hue⟩ := hx
    dsimp only [f]
    rw [← hue, gTw L retained hu]
    exact aa0s L retained hu
  refine ⟨{
    surface := (e retained.index).symm '' A
    parametrization := b
    map := j
    map_eq := fun _ ↦ rfl
    afd := hj
    inside := fun y hy ↦ (auI y hy).1
    iQw := fun y hy ↦ (auI y hy).2
    brW := ?_
    e16 := ?_
  }, fun _ ↦ rfl, ?_⟩
  · intro x hx
    change (e retained.index).symm (k x : V3) = _
    rw [hkb x hx, gTw L retained
      (dtY ⟨sphere_subset_closedBall hx.1, hx.2⟩)]
    rfl
  · intro x
    change (e retained.index).symm (k x : V3) ∈
      frontier (p7 (Fin 1) (Fin 2) L) ↔ _
    rw [← bbt x]
    rw [show frontier (aNW L retained) =
      {z : aIU L retained | (e retained.index).symm (z : V3) ∈
        frontier (p7 (Fin 1) (Fin 2) L)} from
      kha (e retained.index) (aIU L retained)
        (b7R L retained) (iQz L retained) _]
    rfl
  · have : CompactSpace source :=
      isCompact_iff_compactSpace.mp
        ((isCompact_closedBall (0 : V1) 1).prod (isCompact_sphere (0 : V2) 1))
    let : CompactSpace ((e retained.index).symm '' A) := b.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
end PoincareMT.aY.dO.afx
end
section
open Set Geometry
open scoped BigOperators
namespace OpenPartialHomeomorph
variable {M E ι : Type*} [Qd M] [T2Space M]
  [Qh M] [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem klA
    (e : ι → Qa M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ y : M, ∃ i, y ∈ (e i).source)
    {R A : Set M} (hA : Qe A) (hAR : A ⊆ R)
    (fq : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : Qa M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (r : M → ℝ) (W : Set M), IsOpen W ∧ A ⊆ W ∧ Qf r ∧
      (∀ i, k7 (r ∘ (e i).symm) (e i).target) ∧
      (∀ y ∈ R, 0 ≤ r y) ∧ (∀ y, y ∉ R → r y ≤ 0) ∧
      (∀ y ∈ frontier R, r y = 0) ∧
      ∀ y ∈ W, (y ∈ R ↔ 0 ≤ r y) ∧
        (y ∈ frontier R ↔ r y = 0) ∧ (y ∈ interior R ↔ 0 < r y) := by
  classical
  have aPN (x : A) :
      ∃ (g : M → ℝ) (V : Set M), IsOpen V ∧ (x : M) ∈ V ∧ Qf g ∧
        (∀ i, k7 (g ∘ (e i).symm) (e i).target) ∧
        (∀ y ∈ R, 0 ≤ g y) ∧ (∀ y, y ∉ R → g y ≤ 0) ∧
        (∀ y ∈ frontier R, g y = 0) ∧
        (∀ y ∈ V, y ∈ interior R → 0 < g y) ∧
        ∀ y ∈ V, y ∉ R → g y < 0 := by
    by_cases hx : (x : M) ∈ interior R
    · obtain ⟨w, C, V, _, hCR, hV, hxV, hwc, hwu, cl4, ara, blT⟩ :=
        gUe e lV hcover
          isCompact_singleton isOpen_interior (singleton_subset_iff.mpr hx)
      have hVC : V ⊆ C := by
        intro y hy
        by_contra hyC
        exact one_ne_zero ((cl4 hy).symm.trans (ara y hyC))
      refine ⟨w, V, hV, hxV (mem_singleton (x : M)), hwc, blT,
        fun y _ => (hwu y).1, ?_, ?_, ?_, ?_⟩
      · intro y hyR
        exact (ara y (fun hyC => hyR (interior_subset (hCR hyC)))).le
      · intro y hyR
        exact ara y (fun hyC =>
          disjoint_left.mp disjoint_interior_frontier (hCR hyC) hyR)
      · intro y hyV _
        rw [cl4 hyV]
        norm_num
      · intro y hyV hyR
        exact (hyR (interior_subset (hCR (hVC hyV)))).elim
    · have ag8 : (x : M) ∈ frontier R :=
        (mem_frontier_iff_notMem_interior (hAR x.property)).mpr hx
      obtain ⟨ell, v, B, hnorm, hxB, _, aXD, hBR⟩ := fq x ag8
      exact abhz e lV hcover B ell v hnorm
        aXD hBR hxB
  choose g V hV hxV hgc abw hnonneg atw hzero hpos hneg using aPN
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover V hV
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let W : Set M := ⋃ a ∈ s, V a
  let r : M → ℝ := fun y => ∑ a ∈ s, g a y
  have gaZ (y : M) (hy : y ∈ R) : 0 ≤ r y :=
    Finset.sum_nonneg (fun a _ => hnonneg a y hy)
  have abqs (y : M) (hy : y ∉ R) : r y ≤ 0 :=
    Finset.sum_nonpos (fun a _ => atw a y hy)
  have bBO (y : M) (hy : y ∈ frontier R) : r y = 0 :=
    Finset.sum_eq_zero (fun a _ => hzero a y hy)
  have hrpos (y : M) (hyW : y ∈ W) (hyR : y ∈ interior R) : 0 < r y := by
    obtain ⟨a, ha, hyV⟩ := mem_iUnion₂.mp hyW
    have h := Finset.sum_lt_sum (fun b (_ : b ∈ s) => hnonneg b y (interior_subset hyR))
      ⟨a, ha, hpos a y hyV hyR⟩
    simpa only [Finset.sum_const_zero] using h
  have fl8 (y : M) (hyW : y ∈ W) (hyR : y ∉ R) : r y < 0 := by
    obtain ⟨a, ha, hyV⟩ := mem_iUnion₂.mp hyW
    have h := Finset.sum_lt_sum (fun b (_ : b ∈ s) => atw b y hyR)
      ⟨a, ha, hneg a y hyV hyR⟩
    simpa only [Finset.sum_const_zero] using h
  refine ⟨r, W, isOpen_iUnion (fun a => isOpen_iUnion (fun _ => hV a)), hs,
    continuous_finsetSum s (fun a _ => hgc a), ?_, gaZ, abqs, bBO, ?_⟩
  · intro i
    exact mPZ s (e i).open_target
      (fun a => g a ∘ (e i).symm) (fun a _ => abw a i)
  · intro y hyW
    have j8 : y ∈ R ↔ 0 ≤ r y := by
      refine ⟨gaZ y, ?_⟩
      intro hy
      by_contra hyR
      exact (not_le_of_gt (fl8 y hyW hyR)) hy
    refine ⟨j8, ⟨bBO y, ?_⟩, ⟨hrpos y hyW, ?_⟩⟩
    · intro hyzero
      have hyR := j8.mpr hyzero.symm.le
      apply (mem_frontier_iff_notMem_interior hyR).mpr
      intro aB5
      exact (ne_of_gt (hrpos y hyW aB5)) hyzero
    · intro hypos
      have hyR := j8.mpr hypos.le
      apply (mem_interior_iff_notMem_frontier hyR).mpr
      intro auv
      exact (ne_of_gt hypos) (bBO y auv)
theorem q0B
    (e : ι → Qa M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ y : M, ∃ i, y ∈ (e i).source)
    {R A : Set M} (hA : Qe A) (hAR : A ⊆ R)
    (fq : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : Qa M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (r : M → ℝ) (W : Set M), IsOpen W ∧ A ⊆ W ∧ Qf r ∧
      (∀ i, k7 (r ∘ (e i).symm) (e i).target) ∧
      ∀ y ∈ W, (y ∈ R ↔ 0 ≤ r y) ∧
        (y ∈ frontier R ↔ r y = 0) ∧ (y ∈ interior R ↔ 0 < r y) := by
  obtain ⟨r, W, hW, hAW, hr, aYp, _, _, _, hsign⟩ :=
    klA e lV hcover hA hAR fq
  exact ⟨r, W, hW, hAW, hr, aYp, hsign⟩
end OpenPartialHomeomorph
end
section
open Set AffineMap alF
namespace ContinuousAffineEquiv
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem ac1H
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) {a b : E} (hab : a ≠ b)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hf0 : f 0 = lineMap a b t)
    {r : ℝ} (hr : 0 < r)
    (yI : ∀ x ∈ box r, f x ∈ lineMap a b '' Icc t 1 →
      x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2) :
    (f.symm a).1.1 = 0 ∧ (f.symm a).2 = 0 ∧
      (f.symm b).1.1 = 0 ∧ (f.symm b).2 = 0 ∧
      (f.symm a).1.2 < 0 ∧ 0 < (f.symm b).1.2 ∧
      0 < (f.symm b).1.2 - (f.symm a).1.2 := by
  have hzero : f.symm (lineMap a b t) = 0 := by
    rw [← hf0, f.symm_apply_apply]
  let V : Set ℝ := (fun u => f.symm (lineMap a b u)) ⁻¹' interior (box r)
  have hV : IsOpen V := isOpen_interior.preimage
    (f.symm.continuous.comp (ContinuousAffineMap.lineMap a b).continuous)
  have htV : t ∈ V := by
    change f.symm (lineMap a b t) ∈ interior (box r)
    rw [hzero]
    exact fxO hr
  have bWK : t ∈ closure (Ioo t 1) := by
    rw [closure_Ioo ht.2.ne]
    exact ⟨le_rfl, ht.2.le⟩
  obtain ⟨u, huV, hu⟩ := mem_closure_iff.mp bWK V hV htV
  have huB : f.symm (lineMap a b u) ∈ box r := interior_subset huV
  have mJ := yI (f.symm (lineMap a b u)) huB
    (by rw [f.apply_symm_apply]; exact ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩)
  have hne : f.symm (lineMap a b u) ≠ 0 := by
    intro h
    have heq : lineMap a b u = lineMap a b t := by
      calc
        lineMap a b u = f (f.symm (lineMap a b u)) := (f.apply_symm_apply _).symm
        _ = f 0 := congrArg f h
        _ = lineMap a b t := hf0
    exact hu.1.ne' (lineMap_injective ℝ hab heq)
  have mo : 0 < (f.symm (lineMap a b u)).1.2 := by
    apply lt_of_le_of_ne mJ.2.2
    intro h
    exact hne (Prod.ext (Prod.ext mJ.1 h.symm) mJ.2.1)
  have fO (v : ℝ) : (f.symm (lineMap a b v)).1.1 =
      v * ((f.symm b).1.1 - (f.symm a).1.1) + (f.symm a).1.1 := by
    have h := congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.1)
      (f.symm.toAffineEquiv.apply_lineMap a b v)
    simpa only [fst_lineMap, snd_lineMap, lineMap_apply_ring',
      ContinuousAffineEquiv.coe_coe] using h
  have kJ (v : ℝ) : (f.symm (lineMap a b v)).1.2 =
      v * ((f.symm b).1.2 - (f.symm a).1.2) + (f.symm a).1.2 := by
    have h := congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2)
      (f.symm.toAffineEquiv.apply_lineMap a b v)
    simpa only [fst_lineMap, snd_lineMap, lineMap_apply_ring',
      ContinuousAffineEquiv.coe_coe] using h
  have hlast (v : ℝ) : (f.symm (lineMap a b v)).2 =
      v * ((f.symm b).2 - (f.symm a).2) + (f.symm a).2 := by
    have h := congrArg (fun x : (ℝ × ℝ) × ℝ => x.2)
      (f.symm.toAffineEquiv.apply_lineMap a b v)
    simpa only [fst_lineMap, snd_lineMap, lineMap_apply_ring',
      ContinuousAffineEquiv.coe_coe] using h
  have rM2 {c d : ℝ} (ht0 : 0 = t * (d - c) + c)
      (hu0 : 0 = u * (d - c) + c) : c = 0 ∧ d = 0 := by
    have hmul : (u - t) * (d - c) = 0 := by nlinarith
    have hd : d - c = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hu.1.ne')
    rw [hd, mul_zero, zero_add] at ht0
    exact ⟨ht0.symm, (sub_eq_zero.mp hd).trans ht0.symm⟩
  have htf := fO t
  have huf := fO u
  rw [hzero] at htf
  rw [mJ.1] at huf
  change 0 = t * ((f.symm b).1.1 - (f.symm a).1.1) + (f.symm a).1.1 at htf
  obtain ⟨haf, hbf⟩ := rM2 htf huf
  have htl := hlast t
  have hul := hlast u
  rw [hzero] at htl
  rw [mJ.2.1] at hul
  change 0 = t * ((f.symm b).2 - (f.symm a).2) + (f.symm a).2 at htl
  obtain ⟨hal, hbl⟩ := rM2 htl hul
  have hts := kJ t
  have hus := kJ u
  rw [hzero] at hts
  change 0 = t * ((f.symm b).1.2 - (f.symm a).1.2) + (f.symm a).1.2 at hts
  have ad7 : 0 < (u - t) * ((f.symm b).1.2 - (f.symm a).1.2) := by
    nlinarith
  have hslope : 0 < (f.symm b).1.2 - (f.symm a).1.2 :=
    (mul_pos_iff_of_pos_left (sub_pos.mpr hu.1)).mp ad7
  refine ⟨haf, hal, hbf, hbl, ?_, ?_, hslope⟩
  · nlinarith [mul_pos ht.1 hslope]
  · nlinarith [mul_pos (sub_pos.mpr ht.2) hslope]
end ContinuousAffineEquiv
namespace Polygon
end Polygon
end
section
open Set Geometry alF
namespace Geometry
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.acRT
    {f : (ℝ × ℝ) → E} {r : ℝ} (hr : 0 < r)
    (hf : fF f (base r)) (hinj : InjOn f (base r))
    {d q : Set E} (hd : c8 (ℝ × ℝ) d q)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hdim : Module.finrank ℝ E = 3)
    (aiW : d ⊆ {x | A x = 0})
    (g0F : MapsTo f (base r) {x | A x = 0})
    (lW : ∀ x ∈ base r, f x ∈ q ↔ x.2 = 0) :
    d ∩ (f '' base r) = f '' (Icc (-r) r ×ˢ Icc (-r) 0) ∨
      d ∩ (f '' base r) = f '' (Icc (-r) r ×ˢ Icc 0 r) := by
  obtain ⟨a, R, _, hleft, _⟩ := A.ccX (F := ℝ × ℝ) hA
    (by simpa [Module.finrank_prod] using hdim)
  have hR : InjOn R {x | A x = 0} := hleft.injOn
  have hdf := hd.affine_image R (hR.mono aiW)
  have hfinj : InjOn (R ∘ f) (base r) := by
    intro x hx y hy heq
    exact hinj hx hy (hR (g0F hx) (g0F hy) heq)
  have cW : ∀ x ∈ base r, (R ∘ f) x ∈ frontier (R '' d) ↔ x.2 = 0 := by
    intro x hx
    rw [hdf.aGR rfl]
    constructor
    · rintro ⟨y, hy, heq⟩
      have hyf : y = f x := hR (aiW (hd.1 hy)) (g0F hx) heq
      exact (lW x hx).mp (hyf ▸ hy)
    · intro hx0
      exact ⟨f x, (lW x hx).mpr hx0, rfl⟩
  have akj := (hf.postcomp R).ac1K hr hfinj
    hdf.isCompact.isClosed (hdf.bJ9 rfl) cW
  have himage : f '' base r ⊆ {x | A x = 0} := by
    rintro _ ⟨x, hx, rfl⟩
    exact g0F hx
  have hcancel (T : Set (ℝ × ℝ)) (hT : T ⊆ base r)
      (h : (R '' d) ∩ ((R ∘ f) '' base r) = (R ∘ f) '' T) :
      d ∩ (f '' base r) = f '' T := by
    apply (hR.image_eq_image_iff (inter_subset_left.trans aiW)
      ((image_mono hT).trans himage)).mp
    rw [hR.image_inter aiW himage, image_image, image_image]
    exact h
  rcases akj with h | h
  · exact Or.inl (hcancel _
      (fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans hr.le⟩) h)
  · exact Or.inr (hcancel _
      (fun _ hx => ⟨hx.1, (neg_nonpos.mpr hr.le).trans hx.2.1, hx.2.2⟩) h)
end Geometry
end
section
open Set Geometry aoI
namespace Polygon
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem ac1j {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (a : (ℝ × ℝ) →ᴬ[ℝ] E) (ha : Function.Injective a) :
    ∃ e : (a '' closure P.inside) ≃ₜ disk, e.f8 ∧
      ∀ x : a '' closure P.inside,
        (x : E) ∈ a '' P.boundary ℝ ↔ (e x : (ℝ × ℝ) × ℝ) ∈ rim := by
  obtain ⟨f, hf, hfb, _⟩ := P.nkA hP hinj
    (P.aK1 hP hinj)
    aDv.atV aDv.ciL
  have hcopy := hf
  obtain ⟨_, ⟨K, hK, oD, _⟩, _⟩ := hcopy
  have a3w : fF a (closure P.inside) :=
    ⟨K, hK, oD, K.wY a⟩
  obtain ⟨ea, hea, hval⟩ := a3w.akI ha.injOn
  obtain ⟨g, hg, hgb⟩ := acPt
  let e := ea.symm.trans (f.trans g)
  refine ⟨e, hea.symm.trans (hf.trans hg), fun x => ?_⟩
  have hx : a (ea.symm x) = (x : E) := by rw [← hval, ea.apply_symm_apply]
  have hmem : (x : E) ∈ a '' P.boundary ℝ ↔ (ea.symm x : ℝ × ℝ) ∈ P.boundary ℝ := by
    rw [← hx]
    exact ha.mem_set_image
  exact hmem.trans ((hfb (ea.symm x)).trans (hgb (f (ea.symm x))))
end Polygon
end
section
open Set Geometry
variable {E F : Type*} [Qb E] [Qc ℝ E]
  [Qb F] [Qc ℝ F]
theorem AffineMap.gQU (f : E →ᵃ[ℝ] F) (s t : Set E) :
    f '' convexJoin ℝ s t = convexJoin ℝ (f '' s) (f '' t) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, b, hb, hxab⟩ := mem_convexJoin.mp hx
    refine mem_convexJoin.mpr ⟨f a, mem_image_of_mem f ha, f b, mem_image_of_mem f hb, ?_⟩
    rw [← image_segment ℝ f]
    exact mem_image_of_mem f hxab
  · intro hz
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, dAg⟩ := mem_convexJoin.mp hz
    rw [← image_segment ℝ f] at dAg
    obtain ⟨x, hx, rfl⟩ := dAg
    exact ⟨x, mem_convexJoin.mpr ⟨a, ha, b, hb, hx⟩, rfl⟩
namespace Set
variable [FiniteDimensional ℝ E]
theorem c8.abEK {d q : Set E}
    (hd : c8 (ℝ × ℝ) d q) (A : E →ᵃ[ℝ] ℝ)
    (p : E) {c : ℝ} (hpc : A p ≠ c) (hA : ∀ x ∈ d, A x = c) :
    c8 ((ℝ × ℝ) × ℝ) (convexJoin ℝ {p} d)
      (d ∪ convexJoin ℝ {p} q) := by
  let down : E →ᴬ[ℝ] E := ContinuousAffineMap.id ℝ E - ContinuousAffineMap.const ℝ E p
  let up : E →ᴬ[ℝ] E := ContinuousAffineMap.id ℝ E + ContinuousAffineMap.const ℝ E p
  have hdown : Function.Injective down := by
    intro x y h
    have h' := congrArg (fun z : E => z + p) (show x - p = y - p from h)
    simpa only [sub_add_cancel] using h'
  have hup : Function.Injective up := by
    intro x y h
    exact add_right_cancel (show x + p = y + p from h)
  have hpair := hd.affine_image down hdown.injOn
  let L : E →ₗ[ℝ] ℝ := (c - A p)⁻¹ • A.linear
  have hL : ∀ x ∈ down '' d, L x = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    change (c - A p)⁻¹ * A.linear (x - p) = 1
    have hdiff : A.linear (x - p) = A x - A p := by
      simpa only [vsub_eq_sub] using A.linearMap_vsub x p
    rw [hdiff, hA x hx, inv_mul_cancel₀ (sub_ne_zero.mpr hpc.symm)]
  have hcone := (hpair.ac0X L hL).affine_image up hup.injOn
  have him (s : Set E) : up '' (down '' s) = s := by
    rw [image_image]
    exact (image_congr (fun x _ => show up (down x) = x by simp [up, down])).trans (image_id s)
  have hjoin (s : Set E) :
      up '' convexJoin ℝ {0} (down '' s) = convexJoin ℝ {p} s := by
    change (up : E →ᵃ[ℝ] E) '' convexJoin ℝ {0} (down '' s) = _
    rw [(up : E →ᵃ[ℝ] E).gQU, image_singleton]
    change convexJoin ℝ {up 0} (up '' (down '' s)) = convexJoin ℝ {p} s
    rw [him]
    simp [up]
  rwa [image_union, hjoin d, him d, hjoin q] at hcone
end Set
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.m6C
    {d q C : Set E} (hd : c8 (ℝ × ℝ) d q)
    (hcv : Convex ℝ C) (hzero : (0 : E) ∈ interior C) (hdC : d ⊆ frontier C) :
    c8 ((ℝ × ℝ) × ℝ) (convexJoin ℝ {0} d)
      (d ∪ convexJoin ℝ {0} q) := by
  classical
  obtain ⟨e, he, heb⟩ := hd.buh cjD.fza
  have b5n : d.Nonempty := hd.sdiff_nonempty.mono sdiff_subset
  have a7I : q.Nonempty := by
    obtain ⟨z, hz⟩ := cjD.i36
    let w : cjD.top :=
      ⟨z, cjD.fza.1 hz⟩
    refine ⟨e.symm w, (heb (e.symm w)).mpr ?_⟩
    simpa only [e.apply_symm_apply] using hz
  obtain ⟨f, ⟨K, hK, hKs, hf⟩, hef⟩ := he
  have hinj : InjOn f K.space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hKs ▸ hx⟩ = e ⟨y, hKs ▸ hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  let T := hf.afc hinj
  have hTs : T.space = cjD.top := by
    rw [hf.akX, hKs]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have aS4 := K.cLu hcv hzero
    (hKs.subset.trans hdC)
  have bc9 : InjOn (NormedSpace.normalize : E → E) K.space :=
    (hcv.bNb hzero).mono (hKs.subset.trans hdC)
  let M := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  have hM (z : (ℝ × ℝ) × ℝ) (hz : z ∈ cjD.top) : M z = 1 :=
    cjD.height_top z hz
  have hMT (z : (ℝ × ℝ) × ℝ) (hz : z ∈ T.space) : M z = 1 :=
    hM z (hTs.subset hz)
  have nl7 := T.iMz M one_ne_zero hMT
  have nl8 := M.gQ0 one_ne_zero hMT
  have c5R : (K.aNl aS4 bc9).space = convexJoin ℝ {0} d := by
    rw [K.coL aS4 bc9 (hKs.symm ▸ b5n), hKs]
  have ac01 : T.space.Nonempty := hTs.symm ▸
    cjD.fza.sdiff_nonempty.mono sdiff_subset
  have i1A : (T.aNl nl7 nl8).space =
      convexJoin ℝ {0} cjD.top := by
    rw [T.coL nl7 nl8 ac01, hTs]
  obtain ⟨g, H, hg, hg0, hbase, hH⟩ := hf.fsz
    hinj hK aS4 bc9 nl7 nl8
  have apQ : H.f8 :=
    ⟨g, hg.afb
      (SimplicialComplex.cU2 hK aS4 bc9), hH⟩
  let G := (Homeomorph.setCongr c5R.symm).trans
    (H.trans (Homeomorph.setCongr i1A))
  have hbd : d ∪ convexJoin ℝ {0} q ⊆ convexJoin ℝ {0} d :=
    union_subset (subset_convexJoin_right (singleton_nonempty (0 : E)))
      (convexJoin_mono_right hd.1)
  apply cjD.kcj.bnm
    hbd G (apQ.setCongr c5R i1A)
  intro x
  obtain ⟨y, hy, r, hr, hxy⟩ := (aTU d _).mp x.property
  have hval : (G x : (ℝ × ℝ) × ℝ) = r • (e ⟨y, hy⟩ : (ℝ × ℝ) × ℝ) := by
    change (H ⟨x, c5R.symm ▸ x.property⟩ : (ℝ × ℝ) × ℝ) = _
    rw [hH, hxy, hg.iLZ hg0 hbase (hKs.symm ▸ hy) hr, hef ⟨y, hy⟩]
  have hd0 : (0 : E) ∉ d := fun h => (hdC h).2 hzero
  have ac02 : InjOn (NormedSpace.normalize : E → E) d :=
    (hcv.bNb hzero).mono hdC
  rw [hval, hxy, mD3 hd.1 a7I hd0 ac02 hy hr,
    M.i3q cjD.fza.1
      cjD.i36 hM (e ⟨y, hy⟩).property hr,
    heb ⟨y, hy⟩]
end Set
end
section
open Set Geometry
namespace Set
theorem IsCompact.acRf
    {C U V W : Set (ℝ × ℝ)} {a b : ℝ × ℝ}
    (hC : Qe C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hU : c8 ℝ U {a, b})
    (hV : c8 ℝ V {a, b})
    (hW : c8 ℝ W {a, b}) (hab : a ≠ b)
    (hUV : U ∩ V ⊆ {a, b}) (lW : U ∪ V = frontier C)
    (kZ : W \ {a, b} ⊆ interior C) :
    ∃ d₀ d₁ : Set (ℝ × ℝ),
      c8 (ℝ × ℝ) d₀ (U ∪ W) ∧
      c8 (ℝ × ℝ) d₁ (W ∪ V) ∧
      d₀ ∪ d₁ = C ∧ d₀ ∩ d₁ = W ∧
      d₀ ∩ frontier C = U ∧ d₁ ∩ frontier C = V := by
  classical
  let A : Fin 3 → Set (ℝ × ℝ) := ![U, V, W]
  have hA (i : Fin 3) : c8 ℝ (A i) {a, b} := by
    fin_cases i
    · exact hU
    · exact hV
    · exact hW
  choose n p hpi hp0 hp1 o7 hself agu using
    fun i => (hA i).qPQ hab
  have kvW : W ∩ (U ∪ V) ⊆ {a, b} := by
    intro x hx
    by_contra hnot
    have cW : x ∈ frontier C := lW ▸ hx.2
    exact cW.2 (kZ ⟨hx.1, hnot⟩)
  have kS (i j : Fin 3) (hij : i ≠ j) : A i ∩ A j ⊆ {a, b} := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hUV
    · exact fun _ hx => kvW ⟨hx.2, Or.inl hx.1⟩
    · exact fun _ hx => hUV ⟨hx.2, hx.1⟩
    · exact (hij rfl).elim
    · exact fun _ hx => kvW ⟨hx.2, Or.inr hx.1⟩
    · exact fun _ hx => kvW ⟨hx.1, Or.inl hx.2⟩
    · exact fun _ hx => kvW ⟨hx.1, Or.inr hx.2⟩
    · exact (hij rfl).elim
  have hrange (i : Fin 3) : ({a, b} : Set (ℝ × ℝ)) ⊆ range (p i) := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨0, (hp0 i).trans hx.symm⟩
    · exact ⟨Fin.last (n i + 3), (hp1 i).trans hx.symm⟩
  have mD (i j : Fin 3) (hij : i ≠ j) :
      Polygon.auJ (p i) ∩ Polygon.auJ (p j) ⊆ range (p i) ∩ range (p j) := by
    rw [o7 i, o7 j]
    exact (kS i j hij).trans (fun _ hx => ⟨hrange i hx, hrange j hx⟩)
  obtain ⟨K, _, h8a, _⟩ := Polygon.acXK
    (fun i => n i + 2) p hpi hself agu mD
  let u := p 0
  let v : Fin (n 1 + 4) → ℝ × ℝ := fun i => p 1 i.rev
  let w := p 2
  have hu0 : u 0 = a := hp0 0
  have hu1 : u (Fin.last (n 0 + 3)) = b := hp1 0
  have hv0 : v 0 = b := by simpa only [v, Fin.rev_zero] using hp1 1
  have hv1 : v (Fin.last (n 1 + 3)) = a := by simpa only [v, Fin.rev_last] using hp0 1
  have hw0 : w 0 = a := hp0 2
  have hw1 : w (Fin.last (n 2 + 3)) = b := hp1 2
  have huv : u (Fin.last (n 0 + 3)) = v 0 := hu1.trans hv0.symm
  have hvu : v (Fin.last (n 1 + 3)) = u 0 := hv1.trans hu0.symm
  have huK : ∀ i : Fin (n 0 + 3),
      ({u i.castSucc, u i.succ} : Finset (ℝ × ℝ)) ∈ K.faces := h8a 0
  have hvK : ∀ i : Fin (n 1 + 3),
      ({v i.castSucc, v i.succ} : Finset (ℝ × ℝ)) ∈ K.faces := by
    intro i
    simpa only [v, Fin.rev_castSucc, Fin.rev_succ, Finset.pair_comm] using h8a 1 i.rev
  have hwK : ∀ i : Fin (n 2 + 3),
      ({w i.castSucc, w i.succ} : Finset (ℝ × ℝ)) ∈ K.faces := h8a 2
  have huC : Polygon.auJ u = U := o7 0
  have hvC : Polygon.auJ v = V := (Polygon.kvi (p 1)).trans (o7 1)
  have hwC : Polygon.auJ w = W := o7 2
  have hui : Function.Injective u := hpi 0
  have hvi : Function.Injective v := (hpi 1).comp Fin.rev_injective
  have hwi : Function.Injective w := hpi 2
  have arf : Polygon.auJ u ∩ Polygon.auJ v ⊆ {u 0, v 0} := by
    rw [huC, hvC, hu0, hv0]
    exact hUV
  let P := Polygon.bcV u v
  have hP : P.vH := Polygon.kvn K u v huv hvu huK hvK
  have hiP : Function.Injective P := by
    apply Polygon.iNV u v hui hvi huv hvu
    intro x hx
    obtain ⟨i, hi⟩ := hx.1
    obtain ⟨j, hj⟩ := hx.2
    exact arf ⟨hi ▸ Polygon.dtn u i,
      hj ▸ Polygon.dtn v j⟩
  have cW : frontier C = P.boundary ℝ := by
    dsimp only [P]
    rw [Polygon.fs6 u v huv hvu, huC, hvC]
    exact lW.symm
  have hPC : closure P.inside = C :=
    P.rKK hP hiP hC hcv hne cW
  have hPi : interior C = P.inside := by
    rw [← hPC]
    exact P.bF3 hP hiP
  have a3J : Polygon.auJ w \ {u 0, v 0} ⊆ P.inside := by
    rw [hwC, hu0, hv0, ← hPi]
    exact kZ
  obtain ⟨d₀, d₁, hd₀, hd₁, oL, agh, bjM, bKd⟩ :=
    Polygon.acUU K u v w hui hvi hwi huv hvu
      (hw0.trans hu0.symm) (hw1.trans hv0.symm) huK hvK hwK arf a3J
  refine ⟨d₀, d₁, ?_, ?_, oL.trans hPC, agh.trans hwC, ?_, ?_⟩
  · simpa only [huC, hwC] using hd₀
  · simpa only [hwC, hvC] using hd₁
  · rw [cW]
    exact bjM.trans huC
  · rw [cW]
    exact bKd.trans hvC
end Set
end
section
open Set Geometry Topology
namespace ChartedSpace
variable {M E : Type*} [Qd M] [T2Space M]
  [CompactSpace M] [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M]
open scoped Classical in
theorem abTj
    (hlocal : OpenPartialHomeomorph.fxM
      (M := M) (E := E)) :
    ∃ (s : Finset (Qa M E))
      (K : SimplicialComplex ℝ (s → ℝ × E)), K.faces.Finite ∧
      (∀ p : s → ℝ × E, {p} ∈ K.faces →
        ∃ a : (s → ℝ × E) →ᴬ[ℝ] E,
          InjOn a (K.ags {p}).space ∧
          a p ∈ interior (a '' (K.ags {p}).space)) ∧
      Nonempty (M ≃ₜ K.space) := by
  classical
  obtain ⟨s, F, U, hF, akw, hU, hUs, hcover, r8⟩ :=
    ac0H hlocal
  have ac0I (x : M) : ∃ i : s, x ∈ (i : Qa M E).source := by
    obtain ⟨i, hxi⟩ := hcover x
    exact ⟨i, hUs i hxi⟩
  obtain ⟨K, hK, hKs⟩ :=
    OpenPartialHomeomorph.acXd
      (fun i : s => (i : Qa M E)) F hF.injective ac0I akw
  let H : M ≃ₜ K.space :=
    hF.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hKs.symm)
  have hHF (y : K.space) : F (H.symm y) = (y : s → ℝ × E) :=
    congrArg Subtype.val (H.apply_symm_apply y)
  let a : s → (s → ℝ × E) →ᴬ[ℝ] E := fun i =>
    ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.proj i)).toContinuousAffineMap
  have ha (i : s) (y : K.space) (hy : H.symm y ∈ U i) :
      (i : Qa M E) (H.symm y) = a i y := by
    have heq := r8 i hy
    change (F (H.symm y) i).2 = (i : OpenPartialHomeomorph M E) (H.symm y) at heq
    rw [hHF y] at heq
    exact heq.symm
  obtain ⟨L, hL, hLK, ac6⟩ := K.ac0J hK H.symm
    (fun i : s => (i : Qa M E)) U hU hUs hcover a ha
  refine ⟨s, L, hL, ?_, ⟨H.trans (Homeomorph.setCongr hLK.aaN.symm)⟩⟩
  intro p hp
  obtain ⟨i, hinj, hint⟩ := ac6 p hp
  exact ⟨a i, hinj, hint⟩
end ChartedSpace
end
section
open Set Geometry
namespace Homeomorph
variable {M E F ι : Type*} [Finite ι]
  [Qb M] [Qc ℝ M]
  [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem f8.ac0h
    {S P : Set E} {D : Set F} {H : frontier S ≃ₜ frontier D} (hH : H.f8)
    (hS : Qe S) (b3H : Convex ℝ S) (bSS : (0 : E) ∈ interior S)
    (brQ : Convex ℝ D) (asP : (0 : F) ∈ interior D)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (A : E →ₗ[ℝ] ℝ) (B C : F →ₗ[ℝ] ℝ)
    (hpos : ∀ x : frontier S, 0 ≤ A x ↔ 0 ≤ B (H x))
    (hneg : ∀ x : frontier S, A x ≤ 0 ↔ B (H x) ≤ 0)
    (hPC : P ⊆ frontier S) (bIh : P.Nonempty)
    (adH : ∀ x : frontier S, (x : E) ∈ P ↔ C (H x) = 0)
    (Q q : ι → Set E) (hQ : ∀ i, c8 M (Q i) (q i))
    (hQS : ∀ i, Q i ⊆ frontier S) (L : ι → E ≃L[ℝ] F)
    (hHL : ∀ i (x : frontier S), (x : E) ∈ Q i → (H x : F) = L i x)
    (cow : ∀ i x, x ∈ Q i → B (L i x) = A x) :
    ∃ (T : SimplicialComplex ℝ F) (e : S ≃ₜ T.space),
      T.faces.Finite ∧ e.f8 ∧ (0 : F) ∈ interior T.space ∧
      (e ⟨0, interior_subset bSS⟩ : F) = 0 ∧
      (∀ x : S, B (e x) = A x) ∧
      (∀ x : S, C (e x) = 0 ↔ (x : E) ∈ convexJoin ℝ {0} P) ∧
      ∀ i (x : S), (x : E) ∈ convexJoin ℝ {0} (Q i) → (e x : F) = L i x := by
  classical
  have hchoose (i : ι) : ∃ K : SimplicialComplex ℝ F,
      K.faces.Finite ∧ K.space = L i '' Q i := by
    have hi := (hQ i).affine_image
      (L i).toContinuousAffineEquiv.toContinuousAffineMap (L i).injective.injOn
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hi
    exact ⟨K, hK, hKs⟩
  choose K hK hKs using hchoose
  obtain ⟨J, hJ, hJs, _⟩ := SimplicialComplex.bcW K hK
  have bQh : J.space = ⋃ i, L i '' Q i := by
    simpa only [hKs] using hJs
  have hJD : J.space ⊆ frontier D := by
    intro y hy
    rw [bQh] at hy
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hy
    have heq := hHL i ⟨x, hQS i hx⟩ hx
    exact heq ▸ (H ⟨x, hQS i hx⟩).property
  have i40 (y : frontier D) (hy : (y : F) ∈ J.space) :
      A (H.symm y) = B y := by
    rw [bQh] at hy
    obtain ⟨i, x, hx, hxy⟩ := mem_iUnion.mp hy
    let z : frontier S := ⟨x, hQS i hx⟩
    have hHzy : H z = y := Subtype.ext ((hHL i z hx).trans hxy)
    have hInv : H.symm y = z := by rw [← hHzy, H.symm_apply_apply]
    calc
      A (H.symm y) = A x := congrArg (fun w : frontier S => A (w : E)) hInv
      _ = B (L i x) := (cow i x hx).symm
      _ = B y := congrArg B hxy
  obtain ⟨T, e, hT, he, aGz, he0, a5D, e4o, aas⟩ :=
    hH.ac0y hS b3H bSS brQ asP hdim
      A B C hpos hneg hPC bIh adH J hJ hJD i40
  refine ⟨T, e, hT, he, aGz, he0, a5D, e4o, ?_⟩
  intro i
  apply aas (L i).toLinearMap (Q i) (hQS i) (hHL i)
  intro x hx
  rw [bQh]
  exact mem_iUnion.mpr ⟨i, x, hx, (hHL i x hx).symm⟩
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem f8.acM5
    {B : Set E} {T R : Set F} {upper bottom : E → ℝ}
    (j4 : ∀ x ∈ B, 0 ≤ upper x) (hbound : ∀ x ∈ B, bottom x ≤ 1)
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : F →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (kS : ∀ p, (C p : F) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    {g : F → ℝ} (hg : fF g T)
    (cFp : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → g (C p) = bottom (p : E × ℝ).1)
    (hgR : ∀ x ∈ R, g x = 0)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite) (hJR : J.space = R)
    (v : F) (hv : A.linear v = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → |t| < δ → ∀ H : F ≃ₜ F,
      fF (H : F → F) T →
      (∀ x, H x = x + (t * g x) • v) → ∀ a b : ℝ, t < a →
      ∃ G : ((T ∪ R) ∩ {y | A y ∈ Icc a b} : Set F) ≃ₜ
          (((H '' T) ∪ R) ∩ {y | A y ∈ Icc a b} : Set F), G.f8 ∧
        (∀ x, A (G x) = A x) ∧
        ∀ x : (R ∩ {y | A y ∈ Icc a b} : Set F),
          (G ⟨x, ⟨Or.inr x.property.1, x.property.2⟩⟩ : F) = x := by
  have hgtop (p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)})
      (hp : (p : E × ℝ).2 = upper (p : E × ℝ).1) : g (C p) = 0 :=
    hgR _ ((kS p).mpr hp)
  obtain ⟨δ, hδ, aae⟩ := hC.rGD
    j4 A ju hg cFp hgtop v hv
  refine ⟨δ, hδ, fun t ht htδ H hH oA a b hta => ?_⟩
  obtain ⟨D, hD, hDA, ni9, b7F⟩ :=
    aae t htδ H hH (fun x _ => oA x)
  have hfix (x : F) (hx : x ∈ R) : H x = x := by
    rw [oA, hgR x hx, mul_zero, zero_smul, add_zero]
  have hmem (x : F) : H x ∈ R ↔ x ∈ R := by
    constructor
    · intro hx
      have heq : H x = x := H.injective (hfix _ hx)
      exact heq ▸ hx
    · intro hx
      rwa [hfix x hx]
  have c0j (p : {p : E × ℝ | p.1 ∈ B ∧
      p.2 ∈ Icc (t * bottom p.1) (upper p.1)}) :
      (D p : F) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1 := by
    obtain ⟨z, _, hval, aZf⟩ := b7F p
    rw [hval, hmem, kS]
    exact aZf.symm
  have hagree
      (p₀ : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)})
      (p₁ : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (t * bottom p.1) (upper p.1)})
      (hp : (p₀ : E × ℝ) = (p₁ : E × ℝ))
      (aZf : (p₀ : E × ℝ).2 = upper (p₀ : E × ℝ).1) :
      (C p₀ : F) = D p₁ := by
    have acZa : (p₁ : E × ℝ).2 = upper (p₁ : E × ℝ).1 := hp ▸ aZf
    rw [ni9 p₁ acZa]
    apply congrArg (fun z => (C z : F))
    apply Subtype.ext
    have hbase : (p₀ : E × ℝ).1 = (p₁ : E × ℝ).1 :=
      congrArg (fun z : E × ℝ => z.1) hp
    exact Prod.ext hbase (aZf.trans (congrArg upper hbase))
  have hlo₀ (x : E) (_hx : x ∈ B) : (0 : ℝ) ≤ a := (ht.trans hta).le
  have diA (x : E) (hx : x ∈ B) : t * bottom x ≤ a := by
    calc
      t * bottom x ≤ t * 1 := mul_le_mul_of_nonneg_left (hbound x hx) ht.le
      _ = t := mul_one t
      _ ≤ a := hta.le
  exact hC.acSN
    (fzm := fun _ => 0) (fzn := fun x => t * bottom x)
    hD A ju hDA kS c0j hagree J hJ hJR hlo₀ diA
end Homeomorph
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.b3g {d c : Set E}
    (hd : c8 (ℝ × ℝ) d c) {a b : E}
    (ha : a ∈ c) (hb : b ∈ c) (hab : a ≠ b) :
    ∃ U V : Set E, c8 ℝ U {a, b} ∧
      c8 ℝ V {a, b} ∧ U ∪ V = c ∧ U ∩ V = {a, b} := by
  obtain ⟨n, P, hPi, hP, hPc⟩ := hd.bIv
  simpa only [hPc] using
    P.e1m hP hPi (hPc.symm ▸ ha) (hPc.symm ▸ hb) hab
omit [FiniteDimensional ℝ E] in
theorem gUm {U V c : Set E} {a b : E}
    (hU : c8 ℝ U {a, b}) (hV : c8 ℝ V {a, b})
    (hUV : U ∪ V = c) (A : E → ℝ) (hA : Qj A c)
    (hzero : c ∩ {x | A x = 0} = {a, b})
    (hneg : ∃ x ∈ c, A x < 0) (hpos : ∃ x ∈ c, 0 < A x) :
    c8 ℝ (c ∩ {x | A x ≤ 0}) {a, b} ∧
      c8 ℝ (c ∩ {x | 0 ≤ A x}) {a, b} := by
  have hmark (x : E) (hx : x ∈ ({a, b} : Set E)) : A x = 0 :=
    (hzero.symm.subset hx).2
  have hUs : U ⊆ c := subset_union_left.trans hUV.subset
  have hVs : V ⊆ c := subset_union_right.trans hUV.subset
  have hnonzero {W : Set E} (hW : W ⊆ c) :
      ∀ x ∈ W \ {a, b}, A x ≠ 0 := by
    intro x hx hax
    exact hx.2 (hzero.subset ⟨hW hx.1, hax⟩)
  have iVM := hU.bnp.isPreconnected.mapsTo_Ioi_or_Iio
    (hA.mono (sdiff_subset.trans hUs)) (hnonzero hUs)
  have gV5 := hV.bnp.isPreconnected.mapsTo_Ioi_or_Iio
    (hA.mono (sdiff_subset.trans hVs)) (hnonzero hVs)
  have gY6 {W Z : Set E}
      (hW : c8 ℝ W {a, b}) (hZ : c8 ℝ Z {a, b})
      (hWZ : W ∪ Z = c) (e4E : MapsTo A (W \ {a, b}) (Iio 0))
      (cSX : MapsTo A (Z \ {a, b}) (Ioi 0)) :
      c8 ℝ (c ∩ {x | A x ≤ 0}) {a, b} ∧
        c8 ℝ (c ∩ {x | 0 ≤ A x}) {a, b} := by
    have aTi : W = c ∩ {x | A x ≤ 0} := by
      ext x
      constructor
      · intro hx
        refine ⟨hWZ.subset (Or.inl hx), ?_⟩
        by_cases hm : x ∈ ({a, b} : Set E)
        · exact (hmark x hm).le
        · exact (show A x < 0 from e4E ⟨hx, hm⟩).le
      · rintro ⟨hx, hax⟩
        rcases hWZ.symm.subset hx with hxW | hxZ
        · exact hxW
        · by_cases hm : x ∈ ({a, b} : Set E)
          · exact hW.1 hm
          · exact (not_lt_of_ge (show A x ≤ 0 from hax)
              (show 0 < A x from cSX ⟨hxZ, hm⟩)).elim
    have b9l : Z = c ∩ {x | 0 ≤ A x} := by
      ext x
      constructor
      · intro hx
        refine ⟨hWZ.subset (Or.inr hx), ?_⟩
        by_cases hm : x ∈ ({a, b} : Set E)
        · exact (hmark x hm).ge
        · exact (show 0 < A x from cSX ⟨hx, hm⟩).le
      · rintro ⟨hx, hax⟩
        rcases hWZ.symm.subset hx with hxW | hxZ
        · by_cases hm : x ∈ ({a, b} : Set E)
          · exact hZ.1 hm
          · exact (not_lt_of_ge (show 0 ≤ A x from hax)
              (show A x < 0 from e4E ⟨hxW, hm⟩)).elim
        · exact hxZ
    exact ⟨aTi ▸ hW, b9l ▸ hZ⟩
  rcases iVM with dlc | cox
  · rcases gV5 with bB7 | cYE
    · obtain ⟨x, hx, hax⟩ := hneg
      have hm : x ∉ ({a, b} : Set E) := fun h => hax.ne (hmark x h)
      rcases hUV.symm.subset hx with hxU | hxV
      · exact (lt_asymm hax (dlc ⟨hxU, hm⟩)).elim
      · exact (lt_asymm hax (bB7 ⟨hxV, hm⟩)).elim
    · exact gY6 hV hU (union_comm V U |>.trans hUV) cYE dlc
  · rcases gV5 with bB7 | cYE
    · exact gY6 hU hV hUV cox bB7
    · obtain ⟨x, hx, hax⟩ := hpos
      have hm : x ∉ ({a, b} : Set E) := fun h => hax.ne' (hmark x h)
      rcases hUV.symm.subset hx with hxU | hxV
      · exact (lt_asymm hax (cox ⟨hxU, hm⟩)).elim
      · exact (lt_asymm hax (cYE ⟨hxV, hm⟩)).elim
end Set
namespace Polygon
theorem kk4 {E : Type*}
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (A : E → ℝ) (hA : Qj A (P.boundary ℝ))
    {a b : E} (hab : a ≠ b)
    (hzero : P.boundary ℝ ∩ {x | A x = 0} = {a, b})
    (hneg : ∃ x ∈ P.boundary ℝ, A x < 0)
    (hpos : ∃ x ∈ P.boundary ℝ, 0 < A x) :
    c8 ℝ (P.boundary ℝ ∩ {x | A x ≤ 0}) {a, b} ∧
      c8 ℝ (P.boundary ℝ ∩ {x | 0 ≤ A x}) {a, b} := by
  have ha : a ∈ P.boundary ℝ := (hzero.symm.subset (by simp)).1
  have hb : b ∈ P.boundary ℝ := (hzero.symm.subset (by simp)).1
  obtain ⟨U, V, hU, hV, hUV, _⟩ := P.e1m hP hinj ha hb hab
  exact Set.gUm hU hV hUV A hA hzero hneg hpos
end Polygon
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem gRH
    {n : ℕ} (hcard : ∀ v ∈ K.faces, v.card ≤ n + 1)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hscard : s.card = n) (htcard : t.card = n + 1) (hst : s ⊆ t)
    (k9 : ∀ v ∈ K.faces, s ⊆ v → v.card = n + 1 → v = t) :
    (K.m6 s).space = segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∧
      c8 ℝ (K.m6 s).space
        {s.centroid ℝ id, t.centroid ℝ id} ∧
      ((K.m6 s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id} := by
  classical
  let c : Finset E → E := fun v => v.centroid ℝ id
  have bbZ {v w : Finset E} (hv : v ∈ K.faces) (hw : w ∈ K.faces)
      (he : c v = c w) : v = w := by
    have h : (⟨v, hv⟩ : K.faces) = ⟨w, hw⟩ := K.aGt he
    exact congrArg Subtype.val h
  have hne : c s ≠ c t := by
    intro he
    have hst' := bbZ hs ht he
    rw [hst'] at hscard
    omega
  have u6 : ({c s, c t} : Finset E) ∈ (K.m6 s).faces := by
    refine ⟨?_, ?_⟩
    · apply (K.bD8 _).mpr
      refine ⟨{s, t}, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hs
        · exact Finset.mem_singleton.mp hv ▸ ht
      · intro v hv w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
        rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
        · exact Or.inl Subset.rfl
        · exact Or.inl hst
        · exact Or.inr hst
        · exact Or.inl Subset.rfl
      · simp only [Finset.image_insert, Finset.image_singleton]
        rfl
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨s, hs, Subset.rfl, rfl⟩
      · exact ⟨t, ht, hst, (Finset.mem_singleton.mp hx).symm⟩
  have o7 : (K.m6 s).space = segment ℝ (c s) (c t) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
      rw [← convexHull_pair]
      apply convexHull_mono (s := (a : Set E)) ?_ hxa
      intro y hy
      obtain ⟨v, hv, hsv, hvy⟩ := ha.2 y hy
      by_cases hvs : v = s
      · exact Or.inl (hvy.symm.trans (congrArg c hvs))
      · have hlt := Finset.card_lt_card
          (hsv.ssubset_of_ne (fun he => hvs he.symm))
        have hle := hcard v hv
        have hvt := k9 v hv hsv (by omega)
        exact Or.inr (hvy.symm.trans (congrArg c hvt))
    · intro x hx
      apply (K.m6 s).convexHull_subset_space u6
      simpa only [Finset.coe_pair, convexHull_pair] using hx
  have hball := bNe
    (show (0 : ℝ) < 1 from zero_lt_one) (ContinuousAffineMap.lineMap (c s) (c t))
    (AffineMap.lineMap_injective ℝ hne).injOn
  have bkM : c8 ℝ (segment ℝ (c s) (c t)) {c s, c t} := by
    simpa only [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap] using hball
  refine ⟨o7, o7.symm ▸ bkM, ?_⟩
  simpa using K.ef6
    hcard hs ht ht hscard htcard htcard hst hst
    (fun v hv hsv hvc => Or.inl (k9 v hv hsv hvc))
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [Qg E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem bNp
    {p : E} (hp : p ∈ K.vertices) :
    K.m6 {p} = K.aaB.jZ p := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨a, ha, hchain, hfa⟩ := (K.dhs f).mp hf.1
    apply (K.gRB hp f).mpr
    refine ⟨a, ha, hchain, hfa, ?_⟩
    intro t ht
    obtain ⟨u, hu, hpu, hut⟩ := hf.2 _
      (hfa.symm ▸ Finset.mem_image.mpr ⟨t, ht, rfl⟩)
    have he : (⟨u, hu⟩ : K.faces) = t := K.aGt hut
    exact congrArg Subtype.val he ▸ hpu (Finset.mem_singleton_self p)
  · intro hf
    obtain ⟨a, ha, hchain, hfa, hpa⟩ :=
      (K.gRB hp f).mp hf
    refine ⟨(K.dhs f).mpr ⟨a, ha, hchain, hfa⟩, ?_⟩
    intro x hx
    obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp (hfa ▸ hx)
    exact ⟨t.val, t.property, Finset.singleton_subset_iff.mpr (hpa t ht), htx⟩
omit [Qg E] in
theorem aQO
    (L : SimplicialComplex ℝ E) [Fintype L.faces] (hLK : L ≤ K) (s : Finset E) :
    (K.m6 s).space ∩ L.space =
      (L.m6 s).space := by
  classical
  ext x
  constructor
  · intro hx
    have hxL : x ∈ L.aaB.space :=
      L.azA.aaN.symm.subset hx.2
    obtain ⟨f, hfK, hfL, hxf⟩ :=
      K.aaB.gU6
        (K.m6 s) L.aaB
        (K.bbp s) (L.c44 hLK) ⟨hx.1, hxL⟩
    refine (L.m6 s).convexHull_subset_space ⟨hfL, ?_⟩ hxf
    intro v hv
    obtain ⟨u, hu, hsu, huv⟩ := hfK.2 v hv
    obtain ⟨t, ht, htv⟩ := (L.cEE v).mp
      (L.aaB.ala hfL hv)
    have hut : u = t := by
      have he : (⟨u, hu⟩ : K.faces) = ⟨t, hLK ht⟩ :=
        K.aGt (huv.trans htv.symm)
      exact congrArg Subtype.val he
    exact ⟨t, ht, hut ▸ hsu, htv⟩
  · intro hx
    exact ⟨zV (K.bG0 L hLK s) hx,
      L.azA.aaN.subset
        (zV (L.bbp s) hx)⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry aoI
namespace Set
variable {X : Type*} [Qb X] [Qc ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.rJY
    {B b d q : Set X} (hB : c8 ((ℝ × ℝ) × ℝ) B (b ∪ d))
    (hb : c8 (ℝ × ℝ) b q) (hd : c8 (ℝ × ℝ) d q)
    (hbd : b ∩ d = q) (K : SimplicialComplex ℝ X) (hK : K.faces.Finite)
    (hKB : K.space ⊆ B) (hKb : K.space ∩ b ⊆ q) :
    ∃ C e : Set X, C ⊆ B ∧
      c8 ((ℝ × ℝ) × ℝ) C (b ∪ e) ∧
      c8 (ℝ × ℝ) e q ∧ b ∩ e = q ∧
      C ∩ d = q ∧ C ∩ K.space ⊆ q := by
  have hB' : c8 ((ℝ × ℝ) × ℝ) B (d ∪ b) := by
    simpa only [union_comm] using hB
  have hdb : d ∩ b = q := (inter_comm _ _).trans hbd
  have oq := eBN (h := 1) (Or.inl rfl)
  obtain ⟨eb, heb, i4C⟩ := hb.buh gbT
  obtain ⟨H, hH, _, hHd, hHb⟩ := hB'.c42 oq
    hd (dtJ 1) hdb (e4i one_ne_zero) eb heb i4C
  obtain ⟨f, hf, hfv⟩ := hH
  obtain ⟨g, hg, hgv⟩ := (show H.f8 from ⟨f, hf, hfv⟩).symm
  have hfinj : InjOn f B := by
    intro x hx y hy hxy
    have h : H ⟨x, hx⟩ = H ⟨y, hy⟩ :=
      Subtype.ext ((hfv ⟨x, hx⟩).trans (hxy.trans (hfv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective h)
  have hginj : InjOn g (aqr 1) := by
    intro x hx y hy hxy
    have h : H.symm ⟨x, hx⟩ = H.symm ⟨y, hy⟩ :=
      Subtype.ext ((hgv ⟨x, hx⟩).trans (hxy.trans (hgv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.symm.injective h)
  have hfg (p : (ℝ × ℝ) × ℝ) (hp : p ∈ aqr 1) : f (g p) = p := by
    rw [← hgv ⟨p, hp⟩, ← hfv, H.apply_symm_apply]
  have hgf (x : X) (hx : x ∈ B) : g (f x) = x := by
    rw [← hfv ⟨x, hx⟩, ← hgv, H.symm_apply_apply]
  have himage (s : Set X) (t : Set ((ℝ × ℝ) × ℝ)) (hs : s ⊆ B)
      (ht : t ⊆ aqr 1)
      (hmem : ∀ x : B, (x : X) ∈ s ↔ (H x : (ℝ × ℝ) × ℝ) ∈ t) :
      g '' t = s := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hm := (hmem (H.symm ⟨p, ht hp⟩)).mpr (by
        simpa only [H.apply_symm_apply] using hp)
      rwa [hgv] at hm
    · intro hx
      refine ⟨f x, ?_, hgf x (hs hx)⟩
      rw [← hfv ⟨x, hs hx⟩]
      exact (hmem ⟨x, hs hx⟩).mp hx
  have hgb : g '' disk = b := himage b disk
    (fun _ hx => hB.1 (Or.inl hx)) (fun _ hx => oq.1 (Or.inr hx)) hHb
  have hgd : g '' cap 1 = d := himage d (cap 1)
    (fun _ hx => hB.1 (Or.inr hx)) (fun _ hx => oq.1 (Or.inl hx)) hHd
  have hgr : g '' rim = q := by
    rw [← e4i one_ne_zero,
      image_inter_on (fun x hx y hy hxy =>
        hginj (oq.1 (Or.inr hx)) (oq.1 (Or.inl hy)) hxy), hgd, hgb, hdb]
  obtain ⟨L, hL, hLK, hLf⟩ := hf.restrict K hK hKB
  have c3W : InjOn f L.space := hfinj.mono (hLK.subset.trans hKB)
  let Q := hLf.afc c3W
  have hQ : Q.faces.Finite := hLf.apx c3W hL
  have hQs : Q.space = f '' K.space := by
    rw [hLf.akX, hLK]
  have hQh : Q.space ⊆ aqr 1 := by
    rw [hQs]
    rintro _ ⟨x, hx, rfl⟩
    rw [← hfv ⟨x, hKB hx⟩]
    exact (H ⟨x, hKB hx⟩).property
  have hQd : Q.space ∩ disk ⊆ rim := by
    rintro p ⟨hpQ, hpd⟩
    obtain ⟨x, hx, rfl⟩ := hQs.subset hpQ
    have hxb : x ∈ b := (hHb ⟨x, hKB hx⟩).mpr (by rwa [hfv])
    have hxd : x ∈ d := hd.1 (hKb ⟨hx, hxb⟩)
    have aLX : f x ∈ cap 1 := by
      rw [← hfv ⟨x, hKB hx⟩]
      exact (hHd ⟨x, hKB hx⟩).mp hxd
    exact (e4i one_ne_zero).subset ⟨aLX, hpd⟩
  obtain ⟨t, ht, kO, aG1, hcap, hball⟩ :=
    acS6 Q hQ hQh hQd
  have rJZ : cap t ⊆ aqr 1 := fun _ hx => aG1 (hball.1 (Or.inl hx))
  let C := g '' eE3 t
  let e := g '' cap t
  have hCB : C ⊆ B := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← hgv ⟨p, aG1 hp⟩]
    exact (H.symm ⟨p, aG1 hp⟩).property
  have bqH : c8 ((ℝ × ℝ) × ℝ) C (b ∪ e) := by
    have hh := hball.aqT hg aG1 hginj
    rw [image_union, hgb, union_comm] at hh
    exact hh
  have acTc : c8 (ℝ × ℝ) e q := by
    have hh := (dtJ t).aqT hg rJZ hginj
    rwa [hgr] at hh
  have hbe : b ∩ e = q := by
    change b ∩ (g '' cap t) = q
    rw [← hgb, ← image_inter_on (fun x hx y hy hxy =>
      hginj (rJZ hx) (oq.1 (Or.inr hy)) hxy),
      inter_comm disk (cap t), e4i ht.1.ne', hgr]
  have hCd : C ∩ d = q := by
    change (g '' eE3 t) ∩ d = q
    rw [← hgd, ← image_inter_on (fun x hx y hy hxy =>
      hginj (oq.1 (Or.inl hx)) (aG1 hy) hxy), hcap, hgr]
  refine ⟨C, e, hCB, bqH, acTc, hbe, hCd, ?_⟩
  rintro x ⟨⟨p, hp, rfl⟩, hpK⟩
  have hpQ : p ∈ Q.space := hQs.symm.subset ⟨g p, hpK, hfg p (aG1 hp)⟩
  exact hgr.subset ⟨p, kO ⟨hpQ, hp⟩, rfl⟩
end Set
end
section
open Set Geometry alF
namespace Polygon
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
theorem abEY
    (P : Polygon E (n + 3)) (t : Fin (n + 3) → ℝ)
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (F f : Fin (n + 3) → ((ℝ × ℝ) × ℝ) → E)
    {r : ℝ} (hr : 0 < r)
    (hF : ∀ i, fF (F i) (box r))
    (hinj : ∀ i, InjOn (F i) (box r))
    (lP : ∀ i, F i '' (({0} ×ˢ Icc (-r) r) ×ˢ {0}) = P.aT2 t i)
    (ahi : ∀ i (j : Bool) u z, u ∈ Icc (-r) r → z ∈ Icc (-r) r →
      F i ((u, if j then r else -r), z) =
        f (if j then finRotate (n + 3) i else i) ((u, 0), z))
    (kS : ∀ i, (F i '' box r) ∩ (F (finRotate (n + 3) i) '' box r) =
      f (finRotate (n + 3) i) '' ((Icc (-r) r ×ˢ {0}) ×ˢ Icc (-r) r))
    (hdisjoint : ∀ i j, i ≠ j → finRotate (n + 3) i ≠ j → finRotate (n + 3) j ≠ i →
      Disjoint (F i '' box r) (F j '' box r)) :
    ∃ e : (P.boundary ℝ ×ˢ base r : Set (E × (ℝ × ℝ))) ≃ₜ (⋃ i, F i '' box r),
      e.f8 ∧
      ∀ (i : Fin (n + 3)) (x : box r),
        (e.symm ⟨F i x, mem_iUnion.mpr ⟨i, mem_image_of_mem (F i) x.property⟩⟩ :
          E × (ℝ × ℝ)) =
            (F i ((0, (x : (ℝ × ℝ) × ℝ).1.2), 0),
              ((x : (ℝ × ℝ) × ℝ).1.1, (x : (ℝ × ℝ) × ℝ).2)) := by
  let S (i : Fin (n + 3)) : Set (E × (ℝ × ℝ)) := P.aT2 t i ×ˢ base r
  let T (i : Fin (n + 3)) : Set E := F i '' box r
  choose e he bdi using fun i : Fin (n + 3) =>
    acTt (F i) hr (hF i) (hinj i) (lP i)
  let α (i : Fin (n + 3)) (x : (ℝ × ℝ) × ℝ) : E × (ℝ × ℝ) :=
    (F i ((0, x.1.2), 0), (x.1.1, x.2))
  have hα (i j : Fin (n + 3)) (x y : (ℝ × ℝ) × ℝ)
      (hx : x ∈ box r) (hy : y ∈ box r) : F i x = F j y ↔ α i x = α j y :=
    acKt (finRotate (n + 3)) F f hr hinj ahi
      kS hdisjoint i j hx hy
  have fzp (i : Fin (n + 3)) (y : S i) :
      ∃ x : box r, F i x = (e i y : E) ∧ α i x = (y : E × (ℝ × ℝ)) := by
    obtain ⟨x, hx, hxy⟩ := (e i y).property
    refine ⟨⟨x, hx⟩, hxy, ?_⟩
    have hpoint : (⟨F i x, mem_image_of_mem (F i) hx⟩ : T i) = e i y :=
      Subtype.ext hxy
    have h := bdi i ⟨x, hx⟩
    rw [hpoint, (e i).symm_apply_apply] at h
    exact h.symm
  have adq (i j : Fin (n + 3)) (y : S i) :
      (y : E × (ℝ × ℝ)) ∈ S j ↔ (e i y : E) ∈ T j := by
    obtain ⟨x, hxi, hxα⟩ := fzp i y
    constructor
    · intro hyj
      obtain ⟨z, hzj, hzα⟩ := fzp j ⟨y, hyj⟩
      have hFij : F i x = F j z := (hα i j x z x.property z.property).mpr
        (hxα.trans hzα.symm)
      exact ⟨z, z.property, hFij.symm.trans hxi⟩
    · intro hyj
      obtain ⟨z, hz, hzi⟩ := hyj
      have hαxz : α i x = α j z := (hα i j x z x.property hz).mp
        (hxi.trans hzi.symm)
      let hright := (e j).symm ⟨F j z, mem_image_of_mem (F j) hz⟩
      have jU : (hright : E × (ℝ × ℝ)) = (y : E × (ℝ × ℝ)) := by
        dsimp only [hright]
        exact (bdi j ⟨z, hz⟩).trans (hαxz.symm.trans hxα)
      exact jU ▸ hright.property
  have hagree (i j : Fin (n + 3)) (y : E × (ℝ × ℝ))
      (hyi : y ∈ S i) (hyj : y ∈ S j) : (e i ⟨y, hyi⟩ : E) = e j ⟨y, hyj⟩ := by
    obtain ⟨x, hxi, hxα⟩ := fzp i ⟨y, hyi⟩
    obtain ⟨z, hzj, hzα⟩ := fzp j ⟨y, hyj⟩
    exact hxi.symm.trans (((hα i j x z x.property z.property).mpr
      (hxα.trans hzα.symm)).trans hzj)
  obtain ⟨g, hg, ag6⟩ := Homeomorph.cwF S T e he adq hagree
  have hsource : (⋃ i, S i) = P.boundary ℝ ×ˢ base r := by
    ext y
    simp only [S, mem_iUnion, mem_prod]
    constructor
    · rintro ⟨i, hi, hy⟩
      exact ⟨(P.i4t t ht).subset (mem_iUnion.mpr ⟨i, hi⟩), hy⟩
    · rintro ⟨hy, hz⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp ((P.i4t t ht).symm.subset hy)
      exact ⟨i, hi, hz⟩
  let H := (Homeomorph.setCongr hsource.symm).trans
    (g.trans (Homeomorph.setCongr rfl))
  have hH : H.f8 := hg.setCongr hsource rfl
  refine ⟨H, hH, ?_⟩
  intro i x
  let y : T i := ⟨F i x, mem_image_of_mem (F i) x.property⟩
  let z : S i := (e i).symm y
  have aB0 : (H ⟨z, hsource.subset (mem_iUnion.mpr ⟨i, z.property⟩)⟩ : E) = F i x := by
    change (g ⟨z, mem_iUnion.mpr ⟨i, z.property⟩⟩ : E) = F i x
    rw [ag6 i z]
    exact congrArg Subtype.val ((e i).apply_symm_apply y)
  have hpoint : H ⟨z, hsource.subset (mem_iUnion.mpr ⟨i, z.property⟩)⟩ =
      ⟨F i x, mem_iUnion.mpr ⟨i, mem_image_of_mem (F i) x.property⟩⟩ := Subtype.ext aB0
  rw [← hpoint, H.symm_apply_apply]
  exact bdi i x
end Polygon
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acSL
    {B T d b U : Set E} {upper r : E → ℝ} (j4 : ∀ x ∈ B, 0 ≤ upper x)
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (hd : c8 (ℝ × ℝ) d b) (aiW : d ⊆ {x | A x = 0})
    (hr : fF r d) (gaZ : ∀ x ∈ d, 0 ≤ r x)
    (v : E) (hv : A.linear v = 1) (Q : SimplicialComplex ℝ E) (hQ : Q.faces.Finite)
    (hrQ : ∀ x ∈ d ∩ Q.space, r x = 0) (hU : IsOpen U) (hdU : d ⊆ U) :
    ∃ f : E × ℝ → E, (∀ p, (C p : E) = f p) ∧
      ∃ g : E → ℝ, fF g T ∧ (∀ x, 0 ≤ g x) ∧
        EqOn g r d ∧ (∀ x ∈ Q.space, g x = 0) ∧ (∀ x, x ∉ U → g x = 0) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
          (∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
            fF (H t : E → E) L.space) ∧
          Qf (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
          Qf (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
          (∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v) ∧
          ∀ t : Icc (-ε) ε,
            fF (H t : E → E) d ∧
            fF (H t : E → E) T ∧
            (∀ x ∈ d, A (H t x) = (t : ℝ) * r x) ∧
            c8 (ℝ × ℝ) (H t '' d) (H t '' b) ∧
            ∀ c : ℝ,
              ∃ L : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g (f (x, 0)))
                  (upper x + (t : ℝ) * g (f (x, upper x)))} ≃ₜ
                  ((H t '' T) ∩ {x | A x = c} : Set E), L.f8 ∧
                ∀ x : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g (f (x, 0)))
                    (upper x + (t : ℝ) * g (f (x, upper x)))},
                  ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
                    (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H t (C p) ∧
                    ((t : ℝ) * g (f (x, 0)) = c ↔ (p : E × ℝ).2 = 0) ∧
                    (upper x + (t : ℝ) * g (f (x, upper x)) = c ↔
                      (p : E × ℝ).2 = upper x) := by
  obtain ⟨f, hf, aeh⟩ := hC
  have aXy : C.f8 := ⟨f, hf, aeh⟩
  obtain ⟨_, ⟨JT, hJT, dKC, _⟩, _⟩ := aXy.symm
  have hTc : Qe T := dKC ▸ JT.adC hJT
  obtain ⟨g, hgn, hgr, hgQ, hgU, ε₀, hε₀, H₀, hc₀, cUH, oA,
      R, hR, _, hcover, hgR, _, hPL, ahv⟩ :=
    hr.rJQ
      gaZ A v hv Q hQ hrQ hU hdU hTc
  have hdR : d ⊆ R.space :=
    (subset_union_left.trans (subset_union_left.trans hcover)).trans interior_subset
  have hTR : T ⊆ R.space := (subset_union_right.trans hcover).trans interior_subset
  have hgT : fF g T := by
    rw [← dKC]
    exact hgR.restrict JT hJT (dKC.subset.trans hTR)
  obtain ⟨δ, hδ, ao2⟩ :=
    hf.rJR j4 C aeh A ju hgT v hv
  let ε := min ε₀ (δ / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos hδ)
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hεδ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  let embed : Icc (-ε) ε → Icc (-ε₀) ε₀ := fun t =>
    ⟨t, (neg_le_neg hεle).trans t.property.1, t.property.2.trans hεle⟩
  have aQ8 : Qf embed := continuous_subtype_val.subtype_mk _
  let H : Icc (-ε) ε → E ≃ₜ E := fun t => H₀ (embed t)
  have anh (t : Icc (-ε) ε) (x : E) : H t x = x + ((t : ℝ) * g x) • v :=
    oA (embed t) x
  have htδ (t : Icc (-ε) ε) : |(t : ℝ)| < δ :=
    (abs_le.mpr t.property).trans_lt hεδ
  have hcopy := hr
  obtain ⟨Jd, hJd, i4B, _⟩ := hcopy
  refine ⟨f, aeh, g, hgT, hgn, hgr, hgQ, hgU,
    ε, hε, H, (fun t L hL => ahv (embed t) L hL), ?_, ?_, anh, fun t => ?_⟩
  · exact hc₀.comp ((aQ8.comp continuous_fst).prodMk continuous_snd)
  · exact cUH.comp ((aQ8.comp continuous_fst).prodMk continuous_snd)
  · have hHd : fF (H t : E → E) d := by
      rw [← i4B]
      exact (hPL (embed t)).restrict Jd hJd (i4B.subset.trans hdR)
    have hHT : fF (H t : E → E) T := by
      rw [← dKC]
      exact (hPL (embed t)).restrict JT hJT (dKC.subset.trans hTR)
    refine ⟨hHd, hHT, ?_, hd.image hHd (H t).injective.injOn, ?_⟩
    · intro x hx
      rw [anh, hgr hx, add_comm x]
      change A (((t : ℝ) * r x) • v +ᵥ x) = (t : ℝ) * r x
      rw [A.map_vadd, map_smul, hv]
      change (t : ℝ) * r x * 1 + A x = (t : ℝ) * r x
      rw [aiW hx, mul_one, add_zero]
    · intro c
      obtain ⟨L, hL, hLp⟩ := ao2 t (htδ t) (H t) hHT (fun x _ => anh t x) c
      have hdomain : {x : E | x ∈ B ∧ c ∈ Icc (0 + (t : ℝ) * g (f (x, 0)))
          (upper x + (t : ℝ) * g (f (x, upper x)))} =
          {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g (f (x, 0)))
            (upper x + (t : ℝ) * g (f (x, upper x)))} := by
        ext x
        simp only [zero_add]
      let G := (Homeomorph.setCongr hdomain.symm).trans
        (L.trans (Homeomorph.setCongr rfl))
      refine ⟨G, hL.setCongr hdomain rfl, fun x => ?_⟩
      obtain ⟨p, aVK, anH, dvN, jw⟩ := hLp ⟨x, hdomain.symm ▸ x.property⟩
      exact ⟨p, aVK, anH, by simpa only [zero_add] using dvN, jw⟩
end Homeomorph
end
section
open Set Geometry bD2
namespace AffineMap
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem acTn (A : E →ᵃ[ℝ] ℝ) {v u w : E} {α β : ℝ}
    (hi : AffineIndependent ℝ ![v, u, w]) (hαβ : α < β)
    (kH : (A v < α ∧ β < A u ∧ β < A w) ∨
      (β < A v ∧ A u < α ∧ A w < α)) :
    (convexHull ℝ (insert v ({u, w} : Set E)) ∩ {x | A x = α} =
      segment ℝ (A.as1 v u α) (A.as1 v w α)) ∧
    ∃ H : (segment ℝ (A.as1 v u α) (A.as1 v w α) ×ˢ Icc α β : Set (E × ℝ)) ≃ₜ
        (convexHull ℝ (insert v ({u, w} : Set E)) ∩ {x | A x ∈ Icc α β} : Set E),
      H.f8 ∧
      (∀ p, A (H p) = (p : E × ℝ).2) ∧
      (∀ (x : E) (hx : x ∈ segment ℝ (A.as1 v u α) (A.as1 v w α)),
        (H ⟨(x, α), ⟨hx, ⟨le_rfl, hαβ.le⟩⟩⟩ : E) = x) ∧
      ∀ (e : Finset E), e.card = 2 → e ⊆ {v, u, w} →
        ∀ p : (segment ℝ (A.as1 v u α) (A.as1 v w α) ×ˢ Icc α β : Set (E × ℝ)),
          (p : E × ℝ).1 ∈ convexHull ℝ (e : Set E) ↔ (H p : E) ∈ convexHull ℝ (e : Set E) := by
  obtain ⟨adi, H, hH, ju, hbase, arf⟩ :=
    A.acSZ hi hαβ kH
  have aAb (z : E) (hz : z = u ∨ z = w) (t : ℝ) (ht : t ∈ Icc α β) :
      (A v < t ∧ t < A z) ∨ (A z < t ∧ t < A v) := by
    rcases kH with h | h <;> rcases hz with rfl | rfl
    · exact Or.inl ⟨h.1.trans_le ht.1, ht.2.trans_lt h.2.1⟩
    · exact Or.inl ⟨h.1.trans_le ht.1, ht.2.trans_lt h.2.2⟩
    · exact Or.inr ⟨h.2.1.trans_le ht.1, ht.2.trans_lt h.1⟩
    · exact Or.inr ⟨h.2.2.trans_le ht.1, ht.2.trans_lt h.1⟩
  have hne (z : E) (hz : z = u ∨ z = w) : A z ≠ A v := by
    rcases aAb z hz α ⟨le_rfl, hαβ.le⟩ with h | h
    · exact (h.1.trans h.2).ne'
    · exact (h.1.trans h.2).ne
  have hmem (z : E) (hz : z = u ∨ z = w) (t : ℝ) (ht : t ∈ Icc α β) :
      A.as1 v z t ∈ convexHull ℝ ({v, z} : Set E) := by
    rw [convexHull_pair]
    exact A.acTx (aAb z hz t ht)
  have hconst (x : E) (hx : x ∈ segment ℝ (A.as1 v u α) (A.as1 v w α)) :
      A x = α := by
    have hx' : x ∈ convexHull ℝ (insert v ({u, w} : Set E)) ∩ {x | A x = α} :=
      adi.symm ▸ hx
    exact hx'.2
  have hleft (p : (segment ℝ (A.as1 v u α) (A.as1 v w α) ×ˢ Icc α β : Set (E × ℝ))) :
      (p : E × ℝ).1 ∈ convexHull ℝ ({v, u} : Set E) ↔
      (H p : E) ∈ convexHull ℝ ({v, u} : Set E) := by
    apply H.rJL A hconst ju
      ((A.ku9 (hne u (Or.inl rfl))).mono (convexHull_subset_affineSpan _))
      (left_mem_segment ℝ _ _) (hmem u (Or.inl rfl) α ⟨le_rfl, hαβ.le⟩)
    intro t ht
    rw [(arf t ht).1]
    exact hmem u (Or.inl rfl) t ht
  have hright (p : (segment ℝ (A.as1 v u α) (A.as1 v w α) ×ˢ Icc α β : Set (E × ℝ))) :
      (p : E × ℝ).1 ∈ convexHull ℝ ({v, w} : Set E) ↔
      (H p : E) ∈ convexHull ℝ ({v, w} : Set E) := by
    apply H.rJL A hconst ju
      ((A.ku9 (hne w (Or.inr rfl))).mono (convexHull_subset_affineSpan _))
      (right_mem_segment ℝ _ _) (hmem w (Or.inr rfl) α ⟨le_rfl, hαβ.le⟩)
    intro t ht
    rw [(arf t ht).2]
    exact hmem w (Or.inr rfl) t ht
  have aso : Disjoint (convexHull ℝ ({u, w} : Set E)) {x | A x ∈ Icc α β} := by
    apply disjoint_left.mpr
    intro x hx hAx
    rcases kH with h | h
    · have hstrict : β < A x := convexHull_min
        (by
          rintro z (rfl | rfl)
          · exact h.2.1
          · exact h.2.2)
        ((convex_Ioi β).affine_preimage A) hx
      exact (not_lt_of_ge hAx.2) hstrict
    · have hstrict : A x < α := convexHull_min
        (by
          rintro z (rfl | rfl)
          · exact h.2.1
          · exact h.2.2)
        ((convex_Iio α).affine_preimage A) hx
      exact (not_lt_of_ge hAx.1) hstrict
  refine ⟨adi, H, hH, ju, hbase, ?_⟩
  intro e he hes p
  rcases Finset.nkY he hes with rfl | rfl | rfl
  · simpa only [Finset.coe_pair] using hleft p
  · simpa only [Finset.coe_pair] using hright p
  · simp only [Finset.coe_pair]
    have hsrc : (p : E × ℝ).1 ∉ convexHull ℝ ({u, w} : Set E) := by
      intro hx
      apply disjoint_left.mp aso hx
      change A (p : E × ℝ).1 ∈ Icc α β
      rw [hconst _ p.property.1]
      exact ⟨le_rfl, hαβ.le⟩
    exact iff_of_false hsrc (fun hx => disjoint_left.mp aso hx (H p).property.2)
end AffineMap
end
section
open Set NormedSpace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem ac0o
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (aS4 : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (bc9 : InjOn (NormedSpace.normalize : E → E) K.space)
    {C : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ e : K.space ≃ₜ
        (frontier C ∩ (NormedSpace.normalize ⁻¹'
          (NormedSpace.normalize '' K.space)) : Set E),
      e.f8 ∧ ∀ A : E →ₗ[ℝ] ℝ,
        K.aTV A.toAffineMap → ∀ x : K.space,
          (A (e x : E) = 0 ↔ A (x : E) = 0) ∧
          (0 ≤ A (e x : E) ↔ 0 ≤ A (x : E)) := by
  classical
  obtain ⟨D, hD, hDK, hmin⟩ := K.g0E hK
    (fun i => -(L i).toAffineMap)
  have hlin := hDK.i4s aS4
  have hrad : InjOn (NormedSpace.normalize : E → E) D.space :=
    bc9.mono hDK.aaN.subset
  have asP : (0 : E) ∉ D.space := by
    intro hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    exact (hlin s hs).b8f hzs
  let r : E → ℝ := fun x => (gauge C x)⁻¹
  have cW (x : E) (hx : x ∈ D.space) :
      0 < r x ∧ r x • x ∈ frontier C :=
    hC.c5G hcv hzero (fun he => asP (he ▸ hx))
  have hr (x : E) (hx : x ∈ D.vertices) : 0 < r x :=
    (cW x (D.vertices_subset_space hx)).1
  let R := D.cxv hlin hrad r hr
  have aJ4 : R.space ⊆ frontier C := by
    intro y hy
    obtain ⟨_, ⟨s, hs, rfl⟩, hys⟩ := mem_space_iff.mp hy
    rw [Finset.coe_image] at hys
    obtain ⟨i, hi⟩ := hmin s hs
    have aeu (v : E) (hv : v ∈ s) : L i (r v • v) = 1 := by
      apply i4Y L hL
        (hr v (D.ala hs hv))
      · intro j
        have h := hi v (subset_convexHull ℝ _ hv) j
        change -L i v ≤ -L j v at h
        exact neg_le_neg_iff.mp h
      · rw [← hrep]
        exact (cW v (D.subset_space hs hv)).2
    have hyC : y ∈ C := convexHull_min (by
      rintro _ ⟨v, hv, rfl⟩
      exact hC.isClosed.frontier_subset (cW v (D.subset_space hs hv)).2) hcv hys
    have hyi : L i y = 1 := (L i).g0v (by
      rintro _ ⟨v, hv, rfl⟩
      exact aeu v hv) y hys
    rw [hrep, eEE L hL]
    exact ⟨by simpa only [hrep, mem_ofPred_eq] using hyC, i, hyi⟩
  have fzu : NormedSpace.normalize '' R.space =
      NormedSpace.normalize '' K.space := by
    rw [D.ge1 hlin hrad r hr, hDK.aaN]
  have hRs : R.space = (frontier C ∩ (NormedSpace.normalize ⁻¹'
      (NormedSpace.normalize '' K.space)) : Set E) := by
    apply Subset.antisymm
    · exact fun y hy => ⟨aJ4 hy, fzu ▸ mem_image_of_mem _ hy⟩
    · rintro y ⟨hyC, i4Z⟩
      obtain ⟨z, hz, hzy⟩ := fzu.symm ▸ i4Z
      exact (hcv.bNb hzero (aJ4 hz) hyC hzy) ▸ hz
  obtain ⟨f, _, e, hf, _, hfv, hef, _⟩ :=
    D.geW hD hlin hrad r hr
  have he : e.f8 := ⟨f, ⟨D, hD, rfl, hf⟩, hef⟩
  refine ⟨(Homeomorph.setCongr hDK.aaN.symm).trans
    (e.trans (Homeomorph.setCongr hRs)), he.setCongr hDK.aaN hRs, ?_⟩
  intro A hA x
  change (A (e ⟨x, hDK.aaN.symm.subset x.property⟩ : E) = 0 ↔ A (x : E) = 0) ∧
    (0 ≤ A (e ⟨x, hDK.aaN.symm.subset x.property⟩ : E) ↔ 0 ≤ A (x : E))
  rw [hef]
  exact ⟨hf.kuC r hr hfv A
      (hDK.eEk hA) x (hDK.aaN.symm.subset x.property),
    hf.acNv r hr hfv A
      (hDK.eEk hA) x (hDK.aaN.symm.subset x.property)⟩
theorem qQv
    [Qg E] (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (hdisj : Disjoint C (K.link 0).space)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ e : (K.link 0).space ≃ₜ ((K.jZ 0).space ∩ frontier C : Set E),
      e.f8 ∧ ∀ A : E →ₗ[ℝ] ℝ,
        (K.link 0).aTV A.toAffineMap → ∀ x : (K.link 0).space,
          (A (e x : E) = 0 ↔ A (x : E) = 0) ∧
          (0 ≤ A (e x : E) ↔ 0 ≤ A (x : E)) := by
  obtain ⟨e, he, heA⟩ := (K.link 0).ac0o
    (bGT hK 0) (fun _ hs => cLt hs)
    K.ciF hC hcv hzero L hL hrep
  have heq := K.gW9 hC.isClosed hcv hzero hdisj
  exact ⟨e.trans (Homeomorph.setCongr heq), he.setCongr rfl heq, heA⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Set
theorem c8.mNF {d e q : Set (ℝ × ℝ)}
    (hd : c8 (ℝ × ℝ) d q) (he : c8 (ℝ × ℝ) e q) :
    d = e := by
  obtain ⟨n, P, hPi, hPe, hPq⟩ := hd.bIv
  have hdP : c8 (ℝ × ℝ) d (P.boundary ℝ) := by rwa [hPq]
  have heP : c8 (ℝ × ℝ) e (P.boundary ℝ) := by rwa [hPq]
  exact (hdP.kcm P hPe hPi).trans
    (heP.kcm P hPe hPi).symm
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.m3q {d e q : Set E}
    (hd : c8 (ℝ × ℝ) d q) (he : c8 (ℝ × ℝ) e q)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hdim : Module.finrank ℝ E = 3)
    {c : ℝ} (aiW : d ⊆ {x | A x = c}) (e4o : e ⊆ {x | A x = c}) :
    d = e := by
  let B := A - AffineMap.const ℝ E c
  have hB : B.linear ≠ 0 := by simpa [B] using hA
  have hdB : d ⊆ {x | B x = 0} := by
    intro x hx
    change A x - c = 0
    exact sub_eq_zero.mpr (aiW hx)
  have heB : e ⊆ {x | B x = 0} := by
    intro x hx
    change A x - c = 0
    exact sub_eq_zero.mpr (e4o hx)
  obtain ⟨a, r, _, hleft, _⟩ := B.ccX hB
    (F := ℝ × ℝ) (by simp [hdim, Module.finrank_prod])
  have hrd := hd.affine_image r (hleft.injOn.mono hdB)
  have hre := he.affine_image r (hleft.injOn.mono heB)
  exact (hleft.injOn.image_eq_image_iff hdB heB).mp (hrd.mNF hre)
end Set
end
section
open Set Geometry
namespace Set
variable {E F ι : Type*} [Qb E] [Qc ℝ E]
  [Qb F] [Qc ℝ F] [Finite ι]
theorem kus
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    (hpair : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)))
    {s r : Set E} (hr : r.Subsingleton) (hcover : s = r ∪ ⋃ i, (P i).boundary ℝ) :
    aP9 s 0 := by
  have hc := (gbP (fun i => (P i).boundary ℝ)).mpr hpair
  rw [← hc]
  apply i3V n P hP hr hcover
  intro i j hij
  rw [(hpair hij).inter_eq]
  exact empty_subset r
theorem acM0
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    (hpair : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)))
    {s : Set E} (hcover : s = ⋃ i, (P i).boundary ℝ)
    {m : ℕ} (Q : Polygon E (m + 3)) (hQi : Function.Injective Q)
    (hQe : Q.vH) (hsep : Disjoint (Q.boundary ℝ) s) :
    aP9 (Q.boundary ℝ ∪ s) 0 := by
  let N : Option ι → ℕ
    | none => m
    | some i => n i
  let R : ∀ i, Polygon E (N i + 3)
    | none => Q
    | some i => P i
  have hR (i : Option ι) : Function.Injective (R i) ∧ (R i).vH := by
    cases i with
    | none => exact ⟨hQi, hQe⟩
    | some i => exact hP i
  have hPs (i : ι) : (P i).boundary ℝ ⊆ s := by
    rw [hcover]
    exact subset_iUnion (fun i => (P i).boundary ℝ) i
  have e86 : Pairwise (fun i j => Disjoint ((R i).boundary ℝ) ((R j).boundary ℝ)) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact hsep.mono_right (hPs j)
    | some i =>
      cases j with
      | none => exact (hsep.mono_right (hPs i)).symm
      | some j => exact hpair (fun h => hij (congrArg some h))
  apply kus N R hR e86
    (r := ∅) subsingleton_empty
  rw [empty_union, iUnion_option, hcover]
theorem acM1 [FiniteDimensional ℝ E]
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    (hpair : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)))
    {s cap : Set E} (hcover : s = ⋃ i, (P i).boundary ℝ)
    (hcap : cap.Subsingleton ∨ ∃ d : Set E, c8 (ℝ × ℝ) d cap)
    (hsep : Disjoint cap s) : aP9 (cap ∪ s) 0 := by
  rcases hcap with hcap | ⟨d, hd⟩
  · exact kus n P hP hpair hcap
      (congrArg (cap ∪ ·) hcover)
  · obtain ⟨m, Q, hQi, hQe, hQb⟩ := hd.bIv
    rw [← hQb] at hsep ⊢
    exact acM0 n P hP hpair hcover Q hQi hQe hsep
end Set
end
section
open Set
namespace Geometry
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.rGn {S : Set E}
    {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ} (M : aml S A q β)
    {n : ℕ} (P : Polygon E (n + 3))
    (hPe : P.vH) (hPi : Function.Injective P)
    {d s s' : Set E} (hd : c8 (ℝ × ℝ) d (P.boundary ℝ))
    (hs : c8 (ℝ × ℝ) s (P.boundary ℝ))
    (hs' : c8 (ℝ × ℝ) s' (P.boundary ℝ))
    (hunion : s ∪ s' = S) (hinter : s ∩ s' = P.boundary ℝ)
    (hP : P.boundary ℝ ⊆ S ∩ {x | A x = 0})
    (kO : d ∩ closure ((s ∪ d) ∩ {x | 0 < A x}) ⊆ {q}) :
    ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ P.boundary ℝ →
        (M.chart p : E) ∈ s' ∧ ((M.chart p : E) ∈ s ↔ (p : E × ℝ).2 = 0) := by
  have hTS : M.collar ⊆ S :=
    (subset_union_left.trans M.cover.subset).trans inter_subset_left
  have atG := P.rIR hPe hPi M.chart M.height M.bottom hP
    M.cE1 q M.cpY (fun x hx => M.bVb x (hP hx))
    hs hs' (hTS.trans hunion.symm.subset) hinter (hP.trans inter_subset_right)
  rcases atG with acPe | hright
  · obtain ⟨ec⟩ := P.blL hPe hPi
    obtain ⟨x, hx⟩ :=
      (dZ1 (P.boundary ℝ) ec q).nonempty
    have cEr : x ∈ closure (s ∩ {y | 0 < A y}) :=
      M.chart.kuy M.height M.bottom (hP hx.1)
        (M.bVb x (hP hx.1) hx.2)
        (fun p hpx _ => (acPe p (hpx.symm ▸ hx.1)).1)
    have hxq : x = q := kO ⟨hd.1 hx.1,
      closure_mono (inter_subset_inter_left _ subset_union_left) cEr⟩
    exact (hx.2 hxq).elim
  · exact hright
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acNw
    {S s s' b d : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs : IsClosed s) (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (hinter : s ∩ s' ⊆ b) (hqs : q ∈ s) (hqd : q ∉ d)
    (hcap : d ∩ S = b) (hbd : b ⊆ d) (hd : d ⊆ {x | A x = 0})
    (N Ks Kd Kb : SimplicialComplex ℝ E)
    (hN : N.faces.Finite) (hKs : Ks.faces.Finite) (blV : Ks.space = s)
    (hKd : Kd.faces.Finite) (dvK : Kd.space = d)
    (hKb : Kb.faces.Finite) (e5O : Kb.space = b)
    (hB : S ∩ {x | A x = 0} = b ∪ N.space) (hdN : d ∩ N.space ⊆ {q})
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → (M.chart p : E) ∈ s)
    {g : E → ℝ} (hg : fF g M.collar)
    (hgN : ∀ x ∈ N.space, g x = 0) (hgR : ∀ x ∈ M.residual, g x = 0)
    (v : E) (hv : A.linear v = 1) {ε : ℝ} (hε : 0 < ε)
    (H : Icc (-ε) ε → E ≃ₜ E)
    (ahv : ∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
      fF (H t : E → E) L.space)
    (oA : ∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v)
    (hall : ∀ t : Icc (-ε) ε, 0 < (t : ℝ) →
      (∀ x, A x ≤ A (H t x)) ∧
      (∀ x ∈ s, A x < 0 → H t x = x) ∧
      (∀ x, β ≤ A x → H t x = x) ∧
      ((H t '' (s ∪ d)) ∩ {x | A x = 0} = (((s ∪ d) ∩ {x | A x = 0}) \ d))) :
    ∃ t : Icc (-ε) ε, 0 < (t : ℝ) ∧
      Nonempty (aml (H t '' (s ∪ d)) A q β) := by
  have hqN : q ∈ N.space :=
    (hB.subset ⟨M.cWE, M.cpV⟩).resolve_left (fun hb => hqd (hbd hb))
  apply M.rG1 hs hs' hunion hinter hqs hcap hbd hd
    N Ks Kd Kb hN hKs blV hKd dvK hKb e5O hB hdN aeG hg hgN (hgN q hqN)
    hgR v hv hε H ahv oA
  intro t ht
  obtain ⟨aD3, hneg, tW, hzero⟩ := hall t ht
  exact ⟨aD3, hneg, tW, hzero.trans (M.rHr
    (subset_union_left.trans hunion.subset) hqs hB hbd hdN hqd)⟩
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acMd
    {S s s' b d : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs : IsClosed s) (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (hinter : s ∩ s' ⊆ b) (hqs : q ∈ s) (hqb : q ∈ b)
    (hcap : d ∩ S = b) (hbd : b ⊆ d) (hd : d ⊆ {x | A x = 0})
    (N Ks Kd Kb : SimplicialComplex ℝ E)
    (hN : N.faces.Finite) (hKs : Ks.faces.Finite) (blV : Ks.space = s)
    (hKd : Kd.faces.Finite) (dvK : Kd.space = d)
    (hKb : Kb.faces.Finite) (e5O : Kb.space = b)
    (hB : S ∩ {x | A x = 0} = b ∪ N.space) (hdN : d ∩ N.space ⊆ {q})
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → (M.chart p : E) ∈ s)
    {g : E → ℝ} (hg : fF g M.collar)
    (hgN : ∀ x ∈ N.space, g x = 0) (hgq : g q = 0)
    (hgR : ∀ x ∈ M.residual, g x = 0)
    (v : E) (hv : A.linear v = 1) {ε : ℝ} (hε : 0 < ε)
    (H : Icc (-ε) ε → E ≃ₜ E)
    (ahv : ∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
      fF (H t : E → E) L.space)
    (oA : ∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v)
    (hall : ∀ t : Icc (-ε) ε, 0 < (t : ℝ) →
      (∀ x, A x ≤ A (H t x)) ∧
      (∀ x ∈ s, A x < 0 → H t x = x) ∧
      (∀ x, β ≤ A x → H t x = x) ∧
      ((H t '' (s ∪ d)) ∩ {x | A x = 0} =
        (((s ∪ d) ∩ {x | A x = 0}) \ d) ∪ (d ∩ {q}))) :
    ∃ t : Icc (-ε) ε, 0 < (t : ℝ) ∧
      Nonempty (aml (H t '' (s ∪ d)) A q β) := by
  apply M.rG1 hs hs' hunion hinter hqs hcap hbd hd
    N Ks Kd Kb hN hKs blV hKd dvK hKb e5O hB hdN aeG hg hgN hgq
    hgR v hv hε H ahv oA
  intro t ht
  obtain ⟨aD3, hneg, tW, hzero⟩ := hall t ht
  exact ⟨aD3, hneg, tW, hzero.trans (M.rGo
    (subset_union_left.trans hunion.subset) hB hcap hbd hdN (hbd hqb))⟩
end Geometry
end
section
open Set bc6
namespace Geometry
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem abPN
    {F S : Set E} (arc disk : Bool × Bool → Set E) (a b : E) (A : E → ℝ)
    (aPM : ∀ i, c8 ℝ (arc i) {a, b})
    (cxh : Pairwise (fun i j => arc i ∩ arc j = {a, b}))
    (aSZ : ∀ i, c8 (ℝ × ℝ) (disk i)
      (arc (false, i.2) ∪ arc (true, i.1)))
    (kS : ∀ i, disk i ∩ (⋃ k, arc k) = arc (false, i.2) ∪ arc (true, i.1))
    (hpair : Pairwise (fun i j => disk i ∩ disk j ⊆ ⋃ k, arc k))
    (oL : (⋃ i, disk i) = F)
    (ace : ∀ i : Bool, arc (true, i) = (F ∩ S) ∩ {x | bHh i (A x)})
    (ju : ∀ i : Bool, disk (i, false) ∪ disk (i, true) =
      F ∩ {x | bHh i (A x)})
    (ψ : Bool → (ℝ × ℝ) → E) (r : Bool → ℝ) (j : Bool)
    (mo : ∀ k, ψ k '' ({0} ×ˢ uIcc 0 (r k)) ⊆ arc (false, j))
    (abH : ∀ k, ψ k '' ({0} ×ˢ uIcc 0 (-r k)) ⊆ arc (false, !j)) :
    ∃ cjo dJU : Bool × Bool → Set E,
      (∀ i, cjo (true, i) = arc (true, i)) ∧
      (∀ i, cjo (false, i) = arc (false, if i then !j else j)) ∧
      (∀ i, dJU i = disk (i.1, if i.2 then !j else j)) ∧
      (⋃ i, cjo i) = (⋃ i, arc i) ∧
      (∀ i, c8 ℝ (cjo i) {a, b}) ∧
      Pairwise (fun i l => cjo i ∩ cjo l = {a, b}) ∧
      (∀ i, c8 (ℝ × ℝ) (dJU i)
        (cjo (false, i.2) ∪ cjo (true, i.1))) ∧
      (∀ i, dJU i ∩ (⋃ k, cjo k) = cjo (false, i.2) ∪ cjo (true, i.1)) ∧
      Pairwise (fun i l => dJU i ∩ dJU l ⊆ ⋃ k, cjo k) ∧
      (⋃ i, dJU i) = F ∧
      (∀ i : Bool, cjo (true, i) = (F ∩ S) ∩ {x | bHh i (A x)}) ∧
      (∀ i : Bool, dJU (i, false) ∪ dJU (i, true) =
        F ∩ {x | bHh i (A x)}) ∧
      ∀ i k : Bool,
        ψ k '' ({0} ×ˢ uIcc 0 (if i then -r k else r k)) ⊆ cjo (false, i) := by
  let σ : Bool → Bool := fun i => if i then !j else j
  let τ : Bool × Bool → Bool × Bool := fun i =>
    (i.1, if i.1 then i.2 else σ i.2)
  let υ : Bool × Bool → Bool × Bool := fun i => (i.1, σ i.2)
  have hτ : Function.Involutive τ := by
    rintro ⟨i, k⟩
    cases j <;> cases i <;> cases k <;> rfl
  have hυ : Function.Involutive υ := by
    rintro ⟨i, k⟩
    cases j <;> cases i <;> cases k <;> rfl
  let cjo : Bool × Bool → Set E := arc ∘ τ
  let dJU : Bool × Bool → Set E := disk ∘ υ
  have r7 : (⋃ i, cjo i) = (⋃ i, arc i) := hτ.surjective.iUnion_comp arc
  have hcover : (⋃ i, dJU i) = F := (hυ.surjective.iUnion_comp disk).trans oL
  refine ⟨cjo, dJU, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    r7, fun i => aPM (τ i), ?_, fun i => aSZ (υ i), ?_, ?_, hcover,
    ace, ?_, ?_⟩
  · intro i l hil
    exact cxh (fun h => hil (hτ.injective h))
  · intro i
    change disk (υ i) ∩ (⋃ k, cjo k) = _
    rw [r7]
    exact kS (υ i)
  · intro i l hil
    change disk (υ i) ∩ disk (υ l) ⊆ ⋃ k, cjo k
    rw [r7]
    exact hpair (fun h => hil (hυ.injective h))
  · intro i
    cases j
    · exact ju i
    · exact (union_comm (disk (i, true)) (disk (i, false))).trans (ju i)
  · intro i k
    cases i
    · exact mo k
    · exact abH k
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem rz2
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s) :
    ∃ U : Set E, IsOpen U ∧
      intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ U ∧
      (∀ t ∈ K.faces, (convexHull ℝ (t : Set E) ∩ U).Nonempty → t = s) ∧
      Disjoint U (intrinsicFrontier ℝ (convexHull ℝ (s : Set E))) := by
  let T := {t : Finset E | t ∈ K.faces ∧ t ≠ s}
  have hT : T.Finite := hK.subset fun _ ht => ht.1
  let D := ⋃ t ∈ T, convexHull ℝ (t : Set E)
  have hD : IsClosed D :=
    (hT.isCompact_biUnion (fun t _ => t.finite_toSet.isCompact_convexHull ℝ)).isClosed
  let F := intrinsicFrontier ℝ (convexHull ℝ (s : Set E))
  have hF : IsClosed F := isClosed_intrinsicFrontier
    (affineSpan ℝ (convexHull ℝ (s : Set E))).closed_of_finiteDimensional
  let U := Dᶜ ∩ Fᶜ
  refine ⟨U, hD.isOpen_compl.inter hF.isOpen_compl, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · intro hxD
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxD
      exact ht.2 (hmax t ht.1 (K.aIr hs ht.1 hx hxt))
    · intro hxF
      change x ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) at hxF
      rw [← intrinsicClosure_sdiff_intrinsicInterior] at hxF
      exact hxF.2 hx
  · intro t ht nZ
    by_contra hts
    obtain ⟨x, hxt, hxU⟩ := nZ
    exact hxU.1 (mem_iUnion₂.mpr ⟨t, ⟨ht, hts⟩, hxt⟩)
  · exact disjoint_left.mpr fun _ hxU hxF => hxU.2 hxF
theorem acKh [Qg E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s)
    {S W : Set E} (hS : Qe S) (i3N : Convex ℝ S) (cAY : (0 : E) ∈ S)
    (e5v : S ⊆ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hW : IsOpen W) (hSW : S ⊆ W)
    (M : SimplicialComplex ℝ E) (hMK : M.space = K.space)
    (ab8 : (M.jZ 0).space = convexHull ℝ (s : Set E))
    (ace : (M.link 0).space = intrinsicFrontier ℝ (convexHull ℝ (s : Set E)))
    {ι : Type*} [Finite ι] [Nonempty ι] (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ (C : Set E) (L : Finset (E →ₗ[ℝ] ℝ)) (J : SimplicialComplex ℝ E),
      Qe C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧
      S ⊆ interior C ∧ C ⊆ W ∧ Disjoint C (M.link 0).space ∧
      M.space ∩ C = (M.jZ 0).space ∩ C ∧
      (∀ t ∈ K.faces, (convexHull ℝ (t : Set E) ∩ C).Nonempty →
        (0 : E) ∈ convexHull ℝ (t : Set E)) ∧
      L.Nonempty ∧ (∀ A ∈ L, A ≠ 0) ∧ C = {x | ∀ A ∈ L, A x ≤ 1} ∧
      J.faces.Finite ∧ J.space = frontier C := by
  obtain ⟨U, hU, hSU, n8, cW⟩ :=
    K.rz2 hK hs hmax
  obtain ⟨C, L, J, hC, hcv, hSC, rIN, dEB, hL, hrep, hJ, hJC⟩ :=
    hS.qQa i3N cAY
      (hU.inter hW) (fun _ hx => ⟨hSU (e5v hx), hSW hx⟩) c
  have hCU : C ⊆ U := rIN.trans inter_subset_left
  have dZ7 (t : Finset E) (ht : t ∈ K.faces)
      (nZ : (convexHull ℝ (t : Set E) ∩ C).Nonempty) : t = s := by
    obtain ⟨x, hxt, hxC⟩ := nZ
    exact n8 t ht ⟨x, hxt, hCU hxC⟩
  have hdisj : Disjoint C (M.link 0).space := by
    rw [ace]
    exact cW.mono_left hCU
  have hlocal : M.space ∩ C = (M.jZ 0).space ∩ C := by
    rw [hMK, ab8]
    ext x
    constructor
    · rintro ⟨hxK, hxC⟩
      obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxK
      exact ⟨dZ7 t ht ⟨x, hxt, hxC⟩ ▸ hxt, hxC⟩
    · rintro ⟨hxs, hxC⟩
      exact ⟨K.convexHull_subset_space hs hxs, hxC⟩
  refine ⟨C, L, J, hC, hcv, hSC cAY, hSC,
    rIN.trans inter_subset_right, hdisj, hlocal, ?_, dEB, hL, hrep, hJ, hJC⟩
  intro t ht nZ
  rw [dZ7 t ht nZ]
  exact intrinsicInterior_subset (e5v cAY)
end Geometry.SimplicialComplex
end
section
open Set Geometry unitInterval
namespace OpenPartialHomeomorph
variable {E F M ι : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qc ℝ F]
  [FiniteDimensional ℝ F] [Qd M] [T2Space M]
  [Qh M]
theorem rdF
    (e : ι → Qa M F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hLK : L.space ⊆ K.space) {f : E → M} (hf : Qj f K.space)
    (hfL : e5 e f L.space)
    {W : Set M} (hW : IsOpen W) (hfW : MapsTo f K.space W) :
    ∃ q : E → M, e5 e q K.space ∧ EqOn q f L.space ∧
      MapsTo q K.space W ∧
      ∃ R : C(I × K.space, M), (∀ z, R z ∈ W) ∧
        (∀ x : K.space, R (0, x) = f x) ∧
        (∀ x : K.space, R (1, x) = q x) ∧
        ∀ (t : I) (x : K.space), (x : E) ∈ L.space → R (t, x) = f x := by
  classical
  let A := f '' K.space
  have hA : Qe A := (K.adC hK).image_of_continuousOn hf
  have hAW : A ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfW hx
  obtain ⟨s, Fmap, C, J, H, _, hAC, hCW, hJ, hFc, akw, hH, abp⟩ :=
    dgH e lV hcover hA hW hAW
  have hfC : MapsTo f K.space C := fun x hx =>
    interior_subset (hAC (mem_image_of_mem f hx))
  have hfJ : MapsTo (Fmap ∘ f) K.space J.space := by
    intro x hx
    rw [Function.comp_apply, ← hH ⟨f x, hfC hx⟩]
    exact (H ⟨f x, hfC hx⟩).property
  have ni0 : fF (Fmap ∘ f) L.space :=
    hfL.aQN L hL akw
  obtain ⟨g, hg, a5W, hgJ, T, hTJ, hT0, hT1, bUC⟩ :=
    K.acJk J hK hJ
      (hFc.comp_continuousOn hf) hfJ hLK ni0
  let q : E → M := fun x => if hx : x ∈ K.space then
    (H.symm ⟨g x, hgJ hx⟩ : M) else f x
  have hq (x : E) (hx : x ∈ K.space) :
      q x = (H.symm ⟨g x, hgJ hx⟩ : M) := by
    dsimp only [q]
    rw [dif_pos hx]
  have hgc : Qf (fun x : K.space => (⟨g x, hgJ x.property⟩ : J.space)) :=
    (hg.continuousOn.comp_continuous continuous_subtype_val
      (fun x => x.property)).subtype_mk _
  have hqc : Qj q K.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp (H.symm.continuous.comp hgc)).congr
      (fun x => (hq x x.property).symm)
  have hqC : MapsTo q K.space C := by
    intro x hx
    rw [hq x hx]
    exact (H.symm ⟨g x, hgJ hx⟩).property
  have hFq : EqOn (Fmap ∘ q) g K.space := by
    intro x hx
    change Fmap (q x) = g x
    rw [hq x hx]
    exact (hH (H.symm ⟨g x, hgJ hx⟩)).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply ⟨g x, hgJ hx⟩))
  have akv : e5 e q K.space :=
    fuR e Fmap C abp K hK hqc hqC hg hFq
  have aNc (x : E) (hx : x ∈ K.space) (z : J.space)
      (hz : (z : s → ℝ × F) = Fmap (f x)) : (H.symm z : M) = f x := by
    have hzH : z = H ⟨f x, hfC hx⟩ :=
      Subtype.ext (hz.trans (hH ⟨f x, hfC hx⟩).symm)
    rw [hzH, H.symm_apply_apply]
  let R : C(I × K.space, M) :=
    ⟨fun z => (H.symm ⟨T z, hTJ z⟩ : M),
      continuous_subtype_val.comp (H.symm.continuous.comp
        (T.continuous.subtype_mk hTJ))⟩
  refine ⟨q, akv, ?_, fun x hx => hCW (hqC hx), R, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hq x (hLK hx)]
    exact aNc x (hLK hx) ⟨g x, hgJ (hLK hx)⟩ (a5W hx)
  · intro z
    exact hCW (H.symm ⟨T z, hTJ z⟩).property
  · intro x
    exact aNc x x.property ⟨T (0, x), hTJ (0, x)⟩ (hT0 x)
  · intro x
    change (H.symm ⟨T (1, x), hTJ (1, x)⟩ : M) = q x
    rw [hq x x.property]
    apply congrArg (fun z : J.space => (H.symm z : M))
    exact Subtype.ext (hT1 x)
  · intro t x hx
    exact aNc x x.property ⟨T (t, x), hTJ (t, x)⟩ (bUC t x hx)
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace AffineMap
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acKZ (A : E →ᵃ[ℝ] ℝ)
    {s : Finset E} {q : E} {β : ℝ} (hβ : 0 < β) {S : Set (E × ℝ)}
    (hsource : (q ∉ s ∧ S = (convexHull ℝ (s : Set E) ∩ {x | A x = 0}) ×ˢ Icc 0 β) ∨
      ∃ w : E, q ∈ s ∧ q ≠ w ∧ w ∈ convexHull ℝ ((s : Set E) \ {q}) ∧
        (convexHull ℝ (s : Set E) ∩ {x | A x = 0} = segment ℝ q w) ∧
        S = aKz.cdE q w β) :
    ∃ a : E →ᴬ[ℝ] ℝ,
      (∀ x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, a x ∈ Icc 0 β) ∧
      S = {p : E × ℝ | p.1 ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (a p.1)} ∧
      ((q ∉ s ∧ a = ContinuousAffineMap.const ℝ E β) ∨
        ∃ w : E, q ∈ s ∧ q ≠ w ∧ w ∈ convexHull ℝ ((s : Set E) \ {q}) ∧
          (convexHull ℝ (s : Set E) ∩ {x | A x = 0} = segment ℝ q w) ∧
          a q = 0 ∧ a w = β) := by
  rcases hsource with ⟨hqs, hS⟩ | ⟨w, hqs, hqw, hw, hsec, hS⟩
  · exact ⟨ContinuousAffineMap.const ℝ E β, fun _ _ => ⟨hβ.le, le_rfl⟩,
      hS, Or.inl ⟨hqs, rfl⟩⟩
  · obtain ⟨a, haq, haw, hbound, sW⟩ := aKz.acMc hqw hβ
    refine ⟨a, fun x hx => hbound x (hsec ▸ hx), ?_,
      Or.inr ⟨w, hqs, hqw, hw, hsec, haq, haw⟩⟩
    rw [hS, hsec]
    exact sW
end AffineMap
end
section
open Set
namespace wZ
noncomputable def aRz (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.1 ≤ L then (coordinate L p.1 p.2, p.2)
  else if p.1 ≤ 2 * L then (L - p.2, coordinate L (p.1 - L) p.2)
  else if p.1 ≤ 3 * L then (L - coordinate L (p.1 - 2 * L) p.2, L - p.2)
  else (p.2, L - coordinate L (p.1 - 3 * L) p.2)
theorem acKG {L d : ℝ} (hd : 0 ≤ d) (oT : 4 * d < L) :
    Qf (fun p : ℝ × Icc (-d) d => aRz L (p.1, p.2)) := by
  have hL : 0 < L := by linarith
  have ht (p : ℝ × Icc (-d) d) : 4 * |(p.2 : ℝ)| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr p.2.property) (by norm_num)) oT
  let f₀ : ℝ × Icc (-d) d → ℝ × ℝ := fun p => (coordinate L p.1 p.2, p.2)
  let f₁ : ℝ × Icc (-d) d → ℝ × ℝ := fun p => (L - p.2, coordinate L (p.1 - L) p.2)
  let f₂ : ℝ × Icc (-d) d → ℝ × ℝ :=
    fun p => (L - coordinate L (p.1 - 2 * L) p.2, L - p.2)
  let f₃ : ℝ × Icc (-d) d → ℝ × ℝ :=
    fun p => (p.2, L - coordinate L (p.1 - 3 * L) p.2)
  have hc₀ : Continuous f₀ := by unfold f₀ coordinate cNd; fun_prop
  have hc₁ : Continuous f₁ := by unfold f₁ coordinate cNd; fun_prop
  have hc₂ : Continuous f₂ := by unfold f₂ coordinate cNd; fun_prop
  have hc₃ : Continuous f₃ := by unfold f₃ coordinate cNd; fun_prop
  have hc₂₃ : Qf (fun p : ℝ × Icc (-d) d => if p.1 ≤ 3 * L then f₂ p else f₃ p) := by
    apply hc₂.if_le hc₃ continuous_fst continuous_const
    intro p hp
    have h₁ : p.1 - 2 * L = L := by linarith
    have h₂ : p.1 - 3 * L = 0 := by linarith
    simp only [f₂, f₃, h₁, h₂, (bHg (ht p)).1,
      (bHg (ht p)).2, sub_sub_cancel]
  have acKI : Qf (fun p : ℝ × Icc (-d) d => if p.1 ≤ 2 * L then f₁ p
      else if p.1 ≤ 3 * L then f₂ p else f₃ p) := by
    apply hc₁.if_le hc₂₃ continuous_fst continuous_const
    intro p hp
    rw [if_pos (show p.1 ≤ 3 * L by linarith)]
    have h₁ : p.1 - L = L := by linarith
    have h₂ : p.1 - 2 * L = 0 := by linarith
    simp only [f₁, f₂, h₁, h₂, (bHg (ht p)).1,
      (bHg (ht p)).2]
  apply hc₀.if_le acKI continuous_fst continuous_const
  intro p hp
  rw [if_pos (show p.1 ≤ 2 * L by linarith)]
  simp only [f₀, f₁, hp, sub_self, (bHg (ht p)).1,
    (bHg (ht p)).2]
theorem rGT {L t : ℝ} (ht : 4 * |t| < L) :
    aRz L (0, t) = aRz L (4 * L, t) := by
  have hL : 0 < L := by linarith [abs_nonneg t]
  have h₀ : (0 : ℝ) ≤ L := hL.le
  have h₁ : ¬ 4 * L ≤ L := by linarith
  have h₂ : ¬ 4 * L ≤ 2 * L := by linarith
  have h₃ : ¬ 4 * L ≤ 3 * L := by linarith
  have hsub : 4 * L - 3 * L = L := by ring
  simp only [aRz, h₀, h₁, h₂, h₃, if_true, if_false,
    hsub, (bHg ht).1, (bHg ht).2, sub_sub_cancel]
noncomputable def aen (L : ℝ) (hL : 0 < L)
    (p : Qi (4 * L) × ℝ) : ℝ × ℝ :=
  letI : Fact (0 < 4 * L) := ⟨by linarith⟩
  AddCircle.liftIco (4 * L) 0 (fun s => aRz L (s, p.2)) p.1
theorem bBr {L t s : ℝ} (hL : 0 < L) (ht : 4 * |t| < L)
    (hs : s ∈ Icc 0 (4 * L)) :
    aen L hL ((s : Qi (4 * L)), t) = aRz L (s, t) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  exact AddCircle.gak (f := fun u => aRz L (u, t))
    (rGT ht) hs
theorem kiU {L d : ℝ} (hd : 0 ≤ d) (oT : 4 * d < L) :
    Qf (fun p : Qi (4 * L) × Icc (-d) d =>
      aen L (by linarith) (p.1, p.2)) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  apply AddCircle.gVx (fun p : ℝ × Icc (-d) d =>
    aRz L (p.1, p.2))
  · exact (acKG hd oT).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro t
    exact rGT
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr t.property) (by norm_num)) oT)
theorem rFH {L s t : ℝ} (hL : 0 < L) (ht : 4 * |t| < L)
    (hleft : 2 * |t| ≤ s) (hright : 2 * |t| ≤ L - s) :
    aen L hL ((s : Qi (4 * L)), t) = (s, t) := by
  have hs : s ∈ Icc 0 L := by constructor <;> linarith [abs_nonneg t]
  rw [bBr hL ht ⟨hs.1, by linarith [hs.2]⟩]
  simp only [aRz, hs.2, if_true, rjg hleft hright]
end wZ
end
section
open Set Geometry
namespace aJT
noncomputable def rotation : Fin 4 → (ℝ × ℝ) →ᴬ[ℝ] (ℝ × ℝ) :=
  let x := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let y := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  ![x.prod y, (-y).prod x, (-x).prod (-y), y.prod (-x)]
def cNc (a b : ℝ) : Fin 4 → Set (ℝ × ℝ) :=
  ![ab0 a b,
    {p | -p.1 ∈ Icc a b ∧ p.2 ∈ Icc p.1 (-p.1)},
    {p | -p.2 ∈ Icc a b ∧ p.1 ∈ Icc p.2 (-p.2)},
    {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (-p.1) p.1}]
def shell (a b : ℝ) : Set (ℝ × ℝ) := {p | ‖p‖ ∈ Icc a b}
theorem rotation_injective (i : Fin 4) : Function.Injective (rotation i) := by
  fin_cases i <;> intro p q he
  all_goals
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp [rotation] at hx hy
    exact Prod.ext (by linarith) (by linarith)
theorem rFZ (i : Fin 4) (r : ℝ) (p : ℝ × ℝ) :
    rotation i (r • p) = r • rotation i p := by
  fin_cases i <;> apply Prod.ext <;> dsimp [rotation] <;> ring
theorem i3E (i : Fin 4) (p : ℝ × ℝ) : ‖rotation i p‖ = ‖p‖ := by
  fin_cases i <;> simp [rotation, Prod.norm_def, Real.norm_eq_abs, max_comm]
theorem i3F {a b : ℝ} {p : ℝ × ℝ} (hp : p ∈ ab0 a b) :
    ‖p‖ = p.2 := by
  have hy : 0 ≤ p.2 := by linarith [hp.2.1, hp.2.2]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hy, max_eq_right (abs_le.mpr hp.2)]
theorem rFX (a b : ℝ) (i : Fin 4) :
    rotation i '' ab0 a b = cNc a b i := by
  fin_cases i
  · change (fun p : ℝ × ℝ => (p.1, p.2)) '' ab0 a b = ab0 a b
    exact image_id _
  · ext p
    change p ∈ (fun q : ℝ × ℝ => (-q.2, q.1)) '' ab0 a b ↔
      -p.1 ∈ Icc a b ∧ p.2 ∈ Icc p.1 (-p.1)
    constructor
    · rintro ⟨q, ⟨hr, hx⟩, rfl⟩
      simpa only [neg_neg] using And.intro hr hx
    · rintro ⟨hr, hx⟩
      refine ⟨(p.2, -p.1), ⟨hr, ?_⟩, Prod.ext (neg_neg _) rfl⟩
      simpa only [neg_neg] using hx
  · ext p
    change p ∈ (fun q : ℝ × ℝ => (-q.1, -q.2)) '' ab0 a b ↔
      -p.2 ∈ Icc a b ∧ p.1 ∈ Icc p.2 (-p.2)
    constructor
    · rintro ⟨q, ⟨hr, hx⟩, rfl⟩
      refine ⟨by simpa only [neg_neg] using hr, ?_⟩
      constructor <;> linarith [hx.1, hx.2]
    · rintro ⟨hr, hx⟩
      refine ⟨(-p.1, -p.2), ⟨hr, ?_⟩, Prod.ext (neg_neg _) (neg_neg _)⟩
      constructor <;> linarith [hx.1, hx.2]
  · ext p
    change p ∈ (fun q : ℝ × ℝ => (q.2, -q.1)) '' ab0 a b ↔
      p.1 ∈ Icc a b ∧ p.2 ∈ Icc (-p.1) p.1
    constructor
    · rintro ⟨q, ⟨hr, hx⟩, rfl⟩
      exact ⟨hr, by constructor <;> linarith [hx.1, hx.2]⟩
    · rintro ⟨hr, hx⟩
      exact ⟨(-p.2, p.1), ⟨hr, by constructor <;> linarith [hx.1, hx.2]⟩,
        Prod.ext rfl (neg_neg _)⟩
theorem rFY (a b : ℝ) (i : Fin 4) :
    cNc a b i ⊆ shell a b := by
  rw [← rFX]
  rintro _ ⟨p, hp, rfl⟩
  change ‖rotation i p‖ ∈ Icc a b
  rw [i3E, i3F hp]
  exact hp.1
theorem i3D (a b : ℝ) : (⋃ i, cNc a b i) = shell a b := by
  apply Subset.antisymm
  · exact iUnion_subset fun i => rFY a b i
  · intro p hp
    have hn : max |p.1| |p.2| ∈ Icc a b := by
      simpa only [shell, mem_ofPred_eq, Prod.norm_def, Real.norm_eq_abs] using hp
    rcases le_total |p.1| |p.2| with hxy | hyx
    · rw [max_eq_right hxy] at hn
      by_cases hy : 0 ≤ p.2
      · rw [abs_of_nonneg hy] at hn hxy
        exact mem_iUnion.mpr ⟨0, hn, abs_le.mp hxy⟩
      · rw [abs_of_neg (lt_of_not_ge hy)] at hn hxy
        refine mem_iUnion.mpr ⟨2, hn, ?_⟩
        simpa only [mem_Icc, neg_neg] using abs_le.mp hxy
    · rw [max_eq_left hyx] at hn
      by_cases hx : 0 ≤ p.1
      · rw [abs_of_nonneg hx] at hn hyx
        exact mem_iUnion.mpr ⟨3, hn, abs_le.mp hyx⟩
      · rw [abs_of_neg (lt_of_not_ge hx)] at hn hyx
        refine mem_iUnion.mpr ⟨1, hn, ?_⟩
        simpa only [mem_Icc, neg_neg] using abs_le.mp hyx
end aJT
end
section
open Set Geometry
namespace Polygon
variable {E ι : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]
theorem acKD
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hPe : ∀ i, (P i).vH) (hPi : ∀ i, Function.Injective (P i))
    {s₀ s₁ r t₀ t₁ : Set E} (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁)
    (A : E →ᵃ[ℝ] ℝ) (j8 : s₀ ∩ s₁ ⊆ {x | A x = 0})
    {c : ℝ} (hc : c ≠ 0)
    (adi : (s₀ ∪ s₁) ∩ {x | A x = c} = r ∪ ⋃ i, (P i).boundary ℝ)
    (hpair : Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ r))
    (e₀ : (s₀ ∩ {x | A x = c} : Set E) ≃ₜ t₀) (he₀ : e₀.f8)
    (e₁ : (s₁ ∩ {x | A x = c} : Set E) ≃ₜ t₁) (he₁ : e₁.f8) :
    ∃ (I : Set ι) (f₀ f₁ : E → E)
      (N₀ : I → ℕ) (Q₀ : ∀ i, Polygon E (N₀ i + 3))
      (N₁ : (Iᶜ : Set ι) → ℕ) (Q₁ : ∀ i, Polygon E (N₁ i + 3)),
      (∀ x : (s₀ ∩ {x | A x = c} : Set E), (e₀ x : E) = f₀ x) ∧
      (∀ x : (s₁ ∩ {x | A x = c} : Set E), (e₁ x : E) = f₁ x) ∧
      (∀ i, Function.Injective (Q₀ i) ∧ (Q₀ i).vH ∧
        (Q₀ i).boundary ℝ = f₀ '' (P i).boundary ℝ) ∧
      (∀ i, Function.Injective (Q₁ i) ∧ (Q₁ i).vH ∧
        (Q₁ i).boundary ℝ = f₁ '' (P i).boundary ℝ) ∧
      t₀ = f₀ '' (r ∩ s₀) ∪ ⋃ i, (Q₀ i).boundary ℝ ∧
      t₁ = f₁ '' (r ∩ s₁) ∪ ⋃ i, (Q₁ i).boundary ℝ ∧
      Pairwise (fun i j => (Q₀ i).boundary ℝ ∩ (Q₀ j).boundary ℝ ⊆ f₀ '' (r ∩ s₀)) ∧
      Pairwise (fun i j => (Q₁ i).boundary ℝ ∩ (Q₁ j).boundary ℝ ⊆ f₁ '' (r ∩ s₁)) ∧
      aJW (fun i => (Q₀ i).boundary ℝ) +
        aJW (fun i => (Q₁ i).boundary ℝ) ≤
        aJW (fun i => (P i).boundary ℝ) := by
  obtain ⟨I, hI, hIc, _, ⟨f₀, N₀, Q₀, _, j16, hQ₀, a5N, djI⟩,
      ⟨f₁, N₁, Q₁, _, rJl, hQ₁, a8F, i3U⟩⟩ :=
    acQm n P hPe hPi hs₀ hs₁ A j8 hc
      adi hpair e₀ he₀ e₁ he₁
  have rJm (i : ι) : (P i).boundary ℝ ⊆ {x | A x = c} := by
    intro x hx
    exact (adi.symm.subset (Or.inr (mem_iUnion.mpr ⟨i, hx⟩))).2
  have acQn : aJW (fun i => (Q₀ i).boundary ℝ) =
      aJW (fun i : I => (P i).boundary ℝ) := by
    calc
      aJW (fun i => (Q₀ i).boundary ℝ) =
          aJW (fun i : I => f₀ '' (P i).boundary ℝ) :=
        congrArg aJW (funext (fun i => (hQ₀ i).2.2))
      _ = aJW (fun i : I => (P i).boundary ℝ) :=
        e₀.i34 (fun i : I => (P i).boundary ℝ)
          (fun i x hx => ⟨hI i i.property hx, rJm i hx⟩) f₀ j16
  have m23 : aJW (fun i => (Q₁ i).boundary ℝ) =
      aJW (fun i : (Iᶜ : Set ι) => (P i).boundary ℝ) := by
    calc
      aJW (fun i => (Q₁ i).boundary ℝ) =
          aJW (fun i : (Iᶜ : Set ι) => f₁ '' (P i).boundary ℝ) :=
        congrArg aJW (funext (fun i => (hQ₁ i).2.2))
      _ = aJW (fun i : (Iᶜ : Set ι) => (P i).boundary ℝ) :=
        e₁.i34 (fun i : (Iᶜ : Set ι) => (P i).boundary ℝ)
          (fun i x hx => ⟨hIc i i.property hx, rJm i hx⟩) f₁ rJl
  refine ⟨I, f₀, f₁, N₀, Q₀, N₁, Q₁, j16, rJl, hQ₀, hQ₁,
    a5N, a8F, djI, i3U, ?_⟩
  rw [acQn, m23]
  exact acL8 (fun i => (P i).boundary ℝ) I
end Polygon
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem q20
    {M E ι : Type*} [Qd M] [T2Space M]
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qa M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {w : M → ℝ} (hw : Qf w)
    (blT : ∀ i, k7 (w ∘ (e i).symm) (e i).target)
    {Q R : Set M} (hQ : Qe Q) (hzero : ∀ x, x ∉ Q → w x = 0)
    (hR : IsClosed R)
    (fq : ∀ x ∈ frontier R,
      ∃ (psi : E →ᴬ[ℝ] ℝ) (u : E) (B : Qa M E),
        psi.contLinear u = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ psi (B y))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ t ∈ Ioo a b,
      Qe {x | t ≤ w x} ∧ Qe {x | x ∈ R ∧ t ≤ w x} ∧
      (∀ x : M, w x = t →
        ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (H : Qa M E),
          ell.contLinear v = 1 ∧ x ∈ H.source ∧
          (∀ i, (e i).symm.trans H ∈ jz E) ∧
          ∀ y ∈ H.source, ell (H y) = w y) ∧
      ∀ x ∈ frontier R, w x = t →
        ∃ (psi ell : E →ᴬ[ℝ] ℝ) (u v : E) (C : Qa M E),
          psi.contLinear u = 1 ∧ psi.contLinear v = 0 ∧ ell.contLinear v = 1 ∧
          x ∈ C.source ∧ psi (C x) = 0 ∧ ell (C x) = 0 ∧
          (∀ i, (e i).symm.trans C ∈ jz E) ∧
          (∀ y ∈ C.source, (y ∈ R ∧ t ≤ w y) ↔ 0 ≤ psi (C y)) ∧
          (∀ y ∈ C.source,
            (y ∈ frontier R ∧ t ≤ w y) ↔ (psi (C y) = 0 ∧ 0 ≤ ell (C y))) ∧
          ∀ y ∈ C.source,
            (w y = t ∧ y ∈ R) ↔ (psi (C y) = 0 ∧ ell (C y) ≤ 0) := by
  classical
  have ldW : w ⁻¹' Icc a b ⊆ Q := by
    intro x hx
    by_contra hxQ
    have hax : a ≤ w x := hx.1
    rw [hzero x hxQ] at hax
    exact (not_le_of_gt ha) hax
  have sW : Qe (w ⁻¹' Icc a b) :=
    hQ.of_isClosed_subset (isClosed_Icc.preimage hw) ldW
  let S : Set M := (w ⁻¹' Icc a b) ∩ frontier R
  have hS : Qe S := sW.inter_right isClosed_frontier
  obtain ⟨s, B, psi, u, K, hnorm, hK, _, hfK, aRQ, aXD, hBR, fru⟩ :=
    acRh e hcover blT hS inter_subset_right fq
  let Z : Set ℝ := ⋃ i : s, (w ∘ (B i).symm) '' (K i).vertices
  have hZ : Z.Finite := finite_iUnion fun i =>
    ((K i).asy (hK i)).image _
  obtain ⟨z, hz, hzZ⟩ := (Ioo_infinite hab).exists_notMem_finite hZ
  have hopen : IsOpen (Ioo a b \ Z) := isOpen_Ioo.inter hZ.isClosed.isOpen_compl
  obtain ⟨l, r, hlr, hsub⟩ := hopen.exists_Ioo_subset ⟨z, hz, hzZ⟩
  let m : ℝ := (l + r) / 2
  have hml : l < m := by dsimp only [m]; linarith
  have hmr : m < r := by dsimp only [m]; linarith
  have hm0 : 0 < m := ha.trans (hsub ⟨hml, hmr⟩).1.1
  obtain ⟨t, ht, hNt, abp⟩ := rJB
    e lV hcover hw blT hQ hzero hm0 hmr
  have htZ : t ∈ Ioo a b \ Z := hsub ⟨hml.trans ht.1, ht.2⟩
  refine ⟨t, htZ.1, hNt, hNt.inter_left hR, abp, ?_⟩
  intro x hxR hxt
  have hxS : x ∈ S := by
    refine ⟨?_, hxR⟩
    change w x ∈ Icc a b
    rw [hxt]
    exact ⟨htZ.1.1.le, htZ.1.2.le⟩
  obtain ⟨i, hxB, hxK⟩ := fru x hxS
  have hlin : (psi i).toAffineMap.linear ≠ 0 := by
    intro acRi
    have dZw : (psi i).toAffineMap.linear (u i) = 1 := hnorm i
    rw [acRi, LinearMap.zero_apply] at dZw
    exact zero_ne_one dZw
  have himage : (B i).IsImage (frontier R) {z | psi i z = 0} :=
    (B i).aN7 (psi i) hlin (hBR i)
  have gXE : psi i (B i x) = 0 := (himage.apply_mem_iff hxB).mpr hxR
  have ju : (w ∘ (B i).symm) (B i x) = t := by
    change w ((B i).symm (B i x)) = t
    rw [(B i).left_inv hxB, hxt]
  have hreg : ∀ z ∈ (K i).vertices,
      (w ∘ (B i).symm) z ≠ (w ∘ (B i).symm) (B i x) := by
    intro z hzK heq
    apply htZ.2
    exact mem_iUnion.mpr ⟨i, z, hzK, heq.trans ju⟩
  let L := (K i).f7b (psi i).toAffineMap
  have hLs : L.space = (K i).space ∩ {z | psi i z = 0} :=
    (K i).gSh (psi i).toAffineMap (aRQ i)
  have hLK : L ≤ K i := fun _ hs => hs.1
  have hxL : B i x ∈ L.space := by
    rw [hLs]
    exact ⟨interior_subset hxK, gXE⟩
  have bZW : ∀ z ∈ L.space, psi i z = 0 := by
    intro z hzL
    rw [hLs] at hzL
    exact hzL.2
  obtain ⟨ell, v, T, b5D, iZu, egM, hxT, hTx, _, aw1, afR, hold, hnew⟩ :=
    (K i).acRj (hK i) (hfK i) hxK hreg
      L hLK hxL (psi i) bZW (u i) (hnorm i)
  let C := (B i).trans T
  have hfy (y : M) (hy : y ∈ (B i).source) :
      (w ∘ (B i).symm) (B i y) = w y := by
    change w ((B i).symm (B i y)) = w y
    rw [(B i).left_inv hy]
  refine ⟨psi i, ell, u i, v, C, hnorm i, iZu, b5D, ⟨hxB, hxT⟩, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · change psi i (T (B i x)) = 0
    rw [hTx]
    exact gXE
  · change ell (T (B i x)) = 0
    rw [hTx]
    exact egM
  · intro j
    change (e j).symm.trans ((B i).trans T) ∈ jz E
    rw [← trans_assoc]
    exact (jz E).trans (aXD i j) aw1
  · intro y hy
    change (y ∈ R ∧ t ≤ w y) ↔ 0 ≤ psi i (T (B i y))
    simpa only [ju, hfy y hy.1, (hBR i y hy.1).symm] using afR (B i y) hy.2
  · intro y hy
    have auv : psi i (B i y) = 0 ↔ y ∈ frontier R := himage.apply_mem_iff hy.1
    change (y ∈ frontier R ∧ t ≤ w y) ↔
      (psi i (T (B i y)) = 0 ∧ 0 ≤ ell (T (B i y)))
    simpa only [ju, hfy y hy.1, auv] using hold (B i y) hy.2
  · intro y hy
    change (w y = t ∧ y ∈ R) ↔
      (psi i (T (B i y)) = 0 ∧ ell (T (B i y)) ≤ 0)
    simpa only [ju, hfy y hy.1, (hBR i y hy.1).symm] using hnew (B i y) hy.2
end OpenPartialHomeomorph
end
section
open Set
namespace Set
variable {V E : Type*} [Qb V] [Qc ℝ V]
  [FiniteDimensional ℝ V] [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acRS
    {S : Set E} (A : E → ℝ) {c b : ℝ} (hcb : c < b)
    (hc : c8 V (S ∩ {x | A x ≤ c}) (S ∩ {x | A x = c}))
    (hb : c8 V (S ∩ {x | A x ≤ b}) (S ∩ {x | A x = b}))
    {x : E} (hx : x ∈ S ∩ {x | A x = c}) :
    x ∈ closure (S ∩ {y | A y < c}) ∧ x ∈ closure (S ∩ {y | c < A y}) := by
  have cQ : (S ∩ {y | A y ≤ c}) \ (S ∩ {y | A y = c}) =
      S ∩ {y | A y < c} := by
    ext y
    constructor
    · rintro ⟨⟨hy, hle⟩, hn⟩
      exact ⟨hy, lt_of_le_of_ne hle (fun heq => hn ⟨hy, heq⟩)⟩
    · rintro ⟨hy, hlt⟩
      change A y < c at hlt
      exact ⟨⟨hy, hlt.le⟩, fun heq => hlt.ne heq.2⟩
  have hlo := hc.closure_sdiff
  rw [cQ] at hlo
  refine ⟨hlo.symm ▸ hc.1 hx, ?_⟩
  have hsub : S ∩ {y | A y ≤ c} ⊆ S ∩ {y | A y ≤ b} :=
    fun _ hy => ⟨hy.1, hy.2.trans hcb.le⟩
  have hn : x ∉ S ∩ {y | A y = b} :=
    fun h => hcb.ne (hx.2.symm.trans h.2)
  have hhi := hc.nkQ hb hsub hx hn
  apply closure_mono _ hhi
  rintro y ⟨hy, hn⟩
  exact ⟨hy.1, show c < A y from lt_of_not_ge (fun hle => hn ⟨hy.1, hle⟩)⟩
theorem njT
    {D : Set E} (A : E → ℝ) {t : ℝ} (ht : 0 < t)
    (ao2 : ∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
      c8 V (D ∩ {x | A x ≤ t * a}) (D ∩ {x | A x = t * a}))
    {c : ℝ} (hc : c ∈ Ioo (t * (2 / 3)) t)
    {x : E} (hx : x ∈ D ∩ {x | A x = c}) :
    x ∈ closure (D ∩ {y | A y < c}) ∧ x ∈ closure (D ∩ {y | c < A y}) := by
  have ha : c / t ∈ Ioc (2 / 3) 1 :=
    ⟨(lt_div_iff₀ ht).mpr (by nlinarith [hc.1]), (div_le_one ht).mpr hc.2.le⟩
  have ju : t * (c / t) = c := by field_simp [ht.ne']
  have cQ := ao2 (c / t) ha
  rw [ju] at cQ
  have abo := ao2 1 ⟨by norm_num, le_rfl⟩
  simp only [mul_one] at abo
  exact acRS A hc.2 cQ abo hx
end Set
end
section
open Set alF
namespace Polygon
variable {E : Type*} [Qb E] [Qc ℝ E] {n : ℕ}
theorem acRA
    (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (t : Fin (n + 3) → ℝ)
    (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
    (S : Set E) (A : E →ᵃ[ℝ] ℝ) (c : ℝ)
    (adi : P.boundary ℝ = S ∩ {x | A x = c})
    (W : Fin (n + 3) → Set E) {R : ℝ} (hR : 0 < R)
    (f : Fin (n + 3) → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    (hf : ∀ i, f i 0 = P.atc t i ∧ f i '' box R ⊆ W i ∧
      (∀ x, A (f i x) = c + x.1.1) ∧
      ∀ x ∈ box R, f i x ∈ S ↔ x.2 = 0)
    (hdisj : Pairwise fun i j => Disjoint (f i '' box R) (f j '' box R))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (g : Fin (n + 3) → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E),
      r ∈ Ioo 0 ε ∧ r ≤ R ∧
      (∀ i,
        (g i = f i ∨ g i = cdH.toContinuousAffineEquiv.trans (f i)) ∧
        g i 0 = P.atc t i ∧
        (∀ a, g i '' box a = f i '' box a) ∧
        g i '' box r ⊆ W i ∧
        P.atc t i ∈ interior (g i '' box r) ∧
        (∀ x, A (g i x) = c + x.1.1) ∧
        (∀ x ∈ box r, g i x ∈ S ↔ x.2 = 0) ∧
        ∀ x ∈ box r,
          (g i x ∈ P.aT2 t i ↔ x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2) ∧
          (g i x ∈ P.aT2 t ((finRotate (n + 3)).symm i) ↔
            x.1.1 = 0 ∧ x.2 = 0 ∧ x.1.2 ≤ 0)) ∧
      Pairwise fun i j => Disjoint (g i '' box r) (g j '' box r) := by
  classical
  have hlocal (i : Fin (n + 3)) :
      ∃ (g : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (r : ℝ),
        0 < r ∧ r ≤ R ∧
        (g = f i ∨ g = cdH.toContinuousAffineEquiv.trans (f i)) ∧
        g 0 = P.atc t i ∧ (∀ a, g '' box a = f i '' box a) ∧
        ∀ x ∈ box r,
          (g x ∈ P.aT2 t i ↔ x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2) ∧
          (g x ∈ P.aT2 t ((finRotate (n + 3)).symm i) ↔
            x.1.1 = 0 ∧ x.2 = 0 ∧ x.1.2 ≤ 0) := by
    apply P.acSb hP hinj t ht i (f i) (hf i).1 hR
    intro x hx
    rw [adi]
    change (f i x ∈ S ∧ A (f i x) = c) ↔ x.1.1 = 0 ∧ x.2 = 0
    rw [(hf i).2.2.2 x hx, (hf i).2.2.1 x]
    constructor
    · rintro ⟨hz, hh⟩
      exact ⟨by linarith, hz⟩
    · rintro ⟨hh, hz⟩
      exact ⟨hz, by rw [hh, add_zero]⟩
  choose g ρ hρ _ atG hg0 himage acP using hlocal
  obtain ⟨r, hr, hrρ⟩ :=
    (Set.toFinite (univ : Set (Fin (n + 3)))).eit
      ρ (lt_min hε hR)
  have hrR : r ≤ R := (hr.2.trans_le (min_le_right _ _)).le
  have cQ : box r ⊆ box R := by
    rw [bUT, bUT]
    exact Metric.closedBall_subset_closedBall hrR
  have acSc (i : Fin (n + 3)) : box r ⊆ box (ρ i) := by
    rw [bUT, bUT]
    exact Metric.closedBall_subset_closedBall (hrρ i (mem_univ i) (hρ i)).le
  have agg (i : Fin (n + 3)) : g i '' box r ⊆ f i '' box R := by
    rw [himage i r]
    exact image_mono cQ
  refine ⟨r, g, ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩, hrR, ?_, ?_⟩
  · intro i
    refine ⟨atG i, hg0 i, himage i, (agg i).trans (hf i).2.1, ?_, ?_, ?_,
      fun x hx => acP i x (acSc i hx)⟩
    · change P.atc t i ∈ interior ((g i).toHomeomorph '' box r)
      rw [← (g i).toHomeomorph.image_interior]
      exact ⟨0, fxO hr.1, hg0 i⟩
    · intro x
      rcases atG i with h | h
      · rw [h]
        exact (hf i).2.2.1 x
      · rw [h]
        change A (f i (cdH x)) = c + x.1.1
        simpa only [g0n] using (hf i).2.2.1 (cdH x)
    · intro x hx
      rcases atG i with h | h
      · rw [h]
        exact (hf i).2.2.2 x (cQ hx)
      · rw [h]
        change f i (cdH x) ∈ S ↔ x.2 = 0
        simpa only [g0n] using
          (hf i).2.2.2 (cdH x)
            (cQ ((ku7 r x).mpr hx))
  · intro i j hij
    exact (hdisj hij).mono (agg i) (agg j)
end Polygon
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem abHt
    {S : Set E} {T : Set ((ℝ × ℝ) × ℝ)} (e : S ≃ₜ T)
    (g : ((ℝ × ℝ) × ℝ) → E) (hg : ∀ y : T, g y = (e.symm y : E))
    (hcv : Convex ℝ S) (hzero : (0 : E) ∈ S)
    (Q : Bool → Set E) (p a : Bool → E)
    (hpS : ∀ j, p j ∈ S) (hpQ : ∀ j, p j ∈ Q j)
    (ρ : Bool → ℝ) (hρ : ∀ j, 1 < ρ j) (hpa : ∀ j, p j = ρ j • a j)
    (L : Bool → E ≃L[ℝ] ((ℝ × ℝ) × ℝ))
    (aas : ∀ j (x : S), (x : E) ∈ convexJoin ℝ {0} (Q j) →
      (e x : (ℝ × ℝ) × ℝ) = L j x)
    (σ : Bool → ℝ) (bKs : σ false < 0) (a6u : 0 < σ true)
    (hLa : ∀ j, L j (a j) = ((0, σ j), 0)) :
    g '' (({0} ×ˢ Icc (σ false) (σ true)) ×ˢ {0}) =
      segment ℝ 0 (a false) ∪ segment ℝ 0 (a true) := by
  have ahG (j : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g ((0, t * σ j), 0) = t • a j := by
    have aLe : 0 < ρ j := zero_lt_one.trans (hρ j)
    let c : ℝ := t / ρ j
    have hc0 : 0 ≤ c := div_nonneg ht.1 aLe.le
    have hc1 : c ≤ 1 := (div_le_one₀ aLe).mpr (ht.2.trans (hρ j).le)
    have hxS : c • p j ∈ S := by
      simpa only [smul_zero, zero_add] using hcv hzero (hpS j)
        (sub_nonneg.mpr hc1) hc0 (sub_add_cancel 1 c)
    have hxQ : c • p j ∈ convexJoin ℝ {0} (Q j) := by
      apply segment_subset_convexJoin (mem_singleton (0 : E)) (hpQ j)
      exact ⟨1 - c, c, sub_nonneg.mpr hc1, hc0, sub_add_cancel 1 c, by simp⟩
    have hxval : c • p j = t • a j := by
      change (t / ρ j) • p j = t • a j
      rw [hpa j, smul_smul, div_mul_cancel₀ _ aLe.ne']
    let x : S := ⟨c • p j, hxS⟩
    have hmap : (e x : (ℝ × ℝ) × ℝ) = ((0, t * σ j), 0) := by
      rw [aas j x hxQ]
      change L j (c • p j) = _
      rw [hxval, map_smul, hLa j]
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
    calc
      g ((0, t * σ j), 0) = g (e x) := congrArg g hmap.symm
      _ = (e.symm (e x) : E) := hg (e x)
      _ = (x : E) := congrArg Subtype.val (e.symm_apply_apply x)
      _ = t • a j := hxval
  have acW (j : Bool) : segment ℝ (0 : E) (a j) =
      (fun t : ℝ => t • a j) '' Icc (0 : ℝ) 1 := by
    simpa only [smul_zero, zero_add] using segment_eq_image ℝ (0 : E) (a j)
  have mJ (j : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (((0 : ℝ), t * σ j), (0 : ℝ)) ∈
        ({(0 : ℝ)} ×ˢ Icc (σ false) (σ true)) ×ˢ {(0 : ℝ)} := by
    refine ⟨⟨rfl, ?_⟩, rfl⟩
    cases j <;> constructor <;> nlinarith [ht.1, ht.2]
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨u, s⟩, z⟩, ⟨⟨hu, hs⟩, hz⟩, rfl⟩
    have hu0 : u = 0 := hu
    have hz0 : z = 0 := hz
    subst u
    subst z
    by_cases hs0 : s ≤ 0
    · have ht : s / σ false ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg_of_nonpos hs0 bKs.le, (div_le_one_of_neg bKs).mpr hs.1⟩
      have hvalue := ahG false (s / σ false) ht
      rw [div_mul_cancel₀ s bKs.ne] at hvalue
      apply Or.inl
      rw [acW false, hvalue]
      exact mem_image_of_mem _ ht
    · have ht : s / σ true ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (le_of_not_ge hs0) a6u.le, (div_le_one₀ a6u).mpr hs.2⟩
      have hvalue := ahG true (s / σ true) ht
      rw [div_mul_cancel₀ s a6u.ne'] at hvalue
      apply Or.inr
      rw [acW true, hvalue]
      exact mem_image_of_mem _ ht
  · have hsub (j : Bool) : segment ℝ (0 : E) (a j) ⊆
        g '' (({0} ×ˢ Icc (σ false) (σ true)) ×ˢ {0}) := by
      rw [acW j]
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨((0, t * σ j), 0), mJ j t ht, ahG j t ht⟩
    exact union_subset (hsub false) (hsub true)
end Homeomorph
namespace alF
theorem ri2 {r a b : ℝ}
    (hr : 0 < r) (hab : a < b) :
    aYr r a b '' (({0} ×ˢ Icc (-r) r) ×ˢ {0}) =
      ({0} ×ˢ Icc a b) ×ˢ {0} := by
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  have himage := (e4q hr hab).2.1
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hxt : x.1.1 = 0 := hx.1.1
    have hxz : x.2 = 0 := hx.2
    have fzj : x ∈ box r :=
      ⟨⟨hxt.symm ▸ hzero, hx.1.2⟩, hxz.symm ▸ hzero⟩
    have hy := himage.subset (mem_image_of_mem _ fzj)
    exact ⟨⟨hx.1.1, hy.1.2⟩, hx.2⟩
  · intro y hy
    have hyt : y.1.1 = 0 := hy.1.1
    have hyz : y.2 = 0 := hy.2
    have acRt : y ∈ (Icc (-r) r ×ˢ Icc a b) ×ˢ Icc (-r) r :=
      ⟨⟨hyt.symm ▸ hzero, hy.1.2⟩, hyz.symm ▸ hzero⟩
    obtain ⟨x, hx, hxy⟩ := himage.symm.subset acRt
    have fO : x.1.1 = y.1.1 := by
      simpa only [i4u] using
        congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) hxy
    have hlast : x.2 = y.2 := by
      simpa only [i4u] using
        congrArg (fun z : (ℝ × ℝ) × ℝ => z.2) hxy
    exact ⟨x, ⟨⟨fO.trans hy.1.1, hx.1.2⟩, hlast.trans hy.2⟩, hxy⟩
end alF
end
section
open Set Geometry
namespace aoI
def eE2 (t : ℝ) : (ℝ × ℝ) →ᴬ[ℝ] (ℝ × ℝ) :=
  (1 - 3 * t) • ContinuousAffineMap.id ℝ (ℝ × ℝ) +
    ContinuousAffineMap.const ℝ (ℝ × ℝ) (t, t)
theorem nkN (t : ℝ) (p : ℝ × ℝ) :
    eE2 t p = ((1 - 3 * t) * p.1 + t, (1 - 3 * t) * p.2 + t) := rfl
theorem ku1 {t : ℝ} (ht : t ≤ 1 / 3) (p : ℝ × ℝ) :
    avx (eE2 t p) = (1 - 3 * t) * avx p + t := by
  have hc : 0 ≤ 1 - 3 * t := by linarith
  simp only [avx, nkN]
  have apq : 1 - ((1 - 3 * t) * p.1 + t) - ((1 - 3 * t) * p.2 + t) =
      (1 - 3 * t) * (1 - p.1 - p.2) + t := by ring
  rw [apq, mul_min_of_nonneg _ _ hc, mul_min_of_nonneg _ _ hc]
  simp only [min_add_add_right]
theorem nkO {t : ℝ} (ht : t < 1 / 3) :
    Function.Bijective (eE2 t) := by
  have hc : 1 - 3 * t ≠ 0 := by linarith
  constructor
  · intro p q hpq
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    simp only [nkN] at h1 h2
    exact Prod.ext (mul_left_cancel₀ hc (add_right_cancel h1))
      (mul_left_cancel₀ hc (add_right_cancel h2))
  · intro p
    refine ⟨((p.1 - t) / (1 - 3 * t), (p.2 - t) / (1 - 3 * t)), ?_⟩
    apply Prod.ext <;> simp only [nkN] <;> field_simp <;> ring
theorem acRD {t : ℝ} (ht : t < 1 / 3) :
    eE2 t '' base = {p | t ≤ avx p} := by
  have hc : 0 < 1 - 3 * t := by linarith
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change t ≤ avx (eE2 t q)
    rw [ku1 ht.le]
    have hq' := (b76 q).mpr hq
    nlinarith
  · intro hp
    obtain ⟨q, rfl⟩ := (nkO ht).surjective p
    change t ≤ avx (eE2 t q) at hp
    rw [ku1 ht.le] at hp
    exact ⟨q, (b76 q).mp (by nlinarith), rfl⟩
theorem acRE {t : ℝ} (ht : t < 1 / 3) :
    eE2 t '' frontier base = {p | avx p = t} := by
  have hc : 0 < 1 - 3 * t := by linarith
  rw [cVA]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change avx (eE2 t q) = t
    rw [ku1 ht.le, hq, mul_zero, zero_add]
  · intro hp
    obtain ⟨q, rfl⟩ := (nkO ht).surjective p
    change avx (eE2 t q) = t at hp
    rw [ku1 ht.le] at hp
    exact ⟨q, by change avx q = 0; nlinarith, rfl⟩
theorem acQc {t : ℝ} (ht : t < 1 / 3) :
    c8 (ℝ × ℝ) {p | t ≤ avx p} {p | avx p = t} := by
  rw [← acRD ht, ← acRE ht]
  exact bNf.affine_image (eE2 t)
    (nkO ht).injective.injOn
theorem acQd {t : ℝ} (ht : 0 ≤ t) :
    {p | t ≤ avx p} ⊆ base :=
  fun p hp => (b76 p).mp (ht.trans hp)
end aoI
end
section
open Set Geometry
namespace ayp
def cNb (i : Fin 3) (x : Ambient) : ℝ × ℝ := (coordinate i x, ‖x‖)
def lift (f : (ℝ × ℝ) → ℝ × ℝ) (x : Ambient) : Ambient :=
  vector (fun i => (f (cNb i x)).1)
theorem e5G {a b : ℝ} {x : Ambient}
    (hx : x ∈ shell a b) (i : Fin 3) :
    cNb i x ∈ aJT.ab0 a b :=
  ⟨hx, abs_le.mp (gTi x i)⟩
theorem norm_lift {a b c d : ℝ} {f : (ℝ × ℝ) → ℝ × ℝ} {R : ℝ → ℝ}
    (hmap : MapsTo f (aJT.ab0 a b) (aJT.ab0 c d))
    (hrad : ∀ p ∈ aJT.ab0 a b, (f p).2 = R p.2)
    (u6 : ∀ p ∈ aJT.ab0 a b,
      |p.1| = p.2 → |(f p).1| = (f p).2)
    {x : Ambient} (hx : x ∈ shell a b) : ‖lift f x‖ = R ‖x‖ := by
  apply le_antisymm
  · apply (norm_le_iff _ _).mpr
    intro i
    have hp := e5G hx i
    have hi := hmap hp
    change |coordinate i (vector (fun j => (f (cNb j x)).1))| ≤ _
    rw [f7Z]
    have hbound : |(f (cNb i x)).1| ≤ (f (cNb i x)).2 :=
      abs_le.mpr hi.2
    exact hbound.trans_eq (hrad _ hp)
  · obtain ⟨i, hi⟩ := rF1 x
    have hp := e5G hx i
    have he := u6 _ hp hi
    have jU : coordinate i (lift f x) = (f (cNb i x)).1 :=
      f7Z _ i
    calc
      R ‖x‖ = (f (cNb i x)).2 := (hrad _ hp).symm
      _ = |(f (cNb i x)).1| := he.symm
      _ = |coordinate i (lift f x)| := congrArg abs jU.symm
      _ ≤ ‖lift f x‖ := gTi _ i
theorem acI3 {a b c d : ℝ} {f : (ℝ × ℝ) → ℝ × ℝ} {R : ℝ → ℝ}
    (hmap : MapsTo f (aJT.ab0 a b) (aJT.ab0 c d))
    (hrad : ∀ p ∈ aJT.ab0 a b, (f p).2 = R p.2)
    (u6 : ∀ p ∈ aJT.ab0 a b,
      |p.1| = p.2 → |(f p).1| = (f p).2)
    {x : Ambient} (hx : x ∈ shell a b) (i : Fin 3) :
    cNb i (lift f x) = f (cNb i x) := by
  apply Prod.ext
  · exact f7Z _ i
  · exact (norm_lift hmap hrad u6 hx).trans
      (hrad _ (e5G hx i)).symm
theorem rFP {a b c d : ℝ} {f : (ℝ × ℝ) → ℝ × ℝ} {R : ℝ → ℝ}
    (hmap : MapsTo f (aJT.ab0 a b) (aJT.ab0 c d))
    (hrad : ∀ p ∈ aJT.ab0 a b, (f p).2 = R p.2)
    (u6 : ∀ p ∈ aJT.ab0 a b,
      |p.1| = p.2 → |(f p).1| = (f p).2)
    {x : Ambient} (hx : x ∈ shell a b) : lift f x ∈ shell c d := by
  have hi := (hmap (e5G hx 0)).1
  change ‖lift f x‖ ∈ Icc c d
  rw [norm_lift hmap hrad u6 hx]
  exact (hrad _ (e5G hx 0)) ▸ hi
theorem rFQ {a b c d : ℝ} {f g : (ℝ × ℝ) → ℝ × ℝ} {R : ℝ → ℝ}
    (hmap : MapsTo f (aJT.ab0 a b) (aJT.ab0 c d))
    (hrad : ∀ p ∈ aJT.ab0 a b, (f p).2 = R p.2)
    (u6 : ∀ p ∈ aJT.ab0 a b,
      |p.1| = p.2 → |(f p).1| = (f p).2)
    (hleft : LeftInvOn g f (aJT.ab0 a b)) :
    LeftInvOn (lift g) (lift f) (shell a b) := by
  intro x hx
  have hv : (fun i => (g (cNb i (lift f x))).1) =
      (fun i => coordinate i x) := by
    funext i
    rw [acI3 hmap hrad u6 hx]
    exact congrArg Prod.fst (hleft (e5G hx i))
  change vector (fun i => (g (cNb i (lift f x))).1) = x
  rw [hv, mNo]
theorem a4T {a b : ℝ} {f : (ℝ × ℝ) → ℝ × ℝ}
    (hf : fF f (aJT.ab0 a b))
    (K : SimplicialComplex ℝ Ambient) (hK : K.faces.Finite)
    (hKs : K.space ⊆ shell a b) : fF (lift f) K.space := by
  have hi (i : Fin 3) :
      fF (fun x => (f (cNb i x)).1) K.space := by
    have hc := (K.wY
      (coordinate i).toContinuousAffineMap).afb hK
    have hp : fF (cNb i) K.space :=
      hc.prod_mk (acI4 K hK)
    exact (hf.comp hp (fun _ hx => e5G (hKs hx) i)).postcomp
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  exact ((hi 0).prod_mk (hi 1)).prod_mk (hi 2)
end ayp
end
section
open Set cwG
namespace Geometry
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem rK3
    {ψ : (ℝ × ℝ) → E} {F S g : Set E} (A : E →ₗ[ℝ] ℝ) {t z : ℝ}
    (r7 : g = F ∩ (S ∪ {x | A x = 0}))
    (cW : ψ '' (uIcc 0 t ×ˢ uIcc 0 z) ⊆ F)
    (ju : ∀ x : ℝ × ℝ, A (ψ x) = x.1)
    (awY : ∀ x ∈ (uIcc 0 t ×ˢ uIcc 0 z), ψ x ∈ S ↔ x.2 = 0) :
    (ψ '' (uIcc 0 t ×ˢ uIcc 0 z)) ∩ g = ψ '' aZg 0 t 0 z := by
  apply Subset.antisymm
  · rintro p ⟨⟨x, hx, rfl⟩, hxg⟩
    rw [r7] at hxg
    refine ⟨x, ?_, rfl⟩
    rcases hxg.2 with hxS | hxA
    · exact Or.inr ⟨hx.1, (awY x hx).mp hxS⟩
    · exact Or.inl ⟨(ju x).symm.trans hxA, hx.2⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxR := i3J 0 t 0 z hx
    refine ⟨⟨x, hxR, rfl⟩, ?_⟩
    rw [r7]
    refine ⟨cW ⟨x, hxR, rfl⟩, ?_⟩
    rcases hx with hx | hx
    · exact Or.inr ((ju x).trans hx.1)
    · exact Or.inl ((awY x hxR).mpr hx.2)
theorem acVC
    {ψ : (ℝ × ℝ) → E} (hinj : Function.Injective ψ)
    {F S g M : Set E} (A : E →ₗ[ℝ] ℝ) {t z : ℝ}
    (ht : t ≠ 0) (hz : z ≠ 0)
    (r7 : g = F ∩ (S ∪ {x | A x = 0}))
    (cW : ψ '' (uIcc 0 t ×ˢ uIcc 0 z) ⊆ F)
    (ju : ∀ x : ℝ × ℝ, A (ψ x) = x.1)
    (awY : ∀ x ∈ (uIcc 0 t ×ˢ uIcc 0 z), ψ x ∈ S ↔ x.2 = 0)
    (hM : M ⊆ S ∩ {x | A x = 0}) :
    (ψ '' ({0} ×ˢ uIcc 0 z) ⊆ F ∩ {x | A x = 0}) ∧
    (ψ '' (uIcc 0 t ×ˢ {0}) ⊆ F ∩ S) ∧
    ψ (0, z) ∈ ((ψ '' ({0} ×ˢ uIcc 0 z)) ∩ g) \ M ∧
    ψ (t, 0) ∈ ((ψ '' (uIcc 0 t ×ˢ {0})) ∩ g) \ M ∧
    (ψ '' aZg t 0 z 0) \ {ψ (0, z), ψ (t, 0)} ⊆ gᶜ := by
  have hvR : ({0} ×ˢ uIcc 0 z : Set (ℝ × ℝ)) ⊆ uIcc 0 t ×ˢ uIcc 0 z := by
    rintro x ⟨hx, hy⟩
    refine ⟨?_, hy⟩
    exact hx ▸ left_mem_uIcc
  have hhR : (uIcc 0 t ×ˢ {0} : Set (ℝ × ℝ)) ⊆ uIcc 0 t ×ˢ uIcc 0 z := by
    rintro x ⟨hx, hy⟩
    refine ⟨hx, ?_⟩
    exact hy ▸ left_mem_uIcc
  have hv : ψ '' ({0} ×ˢ uIcc 0 z) ⊆ F ∩ {x | A x = 0} := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨cW ⟨x, hvR hx, rfl⟩, (ju x).trans hx.1⟩
  have hh : ψ '' (uIcc 0 t ×ˢ {0}) ⊆ F ∩ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨cW ⟨x, hhR hx, rfl⟩, (awY x (hhR hx)).mpr hx.2⟩
  have b0S : ψ (0, z) ∈ ψ '' ({0} ×ˢ uIcc 0 z) :=
    ⟨(0, z), ⟨rfl, right_mem_uIcc⟩, rfl⟩
  have dQo : ψ (t, 0) ∈ ψ '' (uIcc 0 t ×ˢ {0}) :=
    ⟨(t, 0), ⟨right_mem_uIcc, rfl⟩, rfl⟩
  have lq5 : ψ (0, z) ∈ g := by
    rw [r7]
    exact ⟨(hv b0S).1, Or.inr (hv b0S).2⟩
  have acVD : ψ (t, 0) ∈ g := by
    rw [r7]
    exact ⟨(hh dQo).1, Or.inl (hh dQo).2⟩
  have acVE : ψ (0, z) ∉ M := by
    intro hm
    exact hz ((awY (0, z) ⟨left_mem_uIcc, right_mem_uIcc⟩).mp (hM hm).1)
  have acVF : ψ (t, 0) ∉ M := by
    intro hm
    exact ht ((ju (t, 0)).symm.trans (hM hm).2)
  refine ⟨hv, hh, ⟨⟨b0S, lq5⟩, acVE⟩, ⟨⟨dQo, acVD⟩, acVF⟩, ?_⟩
  have fXg : aZg t 0 z 0 ⊆ uIcc 0 t ×ˢ uIcc 0 z := by
    simpa only [uIcc_comm t (0 : ℝ), uIcc_comm z (0 : ℝ)] using
      i3J t 0 z 0
  have kS := rK3 A r7 cW ju awY
  have hinter : (ψ '' aZg 0 t 0 z) ∩ (ψ '' aZg t 0 z 0) =
      {ψ (0, z), ψ (t, 0)} := by
    rw [← image_inter hinj, rGv ht.symm hz.symm, image_pair]
  intro x hx hxg
  have hxd : x ∈ ψ '' (uIcc 0 t ×ˢ uIcc 0 z) := image_mono fXg hx.1
  exact hx.2 (hinter.subset ⟨kS.subset ⟨hxd, hxg⟩, hx.1⟩)
end Geometry
end
section
open Set Geometry alF
namespace Homeomorph
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acMV
    {S surface : Set E} {T : Set ((ℝ × ℝ) × ℝ)} {e : S ≃ₜ T}
    (he : e.f8) (hdim : Module.finrank ℝ E = 3)
    (A : E → ℝ) (ju : ∀ x : S, (e x : (ℝ × ℝ) × ℝ).1.1 = A x)
    (adH : ∀ x : S, (e x : (ℝ × ℝ) × ℝ).2 = 0 ↔ (x : E) ∈ surface)
    (σ : Bool → ℝ) (hσ : σ false < σ true)
    (mJ : ∀ s ∈ Icc (σ false) (σ true), ((0, s), 0) ∈ interior T)
    (f : Bool → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    (L : Bool → E ≃L[ℝ] ((ℝ × ℝ) × ℝ))
    {r : ℝ} (hr : 0 < r) (agg : ∀ j, f j '' box r ⊆ interior S)
    (aas : ∀ j (x : S), (x : E) ∈ f j '' box r → (e x : (ℝ × ℝ) × ℝ) = L j x)
    (ahi : ∀ j t z, L j (f j ((t, 0), z)) = ((t, σ j), z)) :
    ∃ (H : Qa E ((ℝ × ℝ) × ℝ)) (δ : ℝ),
      δ ∈ Ioo 0 r ∧ H.source = interior S ∧ H.target = interior T ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      fF (H : E → (ℝ × ℝ) × ℝ) S ∧
      fF (H.symm : ((ℝ × ℝ) × ℝ) → E) T ∧
      (∀ x : S, H x = (e x : (ℝ × ℝ) × ℝ)) ∧
      (∀ y : T, H.symm y = (e.symm y : E)) ∧
      (Icc (-δ) δ ×ˢ Icc (σ false) (σ true)) ×ˢ Icc (-δ) δ ⊆ H.target ∧
      fF H.symm
        ((Icc (-δ) δ ×ˢ Icc (σ false) (σ true)) ×ˢ Icc (-δ) δ) ∧
      InjOn H.symm ((Icc (-δ) δ ×ˢ Icc (σ false) (σ true)) ×ˢ Icc (-δ) δ) ∧
      c8 ((ℝ × ℝ) × ℝ)
        (H.symm '' ((Icc (-δ) δ ×ˢ Icc (σ false) (σ true)) ×ˢ Icc (-δ) δ))
        (H.symm '' frontier ((Icc (-δ) δ ×ˢ Icc (σ false) (σ true)) ×ˢ Icc (-δ) δ)) ∧
      (∀ j, f j '' box δ ⊆ H.source) ∧
      (∀ j x, x ∈ box δ → H (f j x) = L j (f j x)) ∧
      (∀ y ∈ (Icc (-δ) δ ×ˢ Icc (σ false) (σ true)) ×ˢ Icc (-δ) δ,
        A (H.symm y) = y.1.1) ∧
      (∀ y ∈ (Icc (-δ) δ ×ˢ Icc (σ false) (σ true)) ×ˢ Icc (-δ) δ,
        H.symm y ∈ surface ↔ y.2 = 0) ∧
      ∀ j t z, t ∈ Icc (-δ) δ → z ∈ Icc (-δ) δ →
        H.symm ((t, σ j), z) = f j ((t, 0), z) := by
  have ci4 : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  obtain ⟨H, hsource, htarget, hH, ac2R, hfinite, rNs, hHe, i38⟩ :=
    he.ftn (hdim.trans ci4.symm)
  obtain ⟨δ, hδ, b26⟩ := isOpen_interior.ac2I mJ hr
  let P : Set ((ℝ × ℝ) × ℝ) :=
    (Icc (-δ) δ ×ˢ Icc (σ false) (σ true)) ×ˢ Icc (-δ) δ
  have hPT : P ⊆ H.target := b26.trans htarget.symm.subset
  have hdelta : -δ < δ := by linarith [hδ.1]
  have hpair := ((aa2 hdelta).prod
    (aa2 hσ)).prod (aa2 hdelta)
  have aT8 := hpair
  rw [← hpair.aGR rfl] at aT8
  change c8 ((ℝ × ℝ) × ℝ) P (frontier P) at aT8
  have hcopy := aT8
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have kuu : fF H.symm P := by
    rw [← hKs]
    exact rNs.restrict K hK (hKs.subset.trans (b26.trans interior_subset))
  have kuw : InjOn H.symm P := H.symm.injOn.mono hPT
  have cQ : box δ ⊆ box r := by
    rw [bUT, bUT]
    exact Metric.closedBall_subset_closedBall hδ.2.le
  have kux (j : Bool) : f j '' box δ ⊆ H.source :=
    (image_mono cQ).trans ((agg j).trans hsource.symm.subset)
  have yI (j : Bool) (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box δ) :
      H (f j x) = L j (f j x) := by
    have aIa : f j x ∈ f j '' box r := ⟨x, cQ hx, rfl⟩
    let y : S := ⟨f j x, interior_subset (agg j aIa)⟩
    exact (hHe y).trans (aas j y aIa)
  refine ⟨H, δ, hδ, hsource, htarget, hH, ac2R, hfinite, rNs, hHe, i38,
    hPT, kuu, kuw, aT8.image kuu kuw, kux, yI, ?_, ?_, ?_⟩
  · intro y hy
    have hyT : y ∈ T := interior_subset (b26 hy)
    rw [i38 ⟨y, hyT⟩]
    simpa only [e.apply_symm_apply] using (ju (e.symm ⟨y, hyT⟩)).symm
  · intro y hy
    have hyT : y ∈ T := interior_subset (b26 hy)
    rw [i38 ⟨y, hyT⟩]
    simpa only [e.apply_symm_apply] using (adH (e.symm ⟨y, hyT⟩)).symm
  · intro j t z ht hz
    have fzj : ((t, 0), z) ∈ box δ :=
      ⟨⟨ht, neg_nonpos.mpr hδ.1.le, hδ.1.le⟩, hz⟩
    have ax7 : f j ((t, 0), z) ∈ H.source :=
      kux j ⟨((t, 0), z), fzj, rfl⟩
    have hvalue : H (f j ((t, 0), z)) = ((t, σ j), z) :=
      (yI j ((t, 0), z) fzj).trans (ahi j t z)
    have hinv := H.left_inv ax7
    rwa [hvalue] at hinv
end Homeomorph
end
section
open Set Geometry
namespace eko
def cqe (p d : ℝ) : Set ((Qi p × Qi p) × Qi p) :=
  {z | z.1.1 ∈ ((↑) : ℝ → Qi p) '' Ioo (-d) d ∨
    z.1.2 ∈ ((↑) : ℝ → Qi p) '' Ioo (-d) d ∨
    z.2 ∈ ((↑) : ℝ → Qi p) '' Ioo (-d) d}
variable (p : ℝ) [Fact (0 < p)]
theorem kug {d : ℝ}
    (hd : 0 < d) (a8Z : d < p / 2) {x : ayp.Ambient}
    (hx : ‖x‖ < p / 2) :
    AddCircle.bRf p x ∈ cqe p d ↔ p / 2 - d < ‖x‖ := by
  have aae : (|x.1.1| < p / 2 ∧ |x.1.2| < p / 2) ∧ |x.2| < p / 2 := by
    simpa only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff] using hx
  have ahM {s : ℝ} (hs : |s| < p / 2) : s ∈ Ioo (-p / 2) (p / 2) := by
    have h := abs_lt.mp hs
    constructor <;> linarith [h.1, h.2]
  rw [AddCircle.m4R]
  change ((((p / 2 + x.1.1 : ℝ) : AddCircle p) ∈
      ((↑) : ℝ → Qi p) '' Ioo (-d) d) ∨
    (((p / 2 + x.1.2 : ℝ) : Qi p) ∈
      ((↑) : ℝ → Qi p) '' Ioo (-d) d) ∨
    (((p / 2 + x.2 : ℝ) : Qi p) ∈
      ((↑) : ℝ → Qi p) '' Ioo (-d) d)) ↔ _
  rw [AddCircle.i4X p hd a8Z (ahM aae.1.1),
    AddCircle.i4X p hd a8Z (ahM aae.1.2),
    AddCircle.i4X p hd a8Z (ahM aae.2)]
  simp only [Prod.norm_def, Real.norm_eq_abs, lt_max_iff, or_assoc]
theorem ac5e {d : ℝ} (hd : 0 < d)
    (z : (Qi p × Qi p) × Qi p)
    (hz : z ∉ (AddCircle.bRf p).target) : z ∈ cqe p d := by
  rw [AddCircle.rjA] at hz
  have hzero : (0 : Qi p) ∈ ((↑) : ℝ → Qi p) '' Ioo (-d) d :=
    ⟨0, ⟨by linarith, hd⟩, by simp⟩
  by_cases h1 : z.1.1 = 0
  · exact Or.inl (h1.symm ▸ hzero)
  by_cases h2 : z.1.2 = 0
  · exact Or.inr (Or.inl (h2.symm ▸ hzero))
  have h3 : z.2 = 0 := by
    by_contra hn
    exact hz ⟨⟨h1, h2⟩, hn⟩
  exact Or.inr (Or.inr (h3.symm ▸ hzero))
theorem rGU {R : ℝ} (hR : R < p / 2) :
    {x : ayp.Ambient | ‖x‖ ≤ R} ⊆ (AddCircle.bRf p).source := by
  intro x hx
  rw [AddCircle.e4t]
  exact hx.trans_lt hR
theorem acKL {d R : ℝ}
    (hd : 0 < d) (a8Z : d < p / 2) (hR : R ≤ p / 2 - d) :
    cqe p d ⊆
      (AddCircle.bRf p '' {x : ayp.Ambient | ‖x‖ ≤ R})ᶜ := by
  intro z hz
  rintro ⟨x, hx, rfl⟩
  have hxB : ‖x‖ < p / 2 := lt_of_le_of_lt hx (by linarith)
  have aYU := (kug p hd a8Z hxB).mp hz
  exact (not_lt_of_ge (hx.trans hR)) aYU
theorem rGV {d R : ℝ}
    (hd : 0 < d) (a8Z : d < p / 2) (hR : p / 2 - d ≤ R) :
    (AddCircle.bRf p '' {x : ayp.Ambient | ‖x‖ ≤ R})ᶜ ⊆
      cqe p d := by
  let Q := AddCircle.bRf p
  intro z hz
  by_cases hzQ : z ∈ Q.target
  · have hxQ : Q.symm z ∈ Q.source := Q.map_target hzQ
    have hxB : ‖Q.symm z‖ < p / 2 := by
      simpa only [Q, AddCircle.e4t, mem_ofPred_eq] using hxQ
    have hxR : R < ‖Q.symm z‖ := by
      by_contra h
      exact hz ⟨Q.symm z, le_of_not_gt h, Q.right_inv hzQ⟩
    have sW := (kug p hd a8Z hxB).mpr
      (hR.trans_lt hxR)
    change Q (Q.symm z) ∈ cqe p d at sW
    simpa only [Q.right_inv hzQ] using sW
  · exact ac5e p hd z hzQ
end eko
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem mW4
    {M E ι : Type*} [Qd M] [T2Space M] [Qh M]
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qa M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {r : M → ℝ} (hr : Qf r)
    (aYp : ∀ i, k7 (r ∘ (e i).symm) (e i).target)
    {A W : Set M} (hA : Qe A) (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ (s : Finset A) (G : M → (s → ℝ × E) × ℝ) (D : Set M)
      (K : SimplicialComplex ℝ ((s → ℝ × E) × ℝ)) (H : D ≃ₜ K.space),
      Qe D ∧ A ⊆ interior D ∧ D ⊆ W ∧ K.faces.Finite ∧
      Qf G ∧ (∀ i, k7 (G ∘ (e i).symm) (e i).target) ∧
      (∀ x : M, (G x).2 = r x) ∧ K.space = G '' D ∧
      (∀ x : D, (H x : (s → ℝ × E) × ℝ) = G x) ∧
      ∀ x ∈ D, ∃ (i : ι) (V : Set M) (a : ((s → ℝ × E) × ℝ) →ᴬ[ℝ] E),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ G) (e i) V := by
  classical
  obtain ⟨s, F, C, J, H, hC, hAC, hCW, hJ, hF, akw, hHF, r8⟩ :=
    dgH e lV hcover hA hW hAW
  have awv : InjOn F C := by
    intro x hx y hy hxy
    have he : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((hHF ⟨x, hx⟩).trans (hxy.trans (hHF ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective he)
  let G : M → (s → ℝ × E) × ℝ := fun x => (F x, r x)
  have hG : Qf G := hF.prodMk hr
  have anu (i : ι) : k7 (G ∘ (e i).symm) (e i).target :=
    (akw i).prod_mk (aYp i)
  have bqU : InjOn G (interior C) := by
    intro x hx y hy hxy
    exact awv (interior_subset hx) (interior_subset hy) (congrArg Prod.fst hxy)
  obtain ⟨D, K, H', hD, hAD, hDC, hK, hKG, hHG⟩ :=
    mY1 e G hG hcover anu
      hA isOpen_interior hAC bqU
  refine ⟨s, G, D, K, H', hD, hAD, hDC.trans (interior_subset.trans hCW),
    hK, hG, anu, fun _ => rfl, hKG, hHG, ?_⟩
  intro x hx
  obtain ⟨i, V, a, hV, hxV, hVe, hVa⟩ := r8 x (interior_subset (hDC hx))
  let b : ((s → ℝ × E) × ℝ) →ᴬ[ℝ] E :=
    a.comp (ContinuousLinearMap.fst ℝ (s → ℝ × E) ℝ).toContinuousAffineMap
  exact ⟨i, V, b, hV, hxV, hVe, fun _ hy => hVa hy⟩
end OpenPartialHomeomorph
end
section
open Set Metric
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
  {ι : Type*} [Finite ι]
theorem fuz
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (cla : (0 : E) ∈ K.vertices) {U : Set E} (hU : IsOpen U)
    (aO7 : (0 : E) ∈ U) (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ (C : Set E) (L : (ι ⊕ ι) → E →ₗ[ℝ] ℝ)
      (J : SimplicialComplex ℝ E),
      Qe C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧ C ⊆ U ∧
      Disjoint C (K.link 0).space ∧
      K.space ∩ C = (K.jZ 0).space ∩ C ∧
      (∀ i, L i ≠ 0) ∧ C = {x | ∀ i, L i x ≤ 1} ∧
      J.faces.Finite ∧ J.space = frontier C := by
  obtain ⟨η, hη, ab8⟩ := K.b3e hK cla
  have ace : IsClosed (K.link 0).space :=
    ((K.link 0).adC (bGT hK 0)).isClosed
  let V := U ∩ ball (0 : E) η ∩ (K.link 0).spaceᶜ
  have hV : IsOpen V := (hU.inter isOpen_ball).inter ace.isOpen_compl
  have aNU : (0 : E) ∈ V :=
    ⟨⟨aO7, mem_ball_self hη⟩, K.fsN⟩
  obtain ⟨C, L, J, hC, hcv, h0C, hCV, hL, hrep, hJ, hJC⟩ :=
    hV.knq aNU c
  have hlocal : K.space ∩ C = (K.jZ 0).space ∩ C := by
    apply Subset.antisymm
    · exact fun _ hx => ⟨ab8 ⟨hx.1, (hCV hx.2).1.2⟩, hx.2⟩
    · exact fun _ hx =>
        ⟨zV (show K.jZ 0 ≤ K from fun _ hs => hs.1) hx.1, hx.2⟩
  exact ⟨C, L, J, hC, hcv, h0C, fun _ hx => (hCV hx).1.1,
    disjoint_left.mpr (fun _ hx hy => (hCV hx).2 hy), hlocal,
    hL, hrep, hJ, hJC⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Polygon
theorem qQg {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    (hup : ∀ i, 0 ≤ (P i).2) :
    closure P.inside ∩ {z : ℝ × ℝ | z.2 = 0} =
      P.boundary ℝ ∩ {z : ℝ × ℝ | z.2 = 0} := by
  have hsub : closure P.inside ⊆ (univ : Set ℝ) ×ˢ Ici (0 : ℝ) := by
    apply P.c4B hP hi
      ((convex_univ : Convex ℝ (univ : Set ℝ)).prod (convex_Ici (0 : ℝ)))
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_univ _, hup i⟩
  ext z
  constructor
  · rintro ⟨hz, hz0⟩
    refine ⟨?_, hz0⟩
    rw [← P.aDc hP hi, frontier]
    refine ⟨hz, ?_⟩
    intro hzint
    have hzi : z ∈ interior (closure P.inside) :=
      interior_mono subset_closure hzint
    have hstrict := interior_mono hsub hzi
    rw [interior_prod_eq, interior_univ, interior_Ici] at hstrict
    exact (lt_irrefl (0 : ℝ)) (hz0 ▸ hstrict.2)
  · rintro ⟨hz, hz0⟩
    exact ⟨frontier_subset_closure (P.aDc hP hi ▸ hz), hz0⟩
end Polygon
end
section
open Set Geometry aDv
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem aaym
    (K G : SimplicialComplex ℝ E) (hG : G.faces.Finite)
    (hdegree : ∀ v, (G.lJ.pZ.neighborSet v).ncard ≤ 2)
    {v0 v1 v2 : E} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
    (hs : ({v0, v1, v2} : Finset E) ∈ K.faces)
    (hGT : G.space ⊆ convexHull ℝ ({v0, v1, v2} : Set E)) :
    ∃ (F : (ℝ × ℝ) →ᴬ[ℝ] E) (R : E →ᴬ[ℝ] (ℝ × ℝ)),
      Function.LeftInverse R F ∧
      EqOn (F ∘ R) id (affineSpan ℝ ({v0, v1, v2} : Set E)) ∧
      F (0, 0) = v0 ∧ F (1, 0) = v1 ∧ F (0, 1) = v2 ∧
      F '' convexHull ℝ (range atV) = convexHull ℝ ({v0, v1, v2} : Set E) ∧
      F '' segment ℝ (0, 0) (1, 0) = convexHull ℝ ({v0, v1} : Set E) ∧
      ∀ (C : G.lJ.pZ.ConnectedComponent),
        (∃ v : C, (G.lJ.pZ.neighborSet v.val).ncard = 1) →
        C.toSimpleGraph.akK (fun v => (v.val : E)) ∩
            intrinsicFrontier ℝ (convexHull ℝ ({v0, v1, v2} : Set E)) =
          Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
            (G.lJ.pZ.neighborSet v).ncard = 1} →
        Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
            (G.lJ.pZ.neighborSet v).ncard = 1} ⊆
          convexHull ℝ ({v0, v1} : Set E) →
        ∃ (n : ℕ) (e : Fin (n + 2) ≃ C),
          let q : Fin (n + 2) → E := fun i => ((e i).val : E)
          let p : Fin (n + 2) → ℝ × ℝ := R ∘ q
          C.toSimpleGraph.akK (fun v => (v.val : E)) = Polygon.auJ q ∧
          c8 ℝ (C.toSimpleGraph.akK (fun v => (v.val : E)))
            {q 0, q (Fin.last (n + 1))} ∧
          Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
              (G.lJ.pZ.neighborSet v).ncard = 1} =
            {q 0, q (Fin.last (n + 1))} ∧
          Function.Injective p ∧
          (∀ i j : Fin (n + 1),
            segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
              convexHull ℝ (({p i.castSucc, p i.succ} : Set (ℝ × ℝ)) ∩
                {p j.castSucc, p j.succ})) ∧
          (∀ i, 0 ≤ (p i).2) ∧
          Polygon.auJ p ∩ {z : ℝ × ℝ | z.2 = 0} =
            {p 0, p (Fin.last (n + 1))} ∧
          R '' C.toSimpleGraph.akK (fun v => (v.val : E)) = Polygon.auJ p ∧
          F '' Polygon.auJ p = C.toSimpleGraph.akK (fun v => (v.val : E)) := by
  classical
  obtain ⟨F, R, hRF, hFR, hF0, hF1, hF2, n8, u6, kdv, hzero⟩ :=
    K.gRl h01 h02 h12 (by
      convert hs using 1
      ext x
      simp)
  have iN3 (x : E) (hx : x ∈ convexHull ℝ ({v0, v1, v2} : Set E)) : F (R x) = x :=
    hFR (convexHull_subset_affineSpan _ hx)
  have hRi : InjOn R (convexHull ℝ ({v0, v1, v2} : Set E)) := by
    intro x hx y hy hxy
    exact (iN3 x hx).symm.trans ((congrArg F hxy).trans (iN3 y hy))
  have fLI : convexHull ℝ ({v0, v1} : Set E) ⊆
      intrinsicFrontier ℝ (convexHull ℝ ({v0, v1, v2} : Set E)) := by
    have hsub : ({v0, v1} : Finset E) ⊂ {v0, v1, v2} :=
      Finset.ssubset_iff_subset_ne.mpr ⟨by simp [Finset.subset_iff], by
      intro heq
      have : v2 ∈ ({v0, v1} : Finset E) := heq ▸ (by simp)
      simp [h02.symm, h12.symm] at this⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      (K.indep hs).bGV hsub
  refine ⟨F, R, hRF, hFR, hF0, hF1, hF2, n8, u6, ?_⟩
  intro C aSm cW aqe
  obtain ⟨n, e, o7, hball, rP, hadj⟩ :=
    G.qQh hG hdegree C aSm
  let q : Fin (n + 2) → E := fun i => ((e i).val : E)
  let p : Fin (n + 2) → ℝ × ℝ := R ∘ q
  have hqT (i : Fin (n + 2)) : q i ∈ convexHull ℝ ({v0, v1, v2} : Set E) :=
    hGT (G.subset_space (e i).val.property (by simp [q]))
  have bMZ : Function.Injective q :=
    (Subtype.val_injective.comp Subtype.val_injective).comp e.injective
  have mHo (i : Fin (n + 1)) : segment ℝ (q i.castSucc) (q i.succ) ⊆
      convexHull ℝ ({v0, v1, v2} : Set E) :=
    (convex_convexHull ℝ _).segment_subset (hqT _) (hqT _)
  have kdE : Polygon.auJ q ⊆ convexHull ℝ ({v0, v1, v2} : Set E) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mHo i hi
  have mHp : R '' Polygon.auJ q = Polygon.auJ p := by
    simp only [Polygon.auJ, image_iUnion]
    apply iUnion_congr
    intro i
    exact image_segment ℝ R.toAffineMap (q i.castSucc) (q i.succ)
  have aayv : F '' Polygon.auJ p = Polygon.auJ q := by
    rw [← mHp, ← image_comp]
    exact (image_congr (fun x hx => iN3 x (kdE hx))).trans (image_id _)
  have mHq (x : E) (hx : x ∈ convexHull ℝ ({v0, v1, v2} : Set E)) :
      (R x).2 = 0 ↔ x ∈ convexHull ℝ ({v0, v1} : Set E) := by
    constructor
    · intro hx0
      have hright := (b7C (R x)).mp (kdv.subset ⟨x, hx, rfl⟩)
      have aPP : R x ∈ segment ℝ (0, 0) (1, 0) := by
        rw [segment_eq_image_lineMap]
        refine ⟨(R x).1, ⟨hright.1, by linarith [hright.2.2]⟩, ?_⟩
        apply Prod.ext <;> simp [AffineMap.lineMap_apply, hx0]
      exact u6.subset ⟨R x, aPP, iN3 x hx⟩
    · intro biI
      exact hzero (R x) (by rw [iN3 x hx]; exact biI)
  have mJ : Polygon.auJ p ∩ {z : ℝ × ℝ | z.2 = 0} =
      {p 0, p (Fin.last (n + 1))} := by
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      obtain ⟨x, hx, rfl⟩ := mHp.symm.subset hz
      have biI := (mHq x (kdE hx)).mp hz0
      have b29 := rP.subset (cW.subset
        ⟨o7.symm.subset hx, fLI biI⟩)
      rcases b29 with hx0 | fth
      · exact Or.inl (congrArg R hx0)
      · exact Or.inr (congrArg R fth)
    · rintro (rfl | rfl)
      · exact ⟨Polygon.dtn p 0,
          (mHq _ (hqT 0)).mpr (aqe (rP.symm.subset (Or.inl rfl)))⟩
      · exact ⟨Polygon.dtn p _,
          (mHq _ (hqT _)).mpr (aqe (rP.symm.subset (Or.inr rfl)))⟩
  refine ⟨n, e, o7, hball, rP, ?_, ?_, ?_, mJ, ?_, ?_⟩
  · intro i j hij
    exact bMZ (hRi (hqT i) (hqT j) hij)
  · intro i j x hx
    have hi := (image_segment ℝ R.toAffineMap (q i.castSucc) (q i.succ)).symm.subset hx.1
    have hj := (image_segment ℝ R.toAffineMap (q j.castSucc) (q j.succ)).symm.subset hx.2
    obtain ⟨y, hy, hyx⟩ := hi
    obtain ⟨z, hz, hzx⟩ := hj
    have hyz : y = z := hRi (mHo i hy) (mHo j hz) (hyx.trans hzx.symm)
    subst z
    have ahG := G.ftf
      ((hadj _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
      ((hadj _ _).mpr ⟨j, Or.inl ⟨rfl, rfl⟩⟩)
    have hyh := ahG ⟨hy, hz⟩
    have aIa : x ∈ R '' convexHull ℝ
        (({q i.castSucc, q i.succ} : Set E) ∩ {q j.castSucc, q j.succ}) :=
      ⟨y, hyh, hyx⟩
    have aayw := (R.toAffineMap.image_convexHull _).subset aIa
    apply convexHull_mono (s := R ''
      (({q i.castSucc, q i.succ} : Set E) ∩ {q j.castSucc, q j.succ})) ?_ aayw
    rintro z ⟨w, ⟨hwi, hwj⟩, rfl⟩
    constructor <;> simp only [mem_insert_iff, mem_singleton_iff] at *
    · rcases hwi with rfl | rfl <;> simp [q]
    · rcases hwj with rfl | rfl <;> simp [q]
  · intro i
    exact ((b7C (p i)).mp (kdv.subset ⟨q i, hqT i, rfl⟩)).2.1
  · rw [o7]
    exact mHp
  · exact aayv.trans o7.symm
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace Geometry.dgc
variable {X ι : Type*}
theorem aaLV (P : Set X) (D : ι → Set X) (i : ι)
    {B : Set X} (aph : D i ∩ P = B)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) :
    (Subtype.val : (P ∪ ⋃ j, D j : Set X) → X) ⁻¹' (D i \ B) =
      ((Subtype.val : (P ∪ ⋃ j, D j : Set X) → X) ⁻¹'
        (P ∪ ⋃ j : {j // j ≠ i}, D j))ᶜ := by
  classical
  ext x
  constructor
  · rintro ⟨hxD, hxB⟩ (hxP | iL5)
    · exact hxB (aph.subset ⟨hxD, hxP⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp iL5
      exact disjoint_left.mp (hdis j.property.symm) hxD hj
  · intro hx
    have hxP : (x : X) ∉ P := fun h => hx (Or.inl h)
    have hxD : (x : X) ∈ D i := by
      obtain ⟨j, hj⟩ := mem_iUnion.mp (x.property.resolve_left hxP)
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact False.elim (hx (Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)))
    exact ⟨hxD, fun hB => hxP (aph.symm.subset hB).2⟩
theorem aaLW [Qd X] [Finite ι] (P : Set X) (D : ι → Set X)
    (hP : IsClosed P) (hD : ∀ i, IsClosed (D i)) (i : ι)
    {B : Set X} (aph : D i ∩ P = B)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) :
    IsOpen ((Subtype.val : (P ∪ ⋃ j, D j : Set X) → X) ⁻¹' (D i \ B)) := by
  rw [aaLV P D i aph hdis]
  exact ((hP.union (isClosed_iUnion_of_finite (fun j : {j // j ≠ i} => hD j))).preimage
    continuous_subtype_val).isOpen_compl
end Geometry.dgc
namespace Set
local notation "V3" => (Fin 3 → ℝ)
variable {E W ι : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qb W] [Qc ℝ W]
  [FiniteDimensional ℝ W] [Finite ι]
theorem c8.aaLS
    (P : Set E) (D : ι → Set E) (hP : IsClosed P)
    (hclosed : ∀ i, IsClosed (D i))
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) (i : ι)
    {B : Set E} (hD : c8 W (D i) B) (aph : D i ∩ P = B)
    (c : W ≃L[ℝ] V3) {p : E} (hp : p ∈ D i \ B) :
    ∃ (e : Qa (P ∪ ⋃ j, D j : Set E) V3)
      (f : E → V3) (g : V3 → E),
      e.source = (Subtype.val : (P ∪ ⋃ j, D j : Set E) → E) ⁻¹' (D i \ B) ∧
      e.target = interior (closedBall (0 : V3) 1) ∧
      (⟨p, Or.inr (mem_iUnion.mpr ⟨i, hp.1⟩)⟩ : (P ∪ ⋃ j, D j : Set E)) ∈ e.source ∧
      fF f (D i) ∧
      fF g (closedBall (0 : V3) 1) ∧
      (∀ x : (P ∪ ⋃ j, D j : Set E), e x = f x) ∧
      (∀ y ∈ closedBall (0 : V3) 1, (e.symm y : E) = g y) ∧
      MapsTo g (closedBall (0 : V3) 1) (D i) ∧
      LeftInvOn g f (D i) ∧ RightInvOn g f (closedBall (0 : V3) 1) := by
  have hDT : D i ⊆ P ∪ ⋃ j, D j :=
    fun _ hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
  obtain ⟨e, f, g, hs, ht, hf, hg, hef, heg, hgm, hgf, hfg⟩ :=
    hD.iPl c hDT
      (Geometry.dgc.aaLW P D hP hclosed i aph hdis)
  exact ⟨e, f, g, hs, ht, hs.symm ▸ hp, hf, hg, hef, heg, hgm, hgf, hfg⟩
end Set
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaLN
    {X E ι : Type*} [Qd X]
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R U : Set X} {P : Set E}
    (he : j3 e R) (f : X → E)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f R) (H : R ≃ₜ P) (hH : ∀ x : R, (H x : E) = f x)
    (hU : IsOpen U) {p : X} (hp : p ∈ U ∩ interior R) :
    ∃ A B : Set E, c8 V3 A B ∧
      A ⊆ f '' (U ∩ interior R) ∧ A ⊆ P ∧ f p ∈ A \ B ∧
      IsOpen ((Subtype.val : P → E) ⁻¹' (A \ B)) := by
  obtain ⟨i, hpi⟩ := he.cover p
  let Q := e i
  let V := Q.target ∩ Q.symm ⁻¹' (U ∩ interior R)
  have hV : IsOpen V := Q.symm.continuousOn.isOpen_inter_preimage Q.open_target
    (hU.inter isOpen_interior)
  have hpV : Q p ∈ V := by
    refine ⟨Q.mapsTo hpi, ?_⟩
    change Q.symm (Q p) ∈ U ∩ interior R
    rw [Q.left_inv hpi]
    exact hp
  obtain ⟨K, hK, dXD, hpK, hKV⟩ := hV.bYC hpV
  have hKQ : K.space ⊆ Q.target := fun _ hx => (hKV hx).1
  have hKU : MapsTo Q.symm K.space (U ∩ interior R) := fun _ hx => (hKV hx).2
  have hKR : MapsTo Q.symm K.space R := fun _ hx => interior_subset (hKU hx).2
  have hKc := K.adC hK
  have hball : c8 V3 K.space (frontier K.space) :=
    dtb hKc dXD ⟨Q p, hpK⟩ K hK rfl
  have hmap : fF (f ∘ Q.symm) K.space :=
    (hf i).afb K hK hKQ
  have hinj : InjOn (f ∘ Q.symm) K.space := by
    intro x hx y hy hxy
    exact Q.symm.injOn (hKQ hx) (hKQ hy) (hfi (hKR hx) (hKR hy) hxy)
  let A := (f ∘ Q.symm) '' K.space
  let B := (f ∘ Q.symm) '' frontier K.space
  have hdiff : A \ B = (f ∘ Q.symm) '' interior K.space := by
    dsimp only [A, B]
    rw [← self_sdiff_frontier K.space]
    simpa only [inter_eq_right.mpr hKc.isClosed.frontier_subset] using
      (Set.InjOn.image_sdiff (t := frontier K.space) hinj).symm
  have hAP : A ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    change f (Q.symm x) ∈ P
    exact hH ⟨Q.symm x, hKR hx⟩ ▸ (H ⟨Q.symm x, hKR hx⟩).property
  refine ⟨A, B, hball.image hmap hinj, ?_, hAP, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem f (hKU hx)
  · rw [hdiff]
    refine ⟨Q p, hpK, ?_⟩
    change f (Q.symm (Q p)) = f p
    rw [Q.left_inv hpi]
  · rw [hdiff]
    simp only [Function.comp_def]
    rw [← image_image f Q.symm]
    apply mEf H f hH
    · rintro _ ⟨x, hx, rfl⟩
      exact hKR (interior_subset hx)
    · exact (Q.symm.isOpen_image_of_subset_source isOpen_interior
        (interior_subset.trans hKQ)).preimage continuous_subtype_val
theorem aaLO
    {X E ι : Type*} [Qd X]
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R U : Set X} {P : Set E}
    (he : j3 e R) (f : X → E)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f R) (H : R ≃ₜ P) (hH : ∀ x : R, (H x : E) = f x)
    (hU : IsOpen U) {p : X} (hp : p ∈ U ∩ interior R) :
    ∃ (A B : Set E) (Q : Qa P V3) (a : E → V3) (b : V3 → E),
      c8 V3 A B ∧ A ⊆ f '' (U ∩ interior R) ∧ A ⊆ P ∧
      H ⟨p, interior_subset hp.2⟩ ∈ Q.source ∧
      Q.source = (Subtype.val : P → E) ⁻¹' (A \ B) ∧
      Q.target = interior (Metric.closedBall (0 : V3) 1) ∧
      fF a A ∧
      fF b (Metric.closedBall (0 : V3) 1) ∧
      (∀ x : P, Q x = a x) ∧
      (∀ y ∈ Metric.closedBall (0 : V3) 1, (Q.symm y : E) = b y) ∧
      MapsTo b (Metric.closedBall (0 : V3) 1) A ∧
      LeftInvOn b a A ∧ RightInvOn b a (Metric.closedBall (0 : V3) 1) := by
  obtain ⟨A, B, hball, hAU, hAP, hpA, hopen⟩ :=
    aaLN he f hf hfi H hH hU hp
  obtain ⟨Q, a, b, hQs, hQt, ha, hb, hQa, hQb, hbA, hba, hab⟩ :=
    hball.iPl (ContinuousLinearEquiv.refl ℝ V3) hAP hopen
  refine ⟨A, B, Q, a, b, hball, hAU, hAP, ?_, hQs, hQt, ha, hb, hQa, hQb, hbA, hba, hab⟩
  rw [hQs]
  change (H ⟨p, interior_subset hp.2⟩ : E) ∈ A \ B
  rw [hH]
  exact hpA
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaLG
    {X Y V : Type*} [Qd X] [Qd Y] [Qd V]
    {U : Set X} {W : Set Y} (f : X → Y) (G : U ≃ₜ f '' U)
    (hG : ∀ x : U, (G x : Y) = f x) (hU : IsOpen U)
    (hUW : f '' U ⊆ W)
    (hopen : IsOpen ((Subtype.val : W → Y) ⁻¹' (f '' U)))
    (B : Qa X V) (p : U) (hp : (p : X) ∈ B.source) :
    ∃ q : Qa W V,
      q.source = (Subtype.val : W → Y) ⁻¹' (f '' (U ∩ B.source)) ∧
      q.target = B.target ∩ B.symm ⁻¹' U ∧
      (⟨f p, hUW (mem_image_of_mem f p.property)⟩ : W) ∈ q.source ∧
      (∀ x : U, (x : X) ∈ B.source →
        q ⟨f x, hUW (mem_image_of_mem f x.property)⟩ = B x) ∧
      ∀ y ∈ q.target, (q.symm y : Y) = f (B.symm y) := by
  let O : TopologicalSpace.Opens W := ⟨(Subtype.val : W → Y) ⁻¹' (f '' U), hopen⟩
  let J : (f '' U) ≃ₜ O := {
    toFun := fun x => ⟨⟨x, hUW x.property⟩, x.property⟩
    invFun := fun x => ⟨(x : W), x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let hO : Nonempty O := ⟨J (G p)⟩
  let H := G.trans J
  let j := H.toOpenPartialHomeomorph.trans (O.openPartialHomeomorphSubtypeCoe hO)
  have hjs : j.source = Set.univ := by simp [j]
  have hjt : j.target = (Subtype.val : W → Y) ⁻¹' (f '' U) := by simp [j, O]
  have hjv (x : U) : (j x : Y) = f x := hG x
  let Uo : TopologicalSpace.Opens X := ⟨U, hU⟩
  let hUn : Nonempty Uo := ⟨p⟩
  let Br := B.subtypeRestr hUn
  let q := j.symm.trans Br
  have hqs : q.source = (Subtype.val : W → Y) ⁻¹' (f '' (U ∩ B.source)) := by
    ext z
    constructor
    · rintro ⟨hz, hzB⟩
      have hz' : z ∈ j.target := hz
      rw [hjt] at hz'
      obtain ⟨x, hxU, hfx⟩ := hz'
      have hxj : j ⟨x, hxU⟩ = z := Subtype.ext ((hjv _).trans hfx)
      have hxinv : j.symm z = ⟨x, hxU⟩ := by
        rw [← hxj]
        exact j.left_inv (hjs.symm ▸ mem_univ _)
      change j.symm z ∈ Br.source at hzB
      rw [hxinv, B.subtypeRestr_source hUn] at hzB
      exact ⟨x, ⟨hxU, hzB⟩, hfx⟩
    · rintro ⟨x, ⟨hxU, hxB⟩, hfx⟩
      have hxj : j ⟨x, hxU⟩ = z := Subtype.ext ((hjv _).trans hfx)
      have hxinv : j.symm z = ⟨x, hxU⟩ := by
        rw [← hxj]
        exact j.left_inv (hjs.symm ▸ mem_univ _)
      refine ⟨?_, ?_⟩
      · change z ∈ j.target
        rw [hjt]
        exact ⟨x, hxU, hfx⟩
      · change j.symm z ∈ Br.source
        rw [hxinv, B.subtypeRestr_source hUn]
        exact hxB
  have hqt : q.target = B.target ∩ B.symm ⁻¹' U := by
    change Br.target ∩ Br.symm ⁻¹' j.source = _
    rw [hjs]
    simp only [preimage_univ, inter_univ]
    simp only [Br, OpenPartialHomeomorph.subtypeRestr_def,
      OpenPartialHomeomorph.trans_target,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    rfl
  refine ⟨q, hqs, hqt, ?_, ?_, ?_⟩
  · rw [hqs]
    exact ⟨p, ⟨p.property, hp⟩, rfl⟩
  · intro x hx
    change Br (j.symm ⟨f x, _⟩) = B x
    have hxj : j x = ⟨f x, hUW (mem_image_of_mem f x.property)⟩ := Subtype.ext (hjv x)
    rw [← hxj, j.left_inv (hjs.symm ▸ mem_univ _)]
    rfl
  · intro y hy
    have hyBr : y ∈ Br.target := hy.1
    change (j (Br.symm y) : Y) = _
    rw [hjv]
    exact congrArg f (B.subtypeRestr_symm_apply hUn hyBr)
theorem aaLI
    {X E ι : Type*} [Qd X]
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R U : Set X} {P C : Set E}
    (he : j3 e R) (H : R ≃ₜ P) (f : X → E)
    (hH : ∀ x : R, (H x : E) = f x)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hUR : U ⊆ R) (hU : IsOpen U) (hP : IsClosed P) (hC : IsClosed C)
    (hdis : Disjoint (f '' U) C)
    (B : Qa X V3)
    (hB : ∀ i, (e i).symm.trans B ∈ jz V3)
    (p : U) (hp : (p : X) ∈ B.source) :
    ∃ (hUW : f '' U ⊆ P ∪ C) (q : Qa ↥(P ∪ C) V3),
      q.source = (Subtype.val : ↥(P ∪ C) → E) ⁻¹' (f '' (U ∩ B.source)) ∧
      q.target = B.target ∩ B.symm ⁻¹' U ∧
      (⟨f p, hUW (mem_image_of_mem f p.property)⟩ : ↥(P ∪ C)) ∈ q.source ∧
      (∀ x : U, (x : X) ∈ B.source →
        q ⟨f x, hUW (mem_image_of_mem f x.property)⟩ = B x) ∧
      (∀ y ∈ q.target, (q.symm y : E) = f (B.symm y)) ∧
      k7 (fun y => (q.symm y : E)) q.target := by
  obtain ⟨G, hG, hUW, hopen⟩ :=
    aaKS H f hH hUR hU hP hC hdis
  obtain ⟨q, hqs, hqt, hpq, hqf, hqg⟩ :=
    aaLG f G hG hU hUW hopen B p hp
  refine ⟨hUW, q, hqs, hqt, hpq, hqf, hqg, ?_⟩
  have hlocal := OpenPartialHomeomorph.iNQ
    e he.cover hf B hB
  apply (hlocal.mono q.open_target (hqt.subset.trans inter_subset_left)).congr
  exact fun y hy => (hqg y hy).symm
theorem aaLJ
    {X E : Type*} [Qd X] [Qd E]
    {R U D : Set X} {W C : Set E} (f : X → E)
    (hfi : InjOn f R) (hUR : U ⊆ R) (hDR : D ⊆ R)
    (hdis : Disjoint (f '' U) C)
    (B : Qa X V3) (q : Qa W V3)
    (hqt : q.target ⊆ B.target ∩ B.symm ⁻¹' U)
    (hqg : ∀ y ∈ q.target, (q.symm y : E) = f (B.symm y))
    (ell : V3 → ℝ)
    (wD : ∀ x ∈ U ∩ B.source, x ∈ D ↔ 0 ≤ ell (B x)) :
    ∀ z ∈ q.source, (z : E) ∈ f '' D ∪ C ↔ 0 ≤ ell (q z) := by
  intro z hz
  have hy := hqt (q.mapsTo hz)
  let x := B.symm (q z)
  have hxU : x ∈ U := hy.2
  have hxB : x ∈ B.source := B.symm.mapsTo hy.1
  have hfx : f x = (z : E) :=
    (hqg (q z) (q.mapsTo hz)).symm.trans (congrArg Subtype.val (q.left_inv hz))
  have hzC : (z : E) ∉ C := by
    intro hzC
    exact disjoint_left.mp hdis ⟨x, hxU, hfx⟩ hzC
  have hmem : (z : E) ∈ f '' D ↔ x ∈ D := by
    constructor
    · rintro ⟨w, hw, hwz⟩
      have hwx := hfi (hDR hw) (hUR hxU) (hwz.trans hfx.symm)
      exact hwx ▸ hw
    · intro hxD
      exact ⟨x, hxD, hfx⟩
  rw [mem_union, or_iff_left hzC, hmem, wD x ⟨hxU, hxB⟩]
  rw [show B x = q z from B.right_inv hy.1]
theorem aaK7
    {X E ι : Type*} [Qd X]
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R U D : Set X} {P C : Set E}
    (he : j3 e R) (hD : j3 e D) (hDR : D ⊆ R)
    (H : R ≃ₜ P) (f : X → E) (hH : ∀ x : R, (H x : E) = f x)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hUR : U ⊆ R) (hU : IsOpen U) (hP : IsClosed P) (hC : IsClosed C)
    (hdis : Disjoint (f '' U) C) (p : U) (hp : (p : X) ∈ frontier D) :
    ∃ (hpW : f p ∈ P ∪ C) (q : Qa ↥(P ∪ C) V3)
      (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ (⟨f p, hpW⟩ : ↥(P ∪ C)) ∈ q.source ∧
      ell (q ⟨f p, hpW⟩) = 0 ∧
      (∀ z ∈ q.source, (z : E) ∈ f '' D ∪ C ↔ 0 ≤ ell (q z)) ∧
      k7 (fun y => (q.symm y : E)) q.target ∧
      ∀ z ∈ q.source, (z : E) ∈ f '' U := by
  obtain ⟨ell, v, B, hell, hpB, hzero, hB, wD⟩ := hD.halfspace p hp
  obtain ⟨hUW, q, hqs, hqt, hpq, hqf, hqg, hlocal⟩ :=
    aaLI he H f hH hf hUR hU hP hC hdis B hB p hpB
  have hfi : InjOn f R := by
    intro x hx y hy hxy
    have iIq : H ⟨x, hx⟩ = H ⟨y, hy⟩ :=
      Subtype.ext ((hH ⟨x, hx⟩).trans (hxy.trans (hH ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective iIq)
  refine ⟨hUW (mem_image_of_mem f p.property), q, ell, v, hell, hpq, ?_, ?_, hlocal, ?_⟩
  · rw [hqf p hpB]
    exact hzero
  · exact aaLJ f hfi hUR hDR hdis B q hqt.subset hqg ell
      (fun x hx => wD x hx.2)
  · intro z hz
    rw [hqs] at hz
    exact image_mono inter_subset_left hz
theorem aaK9
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {T W D : Set E} (hWT : W ⊆ T)
    (hW : IsOpen ((Subtype.val : T → E) ⁻¹' W))
    (q : Qa T V3) (ell : V3 → ℝ)
    (p : W) (hp : (⟨p, hWT p.property⟩ : T) ∈ q.source)
    (hzero : ell (q ⟨p, hWT p.property⟩) = 0)
    (wD : ∀ z ∈ q.source, (z : E) ∈ D ↔ 0 ≤ ell (q z))
    (hlocal : k7 (fun y => (q.symm y : E)) q.target) :
    ∃ B : Qa W V3,
      p ∈ B.source ∧ ell (B p) = 0 ∧
      (∀ z ∈ B.source, (z : E) ∈ D ↔ 0 ≤ ell (B z)) ∧
      k7 (fun y => (B.symm y : E)) B.target := by
  obtain ⟨B, hBs, hBt, hpB, hBf, hBg⟩ :=
    OpenPartialHomeomorph.qUK hWT hW q p hp
  refine ⟨B, hpB, ?_, ?_, ?_⟩
  · rw [hBf]
    exact hzero
  · intro z hz
    rw [hBf]
    rw [hBs] at hz
    exact wD ⟨z, hWT z.property⟩ hz
  · apply (hlocal.mono B.open_target (hBt.subset.trans inter_subset_left)).congr
    exact fun y hy => (hBg y hy).symm
end PoincareMT.aY
namespace OpenPartialHomeomorph
variable {E V : Type*}
  [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qb V] [Qc ℝ V] [FiniteDimensional ℝ V]
theorem qRq
    {W : Set E} (Q Q' : Qa W V)
    (hQ : k7 (fun y => (Q.symm y : E)) Q.target)
    {A : Set E} {f : E → V} (hf : fF f A)
    (hQs : ∀ x ∈ Q'.source, (x : E) ∈ A)
    (hQf : ∀ x ∈ Q'.source, Q' x = f x) :
    Q.symm.trans Q' ∈ jz V := by
  obtain ⟨f', U, _, hAU, hf', hff⟩ := hf.dYf
  apply (amL _).mpr
  have hcomp : k7
      (f' ∘ fun y => (Q.symm y : E)) (Q.symm.trans Q').source := by
    apply (hf'.comp hQ).mono (Q.symm.trans Q').open_source
    intro y hy
    exact ⟨hy.1, hAU (hQs (Q.symm y) hy.2)⟩
  apply hcomp.congr
  intro y hy
  have hy' : Q.symm y ∈ Q'.source := hy.2
  exact (hff (hQs (Q.symm y) hy')).trans (hQf (Q.symm y) hy').symm
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace Set
local notation "V3" => (Fin 3 → ℝ)
private theorem mNW
    {X Y : Type*} [Qd X] [Qd Y] (e : X ≃ₜ Y) :
    ∃ H : ConnectedComponents X ≃ₜ ConnectedComponents Y,
      ∀ x, H (ConnectedComponents.mk x) = ConnectedComponents.mk (e x) := by
  have aiS (y : Y) : IsConnected (e ⁻¹' {y}) := by
    have heq : e ⁻¹' {y} = {e.symm y} := by
      ext x
      change e x = y ↔ x = e.symm y
      constructor
      · intro h
        simpa only [e.symm_apply_apply] using congrArg e.symm h
      · rintro rfl
        exact e.apply_symm_apply y
    rw [heq]
    exact isConnected_singleton
  exact ⟨e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph aiS, fun _ => rfl⟩
theorem qZJ
    {E κ : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite κ]
    {P : Set E} (D B : κ → Set E)
    (hP : IsClosed P) (hD : ∀ i, c8 V3 (D i) (B i))
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (aph : ∀ i, P ∩ D i = B i) :
    ∃ H : ConnectedComponents P ≃ₜ ConnectedComponents (P ∪ ⋃ i, D i : Set E),
      ∀ x : P, H (ConnectedComponents.mk x) =
        ConnectedComponents.mk (⟨x, Or.inl x.property⟩ : (P ∪ ⋃ i, D i : Set E)) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  have hfinite (s : Finset κ) :
      ∃ H : ConnectedComponents P ≃ₜ ConnectedComponents (P ∪ ⋃ i ∈ s, D i : Set E),
        ∀ x : P, H (ConnectedComponents.mk x) =
          ConnectedComponents.mk (⟨x, Or.inl x.property⟩ : (P ∪ ⋃ i ∈ s, D i : Set E)) := by
    induction s using Finset.induction_on with
    | empty =>
      have hempty : (P ∪ ⋃ i ∈ (∅ : Finset κ), D i) = P := by simp
      obtain ⟨G, hG⟩ := mNW (Homeomorph.setCongr hempty.symm)
      exact ⟨G, hG⟩
    | @insert i s his ih =>
      obtain ⟨H, hH⟩ := ih
      have hclosed : IsClosed (P ∪ ⋃ j ∈ s, D j) :=
        hP.union (isClosed_biUnion_finset (fun j _ => (hD j).isCompact.isClosed))
      have hinter : (P ∪ ⋃ j ∈ s, D j) ∩ D i = B i := by
        apply Subset.antisymm
        · rintro x ⟨hxP | hxD, hxi⟩
          · exact (aph i).subset ⟨hxP, hxi⟩
          · obtain ⟨j, hjs, hxj⟩ := mem_iUnion₂.mp hxD
            have hji : j ≠ i := fun h => his (h ▸ hjs)
            exact False.elim (disjoint_left.mp (hdis hji) hxj hxi)
        · intro x hx
          have hp := (aph i).symm.subset hx
          exact ⟨Or.inl hp.1, hp.2⟩
      obtain ⟨A, hA⟩ := (hD i).aaYG hclosed hinter
      have hunion : (P ∪ ⋃ j ∈ s, D j) ∪ D i = P ∪ ⋃ j ∈ insert i s, D j := by
        rw [Finset.set_biUnion_insert]
        rw [← union_assoc]
        exact union_right_comm _ _ _
      obtain ⟨G, hG⟩ := mNW (Homeomorph.setCongr hunion)
      refine ⟨(H.trans A).trans G, fun x => ?_⟩
      change G (A (H (ConnectedComponents.mk x))) = _
      rw [hH, hA, hG]
      rfl
  obtain ⟨H, hH⟩ := hfinite Finset.univ
  have huniv : (P ∪ ⋃ i ∈ (Finset.univ : Finset κ), D i) = P ∪ ⋃ i, D i := by simp
  obtain ⟨G, hG⟩ := mNW (Homeomorph.setCongr huniv)
  refine ⟨H.trans G, fun x => ?_⟩
  change G (H (ConnectedComponents.mk x)) = _
  rw [hH, hG]
  rfl
end Set
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem iMg
    {X ι E M G : Type*} [Qd X]
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qb M] [Qc ℝ M]
    [Qb G] [Qc ℝ G] [FiniteDimensional ℝ G]
    {e : ι → Qa X V3} {D bd Z : Set E} {R : Set X}
    {p : E → X} {F : X → G}
    (hD : c8 M D bd) (hp : e5 e p Z)
    (hDZ : D ⊆ Z) (hpi : InjOn p Z) (hpR : MapsTo p D R)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F R) :
    c8 M (F '' (p '' D)) (F '' (p '' bd)) := by
  have ehd := hD
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := ehd
  have hcomp : fF (F ∘ p) D := by
    rw [←hKs]
    exact (hp.restrict_finite K hK (hKs.subset.trans hDZ)).aQN
      K hK hF
  have e0V : InjOn (F ∘ p) D := by
    intro x hx y hy hxy
    exact hpi (hDZ hx) (hDZ hy) (hFi (hpR hx) (hpR hy) hxy)
  simpa only [image_comp] using hD.image hcomp e0V
theorem adW.e0b
    {X ι G : Type*} [Qd X]
    [Qb G] [Qc ℝ G] [FiniteDimensional ℝ G]
    {e : ι → Qa X V3} {D bd R : Set X}
    (b : adW e D bd) (hDR : D ⊆ R) (F : X → G)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F R) :
    c8 V3 (F '' D) (F '' bd) := by
  have gEK : b.map '' closedBall (0 : V3) 1 = D := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [b.map_eq ⟨x,hx⟩]
      exact (b.parametrization ⟨x,hx⟩).property
    · intro x hx
      obtain ⟨z,hz⟩ := b.parametrization.surjective ⟨x,hx⟩
      exact ⟨z,z.property,(b.map_eq z).trans (congrArg Subtype.val hz)⟩
  have aaYn : b.map '' sphere (0 : V3) 1 = bd := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      let z : closedBall (0 : V3) 1 := ⟨x,sphere_subset_closedBall hx⟩
      rw [b.map_eq z]
      exact (b.aBy z).mpr hx
    · intro x hx
      obtain ⟨z,hz⟩ := b.parametrization.surjective ⟨x,b.aoY hx⟩
      have hzbd : (b.parametrization z : X) ∈ bd := by rw [hz]; exact hx
      exact ⟨z,(b.aBy z).mp hzbd,
        (b.map_eq z).trans (congrArg Subtype.val hz)⟩
  have hbi : InjOn b.map (closedBall (0 : V3) 1) := by
    intro x hx y hy hxy
    rw [b.map_eq ⟨x,hx⟩,b.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (b.parametrization.injective (Subtype.ext hxy))
  have hpR : MapsTo b.map (closedBall (0 : V3) 1) R := by
    intro x hx
    exact hDR (gEK.subset ⟨x,hx,rfl⟩)
  simpa only [gEK,aaYn] using iMg
    (arl (ι := Fin 3)) b.afd subset_rfl hbi hpR hF hFi
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private theorem aay4
    (K : SimplicialComplex ℝ V3) {s : Finset V3} (hs : s ∈ K.faces)
    (hs2 : s.card = 2) (A : V3 →ᵃ[ℝ] ℝ) {p : V3}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hpzero : A p = 0) (hne : ∃ v ∈ s, A v ≠ 0) :
    ∃ u v : V3, u ≠ v ∧ s = {u, v} ∧ A u < 0 ∧ 0 < A v := by
  classical
  obtain ⟨u, v, huv, hsuv⟩ := Finset.card_eq_two.mp hs2
  obtain ⟨w, hw, hsum, hval⟩ := (K.indep hs).e0Y hp
  have hwu := hw u (hsuv.symm ▸ Finset.mem_insert_self _ _)
  have hwv := hw v (hsuv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hsum' : w u + w v = 1 := by simpa only [hsuv, Finset.sum_pair huv] using hsum
  have w8 : AffineMap.lineMap u v (w v) = p := by
    rw [AffineMap.lineMap_apply_module, show 1 - w v = w u by linarith]
    simpa only [hsuv, Finset.sum_pair huv] using hval
  have bqz : w u * A u + w v * A v = 0 := by
    have h := congrArg A w8
    rw [A.apply_lineMap, AffineMap.lineMap_apply_module,
      show 1 - w v = w u by linarith, hpzero] at h
    simpa only [smul_eq_mul] using h
  have hn : A u ≠ 0 ∨ A v ≠ 0 := by
    obtain ⟨z, hz, hzero⟩ := hne
    simp only [hsuv, Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz.elim (fun h => Or.inl (h ▸ hzero)) (fun h => Or.inr (h ▸ hzero))
  by_cases hu : A u < 0
  · have hv : 0 < A v := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hwv.le (le_of_not_gt h)
      have := mul_neg_of_pos_of_neg hwu hu
      linarith
    exact ⟨u, v, huv, hsuv, hu, hv⟩
  · have hv : A v < 0 := by
      by_contra h
      have hu0 := le_of_not_gt hu
      have hv0 := le_of_not_gt h
      rcases hn with hn | hn
      · have := mul_pos hwu (lt_of_le_of_ne hu0 (Ne.symm hn))
        have := mul_nonneg hwv.le hv0
        linarith
      · have := mul_pos hwv (lt_of_le_of_ne hv0 (Ne.symm hn))
        have := mul_nonneg hwu.le hu0
        linarith
    have hu' : 0 < A u := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hwu.le (le_of_not_gt h)
      have := mul_neg_of_pos_of_neg hwv hv
      linarith
    exact ⟨v, u, huv.symm, hsuv.trans (Finset.pair_comm _ _), hv, hu'⟩
private theorem aay5
    (A : V3 →ᵃ[ℝ] ℝ) {u v p : V3} (hu : A u < 0) (hv : 0 < A v)
    (hp : p ∈ segment ℝ u v) (hpzero : A p = 0) :
    ∃ F : C3 ≃ᴬ[ℝ] V3, F 0 = p ∧
      (∀ z, A (F z) = z.2) ∧ F.symm u = ((0, 0), A u) ∧
      F.symm v = ((0, 0), A v) := by
  let ell : V3 →ₗ[ℝ] ℝ := A.linear
  have o8 : A v - A u ≠ 0 := (sub_pos.mpr (hu.trans hv)).ne'
  let d : V3 := (A v - A u)⁻¹ • (v - u)
  have hd : ell d = 1 := by
    change A.linear ((A v - A u)⁻¹ • (v - u)) = 1
    have hsub : A.linear (v - u) = A v - A u := A.linearMap_vsub v u
    rw [map_smul, hsub]
    exact inv_mul_cancel₀ o8
  have hell : ell ≠ 0 := by
    intro h
    have h0 : ell d = 0 := by rw [h]; rfl
    linarith
  have hker : Module.finrank ℝ ell.ker = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hell
    have hdim : Module.finrank ℝ V3 = 3 := by simp
    omega
  let e : V2 ≃ₗ[ℝ] ell.ker := LinearEquiv.ofFinrankEq _ _ (by
    simp [Module.finrank_prod, hker])
  let L : C3 →ₗ[ℝ] V3 :=
    (ell.ker.subtype.comp e.toLinearMap).comp (LinearMap.fst ℝ V2 ℝ) +
      (LinearMap.snd ℝ V2 ℝ).smulRight d
  have hL (z : C3) : L z = (e z.1 : V3) + z.2 • d := rfl
  have ju (z : C3) : ell (L z) = z.2 := by
    have he0 : ell (e z.1 : V3) = 0 := (e z.1).property
    rw [hL, map_add, map_smul, he0, hd]
    simp
  have hi : Function.Injective L := by
    intro x y hxy
    have hlast : x.2 = y.2 := (ju x).symm.trans ((congrArg ell hxy).trans (ju y))
    have fO : (e x.1 : V3) = e y.1 := by
      have heq : (e x.1 : V3) + y.2 • d = (e y.1 : V3) + y.2 • d := by
        simpa only [hL, hlast] using hxy
      exact add_right_cancel heq
    exact Prod.ext (e.injective (Subtype.ext fO)) hlast
  have hsurj : Function.Surjective L := by
    intro x
    let y : ell.ker := ⟨x - ell x • d, by
      change ell (x - ell x • d) = 0
      rw [map_sub, map_smul, hd]
      simp⟩
    refine ⟨(e.symm y, ell x), ?_⟩
    rw [hL, e.apply_symm_apply]
    change x - ell x • d + ell x • d = x
    abel
  let B := (LinearEquiv.ofBijective L ⟨hi, hsurj⟩).toContinuousLinearEquiv
  let F := B.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ V3 p)
  have hF (z : C3) : F z = L z + p := add_comm _ _
  have hFp : F 0 = p := by rw [hF, map_zero, zero_add]
  have f2U (z : C3) : A (F z) = z.2 := by
    rw [hF]
    change A (L z +ᵥ p) = z.2
    rw [A.map_vadd, hpzero]
    exact (add_zero _).trans (ju z)
  obtain ⟨t, _ht, htp⟩ := (segment_eq_image_lineMap ℝ u v).subset hp
  have hvalue : u + t • (v - u) = p := by
    rw [AffineMap.lineMap_apply_module] at htp
    calc
      u + t • (v - u) = (1 - t) • u + t • v := by module
      _ = p := htp
  have dB4 : t * (A v - A u) = -A u := by
    have h := congrArg A htp
    rw [A.apply_lineMap, AffineMap.lineMap_apply_module, hpzero] at h
    simp only [smul_eq_mul] at h
    nlinarith
  have eAK : t = -A u * (A v - A u)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (eq_div_iff o8).mpr dB4
  have mJ (r : ℝ) : F ((0, 0), r) = r • d + p := by
    rw [hF, hL]
    change (e (0 : V2) : V3) + r • d + p = r • d + p
    rw [map_zero]
    change (0 : V3) + r • d + p = r • d + p
    rw [zero_add]
  have ftl : F ((0, 0), A u) = u := by
    rw [mJ, ← hvalue, eAK]
    dsimp only [d]
    module
  have iN5 : F ((0, 0), A v) = v := by
    calc
      F ((0, 0), A v) = F ((0, 0), A u) + (A v - A u) • d := by
        rw [mJ, mJ]
        module
      _ = u + (v - u) := by
        rw [ftl]
        dsimp only [d]
        rw [smul_smul, mul_inv_cancel₀ o8, one_smul]
      _ = v := by abel
  exact ⟨F, hFp, f2U,
    (congrArg F.symm ftl).symm.trans (F.symm_apply_apply _),
    (congrArg F.symm iN5).symm.trans (F.symm_apply_apply _)⟩
theorem qQE
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (hbound : ∀ a ∈ K.faces, a.card ≤ 3)
    {s : Finset V3} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    (A : V3 →ᵃ[ℝ] ℝ) {p : V3}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hpzero : A p = 0) (hne : ∃ v ∈ s, A v ≠ 0)
    {d rim : Set V3} (hd : c8 (Fin 2 → ℝ) d rim)
    (hdK : d ⊆ K.space) (hpd : p ∈ d \ rim)
    (hopen : IsOpen ((Subtype.val : K.space → V3) ⁻¹' (d \ rim)))
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : Qa V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ K.space ↔ (H x).1.1 = 0) ∧
      ∀ x ∈ H.source, A x = (H x).2 := by
  classical
  obtain ⟨u, v, _huv, hsuv, hu, hv⟩ :=
    aay4 K hs hs2 A hp hpzero hne
  have b7h : p ∈ segment ℝ u v := by
    simpa only [hsuv, Finset.coe_pair, convexHull_pair] using intrinsicInterior_subset hp
  obtain ⟨a, b, hab, hset⟩ := ncard_eq_two.mp
    (K.gQ8 hK hbound hs hs2 hp hd hdK hpd hopen)
  have ha : a ∈ K.faces ∧ a.card = 3 ∧ s ⊆ a := by
    change a ∈ {t | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}
    rw [hset]
    exact Or.inl rfl
  have hb : b ∈ K.faces ∧ b.card = 3 ∧ s ⊆ b := by
    change b ∈ {t | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}
    rw [hset]
    exact Or.inr rfl
  have k9 (t : Finset V3) (ht : t ∈ K.faces) (hst : s ⊆ t) : t ⊆ a ∨ t ⊆ b := by
    have hlo := Finset.card_le_card hst
    have hhi := hbound t ht
    by_cases ht2 : t.card = 2
    · have he : s = t := Finset.eq_of_subset_of_card_le hst (by omega)
      exact Or.inl (he ▸ ha.2.2)
    · have hmem : t ∈ {t | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t} := ⟨ht, by omega, hst⟩
      rw [hset] at hmem
      exact hmem.elim (fun h => Or.inl (h ▸ Finset.Subset.rfl))
        (fun h => Or.inr (h ▸ Finset.Subset.rfl))
  obtain ⟨U, hU, hpU, hKU⟩ :=
    K.dXP hK hs ha.1 hb.1 k9 hp
  obtain ⟨F, avB, bph, hFu, hFv⟩ := aay5 A hu hv b7h hpzero
  obtain ⟨w, hws, hwa⟩ := Finset.exists_eq_insert_iff.mpr ⟨ha.2.2, by have := ha.2.1; omega⟩
  obtain ⟨z, hzs, hzb⟩ := Finset.exists_eq_insert_iff.mpr ⟨hb.2.2, by have := hb.2.1; omega⟩
  have mJ (r : ℝ) : F ((0, 0), r) ∈ affineSpan ℝ (s : Set V3) := by
    rw [hsuv, Finset.coe_pair]
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(r - A u) / (A v - A u), ?_⟩
    apply F.symm.injective
    have w8 : F.symm (AffineMap.lineMap u v ((r - A u) / (A v - A u))) =
        AffineMap.lineMap (F.symm u) (F.symm v) ((r - A u) / (A v - A u)) :=
      F.symm.toAffineEquiv.apply_lineMap u v ((r - A u) / (A v - A u))
    rw [w8, hFu, hFv, F.symm_apply_apply]
    have o8 : A v - A u ≠ 0 := (sub_pos.mpr (hu.trans hv)).ne'
    ext <;> simp only [AffineMap.lineMap_apply_module, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero, add_zero]
    field_simp [o8]
    ring
  have hnonzero {t : Finset V3} (ht : t ∈ K.faces) {r : V3}
      (hrs : r ∉ s) (hrt : insert r s = t) : (F.symm r).1 ≠ 0 := by
    intro hr
    have mHH : r ∈ affineSpan ℝ (s : Set V3) := by
      have he : F ((0, 0), (F.symm r).2) = r := by
        change F ((0 : V2), (F.symm r).2) = r
        rw [← hr]
        exact F.apply_symm_apply r
      exact he ▸ mJ (F.symm r).2
    have hrt' : r ∈ t := hrt ▸ Finset.mem_insert_self r s
    have hst : s ⊆ t := hrt ▸ Finset.subset_insert r s
    have himage : Subtype.val '' {x : t | (x : V3) ∈ s} = (s : Set V3) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hst hx⟩, hx, rfl⟩
    exact hrs ((K.indep ht).mem_affineSpan_iff ⟨r, hrt'⟩
      {x : t | (x : V3) ∈ s} |>.mp (himage.symm ▸ mHH))
  have hw := hnonzero ha.1 hws hwa
  have hz := hnonzero hb.1 hzs hzb
  have ftm (S : Set V3) : F.symm '' convexHull ℝ S =
      convexHull ℝ (F.symm '' S) := F.symm.toAffineEquiv.toAffineMap.image_convexHull S
  have jU (r : V3) : F.symm '' convexHull ℝ (↑(insert r s) : Set V3) =
      convexHull ℝ ({((0, 0), A u), ((0, 0), A v), F.symm r} : Set C3) := by
    rw [ftm]
    simp only [Finset.coe_insert, hsuv, Finset.coe_singleton, image_insert_eq,
      image_singleton, hFu, hFv]
    congr 1
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  have habs : a ∩ b = s := by
    have hle : (a ∩ b).card ≤ 2 := by
      by_contra hn
      have he : a ∩ b = a := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by have := ha.2.1; omega)
      have hab' : a ⊆ b := he ▸ Finset.inter_subset_right
      exact hab (Finset.eq_of_subset_of_card_le hab' (by have := ha.2.1; have := hb.2.1; omega))
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_inter ha.2.2 hb.2.2) (by omega)).symm
  have iN6 : F.symm '' convexHull ℝ (s : Set V3) ⊆ {x : C3 | x.1 = 0} := by
    rw [ftm]
    simp only [hsuv, Finset.coe_pair, image_insert_eq, image_singleton, hFu, hFv]
    apply convexHull_min
    · rintro x (rfl | rfl) <;> rfl
    · exact (convex_singleton (0 : V2)).linear_preimage (LinearMap.fst ℝ V2 ℝ)
  have wL {t : Finset V3} {x : C3}
      (hx : x ∈ F.symm '' convexHull ℝ (t : Set V3)) : F x ∈ convexHull ℝ (t : Set V3) := by
    obtain ⟨y, hy, rfl⟩ := hx
    simpa only [F.apply_symm_apply] using hy
  have hinter (x : C3)
      (hxa : x ∈ convexHull ℝ ({(0, A u), (0, A v), F.symm w} : Set C3))
      (hxb : x ∈ convexHull ℝ ({(0, A u), (0, A v), F.symm z} : Set C3)) : x.1 = 0 := by
    have hxA : F x ∈ convexHull ℝ (a : Set V3) := hwa ▸ wL ((jU w).symm.subset hxa)
    have hxB : F x ∈ convexHull ℝ (b : Set V3) := hzb ▸ wL ((jU z).symm.subset hxb)
    have hxS : F x ∈ convexHull ℝ (s : Set V3) := by
      rw [← habs, Finset.coe_inter, ← K.convexHull_inter_convexHull ha.1 hb.1]
      exact ⟨hxA, hxB⟩
    exact iN6 ⟨F x, hxS, F.symm_apply_apply x⟩
  obtain ⟨T, aGz, hTO, hT0, aw1, iN7, eBX⟩ :=
    mHI hw hz hu hv
      (F.symm w).2 (F.symm z).2 hinter
      (F.symm.toHomeomorph.isOpenMap _ (hO.inter hU))
      ⟨p, ⟨hpO, hpU⟩, by
        change F.symm p = 0
        rw [← avB, F.symm_apply_apply]⟩
  let H := F.symm.toHomeomorph.toOpenPartialHomeomorph.trans T
  have hsource (x : V3) : x ∈ H.source ↔ F.symm x ∈ T.source := by
    change x ∈ univ ∩ F.symm ⁻¹' T.source ↔ _
    exact and_iff_right (mem_univ x)
  have bE5 {x : V3} (hx : x ∈ H.source) : x ∈ O ∩ U := by
    obtain ⟨y, hy, he⟩ := hTO ((hsource x).mp hx)
    exact F.symm.injective he ▸ hy
  refine ⟨H, (hsource p).mpr (by rw [← avB, F.symm_apply_apply]; exact aGz),
    fun _ hx => (bE5 hx).1, ?_, ?_, ?_, ?_, ?_⟩
  · change T (F.symm p) = 0
    rw [← avB, F.symm_apply_apply, hT0]
  · exact aw1.1.comp
      (adV F.symm.toContinuousAffineMap isOpen_univ)
  · exact ((adV F.toContinuousAffineMap isOpen_univ).comp
      aw1.2).mono H.open_target (fun _ hx => ⟨hx.1, mem_univ _⟩)
  · intro x hx
    change x ∈ K.space ↔ (T (F.symm x)).1.1 = 0
    rw [hKU x (bE5 hx).2, ← eBX _ ((hsource x).mp hx)]
    have hmem (t : Finset V3) :
        F.symm x ∈ F.symm '' convexHull ℝ (t : Set V3) ↔
          x ∈ convexHull ℝ (t : Set V3) := F.symm.injective.mem_set_image
    change x ∈ convexHull ℝ (a : Set V3) ∪ convexHull ℝ (b : Set V3) ↔
      F.symm x ∈ convexHull ℝ ({((0, 0), A u), ((0, 0), A v), F.symm w} : Set C3) ∪
        convexHull ℝ ({((0, 0), A u), ((0, 0), A v), F.symm z} : Set C3)
    rw [← jU w, ← jU z, hwa, hzb]
    exact (or_congr (hmem a) (hmem b)).symm
  · intro x hx
    change A x = (T (F.symm x)).2
    rw [iN7 _ ((hsource x).mp hx)]
    simpa only [F.apply_symm_apply] using bph (F.symm x)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem aaL2
    (G : SimplicialComplex ℝ E) (hdim : ∀ s ∈ G.faces, s.card ≤ 2)
    (t : Finset E) (ht : t.Nonempty)
    (hind : AffineIndependent ℝ ((↑) : t → E))
    (hsub : G.space ⊆ convexHull ℝ (t : Set E))
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E))).Finite)
    {x : E} (hxG : x ∈ G.space)
    (hxf : x ∈ intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) : x ∈ G.vertices := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxG
  have hpos := Finset.card_pos.mpr (G.nonempty_of_mem_faces hs)
  have hle := hdim s hs
  by_cases hs1 : s.card = 1
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs1
    have hxv : x = v := by simpa only [Finset.coe_singleton, convexHull_singleton,
      mem_singleton_iff] using hxs
    exact hxv.symm ▸ hs
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
    have huG : u ∈ G.vertices := G.ala hs (by simp)
    have hvG : v ∈ G.vertices := G.ala hs (by simp)
    by_cases hxu : x = u
    · exact hxu.symm ▸ huG
    by_cases hxv : x = v
    · exact hxv.symm ▸ hvG
    have aPP : x ∈ openSegment ℝ u v := mem_openSegment_of_ne_left_right (Ne.symm hxu) (Ne.symm hxv)
      (by simpa only [Finset.coe_pair, convexHull_pair] using hxs)
    obtain ⟨i, hi, hxi⟩ := (hind.bYE ht x).mp hxf
    have hext := hind.kfk (Finset.erase_subset i t)
    have huC := hsub (G.vertices_subset_space huG)
    have hvC := hsub (G.vertices_subset_space hvG)
    have hui := hext.left_mem_of_mem_openSegment huC hvC hxi aPP
    have hvi := hext.right_mem_of_mem_openSegment huC hvC hxi aPP
    have aaL3 : segment ℝ u v ⊆ G.space := by
      simpa only [Finset.coe_pair, convexHull_pair] using G.convexHull_subset_space hs
    have aaL4 : segment ℝ u v ⊆ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) :=
      ((convex_convexHull ℝ _).segment_subset hui hvi).trans
        (hind.bGV (Finset.erase_ssubset hi))
    have aaL5 : (segment ℝ u v).Finite :=
      hfinite.subset (fun y hy => ⟨aaL3 hy, aaL4 hy⟩)
    have af9 := (convex_segment u v).isPreconnected.isDiscrete_iff_subsingleton.mp
      aaL5.isDiscrete
    exact (huv (af9 (left_mem_segment ℝ u v) (right_mem_segment ℝ u v))).elim
theorem iNi
    (G : SimplicialComplex ℝ E) (hdim : ∀ s ∈ G.faces, s.card ≤ 2)
    (t : Finset E) (ht : t.Nonempty)
    (hind : AffineIndependent ℝ ((↑) : t → E))
    (hsub : G.space ⊆ convexHull ℝ (t : Set E))
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E))).Finite)
    (hinterior : ∀ v : G.vertices, (v : E) ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) →
      (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices, (v : E) ∉ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) →
      (G.lJ.pZ.neighborSet v).ncard = 1)
    (C : G.lJ.pZ.ConnectedComponent) :
    C.toSimpleGraph.akK (fun v => (v.val : E)) ∩
        intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) =
      Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
        (G.lJ.pZ.neighborSet v).ncard = 1} := by
  classical
  let H := G.lJ.pZ
  have hdegree (v : G.vertices) : (H.neighborSet v).ncard = 1 ∨ (H.neighborSet v).ncard = 2 := by
    by_cases hv : (v : E) ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E))
    · exact Or.inr (hinterior v hv)
    · exact Or.inl (ayC v hv)
  have hne (v : G.vertices) : (H.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rcases hdegree v with h | h <;> omega)
  have o7 : H.akK ((↑) : G.vertices → E) = G.space :=
    G.fsP hdim hne
  have hcomp : C.toSimpleGraph.akK (fun v => (v.val : E)) ⊆ G.space := by
    rintro x ⟨v, w, hvw, hx⟩
    exact o7.subset ⟨v.val, w.val, hvw, hx⟩
  have afW (v : G.vertices) :
      (v : E) ∈ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ↔
        (H.neighborSet v).ncard = 1 := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior]
    constructor
    · intro hv
      exact ayC v hv.2
    · intro hv
      refine ⟨subset_intrinsicClosure (hsub (G.vertices_subset_space v.property)), ?_⟩
      intro hi
      have htwo := hinterior v hi
      change (H.neighborSet v).ncard = 2 at htwo
      omega
  ext x
  constructor
  · rintro ⟨hxC, hxf⟩
    have hxv := G.aaL2 hdim t ht hind hsub hfinite
      (hcomp hxC) hxf
    obtain ⟨v, w, hvw, hx⟩ := hxC
    have hs : ({(v.val : E), (w.val : E)} : Finset E) ∈ G.faces := by
      have h := hvw.2
      change ({v.val, w.val} : Finset G.vertices).map (Function.Embedding.subtype _) ∈ G.faces at h
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype] using h
    have hxm : x ∈ ({(v.val : E), (w.val : E)} : Finset E) :=
      (G.vertex_mem_convexHull_iff hxv hs).mp
        (by simpa only [Finset.coe_pair, convexHull_pair] using hx)
    have hxC' : (⟨x, hxv⟩ : G.vertices) ∈ C.supp := by
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hxm :
        x = (v.val : E) ∨ x = (w.val : E)) with hxv' | hxw'
      · have he : (⟨x, hxv⟩ : G.vertices) = v.val := Subtype.ext hxv'
        exact he.symm ▸ v.property
      · have he : (⟨x, hxv⟩ : G.vertices) = w.val := Subtype.ext hxw'
        exact he.symm ▸ w.property
    exact ⟨⟨x, hxv⟩, ⟨hxC', (afW ⟨x, hxv⟩).mp hxf⟩, rfl⟩
  · rintro ⟨v, ⟨hvC, dnz⟩, rfl⟩
    obtain ⟨w, hvw⟩ := hne v
    have hwC := C.mem_supp_of_adj_mem_supp hvC hvw
    exact ⟨⟨⟨v, hvC⟩, ⟨w, hwC⟩, hvw, left_mem_segment ℝ _ _⟩,
      (afW v).mpr dnz⟩
theorem kcZ
    (G : SimplicialComplex ℝ E) (hG : G.faces.Finite)
    (hdim : ∀ s ∈ G.faces, s.card ≤ 2)
    (t : Finset E) (ht : t.Nonempty)
    (hind : AffineIndependent ℝ ((↑) : t → E))
    (hsub : G.space ⊆ convexHull ℝ (t : Set E))
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E))).Finite)
    (hinterior : ∀ v : G.vertices, (v : E) ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) →
      (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices, (v : E) ∉ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) →
      (G.lJ.pZ.neighborSet v).ncard = 1) :
    G.space = ⋃ C : G.lJ.pZ.ConnectedComponent,
      C.toSimpleGraph.akK (fun v => (v.val : E)) ∧
    Pairwise (fun C D : G.lJ.pZ.ConnectedComponent =>
      Disjoint (C.toSimpleGraph.akK (fun v => (v.val : E)))
        (D.toSimpleGraph.akK (fun v => (v.val : E)))) ∧
    ∀ C : G.lJ.pZ.ConnectedComponent,
      (∃ (n : ℕ) (e : Fin (n + 2) ≃ C),
        C.toSimpleGraph.akK (fun v => (v.val : E)) =
          Polygon.auJ (fun i => ((e i).val : E)) ∧
        c8 ℝ (C.toSimpleGraph.akK (fun v => (v.val : E)))
          (C.toSimpleGraph.akK (fun v => (v.val : E)) ∩
            intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) ∧
        C.toSimpleGraph.akK (fun v => (v.val : E)) ∩
            intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) =
          {((e 0).val : E), ((e (Fin.last (n + 1))).val : E)} ∧
        ∀ v w : C, C.toSimpleGraph.Adj v w ↔ ∃ i : Fin (n + 1),
          (e i.castSucc = v ∧ e i.succ = w) ∨
          (e i.castSucc = w ∧ e i.succ = v)) ∨
      (∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧ P.vH ∧
        P.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : E)) ∧
        P.boundary ℝ ⊆ intrinsicInterior ℝ (convexHull ℝ (t : Set E))) := by
  classical
  let : Finite G.vertices := (G.asy hG).to_subtype
  let H := G.lJ.pZ
  have hdegree (v : G.vertices) : (H.neighborSet v).ncard = 1 ∨ (H.neighborSet v).ncard = 2 := by
    by_cases hv : (v : E) ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E))
    · exact Or.inr (hinterior v hv)
    · exact Or.inl (ayC v hv)
  have hne (v : G.vertices) : (H.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rcases hdegree v with h | h <;> omega)
  have o7 : H.akK ((↑) : G.vertices → E) = G.space :=
    G.fsP hdim hne
  have hcomp (C : H.ConnectedComponent) :
      C.toSimpleGraph.akK (fun v => (v.val : E)) ⊆ G.space := by
    rintro x ⟨v, w, hvw, hx⟩
    exact o7.subset ⟨v.val, w.val, hvw, hx⟩
  have fq (C : H.ConnectedComponent) :
      C.toSimpleGraph.akK (fun v => (v.val : E)) ∩
          intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) =
        Subtype.val '' {v : G.vertices | v ∈ C.supp ∧ (H.neighborSet v).ncard = 1} :=
    G.iNi hdim t ht hind hsub hfinite
      hinterior ayC C
  refine ⟨?_, ?_, ?_⟩
  · rw [← o7]
    exact H.f7o _
  · exact H.e04 ((↑) : G.vertices → E)
      Subtype.val_injective (fun {_ _ _ _} hvw hab => G.ftf hvw hab)
  · intro C
    by_cases aSm : ∃ v : C, (H.neighborSet v.val).ncard = 1
    · left
      obtain ⟨n, e, he, hball, rP, ae0⟩ := G.qQh hG
        (fun v => by
          change (H.neighborSet v).ncard ≤ 2
          rcases hdegree v with h | h <;> omega) C aSm
      have lW := (fq C).trans rP
      exact ⟨n, e, he, lW.symm ▸ hball, lW, ae0⟩
    · right
      have htwo (v : C) : (C.toSimpleGraph.neighborSet v).ncard = 2 := by
        rw [C.co0 H]
        exact (hdegree v.val).resolve_left (fun hv => aSm ⟨v, hv⟩)
      obtain ⟨n, P, hPi, hP, hPs⟩ := C.toSimpleGraph.f7p
        (fun v => (v.val : E)) C.connected_toSimpleGraph htwo
        (Subtype.val_injective.comp Subtype.val_injective)
        (fun {_ _ _ _} hvw hab => G.ftf hvw hab)
      refine ⟨n, P, hPi, hP, hPs, ?_⟩
      intro x hx
      have hxC : x ∈ C.toSimpleGraph.akK (fun v => (v.val : E)) := hPs.subset hx
      by_contra hxnot
      have hxf : x ∈ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) := by
        rw [← intrinsicClosure_sdiff_intrinsicInterior]
        exact ⟨subset_intrinsicClosure (hsub (hcomp C hxC)), hxnot⟩
      obtain ⟨v, ⟨hvC, dnz⟩, _⟩ := (fq C).subset ⟨hxC, hxf⟩
      exact aSm ⟨⟨v, hvC⟩, dnz⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
def aS0 {X κ : Type*} (S : κ → Set X) (i : κ) (new : Bool → Set X) :
    ({j : κ // j ≠ i} ⊕ Bool) → Set X :=
  Sum.elim (fun j => S j.val) new
theorem mK3 {X κ : Type*}
    (S : κ → Set X) (i : κ) (new : Bool → Set X) :
    (⋃ j, aS0 S i new j) =
      (⋃ j : {j : κ // j ≠ i}, S j.val) ∪ (new true ∪ new false) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    cases j with
    | inl j => exact Or.inl (mem_iUnion.mpr ⟨j, hj⟩)
    | inr b =>
      cases b
      · exact Or.inr (Or.inr hj)
      · exact Or.inr (Or.inl hj)
  · rintro (hx | hx | hx)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨Sum.inl j, hj⟩
    · exact mem_iUnion.mpr ⟨Sum.inr true, hx⟩
    · exact mem_iUnion.mpr ⟨Sum.inr false, hx⟩
theorem aasi
    {X ι κ : Type*} [Qd X]
    {e : ι → Qa X V3}
    (S : κ → Set X) (i : κ) (new : Bool → Set X)
    (sS : ∀ j, oG e (S j))
    (edS : ∀ b, oG e (new b)) :
    Nonempty (∀ j, oG e (aS0 S i new j)) := by
  refine ⟨?_⟩
  intro j
  cases j with
  | inl j => exact sS j.val
  | inr b => exact edS b
theorem aasj {X κ : Type*}
    (S : κ → Set X) (i : κ) (new : Bool → Set X)
    (hS : Pairwise fun j k => Disjoint (S j) (S k))
    (hnew : Disjoint (new true) (new false))
    (abZ : ∀ b j, j ≠ i → Disjoint (new b) (S j)) :
    Pairwise fun j k => Disjoint (aS0 S i new j)
      (aS0 S i new k) := by
  intro j k hjk
  cases j with
  | inl j =>
    cases k with
    | inl k => exact hS (fun h => hjk (congrArg Sum.inl (Subtype.ext h)))
    | inr b => exact (abZ b j.val j.property).symm
  | inr b =>
    cases k with
    | inl j => exact abZ b j.val j.property
    | inr c =>
      cases b <;> cases c
      · exact (hjk rfl).elim
      · exact hnew.symm
      · exact hnew
      · exact (hjk rfl).elim
theorem aasl {X κ : Type*}
    (S : κ → Set X) (i : κ) (new : Bool → Set X) {Z : Set X}
    (hS : Disjoint (⋃ j, S j) Z) (hnew : ∀ b, Disjoint (new b) Z) :
    Disjoint (⋃ j, aS0 S i new j) Z := by
  apply disjoint_left.mpr
  intro x hx hxZ
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  cases j with
  | inl j => exact disjoint_left.mp hS (mem_iUnion.mpr ⟨j.val, hj⟩) hxZ
  | inr b => exact disjoint_left.mp (hnew b) hj hxZ
theorem mEV {X κ : Type*}
    (S : κ → Set X) (i : κ) (new : Bool → Set X) {C : Set X}
    (hnew : (new true ∪ new false) \ C = S i \ C) :
    (⋃ j, aS0 S i new j) \ C = (⋃ j, S j) \ C := by
  rw [mK3, union_sdiff_distrib, hnew]
  apply Subset.antisymm
  · rintro x (⟨hx, hxC⟩ | ⟨hx, hxC⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨j.val, hj⟩, hxC⟩
    · exact ⟨mem_iUnion.mpr ⟨i, hx⟩, hxC⟩
  · rintro x ⟨hx, hxC⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases hji : j = i
    · exact Or.inr ⟨hji ▸ hj, hxC⟩
    · exact Or.inl ⟨mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩, hxC⟩
theorem aasw {X κ : Type*}
    (S : κ → Set X) (i : κ) (new : Bool → Set X) {t : Set X}
    (hnew : (new true ∪ new false) ∩ t = S i ∩ t) :
    (⋃ j, aS0 S i new j) ∩ t = (⋃ j, S j) ∩ t := by
  have dUJ : (new true ∪ new false) \ tᶜ = S i \ tᶜ := by
    simpa only [sdiff_compl] using hnew
  simpa only [sdiff_compl] using mEV S i new dUJ
theorem qOo {X κ : Type*}
    (S : κ → Set X) (i : κ) (new : Bool → Set X) {t L O : Set X}
    (hLO : L ⊆ O) (abZ : ∀ j, j ≠ i → Disjoint O (S j))
    (hnew : (new true ∪ new false) ∩ t = (S i ∩ t) \ L) :
    (⋃ j, aS0 S i new j) ∩ t = ((⋃ j, S j) ∩ t) \ L := by
  rw [mK3]
  apply Subset.antisymm
  · rintro x ⟨hx, hxt⟩
    rcases hx with hx | hx
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact ⟨⟨mem_iUnion.mpr ⟨j.val, hj⟩, hxt⟩,
        fun hxL => disjoint_left.mp (abZ j.val j.property) (hLO hxL) hj⟩
    · have hh := hnew.subset ⟨hx, hxt⟩
      exact ⟨⟨mem_iUnion.mpr ⟨i, hh.1.1⟩, hh.1.2⟩, hh.2⟩
  · rintro x ⟨⟨hx, hxt⟩, hxL⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases hji : j = i
    · subst j
      exact ⟨Or.inr (hnew.symm.subset ⟨⟨hj, hxt⟩, hxL⟩).1, hxt⟩
    · exact ⟨Or.inl (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩), hxt⟩
theorem aasm
    {X κ : Type*} [TopologicalSpace X]
    (S : κ → Set X) (i : κ) (new : Bool → Set X)
    (Q : OpenPartialHomeomorph X V3) (G : SimplicialComplex ℝ V3)
    (C : G.lJ.pZ.ConnectedComponent)
    (hG : G.faces.Finite) {T : Set V3} {t O : Set X}
    (hGT : G.space ⊆ T ∩ Q.target)
    (aar : Q.symm '' G.space = (⋃ j, S j) ∩ t)
    (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hinterior : ∀ v : G.vertices, (v : V3) ∈ intrinsicInterior ℝ T →
      (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices, (v : V3) ∉ intrinsicInterior ℝ T →
      (G.lJ.pZ.neighborSet v).ncard = 1)
    (hfinite : (G.space ∩ intrinsicFrontier ℝ T).Finite)
    (hCO : Q.symm '' C.toSimpleGraph.akK (fun v => (v.val : V3)) ⊆ O)
    (abZ : ∀ j, j ≠ i → Disjoint O (S j))
    (hnew : (new true ∪ new false) ∩ t = (S i ∩ t) \
      (Q.symm '' C.toSimpleGraph.akK (fun v => (v.val : V3)))) :
    let G' := G.buj C
    let S' := aS0 S i new
    G'.faces.Finite ∧ G'.space ⊆ T ∩ Q.target ∧
      (∀ a ∈ G'.faces, a.card ≤ 2) ∧
      Q.symm '' G'.space = (⋃ j, S' j) ∩ t ∧
      (∀ v : G'.vertices, (v : V3) ∈ intrinsicInterior ℝ T →
        (G'.lJ.pZ.neighborSet v).ncard = 2) ∧
      (∀ v : G'.vertices, (v : V3) ∉ intrinsicInterior ℝ T →
        (G'.lJ.pZ.neighborSet v).ncard = 1) ∧
      (G'.space ∩ intrinsicFrontier ℝ T).Finite ∧
      (∀ v : G'.vertices, (G'.lJ.pZ.neighborSet v).Nonempty) ∧
      G'.faces.ncard < G.faces.ncard := by
  have hne (v : G.vertices) : (G.lJ.pZ.neighborSet v).Nonempty := by
    by_cases hv : (v : V3) ∈ intrinsicInterior ℝ T
    · exact nonempty_of_ncard_ne_zero (by rw [hinterior v hv]; decide)
    · exact nonempty_of_ncard_ne_zero (by rw [ayC v hv]; decide)
  have hcomp : C.toSimpleGraph.akK (fun v => (v.val : V3)) ⊆ G.space := by
    rintro x ⟨v, w, hvw, hx⟩
    exact (G.fsP hdim hne).subset
      ⟨v.val, w.val, hvw, hx⟩
  have hsub : (G.buj C).space ⊆ G.space := by
    rw [G.qUT C hdim hne]
    exact sdiff_subset
  have acg := qOo S i new hCO abZ hnew
  have himage : Q.symm '' (G.buj C).space =
      (⋃ j, aS0 S i new j) ∩ t := by
    rw [G.qUT C hdim hne,
      (Q.symm.injOn.mono (hGT.trans inter_subset_right)).image_sdiff_subset hcomp,
      aar, acg]
  refine ⟨G.qUN C hG, hsub.trans hGT,
    G.aaMb C hdim, himage, ?_, ?_,
    hfinite.subset (inter_subset_inter_left _ hsub),
    G.aaMa C hne,
    G.qUU C hG⟩
  · intro v hv
    rw [G.qUS C v]
    exact hinterior ⟨v.val, G.f6h C v.property⟩ hv
  · intro v hv
    rw [G.qUS C v]
    exact ayC ⟨v.val, G.f6h C v.property⟩ hv
end PoincareMT.aY
end
section
open Set
namespace SimpleGraph
theorem aaL7
    {V E : Type*} [Finite V] [Qb E] [Qc ℝ E]
    (G : SimpleGraph V) (p : V → E) : Qe (G.akK p) := by
  have heq : G.akK p = ⋃ v, ⋃ w, ⋃ (_ : G.Adj v w), segment ℝ (p v) (p w) := by
    ext x
    simp only [akK, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [heq]
  apply isCompact_iUnion
  intro v
  apply isCompact_iUnion
  intro w
  apply isCompact_iUnion
  intro _
  simpa only [convexHull_pair] using (Set.toFinite ({p v, p w} : Set E)).isCompact_convexHull ℝ
end SimpleGraph
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E] [Qg E]
theorem qOb
    (G : SimplicialComplex ℝ E) (hG : G.faces.Finite)
    (hdim : ∀ s ∈ G.faces, s.card ≤ 2)
    (hne : ∀ v : G.vertices, (G.lJ.pZ.neighborSet v).Nonempty)
    (C : G.lJ.pZ.ConnectedComponent) :
    ∃ U : Set E, IsOpen U ∧
      C.toSimpleGraph.akK (fun v => (v.val : E)) ⊆ U ∧
      G.space ∩ U = C.toSimpleGraph.akK (fun v => (v.val : E)) := by
  classical
  let : Finite G.vertices := (G.asy hG).to_subtype
  let H := G.lJ.pZ
  let carrier (D : H.ConnectedComponent) : Set E :=
    D.toSimpleGraph.akK (fun v => (v.val : E))
  have hclosed (D : H.ConnectedComponent) : IsClosed (carrier D) :=
    (D.toSimpleGraph.aaL7 (fun v => (v.val : E))).isClosed
  have hdis : Pairwise (fun D F => Disjoint (carrier D) (carrier F)) :=
    H.e04 ((↑) : G.vertices → E)
      Subtype.val_injective (fun {_ _ _ _} h h' => G.ftf h h')
  have oL : G.space = ⋃ D, carrier D :=
    (G.fsP hdim hne).symm.trans
      (H.f7o ((↑) : G.vertices → E))
  let other : Set E := ⋃ D : H.ConnectedComponent, ⋃ (_ : D ≠ C), carrier D
  have abZ : IsClosed other := by
    apply isClosed_iUnion_of_finite
    intro D
    apply isClosed_iUnion_of_finite
    intro _
    exact hclosed D
  have hCU : carrier C ⊆ otherᶜ := by
    intro x hx bcD
    obtain ⟨D, hDC, hxD⟩ := mem_iUnion₂.mp bcD
    exact disjoint_left.mp (hdis hDC) hxD hx
  refine ⟨otherᶜ, abZ.isOpen_compl, hCU, ?_⟩
  apply Subset.antisymm
  · rintro x ⟨hxG, hxU⟩
    obtain ⟨D, hxD⟩ := mem_iUnion.mp (oL.subset hxG)
    by_cases hDC : D = C
    · exact hDC ▸ hxD
    · exact (hxU (mem_iUnion₂.mpr ⟨D, hDC, hxD⟩)).elim
  · intro x hx
    exact ⟨oL.symm.subset (mem_iUnion.mpr ⟨C, hx⟩), hCU hx⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
private theorem mCN
    {V X : Type*} [Qb V] [Qc ℝ V]
    [Qb X] [Qc ℝ X]
    {s b : Set X} (hs : c8 V s b) :
    fF (id : X → X) s := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hs
  exact ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ X)⟩
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.aakO
    {s q : Set E} (hs : c8 (ℝ × ℝ) s q)
    (e : s ≃ₜ s) (he : e.f8)
    (hfix : ∀ x : s, (x : E) ∈ q → e x = x) :
    ∃ H : (s ×ˢ Icc (0 : ℝ) 1 : Set (E × ℝ)) ≃ₜ (s ×ˢ Icc (0 : ℝ) 1),
      H.f8 ∧
      (∀ x : s, (H ⟨((x : E), 0), x.property, le_rfl, zero_le_one⟩ : E × ℝ) =
        ((e x : E), 0)) ∧
      (∀ x : (s ×ˢ Icc (0 : ℝ) 1 : Set (E × ℝ)),
        (x : E × ℝ).1 ∈ q ∨ (x : E × ℝ).2 = 1 → H x = x) ∧
      ∀ x : (s ×ˢ Icc (0 : ℝ) 1 : Set (E × ℝ)),
        (H x : E × ℝ).2 = 0 ↔ (x : E × ℝ).2 = 0 := by
  let B : Set (E × ℝ) := s ×ˢ {(0 : ℝ)}
  let T : Set (E × ℝ) := (q ×ˢ Icc (0 : ℝ) 1) ∪ (s ×ˢ {(1 : ℝ)})
  have hsId := mCN hs
  obtain ⟨K, hK, hKs, _⟩ := hsId
  let j : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have hj : fF j s :=
    ⟨K, hK, hKs, K.wY j⟩
  have hji : InjOn j s := fun _ _ _ _ h => congrArg Prod.fst h
  have brG : j '' s = B := (Set.prod_singleton (s := s) (b := (0 : ℝ))).symm
  have dsY := hj.akI hji
  rw [brG] at dsY
  obtain ⟨J, hJ, aPL⟩ := dsY
  have cU0 (x : B) : J.symm x = ⟨(x : E × ℝ).1, x.property.1⟩ := by
    apply J.injective
    rw [J.apply_symm_apply]
    apply Subtype.ext
    rw [aPL]
    exact Prod.ext rfl x.property.2
  let eb : B ≃ₜ B := J.symm.trans (e.trans J)
  have heb : eb.f8 := hJ.symm.trans (he.trans hJ)
  have mCO (x : B) : (eb x : E × ℝ) =
      ((e ⟨(x : E × ℝ).1, x.property.1⟩ : E), 0) := by
    change (J (e (J.symm x)) : E × ℝ) = _
    rw [cU0, aPL]
    rfl
  obtain ⟨n, P, _, hP, hPq⟩ := hs.bIv
  have hqId : fF (id : E → E) q := by
    refine ⟨P.aSn hP, P.bew hP,
      (P.a69 hP).trans hPq, ?_⟩
    exact (P.aSn hP).wY (ContinuousAffineMap.id ℝ E)
  have hI := aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  have aakR : fF (id : E × ℝ → E × ℝ)
      (q ×ˢ Icc (0 : ℝ) 1) :=
    (hqId.prodMap (mCN hI)).congr (fun _ _ => rfl)
  have hTId : (Homeomorph.refl T).f8 :=
    ⟨id, bJZ aakR
      (mCN (hs.prod_singleton (1 : ℝ))), fun _ => rfl⟩
  have hBT (x : B) : (x : E × ℝ) ∈ T ↔ (x : E × ℝ).1 ∈ q := by
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact False.elim (zero_ne_one (x.property.2.symm.trans hx.2))
    · intro hx
      refine Or.inl ⟨hx, ?_⟩
      rw [show (x : E × ℝ).2 = 0 from x.property.2]
      exact ⟨le_rfl, zero_le_one⟩
  have aakT (x : s) : (x : E) ∈ q ↔ (e x : E) ∈ q := by
    constructor
    · intro hx
      rw [hfix x hx]
      exact hx
    · intro hx
      have hh : e (e x) = e x := hfix (e x) hx
      have iLX : e x = x := e.injective hh
      rwa [iLX] at hx
  have adq (x : B) : (x : E × ℝ) ∈ T ↔ (eb x : E × ℝ) ∈ T := by
    rw [hBT x, hBT (eb x), mCO]
    exact aakT ⟨(x : E × ℝ).1, x.property.1⟩
  have hagree (x : E × ℝ) (hxB : x ∈ B) (hxT : x ∈ T) :
      (eb ⟨x, hxB⟩ : E × ℝ) = (Homeomorph.refl T) ⟨x, hxT⟩ := by
    rw [mCO, hfix _ ((hBT ⟨x, hxB⟩).mp hxT)]
    exact Prod.ext rfl hxB.2.symm
  obtain ⟨G, hG, hGB, hGT⟩ := Homeomorph.a8h
    eb (Homeomorph.refl T) heb hTId adq hagree
  have fq : (q ×ˢ Icc (0 : ℝ) 1) ∪ (s ×ˢ ({0, 1} : Set ℝ)) = B ∪ T := by
    ext x
    simp only [B, T, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  have hball : c8 ((ℝ × ℝ) × ℝ) (s ×ˢ Icc (0 : ℝ) 1) (B ∪ T) := by
    rw [← fq]
    exact hs.prod hI
  obtain ⟨H, hH, aas, _⟩ := hball.exists_extension hball G hG
  have hHB (x : B) : H ⟨x, hball.1 (Or.inl x.property)⟩ =
      ⟨eb x, hball.1 (Or.inl (eb x).property)⟩ := by
    apply Subtype.ext
    exact (congrArg Subtype.val (aas ⟨x, Or.inl x.property⟩)).trans (hGB x)
  have hHT (x : T) : H ⟨x, hball.1 (Or.inr x.property)⟩ =
      ⟨x, hball.1 (Or.inr x.property)⟩ := by
    apply Subtype.ext
    exact (congrArg Subtype.val (aas ⟨x, Or.inr x.property⟩)).trans (hGT x)
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · intro x
    exact (congrArg Subtype.val (hHB ⟨((x : E), 0), x.property, rfl⟩)).trans
      (mCO ⟨((x : E), 0), x.property, rfl⟩)
  · intro x hx
    apply hHT ⟨x, ?_⟩
    exact hx.elim (fun h => Or.inl ⟨h, x.property.2⟩)
      (fun h => Or.inr ⟨x.property.1, h⟩)
  · intro x
    have hm := H.aH0 eb
      (fun _ hx => hball.1 (Or.inl hx)) (fun _ hx => hball.1 (Or.inl hx)) hHB x
    simpa only [B, mem_prod, mem_singleton_iff, x.property.1,
      (H x).property.1, true_and] using hm.symm
end Set
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem f8.aakW
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (hne : (K.link 0).space.Nonempty)
    {C : Set E}
    {e : (K.link 0).space ≃ₜ ((K.jZ 0).space ∩ frontier C : Set E)}
    (he : e.f8) (hC : Qe C) (hcv : Convex ℝ C)
    (hC0 : (0 : E) ∈ interior C) (hdisj : Disjoint C (K.link 0).space) :
    ∃ (g : E → E)
      (H : (K.jZ 0).space ≃ₜ ((K.jZ 0).space ∩ C : Set E)),
      H.f8 ∧ (∀ x, (H x : E) = g x) ∧ g 0 = 0 ∧
      (∀ x : (K.link 0).space, g x = e x) ∧
      ∀ (x : (K.link 0).space) (r : ℝ), r ∈ Icc 0 1 →
        g (r • (x : E)) = r • (e x : E) := by
  classical
  obtain ⟨f, ⟨J, hJ, hJs, hf⟩, hef⟩ := he
  obtain ⟨R, hR, hRJ, hRK⟩ := J.iLY
    (K.link 0) hJ (SimplicialComplex.bGT hK 0) hJs.subset
  have hRs : R.space = (K.link 0).space := hRJ.aaN.trans hJs
  have hfR := hRJ.a50 hf
  have hinj : InjOn f R.space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hRs ▸ hx⟩ = e ⟨y, hRs ▸ hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  let L := hfR.afc hinj
  have hLs : L.space = (K.jZ 0).space ∩ frontier C := by
    rw [hfR.akX, hRs]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have qLg : L.space ⊆ frontier C := hLs.subset.trans inter_subset_right
  have adi : ((K.jZ 0).space ∩ frontier C).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).property⟩
  have cLs := R.kbH (K.link 0)
    (fun _ hs => SimplicialComplex.cLt hs) hRK
  have bGQ : InjOn (NormedSpace.normalize : E → E) R.space :=
    hRs.symm ▸ K.ciF
  have a51 := L.cLu hcv hC0 qLg
  have bGU : InjOn (NormedSpace.normalize : E → E) L.space :=
    (hcv.bNb hC0).mono qLg
  have efU : (R.aNl cLs bGQ).space = (K.jZ 0).space := by
    rw [R.coL cLs bGQ (hRs.symm ▸ hne), hRs,
      ← SimplicialComplex.fsy K hzero]
    exact ((K.link 0).coL
      (fun _ hs => SimplicialComplex.cLt hs)
      K.ciF hne).symm
  have cU1 : (L.aNl a51 bGU).space = (K.jZ 0).space ∩ C := by
    rw [L.coL a51 bGU (hLs.symm ▸ adi), hLs]
    exact K.gQA hC hcv hC0 hdisj adi
  obtain ⟨g, H, hg, hg0, hbase, hH⟩ :=
    hfR.fsz hinj hR cLs bGQ a51 bGU
  have apQ : H.f8 :=
    ⟨g, hg.afb
      (SimplicialComplex.cU2 hR cLs bGQ), hH⟩
  let G := (Homeomorph.setCongr efU.symm).trans
    (H.trans (Homeomorph.setCongr cU1))
  refine ⟨g, G, apQ.setCongr efU cU1, ?_, hg0, ?_, ?_⟩
  · intro x
    exact hH ⟨x, efU.symm.subset x.property⟩
  · intro x
    exact (hbase (hRs.symm.subset x.property)).trans (hef x).symm
  · intro x r hr
    rw [hg.iLZ hg0 hbase (hRs.symm.subset x.property) hr, ← hef x]
end Homeomorph
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.aaNk
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Ql L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (hpos : 0 < Fintype.card ι) (hk : 1 < Fintype.card κ) :
    IsConnected ((QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) ''
      Metric.ball (0 : κ → ℝ) (3/2))ᶜ := by
  classical
  let q : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup := QuotientAddGroup.mk
  let A := (q '' Metric.ball (0 : κ → ℝ) (3/2))ᶜ
  let B := q '' closedBall (0 : κ → ℝ) (3/2)
  have hq : Qf q := QuotientAddGroup.continuous_mk
  have hqo : IsOpenMap q :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap.isLocalHomeomorph.isOpenMap
  have hA : IsClosed A := (hqo _ isOpen_ball).isClosed_compl
  have hB : IsClosed B := ((isCompact_closedBall _ _).image hq).isClosed
  have hBc : IsConnected B := ((convex_closedBall (0 : κ → ℝ) (3/2)).isConnected
    ⟨0, mem_closedBall_self (by norm_num)⟩).image q hq.continuousOn
  have hAB : A ∩ B = q '' sphere (0 : κ → ℝ) (3/2) := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, rfl⟩
      refine ⟨y, ?_, rfl⟩
      rw [mem_sphere]
      exact le_antisymm hy (le_of_not_gt (fun h => hx ⟨y,h,rfl⟩))
    · rintro ⟨y,hy,rfl⟩
      refine ⟨?_,⟨y,sphere_subset_closedBall hy,rfl⟩⟩
      rintro ⟨z,hz,hzy⟩
      have eaB := b.dIf hpos
        (ball_subset_closedBall hz) (sphere_subset_closedBall hy) hzy
      subst z
      have hy' : dist y 0 = 3/2 := hy
      have hz' : dist y 0 < 3/2 := hz
      linarith
  have qVJ : IsConnected (A ∩ B) := by
    rw [hAB]
    exact (isConnected_sphere (by simpa using hk) (0 : κ → ℝ)
      (by norm_num : (0 : ℝ) ≤ 3/2)).image q hq.continuousOn
  have hu : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ q '' Metric.ball (0 : κ → ℝ) (3/2)
    · exact Or.inr (image_mono ball_subset_closedBall hx)
    · exact Or.inl hx
  let : ConnectedSpace ((κ → ℝ) ⧸ L.toAddSubgroup) :=
    QuotientAddGroup.mk_surjective.connectedSpace QuotientAddGroup.continuous_mk
  obtain ⟨x,hxA,hxB⟩ := qVJ.nonempty
  have hcomp : A = connectedComponentIn A x := by
    apply Subset.antisymm _ (connectedComponentIn_subset _ _)
    intro y hy
    apply (Topology.qVD hA hB hBc qVJ hxA hy).mp
    rw [hu, isPreconnected_univ.connectedComponentIn (mem_univ x)]
    exact mem_univ y
  change IsConnected A
  rw [hcomp]
  exact ⟨⟨x,mem_connectedComponentIn hxA⟩,isPreconnected_connectedComponentIn⟩
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaOf
    {X : Type*} [Qd X] {R D : Set X} (x : R)
    (hx : x ∈ interior ((Subtype.val : R → X) ⁻¹' D))
    (hxR : (x : X) ∈ interior R) : (x : X) ∈ interior D := by
  obtain ⟨U,hU,hpre⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior ((Subtype.val : R → X) ⁻¹' D)))
  have hxU : (x : X) ∈ U := by
    change x ∈ (Subtype.val : R → X) ⁻¹' U
    rw [hpre]
    exact hx
  have hsub : U ∩ interior R ⊆ D := by
    intro y hy
    have hyy : (⟨y,interior_subset hy.2⟩ : R) ∈
        interior ((Subtype.val : R → X) ⁻¹' D) := hpre ▸ hy.1
    exact (show (⟨y,interior_subset hy.2⟩ : R) ∈ (Subtype.val : R → X) ⁻¹' D from
      interior_subset hyy)
  exact interior_mono hsub ((hU.inter isOpen_interior).interior_eq.symm ▸ ⟨hxU,hxR⟩)
theorem aiV.qVi
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Ql L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hpos : 0 < Fintype.card ι) :
    Disjoint (bD1 ι κ L 1)
      (frontier D \ (aCn ι κ L (3 / 2) \
        awr ι κ L ''
          (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2)))) := by
  obtain ⟨lift,hli,adi,f7u,dYn,_⟩ := b.qVE hpos
  rcases b.position with ⟨hzero,_⟩ | ⟨_,lP,_,_,hrel,hmark⟩
  · omega
  apply disjoint_left.mpr
  intro x egY gSN
  have hxD := lP egY
  have hxR := b.a0c hxD
  by_cases iPw : x ∈ frontier (p7 ι κ L)
  · have mLn := hmark.subset ⟨hxD,iPw⟩
    have iPv : x ∈ awr ι κ L ''
        (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2)) := by
      by_contra hn
      exact gSN.2 ⟨mLn,hn⟩
    obtain ⟨z,hz,hzx⟩ := egY
    obtain ⟨w,hw,hwx⟩ := iPv
    have hzw : z = w := (f7u ⟨x,hxD⟩ z hz hzx).symm.trans
      (dYn ⟨x,hxD⟩ w ⟨hw.1,sphere_subset_closedBall hw.2⟩ hwx)
    have jte := mem_closedBall_zero_iff.mp hz.2
    have afyJ := mem_sphere_zero_iff_norm.mp hw.2
    rw [hzw] at jte
    linarith
  · have aaOg : x ∈ interior (p7 ι κ L) := by
      rw [←self_sdiff_frontier]
      exact ⟨hxR,iPw⟩
    have iPt := hrel (show (⟨x,hxR⟩ : p7 ι κ L) ∈
      (Subtype.val : p7 ι κ L → lY ι κ L) ⁻¹'
        bD1 ι κ L 1 from egY)
    exact gSN.1.2 (aaOf ⟨x,hxR⟩ iPt aaOg)
end PoincareMT.aY
end
section
open Set Metric Geometry
open scoped unitInterval
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rect" => Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)
private def dYa : P2 →ᴬ[ℝ] V2 :=
  ContinuousAffineMap.const ℝ P2 (fun _ : Fin 2 => (-1 : ℝ)) +
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousAffineEquiv.toContinuousAffineMap
private theorem gSs {x : P2} (hx : x ∈ Rect) : dYa x ∈ Disk := by
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  intro i
  fin_cases i
  · change |(-1 : ℝ) + x.1| ≤ 1
    rw [abs_le]
    constructor <;> linarith [hx.1.1,hx.1.2]
  · change |(-1 : ℝ) + x.2| ≤ 1
    rw [abs_le]
    constructor <;> linarith [hx.2.1,hx.2.2]
private theorem aaHF {x : P2} (hx : x ∈ Rect) :
    dYa x ∈ dO.cLW false ↔ x.2 = 0 := by
  constructor
  · rintro ⟨t,ht⟩
    rw [dO.egP] at ht
    simp only [Bool.false_eq_true,if_false] at ht
    split_ifs at ht with h
    · have hh := congrFun ht 1
      change (-1 : ℝ) = -1+x.2 at hh
      linarith
    · have hh := congrFun ht 0
      change (1 : ℝ) = -1+x.1 at hh
      linarith [hx.1.2]
  · intro h
    let t : unitInterval := ⟨x.1/4,by constructor <;> linarith [hx.1.1,hx.1.2]⟩
    refine ⟨t,?_⟩
    rw [dO.egP]
    have ht : (t : ℝ) ≤ 1/2 := by dsimp [t]; linarith [hx.1.2]
    simp only [Bool.false_eq_true,if_false,if_pos ht]
    ext i
    fin_cases i
    · change -1+4*(x.1/4) = -1+x.1
      ring
    · change -1 = -1+x.2
      rw [h,add_zero]
private theorem aaHG {x : P2} (hx : x ∈ Rect) :
    dYa x ∈ dO.cLW true ↔ x.1 = 0 := by
  constructor
  · rintro ⟨t,ht⟩
    rw [dO.egP] at ht
    simp only [if_true] at ht
    split_ifs at ht with h
    · have hh := congrFun ht 0
      change (-1 : ℝ) = -1+x.1 at hh
      linarith
    · have hh := congrFun ht 1
      change (1 : ℝ) = -1+x.2 at hh
      linarith [hx.2.2]
  · intro h
    let t : unitInterval := ⟨x.2/4,by constructor <;> linarith [hx.2.1,hx.2.2]⟩
    refine ⟨t,?_⟩
    rw [dO.egP]
    have ht : (t : ℝ) ≤ 1/2 := by dsimp [t]; linarith [hx.2.2]
    simp only [if_true,if_pos ht]
    ext i
    fin_cases i
    · change -1 = -1+x.1
      rw [h,add_zero]
    · change -1+4*(x.2/4) = -1+x.2
      ring
theorem aaE2
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {d U C : Set E} {a b : E}
    (hd : c8 P2 d (U ∪ C))
    (hU : c8 ℝ U {a,b}) (hC : c8 ℝ C {a,b})
    (hab : a ≠ b) (hUC : U ∩ C = {a,b}) :
    ∃ q : P2 → E,
      fF q Rect ∧ InjOn q Rect ∧ MapsTo q Rect d ∧ q 0 = a ∧
      (∀ z ∈ Rect,q z ∈ U ↔ z.2 = 0) ∧
      ∀ z ∈ Rect,q z ∈ C ↔ z.1 = 0 := by
  obtain ⟨p,hp,hp0,hp1⟩ := hU.aDH hab
  obtain ⟨r,hr,hr0,hr1⟩ := hC.aDH hab
  change (p (0 : unitInterval) : E) = a at hp0
  obtain ⟨_,f,_,hf,hfemb,himage,_,_,hfp,hfr,_⟩ :=
    dO.mJZ hd hab hUC p r hp hr hp0 hp1 hr0 hr1
  have hfi : InjOn f Disk := fun x hx y hy hxy => congrArg Subtype.val
    (hfemb.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
  have hmarks (second : Bool) (x : V2) (hx : x ∈ Disk) :
      f x ∈ (if second then C else U) ↔ x ∈ dO.cLW second := by
    have u7 (t : unitInterval) :
        f (dO.cVv second t) = if second then (r t : E) else (p t : E) := by
      cases second
      · exact hfp t
      · exact hfr t
    constructor
    · intro hxM
      have hsurj : ∃ t : unitInterval,(if second then (r t : E) else (p t : E)) = f x := by
        cases second
        · exact ⟨p.symm ⟨f x,hxM⟩,congrArg Subtype.val (p.apply_symm_apply _)⟩
        · exact ⟨r.symm ⟨f x,hxM⟩,congrArg Subtype.val (r.apply_symm_apply _)⟩
      obtain ⟨t,ht⟩ := hsurj
      exact ⟨t,hfi (sphere_subset_closedBall (dO.mJ0 second ⟨t,rfl⟩)) hx
        ((u7 t).trans ht)⟩
    · rintro ⟨t,rfl⟩
      rw [u7]
      cases second
      · exact (p t).property
      · exact (r t).property
  have hA : fF dYa Rect := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ :=
      (aa2 (by norm_num : (0 : ℝ) < 1)).prod
        (aa2 (by norm_num : (0 : ℝ) < 1))
    exact ⟨K,hK,hKs,K.wY dYa⟩
  let q := f ∘ dYa
  have hq : fF q Rect := hf.comp hA (fun _ hx => gSs hx)
  have hqi : InjOn q Rect := by
    intro x hx y hy hxy
    have hh := hfi (gSs hx) (gSs hy) hxy
    have h0 := congrFun hh 0
    have h1 := congrFun hh 1
    change -1+x.1 = -1+y.1 at h0
    change -1+x.2 = -1+y.2 at h1
    exact Prod.ext (by linarith) (by linarith)
  refine ⟨q,hq,hqi,fun x hx => himage.subset ⟨dYa x,gSs hx,rfl⟩,?_,?_,?_⟩
  · have hh := hfp (0 : unitInterval)
    change f (dO.cVv false 0) = p (0 : unitInterval) at hh
    rw [dO.gSt,hp0] at hh
    have h0 : dYa 0 = (dO.ajf : V2) := by
      ext i
      fin_cases i <;> norm_num [dYa,dO.ajf,dO.bQS]
    change f (dYa 0) = a
    rw [h0]
    exact hh
  · intro x hx
    exact (hmarks false (dYa x) (gSs hx)).trans (aaHF hx)
  · intro x hx
    exact (hmarks true (dYa x) (gSs hx)).trans (aaHG hx)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aapO
    {κ : Type*} [Finite κ]
    (B : Fin 2 → Qa V3 V3)
    (hB : ∀ i, B i ∈ jz V3)
    (p : Fin 2 → V3) (hp : ∀ i, p i ∈ (B i).source)
    (hBp : ∀ i, B i (p i) = 0)
    (hdis : Pairwise (fun i j => Disjoint (B i).source (B j).source))
    (A : Set V3) (hA : Qe A)
    (mJ : ∀ i x, x ∈ (B i).source →
      (x ∈ A ↔ B i x 0 = 0 ∧ B i x 1 = 0 ∧ 0 ≤ B i x 2))
    {W : Set V3} (hW : IsOpen W) (hAW : A ⊆ W)
    (P : κ → SimplicialComplex ℝ V3) (hP : ∀ i, (P i).faces.Finite) :
    ∃ (R : Set V3) (K : SimplicialComplex ℝ V3)
      (M : Sum Bool κ → SimplicialComplex ℝ V3) (V : Fin 2 → Set V3),
      IsClosed R ∧ A ⊆ R ∧ A ∩ frontier R = {p 0, p 1} ∧
      A \ {p 0, p 1} ⊆ interior R ∧
      K.faces.Finite ∧ A ⊆ interior K.space ∧ K.space ⊆ W ∧
      K.space ⊆ (⋃ i, V i) ∪ interior R ∧
      (∀ i, IsOpen (V i) ∧ p i ∈ V i ∧ V i ⊆ (B i).source ∩ W ∧
        (∀ x ∈ V i, x ∈ R ↔ 0 ≤ B i x 2) ∧
        ∀ x ∈ V i, x ∈ frontier R ↔ B i x 2 = 0) ∧
      (∀ i, M i ≤ K ∧ (M i).faces.Finite ∧
        ∀ f ∈ K.faces, (∀ v ∈ f, v ∈ (M i).vertices) → f ∈ (M i).faces) ∧
      (M (.inl false)).space = K.space ∩ R ∧
      (M (.inl true)).space = K.space ∩ frontier R ∧
      ∀ i, (M (.inr i)).space = K.space ∩ R ∩ (P i).space := by
  classical
  have hpA (i : Fin 2) : p i ∈ A :=
    (mJ i (p i) (hp i)).mpr (by simp only [hBp, Pi.zero_apply, le_refl, and_self])
  obtain ⟨R, r, caps, N, V, _, hR, hcap, hAR, hAF, hAI, hAV⟩ :=
    aaXq B hB p hp hBp hdis A mJ
      (fun _ => W) (fun _ => hW) (fun i => hAW (hpA i))
  have hV (i : Fin 2) : IsOpen (V i) ∧ p i ∈ V i ∧ V i ⊆ (B i).source ∩ W ∧
      (∀ x ∈ V i, x ∈ R ↔ 0 ≤ B i x 2) ∧
      ∀ x ∈ V i, x ∈ frontier R ↔ B i x 2 = 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hi⟩ := hcap i
    exact hi
  let O := W ∩ ((⋃ i, V i) ∪ interior R)
  have hO : IsOpen O :=
    hW.inter ((isOpen_iUnion (fun i => (hV i).1)).union isOpen_interior)
  have hAO : A ⊆ O := fun x hx => ⟨hAW hx, hAV hx⟩
  have abp : ∀ x ∈ O, ∃ Q : Qa V3 V3,
      x ∈ Q.source ∧ k7 Q Q.source ∧
      (Q.source ⊆ interior R ∨
        ∃ (ell : V3 →ᴬ[ℝ] ℝ), ell.toAffineMap.linear ≠ 0 ∧
          ∀ y ∈ Q.source, y ∈ R ↔ 0 ≤ ell (Q y)) := by
    intro x hx
    rcases hx.2 with hx | hx
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      let Q := (B i).restrOpen (V i) (hV i).1
      have hQ : k7 Q Q.source :=
        ((aTW V3 (B i)).mp (hB i)).1.mono
          Q.open_source (fun _ hy => hy.1)
      let ell : V3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj (2 : Fin 3)).toContinuousAffineMap
      have hell : ell.toAffineMap.linear ≠ 0 := by
        intro hz
        have hh := congrArg (fun f : V3 →ₗ[ℝ] ℝ => f (fun _ => 1)) hz
        change (1 : ℝ) = 0 at hh
        norm_num at hh
      exact ⟨Q, ⟨((hV i).2.2.1 hxi).1, hxi⟩, hQ,
        Or.inr ⟨ell, hell, fun y hy => (hV i).2.2.2.1 y hy.2⟩⟩
    · let Q := (OpenPartialHomeomorph.refl V3).restrOpen (interior R) isOpen_interior
      refine ⟨Q, ⟨mem_univ x, hx⟩, ?_, Or.inl (fun _ hy => hy.2)⟩
      exact (adV (ContinuousAffineMap.id ℝ V3) isOpen_univ).mono
        Q.open_source (fun _ _ => mem_univ _)
  obtain ⟨K, M, hK, hAK, hKO, hM, hreg, hfr, hsource⟩ :=
    qNg hA hO hAO abp P hP
  exact ⟨R, K, M, V, hR, hAR, hAF, hAI, hK, hAK,
    fun _ hx => (hKO hx).1, fun _ hx => (hKO hx).2,
    hV, hM, hreg, hfr, hsource⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem aapy
    {s : Finset E} (hs : s ∈ K.faces)
    (a b : (K.aaQ s).vertices)
    (hI : c8 ℝ (K.aaQ s).space {(a : E), (b : E)}) :
    c8 ℝ ((K.m6 s).link (s.centroid ℝ id)).space
      {(s ∪ {(a : E)}).centroid ℝ id, (s ∪ {(b : E)}).centroid ℝ id} := by
  obtain ⟨f, e, he, agu, hvalue⟩ := K.kgL hs
  obtain ⟨g, hg, hge⟩ := he
  have hf : fF f (K.aaQ s).space := by
    apply hg.congr
    intro x hx
    exact (hge ⟨x, hx⟩).symm.trans (hvalue ⟨x, hx⟩)
  have hi : InjOn f (K.aaQ s).space := by
    intro x hx y hy hxy
    apply congrArg Subtype.val (e.injective (show e ⟨x, hx⟩ = e ⟨y, hy⟩ from ?_))
    apply Subtype.ext
    exact (hvalue ⟨x, hx⟩).trans (hxy.trans (hvalue ⟨y, hy⟩).symm)
  have himage : f '' (K.aaQ s).space =
      ((K.m6 s).link (s.centroid ℝ id)).space := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hvalue ⟨x, hx⟩) ▸ (e ⟨x, hx⟩).property
    · intro y hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      exact (hvalue _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))
  have ha : f a = (s ∪ {(a : E)}).centroid ℝ id := by
    simpa only [Finset.centroid_singleton, id_eq] using agu {(a : E)} a.property
  have hb : f b = (s ∪ {(b : E)}).centroid ℝ id := by
    simpa only [Finset.centroid_singleton, id_eq] using agu {(b : E)} b.property
  simpa only [himage, image_pair, ha, hb] using hI.image hf hi
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem qN8
    (K N P M : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hPK : P ≤ K) (hMK : M ≤ K) (hNP : N ≤ P) (hNM : N ≤ M)
    (cLI : ∀ t ∈ P.faces, (∀ v ∈ t, v ∈ N.vertices) → t ∈ N.faces)
    (aaW1 : ∀ t ∈ P.faces, ∃ u ∈ P.faces, t ⊆ u ∧ u.card = 4)
    (aaW2 : ∀ t ∈ N.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ N.faces) (hsc : s.card = 2)
    (rP : (N.aaQ s).vertices.ncard = 2)
    {p : E} (hps : p ∈ s) {f : E → (Fin 3 → ℝ)}
    (hf : (K.jZ p).n9 f)
    (hinj : InjOn f (K.jZ p).space)
    (hint : f p ∈ interior (f '' (K.jZ p).space))
    (hP : (P.jZ p).space = (K.jZ p).space ∩ {x | 0 ≤ f x 0})
    (hM : (M.jZ p).space = (K.jZ p).space ∩ {x | f x 0 ≤ 0})
    (hzero : ∀ x ∈ (K.jZ p).space, x ∈ N.space ↔ f x 0 = 0)
    (hcover : ∀ t ∈ (K.jZ p).faces, t ∈ P.faces ∨ t ∈ M.faces) :
    c8 ℝ (P.aaQ s).space (N.aaQ s).space := by
  classical
  have qZg : P.faces.Finite := hK.subset hPK
  have hpN : p ∈ N.vertices := N.down_closed hs
    (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  have bUJ : (N.jZ p).space = (K.jZ p).space ∩ {x | f x 0 = 0} := by
    rw [P.f6a N qZg hNP cLI hpN, hP]
    ext x
    constructor
    · rintro ⟨⟨hxK, _⟩, hxN⟩
      exact ⟨hxK, (hzero x hxK).mp hxN⟩
    · rintro ⟨hxK, amE⟩
      exact ⟨⟨hxK, by change 0 ≤ f x 0; rw [amE]⟩, (hzero x hxK).mpr amE⟩
  have bGX (t : Finset E) (ht : t ∈ P.faces) (hst : s ⊆ t) (htc : t.card = 3) :
      (t ∈ N.faces → (P.aaQ t).vertices.ncard = 1) ∧
      (t ∉ N.faces → (P.aaQ t).vertices.ncard = 2) := by
    constructor
    · intro htN
      exact (K.qOd N P M hK hPK hMK hNP hNM
        htN htc (hst hps) hf hinj hint hP hM bUJ hcover).1
    · intro htN
      exact K.aaxp N P hK hPK hNP cLI
        ht htc htN (hst hps) hpN hf hinj hint hP bUJ
  have hconn := K.aaxE P N hK hPK hNP
    hs hps hf hinj hint hP hzero
  exact P.qZh N qZg hNP
    aaW1 aaW2 bGX hs hsc rP hconn
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem IsCompact.qPa
    {C U : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ J : SimplicialComplex ℝ E, J.faces.Finite ∧ Convex ℝ J.space ∧
      C ⊆ interior J.space ∧ J.space ⊆ U := by
  classical
  by_cases hne : C.Nonempty
  · obtain ⟨p, hp⟩ := hne
    rcases subsingleton_or_nontrivial E with hE | hE
    · let : Subsingleton E := hE
      obtain ⟨J, hJ, bze, hpJ, hJU⟩ := hU.bYC (hCU hp)
      exact ⟨J, hJ, bze, fun x _ => (Subsingleton.elim p x) ▸ hpJ, hJU⟩
    · let : Nontrivial E := hE
      let n := Module.finrank ℝ E
      let : NeZero n := ⟨Nat.ne_of_gt Module.finrank_pos⟩
      let c : E ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
      let f := ContinuousAffineEquiv.constVAdd ℝ E p
      have aayb : Qe (f ⁻¹' C) := f.toHomeomorph.isCompact_preimage.mpr hC
      have aayc : Convex ℝ (f ⁻¹' C) := hcv.affine_preimage f.toAffineEquiv.toAffineMap
      have hzero : (0 : E) ∈ f ⁻¹' C := by
        change p + 0 ∈ C
        simpa only [add_zero] using hp
      obtain ⟨D, L, _, hD, brQ, hCD, hDU, _, _, hrep, _, _⟩ :=
        aayb.qQa aayc hzero
          (hU.preimage f.continuous) (preimage_mono hCU) c
      let F : Finset (E →ᵃ[ℝ] ℝ) :=
        L.image fun A => A.toAffineMap - AffineMap.const ℝ E 1
      have cP0 : D = {x | ∀ A ∈ F, A x ≤ 0} := by
        rw [hrep]
        ext x
        simp only [F, mem_ofPred_eq, Finset.forall_mem_image,
          AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
          AffineMap.const_apply, sub_nonpos]
      obtain ⟨K, hK, hKs⟩ := hD.b3f F cP0
      have hf := K.wY f.toContinuousAffineMap
      let J := hf.afc f.injective.injOn
      have hJs : J.space = f '' D := by
        rw [hf.akX f.injective.injOn, hKs]
        rfl
      refine ⟨J, hf.apx f.injective.injOn hK, ?_, ?_, ?_⟩
      · rw [hJs]
        exact brQ.affine_image f.toAffineEquiv.toAffineMap
      · intro x hx
        have edH : f.symm x ∈ f ⁻¹' C := by simpa only [mem_preimage, f.apply_symm_apply] using hx
        rw [hJs]
        change x ∈ interior (f.toHomeomorph '' D)
        rw [← f.toHomeomorph.image_interior]
        exact ⟨f.symm x, hCD edH, f.apply_symm_apply x⟩
      · rintro x hx
        obtain ⟨y, hy, rfl⟩ := hJs.subset hx
        exact hDU hy
  · have h7x : C = ∅ := not_nonempty_iff_eq_empty.mp hne
    refine ⟨⊥, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SimplicialComplex.faces_bot, finite_empty, SimplicialComplex.space_bot,
        convex_empty, h7x, empty_subset]
end Set
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.dHM
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) :
    ∃ P : SimplicialComplex ℝ V3, P.faces.Finite ∧
      P.space = Q '' (S ∩ Q.source) ∩ J.space ∧
      (∀ a ∈ P.faces, a.card ≤ 3) ∧
      ∀ x ∈ J.space, Q.symm x ∈ S ↔ x ∈ P.space := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨B, hB, hBs, _⟩, _⟩, _⟩ :=
    (arl : c8 V3
      (closedBall (0 : V3) 1) (sphere (0 : V3) 1))
  let K := B.aVZ (closedBall (0 : V3) 1)
  have hK : K.faces.Finite := B.a8i _ hB
  have hKs : K.space = sphere (0 : V3) 1 := by
    rw [B.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hBs,
      frontier_closedBall _ one_ne_zero]
  have hint : interior K.space = ∅ := by
    rw [hKs, interior_sphere _ one_ne_zero]
  have hcard (a : Finset V3) (ha : a ∈ K.faces) : a.card ≤ 2 + 1 := by
    simpa using K.fsQ hint ha
  have hmap : s.map '' sphere (0 : V3) 1 = S := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [s.map_eq ⟨x, hx⟩]
      exact (s.parametrization ⟨x, hx⟩).property
    · intro x hx
      obtain ⟨z, hz⟩ := s.parametrization.surjective ⟨x, hx⟩
      refine ⟨z, z.property, ?_⟩
      rw [s.map_eq z, hz]
  have hf : e5 e s.map K.space := hKs.symm ▸ s.afd
  obtain ⟨P, hP, hPs, hPc⟩ :=
    hf.qOg K hK hcard Q hQ J hJ hJQ
  have oL : P.space = Q '' (S ∩ Q.source) ∩ J.space := by
    simpa only [hKs, hmap] using hPs
  refine ⟨P, hP, oL, hPc, ?_⟩
  intro x hx
  constructor
  · intro hxS
    exact oL.symm.subset
      ⟨⟨Q.symm x, ⟨hxS, Q.map_target (hJQ hx)⟩, Q.right_inv (hJQ hx)⟩, hx⟩
  · intro hxP
    obtain ⟨⟨y, ⟨hyS, hyQ⟩, rfl⟩, _⟩ := oL.subset hxP
    simpa only [Q.left_inv hyQ] using hyS
theorem oG.mEM
    {X ι : Type*} [Qd X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) : ∀ y ∈ S, ∃ i, y ∈ (e i).source := by
  intro y hy
  obtain ⟨v, hv⟩ := s.parametrization.surjective ⟨y, hy⟩
  obtain ⟨i, P, V, _, _, _, hvV, hVP, hPe, _⟩ := s.afd.coordinates v
  refine ⟨i, ?_⟩
  have hsource := hPe (hVP (mem_image_of_mem Subtype.val hvV))
  simpa only [s.map_eq v, hv] using hsource
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem iNA
    {X ι : Type*} [Qd X]
    (e : ι → Qa X V3)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (F G : X ≃ₜ X)
    (hF : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (auc : ∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (hG : ∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (apS : ∀ i j, (e i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) :
    (∀ i j, (e i).symm.trans ((F.trans G).toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) ∧
    (∀ i j, (e i).symm.trans ((F.trans G).symm.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) := by
  exact ⟨b3b e hcover F G hF hG,
    b3b e hcover G.symm F.symm apS auc⟩
theorem mF0
    {X : Type*} [Qd X]
    (F G : X ≃ₜ X) {Z W V : Set X}
    (hW : IsOpen W) (hV : IsOpen V) (hZW : Z ⊆ W) (hZV : Z ⊆ V)
    (hF : EqOn F id W) (hG : EqOn G id V) :
    IsOpen (W ∩ V) ∧ Z ⊆ W ∩ V ∧
      EqOn (F.trans G) id (W ∩ V) ∧
      EqOn (F.trans G).symm id (W ∩ V) := by
  have hfix : EqOn (F.trans G) id (W ∩ V) := by
    intro x hx
    change G (F x) = x
    simpa only [hF hx.1, id_eq] using hG hx.2
  refine ⟨hW.inter hV, fun x hx => ⟨hZW hx, hZV hx⟩, hfix, ?_⟩
  intro x hx
  apply (F.trans G).injective
  simpa only [Homeomorph.apply_symm_apply, id_eq] using (hfix hx).symm
theorem aavg
    {X ι κ : Type*} [Qd X]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (G : X ≃ₜ X)
    (hG : ∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    {Z : Set X} (hSZ : Disjoint (⋃ i, S i) Z) (hfix : EqOn G id Z) :
    (∀ i, Nonempty (oG e (G '' S i))) ∧
    Pairwise (fun i j => Disjoint (G '' S i) (G '' S j)) ∧
    Disjoint (⋃ i, G '' S i) Z ∧
    G '' (⋃ i, S i) = ⋃ i, G '' S i := by
  refine ⟨fun i => (sS i).cDU G hcover hG, ?_, ?_, image_iUnion⟩
  · intro i j hij
    exact (hdis hij).image G.injective.injOn (subset_univ _) (subset_univ _)
  · apply disjoint_left.mpr
    intro x hx hxZ
    obtain ⟨i, y, hy, hyx⟩ := mem_iUnion.mp hx
    have hyx' : y = x := G.injective (hyx.trans (hfix hxZ).symm)
    exact disjoint_left.mp hSZ (mem_iUnion.mpr ⟨i, hyx' ▸ hy⟩) hxZ
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aavR
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qa X V3} {C : Set V3} {f : V3 → X}
    (hC : Qe C) (hf : e5 e f C) (hfi : InjOn f C)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3) :
    ∃ Q : Qa X V3,
      Q.source = interior (f '' C) ∧ Q.target = interior C ∧
      (∀ y, Q.symm y = f y) ∧ (∀ y ∈ C, Q (f y) = y) ∧
      ∀ i, (e i).symm.trans Q ∈ jz V3 := by
  classical
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let H : C ≃ₜ f '' C := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn f C hfi) (hf.continuousOn.domRestrict.subtype_mk _)
  have hH (y : C) : (H y : X) = f y := rfl
  have hemb : Topology.IsEmbedding (fun y : C => f y) :=
    Topology.IsEmbedding.subtypeVal.comp H.isEmbedding
  let q : X → V3 := fun x => if hx : x ∈ f '' C then H.symm ⟨x,hx⟩ else 0
  have hq (x : f '' C) : q x = (H.symm x : V3) := by
    simp only [q,dif_pos x.property]
  have hqC (x : X) (hx : x ∈ f '' C) : q x ∈ C := by
    rw [hq ⟨x,hx⟩]
    exact (H.symm ⟨x,hx⟩).property
  have hvalue (x : X) (hx : x ∈ f '' C) : f (q x) = x := by
    rw [hq ⟨x,hx⟩,←hH]
    exact congrArg Subtype.val (H.apply_symm_apply ⟨x,hx⟩)
  have hqf (y : V3) (hy : y ∈ C) : q (f y) = y :=
    hfi (hqC _ (mem_image_of_mem f hy)) hy (hvalue _ (mem_image_of_mem f hy))
  have hqc : Qj q (f '' C) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert continuous_subtype_val.comp H.symm.continuous using 1
    funext x
    exact hq x
  have hsource (x : X) (hx : x ∈ interior (f '' C)) : q x ∈ interior C := by
    apply (hf.f6y rfl hemb ⟨q x,hqC x (interior_subset hx)⟩).mp
    simpa only [hvalue x (interior_subset hx)] using hx
  have htarget (y : V3) (hy : y ∈ interior C) : f y ∈ interior (f '' C) :=
    (hf.f6y rfl hemb ⟨y,interior_subset hy⟩).mpr hy
  let Q : Qa X V3 := {
    toFun := q
    invFun := f
    source := interior (f '' C)
    target := interior C
    map_source' := hsource
    map_target' := htarget
    left_inv' := fun x hx => hvalue x (interior_subset hx)
    right_inv' := fun y hy => hqf y (interior_subset hy)
    open_source := isOpen_interior
    open_target := isOpen_interior
    continuousOn_toFun := hqc.mono interior_subset
    continuousOn_invFun := hf.continuousOn.mono interior_subset }
  refine ⟨Q,rfl,rfl,fun _ => rfl,hqf,?_⟩
  intro i
  let T := (e i).symm.trans Q
  apply (amL _).mpr
  exact hf.gRy hfi (e i) (he i)
    (adV (ContinuousAffineMap.id ℝ V3) T.open_source)
    T.continuousOn (fun y hy => interior_subset (Q.map_source hy.2))
    (fun _ hy => hy.1) (fun y hy => Q.left_inv hy.2)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aaQy
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {D R : Set E} (hD : c8 (ℝ × ℝ) D R)
    {F : E × ℝ → ℝ} (hF : fF F (D ×ˢ Icc (0 : ℝ) 1))
    (hbound : ∀ z ∈ D ×ˢ Icc (0 : ℝ) 1, F z ∈ Icc 0 1)
    (hzero : ∀ x ∈ D, F (x, 0) = 0 ↔ x ∈ R) :
    ∃ h : E → ℝ, fF h D ∧
      ∀ x ∈ D, h x ∈ Icc 0 1 ∧ (h x = 0 ↔ x ∈ R) ∧
        (F (x, h x) = 0 ↔ x ∈ R) := by
  obtain ⟨K, _, hK, hKs, _, _⟩ := hD.aN8
  let b : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E (0 : ℝ))
  have hb : fF b D :=
    ⟨K, hK, hKs, K.wY b⟩
  have cie : MapsTo b D (D ×ˢ Icc (0 : ℝ) 1) := fun x hx => ⟨hx, by simp [b]⟩
  have hf : fF (fun x => F (x, 0)) D := hF.comp hb cie
  obtain ⟨L, hL⟩ := hF.aaQ8
  let c : ℝ := 1 / (2 * ((L : ℝ) + 1))
  have hden : 0 < 2 * ((L : ℝ) + 1) := by positivity
  have hc : 0 < c := one_div_pos.mpr hden
  have hc1 : c ≤ 1 := (div_le_one hden).mpr (by nlinarith [L.coe_nonneg])
  have hLc : (L : ℝ) * c < 1 := by
    change (L : ℝ) * (1 / (2 * ((L : ℝ) + 1))) < 1
    rw [mul_one_div]
    exact (div_lt_one hden).mpr (by nlinarith [L.coe_nonneg])
  let h : E → ℝ := fun x => c * F (x, 0)
  have hh : fF h D :=
    hf.postcomp (c • ContinuousAffineMap.id ℝ ℝ)
  refine ⟨h, hh, fun x hx => ?_⟩
  have aDS : F (x, 0) ∈ Icc 0 1 := hbound (x, 0) ⟨hx, by simp⟩
  have c8J : h x ∈ Icc 0 1 := ⟨mul_nonneg hc.le aDS.1,
    (mul_le_mul_of_nonneg_left aDS.2 hc.le).trans (by simpa using hc1)⟩
  have czH : h x = 0 ↔ x ∈ R := by
    change c * F (x, 0) = 0 ↔ x ∈ R
    rw [mul_eq_zero, or_iff_right hc.ne']
    exact hzero x hx
  refine ⟨c8J, czH, ?_⟩
  constructor
  · intro hz
    by_contra hxr
    have hfp : 0 < F (x, 0) := lt_of_le_of_ne aDS.1
      (Ne.symm (fun h => hxr ((hzero x hx).mp h)))
    have cQ : (L : ℝ) * h x < F (x, 0) := by
      change (L : ℝ) * (c * F (x, 0)) < F (x, 0)
      rw [← mul_assoc]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hLc hfp
    have hdist := (hL x hx).dist_le_mul (h x) c8J 0 (by simp)
    rw [hz, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hfp,
      sub_zero, abs_of_nonneg c8J.1] at hdist
    exact (not_le_of_gt cQ) hdist
  · intro hxr
    rw [czH.mpr hxr]
    exact (hzero x hx).mpr hxr
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaQS
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {B Q : Set E} (hB : c8 V3 B Q) :
    ∃ C : E × ℝ → E, fF C (Q ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn C (Q ×ˢ Icc (0 : ℝ) 1) ∧ MapsTo C (Q ×ˢ Icc (0 : ℝ) 1) B ∧
      (∀ x ∈ Q, C (x, 0) = x) ∧
      ∀ z ∈ Q ×ˢ Icc (0 : ℝ) 1, C z ∈ Q ↔ z.2 = 0 := by
  classical
  obtain ⟨H, hH, aRy⟩ := hB.aXz (ContinuousLinearEquiv.refl ℝ V3)
  have cVx := hH
  obtain ⟨f, hf, aeh⟩ := cVx
  obtain ⟨g, hg, ag6⟩ := hH.symm
  have hgf : LeftInvOn g f B := by
    intro x hx
    rw [← aeh ⟨x, hx⟩, ← ag6, H.symm_apply_apply]
  have hfg : LeftInvOn f g (closedBall (0 : V3) 1) := by
    intro x hx
    rw [← ag6 ⟨x, hx⟩, ← aeh, H.apply_symm_apply]
  have hfQ {x : E} (hx : x ∈ Q) : f x ∈ sphere (0 : V3) 1 := by
    have hh := (aRy ⟨x, hB.1 hx⟩).mp hx
    rw [aeh, frontier_closedBall _ one_ne_zero] at hh
    exact hh
  have hgB {y : V3} (hy : y ∈ closedBall (0 : V3) 1) : g y ∈ B := by
    rw [← ag6 ⟨y, hy⟩]
    exact (H.symm ⟨y, hy⟩).property
  have hgQ {y : V3} (hy : y ∈ closedBall (0 : V3) 1) : g y ∈ Q ↔ ‖y‖ = 1 := by
    have hh := aRy (H.symm ⟨y, hy⟩)
    rw [H.apply_symm_apply, ag6, frontier_closedBall _ one_ne_zero,
      mem_sphere_zero_iff_norm] at hh
    exact hh
  obtain ⟨U, hU, aw6, gEZ, iog⟩ := f6l
  obtain ⟨u, hu, aaQT⟩ := hU
  have hueq (z : (sphere (0 : V3) 1 ×ˢ Icc (0 : ℝ) (1 / 8))) :
      u z = (U z : V3) := (aaQT z).symm
  obtain ⟨_, L, _, _, hL, hLQ⟩ := hB.aN8
  obtain ⟨J, _, hJ, hJI, _, _⟩ :=
    (aa2 (show (0 : ℝ) < 1 by norm_num)).aN8
  obtain ⟨T, hT, hTs, _⟩ := L.bwJ J hL hJ
  have hTQ : T.space = Q ×ˢ Icc (0 : ℝ) 1 := by simpa only [hLQ, hJI] using hTs
  have hfst : fF (Prod.fst : E × ℝ → E) T.space :=
    ⟨T, hT, rfl, T.wY (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap⟩
  have hfT : fF (fun z : E × ℝ => f z.1) T.space :=
    hf.comp hfst (fun z hz => hB.1 (hTQ.subset hz).1)
  let depth : E × ℝ →ᴬ[ℝ] ℝ := (1 / 8 : ℝ) •
    (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap
  have ef9 : fF (fun z : E × ℝ => z.2 / 8) T.space := by
    apply ((T.wY depth).afb hT).congr
    intro z _
    change (1 / 8 : ℝ) * z.2 = z.2 / 8
    ring
  let a : E × ℝ → V3 × ℝ := fun z => (f z.1, z.2 / 8)
  have ha : fF a (Q ×ˢ Icc (0 : ℝ) 1) := hTQ ▸ hfT.prod_mk ef9
  have aFg : MapsTo a (Q ×ˢ Icc (0 : ℝ) 1)
      (sphere (0 : V3) 1 ×ˢ Icc (0 : ℝ) (1 / 8)) := by
    intro z hz
    exact ⟨hfQ hz.1, by dsimp [a]; constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have huB (z : E × ℝ) (hz : z ∈ Q ×ˢ Icc (0 : ℝ) 1) :
      u (a z) ∈ closedBall (0 : V3) 1 := by
    rw [hueq ⟨a z, aFg hz⟩, mem_closedBall_zero_iff]
    exact (U ⟨a z, aFg hz⟩).property.2
  let C := g ∘ u ∘ a
  have hC : fF C (Q ×ˢ Icc (0 : ℝ) 1) :=
    hg.comp (hu.comp ha aFg) (fun z hz => huB z hz)
  have hCi : InjOn C (Q ×ˢ Icc (0 : ℝ) 1) := by
    intro z hz w hw hzw
    have hh := hfg.injOn (huB z hz) (huB w hw) hzw
    rw [hueq ⟨a z, aFg hz⟩, hueq ⟨a w, aFg hw⟩] at hh
    have haa := congrArg Subtype.val (U.injective (Subtype.ext hh))
    have fO := hgf.injOn (hB.1 hz.1) (hB.1 hw.1) (congrArg Prod.fst haa)
    have kJ : z.2 = w.2 := by
      have h := congrArg Prod.snd haa
      change z.2 / 8 = w.2 / 8 at h
      linarith
    exact Prod.ext fO kJ
  refine ⟨C, hC, hCi, fun z hz => hgB (huB z hz), ?_, ?_⟩
  · intro x hx
    have hz : (x, (0 : ℝ)) ∈ Q ×ˢ Icc (0 : ℝ) 1 := ⟨hx, by simp⟩
    change g (u (a (x, 0))) = x
    rw [hueq ⟨a (x, 0), aFg hz⟩, iog _ (by simp [a])]
    exact hgf (hB.1 hx)
  · intro z hz
    change g (u (a z)) ∈ Q ↔ z.2 = 0
    rw [hgQ (huB z hz), hueq ⟨a z, aFg hz⟩, gEZ]
    change 1 - z.2 / 8 = 1 ↔ z.2 = 0
    constructor <;> intro h <;> linarith
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem gS7
    {V E : Type*} [Qb V] [Qc ℝ V] [FiniteDimensional ℝ V]
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {s r : Set E} (hs : c8 V s r) (hdim : Module.finrank ℝ V ≤ 2)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKs : K.space = s) :
    (∀ a ∈ K.faces, a.card ≤ 3) ∧ K.aiu = 1 := by
  classical
  obtain ⟨_,C,hC,hcv,hne,H,hH,_⟩ := hs
  obtain ⟨f,hf,hfH⟩ := hH.symm
  obtain ⟨L,hL,hLC,hLf⟩ := hf
  have hf : fF f L.space := ⟨L,hL,rfl,hLf⟩
  have hfi : InjOn f L.space := by
    intro x hx y hy he
    exact congrArg Subtype.val (H.symm.injective (Subtype.ext
      ((hfH ⟨x,hLC.subset hx⟩).trans (he.trans (hfH ⟨y,hLC.subset hy⟩).symm))))
  have himage : f '' L.space = K.space := by
    rw [hKs]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hfH ⟨x,hLC.subset hx⟩) ▸ (H.symm ⟨x,hLC.subset hx⟩).property
    · intro hy
      let x := H ⟨y,hy⟩
      exact ⟨x,hLC.symm.subset x.property,(hfH x).symm.trans
        (congrArg Subtype.val (H.symm_apply_apply _))⟩
  have dw5 : ∀ a ∈ L.faces, a.card ≤ 3 := by
    intro a ha
    have h := (L.indep ha).card_le_finrank_succ.trans
      (Nat.add_le_add_right ((Submodule.finrank_le _).trans hdim) 1)
    simpa only [Fintype.card_coe] using h
  have e1U := hf.f7O hL dw5 K himage.symm.subset
  have aaUm : L.aiu = 1 := by
    apply L.f7P hL (hLC.symm ▸ hcv)
      (hLC.symm ▸ hne.mono interior_subset) ⊤ (subset_univ _) ?_
    exact (Submodule.finrank_le _).trans hdim
  exact ⟨e1U,(hf.e1V hL hK dw5 e1U hfi himage).symm.trans aaUm⟩
end PoincareMT.aY.aeQ
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
def ag3 (b : Bool) (t : I) : Square :=
  ⟨((if b then 1 else 0), t), by cases b <;> exact ⟨by norm_num, t.property⟩⟩
theorem aaTS
    {E ι κ : Type*} [Qd E]
    (M : ι → Set E) (L : κ → Set E) (ends : ι → Bool → κ)
    (G : ∀ i, Square ≃ₜ M i) (e : ∀ k, I ≃ₜ L k)
    (kH : ∀ i b t, (G i (ag3 b t) : E) = e (ends i b) t)
    (kS : ∀ i j, i ≠ j → (M i ∩ M j).Nonempty →
      ∃ b c, ends i b = ends j c ∧ M i ∩ M j = L (ends i b)) :
    ∃ A : E → ℝ, ∀ i p, A (G i p) = (p : ℝ × ℝ).2 := by
  classical
  have yQ (i : ι) (b : Bool) (x : E) (hx : x ∈ M i) (hxl : x ∈ L (ends i b)) :
      ((G i).symm ⟨x, hx⟩ : ℝ × ℝ).2 = ((e (ends i b)).symm ⟨x, hxl⟩ : ℝ) := by
    let t := (e (ends i b)).symm ⟨x, hxl⟩
    have he : G i (ag3 b t) = ⟨x, hx⟩ := Subtype.ext
      ((kH i b t).trans (congrArg Subtype.val ((e (ends i b)).apply_symm_apply _)))
    rw [← he, (G i).symm_apply_apply]
    rfl
  have hagree (i j : ι) (x : E) (hi : x ∈ M i) (hj : x ∈ M j) :
      ((G i).symm ⟨x, hi⟩ : ℝ × ℝ).2 = ((G j).symm ⟨x, hj⟩ : ℝ × ℝ).2 := by
    by_cases hij : i = j
    · subst j
      rfl
    obtain ⟨b, c, he, nZ⟩ := kS i j hij ⟨x, hi, hj⟩
    have hxi := nZ.subset ⟨hi, hj⟩
    have hxj : x ∈ L (ends j c) := he ▸ hxi
    rw [yQ i b x hi hxi, yQ j c x hj hxj]
    have hh (k l : κ) (hkl : k = l) (hk : x ∈ L k) (hl : x ∈ L l) :
        ((e k).symm ⟨x, hk⟩ : ℝ) = ((e l).symm ⟨x, hl⟩ : ℝ) := by
      subst l
      rfl
    exact hh _ _ he hxi hxj
  let A : E → ℝ := fun x => if hx : ∃ i, x ∈ M i then
    ((G hx.choose).symm ⟨x, hx.choose_spec⟩ : ℝ × ℝ).2 else 0
  refine ⟨A, ?_⟩
  intro i p
  have hx : ∃ j, (G i p : E) ∈ M j := ⟨i, (G i p).property⟩
  change (if hx : ∃ j, (G i p : E) ∈ M j then _ else _) = _
  rw [dif_pos hx, hagree hx.choose i (G i p) hx.choose_spec (G i p).property]
  exact congrArg (fun z : Square => (z : ℝ × ℝ).2) ((G i).symm_apply_apply p)
end PoincareMT.aY.aeQ
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qd X]
  {e : ι → Qa X V3} {R : Set X}
theorem j3.locallyCompactSpace (he : j3 e R) : Qh X := by
  classical
  let : ChartedSpace V3 X := {
    atlas := _root_.Set.range e
    chartAt := fun x => e (Classical.choose (he.cover x))
    mem_chart_source := fun x => Classical.choose_spec (he.cover x)
    chart_mem_atlas := fun x => mem_range_self (Classical.choose (he.cover x)) }
  exact ChartedSpace.locallyCompactSpace V3 X
theorem abtI [T2Space X]
    (hR : Qe R) (he : j3 e R)
    {U : Set R} (hU : IsOpen U)
    (fq : (Subtype.val : R → X) ⁻¹' frontier R ⊆ U) :
    ∃ (s : Finset ((Subtype.val : R → X) '' Uᶜ))
      (F : X → (s → ℝ × V3)) (C : Set X)
      (K : SimplicialComplex ℝ (s → ℝ × V3)) (H : C ≃ₜ K.space),
      Qe C ∧ (Subtype.val : R → X) '' Uᶜ ⊆ interior C ∧
      C ⊆ interior R ∧ frontier C ⊆ (Subtype.val : R → X) '' U ∧
      K.faces.Finite ∧ Qf F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      ∀ x ∈ C, ∃ (i : ι) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  let : CompactSpace R := isCompact_iff_compactSpace.mp hR
  let : Qh X := he.locallyCompactSpace
  have hA : Qe ((Subtype.val : R → X) '' Uᶜ) :=
    hU.isClosed_compl.isCompact.image continuous_subtype_val
  have hAR : (Subtype.val : R → X) '' Uᶜ ⊆ interior R := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra aga
    have ag8 : (x : X) ∈ frontier R := by
      rw [frontier, he.closed.closure_eq]
      exact ⟨x.property, aga⟩
    exact hx (fq ag8)
  obtain ⟨s, F, C, K, H, hC, hAC, hCR, hK, hF, akw, hHF, abp⟩ :=
    OpenPartialHomeomorph.dgH
      e he.compatible he.cover hA isOpen_interior hAR
  refine ⟨s, F, C, K, H, hC, hAC, hCR, ?_, hK, hF, akw, hHF, abp⟩
  intro x hx
  have hxC : x ∈ C :=
    hC.isClosed.closure_subset (frontier_subset_closure hx)
  have hxR : x ∈ R := interior_subset (hCR hxC)
  refine ⟨⟨x, hxR⟩, ?_, rfl⟩
  by_contra hxU
  have aga : x ∈ interior C := hAC ⟨⟨x, hxR⟩, hxU, rfl⟩
  exact hx.2 aga
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "B" => closedBall (0 : V3) 1
local notation "B0" => closedBall (0 : V3) (7 / 8)
local notation "Q" => sphere (0 : V3) 1
local notation "Q0" => sphere (0 : V3) (7 / 8)
local notation "T" => (norm : V3 → ℝ) ⁻¹' Icc (7 / 8) 1
theorem ab0k : B0 ∪ T = B ∧ B0 ∩ T = Q0 ∧ Q ⊆ T := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    change (x ∈ B0 ∨ (7 / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 1)) ↔ x ∈ B
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    constructor
    · rintro (hx | hx)
      · linarith
      · exact hx.2
    · intro hx
      by_cases hxr : ‖x‖ ≤ 7 / 8
      · exact Or.inl hxr
      · exact Or.inr ⟨(not_le.mp hxr).le, hx⟩
  · ext x
    change (x ∈ B0 ∧ (7 / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 1)) ↔ x ∈ Q0
    rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm]
    constructor
    · exact fun hx => le_antisymm hx.1 hx.2.1
    · intro hx
      rw [hx]
      norm_num
  · intro x hx
    change 7 / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 1
    rw [mem_sphere_zero_iff_norm.mp hx]
    norm_num
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem m7M
    {ι ι' κ κ' α β : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (τ : ι ≃ ι') (σ : κ ≃ κ')
    (L : Submodule ℤ (κ → ℝ)) (L' : Submodule ℤ (κ' → ℝ))
    [Ql L] [IsZLattice ℝ L]
    [Ql L'] [IsZLattice ℝ L']
    (e : α → Qa (lY ι' κ' L') (Fin 3 → ℝ))
    (d : β → Qa (lY ι' κ' L') (Fin 3 → ℝ))
    (hd : aex ι' κ' L' d)
    (hI : alo e (p7 ι' κ' L'))
    (hJ : alo d (p7 ι' κ' L'))
    (phi : C(abh ι' κ' L', abh ι' κ' L'))
    (jw : aa8 e d (acD ι' κ' L' phi))
    (kZ : phi ⁻¹' agD ι' κ' L' = agD ι' κ' L')
    (F : (ContinuousMap.id (abh ι' κ' L')).HomotopyRel phi
      (agD ι' κ' L')) :
    ∃ (h : lY ι κ L ≃ₜ lY ι' κ' L')
      (g : abh ι κ L ≃ₜ abh ι' κ' L')
      (psi : C(abh ι κ L, abh ι κ L)),
      h ⁻¹' p7 ι' κ' L' = p7 ι κ L ∧
      (∀ x, ((g x).1.val, (g x).2) = h (x.1.val, x.2)) ∧
      g ⁻¹' agD ι' κ' L' = agD ι κ L ∧
      (∀ x, g (psi x) = phi (g x)) ∧
      aex ι κ L (fun i => h.transOpenPartialHomeomorph (d i)) ∧
      alo (fun i => h.transOpenPartialHomeomorph (e i))
        (p7 ι κ L) ∧
      alo (fun i => h.transOpenPartialHomeomorph (d i))
        (p7 ι κ L) ∧
      aa8 (fun i => h.transOpenPartialHomeomorph (e i))
        (fun i => h.transOpenPartialHomeomorph (d i)) (acD ι κ L psi) ∧
      psi ⁻¹' agD ι κ L = agD ι κ L ∧
      Nonempty ((ContinuousMap.id (abh ι κ L)).HomotopyRel psi
        (agD ι κ L)) := by
  obtain ⟨h, g, hR, hg, hB, hd'⟩ :=
    achH τ σ L L' d hd
  let psi : C(abh ι κ L, abh ι κ L) :=
    ⟨fun x => g.symm (phi (g x)),
      g.symm.continuous.comp (phi.continuous.comp g.continuous)⟩
  have hconj (x) : g (psi x) = phi (g x) := g.apply_symm_apply _
  refine ⟨h, g, psi, hR, hg, hB, hconj, hd', ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hR] using hI.df5 h
  · simpa only [hR] using hJ.df5 h
  · exact jw.i1T h g hR hg psi hconj
  · simpa only [hB] using g.acgX kZ hconj
  · have H := F.rwi
      (g₀ := ContinuousMap.id (abh ι κ L)) g (fun _ => rfl) hconj
    exact ⟨by simpa only [hB] using H⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem iOF
    {X ι : Type*} [Qd X]
    (e : ι → Qa X V3) {C : Set X} {p : X}
    (H : Qa X C3) (hp : p ∈ H.source) (hzero : H p = 0)
    (lV : ∀ i,
      k7 ((e i).symm.trans H) ((e i).symm.trans H).source)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hpair : (∀ x ∈ H.source, x ∈ C ↔ 0 ≤ ε * (H x).2) ∨
      (∀ x ∈ H.source, x ∈ C ↔ 0 ≤ (H x).1.1 ∧ 0 ≤ ε * (H x).2)) :
    ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (B : Qa X V3),
      ell.contLinear v = 1 ∧ p ∈ B.source ∧ ell (B p) = 0 ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      ∀ x ∈ B.source, x ∈ C ↔ 0 ≤ ell (B x) := by
  let c : V3 ≃L[ℝ] C3 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have aj7 : k7 c.symm.toHomeomorph.toOpenPartialHomeomorph
      c.symm.toHomeomorph.toOpenPartialHomeomorph.source :=
    adV c.symm.toContinuousAffineEquiv.toContinuousAffineMap
      isOpen_univ
  have bzH (J : Qa C3 V3)
      (hJ : k7 J J.source) (i : ι) :
      (e i).symm.trans (H.trans J) ∈ jz V3 := by
    apply (amL _).mpr
    have h : k7 (((e i).symm.trans H).trans J)
        (((e i).symm.trans H).trans J).source := hJ.comp (lV i)
    simpa only [OpenPartialHomeomorph.trans_assoc] using h
  rcases hpair with kF | afR
  · let J := c.symm.toHomeomorph.toOpenPartialHomeomorph
    let B := H.trans J
    let ell : V3 →ᴬ[ℝ] ℝ :=
      (ε • (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap).comp
        c.toContinuousAffineEquiv.toContinuousAffineMap
    have hBs : B.source = H.source := by
      change H.source ∩ H ⁻¹' (univ : Set C3) = H.source
      rw [preimage_univ, inter_univ]
    have hell (x : X) : ell (B x) = ε * (H x).2 := by
      change ε * (c (c.symm (H x))).2 = ε * (H x).2
      rw [c.apply_symm_apply]
    refine ⟨ell, c.symm ((0 : ℝ × ℝ), ε), B, ?_, hBs.symm.subset hp, ?_,
      bzH J aj7, ?_⟩
    · change ε * (c (c.symm ((0 : ℝ × ℝ), ε))).2 = 1
      rw [c.apply_symm_apply]
      rcases hε with rfl | rfl <;> norm_num
    · rw [hell, hzero]
      exact mul_zero ε
    · intro x hx
      rw [hell]
      exact kF x (hBs.subset hx)
  · obtain ⟨F, hF, hF0, achL, _, _⟩ := rwC ε hε
    let J := F.toOpenPartialHomeomorph.trans c.symm.toHomeomorph.toOpenPartialHomeomorph
    let B := H.trans J
    let ell : V3 →ᴬ[ℝ] ℝ :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).toContinuousAffineMap).comp
          c.toContinuousAffineEquiv.toContinuousAffineMap
    have hJs : J.source = univ := by
      simp only [J, OpenPartialHomeomorph.trans_source,
        Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    have hBs : B.source = H.source := by
      change (H.trans J).source = H.source
      rw [OpenPartialHomeomorph.trans_source, hJs, preimage_univ, inter_univ]
    have hell (x : X) : ell (B x) = (F (H x)).1.1 := by
      change (c (c.symm (F (H x)))).1.1 = (F (H x)).1.1
      rw [c.apply_symm_apply]
    refine ⟨ell, c.symm ((1, 0), 0), B, ?_, hBs.symm.subset hp, ?_,
      bzH J (aj7.comp hF.1), ?_⟩
    · change (c (c.symm ((1, 0), 0))).1.1 = 1
      rw [c.apply_symm_apply]
    · rw [hell, hzero, hF0]
      rfl
    · intro x hx
      rw [hell]
      exact (afR x (hBs.subset hx)).trans (achL (H x))
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
set_option backward.isDefEq.respectTransparency false in
theorem aa8.ab6i
    {X Y ι κ : Type*} [Qd X] [Qd Y]
    {e : ι → Qa X V3}
    {d : κ → Qa Y V3} {R : Set X} {T : Set Y}
    {f : C(R, T)} (hf : aa8 e d f)
    (hR : IsOpen R) (hT : IsOpen T) (hinj : IsLocallyInjective f) :
    IsLocalHomeomorph f := by
  classical
  intro x
  obtain ⟨W, hW, hxW, dls⟩ := hinj x
  obtain ⟨i, j, K, V, F, hK, hV, hxV, _, hVi, hVK, hKt, _, hF, hvalue⟩ :=
    hf.coordinates x (mem_univ _)
  let q : Qa R V3 :=
    (e i).subtypeRestr (s := ⟨R, hR⟩) ⟨x⟩
  let q' : Qa T V3 :=
    (d j).subtypeRestr (s := ⟨T, hT⟩) ⟨f x⟩
  have hqV : V ⊆ q.source := by
    intro y hy
    change y ∈ ((e i).subtypeRestr (s := ⟨R, hR⟩) ⟨x⟩).source
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hVi hy
  have oA (y : R) (hy : y ∈ V) :
      f y ∈ q'.source ∧ F (q y) = q' (f y) := by
    obtain ⟨hyj, hyF⟩ := hvalue y (hVi hy) (hVK ⟨y, hy, rfl⟩)
    constructor
    · change f y ∈ ((d j).subtypeRestr (s := ⟨T, hT⟩) ⟨f x⟩).source
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact hyj
    · exact hyF
  let U : Set V3 := q '' (V ∩ W)
  have hU : IsOpen U := q.isOpen_image_of_subset_source (hV.inter hW)
    (inter_subset_left.trans hqV)
  have hxU : q x ∈ U := ⟨x, ⟨hxV, hxW⟩, rfl⟩
  have hUt : U ⊆ q.target := by
    rintro z ⟨y, hy, rfl⟩
    exact q.map_source (hqV hy.1)
  have hUK : U ⊆ K.space := by
    rintro z ⟨y, hy, rfl⟩
    exact hVK ⟨y, hy.1, rfl⟩
  have hlocal : k7 F U :=
    hF.c4Q hU
      (hU.subset_interior_iff.mpr hUK)
  have hfinj : InjOn F U := by
    rintro z ⟨y, hy, rfl⟩ w ⟨v, hv, rfl⟩ heq
    have hfv : f y = f v := q'.injOn (oA y hy.1).1 (oA v hv.1).1
      ((oA y hy.1).2.symm.trans (heq.trans (oA v hv.1).2))
    exact congrArg q (dls hy.2 hv.2 hfv)
  have jU : k7 (q' ∘ f ∘ q.symm) U :=
    hlocal.congr (by
      rintro z ⟨y, hy, rfl⟩
      simp only [Function.comp_apply, q.left_inv (hqV hy.1)]
      exact (oA y hy.1).2)
  have acGG : InjOn (q' ∘ f ∘ q.symm) U := by
    intro z hz w hw heq
    apply hfinj hz hw
    have rE1 : EqOn F (q' ∘ f ∘ q.symm) U := by
      rintro z ⟨y, hy, rfl⟩
      simp only [Function.comp_apply, q.left_inv (hqV hy.1)]
      exact (oA y hy.1).2
    exact (rE1 hz).trans (heq.trans (rE1 hw).symm)
  have hLH := jU.rsR rfl (by
    intro z
    exact ⟨univ, isOpen_univ, mem_univ _, fun y _ v _ heq =>
      Subtype.ext (acGG y.property v.property heq)⟩)
  have hsource (z : V3) (hz : z ∈ U) : f (q.symm z) ∈ q'.source := by
    obtain ⟨y, hy, rfl⟩ := hz
    rw [q.left_inv (hqV hy.1)]
    exact (oA y hy.1).1
  have hfq : IsLocalHomeomorphOn (f ∘ q.symm) U :=
    hLH.of_comp_left
      ((IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn q').mono (by
        rintro _ ⟨z, hz, rfl⟩
        exact hsource z hz))
      (fun z hz => f.continuous.continuousAt.comp (q.symm.continuousAt (hUt hz)))
  have akj := hfq.of_comp_right
    ((IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn q.symm).mono hUt)
  exact akj x ⟨q x, hxU, q.left_inv (hqV hxV)⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ))
local notation "V" => ((ι ⊕ κ) → ℝ)
local notation "pi" => aU8 ι κ L
variable {ι κ L} {β : Type*}
theorem aex.rnv
    {W : Type*} [Qb W] [Qc ℝ W]
    [FiniteDimensional ℝ W]
    {d : β → Qa (lY ι κ L) (Fin 3 → ℝ)}
    (hd : aex ι κ L d)
    {v : W → V} {w : W → ℝ} {S : Set W}
    (hv : fF v S)
    (hw : fF w S)
    (n : ℝ →L[ℝ] V) :
    e5 d (pi ∘ fun x => v x + n (w x)) S := by
  have hn : fF (fun x => n (w x)) S := by
    simpa [Function.comp_def] using
      hw.postcomp n.toContinuousAffineMap
  exact hd.cxg (hv.add hn)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
variable (L : Submodule ℤ (Fin 1 → ℝ))
def dKc (x : V2) :
    lY (Fin 2) (Fin 1) L := (x, 0)
end PoincareMT.aY
end
section
open Set Geometry AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
open dO
open Classical in
theorem ab7T
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (sign : Finset E → ZMod 2)
    (hcancel : ∀ t ∈ K.faces, t.card = 3 → ∀ u ∈ K.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    {v a b : E} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (ha : {v, a} ∈ K.faces) (hb : {v, b} ∈ K.faces)
    (ace : IsConnected (K.link v).space)
    (t u : Finset E)
    (ab7V : ∀ q ∈ K.faces, q.card = 3 → {v, a} ⊆ q → q = t)
    (ab7W : ∀ q ∈ K.faces, q.card = 3 → {v, b} ⊆ q → q = u) :
    (sign t + aSr number t v a) +
      (sign u + aSr number u v b) = 1 := by
  classical
  have haL : a ∈ (K.link v).vertices := by
    refine ⟨K.down_closed ha (by simp) (by simp), ?_, ha⟩
    simpa only [Finset.mem_singleton] using hva
  have hbL : b ∈ (K.link v).vertices := by
    refine ⟨K.down_closed hb (by simp) (by simp), ?_, hb⟩
    simpa only [Finset.mem_singleton] using hvb
  have hKL := K.bGT hK v
  obtain ⟨n, p, hn, hp0, hpn, hpi, _, hpe⟩ :=
    q3M (K.link v) hKL (K.link v).space ∅
      ((K.link v).adC hKL).isClosed isClosed_empty
      (union_empty _) (by simp) ace.isPreconnected haL hbL
      ((K.link v).vertices_subset_space haL) ((K.link v).vertices_subset_space hbL) hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  have hpv (k : ℕ) (hk : k ≤ m + 1) : p k ∈ (K.link v).vertices := by
    rcases hk.eq_or_lt with rfl | hk
    · rw [hpn]
      exact hbL
    · exact (K.link v).down_closed (hpe k hk).1 (by simp) (by simp)
  have hvp (k : ℕ) (hk : k ≤ m + 1) : v ≠ p k := by
    intro h
    exact (hpv k hk).2.1 (Finset.mem_singleton.mpr h)
  have hpp (k : ℕ) (hk : k ≤ m) : p k ≠ p (k + 1) := by
    intro h
    have hi := hpi ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ h
    omega
  let tri (k : ℕ) : Finset E := {v, p k, p (k + 1)}
  have htri (k : ℕ) (hk : k ≤ m) : tri k ∈ K.faces ∧ (tri k).card = 3 := by
    refine ⟨(hpe k (by omega)).1.2.2, ?_⟩
    simp [tri, hvp k (by omega), hvp (k + 1) (by omega), hpp k hk]
  have ae0 (k : ℕ) (hk : k ≤ m) : number v ≠ number (p k) ∧
      number v ≠ number (p (k + 1)) ∧ number (p k) ≠ number (p (k + 1)) := by
    have hv : v ∈ K.vertices := K.down_closed (htri k hk).1 (by simp [tri]) (by simp)
    have hk0 : p k ∈ K.vertices := K.down_closed (htri k hk).1 (by simp [tri]) (by simp)
    have hk1 : p (k + 1) ∈ K.vertices := K.down_closed (htri k hk).1 (by simp [tri]) (by simp)
    exact ⟨fun h => hvp k (by omega) (aBt hv hk0 h),
      fun h => hvp (k + 1) (by omega) (aBt hv hk1 h),
      fun h => hpp k hk (aBt hk0 hk1 h)⟩
  have mD (k : ℕ) (hk : k < m) :
      (sign (tri k) + aqM number (tri k) {v, p (k + 1)}) +
        (sign (tri (k + 1)) + aqM number (tri (k + 1)) {v, p (k + 1)}) = 1 := by
    have hne : tri k ≠ tri (k + 1) := by
      intro heq
      have hp : p k ∈ tri (k + 1) := heq ▸ (by simp [tri])
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hp | hp | hp
      · exact hvp k (by omega) hp.symm
      · exact hpp k (by omega) hp
      · have hi := hpi ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ hp
        omega
    exact hcancel _ (htri k (by omega)).1 (htri k (by omega)).2
      _ (htri (k + 1) (by omega)).1 (htri (k + 1) (by omega)).2 hne
      _ (by simp [hvp (k + 1) (by omega)]) (by simp [tri]) (by simp [tri])
  have ht : tri 0 = t := ab7V _ (htri 0 (by omega)).1
    (htri 0 (by omega)).2 (by simp [tri, hp0])
  have hu : tri m = u := ab7W _ (htri m le_rfl).1
    (htri m le_rfl).2 (by simp [tri, hpn])
  have h := q3I number v p tri (fun k => sign (tri k)) m
    (fun _ _ => rfl) ae0 mD
  simpa only [ht, hu, hp0, hpn] using h
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace Geometry
theorem e5.ab6M
    {E F G X ι : Type*}
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [Qb G] [Qc ℝ G] [FiniteDimensional ℝ G]
    [Qd X] {e : ι → Qa X F}
    {f : E → X} {S : Set E} (hf : e5 e f S)
    (Q : Qa X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz F)
    {g : G → E} {U : Set G} (hg : k7 g U)
    (hgS : MapsTo g U S) (himage : MapsTo (f ∘ g) U Q.source) :
    k7 (Q ∘ f ∘ g) U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hgK⟩ := hg x hx
  have hcomp := hf.afH K hK
    (hgK.afb hK) (fun y hy => hgS (hKU hy))
  have hfinite := hcomp.c4F K hK Q hQ
    (fun y hy => himage (hKU hy))
  obtain ⟨J, hJ, hJK, hJF⟩ := hfinite
  exact ⟨J, hJ, hJK.symm ▸ hxK, hJK.subset.trans hKU, hJF⟩
end Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
private theorem j3.rsO
    {X ι : Type*} [Qd X]
    {e : ι → Qa X V3} {N : Set X}
    (he : j3 e N) (x : frontier N) :
    ∃ (B : Qa X V3) (a : V2 →ᴬ[ℝ] V3)
      (r : V3 →ᴬ[ℝ] V2) (q : Qa (frontier N) V2),
      x ∈ q.source ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      q.source = Subtype.val ⁻¹' B.source ∧ q.target = a ⁻¹' B.target ∧
      (∀ y : frontier N, q y = r (B y)) ∧
      ∀ z ∈ q.target, (q.symm z : X) = B.symm (a z) := by
  obtain ⟨ell, v, B, hv, hxB, _, hB, kF⟩ := he.halfspace x x.property
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro hz
    have h := hv
    change ell.toAffineMap.linear v = 1 at h
    rw [hz, LinearMap.zero_apply] at h
    exact zero_ne_one h
  obtain ⟨a, r, hra, har, haz⟩ :=
    ell.toAffineMap.ccX (F := V2) hell (by simp)
  obtain ⟨q, hqs, hqt, hq, hqi⟩ := B.ftk ell
    (B.aN7 ell hell kF) a r hra har haz x
  exact ⟨B, a, r, q, hqs.symm ▸ hxB, hB, hqs, hqt, hq, hqi⟩
theorem rsP
    {E X Y ι κ : Type*}
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qd X] [Qd Y]
    {e : ι → Qa X V3}
    {d : κ → Qa Y V3} {N : Set X} {M : Set Y}
    (he : j3 e N) (hd : j3 d M)
    {S : Set E} (H : S ≃ₜ frontier N)
    (j : E → X) (hj : e5 e j S)
    (aOM : ∀ z : S, j z = (H z : X))
    (k : E → Y) (hk : e5 d k S)
    (b : C(frontier N, frontier M))
    (aCY : ∀ z : S, k z = (b (H z) : Y))
    (hinj : IsLocallyInjective b) : IsLocalHomeomorph b := by
  classical
  intro x
  obtain ⟨V, hV, hxV, iRJ⟩ := hinj x
  obtain ⟨B, a, r, q, hxq, hB, hqs, hqt, hq, hqi⟩ :=
    he.rsO x
  obtain ⟨C, a', r', q', hbxq, hC, iNT, _, hq', _⟩ :=
    hd.rsO (b x)
  let W := V ∩ b ⁻¹' q'.source
  have hW : IsOpen W := hV.inter (q'.open_source.preimage b.continuous)
  let U := q.target ∩ q.symm ⁻¹' W
  have hU : IsOpen U := q.symm.continuousOn.isOpen_inter_preimage q.open_target hW
  have hxU : q x ∈ U := ⟨q.map_source hxq, by
    change q.symm (q x) ∈ W
    rw [q.left_inv hxq]
    exact ⟨hxV, hbxq⟩⟩
  let inv : V2 → E := fun z => H.symm (q.symm z)
  have hinv : Qj inv q.target :=
    (continuous_subtype_val.comp H.symm.continuous).comp_continuousOn q.symm.continuousOn
  have eZc : InjOn j S := by
    intro z hz w hw hzw
    have hH : H ⟨z, hz⟩ = H ⟨w, hw⟩ := Subtype.ext
      ((aOM ⟨z, hz⟩).symm.trans (hzw.trans (aOM ⟨w, hw⟩)))
    exact congrArg Subtype.val (H.injective hH)
  have ab6O : ∀ i, B.symm.trans (e i) ∈ jz V3 := by
    intro i
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using (jz V3).symm (hB i)
  have gdu (z : V2) : j (inv z) = (q.symm z : X) := by
    rw [show inv z = (H.symm (q.symm z) : E) from rfl,
      aOM, H.apply_symm_apply]
  have ab6P : k7 inv q.target :=
    hj.gRy eZc B ab6O
      (adV a q.open_target) hinv
      (fun z _ => (H.symm (q.symm z)).property)
      (fun z hz => by simpa only [hqt, mem_preimage] using hz)
      (fun z hz => (gdu z).trans (hqi z hz))
  have rsQ (z : V2) : k (inv z) = (b (q.symm z) : Y) := by
    change k (H.symm (q.symm z)) = _
    rw [aCY, H.apply_symm_apply]
  have jU : k7 (C ∘ k ∘ inv) U :=
    hk.ab6M C hC
      (ab6P.mono hU inter_subset_left)
      (fun z _ => (H.symm (q.symm z)).property) (by
        intro z hz
        change k (inv z) ∈ C.source
        rw [rsQ z]
        simpa only [iNT, mem_preimage] using hz.2.2)
  have aAt := ((adV r' isOpen_univ).comp jU).mono hU
    (fun z hz => ⟨hz, mem_univ _⟩)
  have hlocal : k7 (q' ∘ b ∘ q.symm) U := aAt.congr (by
    intro z hz
    change r' (C (k (inv z))) = q' (b (q.symm z))
    rw [rsQ z, hq'])
  have ejQ : InjOn (q' ∘ b ∘ q.symm) U := by
    intro z hz w hw hzw
    apply q.symm.injOn hz.1 hw.1
    exact iRJ hz.2.1 hw.2.1 (q'.injOn hz.2.2 hw.2.2 hzw)
  have hLH : IsLocalHomeomorphOn (q' ∘ b ∘ q.symm) U :=
    hlocal.rsR rfl (by
      intro z
      exact ⟨univ, isOpen_univ, mem_univ _, fun y _ w _ heq =>
        Subtype.ext (ejQ y.property w.property heq)⟩)
  have hbq : IsLocalHomeomorphOn (b ∘ q.symm) U :=
    hLH.of_comp_left
      ((IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn q').mono (by
        rintro _ ⟨z, hz, rfl⟩
        exact hz.2.2))
      (fun z hz => b.continuous.continuousAt.comp
        (q.symm.continuousAt hz.1))
  have hb := hbq.of_comp_right
    ((IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn q.symm).mono inter_subset_left)
  exact hb x ⟨q x, hxU, q.left_inv hxq⟩
theorem ab5X
    {E X Y ι κ : Type*}
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qd X] [Qd Y] [T2Space X] [T2Space Y]
    {e : ι → Qa X V3}
    {d : κ → Qa Y V3} {N : Set X} {M : Set Y}
    (he : j3 e N) (hd : j3 d M) (hN : Qe N)
    {S : Set E} (H : S ≃ₜ frontier N)
    (j : E → X) (hj : e5 e j S)
    (aOM : ∀ z : S, j z = (H z : X))
    (k : E → Y) (hk : e5 d k S)
    (b : C(frontier N, frontier M))
    (aCY : ∀ z : S, k z = (b (H z) : Y))
    (hinj : IsLocallyInjective b) : IsCoveringMap b := by
  let : CompactSpace (frontier N) := isCompact_iff_compactSpace.mp
    (hN.of_isClosed_subset isClosed_frontier he.closed.frontier_subset)
  exact isLocalHomeomorph_iff_isCoveringMap.mp
    (rsP he hd H j hj aOM k hk b aCY hinj)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
theorem acpN
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {d r C : Set E} (hd : c8 (ℝ × ℝ) d r)
    (hC : Qe C) (hCd : C ⊆ d \ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : E → ℝ) (Q : Set E), fF w d ∧
      Qe Q ∧ Q ⊆ d \ r ∧ C ⊆ Q ∧
      (∀ x ∈ d, 0 ≤ w x ∧ w x ≤ ε) ∧
      (∀ x ∈ C, 0 < w x) ∧ (∀ x ∈ d \ Q, w x = 0) := by
  obtain ⟨avx,aZf,hzero,p,hp,hmax,hbound⟩ := hd.acpO
  have hpos (x : E) (hx : x ∈ C) : 0 < avx x := by
    have hx' := hCd hx
    exact lt_of_le_of_ne (hzero x hx'.1).1
      (Ne.symm (fun hz => hx'.2 ((hzero x hx'.1).2.mp hz)))
  obtain ⟨a,ha,hmin⟩ := hC.exists_forall_le'
    (aZf.continuousOn.mono (fun _ hx => (hCd hx).1)) hpos
  let c := min (a / 2) (1 / 6 : ℝ)
  have hc : 0 < c := lt_min (half_pos ha) (by norm_num)
  have hca : c < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  let Q := {x ∈ d | c ≤ avx x}
  have hQ : Qe Q := by
    exact hd.isCompact.of_isClosed_subset
      (aZf.continuousOn.preimage_isClosed_of_isClosed hd.isCompact.isClosed isClosed_Ici)
      inter_subset_left
  have hQd : Q ⊆ d \ r := by
    intro x hx
    refine ⟨hx.1,?_⟩
    intro hxr
    have hz := (hzero x hx.1).2.mpr hxr
    have hh := hx.2
    rw [hz] at hh
    exact (not_le_of_gt hc) hh
  have hCQ : C ⊆ Q := fun x hx => ⟨(hCd hx).1,hca.le.trans (hmin x hx)⟩
  let w : E → ℝ := fun x => ε * max 0 (avx x - c)
  let shift : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ c
  have hw : fF w d :=
    ((aZf.postcomp shift).cdm.postcomp
      (ε • ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
  refine ⟨w,Q,hw,hQ,hQd,hCQ,?_,?_,?_⟩
  · intro x hx
    have j4 : max 0 (avx x - c) ≤ 1 := by
      apply max_le (by norm_num)
      linarith [(hbound x hx).1]
    exact ⟨mul_nonneg hε.le (le_max_left _ _),
      (mul_le_mul_of_nonneg_left j4 hε.le).trans_eq (mul_one _)⟩
  · intro x hx
    exact mul_pos hε (lt_max_of_lt_right (sub_pos.mpr (hca.trans_le (hmin x hx))))
  · intro x hx
    have hlt : avx x < c := lt_of_not_ge (fun hh => hx.2 ⟨hx.1,hh⟩)
    change ε * max 0 (avx x - c) = 0
    rw [max_eq_left (sub_nonpos.mpr hlt.le),mul_zero]
end PoincareMT.aY.dO.Annuli
end
section
open Set
namespace Geometry
theorem e5.acqY
    {E F V X ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qb V] [Qc ℝ V]
    [FiniteDimensional ℝ V] [Qd X] [T2Space X]
    {e : ι → Qa X V}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    {f : E → X} {g : F → X}
    (hf : e5 e f K.space) (hg : e5 e g L.space) :
    ∃ P : SimplicialComplex ℝ (E × F), P.faces.Finite ∧
      P.space = {z | z.1 ∈ K.space ∧ z.2 ∈ L.space ∧ f z.1 = g z.2} := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  let : CompactSpace L.space := isCompact_iff_compactSpace.mp (L.adC hL)
  let B : Set (K.space × L.space) := {z | f z.1 = g z.2}
  have hB : Qe B := (isClosed_eq
    (hf.continuousOn.domRestrict.comp continuous_fst)
    (hg.continuousOn.domRestrict.comp continuous_snd)).isCompact
  choose P W hP hW hzW hPB hWP using fun z : B =>
    hf.acq0 he K L hK hL hg z.val.1 z.val.2 z.property
  obtain ⟨T, hT⟩ := hB.elim_finite_subcover W hW
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzW ⟨z, hz⟩⟩)
  obtain ⟨J, hJ, hJs, _⟩ := SimplicialComplex.bcW
    (fun z : T => P z) (fun z => hP z)
  refine ⟨J, hJ, hJs.trans ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    exact hPB a ha
  · intro hz
    let pair : K.space × L.space := (⟨z.1, hz.1⟩, ⟨z.2, hz.2.1⟩)
    have hpair : pair ∈ B := hz.2.2
    obtain ⟨a, haT, hpa⟩ := mem_iUnion₂.mp (hT hpair)
    exact mem_iUnion.mpr ⟨⟨a, haT⟩, hWP a pair hpa hz.2.2⟩
end Geometry
end
