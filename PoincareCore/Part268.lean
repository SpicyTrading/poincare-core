/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Connected.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension
import PoincareCore.Part264
import PoincareCore.Part263
import PoincareCore.Part265
import PoincareCore.Part266
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => EuclideanSpace
local notation:max "Qg" => ContMDiff
local notation:max "Qh" => IsCompact
local notation:max "Qi" => ChartedSpace
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => IsManifold
local notation:max "Ql" => Diffeomorph
local notation:max "Qm" => ContDiffOn
local notation:max "Qn" => MeasurableSpace
local notation:max "Qo" => HasDerivAt
local notation:max "Qp" => Continuous
local notation:max "Qq" => HasCompactSupport
local notation:max "Qr" => TangentSpace
local notation:max "Qs" => IntervalIntegrable
local notation:max "Qt" => DecidableEq
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
open Set Filter MeasureTheory
open scoped ContDiff Topology intervalIntegral
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (gKo)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (f0i)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {E : Type*} [Qb E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
private noncomputable local instance : Qb (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance : Qe ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance : Qb (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance : Qe ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance : Qb (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance : Qe ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem ynY {a b : ℝ} (hab : a < b)
    {S : Set E} (hS : IsOpen S)
    (B : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (V : ℝ × E → ℝ)
    (DB : ℝ × E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (DV : ℝ × E → E →L[ℝ] ℝ)
    (hB : Qm ℝ ∞ B (Icc a b ×ˢ S)) (hV : Qj V (Icc a b ×ˢ S))
    (hDB : Qm ℝ ∞ DB (Icc a b ×ˢ S)) (hDV : Qm ℝ ∞ DV (Icc a b ×ˢ S))
    (hBd : ∀ z ∈ Icc a b ×ˢ S, HasFDerivAt (fun x => B (z.1, x)) (DB z) z.2)
    (hVd : ∀ z ∈ Icc a b ×ˢ S, HasFDerivAt (fun x => V (z.1, x)) (DV z) z.2)
    (hsym : ∀ z ∈ Icc a b ×ˢ S, ∀ v w : E, B z v w = B z w v)
    (hpos : ∀ z ∈ Icc a b ×ˢ S, ∀ v : E, v ≠ 0 → 0 < B z v v)
    (u : ℝ → E) (hu : Qj u (Icc a b)) (hmem : MapsTo u (Icc a b) S)
    (w : M08.axc E a b)
    (anz : ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, w r)
    (hmin : ∀ eta : ℝ → E, ContDiff ℝ ∞ eta → tsupport eta ⊆ Ioo a b →
      IsLocalMin (fun e : ℝ => ∫ s in a..b,
        B (s, u s + e • eta s) (w s + e • deriv eta s) (w s + e • deriv eta s) / 2 +
          V (s, u s + e • eta s)) 0) :
    Qm ℝ ∞ u (Icc a b) := by
  have hreg := yon hab hS B V DB DV hB.continuousOn hV
    hDB.continuousOn hDV.continuousOn hBd hVd hsym hpos u hu hmem w anz hmin
  have aev : (w : ℝ → E) =ᵐ[volume.restrict (Icc a b)] derivWithin u (Icc a b) := by
    filter_upwards [M08.gKo hab.le u w anz,
      ae_restrict_mem measurableSet_Icc] with s hs yoo
    exact (hs.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab s yoo)).symm
  apply (ODE.oZO hab B V DB DV hB hV hDB hDV
    hBd hVd hsym hpos u hreg hmem ?_).1
  intro eta jh hsupp
  obtain ⟨K, _, huK, hKS⟩ := exists_compact_between
    (isCompact_Icc.image_of_continuousOn hu) hS hmem.image_subset
  obtain ⟨delta, hdelta, _, hshift⟩ :=
    M08.f0i u eta hu jh.continuous.continuousOn huK
  refine ⟨delta, hdelta, fun s hs e he => hKS (hshift e (abs_lt.mpr he) hs), ?_⟩
  have heq (e : ℝ) :
      (∫ s in a..b, B (s, u s + e • eta s)
        (derivWithin u (Icc a b) s + e • deriv eta s)
        (derivWithin u (Icc a b) s + e • deriv eta s) / 2 + V (s, u s + e • eta s)) =
      ∫ s in a..b, B (s, u s + e • eta s)
        (w s + e • deriv eta s) (w s + e • deriv eta s) / 2 + V (s, u s + e • eta s) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hab.le]
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) aev] with s hs
    rw [hs]
  simpa only [heq] using hmin eta jh hsupp
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.M08
export PoincareMT.acL (apu)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (drd)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (bX3)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {M : Type u} [Qc M]
  [Qi (Qf ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M] [T3Space M]
omit [T3Space M] in
theorem l9c (g : RiemannianMetric n M)
    {gamma : ℝ → M} {a b mu : ℝ} (hab : a ≤ b) (hmu : 0 < mu)
    (l7 : Qd 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma (Ioo a b))
    (density : ℝ → ℝ) (hint : Qs density volume a b)
    (hbound : ∀ t ∈ Ioo a b, mu * M08.apu g gamma t ≤ density t) :
    Qs (M08.apu g gamma) volume a b ∧
      mu * (∫ t in a..b, M08.apu g gamma t) ≤ ∫ t in a..b, density t := by
  have hmeas : AEStronglyMeasurable (M08.apu g gamma)
      (volume.restrict (uIoc a b)) := by
    rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
    have hcont := M08.drd g isOpen_Ioo l7
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have zQ : Qs (M08.apu g gamma) volume a b := by
    apply (hint.const_mul mu⁻¹).mono_fun' hmeas
    rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (M08.bX3 g gamma t)]
    have h := mul_le_mul_of_nonneg_left (hbound t ht) (inv_nonneg.mpr hmu.le)
    simpa only [← mul_assoc, inv_mul_cancel₀ hmu.ne', one_mul] using h
  refine ⟨zQ, ?_⟩
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hab (zQ.const_mul mu) hint hbound
  rwa [intervalIntegral.integral_const_mul] at h
omit [T3Space M] in
theorem yjw (g : RiemannianMetric n M)
    {center x y : M} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ g.ball center (R / 2)) (hy : y ∉ g.ball center R) :
    ENNReal.ofReal (R / 2) ≤ g.edist x y := by
  let : Bundle.RiemannianBundle (Qr (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have o9 : ENNReal.ofReal R ≤ g.edist center y := le_of_not_gt hy
  by_contra hnot
  have hinner : g.edist center x < ENNReal.ofReal (R / 2) := hx
  have tO : g.edist x y < ENNReal.ofReal (R / 2) := lt_of_not_ge hnot
  have hsum : g.edist center x + g.edist x y < ENNReal.ofReal R := by
    have h := ENNReal.add_lt_add hinner tO
    simpa only [← ENNReal.ofReal_add (p := R / 2) (q := R / 2)
      (by positivity) (by positivity),
      add_halves] using h
  exact (not_lt_of_ge o9) ((Manifold.riemannianEDist_triangle (I := 𝓡 n)
    (x := center) (y := x) (z := y)).trans_lt hsum)
private theorem yjx (g : RiemannianMetric n M)
    {gamma : ℝ → M} {a b mu A h : ℝ} (hab : a < b)
    (hmu : 0 < mu) (hA : 0 < A) (hh : 0 < h) (a1V : b - a ≤ h ^ 2)
    (hcont : Qj gamma (Icc a b))
    (l7 : Qd 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma (Ioo a b))
    (density : ℝ → ℝ) (hint : Qs density volume a b)
    (hbound : ∀ t ∈ Ioo a b, mu * M08.apu g gamma t ≤ density t)
    (hsep : ENNReal.ofReal (A * h / 2) ≤ g.edist (gamma a) (gamma b)) :
    mu * A ^ 2 / 4 ≤ ∫ t in a..b, density t := by
  obtain ⟨zQ, afT⟩ :=
    l9c g hab.le hmu l7 density hint hbound
  have azo := pYD g hab (by positivity)
    hcont l7 zQ hsep
  have hE : 0 ≤ ∫ t in a..b, M08.apu g gamma t :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => M08.bX3 g gamma t)
  have jg : h ^ 2 * (mu * A ^ 2 / 4) ≤ h ^ 2 * ∫ t in a..b, density t := by
    calc
      _ = mu * (A * h / 2) ^ 2 := by ring
      _ ≤ mu * ((b - a) * ∫ t in a..b, M08.apu g gamma t) :=
        mul_le_mul_of_nonneg_left azo hmu.le
      _ ≤ mu * (h ^ 2 * ∫ t in a..b, M08.apu g gamma t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a1V hE) hmu.le
      _ = h ^ 2 * (mu * ∫ t in a..b, M08.apu g gamma t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left afT (sq_nonneg h)
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hh)).mp jg
theorem yjr (g : RiemannianMetric n M)
    {gamma : ℝ → M} {a b mu A h : ℝ} (hab : a < b)
    (hmu : 0 < mu) (hA : 0 < A) (hh : 0 < h) (a1V : b - a ≤ h ^ 2)
    (hcont : Qj gamma (Icc a b))
    (l7 : Qd 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma (Ioo a b))
    (density : ℝ → ℝ) (hint : Qs density volume a b)
    (hbound : ∀ t ∈ Ioo a b, mu * M08.apu g gamma t ≤ density t)
    (center : M) (hinner : gamma b ∈ g.ball center (A * h / 2))
    (o9 : gamma a ∉ g.ball center (A * h)) :
    mu * A ^ 2 / 4 ≤ ∫ t in a..b, density t := by
  apply yjx g hab hmu hA hh a1V hcont l7 density
    hint hbound
  have hsep := yjw g (mul_pos hA hh) hinner o9
  let : Bundle.RiemannianBundle (Qr (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcomm : g.edist (gamma b) (gamma a) = g.edist (gamma a) (gamma b) :=
    Manifold.riemannianEDist_comm
  rwa [hcomm] at hsep
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.M04
export PoincareMT.aaH (aPt)
end PoincareMT.M04
namespace PoincareMT.M08
export PoincareMT.acL (apu)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
variable {F : uO.{u}} (G : boH F)
  {C : l5.{u}} {T tau d rho Q : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
theorem ymF (kB : 0 < tau) (hd : 0 < d) (jD : 0 ≤ rho)
    (hJ : J.domain = Icc (-d) 0)
    (e : abI F C (T - tau) 1 J.domain U)
    (hI : (ap5 (T - tau) 1 e.iO J).domain ⊆ F.interval)
    (gSource : RiemannianMetric 3 C.carrier)
    (d7 : ∀ s hs (x : U) (v : Qr (𝓡 3) x.val),
      e.abL s hs x.val v v ≤ 2 * gSource.inner x.val v v)
    (hscalar : ∀ s hs (x : U),
      afA G.toacL.wC (e.aaF s hs x.val) ≤ Q)
    (alpha : ℝ → C.carrier) (aal : Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 alpha)
    (hsource : MapsTo alpha (Icc (0 : ℝ) 1) U)
    (oM : ∀ s ∈ Icc (0 : ℝ) 1, M04.aPt gSource alpha s ≤ 2 * rho) :
    ∃ beta : ℝ → G.toacL.Point,
      Qd 𝓘(ℝ, ℝ) (gI 3) 1 beta
        (Icc (Real.sqrt tau) (Real.sqrt (tau + d))) ∧
      (∀ s ∈ Icc (Real.sqrt tau) (Real.sqrt (tau + d)),
        G.toacL.e9.rW (beta s) = T - s ^ 2) ∧
      (∀ hzero : 0 ∈ J.domain,
        beta (Real.sqrt tau) = e.aaF 0 hzero (alpha 0)) ∧
      (∀ hleft : -d ∈ J.domain,
        beta (Real.sqrt (tau + d)) = e.aaF (-d) hleft (alpha 1)) ∧
      ∀ s ∈ Ioo (Real.sqrt tau) (Real.sqrt (tau + d)),
        k6.a4q G.toacL beta
          (Icc (Real.sqrt tau) (Real.sqrt (tau + d))) s ≤
            2 * s ^ 2 * (Q + 8 * rho ^ 2 / d ^ 2) := by
  classical
  let K := Icc (Real.sqrt tau) (Real.sqrt (tau + d))
  have htd : 0 < tau + d := add_pos kB hd
  have horder : Real.sqrt tau < Real.sqrt (tau + d) :=
    Real.sqrt_lt_sqrt kB.le (lt_add_of_pos_right _ hd)
  have hsq (s : ℝ) (hs : s ∈ K) : tau ≤ s ^ 2 ∧ s ^ 2 ≤ tau + d := by
    have hs0 : 0 ≤ s := (Real.sqrt_nonneg tau).trans hs.1
    constructor
    · rw [← Real.sq_sqrt kB.le]
      exact (sq_le_sq₀ (Real.sqrt_nonneg tau) hs0).mpr hs.1
    · rw [← Real.sq_sqrt htd.le]
      exact (sq_le_sq₀ hs0 (Real.sqrt_nonneg (tau + d))).mpr hs.2
  have u7 (s : ℝ) (hs : s ∈ K) : tau - s ^ 2 ∈ J.domain := by
    rw [hJ]
    constructor <;> linarith [(hsq s hs).1, (hsq s hs).2]
  have hunit (s : ℝ) (hs : s ∈ K) : (s ^ 2 - tau) / d ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hsq s hs).1) hd.le,
      (div_le_one hd).mpr (by linarith [(hsq s hs).2])⟩
  have hzero : 0 ∈ J.domain := by rw [hJ]; exact ⟨by linarith, le_rfl⟩
  let localTime (s : ℝ) : J.domain :=
    if hs : s ∈ K then ⟨tau - s ^ 2, u7 s hs⟩ else ⟨0, hzero⟩
  let theta (s : ℝ) : (G.realization.oZ.interval
      (ap5 (T - tau) 1 e.iO J)).Point :=
    (bCH (T - tau) 1 e.iO J).symm (localTime s)
  let z (s : ℝ) : U := if hs : s ∈ K then
    ⟨alpha ((s ^ 2 - tau) / d), hsource (hunit s hs)⟩ else
    ⟨alpha 0, hsource ⟨le_rfl, zero_le_one⟩⟩
  have hlocal (s : ℝ) (hs : s ∈ K) : (localTime s).val = tau - s ^ 2 := by
    simp only [localTime, dif_pos hs]
  have pZQ (s : ℝ) (hs : s ∈ K) : (theta s).val = T - s ^ 2 := by
    change (T - tau) + (localTime s).val / 1 = _
    rw [hlocal s hs]
    ring
  have aB0 (s : ℝ) (hs : s ∈ K) : (z s).val = alpha ((s ^ 2 - tau) / d) := by
    simp only [z, dif_pos hs]
  have lX : Qd 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ theta K := by
    apply k6.eQR 𝓘(ℝ, ℝ)
      (G.realization.oZ.interval
        (ap5 (T - tau) 1 e.iO J))
    exact ((contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn).congr
      (fun s hs => pZQ s hs)
  have hq : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s : ℝ => (s ^ 2 - tau) / d) :=
    (((contDiff_id.pow 2).sub contDiff_const).div_const d).contMDiff
  have hz : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 z K := by
    have hv : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun s => (z s).val) K :=
      (aal.comp hq).contMDiffOn.congr (fun s hs => aB0 s hs)
    intro s hs
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp 𝓘(ℝ, ℝ) (𝓡 3) 1) z K s).mp (hv s hs)
  let beta (s : ℝ) := ato G.realization e (theta s, z s)
  have aam : Qd 𝓘(ℝ, ℝ) (gI 3) 1 beta K :=
    ((l9R G.realization e hI).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn
      ((lX.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).prodMk hz)
  have yA (s : ℝ) : beta s = e.aaF (localTime s).val (localTime s).property (z s).val :=
    dUR G.realization e (localTime s) (z s)
  refine ⟨beta, aam, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact (ecJ G.realization e (theta s, z s)).trans (pZQ s hs)
  · intro h0
    have hs : Real.sqrt tau ∈ K := ⟨le_rfl, horder.le⟩
    rw [yA, aB0 _ hs]
    simp only [Real.sq_sqrt kB.le, sub_self, zero_div]
    have htime : localTime (Real.sqrt tau) = ⟨0, h0⟩ :=
      Subtype.ext (by rw [hlocal _ hs, Real.sq_sqrt kB.le, sub_self])
    rw [htime]
  · intro hleft
    have hs : Real.sqrt (tau + d) ∈ K := ⟨horder.le, le_rfl⟩
    rw [yA, aB0 _ hs]
    rw [Real.sq_sqrt htd.le, add_sub_cancel_left, div_self hd.ne']
    have htime : localTime (Real.sqrt (tau + d)) = ⟨-d, hleft⟩ :=
      Subtype.ext (by rw [hlocal _ hs, Real.sq_sqrt htd.le]; ring)
    rw [htime]
  · intro s hs
    have hsK : s ∈ K := Ioo_subset_Icc_self hs
    have ymH := ((lX s hsK).contMDiffAt (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt
      (by simp)
    have ymI := ((hz s hsK).contMDiffAt (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt
      (by simp)
    have zQ := yma G e hI gSource 2
      (fun t ht x v => by simpa only [one_mul] using d7 t ht x v) theta z ymH ymI
    have pZR : (fun r => (z r).val) =ᶠ[𝓝 s] fun r => alpha ((r ^ 2 - tau) / d) := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
      exact aB0 r hr
    have afmk : M08.apu gSource (fun r => (z r).val) s ≤
        16 * rho ^ 2 * s ^ 2 / d ^ 2 := by
      unfold M08.apu jV
      dsimp only
      rw [pZR.eq_of_nhds, pZR.mfderiv_eq]
      exact ymu gSource aal jD (hunit s hsK) oM
    have etI : afA G.toacL.wC (beta s) ≤ Q := by
      rw [yA]
      exact hscalar _ _ _
    have abK := mul_le_mul_of_nonneg_left etI (by positivity : 0 ≤ 2 * s ^ 2)
    change G.toacL.e9.q8.inner (beta s)
      (k6.aEb G.toacL beta s)
      (k6.aEb G.toacL beta s) ≤
        2 * M08.apu gSource (fun r => (z r).val) s at zQ
    unfold k6.a4q k6.bcs
    rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    change 2 * s ^ 2 * afA G.toacL.wC (beta s) +
      (1 / 2 : ℝ) * G.toacL.e9.q8.inner (beta s)
        (k6.aEb G.toacL beta s)
        (k6.aEb G.toacL beta s) ≤ _
    have hbound : 2 * s ^ 2 * Q + 16 * rho ^ 2 * s ^ 2 / d ^ 2 =
        2 * s ^ 2 * (Q + 8 * rho ^ 2 / d ^ 2) := by ring
    rw [← hbound]
    linarith
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
open aDt
variable (P : kD.{0}) {g0 : k5}
  (E0 : aHV g0) (F : ao0 g0)
  (e : ahQ g0.metric)
  {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] Qf ℝ (Fin dH))
  (qA : FA 3 ≃L[ℝ] Qf ℝ (Fin dA))
  (qS : FS 3 ≃L[ℝ] Qf ℝ (Fin dS)) (p : aoG e)
include P E0
theorem wWb {T : ℝ}
    (hT : T ∈ Ico 0 F.lifetime ∩ Ico 0 1) :
    let E := dEv e qH qA qS F.flow p
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧
      (∀ i t, t ∈ Icc 0 T → E i t ≤ M) ∧
      (∀ j t, t ∈ Ioo 0 T →
        deriv (E (j + 1)) t ≤ C * (E j t + E (j + 1) t + E (j + 2) t)) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let : MeasurableSpace cZ := borel _
  let : BorelSpace cZ := ⟨rfl⟩
  intro E
  obtain ⟨S, hTS, hSF⟩ := exists_between hT.1.2
  have hS : 0 < S := hT.1.1.trans_lt hTS
  obtain ⟨B0, _hB0, hb0⟩ := F.bf1 S hS.le hSF
  let B := max 1 B0
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have kL (s) (hs : s ∈ Ico 0 S) (x) : (F.flow.connection s).iQ x ≤ B :=
    (le_abs_self _).trans ((hb0 s ⟨hs.1, hs.2.le⟩ x).trans (le_max_right _ _))
  obtain ⟨aA, MA, haA, _hMA, hA⟩ := jP5 P E0 F e
    hS hSF.le hB kL (bXN e).1 3
  obtain ⟨aB, MB, haB, _hMB, lPc⟩ := lNz e hT.2.2
    (bXN e).1 3
  obtain ⟨M, L, hM, hL, acg⟩ := lNI
    (aoG e) (aj6 e) qH qA qS
    ((c2D e).1.of_le (by simp)) (bXN e).1
    (cBY e) haA haB MA MB
  have hj (j : ℕ) : -3 < (j : ℝ) := by have := Nat.cast_nonneg (α := ℝ) j; linarith
  have hclosed (t) (ht : t ∈ Icc 0 T) : t ∈ Ico 0 S := ⟨ht.1, ht.2.trans_lt hTS⟩
  have agh (t) (ht : t ∈ Icc 0 T) : t ∈ Ico 0 F.lifetime ∩ Ico 0 1 :=
    ⟨⟨ht.1, ht.2.trans_lt hT.1.2⟩, ⟨ht.1, ht.2.trans_lt hT.2.2⟩⟩
  have hinterior (t) (ht : t ∈ Ioo 0 T) : t ∈ interior (Ico 0 F.lifetime ∩ Ico 0 1) := by
    rw [interior_inter, interior_Ico, interior_Ico]
    exact ⟨⟨ht.1, ht.2.trans hT.1.2⟩, ⟨ht.1, ht.2.trans hT.2.2⟩⟩
  obtain ⟨hvalue, apU⟩ := acg (K := Icc 0 T)
    (fun j : ℕ => bhG e F.flow j (hj j)) (fun _ : ℕ => ebF e) p
    (fun j t ht x hx => hA j (hj j) t (hclosed t ht) p x hx
      (cBY e hx))
    (fun _ t ht x hx => lPc t ht p x hx (cBY e hx))
  obtain ⟨C, hC, hsupport⟩ := wVy e qH qA qS
  refine ⟨M, L * C, hM, mul_nonneg hL hC,
    fun i t ht => hvalue i t ht (agh t ht), ?_⟩
  intro j t ht
  let D := pvi e qH qA qS F.flow p
  calc
    _ ≤ L * D (j + 1) t := apU (j + 1) t ⟨ht.1.le, ht.2.le⟩ (hinterior t ht)
    _ ≤ L * (C * (E j t + E (j + 1) t + E (j + 2) t)) :=
      mul_le_mul_of_nonneg_left
        (hsupport F.flow p (agh t ⟨ht.1.le, ht.2.le⟩) j) hL
    _ = _ := (mul_assoc _ _ _).symm
theorem wWc {T : ℝ}
    (hT : T ∈ Ico 0 F.lifetime ∩ Ico 0 1) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ ∀ j t, t ∈ Icc 0 T →
      dEv e qH qA qS F.flow p (j + 1) t ≤
        M * (1 / 2 : ℝ) ^ (j + 1) * Real.exp (9 * C * t) := by
  obtain ⟨M, C, hM, hC, hvalue, apU⟩ :=
    wWb P E0 F e qH qA qS p hT
  have agh (t) (ht : t ∈ Icc 0 T) : t ∈ Ico 0 F.lifetime ∩ Ico 0 1 :=
    ⟨⟨ht.1, ht.2.trans_lt hT.1.2⟩, ⟨ht.1, ht.2.trans_lt hT.2.2⟩⟩
  have hinterior (t) (ht : t ∈ Ioo 0 T) : t ∈ interior (Ico 0 F.lifetime ∩ Ico 0 1) := by
    rw [interior_inter, interior_Ico, interior_Ico]
    exact ⟨⟨ht.1, ht.2.trans hT.1.2⟩, ⟨ht.1, ht.2.trans hT.2.2⟩⟩
  have avF := wWd hC
    (fun j => wVt e qH qA qS F.flow p
      isCompact_Icc (fun t ht => agh t ht) (j + 1))
    (fun j t ht => wVu e qH qA qS F.flow p
      (hinterior t ht) (j + 1))
    (fun j => wVv e qH qA qS F.flow p F.aPW (j + 1))
    (fun j t _ => lPa e qH qA qS F.flow p (j + 1) t)
    hvalue apU
  refine ⟨M, C, hM, hC, ?_⟩
  simpa only [sub_zero] using avF
theorem wV4 {T : ℝ}
    (hT : T ∈ Ico 0 F.lifetime ∩ Ico 0 1) :
    TendstoUniformlyOn
      (fun j => dEv e qH qA qS F.flow p (j + 1))
      (fun _ => 0) atTop (Icc 0 T) := by
  obtain ⟨M, C, hM, hC, hbound⟩ :=
    wWc P E0 F e qH qA qS p hT
  have hp : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2 : ℝ)
  have cQ : Tendsto (fun j : ℕ => M * (1 / 2 : ℝ) ^ (j + 1) * Real.exp (9 * C * T))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hp.const_mul M).mul_const (Real.exp (9 * C * T))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [cQ.eventually (gt_mem_nhds hε)] with j hj
  intro t ht
  rw [dist_comm, dist_eq_norm, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (lPa e qH qA qS F.flow p (j + 1) t)]
  apply (hbound j t ht).trans_lt
  apply lt_of_le_of_lt _ hj
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (by norm_num) hC)))
    (mul_nonneg hM (pow_nonneg (by norm_num) _))
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.nD
open aDt
theorem wZw (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F F' : ao0 g0) (e : ahQ g0.metric)
    {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {S B : ℝ} (hS : 0 < S) (hSF : S ≤ F.lifetime) (gF5 : S ≤ F'.lifetime)
    (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B)
    (b4q : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F'.flow.connection t).iQ x ≤ B)
    (p : aoG e) :
    let E := ebK e qH qA qS F.flow F'.flow p
    let D := fVV e qH qA qS F.flow F'.flow p
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧
      (∀ i t, t ∈ Ico 0 S → E i t ≤ M) ∧
      (∀ i t, t ∈ Ico 0 S → t ∈ interior (Ico 0 F.lifetime ∩ Ico 0 F'.lifetime) →
        deriv (E i) t ≤ C * D i t) := by
  let := (isOpen_univ : IsOpen (univ : Set (V 3))).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (isOpen_univ : IsOpen (univ : Set (V 3))).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let : MeasurableSpace cZ := borel _
  let : BorelSpace cZ := ⟨rfl⟩
  intro E D
  obtain ⟨ac, Mc, hac, _hMc, hc⟩ := pwD P E0 F
    hS hSF hB kL (bXN e).2 3
  obtain ⟨ac', Mc', cAX, _hMc', hc'⟩ := pwD P E0 F'
    hS gF5 hB b4q (bXN e).2 3
  obtain ⟨ae, Me, hae, _hMe, he⟩ := jP5 P E0 F e
    hS hSF hB kL (bXN e).1 3
  obtain ⟨ae', Me', wZE, _hMe', he'⟩ := jP5 P E0 F' e
    hS gF5 hB b4q (bXN e).1 3
  let pc : (univ : Set (V 3)) := ⟨0, mem_univ _⟩
  obtain ⟨Bc, Lc, hBc, hLc, hfc⟩ := lNI univ isOpen_univ
    qH qA qS ((c2D e).2.of_le (by simp))
    (bXN e).2 (subset_univ _) hac cAX Mc Mc'
  obtain ⟨hvc, hrc⟩ := hfc (K := Ico 0 S)
    (fun _ : Unit => b6Q F.flow) (fun _ : Unit => b6Q F'.flow) pc
    (fun _ t ht x hx => hc t ht pc x hx) (fun _ t ht x hx => hc' t ht pc x hx)
  obtain ⟨Be, Le, hBe, hLe, hfe⟩ := lNI
    (aoG e) (aj6 e) qH qA qS
    ((c2D e).1.of_le (by simp)) (bXN e).1
    (cBY e) hae wZE Me Me'
  have hj (j : ℕ) : -3 < (j : ℝ) := by have := Nat.cast_nonneg (α := ℝ) j; linarith
  obtain ⟨hve, hre⟩ := hfe (K := Ico 0 S)
    (fun j : ℕ => bhG e F.flow j (hj j))
    (fun j : ℕ => bhG e F'.flow j (hj j)) p
    (fun j t ht x hx => he j (hj j) t ht p x hx (cBY e hx))
    (fun j t ht x hx => he' j (hj j) t ht p x hx (cBY e hx))
  have htJ (t) (ht : t ∈ Ico 0 S) : t ∈ Ico 0 F.lifetime ∩ Ico 0 F'.lifetime :=
    ⟨⟨ht.1, ht.2.trans_le hSF⟩, ⟨ht.1, ht.2.trans_le gF5⟩⟩
  refine ⟨max Bc Be, max Lc Le, hBc.trans (le_max_left _ _),
    hLc.trans (le_max_left _ _), ?_, ?_⟩
  · intro i t ht
    cases i with
    | zero => exact (hvc () t ht (htJ t ht)).trans (le_max_left _ _)
    | succ j => exact (hve j t ht (htJ t ht)).trans (le_max_right _ _)
  · intro i t ht hi
    have hD : 0 ≤ D i t := wZf e qH qA qS F.flow F'.flow p i t
    cases i with
    | zero =>
      have hr : deriv (E 0) t ≤ Lc * D 0 t := by
        simpa only [E, D, ebK, fVV,
          lOM] using hrc () t ht hi
      exact hr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD)
    | succ j =>
      exact (hre j t ht hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hD)
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afbd :
    Qb (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbe :
    Qe ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afbf :
    Qb (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afbg :
    Qe ℝ (afh 3) := Prod.normedSpace
theorem wII (P : aqZ.{u})
    (g0 : k5) (estimate : aHV g0)
    (C : ℝ) (x u v : E)
    (ad6 : aax g0.metric.jd x ∈ bk6 C u v)
    {R0 : ℝ} (hR0 : 2 < R0) (hx : x ∈ g0.metric.ball 0 (R0 - 2)) :
    ∃ delta tau M : ℝ, 0 < delta ∧ 0 < tau ∧ 1 ≤ M ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ (a : ℝ) (ha : a ∈ F.lG) [Nonempty (F.slice a).carrier],
      ∀ (i : Fin (F.event a ha).w6) {R eta B q : ℝ}, R0 ≤ R → R < eta⁻¹ →
      0 < B → F.parameters.h a ^ 2 ≤ 1 → F.parameters.h a ^ 2 * q ≤ 1 →
      ∀ Q : azy F.n5
        ((F.event a ha).ah7 i).output ((F.event a ha).ah7 i).metric
        ((F.event a ha).ah7 i).tip (((F.event a ha).vP i).b9.scale) eta,
      eta ≤ delta →
      (∀ r : ℝ, 0 < r → r ≤ eta⁻¹ → Q.map '' F.n5.metric.ball 0 r =
        ((F.event a ha).ah7 i).metric.ball ((F.event a ha).ah7 i).tip
          (((F.event a ha).vP i).b9.scale * r)) →
      ∀ e : rJ F (F.slice a) a ((F.parameters.h a)⁻¹ ^ 2) (Ico 0 B)
        ((F.metric a).ball ((F.event a ha).caps i).tip (F.parameters.h a * R)),
      (∀ h y, y ∈ (F.metric a).ball ((F.event a ha).caps i).tip (F.parameters.h a * R) →
        HEq (e.forward 0 h y) y) →
      (∀ s (_hs : s ∈ Ico (0 : ℝ) B),
        ∀ y : (F.slice (a + s / ((F.parameters.h a)⁻¹ ^ 2))).carrier,
        q ≤ (F.connection (a + s / ((F.parameters.h a)⁻¹ ^ 2))).aF y →
        ajR F (a + s / ((F.parameters.h a)⁻¹ ^ 2)) y
          F.parameters.epsilon C) → ai7 F →
      ∃ f : PartialDiffeomorph (𝓡 3) (𝓡 3) E (F.slice a).carrier ∞,
        f.source = F.n5.metric.ball 0 R ∧
        f.target = (F.metric a).ball ((F.event a ha).caps i).tip (F.parameters.h a * R) ∧
        (∀ y, f y = (F.event a ha).atJ i (Q.map y)) ∧
        ∃ G : a6X e f,
        ∃ p : (⟨f.target, f.open_target⟩ : Opens (F.slice a).carrier),
        ∀ T : ℝ, 0 < T → T < B → T ≤ tau →
          (∀ s ∈ Icc (0 : ℝ) T,
            aax ((G.flow.metric s).c7 (atK f p)) x ∈
              bk6 C u v) ∧
          (∀ s ∈ Icc (0 : ℝ) T, ∀ y,
            (G.flow.connection s).aF y ≤ 2 * M ∧
            (G.flow.connection s).iQ y ≤ 13 * max (2 * M) (Real.exp 4)) := by
  let K := {y : E | g0.metric.edist 0 y ≤ ENNReal.ofReal R0}
  have hK : Qh K := M36.byJ g0 (by linarith)
  obtain ⟨dB, alpha, Z, K0, hdB, aal, hZ, hK0, hbounds⟩ :=
    lMk.{u, u} g0 hK 2
  obtain ⟨M, hM, hscalar⟩ := pqE.{u, u} estimate
  let J := aax g0.metric.jd x
  obtain ⟨dJ, tau, hdJ, kB, hstop⟩ :=
    wJ6 P C u v (model := {J}) isCompact_singleton
      (by intro z hz; obtain rfl : z = J := hz; exact ad6)
      (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hK0)
      (H := 1) (r := 1) zero_lt_one zero_lt_one aal (zero_le_one.trans hZ) hZ
  obtain ⟨d2, hd2, iJ⟩ := lLR.{u} g0 hK hdJ
  refine ⟨min dB (min d2 (1 / 4)), min 1 tau, M,
    lt_min hdB (lt_min hd2 (by norm_num)), lt_min zero_lt_one kB, hM, ?_⟩
  intro F hg0 a ha _ i R eta B q hR b2b hB cQ hq Q jh ahJ e z5
    ae8 ab5
  subst g0
  have aja : 0 < R := by linarith
  have hh := F.parameters.h_pos a (F.ao7 (F.aiI ha))
  have jg : 0 < (F.parameters.h a)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hh)
  let g := aEY (F.metric a) ((F.parameters.h a)⁻¹ ^ 2) jg
  have hg (y) (w z) : g.inner y w z = (F.parameters.h a)⁻¹ ^ 2 *
      (F.metric a).inner y w z := rfl
  obtain ⟨f, bq6, aEP, ebm, wJ7⟩ :=
    jNK F a ha i aja b2b Q (ahJ R aja b2b.le)
  have hU : IsOpen ((F.metric a).ball ((F.event a ha).caps i).tip (F.parameters.h a * R)) :=
    ebm ▸ f.open_target
  have hfU : f.target ⊆ (F.metric a).ball ((F.event a ha).caps i).tip
      (F.parameters.h a * R) := le_of_eq ebm
  obtain ⟨G⟩ := jNH P ab5 e hU hB f hfU
  let W := F.n5.metric.ball 0 R0
  let V := F.n5.metric.ball 0 (R0 - 2)
  have hW : IsOpen W := by
    dsimp [W]
    rw [M36.bf2 F.n5 (by linarith : 0 < R0)]
    exact Metric.isOpen_ball
  have hV : IsOpen V := by
    dsimp [V]
    rw [M36.bf2 F.n5 (by linarith : 0 < R0 - 2)]
    exact Metric.isOpen_ball
  have hVW : V ⊆ W := fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hWf : W ⊆ f.source := by
    rw [bq6]
    exact fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal hR)
  let p : (⟨f.target, f.open_target⟩ : Opens (F.slice a).carrier) :=
    ⟨f x, f.map_source (hWf (hVW hx))⟩
  let c := ebj (eTI f p) hW hWf
  have hfQ : f.source ⊆ F.n5.metric.ball 0 eta⁻¹ := by
    rw [bq6]
    exact fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal b2b.le)
  have ace : EqOn ((G.flow.metric 0).c7 (atK f p))
      Q.a0U f.source := by
    intro y hy
    exact (G.iqW ⟨le_rfl, hB⟩ hfU z5 g hg p hy).trans
      (gEY F a ha i Q g hg f.open_source hfQ
        (fun z _ => aEP z) hy)
  let N : l5.{u} :=
    ⟨(⟨f.target, f.open_target⟩ : Opens (F.slice a).carrier), inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  have hWK : W ⊆ K := by
    intro y hy
    change F.n5.metric.edist 0 y ≤ ENNReal.ofReal R0
    exact hy.le
  obtain ⟨qO, kq, _⟩ := hbounds _ _ _ _ _ Q (jh.trans (min_le_left _ _))
    N (G.flow.metric 0) (G.flow.connection 0) c hWK (fun y hy => ace (hWf hy))
  have dEj (y : (⟨f.target, f.open_target⟩ : Opens (F.slice a).carrier)) :
      (G.flow.connection 0).aF y ≤ M :=
    hscalar _ _ _ _ _ Q (jh.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (G.flow.metric 0) (G.flow.connection 0) (eTI f p)
      hfQ ace y (mem_univ y)
  have himage (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      f '' F.n5.metric.ball 0 r = g.ball ((F.event a ha).caps i).tip r :=
    lMl F a ha i hr (hrR.trans_lt b2b) Q
      (ahJ r hr (hrR.trans b2b.le)) g hg f (fun y _ => aEP y)
  have iq4 : c.target = Subtype.val ⁻¹' (f '' W) :=
    lLL f p hWf
  have d7 (y : (⟨f.target, f.open_target⟩ : Opens (F.slice a).carrier)) (w) :
      g.inner y.1 (mfderiv (𝓡 3) (𝓡 3) Subtype.val y w)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val y w) ≤ (G.flow.metric 0).inner y w w := by
    rw [G.jOC ⟨le_rfl, hB⟩ hfU z5, hg]
  have adr (y : E) (hy : y ∈ V) :
      Qh (closure ((G.flow.metric 0).ball (c y) 1)) ∧
        closure ((G.flow.metric 0).ball (c y) 1) ⊆ c.target := by
    have hval : (c y).1 = f y := cBQ f p (hWf (hVW hy))
    have hinner : f y ∈ g.ball ((F.event a ha).caps i).tip (R0 - 2) := by
      rw [← himage (R0 - 2) (by linarith) (by linarith)]
      exact mem_image_of_mem f hy
    have lU : closure (g.ball (c y).1 1) ⊆ f '' W := by
      rw [hval, himage R0 (by linarith) hR]
      exact g.gE9 (by linarith) zero_le_one (by linarith) hinner
    have hcompact : Qh (closure (g.ball (c y).1 1)) :=
      (F.aLV a (F.aiI ha)).of_isClosed_subset
        isClosed_closure (subset_univ _)
    refine ⟨lMm _ g (G.flow.metric 0) d7 (c y) 1
      hcompact (lU.trans (by rintro _ ⟨z, hz, rfl⟩; exact f.map_source (hWf hz))), ?_⟩
    rw [iq4]
    exact (jOD _ g (G.flow.metric 0) d7
      (c y) 1).trans (preimage_mono lU)
  have hcoeff : (G.flow.metric 0).c7 (atK f p) =ᶠ[𝓝 x]
      Q.a0U :=
    eventually_of_mem (f.open_source.mem_nhds (hWf (hVW hx))) ace
  have htwo : aax ((G.flow.metric 0).c7 (atK f p)) x =
      aax Q.a0U x := by
    simp only [aax, hcoeff.eq_of_nhds, hcoeff.fderiv_eq,
      (hcoeff.fderiv (𝕜 := ℝ)).fderiv_eq]
  have jjT := (iJ _ _ _ _ _ Q
    (jh.trans ((min_le_right _ _).trans (min_le_left _ _)))).2 x (hWK (hVW hx))
  refine ⟨f, bq6, ebm, aEP, G, p, ?_⟩
  intro T hT hTB b2c
  apply hstop F (F.slice a) e hU (by simpa only [inv_pow, inv_inv] using cQ)
    f hfU wJ7 G hT hTB (b2c.trans (min_le_left _ _))
    (b2c.trans (min_le_right _ _)) (hq.trans hM) _ dEj ab5 c
    (fun j hj y hy => kq y hy j hj) hV hVW
    (fun y hy => (adr y hy).1) (fun y hy => (adr y hy).2)
    (fun y hy => (qO y (hVW hy)).1)
    (fun y hy => (qO y (hVW hy)).2.1)
    (fun y hy j hj => (qO y (hVW hy)).2.2 j (by omega)) x hx J (mem_singleton J)
    (by change ‖aax ((G.flow.metric 0).c7
          (atK f p)) x - J‖ ≤ dJ; rw [htwo]; exact jjT)
  intro s hs y tW hsI
  apply ae8 s hsI (a4x e f s hsI y)
  rw [G.scalar_eq hU hfU s hsI y] at tW
  apply (div_le_div_iff_of_pos_right jg).mp
  simpa only [div_eq_mul_inv, inv_pow, inv_inv, mul_comm] using tW
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => cZ
noncomputable local instance ae9V : Qb
    (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9W : Qe ℝ
    (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem wIz
    (F : kW.{u}) (a : ℝ) (ha : a ∈ F.lG)
    [Nonempty (F.slice a).carrier] (i : Fin (F.event a ha).w6)
    {eta B Z : ℝ} (hB : 0 < B)
    (Q : azy F.n5
      ((F.event a ha).ah7 i).output ((F.event a ha).ah7 i).metric
      ((F.event a ha).ah7 i).tip (((F.event a ha).vP i).b9.scale) eta)
    {U : Set (F.slice a).carrier}
    (e : rJ F (F.slice a) a ((F.parameters.h a)⁻¹ ^ 2) (Ico 0 B) U)
    (z5 : ∀ h y, y ∈ U → HEq (e.forward 0 h y) y)
    (f : PartialDiffeomorph (𝓡 3) (𝓡 3) E (F.slice a).carrier ∞)
    (hfU : f.target ⊆ U) (bq6 : f.source ⊆ F.n5.metric.ball 0 eta⁻¹)
    (aEP : ∀ y, f y = (F.event a ha).atJ i (Q.map y))
    (G : a6X e f)
    (p : (⟨f.target, f.open_target⟩ : Opens (F.slice a).carrier))
    (hQ : ∀ x ∈ f.source, ‖Q.a0U x‖ ≤ Z) :
    ∀ x ∈ f.source, ‖(G.flow.metric 0).c7 (atK f p) x‖ ≤ Z := by
  have hh := F.parameters.h_pos a (F.ao7 (F.aiI ha))
  have jg : 0 < (F.parameters.h a)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hh)
  let g := aEY (F.metric a) ((F.parameters.h a)⁻¹ ^ 2) jg
  have hg (y) (v w) : g.inner y v w =
      (F.parameters.h a)⁻¹ ^ 2 * (F.metric a).inner y v w := rfl
  intro x hx
  rw [(G.iqW ⟨le_rfl, hB⟩ hfU z5 g hg p hx).trans
    (gEY F a ha i Q g hg f.open_source bq6
      (fun y _ => aEP y) hx)]
  exact hQ x hx
end PoincareMT.rH
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
namespace PoincareMT.RiemannianMetric.bke
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qn M] [BorelSpace M] [PreconnectedSpace M]
  [Qi (Qf ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem thO
    (H : bke g) (hn : 1 ≤ n) (hc : mC g)
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ x v w, |H.connection.oH x v w| ≤ K) (O : M)
    {u : M → ℝ} (hu : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (huc : Qq u)
    {B : ℝ} (hB : 0 ≤ B)
    (oR : ∀ x, g.cV x (H.connection.gradient u x) ≤ B)
    {F : ℝ × M → ℝ}
    (hF : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (alz : ∀ t, 0 < t → ∀ x, Qo (fun s => F (s, x))
      (H.connection.laplacian (fun y => F (t, y)) x) t)
    (hrep : ∀ t, 0 < t → ∀ x,
      F (t, x) = ∫ y, u y * H.kernel x y t ∂g.e6)
    (hzero : ∀ x, F (0, x) = u x)
    (hqc : Qj (fun p : ℝ × M => g.inner p.2
      (H.connection.gradient (fun y => F (p.1, y)) p.2)
      (H.connection.gradient (fun y => F (p.1, y)) p.2)) (Icc 0 1 ×ˢ univ)) :
    ∀ t ∈ Icc 0 1, ∀ x,
      g.cV x (H.connection.gradient (fun y => F (t, y)) x) ≤
        Real.sqrt (B ^ 2 + 1) * Real.exp (((n : ℝ) - 1) * K) := by
  have zO : ∀ x y, |u y - u x| ≤ (B + 1) * (g.edist x y).toReal := by
    intro x y
    rw [abs_sub_comm]
    exact g.dyE
      (hu.of_le (by simp)) (K := ⟨B + 1, by positivity⟩) (by change 0 < B + 1; positivity)
      (fun z => (H.connection.cq9 u z (by positivity : 0 ≤ B + 1)).mp
        ((oR z).trans (by linarith))) x y
  obtain ⟨A, hA⟩ := huc.exists_bound_of_continuous hu.continuous
  have hA0 : 0 ≤ A := (norm_nonneg (u O)).trans (hA O)
  have hb : ∀ t ∈ Icc 0 1, ∀ x, |F (t, x)| ≤ (g.edist O x).toReal + A := by
    intro t ht x
    have hval : |F (t, x)| ≤ A := by
      rcases eq_or_lt_of_le ht.1 with ht0 | ht0
      · rw [← ht0, hzero]
        exact hA x
      · rw [hrep t ht0]
        have h := norm_integral_le_of_norm_le (f := fun y => u y * H.kernel x y t)
          ((H.fGv x ht0).const_mul A)
          (ae_of_all _ (fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (H.positive x y t ht0)]
            exact mul_le_mul_of_nonneg_right (hA y) (H.positive x y t ht0).le))
        rwa [integral_const_mul, H.jmw x t ht0, mul_one] at h
    exact hval.trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  obtain ⟨V, c, hV, hvol⟩ :=
    g.thP H.connection hn hc hK hsec O
  have hi := H.connection.tht hc O hF
    (H.tgY hu.continuous (by positivity : 0 ≤ B + 1)
      zO hF.continuousOn hrep hzero) alz hA0 zero_lt_one hV
      (by norm_num : (0 : ℝ) < 1 / 32) hb hvol
  apply H.connection.tg0 hc O
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) hK) hF alz _ hqc _ hi
  · intro t ht x
    simpa only [neg_mul] using
      H.connection.eHL
        x K (hsec x) (H.connection.gradient (fun y => F (t, y)) x)
  · intro x
    rw [show (fun y => F (0, y)) = u from funext hzero]
    have hq : 0 ≤ g.inner x (H.connection.gradient u x) (H.connection.gradient u x) := by
      by_cases h : H.connection.gradient u x = 0
      · simp [h]
      · exact (g.pos x _ h).le
    have h := oR x
    change Real.sqrt _ ≤ B at h
    nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg
      (g.inner x (H.connection.gradient u x) (H.connection.gradient u x))]
theorem thQ
    (H : bke g) (hn : 1 ≤ n) (hc : mC g)
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ x v w, |H.connection.oH x v w| ≤ K) (O : M)
    {f : M → ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (akM : ∀ x, |f x - (g.edist O x).toReal| ≤ 1)
    (oR : ∀ x, g.cV x (H.connection.gradient f x) ≤ 2)
    (hcompact : ∀ u : M → ℝ, Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → Qq u →
      ∃ G : ℝ × M → ℝ,
        Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ G (Ioi 0 ×ˢ univ) ∧
        (∀ t, 0 < t → ∀ x, Qo (fun s => G (s, x))
          (H.connection.laplacian (fun y => G (t, y)) x) t) ∧
        (∀ t, 0 < t → ∀ x, G (t, x) = ∫ y, u y * H.kernel x y t ∂g.e6) ∧
        (∀ x, G (0, x) = u x) ∧
        Qj (fun p : ℝ × M => g.inner p.2
          (H.connection.gradient (fun y => G (p.1, y)) p.2)
          (H.connection.gradient (fun y => G (p.1, y)) p.2)) (Icc 0 1 ×ˢ univ))
    {F : ℝ × M → ℝ}
    (hF : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (hrep : ∀ t, 0 < t → ∀ x,
      F (t, x) = ∫ y, f y * H.kernel x y t ∂g.e6) :
    ∀ t ∈ Ioc 0 1, ∀ x,
      g.cV x (H.connection.gradient (fun y => F (t, y)) x) ≤
        Real.sqrt ((2 + 6 * bOC) ^ 2 + 1) *
          Real.exp (((n : ℝ) - 1) * K) := by
  let B : ℝ := 2 + 6 * bOC
  have hB : 0 ≤ B := by
    have := gpV
    dsimp [B]
    positivity
  let C : ℝ := Real.sqrt (B ^ 2 + 1) * Real.exp (((n : ℝ) - 1) * K)
  have hC : 0 < C := mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)
  intro t ht x
  have sO : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => F (t, y)) := by
    intro y
    exact (hF.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (t, y) ∈ Ioi 0 ×ˢ univ from ⟨ht.1, mem_univ y⟩))).comp y
        (contMDiffAt_const.prodMk contMDiffAt_id)
  have heq : (fun y => F (t, y)) =
      (fun z => ∫ y, f y * H.kernel z y t ∂g.e6) := funext (hrep t ht.1)
  rw [heq] at sO ⊢
  apply H.thR hc O hf akM oR
    (C := ⟨C, hC.le⟩) hC ht.1 _ ((sO x).mdifferentiableAt (by simp))
  intro u hu huc hug
  obtain ⟨G, hG, alz, cfa, hzero, hqc⟩ := hcompact u hu huc
  have hGs : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => G (t, y)) := by
    intro y
    exact (hG.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (t, y) ∈ Ioi 0 ×ˢ univ from ⟨ht.1, mem_univ y⟩))).comp y
        (contMDiffAt_const.prodMk contMDiffAt_id)
  have aQ4 : (fun z => G (t, z)) =
      (fun z => ∫ y, u y * H.kernel z y t ∂g.e6) := funext (cfa t ht.1)
  have hb := H.thO hn hc hK hsec O hu huc hB
    hug hG alz cfa hzero hqc t ⟨ht.1.le, ht.2⟩
  rw [aQ4] at hGs hb
  exact ⟨hGs.of_le (by simp), hb⟩
theorem thS
    [NeZero n]
    (H : bke g) (hn : 1 ≤ n) (hc : mC g)
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ x v w, |H.connection.oH x v w| ≤ K)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB n (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    (aNB : ∀ t, 0 < t → ∀ x y, H.kernel x y t =
      aO.aDy
        (fun j => aO.Dirichlet.aC1 H.connection (S j))
        t x y)
    (alz : ∀ u : M → ℝ, Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → Qq u →
      ∀ t, 0 < t → ∀ x, Qo
        (fun s => ∫ y, u y * H.kernel x y s ∂g.e6)
        (H.connection.laplacian
          (fun z => ∫ y, u y * H.kernel z y t ∂g.e6) x) t) :
    ∀ u : M → ℝ, Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → Qq u →
      ∃ G : ℝ × M → ℝ,
        Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ G (Ioi 0 ×ˢ univ) ∧
        (∀ t, 0 < t → ∀ x, Qo (fun s => G (s, x))
          (H.connection.laplacian (fun y => G (t, y)) x) t) ∧
        (∀ t, 0 < t → ∀ x, G (t, x) = ∫ y, u y * H.kernel x y t ∂g.e6) ∧
        (∀ x, G (0, x) = u x) ∧
        Qj (fun p : ℝ × M => g.inner p.2
          (H.connection.gradient (fun y => G (p.1, y)) p.2)
          (H.connection.gradient (fun y => G (p.1, y)) p.2)) (Icc 0 1 ×ˢ univ) := by
  let k : ℝ := ((n : ℝ) - 1) * K
  have hk : 0 ≤ k := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) hK
  have m5 : ∀ x (v : Qr (𝓡 n) x),
      -k * g.inner x v v ≤ H.connection.e4 x v v := by
    intro x v
    simpa only [k, neg_mul] using
      H.connection.eHL x K (hsec x) v
  intro u hu huc
  let G := aO.Dirichlet.fbP H.connection S u
  have hG := aO.Dirichlet.n7D
    H.connection hc hk m5 S amW hcover hu huc
  have hrep : ∀ t, 0 < t → ∀ x,
      G (t, x) = ∫ y, u y * H.kernel x y t ∂g.e6 := by
    intro t ht x
    rw [show G (t, x) = _ from
      aO.Dirichlet.kSu H.connection S u ht x]
    apply integral_congr_ae
    exact ae_of_all _ (fun y => congrArg (u y * ·) (aNB t ht x y).symm)
  refine ⟨G, hG, ?_, hrep,
    aO.Dirichlet.n7E H.connection S u, ?_⟩
  · intro t ht x
    have h := alz u hu huc t ht x
    rw [show (fun y => G (t, y)) =
      (fun z => ∫ y, u y * H.kernel z y t ∂g.e6) from funext (hrep t ht)]
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact hrep s hs x
  · exact (aO.Dirichlet.thT
      H.connection hc hk m5 S amW hcover hu huc).mono
        (prod_mono Icc_subset_Ici_self subset_rfl)
theorem thU
    [NeZero n]
    (H : bke g) (hn : 1 ≤ n) (hc : mC g)
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ x v w, |H.connection.oH x v w| ≤ K)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB n (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    (aNB : ∀ t, 0 < t → ∀ x y, H.kernel x y t =
      aO.aDy
        (fun j => aO.Dirichlet.aC1 H.connection (S j))
        t x y) :
    ∀ u : M → ℝ, Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → Qq u →
      ∃ G : ℝ × M → ℝ,
        Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ G (Ioi 0 ×ˢ univ) ∧
        (∀ t, 0 < t → ∀ x, Qo (fun s => G (s, x))
          (H.connection.laplacian (fun y => G (t, y)) x) t) ∧
        (∀ t, 0 < t → ∀ x, G (t, x) = ∫ y, u y * H.kernel x y t ∂g.e6) ∧
        (∀ x, G (0, x) = u x) ∧
        Qj (fun p : ℝ × M => g.inner p.2
          (H.connection.gradient (fun y => G (p.1, y)) p.2)
          (H.connection.gradient (fun y => G (p.1, y)) p.2)) (Icc 0 1 ×ˢ univ) := by
  apply H.thS
    hn hc hK hsec S amW hcover aNB
  let k : ℝ := ((n : ℝ) - 1) * K
  have hk : 0 ≤ k := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) hK
  have m5 : ∀ x (v : Qr (𝓡 n) x),
      -k * g.inner x v v ≤ H.connection.e4 x v v := by
    intro x v
    simpa only [k, neg_mul] using
      H.connection.eHL x K (hsec x) v
  intro u hu huc t ht x
  have h := aO.Dirichlet.n7F
    H.connection hc hk m5 S amW hcover hu huc ht x
  simp_rw [aNB t ht]
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
  simp_rw [aNB r hr]
theorem thV
    [NeZero n]
    (H : bke g) (hn : 1 ≤ n) (hc : mC g)
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ x v w, |H.connection.oH x v w| ≤ K) (O : M)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB n (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    (aNB : ∀ t, 0 < t → ∀ x y, H.kernel x y t =
      aO.aDy
        (fun j => aO.Dirichlet.aC1 H.connection (S j))
        t x y)
    {f : M → ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (akM : ∀ x, |f x - (g.edist O x).toReal| ≤ 1)
    (oR : ∀ x, g.cV x (H.connection.gradient f x) ≤ 2)
    {F : ℝ × M → ℝ}
    (hF : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (hrep : ∀ t, 0 < t → ∀ x,
      F (t, x) = ∫ y, f y * H.kernel x y t ∂g.e6) :
    ∀ t ∈ Ioc 0 1, ∀ x,
      g.cV x (H.connection.gradient (fun y => F (t, y)) x) ≤
        Real.sqrt ((2 + 6 * bOC) ^ 2 + 1) *
          Real.exp (((n : ℝ) - 1) * K) := by
  exact H.thQ hn hc hK hsec O
    hf akM oR (H.thU
      hn hc hK hsec S amW hcover aNB) hF hrep
end PoincareMT.RiemannianMetric.bke
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric.bke
open aO
variable {n : ℕ} [NeZero n] {M : Type*} [Qc M] [T3Space M]
  [Qn M] [BorelSpace M] [PreconnectedSpace M]
  [Qi (Qf ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem tjc
    (H : bke g) (D : aO g)
    (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qr (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB n (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    (aNB : ∀ x y t, H.kernel x y t = aDy
      (fun j => Dirichlet.aC1 D (S j)) t x y)
    (O : M) {f : M → ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (akM : ∀ x, |f x - (g.edist O x).toReal| ≤ 1)
    (oR : ∀ x, g.cV x (D.gradient f x) ≤ 2)
    {φ : M → ℝ} (hφ : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : Qq φ) {t : ℝ} (ht : 0 < t) :
    Qo
      (fun r => ∫ x, φ x * (∫ y, f y * H.kernel x y r ∂g.e6) ∂g.e6)
      (∫ x, (∫ y, f y * H.kernel x y t ∂g.e6) * D.laplacian φ x
        ∂g.e6) t := by
  obtain ⟨u, hu, huc, hub, _, hue⟩ :=
    D.n7G hc O hf akM oR
  have zO : ∀ x y, |f y - f x| ≤ 2 * (g.edist x y).toReal := by
    intro x y
    rw [abs_sub_comm]
    exact g.dyE
      (hf.of_le (by simp)) (K := 2) (by norm_num)
      (fun z => (D.cq9 f z (by norm_num)).mp (oR z)) x y
  have hlim := H.tiS D hc hk m5
    S amW hcover aNB hf.continuous zO (fun j => (hu j).continuous) hub
    (fun y => tendsto_const_nhds.congr' (by
      filter_upwards [hue y] with j hj
      exact hj.self_of_nhds.symm))
  apply D.n74
    (Ω := fun _ : ℕ => (univ : Set M)) (fun _ => isOpen_univ)
    (fun _ _ _ => subset_rfl) (by
      apply Subset.antisymm (subset_univ _)
      intro x _
      exact mem_iUnion.mpr ⟨0, mem_univ x⟩)
    (F := fun j p => ∫ y, u j y * H.kernel p.2 y p.1 ∂g.e6)
    (U := fun p => ∫ y, f y * H.kernel p.2 y p.1 ∂g.e6)
    ?_ ?_ hlim hφ hφc ht
  · intro j
    simpa only [aNB] using Dirichlet.jmz
      D hc hk m5 S amW hcover (hu j) (huc j)
  · intro j r hr x _
    simpa only [aNB] using
      Dirichlet.n7F
        D hc hk m5 S amW hcover (hu j) (huc j) hr x
theorem tis
    (H : bke g) (D : aO g)
    (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qr (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB n (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    (aNB : ∀ x y t, H.kernel x y t = aDy
      (fun j => Dirichlet.aC1 D (S j)) t x y)
    (O : M) {f : M → ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (akM : ∀ x, |f x - (g.edist O x).toReal| ≤ 1)
    (oR : ∀ x, g.cV x (D.gradient f x) ≤ 2)
    (hF : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ∫ y, f y * H.kernel p.2 y p.1 ∂g.e6)
      (Ioi 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t) (x : M) :
    Qo (fun r => ∫ y, f y * H.kernel x y r ∂g.e6)
      (D.laplacian (fun z => ∫ y, f y * H.kernel z y t ∂g.e6) x) t := by
  apply D.kSw hF ht _ x
  intro φ hφ hφc
  exact H.tjc
    D hc hk m5 S amW hcover aNB O hf akM oR hφ hφc ht
end PoincareMT.RiemannianMetric.bke
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric.bke
variable {n : ℕ} [NeZero n] {M : Type*} [Qc M] [T3Space M]
  [Qn M] [BorelSpace M]
  [Qi (Qf ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  [PreconnectedSpace M] {g : RiemannianMetric n M}
theorem tiu
    (H : bke g) (hn : 2 ≤ n)
    (D : aO g) (hc : mC g) {K : ℝ} (hK : 0 < K)
    (hsec : ∀ x v w, |D.oH x v w| ≤ K)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB n (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    (aNB : ∀ x y t, H.kernel x y t = aO.aDy
      (fun j => aO.Dirichlet.aC1 D (S j)) t x y)
    {f : M → ℝ} (hf : Qp f) {L : ℝ}
    (zO : ∀ x y, |f y - f x| ≤ L * (g.edist x y).toReal) :
    Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ∫ y, f y * H.kernel p.2 y p.1 ∂g.e6)
      (Ioi 0 ×ˢ univ) := by
  let k : ℝ := ((n : ℝ) - 1) * K
  have hk : 0 ≤ k := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n))) hK.le
  have m5 : ∀ x (v : Qr (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v := by
    intro x v
    simpa only [k, neg_mul] using
      D.eHL x K (hsec x) v
  obtain ⟨r, C, A, hr, hC, hA, hlift⟩ := kL2 hn hK
  intro p hp
  obtain ⟨F⟩ := hlift g D hc hsec p.2
  have hF := F.ti6 hr hC hA.le H D hc hk m5
    S amW hcover aNB hf zO
  have hzero : (0 : Qf ℝ (Fin n)) ∈ Metric.ball 0 r := by
    simpa using hr
  have jmE := hF.contDiffAt (x := (0, p.1))
    ((Metric.isOpen_ball.prod isOpen_Ioi).mem_nhds ⟨hzero, hp.1⟩)
  exact (F.tiQ hr
    (u := fun q : ℝ × M => ∫ y, f y * H.kernel q.2 y q.1 ∂g.e6)
    (t := p.1) jmE).contMDiffWithinAt
end PoincareMT.RiemannianMetric.bke
end
end
section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff Manifold Topology Convolution ENNReal
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qc M]
  [Qi (Qf ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
structure dM6 {m : ℕ}
    (u : aW → Qf ℝ (Fin m))
    (V : Fin 2 → aW → Qf ℝ (Fin m))
    (center : aW) (gnC : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  bgR : radius < gnC
  jiN : Qm ℝ 1 u (Metric.ball center radius)
  jiL : ∀ i : Fin 2, ∀ᵐ z ∂volume.restrict (Metric.ball center radius),
    fderiv ℝ u z (EuclideanSpace.single i 1) = V i z
  constant : ℝ
  sUg : 0 ≤ constant
  sUh : ∀ x ∈ Metric.closedBall center (radius / 2),
    ∀ y ∈ Metric.closedBall center (radius / 2),
    dist (fderiv ℝ u x) (fderiv ℝ u y) ≤
      constant * Real.sqrt (Real.sqrt (dist x y))
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution ENNReal
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem nT8 {E : Type*} [Qb E]
    {f : Plane → E} (a : Plane) {r : ℝ} (hr : 0 < r)
    (hf : MemLp f 2 (volume.restrict (Metric.ball a r))) :
    (∫ x in Metric.ball a r, ‖f x‖) ≤
      Real.sqrt Real.pi * r * Real.sqrt (∫ x in Metric.ball a r, ‖f x‖ ^ 2) := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball a r)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (Metric.ball a r) < ⊤)⟩
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hf.norm) (memLp_const (μ := volume.restrict (Metric.ball a r)) (1 : ℝ))
  have hvol : volume.real (Metric.ball a r) = r ^ 2 * Real.pi := by
    simp only [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  have h' : (∫ x in Metric.ball a r, ‖f x‖) ≤
      Real.sqrt (∫ x in Metric.ball a r, ‖f x‖ ^ 2) *
        Real.sqrt (volume.real (Metric.ball a r)) := by
    simpa only [norm_norm, norm_one, mul_one, Real.rpow_two, one_pow, integral_const,
      smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow, Measure.real,
      Measure.restrict_apply_univ] using h
  rw [hvol, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le] at h'
  exact h'.trans_eq (by ring)
theorem kLD {E : Type*} [Qb E] [Qe ℝ E]
    (L : Plane →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (hcol : ∀ i : Fin 2, ‖L (EuclideanSpace.single i 1)‖ ≤ C) : ‖L‖ ≤ 2 * C := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  have hx : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  have hL : L x = x 0 • L (EuclideanSpace.single 0 1) +
      x 1 • L (EuclideanSpace.single 1 1) := by
    nth_rw 1 [hx]
    rw [map_add, map_smul, map_smul]
  calc
    ‖L x‖ ≤ ‖x 0‖ * ‖L (EuclideanSpace.single 0 1)‖ +
        ‖x 1‖ * ‖L (EuclideanSpace.single 1 1)‖ := by
      rw [hL]
      simpa only [norm_smul] using norm_add_le
        (x 0 • L (EuclideanSpace.single 0 1)) (x 1 • L (EuclideanSpace.single 1 1))
    _ ≤ ‖x‖ * C + ‖x‖ * C := add_le_add
      (mul_le_mul (PiLp.norm_apply_le x 0) (hcol 0) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (PiLp.norm_apply_le x 1) (hcol 1) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring
theorem sL2 {r : ℝ} (hr : 0 < r) (x : Plane) :
    azq (d := 2) hr x ≤ 4 / (r ^ 2 * Real.pi) := by
  have h := (bxz (d := 2) hr).normed_le_div_measure_closedBall_rOut
    volume 2 (by dsimp only [bxz]; linarith) x
  have hvol : volume.real (Metric.closedBall (0 : Plane) r) = r ^ 2 * Real.pi := by
    simp only [Measure.real, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  have hdim : Module.finrank ℝ Plane = 2 := by simp
  simpa only [azq, bxz, hdim,
    hvol, show (2 : ℝ) ^ 2 = 4 by norm_num] using h
theorem nT7 {E : Type*}
    [Qb E] [Qe ℝ E] [CompleteSpace E]
    {r : ℝ} (hr : 0 < r) {f : Plane → E}
    (hf : LocallyIntegrable f volume) (x : Plane) :
    ‖(azq hr ⋆[lsmul ℝ ℝ, volume] f) x‖ ≤
      (4 / (r ^ 2 * Real.pi)) * ∫ y in Metric.ball x r, ‖f y‖ := by
  have hi : IntegrableOn f (Metric.ball x r) :=
    (hf.integrableOn_isCompact (isCompact_closedBall x r)).mono_set Metric.ball_subset_closedBall
  have heq : (azq hr ⋆[lsmul ℝ ℝ, volume] f) x =
      ∫ y in Metric.ball x r, azq hr (x - y) • f y := by
    rw [convolution_lsmul_swap]
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
    intro y hy
    have hz : x - y ∉ Metric.ball (0 : Plane) r := by
      simpa only [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] using hy
    have hzero : azq hr (x - y) = 0 := by
      apply Function.notMem_support.mp
      simpa only [kLE] using hz
    rw [hzero, zero_smul]
  rw [heq, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.norm.const_mul _)
  exact Eventually.of_forall fun y => by
    rw [norm_smul, Real.norm_of_nonneg (gmP hr _)]
    exact mul_le_mul_of_nonneg_right (sL2 hr _) (norm_nonneg _)
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter ContinuousLinearMap
open scoped Topology ContDiff ENNReal Convolution
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.dMN
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem sJq {X : Type*} [Qn X]
    {μ : Measure X} {m : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {v : ℕ → X → Qf ℝ (Fin m)} {v0 : X → Qf ℝ (Fin m)}
    (hv : ∀ j, AEStronglyMeasurable (v j) μ) (hv0 : AEStronglyMeasurable v0 μ)
    (hlim : ∀ a : Fin m, Tendsto
      (fun j => eLpNorm (fun x => v j x a - v0 x a) p μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (v j - v0) p μ) atTop (𝓝 0) := by
  let t : ℕ → Fin m → X → Qf ℝ (Fin m) := fun j a x =>
    (v j x a - v0 x a) • EuclideanSpace.single a 1
  have ht (j : ℕ) (a : Fin m) : AEStronglyMeasurable (t j a) μ :=
    (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_aestronglyMeasurable (hv j)).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_aestronglyMeasurable hv0)).smul_const _
  have hsum (j : ℕ) : v j - v0 = ∑ a : Fin m, t j a := by
    funext x
    apply PiLp.ext
    intro b
    rw [Finset.sum_apply]
    change v j x b - v0 x b = (EuclideanSpace.proj (𝕜 := ℝ) b) (∑ a : Fin m, t j a x)
    rw [map_sum]
    simp [t, PiLp.single_apply]
  have hn (j : ℕ) (a : Fin m) : eLpNorm (t j a) p μ =
      eLpNorm (fun x => v j x a - v0 x a) p μ :=
    eLpNorm_congr_norm_ae (Eventually.of_forall fun x => by simp [t, norm_smul])
  have hb (j : ℕ) : eLpNorm (v j - v0) p μ ≤
      ∑ a : Fin m, eLpNorm (fun x => v j x a - v0 x a) p μ := by
    rw [hsum]
    exact (eLpNorm_sum_le (fun a _ => ht j a) hp).trans_eq (by simp only [hn])
  have hz : Tendsto (fun j => ∑ a : Fin m,
      eLpNorm (fun x => v j x a - v0 x a) p μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun a _ => hlim a)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => bot_le) hb
theorem jhk {m : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpf : p ≠ ⊤)
    {g : Plane → Qf ℝ (Fin m)} (hg : MemLp g p volume)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hz : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm
      (fun x => (azq (hr j) ⋆[lsmul ℝ ℝ, volume] g) x - g x) p volume)
      atTop (𝓝 0) := by
  have hloc := hg.locallyIntegrable hp
  have hc (j) := (bOg (hr j)).continuous_convolution_left
    (lsmul ℝ ℝ) (eIj (hr j)) hloc
  apply sJq hp (fun j => (hc j).aestronglyMeasurable) hg.1
  intro a
  have he (j : ℕ) (x : Plane) :
      (azq (hr j) ⋆[lsmul ℝ ℝ, volume] g) x a =
        aI1 (hr j) (fun y => g y a) x := by
    change (EuclideanSpace.proj (𝕜 := ℝ) a) (_) = _
    rw [kK6 (eIj (hr j))
      (bOg (hr j)) hloc]
    rfl
  have hga : MemLp (fun x => g x a) p volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hg
  simpa only [he] using jhl hr hz hp hpf hga
end PoincareMT.q6
end
end
section
open Set
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
theorem kQG (l : Plane →ᵃ[ℝ] ℝ) (hl : Function.Surjective l) :
    interior {z | 0 ≤ l z} = {z | 0 < l z} := by
  change interior (l ⁻¹' Ici (0 : ℝ)) = l ⁻¹' Ioi (0 : ℝ)
  rw [← (l.isOpenMap l.continuous_of_finiteDimensional hl).preimage_interior_eq_interior_preimage
    l.continuous_of_finiteDimensional, interior_Ici]
theorem jlh (l : Plane →ᵃ[ℝ] ℝ) (hl : Function.Surjective l) :
    interior {z | l z ≤ 0} = {z | l z < 0} := by
  change interior (l ⁻¹' Iic (0 : ℝ)) = l ⁻¹' Iio (0 : ℝ)
  rw [← (l.isOpenMap l.continuous_of_finiteDimensional hl).preimage_interior_eq_interior_preimage
    l.continuous_of_finiteDimensional, interior_Iic]
theorem n5A (c : AffineBasis (Fin 3) ℝ Plane) :
    interior {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} =
      {z | 0 < c.coord 1 z ∧ 0 < c.coord 2 z} := by
  have hs (i : Fin 3) (hi : i ≠ 0) : Function.Surjective (c.coord i) := by
    intro r
    exact ⟨AffineMap.lineMap (c 0) (c i) r, by
      simp [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hi]⟩
  change interior ({z | 0 ≤ c.coord 1 z} ∩ {z | 0 ≤ c.coord 2 z}) = _
  rw [interior_inter, kQG _ (hs 1 (by decide)),
    kQG _ (hs 2 (by decide))]
  rfl
theorem fF3 (c : AffineBasis (Fin 3) ℝ Plane) :
    (interior {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})ᶜ =
      {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0} := by
  rw [n5A]
  ext z
  simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_lt]
theorem hoN (c : AffineBasis (Fin 3) ℝ Plane) :
    (interior {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0})ᶜ =
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} := by
  rw [← fF3, interior_compl, compl_compl,
    kRn]
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qc S] [T2Space S]
  [Qi Plane S] [Qk (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem n4l (p : T.decomposition.vertices) :
    (⋃ i : Bool × Bool, T.a7z (.inl (p, i)) ''
      (T.refinement.mesh (.inl (p, i))).tobzA.support) =
      ⋃ i, ((T.caps p).face i).carrier := by
  apply iUnion_congr
  intro i
  rw [(T.refinement.subdivision (.inl (p, i))).support, (T.caps p).aCZ i]
  rfl
theorem n4m
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices) {q : S}
    (hq : q ∈ interior (⋃ i, ((T.caps p).face i).carrier)) :
    avo g T.refinement.coordinates T.refinement.basis q =
      ∑ i : Bool × Bool, afF g ((T.caps p).coordinates i)
        (T.refinement.mesh (.inl (p, i))) q := by
  rw [T.cYO]
  symm
  apply Fintype.sum_of_injective (fun i : Bool × Bool => (Sum.inl (p, i) : T.Parent))
  · intro i j h
    simpa only [Sum.inl.injEq, Prod.mk.injEq, true_and] using h
  · intro i hi
    apply d4n
    apply hoh
      T.refinement.mesh T.a7z T.refinement.face
      (T.refinement.dyk T.dyl) T.refinement.aCZ
      T.refinement.bmb (fun j : Bool × Bool => .inl (p, j)) i
      (fun j h => hi ⟨j, h.symm⟩)
    rwa [T.n4l]
  · intro i
    rfl
theorem taa (g : RiemannianMetric 2 S) (p : T.decomposition.vertices) :
    avo g T.refinement.coordinates T.refinement.basis (p : S) =
      2 * Real.pi := by
  rw [T.n4m g p (T.caps p).ho8]
  simpa only [Fintype.sum_prod_type] using T.tad g p
theorem tae (p : T.decomposition.vertices) {q : S}
    (hq : ∃ i, q ∈ ((T.caps p).face i).carrier)
    (ahd : ∀ i, q ∉ (((T.caps p).face i).boundary 0).map '' Icc (0 : ℝ) 1) :
    q ∈ interior (⋃ i, ((T.caps p).face i).carrier) := by
  by_contra hnot
  have cW : q ∈ frontier (⋃ i, ((T.caps p).face i).carrier) :=
    ⟨subset_closure (mem_iUnion.mpr hq), hnot⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((T.caps p).jlC cW)
  exact ahd i hi
set_option maxHeartbeats 800000 in
theorem taf
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : ∃ i, q.1 ∈ ((T.caps p).face i).carrier)
    (ahd : ∀ i, q.1 ∉ (((T.caps p).face i).boundary 0).map '' Icc (0 : ℝ) 1) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  by_cases hc : q.1 = (p : S)
  · exact hc ▸ T.taa g p
  have fO (i : Bool) : q.1 ≠ (T.caps p).akN i := by
    intro heq
    apply ahd (i, true)
    refine ⟨0, by simp, ?_⟩
    rw [heq, (T.caps p).amf]
    simp [aeO.aqm.akN,
      adz, Fin.succAbove]
  have kJ (i : Bool) : q.1 ≠ (T.caps p).akO i := by
    intro heq
    apply ahd (true, i)
    refine ⟨1, by simp, ?_⟩
    rw [heq, (T.caps p).amf]
    simp [aeO.aqm.akO,
      adz, Fin.succAbove]
  rw [T.n4m g p
    (T.tae p hq ahd)]
  rw [T.tah g p q hq hc fO kJ]
  rw [if_neg]
  rintro ⟨i, t, ht, hpoint⟩
  exact ahd i ⟨t, Ioo_subset_Icc_self ht, hpoint⟩
set_option maxHeartbeats 800000 in
theorem n29
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 ∈ interior (⋃ i, ((T.caps p).face i).carrier)) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  apply T.taf g p q
    (mem_iUnion.mp (interior_subset hq))
  intro i hi
  exact ((T.caps p).n4n i hi).2 hq
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qc S] [T2Space S]
  [Qi Plane S] [Qk (𝓡 2) ∞ S]
  (T : awe (M := S))
theorem fFV (R : T.decomposition.regions) (q : Plane)
    (hqs : q ∈ (chartAt Plane (T.chart R : S)).target)
    (hq : (chartAt Plane (T.chart R : S)).symm q ∈ connectedComponentIn
      (acU T.decomposition.centers T.decomposition.radius)ᶜ R) :
    (T.refined.mesh R).tobzA.support =ᶠ[𝓝 q]
      (interior ((chartAt Plane (T.chart R : S)).symm ⁻¹'
        T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
          T.caps T.region R))ᶜ := by
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace Plane S
  exact s8S
    (chartAt Plane (T.chart R : S)).symm (T.refined.mesh R) (T.refined.source R)
    (d4p T.decomposition.centers T.decomposition.radius).isOpen_compl.connectedComponentIn
    (T.refined.cover R) (T.s8T R)
    hqs hq
theorem s8U (R : T.decomposition.regions) (q : Plane)
    (hq : q ∈ (T.refined.mesh R).tobzA.support) :
    (T.refined.mesh R).tobzA.support =ᶠ[𝓝 q]
      (interior ((chartAt Plane (T.chart R : S)).symm ⁻¹'
        T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
          T.caps T.region R))ᶜ :=
  T.fFV R q (T.refined.source R hq)
    (T.refined.cYP R (mem_image_of_mem _ hq))
omit [T2Space S] in
theorem s8w (g : RiemannianMetric 2 S)
    (R : T.decomposition.regions) (l : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l)
    (aRR : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ l = a • k)
    (u : (T.refined.mesh R).Triangle) (v : (T.refined.mesh R).Vertex) (hv : v ∈ u.1)
    (hzero : l ((T.refined.mesh R).position v) = 0)
    (hlocal : (T.refined.mesh R).tobzA.support =ᶠ[𝓝 ((T.refined.mesh R).position v)]
      {z | 0 ≤ l z}) :
    afF g (chartAt Plane (T.chart R : S)).symm (T.refined.mesh R)
      ((chartAt Plane (T.chart R : S)).symm ((T.refined.mesh R).position v)) = Real.pi := by
  obtain ⟨b, first, P, lP, lU⟩ := T.hoG R
  have hsource : (T.ce1 R).tobzA.support ⊆ (chartAt Plane (T.chart R : S)).target := by
    rw [← T.refined.support R]
    exact T.refined.source R
  have hmono : ((vE.single b b.ind).ac7
      (first ++ T.decomposition.bgW T.chart T.cut T.graphs
        T.chains T.bands T.caps T.region R)).aFJ l := by
    obtain ⟨k, hk, a, _, rfl⟩ := aRR
    exact jlk _ k
      ((vE.single b b.ind).dNG _
        (List.mem_append_right _ hk)) a
  have heq := T.refined.bxF R
  rw [lP] at heq hsource lU
  revert u v
  rw [heq]
  intro u v hv hzero hlocal
  have hpos : ((((vE.single b b.ind).ac7 first).amV P).ac7
      (T.decomposition.bgW T.chart T.cut T.graphs T.chains T.bands T.caps T.region R)).position v ∈
      (((vE.single b b.ind).ac7 first).amV P).tobzA.support := by
    rw [← vE.bxH _
      (T.decomposition.bgW T.chart T.cut T.graphs T.chains T.bands T.caps T.region R)]
    rw [vE.toPlaneComplex_support]
    exact mem_iUnion₂.mpr ⟨u.1, u.2, subset_convexHull ℝ _ ⟨v, hv, rfl⟩⟩
  apply s8V g
    (chartAt Plane (T.chart R : S)).symm b first _ P l hl hmono
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞)) hsource u v hv
    (lU hpos) hzero
  simpa only [vE.bxH] using hlocal
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qc S] [T2Space S]
  [Qi Plane S] [Qk (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem go8 (R : T.decomposition.regions) :
    (⋃ t : (T.refined.mesh R).Triangle,
      T.a7z (.inr (.inr ⟨R, t⟩)) ''
        (T.refinement.mesh (.inr (.inr ⟨R, t⟩))).tobzA.support) =
      (chartAt Plane (T.chart R : S)).symm '' (T.refined.mesh R).tobzA.support := by
  calc
    _ = ⋃ t : (T.refined.mesh R).Triangle,
        (chartAt Plane (T.chart R : S)).symm '' convexHull ℝ (range (acE (T.refined.mesh R) t)) := by
      apply iUnion_congr
      intro t
      rw [(T.refinement.subdivision (.inr (.inr ⟨R, t⟩))).support]
      rfl
    _ = _ := by rw [← image_iUnion, dNN]
theorem tbt
    (g : RiemannianMetric 2 S) (R : T.decomposition.regions) {q : S}
    (hq : q ∈ (chartAt Plane (T.chart R : S)).symm ''
      interior (T.refined.mesh R).tobzA.support)
    (i : T.Parent) (hi : ∀ t : (T.refined.mesh R).Triangle, i ≠ .inr (.inr ⟨R, t⟩)) :
    afF g (T.a7z i) (T.refinement.mesh i) q = 0 := by
  apply d4n
  apply hoh
    T.refinement.mesh T.a7z T.refinement.face
    (T.refinement.dyk T.dyl) T.refinement.aCZ
    T.refinement.bmb (fun t : (T.refined.mesh R).Triangle => .inr (.inr ⟨R, t⟩)) i hi
  rw [T.go8,
    gpp _ (T.refined.source R)]
  exact hq
theorem taQ
    (g : RiemannianMetric 2 S) (R : T.decomposition.regions)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 ∈ (chartAt Plane (T.chart R : S)).symm ''
      interior (T.refined.mesh R).tobzA.support) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  rw [T.cYO]
  have hsum : (∑ t : (T.refined.mesh R).Triangle,
      afF g (chartAt Plane (T.chart R : S)).symm
        (T.refinement.mesh (.inr (.inr ⟨R, t⟩))) q.1) =
      ∑ i : T.Parent, afF g (T.a7z i)
        (T.refinement.mesh i) q.1 := by
    apply Fintype.sum_of_injective (fun t : (T.refined.mesh R).Triangle =>
      (Sum.inr (Sum.inr ⟨R, t⟩) : T.Parent))
    · intro t u h
      simpa only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
    · intro i hi
      exact T.tbt g R hq i
        (fun t ht => hi ⟨t, ht.symm⟩)
    · intro t
      rfl
  rw [← hsum]
  exact T.tbu g R q hq
end PoincareMT.Topology.Surface.awe
end
end
section
open Set Topology
namespace OpenPartialHomeomorph
theorem kwU
    {K E : Type*} [TopologicalSpace K] [CompactSpace K] [ConnectedSpace K]
    [TopologicalSpace E] [T2Space E]
    (e : OpenPartialHomeomorph (K × ℝ) E)
    (f g : K → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hlt : ∀ q, f q < g q) {c d : ℝ}
    (hbound : ∀ q, c ≤ f q ∧ g q ≤ d)
    (hsource : {z : K × ℝ | f z.1 ≤ z.2 ∧ z.2 ≤ g z.1} ⊆ e.source) :
    let D : Set E := e '' {z : K × ℝ | f z.1 < z.2 ∧ z.2 < g z.1}
    IsOpen D ∧ IsConnected D ∧
      closure D = e '' {z : K × ℝ | f z.1 ≤ z.2 ∧ z.2 ≤ g z.1} ∧
      IsCompact (closure D) ∧
      frontier D = (Set.range fun q => e (q, f q)) ∪
        (Set.range fun q => e (q, g q)) := by
  let O : Set (K × ℝ) := {z | f z.1 < z.2 ∧ z.2 < g z.1}
  let B : Set (K × ℝ) := {z | f z.1 ≤ z.2 ∧ z.2 ≤ g z.1}
  let D : Set E := e '' O
  change IsOpen D ∧ IsConnected D ∧ closure D = e '' B ∧ _
  have hOB : O ⊆ B := fun _ hz => ⟨hz.1.le, hz.2.le⟩
  have bE5 : O ⊆ e.source := hOB.trans hsource
  have bvf : IsOpen O :=
    (isOpen_lt (hf.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (hg.comp continuous_fst))
  have bLP : IsOpen D := e.isOpen_image_of_subset_source bvf bE5
  have cfZ : IsConnected D :=
    (bW2 hf hg hlt).image e (e.continuousOn.mono bE5)
  have bGO : IsClosed B :=
    (isClosed_le (hf.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hg.comp continuous_fst))
  have hBcompact : IsCompact B :=
    (isCompact_univ.prod (isCompact_Icc : IsCompact (Icc c d))).of_isClosed_subset bGO
      (fun z hz => ⟨mem_univ _, (hbound z.1).1.trans hz.1, hz.2.trans (hbound z.1).2⟩)
  have rQ1 : IsCompact (e '' B) :=
    hBcompact.image_of_continuousOn (e.continuousOn.mono hsource)
  have hclosure : closure D = e '' B := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono hOB) rQ1.isClosed
    · rintro x ⟨⟨q, s⟩, hz, rfl⟩
      have hc : ContinuousAt (fun t : ℝ => e (q, t)) s :=
        (e.continuousOn.continuousAt (e.open_source.mem_nhds (hsource hz))).comp
          (continuous_const.prodMk continuous_id).continuousAt
      apply hc.continuousWithinAt.mem_closure (s := Ioo (f q) (g q))
      · rw [closure_Ioo (hlt q).ne]
        exact hz
      · intro t ht
        exact ⟨(q, t), ht, rfl⟩
  refine ⟨bLP, cfZ, hclosure, hclosure.symm ▸ rQ1, ?_⟩
  rw [frontier, bLP.interior_eq, hclosure]
  apply Subset.antisymm
  · rintro x ⟨⟨⟨q, s⟩, hz, rfl⟩, hn⟩
    rcases eq_or_lt_of_le hz.1 with he | hl
    · exact Or.inl ⟨q, congrArg (fun t => e (q, t)) he⟩
    · rcases eq_or_lt_of_le hz.2 with he | hr
      · exact Or.inr ⟨q, congrArg (fun t => e (q, t)) he.symm⟩
      · exact False.elim (hn ⟨(q, s), ⟨hl, hr⟩, rfl⟩)
  · rintro x (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · have hz : (q, f q) ∈ B := ⟨le_rfl, (hlt q).le⟩
      refine ⟨⟨(q, f q), hz, rfl⟩, ?_⟩
      rintro ⟨z, hzo, he⟩
      have hez : z = (q, f q) := e.injOn (bE5 hzo) (hsource hz) he
      rw [hez] at hzo
      exact (lt_irrefl (f q)) hzo.1
    · have hz : (q, g q) ∈ B := ⟨(hlt q).le, le_rfl⟩
      refine ⟨⟨(q, g q), hz, rfl⟩, ?_⟩
      rintro ⟨z, hzo, he⟩
      have hez : z = (q, g q) := e.injOn (bE5 hzo) (hsource hz) he
      rw [hez] at hzo
      exact (lt_irrefl (g q)) hzo.2
end OpenPartialHomeomorph
end
section
open Set
open scoped Manifold ContDiff
universe u v w
theorem Diffeomorph.adc2
    {E : Type u} [Qb E] [Qe ℝ E]
    [CompleteSpace E]
    {H : Type v} [Qc H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {K : Type w} [Qc K] [Qi H K]
    [Qk I ∞ K]
    (L : ℝ) (hL : 0 < L) (upper : K → ℝ)
    (j4 : Qg I 𝓘(ℝ, ℝ) ∞ upper)
    (hbound : ∀ q : K, L ≤ upper q) :
    ∃ G : Ql (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (K × ℝ) (K × ℝ) ∞,
      (∀ z : K × ℝ,
        G z = (z.1, z.2 + (upper z.1 - L) *
          Real.smoothTransition (2 * z.2 / L))) ∧
      (∀ z : K × ℝ, (G.symm z).1 = z.1) ∧
      EqOn (G : K × ℝ → K × ℝ) id (univ ×ˢ Iic (0 : ℝ)) ∧
      EqOn (G.symm : K × ℝ → K × ℝ) id (univ ×ˢ Iic (0 : ℝ)) ∧
      (G : K × ℝ → K × ℝ) '' (univ ×ˢ Ioo (-L) L) =
        {z : K × ℝ | -L < z.2 ∧ z.2 < upper z.1} ∧
      (G : K × ℝ → K × ℝ) ⁻¹'
          {z : K × ℝ | -L < z.2 ∧ z.2 < upper z.1} =
        univ ×ˢ Ioo (-L) L := by
  classical
  let beta : ℝ → ℝ := fun t => Real.smoothTransition (2 * t / L)
  have aam : ContDiff ℝ ∞ beta :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).div_const L)
  have adc3 : Monotone beta := by
    intro x y hxy
    exact Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (by norm_num)) hL.le)
  have adc4 (t : ℝ) : 0 ≤ beta t := Real.smoothTransition.nonneg _
  have adc5 (t : ℝ) : beta t ≤ 1 := Real.smoothTransition.le_one _
  have rQ6 (t : ℝ) (ht : t ≤ 0) : beta t = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht) hL.le)
  have adc6 : beta L = 1 :=
    Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hL).mpr (by linarith))
  let f : K × ℝ → ℝ := fun z => z.2 + (upper z.1 - L) * beta z.2
  have o9 : ContDiff ℝ ∞
      (fun z : ℝ × ℝ => z.2 + (z.1 - L) * beta z.2) :=
    contDiff_snd.add
      ((contDiff_fst.sub contDiff_const).mul (aam.comp contDiff_snd))
  have hpair : Qg (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : K × ℝ => (upper z.1, z.2)) :=
    (j4.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hf : Qg (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f :=
    o9.comp_contMDiff hpair
  have hnonneg (q : K) : 0 ≤ upper q - L := sub_nonneg.mpr (hbound q)
  have hpos (q : K) (t : ℝ) : 0 < deriv (fun r : ℝ => f (q, r)) t := by
    have hb : Qo beta (deriv beta t) t :=
      ((aam.differentiable (by simp)) t).hasDerivAt
    have hd := (hasDerivAt_id t).add (hb.const_mul (upper q - L))
    have hderiv : deriv (fun r : ℝ => r + (upper q - L) * beta r) t =
        1 + (upper q - L) * deriv beta t := by
      simpa only [Pi.add_def, id_eq] using hd.deriv
    change 0 < deriv (fun r : ℝ => r + (upper q - L) * beta r) t
    rw [hderiv]
    have hp : 0 ≤ (upper q - L) * deriv beta t :=
      mul_nonneg (hnonneg q) adc3.deriv_nonneg
    linarith
  have jG (q : K) (t : ℝ) : t ≤ f (q, t) :=
    le_add_of_nonneg_right (mul_nonneg (hnonneg q) (adc4 t))
  have adc7 (q : K) (t : ℝ) : f (q, t) ≤ t + (upper q - L) := by
    have h := mul_le_mul_of_nonneg_left (adc5 t) (hnonneg q)
    simpa only [f, mul_one, add_comm] using add_le_add_left h t
  have hsurj (q : K) : Function.Surjective (fun t : ℝ => f (q, t)) := by
    intro y
    have hc : Qp (fun t : ℝ => f (q, t)) := by
      change Continuous (fun t : ℝ => t + (upper q - L) * beta t)
      have ha : Qp (fun _ : ℝ => upper q - L) := continuous_const
      exact continuous_id.add (ha.mul aam.continuous)
    exact mem_range_of_exists_le_of_exists_ge hc
      ⟨y - (upper q - L), by
        have h := adc7 q (y - (upper q - L))
        linarith⟩
      ⟨y, jG q y⟩
  have hmono (q : K) : StrictMono (fun t : ℝ => f (q, t)) :=
    strictMono_of_deriv_pos (hpos q)
  have adc8 (q : K) : f (q, -L) = -L := by
    simp only [f, rQ6 (-L) (neg_nonpos.mpr hL.le), mul_zero, add_zero]
  have adc9 (q : K) : f (q, L) = upper q := by
    simp only [f, adc6, mul_one]
    ring
  obtain ⟨G, hG, hGi⟩ :=
    Diffeomorph.iew (Diffeomorph.refl I K ∞) f hf hpos hsurj
  have oA (z : K × ℝ) : G z = (z.1, f z) := by
    simpa only [Diffeomorph.coe_refl, id_eq] using hG z
  have hfix : EqOn (G : K × ℝ → K × ℝ) id (univ ×ˢ Iic (0 : ℝ)) := by
    intro z hz
    change G z = z
    rw [oA]
    apply Prod.ext
    · rfl
    · change z.2 + (upper z.1 - L) * beta z.2 = z.2
      rw [rQ6 z.2 hz.2, mul_zero, add_zero]
  have cUl : EqOn (G.symm : K × ℝ → K × ℝ) id
      (univ ×ˢ Iic (0 : ℝ)) := by
    intro z hz
    change G.symm z = z
    calc
      G.symm z = G.symm (G z) := congrArg G.symm (hfix hz).symm
      _ = z := G.symm_apply_apply z
  have hmem (z : K × ℝ) :
      G z ∈ {y : K × ℝ | -L < y.2 ∧ y.2 < upper y.1} ↔
        z ∈ univ ×ˢ Ioo (-L) L := by
    rw [oA]
    have hlo := (hmono z.1).lt_iff_lt (a := -L) (b := z.2)
    have hhi := (hmono z.1).lt_iff_lt (a := z.2) (b := L)
    rw [adc8] at hlo
    rw [adc9] at hhi
    change (-L < f (z.1, z.2) ∧ f (z.1, z.2) < upper z.1) ↔
      z.1 ∈ univ ∧ (-L < z.2 ∧ z.2 < L)
    constructor
    · intro hz
      exact ⟨mem_univ _, hlo.mp hz.1, hhi.mp hz.2⟩
    · intro hz
      exact ⟨hlo.mpr hz.2.1, hhi.mpr hz.2.2⟩
  have aHl : (G : K × ℝ → K × ℝ) ⁻¹'
      {z : K × ℝ | -L < z.2 ∧ z.2 < upper z.1} =
        univ ×ˢ Ioo (-L) L := by
    ext z
    exact hmem z
  have himage : (G : K × ℝ → K × ℝ) '' (univ ×ˢ Ioo (-L) L) =
      {z : K × ℝ | -L < z.2 ∧ z.2 < upper z.1} := by
    apply Subset.antisymm
    · rintro y ⟨z, hz, rfl⟩
      exact (hmem z).mpr hz
    · intro y hy
      refine ⟨G.symm y, (hmem (G.symm y)).mp ?_, G.apply_symm_apply y⟩
      simpa only [G.apply_symm_apply] using hy
  refine ⟨G, ?_, ?_, hfix, cUl, himage, aHl⟩
  · intro z
    simpa only [f, beta] using oA z
  · intro z
    simpa only [Diffeomorph.symm_refl, Diffeomorph.coe_refl, id_eq] using (hGi z).1
end
section
open Set
open scoped Manifold ContDiff Topology
universe u v w u' v' w'
namespace OpenPartialHomeomorph
variable {E : Type u} [Qb E] [Qe ℝ E]
  [CompleteSpace E] {H : Type v} [Qc H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {K : Type w} [Qc K] [Qi H K]
  [Qk I ∞ K] [CompactSpace K]
  {E' : Type u'} [Qb E'] [Qe ℝ E']
  {H' : Type v'} [Qc H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type w'} [Qc M] [Qi H' M]
  [Qk J ∞ M]
set_option linter.unusedSectionVars false in
theorem g04
    (e : Qa (K × ℝ) M) (f g : K → ℝ)
    (hf : Qg I 𝓘(ℝ, ℝ) ∞ f)
    (hg : Qg I 𝓘(ℝ, ℝ) ∞ g)
    (hlt : ∀ q : K, f q < g q)
    (aa9 : {z : K × ℝ | f z.1 ≤ z.2 ∧ z.2 ≤ g z.1} ⊆ e.source)
    (he : Qd (I.prod 𝓘(ℝ, ℝ)) J ∞ e e.source)
    (hei : Qd J (I.prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 1 / 8 ∧
      ∀ eta : ℝ, 0 < eta → eta ≤ delta →
        ∃ c : Qa (K × ℝ) M,
          c.source = univ ×ˢ Ioo (-eta) (1 + eta) ∧
          Qd (I.prod 𝓘(ℝ, ℝ)) J ∞ c c.source ∧
          Qd J (I.prod 𝓘(ℝ, ℝ)) ∞ c.symm c.target ∧
          (∀ z : K × ℝ,
            c z = e (z.1, f z.1 + z.2 * (g z.1 - f z.1))) ∧
          c '' (univ ×ˢ Icc (0 : ℝ) 1) =
            e '' {z : K × ℝ | f z.1 ≤ z.2 ∧ z.2 ≤ g z.1} ∧
          range (fun q : K => c (q, 0)) = range (fun q : K => e (q, f q)) ∧
          range (fun q : K => c (q, 1)) = range (fun q : K => e (q, g q)) := by
  have oT (q : K) : 0 < g q - f q := sub_pos.mpr (hlt q)
  let F : K × ℝ → ℝ := fun z => f z.1 + z.2 * (g z.1 - f z.1)
  have hF : Qg (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F :=
    (hf.comp contMDiff_fst).add
      (contMDiff_snd.mul ((hg.comp contMDiff_fst).sub (hf.comp contMDiff_fst)))
  have hpos (q : K) (s : ℝ) : 0 < deriv (fun t : ℝ => F (q, t)) s := by
    have hd : Qo (fun t : ℝ => F (q, t)) (g q - f q) s := by
      simpa only [F, one_mul, id_eq] using
        (((hasDerivAt_id s).mul_const (g q - f q)).const_add (f q))
    rw [hd.deriv]
    exact oT q
  have hsurj (q : K) : Function.Surjective (fun t : ℝ => F (q, t)) := by
    intro s
    refine ⟨(s - f q) / (g q - f q), ?_⟩
    dsimp only [F]
    rw [div_mul_cancel₀ _ (ne_of_gt (oT q))]
    ring
  obtain ⟨D, hD, _⟩ :=
    Diffeomorph.iew (Diffeomorph.refl I K ∞) F hF hpos hsurj
  have kwm (z : K × ℝ) : D z = (z.1, F z) := hD z
  let b := D.toHomeomorph.toOpenPartialHomeomorph.trans e
  have hb : Qd (I.prod 𝓘(ℝ, ℝ)) J ∞ b b.source :=
    he.comp D.contMDiff.contMDiffOn (fun _ hz => hz.2)
  have hbi : Qd J (I.prod 𝓘(ℝ, ℝ)) ∞ b.symm b.target :=
    D.symm.contMDiff.comp_contMDiffOn (hei.mono (fun _ hz => hz.1))
  have csS {z : K × ℝ} (hz : z ∈ univ ×ˢ Icc (0 : ℝ) 1) :
      f z.1 ≤ F z ∧ F z ≤ g z.1 := by
    have hlo := mul_nonneg hz.2.1 (oT z.1).le
    have hhi := mul_nonneg (sub_nonneg.mpr hz.2.2) (oT z.1).le
    dsimp only [F]
    constructor <;> nlinarith
  have hclosed : univ ×ˢ Icc (0 : ℝ) 1 ⊆ b.source := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    change D z ∈ e.source
    rw [kwm]
    exact aa9 (csS hz)
  obtain ⟨U, V, _, hV, hU, hI, hUV⟩ :=
    generalized_tube_lemma (isCompact_univ : Qh (univ : Set K))
      (isCompact_Icc : Qh (Icc (0 : ℝ) 1)) b.open_source hclosed
  obtain ⟨r0, hr0, eAX⟩ :=
    Metric.mem_nhds_iff.mp (hV.mem_nhds (hI (show (0 : ℝ) ∈ Icc 0 1 by norm_num)))
  obtain ⟨r1, hr1, frY⟩ :=
    Metric.mem_nhds_iff.mp (hV.mem_nhds (hI (show (1 : ℝ) ∈ Icc 0 1 by norm_num)))
  let m : ℝ := min r0 (min r1 (1 / 8))
  have hm : 0 < m := by dsimp only [m]; positivity
  have hm0 : m ≤ r0 := min_le_left _ _
  have hm1 : m ≤ r1 := (min_le_right _ _).trans (min_le_left _ _)
  have hm8 : m ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let delta : ℝ := m / 2
  have akF : 0 < delta := by dsimp only [delta]; positivity
  have hd0 : delta < r0 := by dsimp only [delta]; linarith
  have hd1 : delta < r1 := by dsimp only [delta]; linarith
  have hd8 : delta < 1 / 8 := by dsimp only [delta]; linarith
  have aMf : univ ×ˢ Ioo (-delta) (1 + delta) ⊆ b.source := by
    intro z hz
    apply hUV
    refine ⟨hU (mem_univ _), ?_⟩
    by_cases hlo : z.2 < 0
    · apply eAX
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [hz.2.1], by linarith⟩
    by_cases hhi : 1 < z.2
    · apply frY
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith, by linarith [hz.2.2]⟩
    exact hI ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩
  refine ⟨delta, akF, hd8, ?_⟩
  intro eta _heta jh
  let S : Set (K × ℝ) := univ ×ˢ Ioo (-eta) (1 + eta)
  have hS : S ⊆ b.source := by
    intro z hz
    exact aMf ⟨mem_univ _, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hSopen : IsOpen S := isOpen_univ.prod isOpen_Ioo
  let c := b.restrOpen S hSopen
  have fWk (z : K × ℝ) :
      c z = e (z.1, f z.1 + z.2 * (g z.1 - f z.1)) := by
    change e (D z) = _
    rw [kwm]
  refine ⟨c, inter_eq_right.mpr hS, hb.mono inter_subset_left,
    hbi.mono inter_subset_left, fWk, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      exact ⟨(z.1, F z), csS hz, (fWk z).symm⟩
    · rintro x ⟨z, hz, rfl⟩
      let t : ℝ := (z.2 - f z.1) / (g z.1 - f z.1)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz.1) (oT z.1).le
      have ht1 : t ≤ 1 := (div_le_one (oT z.1)).mpr (by linarith [hz.2])
      refine ⟨(z.1, t), ⟨mem_univ _, ht0, ht1⟩, ?_⟩
      rw [fWk]
      congr 1
      apply Prod.ext
      · rfl
      dsimp only [t]
      rw [div_mul_cancel₀ _ (ne_of_gt (oT z.1))]
      ring
  · congr 1
    funext q
    rw [fWk]
    simp
  · congr 1
    funext q
    rw [fWk]
    simp
end OpenPartialHomeomorph
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem axp.adgZ
    {M : Type u} [Qc M]
    [Qi (Qf ℝ (Fin 3)) M]
    [Qk (𝓡 3) ∞ M] [Qn M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (H : axp g) (oL : H.X = Set.univ)
    (N : d9 g) (hN : N ∈ H.vP)
    (nqG : N.bAz) (q : aZ) :
    ∃ γ : Path
        (N.cO (q, -N.epsilon⁻¹ / 2))
        (N.cO (q, N.epsilon⁻¹ / 2)),
      ∃ F : Set (d9 g),
        F.Finite ∧ F ⊆ H.vP ∧
        (∀ t, γ t ∈ connectedComponent N.center \ N.lK) ∧
        Set.range γ ⊆ ⋃ R ∈ F,
          R.region (-H.epsilon⁻¹ / 2) (H.epsilon⁻¹ / 2) := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (Qf ℝ (Fin 3)) M
  let U : Set M := connectedComponent N.center \ N.lK
  have hUopen : IsOpen U :=
    IsOpen.sdiff (isOpen_connectedComponent (x := N.center)) N.cl2
  have cqj : IsPathConnected U :=
    hUopen.isConnected_iff_isPathConnected.mp nqG
  have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hLH : 0 < H.epsilon⁻¹ := by
    rw [← H.aR8 N hN]
    exact hL
  have hpoint {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
      (hs0 : s ≠ 0) : N.cO (q, s) ∈ U := by
    refine ⟨N.a86
      (N.acj ⟨mem_univ _, hs⟩), ?_⟩
    intro agO
    have hzero := ((N.aDr _).mp agO).2
    rw [N.aon (q, s) hs] at hzero
    exact hs0 hzero
  have aec : N.cO (q, -N.epsilon⁻¹ / 2) ∈ U := by
    apply hpoint
    · constructor <;> linarith
    · linarith
  have aeB : N.cO (q, N.epsilon⁻¹ / 2) ∈ U := by
    apply hpoint
    · constructor <;> linarith
    · linarith
  obtain ⟨γ, hγ⟩ := cqj.joinedIn _ aec _ aeB
  have hcompact : Qh (Set.range γ) := isCompact_range γ.continuous
  have agG (R : d9 g) :
      R.center ∈ R.region (-H.epsilon⁻¹ / 2) (H.epsilon⁻¹ / 2) := by
    have hc := (R.aDr R.center).mp R.aay
    refine ⟨hc.1, ?_, ?_⟩
    · rw [hc.2]
      linarith
    · rw [hc.2]
      linarith
  have hcover : Set.range γ ⊆ ⋃ R ∈ H.vP,
      R.region (-H.epsilon⁻¹ / 2) (H.epsilon⁻¹ / 2) := by
    intro x _hx
    have hxH : x ∈ H.X := by rw [oL]; exact mem_univ x
    obtain ⟨R, hR, hcenter⟩ := H.bCK x hxH
    refine mem_iUnion₂.mpr ⟨R, hR, ?_⟩
    rw [← hcenter]
    exact agG R
  obtain ⟨F, gPa, gxX, c14⟩ :=
    hcompact.elim_finite_subcover_image
      (b := H.vP)
      (c := fun R : d9 g =>
        R.region (-H.epsilon⁻¹ / 2) (H.epsilon⁻¹ / 2))
      (fun R _hR => R.a5F _ _) hcover
  exact ⟨γ, F, gxX, gPa, hγ, c14⟩
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qi (Qf ℝ (Fin 3)) M]
  [Qk (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem kwq (N : d9 g) (a b : ℝ)
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹) :
    Qh (N.cO '' (univ ×ˢ Icc a b)) := by
  apply ((isCompact_univ : Qh (univ : Set aZ)).prod
    isCompact_Icc).image_of_continuousOn
  apply N.acz.continuousOn.mono
  rintro ⟨q, s⟩ ⟨hq, hs⟩
  exact ⟨hq, ha.trans_le hs.1, hs.2.trans_lt hb⟩
variable {ι : Type v} (N : ι → d9 g) (a b : ι → ℝ)
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qi (Qf ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private noncomputable def ac8n (N : d9 g) {s r : ℝ}
    (hlo : -N.epsilon⁻¹ < s - r) (hhi : s + r < N.epsilon⁻¹) :
    (aZ × Ioo (-r) r) ≃ₜ N.region (s - r) (s + r) where
  toFun z := ⟨N.cO (z.1, s + z.2), by
    have hz : s + (z.2 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      constructor <;> linarith [z.2.property.1, z.2.property.2]
    refine ⟨N.acj ⟨mem_univ _, hz⟩, ?_⟩
    rw [N.aon _ hz]
    change s - r < s + (z.2 : ℝ) ∧ s + (z.2 : ℝ) < s + r
    constructor <;> linarith [z.2.property.1, z.2.property.2]⟩
  invFun x := ((N.dD x).1,
    ⟨(N.dD x).2 - s, by
      constructor <;> linarith [x.property.2.1, x.property.2.2]⟩)
  left_inv z := by
    have hz : s + (z.2 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      constructor <;> linarith [z.2.property.1, z.2.property.2]
    apply Prod.ext
    · change (N.dD (N.cO (z.1, s + (z.2 : ℝ)))).1 = z.1
      exact congrArg Prod.fst (N.aon (z.1, s + (z.2 : ℝ)) hz)
    · apply Subtype.ext
      change (N.dD (N.cO (z.1, s + (z.2 : ℝ)))).2 - s = _
      rw [N.aon _ hz]
      dsimp only
      ring
  right_inv x := by
    apply Subtype.ext
    change N.cO ((N.dD x).1,
      s + ((N.dD x).2 - s)) = x
    rw [show s + ((N.dD x).2 - s) = (N.dD x).2 by ring]
    exact N.an7 x.property.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply N.acz.continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_const.add
        (continuous_subtype_val.comp continuous_snd)))
    intro z
    refine ⟨mem_univ _, ?_⟩
    change s + (z.2 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    constructor <;> linarith [z.2.property.1, z.2.property.2]
  continuous_invFun := by
    have hc : Qp (fun x : N.region (s - r) (s + r) => N.dD x) :=
      N.afX.continuousOn.comp_continuous continuous_subtype_val
        (fun x => x.property.1)
    exact hc.fst.prodMk ((hc.snd.sub continuous_const).subtype_mk _)
theorem rPl
    [MeasurableSpace M] [BorelSpace M] [T3Space M]
    (N : d9 g) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    let S := range (fun q : aZ => N.cO (q, s))
    ∀ a b : M, a ∉ S → b ∉ S →
      connectedComponentIn Sᶜ a ≠ connectedComponentIn Sᶜ b →
      S ⊆ frontier (connectedComponentIn Sᶜ a) ∩
        frontier (connectedComponentIn Sᶜ b) →
      frontier (connectedComponentIn Sᶜ a) = S ∧
        frontier (connectedComponentIn Sᶜ b) = S ∧
        IsClopen (connectedComponentIn Sᶜ a ∪ S ∪ connectedComponentIn Sᶜ b) ∧
        IsConnected (connectedComponentIn Sᶜ a ∪ S ∪ connectedComponentIn Sᶜ b) ∧
        connectedComponentIn Sᶜ a ∪ S ∪ connectedComponentIn Sᶜ b =
          connectedComponent a := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  dsimp only
  intro a b ha hb hne cW
  have hm : 0 < min (s + N.epsilon⁻¹) (N.epsilon⁻¹ - s) := by
    apply lt_min <;> linarith [hs.1, hs.2]
  obtain ⟨r, hr, cQ⟩ := exists_between hm
  have hlo : -N.epsilon⁻¹ < s - r := by linarith [(lt_min_iff.mp cQ).1]
  have hhi : s + r < N.epsilon⁻¹ := by linarith [(lt_min_iff.mp cQ).2]
  let e := N.ac8n hlo hhi
  have he : range (fun q : aZ =>
      (e (q, ⟨0, neg_lt_zero.mpr hr, hr⟩) : M)) =
      range (fun q : aZ => N.cO (q, s)) := by
    congr 1
    funext q
    change N.cO (q, s + 0) = N.cO (q, s)
    rw [add_zero]
  have h := Poincare.Topology.jB7 hr
    (N.a5F (s - r) (s + r)) e (a := a) (b := b)
  dsimp only at h
  rw [he] at h
  exact h ha hb hne cW
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.aaz
theorem rOZ
    {M : Type u} [Qc M]
    [Qi (Qf ℝ (Fin 3)) M]
    [Qk (𝓡 3) ∞ M] [Qn M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (C : aaz g epsilon) {a b : ℤ}
    (hshape : C.shape = ae6.finite a b)
    (aG2 : ∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
      closure ((C.b9 i).region (epsilon⁻¹ / 2) epsilon⁻¹) ⊆
          (C.b9 (i + 1)).carrier ∧
        closure ((C.b9 (i + 1)).region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) ⊆
          (C.b9 i).carrier) :
    frontier (⋃ i ∈ C.shape.active, (C.b9 i).carrier) ⊆
      closure ((C.b9 a).region (-epsilon⁻¹) 0) ∪
        closure ((C.b9 b).region 0 epsilon⁻¹) := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  have hfinite : C.shape.active.Finite := by
    rw [hshape]
    exact Set.finite_Icc a b
  have hopen : IsOpen (⋃ i ∈ C.shape.active, (C.b9 i).carrier) :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (C.b9 i).rO
  intro x hx
  rw [hopen.frontier_eq] at hx
  have cEr := hx.1
  rw [hfinite.closure_biUnion] at cEr
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp cEr
  obtain ⟨hai, hib⟩ := (aaD i).mp hi
  have he : (C.b9 i).epsilon = epsilon := C.aaX i hi
  have aqp : 0 < epsilon := he ▸ (C.b9 i).epsilon_pos
  have hL : 0 < epsilon⁻¹ := inv_pos.mpr aqp
  have hout (j : ℤ) (hj : j ∈ C.shape.active) : x ∉ (C.b9 j).carrier := by
    intro hxj
    exact hx.2 (mem_iUnion₂.mpr ⟨j, hj, hxj⟩)
  let K := (C.b9 i).cO ''
    (univ ×ˢ Icc (-epsilon⁻¹ / 2) (epsilon⁻¹ / 2))
  have aB9 : IsClosed K := by
    apply ((C.b9 i).aOz ?_ ?_).isClosed
    · rw [he]
      linarith
    · rw [he]
      linarith
  have hKsub : K ⊆ (C.b9 i).carrier := by
    rintro y ⟨z, hz, rfl⟩
    apply (C.b9 i).acj
    refine ⟨mem_univ _, ?_, ?_⟩ <;> rw [he] <;> linarith [hz.2.1, hz.2.2]
  have hcover : (C.b9 i).carrier ⊆
      K ∪ (C.b9 i).region (-epsilon⁻¹) (-epsilon⁻¹ / 2) ∪
        (C.b9 i).region (epsilon⁻¹ / 2) epsilon⁻¹ := by
    intro y hy
    have bHz := ((C.b9 i).aa3 y hy).2
    rw [he] at bHz
    by_cases hneg : ((C.b9 i).dD y).2 < -epsilon⁻¹ / 2
    · exact Or.inl (Or.inr ⟨hy, bHz.1, hneg⟩)
    by_cases hpos : epsilon⁻¹ / 2 < ((C.b9 i).dD y).2
    · exact Or.inr ⟨hy, hpos, bHz.2⟩
    exact Or.inl (Or.inl ⟨(C.b9 i).dD y,
      ⟨mem_univ _, le_of_not_gt hneg, le_of_not_gt hpos⟩,
      (C.b9 i).an7 hy⟩)
  have eBw := closure_mono hcover hxi
  rw [closure_union, closure_union, aB9.closure_eq] at eBw
  rcases eBw with (hxK | hxneg) | hxpos
  · exact (hout i hi (hKsub hxK)).elim
  · have hia : i = a := by
      by_contra hne
      have aeH : i - 1 ∈ C.shape.active :=
        (aaD _).mpr (by constructor <;> omega)
      have hnext : i - 1 + 1 ∈ C.shape.active := by simpa using hi
      have hsub := (aG2 (i - 1) aeH hnext).2
      have eSx : x ∈ (C.b9 (i - 1)).carrier :=
        hsub (by simpa using hxneg)
      exact hout (i - 1) aeH eSx
    left
    rw [hia] at hxneg
    have hsub : (C.b9 a).region (-epsilon⁻¹) (-epsilon⁻¹ / 2) ⊆
        (C.b9 a).region (-epsilon⁻¹) 0 := by
      intro y hy
      exact ⟨hy.1, hy.2.1, by linarith [hy.2.2]⟩
    exact closure_mono hsub hxneg
  · have hib : i = b := by
      by_contra hne
      have hnext : i + 1 ∈ C.shape.active :=
        (aaD _).mpr (by constructor <;> omega)
      exact hout (i + 1) hnext ((aG2 i hi hnext).1 hxpos)
    right
    rw [hib] at hxpos
    have hsub : (C.b9 b).region (epsilon⁻¹ / 2) epsilon⁻¹ ⊆
        (C.b9 b).region 0 epsilon⁻¹ := by
      intro y hy
      exact ⟨hy.1, by linarith [hy.2.1], hy.2.2⟩
    exact closure_mono hsub hxpos
theorem rOX
    {M : Type u} [Qc M]
    [Qi (Qf ℝ (Fin 3)) M]
    [Qk (𝓡 3) ∞ M] [Qn M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (H : axp g) (C : aaz g H.epsilon)
    {a b : ℤ} (hshape : C.shape = ae6.finite a b)
    (aG2 : ∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
      closure ((C.b9 i).region (H.epsilon⁻¹ / 2) H.epsilon⁻¹) ⊆
          (C.b9 (i + 1)).carrier ∧
        closure ((C.b9 (i + 1)).region (-H.epsilon⁻¹) (-H.epsilon⁻¹ / 2)) ⊆
          (C.b9 i).carrier)
    (hsource : C.axq = H.vP)
    (nZ : (H.X ∩ (⋃ i ∈ C.shape.active, (C.b9 i).carrier)).Nonempty)
    (hnot : ¬ H.X ⊆ ⋃ i ∈ C.shape.active, (C.b9 i).carrier) :
    ∃ N' : d9 g,
      N' ∈ C.axq ∧ N'.epsilon = H.epsilon ∧
      N'.center ∈ H.X ∧
      N'.center ∉ (⋃ i ∈ C.shape.active, (C.b9 i).carrier) ∧
      (N'.center ∈ closure ((C.b9 a).region (-H.epsilon⁻¹) 0) ∨
        N'.center ∈ closure ((C.b9 b).region 0 H.epsilon⁻¹)) := by
  classical
  have hopen : IsOpen (⋃ i ∈ C.shape.active, (C.b9 i).carrier) :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (C.b9 i).rO
  have alQ : ¬ closure (⋃ i ∈ C.shape.active, (C.b9 i).carrier) ∩ H.X ⊆
      ⋃ i ∈ C.shape.active, (C.b9 i).carrier := by
    intro hsub
    exact hnot (H.bho.2.subset_of_closure_inter_subset hopen nZ hsub)
  obtain ⟨y, hy, aoF⟩ := Set.not_subset.mp alQ
  have auv : y ∈ frontier (⋃ i ∈ C.shape.active, (C.b9 i).carrier) := by
    rw [hopen.frontier_eq]
    exact ⟨hy.1, aoF⟩
  have cRA := C.rOZ hshape aG2 auv
  obtain ⟨N', hN', hcenter⟩ := H.bCK y hy.2
  refine ⟨N', hsource.symm ▸ hN', H.aR8 N' hN', ?_, ?_, ?_⟩
  · simpa only [hcenter] using hy.2
  · simpa only [hcenter] using aoF
  · simpa only [hcenter, mem_union] using cRA
end PoincareMT.aaz
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem adh3
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
    (N : d9 g)
    (e : OpenPartialHomeomorph e8 M)
    (hsource : e.source = N.acG)
    (htarget : e.target = N.carrier)
    (hsmooth : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e e.source)
    (yQ : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target)
    (ju : ∀ z ∈ e.source, (N.dD (e z)).2 = z.2)
    (hzero : ∀ q : aZ, e (q, 0) = N.cO (q, 0)) :
    let L := N.epsilon⁻¹
    let rho : ℝ → ℝ := fun s =>
      (1 - Real.smoothTransition ((s + 3 * L / 4) / (L / 4))) * s
    let H : Set e8 := univ ×ˢ Ioi (-L)
    ∃ A : OpenPartialHomeomorph e8 e8,
      A.source = H ∧ A.target = H ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ A H ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ A.symm H ∧
      (∀ z ∈ H,
        A z = ((N.dD (e (z.1, rho z.2))).1, z.2) ∧
        A.symm z = ((e.symm (N.cO (z.1, rho z.2))).1, z.2)) ∧
      (∀ z ∈ H, (A z).2 = z.2 ∧ (A.symm z).2 = z.2) ∧
      (∀ z ∈ N.acG, z.2 ≤ -(3 * L / 4) →
        A z = N.dD (e z) ∧
        A.symm z = e.symm (N.cO z)) ∧
      (∀ z ∈ H, -L / 2 ≤ z.2 → A z = z ∧ A.symm z = z) ∧
      (∀ upper : aZ → ℝ, (∀ q, L ≤ upper q) →
        let V : Set e8 := {z | -L < z.2 ∧ z.2 < upper z.1}
        A '' V = V ∧ A.symm '' V = V ∧
        H ∩ A ⁻¹' V = V ∧ H ∩ A.symm ⁻¹' V = V) := by
  classical
  let L : ℝ := N.epsilon⁻¹
  let rho : ℝ → ℝ := fun s =>
    (1 - Real.smoothTransition ((s + 3 * L / 4) / (L / 4))) * s
  let H : Set e8 := univ ×ˢ Ioi (-L)
  change ∃ A : OpenPartialHomeomorph e8 e8,
    A.source = H ∧ A.target = H ∧
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ A H ∧
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ A.symm H ∧
    (∀ z ∈ H,
      A z = ((N.dD (e (z.1, rho z.2))).1, z.2) ∧
      A.symm z = ((e.symm (N.cO (z.1, rho z.2))).1, z.2)) ∧
    (∀ z ∈ H, (A z).2 = z.2 ∧ (A.symm z).2 = z.2) ∧
    (∀ z ∈ N.acG, z.2 ≤ -(3 * L / 4) →
      A z = N.dD (e z) ∧
      A.symm z = e.symm (N.cO z)) ∧
    (∀ z ∈ H, -L / 2 ≤ z.2 → A z = z ∧ A.symm z = z) ∧
    (∀ upper : aZ → ℝ, (∀ q, L ≤ upper q) →
      let V : Set e8 := {z | -L < z.2 ∧ z.2 < upper z.1}
      A '' V = V ∧ A.symm '' V = V ∧
      H ∩ A ⁻¹' V = V ∧ H ∩ A.symm ⁻¹' V = V)
  have hL : 0 < L := by
    dsimp [L]
    exact inv_pos.mpr N.epsilon_pos
  have kwT : ContDiff ℝ ∞ rho := by
    dsimp [rho]
    exact (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp
        ((contDiff_id.add contDiff_const).div_const (L / 4)))).mul contDiff_id
  have rTR {s : ℝ} (hs : s ≤ -3 * L / 4) : rho s = s := by
    have harg : (s + 3 * L / 4) / (L / 4) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · positivity
    dsimp [rho]
    rw [Real.smoothTransition.zero_of_nonpos harg]
    ring
  have nrB {s : ℝ} (hs : -L / 2 ≤ s) : rho s = 0 := by
    have harg : 1 ≤ (s + 3 * L / 4) / (L / 4) := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < L / 4)).2
      linarith
    dsimp [rho]
    rw [Real.smoothTransition.one_of_one_le harg]
    ring
  have i5N {s : ℝ} (hs : -L < s) : rho s ∈ Ioo (-L) L := by
    by_cases tW : -L / 2 ≤ s
    · rw [nrB tW]
      constructor <;> linarith
    · have bLj : s < -L / 2 := lt_of_not_ge tW
      let t : ℝ := Real.smoothTransition ((s + 3 * L / 4) / (L / 4))
      have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
      have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
      have eph : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have jnR : 1 - t ≤ 1 := by linarith
      have nqQ : 0 ≤ -s := by linarith
      have nW : s ≤ (1 - t) * s := by
        nlinarith [mul_nonneg eph nqQ]
      have adi6 : s ≤ 0 := by linarith
      have j4 : (1 - t) * s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos eph adi6
      dsimp [rho, t]
      exact ⟨lt_of_lt_of_le hs nW, lt_of_le_of_lt j4 (by linarith)⟩
  have i6Z {z : e8} (hz : z ∈ H) :
      (z.1, rho z.2) ∈ N.acG := by
    exact ⟨mem_univ _, i5N hz.2⟩
  have nrC {z : e8} (hz : z ∈ H) :
      (z.1, rho z.2) ∈ e.source := by
    rw [hsource]
    exact i6Z hz
  have jms {z : e8} (hz : z ∈ H) :
      e (z.1, rho z.2) ∈ e.target := e.map_source (nrC hz)
  have rTS {z : e8} (hz : z ∈ H) :
      N.cO (z.1, rho z.2) ∈ N.carrier :=
    N.acj (i6Z hz)
  have rTT {x : M} (hx : x ∈ e.target) :
      (e.symm x).2 = (N.dD x).2 := by
    have hs := ju (e.symm x) (e.map_target hx)
    rw [e.right_inv hx] at hs
    exact hs.symm
  let forward : e8 → e8 := fun z =>
    ((N.dD (e (z.1, rho z.2))).1, z.2)
  let backward : e8 → e8 := fun z =>
    ((e.symm (N.cO (z.1, rho z.2))).1, z.2)
  have adi7 {z : e8} (hz : z ∈ H) :
      forward z ∈ H := by
    exact ⟨mem_univ _, hz.2⟩
  have adi8 {z : e8} (hz : z ∈ H) :
      backward z ∈ H := by
    exact ⟨mem_univ _, hz.2⟩
  have hleft {z : e8} (hz : z ∈ H) :
      backward (forward z) = z := by
    have hw := i6Z hz
    have hes := nrC hz
    have hx := jms hz
    have hxN : e (z.1, rho z.2) ∈ N.carrier := htarget ▸ hx
    have hh := ju (z.1, rho z.2) hes
    have jU :
        ((N.dD (e (z.1, rho z.2))).1, rho z.2) =
          N.dD (e (z.1, rho z.2)) := by
      apply Prod.ext
      · rfl
      · exact hh.symm
    dsimp [forward, backward]
    rw [jU, N.aif hxN, e.left_inv hes]
  have hright {z : e8} (hz : z ∈ H) :
      forward (backward z) = z := by
    have hw := i6Z hz
    have hx := rTS hz
    have hes : e.symm (N.cO (z.1, rho z.2)) ∈ e.source :=
      e.map_target (htarget.symm ▸ hx)
    have c3Y := rTT (htarget.symm ▸ hx)
    have jDE := N.aib hw
    have jU :
        ((e.symm (N.cO (z.1, rho z.2))).1, rho z.2) =
          e.symm (N.cO (z.1, rho z.2)) := by
      apply Prod.ext
      · rfl
      · rw [c3Y, jDE]
    dsimp [forward, backward]
    rw [jU, e.right_inv (htarget.symm ▸ hx), jDE]
  have rTU {z : e8} (hz : z ∈ H)
      (hs : -L / 2 ≤ z.2) : forward z = z := by
    have hr := nrB hs
    have hzero' := hzero z.1
    have eRA : (z.1, 0) ∈ N.acG :=
      ⟨mem_univ _, N.dRj⟩
    have rTV : (z.1, 0) ∈ e.source := hsource.symm ▸ eRA
    dsimp [forward]
    rw [hr, hzero', N.aib eRA]
  have rTW {z : e8} (hz : z ∈ H)
      (hs : -L / 2 ≤ z.2) : backward z = z := by
    have hr := nrB hs
    have hzero' := hzero z.1
    have eRA : (z.1, 0) ∈ N.acG :=
      ⟨mem_univ _, N.dRj⟩
    have rTV : (z.1, 0) ∈ e.source := hsource.symm ▸ eRA
    dsimp [backward]
    rw [hr, ← hzero', e.left_inv rTV]
  have adi9 {z : e8} (hz : z ∈ N.acG)
      (hs : z.2 ≤ -3 * L / 4) :
      forward z = N.dD (e z) := by
    have hr := rTR hs
    have hez : z ∈ e.source := hsource.symm ▸ hz
    have hh := ju z hez
    dsimp [forward]
    rw [hr, Prod.eta z]
    apply Prod.ext
    · rfl
    · exact hh.symm
  have adja {z : e8} (hz : z ∈ N.acG)
      (hs : z.2 ≤ -3 * L / 4) :
      backward z = e.symm (N.cO z) := by
    have hr := rTR hs
    have hx : N.cO z ∈ N.carrier := N.acj hz
    have hh := rTT (htarget.symm ▸ hx)
    have jU := N.aib hz
    dsimp [backward]
    rw [hr, Prod.eta z]
    apply Prod.ext
    · rfl
    · rw [hh, jU]
  have rTX :
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : e8 => (z.1, rho z.2)) :=
    contMDiff_fst.prodMk (kwT.contMDiff.comp contMDiff_snd)
  have adjb :
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : e8 =>
          N.dD (e (z.1, rho z.2))) H := by
    have ddS := hsmooth.comp rTX.contMDiffOn
      (fun z hz => nrC hz)
    have hcomp := N.afX.comp ddS
      (fun z hz => by
        rw [← htarget]
        exact jms hz)
    simpa only [Function.comp_def] using hcomp
  have gMJ :
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ forward H := by
    have fO := contMDiff_fst.comp_contMDiffOn adjb
    have kJ : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : e8 => z.2) H := contMDiff_snd.contMDiffOn
    have hp := fO.prodMk kJ
    simpa only [forward, Function.comp_apply] using hp
  have adjc :
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (fun z : e8 =>
          N.cO (z.1, rho z.2)) H := by
    have hcomp := N.acz.comp rTX.contMDiffOn
      (fun z hz => i6Z hz)
    simpa only [Function.comp_def] using hcomp
  have adjd :
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : e8 =>
          e.symm (N.cO (z.1, rho z.2))) H := by
    have ddS := yQ.comp adjc
      (fun z hz => htarget.symm ▸ rTS hz)
    simpa only [Function.comp_def] using ddS
  have rTY :
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ backward H := by
    have fO := contMDiff_fst.comp_contMDiffOn adjd
    have kJ : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : e8 => z.2) H := contMDiff_snd.contMDiffOn
    have hp := fO.prodMk kJ
    simpa only [backward, Function.comp_apply] using hp
  let A : OpenPartialHomeomorph e8 e8 :=
    { toPartialEquiv :=
        { toFun := forward
          invFun := backward
          source := H
          target := H
          map_source' := fun _ hz => adi7 hz
          map_target' := fun _ hz => adi8 hz
          left_inv' := fun z hz => hleft hz
          right_inv' := fun z hz => hright hz }
      open_source := isOpen_univ.prod isOpen_Ioi
      open_target := isOpen_univ.prod isOpen_Ioi
      continuousOn_toFun := gMJ.continuousOn
      continuousOn_invFun := rTY.continuousOn }
  have eq6 (upper : aZ → ℝ) (j4 : ∀ q, L ≤ upper q)
      {z : e8} (hz : z ∈ {z | -L < z.2 ∧ z.2 < upper z.1}) :
      forward z ∈ {z | -L < z.2 ∧ z.2 < upper z.1} := by
    have hzH : z ∈ H := ⟨mem_univ _, hz.1⟩
    by_cases tW : -L / 2 ≤ z.2
    · rw [rTU hzH tW]
      exact hz
    · have bLj : z.2 < -L / 2 := lt_of_not_ge tW
      dsimp [forward]
      constructor
      · exact hz.1
      · have hu := j4 (N.dD (e (z.1, rho z.2))).1
        linarith
  have fj1 (upper : aZ → ℝ) (j4 : ∀ q, L ≤ upper q)
      {z : e8} (hz : z ∈ {z | -L < z.2 ∧ z.2 < upper z.1}) :
      backward z ∈ {z | -L < z.2 ∧ z.2 < upper z.1} := by
    have hzH : z ∈ H := ⟨mem_univ _, hz.1⟩
    by_cases tW : -L / 2 ≤ z.2
    · rw [rTW hzH tW]
      exact hz
    · have bLj : z.2 < -L / 2 := lt_of_not_ge tW
      dsimp [backward]
      constructor
      · exact hz.1
      · have hu := j4 (e.symm (N.cO (z.1, rho z.2))).1
        linarith
  refine ⟨A, rfl, rfl, gMJ, rTY, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨rfl, rfl⟩
  · intro z hz
    exact ⟨rfl, rfl⟩
  · intro z hz hs
    have hs' : z.2 ≤ -3 * L / 4 := by linarith
    exact ⟨adi9 hz hs', adja hz hs'⟩
  · intro z hz hs
    exact ⟨rTU hz hs, rTW hz hs⟩
  · intro upper j4
    let V : Set e8 := {z | -L < z.2 ∧ z.2 < upper z.1}
    have adje : forward '' V = V := by
      apply Subset.antisymm
      · rintro y ⟨z, hz, rfl⟩
        exact eq6 upper j4 hz
      · intro y hy
        have hyH : y ∈ H := ⟨mem_univ _, hy.1⟩
        refine ⟨backward y, fj1 upper j4 hy, ?_⟩
        exact hright hyH
    have adjf : backward '' V = V := by
      apply Subset.antisymm
      · rintro y ⟨z, hz, rfl⟩
        exact fj1 upper j4 hz
      · intro y hy
        have hyH : y ∈ H := ⟨mem_univ _, hy.1⟩
        refine ⟨forward y, eq6 upper j4 hy, ?_⟩
        exact hleft hyH
    have adjg : H ∩ forward ⁻¹' V = V := by
      ext z
      constructor
      · rintro ⟨hzH, hzV⟩
        have hz' := fj1 upper j4 hzV
        rw [hleft hzH] at hz'
        change -L < z.2 ∧ z.2 < upper z.1 at hz'
        change -L < z.2 ∧ z.2 < upper z.1
        exact hz'
      · intro hzV
        exact ⟨⟨mem_univ _, hzV.1⟩, eq6 upper j4 hzV⟩
    have adjh : H ∩ backward ⁻¹' V = V := by
      ext z
      constructor
      · rintro ⟨hzH, hzV⟩
        have hz' := eq6 upper j4 hzV
        rw [hright hzH] at hz'
        change -L < z.2 ∧ z.2 < upper z.1 at hz'
        change -L < z.2 ∧ z.2 < upper z.1
        exact hz'
      · intro hzV
        exact ⟨⟨mem_univ _, hzV.1⟩, fj1 upper j4 hzV⟩
    change forward '' V = V ∧ backward '' V = V ∧
      H ∩ forward ⁻¹' V = V ∧ H ∩ backward ⁻¹' V = V
    exact ⟨adje, adjf, adjg, adjh⟩
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qi (Qf ℝ (Fin 3)) M]
  [Qk (𝓡 3) ∞ M] [Qn M] [BorelSpace M]
  [T3Space M] {g : RiemannianMetric 3 M}
theorem adiT
    (N N' : d9 g)
    (aiw : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ N'.carrier)
    (adq : N.carrier ∩ N'.carrier ⊆
      N.region (-N.epsilon⁻¹ / 2) N.epsilon⁻¹ ∩
        N'.region (-N'.epsilon⁻¹) (N'.epsilon⁻¹ / 2))
    (e e' : OpenPartialHomeomorph e8 M)
    (A : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞)
    (aMX : e.source = N.acG)
    (ctM : e.target = N.carrier)
    (dnF : e'.source = N'.acG)
    (cAI : e'.target = N'.carrier)
    (he : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e
      N.acG)
    (hei : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm
      N.carrier)
    (he' : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e'
      N'.acG)
    (ie3 : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e'.symm
      N'.carrier)
    (a5D : ∀ z ∈ N.acG,
      (N.dD (e z)).2 = z.2)
    (ie4 : ∀ z ∈ N'.acG,
      (N'.dD (e' z)).2 = z.2)
    {a b : ℝ} (ha : N.epsilon⁻¹ / 2 < a) (hab : a < b)
    (hb : b < N.epsilon⁻¹)
    (fO : ∀ z : e8, z.2 ∈ Icc a b →
      (e'.symm (e z)).1 = A z.1) :
    let h : e8 → ℝ := fun z => (e'.symm (e z)).2
    let T := (e.restr (univ ×ˢ Ioo a b)).trans e'.symm
    (∀ t ∈ Icc a b,
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
        (fun q : aZ => h (A.symm q, t)) ∧
      (∀ q : aZ,
        h (A.symm q, t) ∈ Ioo (-N'.epsilon⁻¹) (N'.epsilon⁻¹ / 2)) ∧
      range (fun q : aZ => N.cO (q, t)) =
        range (fun q : aZ => e' (q, h (A.symm q, t)))) ∧
    (∀ q : aZ, StrictMonoOn (fun s => h (q, s)) (Icc a b)) ∧
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h
      (univ ×ˢ Ioo a b) ∧
    (∀ q : aZ, ∀ s ∈ Ioo a b,
      0 < deriv (fun r : ℝ => h (q, r)) s) ∧
    T.source = univ ×ˢ Ioo a b ∧
    T.target = {z : e8 |
      h (A.symm z.1, a) < z.2 ∧ z.2 < h (A.symm z.1, b)} ∧
    T.target ⊆ N'.acG ∧
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ T T.source ∧
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ T.symm T.target ∧
    (∀ z ∈ T.source, T z = (A z.1, h z) ∧ e' (T z) = e z) ∧
    (∀ z ∈ T.target, T.symm z = e.symm (e' z) ∧
      (T.symm z).1 = A.symm z.1 ∧ e (T.symm z) = e' z) := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let h : e8 → ℝ := fun z => (e'.symm (e z)).2
  let T := (e.restr (univ ×ˢ Ioo a b)).trans e'.symm
  let U := (e.trans e'.symm).source
  have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hL' : 0 < N'.epsilon⁻¹ := inv_pos.mpr N'.epsilon_pos
  have ana {t : ℝ} (ht : t ∈ Icc a b) :
      t ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ :=
    ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hdom {z : e8} (hz : z.2 ∈ Icc a b) : z ∈ N.acG :=
    ⟨mem_univ _, by linarith [(ana hz).1], (ana hz).2⟩
  have dnG {z : e8} (hz : z.2 ∈ Icc a b) : e z ∈ N.carrier :=
    ctM ▸ e.map_source (aMX.symm ▸ hdom hz)
  have ca4 {z : e8} (hz : z.2 ∈ Icc a b) : e z ∈ N'.carrier := by
    apply aiw
    refine ⟨dnG hz, ?_⟩
    rw [a5D z (hdom hz)]
    exact ana hz
  have fOm {z : e8} (hz : z.2 ∈ Icc a b) : z ∈ U := by
    change z ∈ e.source ∧ e z ∈ e'.target
    exact ⟨aMX.symm ▸ hdom hz, cAI.symm ▸ ca4 hz⟩
  have jU : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun z => e'.symm (e z)) U :=
    ie3.comp (he.mono (fun _ hz => aMX ▸ hz.1))
      (fun _ hz => cAI ▸ hz.2)
  have hhU : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h U :=
    contMDiff_snd.comp_contMDiffOn jU
  have hh : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h
      (univ ×ˢ Ioo a b) :=
    hhU.mono (fun _ hz => fOm ⟨hz.2.1.le, hz.2.2.le⟩)
  have hpair (z : e8) (hz : z.2 ∈ Icc a b) :
      e'.symm (e z) = (A z.1, h z) := Prod.ext (fO z hz) rfl
  have fOn (z : e8) (hz : z.2 ∈ Icc a b) :
      (A z.1, h z) ∈ N'.acG := by
    rw [← hpair z hz]
    exact dnF ▸ e'.map_target (cAI.symm ▸ ca4 hz)
  have yI (z : e8) (hz : z.2 ∈ Icc a b) :
      e' (A z.1, h z) = e z := by
    rw [← hpair z hz]
    exact e'.right_inv (cAI.symm ▸ ca4 hz)
  have hbound (z : e8) (hz : z.2 ∈ Icc a b) :
      h z ∈ Ioo (-N'.epsilon⁻¹) (N'.epsilon⁻¹ / 2) := by
    have hn := (adq ⟨dnG hz, ca4 hz⟩).2.2.2
    have ju := ie4 _ (fOn z hz)
    rw [yI z hz] at ju
    exact ⟨(fOn z hz).2.1, by simpa only [ju] using hn⟩
  have r7 (t : ℝ) (ht : t ∈ Icc a b) :
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
          (fun q : aZ => h (A.symm q, t)) ∧
        (∀ q : aZ,
          h (A.symm q, t) ∈ Ioo (-N'.epsilon⁻¹) (N'.epsilon⁻¹ / 2)) ∧
        range (fun q : aZ => N.cO (q, t)) =
          range (fun q : aZ => e' (q, h (A.symm q, t))) := by
    refine ⟨hhU.comp_contMDiff (A.symm.contMDiff.prodMk contMDiff_const)
      (fun _ => fOm ht), fun q => hbound (A.symm q, t) ht, ?_⟩
    have ht0 : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := (hdom (z := (A.symm
      (N.dD N.center).1, t)) ht).2
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      let y := N.cO (q, t)
      have hy : y ∈ N.carrier := N.acj ⟨mem_univ _, ht0⟩
      have hys : e.symm y ∈ N.acG :=
        aMX ▸ e.map_target (ctM.symm ▸ hy)
      have hyt : (e.symm y).2 = t := by
        have hv := a5D (e.symm y) hys
        rw [e.right_inv (ctM.symm ▸ hy)] at hv
        exact hv.symm.trans (congrArg Prod.snd (N.aon _ ht0))
      refine ⟨A (e.symm y).1, ?_⟩
      change e' (A (e.symm y).1, h (A.symm (A (e.symm y).1), t)) = y
      rw [A.symm_apply_apply]
      rw [yI ((e.symm y).1, t) ht]
      rw [← hyt]
      exact e.right_inv (ctM.symm ▸ hy)
    · rintro ⟨q, rfl⟩
      have zF : e' (q, h (A.symm q, t)) = e (A.symm q, t) := by
        simpa only [A.apply_symm_apply] using yI (A.symm q, t) ht
      change e' (q, h (A.symm q, t)) ∈ range (fun p => N.cO (p, t))
      rw [zF]
      refine ⟨(N.dD (e (A.symm q, t))).1, ?_⟩
      change N.cO ((N.dD (e (A.symm q, t))).1, t) = e (A.symm q, t)
      have ju := a5D (A.symm q, t) (hdom ht)
      dsimp only at ju
      calc
        N.cO ((N.dD (e (A.symm q, t))).1, t) =
            N.cO (N.dD (e (A.symm q, t))) :=
          congrArg N.cO (Prod.ext rfl ju.symm)
        _ = e (A.symm q, t) := N.an7 (dnG (z := (A.symm q, t)) ht)
  have hmono : ∀ q : aZ, StrictMonoOn (fun s => h (q, s)) (Icc a b) := by
    intro q s hs t ht hst
    have d8e := ana hs
    have hs0 : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨by linarith [d8e.1], d8e.2⟩
    let f : aZ → ℝ := fun p => h (A.symm p, s)
    have hgs := r7 s hs
    have hf : Continuous f := hgs.1.continuous
    have aDS : ∀ p, f p ∈ Ioo (-N'.epsilon⁻¹) (N'.epsilon⁻¹ / 2) := hgs.2.1
    have avs : ∀ p, f p ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ :=
      fun p => ⟨(aDS p).1, (aDS p).2.trans (by linarith)⟩
    let S : Set M := range (fun p : aZ => N.cO (p, s))
    have bzF {x : M} : x ∈ S ↔ x ∈ N.carrier ∧ (N.dD x).2 = s := by
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨N.acj ⟨mem_univ _, hs0⟩,
          congrArg Prod.snd (N.aon _ hs0)⟩
      · rintro ⟨hx, a7N⟩
        refine ⟨(N.dD x).1, ?_⟩
        rw [← a7N]
        exact N.an7 hx
    have cAF {z : e8} (hz : z ∈ N'.acG) : z ∈ e'.source :=
      dnF.symm ▸ hz
    have b5h {z : e8} (hz : z ∈ N'.acG) : e' z ∈ N'.carrier :=
      cAI ▸ e'.map_source (cAF hz)
    have dnE {x : M} (hx : x ∈ N'.carrier) : e'.symm x ∈ N'.acG :=
      dnF ▸ e'.map_target (cAI.symm ▸ hx)
    have ayt {x : M} (hx : x ∈ N'.carrier) :
        x ∈ S ↔ (e'.symm x).2 = f (e'.symm x).1 := by
      change x ∈ range (fun p : aZ => N.cO (p, s)) ↔ _
      rw [hgs.2.2]
      constructor
      · rintro ⟨p, rfl⟩
        change (e'.symm (e' (p, f p))).2 = f (e'.symm (e' (p, f p))).1
        rw [e'.left_inv (cAF (z := (p, f p)) ⟨mem_univ _, avs p⟩)]
      · intro a7N
        refine ⟨(e'.symm x).1, ?_⟩
        change e' ((e'.symm x).1, f (e'.symm x).1) = x
        rw [← a7N]
        exact e'.right_inv (cAI.symm ▸ hx)
    let ctL : Set e8 := {z | -N'.epsilon⁻¹ < z.2 ∧ z.2 < f z.1}
    let ca1 : Set e8 := {z | f z.1 < z.2 ∧ z.2 < N'.epsilon⁻¹}
    let a23 : Set M := e' '' ctL
    let a5E : Set M := e' '' ca1
    have bS7 : ctL ⊆ N'.acG := by
      intro z hz
      exact ⟨mem_univ _, hz.1, hz.2.trans (avs z.1).2⟩
    have bW1 : ca1 ⊆ N'.acG := by
      intro z hz
      exact ⟨mem_univ _, (avs z.1).1.trans hz.1, hz.2⟩
    have aec : IsConnected a23 :=
      (bW2 continuous_const hf (fun p => (avs p).1)).image
        e' (e'.continuousOn.mono (fun _ hz => cAF (bS7 hz)))
    have aeB : IsConnected a5E :=
      (bW2 hf continuous_const (fun p => (avs p).2)).image
        e' (e'.continuousOn.mono (fun _ hz => cAF (bW1 hz)))
    have i6Q : a23 ⊆ N'.carrier := by
      rintro x ⟨z, hz, rfl⟩
      exact b5h (bS7 hz)
    have ggF : a5E ⊆ N'.carrier := by
      rintro x ⟨z, hz, rfl⟩
      exact b5h (bW1 hz)
    have bL3 {x : M} (hx : x ∈ N'.carrier) :
        x ∈ a23 ↔ (e'.symm x).2 < f (e'.symm x).1 := by
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa only [e'.left_inv (cAF (bS7 hz))] using hz.2
      · intro a7N
        exact ⟨e'.symm x, ⟨(dnE hx).2.1, a7N⟩,
          e'.right_inv (cAI.symm ▸ hx)⟩
    have bL4 {x : M} (hx : x ∈ N'.carrier) :
        x ∈ a5E ↔ f (e'.symm x).1 < (e'.symm x).2 := by
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa only [e'.left_inv (cAF (bW1 hz))] using hz.1
      · intro a7N
        exact ⟨e'.symm x, ⟨a7N, (dnE hx).2.2⟩,
          e'.right_inv (cAI.symm ▸ hx)⟩
    let E : Set M := N.region (-N.epsilon⁻¹) s ∩ N'.carrier
    let K : Set M := N.cO '' (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) s)
    have fzO : IsOpen E := (N.a5F _ _).inter N'.rO
    have hEK : E ⊆ K := by
      intro x hx
      have a1i := (adq ⟨hx.1.1, hx.2⟩).1.2.1
      exact ⟨N.dD x, ⟨mem_univ _, a1i.le, hx.1.2.2.le⟩,
        N.an7 hx.1.1⟩
    have hKcompact : IsCompact K := N.aOz (by linarith) d8e.2
    have hclosure : closure E ⊆ K := closure_minimal hEK hKcompact.isClosed
    have hKmem {x : M} (hx : x ∈ K) :
        x ∈ N.carrier ∧ (N.dD x).2 ≤ s := by
      rcases hx with ⟨z, hz, rfl⟩
      have aVF : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
        ⟨by linarith [hz.2.1], hz.2.2.trans_lt d8e.2⟩
      exact ⟨N.acj ⟨mem_univ _, aVF⟩,
        by simpa only [N.aon z aVF] using hz.2.2⟩
    have fzP {x : M} (hx : x ∈ closure E) (hxV : x ∈ N'.carrier)
        (hxS : x ∉ S) : x ∈ E := by
      have hxK := hKmem (hclosure hx)
      have aF3 : (N.dD x).2 ≠ s :=
        fun heq => hxS (bzF.mpr ⟨hxK.1, heq⟩)
      exact ⟨⟨hxK.1, (N.aa3 x hxK.1).2.1,
        lt_of_le_of_ne hxK.2 aF3⟩, hxV⟩
    have i6R : closure E ∩ a23 ⊆ E := by
      intro x hx
      have hxV := i6Q hx.2
      apply fzP hx.1 hxV
      intro hxS
      exact ((bL3 hxV).mp hx.2).ne ((ayt hxV).mp hxS)
    have i6S : closure E ∩ a5E ⊆ E := by
      intro x hx
      have hxV := ggF hx.2
      apply fzP hx.1 hxV
      intro hxS
      exact ((bL4 hxV).mp hx.2).ne ((ayt hxV).mp hxS).symm
    let p₀ : aZ := (N.dD N.center).1
    let y : M := e' (p₀, 3 * N'.epsilon⁻¹ / 4)
    have hyD : (p₀, 3 * N'.epsilon⁻¹ / 4) ∈ ca1 := by
      constructor <;> linarith [(aDS p₀).2]
    have i6T : y ∈ a5E := ⟨_, hyD, rfl⟩
    have csQ : y ∉ E := by
      intro hyE
      have bgC := (adq ⟨hyE.1.1, hyE.2⟩).2.2.2
      rw [ie4 _ (bW1 hyD)] at bgC
      linarith
    have eFe : Disjoint a5E E := by
      apply Set.disjoint_left.mpr
      intro x dbe hxE
      have hsub := aeB.isPreconnected.subset_of_closure_inter_subset fzO
        ⟨x, dbe, hxE⟩ i6S
      exact csQ (hsub i6T)
    let r : ℝ := (N.epsilon⁻¹ / 2 + s) / 2
    let x₀ : M := N.cO (p₀, r)
    have hr : r ∈ Ioo (N.epsilon⁻¹ / 2) s := by
      dsimp only [r]
      constructor <;> linarith [d8e.1]
    have ck8 : r ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨by linarith [hr.1], hr.2.trans d8e.2⟩
    have rTH : x₀ ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
      refine ⟨N.acj ⟨mem_univ _, ck8⟩, ?_⟩
      simpa only [x₀, N.aon (p₀, r) ck8, mem_Ioo] using
        (show r ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ from ⟨hr.1, ck8.2⟩)
    have kxN : x₀ ∈ N'.carrier := aiw rTH
    have ihv : x₀ ∈ E := by
      refine ⟨⟨rTH.1, ?_⟩, kxN⟩
      simpa only [x₀, N.aon (p₀, r) ck8, mem_Ioo] using
        (show r ∈ Ioo (-N.epsilon⁻¹) s from ⟨ck8.1, hr.2⟩)
    have adiU : x₀ ∉ S := by
      intro hxS
      exact (ihv.1.2.2).ne (bzF.mp hxS).2
    have adiV : x₀ ∈ a23 := by
      have hne : (e'.symm x₀).2 ≠ f (e'.symm x₀).1 :=
        fun heq => adiU ((ayt kxN).mpr heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (bL3 kxN).mpr hlt
      · exact False.elim (Set.disjoint_left.mp eFe ((bL4 kxN).mpr hgt) ihv)
    have fzQ : a23 ⊆ E :=
      aec.isPreconnected.subset_of_closure_inter_subset fzO
        ⟨x₀, adiV, ihv⟩ i6R
    have rTI : e (q, t) ∈ N'.carrier := ca4 ht
    have adiW : e (q, t) ∉ S := by
      intro hxS
      have a7N := (bzF.mp hxS).2
      rw [a5D _ (hdom ht)] at a7N
      exact hst.ne a7N.symm
    have adiX : e (q, t) ∉ a23 := by
      intro es8
      have a7N := (fzQ es8).1.2.2
      rw [a5D _ (hdom ht)] at a7N
      exact (not_lt_of_gt hst) a7N
    have hlt : f (e'.symm (e (q, t))).1 < (e'.symm (e (q, t))).2 := by
      have hne : (e'.symm (e (q, t))).2 ≠ f (e'.symm (e (q, t))).1 :=
        fun heq => adiW ((ayt rTI).mpr heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact False.elim (adiX ((bL3 rTI).mpr hlt))
      · exact hgt
    simpa only [f, fO (q, t) ht, A.symm_apply_apply] using hlt
  have hderiv : ∀ q : aZ, ∀ s ∈ Ioo a b,
      0 < deriv (fun r : ℝ => h (q, r)) s := by
    intro q s hs
    have hsclosed : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
    have hha : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun r : ℝ => h (q, r)) s :=
      (hhU.contMDiffAt ((e.trans e'.symm).open_source.mem_nhds
        (fOm hsclosed))).comp s
        (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    have hhd : DifferentiableAt ℝ (fun r : ℝ => h (q, r)) s :=
      (contMDiffAt_iff_contDiffAt.mp hha).differentiableAt (by norm_num)
    let V := (e'.trans N.aMz.symm).source
    let k : ℝ → ℝ := fun v => (N.dD (e' (A q, v))).2
    have ie5 {z : e8} (hz : z ∈ V) :
        z ∈ N'.acG ∧ e' z ∈ N.carrier :=
      ⟨dnF ▸ hz.1, hz.2⟩
    have hkV : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z => (N.dD (e' z)).2) V :=
      contMDiff_snd.comp_contMDiffOn (N.afX.comp
        (he'.mono (fun _ hz => (ie5 hz).1)) (fun _ hz => (ie5 hz).2))
    have hv : (A q, h (q, s)) ∈ V := by
      change (A q, h (q, s)) ∈ e'.source ∧ e' (A q, h (q, s)) ∈ N.carrier
      refine ⟨dnF.symm ▸ fOn (q, s) hsclosed, ?_⟩
      rw [yI (q, s) hsclosed]
      exact dnG hsclosed
    have hka : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ k (h (q, s)) :=
      (hkV.contMDiffAt ((e'.trans N.aMz.symm).open_source.mem_nhds hv)).comp
        (h (q, s)) (contMDiff_const.prodMk contMDiff_id).contMDiffAt
    have hkd : DifferentiableAt ℝ k (h (q, s)) :=
      (contMDiffAt_iff_contDiffAt.mp hka).differentiableAt (by norm_num)
    have hki : (fun r : ℝ => k (h (q, r))) =ᶠ[nhds s] id := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      have hrc : r ∈ Icc a b := ⟨hr.1.le, hr.2.le⟩
      change (N.dD (e' (A q, h (q, r)))).2 = r
      rw [yI (q, r) hrc]
      exact a5D (q, r) (hdom hrc)
    have hprod : deriv k (h (q, s)) * deriv (fun r : ℝ => h (q, r)) s = 1 := by
      rw [← deriv_comp s hkd hhd]
      exact hki.deriv_eq.trans (by simp)
    have hn : 0 ≤ deriv (fun r : ℝ => h (q, r)) s := by
      have hn := (hmono q).monotoneOn.derivWithin_nonneg (x := s)
      rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)] at hn
    have hne : deriv (fun r : ℝ => h (q, r)) s ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hprod
      exact zero_ne_one hprod
    exact lt_of_le_of_ne hn hne.symm
  obtain ⟨sigma, hsig, lnB, _, _, hsrc, aKg, lnC, hsmooth, cGy,
      lnD, wL⟩ := e.oRi e' A.toHomeomorph hab
    (fun _ hz => aMX.symm ▸ hdom hz.2)
    (fun _ hz => cAI.symm ▸ ca4 hz.2) fO
    (aMX.symm ▸ he) (ctM.symm ▸ hei)
    (dnF.symm ▸ he') (cAI.symm ▸ ie3)
  have oO : sigma = 1 := by
    rcases hsig with hs | hs
    · exact hs
    · let q₀ := (N.dD N.center).1
      have hp := hmono q₀ ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
      have hn := lnB q₀ ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
      simp only [hs, neg_one_mul] at hn
      exact False.elim (not_lt_of_gt hp (neg_lt_neg_iff.mp hn))
  subst sigma
  refine ⟨r7, hmono, hh, hderiv, hsrc, ?_, ?_, hsmooth, cGy, lnD, wL⟩
  · simpa only [one_mul, Diffeomorph.coe_toHomeomorph_symm] using aKg
  · exact fun _ hz => dnF ▸ lnC hz
end PoincareMT.d9
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qi (Qf ℝ (Fin 3)) M]
  [Qk (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} (N : d9 g)
private theorem nrE {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    2 * N.epsilon⁻¹ * t - N.epsilon⁻¹ ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
  have hpos := inv_pos.mpr N.epsilon_pos
  constructor <;> nlinarith [ht.1, ht.2]
private noncomputable def rT3 :
    Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
  (affineHomeomorph (2 * N.epsilon⁻¹) (-N.epsilon⁻¹)
    (mul_ne_zero (by norm_num) (inv_ne_zero N.epsilon_pos.ne'))).subtype (by
      intro t
      change t ∈ Set.Ioo (0 : ℝ) 1 ↔
        2 * N.epsilon⁻¹ * t + -N.epsilon⁻¹ ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
      have hpos := inv_pos.mpr N.epsilon_pos
      constructor
      · exact N.nrE
      · rintro ⟨hlo, hhi⟩
        constructor <;> nlinarith)
noncomputable def adaB : ae2 N.carrier where
  homeomorph := ((Homeomorph.refl aZ).prodCongr N.rT3).trans
    N.coordinate
  coordinate z := N.cO (z.1, 2 * N.epsilon⁻¹ * z.2 - N.epsilon⁻¹)
  aLn z := N.cO_eq (z.1, N.rT3 z.2)
  av5 := by
    apply N.acz.comp
    · have h : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
          (fun t : ℝ => 2 * N.epsilon⁻¹ * t - N.epsilon⁻¹) :=
        ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff
      exact contMDiffOn_fst.prodMk (h.comp_contMDiffOn contMDiffOn_snd)
    · intro z hz
      exact ⟨Set.mem_univ _, N.nrE hz.2⟩
  inverse x := ((N.dD x).1,
    ((N.dD x).2 + N.epsilon⁻¹) / (2 * N.epsilon⁻¹))
  auh x hx := by
    have hs := (N.aa3 x hx).2
    have hpos := inv_pos.mpr N.epsilon_pos
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · exact div_pos (by linarith [hs.1]) (by positivity)
    · apply (div_lt_one (by positivity : (0 : ℝ) < 2 * N.epsilon⁻¹)).mpr
      linarith [hs.2]
  tA := by
    intro z hz
    dsimp only
    rw [N.aon _ (N.nrE hz.2)]
    apply Prod.ext
    · rfl
    · dsimp
      field_simp [N.epsilon_pos.ne']
      ring
  z7 := by
    intro x hx
    have heq : 2 * N.epsilon⁻¹ *
        (((N.dD x).2 + N.epsilon⁻¹) / (2 * N.epsilon⁻¹)) -
          N.epsilon⁻¹ = (N.dD x).2 := by
      field_simp [N.epsilon_pos.ne']
      ring
    dsimp only
    rw [heq]
    exact N.an7 hx
  yF := by
    have h : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun t : ℝ => (t + N.epsilon⁻¹) / (2 * N.epsilon⁻¹)) :=
      ((contDiff_id.add contDiff_const).div_const _).contMDiff
    intro x hx
    exact (N.afX x hx).fst.prodMk
      (h.contMDiffAt.comp_contMDiffWithinAt x (N.afX x hx).snd)
end PoincareMT.d9
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem d9.adi3
    {M : Type u} [Qc M]
    [Qi (Qf ℝ (Fin 3)) M]
    [Qk (𝓡 3) ∞ M] [T2Space M] {g : RiemannianMetric 3 M}
    (N : d9 g) (h : aZ → ℝ)
    (hh : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hdom : ∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (d : ℝ) (hd : d ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ∃ Ψ : Ql (𝓡 3) (𝓡 3) M M ∞,
      (∃ K : Set M, Qh K ∧ K ⊆ N.carrier ∧
        ∀ x, x ∉ K → Ψ x = x) ∧
      Ψ '' range (fun q : aZ => N.cO (q, h q)) =
        range (fun q : aZ => N.cO (q, d)) := by
  classical
  let E := Qf ℝ (Fin 3)
  let : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
  let L : ℝ := N.epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr N.epsilon_pos
  let A : Set E := {x | 1 < ‖x‖ ∧ ‖x‖ < 3}
  have hAo : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hrad (t : ℝ) (ht : t ∈ Ioo (-L) L) : 2 + t / L ∈ Ioo (1 : ℝ) 3 := by
    have h1 : (-1 : ℝ) < t / L := (lt_div_iff₀ hL).mpr (by linarith [ht.1])
    have h2 : t / L < 1 := (div_lt_iff₀ hL).mpr (by linarith [ht.2])
    constructor <;> linarith
  let rh : aZ → ℝ := fun q => 2 + h q / L
  let rd : ℝ := 2 + d / L
  have hrh (q : aZ) : rh q ∈ Ioo (1 : ℝ) 3 := hrad (h q) (hdom q)
  have hrd : rd ∈ Ioo (1 : ℝ) 3 := hrad d hd
  have hrhs : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ rh := by
    simpa only [rh, div_eq_mul_inv, Pi.add_def, Pi.mul_def] using
      ((contMDiff_const (c := (2 : ℝ))).add (hh.mul (contMDiff_const (c := L⁻¹))))
  obtain ⟨Q, hQs, hQt, _, a4m, _, hQ, hQi⟩ :=
    kwW (E := E) (n := 2) (N.dD N.center).1
  have ggI (q : aZ) (r : ℝ) (hr : 0 < r) :
      Q.symm (Q (q, r)) = (q, r) :=
    Q.left_inv (hQs.symm ▸ ⟨mem_univ _, hr⟩)
  have clL (q : aZ) (r : ℝ) (hr : 0 < r) : ‖Q (q, r)‖ = r := by
    rw [← a4m, ggI q r hr]
  have hQA (q : aZ) {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 3) : Q (q, r) ∈ A := by
    change 1 < ‖Q (q, r)‖ ∧ ‖Q (q, r)‖ < 3
    rwa [clL q r (by linarith [hr.1])]
  have nrz : A ⊆ Q.target := by
    intro x hx
    rw [hQt]
    exact norm_pos_iff.mp (lt_trans (by norm_num) hx.1)
  have gsp (x : E) (hx : x ∈ A) :
      ((Q.symm x).1, L * ((Q.symm x).2 - 2)) ∈ N.acG := by
    refine ⟨mem_univ _, ?_, ?_⟩ <;> rw [a4m]
    · change -L < L * (‖x‖ - 2)
      nlinarith [hx.1]
    · change L * (‖x‖ - 2) < L
      nlinarith [hx.2]
  let j : E → M := fun x => N.cO
    ((Q.symm x).1, L * ((Q.symm x).2 - 2))
  let ji : M → E := fun x => Q
    ((N.dD x).1, 2 + (N.dD x).2 / L)
  have hj : MapsTo j A N.carrier := fun x hx => N.acj (gsp x hx)
  have hji : MapsTo ji N.carrier A := fun x hx =>
    hQA _ (hrad _ (N.aa3 x hx).2)
  have gXb (x : E) (hx : x ∈ A) : ji (j x) = x := by
    dsimp only [ji, j]
    rw [N.aon _ (gsp x hx).2]
    have he : 2 + L * ((Q.symm x).2 - 2) / L = (Q.symm x).2 := by
      field_simp [hL.ne']
      ring
    rw [he]
    exact Q.right_inv (nrz hx)
  have e3z (x : M) (hx : x ∈ N.carrier) : j (ji x) = x := by
    have hr := hrad _ (N.aa3 x hx).2
    dsimp only [j, ji]
    rw [ggI _ _ (by linarith [hr.1])]
    have he : L * (2 + (N.dD x).2 / L - 2) =
        (N.dD x).2 := by field_simp [hL.ne']; ring
    rw [he]
    exact N.an7 hx
  have hjs : Qd 𝓘(ℝ, E) (𝓡 3) ∞ j A :=
    N.acz.comp
      ((contMDiff_fst.comp_contMDiffOn (hQi.mono nrz)).prodMk
        (contMDiffOn_const.mul
          ((contMDiff_snd.comp_contMDiffOn (hQi.mono nrz)).sub contMDiffOn_const)))
      gsp
  have rTK : Qd (𝓡 3) 𝓘(ℝ, E) ∞ ji N.carrier := by
    apply hQ.comp_contMDiffOn
    simpa only [Function.comp_def, div_eq_mul_inv, Pi.add_def, Pi.mul_def] using
      (contMDiff_fst.comp_contMDiffOn N.afX).prodMk
        (contMDiffOn_const.add
          ((contMDiff_snd.comp_contMDiffOn N.afX).mul
            contMDiffOn_const))
  let J : Qa E M := {
    toFun := j
    invFun := ji
    source := A
    target := N.carrier
    map_source' := hj
    map_target' := hji
    left_inv' := gXb
    right_inv' := e3z
    open_source := hAo
    open_target := N.rO
    continuousOn_toFun := hjs.continuousOn
    continuousOn_invFun := rTK.continuousOn }
  have eRm (q : aZ) (t : ℝ) (ht : t ∈ Ioo (-L) L) :
      J (Q (q, 2 + t / L)) = N.cO (q, t) := by
    change N.cO
      ((Q.symm (Q (q, 2 + t / L))).1, L * ((Q.symm (Q (q, 2 + t / L))).2 - 2)) = _
    rw [ggI q _ (by have hr := hrad t ht; linarith [hr.1])]
    congr 1
    apply Prod.ext
    · rfl
    · change L * (2 + t / L - 2) = t
      field_simp [hL.ne']
      ring
  let QP := (OpenPartialHomeomorph.refl ℝ).prod Q
  have hQP : Qg (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
      𝓘(ℝ, ℝ × E) ∞ QP :=
    contMDiff_fst.prodMk_space (hQ.comp contMDiff_snd)
  have rTL : Qd 𝓘(ℝ, ℝ × E)
      (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ∞ QP.symm QP.target :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hQi.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hp => hp.2))
  have hv : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q => rd - rh q) :=
    contMDiff_const.sub hrhs
  have hshift : Qg (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
      𝓘(ℝ, ℝ) ∞ (fun p : ℝ × e8 => p.1 * (rd - rh p.2.1)) :=
    contMDiff_fst.mul (hv.comp (contMDiff_fst.comp contMDiff_snd))
  let T : Ql (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
      (ℝ × e8) (ℝ × e8) ∞ := {
    toFun := fun p => (p.1, p.2.1, p.2.2 + p.1 * (rd - rh p.2.1))
    invFun := fun p => (p.1, p.2.1, p.2.2 - p.1 * (rd - rh p.2.1))
    left_inv := fun p => Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right _ _))
    right_inv := fun p => Prod.ext rfl (Prod.ext rfl (sub_add_cancel _ _))
    contMDiff_toFun := contMDiff_fst.prodMk
      ((contMDiff_fst.comp contMDiff_snd).prodMk
        ((contMDiff_snd.comp contMDiff_snd).add hshift))
    contMDiff_invFun := contMDiff_fst.prodMk
      ((contMDiff_fst.comp contMDiff_snd).prodMk
        ((contMDiff_snd.comp contMDiff_snd).sub hshift)) }
  let G0 := (QP.symm.transHomeomorph T.toHomeomorph).trans QP
  have hG0 : Qd 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) ∞ G0 G0.source :=
    hQP.comp_contMDiffOn ((T.contMDiff.comp_contMDiffOn rTL).mono inter_subset_left)
  have m3P : Qd 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) ∞ G0.symm G0.target :=
    hQP.comp_contMDiffOn (T.symm.contMDiff.comp_contMDiffOn
      (rTL.mono inter_subset_left))
  let O : Set (ℝ × E) := univ ×ˢ A
  have hOo : IsOpen O := isOpen_univ.prod hAo
  let G := (G0.restrOpen O hOo).trans (OpenPartialHomeomorph.ofSet O hOo)
  have hGs : G.source ⊆ G0.source := fun _ hp => hp.1.1
  have hGt : G.target ⊆ G0.target := fun _ hp => hp.2.1
  have hGA : Prod.snd '' G.target ⊆ A := by
    rintro x ⟨p, hp, rfl⟩
    exact hp.1.2
  have eis (p : ℝ × E) : G p =
      (p.1, Q ((Q.symm p.2).1, (Q.symm p.2).2 + p.1 * (rd - rh (Q.symm p.2).1))) := rfl
  have nrA (t : ℝ) (q : aZ) :
      G (t, Q (q, rh q)) = (t, Q (q, rh q + t * (rd - rh q))) := by
    rw [eis, ggI q _ (by linarith [(hrh q).1])]
  have a7G (t : ℝ) (q : aZ)
      (ht : rh q + t * (rd - rh q) ∈ Ioo (1 : ℝ) 3) : (t, Q (q, rh q)) ∈ G.source := by
    have hqpos : 0 < rh q := by linarith [(hrh q).1]
    have cCE : 0 < rh q + t * (rd - rh q) := by linarith [ht.1]
    refine ⟨⟨?_, ⟨mem_univ _, hQA q (hrh q)⟩⟩, ?_⟩
    · refine ⟨⟨mem_univ _, Q.map_source (hQs.symm ▸ ⟨mem_univ _, hqpos⟩)⟩, ?_⟩
      change (t, (Q.symm (Q (q, rh q))).1,
        (Q.symm (Q (q, rh q))).2 + t * (rd - rh (Q.symm (Q (q, rh q))).1)) ∈
          univ ×ˢ Q.source
      rw [ggI q _ hqpos, hQs]
      exact ⟨mem_univ _, mem_univ _, cCE⟩
    · change G (t, Q (q, rh q)) ∈ O
      rw [nrA]
      exact ⟨mem_univ _, hQA q ht⟩
  let Gamma : Set E := range (fun q : aZ => Q (q, rh q))
  have ahj : Qh Gamma :=
    isCompact_range (hQ.continuous.comp (continuous_id.prodMk hrhs.continuous))
  have dd3 : Icc (0 : ℝ) 1 ×ˢ Gamma ⊆ G.source := by
    rintro ⟨t, x⟩ ⟨ht, ⟨q, rfl⟩⟩
    apply a7G
    have hc := convex_Ioo (𝕜 := ℝ) (1 : ℝ) 3 (hrh q) hrd
      (sub_nonneg.mpr ht.2) ht.1 (by ring : (1 - t) + t = 1)
    have he : rh q + t * (rd - rh q) = (1 - t) * rh q + t * rd := by ring
    rw [he]
    exact hc
  obtain ⟨Ot, Ox, hOt, _, htime, oD, hprod⟩ :=
    generalized_tube_lemma isCompact_Icc ahj G.open_source dd3
  obtain ⟨r0, hr0, eAX⟩ := Metric.mem_nhds_iff.mp
    (hOt.mem_nhds (htime (show (0 : ℝ) ∈ Icc 0 1 by norm_num)))
  obtain ⟨r1, hr1, frY⟩ := Metric.mem_nhds_iff.mp
    (hOt.mem_nhds (htime (show (1 : ℝ) ∈ Icc 0 1 by norm_num)))
  let delta := min r0 r1 / 2
  have hdelta : 0 < delta := div_pos (lt_min hr0 hr1) (by norm_num)
  have hd0 : delta < r0 := by dsimp [delta]; linarith [min_le_left r0 r1]
  have hd1 : delta < r1 := by dsimp [delta]; linarith [min_le_right r0 r1]
  have hclosed : Icc (-delta) (1 + delta) ×ˢ Gamma ⊆ G.source := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    apply hprod
    refine ⟨?_, oD hx⟩
    by_cases ht0 : 0 ≤ t
    · by_cases ht1 : t ≤ 1
      · exact htime ⟨ht0, ht1⟩
      · apply frY
        change dist t 1 < r1
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [ht.2]
    · apply eAX
      change dist t 0 < r0
      rw [Real.dist_eq, sub_zero, abs_of_neg (lt_of_not_ge ht0)]
      linarith [ht.1]
  obtain ⟨dQ, _, _, bnK, ⟨C, hC, hCt, hfix⟩, _⟩ :=
    M25.abJ.rTM G
      (hG0.mono hGs).contDiffOn (m3P.mono hGt).contDiffOn (fun _ _ => rfl)
      (0 : E →L[ℝ] ℝ) (by intro p hp; rfl) ahj
      (s := 0) (a := -delta) (b := 1 + delta) ⟨by linarith, by linarith⟩ hclosed
  let F := dQ 1
  have hCA : C ⊆ A := hCt.trans hGA
  have gOW (q : aZ) : F (Q (q, rh q)) = Q (q, rd) := by
    have ht := bnK (Q (q, rh q)) (show Q (q, rh q) ∈ Gamma from ⟨q, rfl⟩)
      1 ⟨by linarith, by linarith⟩
    rw [nrA, nrA] at ht
    have he : rh q + 1 * (rd - rh q) = rd := by ring
    simpa only [zero_mul, add_zero, he] using ht
  have arE (x : E) (hx : x ∉ C) : F x = x := hfix 1 x hx
  have rTN (x : E) (hx : x ∉ C) : F.symm x = x := by
    apply F.injective
    change F (F.symm x) = F x
    rw [F.apply_symm_apply, arE x hx]
  have hpres (D : Ql 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
      (hD : ∀ x, x ∉ C → D x = x) : MapsTo D A A := by
    intro x hx
    by_cases hy : D x ∈ C
    · exact hCA hy
    · have he : D x = x := D.injective (hD (D x) hy)
      exact he.symm ▸ hx
  have hFA := hpres F arE
  have rTO := hpres F.symm rTN
  let K : Set M := J '' C
  have hK : Qh K := hC.image_of_continuousOn (J.continuousOn.mono hCA)
  have hKN : K ⊆ N.carrier := by
    rintro x ⟨y, hy, rfl⟩
    exact J.map_source (hCA hy)
  let patch : (E → E) → M → M := fun D x =>
    if x ∈ N.carrier then J (D (J.symm x)) else x
  have amm (D : E → E) (x : M) (hx : x ∈ N.carrier) :
      patch D x = J (D (J.symm x)) := if_pos hx
  have adi4 (D : E → E) (hDA : MapsTo D A A) {x : M} (hx : x ∈ N.carrier) :
      patch D x ∈ N.carrier := by
    rw [amm D x hx]
    exact J.map_source (hDA (J.map_target hx))
  have dYn (D : E → E) (hD : ∀ x, x ∉ C → D x = x)
      {x : M} (hx : x ∉ K) : patch D x = x := by
    by_cases hn : x ∈ N.carrier
    · rw [amm D x hn, hD _ (fun hy => hx ⟨J.symm x, hy, J.right_inv hn⟩)]
      exact J.right_inv hn
    · exact if_neg hn
  have rTP (D : Ql 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
      (hDA : MapsTo D A A) (hD : ∀ x, x ∉ C → D x = x) :
      Qg (𝓡 3) (𝓡 3) ∞ (patch D) := by
    apply contMDiff_of_locally_contMDiffOn
    intro x
    by_cases hn : x ∈ N.carrier
    · refine ⟨N.carrier, N.rO, hn, ?_⟩
      exact (hjs.comp (D.contMDiff.comp_contMDiffOn rTK)
        (fun y hy => hDA (J.map_target hy))).congr (fun y hy => amm D y hy)
    · refine ⟨Kᶜ, hK.isClosed.isOpen_compl, fun hx => hn (hKN hx), ?_⟩
      exact contMDiff_id.contMDiffOn.congr (fun y hy => dYn D hD hy)
  have rTQ (D D' : E → E) (hDA : MapsTo D A A)
      (hDD : ∀ x, D' (D x) = x) (x : M) : patch D' (patch D x) = x := by
    by_cases hn : x ∈ N.carrier
    · rw [amm D' _ (adi4 D hDA hn), amm D x hn,
        J.left_inv (hDA (J.map_target hn)), hDD, J.right_inv hn]
    · simp only [patch, if_neg hn]
  let Psi : Ql (𝓡 3) (𝓡 3) M M ∞ := {
    toFun := patch F
    invFun := patch F.symm
    left_inv := rTQ F F.symm hFA F.symm_apply_apply
    right_inv := rTQ F.symm F rTO F.apply_symm_apply
    contMDiff_toFun := rTP F hFA arE
    contMDiff_invFun := rTP F.symm rTO rTN }
  have adi5 (q : aZ) :
      Psi (N.cO (q, h q)) = N.cO (q, d) := by
    have hx := N.acj (z := (q, h q)) ⟨mem_univ q, hdom q⟩
    change patch F (N.cO (q, h q)) = _
    rw [amm F _ hx]
    have hiq : J.symm (N.cO (q, h q)) = Q (q, rh q) := by
      rw [← eRm q (h q) (hdom q)]
      exact J.left_inv (hQA q (hrh q))
    rw [hiq, gOW]
    exact eRm q d hd
  refine ⟨Psi, ⟨K, hK, hKN, fun x hx => dYn F arE hx⟩, ?_⟩
  rw [← range_comp']
  exact congrArg range (funext adi5)
end PoincareMT
end
section
open Set Metric Function
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
noncomputable def g08 : Circle ≃ₜ auS :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype (fun z => by
    change z ∈ sphere (0 : ℂ) 1 ↔ Complex.orthonormalBasisOneI.repr z ∈ sphere (0 : E2) 1
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map])
theorem adda :
    Qg (𝓡 1) (𝓡 1) ∞ g08 := by
  let : Fact (Module.finrank ℝ E2 = 1 + 1) := ⟨by simp [E2]⟩
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  have hi : Qg (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  exact (Complex.orthonormalBasisOneI.repr.contDiff.contMDiff.comp
    hi).codRestrict_sphere _
theorem addb :
    Qg (𝓡 1) (𝓡 1) ∞ g08.symm := by
  let : Fact (Module.finrank ℝ E2 = 1 + 1) := ⟨by simp [E2]⟩
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  have hi : Qg (𝓡 1) 𝓘(ℝ, E2) ∞ ((↑) : auS → E2) := contMDiff_coe_sphere
  exact (Complex.orthonormalBasisOneI.repr.symm.contDiff.contMDiff.comp
    hi).codRestrict_sphere _
noncomputable def i6j (T : ℝ) (hT : T ≠ 0) :
    AddCircle T ≃ₜ auS :=
  (AddCircle.homeomorphCircle hT).trans g08
noncomputable def b3X (T : ℝ) (s : ℝ) : auS :=
  g08 (Circle.exp (2 * Real.pi / T * s))
theorem g09 (T : ℝ) (hT : T ≠ 0) (s : ℝ) :
    i6j T hT (s : AddCircle T) = b3X T s := by
  change g08 (AddCircle.homeomorphCircle hT (s : AddCircle T)) = _
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  rfl
theorem addc (T : ℝ) :
    Qg 𝓘(ℝ, ℝ) (𝓡 1) ∞ (b3X T) :=
  adda.comp
    (contMDiff_circleExp.comp ((contDiff_const.mul contDiff_id).contMDiff))
theorem addd (T : ℝ) (hT : T ≠ 0) (q : auS) :
    ∃ s : auS → ℝ, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ s q ∧
      b3X T ∘ s = id := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  let J := g08
  let z₀ : Circle := J.symm q
  let r : auS → Circle := fun p => z₀⁻¹ * J.symm p
  let k : ℝ := T / (2 * Real.pi)
  let s : auS → ℝ := fun p =>
    k * Complex.arg (z₀ : ℂ) + k * (Complex.log (r p : ℂ)).im
  have hr : Qg (𝓡 1) (𝓡 1) ∞ r :=
    contMDiff_const.mul addb
  have hr₀ : (r q : ℂ) = 1 := by simp [r, z₀]
  have hlog : ContDiffAt ℝ ∞ Complex.log (r q : ℂ) := by
    rw [hr₀]
    exact (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ
  have adde : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun p => Complex.log (r p : ℂ)) q :=
    hlog.comp_contMDiffAt (f := fun p : auS => (r p : ℂ))
      (((contMDiff_coe_sphere (E := ℂ) (n := 1) :
      Qg (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ))).comp hr) q)
  have aWW : ContDiff ℝ ∞ (fun x : ℝ => k * Complex.arg (z₀ : ℂ) + k * x) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hs : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ s q :=
    aWW.comp_contMDiffAt (Complex.imCLM.contDiff.comp_contMDiffAt adde)
  have hk : 2 * Real.pi / T * k = 1 := by
    dsimp [k]
    field_simp [hT, Real.pi_ne_zero]
  refine ⟨s, hs, funext fun p => ?_⟩
  have hangle : 2 * Real.pi / T * s p =
      Complex.arg (z₀ : ℂ) + Complex.arg (r p : ℂ) := by
    dsimp [s]
    rw [mul_add, ← mul_assoc, hk, one_mul, ← mul_assoc, hk, one_mul, Complex.log_im]
  change J (Circle.exp (2 * Real.pi / T * s p)) = p
  rw [hangle, Circle.exp_add, Circle.exp_arg, Circle.exp_arg]
  simp only [r, mul_inv_cancel_left, J.apply_symm_apply]
end PoincareMT.M25.abJ
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem rRN
    {W : Type u} [Qc W] [Qi E3 W]
    [Qk (𝓡 3) ∞ W]
    (a3D : Ql (𝓡 3) (𝓡 3) W E3 ∞)
    (e : Qa (aZ × ℝ) W)
    {a b c h : ℝ}
    (hsource : e.source = univ ×ˢ Ioo a b)
    (he : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e e.source)
    (hei : Qd (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target)
    (hh : 0 < h) (ha : a < c - h) (hb : c + h < b) :
    bIR (fun p => a3D (e (p.1, c + h * p.2))) := by
  let height : Ql 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
    { toFun := fun t => c + h * t
      invFun := fun s => (s - c) / h
      left_inv := by
        intro t
        field_simp [hh.ne']
        ring
      right_inv := by
        intro s
        field_simp [hh.ne']
        ring
      contMDiff_toFun := (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
      contMDiff_invFun := ((contDiff_id.sub contDiff_const).div_const h).contMDiff }
  let A := (Diffeomorph.refl (𝓡 2) aZ ∞).prodCongr height
  let d : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (aZ × ℝ) W ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := he
      contMDiffOn_invFun := hei }
  let kappa := fun p : aZ × ℝ => a3D (e (p.1, c + h * p.2))
  have hmap : MapsTo A (univ ×ˢ Ioo (-1 : ℝ) 1) e.source := by
    intro z hz
    change (z.1, c + h * z.2) ∈ e.source
    rw [hsource]
    have hlo := mul_lt_mul_of_pos_left hz.2.1 hh
    have hhi := mul_lt_mul_of_pos_left hz.2.2 hh
    exact ⟨mem_univ _, by nlinarith, by nlinarith⟩
  have c3R (z : aZ × ℝ) (hz : z ∈ e.source) :
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e z :=
    ⟨d, hz, fun _ _ => rfl⟩
  have hloc : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      kappa (univ ×ˢ Ioo (-1 : ℝ) 1) := by
    intro z
    exact ((A.isLocalDiffeomorph z.1).comp (𝓡 3) W (c3R (A z.1) (hmap z.2))).comp
      (𝓡 3) E3 (a3D.isLocalDiffeomorph (e (A z.1)))
  refine ⟨hloc.contMDiffOn, ?_, ?_⟩
  · intro z hz w hw hzw
    exact A.injective (e.injOn (hmap hz) (hmap hw) (a3D.injective hzw))
  · intro z hz
    exact ((hloc ⟨z, hz⟩).mfderivToContinuousLinearEquiv (by simp)).injective
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M25.abJ.aY1
variable {ψ : aZ × ℝ → E3} {δ : ℝ} (S : aY1 ψ δ)
theorem e6s :
    ∃ e : Qa E3 E3,
      e.source = ball 0 S.radius ∧ e.target = S.chart '' ball 0 S.radius ∧
      (e : E3 → E3) = S.chart ∧ Qm ℝ ∞ e e.source ∧
      Qm ℝ ∞ e.symm e.target := by
  obtain ⟨Ψ, hΨ, hleft⟩ := S.ctO
  obtain ⟨e, hs, ht, he, _, hf, hi⟩ :=
    S.a4n.adcj hΨ isOpen_ball hleft
      (by simp) rfl
  exact ⟨e, hs, ht, he, hf, hi⟩
private theorem rRI (hδ : 0 ≤ δ) {s : ℝ} (hs : s ∈ Ioo δ 1) :
    S.side * s ∈ Ioo (-1 : ℝ) 1 := by
  have hpos : 0 < s := hδ.trans_lt hs.1
  rcases mul_self_eq_one_iff.mp S.dBP with kH | kH
  · simp only [kH, one_mul, mem_Ioo]
    exact ⟨by linarith, hs.2⟩
  · simp only [kH, neg_one_mul, mem_Ioo]
    constructor <;> linarith [hs.2]
theorem ggq (hψ : bIR ψ) (hδ : 0 ≤ δ) :
    Qm ℝ ∞ S.radial (Ioo δ 1) := by
  obtain ⟨q, hq⟩ := (NormedSpace.sphere_nonempty (E := E3) (x := 0) (r := 1)).mpr
    (by norm_num)
  let q₀ : aZ := ⟨q, hq⟩
  obtain ⟨e, hsource, htarget, he, _, hi⟩ := S.e6s
  have aak : Qd 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) ∞
      (fun t : ℝ => ψ (q₀, S.side * t)) (Ioo δ 1) := by
    exact hψ.1.comp
      (contMDiff_const.prodMk (contDiff_const.mul contDiff_id).contMDiff).contMDiffOn
      (fun t ht => ⟨mem_univ q₀, S.rRI hδ ht⟩)
  have hball (t : ℝ) (ht : t ∈ Ioo δ 1) :
      S.radial t • (S.amf q₀).1 ∈ e.source := by
    rw [hsource, mem_ball_zero_iff]
    rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp (S.amf q₀).2,
      mul_one, abs_of_pos (S.bqT t ⟨ht.1.le, ht.2⟩)]
    exact S.cIm t ⟨ht.1.le, ht.2⟩
  have yI (t : ℝ) (ht : t ∈ Ioo δ 1) :
      e (S.radial t • (S.amf q₀).1) = ψ (q₀, S.side * t) := by
    rw [he]
    exact S.cRC q₀ t ⟨ht.1.le, ht.2⟩
  have himage : MapsTo (fun t : ℝ => ψ (q₀, S.side * t)) (Ioo δ 1) e.target := by
    intro t ht
    change ψ (q₀, S.side * t) ∈ e.target
    rw [← yI t ht]
    exact e.map_source (hball t ht)
  have yQ (t : ℝ) (ht : t ∈ Ioo δ 1) :
      e.symm (ψ (q₀, S.side * t)) = S.radial t • (S.amf q₀).1 := by
    rw [← yI t ht, e.left_inv (hball t ht)]
  have hnorm (t : ℝ) (ht : t ∈ Ioo δ 1) :
      ‖e.symm (ψ (q₀, S.side * t))‖ = S.radial t := by
    rw [yQ t ht, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp (S.amf q₀).2, mul_one,
      abs_of_pos (S.bqT t ⟨ht.1.le, ht.2⟩)]
  have hinv : Qm ℝ ∞ (fun t : ℝ => e.symm (ψ (q₀, S.side * t))) (Ioo δ 1) :=
    (hi.contMDiffOn.comp aak himage).contDiffOn
  have hn : Qm ℝ ∞ (fun t : ℝ => ‖e.symm (ψ (q₀, S.side * t))‖) (Ioo δ 1) :=
    hinv.norm ℝ (fun t ht => norm_ne_zero_iff.mp ((hnorm t ht).trans_ne
      (S.bqT t ⟨ht.1.le, ht.2⟩).ne'))
  exact hn.congr fun t ht => (hnorm t ht).symm
theorem add0 (hψ : bIR ψ) (hδ : 0 ≤ δ)
    {s : ℝ} (hs : s ∈ Ioo δ 1) : deriv S.radial s ≠ 0 := by
  obtain ⟨q, hq⟩ := (NormedSpace.sphere_nonempty (E := E3) (x := 0) (r := 1)).mpr
    (by norm_num)
  let q₀ : aZ := ⟨q, hq⟩
  let u : E3 := (S.amf q₀).1
  have hball : S.radial s • u ∈ ball 0 S.radius := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (S.amf q₀).2
    rw [hu, mul_one, abs_of_pos (S.bqT s ⟨hs.1.le, hs.2⟩)]
    exact S.cIm s ⟨hs.1.le, hs.2⟩
  have hr := ((S.ggq hψ hδ).contDiffAt
    (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
  have hC := (S.a4n.contDiffAt (isOpen_ball.mem_nhds hball)).differentiableAt
    (by simp)
  intro hz
  have hrad : Qo (fun t : ℝ => S.radial t • u) 0 s := by
    simpa only [hz, zero_smul] using hr.hasDerivAt.smul_const u
  have hzero : Qo (fun t : ℝ => ψ (q₀, S.side * t)) 0 s := by
    have hc : Qo (fun t : ℝ => S.chart (S.radial t • u)) 0 s := by
      simpa only [Function.comp_def, map_zero] using! hC.hasFDerivAt.comp_hasDerivAt s hrad
    apply hc.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact (S.cRC q₀ t ⟨ht.1.le, ht.2⟩).symm
  have hpoint : (q₀, S.side * s) ∈ (univ ×ˢ Ioo (-1 : ℝ) 1) :=
    ⟨mem_univ _, S.rRI hδ hs⟩
  have hψs := (hψ.1.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hpoint)).mdifferentiableAt
    (by simp)
  have hmul : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => S.side * t) :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hj : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun t : ℝ => (q₀, S.side * t)) s :=
    mdifferentiableAt_const.prodMk ((hmul s).mdifferentiableAt (by simp))
  have hja : mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun t : ℝ => (q₀, S.side * t)) s 1 = (0, S.side) := by
    rw [mfderiv_prodMk mdifferentiableAt_const ((hmul s).mdifferentiableAt (by simp))]
    change ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun _ : ℝ => q₀) s) 1,
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => S.side * t) s) 1) = (0, S.side)
    apply Prod.ext
    · rw [mfderiv_const]
      rfl
    · rw [mfderiv_eq_fderiv]
      change deriv (fun t : ℝ => S.side * t) s = S.side
      simp
  have hchain : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ψ (q₀, S.side * s)
      (0, S.side) = 0 := by
    have h := mfderiv_comp_apply s hψs hj (1 : ℝ)
    rw [hja, mfderiv_eq_fderiv] at h
    change deriv (fun t : ℝ => ψ (q₀, S.side * t)) s = _ at h
    rw [hzero.deriv] at h
    exact h.symm
  have bvj : (0, S.side) = (0 : Qf ℝ (Fin 2) × ℝ) :=
    hψ.2.2 _ hpoint (by simpa only [map_zero] using hchain)
  have kH : S.side = 0 := congrArg Prod.snd bvj
  have := S.dBP
  simp [kH] at this
theorem kw6 (hψ : bIR ψ) (hδ : 0 ≤ δ)
    {s : ℝ} (hs : s ∈ Ioo δ 1) : 0 < deriv S.radial s := by
  have hmono : MonotoneOn S.radial (Ioo δ 1) :=
    S.bjd.monotoneOn.mono Ioo_subset_Ico_self
  have hnonneg := hmono.derivWithin_nonneg (x := s)
  rw [derivWithin_of_isOpen isOpen_Ioo hs] at hnonneg
  exact lt_of_le_of_ne hnonneg (S.add0 hψ hδ hs).symm
end PoincareMT.M25.abJ.aY1
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric IsManifold
open scoped Manifold ContDiff
namespace PoincareMT.M25.abJ
noncomputable def aK0 (v : vG) :
    Qa vG E3 := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact stereographic' 3 v
@[simp] theorem cUG (v : vG) :
    (aK0 v).source = {v}ᶜ := by
  simp [aK0]
@[simp] theorem c36 (v : vG) :
    (aK0 v).target = univ := by
  simp [aK0]
theorem c37 (v : vG) :
    aK0 v ∈ maximalAtlas (𝓡 3) ∞ vG := by
  apply IsManifold.subset_maximalAtlas
  exact ⟨v, rfl⟩
@[simp] theorem gPm (v : vG) :
    aK0 v (-v) = 0 := by
  simp [aK0, stereographic', stereographic_apply_neg]
@[simp] theorem iJT (v : vG) :
    (aK0 v).symm 0 = -v := by
  have hv : -v ∈ (aK0 v).source := by
    rw [cUG]
    simpa only [mem_compl_iff, mem_singleton_iff, ne_comm] using
      ne_neg_of_mem_unit_sphere ℝ v
  simpa only [gPm] using
    (aK0 v).left_inv hv
theorem add4 (v : vG) :
    ((aK0 v).symm.trans (aK0 (-v))).source =
      ({0} : Set E3)ᶜ := by
  ext x
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    c36, cUG]
  simp only [mem_inter_iff, mem_univ, true_and, mem_preimage, mem_compl_iff,
    mem_singleton_iff]
  constructor
  · intro hx hzero
    exact hx (hzero ▸ iJT v)
  · intro hx heq
    apply hx
    have h := congrArg (aK0 v) heq
    rw [(aK0 v).right_inv (by simp),
      gPm] at h
    exact h
end PoincareMT.M25.abJ
end
section
open Set Metric Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M25.abJ
theorem rPk
    {M : Type u} [Qc M]
    [Qi (Qf ℝ (Fin 3)) M]
    [Qk (𝓡 3) ∞ M]
    (e f : Qa e8 M)
    (aSk : univ ×ˢ Ioc (-1 : ℝ) 0 ⊆ e.source)
    (fmn : univ ×ˢ Ico (0 : ℝ) 1 ⊆ f.source)
    (he : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e e.source)
    (hei : Qd (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target)
    (hf : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f f.source)
    (hfi : Qd (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f.symm f.target)
    (hzero : range (fun q : aZ => e (q, 0)) =
      range (fun q : aZ => f (q, 0)))
    (hinter : (e '' (univ ×ˢ Ioc (-1 : ℝ) 0)) ∩
        (f '' (univ ×ˢ Ico (0 : ℝ) 1)) =
      range (fun q : aZ => e (q, 0))) :
    Nonempty (ae2
      ((e '' (univ ×ˢ Ioc (-1 : ℝ) 0)) ∪
        (f '' (univ ×ˢ Ico (0 : ℝ) 1)))) := by
  classical
  let Lh := e '' (univ ×ˢ Ioc (-1 : ℝ) 0)
  let Rh := f '' (univ ×ˢ Ico (0 : ℝ) 1)
  have he0 (q : aZ) : (q, 0) ∈ e.source :=
    aSk ⟨mem_univ _, by norm_num⟩
  have hf0 (q : aZ) : (q, 0) ∈ f.source :=
    fmn ⟨mem_univ _, by norm_num⟩
  have het (q : aZ) : e (q, 0) ∈ f.target := by
    have hq : e (q, 0) ∈ range (fun p : aZ => f (p, 0)) := by
      rw [← hzero]
      exact mem_range_self q
    obtain ⟨p, hp⟩ := hq
    exact hp ▸ f.map_source (hf0 p)
  have hft (q : aZ) : f (q, 0) ∈ e.target := by
    have hq : f (q, 0) ∈ range (fun p : aZ => e (p, 0)) := by
      rw [hzero]
      exact mem_range_self q
    obtain ⟨p, hp⟩ := hq
    exact hp ▸ e.map_source (he0 p)
  let a : aZ → aZ := fun q => (f.symm (e (q, 0))).1
  let b : aZ → aZ := fun q => (e.symm (f (q, 0))).1
  have ha (q : aZ) : f.symm (e (q, 0)) = (a q, 0) := by
    have hq : e (q, 0) ∈ range (fun p : aZ => f (p, 0)) := by
      rw [← hzero]
      exact mem_range_self q
    obtain ⟨p, hp⟩ := hq
    have hp' : f.symm (e (q, 0)) = (p, 0) := by
      rw [← hp]
      exact f.left_inv (hf0 p)
    dsimp only [a]
    rw [hp']
  have hb (q : aZ) : e.symm (f (q, 0)) = (b q, 0) := by
    have hq : f (q, 0) ∈ range (fun p : aZ => e (p, 0)) := by
      rw [hzero]
      exact mem_range_self q
    obtain ⟨p, hp⟩ := hq
    have hp' : e.symm (f (q, 0)) = (p, 0) := by
      rw [← hp]
      exact e.left_inv (he0 p)
    dsimp only [b]
    rw [hp']
  have hfa (q : aZ) : f (a q, 0) = e (q, 0) := by
    rw [← ha]
    exact f.right_inv (het q)
  have heb (q : aZ) : e (b q, 0) = f (q, 0) := by
    rw [← hb]
    exact e.right_inv (hft q)
  have hea : Qg (𝓡 2) (𝓡 3) ∞ (fun q : aZ => e (q, 0)) :=
    he.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) he0
  have hfb : Qg (𝓡 2) (𝓡 3) ∞ (fun q : aZ => f (q, 0)) :=
    hf.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) hf0
  let A : Ql (𝓡 2) (𝓡 2) aZ aZ ∞ :=
    { toFun := a
      invFun := b
      left_inv := fun q => by
        change (e.symm (f (a q, 0))).1 = q
        rw [hfa, e.left_inv (he0 q)]
      right_inv := fun q => by
        change (f.symm (e (b q, 0))).1 = q
        rw [heb, f.left_inv (hf0 q)]
      contMDiff_toFun := contMDiff_fst.comp (hfi.comp_contMDiff hea het)
      contMDiff_invFun := contMDiff_fst.comp (hei.comp_contMDiff hfb hft) }
  have hA0 (q : aZ) : f (A q, 0) = e (q, 0) := hfa q
  let E3 := Qf ℝ (Fin 3)
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  obtain ⟨q0, hq0⟩ := (NormedSpace.sphere_nonempty (E := E3)).mpr
    (show (0 : ℝ) ≤ 1 by norm_num)
  obtain ⟨Q, hQs, hQt, hQf, a4m, _, hQ, hQi⟩ :=
    kwW (n := 2) (⟨q0, hq0⟩ : aZ)
  have clL (p : e8) (hp : 0 < p.2) : ‖Q p‖ = p.2 := by
    rw [hQf, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp p.1.property,
      mul_one, abs_of_pos hp]
  have g9n (q : aZ) : Q.symm q.val = (q, 1) := by
    have hq : Q (q, 1) = q.val := by rw [hQf]; simp
    rw [← hq]
    exact Q.left_inv (by rw [hQs]; exact ⟨mem_univ _, by norm_num⟩)
  have hr : Qm ℝ ∞ (fun r : ℝ => 1 - r⁻¹) (Ioi 0) :=
    contDiffOn_const.sub (contDiffOn_id.inv (fun _ hr => ne_of_gt hr))
  have hri : Qm ℝ ∞ (fun t : ℝ => (1 - t)⁻¹) (Iio 1) :=
    (contDiffOn_const.sub contDiffOn_id).inv (fun _ ht => ne_of_gt (sub_pos.mpr ht))
  let l : Qa ℝ ℝ :=
    { toFun := fun r => r - 1
      invFun := fun t => t + 1
      source := Ioi 0
      target := Ioi (-1)
      map_source' := fun x hx => by
        change 0 < x at hx
        change -1 < x - 1
        linarith
      map_target' := fun x hx => by
        change -1 < x at hx
        change 0 < x + 1
        linarith
      left_inv' := fun _ _ => sub_add_cancel _ _
      right_inv' := fun _ _ => add_sub_cancel_right _ _
      open_source := isOpen_Ioi
      open_target := isOpen_Ioi
      continuousOn_toFun := (continuous_id.sub continuous_const).continuousOn
      continuousOn_invFun := (continuous_id.add continuous_const).continuousOn }
  let r : Qa ℝ ℝ :=
    { toFun := fun r => 1 - r⁻¹
      invFun := fun t => (1 - t)⁻¹
      source := Ioi 0
      target := Iio 1
      map_source' := fun x hx => by
        change 0 < x at hx
        change 1 - x⁻¹ < 1
        exact sub_lt_self _ (inv_pos.mpr hx)
      map_target' := fun x hx => by
        change x < 1 at hx
        change 0 < (1 - x)⁻¹
        exact inv_pos.mpr (sub_pos.mpr hx)
      left_inv' := fun x _ => by
        rw [sub_sub_cancel, inv_inv]
      right_inv' := fun x _ => by
        rw [inv_inv, sub_sub_cancel]
      open_source := isOpen_Ioi
      open_target := isOpen_Iio
      continuousOn_toFun := hr.continuousOn
      continuousOn_invFun := hri.continuousOn }
  let PL := (OpenPartialHomeomorph.refl aZ).prod l
  let PR := A.toHomeomorph.toOpenPartialHomeomorph.prod r
  have hPL : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ PL PL.source :=
    (contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)).contMDiffOn
  have nfe : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ PL.symm PL.target :=
    (contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)).contMDiffOn
  have hPR : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ PR PR.source :=
    (A.contMDiff.comp contMDiff_fst).contMDiffOn.prodMk
      (hr.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2))
  have hPRi : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ PR.symm PR.target :=
    (A.symm.contMDiff.comp contMDiff_fst).contMDiffOn.prodMk
      (hri.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2))
  let EL := Q.symm.trans' PL hQs
  let HR := Q.symm.trans' PR hQs
  have hEL (x : E3) : EL x = ((Q.symm x).1, ‖x‖ - 1) := by
    change ((Q.symm x).1, (Q.symm x).2 - 1) = _
    rw [a4m]
  have hHR (x : E3) : HR x = (A (Q.symm x).1, 1 - ‖x‖⁻¹) := by
    change (A (Q.symm x).1, 1 - (Q.symm x).2⁻¹) = _
    rw [a4m]
  have adgl : Qd (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ EL EL.source :=
    hPL.comp hQi (fun x hx => by
      change Q.symm x ∈ univ ×ˢ Ioi 0
      rw [← hQs]
      exact Q.map_target hx)
  have adgm : Qd (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ HR HR.source :=
    hPR.comp hQi (fun x hx => by
      change Q.symm x ∈ univ ×ˢ Ioi 0
      rw [← hQs]
      exact Q.map_target hx)
  have npQ : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ EL.symm EL.target :=
    hQ.comp_contMDiffOn nfe
  have hHRi : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ HR.symm HR.target :=
    hQ.comp_contMDiffOn hPRi
  let E := EL.trans e
  let H := HR.trans f
  have hE : Qd (𝓡 3) (𝓡 3) ∞ E E.source := he.comp' adgl
  have hEi : Qd (𝓡 3) (𝓡 3) ∞ E.symm E.target := npQ.comp' hei
  have hH : Qd (𝓡 3) (𝓡 3) ∞ H H.source := hf.comp' adgm
  have hHi : Qd (𝓡 3) (𝓡 3) ∞ H.symm H.target := hHRi.comp' hfi
  have hEs (x : E3) : x ∈ E.source ↔ x ≠ 0 ∧ EL x ∈ e.source := by
    change (x ∈ Q.target ∧ EL x ∈ e.source) ↔ _
    rw [hQt]
    rfl
  have hHs (x : E3) : x ∈ H.source ↔ x ≠ 0 ∧ HR x ∈ f.source := by
    change (x ∈ Q.target ∧ HR x ∈ f.source) ↔ _
    rw [hQt]
    rfl
  have cow {x : E3} (hx : 0 < ‖x‖) (hx' : ‖x‖ ≤ 1) :
      EL x ∈ univ ×ˢ Ioc (-1 : ℝ) 0 := by
    rw [hEL]
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  have kvT {x : E3} (hx : 1 ≤ ‖x‖) : HR x ∈ univ ×ˢ Ico (0 : ℝ) 1 := by
    have hpos : 0 < ‖x‖ := zero_lt_one.trans_le hx
    have hi := (inv_le_one₀ hpos).mpr hx
    rw [hHR]
    exact ⟨mem_univ _, by constructor <;> linarith [inv_pos.mpr hpos]⟩
  have kxo {x : E3} (hx : 0 < ‖x‖) (hx' : ‖x‖ ≤ 1) : x ∈ E.source :=
    (hEs x).mpr ⟨norm_pos_iff.mp hx, aSk (cow hx hx')⟩
  have gde {x : E3} (hx : 1 ≤ ‖x‖) : x ∈ H.source :=
    (hHs x).mpr ⟨norm_pos_iff.mp (zero_lt_one.trans_le hx), fmn (kvT hx)⟩
  have i6H : E '' {x : E3 | 0 < ‖x‖ ∧ ‖x‖ ≤ 1} = Lh := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨EL x, cow hx.1 hx.2, rfl⟩
    · rintro ⟨⟨q, t⟩, ht, rfl⟩
      have hpos : 0 < t + 1 := by linarith [ht.2.1]
      refine ⟨Q (q, t + 1), ?_, ?_⟩
      · change 0 < ‖Q (q, t + 1)‖ ∧ ‖Q (q, t + 1)‖ ≤ 1
        rw [clL (q, t + 1) hpos]
        exact ⟨hpos, by linarith [ht.2.2]⟩
      · change e (PL (Q.symm (Q (q, t + 1)))) = e (q, t)
        rw [Q.left_inv (by rw [hQs]; exact ⟨mem_univ _, hpos⟩)]
        congr 1
        exact Prod.ext rfl (add_sub_cancel_right t 1)
  have bUh : H '' {x : E3 | 1 ≤ ‖x‖} = Rh := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨HR x, kvT hx, rfl⟩
    · rintro ⟨⟨q, t⟩, ht, rfl⟩
      have hpos : 0 < 1 - t := sub_pos.mpr ht.2.2
      refine ⟨Q (A.symm q, (1 - t)⁻¹), ?_, ?_⟩
      · change 1 ≤ ‖Q (A.symm q, (1 - t)⁻¹)‖
        rw [clL (A.symm q, (1 - t)⁻¹) (inv_pos.mpr hpos)]
        exact (one_le_inv₀ hpos).mpr (by linarith [ht.2.1])
      · change f (PR (Q.symm (Q (A.symm q, (1 - t)⁻¹)))) = f (q, t)
        rw [Q.left_inv (by rw [hQs]; exact ⟨mem_univ _, inv_pos.mpr hpos⟩)]
        congr 1
        apply Prod.ext
        · exact A.apply_symm_apply q
        · change 1 - ((1 - t)⁻¹)⁻¹ = t
          rw [inv_inv, sub_sub_cancel]
  have nqv (q : aZ) : E q.val = e (q, 0) := by
    change e (PL (Q.symm q.val)) = _
    rw [g9n]
    change e (q, 1 - 1) = _
    rw [sub_self]
  have nqw (q : aZ) : H q.val = e (q, 0) := by
    change f (PR (Q.symm q.val)) = _
    rw [g9n]
    change f (A q, 1 - (1 : ℝ)⁻¹) = _
    simpa only [inv_one, sub_self] using hA0 q
  have c1Y : sphere (0 : E3) 1 ⊆ E.source := by
    intro x hx
    have hn := mem_sphere_zero_iff_norm.mp hx
    exact kxo (by rw [hn]; norm_num) (by rw [hn])
  have eYd : sphere (0 : E3) 1 ⊆ H.source := by
    intro x hx
    exact gde (by rw [mem_sphere_zero_iff_norm.mp hx])
  let J := H.trans E.symm
  have hJ : Qd (𝓡 3) (𝓡 3) ∞ J J.source := hEi.comp' hH
  have hJi : Qd (𝓡 3) (𝓡 3) ∞ J.symm J.target := hHi.comp' hE
  have nqx : sphere (0 : E3) 1 ⊆ J.source := by
    intro x hx
    refine ⟨eYd hx, ?_⟩
    have heq : H x = E x := (nqw ⟨x, hx⟩).trans (nqv ⟨x, hx⟩).symm
    change H x ∈ E.target
    rw [heq]
    exact E.map_source (c1Y hx)
  have fn9 (x : E3) (hx : x ∈ sphere (0 : E3) 1) : J x = x := by
    change E.symm (H x) = x
    rw [nqw ⟨x, hx⟩, ← nqv ⟨x, hx⟩]
    exact E.left_inv (c1Y hx)
  have naU (x : E3) (hx : x ∈ J.source) (hn : 1 ≤ ‖x‖) : 1 ≤ ‖J x‖ := by
    by_contra hnot
    have hlt : ‖J x‖ < 1 := lt_of_not_ge hnot
    have hj : J x ∈ E.source := E.map_target hx.2
    have hpos : 0 < ‖J x‖ := norm_pos_iff.mpr ((hEs _).mp hj).1
    have heq : E (J x) = H x := E.right_inv hx.2
    have hl : H x ∈ Lh := by
      rw [← heq, ← i6H]
      exact ⟨J x, ⟨hpos, hlt.le⟩, rfl⟩
    have hr' : H x ∈ Rh := by rw [← bUh]; exact ⟨x, hn, rfl⟩
    have hz : H x ∈ range (fun q : aZ => e (q, 0)) := by
      rw [← hinter]
      exact ⟨hl, hr'⟩
    obtain ⟨q, hq⟩ := hz
    have heq' : J x = q.val := E.injOn hj (c1Y q.property) (by
      rw [heq, nqv]
      exact hq.symm)
    rw [heq', mem_sphere_zero_iff_norm.mp q.property] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt
  obtain ⟨F, izl, emQ, bpQ, csS, _⟩ :=
    rSp J hJ.contDiffOn hJi.contDiffOn nqx fn9
      (fun x hx => by
        filter_upwards [J.open_source.mem_nhds (nqx hx)] with y hy
        exact naU y hy)
  obtain ⟨N0, adgo, adgp, m6S⟩ := eventually_nhdsSet_iff_exists.mp emQ
  let N := N0 ∩ J.source
  let W := F '' N
  have b7c : IsOpen N := adgo.inter J.open_source
  have amu : IsOpen W := F.toHomeomorph.isOpen_image.mpr b7c
  have i6I : sphere (0 : E3) 1 ⊆ W := by
    intro x hx
    exact ⟨x, ⟨adgp hx, nqx hx⟩, izl x hx⟩
  let K0 := F.symm.toHomeomorph.toOpenPartialHomeomorph.trans H
  have hK0 : Qd (𝓡 3) (𝓡 3) ∞ K0 K0.source :=
    hH.comp' F.symm.contMDiff.contMDiffOn
  have hK0i : Qd (𝓡 3) (𝓡 3) ∞ K0.symm K0.target :=
    F.contMDiff.comp_contMDiffOn (hHi.mono inter_subset_left)
  have fzM {x : E3} (hx : x ∈ W) :
      x ∈ E.source ∧ x ∈ K0.source ∧ E x = K0 x := by
    obtain ⟨y, hy, rfl⟩ := hx
    have hFJ : F y = J y := m6S y hy.1
    have hj : J y ∈ E.source := E.map_target hy.2.2
    refine ⟨by rwa [← hFJ] at hj, ?_, ?_⟩
    · change F y ∈ univ ∧ F.symm (F y) ∈ H.source
      exact ⟨mem_univ _, by rw [F.symm_apply_apply]; exact hy.2.1⟩
    · change E (F y) = H (F.symm (F y))
      rw [F.symm_apply_apply, hFJ]
      exact E.right_inv hy.2.2
  have rSq (s : Set E3) (hs : F '' s = s) (x : E3) : F x ∈ s ↔ x ∈ s := by
    constructor
    · intro hx
      rw [← hs] at hx
      obtain ⟨y, hy, heq⟩ := hx
      exact F.injective heq ▸ hy
    · intro hx
      rw [← hs]
      exact ⟨x, hx, rfl⟩
  have adgr (x : E3) : ‖F.symm x‖ < 1 ↔ ‖x‖ < 1 := by
    simpa only [F.apply_symm_apply, mem_ball_zero_iff] using
      (rSq (ball 0 1) bpQ (F.symm x)).symm
  have adgs (x : E3) : ‖F.symm x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
    simpa only [F.apply_symm_apply, mem_closedBall_zero_iff] using
      (rSq (closedBall 0 1) csS (F.symm x)).symm
  have nqy (x : E3) : 1 ≤ ‖F.symm x‖ ↔ 1 ≤ ‖x‖ := by
    simpa only [not_lt] using not_congr (adgr x)
  have adgt (x : E3) : 1 < ‖F.symm x‖ ↔ 1 < ‖x‖ := by
    simpa only [not_le] using not_congr (adgs x)
  let V := {x : E3 | 1 < ‖x‖} ∪ W
  have hVopen : IsOpen V := (isOpen_lt continuous_const continuous_norm).union amu
  let K := K0.restrOpen V hVopen
  have hK : Qd (𝓡 3) (𝓡 3) ∞ K K.source := hK0.mono inter_subset_left
  have hKi : Qd (𝓡 3) (𝓡 3) ∞ K.symm K.target :=
    hK0i.mono inter_subset_left
  have csC {x : E3} (hx : 1 ≤ ‖x‖) : x ∈ K.source := by
    refine ⟨⟨mem_univ _, gde ((nqy x).mpr hx)⟩, ?_⟩
    by_cases hgt : 1 < ‖x‖
    · exact Or.inl hgt
    · exact Or.inr (i6I (mem_sphere_zero_iff_norm.mpr
        (le_antisymm (le_of_not_gt hgt) hx)))
  have hKW {x : E3} (hx : x ∈ W) : x ∈ K.source :=
    ⟨(fzM hx).2.1, Or.inr hx⟩
  have bn3 : K '' {x : E3 | 1 ≤ ‖x‖} = Rh := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← bUh]
      exact ⟨F.symm x, (nqy x).mpr hx, rfl⟩
    · intro hp
      rw [← bUh] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      refine ⟨F y, (nqy (F y)).mp (by rwa [F.symm_apply_apply]), ?_⟩
      change H (F.symm (F y)) = H y
      rw [F.symm_apply_apply]
  have adgu {x : E3} (hx : 1 < ‖x‖) : K x ∉ Lh := by
    intro hl
    have hr' : K x ∈ Rh := by rw [← bn3]; exact ⟨x, hx.le, rfl⟩
    have hz : K x ∈ range (fun q : aZ => e (q, 0)) := by
      rw [← hinter]
      exact ⟨hl, hr'⟩
    obtain ⟨q, hq⟩ := hz
    have hgt := (adgt x).mpr hx
    have heq : F.symm x = q.val :=
      H.injOn (gde hgt.le) (eYd q.property) (by
        rw [nqw]
        exact hq.symm)
    rw [heq, mem_sphere_zero_iff_norm.mp q.property] at hgt
    exact (lt_irrefl (1 : ℝ)) hgt
  have cUB : E.IsImage (closedBall 0 1) Lh := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    constructor
    · intro hp
      rw [← i6H] at hp
      obtain ⟨y, hy, heq⟩ := hp
      exact E.injOn (kxo hy.1 hy.2) hx heq ▸ hy.2
    · intro hn
      rw [← i6H]
      exact ⟨x, ⟨norm_pos_iff.mpr ((hEs x).mp hx).1, hn⟩, rfl⟩
  have ebZ : K.IsImage (closedBall 0 1) Lh := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    constructor
    · intro hp
      by_contra hn
      exact adgu (lt_of_not_ge hn) hp
    · intro hn
      have hw : x ∈ W := hx.2.resolve_left (not_lt_of_ge hn)
      change K0 x ∈ Lh
      rw [← (fzM hw).2.2]
      exact (cUB (fzM hw).1).mpr (mem_closedBall_zero_iff.mpr hn)
  have adgv : sphere (0 : E3) 1 ⊆ K.source := by
    intro x hx
    exact csC (by rw [mem_sphere_zero_iff_norm.mp hx])
  have cW : E.source ∩ frontier (closedBall 0 1) =
      K.source ∩ frontier (closedBall 0 1) := by
    rw [frontier_closedBall (0 : E3) one_ne_zero]
    rw [inter_eq_right.mpr c1Y, inter_eq_right.mpr adgv]
  have duO : EqOn E K (E.source ∩ frontier (closedBall 0 1)) := by
    intro x hx
    have hs : x ∈ sphere (0 : E3) 1 := by
      simpa only [frontier_closedBall (0 : E3) one_ne_zero] using hx.2
    exact (fzM (i6I hs)).2.2
  let dQ := E.piecewise K (closedBall 0 1) Lh cUB ebZ cW duO
  have kxp {x : E3} (hx : ‖x‖ ≤ 1) : dQ x = E x :=
    if_pos (mem_closedBall_zero_iff.mpr hx)
  have gLR {x : E3} (hx : 1 < ‖x‖) : dQ x = K x :=
    if_neg (fun h => not_le_of_gt hx (mem_closedBall_zero_iff.mp h))
  have cD1 : EqOn dQ E W := by
    intro x hx
    by_cases hn : ‖x‖ ≤ 1
    · exact kxp hn
    · exact (gLR (lt_of_not_ge hn)).trans (fzM hx).2.2.symm
  have adgw {x : E3} (hx : 1 ≤ ‖x‖) : dQ x = K x := by
    by_cases hn : 1 < ‖x‖
    · exact gLR hn
    · have hs : x ∈ sphere (0 : E3) 1 :=
        mem_sphere_zero_iff_norm.mpr (le_antisymm (le_of_not_gt hn) hx)
      exact (cD1 (i6I hs)).trans (fzM (i6I hs)).2.2
  have cDb : dQ.source = ({0} : Set E3)ᶜ := by
    ext x
    change ((x ∈ E.source ∧ x ∈ closedBall 0 1) ∨
      (x ∈ K.source ∧ x ∉ closedBall 0 1)) ↔ x ≠ 0
    constructor
    · rintro (hx | hx)
      · exact ((hEs x).mp hx.1).1
      · have hn : 1 < ‖x‖ := lt_of_not_ge (fun h => hx.2 (mem_closedBall_zero_iff.mpr h))
        exact norm_pos_iff.mp (zero_lt_one.trans hn)
    · intro hx
      by_cases hn : ‖x‖ ≤ 1
      · exact Or.inl ⟨kxo (norm_pos_iff.mpr hx) hn, mem_closedBall_zero_iff.mpr hn⟩
      · exact Or.inr ⟨csC (lt_of_not_ge hn).le,
          fun h => hn (mem_closedBall_zero_iff.mp h)⟩
  have adgx : dQ.target = Lh ∪ Rh := by
    rw [← dQ.image_source_eq_target, cDb]
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hn : ‖x‖ ≤ 1
      · rw [kxp hn]
        left
        rw [← i6H]
        exact ⟨x, ⟨norm_pos_iff.mpr hx, hn⟩, rfl⟩
      · rw [gLR (lt_of_not_ge hn)]
        right
        rw [← bn3]
        exact ⟨x, (lt_of_not_ge hn).le, rfl⟩
    · rintro (hp | hp)
      · rw [← i6H] at hp
        obtain ⟨x, hx, rfl⟩ := hp
        exact ⟨x, norm_pos_iff.mp hx.1, kxp hx.2⟩
      · rw [← bn3] at hp
        obtain ⟨x, hx, rfl⟩ := hp
        exact ⟨x, norm_pos_iff.mp (zero_lt_one.trans_le hx), adgw hx⟩
  have hlocal (x : E3) (hx : x ∈ dQ.source) :
      ∃ g : Qa E3 M, ∃ O : Set E3,
        IsOpen O ∧ x ∈ O ∧ O ⊆ dQ.source ∧ O ⊆ g.source ∧ EqOn dQ g O ∧
        Qd (𝓡 3) (𝓡 3) ∞ g g.source ∧
        Qd (𝓡 3) (𝓡 3) ∞ g.symm g.target := by
    by_cases hw : x ∈ W
    · refine ⟨E, W, amu, hw, ?_, fun _ hy => (fzM hy).1, cD1, hE, hEi⟩
      intro y hy
      rw [cDb]
      exact ((hEs y).mp (fzM hy).1).1
    · by_cases hn : ‖x‖ < 1
      · have hne : x ≠ 0 := by simpa only [cDb, mem_compl_iff, mem_singleton_iff] using hx
        refine ⟨E, E.source ∩ ball 0 1, E.open_source.inter isOpen_ball,
          ⟨kxo (norm_pos_iff.mpr hne) hn.le, mem_ball_zero_iff.mpr hn⟩,
          ?_, inter_subset_left, ?_, hE, hEi⟩
        · intro y hy
          exact Or.inl ⟨hy.1, ball_subset_closedBall hy.2⟩
        · intro y hy
          exact kxp (mem_ball_zero_iff.mp hy.2).le
      · have hgt : 1 < ‖x‖ := by
          by_contra hnot
          exact hw (i6I (mem_sphere_zero_iff_norm.mpr
            (le_antisymm (le_of_not_gt hnot) (le_of_not_gt hn))))
        refine ⟨K, K.source ∩ (closedBall 0 1)ᶜ,
          K.open_source.inter isClosed_closedBall.isOpen_compl,
          ⟨csC hgt.le, fun h => not_le_of_gt hgt (mem_closedBall_zero_iff.mp h)⟩,
          ?_, inter_subset_left, ?_, hK, hKi⟩
        · intro y hy
          exact Or.inr hy
        · intro y hy
          exact gLR (lt_of_not_ge (fun h => hy.2 (mem_closedBall_zero_iff.mpr h)))
  have aaV : Qd (𝓡 3) (𝓡 3) ∞ dQ dQ.source := by
    intro x hx
    obtain ⟨g, O, hO, xQ, _, hOg, heq, hg, _⟩ := hlocal x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (hg.contMDiffAt (g.open_source.mem_nhds (hOg xQ))).congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds xQ] with y hy
    exact heq hy
  have f20 : Qd (𝓡 3) (𝓡 3) ∞ dQ.symm dQ.target := by
    intro p hp
    obtain ⟨g, O, hO, xQ, hOP, hOg, heq, _, hgi⟩ :=
      hlocal (dQ.symm p) (dQ.map_target hp)
    have hpO : p ∈ g '' O :=
      ⟨dQ.symm p, xQ, (heq xQ).symm.trans (dQ.right_inv hp)⟩
    have hpt : p ∈ g.target := by
      obtain ⟨x, hx, rfl⟩ := hpO
      exact g.map_source (hOg hx)
    have adgy := g.isOpen_image_of_subset_source hO hOg
    apply ContMDiffAt.contMDiffWithinAt
    apply (hgi.contMDiffAt (g.open_target.mem_nhds hpt)).congr_of_eventuallyEq
    filter_upwards [adgy.mem_nhds hpO] with y hy
    obtain ⟨z, hz, rfl⟩ := hy
    calc
      dQ.symm (g z) = dQ.symm (dQ z) := congrArg dQ.symm (heq hz).symm
      _ = z := dQ.left_inv (hOP hz)
      _ = g.symm (g z) := (g.left_inv (hOg hz)).symm
  have hmatch : dQ.source = Q.target := cDb.trans hQt.symm
  let P := dQ.symm.trans' Q.symm hmatch
  have hPs : P.source = Lh ∪ Rh := adgx
  have hPt : P.target = {z : e8 | 0 < z.2} := by
    change Q.source = _
    rw [hQs]
    ext z
    simp
  have hP : Qd (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ P P.source :=
    hQi.comp f20 (fun p hp => by rw [← hmatch]; exact dQ.map_target hp)
  have hPi : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ P.symm P.target :=
    aaV.comp hQ.contMDiffOn (fun z hz => by rw [hmatch]; exact Q.map_source hz)
  obtain ⟨T, _⟩ := ae2.lm4
    (.forward 0) (fun _ => 0) (fun _ => 1) contMDiff_const contMDiff_const
    (fun _ => by norm_num) P hPs hPt hP hPi
  exact ⟨T⟩
end PoincareMT.M25.abJ
end
section
open Set Metric
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
variable (ψ : aZ × ℝ → E3) (hψ : bIR ψ)
include hψ
theorem kya :
    ∃ e : Qa (aZ × ℝ) E3,
      (e : aZ × ℝ → E3) = ψ ∧
      e.source = univ ×ˢ Ioo (-1) 1 ∧
      e.target = ψ '' (univ ×ˢ Ioo (-1) 1) ∧
      Qd 𝓘(ℝ, E3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target := by
  have : Nonempty aZ := (NormedSpace.sphere_nonempty
    (E := E3) (x := 0) |>.mpr zero_le_one).coe_sort
  exact adqG (E := Qf ℝ (Fin 2))
    ψ (isOpen_univ.prod isOpen_Ioo)
    hψ.1 hψ.2.1 hψ.2.2 (by simp [Module.finrank_prod])
theorem adqM : IsOpen (ψ '' (univ ×ˢ Ioo (-1) 1)) := by
  obtain ⟨e, _, _, htarget, _⟩ := kya ψ hψ
  rw [← htarget]
  exact e.open_target
end PoincareMT.M25.abJ
end
section
open Set Metric Filter
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
noncomputable def dvQ (x : E3) : aZ :=
  if hx : x = 0 then
    Classical.choice ((NormedSpace.sphere_nonempty (E := E3) (x := 0)).mpr zero_le_one).coe_sort
  else ⟨NormedSpace.normalize x, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩
theorem nsT {x : E3} (hx : x ≠ 0) :
    (dvQ x : E3) = NormedSpace.normalize x := by
  simp only [dvQ, dif_neg hx]
theorem rVP (q : aZ) {r : ℝ} (hr : 0 < r) :
    dvQ (r • (q : E3)) = q := by
  apply Subtype.ext
  rw [nsT (smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere q)),
    NormedSpace.normalize_smul_of_pos hr,
    NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere q)]
theorem adp4 :
    Qd 𝓘(ℝ, E3) (𝓡 2) ∞ dvQ ({0}ᶜ : Set E3) := by
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  have hU : IsOpen ({0}ᶜ : Set E3) := isClosed_singleton.isOpen_compl
  have aC5 : Qm ℝ ∞ (NormedSpace.normalize : E3 → E3) ({0}ᶜ : Set E3) := by
    intro x hx
    have hx0 : x ≠ 0 := hx
    exact (((contDiffAt_norm ℝ hx0).inv (norm_ne_zero_iff.mpr hx0)).smul
      contDiffAt_id).contDiffWithinAt
  have hcoe : Qm ℝ ∞ (fun x => (dvQ x : E3)) ({0}ᶜ : Set E3) :=
    aC5.congr (fun x hx => nsT hx)
  exact adp5 hU dvQ hcoe.contMDiffOn
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Function Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M25.abJ
private instance i7g : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
noncomputable def cxB (q0 : aZ)
    (f : aZ → aZ) (x : E3) : E3 :=
  ‖x‖ • (f (aNj q0 x) : E3)
@[simp] theorem kyb (q0 q : aZ)
    (f : aZ → aZ) :
    cxB q0 f (q : E3) = (f q : E3) := by
  simp only [cxB, norm_eq_of_mem_sphere q,
    cDd, one_smul]
@[simp] theorem adnE (q0 : aZ)
    (f : aZ → aZ) (x : E3) :
    ‖cxB q0 f x‖ = ‖x‖ := by
  rw [cxB, norm_smul, Real.norm_of_nonneg (norm_nonneg x),
    norm_eq_of_mem_sphere, mul_one]
theorem adnF (q0 : aZ)
    (f : aZ → aZ) {a : ℝ} (ha : 0 < a) (x : E3) :
    cxB q0 f (a • x) = a • cxB q0 f x := by
  rw [cxB, gOi q0 ha,
    norm_smul, Real.norm_of_nonneg ha.le, mul_smul]
  rfl
theorem rUZ (q0 : aZ)
    (f : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ) (x : E3) :
    cxB q0 f.symm (cxB q0 f x) = x := by
  by_cases hx : x = 0
  · simp only [hx, cxB, norm_zero, zero_smul]
  change ‖cxB q0 f x‖ •
    (f.symm (aNj q0 (cxB q0 f x)) : E3) = x
  rw [adnE, cxB,
    gOi q0 (norm_pos_iff.mpr hx),
    cDd, f.symm_apply_apply,
    eeY q0 hx, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
theorem nsm (q0 : aZ)
    (f : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ) {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (cxB q0 f) x := by
  have hπ := (eeD (n := 2) (m := ∞) q0).contMDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({0} : Set E3)ᶜ from hx))
  have hF : ContDiffAt ℝ ∞
      (fun y : E3 => (f (aNj q0 y) : E3)) x :=
    (((contMDiff_coe_sphere (n := 2) (m := ∞)).comp f.contMDiff).contMDiffAt.comp x
      hπ).contDiffAt
  exact (contDiffAt_norm ℝ hx).smul hF
theorem adnG (q0 p : aZ)
    (f : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ) :
    ∃ L : E3 ≃L[ℝ] E3,
      (L : E3 →L[ℝ] E3) = fderiv ℝ (cxB q0 f) (p : E3) ∧
      L (p : E3) = (f p : E3) := by
  let R := cxB q0 f
  let S := cxB q0 f.symm
  have hRp : R (p : E3) = (f p : E3) := kyb q0 p f
  have hSp : S (f p : E3) = (p : E3) := by
    simp only [S, kyb, f.symm_apply_apply]
  have hR : DifferentiableAt ℝ R (p : E3) :=
    (nsm q0 f (ne_zero_of_mem_unit_sphere p)).differentiableAt
      (by simp)
  have hS : DifferentiableAt ℝ S (f p : E3) :=
    (nsm q0 f.symm
      (ne_zero_of_mem_unit_sphere (f p))).differentiableAt (by simp)
  have hSR : S ∘ R = id := funext (rUZ q0 f)
  have hRS : R ∘ S = id := funext (rUZ q0 f.symm)
  have hleft : (fderiv ℝ S (f p : E3)).comp (fderiv ℝ R (p : E3)) =
      ContinuousLinearMap.id ℝ E3 := by
    rw [← hRp, ← fderiv_comp (p : E3) (hRp.symm ▸ hS) hR, hSR, fderiv_id]
  have hright : (fderiv ℝ R (p : E3)).comp (fderiv ℝ S (f p : E3)) =
      ContinuousLinearMap.id ℝ E3 := by
    rw [← hSp, ← fderiv_comp (f p : E3) (hSp.symm ▸ hR) hS, hRS, fderiv_id]
  let L := ContinuousLinearEquiv.equivOfInverse'
    (fderiv ℝ R (p : E3)) (fderiv ℝ S (f p : E3)) hright hleft
  refine ⟨L, rfl, ?_⟩
  have heq : (fun t : ℝ => R (t • (p : E3))) =ᶠ[𝓝 1] (fun t => t • R (p : E3)) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Ioi 0 by norm_num)] with t ht
    exact adnF q0 f ht p
  have aj7 := ((hasDerivAt_id (1 : ℝ)).smul_const (R (p : E3))).congr_of_eventuallyEq heq
  have hcone := hR.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ)
    ((hasDerivAt_id (1 : ℝ)).smul_const (p : E3)) (by simp)
  change fderiv ℝ R (p : E3) (p : E3) = (f p : E3)
  simpa only [one_smul, hRp] using hcone.unique aj7
end PoincareMT.M25.abJ
end
section
open scoped ContDiff
open InnerProductSpace Module
namespace PoincareMT.M25.abJ
private theorem adnB (v : Basis (Fin 3) ℝ E3) (i : Fin 3) :
    0 < inner ℝ (gramSchmidtOrthonormalBasis
      (by simp : Module.finrank ℝ E3 = Fintype.card (Fin 3)) v i) (v i) := by
  have hw : 0 < ‖gramSchmidt ℝ v i‖ := norm_pos_iff.mpr
    (gramSchmidt_ne_zero i v.linearIndependent)
  have hn : gramSchmidtNormed ℝ v i ≠ 0 := by
    intro h
    have := gramSchmidtNormed_unit_length i v.linearIndependent
    rw [h, norm_zero] at this
    norm_num at this
  have hdiag : inner ℝ (gramSchmidt ℝ v i) (v i) = ‖gramSchmidt ℝ v i‖ ^ 2 := by
    calc
      inner ℝ (gramSchmidt ℝ v i) (v i) =
          inner ℝ (gramSchmidt ℝ v i) (gramSchmidt ℝ v i +
            ∑ j ∈ Finset.Iio i,
              (inner ℝ (gramSchmidt ℝ v j) (v i) / ‖gramSchmidt ℝ v j‖ ^ 2) •
                gramSchmidt ℝ v j) :=
        congrArg (inner ℝ (gramSchmidt ℝ v i)) (gramSchmidt_def'' ℝ v i)
      _ = ‖gramSchmidt ℝ v i‖ ^ 2 := by
        rw [inner_add_right, inner_sum]
        have hs : (∑ j ∈ Finset.Iio i,
            inner ℝ (gramSchmidt ℝ v i)
              ((inner ℝ (gramSchmidt ℝ v j) (v i) / ‖gramSchmidt ℝ v j‖ ^ 2) •
                gramSchmidt ℝ v j)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [inner_smul_right, gramSchmidt_orthogonal ℝ v
            (ne_of_gt (Finset.mem_Iio.mp hj)), mul_zero]
        rw [hs, add_zero, real_inner_self_eq_norm_sq]
  rw [gramSchmidtOrthonormalBasis_apply (by simp) hn, gramSchmidtNormed,
    real_inner_smul_left, hdiag]
  exact mul_pos (inv_pos.mpr hw) (sq_pos_of_pos hw)
theorem adnC (L : E3 ≃L[ℝ] E3) :
    ∃ A : E3 ≃ₗᵢ[ℝ] E3, ∃ H : ℝ → E3 ≃L[ℝ] E3,
      ContDiff ℝ ∞ (fun p : ℝ × E3 => H p.1 p.2) ∧
      (∀ t x, H t x = (1 - Real.smoothTransition t) • L x +
        Real.smoothTransition t • A x) ∧
      (∀ t, t ≤ 0 → ∀ x, H t x = L x) ∧
      (∀ t, 1 ≤ t → ∀ x, H t x = A x) := by
  classical
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let v : Basis (Fin 3) ℝ E3 := b.toBasis.map L.toLinearEquiv
  let c := gramSchmidtOrthonormalBasis (by simp : Module.finrank ℝ E3 =
    Fintype.card (Fin 3)) v
  let A : E3 ≃ₗᵢ[ℝ] E3 := b.equiv c (Equiv.refl (Fin 3))
  let T (t : ℝ) : E3 →L[ℝ] E3 :=
    (1 - Real.smoothTransition t) • (L : E3 →L[ℝ] E3) +
      Real.smoothTransition t • A.toContinuousLinearEquiv.toContinuousLinearMap
  let M (t : ℝ) := LinearMap.toMatrix b.toBasis c.toBasis (T t).toLinearMap
  have hentry (t : ℝ) (i j : Fin 3) : M t i j =
      (1 - Real.smoothTransition t) * c.repr (v j) i +
        Real.smoothTransition t * (if i = j then 1 else 0) := by
    simp [M, LinearMap.toMatrix_apply, T, v, A]
  have hdiag (i : Fin 3) : 0 < c.repr (v i) i := by
    rw [OrthonormalBasis.repr_apply_apply]
    exact adnB v i
  have hdet (t : ℝ) : IsUnit (M t).det := by
    have htri : (M t).IsUpperTriangular := by
      intro i j hij
      change j < i at hij
      have hcij : c.repr (v j) i = 0 := gramSchmidtOrthonormalBasis_inv_triangular'
        (by simp : Module.finrank ℝ E3 = Fintype.card (Fin 3)) v (show j < i from hij)
      rw [hentry, hcij,
        if_neg (ne_of_gt hij), mul_zero, mul_zero, add_zero]
    have hd (i : Fin 3) : 0 < M t i i := by
      rw [hentry, if_pos rfl, mul_one]
      by_cases h : Real.smoothTransition t = 1
      · rw [h]
        norm_num
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (sub_pos.mpr (lt_of_le_of_ne (Real.smoothTransition.le_one t) h))
            (hdiag i)) (Real.smoothTransition.nonneg t)
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_of_isUpperTriangular htri]
    exact ne_of_gt (Finset.prod_pos fun i _ => hd i)
  let H (t : ℝ) : E3 ≃L[ℝ] E3 :=
    (LinearEquiv.ofIsUnitDet (hdet t)).toContinuousLinearEquiv
  have oA (t : ℝ) (x : E3) : H t x =
      (1 - Real.smoothTransition t) • L x + Real.smoothTransition t • A x := rfl
  refine ⟨A, H, ?_, oA, ?_, ?_⟩
  · have heq : (fun p : ℝ × E3 => H p.1 p.2) =
        (fun p : ℝ × E3 => (1 - Real.smoothTransition p.1) • L p.2 +
          Real.smoothTransition p.1 • A p.2) := funext fun p => oA p.1 p.2
    rw [heq]
    exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
      (L.contDiff.comp contDiff_snd)).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
          (A.toContinuousLinearEquiv.contDiff.comp contDiff_snd))
  · intro t ht x
    rw [oA, Real.smoothTransition.zero_of_nonpos ht]
    simp
  · intro t ht x
    rw [oA, Real.smoothTransition.one_of_one_le ht]
    simp
end PoincareMT.M25.abJ
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
open Poincare.Geometry.Euclidean
namespace Poincare.Manifold.kG.adw
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
variable {v : E3} {g : S2 → E3} {B : Set Real}
structure blD (D : adw v g B)
    (C : Set S2) (h : S2 → Real) (a b : Real) where
  reflected : aUX D.reflected C (fun p => -h p) (-b) (-a)
namespace blD
variable {D : adw v g B} {C : Set S2} {h : S2 → Real} {a b : Real}
private def muO : Ql 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞ where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  contMDiff_toFun := contMDiff_id.neg
  contMDiff_invFun := contMDiff_id.neg
private def mxg (A : blD D C h a b) :
    PartialDiffeomorph Iprod (𝓡 2) (S1 × Real) S2 ∞ :=
  ((Diffeomorph.refl (𝓡 1) S1 (n := ∞)).prodCongr muO).toPartialDiffeomorph.trans
    { A.reflected.chart with
      contMDiffOn_toFun := A.reflected.smooth
      contMDiffOn_invFun := A.reflected.bru }
def chart (A : blD D C h a b) : Qa (S1 × Real) S2 :=
  A.mxg.toOpenPartialHomeomorph
def region (A : blD D C h a b) : Set S2 := A.reflected.region
theorem f2F (A : blD D C h a b) (q : S1) (t : Real) :
    A.chart (q, t) = A.reflected.chart (q, -t) := rfl
theorem source (A : blD D C h a b) :
    A.chart.source = univ ×ˢ Ioo (a - A.reflected.delta) (b + A.reflected.delta) := by
  ext z
  change (z ∈ univ ∧ (z.1, -z.2) ∈ A.reflected.chart.source) ↔ _
  rw [A.reflected.source]
  simp only [mem_univ, mem_prod, mem_Ioo, true_and]
  constructor <;> intro hz <;> constructor <;> linarith [hz.1, hz.2]
theorem smooth (A : blD D C h a b) :
    Qd Iprod (𝓡 2) ∞ A.chart A.chart.source := A.mxg.contMDiffOn
theorem bru (A : blD D C h a b) :
    Qd (𝓡 2) Iprod ∞ A.chart.symm A.chart.target := A.mxg.symm.contMDiffOn
theorem height (A : blD D C h a b) (q : S1) (t : Real)
    (ht : t ∈ Ioo (a - A.reflected.delta) (b + A.reflected.delta)) :
    h (A.chart (q, t)) = t := by
  have hh := A.reflected.height q (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  change -h (A.chart (q, t)) = -t at hh
  linarith
theorem qwT (A : blD D C h a b) (l u : Real) :
    A.chart '' (univ ×ˢ Icc l u) = A.reflected.chart '' (univ ×ˢ Icc (-u) (-l)) := by
  ext p
  constructor
  · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
    exact ⟨(q, -t), ⟨mem_univ _, neg_le_neg ht.2, neg_le_neg ht.1⟩, rfl⟩
  · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
    refine ⟨(q, -t), ⟨mem_univ _, by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    simp only [f2F, neg_neg]
theorem cnr (A : blD D C h a b) :
    A.region = A.chart '' (univ ×ˢ Icc a D.center) := by
  rw [A.qwT]
  rfl
theorem retained (A : blD D C h a b) : A.region ⊆ C := A.reflected.retained
theorem boundary (A : blD D C h a b) :
    range (fun q : S1 => A.chart (q, D.center)) = D.chart '' sphere (0 : E2) 1 :=
  A.reflected.boundary
theorem by4 (A : blD D C h a b) (q : S1) (t : Real)
    (ht : t ∈ Icc a D.center) : inner Real v (g (A.chart (q, t))) = t := by
  have hh := A.reflected.by4 q (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  change inner Real v (arS D.avY (g (A.chart (q, t)))) = -t at hh
  rw [aWU] at hh
  linarith
theorem iO (A : blD D C h a b) : 0 < D.scale := by
  have hs := A.reflected.b7p
  change -D.scale < 0 at hs
  linarith
end blD
theorem zWG
    (hv : ‖v‖ = 1) (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    {C : Set S2} (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (hC : IsPreconnected C) (hclosed : IsClosed C)
    {h : S2 → Real} (hh : Qg (𝓡 2) 𝓘(Real, Real) ∞ h)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q)))
    {a b : Real} (hab : a < b)
    (j4 : ∀ p ∈ C, h p < b) (clG : ∃ p ∈ C, h p < a)
    (l7 : ∀ p, h p ∈ Icc a b → mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    (j8 : ∀ D ∈ L, D.center ≠ a) :
    ∃ ends : ∀ D ∈ L, a < D.center → blD D C h a b,
      (∀ D hD haD E hE haE, D ≠ E →
        Disjoint (ends D hD haD).region (ends E hE haE).region) ∧
      (⋃ D, ⋃ hD : D ∈ L, ⋃ haD : a < D.center, (ends D hD haD).region) =
        C ∩ h ⁻¹' Ici a := by
  classical
  let gr : S2 → E3 := fun p => arS hv (g p)
  let LR : List (adw v gr ∅) := L.map (fun D => D.reflected)
  have mxe : LR.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)) := by
    rw [show LR = L.map (fun D => D.reflected) from rfl, List.pairwise_map]
    exact hpair
  have mxf : C = (⋃ D ∈ LR, D.chart '' ball 0 1)ᶜ := by
    rw [lP]
    congr 1
    ext p
    simp only [mem_iUnion, LR, List.mem_map]
    constructor
    · rintro ⟨D, hD, hpD⟩
      exact ⟨D.reflected, ⟨D, hD, rfl⟩, hpD⟩
    · rintro ⟨_, ⟨D, hD, rfl⟩, hpD⟩
      exact ⟨D, hD, hpD⟩
  have zWH : ∀ p ∈ C, (fun q => -h q) =ᶠ[𝓝 p] (fun q => inner Real v (gr q)) := by
    intro p hp
    filter_upwards [acP p hp] with q hq
    simp only [gr, aWU, hq]
  have zWI : ∀ p, -h p ∈ Icc (-b) (-a) →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => -h q) p ≠ 0 := by
    intro p hp hc
    apply l7 p ⟨by linarith [hp.2], by linarith [hp.1]⟩
    change mfderiv (𝓡 2) 𝓘(Real, Real) (-h) p = 0 at hc
    simpa only [mfderiv_neg, neg_eq_zero] using hc
  have gO5 : ∀ D ∈ LR, D.center ≠ -a := by
    intro D hD
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
    intro heq
    exact j8 E hE (neg_injective heq)
  obtain ⟨zWJ, hdisjoint, hcover⟩ := qAm LR mxe mxf
    hC hclosed hh.neg zWH (neg_lt_neg hab) (fun p hp => neg_lt_neg (j4 p hp))
    (by obtain ⟨p, hp, hph⟩ := clG; exact ⟨p, hp, neg_lt_neg hph⟩)
    zWI gO5
  let ends : ∀ D ∈ L, a < D.center → blD D C h a b :=
    fun D hD haD => ⟨zWJ D.reflected (List.mem_map.mpr ⟨D, hD, rfl⟩) (neg_lt_neg haD)⟩
  refine ⟨ends, ?_, ?_⟩
  · intro D hD haD E hE haE hne
    apply hdisjoint
    intro heq
    have lC : D.chart = E.chart := congrArg (fun J => J.chart) heq
    obtain ⟨p, hp⟩ := D.cvZ.nonempty
    have hpD := image_mono sphere_subset_closedBall hp
    exact Set.disjoint_left.mp (hpair.forall hD hE hne) hpD (lC ▸ hpD)
  · ext p
    constructor
    · simp only [mem_iUnion]
      rintro ⟨D, hD, haD, hp⟩
      have hpR : p ∈ C ∩ (fun q => -h q) ⁻¹' Iic (-a) := hcover.subset
        (mem_iUnion_of_mem D.reflected (mem_iUnion_of_mem (List.mem_map.mpr ⟨D, hD, rfl⟩)
          (mem_iUnion_of_mem (neg_lt_neg haD) hp)))
      exact ⟨hpR.1, show a ≤ h p from neg_le_neg_iff.mp (show -h p ≤ -a from hpR.2)⟩
    · rintro ⟨hpC, hpa⟩
      have hpR := hcover.superset (show p ∈ C ∩ (fun q => -h q) ⁻¹' Iic (-a) from
        ⟨hpC, show -h p ≤ -a from neg_le_neg (show a ≤ h p from hpa)⟩)
      simp only [mem_iUnion] at hpR ⊢
      obtain ⟨D, hD, hDa, hpD⟩ := hpR
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
      have haE : a < E.center := neg_lt_neg_iff.mp hDa
      exact ⟨E, hE, haE, hpD⟩
end Poincare.Manifold.kG.adw
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
namespace adw
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem zWh
    (D E : adw v g B)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (hDE : D.center < E.center) (dTe : D.scale < 0) (efm : 0 < E.scale)
    (F : Qa (S1 × Real) S2) {δ : Real} (hδ : 0 < δ)
    (hFs : F.source = univ ×ˢ Ioo (D.center - δ) (E.center + δ))
    (hF : Qd Iprod (𝓡 2) ∞ F F.source)
    (hFi : Qd (𝓡 2) Iprod ∞ F.symm F.target)
    (ju : ∀ q t, t ∈ Ioo (D.center - δ) (E.center + δ) →
      inner Real v (g (F (q, t))) = t)
    (mw7 : D.chart '' sphere (0 : E2) 1 ⊆ F.target)
    (iBq : E.chart '' sphere (0 : E2) 1 ⊆ F.target)
    (hrange : range g = (D.parametrization '' closedBall 0 1) ∪
      (g '' (F '' (univ ×ˢ Icc D.center E.center))) ∪
        (E.parametrization '' closedBall 0 1)) :
    ∃ G : Ql (𝓡 3) (𝓡 3) E3 E3 ∞,
      G '' sphere (0 : E3) 1 = range g := by
  obtain ⟨α, β, hα, hα1, hβ, hβ1, qAa, qAb, jiu, iII, zWi⟩ :=
    zWj D E hg hDE dTe efm F hδ hFs hF hFi ju
      mw7 iBq hrange
  let a := D.center + D.scale * α
  let b := E.center + E.scale * β
  have ha : a < D.center := by dsimp [a]; nlinarith
  have hb : E.center < b := by dsimp [b]; nlinarith
  have hab : a < b := ha.trans (hDE.trans hb)
  let ε := min (a - (D.center - δ)) ((E.center + δ) - b) / 2
  have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr qAa.1) (sub_pos.mpr qAb.2))
  have hεa : ε < a - (D.center - δ) := by
    dsimp [ε]
    have hh := sub_pos.mpr qAa.1
    change 0 < a - (D.center - δ) at hh
    linarith [min_le_left (a - (D.center - δ)) ((E.center + δ) - b)]
  have hεb : ε < (E.center + δ) - b := by
    dsimp [ε]
    have hh := sub_pos.mpr qAb.2
    change 0 < (E.center + δ) - b at hh
    linarith [min_le_right (a - (D.center - δ)) ((E.center + δ) - b)]
  let S : Set (S1 × Real) := univ ×ˢ Ioo (a - ε) (b + ε)
  have hSs : S ⊆ F.source := by
    rintro ⟨q, t⟩ hqt
    rw [hFs]
    exact ⟨mem_univ _, ⟨by linarith [hqt.2.1], by linarith [hqt.2.2]⟩⟩
  let T := F.restrOpen S (isOpen_univ.prod isOpen_Ioo)
  have hTs : T.source = S := inter_eq_right.mpr hSs
  have hT : Qd Iprod (𝓡 2) ∞ T T.source := hF.mono inter_subset_left
  have hTi : Qd (𝓡 2) Iprod ∞ T.symm T.target := hFi.mono inter_subset_left
  have cvP (q : S1) (t : Real) (ht : t ∈ Ioo (a - ε) (b + ε)) :
      inner Real v (g (T (q, t))) = t :=
    ju q t (hFs ▸ hSs (show (q, t) ∈ S from ⟨mem_univ q, ht⟩)).2
  let w := min (D.center - a) (b - E.center) / 4
  have hw : 0 < w := div_pos (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)) (by norm_num)
  have hwa : a + w < D.center := by
    dsimp [w]
    linarith [min_le_left (D.center - a) (b - E.center)]
  have hwb : E.center < b - w := by
    dsimp [w]
    linarith [min_le_right (D.center - a) (b - E.center)]
  have mw8 (t : Real) (ht : t ∈ Icc a (a + w)) :
      range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto (g (T (q, t)))) =
        D.aBK '' sphere (0 : Hemisphere.Plane v) 1 := by
    let θ := (t - D.center) / D.scale
    have hθ : θ ∈ Icc (0 : Real) α := by
      refine ⟨div_nonneg_of_nonpos (by linarith [ht.2]) dTe.le, ?_⟩
      apply (div_le_iff_of_neg dTe).mpr
      have hh := ht.1
      change D.center + D.scale * α ≤ t at hh
      linarith
    have heq : D.center + D.scale * θ = t := by
      dsimp [θ]
      field_simp [D.aIq]
      ring
    simpa only [T, OpenPartialHomeomorph.coe_restrOpen, heq] using iII θ hθ
  have mw9 (t : Real) (ht : t ∈ Icc (b - w) b) :
      range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto (g (T (q, t)))) =
        E.aBK '' sphere (0 : Hemisphere.Plane v) 1 := by
    let θ := (t - E.center) / E.scale
    have hθ : θ ∈ Icc (0 : Real) β := by
      refine ⟨div_nonneg (by linarith [ht.1]) efm.le, ?_⟩
      apply (div_le_iff₀ efm).mpr
      have hh := ht.2
      change t ≤ E.center + E.scale * β at hh
      linarith
    have heq : E.center + E.scale * θ = t := by
      dsimp [θ]
      field_simp [E.aIq]
      ring
    simpa only [T, OpenPartialHomeomorph.coe_restrOpen, heq] using zWi θ hθ
  have eAF : a ∈ Icc a (a + w) := ⟨le_rfl, by linarith⟩
  have gFe : b ∈ Icc (b - w) b := ⟨by linarith, le_rfl⟩
  obtain ⟨G, hG⟩ := zRp hg D.avY hε hw
    (hwa.trans (hDE.trans hwb)) T hTs hT hTi cvP
    (fun t ht => (mw8 t ht).trans (mw8 a eAF).symm)
    (fun t ht => (mw9 t ht).trans (mw9 b gFe).symm)
    D.aBK E.aBK (mw8 a eAF).symm (mw9 b gFe).symm
    (-D.scale) E.scale (neg_pos.mpr dTe) efm
  let N := g '' (T '' (univ ×ˢ Icc a b))
  have hN (y : E3) (hy : y ∈ N) : inner Real v y ∈ Icc a b := by
    obtain ⟨p, ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩, rfl⟩ := hy
    rw [cvP q t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    exact ht
  obtain ⟨P, _, hP⟩ := zWk D E hDE dTe efm
    hα hα1 hβ hβ1 N hN
  have hG' : G '' sphere (0 : E3) 1 = D.dsx a ∪ N ∪ E.dsx b := by
    simpa only [dsx, neg_neg] using hG
  have eP9 : P '' range g = D.dsx a ∪ N ∪ E.dsx b := by
    rw [jiu]
    exact hP
  refine ⟨G.trans P.symm, ?_⟩
  apply P.injective.image_injective
  change P '' ((P.symm ∘ G) '' sphere (0 : E3) 1) = P '' range g
  rw [image_comp, image_image]
  simp only [P.apply_symm_apply, image_id']
  exact hG'.trans eP9.symm
end adw
namespace amr
theorem zWl
    {v : E3} {f g : S2 → E3} (P : amr v f g)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (adJ : P.a4M) {B : Set Real}
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    (lP : P.core = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (l7 : ∀ p ∈ P.core,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p ≠ 0) :
    ∃ G : Ql (𝓡 3) (𝓡 3) E3 E3 ∞,
      G '' sphere (0 : E3) 1 = range g := by
  obtain ⟨D, hD, E, hE, hDE, δ, hδ, F, hFs, hF, hFi, ju, efl⟩ :=
    P.mwZ hg adJ L hpair lP l7
  have rP := adw.zWf L hpair lP F hδ
    hFs hF hFi (h := fun p => inner Real v (g p)) ju (fun _ _ => rfl)
    efl D E hD hE rfl rfl
  obtain ⟨dTe, efm⟩ := adw.zWe
    L hpair hg.contMDiff.continuous lP F hDE hδ hFs ju efl D E hD hE rfl rfl
  have htarget : P.core ⊆ F.target := by
    rw [efl]
    rintro p ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
    apply F.map_source
    rw [hFs]
    exact ⟨mem_univ _, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have fq (A : adw v g B) (hA : A ∈ L) :
      A.chart '' sphere (0 : E2) 1 ⊆ F.target := by
    intro p hp
    exact htarget ((adw.dr8 L hpair lP A hA).superset hp).1
  have hbase := adw.zVM L lP
  have hrange : range g = (D.parametrization '' closedBall 0 1) ∪
      (g '' (F '' (univ ×ˢ Icc D.center E.center))) ∪
        (E.parametrization '' closedBall 0 1) := by
    rw [efl] at hbase
    rw [hbase]
    ext y
    constructor
    · rintro (hy | hy)
      · exact Or.inl (Or.inr hy)
      · obtain ⟨A, hA, hyA⟩ := mem_iUnion₂.mp hy
        rcases rP A hA with rfl | rfl
        · exact Or.inl (Or.inl hyA)
        · exact Or.inr hyA
    · rintro ((hyD | hy) | hyE)
      · exact Or.inr (mem_iUnion_of_mem D (mem_iUnion_of_mem hD hyD))
      · exact Or.inl hy
      · exact Or.inr (mem_iUnion_of_mem E (mem_iUnion_of_mem hE hyE))
  exact adw.zWh D E hg hDE
    dTe efm F hδ hFs hF hFi ju (fq D hD) (fq E hE) hrange
theorem zVF
    {v : E3} {f g : S2 → E3} (P : amr v f g)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (adJ : P.a4M)
    (l7 : ∀ p ∈ P.core,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p ≠ 0) :
    ∃ G : Ql (𝓡 3) (𝓡 3) E3 E3 ∞,
      G '' sphere (0 : E3) 1 = range g := by
  have cLc : P.aIS ∅ := by
    clear hg adJ l7
    induction P <;> simp_all [aIS]
  obtain ⟨L, hpair, lP⟩ := P.iJz adJ cLc
  exact P.zWl
    hg adJ L hpair lP l7
end amr
end Poincare.Manifold.kG
end
end
section
open Set Metric Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
open Classical in
set_option maxHeartbeats 800000 in
theorem rfI
    {aJl X ι : Type*}
    [Qb aJl] [Qe ℝ aJl] [FiniteDimensional ℝ aJl]
    [Qt aJl]
    [Qc X] [T2Space X]
    {e : ι → Qa X V3}
    {L U N W F anW R C : Set X} {j : V2 → X}
    (P : uY e L j)
    (j8 : U ∩ frontier L = F) (hUY : U ⊆ R \ C)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (ahi : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      IsOpen ((Subtype.val : frontier L → X) ⁻¹'
        (P.map '' (Q ×ˢ Ioo (-ε) ε))))
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C)
    (hBC : frontier R ⊆ C)
    (hN : j3 e N) (hNc : Qh N) (bRb : Qh anW)
    (cW : frontier N = frontier R ∪ anW)
    (hnew : anW = (F \ P.acw) ∪ P.agy)
    (x : X) (hne : (anW ∩ connectedComponentIn N x).Nonempty)
    (hW : j3 e W) (hWc : Qh W) (aor : F ∪ P.wR ⊆ W)
    (rim : C(Q, F)) (lW : ∀ u : Q, (rim u : X) = j u)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1)
    (aEh : SimplicialComplex ℝ aJl) (duX : aEh.faces.Finite)
    (duY : ∀ s ∈ aEh.faces, s.card ≤ 3)
    {cjj : ℕ}
    (beH : Fin cjj ↪ aEh.lJ.pZ.ConnectedComponent)
    (gold : aJl → X)
    (bMI : e5 e gold aEh.space) (duZ : InjOn gold aEh.space)
    (Old : Fin cjj → Set X)
    (dZR : ∀ i, Old i = gold '' (aEh.abX (beH i)).space)
    (e34 : ∀ i, Qh (Old i)) (fw6 : ∀ i, IsConnected (Old i))
    (dhE : (⋃ i, Old i) = F)
    (fw7 : ∀ i, ∀ y ∈ Old i, connectedComponentIn F y = Old i)
    (fw8 : Pairwise fun i k => Disjoint (Old i) (Old k))
    (beG : Fin cjj → ℕ)
    (fw9 : ∀ i, Nat.card (aEh.abX (beH i)).vertices +
      Nat.card (Triangle
        (aEh.abX (beH i)).lJ.toPreAbstractSimplicialComplex) +
      2 * beG i = Nat.card (Edge
        (aEh.abX (beH i)).lJ.toPreAbstractSimplicialComplex) + 2) :
    anW ⊆ R \ C ∧
    (∀ (y : R) (p : Path y y),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' anW) →
      ∃ H : p.Homotopy (Path.refl y),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) ∧
    ∃ (s : Finset N) (phi : X → (s → ℝ × V3))
      (K A : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → N)
      (n : ℕ) (fxa : Fin n ↪ A.lJ.pZ.ConnectedComponent)
      (S : Fin n → Set X) (aAI : Fin n → ℕ)
      (kept : List (Fin n)) (select : Fin kept.length ↪ Fin n)
      (pick : Fin kept.length ↪ A.lJ.pZ.ConnectedComponent),
      Qp phi ∧ InjOn phi N ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      (∀ z ∈ K.space, phi (g z) = z) ∧
      kept.Sublist (List.finRange n) ∧ kept.Nodup ∧ 0 < kept.length ∧
      (∀ i, select i = kept.get i) ∧
      (∀ i, i ∈ kept ↔ S i ⊆ connectedComponentIn N x) ∧
      (∀ i, pick i = fxa (select i)) ∧
      K.faces.Finite ∧ A ≤ K ∧ A.faces.Finite ∧
      e5 e (fun z => (g z : X)) K.space ∧
      InjOn (fun z => (g z : X)) K.space ∧
      (∀ t ∈ A.faces, ∃ u ∈ A.faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ A.faces, t.card = 2 →
        {u : Finset (s → ℝ × V3) | u ∈ A.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      (∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space) ∧
      (∀ i, S i = (fun z => (g z : X)) '' (A.abX (fxa i)).space) ∧
      (⋃ i, S i) = anW ∧
      (∀ i, S (select i) = (fun z => (g z : X)) '' (A.abX (pick i)).space) ∧
      (⋃ i, S (select i)) = anW ∩ connectedComponentIn N x ∧
      (Pairwise fun i k => Disjoint (S (select i)) (S (select k))) ∧
      (∀ i, Qh (S (select i)) ∧ IsConnected (S (select i)) ∧
        S (select i) ⊆ anW ∩ connectedComponentIn N x ∧
        (∀ y ∈ S (select i),
          connectedComponentIn (anW ∩ connectedComponentIn N x) y = S (select i)) ∧
        ∃ HC : (A.abX (pick i)).space ≃ₜ S (select i),
          ∀ z, (HC z : X) = (g z : X)) ∧
      (∀ i, Nat.card (A.abX (pick i)).vertices +
        Nat.card (Triangle
          (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) +
        2 * aAI (select i) = Nat.card (Edge
          (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) + 2) ∧
      (∀ i, aAI (select i) = 0 → Nonempty (oG e (S (select i)))) ∧
      (List.finRange kept.length).map (aAI ∘ select) = kept.map aAI ∧
      ((List.finRange kept.length).map (aAI ∘ select)).Sublist
        ((List.finRange n).map aAI) ∧
      Wall.bwV ((List.finRange n).map aAI) <
        Wall.bwV ((List.finRange cjj).map beG) ∧
      Wall.bwV ((List.finRange kept.length).map (aAI ∘ select)) <
        Wall.bwV ((List.finRange cjj).map beG) := by
  have hF : Qh F := dhE ▸ isCompact_iUnion e34
  obtain ⟨iXB, kmG, s, phi, K, A, g, n, fxa, S, aAI,
    jw, bfy, aDI, yQ, hK, hAK, hA, hg, hgi,
    hpure, k9, abz, _, hS, hcover, hdisjoint, aqt, hcount, aaW, _⟩ :=
    P.abzy hF j8 hUY cQ
      (ahi (3 / 4) (by norm_num) (by norm_num)) hloops hBC
      hN hNc bRb cW hnew (hne.mono inter_subset_left)
  refine ⟨iXB, kmG, s, phi, K, A, g, n, fxa, S, aAI, ?_⟩
  have hFN : anW ⊆ N := by
    intro y hy
    exact hNc.isClosed.closure_eq ▸ frontier_subset_closure (cW.symm ▸ Or.inr hy)
  have hAS : A.space ⊆ K.space := SimplicialComplex.zV hAK
  have hdim : ∀ t ∈ A.faces, t.card ≤ 3 := by
    intro t ht
    obtain ⟨u, _, htu, hu⟩ := hpure t ht
    exact (Finset.card_le_card htu).trans_eq hu
  have aRe : Wall.bwV ((List.finRange n).map aAI) <
      Wall.bwV ((List.finRange cjj).map beG) :=
    P.abzz (aJl := aJl) (c5K := s → ℝ × V3)
    (N := W) (n := cjj) (m := n) j8 cQ
    (ahi (1 / 2) (by norm_num) (by norm_num)) hnew hW hWc aor
    rim lW anv aEh A duX hA duY hdim beH fxa gold
    (fun z => (g z : X)) bMI duZ (hg.restrict_finite A hA hAS) (hgi.mono hAS)
    Old S dZR hS e34 fw6 dhE fw7 fw8
    (fun i => (aqt i).1) (fun i => (aqt i).2.1) hcover
    (fun i => (aqt i).2.2.2.1) hdisjoint
    phi aDI (bfy.mono hFN) (fun z hz => yQ z (hAS hz))
    beG aAI fw9 hcount aaW
  obtain ⟨kept, select, pick, hsub, hnd, hpos, ao3, hmem, bmn,
    _, _, _, _, _, _, _, _, himage, hunion, hdisj, hcomp, fwK, iXC,
    hlist, abzA, hle⟩ :=
    abzB K A (fun z => (g z : X)) x hFN
      fxa S aAI hK hAK hA hg hgi hpure k9 abz
      hS hcover hdisjoint aqt hcount aaW hne
  exact ⟨kept, select, pick,
    jw, bfy, aDI, yQ, hsub, hnd, hpos, ao3, hmem, bmn,
    hK, hAK, hA, hg, hgi, hpure, k9, abz, hS, hcover,
    himage, hunion, hdisj, hcomp, fwK, iXC, hlist, abzA,
    aRe, lt_of_le_of_lt hle aRe⟩
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem kkf (x : P2) :
    x ∈ alP 0 ↔ x.1 = 0 ∧ x.2 ∈ Icc (-1 : ℝ) 1 := by
  constructor
  · rintro (hx | hx)
    all_goals
      obtain ⟨a, b, ha, hb, hab, hval⟩ := hx
      have hfst := congrArg Prod.fst hval
      have hsnd := congrArg Prod.snd hval
      norm_num [aoj] at hfst hsnd
      exact ⟨hfst.symm, by constructor <;> linarith⟩
  · rintro ⟨hx, hy⟩
    have hd : x ∈ oN := by
      rw [bQK, hx]
      simpa using abs_le.mpr hy
    exact (bBn x hd 0).mpr hx
theorem q7K :
    c8 ℝ (alP 0) {(0, -1), (0, 1)} := by
  let f : ℝ →L[ℝ] P2 := (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  have hf : Function.Injective f := fun x y h ↦ congrArg Prod.snd h
  have himage : f '' Icc (-1 : ℝ) 1 = alP 0 := by
    ext x
    rw [kkf]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨rfl, ht⟩
    · rintro ⟨hx, hy⟩
      exact ⟨x.2, hy, Prod.ext hx.symm rfl⟩
  have h := (aa2 (show (-1 : ℝ) < 1 by norm_num)).affine_image
    f.toContinuousAffineMap hf.injOn
  change c8 ℝ (f '' Icc (-1 : ℝ) 1) (f '' ({-1, 1} : Set ℝ)) at h
  rw [himage, image_pair] at h
  exact h
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qt E]
  {A L : SimplicialComplex ℝ E} [Fintype A.faces]
  {n : ℕ} {p : Fin (n + 3) → E}
theorem cEJ.abga
    (D : cEJ A L p)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hp : ∀ j, p j ∈ A.vertices)
    (abz : ∀ j, IsConnected (A.link (p j)).space)
    (j : Fin (n + 3)) (x : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1)) :
    (D.map j x : E) ∈ (A.aaB.link (p j)).space ↔
      x.val.1.2 = -1 ∨ x.val.1.2 = 1 ∨ x.val.2 = 0 ∨ x.val.2 = 1 := by
  have hsource := q7K.prod
    (aa2 (show (0 : ℝ) < 1 from zero_lt_one))
  have htarget := A.iQv hpure k9 (hp j) (abz j)
  have heq := _root_.dO.iUp hsource htarget
    (D.map j) (D.dIX j) x
  have hx := (kkf x.val.1).mp x.property.1
  simpa only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff,
    Prod.ext_iff, hx.1, true_and, x.property.1, x.property.2, and_true, or_assoc] using heq
theorem cEJ.abf9
    (D : cEJ A L p)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hpi : Function.Injective p)
    (u6 : ∀ j, ({p j, p (finRotate (n + 3) j)} : Finset E) ∈ A.faces)
    (j : Fin (n + 3)) :
    ∃ t : Bool → Finset E,
      (∀ b, t b ∈ A.faces ∧ (t b).card = 3 ∧
        ({p j, p (finRotate (n + 3) j)} : Finset E) ⊆ t b) ∧
      t false ≠ t true ∧
      (∀ u ∈ A.faces, u.card = 3 →
        ({p j, p (finRotate (n + 3) j)} : Finset E) ⊆ u → u = t false ∨ u = t true) ∧
      ∀ x : alP 0,
        (D.joint j x : E) ∈ ({(t false).centroid ℝ id, (t true).centroid ℝ id} : Set E) ↔
          x.val.2 = -1 ∨ x.val.2 = 1 := by
  have hbound (s : Finset E) (hs : s ∈ A.faces) : s.card ≤ 3 := by
    obtain ⟨t, _, ht, hst⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq ht
  have hnext : j ≠ finRotate (n + 3) j := by
    intro heq
    have hh : (0 : Fin (n + 3)) = 1 := add_left_cancel
      (show j + 0 = j + 1 by simpa only [finRotate_apply, add_zero] using heq)
    have := congrArg Fin.val hh
    norm_num at this
  obtain ⟨t, ht, hne, hex, hpair, _⟩ := mSU A hbound k9
    (u6 j) (Finset.card_pair (hpi.ne hnext))
  refine ⟨t, ht, hne, hex, ?_⟩
  intro x
  have hx := (kkf x.val).mp x.property
  simpa only [mem_insert_iff, mem_singleton_iff, Prod.ext_iff, hx.1, true_and] using
    (_root_.dO.iUp q7K hpair
      (D.joint j) (D.dIY j) x)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU.a9E
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {U M ι : Type*} [Qb U] [Qe ℝ U]
  [Qc M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
theorem abfe
    (D : a9E step K j R Rim)
    (hK : K.faces.Finite) (hKs : K.space = afx.source)
    (a b : K.space) (hab : a ≠ b) (hpair : D.projected a = D.projected b)
    {W : Set s.Carrier} (hW : IsOpen W) (haW : D.projected a ∈ W) :
    ∃ (w : a3z (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : Qa s.Carrier V3),
      D.endpoint a ∈ w.left.source ∧ D.endpoint b ∈ w.right.source ∧
      D.projected a ∈ Q.source ∧ Q (D.projected a) = 0 ∧
      Q.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ w.target) ∧
      (∀ k, (s.charts k).symm.trans Q ∈ jz V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3) ∧
      (step.projection ∘ step.inclusion) ⁻¹' Q.source =
        (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' Q.source) ∪
          (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' Q.source) ∧
      (∀ y ∈ Q.source, y ∈ (step.projection ∘ step.inclusion) ''
        (D.endpoint '' K.space ∩ w.left.source) ↔ (c (Q y)).2 = 0) ∧
      ∀ J : SimplicialComplex ℝ V3, J.faces.Finite → J.space ⊆ Q.target →
        ∃ (P : SimplicialComplex ℝ V3) (g : V3 → A) (v : V3 → V2),
          P.faces.Finite ∧ P.space = (w.right.trans Q) ''
            (D.endpoint '' K.space ∩ (w.right.trans Q).source) ∩ J.space ∧
          fF g P.space ∧ MapsTo g P.space K.space ∧
          (∀ z ∈ P.space, D.endpoint (g z) ∈ (w.right.trans Q).source ∧
            (w.right.trans Q) (D.endpoint (g z)) = z) ∧
          (∀ z ∈ K.space, D.endpoint z ∈ (w.right.trans Q).source →
            (w.right.trans Q) (D.endpoint z) ∈ J.space →
              g ((w.right.trans Q) (D.endpoint z)) = z) ∧
          fF v P.space ∧ InjOn v P.space ∧
          ∀ z ∈ P.space, z ∈ interior J.space → v z ∈ interior (v '' P.space) := by
  obtain ⟨w, c, Q₀, hal, hbr, haQ₀, abfg, hQ₀W, aVX, _, _, adH, _⟩ :=
    D.abfi hK hKs a b hab hpair hW haW
  have dmK := D.kj5 b.property a.property
    (fun h ↦ hab (Subtype.ext h.symm)) hpair.symm
  have abfj : (b : A).1 ∉ sphere (0 : V1) 1 := by
    intro h
    exact ((D.e3c b b.property).mpr ⟨h, (hKs.subset b.property).2⟩).2 dmK
  let eK : K.space ≃ₜ afx.source := Homeomorph.setCongr hKs
  obtain ⟨q₀, O, F, hbq₀, hO, hq₀s, _, abfm, hF, _⟩ :=
    afx.q7p (eK b) abfj
  let q := eK.toOpenPartialHomeomorph.trans q₀
  have hbq : b ∈ q.source := ⟨mem_univ _, hbq₀⟩
  have hqs : q.source = Subtype.val ⁻¹' O := by
    ext x
    change (x ∈ (univ : Set K.space) ∧ eK x ∈ q₀.source) ↔ (x : A) ∈ O
    rw [hq₀s]
    simp only [mem_univ, true_and, mem_preimage]
    rfl
  have abR (x : K.space) : q x = F x := abfm (eK x)
  obtain ⟨V, hV, hqV⟩ := D.eDx.isInducing.image_eq_isOpen_inter_range
    q.open_source
  have hbV : D.endpoint b ∈ V := (hqV.subset ⟨b, hbq, rfl⟩).1
  let N := w.right '' (V ∩ w.right.source)
  have hN : IsOpen N := w.right.isOpen_image_of_subset_source
    (hV.inter w.right.open_source) inter_subset_right
  have haN : D.projected a ∈ N := by
    refine ⟨D.endpoint b, ⟨hbV, hbr⟩, ?_⟩
    exact (congrFun w.arF _).trans hpair.symm
  let Q := Q₀.restrOpen N hN
  have hQW : Q.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ w.target) :=
    fun _ hz ↦ hQ₀W hz.1
  have akn (k : s.Index) : (s.charts k).symm.trans Q ∈ jz V3 := by
    apply (amL _).mpr
    exact (aVX k).1.mono ((s.charts k).symm.trans Q).open_source
      (fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
  have ajQ (k : t.Index) :
      (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
      (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3 :=
    ⟨step.dhl w.left (fun z _ ↦ congrFun w.aU2 z) Q akn k,
      step.dhl w.right (fun z _ ↦ congrFun w.arF z) Q akn k⟩
  have aSS (x : K.space) (hx : D.endpoint x ∈ (w.right.trans Q).source) :
      x ∈ q.source := by
    obtain ⟨y, ⟨hyV, hyr⟩, hyx⟩ := hx.2.2
    have heq : y = D.endpoint x := w.right.injOn hyr hx.1 hyx
    have hxV : D.endpoint x ∈ V := heq ▸ hyV
    obtain ⟨v, hvq, hvx⟩ := hqV.symm.subset ⟨hxV, ⟨x, rfl⟩⟩
    exact D.eDx.injective hvx ▸ hvq
  refine ⟨w, c, Q, hal, hbr, ⟨haQ₀, haN⟩, abfg, hQW, akn, ajQ,
    ?_, fun y hy ↦ adH y hy.1, ?_⟩
  · ext x
    constructor
    · intro hx
      rcases w.aS1.subset (hQW hx).2.2 with hl | hr
      · exact Or.inl ⟨hl, hx⟩
      · exact Or.inr ⟨hr, hx⟩
    · exact fun hx ↦ hx.elim And.right And.right
  · intro J hJ hJQ
    have eig : J.space ⊆ (w.right.trans Q).target := by
      intro z hz
      refine ⟨hJQ hz, ?_⟩
      change Q.symm z ∈ w.right.target
      rw [w.bG6]
      exact (hQW (Q.map_target (hJQ hz))).2.2
    obtain ⟨P, g, v, hP, hPs, hg, hgK, hright, hleft, hv, hvi, _, hint⟩ :=
      q7q K hK D.iTS
        (fun x hx y hy hxy ↦ congrArg Subtype.val (D.eDx.injective
          (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy))
        (w.right.trans Q) (fun k ↦ (ajQ k).2) q O F hqs abR hF aSS J hJ eig
    exact ⟨P, g, v, hP, hPs, hg, hgK, hright, hleft, hv, hvi, hint⟩
end Geometry.aaU.a9E
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
open Classical in
theorem abes
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (hconn : IsConnected K.space) (hcount : K.aiu = 1) (hLK : L ≤ K)
    (gamma : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ L.space) (kN : gamma.f8)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if s ∈ L.faces then 1 else 2) :
    ∃ J : SimplicialComplex ℝ (E × ℝ), J.faces.Finite ∧
      J.space = (fun x : E ↦ (x, (0 : ℝ))) '' K.space ∪ aU5 true L.space ∧
      ∃ H : J.space ≃ₜ frontier (aoI.aqr 1), H.f8 := by
  classical
  have hinc := cVz L (hK.subset hLK) gamma kN
  obtain ⟨J, hJ, hJs, eg5, q7⟩ := kjZ
    K L hK hLK hinc.2.2.1.nonempty hinc.1
  have hpJ := iTK K L J q7 hpure hinc.2.1 hinc.2.2.1.nonempty
  have heJ := mVQ K L J q7 fq hinc.2.2.2.1
  have hlJ := kj0 K L J q7 hpure hLK
    hinc.2.1 hinc.2.2.1 abz
  have abeu : J.aiu = 2 := by
    simpa only [hcount, hinc.2.2.2.2, sub_zero, show (1 : ℤ) + 1 = 2 from rfl]
      using eg5
  have iTL : IsConnected J.space := by
    rw [hJs]
    have hc := (f9F true gamma kN).isConnected
    have hb := hconn.image (fun x : E ↦ (x, (0 : ℝ)))
      (continuous_id.prodMk continuous_const).continuousOn
    apply IsConnected.union _ hb hc
    obtain ⟨v, hv⟩ := hinc.2.2.1.nonempty
    refine ⟨(v, 0), mem_image_of_mem _ (SimplicialComplex.zV hLK hv), ?_⟩
    exact (eDu true L.space _).mpr
      ⟨v, hv, 1, by norm_num, by simp⟩
  exact ⟨J, hJ, hJs, J.iTJ hJ
    hpJ heJ hlJ iTL abeu⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
local notation "V2" => (Fin 2 → ℝ)
open Classical in
theorem abdD
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (hconn : IsConnected K.space) (hzero : K.aiu = 0)
    (L : Bool → SimplicialComplex ℝ E) (hLK : ∀ b, L b ≤ K)
    (gamma : ∀ b, sphere (0 : V2) 1 ≃ₜ (L b).space)
    (kN : ∀ b, (gamma b).f8)
    (hdis : Disjoint (L false).space (L true).space)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ b, s ∈ (L b).faces then 1 else 2) :
    ∃ J : SimplicialComplex ℝ (E × ℝ), J.faces.Finite ∧
      J.space = ((fun x : E ↦ (x, (0 : ℝ))) '' K.space ∪
        aU5 false (L false).space) ∪ aU5 true (L true).space ∧
      ∃ H : J.space ≃ₜ frontier (aoI.aqr 1), H.f8 := by
  classical
  have hL (b : Bool) : (L b).faces.Finite := hK.subset (hLK b)
  have hinc (b : Bool) := cVz (L b) (hL b) (gamma b) (kN b)
  have hdim (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ 3 := by
    obtain ⟨t, ht, hc, hst⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq hc
  obtain ⟨J, hJ, hJs, _, hcount, _, q7⟩ := abdz
    K hK hdim L hLK (fun b ↦ (hinc b).2.2.1.nonempty) (fun b ↦ (hinc b).1) hdis
  have abev := q69 K L J q7 hpure (fun b ↦ (hinc b).2.1)
    (fun b ↦ (hinc b).2.2.1.nonempty)
  have abew := abex K L J q7 hdis fq
    (fun b ↦ (hinc b).2.2.2.1)
  have abey := abez K L J q7 hpure hLK
    (fun b ↦ (hinc b).2.1) (fun b ↦ (hinc b).2.2.1) abz
  have eg5 : J.aiu = 2 := by
    simpa only [hzero, (hinc false).2.2.2.2, (hinc true).2.2.2.2, sub_zero, zero_add]
      using hcount
  have hcap (b : Bool) : IsConnected (aU5 b (L b).space) :=
    (f9F b (gamma b) (kN b)).isConnected
  have nZ (b : Bool) : (((fun x : E ↦ (x, (0 : ℝ))) '' K.space) ∩
      aU5 b (L b).space).Nonempty := by
    obtain ⟨v, hv⟩ := (hinc b).2.2.1.nonempty
    refine ⟨(v, 0), mem_image_of_mem _ (SimplicialComplex.zV (hLK b) hv), ?_⟩
    apply (eDu b (L b).space (v, 0)).mpr
    exact ⟨v, hv, 1, by norm_num, by simp⟩
  have iTL : IsConnected J.space := by
    rw [hJs]
    have hbase := hconn.image (fun x : E ↦ (x, (0 : ℝ)))
      (continuous_id.prodMk continuous_const).continuousOn
    have fO := IsConnected.union (nZ false) hbase (hcap false)
    apply IsConnected.union _ fO (hcap true)
    obtain ⟨x, hx, hxc⟩ := nZ true
    exact ⟨x, Or.inl hx, hxc⟩
  exact ⟨J, hJ, hJs, J.iTJ hJ
    abev abew abey iTL eg5⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] (K L : SimplicialComplex ℝ E) [Fintype K.vertices]
local notation "KA" => K.lJ.toPreAbstractSimplicialComplex
omit [FiniteDimensional ℝ E] in
open Classical in
theorem abdW (hLK : L ≤ K) (v : K.vertices) :
    (Finset.univ.filter (fun e : Edge KA ↦
      e.val.map (Function.Embedding.subtype _) ∈ L.faces ∧ v ∈ e.val)).card =
      {s : Finset E | s ∈ L.faces ∧ s.card = 2 ∧ (v : E) ∈ s}.ncard := by
  classical
  let emb : K.vertices ↪ E := Function.Embedding.subtype _
  rw [← ncard_coe_finset]
  apply ncard_congr (fun e _ ↦ e.val.map emb)
  · intro e he
    obtain ⟨heL, hve⟩ := (Finset.mem_filter.mp he).2
    exact ⟨heL, by simpa only [Finset.card_map] using e.property.2,
      Finset.mem_map.mpr ⟨v, hve, rfl⟩⟩
  · intro e f _ _ hef
    exact Subtype.ext (Finset.map_injective emb hef)
  · rintro s ⟨hs, hsc, hvs⟩
    let e := (K.aFD 2).symm ⟨s, hLK hs, hsc⟩
    have he : e.val.map emb = s := K.bQX 2 _
    have hve : v ∈ e.val := by
      rw [← he] at hvs
      obtain ⟨w, hw, hwv⟩ := Finset.mem_map.mp hvs
      exact (Subtype.ext hwv : w = v) ▸ hw
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hs, hve⟩, he⟩
omit [FiniteDimensional ℝ E] in
open Classical in
theorem abdM
    (hLK : L ≤ K)
    (hdegree : ∀ v ∈ L.vertices,
      {s : Finset E | s ∈ L.faces ∧ s.card = 2 ∧ v ∈ s}.ncard = 2) :
    (apR KA).dualMap (dus KA
      (fun e ↦ e.val.map (Function.Embedding.subtype _) ∈ L.faces)) = 0 := by
  classical
  apply abdX
  intro v
  have hg : (Finset.univ.filter (fun e : Edge KA ↦
      e.val.map (Function.Embedding.subtype _) ∈ L.faces ∧ v ∈ e.val)).card = 0 ∨
    (Finset.univ.filter (fun e : Edge KA ↦
      e.val.map (Function.Embedding.subtype _) ∈ L.faces ∧ v ∈ e.val)).card = 2 := by
    rw [K.abdW L hLK v]
    by_cases hv : (v : E) ∈ L.vertices
    · exact Or.inr (hdegree v hv)
    · left
      have he : {s : Finset E | s ∈ L.faces ∧ s.card = 2 ∧ (v : E) ∈ s} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro s ⟨hs, _, hvs⟩
        exact hv (L.down_closed hs (Finset.singleton_subset_iff.mpr hvs)
          (Finset.singleton_nonempty _))
      rw [he, ncard_empty]
  convert hg using 1
  all_goals
    apply Iff.of_eq
    congr 2
    ext e
    simp
omit [Fintype K.vertices] in
open Classical in
theorem abdL
    (hLK : L ≤ K) (hL : L.faces.Finite)
    (gamma : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ L.space) (kN : gamma.f8) :
    ∃ e : Edge KA, e.val.map (Function.Embedding.subtype _) ∈ L.faces := by
  classical
  obtain ⟨_, hpure, hconn, _, _⟩ :=
    PoincareMT.aY.dO.Annuli.cVz L hL gamma kN
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨s, hs, _⟩ := mem_space_iff.mp hx
  obtain ⟨t, ht, htc, _⟩ := hpure s hs
  let e := (K.aFD 2).symm ⟨t, hLK ht, htc⟩
  exact ⟨e, by rw [K.bQX]; exact ht⟩
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open scoped BigOperators
namespace PoincareMT.aY.dO.Annuli
variable {E β : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Fintype β]
theorem abek
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (A : Bool → SimplicialComplex ℝ E) (hN : N.faces = ⋃ b, (A b).faces)
    (aSX : Disjoint (A false).space (A true).space)
    (c : ∀ b, wZ.m9 1 (1 / 8 : ℝ) ≃ₜ (A b).space)
    (hc : ∀ b, (c b).f8)
    (B : β → SimplicialComplex ℝ E)
    (hB : (N ⊓ K.auK N).faces = ⋃ i, (B i).faces)
    (avM : Pairwise (fun i j ↦ Disjoint (B i).space (B j).space))
    (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (B i).space)
    (kN : ∀ i, (gamma i).f8) :
    (K.auK N).aiu = K.aiu := by
  have hNA (b : Bool) : A b ≤ N := by
    intro s hs
    change s ∈ N.faces
    rw [hN]
    exact mem_iUnion.mpr ⟨b, hs⟩
  have hAf (b : Bool) : (A b).faces.Finite := hK.subset ((hNA b).trans hNK)
  have abem : Pairwise (fun i j ↦ Disjoint (A i).space (A j).space) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact aSX
    · exact aSX.symm
    · exact (hij rfl).elim
  have c9f : N.aiu = 0 := by
    rw [N.iP7 A hAf hN abem]
    exact Finset.sum_eq_zero (fun b _ ↦ aben (A b) (hAf b) (c b) (hc b))
  have hBK (i : β) : B i ≤ K := by
    intro s hs
    have hmem : s ∈ (N ⊓ K.auK N).faces := by
      rw [hB]
      exact mem_iUnion.mpr ⟨i, hs⟩
    exact hNK hmem.1
  have hBf (i : β) : (B i).faces.Finite := hK.subset (hBK i)
  have aQp : (N ⊓ K.auK N).aiu = 0 := by
    rw [(N ⊓ K.auK N).iP7 B hBf hB avM]
    exact Finset.sum_eq_zero (fun i _ ↦ mMT (B i) (hBf i)
      (gamma i) (kN i))
  have h := K.q6O N hK hNK
  omega
theorem q45
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (hdim : ∀ s ∈ K.faces, s.card ≤ 3)
    (N : SimplicialComplex ℝ E) (hNK : N ≤ K.aaB)
    (A : Bool → SimplicialComplex ℝ E) (hN : N.faces = ⋃ b, (A b).faces)
    (aSX : Disjoint (A false).space (A true).space)
    (c : ∀ b, wZ.m9 1 (1 / 8 : ℝ) ≃ₜ (A b).space)
    (hc : ∀ b, (c b).f8)
    (B : β → SimplicialComplex ℝ E)
    (hB : (N ⊓ K.aaB.auK N).faces = ⋃ i, (B i).faces)
    (avM : Pairwise (fun i j ↦ Disjoint (B i).space (B j).space))
    (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (B i).space)
    (kN : ∀ i, (gamma i).f8) :
    (K.aaB.auK N).aiu = K.aiu := by
  have hK : K.faces.Finite := Set.toFinite _
  have hD := K.buk
  have hDs := K.azA.aaN
  have cMd : ∀ s ∈ K.aaB.faces, s.card ≤ 3 := by
    intro s hs
    exact K.aaB.dta K hK hs
      ((K.aaB.convexHull_subset_space hs).trans hDs.subset) hdim
  exact (abek K.aaB N hD hNK A hN aSX c hc
    B hB avM gamma kN).trans
      (K.aaB.gS9 K hD hK cMd hdim hDs)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem abbS
    {X ι : Type*} [Qc X] [T2Space X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {L d b : ℝ} (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (A : Fin 2 → Set P2) (c : ∀ k, m9 L d ≃ₜ A k)
    (f : P2 → X) (τ : C3 → X)
    (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)))
    (hvalue : ∀ (k : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
      f (c k ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, s)) :
    ∃ a : Fin 2 → P2 → X,
      (∀ k, Topology.IsEmbedding (fun p : m9 L d ↦ a k p)) ∧
      (∀ k, e5 e (a k) (m9 L d)) ∧
      (∀ k, a k '' m9 L d ⊆ τ '' aeU L d) ∧
      Disjoint (a 0 '' m9 L d) (a 1 '' m9 L d) ∧
      (∀ k (p : m9 L d), depth L p = -d → a k p = f (c k p)) ∧
      (∀ k (p : m9 L d), depth L p = d → a k p = f (c k.rev p)) := by
  classical
  choose a hemb hPL himage p8 hout hin using
    iSO e lV hd oT hb hbd A c f τ hτ abD hvalue
  refine ⟨a, hemb, hPL, himage, ?_, hout, hin⟩
  apply disjoint_left.mpr
  rintro z ⟨p, hp, hpz⟩ ⟨q, hq, hqz⟩
  obtain ⟨s, hs, hsp⟩ := a4R hd oT ⟨p, hp⟩
  obtain ⟨t, ht, htq⟩ := a4R hd oT ⟨q, hq⟩
  let u : Icc (-d) d := ⟨depth L p, arO.mp hp⟩
  let v : Icc (-d) d := ⟨depth L q, arO.mp hq⟩
  have anH := p8 0 s hs u
  have abR := p8 1 t ht v
  rw [← hsp] at anH
  rw [← htq] at abR
  have hm (w : Icc (-d) d) (r : ℝ) (hr : r ∈ Icc 0 (4 * L)) (k : Fin 2) :
      cjd k (((w : ℝ), max |(w : ℝ)| b), r) ∈ aeU L d := by
    apply (kjm k L d _).mpr
    have habs : |(w : ℝ)| ≤ d := abs_le.mpr w.property
    have hmax : max |(w : ℝ)| b ≤ d := max_le habs hbd.le
    have hmin : -d ≤ max |(w : ℝ)| b := by linarith [le_max_right |(w : ℝ)| b]
    exact ⟨⟨w.property, hmin, hmax⟩, hr⟩
  have he := ((abD _ (hm u s hs 0) _ (hm v t ht 1)).mp
    (anH.symm.trans (hpz.trans (hqz.symm.trans abR)))).1
  have he' := congrArg Prod.snd he
  change -max |(u : ℝ)| b = max |(v : ℝ)| b at he'
  linarith [le_max_right |(u : ℝ)| b, le_max_right |(v : ℝ)| b]
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => (Set.prod Q (Icc (-1 : ℝ) 1) : Set (V2 × ℝ))
local notation "Left" => (Set.prod Q (Icc (-1 : ℝ) (-(1 / 2 : ℝ))) : Set (V2 × ℝ))
local notation "Middle" => (Set.prod Q (Icc (-(1 / 2 : ℝ)) 0) : Set (V2 × ℝ))
local notation "Right" => (Set.prod Q (Icc (0 : ℝ) 1) : Set (V2 × ℝ))
private theorem mT9
    {E F X ι : Type*} [Qb E] [Qe ℝ E]
    [FiniteDimensional ℝ E]
    [Qb F] [Qe ℝ F] [FiniteDimensional ℝ F]
    [Qc X] {e : ι → Qa X F}
    {T U : Set E} (H : Cyl ≃ₜ T) (hH : H.f8) (hTU : T ⊆ U)
    (f : E → X) (hf : e5 e f U) :
    ∃ k : (V2 × ℝ) → X, e5 e k Cyl ∧
      (∀ x : Cyl, k x = f (H x)) ∧ k '' Cyl = f '' T := by
  obtain ⟨p, hp, hpv⟩ := hH
  have mUa := hp
  obtain ⟨K, hK, hKs, _⟩ := mUa
  have hmap : MapsTo p Cyl U := by
    intro x hx
    rw [← hpv ⟨x, hx⟩]
    exact hTU (H ⟨x, hx⟩).property
  refine ⟨f ∘ p, ?_, fun x ↦ congrArg f (hpv x).symm, ?_⟩
  · have hh := hf.afH K hK
      (by simpa only [hKs] using hp) (fun _ hx ↦ hmap (hKs.subset hx))
    simpa only [hKs] using hh
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨H ⟨x, hx⟩, (H ⟨x, hx⟩).property, congrArg f (hpv ⟨x, hx⟩)⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨H.symm ⟨x, hx⟩, (H.symm ⟨x, hx⟩).property, ?_⟩
      change f (p (H.symm ⟨x, hx⟩)) = f x
      rw [← hpv, H.apply_symm_apply]
theorem abcu
    {E F X ι : Type*} [Qb E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
    [FiniteDimensional ℝ F] [Qc X] [T2Space X]
    (e : ι → Qa X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {L d b : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (hb : 0 < b) (hbd : b < d)
    (A : Fin 2 → Set E) (c : ∀ k, m9 L d ≃ₜ A k)
    (hc : ∀ k, (c k).f8) (j : Fin 2)
    {O I U : Set E} (outer : Cyl ≃ₜ O) (inner : Cyl ≃ₜ I)
    (o9 : outer.f8) (hinner : inner.f8)
    (hOU : O ⊆ U) (hIU : I ⊆ U)
    (hOA : ∀ x : Cyl, (outer x : E) ∈ A j ↔ x.val.2 = 1)
    (hAO : ∀ p : m9 L d, (c j p : E) ∈ O ↔ depth L p = -d)
    (hAI : ∀ p : m9 L d, (c j.rev p : E) ∈ I ↔ depth L p = d)
    (hIA : ∀ x : Cyl, (inner x : E) ∈ A j.rev ↔ x.val.2 = -1)
    (f : E → X) (hf : e5 e f U) (τ : (P2 × ℝ) → X)
    (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)))
    (hvalue : ∀ (k : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L))
      (u : Icc (-d) d),
      f (c k ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, s)) :
    ∃ (a : P2 → X) (g : (V2 × ℝ) → X)
      (a0e : O ≃ₜ Left) (br0 : m9 L d ≃ₜ Middle)
      (a59 : I ≃ₜ Right) (q : Q ≃ₜ Q),
      Topology.IsEmbedding (fun p : m9 L d ↦ a p) ∧
      e5 e a (m9 L d) ∧
      a '' m9 L d ⊆ τ '' aeU L d ∧
      e5 e g Cyl ∧
      a0e.f8 ∧ br0.f8 ∧ a59.f8 ∧ q.f8 ∧
      (∀ x : O, g (a0e x) = f x) ∧
      (∀ x : m9 L d, g (br0 x) = a x) ∧
      (∀ x : I, g (a59 x) = f x) ∧
      (∀ u : Q, g (u, -1) =
        f (outer ⟨(u, -1), u.property, le_rfl, by norm_num⟩)) ∧
      (∀ u : Q, g (u, 1) =
        f (inner ⟨(q u, 1), (q u).property, by norm_num, le_rfl⟩)) ∧
      g '' Cyl = (f '' O ∪ a '' m9 L d) ∪ f '' I ∧
      (∀ x : O, (a0e x).val.2 = ((outer.symm x).val.2 - 3) / 4) ∧
      (∀ x : m9 L d,
        (br0 x).val.2 = -(1 / 2 : ℝ) ↔ depth L x = -d) ∧
      (∀ x : m9 L d, (br0 x).val.2 = 0 ↔ depth L x = d) ∧
      (∀ x : I, (a59 x).val.2 = ((inner.symm x).val.2 + 1) / 2) := by
  obtain ⟨a, b3x, ha, b1k, _, ha0, ha1⟩ :=
    iSO e lV hd oT hb hbd A c f τ hτ abD hvalue j
  obtain ⟨H, hH, hH0, hH1⟩ := mT1 (L := L) hd (by linarith)
  let ciW := H.trans (c j)
  let cVu := H.trans (c j.rev)
  have iAx : ciW.f8 := hH.trans (hc j)
  have abcA : cVu.f8 := hH.trans (hc j.rev)
  have aWG (x : Cyl) : (ciW x : E) ∈ O ↔ x.val.2 = -1 :=
    (hAO (H x)).trans (hH0 x).symm
  have a4L (x : Cyl) : (cVu x : E) ∈ I ↔ x.val.2 = 1 :=
    (hAI (H x)).trans (hH1 x).symm
  obtain ⟨q₀, hq₀, hq₀v⟩ := iS0
    outer ciW o9 iAx hOA aWG
  obtain ⟨q₁, hq₁, hq₁v⟩ := iS0
    cVu inner abcA hinner a4L hIA
  obtain ⟨f₀, hf₀, mUb, abcD⟩ := mT9 outer o9 hOU f hf
  obtain ⟨f₁, hf₁, mUc, abcE⟩ := mT9 H hH Subset.rfl a ha
  obtain ⟨f₂, hf₂, mUd, abcF⟩ := mT9 inner hinner hIU f hf
  have dI1 (u : Q) : f₀ (u, 1) = f₁ (q₀ u, -1) := by
    rw [mUb ⟨(u, 1), u.property, by norm_num, le_rfl⟩,
      mUc ⟨(q₀ u, -1), (q₀ u).property, le_rfl, by norm_num⟩,
      ha0 _ ((hH0 _).mp rfl)]
    exact congrArg f (hq₀v u).symm
  have dI2 (u : Q) : f₁ (u, 1) = f₂ (q₁ u, -1) := by
    rw [mUc ⟨(u, 1), u.property, by norm_num, le_rfl⟩,
      mUd ⟨(q₁ u, -1), (q₁ u).property, le_rfl, by norm_num⟩,
      ha1 _ ((hH1 _).mp rfl)]
    exact congrArg f (hq₁v u).symm
  obtain ⟨g, j₀, j₁, j₂, hg, hj₀, hj₁, hj₂, hv₀, hv₁, hv₂, dI5, dI6, hgv₂,
    hg0, hg1, ax9⟩ :=
    abb9 e lV f₀ f₁ f₂ hf₀ hf₁ hf₂
      q₀ q₁ hq₀ hq₁ dI1 dI2
  refine ⟨a, g, outer.symm.trans j₀, H.symm.trans j₁, inner.symm.trans j₂,
    q₀.trans q₁, b3x, ha, b1k, hg,
    o9.symm.trans hj₀, hH.symm.trans hj₁, hinner.symm.trans hj₂,
    hq₀.trans hq₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change g (j₀ (outer.symm x)) = f x
    rw [dI5, mUb, outer.apply_symm_apply]
  · intro x
    change g (j₁ (H.symm x)) = a x
    rw [dI6, mUc, H.apply_symm_apply]
  · intro x
    change g (j₂ (inner.symm x)) = f x
    rw [hgv₂, mUd, inner.apply_symm_apply]
  · intro u
    exact (hg0 u).trans (mUb ⟨(u, -1), u.property, le_rfl, by norm_num⟩)
  · intro u
    exact (hg1 u).trans (mUd ⟨(q₁ (q₀ u), 1), (q₁ _).property, by norm_num, le_rfl⟩)
  · exact ax9.trans (congrArg₂ (fun T W : Set X ↦ T ∪ W)
      (congrArg₂ (fun T W : Set X ↦ T ∪ W) abcD abcE) abcF)
  · intro x
    exact congrArg Prod.snd (hv₀ (outer.symm x))
  · intro x
    change (j₁ (H.symm x)).val.2 = _ ↔ _
    rw [hv₁]
    have hh := hH0 (H.symm x)
    rw [H.apply_symm_apply] at hh
    exact (show ((H.symm x).val.2 - 1) / 4 = -(1 / 2 : ℝ) ↔
      (H.symm x).val.2 = -1 by constructor <;> intro h <;> linarith).trans hh
  · intro x
    change (j₁ (H.symm x)).val.2 = _ ↔ _
    rw [hv₁]
    have hh := hH1 (H.symm x)
    rw [H.apply_symm_apply] at hh
    exact (show ((H.symm x).val.2 - 1) / 4 = 0 ↔
      (H.symm x).val.2 = 1 by constructor <;> intro h <;> linarith).trans hh
  · intro x
    exact congrArg Prod.snd (hv₂ (inner.symm x))
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mU5
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (lP : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p : D.sample → ℝ × V3) (hps : p ∈ s)
    {x y : E} (C : arZ e f S R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space C.chart.source)
    (n8 : (D.complex.jZ p).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ p).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (j : Fin 2)
    (aer : ((D.complex.jZ p).ayT
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ p).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    let N := (D.complex.jZ p).ayT
      {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}
    letI : Fintype N.faces := ((D.complex.jZ p).bUR _
      (SimplicialComplex.bnr D.aJU p)).fintype
    ∃ t ∈ N.faces, ∃ u ∈ N.faces,
      s ⊆ t ∧ s ⊆ u ∧ t.card = 3 ∧ u.card = 3 ∧ t ≠ u ∧
      (∀ v ∈ N.faces, s ⊆ v → v.card = 3 → v = t ∨ v = u) ∧
      c8 ℝ (N.m6 s).space
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      s.centroid ℝ id ∈ (N.m6 s).space \
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      ((N.m6 s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      (N.m6 s).space = (D.complex.m6 s).space ∩
        {z | C.chart (D.inverse z) j.castSucc = 0} ∧
      (N.m6 s).space ∩
          ((D.complex.m6 s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      C.chart (D.inverse (t.centroid ℝ id)) j.rev.castSucc < 0 ∧
      0 < C.chart (D.inverse (u.centroid ℝ id)) j.rev.castSucc ∧
      (N.m6 s).space =
        segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∪
          segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) ∧
      segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∩
          segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) = {s.centroid ℝ id} := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  let K := D.complex.jZ p
  let N := K.ayT
    {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}
  have dez : N.faces.Finite := K.bUR _
    (SimplicialComplex.bnr D.aJU p)
  let : Fintype N.faces := dez.fintype
  have hNK : N ≤ K := K.ciX _
  have hKD : K ≤ D.complex := fun _ ht => ht.1
  have bUJ : N.jZ p ≤ K := fun _ ht => hNK ht.1
  have hNk := SimplicialComplex.zV hNK
  have hKk := SimplicialComplex.zV hKD
  have hp := D.axis.ala hs hps
  have hpK : p ∈ D.complex.vertices := D.aKw hp
  have hsK : s ∈ K.faces := ⟨D.aKw hs, by
    simpa only [Finset.insert_eq_of_mem hps] using D.aKw hs⟩
  have hsN : s ∈ N.faces := by
    refine ⟨hsK, fun v hv => ?_⟩
    have hzero := (mJ v (K.subset_space hsK hv)).mp (D.axis.subset_space hs hv)
    refine ⟨hzero.1, ?_⟩
    fin_cases j
    · exact hzero.2.1
    · exact hzero.2.2
  have hpN : p ∈ N.vertices := N.ala hsN hps
  have aJo := hNk (N.vertices_subset_space hpN)
  have hpzero := (mJ p aJo).mp (D.axis.vertices_subset_space hp)
  have bX1 : (D.inverse p : X) ∈ interior D.core := by
    apply D.bEi
    obtain ⟨a, ha, hap⟩ := D.cw2.subset (D.axis.vertices_subset_space hp)
    exact ⟨a, ha, (D.bgq _ (D.inverse p).property _
      ((D.aTX p (D.complex.vertices_subset_space hpK)).trans hap.symm)).symm⟩
  obtain ⟨edI, ⟨O, hOo, hpO, hOC, hOK⟩, _⟩ :=
    D.complex.dgd D.aJU
      D.homeomorph D.inverse D.aU4 hpK bX1 C.chart hC
  let r : V3 →ᴬ[ℝ] P2 := ((ContinuousLinearMap.proj j.rev.castSucc).prod
    (ContinuousLinearMap.proj (2 : Fin 3))).toContinuousAffineMap
  let a : P2 →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun k : Fin 3 =>
    if k = j.castSucc then 0 else
      if k = j.rev.castSucc then ContinuousLinearMap.fst ℝ ℝ ℝ
      else ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let shift : V3 →ᴬ[ℝ] V3 := ContinuousAffineMap.id ℝ V3 -
    ContinuousAffineMap.const ℝ V3 (C.chart (D.inverse p))
  let ell : (D.sample → ℝ × V3) → P2 :=
    fun z => r (C.chart (D.inverse z) - C.chart (D.inverse p))
  have hra (w : P2) : r (a w) = w := by fin_cases j <;> simp [r, a]
  have ha0 : a 0 = 0 := by ext k; fin_cases j <;> fin_cases k <;> simp [a]
  have haz (w : P2) : a w j.castSucc = 0 := by fin_cases j <;> simp [a]
  have hpz : C.chart (D.inverse p) j.castSucc = 0 := by
    fin_cases j
    · exact hpzero.2.1
    · exact hpzero.2.2
  have hNz (z : D.sample → ℝ × V3) (hz : z ∈ (N.jZ p).space) :
      C.chart (D.inverse z) j.castSucc = 0 :=
    (aer.subset (SimplicialComplex.zV
      (show N.jZ p ≤ N from fun _ ht => ht.1) hz)).2.2
  have hell : (N.jZ p).n9 ell :=
    ((show (N.jZ p).n9 (fun z => C.chart (D.inverse z)) from
      fun t ht => n8 t (bUJ ht)).postcomp shift).postcomp r
  have ccn : InjOn ell (N.jZ p).space := by
    intro z hz w hw he
    apply edI (SimplicialComplex.zV bUJ hz)
      (SimplicialComplex.zV bUJ hw)
    have he0 := congrArg Prod.fst he
    have he1 := congrArg Prod.snd he
    change C.chart (D.inverse z) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc =
      C.chart (D.inverse w) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc at he0
    change C.chart (D.inverse z) 2 - C.chart (D.inverse p) 2 =
      C.chart (D.inverse w) 2 - C.chart (D.inverse p) 2 at he1
    have dbo := sub_left_inj.mp he0
    have eXU := sub_left_inj.mp he1
    ext k
    fin_cases j <;> fin_cases k
    · exact (hNz z hz).trans (hNz w hw).symm
    · exact dbo
    · exact eXU
    · exact dbo
    · exact (hNz z hz).trans (hNz w hw).symm
    · exact eXU
  obtain ⟨eta, jh, cQ⟩ := N.b3e dez hpN
  let U := O ∩ interior R ∩ D.graph ⁻¹' ball p eta
  have hUo : IsOpen U := (hOo.inter isOpen_interior).inter
    (isOpen_ball.preimage D.b7Y)
  have hpU : (D.inverse p : X) ∈ U :=
    ⟨⟨hpO, lP (D.inverse p).property⟩,
      by change D.graph (D.inverse p) ∈ ball p eta
         rw [D.aTX p (D.complex.vertices_subset_space hpK)]
         exact mem_ball_self jh⟩
  let b : X → V3 := fun z => C.chart z - C.chart (D.inverse p)
  have hbU : IsOpen (b '' U) := by
    have heq : b '' U = (Homeomorph.subRight (C.chart (D.inverse p))) '' (C.chart '' U) := by
      rw [image_image]; rfl
    rw [heq]
    exact (Homeomorph.subRight _).isOpenMap _
      (C.chart.isOpen_image_of_subset_source hUo (fun _ hz => hOC hz.1.1))
  let W := a ⁻¹' (b '' U)
  have hWo : IsOpen W := hbU.preimage a.continuous
  have hW0 : (0 : P2) ∈ W := ⟨D.inverse p, hpU, by simp [b, ha0]⟩
  have cCD : W ⊆ ell '' (N.jZ p).space := by
    rintro w ⟨z, hz, hbz⟩
    obtain ⟨v, hvK, hvz⟩ := hOK hz.1.1
    change (D.inverse v : X) = z at hvz
    have hgv : D.graph z = v := by rw [← hvz, D.aTX v (hKk hvK)]
    have hvR : (D.inverse v : X) ∈ R := hvz.symm ▸ interior_subset hz.1.2
    have aom : C.chart (D.inverse v) j.castSucc = 0 := by
      have he := congrArg (fun q : V3 => q j.castSucc) hbz
      simpa only [b, Pi.sub_apply, hpz, sub_zero, haz, hvz] using he
    have hvN : v ∈ N.space := aer.symm.subset ⟨hvK, hvR, aom⟩
    refine ⟨v, cQ ⟨hvN, hgv ▸ hz.2⟩, ?_⟩
    change r (C.chart (D.inverse v) - C.chart (D.inverse p)) = w
    rw [hvz]
    change r (b z) = w
    rw [hbz, hra]
  have iTn : ell p = 0 := by simp [ell, r]
  have hint : ell p ∈ interior (ell '' (N.jZ p).space) := by
    rw [iTn]
    exact interior_maximal cCD hWo hW0
  obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, hco, hI, hmI, hbI⟩ :=
    N.iTo hsN (by simpa using hcard) hps ell hell ccn hint
  have bLB := N.mSV hsN ht hu hst hsu htu hI hmI
  let J := D.complex.m6 s
  have hND : N ≤ D.complex := le_trans hNK hKD
  have bpr : J.space ⊆ K.space := by
    intro z hz
    have hzV := SimplicialComplex.zV
      (D.complex.a04 (Finset.singleton_subset_iff.mpr hps)) hz
    obtain ⟨v, hv, hzv⟩ := SimplicialComplex.mem_space_iff.mp hzV
    obtain ⟨w, hw, hvw⟩ := D.complex.bHa hpK hv
    exact K.convexHull_subset_space hw (hvw hzv)
  have hzero : (N.m6 s).space = J.space ∩
      {z | C.chart (D.inverse z) j.castSucc = 0} := by
    rw [← D.complex.aQO N hND s]
    ext z
    constructor
    · rintro ⟨hz, hzN⟩
      exact ⟨hz, (aer.subset hzN).2.2⟩
    · rintro ⟨hz, hz0⟩
      exact ⟨hz, aer.symm.subset ⟨bpr hz,
        interior_subset (lP (D.inverse z).property), hz0⟩⟩
  have fq : (N.m6 s).space ∩
      (J.link (s.centroid ℝ id)).space = {t.centroid ℝ id, u.centroid ℝ id} := by
    rw [← J.cEv (N.m6 s)
      (D.complex.bG0 N hND s) (s.centroid ℝ id)
      (N.bpt hsN)]
    exact hbI
  have bb5 : s ∈ (N.jZ p).faces :=
    ⟨hsN, by simpa only [Finset.insert_eq_of_mem hps] using hsN⟩
  have bcP : t ∈ (N.jZ p).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩
  have eDr : u ∈ (N.jZ p).faces :=
    ⟨hu, by simpa only [Finset.insert_eq_of_mem (hsu hps)] using hu⟩
  have hsign := hell.cWc ccn bb5 bcP eDr
    (by simpa using hcard) htc huc hst hsu htu (LinearMap.fst ℝ ℝ ℝ).toAffineMap
    (by intro hz; have h := congrArg (fun L : P2 →ₗ[ℝ] ℝ => L (1, 0)) hz; norm_num at h)
    (by
      intro z hzs
      change C.chart (D.inverse z) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc = 0
      have cmo := (mJ z (K.subset_space hsK hzs)).mp (D.axis.subset_space hs hzs)
      fin_cases j <;> simp_all)
  have aeH : C.chart (D.inverse p) j.rev.castSucc = 0 := by
    fin_cases j
    · exact hpzero.2.2
    · exact hpzero.2.1
  change
    (C.chart (D.inverse (t.centroid ℝ id)) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc < 0 ∧
      0 < C.chart (D.inverse (u.centroid ℝ id)) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc) ∨
    (0 < C.chart (D.inverse (t.centroid ℝ id)) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc ∧
      C.chart (D.inverse (u.centroid ℝ id)) j.rev.castSucc - C.chart (D.inverse p) j.rev.castSucc < 0) at hsign
  simp only [aeH, sub_zero] at hsign
  rcases hsign with hsign | hsign
  · refine ⟨t, ht, u, hu, hst, hsu, ?_, ?_, htu, ?_, hI, hmI, hbI, hzero, fq,
      hsign.1, hsign.2, bLB⟩
    · simpa using htc
    · simpa using huc
    · intro v hv hsv hvc
      exact hco v hv hsv (by simpa using hvc)
  · refine ⟨u, hu, t, ht, hsu, hst, ?_, ?_, htu.symm, ?_, ?_, ?_, ?_, hzero, ?_,
      hsign.2, hsign.1, ?_, ?_⟩
    · simpa using huc
    · simpa using htc
    · intro v hv hsv hvc
      exact (hco v hv hsv (by simpa using hvc)).symm
    · simpa only [pair_comm] using hI
    · simpa only [pair_comm] using hmI
    · simpa only [pair_comm] using hbI
    · simpa only [pair_comm] using fq
    · simpa only [union_comm] using bLB.1
    · simpa only [inter_comm] using bLB.2
open Classical in
theorem anD.mU6
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (lP : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p : D.sample → ℝ × V3) (hps : p ∈ s) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (x y : E) (C : arZ e f S R x y),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space C.chart.source ∧
      (D.complex.jZ p).n9 (fun z ↦ C.chart (D.inverse z)) ∧
      (∀ z ∈ (D.complex.jZ p).space,
        z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) ∧
      (∀ j : Fin 2,
        ((D.complex.jZ p).ayT
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.jZ p).space ∩
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}) ∧
      c8 P2 (D.complex.m6 s).space
        ((D.complex.m6 s).link (s.centroid ℝ id)).space ∧
      (D.complex.m6 s).space ∩ D.axis.space = {s.centroid ℝ id} ∧
      ∀ j : Fin 2,
        let N := (D.complex.jZ p).ayT
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}
        letI : Fintype N.faces := ((D.complex.jZ p).bUR _
          (SimplicialComplex.bnr D.aJU p)).fintype
        ∃ t ∈ N.faces, ∃ u ∈ N.faces,
          s ⊆ t ∧ s ⊆ u ∧ t.card = 3 ∧ u.card = 3 ∧ t ≠ u ∧
          (∀ v ∈ N.faces, s ⊆ v → v.card = 3 → v = t ∨ v = u) ∧
          c8 ℝ (N.m6 s).space
            {t.centroid ℝ id, u.centroid ℝ id} ∧
          s.centroid ℝ id ∈ (N.m6 s).space \
            {t.centroid ℝ id, u.centroid ℝ id} ∧
          ((N.m6 s).link (s.centroid ℝ id)).space =
            {t.centroid ℝ id, u.centroid ℝ id} ∧
          (N.m6 s).space = (D.complex.m6 s).space ∩
            {z | C.chart (D.inverse z) j.castSucc = 0} ∧
          (N.m6 s).space ∩
              ((D.complex.m6 s).link (s.centroid ℝ id)).space =
            {t.centroid ℝ id, u.centroid ℝ id} ∧
          C.chart (D.inverse (t.centroid ℝ id)) j.rev.castSucc < 0 ∧
          0 < C.chart (D.inverse (u.centroid ℝ id)) j.rev.castSucc ∧
          (N.m6 s).space =
            segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∪
              segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) ∧
          segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∩
              segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) = {s.centroid ℝ id} := by
  obtain ⟨x, y, C, hC, n8, mJ, aer, hJ, hJA⟩ := D.mU2 s hs hcard p hps
  exact ⟨x, y, C, hC, n8, mJ, aer, hJ, hJA,
    fun j => D.mU5 lP s hs hcard p hps C hC n8 mJ j (aer j)⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Topology Geometry Geometry.aaU
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
local notation "U" => aIU L retained
local notation "R" => aNW L retained
local notation "chart" => TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
  (aIU L retained) (b7R L retained)
structure cEK where
  map : (V1 × V2) → U
  dX5 : e5 (fun _ : Unit => chart) map source
  mTw : MapsTo map source R
  brW : ∀ x ∈ sphere (0 : V1) 1 ×ˢ Q2, (map x : V3) = h (coordinates x)
  brS : ∀ x : source, map x ∈ frontier R ↔
    (x : V1 × V2).1 ∈ sphere (0 : V1) 1
  cMt : SimplicialComplex ℝ (V1 × V2)
  a9B : cMt.faces.Finite
  ayU : cMt.space = source
  cut : U → ℝ
  abap : Qp cut
  abaq : ∀ i : Unit, k7
    (cut ∘ ((fun _ : Unit => chart) i).symm) ((fun _ : Unit => chart) i).target
  core : Set U
  b6I : Qh core
  lks : map '' source ⊆ interior core
  abas : ∀ y ∈ core, (y ∈ R ↔ 0 ≤ cut y) ∧
    (y ∈ frontier R ↔ cut y = 0) ∧ (y ∈ interior R ↔ 0 < cut y)
  initial : Stage (fun _ : Unit => chart) cMt map cut core
  stage : Stage (fun _ : Unit => chart) cMt map cut core
  q4R : IsOpenEmbedding initial.projection
  reaches : Reaches initial stage
  terminal : ∀ (Y : Type) [Qc Y] [T2Space Y] [ConnectedSpace Y]
    (p : Y → stage.Carrier), IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
    ∀ negative : C(Q2, Y),
      (∀ u, p (negative u) = stage.af8 (endpoint false, u)) → False
  f9c : bY0 stage R
theorem abat
    (he : j3 e (p7 (Fin 1) (Fin 2) L))
    (hsource : closedBall (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ h.source)
    {N : Set (V1 × V2)} (hN : IsOpen N)
    (fq : frontier (closedBall (0 : V1) 1 ×ˢ (univ : Set V2)) ⊆ N)
    (hPL : k7 h (h.source ∩ N)) :
    Nonempty (cEK L retained) := by
  classical
  obtain ⟨f, hf, hfR, ae5, cW, S, hS, hSs, r, C, s0, st,
    hC, hAC, hr, aYp, hs0, hreach, j8, yP⟩ :=
    abac L retained he hsource hN fq hPL
  have hdomain := kg9 L retained he
  have abau (u : Q2) : f (endpoint false, u) ∈ frontier R :=
    (cW ⟨(endpoint false, u),
      ⟨sphere_subset_closedBall (aOb false), u.property⟩⟩).mpr
      (aOb false)
  obtain ⟨region⟩ := st.abav hS hSs
    (hSs.symm ▸ hfR) hdomain.closed hr aYp
    (fun x hx => (j8 x hx).1) (fun x hx => (j8 x hx).2.1)
    hdomain.halfspace (mTs L retained hsource ae5 false)
    abau yP
  exact ⟨{
    map := f
    dX5 := hf
    mTw := hfR
    brW := ae5
    brS := cW
    cMt := S
    a9B := hS
    ayU := hSs
    cut := r
    abap := hr
    abaq := aYp
    core := C
    b6I := hC
    lks := hAC
    abas := j8
    initial := s0
    stage := st
    q4R := hs0
    reaches := hreach
    terminal := yP
    f9c := region }⟩
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => (P2 × ℝ)
local notation "D2" => Metric.closedBall (0 : V2) 1
variable {X ι : Type*} [Qc X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
theorem aT0.abjU
    (D : aT0 old i) (lP : D.core ⊆ interior R)
    {m : ℕ} (P : Polygon V2 (m + 3)) (hP : P.vH)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (N : ℕ) (sigma : C3 → D.sample → ℝ × V3) (tau : C3 → X)
      (A : Fin 2 → Set V2) (c : ∀ j, m9 L d ≃ₜ A j),
      fF sigma (oN ×ˢ Icc (0 : ℝ) (N + 3)) ∧
      sigma '' (oN ×ˢ Icc (0 : ℝ) (N + 3)) =
        (D.complex.ai9 (D.marks (.inr 2))).space ∧
      MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (N + 3)) D.complex.space ∧
      (∀ k (x : ↥(oN ×ˢ Icc (0 : ℝ) (N + 3))),
        sigma x ∈ (D.marks (.inr k.castSucc)).space ↔ (x : C3).1 ∈ alP k) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (N + 3)),
        sigma x ∈ (D.marks (.inr 2)).space ↔ (x : C3).1 = (0, 0)) ∧
      (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (N + 3),
        ∀ y ∈ oN ×ˢ Icc (0 : ℝ) (N + 3),
        sigma x = sigma y ↔ x.1 = y.1 ∧
          (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = N + 3) ∨ (x.2 = N + 3 ∧ y.2 = 0))) ∧
      tau = (fun z => (D.inverse (sigma (b3z L d 0 (N + 3) z)) : X)) ∧
      e5 e tau (_root_.dO.aeU L d) ∧
      MapsTo tau (_root_.dO.aeU L d) (interior R) ∧
      (∀ z ∈ _root_.dO.aeU L d, ∀ w ∈ _root_.dO.aeU L d,
        tau z = tau w ↔ z.1 = w.1 ∧
          (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) ∧
      tau '' _root_.dO.aeU L d =
        (fun z => (D.inverse z : X)) ''
          (D.complex.ai9 (D.marks (.inr 2))).space ∧
      (∀ j : Fin 2, ∀ z ∈ _root_.dO.aeU L d,
        tau z ∈ f '' (D.source j.castSucc).space ↔
          z.1.2 = if j = 0 then z.1.1 else -z.1.1) ∧
      (∀ j : Fin 2, ∀ z ∈ _root_.dO.aeU L d,
        tau z ∈ f '' (D.clips j.castSucc).space ↔
          z.1.2 = if j = 0 then z.1.1 else -z.1.1) ∧
      (∀ j, (c j).f8 ∧ (c j).symm.f8) ∧
      (∀ j, A j ⊆ (D.clips j.castSucc).space) ∧ Disjoint (A 0) (A 1) ∧
      (∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        f (c j ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
          _root_.dO.ax1 hd oT _ u⟩) =
        tau (a05 j u, s)) ∧
      (∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        D.graph (f (c j ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
          _root_.dO.ax1 hd oT _ u⟩)) =
        sigma (b3z L d 0 (N + 3) (a05 j u, s))) ∧
      (∀ j (p : m9 L d),
        (c j p : V2) ∈ old.pieces (if j = 0 then i else old.mate i) ↔ depth L p = 0) ∧
      (∀ j, (fun p : m9 L d => (c j p : V2)) '' {p | depth L p = 0} =
        old.pieces (if j = 0 then i else old.mate i)) ∧
      D2 ∩ f ⁻¹' (tau '' _root_.dO.aeU L d) = A 0 ∪ A 1 := by
  classical
  let _ : Fintype D.complex.faces := D.aJU.fintype
  obtain ⟨N, closing, sigma, hPL, himage, hK, aer, mJ, bQM, abD⟩ :=
    D.abjR lP P hP hPi hPs
  obtain ⟨n, Q, hQ, hQi, hQs⟩ := old.abjS P hP hPi hPs
  obtain ⟨A, c, bzc, hc, hA, hdis, hvalue, r7, agG, f9x, hpre⟩ :=
    D.abjV (by positivity : (0 : ℝ) < N + 3) hd oT
      sigma closing hPL hK abD n Q hQ hQi hQs aer mJ bQM
  have bPQ : ∀ x ∈ oN ×ˢ Icc (0 : ℝ) (N + 3),
      ∀ y ∈ oN ×ˢ Icc (0 : ℝ) (N + 3),
      sigma x = sigma y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = N + 3) ∨ (x.2 = N + 3 ∧ y.2 = 0)) := by
    intro x hx y hy
    rw [abD ⟨x, hx⟩ ⟨y, hy⟩]
    simp only [Subtype.ext_iff, Prod.ext_iff, egb,
      bzc, ↓reduceIte, one_mul, Prod.eta]
    simp [and_or_left, and_assoc, and_comm, and_left_comm, eq_comm]
  have hL : 0 < L := by linarith
  have hN : (0 : ℝ) < N + 3 := by positivity
  let sigma' := sigma ∘ b3z L d 0 (N + 3)
  let tau : C3 → X := (fun z => (D.inverse z : X)) ∘ sigma'
  have fLb : fF sigma' (_root_.dO.aeU L d) :=
    hPL.comp (mUX hL hd 0 (N + 3))
      (e25 hL hd hN)
  have b3r : MapsTo sigma' (_root_.dO.aeU L d) D.complex.space :=
    fun z hz => hK (e25 hL hd hN hz)
  have dhq : e5 e tau (_root_.dO.aeU L d) := by
    obtain ⟨J, hJ, hJs, hJa⟩ := fLb
    have hh := D.bbs.afH J hJ
      (show fF sigma' J.space from ⟨J, hJ, rfl, hJa⟩)
      (by simpa only [hJs] using b3r)
    simpa only [hJs] using hh
  have iVf : ∀ z ∈ _root_.dO.aeU L d, ∀ w ∈ _root_.dO.aeU L d,
      tau z = tau w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)) := by
    intro z hz w hw
    have heq : tau z = tau w ↔ sigma' z = sigma' w := by
      constructor
      · intro h
        exact (D.aTX _ (b3r hz)).symm.trans
          ((congrArg D.graph h).trans (D.aTX _ (b3r hw)))
      · exact congrArg (fun q => (D.inverse q : X))
    exact heq.trans (mUW hL hd hN sigma bPQ z hz w hw)
  have q9I : tau '' _root_.dO.aeU L d =
      (fun z => (D.inverse z : X)) ''
        (D.complex.ai9 (D.marks (.inr 2))).space := by
    change ((fun z => (D.inverse z : X)) ∘
      (sigma ∘ b3z L d 0 (N + 3))) '' _ = _
    rw [image_comp, image_comp, kjF hL hd hN, himage]
  have mX2 (j : Fin 2) (z : C3) (hz : z ∈ _root_.dO.aeU L d) :
      tau z ∈ f '' (D.source j.castSucc).space ↔
        z.1.2 = if j = 0 then z.1.1 else -z.1.1 := by
    exact (D.bRa (D.cWk j.castSucc) (sigma' z) (b3r hz)).symm.trans
      ((aer j ⟨_, e25 hL hd hN hz⟩).trans
        (abjM hL hd hN j z hz))
  have q9J (j : Fin 2) (z : C3) (hz : z ∈ _root_.dO.aeU L d) :
      tau z ∈ f '' (D.clips j.castSucc).space ↔
        z.1.2 = if j = 0 then z.1.1 else -z.1.1 := by
    apply Iff.trans _ (mX2 j z hz)
    constructor
    · rintro ⟨x, hx, hval⟩
      exact ⟨x, ((D.bbw j.castSucc).2.1.subset hx).1, hval⟩
    · rintro ⟨x, hx, hval⟩
      refine ⟨x, (D.bbw j.castSucc).2.1.symm.subset ⟨hx, ?_⟩, hval⟩
      change f x ∈ D.core
      exact hval.symm ▸ (D.inverse (sigma' z)).property
  refine ⟨N, sigma, tau, A, c, hPL, himage, hK, aer, mJ, bPQ, rfl, dhq,
    (fun z _ => lP (D.inverse (sigma' z)).property), iVf, q9I,
    mX2, q9J, hc, hA, hdis, hvalue, r7, ?_, ?_, hpre⟩
  · intro j p
    exact (hQs j) ▸ agG j p
  · intro j
    exact (f9x j).trans (hQs j)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
structure ax3 (E : Type*) [Qb E] [Qe ℝ E] where
  disk : Set E
  rim : Set E
  coordinate : Fin 2 → E → ℝ
  center : E
  endpoint : Fin 2 → Bool → E
  cV1 : c8 (ℝ × ℝ) disk rim
  a8N : ∀ j, Qj (coordinate j) disk
  iTp : ∀ j, c8 ℝ (disk ∩ {z | coordinate j z = 0})
    {endpoint j false, endpoint j true}
  cWd : ∀ j, center ∈ (disk ∩ {z | coordinate j z = 0}) \
    {endpoint j false, endpoint j true}
  iTq : ∀ j, rim ∩ {z | coordinate j z = 0} = {endpoint j false, endpoint j true}
  f9A : (disk ∩ {z | coordinate 0 z = 0}) ∩
    (disk ∩ {z | coordinate 1 z = 0}) = {center}
  dY9 : ∀ (j : Fin 2) (b : Bool), if b then 0 < coordinate j.rev (endpoint j b)
    else coordinate j.rev (endpoint j b) < 0
  iTr : ∀ j, disk ∩ {z | coordinate j z = 0} =
    segment ℝ center (endpoint j false) ∪ segment ℝ center (endpoint j true)
namespace ax3
variable {E : Type*} [Qb E] [Qe ℝ E] (J : ax3 E)
def axis (j : Fin 2) : Set E := J.disk ∩ {z | J.coordinate j z = 0}
def radius (j : Fin 2) (b : Bool) : Set E := segment ℝ J.center (J.endpoint j b)
def side (b : Bool) (v : ℝ) : Prop := if b then 0 ≤ v else v ≤ 0
def quarter (b c : Bool) : Set E :=
  {z | z ∈ J.disk ∧ side b (J.coordinate 0 z) ∧ side c (J.coordinate 1 z)}
theorem gat (j : Fin 2) (b : Bool) : J.endpoint j b ≠ J.center := by
  intro h
  apply (J.cWd j).2
  cases b
  · exact Or.inl h.symm
  · exact Or.inr h.symm
theorem mU9 (j : Fin 2) : J.endpoint j false ≠ J.endpoint j true := by
  intro h
  have hn := J.dY9 j false
  have hp := J.dY9 j true
  change J.coordinate j.rev (J.endpoint j false) < 0 at hn
  change 0 < J.coordinate j.rev (J.endpoint j true) at hp
  rw [h] at hn
  exact (not_lt_of_gt hp) hn
theorem dZa (j : Fin 2) (b : Bool) : J.radius j b ⊆ J.axis j := by
  rw [axis, J.iTr j]
  cases b
  · exact subset_union_left
  · exact subset_union_right
theorem kkL [FiniteDimensional ℝ E] (j : Fin 2) (b : Bool) :
    c8 ℝ (J.radius j b) {J.center, J.endpoint j b} := by
  have hb := (aa2 (show (0 : ℝ) < 1 from zero_lt_one)).affine_image
    (ContinuousAffineMap.lineMap J.center (J.endpoint j b))
    (AffineMap.lineMap_injective ℝ (J.gat j b).symm).injOn
  change c8 ℝ ((AffineMap.lineMap J.center (J.endpoint j b)) '' Icc (0 : ℝ) 1)
    ((AffineMap.lineMap J.center (J.endpoint j b)) '' ({0, 1} : Set ℝ)) at hb
  rw [← segment_eq_image_lineMap, image_pair, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] at hb
  exact hb
theorem center_zero (j : Fin 2) : J.coordinate j J.center = 0 :=
  (J.cWd j).1.2
theorem gav (j : Fin 2) (b : Bool) : J.endpoint j b ∈ J.rim := by
  apply ((J.iTq j).symm.subset ?_).1
  cases b <;> simp
theorem mX3 (j : Fin 2) (b : Bool) :
    J.radius j b ∩ {z | J.coordinate j.rev z = 0} ⊆ {J.center} := by
  intro z hz
  have hzj := J.dZa j b hz.1
  have q9N : z ∈ J.axis j.rev := ⟨hzj.1, hz.2⟩
  fin_cases j
  · exact J.f9A.subset ⟨hzj, q9N⟩
  · exact J.f9A.subset ⟨q9N, hzj⟩
theorem gaw [FiniteDimensional ℝ E] (j : Fin 2) (b : Bool) :
    ∀ z ∈ J.radius j b, side b (J.coordinate j.rev z) := by
  have hz : J.radius j b ∩ {z | J.coordinate j.rev z = 0} ⊆
      {J.center, J.endpoint j b} := fun z hz => Or.inl (J.mX3 j b hz)
  have hcont := (J.a8N j.rev).mono
    ((J.dZa j b).trans inter_subset_left)
  cases b
  · exact (J.kkL j false).eiE _ hcont hz
      ⟨J.endpoint j false, right_mem_segment ℝ _ _, J.dY9 j false⟩
  · exact (J.kkL j true).eDH _ hcont hz
      ⟨J.endpoint j true, right_mem_segment ℝ _ _, J.dY9 j true⟩
theorem iVc [FiniteDimensional ℝ E] (j : Fin 2) (b : Bool) :
    J.radius j b = J.axis j ∩ {z | side b (J.coordinate j.rev z)} := by
  apply Subset.antisymm
  · exact fun z hz => ⟨J.dZa j b hz, J.gaw j b z hz⟩
  · rintro z ⟨hz, hsign⟩
    rcases (J.iTr j).subset hz with hn | hp
    · cases b
      · exact hn
      · have he := J.mX3 j false
          ⟨hn, le_antisymm (J.gaw j false z hn) hsign⟩
        exact he.symm ▸ left_mem_segment ℝ _ _
    · cases b
      · have he := J.mX3 j true
          ⟨hp, le_antisymm hsign (J.gaw j true z hp)⟩
        exact he.symm ▸ left_mem_segment ℝ _ _
      · exact hp
theorem mXU [FiniteDimensional ℝ E] (j : Fin 2) (b : Bool) :
    J.radius j b ∩ J.rim = {J.endpoint j b} := by
  apply Subset.antisymm
  · rintro z ⟨hz, hzq⟩
    have rP := (J.iTq j).subset ⟨hzq, (J.dZa j b hz).2⟩
    rcases rP with hn | hp
    · cases b
      · exact hn
      · have hsign := J.gaw j true z hz
        rw [hn] at hsign
        exact (not_le_of_gt (J.dY9 j false) hsign).elim
    · cases b
      · have hsign := J.gaw j false z hz
        rw [hp] at hsign
        exact (not_le_of_gt (J.dY9 j true) hsign).elim
      · exact hp
  · rintro z rfl
    exact ⟨right_mem_segment ℝ _ _, J.gav j b⟩
theorem kkJ (b c : Bool) : J.radius 0 c ∩ J.radius 1 b = {J.center} := by
  apply Subset.antisymm
  · exact fun z hz => J.f9A.subset
      ⟨J.dZa 0 c hz.1, J.dZa 1 b hz.2⟩
  · rintro z rfl
    exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
end ax3
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex wZ
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 1 (1 / 8 : ℝ)
theorem aa3o
    {R S : Set V3} (hR : Qh R)
    (he : j3 (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) R)
    (hS : S ⊆ frontier R) (gamma : sphere (0 : V2) 1 ≃ₜ S) (kN : gamma.f8) :
    ∃ (T : Set V3) (c : Ann ≃ₜ T),
      Qh T ∧ T ⊆ frontier R ∧ S ⊆ T ∧
      c.f8 ∧ c.symm.f8 ∧
      (∀ p : Ann, (c p : V3) ∈ S ↔ depth 1 p = 0) ∧
      ∃ F O U : Set V3, IsOpen U ∧ S ⊆ U ∧ U ∩ frontier R ⊆ T ∧
        IsOpen O ∧ F = frontier R ∩ O ∧ S ⊆ F ∧ F ⊆ T ∧ F ⊆ frontier R ∧
        IsOpen ((Subtype.val : frontier R → V3) ⁻¹' F) ∧
        F = U ∩ ((fun p : Ann => (c p : V3)) ''
          {p | depth 1 p ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8 : ℝ)}) ∧
        ∀ x : T, (x : V3) ∈ F →
          depth 1 (c.symm x) ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8 : ℝ) := by
  classical
  obtain ⟨A, L, hA, hL, n, P, hAs, hLs, hLA, kL, hPi, _, hPv, _, hPf, en9⟩ :=
    aa8b hR he hS gamma kN
  let : Fintype A.faces := hA.fintype
  let : Fintype L.faces := hL.fintype
  obtain ⟨⟨D⟩, U, hU, hSU, hUT⟩ := en9
  obtain ⟨c, hc, hci, lP, _⟩ :=
    cEJ.aa8d hLA kL hPi hPv hPf D
  let T := (A.ai9 L).space
  have hTc : Qh T := (A.ai9 L).adC
    (A.kiK L)
  have hTB : T ⊆ frontier R := by
    intro x hx
    apply hAs.subset
    exact A.azA.aaN.subset
      (zV (A.bJ4 L) hx)
  have hST : S ⊆ T := hLs ▸ A.c4t hLA
  have cte (p : Ann) : (c p : V3) ∈ S ↔ depth 1 p = 0 := by
    rw [← hLs]
    exact lP p
  obtain ⟨F, O, hO, hFO, hSF, hFT, hFB, aRc, brA, ahb⟩ :=
    aa8n (by norm_num : (0 : ℝ) < 1 / 8)
      c hTB hST cte hU hSU hUT
  exact ⟨T, c, hTc, hTB, hST, hc, hci, cte, F, O, U, hU, hSU, hUT,
    hO, hFO, hSF, hFT, hFB, aRc, brA, ahb⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem Step.aa1t
    {M ι : Type*} [Qc M]
    {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
    {f : V2 → M} {r : M → ℝ} {C : Set M}
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {base : wS} {aEH : Subgroup (FundamentalGroup wS base)}
    (old : aSq t R wS base aEH) :
    ∃ new : aSq t R wS base aEH,
      Nonempty (anM s.charts
        (step.projection ∘ step.inclusion ∘ new.map) (s.projection ⁻¹' R)) := by
  classical
  let data := step.aa1u he hF hopen old
  obtain ⟨n, q, w, V, hV, hdis, _hpre, _hbranches⟩ := data.iQW
  let p := step.projection ∘ step.inclusion
  have repairs (k : Fin n) :
      ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (Small : Set t.Carrier),
        Qp (fun z : I × t.Carrier ↦ G z.1 z.2) ∧
        Qp (fun z : I × t.Carrier ↦ (G z.1).symm z.2) ∧
        (∀ x, G 0 x = x) ∧
        (∀ i j, (t.charts i).symm.trans
          ((G 1).toOpenPartialHomeomorph.trans (t.charts j)) ∈ jz V3) ∧
        (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
        (∀ u, (G u) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS) ∧
        (∀ u, EqOn (G u) id (p ⁻¹' V k)ᶜ) ∧
        Qh Small ∧ Small ⊆ p ⁻¹' V k ∧
        (∀ u, EqOn (G u) id (data.initial.map '' D2 \ Small)) ∧
        (q k : s.Carrier) ∈ p '' Small ∧
        ∀ x y : D2, x ≠ y →
          p (G 1 (data.initial.map x)) = p (G 1 (data.initial.map y)) →
          p (G 1 (data.initial.map x)) ∈ p '' (Small ∪ G 1 '' Small) →
          ∃ B : dYH s.charts p (G 1 ∘ data.initial.map)
            (s.projection ⁻¹' R) x y, B.chart.source ⊆ V k := by
    obtain ⟨eUR, hqV, _hcompactV, _hwindow, _hisolate, a, b, hab,
      hex, _ha, _hb, hvalue⟩ := hV k
    have hpair : p (data.initial.map a) = p (data.initial.map b) :=
      (data.e2e.subset (data.iQX.subset hex).1).2.2.1
    have haV : p (data.initial.map a) ∈ V k := by
      change step.projection (step.inclusion (data.initial.map a)) ∈ V k
      rw [hvalue]
      exact hqV
    rw [← hvalue]
    by_cases bG7 : (a : V2) ∈ Q2
    · exact data.aa1n he hF hopen a b hab bG7
        hpair (V k) eUR haV
    · exact data.mOY he hF hopen a b hab bG7
        hpair (V k) eUR haV
  choose G Small hG apS hzero hPL wD hmark hfix biS hSV aj9 hcenter cvy
    using repairs
  let l : List (Fin n) := List.ofFn id
  have hl : l.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have hmem (k : Fin n) : k ∈ l := by simp [l]
  have iO0 : Pairwise (fun k j ↦ Disjoint (V k) (V j)) :=
    fun k j hkj ↦ (hdis hkj).mono subset_closure subset_closure
  have hcover : ∀ z ∈ data.exceptional,
      p (data.initial.map z.1) ∈ ⋃ k ∈ l, p '' Small k := by
    intro z hz
    let point : (fun z : V2 × V2 ↦ p (data.initial.map z.1)) '' data.exceptional :=
      ⟨p (data.initial.map z.1), ⟨z, hz, rfl⟩⟩
    let k := q.symm point
    have hk : (q k : s.Carrier) = p (data.initial.map z.1) :=
      congrArg Subtype.val (q.apply_symm_apply point)
    exact mem_iUnion₂.mpr ⟨k, hmem k, hk ▸ hcenter k⟩
  obtain ⟨new, _eta, _hmap, _hvalues, _hbase, mD⟩ :=
    data.aa1v G hG hzero hPL wD hmark
      V hfix iO0 Small biS hSV aj9 l hl hcover (fun k _ ↦ cvy k)
  refine ⟨new, step.aa1w new ?_⟩
  intro x hx y hy hne hpair
  obtain ⟨B⟩ := mD ⟨x, hx⟩ ⟨y, hy⟩
    (fun h ↦ hne (congrArg Subtype.val h)) hpair
  exact ⟨B.window, B.chart, B.labels, B.point, B.source, B.compatible,
    B.blR, B.blS, B.region⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open dO
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aap2
    (P : Fin 3 → SimplicialComplex ℝ V3) (hP : ∀ i, (P i).faces.Finite)
    {m : ℕ} (L : Polygon V3 (m + 3)) (hL : L.vH)
    (hLi : Function.Injective L) (hPL : (P 2).space = L.boundary ℝ)
    {W : Set V3} (hW : IsOpen W) (hLW : L.boundary ℝ ⊆ W)
    (aZ6 : ∀ x ∈ W, x ∈ L.boundary ℝ ↔ x ∈ (P 0).space ∧ x ∈ (P 1).space)
    (abp : ∀ x ∈ L.boundary ℝ, ∃ B : Qa V3 V3,
      x ∈ B.source ∧ B ∈ jz V3 ∧
      ∀ (i : Fin 2) y, y ∈ B.source → (y ∈ (P i.castSucc).space ↔ B y i.castSucc = 0)) :
    ∃ (n : ℕ) (closing : Fin 2 → Bool) (sigma : C3 → V3),
      fF sigma (oN ×ˢ Icc (0 : ℝ) (n + 3)) ∧
      MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (n + 3)) W ∧
      L.boundary ℝ ⊆ interior (sigma '' (oN ×ˢ Icc (0 : ℝ) (n + 3))) ∧
      (∀ k (x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3))),
        sigma x ∈ (P k.castSucc).space ↔ (x : C3).1 ∈ alP k) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x ∈ L.boundary ℝ ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ ↦ sigma ((0, 0), t)) '' Icc (0 : ℝ) (n + 3) = L.boundary ℝ ∧
      ∀ x y : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x = sigma y ↔ x = y ∨
          ((x : C3).2 = 0 ∧ (y : C3).2 = n + 3 ∧
            bcX closing (x : C3).1 = (y : C3).1) ∨
          ((y : C3).2 = 0 ∧ (x : C3).2 = n + 3 ∧
            bcX closing (y : C3).1 = (x : C3).1) := by
  classical
  obtain ⟨N, M, n, p, hN, hLN, hNW, hM, hreg, hfr, afn, kct,
    hpi, hpv, hpf, joint, left, right, map, aap4, mEa,
    qNa, gJS, aap5, dHQ⟩ := aap6
      P hP L hL hLi hPL hW hLW aZ6 abp
  letI : Fintype N.faces := hN.fintype
  let t : Fin (n + 4) → ℝ := fun j ↦ j.val
  have ht : StrictMono t := fun _ _ h ↦ Nat.cast_lt.mpr h
  have hsucc (j : Fin (n + 2)) : finRotate (n + 3) j.castSucc = j.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    · rfl
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
  have aeH (j : Fin (n + 2)) : (finRotate (n + 3)).symm j.succ = j.castSucc :=
    (Equiv.symm_apply_eq _).mpr (hsucc j).symm
  have hlast : finRotate (n + 3) (Fin.last (n + 2)) = 0 := finRotate_last
  have fO : (finRotate (n + 3)).symm 0 = Fin.last (n + 2) :=
    (Equiv.symm_apply_eq _).mpr hlast.symm
  let B := fun j ↦ (N.m6 {p j}).space
  let J := fun j : Fin (n + 2) ↦
    (N.m6 {p j.castSucc, p (finRotate (n + 3) j.castSucc)}).space
  let bJ5 := (N.m6
    {p (Fin.last (n + 2)), p (finRotate (n + 3) (Fin.last (n + 2)))}).space
  obtain ⟨kS, lZ, _, _, acH, _, _, hcover⟩ :=
    N.gQ2 (M (.inr 2))
      (hM (.inr 2)).1 (hM (.inr 2)).2.2 p hpi hpv hpf
  have hmaps (j : Fin (n + 3)) :
      ∃ map' : ↥(oN ×ˢ Icc (t j.castSucc) (t j.succ)) ≃ₜ B j,
        map'.f8 ∧ ∀ x,
          (map' x : V3) = map j
            ⟨((x : C3).1, (x : C3).2 - (j.val : ℝ)), x.property.1,
              by
                have h0 := x.property.2.1
                have h1 := x.property.2.2
                simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h0 h1
                constructor <;> linarith⟩ := by
    obtain ⟨map', hm, hv⟩ :=
      kcu (map j) (mEa j) (j.val : ℝ)
    have hsource : oN ×ˢ Icc (j.val : ℝ) (j.val + 1) =
        oN ×ˢ Icc (t j.castSucc) (t j.succ) := by simp [t]
    let map'' := (Homeomorph.setCongr hsource.symm).trans
      (map'.trans (Homeomorph.setCongr rfl))
    refine ⟨map'', hm.setCongr hsource rfl, ?_⟩
    intro x
    exact hv ⟨x, hsource.symm ▸ x.property⟩
  choose maps e0h b3a using hmaps
  have j4 (j : Fin (n + 2)) (x : oN) :
      (maps j.castSucc ⟨(x, t j.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : V3) =
          joint j.castSucc (azU (right j.castSucc) x) := by
    rw [b3a]
    convert gJS j.castSucc x using 1
    norm_num [t, Nat.cast_add]
  have jG (j : Fin (n + 2)) (x : oN) :
      (maps j.succ ⟨(x, t j.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : V3) =
          joint j.castSucc (azU (left j.succ) x) := by
    rw [b3a]
    have h := qNa j.succ x
    rw [aeH] at h
    simpa only [t, Fin.val_castSucc, sub_self] using h
  have a1l (x : oN) :
      (maps 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by
          change (0 : ℕ) < 1; omega)).le⟩ : V3) =
        joint (Fin.last (n + 2)) (azU (left 0) x) := by
    rw [b3a]
    have h := qNa 0 x
    rw [fO] at h
    simpa only [t, Fin.val_zero, Nat.cast_zero, sub_self] using h
  have hlast' (x : oN) :
      (maps (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : V3) =
        joint (Fin.last (n + 2))
          (azU (right (Fin.last (n + 2))) x) := by
    rw [b3a]
    convert gJS (Fin.last (n + 2)) x using 1
    norm_num [t, Nat.cast_add]
  obtain ⟨frame, closing, sigma, hf0, hc, c4s, hval, himage, abD⟩ :=
    qNb t ht B J
      (fun j ↦ joint j.castSucc) (fun j ↦ aap4 j.castSucc) maps e0h
      (fun j ↦ right j.castSucc) (fun j ↦ left j.succ)
      (left 0) (right (Fin.last (n + 2))) (fun _ ↦ true)
      (by intro j; simpa only [J, B, hsucc] using kS j)
      j4 jG bJ5 (joint (Fin.last (n + 2)))
      (by simpa only [bJ5, B, hlast] using lZ) a1l hlast' acH
  have htime : t 0 = 0 ∧ t (Fin.last (n + 3)) = (n : ℝ) + 3 := by simp [t]
  have aqP (x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3))) :
      ∃ j : Fin (n + 3), (x : C3).2 ∈ Icc (t j.castSucc) (t j.succ) := by
    apply ht.monotone.bpv
    simpa only [htime.1, htime.2] using x.property.2
  have bgY : sigma '' (oN ×ˢ Icc (0 : ℝ) (n + 3)) =
      (N.ai9 (M (.inr 2))).space := by
    apply Eq.trans _ hcover
    simpa only [htime.1, htime.2] using himage
  have dsp : MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (n + 3)) N.space := by
    intro x hx
    have hsub := zV (N.bJ4 (M (.inr 2)))
      (bgY.subset (mem_image_of_mem sigma hx))
    exact N.azA.aaN ▸ hsub
  have blK (k : Fin 2) (x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3))) :
      sigma x ∈ (M (.inr k.castSucc)).space ↔ (x : C3).1 ∈ alP k := by
    obtain ⟨j, hj⟩ := aqP x
    let y : ↥(oN ×ˢ Icc (t j.castSucc) (t j.succ)) := ⟨x, x.property.1, hj⟩
    rw [hval j y, b3a]
    exact (aap5 j k _).symm.trans (mEb (frame j) k _)
  have mJ (x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3))) :
      sigma x ∈ (M (.inr 2)).space ↔ (x : C3).1 = (0, 0) := by
    obtain ⟨j, hj⟩ := aqP x
    let y : ↥(oN ×ˢ Icc (t j.castSucc) (t j.succ)) := ⟨x, x.property.1, hj⟩
    rw [hval j y, b3a, ← dHQ]
    change bcX (frame j) (x : C3).1 = (0, 0) ↔ _
    simpa only [e0i] using
      (bcX (frame j)).injective.eq_iff
        (a := (x : C3).1) (b := (0, 0))
  have aap7 : L.boundary ℝ ⊆ interior
      (sigma '' (oN ×ˢ Icc (0 : ℝ) (n + 3))) := by
    letI : Fintype (M (.inr 2)).faces := (hM (.inr 2)).2.1.fintype
    obtain ⟨U, hU, hAU, hUN⟩ := N.f5U (hM (.inr 2)).1
    have hsub : U ∩ interior N.space ⊆ sigma '' (oN ×ˢ Icc (0 : ℝ) (n + 3)) := by
      rw [bgY]
      exact fun _ hx => hUN ⟨hx.1, interior_subset hx.2⟩
    exact fun _ hx => (hU.inter isOpen_interior).subset_interior_iff.mpr hsub
      ⟨hAU (afn.symm ▸ hx), hLN hx⟩
  refine ⟨n, closing, sigma, ?_, fun x hx => hNW (dsp hx), aap7, ?_, ?_, ?_, ?_⟩
  · simpa only [htime.1, htime.2] using c4s
  · intro k x
    have h := blK k x
    rw [kct] at h
    exact (and_iff_right (dsp x.property)).symm.trans h
  · intro x
    simpa only [afn] using mJ x
  · letI : Fintype (M (.inr 2)).faces := (hM (.inr 2)).2.1.fintype
    rw [← afn]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (mJ ⟨((0, 0), t), axu 0 false
        (left_mem_segment ℝ _ _), ht⟩).mpr rfl
    · intro hz
      have hzN := N.c4t (hM (.inr 2)).1 hz
      obtain ⟨x, hx, rfl⟩ := bgY.symm.subset hzN
      have hx0 := (mJ ⟨x, hx⟩).mp hz
      exact ⟨x.2, hx.2, congrArg sigma (Prod.ext hx0.symm rfl)⟩
  · rw [htime.1, htime.2] at abD
    exact abD
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aavb
    {E X ι κ : Type*} [Qb E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qt E] [Qc X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {K N : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hNK : N ≤ K)
    (g : E → X) (hgc : Qj g K.space) (hgi : InjOn g K.space)
    {Z : Set X} (hZ : IsClosed Z)
    (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ N.space)
    (hSZ : Disjoint (⋃ i, S i) Z) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ i, ∀ a ∈ K.faces, a.card = 2 → apP e (S i) K g a)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (hmin : fs0 e S K g Z) :
    ∃ (dQ : X ≃ₜ X) (V : Set X),
      IsOpen V ∧ Z ∪ g '' K.vertices ⊆ V ∧ EqOn dQ id V ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s → g '' convexHull ℝ (a : Set E) ⊆ V) ∧
      (∀ i j, (e i).symm.trans (dQ.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (dQ.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (∀ i, oG e (dQ '' S i)) ∧
      (Pairwise fun i j => Disjoint (dQ '' S i) (dQ '' S j)) ∧
      Disjoint (dQ '' (⋃ i, S i)) (Z ∪ g '' K.vertices) ∧
      (∀ a ∈ K.faces, a.card ≤ 2 →
        (g '' convexHull ℝ (a : Set E)) ∩ (dQ '' (⋃ i, S i)) =
          (g '' convexHull ℝ (a : Set E)) ∩ (⋃ i, S i)) ∧
      (∀ a ∈ K.faces, a.card = 2 →
        ((dQ '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (a : Set E))).Finite) ∧
      (∀ i, ∀ a ∈ K.faces, a.card = 2 →
        apP e (dQ '' S i) K g a) ∧
      fs0 e (fun i => dQ '' S i) K g Z ∧
      b7G Q (dQ '' (⋃ i, S i)) g s A := by
  classical
  obtain ⟨G, dQ, hG, hGT, dtg, hinterior, ayC, aavc,
      aar, b28, bYB, mGd, gRt,
      e0R, ⟨V, hV, gRu, fs2, dtk⟩, bbo, aqe⟩ :=
    aavd
      S sS hdis he hK hNK g hgc hgi hZ hmark hSZ hSV hs hs3
      alO k9 Q hQ A hmap hA zero_lt_one
  have iHE (a : Finset E) (ha : a ∈ K.faces) (ha2 : a.card ≤ 2) :
      g '' convexHull ℝ (a : Set E) ⊆ V :=
    fs2 a ha (by omega) (by intro h; subst a; omega)
  have iNJ (i : κ) (a : Finset E) (ha : a ∈ K.faces) (ha2 : a.card = 2) :
      apP e (dQ '' S i) K g a := by
    apply (k9 i a ha ha2).eBn dQ hV.isClosed_compl
    · exact disjoint_left.mpr (fun x hx he => hx (iHE a ha ha2.le he))
    · simpa only [compl_compl] using dtk
  have mGe (a : Finset E) (ha : a ∈ K.faces) (ha2 : a.card = 2) :
      ((dQ '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (a : Set E))).Finite := by
    rw [inter_comm, e0R a ha ha2.le, inter_comm]
    exact alO a ha ha2
  have hcount :
      ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩ (dQ '' (⋃ i, S i))).ncard =
      ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩ (⋃ i, S i)).ncard := by
    congr 1
    rw [iUnion_inter, iUnion_inter]
    exact iUnion_congr (fun a => e0R a.1 a.2.1 a.2.2.le)
  have aave := hmin.aaur hcover dQ hV gRu dtk b28 bYB hcount
  obtain ⟨mGf, mGg, aavf, _⟩ := aavg
    S sS hdis hcover dQ b28 (disjoint_union_right.mpr ⟨hSZ, hSV⟩)
      (dtk.mono gRu)
  refine ⟨dQ, V, hV, gRu, dtk, fs2, b28, bYB,
    ⟨fun i => Classical.choice (mGf i)⟩, mGg, ?_, e0R, mGe,
    iNJ, aave, ?_⟩
  · simpa only [← image_iUnion] using aavf
  · have hTQ : convexHull ℝ (A '' (s : Set E)) ⊆ Q.target := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (A.toAffineMap.image_convexHull (s : Set E)).symm.subset hy
      change A x ∈ Q.target
      rw [← hA hx]
      exact Q.map_source (hmap hx)
    refine ⟨G, hG, (fun x hx => ⟨hGT hx, hTQ (hGT hx)⟩), dtg, aar,
      (fun v hv => hinterior v v.property hv), ayC, aavc, ?_, ?_⟩
    · intro w hw O hO hwO
      obtain ⟨B, hwB, hBO, hBw, aXD, aVs, hBS, hBT⟩ := bbo w hw O hO hwO
      exact ⟨B, hwB, hBO.trans inter_subset_left, hBw, aXD, aVs, hBS, hBT⟩
    · intro a has ha2 hret
      obtain ⟨H, C, U, x, y, hxy, hx, hy, hU, hC, hCU, hUZ, hUV, dHc,
          hHC, hHU, apQ, aNc, aeG, bqZ, hHZ, hHV, abZ, mDU,
          ahv, aavh⟩ := aqe a has ha2 hret
      let Theta := dQ.trans H.symm
      have mGh (B : Set X) : Theta '' B = H.symm '' (dQ '' B) := by
        rw [image_image]
        rfl
      obtain ⟨aavi, aavj⟩ := iNA e hcover dQ H.symm
        b28 bYB aNc apQ
      have aavk : Z ∪ g '' K.vertices ⊆ Cᶜ := by
        intro z hz hzC
        rcases hz with hz | hz
        · exact disjoint_left.mp hUZ (hCU hzC) hz
        · exact disjoint_left.mp hUV (hCU hzC) hz
      have auH : EqOn H.symm id Cᶜ := by
        intro z hz
        apply H.injective
        change H (H.symm z) = H z
        rw [H.apply_symm_apply, hHC z hz]
      obtain ⟨hVC, aavl, aavm, _⟩ := mF0
        dQ H.symm hV hC.isClosed.isOpen_compl gRu aavk dtk auH
      have aavn (b : Finset E) (hb : b ∈ K.faces) (hb2 : b.card = 2) :
          ((Theta '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (b : Set E))).Finite := by
        rw [mGh, inter_comm]
        by_cases hba : b = a
        · subst b
          rw [aeG]
          have hf := alO a hb hb2
          rw [inter_comm] at hf
          exact hf.sdiff
        · rw [abZ b hb hb2.le hba, inter_comm]
          exact alO b hb hb2
      have aavo (i : κ) (b : Finset E) (hb : b ∈ K.faces) (hb2 : b.card = 2) :
          apP e (Theta '' S i) K g b := by
        rw [mGh]
        exact aavh i b hb hb2
      exact aavp g Z hmin Theta
        (V ∩ Cᶜ) hVC aavl aavm aavi aavj aavn aavo
        (by simpa only [mGh] using ahv)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
theorem aaw6
    {X ι κ : Type*} [Qc X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    {n : ℕ} (L : Polygon V3 (n + 3)) (hLi : Function.Injective L)
    (hL : L.vH) {D : Set V3}
    (hD : c8 P2 D (L.boundary ℝ)) (hDQ : D ⊆ Q.target)
    (hcap : (Q.symm '' D) ∩ (⋃ j, S j) = Q.symm '' L.boundary ℝ)
    (i : κ) (egl : Q.symm '' L.boundary ℝ ⊆ S i)
    (bbo : ∀ w ∈ L.boundary ℝ, ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qa V3 P3,
        w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
        (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S i ↔ (B x).2 = 0) ∧
        ∀ x ∈ L.boundary ℝ ∩ B.source, (B x).1.1 = 0) :
    ∃ (m : ℕ) (R : Polygon V3 (m + 3)) (d₀ d₁ : Set V3),
      Function.Injective R ∧ R.vH ∧
      c8 P2 d₀ (R.boundary ℝ) ∧
      c8 P2 d₁ (R.boundary ℝ) ∧
      d₀ ∪ d₁ = sphere (0 : V3) 1 ∧ d₀ ∩ d₁ = R.boundary ℝ ∧
      ((sS i).map '' d₀) ∪ ((sS i).map '' d₁) = S i ∧
      ((sS i).map '' d₀) ∩ ((sS i).map '' d₁) = Q.symm '' L.boundary ℝ ∧
      ∃ (s₀ : oG e (((sS i).map '' d₀) ∪ (Q.symm '' D)))
        (s₁ : oG e (((sS i).map '' d₁) ∪ (Q.symm '' D))),
        EqOn s₀.map (sS i).map d₀ ∧ EqOn s₁.map (sS i).map d₁ ∧
        s₀.map '' d₁ = Q.symm '' D ∧ s₁.map '' d₀ = Q.symm '' D ∧
        ((((sS i).map '' d₀) ∪ (Q.symm '' D)) ∪
          (((sS i).map '' d₁) ∪ (Q.symm '' D)) = S i ∪ (Q.symm '' D)) ∧
        ((((sS i).map '' d₀) ∪ (Q.symm '' D)) ∩
          (((sS i).map '' d₁) ∪ (Q.symm '' D)) = Q.symm '' D) ∧
        ∀ j, j ≠ i →
          Disjoint (((sS i).map '' d₀) ∪ (Q.symm '' D)) (S j) ∧
          Disjoint (((sS i).map '' d₁) ∪ (Q.symm '' D)) (S j) := by
  classical
  obtain ⟨J, hJ, hDJ, hJQ⟩ :=
    SimplicialComplex.a3s hD.isCompact
      Q.open_target hDQ
  obtain ⟨M, hM, hMs, f6n, bYH, _⟩ :=
    f6k S sS hdis Q hQ J hJ hJQ
  apply aatO S sS hdis he hcover Q hQ
    J M hJ hJQ bYH L hLi hL hD hDJ hcap i egl
  intro w hw O hO hwO
  obtain ⟨B, hwB, hBO, hBw, hBS, hBL⟩ :=
    bbo w hw (O ∩ interior J.space) (hO.inter isOpen_interior)
      ⟨hwO, hDJ (hD.1 hw)⟩
  refine ⟨B, hwB, hBO.trans inter_subset_left, hBw, ?_, hBL⟩
  intro x hx
  exact (bYH x (interior_subset (hBO hx).2)).symm.trans (hBS x hx)
theorem aauQ
    {E X ι κ : Type*} [Qb E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qt E] [Qc X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (K N : SimplicialComplex ℝ E) (hNK : N ≤ K)
    (g : E → X) (hgi : InjOn g K.space)
    {Z : Set X} (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ N.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qa X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target)
    (ccT : Q.symm '' G.space = (⋃ i, S i) ∩
      (g '' convexHull ℝ (s : Set E)))
    (hSZ : Disjoint (⋃ i, S i) Z)
    (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite)
    (hinterior : ∀ v : G.vertices,
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (bbo : ∀ w ∈ G.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
      ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ B : Qa V3 P3,
          w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S i ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0)
    (agL : ∃ C : G.lJ.pZ.ConnectedComponent,
      C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
        intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) = ∅) :
    ∃ (C : G.lJ.pZ.ConnectedComponent)
      (n : ℕ) (L : Polygon V3 (n + 3)) (D : Set V3) (i : κ),
      Function.Injective L ∧ L.vH ∧
      L.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)) ∧
      c8 P2 D (L.boundary ℝ) ∧ Qh D ∧
      D ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) ∧
      D ∩ G.space = L.boundary ℝ ∧
      Qh (Q.symm '' D) ∧
      Q.symm '' D ⊆ g '' intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∧
      Disjoint (Q.symm '' D) Z ∧
      Disjoint (Q.symm '' D) (⋃ a ∈ K.faces, ⋃ (_ : a.card ≤ 2),
        g '' convexHull ℝ (a : Set E)) ∧
      (Q.symm '' D) ∩ (⋃ j, S j) = Q.symm '' L.boundary ℝ ∧
      Q.symm '' L.boundary ℝ ⊆ S i ∧
      (∀ j, Q.symm '' L.boundary ℝ ⊆ S j → j = i) ∧
    ∃ (m : ℕ) (R : Polygon V3 (m + 3)) (d₀ d₁ : Set V3),
      Function.Injective R ∧ R.vH ∧
      c8 P2 d₀ (R.boundary ℝ) ∧
      c8 P2 d₁ (R.boundary ℝ) ∧
      d₀ ∪ d₁ = sphere (0 : V3) 1 ∧ d₀ ∩ d₁ = R.boundary ℝ ∧
      ((sS i).map '' d₀) ∪ ((sS i).map '' d₁) = S i ∧
      ((sS i).map '' d₀) ∩ ((sS i).map '' d₁) = Q.symm '' L.boundary ℝ ∧
      ∃ (s₀ : oG e (((sS i).map '' d₀) ∪ (Q.symm '' D)))
        (s₁ : oG e (((sS i).map '' d₁) ∪ (Q.symm '' D))),
        EqOn s₀.map (sS i).map d₀ ∧ EqOn s₁.map (sS i).map d₁ ∧
        s₀.map '' d₁ = Q.symm '' D ∧ s₁.map '' d₀ = Q.symm '' D ∧
        ((((sS i).map '' d₀) ∪ (Q.symm '' D)) ∪
          (((sS i).map '' d₁) ∪ (Q.symm '' D)) = S i ∪ (Q.symm '' D)) ∧
        ((((sS i).map '' d₀) ∪ (Q.symm '' D)) ∩
          (((sS i).map '' d₁) ∪ (Q.symm '' D)) = Q.symm '' D) ∧
        ∀ j, j ≠ i →
          Disjoint (((sS i).map '' d₀) ∪ (Q.symm '' D)) (S j) ∧
          Disjoint (((sS i).map '' d₁) ∪ (Q.symm '' D)) (S j) := by
  classical
  obtain ⟨C, n, L, D, i, hLi, hL, hLC, hD, hcompact, hDT, hDG,
      qPg, mF2, hDZ, kdg, hcap, egl, kdh⟩ :=
    aaww S sS hdis K N hNK g hgi
      hmark hs hs3 Q A hmap hA G hG hGT ccT hSZ hdim hfinite
      hinterior ayC agL
  have hTQ : convexHull ℝ (A '' (s : Set E)) ⊆ Q.target := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := (A.toAffineMap.image_convexHull (s : Set E)).symm.subset hx
    change A u ∈ Q.target
    rw [← hA hu]
    exact Q.map_source (hmap hu)
  have hDQ : D ⊆ Q.target := (hDT.trans intrinsicInterior_subset).trans hTQ
  refine ⟨C, n, L, D, i, hLi, hL, hLC, hD, hcompact, hDT, hDG,
    qPg, mF2, hDZ, kdg, hcap, egl, kdh, ?_⟩
  apply aaw6 S sS hdis he hcover
    Q hQ L hLi hL hD hDQ hcap i egl
  intro w hw O hO hwO
  have hwD := hD.1 hw
  have hwG := (hDG.symm.subset hw).2
  obtain ⟨B, hwB, hBO, hBw, hB, aVs, hBS, hBT⟩ :=
    bbo w ⟨hwG, hDT hwD⟩ O hO hwO
  refine ⟨B, hwB, hBO, hBw, hBS, ?_⟩
  intro x hx
  exact (hBT x hx.2).mp (intrinsicInterior_subset (hDT (hD.1 hx.1)))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aatw
    {E X ι κ : Type*} [Qb E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qc X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hgc : Qj g K.space) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    {D r Z : Set X} (hZ : IsClosed Z) (hDZ : Disjoint D Z)
    (hDs : D ⊆ g '' intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hcap : D ∩ (⋃ j, S j) = r) (i : κ) (hri : r ⊆ S i)
    (Q : Qa X V3) (hDQ : D ⊆ Q.source) :
    ∃ O : Set X, IsOpen O ∧ D ⊆ O ∧ O ⊆ Q.source ∧ Disjoint O Z ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s →
        Disjoint O (g '' convexHull ℝ (a : Set E))) ∧
      ∀ j, j ≠ i → Disjoint O (S j) := by
  classical
  let bad : Set X := ⋃ a ∈ K.faces, ⋃ (_ : a.card ≤ 3), ⋃ (_ : a ≠ s),
    g '' convexHull ℝ (a : Set E)
  have hbad : IsClosed bad := hK.isClosed_biUnion fun a ha =>
    isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
      ((a.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
        (hgc.mono (K.convexHull_subset_space ha))).isClosed
  have aatx : Disjoint D bad := by
    apply disjoint_left.mpr
    intro x hxD hxb
    obtain ⟨u, hu, rfl⟩ := hDs hxD
    simp only [bad, mem_iUnion] at hxb
    obtain ⟨a, ha, hac, hane, v, hv, hvg⟩ := hxb
    have huv : v = u := hgi (K.convexHull_subset_space ha hv)
      (K.convexHull_subset_space hs (intrinsicInterior_subset hu)) hvg
    have hsa : s ⊆ a := K.aIr hs ha hu (huv ▸ hv)
    exact hane (Finset.eq_of_subset_of_card_le hsa (by omega)).symm
  let others : Set X := ⋃ j : {j : κ // j ≠ i}, S j.val
  have cUt : IsClosed others :=
    isClosed_iUnion_of_finite fun j : {j : κ // j ≠ i} => (sS j.val).isCompact.isClosed
  have aaty : Disjoint D others := by
    apply disjoint_left.mpr
    intro x hxD xQ
    obtain ⟨j, hxj⟩ := mem_iUnion.mp xQ
    have hxi := hri (hcap.subset ⟨hxD, (subset_iUnion S j.val) hxj⟩)
    exact disjoint_left.mp (hdis j.property) hxj hxi
  let O := Q.source ∩ (Z ∪ bad ∪ others)ᶜ
  refine ⟨O, Q.open_source.inter ((hZ.union hbad).union cUt).isOpen_compl,
    ?_, inter_subset_left, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨hDQ hx, ?_⟩
    rintro ((hz | hb) | ho)
    · exact disjoint_left.mp hDZ hx hz
    · exact disjoint_left.mp aatx hx hb
    · exact disjoint_left.mp aaty hx ho
  · exact disjoint_left.mpr (fun _ hx hz => hx.2 (Or.inl (Or.inl hz)))
  · intro a ha hac hane
    apply disjoint_left.mpr
    intro x hx hxa
    apply hx.2
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha,
      mem_iUnion.mpr ⟨hac, mem_iUnion.mpr ⟨hane, hxa⟩⟩⟩⟩))
  · intro j hji
    exact disjoint_left.mpr (fun _ hx hxj =>
      hx.2 (Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hxj⟩)))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
def a4S
    {E X : Type*} [Qb E] [Qe ℝ E] [Qc X]
    (Q : Qa X V3) (S : Set X) (g : E → X)
    (s : Finset E) (A : E →ᴬ[ℝ] V3) : Prop :=
  let T := convexHull ℝ (A '' (s : Set E))
  let t := g '' convexHull ℝ (s : Set E)
  ∃ G : SimplicialComplex ℝ V3,
    G.faces.Finite ∧ G.space ⊆ T ∩ Q.target ∧
    (∀ a ∈ G.faces, a.card ≤ 2) ∧ Q.symm '' G.space = S ∩ t ∧
    (∀ v : G.vertices, (v : V3) ∈ intrinsicInterior ℝ T →
      (G.lJ.pZ.neighborSet v).ncard = 2) ∧
    (∀ v : G.vertices, (v : V3) ∉ intrinsicInterior ℝ T →
      (G.lJ.pZ.neighborSet v).ncard = 1) ∧
    (G.space ∩ intrinsicFrontier ℝ T).Finite ∧
    (∀ w ∈ G.space ∩ intrinsicInterior ℝ T,
      ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ B : Qa V3 P3,
          w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ S ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, x ∈ T ↔ (B x).1.1 = 0) ∧
    (∀ a : Finset E, a ⊆ s → a.card = 2 →
      ¬ ∃ C : G.lJ.pZ.ConnectedComponent,
        (∃ v : C, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
        Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} ⊆
            convexHull ℝ (A '' (a : Set E))) ∧
    ∀ C : G.lJ.pZ.ConnectedComponent,
      (C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
        intrinsicFrontier ℝ T).Nonempty
theorem a4S.aatv
    {E X : Type*} [Qb E] [Qe ℝ E] [Qc X]
    {Q : Qa X V3} {S : Set X} {g : E → X}
    {s : Finset E} {A : E →ᴬ[ℝ] V3}
    (h : a4S Q S g s A) :
    b7G Q S g s A := by
  obtain ⟨G, hG, hGT, hGc, hp, hi, he, hf, hc, hr, _⟩ := h
  exact ⟨G, hG, hGT, hGc, hp, hi, he, hf, hc, hr⟩
theorem a4S.iM8
    {E X : Type*} [Qb E] [Qe ℝ E] [Qc X]
    {Q : Qa X V3} {S S' C : Set X} {g : E → X}
    {s : Finset E} {A : E →ᴬ[ℝ] V3}
    (h : a4S Q S g s A)
    (hC : IsClosed C) (hCt : Disjoint C (g '' convexHull ℝ (s : Set E)))
    (abY : S' \ C = S \ C) :
    a4S Q S' g s A := by
  obtain ⟨G, hG, hGT, hGc, hp, hi, he, hf, hc, hr, hfree⟩ := h
  obtain ⟨hp', hc'⟩ := qOI Q G
    (hGT.trans inter_subset_right) hp hC hCt abY hc
  exact ⟨G, hG, hGT, hGc, hp', hi, he, hf, hc', hr, hfree⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
open scoped BigOperators
namespace PoincareMT.aY.aeQ
theorem aaUg
    {E F ι κ : Type*}
    [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qe ℝ F] [FiniteDimensional ℝ F]
    [Finite ι] [Finite κ]
    (K : SimplicialComplex ℝ E) {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    {B S : Set F} (hB : c8 (Fin 3 → ℝ) B S)
    (A a : ι → Set F) (hA : ∀ i, c8 (ℝ × ℝ) (A i) (a i))
    (aSX : Pairwise fun i j => Disjoint (A i) (A j))
    (M r : κ → Set F) (hM : ∀ j, c8 (ℝ × ℝ) (M j) (r j))
    (L q : κ → Bool → Set F) (hL : ∀ j b, c8 ℝ (L j b) (q j b))
    (hLM : ∀ j b, L j b ⊆ M j) (cpg : ∀ j, Disjoint (L j false) (L j true))
    (kS : ∀ i, M i ∩ (⋃ j : {j // j ≠ i}, M j) = L i false ∪ L i true)
    (iP0 : ∀ i j k x, x ∈ M i → x ∈ M j → x ∈ M k → i = j ∨ i = k ∨ j = k)
    (hcover : S = (⋃ i, A i) ∪ (⋃ j, M j))
    (iP8 : ∀ i, A i ∩ (⋃ j, M j) ⊆ a i) : Nat.card ι = 2 := by
  classical
  let := Fintype.ofFinite ι
  have hAS (i : ι) : A i ⊆ S := fun x hx => hcover.symm.subset (Or.inl (mem_iUnion.mpr ⟨i,hx⟩))
  have hMS (j : κ) : M j ⊆ S := fun x hx => hcover.symm.subset (Or.inr (mem_iUnion.mpr ⟨j,hx⟩))
  have hcap := qX1 K ht ht4 hB A a hA hAS aSX
    (isClosed_iUnion_of_finite fun j => (hM j).isCompact.isClosed) hcover.subset iP8
  obtain ⟨_,J,_,_,hJ,hJs⟩ := hB.aN8
  obtain ⟨R₀,U,hR₀,dtQ,hUR₀,hUs,aaUk,b5p⟩ :=
    aaUc J hJ M r hM L q hL
      (fun j => (hMS j).trans hJs.symm.subset) hLM cpg kS iP0
  have hU : U.faces.Finite := hR₀.subset hUR₀
  choose P Q hP hPs hQ hQs using fun i => (hA i).aN8
  let N : (ι × Bool) ⊕ Unit → SimplicialComplex ℝ F :=
    Sum.elim (fun p => if p.2 then P p.1 else Q p.1) (fun _ => U)
  have hN (z : (ι × Bool) ⊕ Unit) : (N z).faces.Finite := by
    cases z with
    | inl p => cases p with | mk i b => cases b <;> first | exact hQ i | exact hP i
    | inr _ => exact hU
  have hNJ (z : (ι × Bool) ⊕ Unit) : (N z).space ⊆ J.space := by
    cases z with
    | inl p =>
      rcases p with ⟨i,b⟩
      cases b
      · exact (hQs i).subset.trans ((hA i).1.trans ((hAS i).trans hJs.symm.subset))
      · exact (hPs i).subset.trans ((hAS i).trans hJs.symm.subset)
    | inr _ => exact hUs.subset.trans ((iUnion_subset hMS).trans hJs.symm.subset)
  obtain ⟨R,C,hR,hRJ,hC⟩ := J.b27 hJ N hN hNJ
  let D (i : ι) := C (Sum.inl (i,true))
  let d (i : ι) := C (Sum.inl (i,false))
  let V := C (Sum.inr ())
  have hD (i : ι) : D i ≤ R := (hC (Sum.inl (i,true))).1
  have hd (i : ι) : d i ≤ R := (hC (Sum.inl (i,false))).1
  have hV : V ≤ R := (hC (Sum.inr ())).1
  have hDs (i : ι) : (D i).space = A i := (hC (Sum.inl (i,true))).2.1.trans (hPs i)
  have hds (i : ι) : (d i).space = a i := (hC (Sum.inl (i,false))).2.1.trans (hQs i)
  have hVs : V.space = ⋃ j, M j := (hC (Sum.inr ())).2.1.trans hUs
  have hRs : R.space = S := hRJ.aaN.trans hJs
  have gOQ := qX2 K ht ht4 hB R hR hRs
  have bWj : V.aiu = 0 :=
    (V.gS9 U (hR.subset hV) hU
      (fun s hs => gOQ.1 s (hV hs)) aaUk (hVs.trans hUs.symm)).trans b5p
  let G := SimplicialComplex.c4y D (fun i j s hs t ht =>
    R.inter_subset_convexHull (hD i hs) (hD j ht))
  have hG : G ≤ R := by
    intro s hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    exact hD i hi
  have aaUl : G.aiu = Nat.card ι := by
    rw [G.iP7 D (fun i => hR.subset (hD i)) rfl]
    · have hc (i : ι) : (D i).aiu = 1 :=
        (gS7 (hA i) (by simp [Module.finrank_prod])
          (D i) (hR.subset (hD i)) (hDs i)).2
      simp [hc,Nat.card_eq_fintype_card]
    · intro i j hij
      simpa only [hDs] using aSX hij
  have hpoint (T : SimplicialComplex ℝ F) {s : Finset F} (hs : s ∈ T.faces) :
      (intrinsicInterior ℝ (convexHull ℝ (s : Set F))).Nonempty := by
    obtain ⟨v,hv⟩ := T.nonempty_of_mem_faces hs
    exact (show (convexHull ℝ (s : Set F)).Nonempty from
      ⟨v,subset_convexHull ℝ _ hv⟩).intrinsicInterior (convex_convexHull ℝ _)
  have q7 : R.faces = G.faces ∪ V.faces := by
    apply Subset.antisymm
    · intro s hs
      obtain ⟨x,hx⟩ := hpoint R hs
      have hxS := hRs.subset (R.convexHull_subset_space hs (intrinsicInterior_subset hx))
      rcases hcover.subset hxS with hxA | hxM
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hxA
        exact Or.inl (mem_iUnion.mpr ⟨i,R.bNj
          (D i) (hD i) hs hx ((hDs i).symm.subset hi)⟩)
      · exact Or.inr (R.bNj V hV hs hx (hVs.symm.subset hxM))
    · exact union_subset hG hV
  have hdD (i : ι) : d i ≤ D i := R.bYR _ _ (hd i) (hD i)
    ((hds i).subset.trans ((hA i).1.trans (hDs i).symm.subset))
  have hdV (i : ι) : d i ≤ V := R.bYR _ _ (hd i) hV
    ((hds i).subset.trans (fun x hx => hVs.symm.subset (((hcap i).symm.subset hx).2)))
  have hinter : (G ⊓ V).faces = ⋃ i, (d i).faces := by
    apply Subset.antisymm
    · intro s hs
      change s ∈ G.faces ∧ s ∈ V.faces at hs
      obtain ⟨i,hi⟩ := mem_iUnion.mp hs.1
      obtain ⟨x,hx⟩ := hpoint V hs.2
      have hxa := (hcap i).subset ⟨(hDs i).subset
        ((D i).convexHull_subset_space hi (intrinsicInterior_subset hx)),
        hVs.subset (V.convexHull_subset_space hs.2 (intrinsicInterior_subset hx))⟩
      exact mem_iUnion.mpr ⟨i,R.bNj (d i) (hd i)
        (hV hs.2) hx ((hds i).symm.subset hxa)⟩
    · intro s hs
      obtain ⟨i,hi⟩ := mem_iUnion.mp hs
      exact ⟨mem_iUnion.mpr ⟨i,hdD i hi⟩,hdV i hi⟩
  have hzero : (G ⊓ V).aiu = 0 := by
    rw [(G ⊓ V).iP7 d (fun i => hR.subset (hd i)) hinter]
    · exact Finset.sum_eq_zero (fun i _ => aaUi (hA i)
        (d i) (hR.subset (hd i)) (hds i))
    · intro i j hij
      rw [hds,hds]
      exact (aSX hij).mono (hA i).1 (hA j).1
  have atM := G.dgO V R (hR.subset hG) (hR.subset hV) q7
  rw [gOQ.2,aaUl,bWj,hzero] at atM
  omega
end PoincareMT.aY.aeQ
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem rpP
    {E : Type*} [Qc E] {S : Set E} {r : ℝ}
    (psi : C(H0, H0)) (c : E × ℝ → X0)
    (hi : Topology.IsEmbedding (fun z : S ×ˢ Icc (-r) r => c z))
    (hopen : IsOpen (c '' (S ×ˢ Ioo (-r) r)))
    (g : C(S, C0 × C0)) (hg : IsCoveringMap g)
    (theta : C0) {sigma : ℝ} (oO : sigma ≠ 0)
    (ad7 : ∀ x : S, ∀ t ∈ Icc (-r) r,
      Q0 (q5 psi (c (x, t))) =
        (g x, theta + ((sigma * t : ℝ) : C0))) :
    IsLocalHomeomorphOn (q5 psi) (c '' (S ×ˢ Ioo (-r) r)) :=
  dKg.acGZ p Q0 c hi hopen
    (q5 psi) g hg theta oO ad7
theorem aa8.rpN
    {E ι κ : Type*} [Qb E] [Qe ℝ E]
    [FiniteDimensional ℝ E]
    {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {r : ℝ} (hr : 0 < r) (c : E × ℝ → X0)
    (hc : e5 e c (J.space ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : J.space ×ˢ Icc (-r) r => c z))
    (hopen : ∀ eps : ℝ, 0 < eps → eps ≤ r → IsOpen (c '' (J.space ×ˢ Ioo (-eps) eps)))
    (theta : C0) (sigma : ℝ) (oO : sigma ≠ 0)
    (ad7 : ∀ x : J.space, ∀ t ∈ Icc (-r) r,
      Q0 (q5 phi (c (x, t))) =
        ((Q0 (q5 phi (c (x, 0)))).1, theta + ((sigma * t : ℝ) : C0)))
    (g : C(J.space, C0 × C0)) (hg : IsCoveringMap g)
    (H : (e4V phi J hr c hc).Homotopy g)
    (abw : e5 d (cM1 J g theta) J.space) :
    ∃ (psi : C(H0, H0)) (C : Set X0),
      Qh C ∧ C ⊆ c '' (J.space ×ˢ Ioo (-(r / 2)) (r / 2)) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      Nonempty (phi.HomotopyRel psi (afz '' C)ᶜ) ∧
      rG psi = rG phi ∧
      (∀ x, x ∉ C → q5 psi x = q5 phi x) ∧
      (∀ x : J.space, ∀ t ∈ Icc (-(r / 4)) (r / 4),
        Q0 (q5 psi (c (x, t))) = (g x, theta + ((sigma * t : ℝ) : C0))) ∧
      IsLocalHomeomorphOn (q5 psi)
        (c '' (J.space ×ˢ Ioo (-(r / 4)) (r / 4))) ∧
      IsLocalHomeomorphOn (q5 psi) (c '' (J.space ×ˢ ({0} : Set ℝ))) := by
  obtain ⟨psi, C, hC, hCU, aad, aXE, auY, acG0, hnormal, nT, hnew⟩ :=
    jw.abZ3 hd F J hJ hr c hc hi
      (hopen (r / 2) (by positivity) (by linarith)) theta sigma ad7 g H abw
  have hsub : J.space ×ˢ Icc (-(r / 4)) (r / 4) ⊆ J.space ×ˢ Icc (-r) r := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hx, by dsimp only at ht ⊢; constructor <;> linarith [ht.1, ht.2]⟩
  have hlocal := rpP
    (r := r / 4) psi c
    (hi.comp (Topology.IsEmbedding.inclusion hsub))
    (hopen (r / 4) (by positivity) (by linarith)) g hg theta oO hnew
  refine ⟨psi, C, hC, hCU, aad, aXE, auY, acG0, hnormal, nT, hnew, hlocal,
    hlocal.mono (image_mono ?_)⟩
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have ht0 : t = 0 := ht
  subst t
  exact ⟨hx, by constructor <;> linarith⟩
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dKg
variable {E ι : Type*} [Qb E] [Qe ℝ E] [Finite ι]
  (J : SimplicialComplex ℝ E) (K : ι → SimplicialComplex ℝ E)
  (hcover : (⋃ i, (K i).space) = J.space)
  (hK : ∀ i, (K i).faces.Finite)
  (hdisjoint : Pairwise fun i j => Disjoint (K i).space (K j).space)
include hK hdisjoint
theorem acGL
    {Y : Type*} [Qc Y] (f : C(J.space, Y))
    (hf : ∀ x, Function.Injective (FundamentalGroup.map f x))
    (i : ι) (x : (K i).space) :
    Function.Injective
      (FundamentalGroup.map (f.comp (diq J K hcover i)) x) := by
  let S : ι → Set J.space := fun j => Subtype.val ⁻¹' (K j).space
  have aNE (j : ι) : IsClosed (S j) :=
    (K j).adC (hK j) |>.isClosed.preimage continuous_subtype_val
  have dZS : Pairwise fun j k => Disjoint (S j) (S k) := by
    intro j k hjk
    exact (hdisjoint hjk).preimage Subtype.val
  have cwA : (⋃ j, S j) = univ := by
    apply eq_univ_of_forall
    intro y
    have hy : (y : E) ∈ ⋃ j, (K j).space := hcover.symm ▸ y.property
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨j, hj⟩
  let e : (K i).space ≃ₜ S i :=
    { toFun := fun y => ⟨diq J K hcover i y, y.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  change Function.Injective
    (FundamentalGroup.map ((f.restrict (S i)).comp ⟨e, e.continuous⟩) x)
  rw [FundamentalGroup.map_comp]
  exact (acGM S aNE dZS cwA f hf i (e x)).comp
    (FundamentalGroup.dgG e.toHomotopyEquiv x).1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
theorem ab2X [FiniteDimensional ℝ E]
    (hJ : J.faces.Finite)
    {κ : Type*} {d : κ → Qa X0 (Fin 3 → ℝ)}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (theta : C0) (f : C(J.space, C0 × C0))
    (hf : ∀ x, Function.Injective (FundamentalGroup.map f x))
    (h : ∀ i, (C0 × C0) ≃ₜ (K i).space)
    (u7 : ∀ i, e5 d
      (cM1 (K i) ⟨(h i).symm, (h i).symm.continuous⟩ theta)
      (K i).space) :
    ∃ (A : ι → Matrix (Fin 2) (Fin 2) ℤ) (G : C(J.space, C0 × C0)),
      (∀ i, (A i).det ≠ 0) ∧ IsCoveringMap G ∧
      (∀ i (x : (K i).space), G (diq J K hcover i x) =
        buA.cFm (4 * (16 : ℝ)) (A i)
          (f (diq J K hcover i (h i 0))) ((h i).symm x)) ∧
      Nonempty (f.Homotopy G) ∧
      e5 d (cM1 J G theta) J.space := by
  classical
  have hex (i : ι) : ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (g : C((K i).space, C0 × C0)),
      A.det ≠ 0 ∧ IsCoveringMap g ∧
      (∀ x, g x = buA.cFm (4 * (16 : ℝ)) A
        (f (diq J K hcover i (h i 0))) ((h i).symm x)) ∧
      Nonempty ((f.comp (diq J K hcover i)).HomotopyRel g {h i 0}) ∧
      e5 d (cM1 (K i) g theta) (K i).space :=
    acGN hd (K i) (h i) theta
      (f.comp (diq J K hcover i))
      (acGL J K hcover hK hdisjoint f hf i (h i 0))
      (u7 i)
  choose A g hA hg oA H hPL using hex
  obtain ⟨G, hG, anu, axV, L, _⟩ :=
    acGO J K hcover hJ hK hdisjoint d theta f g hg
      (fun i => (H i).some.toHomotopy) hPL
  refine ⟨A, G, hA, hG, ?_, ⟨L⟩, anu⟩
  intro i x
  exact (axV i x).trans (oA i x)
end PoincareMT.aY.dKg
end
section
open Set Metric Geometry
open scoped BigOperators
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
open Classical in
theorem ab1U
    {aJl c5K X ι : Type*}
    [Qb aJl] [Qe ℝ aJl] [FiniteDimensional ℝ aJl]
    [Qb c5K] [Qe ℝ c5K] [FiniteDimensional ℝ c5K]
    [Qt aJl] [Qt c5K]
    [Qc X] [T2Space X]
    {e : ι → Qa X V3} {L U F anW N : Set X} {j : V2 → X}
    (P : uY e L j) (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (ahi : IsOpen ((Subtype.val : frontier L → X) ⁻¹'
      (P.map '' (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))))
    (hnew : anW = (F \ P.acw) ∪ P.agy)
    (hN : j3 e N) (hNc : Qh N) (aor : F ∪ P.wR ⊆ N)
    (rim : C(Q, F)) (lW : ∀ u : Q, (rim u : X) = j u)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1)
    (aEh : SimplicialComplex ℝ aJl) (a2m : SimplicialComplex ℝ c5K)
    (duX : aEh.faces.Finite) (iXJ : a2m.faces.Finite)
    (duY : ∀ s ∈ aEh.faces, s.card ≤ 3)
    (gbh : ∀ s ∈ a2m.faces, s.card ≤ 3)
    {n m : ℕ}
    (beH : Fin n ↪ aEh.lJ.pZ.ConnectedComponent)
    (cjh : Fin m ↪ a2m.lJ.pZ.ConnectedComponent)
    (gold : aJl → X) (cWt : c5K → X)
    (bMI : e5 e gold aEh.space) (duZ : InjOn gold aEh.space)
    (eIG : e5 e cWt a2m.space) (iWh : InjOn cWt a2m.space)
    (S : Fin n → Set X) (T : Fin m → Set X)
    (dbh : ∀ i, S i = gold '' (aEh.abX (beH i)).space)
    (bL2 : ∀ k, T k = cWt '' (a2m.abX (cjh k)).space)
    (hScompact : ∀ i, Qh (S i)) (b6w : ∀ i, IsConnected (S i))
    (cwA : (⋃ i, S i) = F)
    (gbC : ∀ i, ∀ x ∈ S i, connectedComponentIn F x = S i)
    (dZS : Pairwise fun i k => Disjoint (S i) (S k))
    (ctR : ∀ k, Qh (T k)) (cYL : ∀ k, IsConnected (T k))
    (bdn : (⋃ k, T k) = anW)
    (e37 : ∀ k, ∀ x ∈ T k, connectedComponentIn anW x = T k)
    (dWq : Pairwise fun k l => Disjoint (T k) (T l))
    (e4c : X → c5K)
    (m2n : ∀ i, k7 (e4c ∘ (e i).symm) (e i).target)
    (m2o : InjOn e4c anW)
    (m2p : ∀ z ∈ a2m.space, e4c (cWt z) = z)
    (dh3 : Fin n → ℕ) (cFc : Fin m → ℕ)
    (rqp : ∀ i, (aEh.abX (beH i)).aiu =
      2 - (dh3 i : ℤ))
    (rqq : ∀ k, (a2m.abX (cjh k)).aiu =
      2 - (cFc k : ℤ))
    (m2q : ∀ k, cFc k = 0 → Nonempty (oG e (T k))) :
    (∑ k, (cFc k - 1)) < ∑ i, (dh3 i - 1) := by
  let Old := fun i => aEh.abX (beH i)
  let New := fun k => a2m.abX (cjh k)
  have aFd (i) : (Old i).faces.Finite := duX.subset (aEh.aqj _)
  have hNew (k) : (New k).faces.Finite := iXJ.subset (a2m.aqj _)
  have iXK (i) : (Old i).space ⊆ aEh.space :=
    SimplicialComplex.zV (aEh.aqj _)
  have m2r (k) : (New k).space ⊆ a2m.space :=
    SimplicialComplex.zV (a2m.aqj _)
  have iXL (i) : e5 e gold (Old i).space :=
    bMI.restrict_finite (Old i) (aFd i) (iXK i)
  have dhE : (⋃ i, gold '' (Old i).space) = F := by
    simpa only [dbh] using cwA
  have m2s : (⋃ k, cWt '' (New k).space) = anW := by
    simpa only [bL2] using bdn
  have hF : Qh F := cwA ▸ isCompact_iUnion hScompact
  have iXM : anW ⊆ N := by
    rw [hnew]
    rintro x (hx | hx)
    · exact aor (Or.inl hx.1)
    · exact aor (Or.inr (P.b7y hx))
  have bfc (k) : T k ⊆ anW := fun _ hx => bdn.subset (mem_iUnion.mpr ⟨k, hx⟩)
  obtain ⟨s, phi, m2t, m2u, hc, hi, hpl,
    ab1V, ab1W, ab1X, ab1Y, aCz⟩ :=
    P.rf5 hF j8 cQ ahi hN hNc aor
      Old gold aFd iXL dhE
  have m2v := m2m
    aEh duX duY beH gold bMI duZ dhE phi
      (hi.mono (subset_union_left.trans aor)) hpl m2t ab1V ab1X
  have m2w := m2m
    a2m iXJ gbh cjh cWt eIG iWh m2s phi
      (hi.mono iXM) hpl m2u ab1W
      (ab1Y.trans (congrArg (fun Z => phi '' Z) hnew.symm))
  obtain ⟨c, q, same, _, _, _, hcap, _, _, _, aap⟩ :=
    P.rfK j8 cQ hnew S T
      hScompact b6w cwA gbC dZS
      ctR cYL bdn e37 dWq
  have dJC (i : {i : Fin n // i ≠ c}) : dh3 i = cFc (same i) := by
    have h := km2 (Old i) (New (same i))
      (aFd i) (hNew (same i))
      (fun t ht => duY t (aEh.aqj _ ht))
      (fun t ht => gbh t (a2m.aqj _ ht))
      gold cWt e4c (iXL i) (duZ.mono (iXK i))
      (dbh i).symm ((bL2 (same i)).symm.trans (aap i).symm)
      m2n (m2o.mono ((aap i).subset.trans (bfc (same i))))
      (fun z hz => m2p z (m2r (same i) hz))
    rw [rqp, rqq] at h
    omega
  have mo (hne : q false ≠ q true) (b : Bool) : 0 < cFc (q b) := by
    have hne' : q b ≠ q (!b) := by
      cases b with
      | false => exact hne
      | true => exact Ne.symm hne
    have atY := (dWq hne').mono_right (hcap (!b))
    have iXN := P.rfM j8 cQ hnew
      (bfc (q b)) (e37 (q b)) b (hcap b) atY rim lW anv
      phi hc (hi.mono ((bfc (q b)).trans iXM)) hpl
    exact Nat.pos_of_ne_zero (fun hz => iXN (m2q (q b) hz))
  apply ab1Z dh3 cFc c q same dJC mo
  simpa only [m2v, m2w, rqp, rqq] using aCz
theorem kpB
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {L U F anW N fym cWU : Set X} {j : V2 → X}
    (P : uY e L j) (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (ahi : IsOpen ((Subtype.val : frontier L → X) ⁻¹'
      (P.map '' (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))))
    (hnew : anW = (F \ P.acw) ∪ P.agy)
    (hN : j3 e N) (hNc : Qh N) (aor : F ∪ P.wR ⊆ N)
    (bRb : anW ⊆ cWU)
    (rim : C(Q, F)) (lW : ∀ u : Q, (rim u : X) = j u)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1)
    (a8r : arQ e fym F)
    (aLy : arQ e cWU anW) :
    aLy.complexity < a8r.complexity := by
  classical
  exact P.ab1U j8 cQ ahi hnew hN hNc aor
    rim lW anv a8r.complex aLy.complex
    a8r.finite aLy.finite a8r.dimension aLy.dimension
    a8r.pick aLy.pick a8r.map aLy.map
    a8r.pl a8r.injective aLy.pl aLy.injective
    a8r.components aLy.components a8r.images aLy.images
    (fun i => (a8r.component i).1) (fun i => (a8r.component i).2.1)
    a8r.cover (fun i => (a8r.component i).2.2.2) a8r.disjoint
    (fun k => (aLy.component k).1) (fun k => (aLy.component k).2.1)
    aLy.cover (fun k => (aLy.component k).2.2.2) aLy.disjoint
    aLy.coordinates aLy.c4K (aLy.cwB.mono bRb)
    aLy.inverse a8r.residual aLy.residual a8r.euler aLy.euler
    aLy.kpL
end PoincareMT.aY.uY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
noncomputable def cxn (phi : C(H0, H0)) (S : Set X0) :
    C(S, C0 × C0) :=
  ⟨fun z => (Q0 (q5 phi z)).1, by fun_prop⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance cp3 : Fact (0 < p) := ⟨by norm_num⟩
theorem ab8k
    {ι : Type*} {e : ι → Qa X0 V3} {D S : Set X0}
    (b : adW e D S) (u : C(D, X0))
    (boundary : C({x : D | (x : X0) ∈ S}, ℝ))
    (fq : ∀ x : {x : D | (x : X0) ∈ S},
      (boundary x : C0) = (Q0 (u x)).1.2)
    (lower upper : ℝ) (horder : lower ≤ upper)
    (cFa : ∀ x, boundary x ∈ Icc lower upper) :
    ∃ (v : C(D, X0)) (T : u.HomotopyRel v {x : D | (x : X0) ∈ S}),
      (∀ (t : unitInterval) (x : D),
        (Q0 (T (t, x))).1.1 = (Q0 (u x)).1.1 ∧ (Q0 (T (t, x))).2 = (Q0 (u x)).2) ∧
      (∀ x : D, v x = u x ∨ v x = c54 lower (u x) ∨
        v x = c54 upper (u x)) ∧
      ∀ x : D, (Q0 (v x)).1.2 ∈ AddCircle.nV p lower upper := by
  let : ContractibleSpace D := b.contractibleSpace
  let : LocallyPathConnectedSpace (closedBall (0 : V3) 1) :=
    (convex_closedBall (0 : V3) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace D :=
    b.parametrization.symm.isOpenEmbedding.locallyPathConnectedSpace
  let q : C(D, C0) := ⟨fun x => (Q0 (u x)).1.2,
    ((Q0).continuous.comp u.continuous).fst.snd⟩
  obtain ⟨lift, endpoint, W, hlift, _, ao4, hrange, _⟩ :=
    AddCircle.m8Q p q
      b.kpp boundary fq lower upper horder cFa
  let v : C(D, X0) := ⟨fun x => (Q0).symm (((Q0 (u x)).1.1, endpoint x), (Q0 (u x)).2),
    (Q0).symm.continuous.comp
      ((((Q0).continuous.comp u.continuous).fst.fst.prodMk endpoint.continuous).prodMk
        ((Q0).continuous.comp u.continuous).snd)⟩
  let T : u.HomotopyRel v {x : D | (x : X0) ∈ S} := {
    toFun := fun z => (Q0).symm (((Q0 (u z.2)).1.1, W z), (Q0 (u z.2)).2)
    continuous_toFun := (Q0).symm.continuous.comp
      ((((Q0).continuous.comp (u.continuous.comp continuous_snd)).fst.fst.prodMk
        W.continuous_toFun).prodMk
          ((Q0).continuous.comp (u.continuous.comp continuous_snd)).snd)
    map_zero_left := by
      intro x
      rw [W.apply_zero]
      exact (Q0).symm_apply_apply (u x)
    map_one_left := by intro x; rw [W.apply_one]; rfl
    prop' := by
      intro t x hx
      change (Q0).symm (((Q0 (u x)).1.1, W (t, x)), (Q0 (u x)).2) = u x
      rw [W.eq_fst t hx]
      exact (Q0).symm_apply_apply (u x) }
  have hv (x : D) : Q0 (v x) = (((Q0 (u x)).1.1, endpoint x), (Q0 (u x)).2) :=
    (Q0).apply_symm_apply _
  refine ⟨v, T, ?_, ?_, ?_⟩
  · intro t x
    change (Q0 ((Q0).symm (((Q0 (u x)).1.1, W (t, x)), (Q0 (u x)).2))).1.1 = _ ∧
      (Q0 ((Q0).symm (((Q0 (u x)).1.1, W (t, x)), (Q0 (u x)).2))).2 = _
    rw [(Q0).apply_symm_apply]
    exact ⟨rfl, rfl⟩
  · intro x
    by_cases nW : lift x ≤ lower
    · right; left
      apply (Q0).injective
      rw [hv, i1j, ao4,
        projIcc_of_le_left horder nW]
    · by_cases apz : upper ≤ lift x
      · right; right
        apply (Q0).injective
        rw [hv, i1j, ao4,
          projIcc_of_right_le horder apz]
      · left
        apply (Q0).injective
        rw [hv, ao4, projIcc_of_mem horder
          ⟨(lt_of_not_ge nW).le, (lt_of_not_ge apz).le⟩, hlift]
        rfl
  · intro x
    rw [hv]
    exact hrange ⟨x, rfl⟩
theorem ab8l
    {ι : Type*} {e : ι → Qa X0 V3} {D S : Set X0}
    (b : adW e D S) (f : C(X0, X0))
    (boundary : C({x : D | (x : X0) ∈ S}, ℝ))
    (fq : ∀ x : {x : D | (x : X0) ∈ S},
      (boundary x : C0) = (Q0 (f x)).1.2)
    (lower upper : ℝ) (horder : lower ≤ upper)
    (cFa : ∀ x, boundary x ∈ Icc lower upper) :
    ∃ (g : C(X0, X0)) (T : f.HomotopyRel g (interior D)ᶜ),
      (∀ (t : unitInterval) (x : X0),
        (Q0 (T (t, x))).1.1 = (Q0 (f x)).1.1 ∧ (Q0 (T (t, x))).2 = (Q0 (f x)).2) ∧
      (∀ x : X0, g x = f x ∨ g x = c54 lower (f x) ∨
        g x = c54 upper (f x)) ∧
      ∀ x ∈ D, (Q0 (g x)).1.2 ∈ AddCircle.nV p lower upper := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let u : C(D, X0) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨v, W, dEW, iZO, e4P⟩ :=
    ab8k b u boundary fq
      lower upper horder cFa
  let outer : C(unitInterval × X0, X0) := f.comp ⟨Prod.snd, continuous_snd⟩
  obtain ⟨G, aWl, anQ⟩ := ContinuousMap.e4J
    b.isCompact.isClosed W.toHomotopy.toContinuousMap outer (by
      intro t x hx
      have hxS : (x : X0) ∈ S := by rwa [b.frontier_eq] at hx
      exact W.eq_fst t hxS)
  let g : C(X0, X0) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hzero (x : X0) : G (0, x) = f x := by
    by_cases hx : x ∈ D
    · exact (aWl 0 ⟨x, hx⟩).trans (W.apply_zero ⟨x, hx⟩)
    · exact anQ 0 x (fun h => hx (interior_subset h))
  let T : f.HomotopyRel g (interior D)ᶜ := {
    toFun := G
    continuous_toFun := G.continuous
    map_zero_left := hzero
    map_one_left := fun _ => rfl
    prop' := fun t x hx => anQ t x hx }
  have hg (x : D) : g x = v x := (aWl 1 x).trans (W.apply_one x)
  refine ⟨g, T, ?_, ?_, ?_⟩
  · intro t x
    change (Q0 (G (t, x))).1.1 = _ ∧ (Q0 (G (t, x))).2 = _
    by_cases hx : x ∈ D
    · rw [aWl t ⟨x, hx⟩]
      exact dEW t ⟨x, hx⟩
    · rw [anQ t x (fun h => hx (interior_subset h))]
      exact ⟨rfl, rfl⟩
  · intro x
    by_cases hx : x ∈ D
    · rw [hg ⟨x, hx⟩]
      exact iZO ⟨x, hx⟩
    · exact Or.inl (anQ 1 x (fun h => hx (interior_subset h)))
  · intro x hx
    rw [hg ⟨x, hx⟩]
    exact e4P ⟨x, hx⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
theorem ab8t
    {a b : ℝ} (hab : (a : C0) = (b : C0)) :
    c54 a = c54 b := by
  apply ContinuousMap.ext
  intro x
  apply (Q0).injective
  simp only [i1j, hab]
theorem ab8u (theta : ℝ) (x : X0) :
    (Q0 (c54 theta x)).1.2 = (theta : C0) := by
  rw [i1j]
theorem fyb
    {E β : Type*} [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {d : β → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f₀ f₁ f₂ g : E → X0}
    (h₀ : e5 d f₀ K.space) (h₁ : e5 d f₁ K.space)
    (h₂ : Qj f₂ K.space) (hg : Qj g K.space)
    (ao3 : ∀ y ∈ K.space, g y = f₀ y ∨ g y = f₁ y ∨ g y = f₂ y)
    (x : K.space) (hx : g x ≠ f₂ x) :
    ∃ (i : β) (J : SimplicialComplex ℝ E) (W : Set K.space),
      J.faces.Finite ∧ J.space ⊆ K.space ∧ IsOpen W ∧ x ∈ W ∧
      Subtype.val '' W ⊆ J.space ∧ MapsTo g J.space (d i).source ∧
      fF ((d i) ∘ g) J.space := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let U : Set K.space := {z | g z ≠ f₂ z}
  have hU : IsOpen U := (isClosed_eq hg.domRestrict h₂.domRestrict).isOpen_compl
  obtain ⟨N, V, hN, hNK, hV, hxV, hVN, hNU⟩ :=
    K.a7f hK x hU hx
  have hlocal : e5 d g N.space :=
    (h₀.restrict_finite N hN hNK).ejv hd.domain.cover hd.domain.compatible
      N hN (h₁.restrict_finite N hN hNK) (hg.mono hNK) (by
        intro y hy
        rcases ao3 y (hNK hy) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact ((hNU (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)) h).elim)
  have hxN : (x : E) ∈ N.space := hVN ⟨x, hxV, rfl⟩
  obtain ⟨i, J, W, hJ, hJN, hW, hxW, hWJ, htarget, oA⟩ := hlocal.coordinates ⟨x, hxN⟩
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have xQ : (x : E) ∈ O := by
    change (⟨x, hxN⟩ : N.space) ∈ Subtype.val ⁻¹' O
    rw [hOW]
    exact hxW
  refine ⟨i, J, V ∩ (Subtype.val : K.space → E) ⁻¹' O,
    hJ, hJN.trans hNK, hV.inter (hO.preimage continuous_subtype_val),
    ⟨hxV, xQ⟩, ?_, htarget, oA⟩
  rintro y ⟨z, hz, rfl⟩
  have hzN : (z : E) ∈ N.space := hVN ⟨z, hz.1, rfl⟩
  have hzW : (⟨z, hzN⟩ : N.space) ∈ W := by
    rw [← hOW]
    exact hz.2
  exact hWJ ⟨⟨z, hzN⟩, hzW, rfl⟩
theorem aex.ab8v
    {E β : Type*} [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {d : β → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (a b : ℝ) (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {Y g : E → X0} (hY : e5 d Y K.space) (hg : Qj g K.space)
    (ao3 : ∀ x ∈ K.space, g x = Y x ∨
      g x = c54 a (Y x) ∨ g x = c54 b (Y x)) :
    e5 d g K.space := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  have ha := hd.rth a hY
  have hb := hd.rth b hY
  by_cases hab : (a : C0) = (b : C0)
  · apply hY.ejv hd.domain.cover hd.domain.compatible K hK ha hg
    intro x hx
    rcases ao3 x hx with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (by rw [ab8t hab]; exact h)
  · refine ⟨hg, ?_⟩
    intro x
    by_cases hx : g x = c54 b (Y x)
    · have hx' : g x ≠ c54 a (Y x) := by
        intro he
        have hh := congrArg (fun z : X0 => (Q0 z).1.2) (he.symm.trans hx)
        exact hab (by simpa only [ab8u] using hh)
      exact fyb hd K hK hY hb ha.continuousOn hg
        (fun y hy => by
          rcases ao3 y hy with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)) x hx'
    · exact fyb hd K hK hY ha hb.continuousOn hg ao3 x hx
theorem aa8.ab8w {ι κ : Type*}
    {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (a b : ℝ) (g : C(X0, X0))
    (ao3 : ∀ x, g x = q5 phi x ∨
      g x = c54 a (q5 phi x) ∨
      g x = c54 b (q5 phi x)) :
    aa8 e d (bNH g) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  have hempty : aIT e d (bNH g) ∅ :=
    jw.congr_mono isOpen_empty (empty_subset _) (fun _ hx => hx.elim)
  apply ejj (E := V3) e d
    (bNH g) hempty
  intro x _
  obtain ⟨i, j, K, V, f, hK, hV, hxV, _, hVi, hVK, hKt, _, _, _⟩ :=
    jw.coordinates x (mem_univ x)
  let q : V3 → R0 := fun z =>
    ⟨(e i).symm z, br7.symm.subset (mem_univ _)⟩
  have hq : Qj q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      ((e i).symm.continuousOn.mono hKt)
  have hi : Topology.IsEmbedding (fun z : K.space => (e i).symm z) :=
    (e i).symm.isEmbedding_restrict.comp (Topology.IsEmbedding.inclusion hKt)
  have hiq : Topology.IsEmbedding (fun z : K.space => q z) :=
    hi.codRestrict R0 (fun _ => br7.symm.subset (mem_univ _))
  have hxK : e i x ∈ K.space := hVK ⟨x, hxV, rfl⟩
  let z : K.space := ⟨e i x, hxK⟩
  have hqz : q z = x := Subtype.ext ((e i).left_inv (hVi hxV))
  have cpi : V ⊆ range (fun z : K.space => q z) := by
    intro y hy
    exact ⟨⟨e i y, hVK ⟨y, hy, rfl⟩⟩, Subtype.ext ((e i).left_inv (hVi hy))⟩
  have akv : e5 e (fun z => (q z : X0)) K.space :=
    cwN K hK
      ((K.wY (ContinuousAffineMap.id ℝ V3)).afb hK) i hKt
  have hY := jw.cWY K hK akv
  have hg : e5 d (fun z => g (q z)) K.space :=
    hd.ab8v a b K hK hY
      (g.continuous.comp_continuousOn akv.continuousOn) (fun _ _ => ao3 _)
  exact ⟨K, q, z, hK, hq, hiq, hqz,
    Filter.mem_of_superset (hV.mem_nhds hxV) cpi, akv, hg⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "Disk" => Metric.closedBall (0 : V2) 1
local notation "Rim" => (Set.ofPred (fun z : Disk => (z : V2) ∈ Metric.sphere (0 : V2) 1))
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "Q0" => afz.trans ahg
theorem aa8.ab4N
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (W : C(X0, V3))
    (hW : ∀ i, k7 (W ∘ (e i).symm) (e i).target)
    (gdq : ∀ x, W x 0 = 0)
    {B : Set X0} (aRb : ∀ x ∈ B, W x = 0) :
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      aau psi = aau phi ∧
      (∀ x, q5 psi x =
        aOP (W x, q5 phi x)) ∧
      ∃ G : (q5 phi).HomotopyRel (q5 psi) B,
        ∀ t x, (Q0 (G (t, x))).1.1 = aau phi x := by
  let G : C(unitInterval × X0, X0) :=
    ⟨fun z => aOP
      ((z.1 : ℝ) • W z.2, q5 phi z.2),
      aOP.continuous.comp
        (((continuous_subtype_val.comp continuous_fst).smul
          (W.continuous.comp continuous_snd)).prodMk
          ((q5 phi).continuous.comp continuous_snd))⟩
  have aoQ (x : X0) : G (0, x) = q5 phi x := by
    change aOP ((0 : ℝ) • W x, _) = _
    rw [zero_smul, d0m]
  have dKa (x : X0) : G (1, x) =
      aOP (W x, q5 phi x) := by
    change aOP ((1 : ℝ) • W x, _) = _
    rw [one_smul]
  let g : C(X0, X0) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let psi := bda g
  have hg (x : X0) : q5 psi x = G (1, x) := by
    rw [bRj]
    rfl
  have zW (t : unitInterval) (x : X0) :
      (Q0 (G (t, x))).1.1 = aau phi x := by
    change (Q0 (aOP
      ((t : ℝ) • W x, q5 phi x))).1.1 = _
    rw [c5Y]
    simp only [Pi.smul_apply, smul_eq_mul, gdq, mul_zero, AddCircle.coe_zero, add_zero]
    exact (bBy phi x).symm
  refine ⟨psi, ?_, ⟨cdv phi G aoQ⟩,
    ⟨F.trans (cdv phi G aoQ)⟩, ?_,
    fun x => (hg x).trans (dKa x), ?_⟩
  · rw [dKb]
    have heq : g = ⟨fun x => aOP
        (W x, q5 phi x),
      aOP.continuous.comp
        (W.continuous.prodMk (q5 phi).continuous)⟩ :=
      ContinuousMap.ext dKa
    rw [heq]
    exact m9i hd jw W hW
  · apply ContinuousMap.ext
    intro x
    rw [bBy, hg]
    exact zW 1 x
  · refine ⟨{
      toFun := G
      continuous_toFun := G.continuous
      map_zero_left := aoQ
      map_one_left := fun x => (hg x).symm
      prop' := ?_ }, zW⟩
    intro t x hx
    change aOP ((t : ℝ) • W x, _) = _
    rw [aRb x hx, smul_zero, d0m]
end PoincareMT.aY
end
section
open Set Metric Geometry
open scoped BigOperators
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem rnF
    {α β : Type*} {e : α → Qa X V3} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (cW : frontier (wQ phi a b) =
      (wQ phi a b ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C)))
    (arA : frontier (wQ phi b (a + p)) =
      (wQ phi b (a + p) ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C)))
    (M : arQ e (wQ phi a b) (frontier (wQ phi a b)))
    (M' : arQ e (wQ phi b (a + p))
      (frontier (wQ phi b (a + p)))) : M.complexity = M'.complexity := by
  classical
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  have hR := bDR (Fin 1) (Fin 2) L
  let : CompactSpace R := isCompact_iff_compactSpace.mp hR
  let phase : C(R, C) := (aZi phi).comp
    ⟨aoO (Fin 1) (Fin 2) L,
      (aoO (Fin 1) (Fin 2) L).continuous⟩
  have hNc : Qh (wQ phi b (a + p)) :=
    (((AddCircle.br5 p b (a + p)).isClosed.preimage phase.continuous).isCompact).image
      continuous_subtype_val
  obtain ⟨G, hfix, aa9⟩ := abVa phi F ha hab hb cW arA
  obtain ⟨r, hr⟩ := abVb M M' G
  have hres (i : Fin M.count) : M.residual i = M'.residual (r i) := by
    let A := M.complex.abX (M.pick i)
    let A' := M'.complex.abX (M'.pick (r i))
    have hA : A.faces.Finite := M.finite.subset (M.complex.aqj _)
    have hA' : A'.faces.Finite := M'.finite.subset (M'.complex.aqj _)
    have bj6 : A.space ⊆ M.complex.space :=
      SimplicialComplex.zV (M.complex.aqj _)
    have rnG : A'.space ⊆ M'.complex.space :=
      SimplicialComplex.zV (M'.complex.aqj _)
    have hmap (z) (hz : z ∈ A.space) : M.map z ∈ M.components i :=
      (M.images i).symm.subset ⟨z, hz, rfl⟩
    have hmap' (z) (hz : z ∈ A'.space) : M'.map z ∈ M'.components (r i) :=
      (M'.images (r i)).symm.subset ⟨z, hz, rfl⟩
    obtain ⟨x0, hx0⟩ := (M.component i).2.1.nonempty
    let q : (M.vertices → ℝ × V3) → frontier (wQ phi a b) := fun z =>
      if hz : z ∈ A.space then ⟨M.map z, (M.component i).2.2.1 (hmap z hz)⟩
      else ⟨x0, (M.component i).2.2.1 hx0⟩
    have abR (z) (hz : z ∈ A.space) : (q z : X) = M.map z := by simp only [q, dif_pos hz]
    have akv : e5 e (fun z => (q z : X)) A.space :=
      (M.pl.restrict_finite A hA bj6).congr (fun z hz => (abR z hz).symm)
    have hqc : Qj q A.space :=
      Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr akv.continuousOn
    let f := fun z => M'.coordinates (G (q z))
    have hf : fF f A.space :=
      abUW hd phi jw F ha hab hb cW
        (fun x => (G x : X)) hfix aa9 A hA q hqc akv M'.coordinates M'.c4K
    have hfi : InjOn f A.space := by
      intro z hz w hw hzw
      have hG : G (q z) = G (q w) := Subtype.ext
        (M'.cwB (hNc.isClosed.frontier_subset (G (q z)).property)
          (hNc.isClosed.frontier_subset (G (q w)).property) hzw)
      have hqeq := congrArg Subtype.val (G.injective hG)
      rw [abR z hz, abR w hw] at hqeq
      exact M.injective (bj6 hz) (bj6 hw) hqeq
    have hfs : f '' A.space = A'.space := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        have hqS : (q z : X) ∈ M.components i := (abR z hz).symm ▸ hmap z hz
        have hGS := (hr i (q z)).mp hqS
        obtain ⟨w, hw, hwG⟩ := (M'.images (r i)).subset hGS
        change M'.coordinates (G (q z)) ∈ A'.space
        rw [← hwG, M'.inverse w (rnG hw)]
        exact hw
      · intro w hw
        let y : frontier (wQ phi b (a + p)) :=
          ⟨M'.map w, (M'.component (r i)).2.2.1 (hmap' w hw)⟩
        have hxS : (G.symm y : X) ∈ M.components i :=
          (hr i (G.symm y)).mpr (by simpa only [G.apply_symm_apply] using hmap' w hw)
        obtain ⟨z, hz, hzx⟩ := (M.images i).subset hxS
        have hqeq : q z = G.symm y := Subtype.ext ((abR z hz).trans hzx)
        refine ⟨z, hz, ?_⟩
        change M'.coordinates (G (q z)) = w
        rw [hqeq, G.apply_symm_apply]
        exact M'.inverse w (rnG hw)
    have aCz := hf.e1V hA hA'
      (fun s hs => M.dimension s (M.complex.aqj _ hs))
      (fun s hs => M'.dimension s (M'.complex.aqj _ hs)) hfi hfs
    change (M.complex.abX (M.pick i)).aiu =
      (M'.complex.abX (M'.pick (r i))).aiu at aCz
    rw [M.euler i, M'.euler (r i)] at aCz
    omega
  unfold arQ.complexity
  calc
    (∑ i : Fin M.count, (M.residual i - 1)) =
        ∑ i : Fin M.count, (M'.residual (r i) - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hres i]
    _ = ∑ j : Fin M'.count, (M'.residual j - 1) := r.sum_comp (fun j => M'.residual j - 1)
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
theorem kpg
    {β : Type*} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d) :
    aa8 d d (acD (Fin 1) (Fin 2) L (ContinuousMap.id H)) := by
  classical
  have hid : acD (Fin 1) (Fin 2) L (ContinuousMap.id H) =
      ContinuousMap.id R := by
    apply ContinuousMap.ext
    intro x
    exact (aoO (Fin 1) (Fin 2) L).symm_apply_apply x
  rw [hid]
  refine ⟨hd.domain, hd.domain, isOpen_univ, ?_⟩
  intro x _
  obtain ⟨i, hxi⟩ := hd.domain.cover x
  obtain ⟨a, ha⟩ := hd.cMT i
  let ell : V3 →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).toContinuousAffineMap.comp
      ((ContinuousLinearMap.fst ℝ V1 V2).toContinuousAffineMap.comp a.toContinuousAffineMap)
  have hmem (z : V3) (hz : z ∈ (d i).target) :
      (d i).symm z ∈ R ↔ -1 ≤ ell z ∧ ell z ≤ 1 := by
    rw [ha z hz]
    change (((a z).1 ∈ closedBall (0 : V1) 1) ∧ True) ↔ _
    rw [and_true, mem_closedBall_zero_iff]
    constructor
    · intro h
      exact abs_le.mp ((norm_le_pi_norm (a z).1 0).trans h)
    · intro h
      apply pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) |>.mpr
      intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact abs_le.mpr h
  obtain ⟨P, hP, hxP, hPt⟩ := SimplicialComplex.a3s
    (isCompact_singleton : Qh {d i x}) (d i).open_target
    (singleton_subset_iff.mpr ((d i).mapsTo hxi))
  let one : V3 →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ V3 1
  obtain ⟨K, hK, hKs⟩ := P.bKa hP
    {(ell - one).toAffineMap, (-ell - one).toAffineMap}
  have btX : K.space = P.space ∩ {z | -1 ≤ ell z ∧ ell z ≤ 1} := by
    rw [hKs]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq]
    change (z ∈ P.space ∧ ell z - 1 ≤ 0 ∧ -ell z - 1 ≤ 0) ↔ _
    constructor <;> rintro ⟨hz, h1, h2⟩ <;> exact ⟨hz, by linarith, by linarith⟩
  have hKt : K.space ⊆ (d i).target := fun z hz => hPt ((btX.subset hz).1)
  have hKR : MapsTo (d i).symm K.space R := fun z hz =>
    (hmem z (hKt hz)).mpr (btX.subset hz).2
  let V : Set R := (fun y : R => (y : X)) ⁻¹'
    ((d i).source ∩ (d i) ⁻¹' interior P.space)
  have hV : IsOpen V :=
    ((d i).isOpen_inter_preimage isOpen_interior).preimage continuous_subtype_val
  refine ⟨i, i, K, V, id, hK, hV, ⟨hxi, hxP (mem_singleton _)⟩,
    subset_univ _, fun y hy => hy.1, ?_, hKt, ?_, ?_, ?_⟩
  · rintro z ⟨y, hy, rfl⟩
    apply btX.symm.subset
    refine ⟨interior_subset hy.2, (hmem _ ((d i).mapsTo hy.1)).mp ?_⟩
    rw [(d i).left_inv hy.1]
    exact y.property
  · intro z hz
    exact ⟨⟨(d i).symm z, hKR hz⟩, mem_univ _, rfl⟩
  · exact (K.wY (ContinuousAffineMap.id ℝ V3)).afb hK
  · intro y hy _
    exact ⟨hy, rfl⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D1" => closedBall (0 : V1) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
local notation "C32" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem abXt (theta : C)
    (z : C32 × Icc (-1 : ℝ) 1) :
    (bw2 theta
      ((cEp (by norm_num : (0 : ℝ) < 8)
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : 4 * (1 : ℝ) < 8)).choose z) : X) =
      (kpi theta
        (gXP z.2,
          AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) (4 * (128 : ℝ))
            (by norm_num) (by norm_num) z.1) : X) := by
  simp [bw2, dO.axd,
    gcX, Prod.map, Prod.swap]
theorem abXs
    {β : Type*} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d) (theta : C) :
    ∃ q : (ℝ × ℝ) → X, e5 d q Ann ∧
      ∀ x : Ann, (bw2 theta x : X) = q x := by
  classical
  obtain ⟨r, rfl⟩ := Quotient.exists_rep theta
  let scale : C32 ≃ₜ C := AddCircle.homeomorphAddCircle
    (4 * (8 : ℝ)) (4 * (128 : ℝ)) (by norm_num) (by norm_num)
  let a : C32 × Icc (-1 : ℝ) 1 → X := fun z =>
    kpi (r : C) (gXP z.2, scale z.1)
  let v : (ℝ × ℝ) →ᴬ[ℝ] ((Fin 1 ⊕ Fin 2) → ℝ) :=
    (ContinuousLinearMap.pi fun i : Fin 1 ⊕ Fin 2 => (match i with
      | Sum.inl _ => ContinuousLinearMap.snd ℝ ℝ ℝ
      | Sum.inr j => if j = 0 then
          (16 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ)
        else 0 : (ℝ × ℝ) →L[ℝ] ℝ)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (ℝ × ℝ) (Sum.elim (fun _ => 0) ![0, r])
  let phi : (ℝ × ℝ) → X := aU8 (Fin 1) (Fin 2) L ∘ v
  have jw : e5 d phi (rectangle (4 * (8 : ℝ)) 1) := by
    obtain ⟨K, hK, hKs, _⟩ := cpr
      (by norm_num : (0 : ℝ) < 1) (by norm_num : 4 * (1 : ℝ) < 8)
    apply hd.cxg
    exact ⟨K, hK, hKs, K.wY v⟩
  have ha (s : ℝ) (_hs : s ∈ Icc 0 (4 * (8 : ℝ)))
      (t : Icc (-1 : ℝ) 1) : a ((s : C32), t) = phi (s, t) := by
    have jg : scale (s : C32) = ((16 * s : ℝ) : C) := by
      rw [AddCircle.homeomorphAddCircle_apply_mk]
      norm_num [mul_comm]
    simp only [a, jg]
    apply Prod.ext
    · funext i
      simp [phi, aU8, v, kpi,
        gXP]
      rfl
    · apply congrArg QuotientAddGroup.mk
      funext i
      fin_cases i <;> simp [v]
  obtain ⟨A, q, hA, hq, hqA, _, _⟩ := _root_.dO.gah
    hd.domain.compatible (by norm_num : (0 : ℝ) < 1)
    (by norm_num : 4 * (1 : ℝ) < 8) phi jw a ha
  refine ⟨q, hq, ?_⟩
  intro x
  let A0 := (cEp (by norm_num : (0 : ℝ) < 8)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : 4 * (1 : ℝ) < 8)).choose
  have hA0 := (cEp (by norm_num : (0 : ℝ) < 8)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : 4 * (1 : ℝ) < 8)).choose_spec
  have heq (z : C32 × Icc (-1 : ℝ) 1) : A z = A0 z :=
    Subtype.ext ((hA z).trans (hA0 z).symm)
  have hx : A (A0.symm x) = x := (heq _).trans (A0.apply_symm_apply x)
  rw [← hx, hqA, heq]
  exact abXt (r : C) (A0.symm x)
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY.acr
local notation "D1" => closedBall (0 : Fin 1 → ℝ) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "E" => aoO (Fin 1) (Fin 2) L
local notation "Q" => aKy
noncomputable def abXA (a b : ℝ) (tO : b < a + p) :
    Icc a b ≃ₜ AddCircle.nV p a b := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  have hinj : InjOn (fun t : ℝ => (t : C)) (Icc a b) := by
    intro x hx y hy hxy
    have hxI : x ∈ Ico a (a + p) := ⟨hx.1, hx.2.trans_lt tO⟩
    have hyI : y ∈ Ico a (a + p) := ⟨hy.1, hy.2.trans_lt tO⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hxI hyI).mp hxy
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn (fun t : ℝ => (t : C)) (Icc a b) hinj)
    (((AddCircle.continuous_mk' p).comp continuous_subtype_val).subtype_mk _)
noncomputable def iZH (a b : ℝ) (tO : b < a + p) :
    ((D1 × C) × Icc a b) ≃ₜ wQ (ContinuousMap.id H) a b := by
  let A := abXA a b tO
  let T : ((D1 × C) × AddCircle.nV p a b) ≃ₜ
      wQ (ContinuousMap.id H) a b := {
    toFun := fun z => ⟨(E).symm ((Q).symm (z.1, z.2.val)), by
      apply (bw1 (ContinuousMap.id H) a b _).mpr
      change (Q ((E) ((E).symm ((Q).symm (z.1, z.2.val))))).2 ∈ _
      rw [(E).apply_symm_apply, (Q).apply_symm_apply]
      exact z.2.property⟩
    invFun := fun x => ((Q ((E) ⟨x, a7n (ContinuousMap.id H) a b x.property⟩)).1,
      ⟨(Q ((E) ⟨x, a7n (ContinuousMap.id H) a b x.property⟩)).2,
        (bw1 (ContinuousMap.id H) a b _).mp x.property⟩)
    left_inv := by
      intro z
      apply Prod.ext
      · change (Q ((E) ((E).symm ((Q).symm (z.1, z.2.val))))).1 = z.1
        rw [(E).apply_symm_apply, (Q).apply_symm_apply]
      · apply Subtype.ext
        change (Q ((E) ((E).symm ((Q).symm (z.1, z.2.val))))).2 = z.2.val
        rw [(E).apply_symm_apply, (Q).apply_symm_apply]
    right_inv := by
      intro x
      apply Subtype.ext
      change ((E).symm ((Q).symm ((Q ((E) ⟨x, _⟩)).1,
        (Q ((E) ⟨x, _⟩)).2)) : X) = x
      rw [Prod.eta, (Q).symm_apply_apply, (E).symm_apply_apply]
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact ((Homeomorph.refl (D1 × C)).prodCongr A).trans T
end PoincareMT.aY.acr
end
section
open Set Metric Geometry amA
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
local notation "D1" => closedBall (0 : Fin 1 → ℝ) 1
theorem rpB
    {E : Type*} [Qb E] [Qe ℝ E] [Qt E]
    (phi : C(H, H)) (theta : C) (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (aHC : K.space ≃ₜ v7 phi theta)
    (F : X → E) (hFc : Qp F)
    (hHF : ∀ x : v7 phi theta, (aHC.symm x : E) = F x)
    (D : K.lJ.pZ.ConnectedComponent)
    (hJD : J ≤ K.abX D)
    (b : D1) (hb : ‖(b : Fin 1 → ℝ)‖ = 1) (delta : C ≃ₜ J.space)
    (hdelta : ∀ c, (delta c : E) = F (aU9 phi theta F0 b hb c : X))
    (hinj : ∀ x : v7 phi theta, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi theta, X)) x))
    {U : Set (v7 phi theta)} (hU : IsOpen U)
    (collar : (↥(v7 phi theta ∩ frontier R) × Ico (0 : ℝ) 1) ≃ₜ U)
    (hbase : ∀ x, (collar (aeM x) : v7 phi theta) =
      Set.inclusion inter_subset_left x) :
    Function.Bijective (FundamentalGroup.map
      ((ContinuousMap.inclusion (SimplicialComplex.zV hJD)).comp
        (delta : C(C, J.space))) 0) ∧
    ∀ x : J.space,
      ∃ c : Qa (J.space × Ico (0 : ℝ) 1) (K.abX D).space,
        aeM x ∈ c.source ∧ ∀ a, aeM a ∈ c.source →
          c (aeM a) = Set.inclusion (SimplicialComplex.zV hJD) a := by
  obtain ⟨S, G, hSF, xO, hG, hGF⟩ :=
    m9e K hK aHC F hFc hHF D
  let incl := ContinuousMap.inclusion (SimplicialComplex.zV hJD)
  let f : C(C, (K.abX D).space) := incl.comp (delta : C(C, J.space))
  have hpoint (c : C) : (G (f c) : X) =
      (aU9 phi theta F0 b hb c : X) := by
    rw [hG]
    apply congrArg Subtype.val
    apply aHC.symm.injective
    apply Subtype.ext
    rw [aHC.symm_apply_apply, hHF]
    exact hdelta c
  have hbS : (aU9 phi theta F0 b hb 0 : X) ∈ S := by
    rw [← hpoint 0]
    exact (G (f 0)).property
  let fS := m8f phi theta F0 b hb xO hbS
  have hcomm (c : C) : G (f c) = fS c := Subtype.ext (hpoint c)
  have xg : (G : C((K.abX D).space, S)).comp f = fS := ContinuousMap.ext hcomm
  have hbij : Function.Bijective (FundamentalGroup.map
      ((G : C((K.abX D).space, S)).comp f) 0) := by
    rw [xg]
    exact abZm phi theta F0 b hb
      hSF xO hbS hinj 0
  have bqU := (G.bjn (f 0)).injective
  have hfbij : Function.Bijective (FundamentalGroup.map f 0) := by
    constructor
    · intro a b hab
      apply hbij.1
      rw [FundamentalGroup.map_comp, MonoidHom.comp_apply, MonoidHom.comp_apply, hab]
    · intro z
      obtain ⟨a, ha⟩ := hbij.2 (FundamentalGroup.map
        (G : C((K.abX D).space, S)) (f 0) z)
      refine ⟨a, bqU ?_⟩
      rw [FundamentalGroup.map_comp, MonoidHom.comp_apply] at ha
      exact ha
  obtain ⟨V, hV, d, hd⟩ := abVy
    phi theta F0 b hb hSF xO hbS hU collar hbase
  exact ⟨hfbij, abYg G delta fS incl hcomm hV d hd⟩
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
open Classical in
theorem ab2L {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 4 * 16)
    (he : j3 e ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b))
    (cW : frontier ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b) =
      (rG phi) ⁻¹' {(a : C0), (b : C0)}) :
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      let q := rG phi
      let q' := rG psi
      let A := AddCircle.nV (4 * 16) a b
      let R := q ⁻¹' A
      q' ⁻¹' {(a : C0)} = q ⁻¹' {(a : C0)} ∧
      q' ⁻¹' {(b : C0)} = q ⁻¹' {(b : C0)} ∧
      q' ⁻¹' A = R ∧ q' ⁻¹' interior A = interior R ∧
      q' ⁻¹' (interior A)ᶜ = (interior R)ᶜ ∧
      ∃ (s : Finset R) (rho : ℝ), 0 < rho ∧
        ∀ theta ∈ ({a, b} : Set ℝ),
          ∃ (J : SimplicialComplex ℝ (s → ℝ × V3))
            (H : J.space ≃ₜ (q ⁻¹' {(theta : C0)} : Set X0))
            (c : (s → ℝ × V3) × ℝ → X0)
            (K : SimplicialComplex ℝ ((s → ℝ × V3) × ℝ)),
            J.faces.Finite ∧ K.faces.Finite ∧
            K.space = J.space ×ˢ Icc (-rho) rho ∧
            e5 e c K.space ∧
            Topology.IsEmbedding (fun z : K.space => c z) ∧
            (∀ x : J.space, c ((x : s → ℝ × V3), 0) = H x) ∧
            (∀ eps : ℝ, 0 < eps → eps ≤ rho →
              IsOpen (c '' (J.space ×ˢ Ioo (-eps) eps))) ∧
            (∀ x ∈ J.space, ∀ t ∈ Icc (-rho) rho,
              q' (c (x, t)) = (theta : C0) +
                (((if theta = a then 1 else -1) * t : ℝ) : C0)) ∧
            (∀ x : J.space, ∀ t ∈ Icc (-rho) rho,
              Q0 (q5 psi (c ((x : s → ℝ × V3), t))) =
                ((Q0 (q5 psi (H x))).1,
                  (theta : C0) + (((if theta = a then 1 else -1) * t : ℝ) : C0))) ∧
            q' ⁻¹' AddCircle.nV (4 * 16) (theta - rho) (theta + rho) =
              c '' K.space := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨hSa, hna, hSb, hnb, hdisjoint, hR, he', arA, aec,
    bNG, bTn, hne, bzw,
    eta, jh, din, csp, aam, acg⟩ :=
    cdw.rCN
      e d hd phi jw F a b ha hab hb he cW
  obtain ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hcA, hopen,
    v, hvc, hval, p8, ae0, ajv,
    r, hr, oT, boA, D, w, G,
    asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX,
    ara, cM9, aZh, hwS, b5C, cLD, cMH, a8M, cyn,
    bsS, aoQ, hGS, anQ, a7m, cBA, ao2, apA, ao4,
    rho, jD, bQk, hpre, duL, cWr, bJL⟩ :=
    acg univ isOpen_univ (subset_univ _)
  let g : C(X0, X0) := ⟨fun y => G (1, y),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let psi := bda g
  have aad : aa8 e d
      (acD (Fin 0) (Fin 3) L0 psi) := by
    rw [dKb]
    exact ao4
  let H := cdv phi G aoQ
  have agL (y : X0) : rG psi y = (Q0 (G (1, y))).2 := by
    rw [← bw3 psi y]
    rw [bRj]
    rfl
  have ngK : (rG psi : X0 → C0) =
      (fun y => (Q0 (G (1, y))).2) := funext agL
  obtain ⟨kH, hinterior, ayC⟩ :=
    rwH phi ha hab hb cW G aoQ ao2 1
  refine ⟨psi, aad, ⟨H⟩, ⟨F.trans H⟩, ?_⟩
  dsimp only
  rw [ngK]
  refine ⟨(ao2 1).1, (ao2 1).2, kH, hinterior, ayC,
    s, rho, jD, ?_⟩
  intro theta lX
  obtain ⟨J, HJ, K, hJ, hJL, hJs, hHJ, hzero, hK, hKs, hcK, hiK,
    cRD, eQm⟩ := bJL theta lX
  refine ⟨J, HJ, c, K, hJ, hK, hKs, hcK, hiK, fun x => (hHJ x).symm,
    fun eps oQ ngL => cRD eps oQ (ngL.trans (by linarith)), ?_, ?_, eQm⟩
  · intro x hx t ht
    have hxL : x ∈ L.space := (SimplicialComplex.zV hJL) hx
    have agN : rG phi (c (x, 0)) = (theta : C0) := by
      have h := hx
      rw [hJs] at h
      exact h.2
    have htR : (x, t) ∈ L.space ×ˢ Icc (-r) r :=
      ⟨hxL, (neg_le_neg bQk.le).trans ht.1, ht.2.trans bQk.le⟩
    have hnormal := congrArg Prod.snd (cBA (x, t) htR)
    dsimp only at hnormal
    rw [agN] at hnormal
    have zW : ((theta : C0) = (a : C0)) ↔ theta = a := by
      constructor
      · intro heq
        apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 4 * (16 : ℝ))
          (a := (0 : ℝ)) ?_ ?_).mp heq
        · rcases lX with rfl | rfl <;> constructor <;> linarith
        · constructor <;> linarith
      · exact congrArg ((↑) : ℝ → C0)
    simpa only [zW] using hnormal
  · intro x t ht
    have hxL : (x : s → ℝ × V3) ∈ L.space :=
      (SimplicialComplex.zV hJL) x.property
    have agN : rG phi (c ((x : s → ℝ × V3), 0)) =
        (theta : C0) := by
      have h := (Set.ext_iff.mp hJs (x : s → ℝ × V3)).mp x.property
      exact h.2
    have htR : ((x : s → ℝ × V3), t) ∈ L.space ×ˢ Icc (-r) r :=
      ⟨hxL, (neg_le_neg bQk.le).trans ht.1, ht.2.trans bQk.le⟩
    have hinner := cBA ((x : s → ℝ × V3), t) htR
    have zW : ((theta : C0) = (a : C0)) ↔ theta = a := by
      constructor
      · intro heq
        apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 4 * (16 : ℝ))
          (a := (0 : ℝ)) ?_ ?_).mp heq
        · rcases lX with rfl | rfl <;> constructor <;> linarith
        · constructor <;> linarith
      · exact congrArg ((↑) : ℝ → C0)
    have btG : c ((x : s → ℝ × V3), 0) ∈
        rG phi ⁻¹' {(a : C0), (b : C0)} := by
      rw [mem_preimage, agN]
      rcases lX with rfl | rfl <;> simp
    have hbase := hGS 1 (c ((x : s → ℝ × V3), 0)) btG
    rw [show q5 psi = g from bRj g]
    change Q0 (G (1, c ((x : s → ℝ × V3), t))) =
      ((Q0 (G (1, HJ x))).1, _)
    rw [hHJ x, hbase]
    simpa only [agN, zW] using hinner
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
open Classical in
theorem acaO {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 4 * 16)
    (he : j3 e ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b))
    (cW : frontier ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b) =
      (rG phi) ⁻¹' {(a : C0), (b : C0)}) :
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      let q := rG phi
      let q' := rG psi
      let A := AddCircle.nV (4 * 16) a b
      let R := q ⁻¹' A
      q' ⁻¹' {(a : C0)} = q ⁻¹' {(a : C0)} ∧
      q' ⁻¹' {(b : C0)} = q ⁻¹' {(b : C0)} ∧
      q' ⁻¹' A = R ∧ q' ⁻¹' interior A = interior R ∧
      q' ⁻¹' (interior A)ᶜ = (interior R)ᶜ ∧
      ∃ (s : Finset R) (rho : ℝ), 0 < rho ∧
        ∀ theta ∈ ({a, b} : Set ℝ),
          ∃ (J : SimplicialComplex ℝ (s → ℝ × V3))
            (H : J.space ≃ₜ (q ⁻¹' {(theta : C0)} : Set X0))
            (c : (s → ℝ × V3) × ℝ → X0)
            (K : SimplicialComplex ℝ ((s → ℝ × V3) × ℝ)),
            J.faces.Finite ∧ K.faces.Finite ∧
            K.space = J.space ×ˢ Icc (-rho) rho ∧
            e5 e c K.space ∧
            Topology.IsEmbedding (fun z : K.space => c z) ∧
            (∀ x : J.space, c ((x : s → ℝ × V3), 0) = H x) ∧
            (∀ eps : ℝ, 0 < eps → eps ≤ rho →
              IsOpen (c '' (J.space ×ˢ Ioo (-eps) eps))) ∧
            (∀ x ∈ J.space, ∀ t ∈ Icc (-rho) rho,
              q' (c (x, t)) = (theta : C0) +
                (((if theta = a then 1 else -1) * t : ℝ) : C0)) ∧
            q' ⁻¹' AddCircle.nV (4 * 16) (theta - rho) (theta + rho) =
              c '' K.space := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨hSa, hna, hSb, hnb, hdisjoint, hR, he', arA, aec,
    bNG, bTn, hne, bzw,
    eta, jh, din, csp, aam, acg⟩ :=
    cdw.rCN
      e d hd phi jw F a b ha hab hb he cW
  obtain ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hcA, hopen,
    v, hvc, hval, p8, ae0, ajv,
    r, hr, oT, boA, D, w, G,
    asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX,
    ara, cM9, aZh, hwS, b5C, cLD, cMH, a8M, cyn,
    bsS, aoQ, hGS, anQ, a7m, cBA, ao2, apA, ao4,
    rho, jD, bQk, hpre, duL, cWr, bJL⟩ :=
    acg univ isOpen_univ (subset_univ _)
  let g : C(X0, X0) := ⟨fun y => G (1, y),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let psi := bda g
  have aad : aa8 e d
      (acD (Fin 0) (Fin 3) L0 psi) := by
    rw [dKb]
    exact ao4
  let H := cdv phi G aoQ
  have agL (y : X0) : rG psi y = (Q0 (G (1, y))).2 := by
    rw [← bw3 psi y]
    rw [bRj]
    rfl
  have ngK : (rG psi : X0 → C0) =
      (fun y => (Q0 (G (1, y))).2) := funext agL
  obtain ⟨kH, hinterior, ayC⟩ :=
    rwH phi ha hab hb cW G aoQ ao2 1
  refine ⟨psi, aad, ⟨H⟩, ⟨F.trans H⟩, ?_⟩
  dsimp only
  rw [ngK]
  refine ⟨(ao2 1).1, (ao2 1).2, kH, hinterior, ayC,
    s, rho, jD, ?_⟩
  intro theta lX
  obtain ⟨J, HJ, K, hJ, hJL, hJs, hHJ, hzero, hK, hKs, hcK, hiK,
    cRD, eQm⟩ := bJL theta lX
  refine ⟨J, HJ, c, K, hJ, hK, hKs, hcK, hiK, fun x => (hHJ x).symm,
    fun eps oQ ngL => cRD eps oQ (ngL.trans (by linarith)), ?_, eQm⟩
  intro x hx t ht
  have hxL : x ∈ L.space := (SimplicialComplex.zV hJL) hx
  have agN : rG phi (c (x, 0)) = (theta : C0) := by
    have h := hx
    rw [hJs] at h
    exact h.2
  have htR : (x, t) ∈ L.space ×ˢ Icc (-r) r :=
    ⟨hxL, (neg_le_neg bQk.le).trans ht.1, ht.2.trans bQk.le⟩
  have hnormal := congrArg Prod.snd (cBA (x, t) htR)
  dsimp only at hnormal
  rw [agN] at hnormal
  have zW : ((theta : C0) = (a : C0)) ↔ theta = a := by
    constructor
    · intro heq
      apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 4 * (16 : ℝ))
        (a := (0 : ℝ)) ?_ ?_).mp heq
      · rcases lX with rfl | rfl <;> constructor <;> linarith
      · constructor <;> linarith
    · exact congrArg ((↑) : ℝ → C0)
  simpa only [zW] using hnormal
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
open aef Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
local notation "Ann" => m9 8 1
local notation "Rim" => (Set.ofPred (fun x : P2 ↦ depth 8 x = -1 ∨ depth 8 x = 1))
theorem acy2
    {X Y ι : Type*} [Qc X] [T2Space X] [Qc Y]
    {e : ι → Qa X V3}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {S T : Set P2}
    (hS : c8 P2 S (frontier S))
    (hT : c8 P2 T (frontier T)) (hST : S ⊆ interior T)
    (c : Bool → P2 → P2) (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source)
    (hcin : ∀ i, MapsTo (c i) source (T \ interior S))
    (o9 : ∀ i z, z ∈ source → (c i z ∈ frontier T ↔ z.1 = 0))
    (hinner : ∀ i z, z ∈ source → (c i z ∈ frontier S ↔ z.1 = 1))
    (hdis : Disjoint (c false '' source) (c true '' source))
    {f : P2 → X} {τ : C3 → X}
    (hf : e5 e f (T \ interior S))
    (hτ : e5 e τ iG) (hτi : InjOn τ iG)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (kL : (T \ interior S) ∩ f ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source)
    {U : Set X} (mark : Bool → Set X)
    (hfU : MapsTo f (T \ interior S) U) (hτU : MapsTo τ iG U)
    (nf9 : ∀ x ∈ T \ interior S, f x ∈ frontier U ↔ x ∈ frontier T ∨ x ∈ frontier S)
    (a4U : ∀ z ∈ iG, τ z ∈ frontier U ↔ z.2 = 0 ∨ z.2 = 1)
    (e3Q : ∀ x ∈ T \ interior S, x ∈ frontier T → f x ∈ mark false)
    (nga : ∀ x ∈ T \ interior S, x ∈ frontier S → f x ∈ mark true)
    (ngb : ∀ z ∈ iG, z.2 = 0 → τ z ∈ mark false)
    (ngc : ∀ z ∈ iG, z.2 = 1 → τ z ∈ mark true)
    (M : aH5 e f (T \ interior S) (frontier T ∪ frontier S) U)
    (selected : Bool → M.Index) (hcenter : ∀ i, c i '' arm 0 = M.pieces (selected i))
    {R : Set Y} (projection : C(X, Y)) (aAx : MapsTo projection U R)
    (rim : C(frontier T, R)) (lW : ∀ z : frontier T, (rim z : Y) = projection (f z))
    (hnon : ¬ rim.Nullhomotopic) :
    ∃ (g : P2 → X) (original : C(Ann, R)),
      e5 e g Ann ∧ (∀ z : Ann, (original z : Y) = projection (g z)) ∧
      MapsTo g Ann U ∧
      (∀ z ∈ Ann, g z ∈ frontier U ↔ depth 8 z = -1 ∨ depth 8 z = 1) ∧
      (∀ z ∈ Ann, depth 8 z = -1 → g z ∈ mark false) ∧
      (∀ z ∈ Ann, depth 8 z = 1 → g z ∈ mark true) ∧
      (∀ b, ¬ (a2h original b).Nullhomotopic) ∧
      IsLocallyInjective (fun z : Ann ↦ g z) ∧
      Qh (aac g Ann) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → g x = g y → Nonempty (arZ e g Ann U x y)) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, ∀ z ∈ Ann, x ≠ y → x ≠ z → g x = g y → g x = g z → y = z) ∧
      Nonempty (aH5 e g Ann Rim U) ∧
      aQS g Ann Rim <
        aQS f (T \ interior S) (frontier T ∪ frontier S) ∧
      aTY g Ann Rim ≤
        aTY f (T \ interior S) (frontier T ∪ frontier S) := by
  obtain ⟨positive, E, H, p, g, C, hH, anH, hES, hEdis, hcover, kS,
    hleft, hright, hg, hHo, hHi, hgU, blU, hg0, hg1, aEM⟩ :=
    acy3 lV hS hT hST c apZ hci hcin
      o9 hinner hdis hf hτ hτi h0 h1 kL mark hfU hτU nf9 a4U
        e3Q nga ngb ngc
  let sign (j : Fin 2) (i : Bool) := if j = 0 then positive i else !(positive i)
  have hcount := acy4 c hcin hci hdis hτi h0 h1
    kL o9 E H sign hES hEdis hcover kS hHo hHi M.pieces M.mate
      M.ekb M.gZp M.compact M.connected M.disjoint M.ksJ
        M.ksK M.geu M.rBP selected hcenter C aEM
  have hQ : frontier T ⊆ T \ interior S := by
    intro x hx
    refine ⟨hT.isCompact.isClosed.frontier_subset hx, ?_⟩
    intro hxS
    exact disjoint_left.mp disjoint_interior_frontier (hST (interior_subset hxS)) hx
  have acy5 : Qj (projection ∘ f) (frontier T) :=
    projection.continuous.comp_continuousOn (hf.continuousOn.mono hQ)
  have acy6 : MapsTo (projection ∘ f) (frontier T) R :=
    aAx.comp (hfU.mono_left hQ)
  have acy7 : Qj (projection ∘ τ) iG :=
    projection.continuous.comp_continuousOn hτ.continuousOn
  have acy8 : MapsTo (projection ∘ τ) iG R := aAx.comp hτU
  obtain ⟨j, fyO, gSZ, acy9⟩ := acza hT hQ c
    (fun i ↦ (apZ i).continuousOn) o9 E hEdis hcover positive H hH hHo
      kS hleft hright (projection ∘ f) acy5 acy6 rim lW hnon
        (projection ∘ τ) acy7 acy8
        (fun z hz ↦ congrArg projection (h0 z hz))
        (fun z hz ↦ congrArg projection (h1 z hz))
        (fun j k ↦ projection ∘ (![f ∘ p j,
          (τ ∘ aBL (!(sign j false)) (!(sign j true))) ∘ bZc true] k))
        (fun j ↦ projection ∘ g j) (fun j ↦ (C j).map projection)
        (fun j z ↦ congrArg (projection ∘ f) (anH j z).symm)
        (fun _ _ ↦ rfl)
        (fun j ↦ projection.continuous.comp_continuousOn (hg j).continuousOn)
        (fun j ↦ aAx.comp (hgU j))
  let original : C(Ann, R) :=
    { toFun z := ⟨projection (g j z), aAx (hgU j z.property)⟩
      continuous_toFun := (projection.continuous.comp (hg j).continuousOn.domRestrict).subtype_mk _ }
  have anv : ∀ b, ¬ (a2h original b).Nullhomotopic :=
    aczb original fyO (fun z ↦ Subtype.ext (gSZ z)) acy9
  have hclosed (k : Fin 2) : IsClosed (E k) := by
    let : CompactSpace Sq := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    let : CompactSpace (E k) := (H k).compactSpace
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have hG : Qh (aac f (T \ interior S)) :=
    M.space ▸ M.graph.adC M.finite
  have hord (a b : Fin 2) (a5d : Disjoint (E a) (E b))
      (hcov : (c false '' source ∪ c true '' source) ∪ (E a ∪ E b) = T \ interior S) :=
    aczc c (fun i ↦ (apZ i).continuousOn)
      hcin hci hdis hτi h0 h1 kL (H a) (hclosed b) (hES a) a5d hcov
        (sign a) (kS a) (hleft a) (hright a) (C a)
        (fun z ↦ congrArg f (anH a z).symm) (aEM a)
        (hT.isCompact.diff isOpen_interior) hf.continuousOn (hg a).continuousOn hG
        M.ekb M.ekb.continuous
        (fun x ↦ (M.ksJ x).symm) (fun x ↦ (M.ksK x).symm)
        M.geu (fun x hx y hy he hn ↦ M.crossings x hx y hy hn he)
  have kZ := blU j
  have b8P : Qh (aac (g j) Ann) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, ∀ z ∈ Ann, g j x = g j y → g j x = g j z → x ≠ y → x ≠ z → y = z) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, g j x = g j y → x ≠ y → Nonempty (arZ e (g j) Ann U x y)) ∧
      IsLocallyInjective (fun z : Ann ↦ g j z) := by
    fin_cases j
    · exact hord 0 1 hEdis hcover
    · exact hord 1 0 hEdis.symm (by simpa only [union_comm (E 1) (E 0)] using hcover)
  obtain ⟨hcompact, hunique, z8, hlocal⟩ := b8P
  have dbQ := fun x hx y hy hn he ↦ z8 x hx y hy he hn
  have iRT := fun x hx y hy z hz hn₁ hn₂ he₁ he₂ ↦ hunique x hx y hy z hz he₁ he₂ hn₁ hn₂
  have aqt : Nonempty (aH5 e (g j) Ann Rim U) := by
    obtain ⟨K, hK, hKs⟩ := duB
    have hh := krY lV K hK Rim
      (hKs.symm ▸ hg j) (hKs.symm ▸ hgU j) (hKs.symm ▸ hcompact.isClosed)
      (hKs.symm ▸ kZ) (hKs.symm ▸ dbQ) (hKs.symm ▸ iRT)
    exact hKs ▸ hh
  exact ⟨g j, original, hg j, fun _ ↦ rfl, hgU j, kZ, hg0 j, hg1 j,
    anv, hlocal, hcompact, dbQ, iRT, aqt, (hcount j).1, (hcount j).2⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval wZ
namespace Geometry.aaU
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Rim" => Set.ofPred (fun z : P2 => depth 8 z = -1 ∨ depth 8 z = 1)
variable {U M ι : Type*} [Qb U] [Qe ℝ U]
  [Qc M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}
  {step : Step s t} {K₀ A₀ : SimplicialComplex ℝ P2}
  {j : P2 → t.Carrier} {R wS : Set M}
theorem aLz.acyd
    (D : aLz step K₀ A₀ j R wS)
    {x y : P2} (hx : x ∈ D.K.space) (hy : y ∈ D.K.space)
    (hne : x ≠ y) (hxy : D.projected x = D.projected y) (iPv : x ∈ A₀.space) :
    (x, y) ∈ D.bnM := by
  apply (D.ksE hx hy hne hxy).mpr
  by_contra hn
  exact disjoint_left.mp disjoint_interior_frontier
    (D.rBD hx hy hne hxy hn)
    ((D.e3c x hx).mpr iPv)
theorem aLz.acye
    (D : aLz step K₀ A₀ j R wS)
    (aq5 : D.K.space = Ann) (bgg : A₀.space = Rim)
    {a b : Ann} {W : Set s.Carrier} {ε : ℝ}
    (A : bbC step D.endpoint R wS a b W ε)
    (aDB : W ∩ ((fun z : P2 × P2 => D.projected z.1) '' D.bnM) ⊆
      {D.projected a}) :
    ∀ v ∈ A.dvH.vertices, (A.coordinates v).2 ≠ 0 := by
  intro v hv aom
  let p := step.projection ∘ step.inclusion
  have hvK := A.nf4.subset (A.dvH.vertices_subset_space hv)
  have hvP := hvK.1
  have hvJ := (A.bh4.subset hvP).2
  have hv0 : v ≠ 0 := by
    intro heq
    rcases hvK.2 with hC | cW
    · exact (A.bU8.subset hC).2 (heq.symm ▸ mem_ball_self A.radius_pos)
    · exact cW.2 (heq.symm ▸ A.cWd)
  let y := A.chart.symm v
  have hyQ : y ∈ A.chart.source := A.chart.map_target (A.aTZ hvJ)
  have hQy : A.chart y = v := A.chart.right_inv (A.aTZ hvJ)
  obtain ⟨xr, ⟨⟨ur, hur, hru⟩, hxr⟩, hrv⟩ := (A.bh4.subset hvP).1
  have hyr : p xr = y := by
    have hxQ : p xr ∈ A.chart.source := by
      have h : A.window.right xr ∈ A.chart.source := hxr.2
      rw [congrFun A.window.arF xr] at h
      exact h
    apply A.chart.injOn hxQ hyQ
    change A.chart (A.window.right xr) = v at hrv
    rw [congrFun A.window.arF xr] at hrv
    exact hrv.trans hQy.symm
  have efi : y ∈ p '' (D.endpoint '' Ann ∩ A.window.left.source) :=
    (A.ges y hyQ).mpr ⟨by
        have hvh : (A.coordinates v).1.1 = 0 := (A.ksH.subset hvP).2
        rw [hQy]
        exact le_of_eq hvh.symm,
      by rw [hQy]; exact aom⟩
  obtain ⟨xl, ⟨⟨ul, hul, hlu⟩, hxl⟩, hly⟩ := efi
  have mPN : ur ∈ Ann := by
    apply arO.mpr
    rcases hur with h | h <;> rw [h] <;> norm_num
  have hne : ur ≠ ul := by
    intro heq
    have he : xr = xl := hru.symm.trans ((congrArg D.endpoint heq).trans hlu)
    exact A.window.disjoint.ne_of_mem hxl hxr.1 he.symm
  have f7V : D.projected ur = y := (congrArg p hru).trans hyr
  have acyf : D.projected ul = y := (congrArg p hlu).trans hly
  have hpair : (ur, ul) ∈ D.bnM := D.acyd
    (aq5.symm.subset mPN) (aq5.symm.subset hul) hne
    (f7V.trans acyf.symm) (bgg.symm.subset hur)
  have bZA : y ∈ (fun z : P2 × P2 => D.projected z.1) '' D.bnM :=
    ⟨(ur, ul), hpair, f7V⟩
  have f8c : y = D.projected a := aDB ⟨(A.bc4 hyQ).1, bZA⟩
  exact hv0 (hQy.symm.trans ((congrArg A.chart f8c).trans A.centered))
theorem aLz.acya
    (D : aLz step K₀ A₀ j R wS)
    (aq5 : D.K.space = Ann) (bgg : A₀.space = Rim)
    {a b : Ann} {W : Set s.Carrier} {ε : ℝ}
    (A : bbC step D.endpoint R wS a b W ε)
    (aDB : W ∩ ((fun z : P2 × P2 => D.projected z.1) '' D.bnM) ⊆
      {D.projected a})
    (K : SimplicialComplex ℝ V3)
    (aeu : K.vertices = A.motion.map 1 '' A.dvG.vertices) :
    ∀ v ∈ K.vertices, (A.coordinates v).2 ≠ 0 := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := aeu.subset hv
  intro hz
  obtain ⟨auI, hzero⟩ := (A.gVe u hu).mp hz
  exact D.acye aq5 bgg A aDB
    u auI hzero
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU.bbC
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qb U] [Qe ℝ U]
  [Qc M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ A} {j : A → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
  {a b : wZ.m9 8 1} {W : Set s.Carrier} {ε : ℝ}
  (N : bbC step D.endpoint R wS a b W ε)
  (aq5 : D.K.space = wZ.m9 8 1)
include aq5
theorem acyl
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.source.space) (hvJ : v ∈ interior N.support.space)
    (alA : 0 < (N.coordinates v).1.1)
    (hzero : (N.coordinates v).2 = 0) :
    ∃ x y : D.K.space, x ≠ y ∧
      D.endpoint x ∈ N.window.left.source ∧
      D.endpoint y ∈ N.window.right.source ∧
      D.projected x = N.chart.symm v ∧ D.projected y = N.chart.symm v ∧
      N.chart.symm v ∈ N.chart.source ∧ N.chart.symm v ∉ D.cw7 := by
  have hvP : v ∈ N.source.space := hv
  have hv0 : v ≠ 0 := by
    intro heq
    simp [heq] at alA
  let z := N.chart.symm v
  have hzQ : z ∈ N.chart.source := N.chart.map_target
    (N.aTZ (interior_subset hvJ))
  have hQz : N.chart z = v := N.chart.right_inv
    (N.aTZ (interior_subset hvJ))
  obtain ⟨⟨xr, ⟨⟨ur, hur, hru⟩, hxr⟩, hrv⟩, _⟩ := N.ayU.subset hvP
  have hyr : (step.projection ∘ step.inclusion) xr = z := by
    have hxQ : N.window.right xr ∈ N.chart.source := hxr.2
    rw [congrFun N.window.arF xr] at hxQ
    apply N.chart.injOn hxQ hzQ
    change N.chart (N.window.right xr) = v at hrv
    rw [congrFun N.window.arF xr] at hrv
    exact hrv.trans hQz.symm
  have hl : z ∈ (step.projection ∘ step.inclusion) ''
      (D.endpoint '' D.K.space ∩ N.window.left.source) :=
    by
      rw [aq5]
      exact (N.ges z hzQ).mpr (by rw [hQz]; exact ⟨alA.le, hzero⟩)
  obtain ⟨xl, ⟨⟨ul, hul, hlu⟩, hxl⟩, hly⟩ := hl
  let x : D.K.space := ⟨ul, hul⟩
  let y : D.K.space := ⟨ur, aq5.symm ▸ hur⟩
  have hne : x ≠ y := by
    intro heq
    exact N.window.disjoint.ne_of_mem hxl hxr.1
      (hlu.symm.trans ((congrArg D.endpoint (congrArg Subtype.val heq)).trans hru))
  have hxz : D.projected x = z :=
    (congrArg (step.projection ∘ step.inclusion) hlu).trans hly
  have hyz : D.projected y = z :=
    (congrArg (step.projection ∘ step.inclusion) hru).trans hyr
  refine ⟨x, y, hne, hlu.symm ▸ hxl, hru.symm ▸ hxr.1, hxz, hyz, hzQ, ?_⟩
  intro he
  have hzE : z ∈ ((fun z : A × A => D.projected z.1) '' D.bnM) := by
    refine ⟨((x : A), (y : A)), ?_, hxz⟩
    exact (D.ksE x.property y.property
      (fun heq => hne (Subtype.ext heq)) (hxz.trans hyz.symm)).mpr (hxz.symm ▸ he)
  have hcenter : z = D.projected a := hW ⟨(N.bc4 hzQ).1, hzE⟩
  exact hv0 (hQz.symm.trans ((congrArg N.chart hcenter).trans N.centered))
theorem acyh
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.source.space) (hvJ : v ∈ interior N.support.space)
    (alA : 0 < (N.coordinates v).1.1)
    (hzero : (N.coordinates v).2 = 0) :
    ∃ (x y : D.K.space) (left right : Qa t.Carrier s.Carrier)
      (T : Qa s.Carrier V3) (coord : V3 ≃L[ℝ] C3),
      D.endpoint x ∈ N.window.left.source ∧ D.endpoint y ∈ N.window.right.source ∧
      D.endpoint x ∈ left.source ∧ D.endpoint y ∈ right.source ∧
      D.projected x = N.chart.symm v ∧ D.projected y = N.chart.symm v ∧
      (left : t.Carrier → s.Carrier) = step.projection ∘ step.inclusion ∧
      (right : t.Carrier → s.Carrier) = step.projection ∘ step.inclusion ∧
      N.chart.symm v ∈ T.source ∧ T (N.chart.symm v) = 0 ∧
      (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
      (∀ z ∈ T.source, z ∈ (step.projection ∘ step.inclusion) ''
        (D.endpoint '' D.K.space ∩ left.source) ↔ (coord (T z)).2 = 0) ∧
      ∀ z ∈ T.source, z ∈ (step.projection ∘ step.inclusion) ''
        (D.endpoint '' D.K.space ∩ right.source) ↔ (coord (T z)).1.1 = 0 := by
  obtain ⟨x, y, hne, hxl, hyr, hxz, hyz, hzQ, hex⟩ :=
    N.acyl aq5 hW hv hvJ alA hzero
  obtain ⟨w, T, horder, hzT, _, aGz, aw1, _, _, hTl, hTr⟩ :=
    D.gVd x.property y.property
      (fun he ↦ hne (Subtype.ext he)) (hxz.trans hyz.symm) (hxz.symm ▸ hex)
      N.chart.source N.chart.open_source (hxz.symm ▸ hzQ)
  have fvY : N.chart.symm v ∈ T.source := hxz ▸ hzT
  have fvZ : T (N.chart.symm v) = 0 := by simpa only [hxz] using aGz
  rcases horder with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨x, y, w.left, w.right, T, cVP.symm,
      hxl, hyr, hx, hy, hxz, hyz, w.aU2, w.arF, fvY, fvZ, aw1,
      hTl, hTr⟩
  · let perm : C3 ≃ₗ[ℝ] C3 :=
      { toFun := fun z ↦ ((z.2, z.1.2), z.1.1)
        invFun := fun z ↦ ((z.2, z.1.2), z.1.1)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact ⟨x, y, w.right, w.left, T,
      cVP.symm.trans perm.toContinuousLinearEquiv,
      hxl, hyr, hx, hy, hxz, hyz, w.arF, w.aU2, fvY, fvZ, aw1,
      hTr, hTl⟩
end Geometry.aaU.bbC
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*} [Qb U] [Qe ℝ U]
  [Qb V] [Qe ℝ V]
  [Qc M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ V} {j : V → t.Carrier} {R wS : Set M}
structure dvF
    (D : aLz step K₀ A₀ j R wS) where
  size : ℕ
  window : Fin size → Set s.Carrier
  motion : Fin size → I → t.Carrier ≃ₜ t.Carrier
  small : Fin size → Set t.Carrier
  disjoint : Pairwise (fun k l ↦ Disjoint (window k) (window l))
  continuous : ∀ k, Qp (fun z : I × t.Carrier ↦ motion k z.1 z.2)
  b6b : ∀ k, Qp (fun z : I × t.Carrier ↦ (motion k z.1).symm z.2)
  zero : ∀ k x, motion k 0 x = x
  afd : ∀ k u i j, (t.charts i).symm.trans
    ((motion k u).toOpenPartialHomeomorph.trans (t.charts j)) ∈ jz V3
  region : ∀ k u, (motion k u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R
  mark : ∀ k u, (motion k u) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS
  outside : ∀ k u, EqOn (motion k u) id
    ((step.projection ∘ step.inclusion) ⁻¹' window k)ᶜ
  compact : ∀ k, Qh (small k)
  dhj : ∀ k, small k ⊆ (step.projection ∘ step.inclusion) ⁻¹' window k
  eie : ∀ k u, EqOn (motion k u) id (D.endpoint '' D.K.space \ small k)
  cover : (fun z : V × V => D.projected z.1) '' D.bnM ⊆ ⋃ k, (step.projection ∘ step.inclusion) '' small k
  crossings : ∀ k, ∀ x y : D.K.space, x ≠ y →
    (step.projection ∘ step.inclusion) (motion k 1 (D.endpoint x)) =
      (step.projection ∘ step.inclusion) (motion k 1 (D.endpoint y)) →
    (step.projection ∘ step.inclusion) (motion k 1 (D.endpoint x)) ∈
      (step.projection ∘ step.inclusion) '' (small k ∪ motion k 1 '' small k) →
    ∃ B : b3w s.charts (step.projection ∘ step.inclusion)
      (motion k 1 ∘ D.endpoint) D.K.space (s.projection ⁻¹' R) x y,
      B.chart.source ⊆ window k
end Geometry.aaU
end
