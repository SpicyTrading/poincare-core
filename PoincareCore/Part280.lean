/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.CompactOpen
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Order.Compact
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import PoincareCore.Part277
import PoincareCore.Part278
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => ContDiff
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => HasCompactSupport
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => MDifferentiableAt
local notation:max "Qj" => Continuous
local notation:max "Qk" => HasDerivAt
local notation:max "Ql" => NormedAddCommGroup
local notation:max "Qm" => IsCompact
local notation:max "Qn" => TangentBundle
local notation:max "Qo" => AddCircle
local notation:max "Qp" => ContDiffOn
local notation:max "Qq" => ContDiffAt
local notation:max "Qr" => ContMDiffOn
local notation:max "Qs" => NormedSpace
local notation:max "Qt" => PartialDiffeomorph
local notation:max "Qu" => AbsolutelyContinuousOnInterval
local notation:max "Qv" => ContMDiff
local notation:max "Qw" => OpenPartialHomeomorph
local notation:max "Qx" => MeasurableSpace
local notation:max "Qy" => MeasurableSet
local notation:max "Qz" => IntervalIntegrable
local notation:max "Ja" => IsContinuousRiemannianBundle
local notation:max "Jb" => ContinuousAt
local notation:max "Jc" => DifferentiableAt
local notation:max "Jd" => ContinuousMap
local notation:max "Je" => CompleteSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology ContDiff SchwartzMap Convolution
namespace PoincareMT
theorem uz5 {K : Set aW} (hK : Qm K)
    {f : aW → ℝ} (hf : Qe ℝ 1 f) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ g : 𝓢(aW, ℝ), ∀ x ∈ K,
      dist (g x) (f x) < epsilon ∧ dist (fderiv ℝ g x) (fderiv ℝ f x) < epsilon := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : aW)
  let oF : ContDiffBump (0 : aW) := ⟨R, R + 1, hR, by linarith⟩
  let F := fun x => oF x * f x
  have hF : Qe ℝ 1 F := oF.contDiff.mul hf
  have hFc : Qg F := oF.hasCompactSupport.mul_right
  have iJ (x : aW) (hx : x ∈ K) : F =ᶠ[𝓝 x] f := by
    filter_upwards [oF.eventuallyEq_one_of_mem_ball (hKR hx)] with y hy
    simp only [F, hy, Pi.one_apply, one_mul]
  obtain ⟨r0, hr0, h0⟩ := M40.fah
    (μ := volume) (hFc.uniformContinuous_of_continuous hF.continuous) hepsilon
  obtain ⟨r1, hr1, h1⟩ := M40.fah
    (μ := volume) ((hFc.fderiv ℝ).uniformContinuous_of_continuous
      (hF.continuous_fderiv one_ne_zero)) hepsilon
  let r := min r0 r1 / 2
  have hr : 0 < r := half_pos (lt_min hr0 hr1)
  let phi : ContDiffBump (0 : aW) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let G := M40.bzT volume phi F
  have hG : Qe ℝ ∞ G :=
    M40.gmW phi hF.continuous.locallyIntegrable
  have hDG (x : aW) : fderiv ℝ G x =
      M40.bzT volume phi (fderiv ℝ F) x :=
    (hFc.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ)
      ((phi.continuous_normed (μ := volume)).locallyIntegrable) hF x).fderiv
  let g : 𝓢(aW, ℝ) := oF.hasCompactSupport.mul_right.toSchwartzMap
    (oF.contDiff.mul hG)
  refine ⟨g, ?_⟩
  intro x hx
  have gnT : (g : aW → ℝ) =ᶠ[𝓝 x] G := by
    filter_upwards [oF.eventuallyEq_one_of_mem_ball (hKR hx)] with y hy
    change oF y * G y = G y
    rw [hy, Pi.one_apply, one_mul]
  rw [gnT.self_of_nhds, gnT.fderiv_eq, ← (iJ x hx).self_of_nhds,
    ← (iJ x hx).fderiv_eq, hDG]
  exact ⟨h0 phi ((half_lt_self (lt_min hr0 hr1)).le.trans (min_le_left _ _)) x,
    h1 phi ((half_lt_self (lt_min hr0 hr1)).le.trans (min_le_right _ _)) x⟩
end PoincareMT
end
end
section
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
open Proofs.lT
private theorem lbE {s t : ℝ} :
    lO s = lO t ↔ Circle.exp s = Circle.exp t := by
  rw [← c7A s,
    ← c7A t,
    enq.injective.eq_iff]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
theorem oAC {X : Type*} [Qb X]
    {S : Set X} (hS : IsPreconnected S) {u v : X → ℝ} {k : ℝ} (hk : k ≠ 0)
    (hu : Qh u S) (hv : Qh v S)
    (auN : ∀ x ∈ S, lO (k * u x) = lO (k * v x))
    {a : X} (ha : a ∈ S) :
    ∀ x ∈ S, u x = v x + (u a - v a) := by
  have hzero (x : X) (hx : x ∈ S) : Circle.exp (k * (u x - v x)) = 1 := by
    rw [mul_sub, Circle.exp_sub, (lbE.mp (auN x hx)), div_self']
  have heq := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hS
    (continuousOn_const.mul (hu.sub hv)) continuousOn_const
    (show EqOn (Circle.exp ∘ fun x => k * (u x - v x))
      (Circle.exp ∘ fun _ => k * (u a - v a)) S from
        fun x hx => (hzero x hx).trans (hzero a ha).symm) ha rfl
  intro x hx
  have h := mul_left_cancel₀ hk (heq hx)
  change u x - v x = u a - v a at h
  linarith
theorem uuH {k u v : ℝ}
    (auN : lO (k * u) = lO (k * v)) (t : ℝ) :
    lO (k * (t + (u - v))) = lO (k * t) := by
  apply lbE.mpr
  rw [mul_add, mul_sub, Circle.exp_add, Circle.exp_sub,
    lbE.mp auN, div_self', mul_one]
end PoincareMT
end
end
section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
namespace PoincareMT
theorem oCT
    {a b : ℝ} (hab : a < b) {u q : ℝ → ℝ}
    (hu : IntegrableOn u (Icc a b) volume) (hq : Qh q (Icc a b))
    (aaj : ∀ phi : ℝ → ℝ, Qe ℝ ∞ phi → Qg phi →
      tsupport phi ⊆ Ioo a b →
      (∫ x in Icc a b, deriv phi x * u x) = -(∫ x in Icc a b, phi x * q x)) :
    ∃ U : ℝ → ℝ, Qh U (Icc a b) ∧ u =ᵐ[volume.restrict (Icc a b)] U ∧
      ∀ x ∈ Ioo a b, Qk U (q x) x := by
  have hui := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hu
  have hqi : Qz q volume a b := hq.intervalIntegrable_of_Icc hab.le
  obtain ⟨c, hc⟩ := M08.eNe hab u q hui hqi (by
    intro phi hp hc hs
    simpa only [intervalIntegral.integral_of_le hab.le,
      ← integral_Icc_eq_integral_Ioc, smul_eq_mul] using aaj phi hp hc hs)
  let U : ℝ → ℝ := fun x => c + ∫ y in a..x, q y
  have hU : Qh U (Icc a b) := by
    have hh := intervalIntegral.continuousOn_primitive_interval' hqi left_mem_uIcc
    rw [uIcc_of_le hab.le] at hh
    exact continuousOn_const.add hh
  have hd := (M08.erq hab U q hq (by
    intro x _
    simp only [U, intervalIntegral.integral_same, add_zero])).1
  exact ⟨U, hU, hc, fun x hx =>
    (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)⟩
theorem uAG
    {a b : ℝ} (hab : a < b) {u q : ℝ → ℝ}
    (hu : Qh u (Icc a b)) (hq : Qh q (Icc a b))
    (aaj : ∀ phi : ℝ → ℝ, Qe ℝ ∞ phi → Qg phi →
      tsupport phi ⊆ Ioo a b →
      (∫ x in Icc a b, deriv phi x * u x) = -(∫ x in Icc a b, phi x * q x)) :
    ∀ x ∈ Ioo a b, Qk u (q x) x := by
  obtain ⟨U, hU, heq, hd⟩ := oCT hab
    (hu.integrableOn_compact isCompact_Icc) hq aaj
  have hp := Measure.eqOn_Icc_of_ae_eq volume hab.ne heq hu hU
  intro x hx
  apply (hd x hx).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact hp (Ioo_subset_Icc_self hy)
theorem utz
    {a b alpha beta : ℝ} (hab : a < b) (hsign : 0 ≤ alpha * beta)
    {u v V : ℝ → ℝ} (hu : IntegrableOn u (Icc a b) volume)
    (hV : Qh V (Icc a b)) (hv : v =ᵐ[volume.restrict (Icc a b)] V)
    (hVa : V a = 0) (hVb : V b = 0)
    (fO : ∀ phi : ℝ → ℝ, Qe ℝ ∞ phi → Qg phi →
      tsupport phi ⊆ Ioo a b →
      (∫ x in Icc a b, deriv phi x * v x) =
        -(∫ x in Icc a b, phi x * (alpha * u x)))
    (kJ : ∀ phi : ℝ → ℝ, Qe ℝ ∞ phi → Qg phi →
      tsupport phi ⊆ Ioo a b →
      (∫ x in Icc a b, deriv phi x * u x) =
        -(∫ x in Icc a b, phi x * (beta * v x))) :
    v =ᵐ[volume.restrict (Icc a b)] (fun _ => 0) ∧
      (fun x => alpha * u x) =ᵐ[volume.restrict (Icc a b)] (fun _ => 0) := by
  have bVN : ∀ phi : ℝ → ℝ, Qe ℝ ∞ phi → Qg phi →
      tsupport phi ⊆ Ioo a b →
      (∫ x in Icc a b, deriv phi x * u x) =
        -(∫ x in Icc a b, phi x * (beta * V x)) := by
    intro phi hp hc hs
    rw [kJ phi hp hc hs]
    congr 1
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
  obtain ⟨U, hU, huU, hdU⟩ := oCT
    (q := fun x => beta * V x) hab hu
    (continuousOn_const.mul hV) bVN
  have hdV : ∀ x ∈ Ioo a b, Qk V (alpha * U x) x := by
    apply uAG (q := fun x => alpha * U x) hab hV
      (continuousOn_const.mul hU)
    intro phi hp hc hs
    calc
      _ = ∫ x in Icc a b, deriv phi x * v x := by
        apply integral_congr_ae
        filter_upwards [hv] with x hx
        rw [hx]
      _ = -(∫ x in Icc a b, phi x * (alpha * u x)) := fO phi hp hc hs
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [huU] with x hx
        rw [hx]
  have hzero : EqOn V (fun _ => 0) (Icc a b) :=
    uAH hV hdV
      (fun x hx => by
        have hd : Qk (fun y => alpha * U y)
            (0 * U x + alpha * (beta * V x)) x :=
          (hasDerivAt_const x alpha).mul (hdU x hx)
        simpa only [zero_mul, zero_add, mul_assoc] using hd)
      (fun _ _ => hsign) hVa hVb
  have hI : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ Ioo a b := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  constructor
  · filter_upwards [hv, ae_restrict_mem measurableSet_Icc] with x hx hxI
    exact hx.trans (hzero hxI)
  · filter_upwards [huU, hI] with x hx hxI
    rw [hx]
    have heq : V =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
      exact hzero (Ioo_subset_Icc_self hy)
    exact (hdV x hxI).unique ((hasDerivAt_const x 0).congr_of_eventuallyEq heq)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)}
theorem jur
    (hcompact : Qm (Set.univ : Set M))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    BddAbove
      (Set.range (fun x : M => (F.connection t).iQ x)) := by
  have aox : Qh
      (fun p : ℝ × M => (F.connection p.1).iQ p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
    have h := (M04.contMDiffOn_flow_curvatureDerivativeEnergy F 0).continuousOn.sqrt
    apply h.congr
    intro p _hp
    dsimp only
    rw [aO.aXU]
    exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
  have sO : Qh
      (fun x : M => (F.connection t).iQ x) (Set.univ : Set M) := by
    have hmap : MapsTo (fun x : M => (t, x)) (Set.univ : Set M)
        (Set.Icc a b ×ˢ Set.univ) := by
      intro x _
      exact ⟨ht, mem_univ x⟩
    simpa only [Function.comp_def, id_eq] using
      aox.comp (continuousOn_const.prodMk continuousOn_id) hmap
  rcases hcompact.bddAbove_image sO with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hK ⟨x, mem_univ _, rfl⟩
theorem k6L
    (hcompact : Qm (Set.univ : Set M)) :
    Qh (dPH F) (Set.Icc a b) := by
  let J : Set ℝ := Set.Icc a b
  let f : J → M → ℝ := fun t x =>
    (F.connection (t : ℝ)).iQ x
  have aox : Qh
      (fun p : ℝ × M => (F.connection p.1).iQ p.2)
      (J ×ˢ Set.univ) := by
    have h := (M04.contMDiffOn_flow_curvatureDerivativeEnergy F 0).continuousOn.sqrt
    apply h.congr
    intro p _hp
    dsimp only
    rw [aO.aXU]
    exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
  let q : J × M → (J ×ˢ (Set.univ : Set M)) := fun p =>
    ⟨(p.1.1, p.2), ⟨p.1.2, mem_univ _⟩⟩
  have hq : Qj q := by
    exact (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk
      (fun _ => ⟨by simp, mem_univ _⟩))
  have uc8 : Qj (Function.uncurry f) := by
    have hk := aox.domRestrict
    have hc := hk.comp hq
    change Continuous (fun p : J × M =>
      (F.connection (p.1 : ℝ)).iQ p.2)
    simpa [f, q, Function.comp_def] using hc
  have hs := IsCompact.continuous_sSup (f := f) hcompact uc8
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : J => dPH F (t : ℝ))
  simpa [f, dPH] using hs
theorem otQ
    {t : ℝ}
    (hbounded : BddAbove
      (Set.range (fun x : M => (F.connection t).iQ x))) :
    0 ≤ dPH F t := by
  let S : Set ℝ := Set.range (fun x : M => (F.connection t).iQ x)
  by_cases hS : S.Nonempty
  · obtain ⟨_, x, rfl⟩ := hS
    exact (Real.sqrt_nonneg _).trans (le_csSup hbounded (Set.mem_range_self x))
  · have bSz : S = (∅ : Set ℝ) := not_nonempty_iff_eq_empty.mp hS
    rw [show dPH F t = sSup S by rfl, bSz, Real.sSup_empty]
theorem otS
    {t : ℝ}
    (hbounded : BddAbove
      (Set.range (fun x : M => (F.connection t).iQ x)))
    (x : M) :
    (F.connection t).iQ x ≤ dPH F t :=
  le_csSup hbounded (Set.mem_range_self x)
end PoincareMT
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
open Proofs.lT
theorem un7 (i : Fin 2) (t : ℝ) :
    (lO t) i • lO t + (aoc t) i • aoc t =
      EuclideanSpace.single i 1 := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [lO, aoc] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]
theorem un8 (i : Fin 2) :
    Qe ℝ 1 (fun t => aoc t i) := by
  fin_cases i
  · simpa [aoc] using Real.contDiff_sin.neg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  · simpa [aoc] using Real.contDiff_cos.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
theorem un9 (i : Fin 2) (t : ℝ) :
    Qk (fun s => aoc s i) (-lO t i) t := by
  fin_cases i
  · simpa +instances [aoc, lO] using! (Real.hasDerivAt_sin t).neg
  · simpa +instances [aoc, lO] using! Real.hasDerivAt_cos t
variable {E : Type*} [Ql E] [Qs ℝ E]
def d6y (f : aW → E) (i : Fin 2) (p : ℝ × ℝ) : E :=
  (p.1 * lO p.2 i) • f (p.1 • lO p.2)
def dP0 (f : aW → E) (i : Fin 2) (p : ℝ × ℝ) : E :=
  aoc p.2 i • f (p.1 • lO p.2)
theorem oyi {f : aW → E} (hf : Qe ℝ 1 f) (i : Fin 2) :
    Qe ℝ 1 (d6y f i) ∧ Qe ℝ 1 (dP0 f i) := by
  have hp : Qe ℝ 1 (fun p : ℝ × ℝ => p.1 • lO p.2) :=
    contDiff_fst.smul ((aDi.of_le (by simp)).comp contDiff_snd)
  have hc : Qe ℝ 1 (fun t => lO t i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (aDi.of_le (by simp))
  exact ⟨(contDiff_fst.mul (hc.comp contDiff_snd)).smul (hf.comp hp),
    ((un8 i).comp contDiff_snd).smul (hf.comp hp)⟩
theorem un5 {f : aW → E} (hf : Qe ℝ 1 f)
    (i : Fin 2) (p : ℝ × ℝ) :
    fderiv ℝ (d6y f i) p (1, 0) +
      fderiv ℝ (dP0 f i) p (0, 1) =
        p.1 • fderiv ℝ f (p.1 • lO p.2) (EuclideanSpace.single i 1) := by
  obtain ⟨hR, hT⟩ := oyi hf i
  have hrad : Qk (fun r : ℝ => r • lO p.2) (lO p.2) p.1 := by
    simpa +instances only [one_smul, id_eq] using!
      (hasDerivAt_id p.1).smul_const (lO p.2)
  have hfr := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt p.1 hrad
  have hr0 := ((hasDerivAt_id p.1).mul_const (lO p.2 i)).smul hfr
  have hr1 := (hR.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hr : fderiv ℝ (d6y f i) p (1, 0) =
      (p.1 * lO p.2 i) • fderiv ℝ f (p.1 • lO p.2) (lO p.2) +
        lO p.2 i • f (p.1 • lO p.2) := by
    simpa only [one_mul, id_eq, Function.comp_def] using hr1.unique hr0
  have hang := (b4w p.2).const_smul p.1
  have hft := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt p.2 hang
  have ht0 := (un9 i p.2).smul hft
  have ht1 := (hT.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have ht : fderiv ℝ (dP0 f i) p (0, 1) =
      aoc p.2 i • fderiv ℝ f (p.1 • lO p.2) (p.1 • aoc p.2) +
        (-lO p.2 i) • f (p.1 • lO p.2) := ht1.unique ht0
  rw [hr, ht, map_smul, ← un7 i p.2, map_add, map_smul, map_smul]
  module
theorem un4 (f : aW → E) (i : Fin 2) (r : ℝ) :
    dP0 f i (r, Real.pi) = dP0 f i (r, -Real.pi) := by
  have ha : lO Real.pi = lO (-Real.pi) := by
    ext j
    fin_cases j <;> simp [lO]
  have hv : aoc Real.pi = aoc (-Real.pi) := by
    ext j
    fin_cases j <;> simp [aoc]
  simp only [dP0, ha, hv]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
open Proofs.lT
def aSK {circumference : ℝ} (q : Qo circumference) : aW :=
  !₂[(AddCircle.toCircle q : ℂ).re, (AddCircle.toCircle q : ℂ).im]
theorem dmt {circumference : ℝ}
    (C : oY.a37 circumference) (x : ℝ) :
    aSK (C.quotient x) = lO (c9 / circumference * x) := by
  ext i
  fin_cases i <;>
    simp only [aSK, oY.a37.quotient,
      AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, lO, c9]
theorem urO {circumference : ℝ}
    (C : oY.a37 circumference) (q : C.Point) :
    ‖aSK q‖ = 1 := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    rw [show aSK (x : AddCircle circumference) =
      lO (c9 / circumference * x) from dmt C x]
    exact amC _
theorem urP {circumference : ℝ}
    (C : oY.a37 circumference) :
    let := C.chartedSpace
    ContMDiff (𝓡 1) (𝓡 2) ∞ (@aSK circumference) := by
  let := C.chartedSpace
  change ContMDiff (𝓡 1) (𝓡 2) ∞ (@aSK circumference)
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    let hloc := C.eLM x
    have oA : aSK =ᶠ[𝓝 (C.quotient x)]
        (fun q => lO (c9 / circumference * hloc.localInverse q)) := by
      filter_upwards [hloc.localInverse_eventuallyEq_right] with q hq
      change C.quotient (hloc.localInverse q) = q at hq
      exact (congrArg aSK hq).symm.trans
        (dmt C _)
    have hangle : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞
        (fun y : ℝ => lO (c9 / circumference * y)) :=
      (aDi.comp (contDiff_const.mul contDiff_id)).contMDiff
    exact (hangle.contMDiffAt.comp _ hloc.localInverse_contMDiffAt).congr_of_eventuallyEq oA
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution
namespace PoincareMT
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak q6
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem uoc {m : ℕ}
    {u : Plane → Qa ℝ (Fin m)}
    {p : Fin 2 → Plane → Qa ℝ (Fin m)}
    (hu : MemLp u 2 (volume.restrict (Metric.ball 0 2)))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 2)))
    (hw : ∀ i b, aaK i (fun y => p i y b) (fun y => u y b)
      (Metric.ball 0 2)) {K beta : ℝ} (hK : 0 ≤ K) (aam : 0 < beta)
    (zQ : ∀ i : Fin 2, ∀ a ∈ Metric.closedBall (0 : Plane) 1,
      ∀ r ∈ Ioc (0 : ℝ) 1,
        (∫ y in Metric.ball a r, ‖p i y‖ ^ 2) ≤ K * r ^ beta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ U : Plane → Qa ℝ (Fin m),
      Qh U (Metric.closedBall 0 (1 / 2)) ∧
      U =ᵐ[volume.restrict (Metric.ball 0 (1 / 2))] u ∧
      ∀ x ∈ Metric.closedBall (0 : Plane) (1 / 2),
        ∀ y ∈ Metric.closedBall (0 : Plane) (1 / 2),
        dist (U x) (U y) ≤ C * (dist x y) ^ (beta / 2) := by
  let alpha := beta / 2
  have aal : 0 < alpha := half_pos aam
  let q : ℝ := (1 / 16 : ℝ) ^ alpha
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 16) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) aal
  let b : ℝ := 16 * q
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  let r : ℕ → ℝ := fun j => (1 / 16 : ℝ) ^ (j + 1)
  have hr (j : ℕ) : 0 < r j := pow_pos (by norm_num) _
  have hr1 (j : ℕ) : r j ≤ 1 / 16 := by
    dsimp only [r]
    rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num)
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num))
  have hrs (j : ℕ) : r (j + 1) ≤ r j := by
    change (1 / 16 : ℝ) ^ ((j + 1) + 1) ≤ (1 / 16 : ℝ) ^ (j + 1)
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (by norm_num)
  have aoK (j : ℕ) : (r j) ^ alpha = q ^ (j + 1) :=
    (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 16) alpha (j + 1)).symm
  have jg (j : ℕ) : (r j) ^ alpha / r j = b ^ (j + 1) := by
    rw [aoK]
    change q ^ (j + 1) / (1 / 16 : ℝ) ^ (j + 1) = _
    rw [← div_pow]
    congr 1
    dsimp only [b]
    ring
  let U0 := (Metric.ball (0 : Plane) 2).indicator u
  have hU0 : LocallyIntegrable U0 volume := e90 hu
  let v : ℕ → Plane → Qa ℝ (Fin m) := fun j =>
    azq (hr j) ⋆[lsmul ℝ ℝ, volume] U0
  let D := 8 * Real.sqrt Real.pi * Real.sqrt K / Real.pi
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let C0 := D * b
  have hC0 : 0 ≤ C0 := mul_nonneg hD hb
  have hv (j : ℕ) : Qe ℝ ∞ (v j) :=
    (bOg (hr j)).contDiff_convolution_left (lsmul ℝ ℝ)
      (crc (hr j)) hU0
  have hd (j : ℕ) (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) (3 / 4)) :
      ‖fderiv ℝ (v j) x‖ ≤ C0 * b ^ j := by
    have hh := uod hu hp hw hK zQ
      (hr j) (hr1 j) x hx
    change ‖fderiv ℝ (v j) x‖ ≤ D * (r j) ^ alpha / r j at hh
    rw [mul_div_assoc, jg, pow_succ] at hh
    exact hh.trans_eq (by dsimp only [C0]; ring)
  have hlip (j : ℕ) (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) (3 / 4))
      (y : Plane) (hy : y ∈ Metric.closedBall (0 : Plane) (3 / 4)) :
      dist (v j x) (v j y) ≤ C0 * b ^ j * dist x y := by
    simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hv j).differentiable (by simp) z) (hd j) (convex_closedBall _ _) hy hx
  have hstep (j : ℕ) (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) (1 / 2)) :
      dist (v j x) (v (j + 1) x) ≤ 2 * C0 * q ^ j := by
    have hh := nTa hU0 (hr j) (hr (j + 1)) (hrs j) (hr1 j)
      (by positivity : 0 ≤ C0 * b ^ j) (by positivity : 0 ≤ C0 * b ^ (j + 1))
      (hlip j) (hlip (j + 1)) x hx
    have hprod : b ^ j * r j = (1 / 16 : ℝ) * q ^ j := by
      dsimp only [r]
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      have hmul : b * (1 / 16 : ℝ) = q := by dsimp only [b]; ring
      rw [hmul]
      ring
    have heq : (C0 * b ^ j + C0 * b ^ (j + 1)) * r j =
        (1 / 16 + q) * C0 * q ^ j := by
      calc
        _ = C0 * (1 + b) * (b ^ j * r j) := by rw [pow_succ]; ring
        _ = _ := by rw [hprod]; dsimp only [b]; ring
    rw [heq] at hh
    exact hh.trans (by nlinarith [mul_nonneg hC0 (pow_nonneg hq.le j)])
  have kF : Metric.closedBall (0 : Plane) (1 / 2) ⊆ Metric.closedBall 0 (3 / 4) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have h6A (j : ℕ) (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) (1 / 2))
      (y : Plane) (hy : y ∈ Metric.closedBall (0 : Plane) (1 / 2)) :
      dist (v j x) (v j y) ≤ (2 * C0) * (16 * (1 / 16 : ℝ) ^ alpha) ^ j * dist x y := by
    exact (hlip j x (kF hx) y (kF hy)).trans (by
      change C0 * b ^ j * dist x y ≤ 2 * C0 * b ^ j * dist x y
      nlinarith [mul_nonneg (mul_nonneg hC0 (pow_nonneg hb j)) (dist_nonneg (x := x) (y := y))])
  obtain ⟨U, hlim, hcont, -, aru⟩ := uoe
    (by positivity : 0 ≤ 2 * C0) aal (fun j => (hv j).continuous.continuousOn)
    hstep h6A
  have bBO : Tendsto r atTop (𝓝 0) := by
    simpa only [r, pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
        (by norm_num : (1 / 16 : ℝ) < 1)).mul_const (1 / 16)
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := fun j => bxz (hr j)) bBO
    (Eventually.of_forall fun j => (show r j ≤ 2 * (r j / 2) by linarith)) hU0
  refine ⟨(2 * (2 * C0) / (1 - q) + 2 * C0) / q, by positivity, U, hcont, ?_, ?_⟩
  · filter_upwards [hae.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with x fDT hx
    have hlim' := hlim.tendsto_at (Metric.ball_subset_closedBall hx)
    change Tendsto (fun j => v j x) atTop (𝓝 (U0 x)) at fDT
    exact (tendsto_nhds_unique hlim' fDT).trans
      (indicator_of_mem (Metric.ball_subset_ball (by norm_num) hx) u)
  · intro x hx y hy
    have hxy : dist x y ≤ 1 := by
      have hx' := Metric.mem_closedBall.mp hx
      have hy' := Metric.mem_closedBall.mp hy
      have ht := dist_triangle x (0 : Plane) y
      rw [dist_comm (0 : Plane) y] at ht
      linarith
    exact aru x hx y hy hxy
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT
open Proofs.lT
private theorem cfM :
    pJ =ᵐ[volume] interior pJ := by
  apply ae_eq_set.mpr
  exact ⟨ouw, by rw [sdiff_eq_empty.mpr interior_subset]; simp⟩
theorem ue2 (F : aW → ℝ) (hF : Qj F) :
    (∫ p in pJ, F p) =
      ∫ x in Icc (0 : ℝ) c9, ∫ s in Icc (0 : ℝ) 1, F (g8 x s) := by
  let T := Icc (0 : ℝ) c9 ×ˢ Icc (0 : ℝ) 1
  have hT : Qy T := measurableSet_Icc.prod measurableSet_Icc
  have heq (q : ℝ × ℝ) : bl5.symm q = g8 q.1 q.2 := by
    ext i
    fin_cases i <;> rfl
  have hmem (q : ℝ × ℝ) : bl5.symm q ∈ pJ ↔ q ∈ T := by
    rw [heq]
    change (0 ≤ q.1 ∧ q.1 ≤ c9 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1) ↔
      (0 ≤ q.1 ∧ q.1 ≤ c9) ∧ (0 ≤ q.2 ∧ q.2 ≤ 1)
    tauto
  have hcont : Qj (fun q : ℝ × ℝ => F (g8 q.1 q.2)) := by
    apply hF.comp
    unfold g8
    fun_prop
  have hInt : IntegrableOn (fun q : ℝ × ℝ => F (g8 q.1 q.2)) T
      (volume.prod volume) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  calc
    _ = ∫ p, pJ.indicator F p :=
      (integral_indicator cZR).symm
    _ = ∫ q : ℝ × ℝ, pJ.indicator F (bl5.symm q) :=
      (d3n.symm.integral_comp' _).symm
    _ = ∫ q in T, F (g8 q.1 q.2) := by
      rw [← integral_indicator hT]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun q => by
        by_cases hq : q ∈ T
        · simp only [indicator_of_mem ((hmem q).mpr hq), indicator_of_mem hq]
          exact congrArg F (heq q)
        · simp only [indicator_of_notMem (mt (hmem q).mp hq), indicator_of_notMem hq]
    _ = _ := setIntegral_prod _ hInt
theorem gt7 (F : aW → ℝ) (hF : Qj F) :
    (∫ p in interior pJ, F p) =
      ∫ x in Icc (0 : ℝ) c9, ∫ s in Icc (0 : ℝ) 1, F (g8 x s) := by
  rw [← setIntegral_congr_set cfM]
  exact ue2 F hF
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace PoincareMT
open bOV
theorem umD
    (f : ℕ → aW → ℝ)
    (hf : ∀ j, MemLp (f j) 2 (volume.restrict (interior pJ)))
    {A : ℝ} (hA : ∀ j p, ‖f j p‖ ≤ A)
    (hlocal : ∀ (phi : aW → ℝ), Qe ℝ (⊤ : ℕ∞) phi →
      Qg phi → tsupport phi ⊆ interior pJ →
      ∃ hV : ∀ j, MemLp (fun p => phi p * f j p) 2 volume,
        Qm (closure (range (fun j => (hV j).toLp (fun p => phi p * f j p))))) :
    ∃ hU : ∀ j, MemLp ((interior pJ).indicator (f j)) 2 volume,
      Qm (closure (range (fun j => (hU j).toLp
        ((interior pJ).indicator (f j))))) := by
  let S := interior pJ
  have hS : Qy S := isOpen_interior.measurableSet
  have hfinite : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top dmp (measure_mono interior_subset)
  let : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hfinite.lt_top⟩
  have hA0 : 0 ≤ A := (norm_nonneg (f 0 0)).trans (hA 0 0)
  have hf2 (j : ℕ) (p : aW) : (f j p) ^ 2 ≤ A ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg (f j p)) hA0).mpr (hA j p)
  have hU (j : ℕ) : MemLp (S.indicator (f j)) 2 volume :=
    (memLp_indicator_iff_restrict hS).mpr (hf j)
  let U (j : ℕ) := (hU j).toLp (S.indicator (f j))
  have hTB : TotallyBounded (range U) := by
    apply Metric.totallyBounded_iff.mpr
    intro epsilon hepsilon
    let delta := (epsilon / 2) ^ 2 / (A ^ 2 + 1)
    have hdelta : 0 < delta := div_pos (sq_pos_of_pos (half_pos hepsilon)) (by positivity)
    obtain ⟨K, hKS, hK, cQ⟩ := hS.exists_isCompact_sdiff_lt hfinite
      (ENNReal.ofReal_pos.mpr hdelta).ne'
    obtain ⟨rho, phi, -, -, jw, hc, hrange, hone, hs⟩ :=
      Poincare.Analysis.Sobolev.Euclidean.gmA
        hK isOpen_interior hKS
    obtain ⟨hV, hcompact⟩ := hlocal phi jw hc hs
    let V (j : ℕ) := (hV j).toLp (fun p => phi p * f j p)
    have zL (j : ℕ) : dist (U j) (V j) < epsilon / 2 := by
      rw [dist_eq_norm]
      apply (sq_lt_sq₀ (norm_nonneg _) (half_pos hepsilon).le).mp
      let w : aW → ℝ := fun p => S.indicator (f j) p - phi p * f j p
      have hw : MemLp w 2 volume := (hU j).sub (hV j)
      have abY (p : aW) (hp : p ∉ S \ K) : w p = 0 := by
        by_cases hpS : p ∈ S
        · have hpK : p ∈ K := by simpa only [Set.mem_sdiff, hpS, true_and, not_not] using hp
          have hp1 := hone p (Metric.self_subset_cthickening K hpK)
          simp only [w, indicator_of_mem hpS, hp1, one_mul, sub_self]
        · have hp0 : phi p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hpS (hs h))
          simp only [w, indicator_of_notMem hpS, hp0, zero_mul, sub_self]
      have hbound (p : aW) (hp : p ∈ S \ K) : w p ^ 2 ≤ A ^ 2 := by
        have bvx := hrange (mem_range_self p)
        have hp1 : (1 - phi p) ^ 2 ≤ 1 := by nlinarith [bvx.1, bvx.2]
        simp only [w, indicator_of_mem hp.1]
        nlinarith [mul_le_mul_of_nonneg_right hp1 (sq_nonneg (f j p)), hf2 j p]
      have umE : volume.real (S \ K) < delta := ENNReal.toReal_lt_of_lt_ofReal cQ
      have b0s : delta * A ^ 2 < (epsilon / 2) ^ 2 := by
        dsimp only [delta]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < A ^ 2 + 1)]
        nlinarith [sq_pos_of_pos (half_pos hepsilon)]
      calc
        ‖U j - V j‖ ^ 2 = ∫ p, w p ^ 2 := by
          dsimp only [U, V]
          rw [← MemLp.toLp_sub, eqI]
          rfl
        _ = ∫ p in S \ K, w p ^ 2 := by
          symm
          exact setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun p hp => by rw [abY p hp]; norm_num)
        _ ≤ ∫ _p in S \ K, A ^ 2 :=
          setIntegral_mono_on hw.integrable_sq.integrableOn
            (integrableOn_const (ne_top_of_le_ne_top hfinite (measure_mono sdiff_subset)))
            (hS.diff hK.measurableSet) hbound
        _ = volume.real (S \ K) * A ^ 2 := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ delta * A ^ 2 := mul_le_mul_of_nonneg_right umE.le (sq_nonneg A)
        _ < (epsilon / 2) ^ 2 := b0s
    obtain ⟨centers, akf, hcover⟩ := Metric.totallyBounded_iff.mp hcompact.totallyBounded
      (epsilon / 2) (half_pos hepsilon)
    refine ⟨centers, akf, ?_⟩
    rintro _ ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hcover (subset_closure (mem_range_self j)))
    obtain ⟨k8H, hv⟩ := mem_iUnion.mp hv
    apply mem_iUnion.mpr
    refine ⟨v, mem_iUnion.mpr ⟨k8H, ?_⟩⟩
    rw [Metric.mem_ball] at hv ⊢
    exact (dist_triangle (U j) (V j) v).trans_lt (by linarith [zL j])
  exact ⟨hU, hTB.closure.isCompact_of_isClosed isClosed_closure⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT.agK
open Poincare.Analysis.Sobolev
open Weak Euclidean aPG
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Half" => Set.preimage (fun p : Plane => p 0) (Ioi (0 : ℝ))
theorem ujg
    {u U : Plane → ℝ} (hc : Qg u) (hu : ac4 3 2 u Half)
    {O : Set Plane} (hO : IsOpen O) (hOH : O ⊆ Half)
    (hUs : Qp ℝ ∞ U O) (hU : U =ᵐ[volume.restrict O] u) :
    ∃ J : Plane → Plane →L[ℝ] ℝ, Qj J ∧ EqOn (fderiv ℝ U) J O := by
  obtain ⟨G, hGc, hG⟩ := owm hc hu
  have hpart (i : Fin 2) : EqOn
      (fun x => fderiv ℝ U x (EuclideanSpace.single i 1)) (G i) O := by
    let v := afg 2 i u Half
    have hv : MemLp v 2 (volume.restrict O) :=
      (aXW hu.aDZ i).mono_measure
        (Measure.restrict_mono hOH le_rfl)
    let p : Lp ℝ 2 (volume.restrict O) := hv.toLp v
    have hp : (p : Plane → ℝ) =ᵐ[volume.restrict O] v := hv.coeFn_toLp
    have hw : aaK i v u O :=
      (aMo hu.aDZ i).restrict hO hOH
    have hpd : (p : Plane → ℝ) =ᵐ[volume.restrict O]
        fun x => fderiv ℝ U x (EuclideanSpace.single i 1) := by
      apply atf.n0x hO hUs hU
      intro phi jw bKZ bK0
      calc
        _ = -(∫ x in O, v x * phi x) := hw phi jw bKZ bK0
        _ = -(∫ x in O, p x * phi x) := by
          congr 1
          apply integral_congr_ae
          filter_upwards [hp] with x hx
          rw [hx]
    have hpg : (p : Plane → ℝ) =ᵐ[volume.restrict O] G i :=
      hp.trans (ae_restrict_of_ae_restrict_of_subset hOH (hG i))
    apply Measure.eqOn_open_of_ae_eq (hpd.symm.trans hpg) hO
      ((hUs.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const)
      (hGc i).continuousOn
  let J : Plane → Plane →L[ℝ] ℝ := fun x => q6.c7F (fun i => G i x)
  have hJ : Qj J := by
    have h (i : Fin 2) :=
      (ContinuousLinearMap.smulRightL ℝ Plane ℝ (EuclideanSpace.proj i)).continuous.comp (hGc i)
    exact (h 0).add (h 1)
  refine ⟨J, hJ, ?_⟩
  intro x hx
  rw [← q6.kK5 (fderiv ℝ U x)]
  apply congrArg q6.c7F
  funext i
  exact hpart i hx
theorem k8b
    {u U : Plane → ℝ} (hc : Qg u) (hu : ac4 3 2 u Half)
    {O : Set Plane} (hO : IsOpen O) (hconv : Convex ℝ O) (hOH : O ⊆ Half)
    (hUs : Qp ℝ ∞ U O) (hU : U =ᵐ[volume.restrict O] u)
    (hUc : Qh U (closure O)) :
    ∃ J : Plane → Plane →L[ℝ] ℝ, Qj J ∧
      EqOn (fderiv ℝ U) J O ∧
      ∀ x, HasFDerivWithinAt U (J x) (closure O) x := by
  obtain ⟨J, hJ, hUJ⟩ := ujg hc hu hO hOH hUs hU
  refine ⟨J, hJ, hUJ, ?_⟩
  intro x
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (hUs.differentiableOn (by simp)) hconv hO
    (fun y hy => (hUc y hy).mono subset_closure)
  apply ((hJ.continuousAt (x := x)).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hUJ hy).symm
end PoincareMT.agK
end
end
section
open Set Function Filter
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT.agK
variable {E F N : Type*}
  [Ql E] [Qs ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [MetricSpace N] [Qc F N]
theorem ujj (f : E → N) {K O : Set E}
    (hK : Qm K) (hO : IsOpen O) (hKO : K ⊆ O) (hf : Qh f O) :
    ∃ (n : ℕ) (c : Fin n → N) (rho : Fin n → E → ℝ) (margin : ℝ),
      0 < margin ∧
      (∀ i, Qe ℝ ∞ (rho i)) ∧
      (∀ i x, rho i x ∈ Icc 0 1) ∧
      (∀ i, Qm (tsupport (rho i))) ∧
      (∀ i, tsupport (rho i) ⊆ O) ∧
      (∀ x ∈ K, ∃ i, rho i =ᶠ[𝓝 x] 1) ∧
      (∀ f' : E → N, (∀ x, dist (f' x) (f x) < margin) →
        ∀ i, MapsTo f' (tsupport (rho i)) (chartAt F (c i)).source) := by
  classical
  have kMh (x : K) : ∃ rho : SmoothBumpFunction 𝓘(ℝ, E) (x : E),
      tsupport rho ⊆ O ∩ f ⁻¹' (chartAt F (f x)).source := by
    have hn : O ∩ f ⁻¹' (chartAt F (f x)).source ∈ 𝓝 (x : E) :=
      inter_mem (hO.mem_nhds (hKO x.property))
        ((hf.continuousAt (hO.mem_nhds (hKO x.property))).preimage_mem_nhds
          ((chartAt F (f x)).open_source.mem_nhds (mem_chart_source F (f x))))
    obtain ⟨rho, -, jD⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) (x : E)).mem_iff.mp hn
    exact ⟨rho, jD⟩
  choose rho jD using kMh
  let W : K → Set E := fun x => interior {y | rho x y = 1}
  have hcover : K ⊆ ⋃ x : K, W x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩,
      mem_interior_iff_mem_nhds.mpr (rho ⟨x, hx⟩).eventuallyEq_one⟩
  obtain ⟨A, hA⟩ := hK.elim_finite_subcover W (fun _ => isOpen_interior) hcover
  let j : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let c := fun i : Fin (Fintype.card A) => f (j i).val.val
  let r := fun i : Fin (Fintype.card A) => (rho (j i).val : E → ℝ)
  have hcompact (i : Fin (Fintype.card A)) : Qm (tsupport (r i)) :=
    (rho (j i).val).hasCompactSupport
  obtain ⟨margin, aby, hvalid⟩ := Proofs.M40.eIF
    (fun i => tsupport (r i)) (fun i => (chartAt F (c i)).source) f hcompact
    (fun i => (chartAt F (c i)).open_source)
    (fun i => hf.mono (fun _ hx => (jD (j i).val hx).1))
    (fun i _ hx => (jD (j i).val hx).2)
  refine ⟨Fintype.card A, c, r, margin, aby,
    (fun i => (rho (j i).val).contMDiff.contDiff),
    (fun i _ => (rho (j i).val).mem_Icc), hcompact,
    (fun i _ hx => (jD (j i).val hx).1), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hyA, hy⟩ := mem_iUnion₂.mp (hA hx)
    obtain ⟨i, hi⟩ := j.surjective ⟨y, hyA⟩
    refine ⟨i, ?_⟩
    have hi' : (j i).val = y := congrArg Subtype.val hi
    change (rho (j i).val : E → ℝ) =ᶠ[𝓝 x] 1
    rw [hi']
    exact mem_interior_iff_mem_nhds.mp hy
  · intro f' hf'
    apply hvalid f'
    intro x
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff aby).mpr (hf' x)
end PoincareMT.agK
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open Proofs.lT
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private theorem ujO :
    Ioo (1 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
  intro p hp
  exact ⟨lt_trans zero_lt_one hp.1.1, hp.2⟩
private theorem ujP {p : ℝ × ℝ}
    (hp : p ∈ Ioo (1 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi) :
    p.1 • lO p.2 ∈ aaP := by
  have hr : 0 < p.1 := lt_trans zero_lt_one hp.1.1
  have hnorm : ‖p.1 • lO p.2‖ = p.1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, amC, mul_one]
  simpa only [aaP, mem_ofPred_eq, hnorm, mem_Ioo] using hp.1
theorem ujQ (F : Plane → ℝ) :
    (∫ x in aaP, F x) =
      ∫ p in Ioo (1 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * F (p.1 • lO p.2) := by
  classical
  let S : Set (ℝ × ℝ) := Ioo (1 : ℝ) 2 ×ˢ univ
  have hS : Qy S := measurableSet_Ioo.prod MeasurableSet.univ
  have hset : S ∩ polarCoord.target = Ioo (1 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    simp only [S, polarCoord_target, mem_inter_iff, mem_prod, mem_univ, and_true,
      mem_Ioi]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, lt_trans zero_lt_one h.1.1, h.2⟩
  rw [← integral_indicator a5t.measurableSet, ← gmc]
  calc
    _ = ∫ p in polarCoord.target,
        S.indicator (fun p => p.1 * F (p.1 • lO p.2)) p := by
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      have hnorm : ‖p.1 • lO p.2‖ = p.1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp.1, amC, mul_one]
      have hmem : p.1 • lO p.2 ∈ aaP ↔ p ∈ S := by
        simp only [aaP, mem_ofPred_eq, hnorm, S, mem_prod, mem_Ioo, mem_univ,
          and_true]
      change p.1 * aaP.indicator F (p.1 • lO p.2) = _
      by_cases hpS : p ∈ S
      · rw [indicator_of_mem (hmem.mpr hpS), indicator_of_mem hpS]
      · rw [indicator_of_notMem (mt hmem.mp hpS), indicator_of_notMem hpS, mul_zero]
    _ = _ := by rw [integral_indicator hS, Measure.restrict_restrict hS, hset]
theorem ujR {F : Plane → ℝ}
    (hF : IntegrableOn F aaP) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * F (p.1 • lO p.2))
      (Ioo (1 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hI : Integrable (aaP.indicator F) :=
    (integrable_indicator_iff a5t.measurableSet).mpr hF
  have hcomp := d3n.symm.integrable_comp_of_integrable hI
  have aA8 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn
    ((aaP.indicator F) ∘ bl5.symm)).mp (by
      rw [polarCoord.symm_image_target_eq_source]
      exact hcomp.integrableOn)
  apply (aA8.mono_set ujO).congr_fun ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
  intro p hp
  simp only [Function.comp_def, det_fderivPolarCoordSymm,
    abs_of_pos (lt_trans zero_lt_one hp.1.1), smul_eq_mul,
    d3o, indicator_of_mem (ujP hp)]
theorem k8f (r theta : ℝ) :
    afM (r, theta / (2 * Real.pi)) = r • lO theta := by
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hangle : 2 * Real.pi * (theta / (2 * Real.pi)) = theta := by
    exact mul_div_cancel₀ theta hpi
  ext i
  fin_cases i <;> simp [afM, bvw, lO, hangle]
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak h5O
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem unf
    {u : E → ℝ} (hw : aLN 2 u univ)
    {K : Set E} (hK : Qm K) (hs : tsupport u ⊆ K) :
    ∃ (hu : MemLp u 2 volume)
      (hg : ∀ i : Fin d, MemLp (fun x => hw.ak8 x i) 2 volume),
      (hu.toLp u, fun i => (hg i).toLp (fun x => hw.ak8 x i)) ∈
        closure (fJP (Metric.cthickening 1 K)) := by
  have hu : MemLp u 2 volume := by simpa using hw.memLp
  have hg (i : Fin d) : MemLp (fun x => hw.ak8 x i) 2 volume := by
    simpa using hw.aJC i
  have hc : Qg u := hK.of_isClosed_subset (isClosed_tsupport u) hs
  let hw' : aLN (ENNReal.ofReal (2 : ℝ)) u univ :=
    { memLp := by simpa using hw.memLp
      ak8 := hw.ak8
      aJC := fun i => by simpa using hw.aJC i
      aWg := hw.aWg }
  obtain ⟨f, hf, hfc, hfs, hfu, hfg⟩ :=
    jvm (by norm_num : (1 : ℝ) < 2) hw' hc
  have hfl (j : ℕ) : MemLp (f j) 2 volume :=
    (hf j).continuous.memLp_of_hasCompactSupport (hfc j)
  have hgl (j : ℕ) (i : Fin d) : MemLp
      (fun x => fderiv ℝ (f j) x (EuclideanSpace.single i 1)) 2 volume :=
    (((hf j).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hfc j).fderiv_apply ℝ _)
  have hsupport (j : ℕ) : tsupport (f j) ⊆ Metric.cthickening 1 K := by
    have hsub := hfs j
    change tsupport (f j) ⊆ Metric.cthickening (((j : ℝ) + 1)⁻¹) (tsupport u) at hsub
    have hr : ((j : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity : 0 < (j : ℝ) + 1)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    apply hsub.trans
    exact (Metric.cthickening_subset_of_subset _ hs).trans
      (Metric.cthickening_mono hr K)
  let F (j : ℕ) : jtM d :=
    ((hfl j).toLp (f j), fun i => (hgl j i).toLp
      (fun x => fderiv ℝ (f j) x (EuclideanSpace.single i 1)))
  have hF (j : ℕ) : F j ∈ fJP (Metric.cthickening 1 K) := by
    refine ⟨f j, (hf j).of_le (by simp), hfl j, hgl j, ?_, rfl, fun _ => rfl⟩
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => hx (hsupport j h))
  have hval : Tendsto (fun j => (hfl j).toLp (f j)) atTop (𝓝 (hu.toLp u)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hfl u hu).mpr
    simpa only [ENNReal.ofReal_ofNat, Pi.sub_def] using hfu
  have oR (i : Fin d) : Tendsto
      (fun j => (hgl j i).toLp (fun x => fderiv ℝ (f j) x (EuclideanSpace.single i 1)))
      atTop (𝓝 ((hg i).toLp (fun x => hw.ak8 x i))) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun j => hgl j i) _ (hg i)).mpr
    simpa only [ENNReal.ofReal_ofNat, Pi.sub_def, hw'] using hfg i
  refine ⟨hu, hg, mem_closure_of_tendsto (hval.prodMk_nhds (tendsto_pi_nhds.mpr oR)) ?_⟩
  exact Eventually.of_forall hF
theorem um2
    (u : ℕ → E → ℝ) (hw : ∀ j, aLN 2 (u j) univ)
    {K : Set E} (hK : Qm K) (hs : ∀ j, tsupport (u j) ⊆ K)
    (hu : ∀ j, MemLp (u j) 2 volume)
    (hg : ∀ j (i : Fin d), MemLp (fun x => (hw j).ak8 x i) 2 volume)
    {R : ℝ} (hR : 0 ≤ R) (hval : ∀ j, ‖(hu j).toLp (u j)‖ ≤ R)
    (oR : ∀ j i, ‖(hg j i).toLp (fun x => (hw j).ak8 x i)‖ ≤ R) :
    Qm (closure (range (fun j => (hu j).toLp (u j)))) := by
  have hc := t6u (hK.cthickening (r := 1)) hR
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_mono
  rintro _ ⟨j, rfl⟩
  refine ⟨((hu j).toLp (u j), fun i => (hg j i).toLp
    (fun x => (hw j).ak8 x i)), ⟨?_, ?_⟩, rfl⟩
  · obtain ⟨hu', hg', hmem⟩ := unf (hw j) hK (hs j)
    exact hmem
  · rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff]
    exact ⟨hval j, (pi_norm_le_iff_of_nonneg hR).mpr (oR j)⟩
end PoincareMT
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem ucH
    {M : Type u} [Qb M] [T2Space M]
    [Qc lQ M] [Qd (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M)
    {Z : Type*} [Qb Z] [CompactSpace Z]
    (Gamma : Z → yW (M := M)) (ahj : Qj Gamma)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ k : ℕ, ∃ nodes : Fin k → Z, ∀ z : Z, ∃ i : Fin k,
      ∀ x : ℝ, g.edist (qo (Gamma z) x)
        (qo (Gamma (nodes i)) x) < ENNReal.ofReal epsilon := by
  classical
  have iJ (w : Z) := nRB g (Gamma w) hepsilon
  choose U hU hself lZ using iJ
  let V : Z → Set Z := fun w => Gamma ⁻¹' U w
  have hV (w : Z) : IsOpen (V w) := (hU w).preimage ahj
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun z _ => mem_iUnion.mpr ⟨z, hself z⟩)
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, fun i => (e i).val, ?_⟩
  intro z
  obtain ⟨w, hwS, hzw⟩ := mem_iUnion₂.mp (hS (mem_univ z))
  refine ⟨e.symm ⟨w, hwS⟩, ?_⟩
  intro x
  simp only [e.apply_symm_apply]
  let q : q9 :=
    ⟨Proofs.lT.lO x, Proofs.lT.amC x⟩
  have h := lZ w (Gamma z) hzw q
  rw [← (Gamma z).boundary q, ← (Gamma w).boundary q] at h
  exact h
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Metric
open scoped Topology ContDiff NNReal ENNReal
namespace PoincareMT
noncomputable def cQo {Y : Type*} (f : aW → Y)
    (z : aW) : Y :=
  f (g8 (cez z) (2 * ‖z‖ - 1))
theorem k6A
    {Y : Type*} {f : aW → Y}
    (aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s))
    {z : aW} (hz : z ≠ 0) {theta : ℝ}
    (lX : ‖z‖ • Proofs.lT.lO theta = z) :
    cQo f z = f (g8 theta (2 * ‖z‖ - 1)) := by
  have heq : Proofs.lT.lO (cez z) =
      Proofs.lT.lO theta := by
    have h := congrArg (fun w : aW => ‖z‖⁻¹ • w)
      ((fDG z).trans lX.symm)
    simpa only [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul] using h
  exact kKa
    (show Function.Periodic (fun x => f (g8 x (2 * ‖z‖ - 1))) acA from
      fun x => aDY x _) heq
theorem otA
    {Y : Type*} {f : aW → Y}
    (aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s))
    (x : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ p ∈ pJ, f p = f (g8 x s) := by
  let k : ℤ := Int.floor (x / c9)
  let y : ℝ := x - (k : ℝ) * c9
  have hy : y ∈ Icc (0 : ℝ) c9 := by
    have h0 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / c9))
    have h1 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / c9))
    dsimp only [y, k, c9] at h0 h1 ⊢
    constructor <;> nlinarith only [h0, h1]
  refine ⟨g8 y s, ⟨hy.1, hy.2, hs⟩, ?_⟩
  have hp : Function.Periodic (fun t => f (g8 t s)) c9 :=
    fun t => aDY t s
  have h := hp.int_mul k y
  simpa only [y, sub_add_cancel] using h.symm
theorem k6x
    {Y : Type*} {f : aW → Y}
    (aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s))
    {r : ℝ} (hr : 0 < r) (theta : ℝ) :
    cQo f (r • Proofs.lT.lO theta) =
      f (g8 theta (2 * r - 1)) := by
  have hnorm : ‖r • Proofs.lT.lO theta‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, Proofs.lT.amC, mul_one]
  have hn : r • Proofs.lT.lO theta ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact hr)
  have h := k6A aDY hn
    (theta := theta) (by rw [hnorm])
  simpa only [hnorm] using h
theorem ucv
    {Y : Type*} [PseudoEMetricSpace Y] {f : aW → Y}
    (aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s))
    {K : ℝ≥0} (zO : LipschitzOnWith K f pJ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (cQo f)
      {z : aW | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
  let Q : Set aW := {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  let T : Set aW := {p | 0 ≤ p 1 ∧ p 1 ≤ 1}
  have hQ : Qm Q := by
    have heq : Q = closedBall (0 : aW) 1 ∩ {z : aW | 1 / 2 ≤ ‖z‖} := by
      ext z
      simp only [Q, mem_ofPred_eq, mem_inter_iff, mem_closedBall, dist_zero_right]
      exact and_comm
    rw [heq]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hnonzero {z : aW} (hz : z ∈ Q) : z ≠ 0 :=
    norm_pos_iff.mp (by linarith [hz.1])
  have aa9 := ucE aDY zO
  apply q6.fDH hQ
  · intro z hz
    obtain ⟨theta, lX, aA8⟩ := g8p (hnonzero hz)
    let oF : aW → aW := fun w => g8 (theta w) (2 * ‖w‖ - 1)
    have alb : Qq ℝ 1 oF z := by
      apply (contDiffAt_piLp 2).mpr
      intro i
      fin_cases i
      · exact lX
      · exact (contDiffAt_const.mul (contDiffAt_norm ℝ (hnonzero hz))).sub contDiffAt_const
    have hmaps : MapsTo oF Q T := by
      intro w hw
      change 0 ≤ 2 * ‖w‖ - 1 ∧ 2 * ‖w‖ - 1 ≤ 1
      constructor <;> linarith [hw.1, hw.2]
    obtain ⟨C, V, hV, hCV⟩ := alb.exists_lipschitzOnWith
    obtain ⟨D, W, hW, hDW⟩ := aa9 (hmaps hz)
    have hpre : oF ⁻¹' W ∈ 𝓝[Q] z :=
      alb.continuousAt.continuousWithinAt.tendsto_nhdsWithin hmaps hW
    refine ⟨D * C, (V ∩ oF ⁻¹' W) ∩ Q,
      inter_mem (inter_mem (nhdsWithin_le_nhds hV) hpre) self_mem_nhdsWithin, ?_⟩
    have hcomp : LipschitzOnWith (D * C) (f ∘ oF) ((V ∩ oF ⁻¹' W) ∩ Q) :=
      hDW.comp (hCV.mono (fun _ hw => hw.1.1)) (fun _ hw => hw.1.2)
    intro x hx y hy
    rw [k6A aDY (hnonzero hx.2) (aA8 x),
      k6A aDY (hnonzero hy.2) (aA8 y)]
    exact hcomp hx hy
  · intro x hx y hy
    obtain ⟨p, hp, hep⟩ := otA aDY
      (cez x) (s := 2 * ‖x‖ - 1)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨q, hq, heq⟩ := otA aDY
      (cez y) (s := 2 * ‖y‖ - 1)
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    change edist (f (g8 (cez x) (2 * ‖x‖ - 1)))
      (f (g8 (cez y) (2 * ‖y‖ - 1))) ≠ ⊤
    rw [← hep, ← heq]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top p q)) (zO hp hq)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology
namespace PoincareMT
theorem leM
    (H : Qw d6 d6)
    (c : AffineBasis (Fin 3) ℝ d6) (hc : c 0 ∈ H.source)
    {α β : ℝ → d6} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hα : Qh α (Icc 0 A)) (hβ : Qh β (Icc 0 B))
    (hiα : InjOn α (Icc 0 A)) (hiβ : InjOn β (Icc 0 B))
    (leO : ∀ s : ℝ, H (AffineMap.lineMap (c 0) (c 1) s) = α s)
    (leP : ∀ s : ℝ, H (AffineMap.lineMap (c 0) (c 2) s) = β s)
    {W C : Set d6} (hW : Qm W) (hpW : H (c 0) ∉ W)
    (hC : C = (α '' Icc 0 A) ∪ (β '' Icc 0 B) ∪ W) :
    ∀ᶠ z in 𝓝 (c 0), H z ∈ C ↔
      (c.coord 1 z = 0 ∧ 0 ≤ c.coord 2 z) ∨
        (0 ≤ c.coord 1 z ∧ c.coord 2 z = 0) := by
  obtain ⟨δ, hδ, agg⟩ := Topology.Surface.n5z c
    (H.open_source.mem_nhds hc)
  let η := min (A / 2) (min (B / 2) (δ / 2))
  have hη : 0 < η := lt_min (half_pos hA) (lt_min (half_pos hB) (half_pos hδ))
  have hηA : η ≤ A := (min_le_left _ _).trans (half_le_self hA.le)
  have hηB : η ≤ B := ((min_le_right _ _).trans (min_le_left _ _)).trans
    (half_le_self hB.le)
  have hηδ : η < δ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self hδ)
  have uIh {s : ℝ} (hs : s ∈ Icc 0 η) :
      AffineMap.lineMap (c 0) (c 1) s ∈ H.source := by
    apply agg
    have hsδ : s < δ := hs.2.trans_lt hηδ
    simpa [Topology.Surface.c8u, AffineMap.apply_lineMap,
      AffineMap.lineMap_apply_ring] using
        (show (-δ < s ∧ s < δ) ∧ (-δ < (0 : ℝ) ∧ 0 < δ) from
          ⟨⟨by linarith [hs.1], hsδ⟩, ⟨by linarith, hδ⟩⟩)
  have uIi {s : ℝ} (hs : s ∈ Icc 0 η) :
      AffineMap.lineMap (c 0) (c 2) s ∈ H.source := by
    apply agg
    have hsδ : s < δ := hs.2.trans_lt hηδ
    simpa [Topology.Surface.c8u, AffineMap.apply_lineMap,
      AffineMap.lineMap_apply_ring] using
        (show (-δ < (0 : ℝ) ∧ 0 < δ) ∧ (-δ < s ∧ s < δ) from
          ⟨⟨by linarith, hδ⟩, ⟨by linarith [hs.1], hsδ⟩⟩)
  have hα0 : α 0 = H (c 0) := by simpa using (leO 0).symm
  have hβ0 : β 0 = H (c 0) := by simpa using (leP 0).symm
  let T := W ∪ (α '' Icc η A) ∪ (β '' Icc η B)
  have hT : Qm T :=
    (hW.union (isCompact_Icc.image_of_continuousOn (hα.mono
      (Icc_subset_Icc hη.le le_rfl)))).union
        (isCompact_Icc.image_of_continuousOn (hβ.mono (Icc_subset_Icc hη.le le_rfl)))
  have hpT : H (c 0) ∉ T := by
    rintro ((hp | ⟨s, hs, heq⟩) | ⟨s, hs, heq⟩)
    · exact hpW hp
    · have hs0 : s = 0 := hiα ⟨hη.le.trans hs.1, hs.2⟩ ⟨le_rfl, hA.le⟩
        (heq.trans hα0.symm)
      linarith [hs.1]
    · have hs0 : s = 0 := hiβ ⟨hη.le.trans hs.1, hs.2⟩ ⟨le_rfl, hB.le⟩
        (heq.trans hβ0.symm)
      linarith [hs.1]
  have kO : ∀ᶠ z in 𝓝 (c 0), H z ∉ T :=
    (H.continuousAt hc).eventually (hT.isClosed.isOpen_compl.mem_nhds hpT)
  filter_upwards [kO, H.open_source.mem_nhds hc,
    Topology.Surface.kRl c hη] with z hzT hzH gvR
  constructor
  · intro hzC
    rw [hC] at hzC
    rcases hzC with (⟨s, hs, heq⟩ | ⟨s, hs, heq⟩) | hzW
    · have hsη : s < η := by
        by_contra hn
        exact hzT (Or.inl (Or.inr ⟨s, ⟨le_of_not_gt hn, hs.2⟩, heq⟩))
      have fLA : z = AffineMap.lineMap (c 0) (c 1) s :=
        H.injOn hzH (uIh ⟨hs.1, hsη.le⟩) (heq.symm.trans (leO s).symm)
      right
      rw [fLA]
      simpa [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] using hs.1
    · have hsη : s < η := by
        by_contra hn
        exact hzT (Or.inr ⟨s, ⟨le_of_not_gt hn, hs.2⟩, heq⟩)
      have fLA : z = AffineMap.lineMap (c 0) (c 2) s :=
        H.injOn hzH (uIi ⟨hs.1, hsη.le⟩) (heq.symm.trans (leP s).symm)
      left
      rw [fLA]
      simpa [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] using hs.1
    · exact False.elim (hzT (Or.inl (Or.inl hzW)))
  · intro uIj
    rw [hC]
    rcases uIj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have fLA : z = AffineMap.lineMap (c 0) (c 2) (c.coord 2 z) := by
        calc
          z = c 0 + c.coord 1 z • (c 1 - c 0) + c.coord 2 z • (c 2 - c 0) :=
            (Topology.Surface.gpw c z).symm
          _ = AffineMap.lineMap (c 0) (c 2) (c.coord 2 z) := by
            rw [h1]
            simp only [zero_smul, add_zero, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
            module
      have hsB : c.coord 2 z ≤ B := gvR.2.2.le.trans hηB
      exact Or.inl (Or.inr ⟨c.coord 2 z, ⟨h2, hsB⟩, by rw [← leP, ← fLA]⟩)
    · have fLA : z = AffineMap.lineMap (c 0) (c 1) (c.coord 1 z) := by
        calc
          z = c 0 + c.coord 1 z • (c 1 - c 0) + c.coord 2 z • (c 2 - c 0) :=
            (Topology.Surface.gpw c z).symm
          _ = AffineMap.lineMap (c 0) (c 1) (c.coord 1 z) := by
            rw [h2]
            simp only [zero_smul, add_zero, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
            module
      have hsA : c.coord 1 z ≤ A := gvR.1.2.le.trans hηA
      exact Or.inl (Or.inl ⟨c.coord 1 z, ⟨h1, hsA⟩, by rw [← leO, ← fLA]⟩)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
theorem lfL
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M) (v w : Qf (𝓡 n) p) :
    |g.inner p v w| ≤ g.cV p v * g.cV p w := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := abs_real_inner_le_norm v w
  simpa only [norm_eq_sqrt_real_inner, RiemannianMetric.cV] using! h
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem a4e (γ : ℝ → d6) (x : ℝ) :
    jV (n := 2) γ x = deriv γ x := by
  rw [jV, mfderiv_eq_fderiv]
  change (fderiv ℝ γ x) (1 : ℝ) = deriv γ x
  rw [fderiv_eq_smul_deriv, one_smul]
theorem lhe
    (N : ajz) {γ V : ℝ → d6}
    (hγ : Qe ℝ ∞ γ) (hV : Qe ℝ ∞ V) (x : ℝ) :
    adf N.connection γ V x =
      deriv V x + ajp N.metric.jd (γ x)
        (deriv γ x) (V x) := by
  have aaL (v : d6) :
      Proofs.M09.aaf 0 v = (fun _ : d6 => v) := by
    simp only [Proofs.M09.aaf, chartAt_self_eq]
    change VectorField.mpullback (𝓡 2) (𝓡 2) id (fun _ => v) = (fun _ => v)
    exact VectorField.mpullback_id
  have h := oY.epz N.connection 0
    ((contMDiff_iff_contDiff.mpr hγ).mdifferentiableAt (by simp))
    (by simp) isOpen_univ (mem_univ x) V hV.contDiffOn
  simp only [aaL] at h
  rw [h, N.connection.bbL]
  congr 1
  rw [a4e]
  rfl
theorem uQ0
    (N : ajz) {γ V : ℝ → d6}
    (hγ : Qe ℝ ∞ γ) (hV : Qe ℝ ∞ V) :
    Qe ℝ ∞ (adf N.connection γ V) := by
  have hΓ : Qe ℝ ∞ (abq.aaZ
      N.metric.jd) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact abq.aOg
      (N.metric.afL p) (N.metric.akx p)
  have hder (f : ℝ → d6) (hf : Qe ℝ ∞ f) :
      Qe ℝ ∞ (deriv f) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact hf.contDiffAt.derivWithin (by simp)
  have h := (hder V hV).add
    (((hΓ.comp hγ).clm_apply (hder γ hγ)).clm_apply hV)
  convert! h using 1
  funext x
  exact lhe N hγ hV x
theorem bqB (radius : ℝ) :
    Qe ℝ ∞ (r9 radius) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun x => radius * Real.cos x)
    fun_prop
  · change ContDiff ℝ ∞ (fun x => radius * Real.sin x)
    fun_prop
theorem oDB (radius x : ℝ) :
    Qk (r9 radius)
      !₂[-radius * Real.sin x, radius * Real.cos x] x := by
  have hd : Qk (fun s : ℝ => ![radius * Real.cos s, radius * Real.sin s])
      ![-radius * Real.sin x, radius * Real.cos x] x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivAt (fun s => radius * Real.cos s) (-radius * Real.sin x) x
      simpa only [mul_neg, neg_mul] using!
        (Real.hasDerivAt_cos x).const_mul radius
    · change HasDerivAt (fun s => radius * Real.sin s) (radius * Real.cos x) x
      simpa only using!
        (Real.hasDerivAt_sin x).const_mul radius
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt x hd
theorem jyh (radius x : ℝ) :
    jV (n := 2) (r9 radius) x =
      !₂[-radius * Real.sin x, radius * Real.cos x] := by
  rw [a4e, (oDB radius x).deriv]
theorem b5B (N : ajz)
    {radius : ℝ} (aao : radius ≠ 0) (x : ℝ) :
    0 < aot N.metric radius x := by
  apply Real.sqrt_pos.mpr
  apply N.metric.pos
  rw [jyh]
  intro hzero
  have hsin := congrArg (fun v : d6 => v 0) hzero
  have hcos := congrArg (fun v : d6 => v 1) hzero
  simp only [Matrix.cons_val_zero, PiLp.zero_apply] at hsin
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply] at hcos
  have hs : Real.sin x = 0 := (mul_eq_zero.mp hsin).resolve_left (neg_ne_zero.mpr aao)
  have hc : Real.cos x = 0 := (mul_eq_zero.mp hcos).resolve_left aao
  nlinarith [Real.sin_sq_add_cos_sq x]
theorem bWE (N : ajz)
    {radius : ℝ} (aao : radius ≠ 0) :
    Qe ℝ ∞ (aot N.metric radius) := by
  have hγ := bqB radius
  have hv : Qe ℝ ∞ (jV (n := 2) (r9 radius)) := by
    have heq : jV (n := 2) (r9 radius) =
        deriv (r9 radius) := by
      funext x
      exact a4e _ x
    rw [heq]
    exact contDiff_iff_contDiffAt.mpr fun x => hγ.contDiffAt.derivWithin (by simp)
  have hg : Qe ℝ ∞ N.metric.jd :=
    contDiff_iff_contDiffAt.mpr N.metric.afL
  have hp := ((hg.comp hγ).clm_apply hv).clm_apply hv
  apply hp.sqrt
  intro x
  have hpos := b5B N aao x
  exact (Real.sqrt_pos.mp hpos).ne'
theorem fKL (N : ajz)
    {radius : ℝ} (aao : radius ≠ 0) :
    Qe ℝ ∞ (bFq N.metric radius) := by
  have hγ := bqB radius
  have oM := bWE N aao
  have h := (oM.inv (fun x => (b5B N aao x).ne')).smul
    (contDiff_iff_contDiffAt.mpr fun x => hγ.contDiffAt.derivWithin (by simp))
  convert! h using 1
  funext x
  rw [bFq, a4e]
  rfl
theorem jyz (N : ajz)
    (p : d6) (c : ℝ) (v : Qf (𝓡 2) p) :
    N.metric.cV p (c • v) = |c| * N.metric.cV p v := by
  simp only [RiemannianMetric.cV, map_smul, smul_apply, smul_eq_mul]
  rw [show c * (c * N.metric.inner p v v) = c ^ 2 * N.metric.inner p v v by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
theorem gu5 (N : ajz)
    {radius : ℝ} (aao : radius ≠ 0) (x : ℝ) :
    aD1 N.metric N.connection radius x *
        aot N.metric radius x =
      N.metric.cV (r9 radius x)
        (adf N.connection (r9 radius)
          (bFq N.metric radius) x) := by
  have hs := b5B N aao x
  rw [aD1, jyz,
    abs_of_pos (inv_pos.mpr hs)]
  field_simp
theorem dQa (N : ajz)
    {radius : ℝ} (aao : radius ≠ 0) :
    Qj (fun x => aD1 N.metric N.connection radius x *
      aot N.metric radius x) := by
  have hγ := bqB radius
  have hT := fKL N aao
  have hD := uQ0 N hγ hT
  have hg : Qe ℝ ∞ N.metric.jd :=
    contDiff_iff_contDiffAt.mpr N.metric.afL
  have h := (((hg.comp hγ).clm_apply hD).clm_apply hD).continuous.sqrt
  convert! h using 1
  funext x
  exact gu5 N aao x
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PoincareMT
theorem uCA
    {K : Set (ℝ × ℝ)} (hK : IsClosed K) (l7 : closure (interior K) = K)
    {x : ℝ} (hp : (x, 0) ∈ frontier K)
    (cW : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), z ∈ frontier K ↔ z.2 = 0) :
    (∀ᶠ z in 𝓝 (x, (0 : ℝ)), z ∈ K ↔ 0 ≤ z.2) ∨
      (∀ᶠ z in 𝓝 (x, (0 : ℝ)), z ∈ K ↔ z.2 ≤ 0) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp cW
  let W := ball (x, (0 : ℝ)) r
  let A := W ∩ ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ))
  let B := W ∩ ((univ : Set ℝ) ×ˢ Iio (0 : ℝ))
  have hA : IsPreconnected A :=
    ((convex_ball _ _).inter (convex_univ.prod (convex_Ioi (0 : ℝ)))).isPreconnected
  have hB : IsPreconnected B :=
    ((convex_ball _ _).inter (convex_univ.prod (convex_Iio (0 : ℝ)))).isPreconnected
  have fq : ∀ z ∈ W, z ∈ frontier K ↔ z ∉ A ∪ B := by
    intro z hz
    have uCB : z ∈ frontier K ↔ z.2 = 0 := hball hz
    rw [uCB]
    simp only [A, B, mem_union, mem_inter_iff, mem_prod, mem_univ, mem_Ioi,
      mem_Iio, hz, true_and, not_or, not_lt]
    exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  have feR : closure A =ᶠ[𝓝 (x, (0 : ℝ))] {z : ℝ × ℝ | 0 ≤ z.2} := by
    have h := Topology.Surface.fGh
      (A := A) (B := (univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) (q := (x, (0 : ℝ))) (by
        filter_upwards [Metric.ball_mem_nhds (x, (0 : ℝ)) hr] with z hz
        exact propext (and_iff_right hz))
    rw [closure_prod_eq, closure_univ, closure_Ioi] at h
    have heq : ((univ : Set ℝ) ×ˢ Ici (0 : ℝ)) = {z : ℝ × ℝ | 0 ≤ z.2} := by
      ext z
      simp
    rwa [heq] at h
  have bLN : closure B =ᶠ[𝓝 (x, (0 : ℝ))] {z : ℝ × ℝ | z.2 ≤ 0} := by
    have h := Topology.Surface.fGh
      (A := B) (B := (univ : Set ℝ) ×ˢ Iio (0 : ℝ)) (q := (x, (0 : ℝ))) (by
        filter_upwards [Metric.ball_mem_nhds (x, (0 : ℝ)) hr] with z hz
        exact propext (and_iff_right hz))
    rw [closure_prod_eq, closure_univ, closure_Iio] at h
    have heq : ((univ : Set ℝ) ×ˢ Iic (0 : ℝ)) = {z : ℝ × ℝ | z.2 ≤ 0} := by
      ext z
      simp
    rwa [heq] at h
  rcases Topology.Surface.kRC hK l7
    isOpen_ball (show A ⊆ W from inter_subset_left) (show B ⊆ W from inter_subset_left)
      hA hB fq (mem_ball_self hr) hp with h | h
  · left
    filter_upwards [h.trans feR] with z hz
    exact propext_iff.mp hz
  · right
    filter_upwards [h.trans bLN] with z hz
    exact propext_iff.mp hz
theorem fK0
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (cW : frontier U = frontier V)
    (H : Qw (ℝ × ℝ) d6) {x : ℝ}
    (hx : (x, 0) ∈ H.source) (hp : H (x, 0) ∈ frontier U)
    (w8 : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), H z ∈ frontier U ↔ z.2 = 0) :
    (∀ᶠ z in 𝓝 (x, (0 : ℝ)), H z ∈ closure U ↔ 0 ≤ z.2) ∨
      (∀ᶠ z in 𝓝 (x, (0 : ℝ)), H z ∈ closure U ↔ z.2 ≤ 0) := by
  let S := H.source ∩ H ⁻¹' U
  let K := closure S
  have hS : IsOpen S := H.isOpen_inter_preimage hU
  have himage : H.IsImage S U := by
    intro z hz
    exact ⟨fun hu => ⟨hz, hu⟩, fun hu => hu.2⟩
  have l7 : closure (interior K) = K := by
    apply Subset.antisymm isClosed_closure.closure_interior_subset
    exact closure_mono hS.subset_interior_closure
  have hfcl := (caC hU hV hdisj cW).2
  have aUt : (x, 0) ∈ frontier K := by
    apply (himage.closure.frontier hx).mp
    rwa [hfcl]
  have uCC : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), z ∈ frontier K ↔ z.2 = 0 := by
    filter_upwards [H.open_source.mem_nhds hx, w8] with z hz hlin
    rw [← himage.closure.frontier hz, hfcl]
    exact hlin
  rcases uCA isClosed_closure l7
    aUt uCC with h | h
  · left
    filter_upwards [H.open_source.mem_nhds hx, h] with z hz heq
    exact (himage.closure hz).trans heq
  · right
    filter_upwards [H.open_source.mem_nhds hx, h] with z hz heq
    exact (himage.closure hz).trans heq
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PoincareMT
theorem uLc
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hd : Disjoint U V) (hfV : frontier V = frontier U)
    (H : Qw (ℝ × ℝ) d6) {x : ℝ}
    (hx : (x, 0) ∈ H.source) (ah0 : H (x, 0) ∈ frontier U)
    (w8 : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), H z ∈ frontier U ↔ z.2 = 0)
    {K : Set d6} (hK : IsClosed K)
    (bSL : closure (interior K) = K) (hKsub : K ⊆ closure U)
    (hpK : H (x, 0) ∈ K) {N : Set d6}
    (hN : N ∈ 𝓝 (H (x, 0))) (aHS : N ∩ frontier K ⊆ frontier U) :
    ∃ W : Set d6, IsOpen W ∧ H (x, 0) ∈ W ∧ W ∩ closure U ⊆ K := by
  have hn := (H.continuousAt hx).preimage_mem_nhds hN
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (H.open_source.mem_nhds hx) (inter_mem hn w8))
  let Q := ball (x, (0 : ℝ)) r
  let P := Q ∩ ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ))
  let M := Q ∩ ((univ : Set ℝ) ×ˢ Iio (0 : ℝ))
  let O := H '' Q
  have hsource : Q ⊆ H.source := fun _ hz => (hball hz).1
  have hO : IsOpen O := H.isOpen_image_of_subset_source isOpen_ball hsource
  have hpO : H (x, 0) ∈ O := mem_image_of_mem H (mem_ball_self hr)
  have hPN : IsPreconnected (H '' P) :=
    (((convex_ball _ _).inter (convex_univ.prod (convex_Ioi (0 : ℝ)))).isPreconnected).image
      H (H.continuousOn.mono (inter_subset_left.trans hsource))
  have hMN : IsPreconnected (H '' M) :=
    (((convex_ball _ _).inter (convex_univ.prod (convex_Iio (0 : ℝ)))).isPreconnected).image
      H (H.continuousOn.mono (inter_subset_left.trans hsource))
  have bIh : (H '' P).Nonempty := by
    refine ⟨H (x, r / 2), mem_image_of_mem H ⟨?_, mem_univ _, half_pos hr⟩⟩
    simpa only [Q, mem_ball, dist_prod_same_left, Real.dist_eq, sub_zero,
      abs_of_pos (half_pos hr)] using half_lt_self hr
  have dOj : (H '' M).Nonempty := by
    refine ⟨H (x, -(r / 2)), mem_image_of_mem H ⟨?_, mem_univ _, neg_neg_of_pos (half_pos hr)⟩⟩
    simpa only [Q, mem_ball, dist_prod_same_left, Real.dist_eq, sub_zero, abs_neg,
      abs_of_pos (half_pos hr)] using half_lt_self hr
  have asY : O \ frontier U = (H '' P) ∪ (H '' M) := by
    ext z
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hnot⟩
      have a7I : q.2 ≠ 0 := fun heq => hnot ((hball hq).2.2.mpr heq)
      rcases lt_or_gt_of_ne a7I with hneg | hpos
      · exact Or.inr (mem_image_of_mem H ⟨hq, mem_univ _, hneg⟩)
      · exact Or.inl (mem_image_of_mem H ⟨hq, mem_univ _, hpos⟩)
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact ⟨mem_image_of_mem H hq.1, fun hf => hq.2.2.ne' ((hball hq.1).2.2.mp hf)⟩
      · exact ⟨mem_image_of_mem H hq.1, fun hf => hq.2.2.ne ((hball hq.1).2.2.mp hf)⟩
  have erN := caC hU hV hd hfV.symm
  have d7a := caC hV hU hd.symm hfV
  have aG1 : interior (frontier U) = ∅ := by
    rw [← erN.2]
    exact interior_frontier isClosed_closure
  have hdense : Dense (frontier U)ᶜ := interior_eq_empty_iff_dense_compl.mp aG1
  have uPx : O ⊆ closure ((H '' P) ∪ (H '' M)) := by
    rw [← asY]
    intro z hz
    apply _root_.mem_closure_iff.mpr
    intro W hW hzW
    obtain ⟨y, ⟨hyW, hyO⟩, hyf⟩ :=
      hdense.inter_open_nonempty (W ∩ O) (hW.inter hO) ⟨z, hzW, hz⟩
    exact ⟨y, hyW, hyO, hyf⟩
  have hdisjoint : Disjoint (interior K) (interior (closure V)) := by
    rw [d7a.1]
    apply hd.mono_left
    rw [← erN.1]
    exact interior_mono hKsub
  have hpV : H (x, 0) ∈ closure V := frontier_subset_closure (hfV.symm ▸ ah0)
  have hcover : O ⊆ K ∪ closure V := by
    apply Poincare.Topology.lgX hK isClosed_closure
      bSL (by rw [d7a.1]) hdisjoint hpK hpV (hO.mem_nhds hpO)
      asY hPN hMN bIh dOj uPx
    · rintro z ⟨⟨q, hq, rfl⟩, hf⟩
      exact aHS ⟨(hball hq).2.1, hf⟩
    · intro z hz
      simpa only [d7a.2, hfV] using hz.2
  refine ⟨O, hO, hpO, ?_⟩
  intro z hz
  apply hK.closure_subset
  apply _root_.mem_closure_iff.mpr
  intro W hW hzW
  obtain ⟨y, ⟨hyW, hyO⟩, hyU⟩ := _root_.mem_closure_iff.mp hz.2
    (W ∩ O) (hW.inter hO) ⟨hzW, hz.1⟩
  refine ⟨y, hyW, ?_⟩
  rcases hcover hyO with hyK | hyV
  · exact hyK
  · exact False.elim (disjoint_left.mp (hd.closure_right hU) hyU hyV)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open MeasureTheory
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M]
theorem ovh
    (g : RiemannianMetric n M) (f : aW → M) (z : aW) :
    abV g f z ≤
      g.cV (f z)
          (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) *
        g.cV (f z)
          (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  unfold abV
  rw [Matrix.det_fin_two, d3x g f z 1 0]
  let u := mfderiv (𝓡 2) (𝓡 n) f z
    (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let v := mfderiv (𝓡 2) (𝓡 n) f z
    (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  dsimp only [xZ, RiemannianMetric.cV]
  change Real.sqrt (max 0
      (g.inner (f z) u u * g.inner (f z) v v -
        g.inner (f z) u v * g.inner (f z) u v)) ≤
    Real.sqrt (g.inner (f z) u u) * Real.sqrt (g.inner (f z) v v)
  have huu : 0 ≤ g.inner (f z) u u :=
    (g.toRiemannianMetric.toCore (f z)).re_inner_nonneg _
  have hvv : 0 ≤ g.inner (f z) v v :=
    (g.toRiemannianMetric.toCore (f z)).re_inner_nonneg _
  have hdet : g.inner (f z) u u * g.inner (f z) v v -
      g.inner (f z) u v * g.inner (f z) u v ≤
      g.inner (f z) u u * g.inner (f z) v v := by
    exact sub_le_self _ (mul_self_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [max_le_iff]
  refine ⟨sq_nonneg _, ?_⟩
  rw [mul_pow, Real.sq_sqrt huu, Real.sq_sqrt hvv]
  exact hdet
theorem k6U
    {g : RiemannianMetric n M} {f : aW → M}
    {K : ℝ}
    (hfinite : volume pJ ≠ (⊤ : ENNReal))
    (hInt : IntegrableOn (abV g f) pJ volume)
    (hbound : ∀ᵐ z ∂volume.restrict pJ,
      abV g f z ≤ K) :
    (∫ z in pJ, abV g f z) ≤
      K * volume.real pJ := by
  have hconst : IntegrableOn (fun _ : aW => K)
      pJ volume := integrableOn_const hfinite
  calc
    (∫ z in pJ, abV g f z) ≤
        ∫ _ : aW in pJ, K :=
      integral_mono_ae hInt hconst hbound
    _ = K * volume.real pJ := by
      simp [mul_comm]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
theorem uCf
    (f : ℝ → M) (hcont : Qj f)
    (p8 : Function.Periodic f c9) :
    ∃ b : Jd q9 M, ∀ x : ℝ,
      b (bWs x) = f x := by
  let I : Set ℝ := Set.Icc 0 c9
  have uCg : Qj (fun t : I =>
      (⟨bWs t.1, (bWs t.1).property⟩ : q9)) := by
    change Continuous (fun t : I =>
      (⟨Proofs.lT.lO t.1, Proofs.lT.amC t.1⟩ : q9))
    exact (Proofs.lT.aDi.continuous.comp
      continuous_subtype_val).subtype_mk _
  let qI : Jd I q9 :=
    ⟨fun t => ⟨bWs t.1, (bWs t.1).property⟩, uCg⟩
  have kXl : Function.Surjective qI := by
    intro z
    obtain ⟨t, ht, htz⟩ := Proofs.lT.cOw z
    refine ⟨⟨t, ht⟩, ?_⟩
    exact Subtype.ext htz
  have kZ : IsProperMap qI := qI.continuous.isProperMap
  have hquot : Topology.IsQuotientMap qI :=
    kZ.isClosedMap.isQuotientMap kZ.continuous kXl
  let fI : Jd I M :=
    ⟨fun t => f t.1, hcont.comp continuous_subtype_val⟩
  have xg : Function.FactorsThrough fI qI := by
    intro s t hst
    have jU : bWs s.1 = bWs t.1 := by
      exact Subtype.ext (congrArg Subtype.val hst)
    have hang : (s.1 : Real.Angle) = (t.1 : Real.Angle) := by
      apply Real.Angle.cos_sin_inj
      · exact congrArg (fun z : q9 => z.1 0) jU
      · exact congrArg (fun z : q9 => z.1 1) jU
    exact congrArg p8.lift hang
  let b : Jd q9 M := hquot.lift fI xg
  refine ⟨b, ?_⟩
  intro x
  obtain ⟨t, ht, htx⟩ := Proofs.lT.cOw (bWs x)
  have hq : qI ⟨t, ht⟩ = bWs x := by
    exact Subtype.ext htx
  have hdesc : b (qI ⟨t, ht⟩) = f t := by
    change b (qI ⟨t, ht⟩) = fI ⟨t, ht⟩
    simpa only [ContinuousMap.comp_apply] using
      congrArg (fun c : Jd I M => c ⟨t, ht⟩)
        (hquot.lift_comp fI xg)
  rw [← hq, hdesc]
  have jU : bWs t = bWs x := by
    exact Subtype.ext htx
  have hang : (t : Real.Angle) = (x : Real.Angle) := by
    apply Real.Angle.cos_sin_inj
    · exact congrArg (fun z : q9 => z.1 0) jU
    · exact congrArg (fun z : q9 => z.1 1) jU
  exact congrArg p8.lift hang
theorem bIv
    {n : ℕ} [Qc (Qa ℝ (Fin n)) M]
    [Qd (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {D : aO g} {N : ℕ}
    (polygon : aO2 g D N) :
    Nonempty (eqS polygon) := by
  obtain ⟨b, hb⟩ := uCf
    polygon.map polygon.continuous polygon.periodic
  exact ⟨⟨b, hb⟩⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Bundle Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
noncomputable def jtJ (g : RiemannianMetric n M) (p : M)
    (d : Qa ℝ (Fin n) × (aW →L[ℝ] Qa ℝ (Fin n))) : ℝ :=
  let inv := (chartAt (Qa ℝ (Fin n)) p).symm
  let v : Fin 2 → Qf (𝓡 n) (inv d.1) := fun i =>
    mfderiv (𝓡 n) (𝓡 n) inv d.1 (d.2 (EuclideanSpace.basisFun (Fin 2) ℝ i))
  Real.sqrt (max 0 (Matrix.det fun i j => g.inner (inv d.1) (v i) (v j)))
theorem t54 (g : RiemannianMetric n M) (p : M) :
    Qh (jtJ g p)
      (Prod.fst ⁻¹' (chartAt (Qa ℝ (Fin n)) p).target) := by
  let oF := chartAt (Qa ℝ (Fin n)) p
  let : RiemannianBundle (Qf (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Ja (Qa ℝ (Fin n))
      (Qf (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have hinv : Qr (𝓡 n) (𝓡 n) 1 oF.symm oF.target := contMDiffOn_chart_symm
  have aks : Qh (tangentMap (𝓡 n) (𝓡 n) oF.symm)
      (Bundle.TotalSpace.proj ⁻¹' oF.target) := by
    apply (hinv.continuousOn_tangentMapWithin le_rfl oF.open_target.uniqueMDiffOn).congr
    intro v hv
    exact (tangentMapWithin_eq_tangentMap (oF.open_target.uniqueMDiffOn v.1 hv)
      (mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hv)).symm
  have hcol (i : Fin 2) : Qh
      (fun d : Qa ℝ (Fin n) × (aW →L[ℝ] Qa ℝ (Fin n)) =>
        (⟨oF.symm d.1, mfderiv (𝓡 n) (𝓡 n) oF.symm d.1
          (d.2 (EuclideanSpace.basisFun (Fin 2) ℝ i))⟩ : Qn (𝓡 n) M))
      (Prod.fst ⁻¹' oF.target) := by
    exact aks.comp
      (((tangentBundleModelSpaceHomeomorph (𝓡 n)).symm.continuous.comp
        (continuous_fst.prodMk (by fun_prop))).continuousOn) (fun _ hd => hd)
  have acN : Qh
      (fun d : Qa ℝ (Fin n) × (aW →L[ℝ] Qa ℝ (Fin n)) =>
        fun i j : Fin 2 => g.inner (oF.symm d.1)
          (mfderiv (𝓡 n) (𝓡 n) oF.symm d.1 (d.2 (EuclideanSpace.basisFun (Fin 2) ℝ i)))
          (mfderiv (𝓡 n) (𝓡 n) oF.symm d.1 (d.2 (EuclideanSpace.basisFun (Fin 2) ℝ j))))
      (Prod.fst ⁻¹' oF.target) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => (hcol i).inner_bundle (hcol j)
  apply continuousOn_iff_continuous_domRestrict.mpr
  have e81 := continuousOn_iff_continuous_domRestrict.mp acN
  exact (continuous_const.max e81.matrix_det).sqrt
theorem t55 (g : RiemannianMetric n M) (p : M)
    {f : aW → M} {z : aW} (hf : Qi (𝓡 2) (𝓡 n) f z)
    (hz : f z ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    abV g f z = jtJ g p
      ((chartAt (Qa ℝ (Fin n)) p) (f z),
        fderiv ℝ ((chartAt (Qa ℝ (Fin n)) p) ∘ f) z) := by
  let oF := chartAt (Qa ℝ (Fin n)) p
  have hc : Qi (𝓡 2) (𝓡 n) (oF ∘ f) z :=
    (mdifferentiableAt_atlas (chart_mem_atlas _ _) hz).comp z hf
  have hi : Qi (𝓡 n) (𝓡 n) oF.symm (oF (f z)) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) (oF.map_source hz)
  have heq : oF.symm ∘ (oF ∘ f) =ᶠ[𝓝 z] f := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (oF.open_source.mem_nhds hz)] with x hx
    exact oF.left_inv hx
  have hd : mfderiv (𝓡 2) (𝓡 n) f z =
      (mfderiv (𝓡 n) (𝓡 n) oF.symm (oF (f z))).comp (fderiv ℝ (oF ∘ f) z) := by
    rw [← heq.mfderiv_eq, mfderiv_comp z hi hc, mfderiv_eq_fderiv]
    rfl
  unfold abV xZ jtJ
  dsimp only
  rw [oF.left_inv hz]
  congr 3
  ext i j
  rw [hd]
  rfl
end PoincareMT
end
section
noncomputable section
open MeasureTheory FourierTransform Filter LineDeriv
open scoped Topology SchwartzMap ContDiff ComplexConjugate LineDeriv
namespace Complex
private theorem t7a (μ : 𝓢(ℂ, ℂ))
    (hμ : Qg (μ : ℂ → ℂ)) {k : ℝ} (hk : k < 1)
    (hbound : ∀ z, ‖μ z‖ ≤ k) (a : 𝓢(ℂ, ℂ)) :
    Qe ℝ ∞ (fun z => ∑' n, bCv μ hμ a n z) ∧
      (∀ z, Summable (fun n => bCv μ hμ a n z)) ∧
      Summable (fun n => ‖(bCv μ hμ a n).toLp 2 volume‖) := by
  classical
  obtain ⟨r, hr0, hr1, t7b⟩ :=
    t61 μ hμ hk hbound a
  choose A _ hA using t7b
  choose C hC eoq using t6J
  let v : ℕ → ℕ → ℝ := fun j n => C j * A (2 * (j + 1)) * r ^ n
  have ad5 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0.le hr1
  have hv (j : ℕ) : Summable (v j) := ad5.mul_left _
  have hderiv (j n : ℕ) (z : ℂ) :
      ‖iteratedFDeriv ℝ j (bCv μ hμ a n : ℂ → ℂ) z‖ ≤ v j n := by
    calc
      _ ≤ C j * aKc (2 * (j + 1))
          (bCv μ hμ a n) := eoq j _ z
      _ ≤ C j * (A (2 * (j + 1)) * r ^ n) :=
        mul_le_mul_of_nonneg_left (hA _ n) (hC j)
      _ = _ := by dsimp [v]; ring
  refine ⟨contDiff_tsum (fun n => (bCv μ hμ a n).smooth ⊤)
    (fun j _ => hv j) (fun j n z _ => hderiv j n z), fun z => ?_, ?_⟩
  · apply (hv 0).of_norm_bounded
    intro n
    simpa only [norm_iteratedFDeriv_zero] using hderiv 0 n z
  · apply (ad5.mul_left (A 0)).of_norm_bounded
    intro n
    simpa only [Real.norm_of_nonneg (norm_nonneg _), aKc] using hA 0 n
private theorem t7c (μ a : 𝓢(ℂ, ℂ))
    (hμ : Qg (μ : ℂ → ℂ)) (ha : Qg (a : ℂ → ℂ)) :
    Qg (fun z => ∑' n, bCv μ hμ a n z) := by
  apply (hμ.union ha).of_isClosed_subset isClosed_closure
  apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro z hz
  by_contra hzK
  have hμz : μ z = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hzK (.inl hz))
  have haz : a z = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hzK (.inr hz))
  apply hz
  have hzero (n : ℕ) : bCv μ hμ a n z = 0 := by
    cases n with
    | zero => exact haz
    | succ n => simp only [bCv, k5E, hμz, zero_mul]
  simp only [hzero, tsum_zero]
private theorem toLp_eq_neumann_sum (μ a h : 𝓢(ℂ, ℂ))
    (hμ : Qg (μ : ℂ → ℂ))
    (heq : ∀ z, h z = ∑' n, bCv μ hμ a n z)
    (hsum : Summable (fun n => ‖(bCv μ hμ a n).toLp 2 volume‖)) :
    h.toLp 2 volume = ∑' n, (bCv μ hμ a n).toLp 2 volume := by
  apply Lp.ext
  have bFe : ∀ᵐ z ∂volume, ∀ n : ℕ,
      (bCv μ hμ a n).toLp 2 volume z = bCv μ hμ a n z :=
    ae_all_iff.mpr (fun n => (bCv μ hμ a n).coeFn_toLp 2 volume)
  filter_upwards [h.coeFn_toLp 2 volume,
    Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hsum), bFe] with z hz hsz htz
  rw [hz, hsz, heq z]
  exact tsum_congr (fun n => (htz n).symm)
private theorem t7e (μ a h : 𝓢(ℂ, ℂ))
    (hμ : Qg (μ : ℂ → ℂ))
    (heq : h.toLp 2 volume = ∑' n, (bCv μ hμ a n).toLp 2 volume)
    (hsum : Summable (fun n => ‖(bCv μ hμ a n).toLp 2 volume‖)) :
    c9R h =ᵐ[volume]
      fun z => ∑' n, c9R (bCv μ hμ a n) z := by
  have jtX : Summable (fun n =>
      ‖bkn ((bCv μ hμ a n).toLp 2 volume)‖) :=
    hsum.of_norm_bounded (fun n => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact orf _)
  have aUp : bkn (h.toLp 2 volume) =
      ∑' n, bkn ((bCv μ hμ a n).toLp 2 volume) := by
    rw [heq, bkn.map_tsum hsum.of_norm]
  have bFe : ∀ᵐ z ∂volume, ∀ n : ℕ,
      c9R (bCv μ hμ a n) z =
        bkn ((bCv μ hμ a n).toLp 2 volume) z :=
    ae_all_iff.mpr (fun n => k5D (bCv μ hμ a n))
  filter_upwards [k5D h,
    Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr jtX), bFe] with z hz hsz htz
  rw [hz, aUp, hsz]
  exact tsum_congr (fun n => (htz n).symm)
theorem t7f (μ : 𝓢(ℂ, ℂ))
    (hμ : Qg (μ : ℂ → ℂ)) {k : ℝ} (hk : k < 1)
    (hbound : ∀ z, ‖μ z‖ ≤ k) (a : 𝓢(ℂ, ℂ))
    (ha : Qg (a : ℂ → ℂ)) :
    ∃ h : 𝓢(ℂ, ℂ), Qg (h : ℂ → ℂ) ∧
      ∀ z, h z = μ z * c9R h z + a z := by
  obtain ⟨hsmooth, hpoint, hsum⟩ := t7a μ hμ hk hbound a
  have hcompact := t7c μ a hμ ha
  let h : 𝓢(ℂ, ℂ) := hcompact.toSchwartzMap hsmooth
  have heq (z : ℂ) : h z = ∑' n, bCv μ hμ a n z := rfl
  have hLp := toLp_eq_neumann_sum μ a h hμ heq hsum
  have hB := t7e μ a h hμ hLp hsum
  have hae : (h : ℂ → ℂ) =ᵐ[volume] fun z => μ z * c9R h z + a z := by
    filter_upwards [hB] with z hz
    rw [heq z, (hpoint z).tsum_eq_zero_add, hz, ← tsum_mul_left]
    change a z + (∑' n, μ z * c9R (bCv μ hμ a n) z) = _
    exact add_comm _ _
  have t7g := Measure.eq_of_ae_eq hae h.continuous
    ((μ.continuous.mul (k5C h).continuous).add a.continuous)
  exact ⟨h, hcompact, fun z => congrFun t7g z⟩
end Complex
end
end
section
open Set Filter MeasureTheory Metric
open scoped Topology SchwartzMap LineDeriv InnerProductSpace
namespace PoincareMT.h5O
open bOV bFo
theorem t6p {n : ℕ}
    (u : ahl n) (d : Fin n → ahl n)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K)
    (huK : ∀ᵐ y ∂volume, y ∉ K → u y = 0)
    (aaj : ∀ i (test : 𝓢(Qa ℝ (Fin n), ℝ)),
      ⟪d i, test.toLp 2 volume⟫_ℝ =
        -(∫ y, u y * fderiv ℝ test y (EuclideanSpace.single i 1)))
    {r : ℝ} (hr : 0 < r) :
    (u, d) ∈ closure (fJP (cthickening r K)) := by
  obtain ⟨S, hsupport, hvalue, hderiv⟩ :=
    t6q u d hK huK aaj hr
  let graph (j : ℕ) : jtM n :=
    ((S j).toLp 2 volume, fun i =>
      (∂_{EuclideanSpace.single i (1 : ℝ)} (S j)).toLp 2 volume)
  have hmem (j : ℕ) : graph j ∈ fJP (cthickening r K) := by
    refine ⟨S j, (S j).smooth 1, (S j).memLp 2 volume,
      fun i => (∂_{EuclideanSpace.single i (1 : ℝ)} (S j)).memLp 2 volume,
      ?_, rfl, fun _ => rfl⟩
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => hx ((hsupport j).2 h))
  have hlim : Tendsto graph atTop (𝓝 (u, d)) :=
    hvalue.prodMk_nhds (tendsto_pi_nhds.mpr hderiv)
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hmem)
theorem t1q {n : ℕ}
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K)
    {S : Set (ahl n)} {R D : ℝ} (hD : 0 ≤ D)
    (hvalue : ∀ u ∈ S, ‖u‖ ≤ R)
    (aaj : ∀ u ∈ S, ∃ d : Fin n → ahl n,
      (∀ i, ‖d i‖ ≤ D) ∧ (∀ᵐ y ∂volume, y ∉ K → u y = 0) ∧
      ∀ i (test : 𝓢(Qa ℝ (Fin n), ℝ)),
        ⟪d i, test.toLp 2 volume⟫_ℝ =
          -(∫ y, u y * fderiv ℝ test y (EuclideanSpace.single i 1))) :
    TotallyBounded S := by
  apply (orh (hK.cthickening (r := 1))
    (R := max R D) (le_max_of_le_right hD)).subset
  intro u hu
  obtain ⟨d, hd, hsupport, hpair⟩ := aaj u hu
  refine ⟨(u, d), ⟨t6p u d hK hsupport hpair
    (by norm_num : (0 : ℝ) < 1), ?_⟩, rfl⟩
  rw [mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le_max (hvalue u hu) ((pi_norm_le_iff_of_nonneg hD).mpr hd)
end PoincareMT.h5O
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
open Proofs.lT
variable {M : Type u} [Qb M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
omit [Qb M] [Qc lQ M] [Qd (𝓡 3) ∞ M] in
private theorem osH (c : ℝ → M) (hp : Function.Periodic c c9)
    {x y : ℝ} (hxy : (x : Real.Angle) = y) : c x = c y := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hxy
  have heq : x = y + (k : ℝ) * c9 := by
    unfold c9
    nlinarith
  rw [heq]
  exact hp.int_mul k y
omit [Qb M] [Qc lQ M] [Qd (𝓡 3) ∞ M] in
private theorem t94 (c : ℝ → M) (hp : Function.Periodic c c9)
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    c w.arg = c (z.arg + (w / z).arg) := by
  apply osH c hp
  rw [Real.Angle.coe_add, Complex.arg_div_coe_angle hw hz]
  abel
omit [Qd (𝓡 3) ∞ M] in
private theorem t95 (c : ℝ → M)
    (hc : Qv 𝓘(ℝ, ℝ) (𝓡 3) 1 c) (hp : Function.Periodic c c9)
    {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) 1 (fun w : ℂ => c w.arg) z := by
  have k55 : z / z ∈ Complex.slitPlane := by simp [div_self hz]
  have hlog : Qq ℝ 1 Complex.log (z / z) :=
    (Complex.contDiffAt_log k55).restrict_scalars ℝ
  have hdiv : Qq ℝ 1 (fun w : ℂ => w / z) z :=
    (contDiff_id.div_const z).contDiffAt
  have hcomp : Qq ℝ 1 (fun w : ℂ => Complex.log (w / z)) z :=
    hlog.comp (f := fun w : ℂ => w / z) z hdiv
  have hangle : Qq ℝ 1 (fun w : ℂ => z.arg + (w / z).arg) z := by
    simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using
      (contDiffAt_const (c := z.arg)).add (Complex.imCLM.contDiff.contDiffAt.comp z hcomp)
  apply (hc.contMDiffAt.comp z hangle.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hz] with w hw
  exact t94 c hp hz hw
noncomputable def osI (c : ℝ → M) (z : aW) : M :=
  c (Complex.orthonormalBasisOneI.repr.symm z).arg
omit [Qd (𝓡 3) ∞ M] in
theorem t96 (c : ℝ → M)
    (hc : Qv 𝓘(ℝ, ℝ) (𝓡 3) 1 c) (hp : Function.Periodic c c9) :
    Qr (𝓡 2) (𝓡 3) 1 (osI c) b84 := by
  intro z hz
  have hz0 : z ≠ 0 := by
    intro heq
    have hpos := hz.1
    norm_num [heq] at hpos
  have bKX : Complex.orthonormalBasisOneI.repr.symm z ≠ 0 := by
    exact fun hzero => hz0 (Complex.orthonormalBasisOneI.repr.symm.map_eq_zero_iff.mp hzero)
  exact ((t95 c hc hp bKX).comp z
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt
      ).contMDiffWithinAt
noncomputable def jt9 (c : ℝ → M)
    (hc : Qv 𝓘(ℝ, ℝ) (𝓡 3) 1 c) (hp : Function.Periodic c c9) :
    yW (M := M) :=
  eIL (osI c) (t96 c hc hp)
theorem k5Z (c : ℝ → M)
    (hc : Qv 𝓘(ℝ, ℝ) (𝓡 3) 1 c) (hp : Function.Periodic c c9)
    (x : ℝ) : qo (jt9 c hc hp) x = c x := by
  change c (Complex.orthonormalBasisOneI.repr.symm (lO x)).arg = c x
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  apply osH c hp
  simpa only [lO, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.Angle.cos_coe, Real.Angle.sin_coe] using
    Complex.arg_cos_add_sin_mul_I_coe_angle (x : Real.Angle)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem t9N (hc : aeE F c)
    {t alpha beta : ℝ} (ht : t ∈ Set.Icc a b) (hab : alpha ≤ beta) :
    (aNF F c t alpha beta) ^ 2 ≤
      akH F c t alpha beta *
        (∫ x in alpha..beta, abB F c t x * oc F c t x) := by
  have hv : Qj (oc F c t) :=
    (oY.bdE F c hc).comp_continuous
      (f := fun x : ℝ => (x, t)) (continuous_id.prodMk continuous_const)
      (fun _ => ⟨Set.mem_univ _, ht⟩)
  have hk : Qj (ah2 F c t) :=
    (oY.dl5 F c hc).comp_continuous
      (f := fun x : ℝ => (x, t)) (continuous_id.prodMk continuous_const)
      (fun _ => ⟨Set.mem_univ _, ht⟩)
  simpa only [aNF, akH, oY.bLo] using
    (intervalIntegral.gsR hab (oY.aPJ F c t)
      (hv.intervalIntegrable alpha beta) ((hk.mul hv).intervalIntegrable alpha beta)
      (((hk.pow 2).mul hv).intervalIntegrable alpha beta))
theorem t9O (hc : aeE F c)
    {t alpha beta : ℝ} (ht : t ∈ Set.Ioo a b)
    (hab : alpha ≤ beta) (aam : beta ≤ alpha + c9) :
    (∫ x in alpha..beta, abB F c t x * oc F c t x) ≤
      ∫ x in (0 : ℝ)..c9, abB F c t x * oc F c t x := by
  have hclosed := Set.Ioo_subset_Icc_self ht
  have hprod := (oY.c8X F c hc).mul
    (oY.bdE F c hc)
  have hcont : Qj
      (fun x => abB F c t x * oc F c t x) :=
    hprod.comp_continuous (f := fun x : ℝ => (x, t))
      (continuous_id.prodMk continuous_const) (fun _ => ⟨Set.mem_univ _, hclosed⟩)
  have hper := (oY.fcY F c hc ht).mul
    (oY.czl F c hc hclosed)
  calc
    _ ≤ ∫ x in alpha..alpha + c9,
        abB F c t x * oc F c t x :=
      intervalIntegral.integral_mono_interval le_rfl hab aam
        (Filter.Eventually.of_forall fun x =>
          mul_nonneg (oY.bOJ F c t x) (oY.aPJ F c t x))
        (hcont.intervalIntegrable _ _)
    _ = _ := by simpa only [zero_add, Pi.mul_apply] using hper.intervalIntegral_add_eq alpha 0
theorem osd (hc : aeE F c)
    {t r delta B : ℝ} (ht : t ∈ Set.Ioo a b) (hr : 0 ≤ r) (hdelta : 0 ≤ delta)
    (zQ : (∫ x in (0 : ℝ)..c9,
      abB F c t x * oc F c t x) ≤ B)
    (jg : r * B ≤ delta ^ 2) : d43 F c t r delta := by
  intro alpha beta hab aam uj
  have he := (t9O F c hc ht hab aam).trans zQ
  have t9P : 0 ≤ ∫ x in alpha..beta,
      abB F c t x * oc F c t x :=
    intervalIntegral.integral_nonneg_of_forall hab fun x =>
      mul_nonneg (oY.bOJ F c t x) (oY.aPJ F c t x)
  exact le_of_sq_le_sq ((t9N F c hc
    (Set.Ioo_subset_Icc_self ht) hab).trans ((mul_le_mul uj he t9P hr).trans jg))
    hdelta
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem uaN (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    {t ell K : ℝ} (ht : t ∈ Icc a b) (hell : 0 < ell)
    (hL : ell ≤ aik P.flow c t) (hK : 0 ≤ K)
    (a0y : ∀ x, 0 ≤ aoD P c t x)
    (kq : ∀ x, ah2 P.flow c t x ≤ K)
    (L : cPI P (fun x => c x t)) (hdegree : L.degree = 1)
    (x : ℝ) :
    aoD P c t x ^ 2 ≤ (circumference / ell) ^ 2 + 2 * K * circumference := by
  have p8 : 0 < c9 := by unfold c9; positivity
  have hv : Qj (oc P.flow c t) :=
    (oY.bdE P.flow c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, ht⟩)
  have al5 := ubg P c hc ht L hdegree x
  have uj : (∫ y in x..x + c9, oc P.flow c t y) =
      aik P.flow c t := by
    simpa only [zero_add, aik] using
      (oY.czl P.flow c hc ht).intervalIntegral_add_eq x 0
  have hderiv : ∀ y ∈ Icc x (x + c9),
      |deriv (aoD P c t) y| ≤ K * oc P.flow c t y := by
    intro y _
    exact (ubd P c hc ht y).trans
      (by simpa only [mul_comm K] using
        mul_le_mul_of_nonneg_left (kq y) (oY.aPJ P.flow c t y))
  have hbound := M65.t7T
    (show x ≤ x + c9 by linarith)
    (fun y => (jui P c hc ht y).differentiableAt) hv hK
    (fun y _ => a0y y) (fun y _ => oY.aPJ P.flow c t y)
    hderiv (by rw [uj]; exact hell.trans_le hL)
    (show x ∈ Icc x (x + c9) by exact ⟨le_rfl, by linarith⟩)
  rw [al5, uj] at hbound
  have hratio : circumference / aik P.flow c t ≤ circumference / ell :=
    div_le_div_of_nonneg_left P.circle.positive.le hell hL
  have aek := pow_le_pow_left₀
    (div_nonneg P.circle.positive.le (hell.le.trans hL)) hratio 2
  exact hbound.trans (add_le_add aek le_rfl)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
theorem h6D (c : ℝ → ℝ → M)
    (hc : aeE F c) {phi : ℝ → ℝ} {x d t : ℝ}
    (jw : Qk phi d x) (hd : 0 < d) (ht : t ∈ Icc a b) :
    oc F (fun y r => c (phi y) r) t x = d * oc F c t (phi x) := by
  have hchain := mfderiv_comp_apply (f := phi) (g := fun y => c y t) x
    ((hc.wA_regular t ht (phi x)).mdifferentiableAt (by norm_num))
    jw.differentiableAt.mdifferentiableAt (1 : ℝ)
  have u7 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) phi x (1 : ℝ) = d := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! jw.deriv
  have aev : jV (n := n) (fun y => c (phi y) t) x =
      d • jV (n := n) (fun y => c y t) (phi x) := by
    change jV (n := n) (fun y => c (phi y) t) x = _ at hchain
    erw [u7] at hchain
    rw [hchain]
    let L : ℝ →L[ℝ] Qf (𝓡 n) (c (phi x) t) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun y => c y t) (phi x)
    change L d = d • L 1
    simpa only [smul_eq_mul, mul_one] using L.map_smul d (1 : ℝ)
  let g := F.metric t
  let : RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change ‖jV (n := n) (fun y => c (phi y) t) x‖ =
    d * ‖jV (n := n) (fun y => c y t) (phi x)‖
  rw [aev, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
theorem uaJ (c : ℝ → ℝ → M)
    (hc : aeE F c) {s : ℝ} (hs : s ∈ Ioo a b) :
    ∃ phi : ℝ ≃o ℝ, phi 0 = 0 ∧
      (∀ x, phi (x + c9) = phi x + c9) ∧
      Qe ℝ ∞ (phi : ℝ → ℝ) ∧
      (∀ x, 0 < deriv (phi : ℝ → ℝ) x) ∧
      ∀ x, oc F (fun y t => c (phi y) t) s x = aik F c s / c9 := by
  have hv : Qe ℝ ∞ (oc F c s) :=
    (oY.bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, hs⟩)
  obtain ⟨phi, hzero, p8, hsmooth, hderiv, hpos, hconstant⟩ :=
    M65.t7J hv
      (oY.aDl F c hc (Ioo_subset_Icc_self hs))
      (show 0 < c9 by unfold c9; positivity)
      (oY.czl F c hc (Ioo_subset_Icc_self hs))
  refine ⟨phi, hzero, p8, hsmooth, hpos, ?_⟩
  intro x
  rw [h6D c hc
    ((hsmooth.differentiable (by simp) x).hasDerivAt) (hpos x) (Ioo_subset_Icc_self hs)]
  exact hconstant x
theorem uae (c : ℝ → ℝ → M)
    (hc : aeE F c) {K0 K1 K2 H : ℝ}
    (bounds : awg F K0 K1 K2)
    {I : Set ℝ} (hI : Convex ℝ I) (hsub : I ⊆ Ioo a b)
    (kq : ∀ t ∈ I, ∀ x, abB F c t x ≤ H)
    {phi : ℝ → ℝ} (jw : Differentiable ℝ phi)
    (hpos : ∀ x, 0 < deriv phi x) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (x : ℝ) :
    Real.exp (-(K2 + H) * |t - s|) *
        oc F (fun y r => c (phi y) r) s x ≤
      oc F (fun y r => c (phi y) r) t x ∧
      oc F (fun y r => c (phi y) r) t x ≤
        Real.exp ((K2 + H) * |t - s|) *
          oc F (fun y r => c (phi y) r) s x := by
  rw [h6D c hc (jw x).hasDerivAt (hpos x)
    (Ioo_subset_Icc_self (hsub hs)),
    h6D c hc (jw x).hasDerivAt (hpos x)
      (Ioo_subset_Icc_self (hsub ht))]
  have hbound := osC c hc bounds hI hsub kq hs ht (phi x)
  constructor
  · simpa only [mul_left_comm (deriv phi x)] using
      mul_le_mul_of_nonneg_left hbound.1 (hpos x).le
  · simpa only [mul_left_comm (deriv phi x)] using
      mul_le_mul_of_nonneg_left hbound.2 (hpos x).le
end PoincareMT
end
section
open Set MeasureTheory Real
open scoped Manifold ContDiff Topology intervalIntegral
namespace PoincareMT
theorem k3c
    (X : aW → aW)
    (hX : ∀ z ∈ n7, Qq ℝ 1 X z) :
    (∫ z in n7, ∑ i : Fin 2,
      inner ℝ ((fderiv ℝ X z) (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      ∫ θ in (-π)..π, inner ℝ (X (Proofs.lT.lO θ))
        (Proofs.lT.lO θ) := by
  let v : Fin 2 → aW := EuclideanSpace.basisFun (Fin 2) ℝ
  let D : aW → ℝ := fun z => ∑ i : Fin 2, inner ℝ ((fderiv ℝ X z) (v i)) (v i)
  let polar : ℝ × ℝ → aW := fun p => p.1 • Proofs.lT.lO p.2
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-π) π
  let S : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π
  let P : ℝ × ℝ → ℝ := Function.uncurry (c9t X)
  let Q : ℝ × ℝ → ℝ := Function.uncurry (cHk X)
  have hπ : -π ≤ π := by linarith [pi_pos]
  have aA8 : Qe ℝ 1 polar :=
    contDiff_fst.smul ((Proofs.lT.aDi.of_le (by simp)).comp contDiff_snd)
  have hτ : Qe ℝ 1 Proofs.lT.aoc := by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i
    · exact contDiff_sin.neg
    · exact contDiff_cos
  have hmem (p : ℝ × ℝ) (hp : p ∈ K) : polar p ∈ n7 := by
    rw [n7, mem_closedBall_zero_iff]
    change ‖p.1 • Proofs.lT.lO p.2‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp.1.1,
      Proofs.lT.amC, mul_one]
    exact hp.1.2
  have hP (p : ℝ × ℝ) (hp : p ∈ K) : Qq ℝ 1 P p := by
    exact contDiffAt_fst.mul (((hX _ (hmem p hp)).comp p aA8.contDiffAt).inner
      ℝ ((Proofs.lT.aDi.of_le (by simp)).comp contDiff_snd).contDiffAt)
  have hQ (p : ℝ × ℝ) (hp : p ∈ K) : Qq ℝ 1 Q p := by
    exact ((hX _ (hmem p hp)).comp p aA8.contDiffAt).inner ℝ
      (hτ.comp contDiff_snd).contDiffAt
  have hD (p : ℝ × ℝ) (hp : p ∈ K) :
      fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1) = p.1 * D (polar p) := by
    have hPr : fderiv ℝ P p (1, 0) =
        deriv (fun r : ℝ => c9t X r p.2) p.1 := by
      have h := ((hP p hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      simpa +instances only [P, Function.comp_def, Function.uncurry_apply_pair, Prod.eta,
        id_eq] using! h.deriv.symm
    have hQr : fderiv ℝ Q p (0, 1) =
        deriv (fun t : ℝ => cHk X p.1 t) p.2 := by
      have h := ((hQ p hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
      simpa +instances only [Q, Function.comp_def, Function.uncurry_apply_pair, Prod.eta,
        id_eq] using! h.deriv.symm
    rw [hPr, hQr, jrV X (hX _ (hmem p hp)), jrW]
  have aiL : Qh (fun p : ℝ × ℝ => p.1 * D (polar p)) K := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_fst.mul
    have hDC : Jb D (polar p) := by
      have h (i : Fin 2) : Jb
          (fun z => inner ℝ ((fderiv ℝ X z) (v i)) (v i)) (polar p) :=
        (((hX _ (hmem p hp)).continuousAt_fderiv (by simp)).clm_apply
          continuousAt_const).inner continuousAt_const
      simpa +instances only [D, Fin.sum_univ_two, Pi.add_apply] using! (h 0).add (h 1)
    exact hDC.comp aA8.continuous.continuousAt
  have hK : Qm K := isCompact_Icc.prod isCompact_Icc
  have oni : IntegrableOn (fun p : ℝ × ℝ => p.1 * D (polar p)) K :=
    aiL.integrableOn_compact hK
  have tVy : IntegrableOn
      (fun p : ℝ × ℝ => fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1)) K := by
    apply oni.congr
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    exact (hD p hp).symm
  have afm := integral2_divergence_prod_of_hasFDerivAt
    P Q (fderiv ℝ P) (fderiv ℝ Q) 0 (-π) 1 π
    (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hπ]
      exact fun p hp => (hP p hp).continuousAt.continuousWithinAt)
    (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hπ]
      exact fun p hp => (hQ p hp).continuousAt.continuousWithinAt)
    (by
      intro p hp
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one,
        min_eq_left hπ, max_eq_right hπ] at hp
      exact ((hP p (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp)).differentiableAt
        (by simp)).hasFDerivAt)
    (by
      intro p hp
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one,
        min_eq_left hπ, max_eq_right hπ] at hp
      exact ((hQ p (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp)).differentiableAt
        (by simp)).hasFDerivAt)
    (by simpa only [uIcc_of_le zero_le_one,
      uIcc_of_le hπ] using tVy)
  have tVz : (∫ z in n7, D z) =
      ∫ r in (0 : ℝ)..1, ∫ θ in (-π)..π, r * D (polar (r, θ)) := by
    rw [Proofs.lT.e9F]
    have hI : IntegrableOn (fun p : ℝ × ℝ => p.1 * D (polar p)) S :=
      oni.mono_set (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
    change (∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π,
      p.1 * D (polar p) ∂volume.prod volume) = _
    rw [setIntegral_prod _ hI]
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    dsimp only
    rw [intervalIntegral.integral_of_le hπ,
      integral_Ioc_eq_integral_Ioo]
  change (∫ z in n7, D z) = _
  rw [tVz]
  have hid : (∫ r in (0 : ℝ)..1, ∫ θ in (-π)..π, r * D (polar (r, θ))) =
      ∫ r in (0 : ℝ)..1, ∫ θ in (-π)..π,
        fderiv ℝ P (r, θ) (1, 0) + fderiv ℝ Q (r, θ) (0, 1) := by
    apply intervalIntegral.integral_congr
    intro r hr
    apply intervalIntegral.integral_congr
    intro θ hθ
    apply (hD (r, θ) ?_).symm
    exact ⟨by simpa only [uIcc_of_le zero_le_one] using hr,
      by simpa only [uIcc_of_le hπ] using hθ⟩
  rw [hid, afm]
  have fdF : (fun r : ℝ => Q (r, π)) = fun r : ℝ => Q (r, -π) := by
    funext r
    simp [Q, cHk, Proofs.lT.lO, Proofs.lT.aoc]
  rw [fdF, sub_self, zero_add]
  simp only [P, Function.uncurry_apply_pair, c9t,
    one_smul, one_mul, zero_mul, intervalIntegral.integral_zero, sub_zero]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.amO
open atB ak2
theorem tRZ {n : ℕ} [Nonempty (Fin n)]
    {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))} (D : aO g)
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {Q : ℂ → Fin n → ℂ}
    {r : ℝ} (hr : 0 < r) (m : ℕ)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hHi : ContDiffOn ℝ ∞ H (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (hQ : ContinuousOn Q (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hQ1 : ContDiffOn ℝ 1 Q (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (bb6 : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}, Q z ≠ 0)
    (xg : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      aEQ H r z = z ^ m • Q z)
    (abP : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z
      g.inner (H z) (T 1) (T 1) = g.inner (H z) (T I) (T I) ∧
        g.inner (H z) (T 1) (T I) = 0)
    (dPj : MemLp (fun z => fderiv ℝ Q z 1)
      2 (volume.restrict (ball (0 : ℂ) r ∩ {z | 0 < z.im})))
    (dPk : MemLp (fun z => fderiv ℝ Q z I)
      2 (volume.restrict (ball (0 : ℂ) r ∩ {z | 0 < z.im}))) (i j : Fin 2) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
    let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
    let F := H ∘ e.symm
    let lam := fun z => g.inner (F z)
      (fderivWithin ℝ H K (e.symm z) 1) (fderivWithin ℝ H K (e.symm z) 1)
    IntegrableOn (fun z =>
      let B := cZH D F z (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j)
      g.inner (F z) B B / lam z) (e.symm ⁻¹' W) volume := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
  let Kp := e.symm ⁻¹' K
  let Wp := e.symm ⁻¹' W
  let F := H ∘ e.symm
  let jr9 := fun z => g.jd (H z)
    (fderivWithin ℝ H K z 1) (fderivWithin ℝ H K z 1)
  let lam := jr9 ∘ e.symm
  let PC := fun z => b5k (g.jd (H z))
    (aM2 (Q z)) (a7H (Q z))
  let P := PC ∘ e.symm
  obtain ⟨hW, _hKclosed, fI3, _hclosure⟩ := bsY hr
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) r).inter_right
    (isClosed_le continuous_const continuous_im)
  have hWK : W ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  have hKp : IsCompact Kp := e.symm.toHomeomorph.isCompact_preimage.mpr hK
  have hWp : IsOpen Wp := hW.preimage e.symm.continuous
  have h4F : Wp ⊆ Kp := preimage_mono hWK
  have hFs : ContDiffOn ℝ ∞ F Wp := hHi.comp e.symm.contDiff.contDiffOn (fun _ hz => hz)
  have hFc : ContinuousOn F Kp :=
    hH.continuousOn.comp e.symm.continuous.continuousOn (fun _ hz => hz)
  have hGc : ContinuousOn (fun z => g.jd (H z)) K :=
    (contDiff_iff_contDiffAt.mpr g.afL).continuous.comp_continuousOn
      hH.continuousOn
  have hDc : ContinuousOn (fun z => fderivWithin ℝ H K z 1) K :=
    (hH.continuousOn_fderivWithin fI3 le_rfl).clm_apply continuousOn_const
  have tR0 : ContinuousOn jr9 K := (hGc.clm_apply hDc).clm_apply hDc
  have aq3 : ContinuousOn lam Kp :=
    tR0.comp e.symm.continuous.continuousOn (fun _ hz => hz)
  have he0 : e.symm (b 0) = (1 : ℂ) := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext k
    fin_cases k <;> simp [e, b, orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have heI : e.symm (b 1) = I := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext k
    fin_cases k <;> simp [e, b, orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have hF0 (z : aW) : fderiv ℝ F z (b 0) = fderiv ℝ H (e.symm z) 1 := by
    rw [e.symm.comp_right_fderiv]
    change fderiv ℝ H (e.symm z) (e.symm (b 0)) = _
    rw [he0]
  have hF1 (z : aW) : fderiv ℝ F z (b 1) = fderiv ℝ H (e.symm z) I := by
    rw [e.symm.comp_right_fderiv]
    change fderiv ℝ H (e.symm z) (e.symm (b 1)) = _
    rw [heI]
  have dzL (z : aW) (hz : z ∈ Wp) :
      lam z = g.jd (F z)
        (fderiv ℝ H (e.symm z) 1) (fderiv ℝ H (e.symm z) 1) := by
    change g.jd (H (e.symm z))
      (fderivWithin ℝ H K (e.symm z) 1) (fderivWithin ℝ H K (e.symm z) 1) = _
    rw [fderivWithin_of_mem_nhds (dzH hz)]
    rfl
  obtain ⟨hPC, tR1, hpos, hP1, hPI⟩ :=
    olY g hr m hH hQ hQ1 bb6 xg abP dPj dPk
  have a99 (z : aW) (hz : z ∈ Wp) :
      0 < lam z ∧ xZ g F z = lam z • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hc := abP (e.symm z) (hWK hz)
    dsimp only at hc
    rw [fderivWithin_of_mem_nhds (dzH hz)] at hc
    change g.jd (F z) (fderiv ℝ H (e.symm z) 1)
        (fderiv ℝ H (e.symm z) 1) = g.jd (F z)
          (fderiv ℝ H (e.symm z) I) (fderiv ℝ H (e.symm z) I) ∧
      g.jd (F z) (fderiv ℝ H (e.symm z) 1)
        (fderiv ℝ H (e.symm z) I) = 0 at hc
    refine ⟨by rw [dzL z hz]; exact hpos (e.symm z) hz, ?_⟩
    have hpair (a d : Fin 2) :
        g.jd (F z) (fderiv ℝ F z (b a)) (fderiv ℝ F z (b d)) =
          if a = d then lam z else 0 := by
      fin_cases a <;> fin_cases d
      · change g.jd (F z) (fderiv ℝ F z (b 0))
          (fderiv ℝ F z (b 0)) = lam z
        rw [hF0, dzL z hz]
      · change g.jd (F z) (fderiv ℝ F z (b 0))
          (fderiv ℝ F z (b 1)) = 0
        rw [hF0, hF1]
        exact hc.2
      · change g.jd (F z) (fderiv ℝ F z (b 1))
          (fderiv ℝ F z (b 0)) = 0
        rw [hF1, hF0]
        exact (g.symm _ _ _).trans hc.2
      · change g.jd (F z) (fderiv ℝ F z (b 1))
          (fderiv ℝ F z (b 1)) = lam z
        rw [hF1, dzL z hz]
        exact hc.1.symm
    ext a d
    simpa +instances only [xZ, mfderiv_eq_fderiv, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, b] using! hpair a d
  have hP : ContinuousOn P Kp :=
    hPC.comp e.symm.continuous.continuousOn (fun _ hz => hz)
  have aQg (z : aW) (hz : z ∈ Wp) : P z = cfG g F z := by
    change PC (e.symm z) = b5k (g.jd (F z))
      (fderiv ℝ F z (b 0)) (fderiv ℝ F z (b 1))
    rw [hF0, hF1]
    exact tR1 (e.symm z) hz
  have hDP (a : Fin 2) : MemLp (fun z => fderiv ℝ P z (b a))
      2 (volume.restrict (Kp ∩ Wp)) := by
    rw [inter_eq_right.mpr h4F]
    have heμ := orthonormalBasisOneI.measurePreserving_repr_symm.restrict_preimage_emb
      e.symm.toHomeomorph.measurableEmbedding W
    have z8 : MemLp (fun z => fderiv ℝ PC (e.symm z) (e.symm (b a)))
        2 (volume.restrict Wp) := by
      fin_cases a
      · change MemLp (fun z => fderiv ℝ PC (e.symm z) (e.symm (b 0)))
          2 (volume.restrict Wp)
        rw [he0]
        exact hP1.comp_measurePreserving heμ
      · change MemLp (fun z => fderiv ℝ PC (e.symm z) (e.symm (b 1)))
          2 (volume.restrict Wp)
        rw [heI]
        exact hPI.comp_measurePreserving heμ
    apply z8.ae_eq
    filter_upwards with z
    rw [e.symm.comp_right_fderiv]
    rfl
  have hh := olZ D hKp hWp hFc hFs aq3 a99
    hP aQg i j (hDP i)
  rw [inter_eq_right.mpr h4F] at hh
  exact hh
end PoincareMT.amO
end
end
section
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
namespace PoincareMT.ak2
private theorem tRJ
    {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
    {F : aW → Qa ℝ (Fin n)} {x : aW} {c : ℝ}
    (abP : xZ g F x = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (v w : aW) :
    g.jd (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) =
      c * inner ℝ v w := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have he (i j : Fin 2) :
      g.jd (F x) (fderiv ℝ F x (e i)) (fderiv ℝ F x (e j)) =
        if i = j then c else 0 := by
    have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i j) abP
    simpa +instances only [xZ, mfderiv_eq_fderiv, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using! hh
  have hv (a : aW) : a = a 0 • e 0 + a 1 • e 1 := by
    ext i
    fin_cases i <;> simp [e, EuclideanSpace.basisFun_apply]
  have hin : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  rw [hin]
  conv_lhs => rw [hv v, hv w]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  change w 0 * (v 0 * g.jd (F x) (fderiv ℝ F x (e 0))
      (fderiv ℝ F x (e 0)) + v 1 * g.jd (F x)
        (fderiv ℝ F x (e 1)) (fderiv ℝ F x (e 0))) +
    w 1 * (v 0 * g.jd (F x) (fderiv ℝ F x (e 0))
      (fderiv ℝ F x (e 1)) + v 1 * g.jd (F x)
        (fderiv ℝ F x (e 1)) (fderiv ℝ F x (e 1))) = _
  rw [he, he, he, he]
  norm_num
  ring
theorem tRK
    {n : ℕ} {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))}
    (D : aO g) {F : aW → EuclideanSpace ℝ (Fin n)}
    {U : Set aW} (hU : IsOpen U) {x : aW} (hx : x ∈ U)
    (hF : ContDiffOn ℝ ∞ F U) {c : aW → ℝ}
    (hc : ContDiffOn ℝ ∞ c U) (hcpos : ∀ y ∈ U, 0 < c y)
    (abP : ∀ y ∈ U, xZ g F y = c y • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ;
    -(∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ (fun z => Real.log (c z)) y (e i))
        x (e i)) / 2 =
      (D.jW (F x) (fderiv ℝ F x (e 0)) (fderiv ℝ F x (e 1))
        (fderiv ℝ F x (e 0)) (fderiv ℝ F x (e 1)) +
        g.inner (F x) (cZH D F x (e 0) (e 0))
          (cZH D F x (e 1) (e 1)) -
        g.inner (F x) (cZH D F x (e 0) (e 1))
          (cZH D F x (e 0) (e 1))) / c x := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let δ : aW →L[ℝ] aW →L[ℝ] ℝ := innerSL ℝ
  let B (y : aW) : aW →L[ℝ] aW →L[ℝ] ℝ := c y • δ
  have hB : ContDiffOn ℝ ∞ B U := by
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight δ).contDiff.comp_contDiffOn hc
  have hBs (y : aW) (_hy : y ∈ U) (v w : aW) : B y v w = B y w v := by
    change c y * inner ℝ v w = c y * inner ℝ w v
    rw [real_inner_comm v w]
  have hBp (y : aW) (hy : y ∈ U) (v : aW) (hv : v ≠ 0) :
      0 < B y v v := by
    exact mul_pos (hcpos y hy) (real_inner_self_pos.mpr hv)
  obtain ⟨h, Ds, V, hV, hxV, hVU, heq⟩ :=
    RiemannianMetric.aIZ hU hx B hB hBs hBp
  have hFs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hF y hy).contDiffAt (hU.mem_nhds hy)
  have d7 : ∀ᶠ y in 𝓝 x, ∀ v w,
      h.inner y v w = g.inner (F y) (fderiv ℝ F y v) (fderiv ℝ F y w) := by
    filter_upwards [hV.mem_nhds hxV] with y hy v w
    change h.jd y v w =
      g.jd (F y) (fderiv ℝ F y v) (fderiv ℝ F y w)
    rw [heq y hy]
    exact (tRJ (abP y (hVU hy)) v w).symm
  have tRL (y : aW) (hy : y ∈ V) (i j : Fin 2) :
      h.jd y (e i) (e j) = if i = j then c y else 0 := by
    rw [heq y hy]
    change c y * inner ℝ (e i) (e j) = _
    simp only [e.inner_eq_ite, mul_ite, mul_one, mul_zero]
  have hR := olW Ds hV hxV (hc.mono hVU)
    (fun y hy => hcpos y (hVU hy)) tRL
  have hN (i j : Fin 2) : ayE D Ds F x (e i) (e j) =
      cZH D F x (e i) (e j) :=
    tRM D Ds hFs.self_of_nhds d7
      (hcpos x hx) (abP x hx) (e i) (e j)
  have hG := olX D Ds hFs d7 (e 0) (e 1) (e 0) (e 1)
  rw [fC1 D Ds hFs.self_of_nhds (e 1) (e 0), hN, hN, hN] at hG
  exact hR.symm.trans (congrArg (fun t : ℝ => t / c x) hG)
end PoincareMT.ak2
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
noncomputable def h4q {g : RiemannianMetric n M} (D : aO g)
    (f : aW → M) (x u v : aW) : Qf (𝓡 n) (f x) :=
  adf D (fun r => f (x + r • u))
    (fun r => mfderiv (𝓡 2) (𝓡 n) f (x + r • u) v) 0
theorem olD {g : RiemannianMetric n M}
    (D : aO g) (f : aW → M) (x : aW) :
    b91 D f x = ∑ i : Fin 2, h4q D f x
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i) := rfl
theorem h4k (p : M) {f : aW → M} {x : aW}
    (hf : Qi (𝓡 2) (𝓡 n) f x)
    (hx : f x ∈ (chartAt (Qa ℝ (Fin n)) p).source) (v : aW) :
    Proofs.M09.aaf p
      (fderiv ℝ ((chartAt (Qa ℝ (Fin n)) p) ∘ f) x v) (f x) =
        mfderiv (𝓡 2) (𝓡 n) f x v := by
  let c := chartAt (Qa ℝ (Fin n)) p
  have hi : (mfderiv (𝓡 n) (𝓡 n) c (f x)).IsInvertible :=
    ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv hx, rfl⟩
  have hc := mfderiv_comp x ((mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt hx) hf
  rw [mfderiv_eq_fderiv] at hc
  change (mfderiv (𝓡 n) (𝓡 n) c (f x)).inverse
    (fderiv ℝ (c ∘ f) x v) = mfderiv (𝓡 2) (𝓡 n) f x v
  rw [hc]
  change (mfderiv (𝓡 n) (𝓡 n) c (f x)).inverse
    (mfderiv (𝓡 n) (𝓡 n) c (f x) (mfderiv (𝓡 2) (𝓡 n) f x v)) = _
  exact hi.inverse_apply_self _
end PoincareMT
end
section
open MeasureTheory Set Filter Metric
open scoped Topology SchwartzMap LineDeriv InnerProductSpace
namespace PoincareMT.avb
open bOV bIl bFo
  fJC fJD
local notation "E" => EuclideanSpace ℝ (Fin 2)
private theorem t5Z (a b : 𝓢(E, ℝ)) (u : ahl 2) :
    axn (dz6 a b) u =
      axn a (axn b u) := by
  apply Lp.ext
  filter_upwards [bqu (dz6 a b) u,
    bqu a (axn b u), bqu b u]
    with z hleft hright hb
  rw [hleft, hright, hb, k5v, mul_assoc]
private theorem t50 (a : 𝓢(E, ℝ)) (u : ahl 2) (v : E) :
    axn (∂_{v} (dz6 a a)) u =
      (2 : ℝ) • axn a (axn (∂_{v} a) u) := by
  apply Lp.ext
  filter_upwards [bqu (∂_{v} (dz6 a a)) u,
    Lp.coeFn_smul (2 : ℝ) (axn a (axn (∂_{v} a) u)),
    bqu a (axn (∂_{v} a) u),
    bqu (∂_{v} a) u] with z hl hr ha hd
  rw [hl, hr, Pi.smul_apply, smul_eq_mul, ha, hd, oq1]
  simp only [add_apply, k5v]
  ring
private theorem t51 (a : 𝓢(E, ℝ)) (u : ahl 2) {B : ℝ}
    (hb : ∀ᵐ z ∂volume, ‖u z‖ ≤ B) :
    ∀ᵐ z ∂volume, ‖a z * u z‖ ≤ SchwartzMap.seminorm ℝ 0 0 a * B := by
  filter_upwards [hb] with z hz
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (a.norm_le_seminorm ℝ z) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hz (apply_nonneg _ _))
theorem t2P (u : ahl 2) (d : Fin 2 → ahl 2)
    (f : E → ℝ) (hf : Integrable f volume) {U : Set E} (hU : IsOpen U)
    (aaj : ∀ i (φ : 𝓢(E, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    (heq : ∀ φ : 𝓢(E, ℝ), Qg φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f z * φ z))
    {B : ℝ} (hbound : ∀ᵐ z ∂volume, ‖u z‖ ≤ B)
    (η : 𝓢(E, ℝ)) (hc : Qg η) (hs : tsupport η ⊆ U) :
    (∑ i : Fin 2, ‖axn η (d i)‖ ^ 2) +
      2 * (∑ i : Fin 2, ⟪axn η (d i),
        axn (∂_{EuclideanSpace.single i (1 : ℝ)} η) u⟫_ℝ) =
      -(∫ z, η z ^ 2 * (f z * u z)) := by
  let a := dz6 η η
  let w := axn a u
  let dw (i : Fin 2) := axn a (d i) +
    axn (∂_{EuclideanSpace.single i (1 : ℝ)} a) u
  have hw : ∀ᵐ z ∂volume, ‖w z‖ ≤ SchwartzMap.seminorm ℝ 0 0 a * B := by
    filter_upwards [bqu a u, t51 a u hbound]
      with z hz hb
    simpa only [w, hz] using hb
  have hwK : ∀ᵐ z ∂volume, z ∉ tsupport η → w z = 0 := by
    filter_upwards [bqu a u] with z hz
    intro hnot
    rw [hz]
    change (η z * η z) * u z = 0
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, zero_mul]
  have hdw (i : Fin 2) (φ : 𝓢(E, ℝ)) :
      ⟪dw i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, w z * fderiv ℝ φ z (EuclideanSpace.single i 1)) := by
    have hh := a2R.mul u (d i) (EuclideanSpace.single i 1)
      (k5o u (d i)
        (EuclideanSpace.single i 1) (aaj i)) a φ
    simpa only [bLz, SchwartzMap.lineDerivOp_apply_eq_fderiv] using hh
  have af3 := t15 d f hf hU heq w dw hc hs hwK hdw hw
  have hdiag (i : Fin 2) : ⟪d i, axn a (d i)⟫_ℝ =
      ‖axn η (d i)‖ ^ 2 := by
    rw [t5Z, ← gtA, real_inner_self_eq_norm_sq]
  have mD (i : Fin 2) :
      ⟪d i, axn (∂_{EuclideanSpace.single i (1 : ℝ)} a) u⟫_ℝ =
        2 * ⟪axn η (d i),
          axn (∂_{EuclideanSpace.single i (1 : ℝ)} η) u⟫_ℝ := by
    rw [t50, real_inner_smul_right,
      ← gtA]
  have boc : (∫ z, f z * w z) = ∫ z, η z ^ 2 * (f z * u z) := by
    apply integral_congr_ae
    filter_upwards [bqu a u] with z hz
    rw [hz]
    change f z * (η z * η z * u z) = _
    ring
  simpa only [dw, inner_add_right, hdiag, mD, Finset.sum_add_distrib,
    ← Finset.mul_sum, boc] using af3
end PoincareMT.avb
end
section
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.aqW
theorem tX9 (r : ℝ) (z v : aW) :
    fderiv ℝ (a2Q r) z v =
      r⁻¹ ^ 3 * fderiv ℝ dmf (r⁻¹ • z) v := by
  have hl : HasFDerivAt (fun w : aW => r⁻¹ • w)
      (r⁻¹ • ContinuousLinearMap.id ℝ aW) z := by
    simpa +instances only [Pi.smul_apply, id_eq] using! (hasFDerivAt_id z).const_smul r⁻¹
  have hρ : Jc ℝ dmf (r⁻¹ • z) :=
    ((b99.gtb
    (by norm_num : (0 : ℝ) < 1)).differentiable (by simp)) (r⁻¹ • z)
  have hd := (hρ.hasFDerivAt.comp z hl).const_mul (r⁻¹ ^ 2)
  change HasFDerivAt (a2Q r) _ z at hd
  rw [hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring
theorem tYa {r : ℝ} (hr : r ≠ 0) (z : aW) :
    Qk (fun s => a2Q s z)
      (-2 * r⁻¹ * a2Q r z - r⁻¹ * fderiv ℝ (a2Q r) z z) r := by
  have hi : Qk (fun s : ℝ => s⁻¹) (-(r⁻¹ ^ 2)) r := by
    simpa only [inv_pow] using hasDerivAt_inv hr
  have hρ : Jc ℝ dmf (r⁻¹ • z) :=
    ((b99.gtb
    (by norm_num : (0 : ℝ) < 1)).differentiable (by simp)) (r⁻¹ • z)
  have hc := hρ.hasFDerivAt.comp_hasDerivAt r (hi.smul_const z)
  have hd := (hi.pow 2).fun_mul hc
  change HasDerivAt (fun s => a2Q s z) _ r at hd
  apply hd.congr_deriv
  simp only [tX9, a2Q, map_smul, smul_eq_mul,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Function.comp_apply, Pi.pow_apply]
  ring
theorem tXR {r : ℝ} (hr : r ≠ 0) (x z : aW) :
    Qk (fun s => a2Q s (x - z))
      (∑ i : Fin 2, fderiv ℝ (fun y : aW =>
        ((x i - y i) / r) * a2Q r (x - y)) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) r := by
  apply (tYa hr (x - z)).congr_deriv
  have hk : Jc ℝ (a2Q r) (x - z) :=
    ((eqf r).differentiable (by simp)) (x - z)
  have harg : HasFDerivAt (fun y : aW => x - y)
      (0 - ContinuousLinearMap.id ℝ aW) z :=
    (hasFDerivAt_const x z).sub (hasFDerivAt_id z)
  have aNB := hk.hasFDerivAt.comp z harg
  have aaL (i : Fin 2) :
      fderiv ℝ (fun y : aW => ((x i - y i) / r) * a2Q r (x - y)) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      -r⁻¹ * a2Q r (x - z) - ((x i - z i) / r) *
        fderiv ℝ (a2Q r) (x - z) (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    have jU := ((hasFDerivAt_const (𝕜 := ℝ) (x i) z).sub
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).mul_const r⁻¹
    have hd := jU.mul aNB
    simp only [← div_eq_mul_inv] at hd
    change HasFDerivAt (fun y : aW =>
      ((x i - y i) / r) * a2Q r (x - y)) _ z at hd
    rw [hd.fderiv]
    simp [EuclideanSpace.basisFun_apply, div_eq_mul_inv]
    ring
  have azW : (∑ i : Fin 2, (x - z) i • EuclideanSpace.basisFun (Fin 2) ℝ i) = x - z :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (x - z)
  have aj7 := congrArg (fderiv ℝ (a2Q r) (x - z)) azW
  simp only [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul, PiLp.sub_apply] at aj7
  rw [Fin.sum_univ_two, aaL 0, aaL 1, ← aj7]
  ring
end PoincareMT.aqW
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap LineDeriv InnerProductSpace
namespace PoincareMT.aLT
private theorem k3M {N : ℕ} {U : Set aW}
    (Y : atO (fun y : Qa ℝ (Fin N) => y) U)
    (θ : 𝓢(aW, ℝ)) (hc : Qg θ) (hs : tsupport θ ⊆ U) :
    MemLp (fun z => θ z • Y.value z) 2 volume ∧
      (∀ i, MemLp (fun z => θ z • Y.derivative i z +
        fderiv ℝ θ z (EuclideanSpace.basisFun (Fin 2) ℝ i) • Y.value z) 2 volume) ∧
      ∀ (φ : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N),
        (∫ z, φ z * (θ z • Y.derivative i z +
          fderiv ℝ θ z (EuclideanSpace.basisFun (Fin 2) ℝ i) • Y.value z) j) =
        -(∫ z, fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) *
          (θ z • Y.value z) j) := by
  choose u d hu hd hw using fun j => Y.fJi j θ hc hs
  refine ⟨MemLp.of_eval_piLp (fun j => (Lp.memLp (u j)).ae_eq (hu j)),
    fun i => MemLp.of_eval_piLp (fun j => (Lp.memLp (d j i)).ae_eq (hd j i)), ?_⟩
  intro φ i j
  have h := hw j i φ
  rw [bFo.bLz] at h
  have hleft : (∫ z, d j i z * φ z) =
      ∫ z, φ z * (θ z • Y.derivative i z +
        fderiv ℝ θ z (EuclideanSpace.basisFun (Fin 2) ℝ i) • Y.value z) j := by
    apply integral_congr_ae
    filter_upwards [hd j i] with z hz
    rw [hz]
    exact mul_comm _ _
  have hright : (∫ z, u j z * fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      ∫ z, fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * (θ z • Y.value z) j := by
    apply integral_congr_ae
    filter_upwards [hu j] with z hz
    rw [hz]
    exact mul_comm _ _
  rwa [hleft, hright] at h
set_option maxHeartbeats 800000 in
def tXS {N : ℕ} {U : Set aW}
    (X Y : atO (fun y : Qa ℝ (Fin N) => y) U)
    (θ : 𝓢(aW, ℝ)) (hc : Qg θ) (hs : tsupport θ ⊆ U)
    (t : ℝ) : atO (fun y : Qa ℝ (Fin N) => y) U := by
  let W (z : aW) := θ z • Y.value z
  let A (i : Fin 2) (z : aW) := θ z • Y.derivative i z +
    fderiv ℝ θ z (EuclideanSpace.basisFun (Fin 2) ℝ i) • Y.value z
  have hW := (k3M Y θ hc hs).1
  have hA := (k3M Y θ hc hs).2.1
  have hw := (k3M Y θ hc hs).2.2
  have hzero (z : aW) (hz : z ∉ U) : W z = 0 ∧ ∀ i, A i z = 0 := by
    have hzθ : z ∉ tsupport θ := fun hm => hz (hs hm)
    have hθ := image_eq_zero_of_notMem_tsupport hzθ
    have hD := fderiv_of_notMem_tsupport ℝ hzθ
    exact ⟨by simp only [W, hθ, zero_smul], fun i => by
      simp only [A, hθ, hD, zero_apply, zero_smul, add_zero]⟩
  refine {
    value := fun z => X.value z + t • W z
    derivative := fun i z => X.derivative i z + t • A i z
    bmw := fun K hK hKU => (X.bmw K hK hKU).add ((hW.restrict K).const_smul t)
    a0B := fun i K hK hKU =>
      (X.a0B i K hK hKU).add (((hA i).restrict K).const_smul t)
    aUg := ?_ }
  intro φ hφ hφU i j
  let b := EuclideanSpace.basisFun (Fin 2) ℝ i
  have hXA := X.eL6 φ hφ hφU i j
  have hXV := X.fJd φ hφ hφU i j
  have hPA : IntegrableOn (fun z => φ z * A i z j) U :=
    ((φ.memLp 2 volume).integrable_mul ((hA i).eval_piLp j)).integrableOn
  have hPV : IntegrableOn (fun z => fderiv ℝ φ z b * W z j) U :=
    (((∂_{b} φ).memLp 2 volume).integrable_mul (hW.eval_piLp j)).integrableOn
  have hprod : (∫ z in U, φ z * A i z j) = -(∫ z in U, fderiv ℝ φ z b * W z j) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [(hzero z hz).2 i]; simp only [PiLp.zero_apply, mul_zero])]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [(hzero z hz).1]; simp only [PiLp.zero_apply, mul_zero])]
    exact hw φ i j
  have hleft : (∫ z in U, φ z * (X.derivative i z + t • A i z) j) =
      (∫ z in U, φ z * X.derivative i z j) + t * ∫ z in U, φ z * A i z j := by
    calc
      _ = ∫ z in U, φ z * X.derivative i z j + t * (φ z * A i z j) := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by change φ z * (X.derivative i z j + t * A i z j) = _; ring
      _ = _ := by rw [integral_add hXA (hPA.const_mul t), integral_const_mul]
  have hright : (∫ z in U, fderiv ℝ φ z b * (X.value z + t • W z) j) =
      (∫ z in U, fderiv ℝ φ z b * X.value z j) +
        t * ∫ z in U, fderiv ℝ φ z b * W z j := by
    calc
      _ = ∫ z in U, fderiv ℝ φ z b * X.value z j + t * (fderiv ℝ φ z b * W z j) := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by change fderiv ℝ φ z b * (X.value z j + t * W z j) = _; ring
      _ = _ := by rw [integral_add hXV (hPV.const_mul t), integral_const_mul]
  change (∫ z in U, φ z * (X.derivative i z + t • A i z) j) =
    -(∫ z in U, fderiv ℝ φ z b * (X.value z + t • W z) j)
  rw [hleft, hright, X.aUg φ hφ hφU i j, hprod]
  ring
end PoincareMT.aLT
end
end
section
open Set Metric Filter
open scoped Topology SchwartzMap ContDiff
namespace PoincareMT.aqW
theorem eqh {U : Set aW} (hU : IsOpen U)
    (x : aW) {R : ℝ} (hR : 0 ≤ R) (hRU : closedBall x R ⊆ U) :
    ∃ θ : 𝓢(aW, ℝ), Qg θ ∧ tsupport θ ⊆ U ∧
      ∀ z ∈ closedBall x R,
        (θ =ᶠ[𝓝 z] fun _ => (1 : ℝ)) ∧ θ z = 1 ∧ fderiv ℝ θ z = 0 := by
  obtain ⟨δ, hδ, hδU⟩ :=
    (isCompact_closedBall x R).exists_cthickening_subset_open hU hRU
  rw [cthickening_closedBall hδ.le hR] at hδU
  let c : ContDiffBump x :=
    { rIn := R + δ / 3
      rOut := R + 2 * δ / 3
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let θ : 𝓢(aW, ℝ) := c.hasCompactSupport.toSchwartzMap c.contDiff
  refine ⟨θ, c.hasCompactSupport, ?_, ?_⟩
  · change tsupport c ⊆ U
    rw [c.tsupport_eq]
    apply Subset.trans _ hδU
    exact closedBall_subset_closedBall (by dsimp only [c]; linarith)
  · intro z hz
    have hz' : z ∈ ball x c.rIn := by
      change dist z x < R + δ / 3
      have hzd : dist z x ≤ R := hz
      linarith
    have heq : θ =ᶠ[𝓝 z] fun _ => (1 : ℝ) := c.eventuallyEq_one_of_mem_ball hz'
    refine ⟨heq, heq.eq_of_nhds, ?_⟩
    rw [heq.fderiv_eq, fderiv_const_apply]
end PoincareMT.aqW
end
section
noncomputable section
open Set Metric MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT.aqW
def bLy (x z : aW) : ℝ × ℝ :=
  polarCoord (Proofs.lT.bl5 (z - x))
theorem ooC (x : aW) :
    Measurable (bLy x) := by
  have h : Measurable (fun z : aW =>
      Proofs.lT.bl5 (z - x)) :=
    Proofs.lT.bl5.measurable.comp (continuous_id.sub continuous_const).measurable
  exact ((Real.continuous_sqrt.measurable.comp
    ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))).prodMk
    (Complex.measurable_arg.comp Complex.equivRealProdCLM.symm.continuous.measurable)).comp h
theorem ooD (x z : aW) :
    (bLy x z).1 = ‖z - x‖ := by
  change Real.sqrt ((z - x) 0 ^ 2 + (z - x) 1 ^ 2) = ‖z - x‖
  have h := EuclideanSpace.real_norm_sq_eq (z - x)
  rw [Fin.sum_univ_two] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]
theorem ooE (x z : aW) :
    (bLy x z).2 ∈ Icc (-Real.pi) Real.pi :=
  ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
theorem h5j (x : aW) {p : ℝ × ℝ}
    (hp : p ∈ polarCoord.target) : bLy x (ad2 x p) = p := by
  unfold bLy ad2
  rw [add_sub_cancel_left, ← Proofs.lT.d3o,
    MeasurableEquiv.apply_symm_apply]
  exact polarCoord.right_inv hp
theorem ooF (x : aW) :
    MeasurePreserving (bLy x) volume b95 := by
  refine ⟨ooC x, ?_⟩
  have ht : ∀ᵐ p ∂b95, p ∈ polarCoord.target :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem polarCoord.open_target.measurableSet)
  have heq : (bLy x ∘ ad2 x) =ᵐ[b95] id := by
    filter_upwards [ht] with p hp
    exact h5j x hp
  rw [← (csr x).map_eq,
    Measure.map_map (ooC x) (csr x).measurable,
    Measure.map_congr heq, Measure.map_id]
theorem onM (x : aW) (r : ℝ) :
    bLy x ⁻¹' (Icc (0 : ℝ) r ×ˢ Icc (-Real.pi) Real.pi) =
      closedBall x r := by
  ext z
  simp only [mem_preimage, mem_prod, mem_Icc, ooD,
    norm_nonneg, true_and, mem_closedBall, dist_eq_norm]
  exact and_iff_left (ooE x z)
theorem tY6 (x : aW) (r : ℝ) :
    MeasurePreserving (bLy x) (volume.restrict (closedBall x r))
      (b95.restrict (Icc (0 : ℝ) r ×ˢ Icc (-Real.pi) Real.pi)) := by
  simpa only [onM] using
    (ooF x).restrict_preimage
      (s := Icc (0 : ℝ) r ×ˢ Icc (-Real.pi) Real.pi)
      (measurableSet_Icc.prod measurableSet_Icc)
theorem tY7 (r : ℝ) :
    b95.restrict (Icc (0 : ℝ) r ×ˢ Icc (-Real.pi) Real.pi) ≤
      ENNReal.ofReal r • volume.restrict (Icc (0 : ℝ) r ×ˢ Icc (-Real.pi) Real.pi) := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc (-Real.pi) Real.pi
  have hS : Qy S := measurableSet_Icc.prod measurableSet_Icc
  change b95.restrict S ≤ _
  rw [b95, restrict_withDensity hS]
  calc
    _ ≤ ((volume.restrict polarCoord.target).restrict S).withDensity
        (fun _ => ENNReal.ofReal r) := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem hS] with p hp
      exact ENNReal.ofReal_le_ofReal hp.1.2
    _ = ENNReal.ofReal r • (volume.restrict polarCoord.target).restrict S :=
      withDensity_const _
    _ ≤ _ := smul_le_smul_left _ (Measure.restrict_mono_measure Measure.restrict_le_self S)
theorem onN {E : Type*} [Ql E]
    {f : ℝ × ℝ → E} {p : ℝ≥0∞} {r : ℝ}
    (hf : MemLp f p (volume.restrict (Icc (0 : ℝ) r ×ˢ Icc (-Real.pi) Real.pi)))
    (x : aW) :
    MemLp (fun z => f (bLy x z)) p (volume.restrict (closedBall x r)) := by
  have h := hf.of_measure_le_smul ENNReal.ofReal_ne_top (tY7 r)
  exact h.comp_measurePreserving (tY6 x r)
end PoincareMT.aqW
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PoincareMT.aqW
variable {E : Type*} [Ql E] [Qs ℝ E]
def eqe (x : aW) {ε : ℝ} (R : ℝ) (hε : 0 < ε) :
    Lp E 2 (volume : Measure aW) →L[ℝ]
      Lp E 2 ((volume.restrict (Icc ε R)).prod (volume.restrict (Icc (-Real.pi) Real.pi))) :=
  bg2.b98 (ad2 x)
    (csr x).measurable.aemeasurable
    (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hε)))
    (eL8 x hε)
theorem gs2 (x : aW) {ε : ℝ} (R : ℝ) (hε : 0 < ε)
    (u : Lp E 2 (volume : Measure aW)) :
    eqe x R hε u =ᵐ[
      (volume.restrict (Icc ε R)).prod (volume.restrict (Icc (-Real.pi) Real.pi))]
        fun p => u (ad2 x p) :=
  bg2.c9E _ _ _ _ u
private def fJf (i : Fin 2) (p : ℝ × ℝ) : ℝ :=
  if i = 0 then -p.1 * Real.sin p.2 else p.1 * Real.cos p.2
private theorem tWM (i : Fin 2) : Qj (fJf i) := by
  change Continuous (fun p : ℝ × ℝ =>
    if i = 0 then -p.1 * Real.sin p.2 else p.1 * Real.cos p.2)
  split_ifs <;> fun_prop
private theorem tWN {ε R : ℝ} (hε : 0 < ε) (i : Fin 2) :
    ∀ᵐ p ∂((volume.restrict (Icc ε R)).prod (volume.restrict (Icc (-Real.pi) Real.pi))),
      ‖fJf i p‖ ≤ R := by
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  have hr : 0 ≤ p.1 := (hε.trans_le hp.1.1).le
  by_cases hi : i = 0
  · simp only [fJf, if_pos hi, norm_mul, norm_neg,
      Real.norm_eq_abs, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one p.2) hr).trans
      (by simpa only [mul_one] using hp.1.2)
  · simp only [fJf, if_neg hi, norm_mul,
      Real.norm_eq_abs, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one p.2) hr).trans
      (by simpa only [mul_one] using hp.1.2)
private def h5k {ε : ℝ} (R : ℝ) (hε : 0 < ε) (i : Fin 2) :
    Lp ℝ 2 ((volume.restrict (Icc ε R)).prod (volume.restrict (Icc (-Real.pi) Real.pi))) →L[ℝ]
      Lp ℝ 2 ((volume.restrict (Icc ε R)).prod (volume.restrict (Icc (-Real.pi) Real.pi))) :=
  Lp.bs1 (fun p => fJf i p • ContinuousLinearMap.id ℝ ℝ)
    ((tWM i).smul continuous_const).aestronglyMeasurable R
    (by
      filter_upwards [tWN (R := R) hε i] with p hp
      simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using hp)
private theorem onO {ε : ℝ} (R : ℝ) (hε : 0 < ε) (i : Fin 2)
    (u : Lp ℝ 2 ((volume.restrict (Icc ε R)).prod
      (volume.restrict (Icc (-Real.pi) Real.pi)))) :
    h5k R hε i u =ᵐ[
      (volume.restrict (Icc ε R)).prod (volume.restrict (Icc (-Real.pi) Real.pi))]
        fun p => fJf i p * u p := by
  exact Lp.c9F _ _ _ _ u
def k3t (x : aW) {ε : ℝ} (R : ℝ) (hε : 0 < ε) :
    (Fin 2 → Lp ℝ 2 (volume : Measure aW)) →L[ℝ]
      Lp ℝ 2 ((volume.restrict (Icc ε R)).prod (volume.restrict (Icc (-Real.pi) Real.pi))) :=
  ((h5k R hε 0).comp (eqe x R hε)).comp
      (ContinuousLinearMap.proj 0) +
    ((h5k R hε 1).comp (eqe x R hε)).comp
      (ContinuousLinearMap.proj 1)
theorem k3u (x : aW) {ε : ℝ} (R : ℝ) (hε : 0 < ε)
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW)) :
    k3t x R hε d =ᵐ[
      (volume.restrict (Icc ε R)).prod (volume.restrict (Icc (-Real.pi) Real.pi))]
        fun p => -p.1 * Real.sin p.2 * d 0 (ad2 x p) +
          p.1 * Real.cos p.2 * d 1 (ad2 x p) := by
  let a := h5k R hε 0 (eqe x R hε (d 0))
  let b := h5k R hε 1 (eqe x R hε (d 1))
  change (a + b : Lp ℝ 2 _) =ᵐ[_] _
  filter_upwards [Lp.coeFn_add a b,
    onO R hε 0 (eqe x R hε (d 0)),
    onO R hε 1 (eqe x R hε (d 1)),
    gs2 x R hε (d 0), gs2 x R hε (d 1)]
    with p hp ha hb hd0 hd1
  rw [hp]
  change a p + b p = _
  rw [ha, hb, hd0, hd1]
  simp [fJf]
end PoincareMT.aqW
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PoincareMT.aqW
theorem oos {f : aW → ℝ} (hf : Integrable f)
    (x : aW) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * f (ad2 x p)) polarCoord.target := by
  have hi := (csr x).integrable_comp_of_integrable hf
  rw [b95, integrable_withDensity_iff_integrable_smul'
    (measurable_fst.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
  simp only [ENNReal.toReal_ofReal hp.1.le, smul_eq_mul, Function.comp_apply]
private theorem tYv {f : aW → ℝ} (x : aW) :
    (∫ p in polarCoord.target, p.1 * f (ad2 x p)) = ∫ z, f z := by
  have h := Proofs.lT.gmc (fun z => f (x + z))
  change (∫ p in polarCoord.target, p.1 * f (x + p.1 • Proofs.lT.lO p.2)) = _
  rw [h]
  exact (measurePreserving_add_left volume x).integral_comp
    (Homeomorph.addLeft x).measurableEmbedding f
theorem jsI (f : aW → ℝ) (x : aW) (R : ℝ) :
    (∫ z in Metric.closedBall x R, f z) =
      ∫ p in Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * f (ad2 x p) := by
  classical
  let S : Set (ℝ × ℝ) := Iic R ×ˢ univ
  have hS : Qy S := measurableSet_Iic.prod MeasurableSet.univ
  have hset : S ∩ polarCoord.target = Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    simp only [S, polarCoord_target, mem_inter_iff, mem_prod, mem_Iic, mem_univ,
      and_true, mem_Ioi, mem_Ioc, mem_Ioo]
    tauto
  rw [← integral_indicator (s := Metric.closedBall x R)
    Metric.isClosed_closedBall.measurableSet, ← tYv x]
  calc
    _ = ∫ p in polarCoord.target,
        S.indicator (fun p => p.1 * f (ad2 x p)) p := by
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      have hr : 0 < p.1 := hp.1
      have hdist : dist (ad2 x p) x = p.1 := by
        rw [dist_eq_norm]
        simp only [ad2, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr, Proofs.lT.amC, mul_one]
      have hm : ad2 x p ∈ Metric.closedBall x R ↔ p ∈ S := by
        simp only [Metric.mem_closedBall, hdist, S, mem_prod, mem_Iic, mem_univ, and_true]
      dsimp only
      by_cases h : p ∈ S
      · erw [indicator_of_mem (hm.mpr h), indicator_of_mem h]
      · erw [indicator_of_notMem (mt hm.mp h), indicator_of_notMem h, mul_zero]
    _ = _ := by rw [integral_indicator hS, Measure.restrict_restrict hS, hset]
theorem jsV {f : aW → ℝ} (hf : Integrable f)
    (x : aW) {R : ℝ} (hR : 0 ≤ R) :
    Qz (fun r => r * ∫ θ in Ioo (-Real.pi) Real.pi,
      f (ad2 x (r, θ))) volume 0 R ∧
    (∫ z in Metric.closedBall x R, f z) =
      ∫ r in (0 : ℝ)..R, r * ∫ θ in Ioo (-Real.pi) Real.pi,
        f (ad2 x (r, θ)) := by
  have hi := (oos hf x).mono_set
    (show Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target from
      fun _ hp => ⟨hp.1.1, hp.2⟩)
  have hip : Integrable (fun p : ℝ × ℝ => p.1 * f (ad2 x p))
      ((volume.restrict (Ioc (0 : ℝ) R)).prod
        (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rwa [Measure.prod_restrict]
  have hj := hip.integral_prod_left
  simp only [integral_const_mul] at hj
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr hj, ?_⟩
  rw [jsI, intervalIntegral.integral_of_le hR]
  have heq := integral_prod _ hip
  rw [Measure.prod_restrict] at heq
  simpa only [← Measure.volume_eq_prod, integral_const_mul] using heq
private theorem oot {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Qu f a b) (heq : EqOn f g (uIcc a b)) :
    Qu g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  have hsum : (∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)) =
      ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [heq (hE.1 i hi).1, heq (hE.1 i hi).2]
  rw [← hsum]
  exact hbound E hE hlen
theorem tYw {f : aW → ℝ} (hf : Integrable f)
    (x : aW) {R : ℝ} (hR : 0 ≤ R) :
    Qu (fun s => ∫ z in Metric.closedBall x s, f z) 0 R := by
  apply oot
    ((jsV hf x hR).1.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp [hR]))
  intro s hs
  have hs' : 0 ≤ s := (uIcc_of_le hR ▸ hs).1
  exact (jsV hf x hs').2.symm
theorem tYx {f : aW → ℝ} (hf : Integrable f)
    (x : aW) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) R),
      Qk (fun s => ∫ z in Metric.closedBall x s, f z)
        (r * ∫ θ in Ioo (-Real.pi) Real.pi, f (ad2 x (r, θ))) r := by
  have hj := (jsV hf x hR.le).1
  filter_upwards [ae_restrict_of_ae hj.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with r hr hrmem
  have hd := hr (by simpa only [uIcc_of_le hR.le] using
    (show            r ∈ Icc (0 : ℝ) R from ⟨hrmem.1.le, hrmem.2.le⟩))
    (0 : ℝ) (by simp [hR.le])
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hrmem.1] with s hs
  exact (jsV hf x hs.le).2
theorem ook {f : aW → ℝ} {x : aW} {R : ℝ}
    (hR : 0 < R) (hf : IntegrableOn f (Metric.closedBall x R)) :
    Qu (fun s => ∫ z in Metric.closedBall x s, f z) 0 R ∧
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) R),
      IntegrableOn (fun θ => f (ad2 x (r, θ))) (Ioo (-Real.pi) Real.pi) ∧
      Qk (fun s => ∫ z in Metric.closedBall x s, f z)
        (r * ∫ θ in Ioo (-Real.pi) Real.pi, f (ad2 x (r, θ))) r := by
  classical
  let g := (Metric.closedBall x R).indicator f
  have hg : Integrable g :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr hf
  have aj9 (s : ℝ) (hs : s ≤ R) :
      (∫ z in Metric.closedBall x s, g z) = ∫ z in Metric.closedBall x s, f z := by
    apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
    intro z hz
    exact indicator_of_mem (Metric.closedBall_subset_closedBall hs hz) f
  have agL (r : ℝ) (hr : 0 ≤ r) (hrR : r ≤ R) (θ : ℝ) :
      g (ad2 x (r, θ)) = f (ad2 x (r, θ)) := by
    apply indicator_of_mem
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa only [ad2, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hr, Proofs.lT.amC, mul_one] using hrR
  have hip : Integrable (fun p : ℝ × ℝ => p.1 * g (ad2 x p))
      ((volume.restrict (Ioo (0 : ℝ) R)).prod
        (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (oos hg x).mono_set (fun _ hp => ⟨hp.1.1, hp.2⟩)
  refine ⟨?_, ?_⟩
  · apply oot (tYw hg x hR.le)
    intro s hs
    exact aj9 s (uIcc_of_le hR.le ▸ hs).2
  filter_upwards [tYx hg x hR, hip.prod_right_ae,
    ae_restrict_mem measurableSet_Ioo] with r hd hi hr
  have heq : (fun θ => g (ad2 x (r, θ))) =
      fun θ => f (ad2 x (r, θ)) := funext (agL r hr.1.le hr.2.le)
  have hci : IntegrableOn (fun θ => g (ad2 x (r, θ)))
      (Ioo (-Real.pi) Real.pi) := by
    have hc := hi.const_mul r⁻¹
    simpa only [IntegrableOn, ← mul_assoc, inv_mul_cancel₀ hr.1.ne', one_mul] using hc
  refine ⟨heq ▸ hci, ?_⟩
  rw [heq] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hr.2] with s hs
  exact (aj9 s hs.le).symm
end PoincareMT.aqW
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Metric
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
theorem onZ {g : RiemannianMetric 3 M}
    {γ : yW (M := M)} (D : aok g γ)
    (φ ψ : aW → aW)
    (hφ : ∀ z ∈ n7, Qq ℝ 1 φ z)
    (hψ : ∀ z ∈ n7, Qq ℝ 1 ψ z)
    (clq : MapsTo φ n7 n7)
    (cQi : MapsTo ψ n7 n7)
    (cHq : ∀ z, ‖z‖ = 1 → ‖φ z‖ = 1)
    (c9J : ∀ z, ‖z‖ = 1 → ‖ψ z‖ = 1)
    (hleft : ∀ z ∈ n7, ψ (φ z) = z)
    (hright : ∀ z ∈ n7, φ (ψ z) = z) :
    ∃ D' : aok g γ, D'.map = D.map ∘ φ ∧ D'.area = D.area ∧
      ∀ z : q9, D'.reparameterization.map z =
        D.reparameterization.map ⟨φ z, cHq z z.property⟩ := by
  have hs : Qy n7 := isClosed_closedBall.measurableSet
  have hinj : InjOn φ n7 := by
    intro x hx y hy hxy
    calc
      x = ψ (φ x) := (hleft x hx).symm
      _ = ψ (φ y) := congrArg ψ hxy
      _ = y := hleft y hy
  have himage : φ '' n7 = n7 := by
    apply Subset.antisymm clq.image_subset
    intro z hz
    exact ⟨ψ z, cQi hz, hright z hz⟩
  have gs4 : ∀ᵐ z ∂volume, z ∈ n7 →
      Qi (𝓡 2) (𝓡 3) D.map (φ z) := by
    let N := {y | y ∈ n7 ∧ ¬Qi (𝓡 2) (𝓡 3) D.map y}
    have hN : volume N = 0 := by
      simpa only [Classical.not_imp, N] using ae_iff.mp D.beY
    have aag : volume (ψ '' N) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun y hy => (hψ y hy.1).differentiableAt one_ne_zero |>.differentiableWithinAt) hN
    apply ae_iff.mpr
    apply measure_mono_null _ aag
    intro z hz
    have hz' : z ∈ n7 ∧ ¬Qi (𝓡 2) (𝓡 3) D.map (φ z) := by
      exact Classical.not_imp.mp hz
    exact ⟨φ z, ⟨clq hz'.1, hz'.2⟩, hleft z hz'.1⟩
  have hdensity : bxx g (D.map ∘ φ) =ᵐ[volume.restrict n7]
      fun z => |(fderiv ℝ φ z).det| • bxx g D.map (φ z) := by
    filter_upwards [(ae_restrict_iff' hs).mpr gs4, ae_restrict_mem hs] with z hDz hz
    exact tYq g D.map φ z hDz
      ((hφ z hz).differentiableAt one_ne_zero)
  have hderiv : ∀ z ∈ n7,
      HasFDerivWithinAt φ (fderiv ℝ φ z) n7 z :=
    fun z hz => ((hφ z hz).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have aqO : IntegrableOn
      (fun z => |(fderiv ℝ φ z).det| • bxx g D.map (φ z))
      n7 volume := by
    apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hderiv hinj _).mp
    rw [himage]
    exact D.a2y
  have aeW : dxr g (D.map ∘ φ) = D.area := by
    calc
      _ = ∫ z in n7,
          |(fderiv ℝ φ z).det| • bxx g D.map (φ z) :=
        integral_congr_ae hdensity
      _ = ∫ z in φ '' n7, bxx g D.map z :=
        (integral_image_eq_integral_abs_det_fderiv_smul volume hs hderiv hinj _).symm
      _ = D.area := by rw [himage]; rfl
  have ooG : Qp ℝ 1 φ n7 := fun z hz => (hφ z hz).contDiffWithinAt
  obtain ⟨K, hK⟩ := ooG.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 1)
    (isCompact_closedBall 0 1)
  have jsZ (z : q9) : z.1 ∈ n7 :=
    mem_closedBall_zero_iff.mpr z.property.le
  let R : b4v := {
    map := fun z => ⟨φ z, cHq z z.property⟩
    inverse := fun z => ⟨ψ z, c9J z z.property⟩
    tA := fun z => Subtype.ext (hleft z (jsZ z))
    z7 := fun z => Subtype.ext (hright z (jsZ z))
    continuous_map := by
      apply Continuous.subtype_mk
      apply continuous_iff_continuousAt.mpr
      intro z
      exact ((hφ z (jsZ z)).continuousAt.comp continuousAt_subtype_val)
    bp3 := by
      apply Continuous.subtype_mk
      apply continuous_iff_continuousAt.mpr
      intro z
      exact ((hψ z (jsZ z)).continuousAt.comp continuousAt_subtype_val) }
  let D' : aok g γ := {
    map := D.map ∘ φ
    b4t := D.b4t.comp ooG.continuousOn clq
    beY := by
      filter_upwards [gs4] with z hz ooH
      exact (hz ooH).comp z ((hφ z ooH).differentiableAt one_ne_zero).mdifferentiableAt
    reparameterization := {
      map := D.reparameterization.map ∘ R.map
      inverse := R.inverse ∘ D.reparameterization.inverse
      tA := by
        intro z
        exact (congrArg R.inverse (D.reparameterization.tA (R.map z))).trans
          (R.tA z)
      z7 := by
        intro z
        exact (congrArg D.reparameterization.map
          (R.z7 (D.reparameterization.inverse z))).trans
          (D.reparameterization.z7 z)
      continuous_map := D.reparameterization.continuous_map.comp R.continuous_map
      bp3 := R.bp3.comp D.reparameterization.bp3 }
    aBy := fun z => D.aBy (R.map z)
    axD := D.axD * K
    aLK := mul_nonneg D.aLK K.coe_nonneg
    bZR := by
      intro x y
      refine (D.bZR ⟨φ x, clq x.property⟩ ⟨φ y, clq y.property⟩).trans ?_
      have hdist : ENNReal.ofReal ‖φ x - φ y‖ ≤
          (K : ℝ≥0∞) * ENNReal.ofReal ‖(x : aW) - y‖ := by
        simpa only [edist_dist, dist_eq_norm] using hK x.property y.property
      rw [ENNReal.ofReal_mul D.aLK, ENNReal.ofReal_coe_nnreal, mul_assoc]
      exact mul_le_mul_right hdist _
    a2y := aqO.congr hdensity.symm
    bKV := by rw [aeW]; exact D.bKV }
  exact ⟨D', rfl, aeW, fun _ => rfl⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace SchwartzMap ContDiff LineDeriv
namespace PoincareMT.aLT
open bFo b99
private def fJw {N : ℕ} (u : Fin N → Lp ℝ 2 (volume : Measure aW)) :
    Lp (Qa ℝ (Fin N)) 2 (volume : Measure aW) :=
  ∑ j, (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.basisFun (Fin N) ℝ j)).compLp
    (u j)
private theorem k4j {N : ℕ}
    (u : Fin N → Lp ℝ 2 (volume : Measure aW)) :
    fJw u =ᵐ[volume] fun z => WithLp.toLp 2 (fun j => u j z) := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j =>
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.basisFun (Fin N) ℝ j)).compLp
      (u j)), ae_all_iff.mpr (fun j =>
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.basisFun (Fin N) ℝ j)).coeFn_compLp
      (u j))] with z hz hj
  rw [fJw, hz]
  simp only [Finset.sum_apply, hj, ContinuousLinearMap.toSpanSingleton_apply]
  exact (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr (WithLp.toLp 2 (fun j => u j z))
private theorem oo9 {N : ℕ}
    {u : ℕ → Fin N → Lp ℝ 2 (volume : Measure aW)}
    {u0 : Fin N → Lp ℝ 2 (volume : Measure aW)}
    (hu : ∀ j, Tendsto (fun n => u n j) atTop (𝓝 (u0 j))) :
    Tendsto (fun n => fJw (u n)) atTop (𝓝 (fJw u0)) := by
  apply tendsto_finsetSum Finset.univ
  intro j _
  exact ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.basisFun (Fin N) ℝ j)).compLpL
    2 (volume : Measure aW)).continuous.tendsto (u0 j) |>.comp (hu j)
private theorem opa {N : ℕ}
    (u : Lp (Qa ℝ (Fin N)) 2 (volume : Measure aW)) :
    fJw (fun j =>
      (EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).compLp u) = u := by
  apply Lp.ext
  filter_upwards [k4j (fun j =>
    (EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).compLp u),
    ae_all_iff.mpr (fun j =>
      (EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).coeFn_compLp u)] with z hz hj
  rw [hz]
  ext j
  exact hj j
private theorem t0H {N : ℕ}
    (u d : Lp (Qa ℝ (Fin N)) 2 (volume : Measure aW)) (v : aW)
    (aaj : ∀ j (φ : 𝓢(aW, ℝ)),
      ⟪(EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).compLp d,
        φ.toLp 2 volume⟫_ℝ = -(∫ z, u z j * fderiv ℝ φ z v)) :
    ∃ (f : ℕ → aW → Qa ℝ (Fin N))
      (U D : ℕ → Lp (Qa ℝ (Fin N)) 2 (volume : Measure aW)),
      (∀ n, Qe ℝ ∞ (f n)) ∧
      (∀ n, U n =ᵐ[volume] f n) ∧
      (∀ n, D n =ᵐ[volume] fun z => fderiv ℝ (f n) z v) ∧
      Tendsto U atTop (𝓝 u) ∧ Tendsto D atTop (𝓝 d) := by
  let uc (j : Fin N) := (EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).compLp u
  let dc (j : Fin N) := (EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).compLp d
  let eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have oQ (n : ℕ) : 0 < eps n := by dsimp only [eps]; positivity
  have bfj : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let B := EuclideanSpace.basisFun (Fin N) ℝ
  let f (n : ℕ) (z : aW) := ∑ j, aW5 (oQ n) (uc j) z • B j
  let U (n : ℕ) := fJw (fun j => bCt (oQ n) (uc j))
  let D (n : ℕ) := fJw (fun j => bCt (oQ n) (dc j))
  have huc (j : Fin N) : uc j =ᵐ[volume] fun z => u z j :=
    (EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).coeFn_compLp u
  have hw (j : Fin N) (φ : 𝓢(aW, ℝ)) :
      ⟪dc j, φ.toLp 2 volume⟫_ℝ = -(∫ z, uc j z * fderiv ℝ φ z v) := by
    rw [aaj j φ]
    congr 1
    exact integral_congr_ae (by
      filter_upwards [huc j] with z hz
      rw [hz])
  have hf (n : ℕ) : Qe ℝ ∞ (f n) :=
    ContDiff.sum (fun j _ => (eqm (oQ n) (uc j)).smul contDiff_const)
  have hD (n : ℕ) (z : aW) : fderiv ℝ (f n) z v =
      ∑ j, aW5 (oQ n) (dc j) z • B j := by
    dsimp only [f]
    rw [fderiv_fun_sum (u := Finset.univ)
      (A := fun j z => aW5 (oQ n) (uc j) z • B j) (fun j _ =>
      ((eqm (oQ n) (uc j)).differentiable (by simp) z).smul
        (differentiableAt_const (B j)))]
    simp only [_root_.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_smul_const
      ((eqm (oQ n) (uc j)).differentiable (by simp) z)]
    simp only [ContinuousLinearMap.smulRight_apply]
    rw [fJn (oQ n) (uc j) (dc j) v (hw j) z]
  refine ⟨f, U, D, hf, ?_, ?_, ?_, ?_⟩
  · intro n
    filter_upwards [k4j (fun j => bCt (oQ n) (uc j)),
      ae_all_iff.mpr (fun j => c9H (oQ n) (uc j))] with z hz hj
    rw [hz]
    change WithLp.toLp 2 (fun j => bCt (oQ n) (uc j) z) = _
    simp only [hj]
    exact (B.sum_repr (WithLp.toLp 2 (fun j => aW5 (oQ n) (uc j) z))).symm
  · intro n
    filter_upwards [k4j (fun j => bCt (oQ n) (dc j)),
      ae_all_iff.mpr (fun j => c9H (oQ n) (dc j))] with z hz hj
    rw [hz, hD]
    simp only [hj]
    exact (B.sum_repr (WithLp.toLp 2 (fun j => aW5 (oQ n) (dc j) z))).symm
  · have h := oo9 (fun j => dzU eps oQ bfj (uc j))
    simpa only [uc, opa] using h
  · have h := oo9 (fun j => dzU eps oQ bfj (dc j))
    simpa only [dc, opa] using h
private theorem t0I {N : ℕ}
    {A : ℕ → aW → Qa ℝ (Fin N) →L[ℝ] ℝ}
    {A0 : aW → Qa ℝ (Fin N) →L[ℝ] ℝ}
    (hA : ∀ n, AEStronglyMeasurable (A n) volume)
    (hA0 : AEStronglyMeasurable A0 volume) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n, ∀ᵐ z ∂volume, ‖A n z‖ ≤ C)
    (hb0 : ∀ᵐ z ∂volume, ‖A0 z‖ ≤ C)
    (hlim : ∀ᵐ z ∂volume, Tendsto (fun n => A n z) atTop (𝓝 (A0 z)))
    {d : ℕ → Lp (Qa ℝ (Fin N)) 2 (volume : Measure aW)}
    {d0 : Lp (Qa ℝ (Fin N)) 2 (volume : Measure aW)}
    (hd : Tendsto d atTop (𝓝 d0)) :
    Tendsto (fun n => Lp.bs1 (A n) (hA n) C (hb n) (d n)) atTop
      (𝓝 (Lp.bs1 A0 hA0 C hb0 d0)) := by
  let T (n : ℕ) := Lp.bs1 (A n) (hA n) C (hb n)
  have cQ : Tendsto (fun n => T n (d n - d0)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => C * ‖d n - d0‖)
    · exact Eventually.of_forall fun n => Lp.norm_le_mul_norm_of_ae_le_mul (by
        filter_upwards [Lp.c9F (A n) (hA n) C (hb n) (d n - d0), hb n]
          with z hz hbz
        rw [hz]
        exact ((A n z).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hbz (norm_nonneg _)))
    · simpa only [sub_self, norm_zero, mul_zero] using
        (hd.sub (tendsto_const_nhds (x := d0))).norm.const_mul C
  have nT := Lp.ooT hA hA0 hC hb hb0 hlim d0
  simpa only [T, map_sub, sub_add_cancel, zero_add] using cQ.add nT
set_option maxHeartbeats 1600000 in
theorem t0J {N : ℕ}
    (u d : Lp (Qa ℝ (Fin N)) 2 (volume : Measure aW)) (v : aW)
    (aaj : ∀ j (φ : 𝓢(aW, ℝ)),
      ⟪(EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).compLp d,
        φ.toLp 2 volume⟫_ℝ = -(∫ z, u z j * fderiv ℝ φ z v))
    (h : Qa ℝ (Fin N) → ℝ) (hh : Qe ℝ 1 h) (hzero : h 0 = 0)
    (C : NNReal) (hbound : ∀ x, ‖fderiv ℝ h x‖ ≤ (C : ℝ)) :
    ∃ U D : Lp ℝ 2 (volume : Measure aW),
      (U =ᵐ[volume] fun z => h (u z)) ∧
      (D =ᵐ[volume] fun z => fderiv ℝ h (u z) (d z)) ∧
      ∀ φ : 𝓢(aW, ℝ),
        ⟪D, φ.toLp 2 volume⟫_ℝ = -(∫ z, U z * fderiv ℝ φ z v) := by
  have zO : LipschitzWith C h := lipschitzWith_of_nnnorm_fderiv_le
    (hh.differentiable one_ne_zero) (fun x => hbound x)
  have hDh : Qj (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  let U0 := zO.compLp hzero u
  let A0 (z : aW) := fderiv ℝ h (u z)
  have hA0 : AEStronglyMeasurable A0 volume :=
    hDh.comp_aestronglyMeasurable (Lp.memLp u).1
  have hb0 : ∀ᵐ z ∂volume, ‖A0 z‖ ≤ C := ae_of_all _ fun z => hbound _
  let D0 := Lp.bs1 A0 hA0 C hb0 d
  have hU0 : U0 =ᵐ[volume] fun z => h (u z) := zO.coeFn_compLp hzero u
  have hD0 : D0 =ᵐ[volume] fun z => fderiv ℝ h (u z) (d z) :=
    Lp.c9F A0 hA0 C hb0 d
  refine ⟨U0, D0, hU0, hD0, ?_⟩
  obtain ⟨f, U, D, hf, hU, hD, js4, ck4⟩ := t0H u d v aaj
  obtain ⟨sigma, oO, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp js4).exists_seq_tendsto_ae
  have hpoint : ∀ᵐ z ∂volume, Tendsto (fun n => f (sigma n) z) atTop (𝓝 (u z)) := by
    filter_upwards [hae, ae_all_iff.mpr hU] with z hz hUz
    simpa only [hUz] using hz
  let A (n : ℕ) (z : aW) := fderiv ℝ h (f (sigma n) z)
  have hA (n : ℕ) : AEStronglyMeasurable (A n) volume :=
    (hDh.comp (hf (sigma n)).continuous).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ z ∂volume, ‖A n z‖ ≤ C := ae_of_all _ fun z => hbound _
  let V (n : ℕ) := zO.compLp hzero (U (sigma n))
  let W (n : ℕ) := Lp.bs1 (A n) (hA n) C (hb n) (D (sigma n))
  have hV (n : ℕ) : V n =ᵐ[volume] fun z => h (f (sigma n) z) := by
    filter_upwards [zO.coeFn_compLp hzero (U (sigma n)), hU (sigma n)] with z hz hfz
    rw [hz, Function.comp_apply, hfz]
  have hW (n : ℕ) : W n =ᵐ[volume] fun z =>
      fderiv ℝ (fun z => h (f (sigma n) z)) z v := by
    filter_upwards [Lp.c9F (A n) (hA n) C (hb n) (D (sigma n)),
      hD (sigma n)] with z hz hfz
    rw [hz, hfz]
    rw [fderiv_fun_comp z (hh.differentiable one_ne_zero _)
      ((hf (sigma n)).differentiable (by simp) z)]
    rfl
  have bE9 : Tendsto V atTop (𝓝 U0) :=
    (zO.continuous_compLp hzero).tendsto u |>.comp (js4.comp oO.tendsto_atTop)
  have hcoef : ∀ᵐ z ∂volume, Tendsto (fun n => A n z) atTop (𝓝 (A0 z)) := by
    filter_upwards [hpoint] with z hz
    exact (hDh.tendsto (u z)).comp hz
  have eLn : Tendsto W atTop (𝓝 D0) := t0I hA hA0
    C.coe_nonneg hb hb0 hcoef (ck4.comp oO.tendsto_atTop)
  intro φ
  have hpair (n : ℕ) : ⟪W n, φ.toLp 2 volume⟫_ℝ =
      -⟪V n, (∂_{v} φ).toLp 2 volume⟫_ℝ := by
    let g (z : aW) := h (f (sigma n) z)
    have hg : ContDiff ℝ 1 g := hh.comp ((hf (sigma n)).of_le (by simp))
    have hgL : MemLp g 2 volume := (Lp.memLp (V n)).ae_eq (hV n)
    have hdL : MemLp (fun z => fderiv ℝ g z v) 2 volume :=
      (Lp.memLp (W n)).ae_eq (hW n)
    have dzR : MemLp (fun z => fderiv ℝ φ z v) 2 volume := (∂_{v} φ).memLp 2 volume
    have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := g) (g := φ) (v := v)
      (hdL.integrable_mul (φ.memLp 2 volume))
      (hgL.integrable_mul dzR) (hgL.integrable_mul (φ.memLp 2 volume))
      (fun z _ => hg.differentiable one_ne_zero z) (fun z _ => φ.differentiableAt)
    rw [bLz, bLz]
    have hleft : (∫ z, W n z * φ z) = ∫ z, fderiv ℝ g z v * φ z := by
      apply integral_congr_ae
      filter_upwards [hW n] with z hz
      rw [hz]
    have hright : (∫ z, V n z * (∂_{v} φ) z) = ∫ z, g z * fderiv ℝ φ z v := by
      apply integral_congr_ae
      filter_upwards [hV n] with z hz
      rw [hz, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [hleft, hright]
    linarith only [hi]
  have hout : ⟪D0, φ.toLp 2 volume⟫_ℝ = -⟪U0, (∂_{v} φ).toLp 2 volume⟫_ℝ :=
    tendsto_nhds_unique (eLn.inner (𝕜 := ℝ) tendsto_const_nhds)
      (by simpa only [hpair] using (bE9.inner (𝕜 := ℝ) (tendsto_const_nhds
        (x := (∂_{v} φ).toLp 2 volume))).neg)
  simpa only [bLz, SchwartzMap.lineDerivOp_apply_eq_fderiv] using hout
end PoincareMT.aLT
end
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
open MeasureTheory
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {t₀ t₁ : ℝ} (F : bY 3 M (Set.Icc t₀ t₁))
theorem tWr
    (compact : Qm (Set.univ : Set M)) :
    Qh (fun t => ∫ s in t₀..t, aSJ F s / 2)
      (Set.Icc t₀ t₁) := by
  have horder : t₀ ≤ t₁ := by
    obtain ⟨t, ht⟩ := F.nontrivial.nonempty
    exact ht.1.trans ht.2
  have hint := tWs F compact
    (show t₀ ∈ Set.Icc t₀ t₁ from ⟨le_rfl, horder⟩)
    (show t₁ ∈ Set.Icc t₀ t₁ from ⟨horder, le_rfl⟩)
  simpa only [Set.uIcc_of_le horder] using
    intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem tWl (g : RiemannianMetric n M)
    {f : aW → M} (hf : Qv (𝓡 2) (𝓡 n) 1 f)
    {domain : Set aW} (hconvex : Convex ℝ domain) {K : ℝ}
    (hD : ∀ z ∈ domain, ∀ v : aW,
      g.cV (f z) (mfderiv (𝓡 2) (𝓡 n) f z v) ≤ K * ‖v‖)
    {x y : aW} (hx : x ∈ domain) (hy : y ∈ domain) :
    g.edist (f x) (f y) ≤ ENNReal.ofReal K * ENNReal.ofReal ‖x - y‖ := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let delta : ℝ → aW := AffineMap.lineMap x y
  have hd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 delta := (AffineMap.contDiff_lineMap x y).contMDiff
  have abf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 (f ∘ delta) := hf.comp hd
  have tWm (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) delta t 1 = y - x := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using!
      (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t)).deriv
  have oM : ∀ t ∈ Icc (0 : ℝ) 1, M04.aPt g (f ∘ delta) t ≤ K * ‖y - x‖ := by
    intro t ht
    have aev : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (f ∘ delta) t 1 =
        mfderiv (𝓡 2) (𝓡 n) f (delta t) (y - x) := by
      rw [mfderiv_comp_apply t (hf.mdifferentiableAt one_ne_zero)
        (hd.mdifferentiableAt one_ne_zero), tWm]
    dsimp only [M04.aPt]
    rw [aev]
    exact hD (delta t) (hconvex.lineMap_mem hx hy ht) (y - x)
  have hdist : g.edist (f x) (f y) ≤ g.pathELength (f ∘ delta) 0 1 :=
    Manifold.riemannianEDist_le_pathELength abf.contMDiffOn
      (by simp [delta]) (by simp [delta]) zero_le_one
  rw [M04.cey g abf zero_le_one] at hdist
  have hint : (∫ t in (0 : ℝ)..1, M04.aPt g (f ∘ delta) t) ≤ K * ‖y - x‖ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((M04.bR2 g abf).intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) oM
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h
  calc
    g.edist (f x) (f y) ≤ ENNReal.ofReal (K * ‖y - x‖) :=
      hdist.trans (ENNReal.ofReal_le_ofReal hint)
    _ = ENNReal.ofReal K * ENNReal.ofReal ‖x - y‖ := by
      rw [ENNReal.ofReal_mul' (norm_nonneg _), norm_sub_rev]
theorem tWg (g : RiemannianMetric n M)
    {f : aW → M} (hf : Qv (𝓡 2) (𝓡 n) 1 f)
    {domain : Set aW} (hcompact : Qm domain) (hconvex : Convex ℝ domain) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : domain,
      g.edist (f x) (f y) ≤ ENNReal.ofReal K * ENNReal.ofReal ‖(x : aW) - y‖ := by
  obtain ⟨K, hK, hD⟩ := tV4 g hf hcompact
  exact ⟨K, hK, fun x y => tWl g hf hconvex hD x.2 y.2⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem tV0 {a b : ℝ} (F : bY n M (Icc a b))
    {K0 K1 K2 : ℝ} (bounds : awg F K0 K1 K2)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (x : M) (v : Qf (𝓡 n) x) :
    (F.metric t).cV x v ≤
      Real.exp (K2 * |t - s|) * (F.metric s).cV x v := by
  unfold RiemannianMetric.cV
  calc
    _ ≤ Real.sqrt (Real.exp ((2 * K2) * |t - s|) * (F.metric s).inner x v v) :=
      Real.sqrt_le_sqrt (k3f F bounds hs ht x v)
    _ = _ := by
      have hexp : Real.exp ((2 * K2) * |t - s|) = Real.exp (K2 * |t - s|) ^ 2 := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      rw [Real.sqrt_mul (Real.exp_nonneg _), hexp, Real.sqrt_sq (Real.exp_nonneg _)]
theorem tV1 {a b : ℝ} (F : bY n M (Icc a b))
    {K0 K1 K2 : ℝ} (bounds : awg F K0 K1 K2)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x y : M) :
    (F.metric t).edist x y ≤
      ENNReal.ofReal (Real.exp (K2 * |t - s|)) * (F.metric s).edist x y :=
  tV2 (F.metric s) (F.metric t) (Real.exp_pos _)
    (tV0 F bounds hs ht) x y
end PoincareMT
end
section
open Set Filter
open scoped Topology ContDiff
universe u v
namespace PoincareMT.u9
variable {E : Type u} {F : Type v} [Ql E] [Qs ℝ E]
  [FiniteDimensional ℝ E] [Ql F] [Qs ℝ F]
theorem oiS {C : Set ℝ} [CompactSpace C]
    (hC : UniqueDiffOn ℝ C) {U : Set E} (hU : IsOpen U)
    (f : ℝ × E → F) (hf : Qp ℝ ∞ f (C ×ˢ U)) :
    ∃ dQ : C(C, E) → C(C, F),
      Qp ℝ ∞ dQ {w | range w ⊆ U} ∧
      ∀ w : C(C, E), range w ⊆ U → ∀ t : C, dQ w t = f (t.val, w t) := by
  classical
  have hmap (w : C(C, E)) (hw : range w ⊆ U) :
      Qj (fun t : C => f (t.val, w t)) :=
    hf.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk w.continuous)
      (fun t => ⟨t.property, hw ⟨t, rfl⟩⟩)
  let dQ : C(C, E) → C(C, F) := fun w =>
    if hw : range w ⊆ U then ⟨fun t => f (t.val, w t), hmap w hw⟩ else 0
  have aaV (w : C(C, E)) (hw : range w ⊆ U) (t : C) :
      dQ w t = f (t.val, w t) := by
    simp only [dQ, dif_pos hw, ContinuousMap.coe_mk]
  refine ⟨dQ, ?_, aaV⟩
  intro w hw
  obtain ⟨g, hg, O, hO, hwO, hOU, heq⟩ :=
    tLb (isCompact_range w.continuous) hU hw f hf
  let e : ULift.{v} E ≃L[ℝ] E := ContinuousLinearEquiv.ulift
  let d : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  let g' : ℝ × ULift.{v} E → ULift.{u} F := fun z => d.symm (g (z.1, e z.2))
  have hpair : Qe ℝ ∞ (fun z : ℝ × ULift.{v} E => (z.1, e z.2)) :=
    contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)
  have hg' : Qp ℝ ∞ g' (C ×ˢ univ) :=
    d.symm.contDiff.comp_contDiffOn
      (hg.comp hpair.contDiffOn (fun z hz => ⟨hz.1, mem_univ _⟩))
  let up : C(C, E) →L[ℝ] C(C, ULift.{v} E) :=
    e.symm.toContinuousLinearMap.compLeftContinuous ℝ C
  let down : C(C, ULift.{u} F) →L[ℝ] C(C, F) :=
    d.toContinuousLinearMap.compLeftContinuous ℝ C
  let Psi : C(C, E) → C(C, F) := fun z =>
    down (k6.b9R g' hg'.continuousOn (up z))
  have aMq : Qe ℝ ∞ Psi :=
    down.contDiff.comp ((k6.jqK hC g' hg').comp up.contDiff)
  have tLc (z : C(C, E)) (t : C) : Psi z t = g (t.val, z t) := by
    change d (d.symm (g (t.val, e (e.symm (z t))))) = g (t.val, z t)
    rw [e.apply_symm_apply, d.apply_symm_apply]
  have hagree : dQ =ᶠ[𝓝 w] Psi := by
    filter_upwards [ContinuousMap.eventually_range_subset hO hwO] with z hz
    apply ContinuousMap.ext
    intro t
    rw [aaV z (hz.trans hOU) t, tLc z t]
    exact (heq ⟨t.property, hz ⟨t, rfl⟩⟩).symm
  exact (aMq.contDiffAt.congr_of_eventuallyEq hagree).contDiffWithinAt
end PoincareMT.u9
end
section
universe u v w
namespace PoincareMT.u9
theorem hV6
    (K : Type w) [Qb K] [CompactSpace K]
    {E : Type u} [Ql E] [Qs ℝ E]
    {F : Type v} [Ql F] [Qs ℝ F]
    {k : ℕ∞} (f : C(E, F)) (hf : Qe ℝ k (f : E → F)) :
    Qe ℝ k (fun g : C(K, E) => f.comp g) := by
  let e : ULift.{v} E ≃L[ℝ] E := ContinuousLinearEquiv.ulift
  let d : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  let f' : C(ULift.{v} E, ULift.{u} F) :=
    ⟨fun x => d.symm (f (e x)), d.symm.continuous.comp (f.continuous.comp e.continuous)⟩
  have hf' : Qe ℝ k (f' : ULift.{v} E → ULift.{u} F) :=
    d.symm.contDiff.comp (hf.comp e.contDiff)
  let up : C(K, E) →L[ℝ] C(K, ULift.{v} E) :=
    e.symm.toContinuousLinearMap.compLeftContinuous ℝ K
  let down : C(K, ULift.{u} F) →L[ℝ] C(K, F) :=
    d.toContinuousLinearMap.compLeftContinuous ℝ K
  have h := down.contDiff.comp
    ((dO1.h1E K f' hf').comp up.contDiff)
  convert h using 1
  funext g
  apply ContinuousMap.ext
  intro x
  change f (g x) = d (d.symm (f (e (e.symm (g x)))))
  rw [e.apply_symm_apply, d.apply_symm_apply]
end PoincareMT.u9
end
section
open Set
open scoped Topology
universe u v
theorem gra
    {K : Type v} [Qb K] [CompactSpace K]
    {E : Type u} [Ql E] [Qs ℝ E]
    {U : Set ℝ} (hU : IsOpen U) (f g : ℝ → C(K, E))
    {x : ℝ} (hx : x ∈ U) (hg : Jb g x)
    (hf : ∀ y ∈ U, ∀ k : K, Qk (fun r => f r k) (g y k) y) :
    Qk f (g x) x := by
  let e : ULift.{u} ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
  let B : E →L[ℝ] (ULift.{u} ℝ →L[ℝ] E) :=
    ((ContinuousLinearMap.compL ℝ (ULift.{u} ℝ) ℝ E).flip
      e.toContinuousLinearMap).comp
        (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).toContinuousLinearMap
  let A : ULift.{u} ℝ → C(K, ULift.{u} ℝ →L[ℝ] E) :=
    fun p => B.compLeftContinuous ℝ K (g (e p))
  have hA : Jb A (e.symm x) := by
    have hge : Jb g (e (e.symm x)) := by
      simpa only [e.apply_symm_apply] using hg
    exact (B.compLeftContinuous ℝ K).continuous.continuousAt.comp
      (hge.comp e.continuous.continuousAt)
  have hpoint (p : ULift.{u} ℝ) (hp : p ∈ e ⁻¹' U) (k : K) :
      HasFDerivAt (fun r => f (e r) k) (A p k) p := by
    exact (hf (e p) hp k).hasFDerivAt.comp p e.toContinuousLinearMap.hasFDerivAt
  have h := PoincareMT.h1G.oi2
    (hU.preimage e.continuous) (fun p => f (e p)) A
    (show e.symm x ∈ e ⁻¹' U by simpa only [mem_preimage, e.apply_symm_apply] using hx)
    hA hpoint
  have hcomp := (h.comp x e.symm.toContinuousLinearMap.hasFDerivAt).hasDerivAt
  simp only [Function.comp_def] at hcomp
  have hmap : (fun p : ℝ => f (e (e.symm p))) = f := by
    funext p
    rw [e.apply_symm_apply]
  rw [hmap] at hcomp
  have hval : (((PoincareMT.dO1.c9g K
      (A (e.symm x))).comp (ContinuousLinearMap.const ℝ K)).comp
        e.symm.toContinuousLinearMap) 1 = g x := by
    apply ContinuousMap.ext
    intro k
    change e (e.symm 1) • g (e (e.symm x)) k = g x k
    rw [e.apply_symm_apply, e.apply_symm_apply, one_smul]
  rw [hval] at hcomp
  exact hcomp
end
section
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Bundle
theorem tLT
    {k : ℕ∞} (hk : k ≠ 0) (Y : ℝ → ℝ → ℝ)
    (hY : Qe ℝ k (Function.uncurry Y))
    {K : Set (ℝ × ℝ)} (hK : Qm K) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ K ⊆ U ∧
      ∃ ε > 0, ∃ f : (ℝ × ℝ) × ℝ → ℝ,
        (∀ p ∈ U, f (p, 0) = p.2) ∧
        (∀ p ∈ U, ∀ u ∈ Ioo (-ε) ε,
          Qk (fun r => f (p, r)) (Y (p.1 + u) (f (p, u))) u) ∧
        Qp ℝ k f (U ×ˢ Ioo (-ε) ε) := by
  let V : (p : ℝ × ℝ) → Qf 𝓘(ℝ, ℝ × ℝ) p :=
    fun p => (1, Y p.1 p.2)
  have hV : Qv 𝓘(ℝ, ℝ × ℝ)
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) k
      (fun p => (⟨p, V p⟩ : Qn 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    exact contDiff_const.prodMk hY
  obtain ⟨U, hU, hKU, ε, hε, α, hzero, aak, hsmooth⟩ :=
    PoincareMT.gr4.k0l
      hk V hV hK
  have hd (p : ℝ × ℝ) (hp : p ∈ U) (u : ℝ) (hu : u ∈ Ioo (-ε) ε) :
      Qk (fun r => α (p, r)) (1, Y (α (p, u)).1 (α (p, u)).2) u := by
    have hmf := (aak p hp u hu).hasMFDerivAt (Ioo_mem_nhds hu.1 hu.2)
    have hv := hmf.hasFDerivAt.hasDerivAt
    change HasDerivAt (fun r => α (p, r))
      ((1 : ℝ) • (1, Y (α (p, u)).1 (α (p, u)).2)) u at hv
    simpa only [one_smul] using hv
  have hd1 (p : ℝ × ℝ) (hp : p ∈ U) (u : ℝ) (hu : u ∈ Ioo (-ε) ε) :
      Qk (fun r => (α (p, r)).1) 1 u :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hd p hp u hu)
  have htime (p : ℝ × ℝ) (hp : p ∈ U) :
      EqOn (fun u => (α (p, u)).1) (fun u => p.1 + u) (Ioo (-ε) ε) := by
    have ha (u : ℝ) : Qk (fun r => p.1 + r) 1 u :=
      (hasDerivAt_id u).const_add p.1
    apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (-ε) ε).isPreconnected
      (fun u hu => (hd1 p hp u hu).differentiableAt.differentiableWithinAt)
      (fun u _ => (ha u).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd1 p hp u hu).deriv.trans (ha u).deriv.symm)
      (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε, hε⟩)
    simp only [hzero p hp, add_zero]
  refine ⟨U, hU, hKU, ε, hε, fun z => (α z).2, ?_, ?_, ?_⟩
  · intro p hp
    exact congrArg Prod.snd (hzero p hp)
  · intro p hp u hu
    have h : Qk (fun r => (α (p, r)).2)
        (Y (α (p, u)).1 (α (p, u)).2) u :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u (hd p hp u hu)
    have ht : (α (p, u)).1 = p.1 + u := htime p hp hu
    rw [ht] at h
    exact h
  · rw [← modelWithCornersSelf_prod] at hsmooth
    rw [chartedSpaceSelf_prod] at hsmooth
    exact hsmooth.contDiffOn.snd
end
section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.u9
variable {E F : Type*} [Ql E] [Qs ℝ E]
  [FiniteDimensional ℝ E] [Ql F] [Qs ℝ F]
theorem k0m (k : ℕ)
    {K U : Set E} (hK : Qm K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : E → F) (hf : Qp ℝ k f U) :
    ∃ g : C(E, F), Qe ℝ k g ∧ Qg g ∧
      ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ EqOn g f O := by
  obtain ⟨C, hC, hKC, hCU⟩ := exists_compact_between hK hU hKU
  have hd : Disjoint (interior C)ᶜ K := disjoint_left.mpr (fun x hx hxK => hx (hKC hxK))
  obtain ⟨eta, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E)
    isOpen_interior.isClosed_compl hK.isClosed hd (n := (⊤ : ℕ∞))
  have jh : Qe ℝ k (eta : E → ℝ) :=
    eta.contMDiff.contDiff.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
  have hg : Qe ℝ k (fun x => eta x • f x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact jh.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have hxC : x ∈ (interior C)ᶜ := fun h => hx (hCU (interior_subset h))
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet hxC)] with y hy
      simp only [hy, zero_smul]
  have hsupp : Function.support (fun x => eta x • f x) ⊆ C := by
    intro x hx
    by_contra hxC
    have hz : eta x = 0 := hzero.self_of_nhdsSet x (fun h => hxC (interior_subset h))
    exact hx (by simp only [hz, zero_smul])
  have hcompact : Qg (fun x => eta x • f x) :=
    hC.of_isClosed_subset isClosed_closure (hC.isClosed.closure_subset_iff.mpr hsupp)
  obtain ⟨O, hO, hKO, d5E⟩ := mem_nhdsSet_iff_exists.mp hone
  refine ⟨⟨fun x => eta x • f x, hg.continuous⟩, hg, hcompact,
    O ∩ U, hO.inter hU, fun x hx => ⟨hKO hx, hKU hx⟩, inter_subset_right, ?_⟩
  intro x hx
  change eta x • f x = f x
  rw [d5E hx.1, one_smul]
theorem oft (k : ℕ)
    {U : Set E} (hU : IsOpen U) {K : Set E} (hK : Qm K) (hKU : K ⊆ U)
    {T tau : ℝ} (hT : 0 < T) (_htau : 0 ≤ tau) (b5j : tau < T)
    (f : ℝ × E → F) (hf : Qp ℝ k f (Ico 0 T ×ˢ U)) :
    ∃ g : C(ℝ × E, F), Qe ℝ k g ∧ Qg g ∧
      ∃ O : Set (ℝ × E), IsOpen O ∧ Icc 0 tau ×ˢ K ⊆ O ∧
        O ⊆ Iio T ×ˢ U ∧ EqOn g f (O ∩ (Ici 0 ×ˢ univ)) := by
  obtain ⟨c, hc⟩ := csk.jqU k
  let R := csk.bWe c f
  let V : Set (ℝ × E) := Ioo (-T / ((k : ℝ) + 1)) T ×ˢ U
  have hV : IsOpen V := isOpen_Ioo.prod hU
  have hR : Qp ℝ k R V :=
    csk.k0n k c hc f hT hU hf
  have hsub : Icc 0 tau ×ˢ K ⊆ V := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨(div_neg_of_neg_of_pos (neg_neg_of_pos hT) (by positivity)).trans_le ht.1,
      ht.2.trans_lt b5j⟩, hKU hx⟩
  obtain ⟨g, hg, hgc, O, hO, hKO, hOV, heq⟩ :=
    k0m k (isCompact_Icc.prod hK) hV hsub R hR
  refine ⟨g, hg, hgc, O, hO, hKO, fun z hz => ⟨(hOV hz).1.2, (hOV hz).2⟩, ?_⟩
  intro z hz
  exact (heq hz.1).trans (csk.eLL c f hz.2)
end PoincareMT.u9
end
section
open Set Filter
open scoped Topology ContDiff
theorem tII
    {P X : Type*} [Ql P] [Qs ℝ P] [Je P]
    [Ql X] [Qs ℝ X] [Je X]
    (R : P × X → X) {O : Set (P × X)} (hO : IsOpen O)
    {p : P} {x : X} (hp : (p, x) ∈ O) (hR : Qp ℝ ∞ R O)
    (hfix : R (p, x) = x)
    (cQ : ‖(fderiv ℝ R (p, x)).comp (ContinuousLinearMap.inr ℝ P X)‖ < 1) :
    ∃ (U : Set P) (V : Set (P × X)) (u : P → X),
      IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ (p, x) ∈ V ∧ u p = x ∧
      Qp ℝ ∞ u U ∧
      (∀ q ∈ U, (q, u q) ∈ O ∧ R (q, u q) = u q) ∧
      ∀ z ∈ V, R z = z.2 ↔ u z.1 = z.2 := by
  obtain ⟨u, hup, hu, hueq, hunique⟩ :=
    PoincareMT.cfq.k0o R
      (k := 1) (by norm_num) ((hR.contDiffAt (hO.mem_nhds hp)).of_le (by simp))
      hfix cQ
  have hD : Jb (fun z : P × X =>
      ‖(fderiv ℝ R z).comp (ContinuousLinearMap.inr ℝ P X)‖) (p, x) :=
    (((hR.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
      (hO.mem_nhds hp)).clm_comp continuousAt_const).norm
  have r7 : Tendsto (fun q : P => (q, u q)) (𝓝 p) (𝓝 (p, x)) := by
    simpa only [hup, id_eq] using (continuousAt_id.prodMk hu.continuousAt).tendsto
  have iJ : ∀ᶠ q in 𝓝 p, Qq ℝ 1 u q ∧ (q, u q) ∈ O ∧
      ‖(fderiv ℝ R (q, u q)).comp (ContinuousLinearMap.inr ℝ P X)‖ < 1 ∧
      R (q, u q) = u q := by
    filter_upwards [hu.eventually (by simp), r7.eventually (hO.mem_nhds hp),
      r7.eventually (hD.eventually (isOpen_Iio.mem_nhds cQ)), hueq]
      with q hq hqO b8V fc7
    exact ⟨hq, hqO, b8V, fc7⟩
  obtain ⟨U, hUS, hU, hpU⟩ := mem_nhds_iff.mp iJ
  obtain ⟨V, hVS, hV, hpV⟩ := mem_nhds_iff.mp hunique
  refine ⟨U, V, u, hU, hpU, hV, hpV, hup, ?_, ?_, fun z hz => hVS hz⟩
  · apply hU.contDiffOn_iff.mpr
    intro q hq
    obtain ⟨v, _hvq, hv, _hveq, tL3⟩ :=
      PoincareMT.cfq.k0o R
        (k := ∞) (by simp) (hR.contDiffAt (hO.mem_nhds (hUS hq).2.1))
        (hUS hq).2.2.2 (hUS hq).2.2.1
    apply hv.congr_of_eventuallyEq
    have tL4 : Jb (fun z : P => (z, u z)) q :=
      continuousAt_id.prodMk (hUS hq).1.continuousAt
    filter_upwards [hU.mem_nhds hq, tL4.eventually tL3] with z hz hzu
    exact (hzu.mp (hUS hz).2.2.2).symm
  · intro q hq
    exact ⟨(hUS hq).2.1, (hUS hq).2.2.2⟩
end
section
open AddCircle MeasureTheory Set Filter
open scoped ContDiff
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
theorem tJ4 {ι : Type*} [Fintype ι]
    (k : ℕ) (Φ : (ι → ℂ) → ℂ) (hΦ : Qe ℝ (k + 1) Φ) :
    ∃ G : (ι → lp (fun _ : ℤ => ℂ) 2) → lp (fun _ : ℤ => ℂ) 2,
      Qe ℝ k G ∧ ∀ u x,
        aAw (L := L) 0 0 (by omega) (G u) x =
          Φ (cP2 (L := L) ι u x) := by
  classical
  have hfin (n : ℕ) (phi : (Fin n → ℂ) → ℂ) (jw : Qe ℝ (k + 1) phi) :
      ∃ G : (Fin n → lp (fun _ : ℤ => ℂ) 2) → lp (fun _ : ℤ => ℂ) 2,
        Qe ℝ k G ∧ ∀ u x,
          aAw (L := L) 0 0 (by omega) (G u) x =
            phi (cP2 (L := L) (Fin n) u x) := by
    let H := lp (fun _ : ℤ => ℂ) 2
    let X := Fin n → H
    let Y := Lp ℂ 2 (@haarAddCircle L _)
    let D := aAw (L := L) 0 0 (by omega)
    let DX := cP2 (L := L) (Fin n)
    let DL := grR (L := L)
    let R := k0y (L := L)
    let toLp : C(Qo L, ℂ) →L[ℂ] Y := ContinuousMap.toLp 2 (@haarAddCircle L _) ℂ
    let p : C(Fin n → ℂ, ℂ) := ⟨phi, jw.continuous⟩
    have tMR : Qe ℝ k phi := jw.of_le (by exact_mod_cast Nat.le_succ k)
    have gsg : ContDiff ℝ k (fderiv ℝ phi) := jw.fderiv_right (by simp)
    let A (i : Fin n) (z : Fin n → ℂ) : ℂ →L[ℝ] ℂ :=
      (fderiv ℝ phi z).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) i)
    have hA (i : Fin n) : Qe ℝ k (A i) := gsg.clm_comp contDiff_const
    let a (i : Fin n) : C(Fin n → ℂ, ℂ →L[ℝ] ℂ) := ⟨A i, (hA i).continuous⟩
    obtain ⟨M, _hMnorm, hM⟩ := jpw
      (@haarAddCircle L _) (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℂ))
    let f (u : X) : Y := toLp (p.comp (DX u))
    let g (u : X) : Y := ∑ i, M ((a i).comp (DX u)) (DL (u i))
    let G (u : X) : H := R (f u, g u)
    have hDX : Qe ℝ k (fun u : X => DX u) := (DX.restrictScalars ℝ).contDiff
    have hf : Qe ℝ k f :=
      (toLp.restrictScalars ℝ).contDiff.comp
        ((dO1.h1E
          (Qo L) p tMR).comp hDX)
    have hg : Qe ℝ k g := by
      apply ContDiff.sum
      intro i _
      exact (M.contDiff.comp
        ((dO1.h1E
          (Qo L) (a i) (hA i)).comp hDX)).clm_apply
            ((DL.restrictScalars ℝ).contDiff.comp (contDiff_apply ℝ H i))
    have hG : Qe ℝ k G := (R.restrictScalars ℝ).contDiff.comp (hf.prodMk hg)
    let s : Set X := {u | ∀ i, u i ∈ dl0 (L := L)}
    have hs : Dense s := by
      simpa only [Set.pi, Set.mem_univ, true_implies, SetLike.mem_coe, s, X] using
        dense_pi (univ : Set (Fin n)) (fun _ _ => gsb (L := L))
    refine ⟨G, hG, ?_⟩
    intro u x
    refine hs.denseRange_val.induction_on u ?_ ?_
    · exact isClosed_eq
        ((ContinuousMap.evalCLM ℂ x).continuous.comp (D.continuous.comp hG.continuous))
        (jw.continuous.comp ((ContinuousMap.evalCLM ℂ x).continuous.comp DX.continuous))
    · intro v
      let d (i : Fin n) : C(Qo L, ℂ) := (v.property i).choose
      have hd (i : Fin n) (y : ℝ) :
          Qk (fun z : ℝ => D (v.val i) (z : Qo L))
            (d i (y : Qo L)) y := (v.property i).choose_spec y
      let dv : C(Qo L, Fin n → ℂ) :=
        ⟨fun y i => d i y, continuous_pi (fun i => (d i).continuous)⟩
      let c : C(Qo L, ℂ) := p.comp (DX v.val)
      let c1 : C(Qo L, ℂ) :=
        ⟨fun y => fderiv ℝ phi (DX v.val y) (dv y),
          ((gsg.continuous.comp (DX v.val).continuous).clm_apply dv.continuous)⟩
      have hc (y : ℝ) : Qk (fun z : ℝ => c (z : Qo L))
          (c1 (y : Qo L)) y := by
        have hvec : Qk (fun z : ℝ => DX v.val (z : Qo L))
            (dv (y : Qo L)) y := hasDerivAt_pi.mpr (fun i => hd i y)
        exact (jw.differentiable (by simp) _).hasFDerivAt
          |>.comp_hasDerivAt y hvec
      have hDL (i : Fin n) : DL (v.val i) = toLp (d i) := by
        have jU : bxS (D (v.val i)) (d i) (hd i) = v.val i :=
          c9e (dO2 _ _ (hd i))
        have h := (k0t (L := L)).2 _ _ (hd i) |>.1
        rw [jU] at h
        exact h
      have hprod (i : Fin n) : ∀ᵐ y ∂(@haarAddCircle L _),
          M ((a i).comp (DX v.val)) (DL (v.val i)) y = A i (DX v.val y) (d i y) := by
        rw [hDL]
        filter_upwards [hM ((a i).comp (DX v.val)) (toLp (d i)),
          ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℂ) (d i)] with y hmy hdy
        change M ((a i).comp (DX v.val)) (toLp (d i)) y =
          A i (DX v.val y) (toLp (d i) y) at hmy
        change toLp (d i) y = d i y at hdy
        rwa [hdy] at hmy
      have h1S : g v.val = toLp c1 := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_finsetSum Finset.univ
          (fun i => M ((a i).comp (DX v.val)) (DL (v.val i))),
          ae_all_iff.mpr hprod,
          ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℂ) c1] with y hsum hp hc1
        change (∑ i, M ((a i).comp (DX v.val)) (DL (v.val i))) y = toLp c1 y
        rw [hsum, hc1]
        simp only [Finset.sum_apply, hp]
        exact ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin n => ℂ)
          (fderiv ℝ phi (DX v.val y)) (dv y)
      have aae : G v.val = bxS c c1 hc := by
        change R (f v.val, g v.val) = _
        rw [h1S]
        exact (k0t (L := L)).2 c c1 hc |>.2
      change D (G v.val) x = phi (DX v.val x)
      rw [aae]
      exact congrArg (fun q : C(Qo L, ℂ) => q x)
        (dO2 c c1 hc)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let E := Pi.compRightL ℝ (fun _ : Fin (Fintype.card ι) => ℂ) e.symm
  let S := Pi.compRightL ℝ (fun _ : ι => lp (fun _ : ℤ => ℂ) 2) e
  obtain ⟨G, hG, aWj⟩ := hfin (Fintype.card ι) (Φ ∘ E) (hΦ.comp E.contDiff)
  refine ⟨G ∘ S, hG.comp S.contDiff, ?_⟩
  intro u x
  rw [Function.comp_apply, aWj]
  apply congrArg Φ
  ext i
  change aAw (L := L) 0 0 (by omega) (u (e (e.symm i))) x =
    aAw (L := L) 0 0 (by omega) (u i) x
  rw [e.apply_symm_apply]
end PoincareMT.u9
end
section
open Set Filter
open PoincareMT.csk
open PoincareMT.k0w
open scoped ContDiff Topology BigOperators
theorem jqM
    {L T : ℝ} (_hL : 0 < L) (hT : 0 < T) (k : ℕ)
    (v : ℝ → ℝ → ℝ) (hper : ∀ t, Function.Periodic (v t) L)
    (hv : Qp ℝ k (Function.uncurry v) (Ico 0 T ×ˢ univ)) :
    ∃ Y : ℝ → ℝ → ℝ, Qe ℝ k (Function.uncurry Y) ∧
      (∀ t, Function.Periodic (Y t) L) ∧
      ∀ t ∈ Icc 0 (T / 2), ∀ x, Y t x = v t x := by
  obtain ⟨c, hc⟩ := jqU k
  let β := fIx k hT
  let R := PoincareMT.csk.bWe c (Function.uncurry v)
  let Y : ℝ → ℝ → ℝ := fun t x => β t * R (t, x)
  have hR := tMy k c hc (Function.uncurry v) hT hv
  have hY : Qe ℝ k (Function.uncurry Y) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z.1 ∈ tsupport β
    · have htime := oji k hT hz
      have tMz : Qq ℝ k R z :=
        hR.contDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds htime) univ_mem)
      have hβ : Qq ℝ k (fun w : ℝ × ℝ => β w.1) z :=
        β.contDiff.contDiffAt.comp z contDiffAt_fst
      exact hβ.mul tMz
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hzero : ∀ᶠ t in 𝓝 z.1, β t = 0 := notMem_tsupport_iff_eventuallyEq.mp hz
      filter_upwards [continuous_fst.continuousAt.eventually hzero] with w hw
      simp only [Function.uncurry_def, Y, hw, zero_mul]
  have hS9 (t x : ℝ) : R (t, x + L) = R (t, x) := by
    dsimp only [R]
    by_cases ht : 0 ≤ t
    · rw [eLL c (Function.uncurry v)
          (x := (t, x + L)) ⟨ht, mem_univ _⟩,
        eLL c (Function.uncurry v)
          (x := (t, x)) ⟨ht, mem_univ _⟩]
      exact hper t x
    · rw [PoincareMT.csk.fdb c
        (Function.uncurry v) (x := (t, x + L)) (lt_of_not_ge ht),
        PoincareMT.csk.fdb c
          (Function.uncurry v) (x := (t, x)) (lt_of_not_ge ht)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [ojj, Function.uncurry_def, hper _ x]
  refine ⟨Y, hY, ?_, ?_⟩
  · intro t x
    change β t * R (t, x + L) = β t * R (t, x)
    rw [hS9]
  · intro t ht x
    change β t * R (t, x) = v t x
    rw [show β t = 1 from ojk k hT ht, one_mul]
    exact eLL c (Function.uncurry v) ⟨ht.1, mem_univ _⟩
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
open Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.u9
open Proofs.M09
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem kWR (g : RiemannianMetric n M)
    (p : M) (y u v w : E) (hy : y ∈ (chartAt E p).target) :
    fderiv ℝ (g.c7 (chartAt E p).symm) y w u v =
      mvfderiv (𝓡 n)
        (fun x => g.inner x (aaf p u x) (aaf p v x))
        ((chartAt E p).symm y) (aaf p w ((chartAt E p).symm y)) := by
  let f : M → ℝ := fun x =>
    g.inner x (aaf p u x) (aaf p v x)
  have hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) f ((chartAt E p).symm y) :=
    ((kWS g p u v).contMDiffAt
      ((chartAt E p).open_source.mem_nhds ((chartAt E p).map_target hy))).mdifferentiableAt
      (by simp)
  have hchain := fcA p f y w hy hf
  have heq : (fun z : E => f ((chartAt E p).symm z)) =ᶠ[𝓝 y]
      (fun z => g.c7 (chartAt E p).symm z u v) := by
    filter_upwards [(chartAt E p).open_target.mem_nhds hy] with z hz
    dsimp [f]
    rw [aUn p u z hz, aUn p v z hz]
    rfl
  rw [heq.fderiv_eq] at hchain
  have hB := (g.aii
    ((contMDiffOn_chart_symm (I := 𝓡 n) (x := p)).contMDiffAt
      ((chartAt E p).open_target.mem_nhds hy))).differentiableAt (by simp)
  have heval := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const u y)).clm_apply
    (hasFDerivAt_const v y)
  have jU : fderiv ℝ
      (fun z => g.c7 (chartAt E p).symm z u v) y w =
      fderiv ℝ (g.c7 (chartAt E p).symm) y w u v := by
    simpa using congrArg (fun L : E →L[ℝ] ℝ => L w) heval.fderiv
  exact jU.symm.trans hchain.symm
theorem gq2 {g : RiemannianMetric n M}
    (D : aO g) (p : M) (y : E) (hy : y ∈ (chartAt E p).target)
    (v w : E) :
    aaf p
        (ajp (g.c7 (chartAt E p).symm) y v w)
        ((chartAt E p).symm y) =
      D.connection (aaf p w) ((chartAt E p).symm y)
        (aaf p v ((chartAt E p).symm y)) := by
  let x := (chartAt E p).symm y
  let B := g.c7 (chartAt E p).symm
  let C := ajp B y v w
  have hinv := g.aVi
    (epy p y hy).1
  have hpair (u : E) :
      g.inner x (aaf p C x) (aaf p u x) =
        g.inner x (D.connection (aaf p w) x (aaf p v x))
          (aaf p u x) := by
    have hG : B y C u = (2⁻¹ : ℝ) *
        (fderiv ℝ B y v w u + fderiv ℝ B y w u v - fderiv ℝ B y u v w) := by
      simpa [C, ajp, asL] using
        congrArg (fun L : E →L[ℝ] ℝ => L u)
          (hinv.self_apply_inverse (asL (fderiv ℝ B y) v w))
    have hk := kWT D p v w u x ((chartAt E p).map_target hy)
    have hsym : (fun z => g.inner z (aaf p u z) (aaf p v z)) =
        (fun z => g.inner z (aaf p v z) (aaf p u z)) :=
      funext fun z => g.symm z _ _
    dsimp only [B] at hG
    rw [kWR g p y w u v hy,
      kWR g p y u v w hy,
      kWR g p y v w u hy, hsym] at hG
    change g.inner x (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y C)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y u) = _ at hG
    have hframe : g.inner x (aaf p C x) (aaf p u x) =
        g.inner x (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y C)
          (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y u) := by
      rw [aUn p C y hy, aUn p u y hy]
    rw [hframe]
    linarith
  let delta : TangentSpace (𝓡 n) x := aaf p C x -
    D.connection (aaf p w) x (aaf p v x)
  obtain ⟨u, hu⟩ := (epy p y hy).2 delta
  have hzero : g.inner x delta delta = 0 := by
    have h := hpair u
    have hu' : aaf p u x = delta :=
      (aUn p u y hy).trans hu
    rw [hu'] at h
    change g.inner x (aaf p C x -
      D.connection (aaf p w) x (aaf p v x)) delta = 0
    rw [map_sub (g.inner x), sub_apply, h, sub_self]
  have hdelta : delta = 0 := by
    by_contra hne
    exact (ne_of_gt (g.pos x delta hne)) hzero
  exact sub_eq_zero.mp hdelta
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.u9
open Proofs.M09
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {circumference : ℝ} {C : oY.a37 circumference}
theorem oej (P : oY.bqh C n M)
    (p : M) (v : ℝ → Qa ℝ (Fin n)) (r : ℝ)
    {U : Set ℝ} (hU : IsOpen U) (hv : Qp ℝ ∞ v U) :
    Qr ((𝓘(ℝ, ℝ)).prod (𝓡 (n + 1))) (𝓡 (n + 1)).tangent ∞
      (fun z : ℝ × P.Point =>
        (⟨z.2, P.aHO p (v z.1) r z.2⟩ :
          Qn (𝓡 (n + 1)) P.Point))
      (U ×ˢ {q : P.Point | q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source}) := by
  let := P.chartedSpace
  have hfst : Qv (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.Point → M) :=
    contMDiff_fst.comp P.aI7
  have hsnd : Qv (𝓡 (n + 1)) (𝓡 1) ∞ (Prod.snd : P.Point → C.Point) :=
    contMDiff_snd.comp P.aI7
  have hsplit (q : P.Point) (V : Qf ((𝓡 n).prod (𝓡 1)) q) :
      P.split q (mfderiv (M' := P.Point) ((𝓡 n).prod (𝓡 1)) (𝓡 (n + 1))
        (id : M × C.Point → P.Point) q V) = (V.1, V.2) := by
    apply Prod.ext
    · rw [P.bmo]
      have h := mfderiv_comp_apply (f := (id : M × C.Point → P.Point))
        (g := (Prod.fst : P.Point → M)) q (hfst.mdifferentiableAt (by simp))
        (P.bvg.mdifferentiableAt (by simp)) V
      simpa +instances only [Function.comp_def, id_eq, mfderiv_fst,
        ContinuousLinearMap.coe_fst'] using! h.symm
    · rw [P.cG2]
      have h := mfderiv_comp_apply (f := (id : M × C.Point → P.Point))
        (g := (Prod.snd : P.Point → C.Point)) q (hsnd.mdifferentiableAt (by simp))
        (P.bvg.mdifferentiableAt (by simp)) V
      simpa +instances only [Function.comp_def, id_eq, mfderiv_snd,
        ContinuousLinearMap.coe_snd'] using! h.symm
  intro z hz
  have hX : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 (n + 1))) (𝓡 n).tangent ∞
      (fun w : ℝ × P.Point =>
        (⟨w.2.1, aaf p (v w.1) w.2.1⟩ : Qn (𝓡 n) M)) z :=
    ((dy6 p v U hv).contMDiffAt
      ((hU.prod (chartAt (Qa ℝ (Fin n)) p).open_source).mem_nhds
        (show (z.1, z.2.1) ∈ U ×ˢ (chartAt (EuclideanSpace ℝ (Fin n)) p).source from
          ⟨hz.1, hz.2⟩))).comp z
      (contMDiffAt_fst.prodMk ((hfst z.2).comp z contMDiffAt_snd))
  have agL : ContMDiffAt (𝓡 1) (𝓡 1).tangent ∞
      (fun q : C.Point => (⟨q, r • C.frame q⟩ : Qn (𝓡 1) C.Point)) z.2.2 :=
    ((oY.d47 C).jpd z.2.2).const_smul_section (a := r)
  have hprod : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 (n + 1)))
      ((𝓡 n).prod (𝓡 1)).tangent ∞
      (fun w : ℝ × P.Point =>
        (⟨w.2, (aaf p (v w.1) w.2.1, r • C.frame w.2.2)⟩ :
          Qn ((𝓡 n).prod (𝓡 1)) (M × C.Point))) z :=
    contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp z
      (hX.prodMk (agL.comp z ((hsnd z.2).comp z contMDiffAt_snd)))
  have h := (P.bvg.contMDiff_tangentMap (m := ∞)
    (by simp)).contMDiffAt.comp z hprod
  apply ContMDiffAt.contMDiffWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [] with w
  dsimp only [Function.comp_apply, id_eq, tangentMap]
  rw [TotalSpace.mk_inj]
  apply (P.split w.2).injective
  erw [hsplit]
  exact P.bor p (v w.1) r w.2
theorem tCE
    (g : RiemannianMetric n M) (D : aO g)
    (P : oY.bqh C n M)
    (G : RiemannianMetric (n + 1) P.Point) (DG : aO G)
    (hG : ∀ (q : P.Point) (V W : Qf (𝓡 (n + 1)) q),
      G.inner q V W = g.inner q.1 (P.split q V).1 (P.split q W).1 +
        C.abN.inner q.2 (P.split q V).2 (P.split q W).2)
    (p : M) {gamma : ℝ → P.Point} {x : ℝ}
    (kN : Qi 𝓘(ℝ, ℝ) (𝓡 (n + 1)) gamma x)
    (hsource : (gamma x).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    {U : Set ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (v : ℝ → Qa ℝ (Fin n)) (hv : Qp ℝ ∞ v U) (r : ℝ) :
    P.split (gamma x) (adf DG gamma
      (fun s => P.aHO p (v s) r (gamma s)) x) =
        (adf D (fun s => (gamma s).1)
          (fun s => aaf p (v s) (gamma s).1) x, 0) := by
  let := P.chartedSpace
  let : RiemannianBundle (Qf (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (Qf (𝓡 1) : C.Point → Type _) :=
    ⟨C.abN.toRiemannianMetric⟩
  let : RiemannianBundle (Qf (𝓡 (n + 1)) : P.Point → Type _) :=
    ⟨G.toRiemannianMetric⟩
  let W := fun s q => P.aHO p (v s) r q
  have hfst : Qv (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.Point → M) :=
    contMDiff_fst.comp P.aI7
  have hopen : IsOpen {q : P.Point |
      q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source} :=
    (chartAt (Qa ℝ (Fin n)) p).open_source.preimage hfst.continuous
  have hW : Qi ((𝓘(ℝ, ℝ)).prod (𝓡 (n + 1))) (𝓡 (n + 1)).tangent
      (fun z : ℝ × P.Point => (⟨z.2, W z.1 z.2⟩ :
        Qn (𝓡 (n + 1)) P.Point)) (x, gamma x) :=
    ((oej P p v r hU hv).contMDiffAt
      ((hU.prod hopen).mem_nhds (show (x, gamma x) ∈ U ×ˢ
        {q : P.Point | q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source} from
          ⟨hx, hsource⟩))).mdifferentiableAt (by simp)
  let L := (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p)
    (gamma x).1).inverse
  have hvx : Jc ℝ v x :=
    ((hv x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have htime : Qk (fun s => W s (gamma x))
      (P.aHO p (deriv v x) 0 (gamma x)) x := by
    have hbase := L.hasFDerivAt.comp_hasDerivAt x hvx.hasDerivAt
    have hp := hbase.prodMk (hasDerivAt_const x (r • C.frame (gamma x).2))
    have h := (P.split (gamma x)).symm.hasFDerivAt.comp_hasDerivAt x hp
    simpa +instances only [W, oY.bqh.aHO, aaf,
      VectorField.mpullback, zero_smul, L, Function.comp_def] using! h
  have heq := (oY.jpe W (gamma x) x hW).unique htime
  have hbase : Qi 𝓘(ℝ, ℝ) (𝓡 n) (fun s => (gamma s).1) x :=
    (hfst.mdifferentiableAt (by simp)).comp x kN
  have aev : (P.split (gamma x) (jV gamma x)).1 =
      jV (fun s => (gamma s).1) x := by
    rw [P.bmo]
    exact (mfderiv_comp_apply (f := gamma) (g := (Prod.fst : P.Point → M)) x
      (hfst.mdifferentiableAt (by simp)) kN 1).symm
  obtain ⟨u, s, hus⟩ := P.dy7 p (gamma x) hsource
    (jV gamma x)
  have hu : aaf p u (gamma x).1 =
      jV (fun s => (gamma s).1) x := by
    rw [← hus, P.bor] at aev
    exact aev
  have hconn := oY.fHI g D C P G DG hG
    p u (v x) s r (gamma x) hsource
  rw [hus, hu] at hconn
  rw [oY.jpf DG kN W hW, heq, map_add,
    P.bor, hconn, oY.epz D p hbase hsource hU hx v hv]
  simp only [zero_smul, Prod.mk_add_mk, add_zero]
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Set
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT
open Proofs.lT
variable {M : Type*} [Qb M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
theorem joV (gamma : yW (M := M)) (x : ℝ) :
    bsK (qo gamma) x =
      aSw gamma ⟨lO x, amC x⟩ := by
  let z : q9 := ⟨lO x, amC x⟩
  have hg : Qi (𝓡 2) (𝓡 3) gamma.extension (lO x) :=
    (dxP gamma.regularity z).mdifferentiableAt one_ne_zero
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) lO x 1 = aoc x := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using!
      (b4w x).deriv
  have hv : jV (n := 3) (qo gamma) x =
      mfderiv (𝓡 2) (𝓡 3) gamma.extension z.1 (bdp z) := by
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (gamma.extension ∘ lO) x 1 = _
    rw [mfderiv_comp_apply x hg (b4w x).differentiableAt.mdifferentiableAt,
      hd]
    rfl
  apply TotalSpace.ext (gamma.boundary z)
  exact heq_of_eq hv
theorem fcw :
    Qj (fun p : yW (M := M) × ℝ =>
      bsK (n := 3) (qo p.1) p.2) := by
  have lX : Qj (fun x : ℝ =>
      (⟨lO x, amC x⟩ : q9)) :=
    aDi.continuous.subtype_mk _
  have h := (e9G (M := M)).comp
    (continuous_fst.prodMk (lX.comp continuous_snd))
  convert h using 1
  funext p
  exact joV p.1 p.2
theorem tB5 (g : RiemannianMetric 3 M) :
    Qj (ayZ g) := by
  let : RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Ja lQ (Qf (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have hv : Qj (fun p : yW (M := M) × ℝ =>
      (⟨qo p.1 p.2, jV (qo p.1) p.2⟩ :
        Qn (𝓡 3) M)) := fcw
  have hs : Qj (fun p : yW (M := M) × ℝ =>
      g.cV (qo p.1 p.2)
        (jV (qo p.1) p.2)) := (hv.inner_bundle hv).sqrt
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hs 0 acA
theorem joX (g : RiemannianMetric 3 M)
    (Gamma : Jd abk (yW (M := M))) :
    BddAbove (range (fun z => ayZ g (Gamma z))) ∧
      (∃ z, ayZ g (Gamma z) = cr1 g Gamma) ∧
      0 ≤ cr1 g Gamma ∧
      ∀ z, ayZ g (Gamma z) ≤ cr1 g Gamma := by
  let e : Metric.sphere (0 : lQ) 1 ≃ₜ abk :=
    Homeomorph.setCongr (by ext z; exact mem_sphere_zero_iff_norm)
  let : CompactSpace abk := e.compactSpace
  let z0 : abk := ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩
  have hcompact : Qm (range (fun z => ayZ g (Gamma z))) :=
    isCompact_range ((tB5 g).comp Gamma.continuous)
  have hne : (range (fun z => ayZ g (Gamma z))).Nonempty :=
    ⟨_, mem_range_self z0⟩
  have hsup : ∃ z, ayZ g (Gamma z) = cr1 g Gamma :=
    hcompact.sSup_mem hne
  have hle (z : abk) : ayZ g (Gamma z) ≤ cr1 g Gamma :=
    le_csSup hcompact.bddAbove (mem_range_self z)
  exact ⟨hcompact.bddAbove, hsup, (jgq g (Gamma z0)).trans (hle z0), hle⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.u9
theorem gq1
    {n : ℕ} {M : Type u} [Qb M] [T2Space M]
    [Qc (Qa ℝ (Fin n)) M]
    [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    (hcompact : Qm (univ : Set M)) :
    ∃ r : ℝ, 0 < r ∧
      ∃ H : ℝ × (M × M) → M,
        Qr
          ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) ∞ H
          (Ioo (-1 : ℝ) 2 ×ˢ
            {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r}) ∧
        (∀ p q, g.edist p q < ENNReal.ofReal r →
          H (0, p, q) = p ∧ H (1, p, q) = q ∧
          g.og (fun t => H (t, p, q)) (Ioo (-1 : ℝ) 2) ∧
          (∀ t ∈ Ioo (-1 : ℝ) 2,
            g.cV (H (t, p, q))
              (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => H (s, p, q)) t 1) =
                (g.edist p q).toReal) ∧
          g.pathELength (fun t => H (t, p, q)) 0 1 = g.edist p q ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            g.edist (H (s, p, q)) (H (t, p, q)) =
              ENNReal.ofReal |s - t| * g.edist p q)) ∧
        (∀ p t, H (t, p, p) = p) ∧
        (∀ p q, g.edist p q < ENNReal.ofReal r →
          ∀ gamma : ℝ → M,
            g.og gamma (Ioo (-1 : ℝ) 2) →
            gamma 0 = p → gamma 1 = q →
            g.pathELength gamma 0 1 = g.edist p q →
            EqOn gamma (fun t => H (t, p, q)) (Ioo (-1 : ℝ) 2)) := by
  classical
  choose O bvf oeg Hloc bnV oeh tCz fcz using
    fun p0 : M => tCk g hcompact p0
  let U : Set (M × M) := ⋃ p0 : M, O p0 ×ˢ O p0
  have hUopen : IsOpen U := isOpen_iUnion (fun p0 => (bvf p0).prod (bvf p0))
  have kWI (p : M) : (p, p) ∈ U := mem_iUnion.mpr ⟨p, oeg p, oeg p⟩
  let pick : U → M := fun pq => (mem_iUnion.mp pq.property).choose
  have bmn (pq : U) : pq.1 ∈ O (pick pq) ×ˢ O (pick pq) :=
    (mem_iUnion.mp pq.property).choose_spec
  let H : ℝ × (M × M) → M := fun w =>
    if w.2.1 = w.2.2 then w.2.1
    else if hw : w.2 ∈ U then Hloc (pick ⟨w.2, hw⟩) w else w.2.1
  have hdiag (p : M) (t : ℝ) : H (t, p, p) = p := by simp only [H, if_true]
  have dOs (p0 : M) :
      EqOn H (Hloc p0) (Ioo (-1 : ℝ) 2 ×ˢ (O p0 ×ˢ O p0)) := by
    rintro ⟨t, p, q⟩ ⟨ht, hp, hq⟩
    by_cases hpq : p = q
    · subst q
      exact (hdiag p t).trans (tCz p0 p hp t ht).symm
    have hU : (p, q) ∈ U := mem_iUnion.mpr ⟨p0, hp, hq⟩
    change (if p = q then p else
      if hw : (p, q) ∈ U then Hloc (pick ⟨(p, q), hw⟩) (t, p, q) else p) = _
    rw [if_neg hpq, dif_pos hU]
    have oei := bmn ⟨(p, q), hU⟩
    obtain ⟨_, h0, h1, ow, _, uj, _⟩ :=
      oeh (pick ⟨(p, q), hU⟩) p oei.1 q oei.2
    exact fcz p0 p hp q hq (fun s => Hloc (pick ⟨(p, q), hU⟩) (s, p, q))
      ow h0 h1 uj ht
  have tCA : Qr
      ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ U) := by
    intro w hw
    obtain ⟨p0, hpq⟩ := mem_iUnion.mp hw.2
    have hopen : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (O p0 ×ˢ O p0)) :=
      isOpen_Ioo.prod ((bvf p0).prod (bvf p0))
    have hmem : w ∈ Ioo (-1 : ℝ) 2 ×ˢ (O p0 ×ˢ O p0) := ⟨hw.1, hpq⟩
    have heq : H =ᶠ[𝓝 w] Hloc p0 := by
      filter_upwards [hopen.mem_nhds hmem] with v hv
      exact dOs p0 hv
    exact (((bnV p0).contMDiffAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq
      heq).contMDiffWithinAt
  have acP (p0 : M) {p q : M} (hp : p ∈ O p0) (hq : q ∈ O p0)
      {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
      (fun s => H (s, p, q)) =ᶠ[𝓝 t] fun s => Hloc p0 (s, p, q) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact dOs p0 ⟨hs, hp, hq⟩
  have hclosed : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have dOr (p q : M) (hpq : (p, q) ∈ U) :
      H (0, p, q) = p ∧ H (1, p, q) = q ∧
      g.og (fun t => H (t, p, q)) (Ioo (-1 : ℝ) 2) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 2,
        g.cV (H (t, p, q))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => H (s, p, q)) t 1) =
            (g.edist p q).toReal) ∧
      g.pathELength (fun t => H (t, p, q)) 0 1 = g.edist p q ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (H (s, p, q)) (H (t, p, q)) =
          ENNReal.ofReal |s - t| * g.edist p q) := by
    obtain ⟨p0, hp, hq⟩ := mem_iUnion.mp hpq
    obtain ⟨hdist, h0, h1, ow, oM, _hlength, ahG⟩ := oeh p0 p hp q hq
    have tCB : g.og (fun t => H (t, p, q)) (Ioo (-1 : ℝ) 2) := by
      intro t ht
      obtain ⟨r, y, v, aae⟩ := ow t ht
      refine ⟨r, y, v, ?_⟩
      filter_upwards [aae, acP p0 hp hq ht] with s hs heq
      exact ⟨heq.trans hs.1, hs.2⟩
    have hP6 : ∀ t ∈ Ioo (-1 : ℝ) 2,
        g.cV (H (t, p, q))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => H (s, p, q)) t 1) =
            (g.edist p q).toReal := by
      intro t ht
      have hbase : H (t, p, q) = Hloc p0 (t, p, q) :=
        (acP p0 hp hq ht).self_of_nhds
      rw [(acP p0 hp hq ht).mfderiv_eq, hbase]
      exact oM t ht
    have hfinite : g.edist p q ≠ ⊤ := ne_top_of_lt (hdist.trans_le le_top)
    refine ⟨(dOs p0 ⟨by norm_num, hp, hq⟩).trans h0,
      (dOs p0 ⟨by norm_num, hp, hq⟩).trans h1, tCB, hP6, ?_, ?_⟩
    · have hh := g.cPA (a := 0) (b := 1)
        (fun t ht => hP6 t (hclosed ht))
      simpa only [sub_zero, ENNReal.ofReal_one, mul_one,
        ENNReal.ofReal_toReal hfinite] using hh
    · intro s hs t ht
      rw [dOs p0 ⟨hclosed hs, hp, hq⟩, dOs p0 ⟨hclosed ht, hp, hq⟩]
      exact ahG s hs t ht
  obtain ⟨r, hr, hrU⟩ :=
    Proofs.lT.g8k g hcompact hUopen kWI
  refine ⟨r, hr, H, tCA.mono (Set.prod_mono Subset.rfl ?_),
    (fun p q hpq => dOr p q (hrU p q hpq)), hdiag, ?_⟩
  · exact fun pq hpq => hrU pq.1 pq.2 hpq
  · intro p q hpq gamma kN h0 h1 uj
    obtain ⟨p0, hp, hq⟩ := mem_iUnion.mp (hrU p q hpq)
    have heq := fcz p0 p hp q hq gamma kN h0 h1 uj
    intro t ht
    exact (heq ht).trans (dOs p0 ⟨ht, hp, hq⟩).symm
end PoincareMT.u9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {a b : ℝ}
theorem b47 {gamma : ℝ → M} {phi : ℝ → ℝ} {x v : ℝ}
    (kN : Qi 𝓘(ℝ, ℝ) (𝓡 n) gamma (phi x))
    (jw : Qk phi v x) :
    jV (n := n) (fun y => gamma (phi y)) x =
      v • jV (n := n) gamma (phi x) := by
  have hvalue : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) phi x 1 = v := by
    rw [mfderiv_eq_fderiv, jw.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ v
  have hcomp := mfderiv_comp_apply (f := phi) (g := gamma) x kN
    jw.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (1 : ℝ)
  exact hcomp.trans ((congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma (phi x)) hvalue).trans (by
    simpa only [jV, smul_eq_mul, mul_one] using
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma (phi x)).map_smul v (1 : ℝ)))
variable [Qd (𝓡 n) ∞ M]
theorem tPR (F : bY n M (Set.Icc a b))
    (d : ℝ → ℝ → M) {phi : ℝ → ℝ} {t x v : ℝ}
    (hd : Qi 𝓘(ℝ, ℝ) (𝓡 n) (fun y => d y t) (phi x))
    (jw : Qk phi v x) :
    oc F (fun y s => d (phi y) s) t x = |v| * oc F d t (phi x) := by
  unfold oc RiemannianMetric.cV
  rw [b47 hd jw]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq_eq_abs]
theorem cr5 (F : bY n M (Set.Icc a b))
    (d : ℝ → ℝ → M) {phi : ℝ → ℝ} {t x v : ℝ}
    (hd : Qi 𝓘(ℝ, ℝ) (𝓡 n) (fun y => d y t) (phi x))
    (jw : Qk phi v x) (hv : 0 ≤ v) :
    oc F (fun y s => d (phi y) s) t x = v * oc F d t (phi x) := by
  rw [tPR F d hd jw, abs_of_nonneg hv]
theorem hW7 (F : bY n M (Set.Icc a b))
    (d : ℝ → ℝ → M) {phi : ℝ → ℝ} {t x v : ℝ}
    (hd : Qi 𝓘(ℝ, ℝ) (𝓡 n) (fun y => d y t) (phi x))
    (jw : Qk phi v x) (hv : 0 < v) :
    afv F (fun y s => d (phi y) s) t x =
      afv F d t (phi x) := by
  unfold afv
  rw [cr5 F d hd jw hv.le, b47 hd jw,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hv.ne', mul_one]
theorem pullback_comp {g : RiemannianMetric n M} (D : aO g)
    {gamma : ℝ → M} {Y : (y : ℝ) → Qf (𝓡 n) (gamma y)}
    {phi : ℝ → ℝ} {x v : ℝ}
    (hY : Qi 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨gamma y, Y y⟩ : Qn (𝓡 n) M)) (phi x))
    (jw : Qk phi v x) :
    adf D (fun y => gamma (phi y)) (fun y => Y (phi y)) x =
      v • adf D gamma Y (phi x) := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qf (𝓡 n))
    (gamma (phi x))
  let f : ℝ → Qa ℝ (Fin n) := fun y => (e ⟨gamma y, Y y⟩).2
  rw [mdifferentiableAt_totalSpace] at hY
  have hf : Jc ℝ f (phi x) := hY.2.differentiableAt
  change e.symmL ℝ (gamma (phi x)) (deriv (f ∘ phi) x) +
      D.connection (FiberBundle.extend (Qa ℝ (Fin n)) (Y (phi x)))
        (gamma (phi x)) (jV (fun y => gamma (phi y)) x) =
    v • (e.symmL ℝ (gamma (phi x)) (deriv f (phi x)) +
      D.connection (FiberBundle.extend (Qa ℝ (Fin n)) (Y (phi x)))
        (gamma (phi x)) (jV gamma (phi x)))
  rw [(hf.hasDerivAt.scomp x jw).deriv, b47 hY.1 jw,
    map_smul, map_smul, smul_add]
theorem okP (F : bY n M (Set.Icc a b))
    (d : ℝ → ℝ → M) {t : ℝ}
    {Y : (y : ℝ) → Qf (𝓡 n) (d y t)} {phi : ℝ → ℝ} {x v : ℝ}
    (hY : Qi 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨d y t, Y y⟩ : Qn (𝓡 n) M)) (phi x))
    (jw : Qk phi v x) (hv : 0 < v) :
    arh F (fun y s => d (phi y) s) t (fun y => Y (phi y)) x =
      arh F d t Y (phi x) := by
  have aae := hY
  rw [mdifferentiableAt_totalSpace] at aae
  have hd := aae.1
  unfold arh
  rw [cr5 F d hd jw hv.le, pullback_comp (F.connection t) hY jw,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hv.ne', mul_one]
theorem dOy (F : bY n M (Set.Icc a b))
    (d : ℝ → ℝ → M) {phi : ℝ → ℝ} {t x : ℝ}
    (hd : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun y => d y t))
    (jw : Differentiable ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (hS : Qi 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨d y t, afv F d t y⟩ : Qn (𝓡 n) M))
      (phi x)) :
    adK F (fun y s => d (phi y) s) t x =
      adK F d t (phi x) := by
  have hunit : afv F (fun y s => d (phi y) s) t =
      fun y => afv F d t (phi y) :=
    funext fun y => hW7 F d (hd (phi y))
      (jw y).hasDerivAt (hpos y)
  unfold adK
  rw [hunit]
  exact okP F d hS (jw x).hasDerivAt (hpos x)
theorem jpX (F : bY n M (Set.Icc a b))
    (d : ℝ → ℝ → M) {phi : ℝ → ℝ} {t : ℝ}
    (hd : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun y => d y t))
    (jw : Differentiable ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (hS : ∀ x, Qi 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨d y t, afv F d t y⟩ : Qn (𝓡 n) M))
      (phi x))
    (nQ : ∀ i x, Qi 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨d y t, abb F d i t y⟩ : Qn (𝓡 n) M))
      (phi x)) (i : ℕ) (x : ℝ) :
    abb F (fun y s => d (phi y) s) i t x =
      abb F d i t (phi x) := by
  induction i generalizing x with
  | zero => exact dOy F d hd jw hpos (hS x)
  | succ i ih =>
    change arh F (fun y s => d (phi y) s) t
      (fun y => abb F (fun z s => d (phi z) s) i t y) x =
      arh F d t (fun y => abb F d i t y) (phi x)
    rw [show (fun y => abb F (fun z s => d (phi z) s) i t y) =
      (fun y => abb F d i t (phi y)) from funext ih]
    exact okP F d (nQ i x) (jw x).hasDerivAt (hpos x)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
theorem h2N [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c)
    (Y : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2))
    (hY : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, Y z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (Z : TangentSpace (𝓡 n) (c x t)) :
    let D := F.connection t
    let S := afv F c t x
    let H := adK F c t x
    let A := ajm F c t x + abB F c t x
    (F.metric t).inner (c x t)
      (adf D (fun r => c x r)
        (fun r => arh F c r (fun y => Y (y, r)) x) t) Z =
      (F.metric t).inner (c x t)
        (arh F c t (fun y =>
          adf D (fun r => c y r)
            (fun r => Y (y, r)) t) x) Z +
      A * (F.metric t).inner (c x t)
        (arh F c t (fun y => Y (y, t)) x) Z +
      D.jW (c x t) H S Z (Y (x, t)) -
      D.j7 D.v9 (c x t) ![S, Y (x, t), Z] -
      D.j7 D.v9 (c x t) ![Y (x, t), S, Z] +
      D.j7 D.v9 (c x t) ![Z, S, Y (x, t)] := by
  let D := F.connection t
  let v := oc F c t x
  let S := afv F c t x
  let H := adK F c t x
  let A := ajm F c t x + abB F c t x
  let P : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := fun z =>
    adf (F.connection z.2) (fun y => c y z.2)
      (fun y => Y (y, z.2)) z.1
  have hv : v ≠ 0 := (aDl F c hc (Ioo_subset_Icc_self ht) x).ne'
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have hP := ojK F c Y hopen
    (fun z hz => by simpa only [interior_Icc] using hz.2) hc.aoa hY
  have htime : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun r : ℝ => (x, r)) t :=
    ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
  have hPt : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun r => (⟨c x r, P (x, r)⟩ : TangentBundle (𝓡 n) M)) t := by
    exact ((hP.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp t htime
  have dlI : HasDerivAt (fun r => (oc F c r x)⁻¹) (A * v⁻¹) t := by
    apply ((czh F c hc ht x).inv hv).congr_deriv
    change -(-A * v) / v ^ 2 = A * v⁻¹
    field_simp
  have hprod :
      adf D (fun r => c x r)
        (fun r => arh F c r (fun y => Y (y, r)) x) t =
      (A * v⁻¹) • P (x, t) + v⁻¹ •
        adf D (fun r => c x r)
          (fun r => P (x, r)) t := by
    exact dy2 D dlI hPt
  have hcomm := ojL F c Y hopen
    (fun z hz => by simpa only [interior_Icc] using hz.2) hc.aoa hY hmem Z
  have hX : jV (fun y => c y t) x = v • S := by
    dsimp only [S, afv, v]
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hU : jV (fun r => c x r) t = H := hc.equation t ht x
  dsimp only at hcomm
  rw [hX, hU] at hcomm
  have kq : (F.metric t).inner (c x t)
      (D.curvature (c x t) H (v • S) (Y (x, t))) Z =
      v * D.jW (c x t) H S Z (Y (x, t)) := by
    change D.jW (c x t) H (v • S) Z (Y (x, t)) = _
    obtain ⟨R, hR⟩ := (M04.isSmoothCovariantTensor_riemannEvaluation D).1 (c x t)
    have jg := R.map_smul_univ ![1, v, 1, 1] ![H, S, Z, Y (x, t)]
    have heq : (fun i : Fin 4 =>
        ![1, v, 1, 1] i • ![H, S, Z, Y (x, t)] i) =
        ![H, v • S, Z, Y (x, t)] := by
      funext i
      fin_cases i <;> simp
    rw [heq, ← hR, ← hR] at jg
    simpa [aO.wX, Fin.prod_univ_succ] using jg
  obtain ⟨K, hK⟩ := (M04.aBA D
    (M04.isSmoothCovariantTensor_ricciEvaluation D)).1 (c x t)
  have fIE (W V : Fin 3 → TangentSpace (𝓡 n) (c x t)) (i : Fin 3)
      (hi : W i = v • V i) (hj : ∀ j, j ≠ i → W j = V j) :
      D.j7 D.v9 (c x t) W =
        v * D.j7 D.v9 (c x t) V := by
    have jg := K.map_smul_univ (fun j => if j = i then v else 1) V
    have heq : (fun j => (if j = i then v else 1) • V j) = W := by
      funext j
      by_cases hji : j = i
      · subst j
        rw [if_pos rfl]
        exact hi.symm
      · rw [if_neg hji, one_smul, hj j hji]
    rw [heq, ← hK, ← hK] at jg
    have xg : (∏ j : Fin 3, if j = i then v else 1) = v := by
      fin_cases i <;> simp
    simpa only [xg, smul_eq_mul] using jg
  have fHW : D.j7 D.v9 (c x t)
      ![v • S, Y (x, t), Z] =
      v * D.j7 D.v9 (c x t) ![S, Y (x, t), Z] := by
    apply fIE _ _ 0
    · simp
    · intro j hj
      fin_cases j <;> simp_all
  have eIO : D.j7 D.v9 (c x t)
      ![Y (x, t), v • S, Z] =
      v * D.j7 D.v9 (c x t) ![Y (x, t), S, Z] := by
    apply fIE _ _ 1
    · simp
    · intro j hj
      fin_cases j <;> simp_all
  have k0U : D.j7 D.v9 (c x t)
      ![Z, v • S, Y (x, t)] =
      v * D.j7 D.v9 (c x t) ![Z, S, Y (x, t)] := by
    apply fIE _ _ 1
    · simp
    · intro j hj
      fin_cases j <;> simp_all
  rw [kq, fHW, eIO, k0U] at hcomm
  change (F.metric t).inner (c x t)
      (adf D (fun r => c x r)
        (fun r => arh F c r (fun y => Y (y, r)) x) t) Z = _
  rw [hprod]
  simp only [arh, map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  change (A * v⁻¹) * (F.metric t).inner (c x t) (P (x, t)) Z +
      v⁻¹ * (F.metric t).inner (c x t)
        (adf D (fun r => c x r)
          (fun r => P (x, r)) t) Z =
      v⁻¹ * (F.metric t).inner (c x t)
        (adf D (fun y => c y t)
          (fun y => adf D (fun r => c y r)
            (fun r => Y (y, r)) t) x) Z +
      A * (v⁻¹ * (F.metric t).inner (c x t) (P (x, t)) Z) +
      D.jW (c x t) H S Z (Y (x, t)) -
      D.j7 D.v9 (c x t) ![S, Y (x, t), Z] -
      D.j7 D.v9 (c x t) ![Y (x, t), S, Z] +
      D.j7 D.v9 (c x t) ![Z, S, Y (x, t)]
  simp only [map_sub, sub_apply] at hcomm
  apply (mul_left_cancel₀ hv)
  field_simp
  nlinarith only [hcomm]
theorem grx [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (Z : TangentSpace (𝓡 n) (c x t)) :
    let D := F.connection t
    let S := afv F c t x
    let H := adK F c t x
    let A := ajm F c t x + abB F c t x
    (F.metric t).inner (c x t)
      (adf D (fun r => c x r)
        (fun r => adK F c r x) t) Z =
      (F.metric t).inner (c x t) (abb F c 2 t x) Z +
      2 * A * (F.metric t).inner (c x t) H Z +
      ab4 F c t
        (fun y => ajm F c t y + abB F c t y) x *
        (F.metric t).inner (c x t) S Z +
      D.jW (c x t) H S Z S -
      2 * D.j7 D.v9 (c x t) ![S, S, Z] +
      D.j7 D.v9 (c x t) ![Z, S, S] := by
  let D := F.connection t
  let S : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => afv F c z.2 z.1
  let H : (y : ℝ) → TangentSpace (𝓡 n) (c y t) :=
    fun y => adK F c t y
  let B : (y : ℝ) → TangentSpace (𝓡 n) (c y t) :=
    fun y => arh F c t (adK F c t) y
  let A : ℝ × ℝ → ℝ := fun z =>
    ajm F c z.2 z.1 + abB F c z.2 z.1
  let v := oc F c t x
  have hv : v ≠ 0 := (aDl F c hc (Ioo_subset_Icc_self ht) x).ne'
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have oD : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun y : ℝ => (y, t)) x :=
    (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
  have dO7 := czy F c hc
  have hS : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨c y t, S (y, t)⟩ : TangentBundle (𝓡 n) M)) x := by
    exact ((dO7.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp x oD
  have fIF := h3j F c hc
    (fun z => adK F c z.2 z.1) (dlO F c hc)
  have hB : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨c y t, B y⟩ : TangentBundle (𝓡 n) M)) x := by
    exact ((fIF.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp x oD
  have hA : DifferentiableAt ℝ (fun y => A (y, t)) x := by
    have h3k : ContDiffAt ℝ ∞ A (x, t) :=
      (czi F c hc).contDiffAt (hopen.mem_nhds hmem)
    have k0V : DifferentiableAt ℝ (fun y : ℝ => (y, t)) x :=
      differentiableAt_id.prodMk (differentiableAt_const t)
    exact (h3k.differentiableAt (by simp)).comp x k0V
  have hAS : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨c y t, A (y, t) • S (y, t)⟩ : TangentBundle (𝓡 n) M)) x := by
    rw [mdifferentiableAt_totalSpace] at hS ⊢
    refine ⟨hS.1, ?_⟩
    let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (c x t)
    have iJ : ∀ᶠ y in 𝓝 x, c y t ∈ e.baseSet :=
      hS.1.continuousAt (e.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (c x t)))
    apply (hA.mdifferentiableAt.smul hS.2).congr_of_eventuallyEq
    filter_upwards [iJ] with y hy
    change (e ⟨c y t, A (y, t) • S (y, t)⟩).2 =
      A (y, t) • (e ⟨c y t, S (y, t)⟩).2
    simpa only [e.continuousLinearMapAt_apply_of_mem ℝ hy] using
      (e.continuousLinearMapAt ℝ (c y t)).map_smul (A (y, t)) (S (y, t))
  have hunit (y : ℝ) :
      adf D (fun r => c y r)
        (fun r => S (y, r)) t = B y + A (y, t) • S (y, t) :=
    k0W F c hc ht y
  have hDx :
      adf D (fun y => c y t)
        (fun y => adf D (fun r => c y r)
          (fun r => S (y, r)) t) x =
      adf D (fun y => c y t) B x +
        deriv (fun y => A (y, t)) x • S (x, t) +
        A (x, t) • adf D (fun y => c y t)
          (fun y => S (y, t)) x := by
    calc
      _ = adf D (fun y => c y t)
          (fun y => B y + A (y, t) • S (y, t)) x :=
        bsN D
          (Y := fun y => adf D (fun r => c y r)
            (fun r => S (y, r)) t)
          (Z := fun y => B y + A (y, t) • S (y, t))
          (Eventually.of_forall hunit)
      _ = _ := by
        rw [jo5 D hB hAS, dy2 D hA.hasDerivAt hS]
        abel
  have h3m : adf D (fun y => c y t) B x =
      v • abb F c 2 t x := by
    dsimp only [abb, arh, B, v]
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have h3n : adf D (fun y => c y t)
      (fun y => S (y, t)) x = v • H x := by
    dsimp only [H, adK, arh, S, v]
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hcomm := h2N F c hc S dO7 ht x Z
  have aiA : (F.metric t).inner (c x t)
      (arh F c t (fun y =>
        adf D (fun r => c y r)
          (fun r => S (y, r)) t) x) Z =
      (F.metric t).inner (c x t) (abb F c 2 t x) Z +
      ab4 F c t (fun y => A (y, t)) x *
        (F.metric t).inner (c x t) (S (x, t)) Z +
      A (x, t) * (F.metric t).inner (c x t) (H x) Z := by
    rw [arh, hDx, h3m, h3n]
    simp only [smul_add, map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    change v⁻¹ * (v * _) + v⁻¹ * (deriv (fun y => A (y, t)) x * _) +
      v⁻¹ * (A (x, t) * (v * _)) = _
    dsimp only [ab4, v]
    field_simp [show oc F c t x ≠ 0 from hv]
  dsimp only at hcomm ⊢
  rw [aiA] at hcomm
  change (F.metric t).inner (c x t)
      (adf D (fun r => c x r)
        (fun r => adK F c r x) t) Z = _ at hcomm
  change (F.metric t).inner (c x t)
      (adf D (fun r => c x r)
        (fun r => adK F c r x) t) Z = _
  convert hcomm using 1
  dsimp only [D, S, H, A, adK]
  ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem h2J [T2Space M]
    {g : RiemannianMetric n M} (D : aO g) (c : ℝ → ℝ → M)
    (Y : (z : ℝ × ℝ) → Qf (𝓡 n) (c z.1 z.2))
    {Omega : Set (ℝ × ℝ)} (aoV : IsOpen Omega)
    (hc : Qr 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun z : ℝ × ℝ => c z.1 z.2) Omega)
    (hY : Qr 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, Y z⟩ : Qn (𝓡 n) M)) Omega) :
    Qr 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z : ℝ × ℝ => (⟨c z.1 z.2,
        adf D (fun r => c z.1 r)
          (fun r => Y (z.1, r)) z.2⟩ : Qn (𝓡 n) M)) Omega := by
  intro z0 hz0
  let E := Qa ℝ (Fin n)
  let : Ql (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qs ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let : Ql (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qs ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let p := c z0.1 z0.2
  let e := chartAt E p
  let U := Omega ∩ (fun z : ℝ × ℝ => c z.1 z.2) ⁻¹' e.source
  have hU : IsOpen U := hc.continuousOn.isOpen_inter_preimage aoV e.open_source
  have hbase : p ∈ e.source := mem_chart_source E p
  have hzU : z0 ∈ U := ⟨hz0, hbase⟩
  have he : Qr (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart
  have hi : Qr (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  let q : ℝ × ℝ → E := fun z => e (c z.1 z.2)
  let W : ℝ × ℝ → E := fun z => mfderiv (𝓡 n) (𝓡 n) e (c z.1 z.2) (Y z)
  let Gamma : E → E →L[ℝ] E →L[ℝ] E := M04.axl D e
  let V : ℝ × ℝ → E := fun z => M08.apJ W z +
    Gamma (q z) (M08.apJ q z) (W z)
  let A := fun z : ℝ × ℝ => adf D
    (fun r => c z.1 r) (fun r => Y (z.1, r)) z.2
  have hq : Qp ℝ ∞ q U :=
    (he.comp (hc.mono inter_subset_left) (fun z hz => hz.2)).contDiffOn
  have hW : Qp ℝ ∞ W U := by
    have h := (Proofs.M09.cP9 p).comp
      (hY.mono inter_subset_left) (fun z hz => hz.2)
    exact h.contDiffOn.snd
  have ahj : Qp ℝ ∞ Gamma e.target := M04.d5L D he hi
  have hcoeff : Qp ℝ ∞ (fun z : ℝ × ℝ => Gamma (q z)) U :=
    ahj.comp hq (fun z hz => e.map_source hz.2)
  have hV : Qp ℝ ∞ V U :=
    (M08.b5a hU W hW).add
      ((hcoeff.clm_apply (M08.b5a hU q hq)).clm_apply hW)
  have aae (z : ℝ × ℝ) (hz : z ∈ U) :
      mfderiv (𝓡 n) (𝓡 n) e (c z.1 z.2) (A z) = V z := by
    have sO : Qi 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun r : ℝ => (z.1, r)) z.2 :=
      ((differentiableAt_const z.1).prodMk differentiableAt_id).mdifferentiableAt
    have aak : Qi 𝓘(ℝ, ℝ) (𝓡 n) (fun r => c z.1 r) z.2 := by
      simpa only [Function.comp_def] using
        ((hc.contMDiffAt (aoV.mem_nhds hz.1)).mdifferentiableAt (by simp)).comp z.2 sO
    let B := (fun r : ℝ => (z.1, r)) ⁻¹' U
    have hB : IsOpen B := hU.preimage (continuous_const.prodMk continuous_id)
    have hcongr := bsN D (γ := fun r => c z.1 r)
      (Y := fun r => Y (z.1, r))
      (Z := fun r => Proofs.M09.aaf p (W (z.1, r)) (c z.1 r))
      (x := z.2) (by
        filter_upwards [hB.mem_nhds hz] with r hr
        exact (Proofs.M09.bms p _ _ hr.2).symm)
    change mfderiv (𝓡 n) (𝓡 n) e (c z.1 z.2)
      (adf D (fun r => c z.1 r)
        (fun r => Y (z.1, r)) z.2) = _
    rw [hcongr, fIH D p
      (gamma := fun r => c z.1 r) (x := z.2) aak hz.2 hB hz
      (fun r => W (z.1, r))
      (hW.comp (contDiffOn_const.prodMk contDiffOn_id) (fun r hr => hr))]
    rw [(M08.bCn W
      ((hW.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))).deriv]
    have aev := Proofs.M09.bOK p
      (fun r => c z.1 r) z.2 (M08.apJ q z) hz.2 aak
      (M08.bCn q
        ((hq.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)))
    rw [← aev]
    erw [M04.cZC he hi hz.2]
    rfl
  have zW := (Proofs.M09.gsq p).comp
    (hq.prodMk hV).contMDiffOn (fun z hz => ⟨e.map_source hz.2, mem_univ _⟩)
  have adD : Qr 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, A z⟩ : Qn (𝓡 n) M)) U := by
    apply zW.congr
    intro z hz
    change (⟨c z.1 z.2, A z⟩ : TangentBundle (𝓡 n) M) =
      Proofs.M09.dO8 p (q z, V z)
    rw [← aae z hz]
    exact (Proofs.M09.eLQ p
      (⟨c z.1 z.2, A z⟩ : Qn (𝓡 n) M) hz.2).symm
  exact (adD.contMDiffAt (hU.mem_nhds hzU)).contMDiffWithinAt
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
theorem epA
    (F : bY n M (Icc a b)) (hcompact : Qm (univ : Set M)) :
    ∃ K : ℝ, 0 ≤ K ∧ awg F K K K ∧
      (∀ t ∈ Icc a b, ∀ p : M, ∀ v : Fin 5 → Qf (𝓡 n) p,
        (∀ i, (F.metric t).cV p (v i) ≤ 1) →
          |(F.connection t).j7
            (F.connection t).wX p v| ≤ K) ∧
      (∀ t ∈ Icc a b, ∀ p : M, ∀ v : Fin 4 → Qf (𝓡 n) p,
        (∀ i, (F.metric t).cV p (v i) ≤ 1) →
          |(F.connection t).j7
            ((F.connection t).j7
              (F.connection t).v9) p v| ≤ K) := by
  obtain ⟨K0, K1, K2, ⟨h0, h1, h2⟩, hbounds⟩ := oY.jqo F hcompact
  obtain ⟨K3, h3, hR⟩ := oY.dlN F hcompact
    (fun t => (F.connection t).j7 (F.connection t).wX)
    (fun t => M04.aBA (F.connection t)
      (M04.isSmoothCovariantTensor_riemannEvaluation (F.connection t)))
    (fun U hU X hX => M04.fHR F
      (fun t => M04.isSmoothCovariantTensor_riemannEvaluation (F.connection t))
      (fun V hV Y hY => M04.epW F hV Y hY) hU hX)
  obtain ⟨K4, h4, m5⟩ := oY.dlN F hcompact
    (fun t => (F.connection t).j7
      ((F.connection t).j7 (F.connection t).v9))
    (fun t => M04.aBA (F.connection t)
      (M04.aBA (F.connection t)
        (M04.isSmoothCovariantTensor_ricciEvaluation (F.connection t))))
    (fun U hU X hX => M04.fHR F
      (fun t => M04.aBA (F.connection t)
        (M04.isSmoothCovariantTensor_ricciEvaluation (F.connection t)))
      (fun V hV Y hY => M04.fHR F
        (fun t => M04.isSmoothCovariantTensor_ricciEvaluation (F.connection t))
        (fun W hW Z hZ => M04.contMDiffOn_flow_ricciEvaluation F hW hZ) hV hY) hU hX)
  let K := K0 + K1 + K2 + K3 + K4
  have hK0 : K0 ≤ K := by dsimp only [K]; linarith
  have hK1 : K1 ≤ K := by dsimp only [K]; linarith
  have hK2 : K2 ≤ K := by dsimp only [K]; linarith
  have hK3 : K3 ≤ K := by dsimp only [K]; linarith
  have hK4 : K4 ≤ K := by dsimp only [K]; linarith
  refine ⟨K, by dsimp only [K]; positivity, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro t ht p v hv
      exact (hbounds.cPK t ht p v hv).trans hK0
    · intro t ht p v hv
      exact (hbounds.e4_derivative t ht p v hv).trans hK1
    · intro t ht p v w hv hw
      exact (hbounds.e4 t ht p v w hv hw).trans hK2
  · intro t ht p v hv
    exact (hR t ht p v hv).trans hK3
  · intro t ht p v hv
    exact (m5 t ht p v hv).trans hK4
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem k0Y (hc : aeE F c)
    (alpha beta : ℝ) :
    Qh (fun t => akH F c t alpha beta) (Set.Icc a b) :=
  (bdE F c hc).epT alpha beta
theorem gsx (hc : aeE F c)
    {alpha beta : ℝ} (hab : alpha ≤ beta)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    Qk (fun s => akH F c s alpha beta)
      (-(∫ x in alpha..beta,
        (abB F c t x + ajm F c t x) *
          oc F c t x)) t := by
  obtain rfl | hab := hab.eq_or_lt
  · simpa only [akH, intervalIntegral.integral_same, neg_zero] using
      (hasDerivAt_const t (0 : ℝ))
  let V := fun z : ℝ × ℝ => oc F c z.2 z.1
  have hV : Qp ℝ ∞ V (Set.Icc alpha beta ×ˢ Set.Ioo a b) :=
    (bqj F c hc).mono
      (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)
  have hd := M08.dzE hab isOpen_Ioo V hV ht
  apply hd.congr_deriv
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Set.Icc alpha beta := by
    simpa only [Set.uIcc_of_le hab.le] using hx
  have heq := (M08.czC isOpen_Ioo V hV hx' ht).unique
    (czh F c hc ht x)
  dsimp only
  rw [heq]
  ring
theorem tPa (hc : aeE F c)
    {K0 K1 K2 : ℝ} (af6 : awg F K0 K1 K2)
    {alpha beta : ℝ} (hab : alpha ≤ beta)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    deriv (fun s => akH F c s alpha beta) t ≤ ∫ x in alpha..beta,
      (K2 - abB F c t x) * oc F c t x := by
  have hclosed := Set.Ioo_subset_Icc_self ht
  have hV : Qj (oc F c t) :=
    (bdE F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨Set.mem_univ _, hclosed⟩)
  have hK : Qj (abB F c t) :=
    (c8X F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨Set.mem_univ _, hclosed⟩)
  rw [(gsx F c hc hab ht).deriv, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_mono hab
    ((k1J F c hc ht).neg.intervalIntegrable _ _)
    (((continuous_const.sub hK).mul hV).intervalIntegrable _ _)
  intro x
  have hunit := (bxQ F c hc hclosed x).le
  have m5 : -K2 ≤ ajm F c t x :=
    (abs_le.mp (af6.e4 t hclosed (c x t)
      (afv F c t x) (afv F c t x) hunit hunit)).1
  calc
    -((abB F c t x + ajm F c t x) *
        oc F c t x) =
      (-abB F c t x - ajm F c t x) *
        oc F c t x := by ring
    _ ≤ (K2 - abB F c t x) * oc F c t x :=
      mul_le_mul_of_nonneg_right (by linarith) (aPJ F c t x)
theorem tPb (hc : aeE F c)
    {K0 K1 K2 : ℝ} (af6 : awg F K0 K1 K2)
    {alpha beta : ℝ} (hab : alpha ≤ beta)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    deriv (fun s => akH F c s alpha beta) t ≤
      K2 * akH F c t alpha beta := by
  have hclosed := Set.Ioo_subset_Icc_self ht
  have hV : Qj (oc F c t) :=
    (bdE F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨Set.mem_univ _, hclosed⟩)
  have hK : Qj (abB F c t) :=
    (c8X F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨Set.mem_univ _, hclosed⟩)
  calc
    deriv (fun s => akH F c s alpha beta) t ≤ ∫ x in alpha..beta,
        (K2 - abB F c t x) * oc F c t x :=
      tPa F c hc af6 hab ht
    _ ≤ ∫ x in alpha..beta, K2 * oc F c t x := by
      apply intervalIntegral.integral_mono hab
        (((continuous_const.sub hK).mul hV).intervalIntegrable _ _)
        ((hV.const_mul K2).intervalIntegrable _ _)
      intro x
      exact mul_le_mul_of_nonneg_right
        (sub_le_self _ (bOJ F c t x)) (aPJ F c t x)
    _ = K2 * akH F c t alpha beta := intervalIntegral.integral_const_mul _ _
theorem jro (hc : aeE F c)
    {K0 K1 K2 : ℝ} (af6 : awg F K0 K1 K2)
    {alpha beta : ℝ} (hab : alpha ≤ beta)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    akH F c t alpha beta ≤
      akH F c s alpha beta * Real.exp (K2 * (t - s)) :=
  Poincare.acI.jqI
    (k0Y F c hc alpha beta)
    (fun _ hr => (gsx F c hc hab hr).differentiableAt.hasDerivAt)
    (fun _ hr => tPb F c hc af6 hab hr) hs ht hst
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem tOI
    (g : RiemannianMetric n M) (D : aO g)
    {circumference : ℝ} (C : a37 circumference)
    (P : bqh C n M)
    (G : RiemannianMetric (n + 1) P.Point) (DG : aO G)
    (hG : ∀ (q : P.Point) (V W : Qf (𝓡 (n + 1)) q),
      G.inner q V W = g.inner q.1 (P.split q V).1 (P.split q W).1 +
        C.abN.inner q.2 (P.split q V).2 (P.split q W).2)
    {k : ℕ} (T : r6 n M k)
    (U : r6 (n + 1) P.Point k)
    (hT : vX T) (hU : vX U)
    (aAx : ∀ (q : P.Point) (v : Fin k → Qf (𝓡 (n + 1)) q),
      U q v = T q.1 (fun j => (P.split q (v j)).1))
    (q : P.Point) (v : Fin (k + 1) → Qf (𝓡 (n + 1)) q) :
    DG.j7 U q v =
      D.j7 T q.1 (fun j => (P.split q (v j)).1) := by
  classical
  let := P.chartedSpace
  let E := Qa ℝ (Fin n)
  let p := q.1
  let X := fun u : E => PoincareMT.Proofs.M09.aaf p u
  let B := fun (u : E) (r : ℝ) => P.aHO p u r
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  have hfst : Qv (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.Point → M) :=
    contMDiff_fst.comp P.aI7
  have hopen : IsOpen {y : P.Point | y.1 ∈ (chartAt E p).source} :=
    (chartAt E p).open_source.preimage hfst.continuous
  have hX (u : E) : Qr (𝓡 n) (𝓡 n).tangent ∞ (T% (X u))
      (chartAt E p).source := PoincareMT.Proofs.M09.biP p u
  have hB (u : E) (r : ℝ) : Qr (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      (T% (B u r)) {y : P.Point | y.1 ∈ (chartAt E p).source} :=
    P.c9p p u r
  have hconn (u w : E) (r s : ℝ) :
      P.split q (DG.connection (B w s) q (B u r q)) =
        (D.connection (X w) p (X u p), 0) :=
    fHI g D C P G DG hG p u w r s q hp
  have oA (u : Fin (k + 1) → E) (r : Fin (k + 1) → ℝ) :
      DG.j7 U q (fun j => B (u j) (r j) q) =
        D.j7 T p (fun j => X (u j) p) := by
    have hd :
        mvfderiv (𝓡 (n + 1))
          (fun y => U y (fun j => B (u j.succ) (r j.succ) y)) q (B (u 0) (r 0) q) =
        mvfderiv (𝓡 n) (fun y => T y (fun j => X (u j.succ) y)) p (X (u 0) p) := by
      let f : M → ℝ := fun y => T y (fun j => X (u j.succ) y)
      have hf : Qi (𝓡 n) 𝓘(ℝ, ℝ) f p :=
        ((hT.2 (chartAt E p).source (chartAt E p).open_source
          (fun j => X (u j.succ)) (fun j => hX (u j.succ))).contMDiffAt
            ((chartAt E p).open_source.mem_nhds hp)).mdifferentiableAt (by simp)
      have heq : (fun y => U y (fun j => B (u j.succ) (r j.succ) y)) =
          f ∘ (Prod.fst : P.Point → M) := by
        funext y
        rw [aAx]
        apply congrArg (T y.1)
        funext j
        exact congrArg Prod.fst (P.bor p (u j.succ) (r j.succ) y)
      rw [heq]
      have hc := mvfderiv_comp_apply (f := (Prod.fst : P.Point → M)) (g := f) q hf
        (hfst.mdifferentiableAt (by simp)) (B (u 0) (r 0) q)
      rw [hc, ← P.bmo]
      change mvfderiv (𝓡 n) f p (P.split q (P.aHO p (u 0) (r 0) q)).1 = _
      rw [P.bor]
    have bHJ (i : Fin k) :
        U q (Function.update (fun j => B (u j.succ) (r j.succ) q) i
          (DG.connection (B (u i.succ) (r i.succ)) q (B (u 0) (r 0) q))) =
        T p (Function.update (fun j => X (u j.succ) p) i
          (D.connection (X (u i.succ)) p (X (u 0) p))) := by
      rw [aAx]
      apply congrArg (T p)
      funext j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        exact congrArg Prod.fst (hconn (u 0) (u i.succ) (r 0) (r i.succ))
      · simp only [Function.update_of_ne hj]
        exact congrArg Prod.fst (P.bor p (u j.succ) (r j.succ) q)
    have h := M04.bWh DG hU hopen
      (X := fun j => B (u j) (r j)) (fun j => hB (u j) (r j)) hp
    have hs := M04.bWh D hT
      (chartAt E p).open_source (X := fun j => X (u j)) (fun j => hX (u j)) hp
    simp only [M04.aHm] at h hs
    rw [hd] at h
    have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
      bHJ i)
    rw [hsum] at h
    exact h.symm.trans hs
  have d5Q (j : Fin (k + 1)) : ∃ (u : E) (r : ℝ), B u r q = v j :=
    P.dy7 p q hp (v j)
  choose u r hu using d5Q
  have hv : v = (fun j => B (u j) (r j) q) := funext fun j => (hu j).symm
  rw [hv]
  have hsplit : (fun j => (P.split q (B (u j) (r j) q)).1) =
      (fun j => X (u j) p) := by
    funext j
    exact congrArg Prod.fst (P.bor p (u j) (r j) q)
  rw [hsplit]
  exact oA u r
theorem oku
    (g : RiemannianMetric n M) (D : aO g)
    {circumference : ℝ} (C : a37 circumference)
    (P : bqh C n M)
    (G : RiemannianMetric (n + 1) P.Point) (DG : aO G)
    (hG : ∀ (q : P.Point) (V W : Qf (𝓡 (n + 1)) q),
      G.inner q V W = g.inner q.1 (P.split q V).1 (P.split q W).1 +
        C.abN.inner q.2 (P.split q V).2 (P.split q W).2)
    {k : ℕ} (T : r6 n M k)
    (U : r6 (n + 1) P.Point k)
    (hT : vX T) (hU : vX U)
    (aAx : ∀ (q : P.Point) (v : Fin k → Qf (𝓡 (n + 1)) q),
      U q v = T q.1 (fun j => (P.split q (v j)).1))
    (m : ℕ) (q : P.Point) (v : Fin (k + m) → Qf (𝓡 (n + 1)) q) :
    DG.aaC U m q v =
      D.aaC T m q.1 (fun j => (P.split q (v j)).1) := by
  have czE (j : ℕ) : vX (D.aaC T j) := by
    induction j with
    | zero => exact hT
    | succ j ih => exact M04.aBA D ih
  have tOJ (j : ℕ) : vX (DG.aaC U j) := by
    induction j with
    | zero => exact hU
    | succ j ih => exact M04.aBA DG ih
  revert q v
  induction m with
  | zero => exact aAx
  | succ m ih =>
    exact tOI g D C P G DG hG
      (D.aaC T m) (DG.aaC U m)
      (czE m) (tOJ m) ih
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.u9
open Proofs.M09
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem kY9 (p : M) (v : ℝ → E) (U : Set ℝ)
    (hv : Qp ℝ 1 v U) :
    Qr ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) 1
      (fun z : ℝ × M => Bundle.TotalSpace.mk' E z.2 (aaf p (v z.1) z.2))
      (U ×ˢ (chartAt E p).source) := by
  have hp : Qr ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) 1
      (fun z : ℝ × M => ((chartAt E p) z.2, v z.1)) (U ×ˢ (chartAt E p).source) :=
    (contMDiffOn_chart.comp contMDiff_snd.contMDiffOn (fun z hz => hz.2)).prodMk
      (hv.contMDiffOn.comp contMDiff_fst.contMDiffOn (fun z hz => hz.1))
  have htv : Qr ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) 1
      (fun z : ℝ × M => (⟨(chartAt E p) z.2, v z.1⟩ : Qn (𝓡 n) E))
      (U ×ˢ (chartAt E p).source) := by
    have oq : Qv ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) 1
        (fun q : E × E => (⟨q.1, q.2⟩ : Qn (𝓡 n) E)) := by
      convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 n) (n := 1)) using 1
      rw [chartedSpaceSelf_prod]
      rfl
    exact oq.comp_contMDiffOn hp
  have hc : Qr (𝓡 n) (𝓡 n) 2 (chartAt E p).symm (chartAt E p).target :=
    contMDiffOn_chart_symm
  have ht := hc.contMDiffOn_tangentMapWithin (m := 1) (by norm_num)
    (chartAt E p).open_target.uniqueMDiffOn
  have h := ht.comp htv (fun z hz => (chartAt E p).map_source hz.2)
  apply h.congr
  intro z hz
  change Bundle.TotalSpace.mk' E z.2 (aaf p (v z.1) z.2) =
    Bundle.TotalSpace.mk' E ((chartAt E p).symm ((chartAt E p) z.2))
      (mfderivWithin (𝓡 n) (𝓡 n) (chartAt E p).symm (chartAt E p).target
        ((chartAt E p) z.2) (v z.1))
  rw [mfderivWithin_of_isOpen (chartAt E p).open_target ((chartAt E p).map_source hz.2)]
  have heq := aUn p (v z.1) ((chartAt E p) z.2)
    ((chartAt E p).map_source hz.2)
  rw [(chartAt E p).left_inv hz.2] at heq ⊢
  exact congrArg (Bundle.TotalSpace.mk' E z.2) heq
theorem grL {g : RiemannianMetric n M}
    (D : aO g) (p : M) {gamma : ℝ → M} {x : ℝ}
    (kN : Qi 𝓘(ℝ, ℝ) (𝓡 n) gamma x)
    (hsource : gamma x ∈ (chartAt E p).source)
    {U : Set ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (v : ℝ → E) (hv : Qp ℝ 1 v U) :
    adf D gamma
        (fun r => aaf p (v r) (gamma r)) x =
      aaf p (deriv v x) (gamma x) +
        D.connection (aaf p (v x)) (gamma x) (jV gamma x) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let W := fun r q => aaf p (v r) q
  have hW : Qi ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n))
      (fun z : ℝ × M => (⟨z.2, W z.1 z.2⟩ : Qn (𝓡 n) M)) (x, gamma x) :=
    ((kY9 p v U hv).contMDiffAt
      (prod_mem_nhds (hU.mem_nhds hx)
        ((chartAt E p).open_source.mem_nhds hsource))).mdifferentiableAt (by simp)
  let L := (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) (gamma x)).inverse
  have htime : Qk (fun r => W r (gamma x))
      (aaf p (deriv v x) (gamma x)) x :=
    L.hasFDerivAt.comp_hasDerivAt x
      (((hv x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have heq := (oY.jpe W (gamma x) x hW).unique htime
  rw [oY.jpf D kN W hW, heq]
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tFI
    (F : bY n M (Icc a b))
    {Z : Type v} [Qb Z] {A : Set Z}
    {tau : Z → ℝ} {q : Z → M}
    (Y : (z : Z) → Qf (𝓡 n) (q z))
    (aC3 : Qh tau A) (aLS : MapsTo tau A (Icc a b))
    (hq : Qh q A)
    (hY : Qh
      (fun z => (⟨q z, Y z⟩ : Qn (𝓡 n) M)) A)
    (fGu : ∀ z ∈ A, Y z ≠ 0) :
    Qh (fun z => (F.connection (tau z)).e4 (q z) (Y z) (Y z) /
      (F.metric (tau z)).inner (q z) (Y z) (Y z)) A := by
  intro z0 hz0
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qf (𝓡 n)) (q z0)
  let w : Z → E := fun z => (e ⟨q z, Y z⟩).2
  let A' := A ∩ q ⁻¹' e.baseSet
  have hbase : q z0 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (q z0)
  have hz0' : z0 ∈ A' := ⟨hz0, hbase⟩
  have hw : ContinuousWithinAt w A z0 := by
    exact ((FiberBundle.continuousWithinAt_totalSpace E _).mp (hY z0 hz0)).2
  have aMW (z : Z) (hz : q z ∈ e.baseSet) :
      e.symmL ℝ (q z) (w z) = Y z := by
    dsimp only [w]
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hz]
    exact e.symmL_continuousLinearMapAt hz (Y z)
  have c8v (z : Z) (hz : z ∈ A') : w z ≠ 0 := by
    intro hzero
    have h := aMW z hz.2
    rw [hzero, map_zero] at h
    exact fGu z hz.1 h.symm
  let P : Z → (ℝ × M) × E := fun z => ((tau z, q z), w z)
  have hP : ContinuousWithinAt P A z0 :=
    ((aC3 z0 hz0).prodMk (hq z0 hz0)).prodMk hw
  have hmaps : MapsTo P A' ((Icc a b ×ˢ e.baseSet) ×ˢ {v : E | v ≠ 0}) :=
    fun z hz => ⟨⟨aLS hz.1, hz.2⟩, c8v z hz⟩
  have hR := M04.kYh F (q z0)
  have hcomp := (hR (P z0) (hmaps hz0')).comp (hP.mono inter_subset_left) hmaps
  have hlocal : ContinuousWithinAt
      (fun z => (F.connection (tau z)).e4 (q z) (Y z) (Y z) /
        (F.metric (tau z)).inner (q z) (Y z) (Y z)) A' z0 := by
    apply hcomp.congr_of_mem _ hz0'
    intro z hz
    change (F.connection (tau z)).e4 (q z) (Y z) (Y z) /
        (F.metric (tau z)).inner (q z) (Y z) (Y z) =
      (F.connection (tau z)).e4 (q z) (e.symmL ℝ (q z) (w z))
          (e.symmL ℝ (q z) (w z)) /
        (F.metric (tau z)).inner (q z) (e.symmL ℝ (q z) (w z))
          (e.symmL ℝ (q z) (w z))
    rw [aMW z hz.2]
  have iJ : A' ∈ 𝓝[A] z0 := by
    have hpre : q ⁻¹' e.baseSet ∈ 𝓝[A] z0 :=
      (hq z0 hz0) (e.open_baseSet.mem_nhds hbase)
    filter_upwards [self_mem_nhdsWithin (s := A) (a := z0), hpre] with z hz hqz
    exact ⟨hz, hqz⟩
  exact hlocal.mono_of_mem_nhdsWithin iJ
theorem jpK
    (F : bY n M (Icc a b)) {c : ℝ → ℝ → M} {J : Set ℝ}
    (hc : akG F c J) :
    Qh (fun z : ℝ × ℝ => oc F c z.2 z.1) (univ ×ˢ J) ∧
      Qh (fun z : ℝ × ℝ =>
        ajm F c z.2 z.1 + abB F c z.2 z.1)
        (univ ×ˢ J) := by
  have hpair (Y Z : (z : ℝ × ℝ) → Qf (𝓡 n) (c z.1 z.2))
      (hY : Qh (fun z => (⟨c z.1 z.2, Y z⟩ :
        Qn (𝓡 n) M)) (univ ×ˢ J))
      (hZ : Qh (fun z => (⟨c z.1 z.2, Z z⟩ :
        Qn (𝓡 n) M)) (univ ×ˢ J)) :
      Qh (fun z : ℝ × ℝ =>
        (F.metric z.2).inner (c z.1 z.2) (Y z) (Z z)) (univ ×ˢ J) := by
    have hg := F.smooth.continuousOn.comp
      (continuous_snd.continuousOn.prodMk hc.continuous)
      (fun z hz => ⟨hc.aIH hz.2, mem_univ _⟩)
    intro z hz
    have hp : ContinuousWithinAt
        (fun w : ℝ × ℝ => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
          (c w.1 w.2) ((F.metric w.2).inner (c w.1 w.2) (Y w) (Z w)))
        (univ ×ˢ J) z :=
      (hg z hz).clm_bundle_apply₂ (hY z hz) (hZ z hz)
    exact ((FiberBundle.continuousWithinAt_totalSpace ℝ _).mp hp).2
  have hv : Qh (fun z : ℝ × ℝ => oc F c z.2 z.1) (univ ×ˢ J) :=
    (hpair _ _ hc.bbX hc.bbX).sqrt
  have hk : Qh (fun z : ℝ × ℝ => abB F c z.2 z.1)
      (univ ×ˢ J) := hpair _ _ hc.bdC hc.bdC
  have hR := tFI F (A := univ ×ˢ J)
    (tau := Prod.snd) (q := fun z : ℝ × ℝ => c z.1 z.2)
    (fun z : ℝ × ℝ => jV (n := n) (fun y => c y z.2) z.1)
    continuous_snd.continuousOn (fun _ hz => hc.aIH hz.2)
    hc.continuous hc.bbX (fun z hz => hc.immersed z.2 hz.2 z.1)
  have m5 : Qh (fun z : ℝ × ℝ => ajm F c z.2 z.1)
      (univ ×ˢ J) := by
    apply hR.congr
    intro z hz
    let X := jV (n := n) (fun y => c y z.2) z.1
    let S := afv F c z.2 z.1
    let v := oc F c z.2 z.1
    have alA : 0 < v :=
      Real.sqrt_pos.mpr ((F.metric z.2).pos _ _ (hc.immersed z.2 hz.2 z.1))
    have hX : X = v • S := by
      symm
      change v • (v⁻¹ • X) = X
      rw [smul_smul, mul_inv_cancel₀ alA.ne', one_smul]
    obtain ⟨A, hA⟩ :=
      (M04.isSmoothCovariantTensor_ricciEvaluation (F.connection z.2)).1 (c z.1 z.2)
    have jg := A.map_smul_univ (fun _ : Fin 2 => v) (fun _ : Fin 2 => S)
    rw [← hA, ← hA] at jg
    have tFJ : (F.connection z.2).e4 (c z.1 z.2) X X =
        v ^ 2 * ajm F c z.2 z.1 := by
      rw [hX]
      simpa only [aO.v9, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, ajm, S] using jg
    change ajm F c z.2 z.1 =
      (F.connection z.2).e4 (c z.1 z.2) X X / (F.metric z.2).inner (c z.1 z.2) X X
    rw [tFJ, ← oY.cr6 F c z.2 z.1]
    change _ = v ^ 2 * _ / v ^ 2
    field_simp [alA.ne']
  exact ⟨hv, m5.add hk⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem hWk
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M) (hab : a < b)
    (hc : aeE F c) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e) :
    let H : ℝ → ℝ → W := fun t x =>
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x)
    (∀ t ∈ Icc a b, Function.Periodic (H t) c9) ∧
    ContinuousOn (fun z : ℝ × ℝ => H z.2 z.1) (univ ×ˢ Icc a b) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => H z.2 z.1) (univ ×ˢ Ioo a b) := by
  dsimp only
  let H : ℝ → ℝ → W := fun t x =>
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x)
  have hpush : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, W) ∞
      (fun p : TangentBundle (𝓡 n) M => (mfderiv (𝓡 n) 𝓘(ℝ, W) e p.1 p.2 : W)) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := ∞) W 𝓘(ℝ, W)).comp
      (he.contMDiff_tangentMap (by simp))
  have hclosed : ContinuousOn (fun z : ℝ × ℝ => H z.2 z.1) (univ ×ˢ Icc a b) :=
    hpush.continuous.comp_continuousOn hc.bdC
  have hsmooth : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => H z.2 z.1)
      (univ ×ˢ Ioo a b) :=
    (hpush.comp_contMDiffOn (oY.dlO F c hc)).contDiffOn
  have htime (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      HasDerivAt (fun s => e (c x s)) (H t x) t :=
    (epw (b0q hc) he).2 t
      (by simpa only [interior_Icc] using ht) x
  have hper (t : ℝ) (ht : t ∈ Ioo a b) : Function.Periodic (H t) c9 := by
    intro x
    have heq : (fun s => e (c (x + c9) s)) =ᶠ[𝓝 t] (fun s => e (c x s)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [hc.periodic s (Ioo_subset_Icc_self hs) x]
    exact ((htime t ht (x + c9)).congr_of_eventuallyEq heq.symm).unique
      (htime t ht x)
  refine ⟨?_, hclosed, hsmooth⟩
  intro t ht x
  have heq : EqOn (fun s => H s (x + c9)) (fun s => H s x) (Ioo a b) :=
    fun s hs => hper s hs x
  exact heq.of_subset_closure
    (hclosed.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨mem_univ _, hs⟩))
    (hclosed.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨mem_univ _, hs⟩))
    Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne]) ht
theorem jpx
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M) (hab : a < b)
    (hc : aeE F c) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e) :
    let H : ℝ → ℝ → W := fun t x =>
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x)
    ∃ h h₁ h₂ aFr : ℝ → C(AddCircle c9, W),
      ContinuousOn h (Icc a b) ∧ ContinuousOn h₁ (Ioo a b) ∧
      ContinuousOn h₂ (Ioo a b) ∧ ContinuousOn aFr (Ioo a b) ∧
      (∀ t ∈ Icc a b, ∀ x : ℝ, h t (x : AddCircle c9) = H t x) ∧
      (∀ t ∈ Ioo a b, ∀ x : ℝ, h₁ t (x : AddCircle c9) = deriv (H t) x) ∧
      (∀ t ∈ Ioo a b, ∀ x : ℝ,
        h₂ t (x : AddCircle c9) = iteratedDeriv 2 (H t) x) ∧
      (∀ t ∈ Ioo a b, ∀ x : ℝ,
        aFr t (x : AddCircle c9) = deriv (fun r => H r x) t) ∧
      (∀ t ∈ Ioo a b, ∀ x : ℝ,
        HasDerivAt (fun y : ℝ => h t (y : AddCircle c9))
          (h₁ t (x : AddCircle c9)) x) ∧
      (∀ t ∈ Ioo a b, ∀ x : ℝ,
        HasDerivAt (fun y : ℝ => h₁ t (y : AddCircle c9))
          (h₂ t (x : AddCircle c9)) x) ∧
      (∀ t ∈ Ioo a b, ∀ x : ℝ,
        HasDerivAt (fun r => h r (x : AddCircle c9))
          (aFr t (x : AddCircle c9)) t) := by
  classical
  dsimp only
  let H : ℝ × ℝ → W := fun z =>
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (c z.1 z.2) (adK F c z.2 z.1)
  let X := M08.aue H
  let XX := M08.aue X
  let T := M08.apJ H
  let Ω : Set (ℝ × ℝ) := univ ×ˢ Ioo a b
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  obtain ⟨hper, hclosed, hsmooth⟩ := hWk F c hab hc he
  change ContinuousOn H (univ ×ˢ Icc a b) at hclosed
  change ContDiffOn ℝ ∞ H Ω at hsmooth
  have hX : ContDiffOn ℝ ∞ X Ω := M08.b48 hΩ H hsmooth
  have hXX : ContDiffOn ℝ ∞ XX Ω := M08.b48 hΩ X hX
  have hT : ContDiffOn ℝ ∞ T Ω := M08.b5a hΩ H hsmooth
  have hW4 (f : ℝ × ℝ → W) (hf : ContDiffOn ℝ ∞ f Ω)
      (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      HasDerivAt (fun y => f (y, t)) (M08.aue f (x, t)) x := by
    have hd : DifferentiableAt ℝ f (x, t) :=
      (hf.contDiffAt (hΩ.mem_nhds ⟨mem_univ _, ht⟩)).differentiableAt (by simp)
    exact M08.bkj f hd
  have b5b (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      HasDerivAt (fun r => H (x, r)) (T (x, t)) t := by
    have hd : DifferentiableAt ℝ H (x, t) :=
      (hsmooth.contDiffAt (hΩ.mem_nhds ⟨mem_univ _, ht⟩)).differentiableAt (by simp)
    exact M08.bCn H hd
  have bLc (t : ℝ) (ht : t ∈ Ioo a b) :
      (fun x => X (x, t)) = deriv (fun x => H (x, t)) :=
    funext fun x => (hW4 H hsmooth t ht x).deriv.symm
  have tED (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      XX (x, t) = iteratedDeriv 2 (fun y => H (y, t)) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, ← bLc t ht]
    exact (hW4 X hX t ht x).deriv.symm
  have cZn {f : ℝ → W} (hp : Function.Periodic f c9) :
      Function.Periodic (deriv f) c9 := by
    intro x
    rw [← deriv_comp_add_const]
    exact congrArg (fun g : ℝ → W => deriv g x) (funext hp)
  have grr (t : ℝ) (ht : t ∈ Ioo a b) :
      Function.Periodic (fun x => X (x, t)) c9 := by
    rw [bLc t ht]
    exact cZn (hper t (Ioo_subset_Icc_self ht))
  have tEE (t : ℝ) (ht : t ∈ Ioo a b) :
      Function.Periodic (fun x => XX (x, t)) c9 := by
    have heq : (fun x => XX (x, t)) = deriv (fun x => X (x, t)) :=
      funext fun x => (hW4 X hX t ht x).deriv.symm
    rw [heq]
    exact cZn (grr t ht)
  have tEF (t : ℝ) (ht : t ∈ Ioo a b) :
      Function.Periodic (fun x => T (x, t)) c9 := by
    intro x
    have heq : (fun r => H (x + c9, r)) =ᶠ[𝓝 t] (fun r => H (x, r)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact hper r (Ioo_subset_Icc_self hr) x
    exact ((b5b t ht (x + c9)).congr_of_eventuallyEq heq.symm).unique
      (b5b t ht x)
  have descend (J : Set ℝ) (f : ℝ × ℝ → W)
      (hf : ContinuousOn f (univ ×ˢ J))
      (hp : ∀ t ∈ J, Function.Periodic (fun x => f (x, t)) c9) :
      ∃ g : ℝ → C(AddCircle c9, W), ContinuousOn g J ∧
        ∀ t ∈ J, ∀ x : ℝ, g t (x : AddCircle c9) = f (x, t) := by
    let g : ℝ → C(AddCircle c9, W) := fun t => if ht : t ∈ J then
      ⟨(hp t ht).lift,
        (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples c9)).continuous_iff.mpr
          (hf.comp_continuous (continuous_id.prodMk continuous_const)
            (fun x => ⟨mem_univ _, ht⟩))⟩ else 0
    have hg (t : ℝ) (ht : t ∈ J) (x : ℝ) :
        g t (x : AddCircle c9) = f (x, t) := by
      simp only [g, dif_pos ht, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
    refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr ?_, hg⟩
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hquot : IsOpenQuotientMap
        (fun p : J × ℝ => (p.1, (p.2 : AddCircle c9))) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    apply hquot.continuous_comp_iff.mp
    have hcomp : Continuous (fun p : J × ℝ => f (p.2, p.1.1)) :=
      hf.comp_continuous (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
        (fun p => ⟨mem_univ _, p.1.2⟩)
    exact hcomp.congr (fun p => (hg p.1.1 p.1.2 p.2).symm)
  obtain ⟨h, hh, hval⟩ := descend (Icc a b) H hclosed hper
  obtain ⟨h₁, hh₁, kXU⟩ := descend (Ioo a b) X hX.continuousOn grr
  obtain ⟨h₂, hh₂, ofI⟩ := descend (Ioo a b) XX hXX.continuousOn tEE
  obtain ⟨aFr, dOF, ofK⟩ := descend (Ioo a b) T hT.continuousOn tEF
  refine ⟨h, h₁, h₂, aFr, hh, hh₁, hh₂, dOF, hval, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    exact (kXU t ht x).trans (congrFun (bLc t ht) x)
  · intro t ht x
    exact (ofI t ht x).trans (tED t ht x)
  · intro t ht x
    exact (ofK t ht x).trans (b5b t ht x).deriv.symm
  · intro t ht x
    rw [kXU t ht x]
    exact (hW4 H hsmooth t ht x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (hval t (Ioo_subset_Icc_self ht)))
  · intro t ht x
    rw [ofI t ht x]
    exact (hW4 X hX t ht x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (kXU t ht))
  · intro t ht x
    rw [ofK t ht x]
    apply (b5b t ht x).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact hval r (Ioo_subset_Icc_self hr) x
end PoincareMT.u9
end
section
namespace PoincareMT.u9
open amv cfq
variable {iota E : Type*} [Countable iota]
  [Ql E] [Qs ℝ E]
theorem tIP (lambda : iota → NNReal)
    {r : ℝ} (hr : 0 < r) (M : E →L[ℝ] State iota →L[ℝ] State iota)
    (a : State iota → E) (b : State iota → State iota)
    {eps A B : ℝ} (_heps : 0 ≤ eps) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha0 : ‖a 0‖ ≤ eps)
    (ha : ∀ z z', ‖z‖ ≤ r → ‖z'‖ ≤ r → ‖a z - a z'‖ ≤ A * ‖z - z'‖)
    (hb : ∀ z z', ‖z‖ ≤ r → ‖z'‖ ≤ r → ‖b z - b z'‖ ≤ B * ‖z - z'‖)
    (P x y : State iota) :
    let C := fun z => aea lambda (bsU lambda r z)
    ‖(M (a (C x)) (P + x) + b (C x)) - (M (a (C y)) (P + y) + b (C y))‖ ≤
      ‖M‖ * eps * ‖x - y‖ + 2 * ‖M‖ * A *
        (max ‖aea lambda x‖ ‖aea lambda y‖ * ‖x - y‖ +
          ‖aea lambda (x - y)‖ * ‖P + y‖) +
      2 * B * ‖aea lambda (x - y)‖ := by
  let C := fun z => aea lambda (bsU lambda r z)
  have hCr (z) : ‖C z‖ ≤ r := grW lambda hr z
  have hCo (z) : ‖C z‖ ≤ ‖aea lambda z‖ :=
    kZz lambda hr z
  have hCd : ‖C x - C y‖ ≤ 2 * ‖aea lambda (x - y)‖ := by
    simpa only [map_sub] using ohQ lambda hr x y
  have hac : ‖a (C x)‖ ≤ eps + A * ‖aea lambda x‖ := by
    have h := ha (C x) 0 (hCr x) (by simpa using hr.le)
    simp only [sub_zero] at h
    calc
      _ ≤ ‖a (C x) - a 0‖ + ‖a 0‖ := norm_le_norm_sub_add _ _
      _ ≤ A * ‖C x‖ + eps := add_le_add h ha0
      _ ≤ eps + A * ‖aea lambda x‖ := by
        linarith [mul_le_mul_of_nonneg_left (hCo x) hA]
  have had : ‖a (C x) - a (C y)‖ ≤ 2 * A * ‖aea lambda (x - y)‖ := by
    calc
      _ ≤ A * ‖C x - C y‖ := ha _ _ (hCr x) (hCr y)
      _ ≤ A * (2 * ‖aea lambda (x - y)‖) :=
        mul_le_mul_of_nonneg_left hCd hA
      _ = _ := by ring
  have hbd : ‖b (C x) - b (C y)‖ ≤ 2 * B * ‖aea lambda (x - y)‖ := by
    calc
      _ ≤ B * ‖C x - C y‖ := hb _ _ (hCr x) (hCr y)
      _ ≤ B * (2 * ‖aea lambda (x - y)‖) :=
        mul_le_mul_of_nonneg_left hCd hB
      _ = _ := by ring
  have heq : (M (a (C x)) (P + x) + b (C x)) -
      (M (a (C y)) (P + y) + b (C y)) =
      M (a (C x)) (x - y) + M (a (C x) - a (C y)) (P + y) +
        (b (C x) - b (C y)) := by
    simp only [map_sub, map_add, sub_apply]
    abel
  have hm : ‖aea lambda x‖ ≤
      2 * max ‖aea lambda x‖ ‖aea lambda y‖ := by
    have h := le_max_left ‖aea lambda x‖ ‖aea lambda y‖
    linarith [norm_nonneg (aea lambda x)]
  have hm' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (mul_nonneg (norm_nonneg M) hA)) (norm_nonneg (x - y))
  change ‖(M (a (C x)) (P + x) + b (C x)) - (M (a (C y)) (P + y) + b (C y))‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖M (a (C x)) (x - y)‖ + ‖M (a (C x) - a (C y)) (P + y)‖ +
        ‖b (C x) - b (C y)‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖M‖ * ‖a (C x)‖ * ‖x - y‖ +
        ‖M‖ * ‖a (C x) - a (C y)‖ * ‖P + y‖ +
        2 * B * ‖aea lambda (x - y)‖ :=
      add_le_add (add_le_add (M.le_opNorm₂ _ _) (M.le_opNorm₂ _ _)) hbd
    _ ≤ ‖M‖ * (eps + A * ‖aea lambda x‖) * ‖x - y‖ +
        ‖M‖ * (2 * A * ‖aea lambda (x - y)‖) * ‖P + y‖ +
        2 * B * ‖aea lambda (x - y)‖ :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hac (norm_nonneg M))
          (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left had (norm_nonneg M))
          (norm_nonneg _))) le_rfl
    _ ≤ _ := by nlinarith only [hm']
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem RiemannianMetric.ahF.tDK
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J)
    {f : E → M} {y : E} (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f y)
    {t : ℝ} (ht : t ∈ J) :
    ContDiffWithinAt ℝ ∞
      (fun p : ℝ × E => (g p.1).c7 f p.2) (J ×ˢ univ) (t, y) := by
  have hs := Poincare.Gluing.dOx hg hf ht
  have hc := ((contMDiffWithinAt_hom_bundle _).mp hs).2
  simp only [RiemannianMetric.dNh
    (n := n) (M := E) (fun _ _ => rfl)] at hc
  have hid : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × E => (p.1, p.2)) (t, y) :=
    contDiffAt_fst.contMDiffAt.prodMk contDiffAt_snd.contMDiffAt
  convert! (hc.comp (t, y) hid.contMDiffWithinAt (fun _ hp => hp)).contDiffWithinAt using 1
namespace u9
variable {a b : ℝ}
theorem kXD (F : bY n M (Icc a b)) (p : M) :
    Qp ℝ ∞
      (fun z : ℝ × E => (F.metric z.1).c7 (chartAt E p).symm z.2)
      (Icc a b ×ˢ (chartAt E p).target) := by
  intro z hz
  exact (F.smooth.tDK
    (contMDiffOn_chart_symm.contMDiffAt ((chartAt E p).open_target.mem_nhds hz.2))
    hz.1).mono (fun _ hw => ⟨hw.1, mem_univ _⟩)
theorem tDL
    (F : bY n M (Icc a b)) (p : M) :
    Qp ℝ ∞
      (fun z : ℝ × E => fderiv ℝ
        ((F.metric z.1).c7 (chartAt E p).symm) z.2)
      (Icc a b ×ˢ (chartAt E p).target) :=
  (kXD F p).tDM
    (m := ∞) (chartAt E p).open_target (by simp)
end u9
end PoincareMT
end
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT.u9
open amv
variable {iota : Type*} [Countable iota] (lambda : iota → NNReal) (w : State iota)
noncomputable def bff (t : ℝ) : State iota :=
  csh (fun i => (lambda i : ℝ) * Real.exp (-t * lambda i) *
    aea lambda w i)
theorem hY5 {t : ℝ} (ht : 0 < t) :
    bff lambda w t =
      kZa lambda t ht (aea lambda w) := by
  apply lp.ext
  funext i
  exact eLx
    (lp.memℓp (kZa lambda t ht (aea lambda w))) i
theorem hT9 {T : ℝ} (hT : 0 ≤ T) :
    MemLp (bff lambda w) 2 (aeL T) ∧
      (∫ t, ‖bff lambda w t‖ ^ 2 ∂aeL T) ≤ ‖w‖ ^ 2 / 2 := by
  let c := aea lambda w
  let a : ℝ → iota → ℝ := fun t i => (lambda i : ℝ) * Real.exp (-t * lambda i) * c i
  have ha (i : iota) : AEStronglyMeasurable (fun t => a t i) (aeL T) :=
    (show Continuous (fun t => a t i) by dsimp [a]; fun_prop).aestronglyMeasurable
  have hscalar (i : iota) : (∫ t, a t i ^ 2 ∂aeL T) ≤ w i ^ 2 / 2 := by
    have he := tHY (lambda := (lambda i : ℝ)) (c := c i)
      (f := fun _ => 0) (lambda i).coe_nonneg hT continuousOn_const
    have d5y (t : ℝ) : aTq (lambda i) (c i) (fun _ => 0) t =
        Real.exp (-t * lambda i) * c i := by
      simp only [aTq, mul_zero, intervalIntegral.integral_zero, add_zero]
      congr 2
      ring
    simp only [d5y, zero_sub, neg_sq, zero_pow (by norm_num : 2 ≠ 0),
      intervalIntegral.integral_of_le hT, integral_zero, zero_add] at he
    have aiL : (1 + (lambda i : ℝ)) * c i ^ 2 = w i ^ 2 := by
      change (1 + (lambda i : ℝ)) *
        (1 / Real.sqrt (1 + (lambda i : ℝ)) * w i) ^ 2 = _
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]
      field_simp
    have hbound : (lambda i : ℝ) * c i ^ 2 ≤ w i ^ 2 := by
      nlinarith [sq_nonneg (c i)]
    dsimp [a]
    simp only [aeL, mul_assoc] at he ⊢
    linarith
  have zQ : (∫⁻ t, csi (a t) ∂aeL T) ≤
      ENNReal.ofReal (‖w‖ ^ 2 / 2) := by
    calc
      _ = ∑' i, ∫⁻ t, ENNReal.ofReal (a t i ^ 2) ∂aeL T :=
        lintegral_tsum (fun i => ((ha i).aemeasurable.pow_const 2).ennreal_ofReal)
      _ ≤ ∑' i, ENNReal.ofReal (w i ^ 2 / 2) := by
        apply ENNReal.tsum_le_tsum
        intro i
        have hi : Integrable (fun t => a t i ^ 2) (aeL T) :=
          (show Continuous (fun t => a t i ^ 2) by dsimp [a]; fun_prop).continuousOn
            |>.integrableOn_Icc |>.mono_set Ioc_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall (fun _ => sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (hscalar i)
      _ = ENNReal.ofReal (1 / 2 : ℝ) * csi w := by
        simp only [div_eq_mul_inv, mul_comm (_ ^ 2) (2 : ℝ)⁻¹,
          ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)⁻¹),
          ENNReal.tsum_mul_left, csi, one_mul]
      _ = _ := by
        rw [jp2, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        congr 1
        ring
  have hfinite := zQ.trans_lt ENNReal.ofReal_lt_top
  refine ⟨jp3 ha hfinite, ?_⟩
  change (∫ t, ‖csh (a t)‖ ^ 2 ∂aeL T) ≤ _
  rw [kZb ha hfinite]
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ ‖w‖ ^ 2 / 2)] using
    ENNReal.toReal_mono                  ENNReal.ofReal_ne_top zQ
noncomputable def aII (t : ℝ) : State iota :=
  aKK lambda t.toNNReal (aea lambda w) + bff lambda w t
theorem ohl {t : ℝ} (ht : 0 < t) (i : iota) :
    aII lambda w t i = (1 + (lambda i : ℝ)) * Real.exp (-t * lambda i) *
      aea lambda w i := by
  rw [aII, hY5 lambda w ht]
  simp only [lp.coeFn_add, Pi.add_apply, fIj, ohm,
    Real.coe_toNNReal t ht.le]
  ring
theorem kZc {t : ℝ} (ht : 0 < t) :
    aea lambda (aII lambda w t) = aKK lambda t.toNNReal w ∧
      ‖aea lambda (aII lambda w t)‖ ≤ ‖w‖ := by
  have heq : aea lambda (aII lambda w t) =
      aKK lambda t.toNNReal w := by
    apply lp.ext
    funext i
    change 1 / Real.sqrt (1 + (lambda i : ℝ)) * aII lambda w t i = _
    rw [ohl lambda w ht, fIj, Real.coe_toNNReal t ht.le]
    change 1 / Real.sqrt (1 + (lambda i : ℝ)) *
      ((1 + (lambda i : ℝ)) * Real.exp (-t * lambda i) *
        (1 / Real.sqrt (1 + (lambda i : ℝ)) * w i)) = _
    have hp : 0 < 1 + (lambda i : ℝ) := by positivity
    have hs := Real.sq_sqrt hp.le
    field_simp
    rw [hs]
  exact ⟨heq, heq ▸ jp4 lambda t.toNNReal w⟩
theorem czp {T : ℝ} (hT : 0 ≤ T) :
    MemLp (aII lambda w) 2 (aeL T) ∧
      (∫ t, ‖aII lambda w t‖ ^ 2 ∂aeL T) ≤ (2 * T + 1) * ‖w‖ ^ 2 := by
  let U : ℝ → State iota := fun t => aKK lambda t.toNNReal (aea lambda w)
  have ohn : Qj U :=
    (grM lambda (aea lambda w)).comp continuous_real_toNNReal
  have eLy : Integrable (fun t => ‖U t‖ ^ 2) (aeL T) :=
    (ohn.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hUmem : MemLp U 2 (aeL T) :=
    (memLp_two_iff_integrable_sq_norm ohn.aestronglyMeasurable).mpr eLy
  have djC (t : ℝ) : ‖U t‖ ≤ ‖w‖ :=
    (jp4 lambda t.toNNReal (aea lambda w)).trans
      (grN lambda w)
  have ae0m : (∫ t, ‖U t‖ ^ 2 ∂aeL T) ≤ T * ‖w‖ ^ 2 := by
    calc
      _ ≤ ∫ _t, ‖w‖ ^ 2 ∂aeL T :=
        integral_mono_ae eLy (integrable_const _) (Eventually.of_forall (fun t =>
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (djC t)))
      _ = _ := by
        simp [aeL, integral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal hT, smul_eq_mul]
  obtain ⟨a7G, nUl⟩ := hT9 lambda w hT
  have bOM := (memLp_two_iff_integrable_sq_norm a7G.aestronglyMeasurable).mp a7G
  have bfl : MemLp (aII lambda w) 2 (aeL T) := hUmem.add a7G
  refine ⟨bfl, ?_⟩
  calc
    _ ≤ ∫ t, 2 * ‖U t‖ ^ 2 + 2 * ‖bff lambda w t‖ ^ 2 ∂aeL T := by
      apply integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm bfl.aestronglyMeasurable).mp bfl)
        ((eLy.const_mul 2).add (bOM.const_mul 2))
      exact Eventually.of_forall (fun t => by
        have hn := pow_le_pow_left₀ (norm_nonneg (U t + bff lambda w t))
          (norm_add_le (U t) (bff lambda w t)) 2
        change ‖U t + bff lambda w t‖ ^ 2 ≤
          2 * ‖U t‖ ^ 2 + 2 * ‖bff lambda w t‖ ^ 2
        nlinarith [sq_nonneg (‖U t‖ - ‖bff lambda w t‖)])
    _ = 2 * (∫ t, ‖U t‖ ^ 2 ∂aeL T) +
        2 * (∫ t, ‖bff lambda w t‖ ^ 2 ∂aeL T) := by
      rw [integral_add (eLy.const_mul 2) (bOM.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by nlinarith
theorem ofc {t : ℝ} (ht : 0 ≤ t) :
    aKK lambda t.toNNReal (aea lambda w) =
      aea lambda w - ∫ s in (0 : ℝ)..t, bff lambda w s := by
  have a7G := (hT9 lambda w ht).1
  have bOM : Qz (bff lambda w) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (a7G.integrable (by norm_num : (1 : ENNReal) ≤ 2))
  apply lp.ext
  funext i
  change aKK lambda t.toNNReal (aea lambda w) i =
    aea lambda w i - (∫ s in (0 : ℝ)..t, bff lambda w s) i
  have heval : (∫ s in (0 : ℝ)..t, bff lambda w s) i =
      ∫ s in (0 : ℝ)..t, bff lambda w s i :=
    ((lp.evalCLM ℝ (fun _ : iota => ℝ) 2 i).intervalIntegral_comp_comm bOM).symm
  rw [fIj, Real.coe_toNNReal t ht, heval]
  have hcoeff : (∫ s in (0 : ℝ)..t, bff lambda w s i) =
      ∫ s in (0 : ℝ)..t,
        (lambda i : ℝ) * Real.exp (-s * lambda i) * aea lambda w i := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [hY5 lambda w hs.1]
    rfl
  rw [hcoeff]
  have hscalar := oho
    (lambda := (lambda i : ℝ)) (c := aea lambda w i)
    (f := fun _ => 0) (T := t) intervalIntegrable_const right_mem_uIcc
  have d5y (s : ℝ) :
      aTq (lambda i) (aea lambda w i) (fun _ => 0) s =
        Real.exp (-s * lambda i) * aea lambda w i := by
    simp only [aTq, mul_zero, intervalIntegral.integral_zero, add_zero]
    congr 2
    ring
  simpa only [d5y, sub_eq_add_neg, zero_add, intervalIntegral.integral_neg, mul_assoc]
    using hscalar
end PoincareMT.u9
end
section
open MeasureTheory
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
variable {E : Type*} [Ql E] [Qs ℝ E] [Je E]
omit [Je E] in
theorem d5A (t : ℝ) (f : C(Qo L, E)) :
    Integrable (fun s : ℝ => aKa 1 s •
      aAv (2 * Real.sqrt t * s) f) := by
  have hK : Integrable (aKa 1) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hc : Qj (fun s : ℝ => aKa 1 s •
      aAv (2 * Real.sqrt t * s) f) := by
    have hKc : Qj (aKa 1) :=
      continuous_iff_continuousAt.mpr (fun _ => jqr.continuousAt)
    have adx : Qj (fun s : ℝ => aAv (2 * Real.sqrt t * s) f) :=
      epR.comp
        ((continuous_const.mul continuous_id).prodMk continuous_const)
    exact hKc.smul adx
  apply (hK.mul_const ‖f‖).mono' hc.stronglyMeasurable.aestronglyMeasurable
  filter_upwards [] with s
  rw [norm_smul, (aAv _).norm_map, Real.norm_eq_abs,
    abs_of_pos (eLF (by norm_num) s)]
omit [Je E] in
theorem oib (t : ℝ) (f : C(Qo L, E)) :
    ‖∫ s : ℝ, aKa 1 s •
      aAv (2 * Real.sqrt t * s) f‖ ≤ ‖f‖ := by
  have hK : Integrable (aKa 1) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
  calc
    _ ≤ ∫ s : ℝ, aKa 1 s * ‖f‖ := by
      apply norm_integral_le_of_norm_le (hK.mul_const _)
      filter_upwards [] with s
      rw [norm_smul, (aAv _).norm_map, Real.norm_eq_abs,
        abs_of_pos (eLF (by norm_num) s)]
    _ = ‖f‖ := by
      rw [integral_mul_const, jqp (by norm_num), one_mul]
noncomputable def aJI (t : ℝ) :
    C(Qo L, E) →L[ℝ] C(Qo L, E) :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ s : ℝ, aKa 1 s •
        aAv (2 * Real.sqrt t * s) f
      map_add' := by
        intro f g
        simp only [map_add, smul_add]
        exact integral_add (d5A t f) (d5A t g)
      map_smul' := by
        intro c f
        simp only [map_smul, RingHom.id_apply, smul_comm (aKa 1 _) c]
        exact integral_smul c _ }
    1 (fun f => by simpa using oib t f)
theorem jqq (t : ℝ) (f : C(Qo L, E)) (x : Qo L) :
    aJI t f x = ∫ s : ℝ, aKa 1 s •
      f (x - ((2 * Real.sqrt t * s : ℝ) : Qo L)) := by
  exact ((ContinuousMap.evalCLM ℝ x).integral_comp_comm
    (d5A t f)).symm
theorem hZ6 (f : C(Qo L, E)) :
    (∀ t : ℝ, ‖aJI t f‖ ≤ ‖f‖) ∧
      aJI 0 f = f ∧ Qj (fun t : ℝ => aJI t f) := by
  refine ⟨fun t => oib t f, ?_, ?_⟩
  · ext x
    rw [jqq]
    simp only [Real.sqrt_zero, mul_zero, zero_mul, AddCircle.coe_zero, sub_zero]
    rw [integral_smul_const, jqp (by norm_num), one_smul]
  · have hK : Integrable (aKa 1) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
    apply continuous_of_dominated (fun t => (d5A t f).aestronglyMeasurable)
      (bound := fun s => aKa 1 s * ‖f‖)
    · intro t
      filter_upwards [] with s
      rw [norm_smul, (aAv _).norm_map, Real.norm_eq_abs,
        abs_of_pos (eLF (by norm_num) s)]
    · exact hK.mul_const _
    · filter_upwards [] with s
      have adx : Qj (fun t : ℝ => aAv (2 * Real.sqrt t * s) f) :=
        epR.comp
          (((continuous_const.mul Real.continuous_sqrt).mul continuous_const).prodMk
            continuous_const)
      exact (continuous_const : Qj (fun _ : ℝ => aKa 1 s)).smul adx
variable {F : Type*} [Ql F] [Qs ℝ F] [Je F]
theorem tJB (A : E →L[ℝ] F) (t : ℝ) (f : C(Qo L, E)) :
    aJI t (A.compLeftContinuous ℝ (Qo L) f) =
      A.compLeftContinuous ℝ (Qo L) (aJI t f) := by
  change (∫ s : ℝ, aKa 1 s • aAv (2 * Real.sqrt t * s)
    (A.compLeftContinuous ℝ (Qo L) f)) =
      A.compLeftContinuous ℝ (Qo L)
        (∫ s : ℝ, aKa 1 s • aAv (2 * Real.sqrt t * s) f)
  rw [← (A.compLeftContinuous ℝ (AddCircle L)).integral_comp_comm
    (d5A t f)]
  congr 1
  funext s
  ext x
  exact (A.map_smul (aKa 1 s) _).symm
end PoincareMT.u9
end
section
open AddCircle PoincareMT.amv
open scoped ENNReal
namespace PoincareMT.u9
noncomputable def aTn (L : ℝ) (p : ℤ × Fin 2) : NNReal :=
  ⟨(2 * Real.pi * (p.1 : ℝ) / L) ^ 2, sq_nonneg _⟩
variable {L : ℝ} [Fact (0 < L)]
noncomputable def b9N (k j : ℕ) (hj : j ≤ k) :
    State (ℤ × Fin 2) →L[ℝ] C(Qo L, ℝ) :=
  (Complex.reCLM.compLeftContinuous ℝ (Qo L)).comp
    (((aAw (L := L) k j hj).restrictScalars ℝ).comp
      aDm.symm.toContinuousLinearEquiv.toContinuousLinearMap)
theorem tGP (k j : ℕ) (hj : j ≤ k) (u : State (ℤ × Fin 2)) :
    ‖b9N (L := L) k j hj u‖ ≤
      ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
        csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖ * ‖u‖ := by
  have hnorm : ‖b9N (L := L) k j hj u‖ ≤
      ‖aAw (L := L) k j hj (aDm.symm u)‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    exact (Complex.abs_re_le_norm _).trans (ContinuousMap.norm_coe_le_norm _ x)
  exact hnorm.trans (by simpa using
    hYl                  (L := L) k j hj (aDm.symm u))
theorem tGQ {k j : ℕ} (hj : j < k)
    (u : State (ℤ × Fin 2)) (x : ℝ) :
    Qk (fun y : ℝ => b9N (L := L) k j hj.le u (y : Qo L))
      (b9N (L := L) k (j + 1) hj u (x : Qo L)) x := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (tGR hj (aDm.symm u) x)
omit [Fact (0 < L)] in
theorem tGS (l : ℕ) (u : State (ℤ × Fin 2)) (n : ℤ) :
    aDm.symm (aIe (aTn L) l u) n =
      (((Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ l)⁻¹ : ℝ) : ℂ) *
        aDm.symm u n := by
  simp only [tGT, c80]
  let a := (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ l)⁻¹
  change ((a * u (n, 0) : ℝ) : ℂ) + Complex.I * ((a * u (n, 1) : ℝ) : ℂ) =
    (a : ℂ) * ((u (n, 0) : ℂ) + Complex.I * (u (n, 1) : ℂ))
  simp only [Complex.ofReal_mul]
  ring
theorem ogW (k j l : ℕ) (hj : j ≤ k)
    (u : State (ℤ × Fin 2)) :
    b9N (L := L) k j hj (aIe (aTn L) l u) =
      b9N (L := L) (k + l) j (hj.trans (Nat.le_add_right k l)) u := by
  have hc (n : ℤ) :
      aXX L k j n *
          aDm.symm (aIe (aTn L) l u) n =
        aXX L (k + l) j n * aDm.symm u n := by
    rw [tGS]
    simp only [aXX, Complex.ofReal_inv, Complex.ofReal_pow]
    rw [show k + l + 1 = (k + 1) + l by omega, pow_add]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hs := dlU (L := L)
    ⟨aXX L k j, (dzk hj).2⟩
    (aDm.symm (aIe (aTn L) l u))
  change HasSum (fun n : ℤ => (aXX L k j n *
      aDm.symm (aIe (aTn L) l u) n) • fourier n)
    (aAw (L := L) k j hj
      (aDm.symm (aIe (aTn L) l u))) at hs
  simp_rw [hc] at hs
  have heq := hs.unique (dlU (L := L)
    ⟨aXX L (k + l) j,
      (dzk (hj.trans (Nat.le_add_right k l))).2⟩
    (aDm.symm u))
  exact congrArg (Complex.reCLM.compLeftContinuous ℝ (Qo L)) heq
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
omit [Qd (𝓡 n) ∞ M] in
theorem grO {gamma : ℝ → M} {p : ℝ}
    (kN : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) gamma)
    (hper : Function.Periodic gamma p) :
    Function.Periodic (fun x => (jV gamma x : Qa ℝ (Fin n))) p := by
  intro x
  have hshift : Qk (fun y : ℝ => y + p) 1 x := (hasDerivAt_id x).add_const p
  have hvalue : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : ℝ => y + p) x 1 = 1 := by
    rw [mfderiv_eq_fderiv, hshift.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ 1
  have hcomp := congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) => L 1)
    (mfderiv_comp (f := fun y : ℝ => y + p) (g := gamma) x (kN (x + p))
      hshift.hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun y => gamma (y + p)) x 1 =
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma (x + p)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : ℝ => y + p) x 1) at hcomp
  rw [hvalue, funext hper] at hcomp
  exact hcomp.symm
theorem ojs {F : bY n M (Icc a b)} {circumference : ℝ}
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) :
    Qp ℝ ∞ (fun z : ℝ × ℝ => aoD P c z.2 z.1) (univ ×ˢ Ioo a b) := by
  let := P.charts.chartedSpace
  have hB := (oY.ck1 P).c8V.comp_contMDiffOn
    hc.aoa
  have hpair := oY.clf P.flow c hc.aoa _ _
    (oY.h2o P.flow c hc) hB
  have hinv := (oY.bqj P.flow c hc).inv
    (fun z hz => (oY.aDl P.flow c hc (Ioo_subset_Icc_self hz.2) z.1).ne')
  simpa only [Pi.mul_def, Pi.inv_def, aoD, afv,
    map_smul, smul_apply, smul_eq_mul]
    using hinv.mul hpair
theorem jq6 {F : bY n M (Icc a b)} {circumference : ℝ}
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point) (t : ℝ) :
    aKM P (fun x => c x t) t ↔ ∀ x, 0 < aoD P c t x := by
  rfl
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.M30
theorem yOt
    {M : Type v} [Qb M] [T3Space M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qd (𝓡 3) ∞ M]
    {X : Type u} [Qb X] [T3Space X]
    [Qc (Qa ℝ (Fin 3)) X]
    [Qd (𝓡 3) ∞ X]
    [Qx X] [BorelSpace X]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 X)
    (A : nJ h)
    (e : Qt (𝓡 3) (𝓡 3) M X ∞)
    (w7 : A.carrier ⊆ e.target)
    (V : d9 g) (hepsilon : A.epsilon ≤ V.epsilon)
    (jU : V.cO = e.symm ∘ A.j9.cO)
    {x : M} (hx : x ∈ e.source) (lP : e x ∈ A.core)
    {L b : ℝ} (hL : 0 < L) (_hb : 0 < b)
    (hbound : ∀ z ∈ A.carrier, ∀ w : Qf (𝓡 3) z,
      g.cV (e.symm z)
          (mfderiv (𝓡 3) (𝓡 3) e.symm z w) ≤
        L * h.cV z w)
    (aao : ∀ z ∈ A.carrier,
      adk h A.carrier (e x) z < ENNReal.ofReal b) :
    ∃ W : Set M,
      IsOpen W ∧ Qm (closure W) ∧ x ∈ W ∧ x ∉ V.carrier ∧
      frontier W = V.lK ∧
      W ∩ V.carrier = V.region (-V.epsilon⁻¹) 0 ∧
      closure W ⊆ g.ball x (L * b) := by
  have hleft (z : M) (hz : z ∈ e.source) : e.symm (e z) = z := e.left_inv hz
  have hright (z : X) (hz : z ∈ e.target) : e (e.symm z) = z := e.right_inv hz
  let W0 := A.vQ ∪ A.j9.region (-A.epsilon⁻¹) 0
  let W := e.symm '' W0
  have abH : -A.epsilon⁻¹ < (0 : ℝ) := neg_neg_of_pos (inv_pos.mpr A.epsilon_pos)
  have mo : (0 : ℝ) < A.epsilon⁻¹ := inv_pos.mpr A.epsilon_pos
  obtain ⟨yOu, yOv, p8z⟩ := A.gyl abH mo
  have f06 : closure W0 ⊆ e.target := p8z.trans w7
  have cu3 : W ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (f06 (subset_closure hz))
  have amu : IsOpen W :=
    e.toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target yOu
      (subset_closure.trans f06)
  have j0X : Qm (e.symm '' closure W0) :=
    yOv.image_of_continuousOn (e.contMDiffOn_invFun.continuousOn.mono f06)
  have p8A : closure W ⊆ e.symm '' closure W0 :=
    closure_minimal (image_mono subset_closure) j0X.isClosed
  have p8B : closure W ⊆ e.source := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := p8A hz
    exact e.map_target (f06 hw)
  have himage : e.toOpenPartialHomeomorph.IsImage W W0 := by
    intro z hz
    constructor
    · intro hez
      exact ⟨e z, hez, e.left_inv hz⟩
    · rintro ⟨w, hw, rfl⟩
      change e (e.symm w) ∈ W0
      rwa [hright w (f06 (subset_closure hw))]
  have hclosure : closure W = e.symm '' closure W0 := by
    have hh := himage.symm.closure.image_eq
    change e.symm '' (e.target ∩ closure W0) = e.source ∩ closure W at hh
    rw [inter_eq_right.mpr f06, inter_eq_right.mpr p8B] at hh
    exact hh.symm
  have afW : frontier W = e.symm '' frontier W0 := by
    have hh := himage.symm.frontier.image_eq
    change e.symm '' (e.target ∩ frontier W0) = e.source ∩ frontier W at hh
    rw [inter_eq_right.mpr (frontier_subset_closure.trans f06),
      inter_eq_right.mpr (frontier_subset_closure.trans p8B)] at hh
    exact hh.symm
  have yOw : frontier W = V.lK := by
    rw [afW, A.jEr abH mo,
      V.amF, jU, image_comp]
  have p8C : e x ∈ A.vQ :=
    interior_subset (A.ar6 ▸ lP)
  have hxW : x ∈ W := ⟨e x, Or.inl p8C, e.left_inv hx⟩
  have mJ {z : aZ × ℝ}
      (hz : z.2 ∈ Ioo (-V.epsilon⁻¹) V.epsilon⁻¹) :
      z.2 ∈ Ioo (-A.j9.epsilon⁻¹) A.j9.epsilon⁻¹ := by
    have hinv := inv_anti₀ A.epsilon_pos hepsilon
    rw [A.afa]
    exact ⟨(neg_le_neg hinv).trans_lt hz.1, hz.2.trans_le hinv⟩
  have mgo (z : M) (hz : z ∈ V.carrier) :
      z ∈ e.source ∧ e z ∈ A.j9.carrier ∧
        A.j9.dD (e z) = V.dD z := by
    let w := V.dD z
    have hw := mJ (V.aa3 z hz).2
    have p8D := A.j9.btu w hw
    have p8E := w7 (A.aoh p8D)
    have hzeq : z = e.symm (A.j9.cO w) := by
      have hh := congrFun jU w
      rwa [V.aif hz] at hh
    have hez : e z = A.j9.cO w := by
      rw [hzeq, hright _ p8E]
    refine ⟨hzeq.symm ▸ e.map_target p8E, hez.symm ▸ p8D, ?_⟩
    rw [hez, A.j9.b1l w hw]
  have h7v : x ∉ V.carrier := by
    intro hxV
    have hnot := (A.al8 ▸ p8C).2
    exact hnot (mgo x hxV).2.1
  have adq : W ∩ V.carrier = V.region (-V.epsilon⁻¹) 0 := by
    ext z
    constructor
    · rintro ⟨hzW, hzV⟩
      obtain ⟨bWP, f07, hinv⟩ := mgo z hzV
      have hmem := (himage bWP).mpr hzW
      change e z ∈ W0 at hmem
      rcases hmem with eoI | yOx
      · exact False.elim ((A.al8 ▸ eoI).2 f07)
      · refine ⟨hzV, (V.aa3 z hzV).2.1, ?_⟩
        simpa only [hinv] using yOx.2.2
    · intro hz
      obtain ⟨bWP, f07, hinv⟩ := mgo z hz.1
      refine ⟨(himage bWP).mp ?_, hz.1⟩
      change e z ∈ W0
      refine Or.inr ⟨f07, ?_, ?_⟩
      · simpa only [A.afa] using
          (A.j9.aa3 (e z) f07).2.1
      · simpa only [hinv] using hz.2.2
  let eH := e.toOpenPartialHomeomorph.symm.restrOpen A.carrier A.rO
  let eA : Qt (𝓡 3) (𝓡 3) X M ∞ :=
    { toPartialEquiv := eH.toPartialEquiv
      open_source := eH.open_source
      open_target := eH.open_target
      contMDiffOn_toFun := e.contMDiffOn_invFun.mono inter_subset_left
      contMDiffOn_invFun := e.contMDiffOn_toFun.mono inter_subset_left }
  have cSz : eA.source = A.carrier := inter_eq_right.mpr w7
  have mgp (z : X) (hz : z ∈ eA.source) (w : Qf (𝓡 3) z) :
      g.cV (eA z) (mfderiv (𝓡 3) (𝓡 3) eA z w) ≤
        L * h.cV z w := by
    exact hbound z (cSz ▸ hz) w
  refine ⟨W, amu, hclosure.symm ▸ j0X, hxW, h7v, yOw, adq, ?_⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := p8A hz
  have hd := oSc.veX h g eA hL mgp (e x) w
  change adk g eA.target (e.symm (e x)) (e.symm w) ≤
    ENNReal.ofReal L * adk h eA.source (e x) w at hd
  rw [hleft x hx, cSz] at hd
  change g.edist x (e.symm w) < ENNReal.ofReal (L * b)
  apply ((g.bqQ eA.target x (e.symm w)).trans hd).trans_lt
  rw [ENNReal.ofReal_mul hL.le]
  exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hL).ne'
    ENNReal.ofReal_ne_top (aao w (p8z hw))
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
theorem yO1
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ k in atTop,
      (G.limit.flow.metric 0).ball G.limit.base (2 * A) ⊆ G.exhaustion.space k ∧
      ∀ x ∈ S.aj2 (G.subsequence k) A,
        ∃ y ∈ (G.limit.flow.metric 0).ball G.limit.base (2 * A),
          ∀ h0 : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0,
            (G.embedding k).aaF 0 h0 y =
              (⟨(S.base (G.subsequence k)).1, x⟩ :
                (S.flow (G.subsequence k)).point) := by
  let g := G.limit.flow.metric 0
  let : MetricSpace G.limit.carrier.carrier := G.limit.carrier.aTE g
  let K := closure (g.ball G.limit.base (4 * A))
  have hK : Qm K := by
    apply IsCompact.of_isClosed_subset
      (g.aEl
        (G.limit.complete 0 G.limit.zero_mem) G.limit.base (4 * A)) isClosed_closure
    apply closure_minimal
      (fun x (hx : g.edist G.limit.base x < ENNReal.ofReal (4 * A)) => hx.le)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  have cQ : g.ball G.limit.base (2 * A) ⊆ K := by
    intro x hx
    exact subset_closure (hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  have h0 (k : ℕ) : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  have aeF (n : ℕ) (b : ℝ) (hb : b = (S.base n).1)
      (z : ((S.flow n).slice b).carrier)
      (hz : (⟨b, z⟩ : (S.flow n).point) = S.base n)
      (x : ((S.flow n).slice (S.base n).1).carrier) (hx : x ∈ S.aj2 n A) :
      ∃ w : ((S.flow n).slice b).carrier,
        w ∈ RiemannianMetric.ball
          (M13.ado ((S.flow n).metric b)
            (S.scale n) (S.aez n)) z A ∧
          (⟨b, w⟩ : (S.flow n).point) = ⟨(S.base n).1, x⟩ := by
    subst b
    have hz' : z = (S.base n).2 := eq_of_heq (Sigma.mk.inj_iff.mp hz).2
    refine ⟨x, ?_, rfl⟩
    rw [hz', c3A]
    exact hx
  filter_upwards [iDz G G.limit.zero_mem
    0 (fun k => h0 (k + 0)) hK (by norm_num : (1 : ℝ) < 2)] with k hk
  let e := bX8 G k 0 (h0 k)
  let h := b69 S (G.subsequence k) 0
  have he : e.MDifferentiable (𝓡 3) (𝓡 3) := by
    constructor
    · intro x hx
      exact ((dGb G k 0 (h0 k) hx).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
    · intro y hy
      exact ((fpI G k 0 (h0 k) hy).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
  have yQ := g.cGW h e he hk.1
    (fun x hx v => (hk.2 x hx v).2)
  have w7 : h.ball (e G.limit.base) A ⊆ e '' g.ball G.limit.base (2 * A) :=
    g.dcr h e G.limit.base
      (by positivity : 0 < 4 * A) (by norm_num : (0 : ℝ) < 2) (by linarith)
      hK hk.1
      (fun y hy => (fpI G k 0 (h0 k) hy).of_le
        (by simp)) yQ
  refine ⟨cQ.trans hk.1, ?_⟩
  intro x hx
  obtain ⟨w, hw, hwx⟩ := aeF (G.subsequence k)
    ((S.base (G.subsequence k)).1 + 0 / S.scale (G.subsequence k)) (by simp)
    (e G.limit.base) (G.ay7 k (h0 k)) x hx
  obtain ⟨y, hy, hyw⟩ := w7 hw
  refine ⟨y, hy, ?_⟩
  intro hzero
  change (⟨(S.base (G.subsequence k)).1 + 0 / S.scale (G.subsequence k), e y⟩ :
    (S.flow (G.subsequence k)).point) = _
  rw [hyw]
  exact hwx
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30.bep
open aaI
variable {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qc (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qd (𝓡 3) ∞ (M k)]
  {g : ∀ k, RiemannianMetric 3 (M k)} {p : ∀ k, M k} {A : ℝ}
theorem llZ
    (G : bep g p A) (D : ∀ k, aO (g k)) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : G.f9.carrier) (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)),
      x ∈ (extChartAt (𝓡 3) q).target →
      (extChartAt (𝓡 3) q).symm x ∈ G.exhaustion k →
      nF.iG.aFc
        (aax ((g (G.subsequence k)).c7
          (G.embedding k ∘ (extChartAt (𝓡 3) q).symm)) x) =
        (D (G.subsequence k)).aF
          (G.embedding k ((extChartAt (𝓡 3) q).symm x)) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q k x hx agz
  let c := extChartAt (𝓡 3) q
  let U := c.target ∩ c.symm ⁻¹' G.exhaustion k
  have hU : IsOpen U :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) (G.ae9 k)
  have lC (y) (hy : y ∈ U) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm y :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hy.1)
  have hmap (y) (hy : y ∈ U) :
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (G.embedding k) (c.symm y) :=
    G.aRj k ⟨c.symm y, hy.2⟩
  have hsmooth : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (G.embedding k ∘ c.symm) U :=
    fun y hy => ((hmap y hy).contMDiffAt.comp y (lC y hy)).contMDiffWithinAt
  have bEO (y) (hy : y ∈ U) :
      (mfderiv (𝓡 3) (𝓡 3) (G.embedding k ∘ c.symm) y).IsInvertible := by
    rw [mfderiv_comp y ((hmap y hy).mdifferentiableAt (by simp))
      ((lC y hy).mdifferentiableAt (by simp))]
    have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hy.1
    exact (show (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) (c.symm y)).IsInvertible from
      ⟨(hmap y hy).mfderivToContinuousLinearEquiv (by simp), rfl⟩).comp hi
  exact nF.iG.dBB (D (G.subsequence k))
    hU hsmooth bEO ⟨hx, agz⟩
theorem ll0
    (G : bep g p A) (D : ∀ k, aO (g k)) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (D0 : aO G.adP) (q : G.f9.carrier)
      (K : Set (EuclideanSpace ℝ (Fin 3))), IsCompact K →
      K ⊆ (extChartAt (𝓡 3) q).target →
      TendstoUniformlyOn
        (fun k x => (D (G.subsequence k)).aF
          (G.embedding k ((extChartAt (𝓡 3) q).symm x)))
        (fun x => D0.aF ((extChartAt (𝓡 3) q).symm x)) atTop K := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 q K hK htarget
  let c := extChartAt (𝓡 3) q
  let B0 := G.adP.c7 c.symm
  have afe : ContinuousOn (aax B0) K := by
    intro x hx
    have hB : ContDiffAt ℝ ∞ B0 x :=
      (G.adP.apf q).contDiffAt
        ((isOpen_extChartAt_target q).mem_nhds (htarget hx))
    have hD : ContDiffAt ℝ ∞ (fderiv ℝ B0) x := hB.fderiv_right (by simp)
    exact (hB.continuousAt.prodMk
      (hD.continuousAt.prodMk (hD.fderiv_right (m := ∞) (by simp)).continuousAt)).continuousWithinAt
  have qO := nF.oPl
    (fun m _ => G.cRq q m K hK htarget)
  have hscalar := nF.oPm hK afe
    (fun x hx => G.adP.aDh q (htarget hx)) qO
  have himage : IsCompact (c.symm '' K) := hK.image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono htarget)
  obtain ⟨j, hj⟩ := G.aoZ himage
  have abE (x) (hx : x ∈ K) : nF.iG.aFc (aax B0 x) =
      D0.aF (c.symm x) :=
    nF.iG.dBB D0
      (isOpen_extChartAt_target q) (contMDiffOn_extChartAt_symm q)
      (fun y hy => by
        simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
          isInvertible_mfderivWithin_extChartAt_symm hy) (htarget hx)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro delta hdelta
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hscalar delta hdelta,
    eventually_ge_atTop j] with k hk hjk
  intro x hx
  have hsource := G.llZ D q k x
    (htarget hx) (G.auQ hjk (hj (mem_image_of_mem _ hx)))
  simpa only [abE x hx, hsource] using hk x hx
theorem fNX
    (G : bep g p A) (D : ∀ k, aO (g k)) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (D0 : aO G.adP) (K : Set G.f9.carrier),
      IsCompact K → TendstoUniformlyOn
        (fun k x => (D (G.subsequence k)).aF (G.embedding k x))
        D0.aF atTop K := by
  classical
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let : LocallyCompactSpace G.f9.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) G.f9.carrier
  intro D0 K hK
  obtain ⟨s, C, hC, hcover⟩ :=
    hK.fNT (𝓡 3) isOpen_univ (subset_univ _)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro delta hdelta
  have htail : ∀ q ∈ s, ∀ᶠ k in atTop,
      ∀ x ∈ (extChartAt (𝓡 3) q) '' C q,
        dist (D0.aF ((extChartAt (𝓡 3) q).symm x))
          ((D (G.subsequence k)).aF
            (G.embedding k ((extChartAt (𝓡 3) q).symm x))) < delta := by
    intro q hq
    exact Metric.tendstoUniformlyOn_iff.mp
      (G.ll0 D D0 q _
        (hC q hq).2.2.2.2.1 (hC q hq).2.2.2.2.2) delta hdelta
  filter_upwards [s.finite_toSet.eventually_all.mpr htail] with k hk
  intro x hx
  obtain ⟨q, hq, hxC⟩ := mem_iUnion₂.mp (hcover hx)
  have hxC' : x ∈ C q := interior_subset hxC
  have yQ : (extChartAt (𝓡 3) q).symm ((extChartAt (𝓡 3) q) x) = x :=
    (extChartAt (𝓡 3) q).left_inv ((hC q hq).2.2.2.1 hxC').1
  simpa only [yQ] using hk q hq _ (mem_image_of_mem _ hxC')
end PoincareMT.M30.bep
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
theorem qau
    (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {ε t : ℝ}
    (hε : 0 < ε) (ht : t ∈ Set.Ioo a b) :
    Qk (cfE F c ε)
      (∫ x in (0 : ℝ)..c9,
        deriv (fun s => ati F c ε s x * oc F c s x) t) t := by
  have p8 : 0 < c9 := by unfold c9; positivity
  let V := fun z : ℝ × ℝ => ati F c ε z.2 z.1 * oc F c z.2 z.1
  have hV : Qp ℝ ∞ V (Set.Icc 0 c9 ×ˢ Set.Ioo a b) :=
    ((dPa F c hε (cG9 F c hc)).mul
      (bqj F c hc)).mono
        (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)
  apply (aaE.Variation.Geometry.dzE p8 isOpen_Ioo V hV ht).congr_deriv
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Set.Icc 0 c9 := by
    simpa only [Set.uIcc_of_le p8.le] using hx
  exact (aaE.Variation.Geometry.czC isOpen_Ioo V hV hx' ht).deriv.symm
set_option maxHeartbeats 800000 in
theorem yTt [T2Space M]
    (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K0 K1 K2 : ℝ}
    (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2)
    {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ioo a b) :
    deriv (cfE F c ε) t ≤
      (aAS K0 K1 K2 + K2) * cfE F c ε t +
        aAS K0 K1 K2 * aik F c t := by
  let h := ati F c ε t
  let v := oc F c t
  let Lh := am2 F c t h
  let A := aAS K0 K1 K2 + K2
  let B := aAS K0 K1 K2
  have hclosed := Set.Ioo_subset_Icc_self ht
  have p8 : 0 ≤ c9 := by unfold c9; positivity
  have hh : Qe ℝ ∞ h :=
    (dPa F c hε (cG9 F c hc)).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨Set.mem_univ _, ht⟩)
  have hv : Qe ℝ ∞ v :=
    (bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨Set.mem_univ _, ht⟩)
  have hvi := hv.inv (fun x => (aDl F c hc hclosed x).ne')
  have fO : Qe ℝ ∞ (ab4 F c t h) :=
    hvi.mul (contDiff_infty_iff_deriv.mp hh).2
  have kJ : Qe ℝ ∞ Lh :=
    hvi.mul (contDiff_infty_iff_deriv.mp fO).2
  let V := fun z : ℝ × ℝ => ati F c ε z.2 z.1 * oc F c z.2 z.1
  have hV : Qp ℝ ∞ V (Set.univ ×ˢ Set.Ioo a b) :=
    (dPa F c hε (cG9 F c hc)).mul
      (bqj F c hc)
  have hpartial := aaE.Variation.Geometry.b0C
    (uniqueDiffOn_univ : UniqueDiffOn ℝ (Set.univ : Set ℝ)) isOpen_Ioo V hV
  have hdensity : Qj (fun x => deriv (fun s => V (x, s)) t) := by
    convert hpartial.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨Set.mem_univ _, ht⟩) using 1
    funext x
    exact (aaE.Variation.Geometry.czC isOpen_Ioo V hV (Set.mem_univ x) ht).deriv
  have qav : Qz (fun x => Lh x * v x) MeasureTheory.volume 0 c9 :=
    (kJ.continuous.mul hv.continuous).intervalIntegrable 0 c9
  have hhi : Qz (fun x => h x * v x) MeasureTheory.volume 0 c9 :=
    (hh.continuous.mul hv.continuous).intervalIntegrable 0 c9
  have eXb := hv.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 c9
  calc
    _ = ∫ x in (0 : ℝ)..c9, deriv (fun s => V (x, s)) t :=
      (qau F c hc hε ht).deriv
    _ ≤ ∫ x in (0 : ℝ)..c9, (Lh x + A * h x + B) * v x := by
      apply intervalIntegral.integral_mono p8 (hdensity.intervalIntegrable _ _)
        ((((kJ.continuous.add (hh.continuous.const_mul A)).add continuous_const).mul
          hv.continuous).intervalIntegrable _ _)
      intro x
      have hRt := k1y F c hε
        (epZ F c hc ht x)
      have hd := hRt.differentiableAt.hasDerivAt.mul (czh F c hc ht x)
      have hderiv : deriv (fun s => ati F c ε s x *
          oc F c s x) t =
        deriv (fun s => ati F c ε s x) t * oc F c t x +
          ati F c ε t x *
            (-(ajm F c t x + abB F c t x) *
              oc F c t x) := hd.deriv
      have hb := k1z F c hc h0 h1 h2 af6 hε ht x
      have hunit := (bxQ F c hc hclosed x).le
      have m5 : -K2 ≤ ajm F c t x :=
        (abs_le.mp (af6.e4 t hclosed (c x t)
          (afv F c t x) (afv F c t x) hunit hunit)).1
      have k1A := mul_le_mul_of_nonneg_left m5 (d5I F c hε t x).le
      have c7S : (ah2 F c t x) ^ 3 ≤ h x * abB F c t x := by
        calc
          _ = ah2 F c t x * (ah2 F c t x) ^ 2 := by ring
          _ ≤ h x * (ah2 F c t x) ^ 2 :=
            mul_le_mul_of_nonneg_right (fIA F c ε t x) (sq_nonneg _)
          _ = _ := by rw [bLo F c t x]
      have hscalar : deriv (fun s => ati F c ε s x) t -
          h x * (abB F c t x + ajm F c t x) ≤
            Lh x + A * h x + B := by
        dsimp only [Lh, A, B, h] at *
        nlinarith only [hb, c7S, k1A]
      change deriv (fun s => ati F c ε s x * oc F c s x) t ≤ _
      rw [hderiv]
      convert! mul_le_mul_of_nonneg_right hscalar (aPJ F c t x) using 1
      ring
    _ = (∫ x in (0 : ℝ)..c9, Lh x * v x) +
        A * (∫ x in (0 : ℝ)..c9, h x * v x) +
          B * (∫ x in (0 : ℝ)..c9, v x) := by
      simp_rw [add_mul, mul_assoc]
      rw [intervalIntegral.integral_add (qav.add (hhi.const_mul A)) (eXb.const_mul B),
        intervalIntegral.integral_add qav (hhi.const_mul A),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = _ := by
      rw [yTu F c hc hε ht, zero_add]
      rfl
end PoincareMT.oY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter PoincareMT.adN
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
set_option synthInstance.maxHeartbeats 800000 in
theorem u8o
    {n : ℕ} {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    {tau R rho K : ℝ} (kB : 0 < tau) (jD : 0 < rho)
    (atx : 2 * rho < R) (hK : 0 ≤ K)
    (F : ∀ k, bY n (M k) (Icc (-tau) 0)) (p : ∀ k, M k)
    (L : ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (dQ : ∀ k, PartialDiffeomorph (𝓡 n) (𝓡 n)
      (EuclideanSpace ℝ (Fin n)) (M k) ∞)
    (hsource : ∀ k, (dQ k).source = Metric.ball 0 R)
    (hzero : ∀ k, dQ k 0 = p k)
    (hL : ∀ k v w, ((F k).metric 0).c7
      (extChartAt (𝓡 n) (p k)).symm (extChartAt (𝓡 n) (p k) (p k))
        (L k v) (L k w) = inner ℝ v w)
    (aYO : ∀ k, HasFDerivAt (fun w => extChartAt (𝓡 n) (p k) (dQ k w))
      (L k).toContinuousLinearMap 0)
    (beR : ∀ k w, w ∈ Metric.ball 0 R →
      ((F k).metric 0).og (fun s : ℝ => dQ k (s • w))
        {s : ℝ | s • w ∈ Metric.ball 0 R})
    (oM : ∀ k w, w ∈ Metric.ball 0 R → ∀ s ∈ Icc (0 : ℝ) 1,
      ((F k).metric 0).cV (dQ k (s • w))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun a : ℝ => dQ k (a • w)) s 1) = ‖w‖)
    (yP : ∀ k x, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * rho) →
      ∀ v, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ((F k).metric 0).c7 (dQ k) x v v ∧
        ((F k).metric 0).c7 (dQ k) x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2)
    (kq : ∀ k t, t ∈ Icc (-tau) 0 → ∀ x : M k,
      ((F k).connection t).iQ x ≤ K)
    (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (qO : ∀ m k t, t ∈ Icc (-tau) 0 → ∀ x ∈ Metric.ball 0 R,
      ((F k).connection t).aah m (dQ k x) ≤ C m) :
    letI : Nonempty (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rho) :=
      ⟨⟨0, Metric.mem_ball_self jD⟩⟩
    Nonempty (cge F (Metric.ball 0 rho) Metric.isOpen_ball
      (fun k x => dQ k x)) := by
  classical
  let V : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 rho
  let idR : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (2 * rho)
  let U0 : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 R
  let hV : IsOpen V := Metric.isOpen_ball
  let : Nonempty V := ⟨⟨0, Metric.mem_ball_self jD⟩⟩
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  have llD : idR ⊆ U0 := Metric.closedBall_subset_ball atx
  have llE : V ⊆ idR :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hVU : V ⊆ U0 := llE.trans llD
  let e : ∀ k, V → M k := fun k x => dQ k x
  let param := fun k => aeT (fun _ : Unit => V) (fun _ => hV)
    (i := ()) (e k)
  have he : ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k) := by
    intro k x
    exact (Poincare.bHw (𝓡 n) V hV ∞ x).comp (𝓡 n) (M k)
      ((dQ k).isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ ((hsource k).symm ▸ hVU x.property))
  have u7 (k : ℕ) : EqOn (param k) (dQ k) V := by
    intro x hx
    exact a6H (fun _ : Unit => V) (fun _ => hV) (e k) ⟨x, hx⟩
  have hcoeff (k : ℕ) (t : ℝ) :
      EqOn (((F k).metric t).c7 (param k))
        (((F k).metric t).c7 (dQ k)) V := by
    intro x hx
    exact ((F k).metric t).esS₉₉
      (Filter.mem_of_superset (hV.mem_nhds hx) (u7 k))
  let alpha := Real.exp (-2 * (n : ℝ) * K * tau) * (1 / 4)
  let beta := Real.exp (2 * (n : ℝ) * K * tau) * (9 / 4)
  have ha : 0 < alpha := mul_pos (Real.exp_pos _) (by norm_num)
  have hb : 0 ≤ beta := (mul_pos (Real.exp_pos _) (by norm_num)).le
  have hell : ∀ k t, t ∈ Icc (-tau) 0 → ∀ x ∈ idR, ∀ v,
      alpha * ‖v‖ ^ 2 ≤ ((F k).metric t).c7 (dQ k) x v v ∧
        ((F k).metric t).c7 (dQ k) x v v ≤ beta * ‖v‖ ^ 2 := by
    intro k t ht x hx v
    exact jBd (F k) kB hK (dQ k) x
      (fun s hs => kq k s hs _) (yP k x hx) ht v
  have hsmooth (k : ℕ) : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (dQ k) U0 := by
    simpa only [hsource k] using (dQ k).contMDiffOn
  have bEO (k : ℕ) (x) (hx : x ∈ U0) :
      (mfderiv (𝓡 n) (𝓡 n) (dQ k) x).IsInvertible :=
    ⟨((dQ k).isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      ((hsource k).symm ▸ hx)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have oC (m : ℕ) : ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ k in atTop, ∀ x ∈ idR,
      ‖iteratedFDeriv ℝ m (((F k).metric 0).c7 (dQ k)) x‖ ≤ Z := by
    obtain ⟨Z, hZ, hbound⟩ := u71
      n m (by linarith : 0 < 2 * rho) atx C hC
    refine ⟨Z, hZ, Eventually.of_forall fun k => ?_⟩
    exact hbound ((F k).metric 0) ((F k).connection 0) (p k) (L k) (dQ k)
      (hsource k) (hzero k) (hL k) (aYO k) (beR k) (oM k)
      (fun m _ x hx => qO m k 0 ⟨by linarith, le_rfl⟩ x hx)
  have aIE := jBe atTop kB F
    (fun _ => U0) (fun _ => idR) (fun k => dQ k)
    (fun _ => Metric.isOpen_ball) (fun _ => llD) hsmooth bEO ha hb
    (Eventually.of_forall hell)
    (fun m => ⟨C m, hC m, Eventually.of_forall fun k t ht x hx =>
      qO m k t (Ioo_subset_Icc_self ht) x (llD hx)⟩) oC
  apply u77 F V hV e kB
    (convex_ball _ _) he ha
  · refine Eventually.of_forall fun k t ht x hx v => ?_
    rw [hcoeff k t hx]
    exact (hell k t ht x (llE hx) v).1
  · intro K0 _hK0 hsub m
    obtain ⟨Z, _hZ, hbound⟩ := aIE m
    refine ⟨Z, hbound.mono fun k hk z hz => ?_⟩
    have heq : EqOn
        (fun z => ((F k).metric z.1).c7 (param k) z.2)
        (fun z => ((F k).metric z.1).c7 (dQ k) z.2)
        (Icc (-tau) 0 ×ˢ V) := fun z hz => hcoeff k z.1 hz.2
    rw [(heq.iteratedFDerivWithin m) (hsub hz),
      gxH
        (fun z => ((F k).metric z.1).c7 (dQ k) z.2) m hV
        Metric.isOpen_ball (hsub hz).2 (hVU (hsub hz).2)]
    exact hk z ⟨(hsub hz).1, llE (hsub hz).2⟩
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter PoincareMT.adN PoincareMT.aaI
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.cge
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qc (Qa ℝ (Fin n)) (M k)]
  [∀ k, Qd (𝓡 n) ∞ (M k)]
  {tau : ℝ} {F : ∀ k, bY n (M k) (Icc (-tau) 0)}
  {V : Set (Qa ℝ (Fin n))} {hV : IsOpen V} [Nonempty V]
  {e : ∀ k, V → M k}
omit [∀ k, Qd (𝓡 n) ∞ (M k)] in
private theorem da6
    (he : letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k)) (k : ℕ) :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞
      (aeT (fun _ : Unit => V) (fun _ => hV) (i := ()) (e k)) V := by
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  exact caY (fun _ : Unit => V) (fun _ => hV)
    (he k).contMDiff
omit [∀ k, Qd (𝓡 n) ∞ (M k)] in
private theorem idH
    (he : letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k))
    (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) :
    (mfderiv (𝓡 n) (𝓡 n)
      (aeT (fun _ : Unit => V) (fun _ => hV) (i := ()) (e k)) x).IsInvertible := by
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  have hd := cRn (fun _ : Unit => V) (fun _ => hV)
    (i := ()) (⟨x, hx⟩ : V) ((he k).contMDiff ⟨x, hx⟩)
  rw [hd]
  exact ⟨(he k ⟨x, hx⟩).mfderivToContinuousLinearEquiv (by simp), rfl⟩
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1800000 in
theorem fNP (L : cge F V hV e) (kB : 0 < tau)
    (he : letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k))
    (t : ℝ) (ht : t ∈ Icc (-tau) 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) :
    Tendsto (fun k => aax
      (((F (L.subsequence k)).metric t).c7
        (aeT (fun _ : Unit => V) (fun _ => hV)
          (i := ()) (e (L.subsequence k)))) x) atTop
      (𝓝 (aax (fun y => L.coefficients (t, y)) x)) := by
  have hJ : UniqueDiffOn ℝ (Icc (-tau) 0) := uniqueDiffOn_Icc (by linarith)
  have hs (k : ℕ) : ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) => ((F k).metric z.1).c7
        (aeT (fun _ : Unit => V) (fun _ => hV) (i := ()) (e k)) z.2)
      (Icc (-tau) 0 ×ˢ V) :=
    (F k).smooth.c0S hV
      (da6 he k)
  apply llo (K := {x}) _ (mem_singleton x)
  intro m _
  have hsub : {(t, x)} ⊆ Icc (-tau) 0 ×ˢ V := singleton_subset_iff.mpr ⟨ht, hx⟩
  have h := (L.aX1 m {(t, x)} isCompact_singleton hsub).bPq
    hJ hV hsub (Eventually.of_forall fun k => hs (L.subsequence k))
    L.dnu (by exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top))
  apply (h.comp (fun y => (t, y))).mono
  intro y hy
  rcases mem_singleton_iff.mp hy with rfl
  exact mem_singleton (t, y)
theorem oO9 (L : cge F V hV e)
    (t : ℝ) (ht : t ∈ Icc (-tau) 0) :
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ x : V, (L.flow.metric t).c7 (extChartAt (𝓡 n) x).symm =ᶠ[𝓝 x.val]
      (fun p => L.coefficients (t, p)) := by
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro x
  filter_upwards [hV.mem_nhds x.property] with p hp
  rw [RiemannianMetric.dx3 V hV
    (L.flow.metric t) x ⟨p, hp⟩]
  ext v w
  exact L.dnv t ht ⟨p, hp⟩ v w
theorem fgz (L : cge F V hV e) (kB : 0 < tau)
    (he : letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k)) :
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ t ∈ Icc (-tau) 0, ∀ (x : V) (v w : EuclideanSpace ℝ (Fin n)),
      Tendsto (fun k => ((F (L.subsequence k)).metric t).c7
        (aeT (fun _ : Unit => V) (fun _ => hV)
          (i := ()) (e (L.subsequence k))) x v w) atTop
        (𝓝 ((L.flow.metric t).inner x v w)) := by
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro t ht x v w
  have hcoeff : Tendsto (fun k => ((F (L.subsequence k)).metric t).c7
      (aeT (fun _ : Unit => V) (fun _ => hV)
        (i := ()) (e (L.subsequence k))) x.val) atTop
      (𝓝 (L.coefficients (t, x.val))) := by
    simpa only [aax] using
      (L.fNP kB he t ht x.property).fst_nhds
  rw [L.dnv t ht x v w]
  exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
    (((ContinuousLinearMap.apply ℝ (_ →L[ℝ] ℝ) v).continuous.tendsto _).comp hcoeff)
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2400000 in
theorem jA5 (L : cge F V hV e) (kB : 0 < tau)
    (he : letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k)) :
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ t ∈ Icc (-tau) 0, ∀ (x : V) (v w y z : EuclideanSpace ℝ (Fin n)),
      let param := fun k => aeT (fun _ : Unit => V) (fun _ => hV)
        (i := ()) (e (L.subsequence k))
      Tendsto (fun k => ((F (L.subsequence k)).connection t).jW
        (param k x) (mfderiv (𝓡 n) (𝓡 n) (param k) x v)
        (mfderiv (𝓡 n) (𝓡 n) (param k) x w)
        (mfderiv (𝓡 n) (𝓡 n) (param k) x y)
        (mfderiv (𝓡 n) (𝓡 n) (param k) x z)) atTop
        (𝓝 ((L.flow.connection t).jW x v w y z)) := by
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro t ht x v w y z
  let c := extChartAt (𝓡 n) x
  have hc : c.target = V := fNQ
    (fun _ : Unit => V) (fun _ => hV) () x
  have hs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm V :=
    (contMDiffOn_extChartAt_symm x).mono (fun _ hp => hc.symm ▸ hp)
  have hi (p) (hp : p ∈ V) : (mfderiv (𝓡 n) (𝓡 n) c.symm p).IsInvertible := by
    have hp' : p ∈ c.target := hc.symm ▸ hp
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hp'
  have iJ : (L.flow.metric t).c7 c.symm =ᶠ[𝓝 x.val]
      (fun p => L.coefficients (t, p)) := L.oO9 t ht x
  have hj := L.fNP kB he t ht x.property
  have hconv := oPa
    (fun k => (F (L.subsequence k)).connection t) (L.flow.connection t) hV x.property
    (fun k => da6 he (L.subsequence k))
    (fun k _ hp => idH he (L.subsequence k) hp) hs hi
    (by simpa only [aax, iJ.self_of_nhds] using hj.fst_nhds)
    (by simpa only [aax, iJ.fderiv_eq] using hj.snd_nhds.fst_nhds)
    (by simpa only [aax, iJ.fderiv.fderiv_eq]
      using hj.snd_nhds.snd_nhds) v w y z
  have hd := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
  change mfderiv (𝓡 n) (𝓡 n) c.symm (x.val) = ContinuousLinearMap.id ℝ _ at hd
  have hx : c.symm x.val = x := (extChartAt (𝓡 n) x).left_inv (mem_extChartAt_source x)
  have hvalue : (L.flow.connection t).jW (c.symm x.val)
      (mfderiv (𝓡 n) (𝓡 n) c.symm x.val v) (mfderiv (𝓡 n) (𝓡 n) c.symm x.val w)
      (mfderiv (𝓡 n) (𝓡 n) c.symm x.val y) (mfderiv (𝓡 n) (𝓡 n) c.symm x.val z) =
      (L.flow.connection t).jW x v w y z := by
    rw [hd]
    change (L.flow.connection t).jW (c.symm x.val) v w y z = _
    exact congrArg (fun p : V => (L.flow.connection t).jW p
      (show EuclideanSpace ℝ (Fin n) from v) w y z) hx
  simpa only [hvalue] using hconv
end PoincareMT.nF.cge
namespace PoincareMT.nF.cge
variable {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qc (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qd (𝓡 3) ∞ (M k)]
  {tau : ℝ} {F : ∀ k, bY 3 (M k) (Icc (-tau) 0)}
  {V : Set (Qa ℝ (Fin 3))} {hV : IsOpen V} [Nonempty V]
  {e : ∀ k, V → M k}
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2400000 in
theorem u7D (L : cge F V hV e) (kB : 0 < tau)
    (he : letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e k)) :
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∀ t ∈ Icc (-tau) 0, ∀ x : V,
      Tendsto (fun k => ((F (L.subsequence k)).connection t).aF
        (e (L.subsequence k) x)) atTop (𝓝 ((L.flow.connection t).aF x)) := by
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  intro t ht x
  let c := extChartAt (𝓡 3) x
  have hc : c.target = V := fNQ
    (fun _ : Unit => V) (fun _ => hV) () x
  have hx : x.val ∈ c.target := hc.symm ▸ x.property
  have hcx : c.symm x.val = x := (extChartAt (𝓡 3) x).left_inv (mem_extChartAt_source x)
  have iJ : (L.flow.metric t).c7 c.symm =ᶠ[𝓝 x.val]
      (fun p => L.coefficients (t, p)) := L.oO9 t ht x
  have hj := L.fNP kB he t ht x.property
  have hj' : Tendsto (fun k => aax
      (((F (L.subsequence k)).metric t).c7
        (aeT (fun _ : Unit => V) (fun _ => hV)
          (i := ()) (e (L.subsequence k)))) x.val) atTop
      (𝓝 (aax ((L.flow.metric t).c7 c.symm) x.val)) := by
    simpa only [aax, iJ.self_of_nhds, iJ.fderiv_eq,
      iJ.fderiv.fderiv_eq] using hj
  have yA := (iG.ctD
    (J := aax ((L.flow.metric t).c7 c.symm) x.val)
    ((L.flow.metric t).aDh x hx)).continuousAt.tendsto.comp hj'
  have abE : iG.aFc
      (aax ((L.flow.metric t).c7 c.symm) x.val) =
      (L.flow.connection t).aF x := by
    rw [iG.dBB (L.flow.connection t)
      (isOpen_extChartAt_target x) (contMDiffOn_extChartAt_symm x)
      (fun y hy => by
        simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
          isInvertible_mfderivWithin_extChartAt_symm hy) hx, hcx]
  rw [abE] at yA
  apply yA.congr'
  exact Eventually.of_forall fun k => by
    simpa only [a6H, Function.comp_apply] using
      iG.dBB ((F (L.subsequence k)).connection t)
        hV (da6 he (L.subsequence k))
        (fun _ hy => idH he (L.subsequence k) hy) x.property
end PoincareMT.nF.cge
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter PoincareMT.adN
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qc (Qa ℝ (Fin n)) (M k)]
  [∀ k, Qd (𝓡 n) ∞ (M k)]
  {tau : ℝ} {F : ∀ k, bY n (M k) (Icc (-tau) 0)}
  {V : Set (Qa ℝ (Fin n))} {hV : IsOpen V} [Nonempty V]
  {e : ∀ k, V → M k}
set_option synthInstance.maxHeartbeats 800000 in
theorem cge.oPe
    (L : cge F V hV e)
    (f : ∀ k, Qa ℝ (Fin n) → M k)
    (hf : ∀ k (x : V), f k x = e k x)
    {t : ℝ} (ht : t ∈ Icc (-tau) 0)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K) (hKV : K ⊆ V) :
    TendstoUniformlyOn
      (fun k x => ((F (L.subsequence k)).metric t).c7
        (f (L.subsequence k)) x)
      (fun x => L.coefficients (t, x)) atTop K := by
  let param := fun k => aeT (fun _ : Unit => V) (fun _ => hV)
    (i := ()) (e k)
  have u7 (k : ℕ) : EqOn (param k) (f k) V := by
    intro x hx
    exact (a6H (fun _ : Unit => V) (fun _ => hV)
      (e k) ⟨x, hx⟩).trans (hf k ⟨x, hx⟩).symm
  have af3 : ({t} ×ˢ K : Set (ℝ × Qa ℝ (Fin n))) ⊆
      Icc (-tau) 0 ×ˢ V := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    rcases mem_singleton_iff.mp hs with rfl
    exact ⟨ht, hKV hx⟩
  have nQ := L.aX1 0 ({t} ×ˢ K) (isCompact_singleton.prod hK) af3
  have heval := (ContinuousMultilinearMap.uniformContinuous_eval_const
    (0 : Fin 0 → ℝ × Qa ℝ (Fin n))).comp_tendstoUniformlyOn nQ
  have hzero : TendstoUniformlyOn
      (fun k z => ((F (L.subsequence k)).metric z.1).c7
        (param (L.subsequence k)) z.2) L.coefficients atTop ({t} ×ˢ K) := by
    simpa only [Function.comp_def, iteratedFDerivWithin_zero_apply] using heval
  have sO : TendstoUniformlyOn
      (fun k x => ((F (L.subsequence k)).metric t).c7
        (param (L.subsequence k)) x)
      (fun x => L.coefficients (t, x)) atTop K := by
    exact (hzero.comp (fun x => (t, x))).mono
      (fun x hx => ⟨mem_singleton t, hx⟩)
  apply sO.congr
  refine Eventually.of_forall fun k x hx => ?_
  exact ((F (L.subsequence k)).metric t).esS₉₉
    (Filter.mem_of_superset (hV.mem_nhds (hKV hx)) (u7 (L.subsequence k)))
theorem cge.u7Z
    (L : cge F V hV e)
    (f : ∀ k, Qa ℝ (Fin n) → M k)
    (hf : ∀ k (x : V), f k x = e k x)
    {t : ℝ} (ht : t ∈ Icc (-tau) 0)
    {K : Set (Qa ℝ (Fin n))} (hK : Qm K) (hKV : K ⊆ V)
    {alpha beta : ℝ}
    (hbound : ∀ k x, x ∈ K → ∀ v,
      alpha * ‖v‖ ^ 2 ≤ ((F k).metric t).c7 (f k) x v v ∧
        ((F k).metric t).c7 (f k) x v v ≤ beta * ‖v‖ ^ 2) :
    ∀ x ∈ K, ∀ v,
      alpha * ‖v‖ ^ 2 ≤ L.coefficients (t, x) v v ∧
        L.coefficients (t, x) v v ≤ beta * ‖v‖ ^ 2 := by
  intro x hx v
  have hpoint := (L.oPe f hf ht hK hKV).tendsto_at hx
  have hvalue := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp
    (((ContinuousLinearMap.apply ℝ (_ →L[ℝ] ℝ) v).continuous.tendsto _).comp hpoint)
  exact ⟨ge_of_tendsto hvalue (Eventually.of_forall fun k =>
    (hbound (L.subsequence k) x hx v).1),
    le_of_tendsto hvalue (Eventually.of_forall fun k =>
      (hbound (L.subsequence k) x hx v).2)⟩
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology NNReal Manifold ContDiff
universe u
namespace PoincareMT.nF
variable {n : ℕ} {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    [∀ k, Qc (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qd (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
    {δ R ρ : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k → bS0 (g k) (p k)
      (δ j) (R j) (ρ j) (N j))
private noncomputable def oPC (k j : ℕ) (hjk : j ≤ k) (l : ℕ)
    (x : ball (0 : Qa ℝ (Fin n)) 1) : M k :=
  (cover k j hjk).a6I ⟨l % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ x
noncomputable def bcn (k i : ℕ)
    (x : ball (0 : Qa ℝ (Fin n)) 1) : M k :=
  oPC cover k (min (Nat.unpair i).1 k) (min_le_right _ _)
    (Nat.unpair i).2 x
theorem llY (k i : ℕ) (hik : (Nat.unpair i).1 ≤ k) :
    bcn cover k i =
      (cover k (Nat.unpair i).1 hik).a6I
        ⟨(Nat.unpair i).2 % (N (Nat.unpair i).1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  funext x
  simp only [bcn, min_eq_left hik]
  rfl
theorem llK (k j : ℕ) (hjk : j ≤ k) (l : Fin (N j + 1)) :
    bcn cover k (Nat.pair j l) = (cover k j hjk).a6I l := by
  funext x
  simp only [bcn, Nat.unpair_pair, min_eq_left hjk]
  simp only [oPC, Nat.mod_eq_of_lt l.isLt]
theorem llJ (k : ℕ) :
    bcn cover k 0 ⟨0, by simp⟩ = p k := by
  change bcn cover k (Nat.pair 0 (0 : Fin (N 0 + 1))) ⟨0, by simp⟩ = _
  rw [llK cover k 0 (Nat.zero_le k) (0 : Fin (N 0 + 1))]
  simp only [bS0.a6I, smul_zero]
  exact ((cover k 0 (Nat.zero_le k)).map_zero 0).trans
    (cover k 0 (Nat.zero_le k)).dRd
theorem llI
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (k i : ℕ) :
    letI : Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n))
        (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isOpen_ball.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (bcn cover k i) :=
  (cover k _ (min_le_right _ _)).gxD (hρ _) (hρR _) _
theorem jBh
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (k i : ℕ) :
    Topology.IsOpenEmbedding (bcn cover k i) :=
  (cover k _ (min_le_right _ _)).jA9 (hρ _) (hρR _) _
theorem u8D
    (hdist : ∀ k (x y : M k), edist x y = (g k).edist x y)
    (hρ : ∀ j, 0 < ρ j) (i : ℕ) :
    ∃ L : ℝ≥0, ∃ c : ℝ, 0 < c ∧
      (∀ k, LipschitzWith L (bcn cover k i)) ∧
      ∀ k x y, c * dist x y ≤
        dist (bcn cover k i x) (bcn cover k i y) := by
  classical
  let S := Finset.range ((Nat.unpair i).1 + 1)
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  let upper := fun j => Real.sqrt (9 / 4 : ℝ) * (ρ j / 2)
  let lower := fun j => Real.sqrt (1 / 4 : ℝ) * (ρ j / 2)
  have j4 (j : ℕ) : 0 ≤ upper j :=
    mul_nonneg (Real.sqrt_nonneg _) (half_pos (hρ j)).le
  have jG (j : ℕ) : 0 < lower j :=
    mul_pos (Real.sqrt_pos.2 (by norm_num)) (half_pos (hρ j))
  let B := S.sup' hS upper
  have hB : 0 ≤ B := (j4 0).trans (Finset.le_sup' upper (by simp [S]))
  let c := S.inf' hS lower
  have hc : 0 < c := (Finset.lt_inf'_iff hS).2 (fun j _ => jG j)
  have hreal (k : ℕ) (x y : M k) : ((g k).edist x y).toReal = dist x y := by
    rw [← hdist, ← dist_edist]
  refine ⟨⟨B, hB⟩, c, hc, ?_, ?_⟩
  · intro k
    have hj : min (Nat.unpair i).1 k ∈ S :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := ((cover k _ (min_le_right _ _)).fNS
      (hρ _) ⟨(Nat.unpair i).2 % (N (min (Nat.unpair i).1 k) + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩ x y).2
    rw [hreal] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' upper hj) dist_nonneg)
  · intro k x y
    have hj : min (Nat.unpair i).1 k ∈ S :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
    have h := ((cover k _ (min_le_right _ _)).fNS
      (hρ _) ⟨(Nat.unpair i).2 % (N (min (Nat.unpair i).1 k) + 1),
        Nat.mod_lt _ (Nat.succ_pos _)⟩ x y).1
    rw [hreal] at h
    exact (mul_le_mul_of_nonneg_right (Finset.inf'_le lower hj) dist_nonneg).trans h
theorem oPD
    (hdist : ∀ k (x y : M k), edist x y = (g k).edist x y)
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, 2 * ρ j < R j) (i : ℕ) :
    ∃ B : ℝ, ∀ k x, dist (p k) (bcn cover k i x) ≤ B := by
  classical
  let S := Finset.range ((Nat.unpair i).1 + 1)
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  let bound := fun j => (ρ j / 2) * (N j + 1 : ℕ) + ρ j / 2
  refine ⟨S.sup' hS bound, ?_⟩
  intro k x
  have hj : min (Nat.unpair i).1 k ∈ S :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
  have h := (cover k _ (min_le_right _ _)).u88 (hdist k) (hρ _) (hρR _)
    ⟨(Nat.unpair i).2 % (N (min (Nat.unpair i).1 k) + 1),
      Nat.mod_lt _ (Nat.succ_pos _)⟩ (axo.b1f (hρ _) x)
  exact h.trans (Finset.le_sup' bound hj)
theorem u8F
    (hdist : ∀ k (x y : M k), edist x y = (g k).edist x y)
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, 2 * ρ j < R j)
    (i j : ℕ) :
    ∃ B : ℝ, ∀ k x y,
      dist (bcn cover k i x) (bcn cover k j y) ≤ B := by
  obtain ⟨A, hA⟩ := oPD cover hdist hρ hρR i
  obtain ⟨B, hB⟩ := oPD cover hdist hρ hρR j
  exact ⟨A + B, fun k x y => (dist_triangle_left _ _ (p k)).trans
    (add_le_add (hA k x) (hB k y))⟩
theorem u81
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (i : ℕ) :
    ∀ᶠ k in atTop, ∀ x,
      bcn cover k i x ∈
        aYY (g k) (p k) (2 * δ (Nat.unpair i).1) := by
  filter_upwards [eventually_ge_atTop (Nat.unpair i).1] with k hk x
  rw [llY cover k i hk]
  exact (cover k _ hk).u8p (hρ _) (hρR _) _ x
theorem u80 (hρ : ∀ j, 0 < ρ j) (j : ℕ) :
    ∃ S : Finset ℕ,
      ∃ K : ℕ → Set (ball (0 : Qa ℝ (Fin n)) 1),
        (∀ i ∈ S, Qm (K i)) ∧
          ∀ᶠ k in atTop, aYY (g k) (p k) (4 * δ j) ⊆
            ⋃ i ∈ S, bcn cover k i '' K i := by
  classical
  let K : Set (ball (0 : Qa ℝ (Fin n)) 1) :=
    {x | ‖(x : Qa ℝ (Fin n))‖ ≤ 1 / 4}
  have hK : Qm K := by
    rw [Subtype.isCompact_iff]
    have himage : Subtype.val '' K = closedBall (0 : Qa ℝ (Fin n)) (1 / 4) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact mem_closedBall_zero_iff.mpr hy
      · intro hx
        refine ⟨⟨x, mem_ball_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num))⟩,
          mem_closedBall_zero_iff.mp hx, rfl⟩
    rw [himage]
    exact isCompact_closedBall _ _
  let S := Finset.univ.image (fun l : Fin (N j + 1) => Nat.pair j l)
  refine ⟨S, fun _ => K, fun _ _ => hK, ?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk
  intro y hy
  obtain ⟨l, x, hx, hxy⟩ := mem_iUnion.mp ((cover k j hk).idL (hρ j) hy)
  refine mem_iUnion₂.mpr ⟨Nat.pair j l, Finset.mem_image.mpr
    ⟨l, Finset.mem_univ _, rfl⟩, x, hx, ?_⟩
  rw [llK cover k j hk l]
  exact hxy
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.asG
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qc (Qa ℝ (Fin n)) (M k)]
  [∀ k, Qd (𝓡 n) ∞ (M k)]
  {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
  {ι : Type*} [Finite ι]
theorem oPE (G : asG g p) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : ι → G.f9.carrier) (K : ι → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i, IsCompact (K i)) → (∀ i, K i ⊆ (extChartAt (𝓡 n) (q i)).target) →
      ∀ m : ℕ, ∃ a b B : ℝ, 0 < a ∧ 0 < b ∧ 1 ≤ B ∧
        ∀ i x, x ∈ K i →
          (∀ v : EuclideanSpace ℝ (Fin n),
            a * ‖v‖ ^ 2 ≤ G.adP.c7
              (extChartAt (𝓡 n) (q i)).symm x v v ∧
            G.adP.c7
              (extChartAt (𝓡 n) (q i)).symm x v v ≤ b * ‖v‖ ^ 2) ∧
          ∀ r ≤ m, ‖iteratedFDeriv ℝ r (G.adP.c7
            (extChartAt (𝓡 n) (q i)).symm) x‖ ≤ B := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q K hK htarget m
  obtain ⟨a, b, B, ha, hb, hB, htail⟩ :=
    G.oPn q K hK htarget m
  refine ⟨a, b, B, ha, hb, hB, ?_⟩
  intro i x hx
  constructor
  · intro v
    have hcoeff := (G.jBr
      (q i) (K i) (hK i) (htarget i)).tendsto_at hx
    have heval : Continuous (fun B : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => B v v) :=
      (continuous_id.clm_apply continuous_const).clm_apply continuous_const
    have hvalue := heval.continuousAt.tendsto.comp hcoeff
    exact ⟨ge_of_tendsto hvalue (htail.mono fun k hk => (hk i x hx).1 v |>.1),
      le_of_tendsto hvalue (htail.mono fun k hk => (hk i x hx).1 v |>.2)⟩
  · intro r hr
    exact le_of_tendsto
      (((G.cRq (q i) r (K i) (hK i) (htarget i)).tendsto_at hx).norm)
      (htail.mono fun k hk => (hk i x hx).2 r hr)
end PoincareMT.nF.asG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
private theorem u8y
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M) (p : U)
    {r : ℝ} (hp : p ∈ baB (ag0 g U) r)
    {γ : ℝ → M} (hγ : Qr 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1))
    (h0 : γ 0 = (p : M)) (hlen : g.pathELength γ 0 1 < ENNReal.ofReal r) :
    MapsTo γ (Icc (0 : ℝ) 1) (U : Set M) := by
  let h := ag0 g U
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : U → Type _) :=
    ⟨h.toRiemannianMetric⟩
  have hfinite : g.pathELength γ 0 1 ≠ ⊤ := ne_top_of_lt (hlen.trans_le le_top)
  obtain ⟨s, hLs, hsr⟩ := exists_between (ENNReal.toReal_lt_of_lt_ofReal hlen)
  have hs : 0 < s := ENNReal.toReal_nonneg.trans_lt hLs
  have tO : g.pathELength γ 0 1 < ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff hs).mpr hLs
  let K : Set M := (Subtype.val : U → M) '' closure (h.ball p s)
  have hK : Qm K := (hp s hsr).image continuous_subtype_val
  have hKU : K ⊆ (U : Set M) := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have h0U : γ 0 ∈ (U : Set M) := by rw [h0]; exact p.property
  intro t ht
  by_contra htU
  let F : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' (U : Set M)ᶜ
  have hF : Qm F := isCompact_Icc.of_isClosed_subset
    (hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc U.isOpen.isClosed_compl)
    inter_subset_left
  obtain ⟨c, hc, asM⟩ := hF.exists_isLeast ⟨t, ht, htU⟩
  have hcpos : 0 < c := lt_of_le_of_ne hc.1.1 (by
    intro heq
    exact hc.2 (heq ▸ h0U))
  have aeP : MapsTo γ (Ico (0 : ℝ) c) (U : Set M) := by
    intro v hv
    by_contra hvU
    exact (not_lt_of_ge (asM ⟨⟨hv.1, hv.2.le.trans hc.1.2⟩, hvU⟩)) hv.2
  have hprefix : MapsTo γ (Ico (0 : ℝ) c) K := by
    intro v hv
    have hγv : Qr 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) v) :=
      hγ.mono (Icc_subset_Icc le_rfl (hv.2.le.trans hc.1.2))
    have hγU : MapsTo γ (Icc (0 : ℝ) v) (U : Set M) := by
      intro w hw
      exact aeP ⟨hw.1, hw.2.trans_lt hv.2⟩
    obtain ⟨η, hη, heq, uj⟩ :=
      gxJ g U hv.1 hγv hγU
    have hη0 : η 0 = p := Subtype.ext ((heq (left_mem_Icc.mpr hv.1)).trans h0)
    have hdist : h.edist p (η v) ≤ h.pathELength η 0 v :=
      Manifold.riemannianEDist_le_pathELength hη hη0 rfl hv.1
    have hmono : g.pathELength γ 0 v ≤ g.pathELength γ 0 1 :=
      Manifold.pathELength_mono le_rfl (hv.2.le.trans hc.1.2)
    have hball : η v ∈ h.ball p s := by
      change h.edist p (η v) < ENNReal.ofReal s
      exact hdist.trans_lt (uj.trans_le hmono |>.trans_lt tO)
    exact ⟨η v, subset_closure hball, heq (right_mem_Icc.mpr hv.1)⟩
  have hγc : Qh γ (closure (Ico (0 : ℝ) c)) := by
    rw [closure_Ico hcpos.ne]
    exact hγ.continuousOn.mono (Icc_subset_Icc le_rfl hc.1.2)
  have hclosed : MapsTo γ (Icc (0 : ℝ) c) K := by
    simpa only [closure_Ico hcpos.ne, hK.isClosed.closure_eq] using
      hprefix.closure_of_continuousOn hγc
  exact hc.2 (hKU (hclosed (right_mem_Icc.mpr hcpos.le)))
theorem jBi
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M) (p : U)
    {r : ℝ} (hp : p ∈ baB (ag0 g U) r) :
    g.ball (p : M) r ⊆ (U : Set M) := by
  intro q hq
  obtain ⟨γ, h0, h1, hγ, hlen, _⟩ := g.cY5 (p : M) q hq
  have hmaps := u8y g U p hp hγ h0 hlen
  simpa only [h1] using hmaps (right_mem_Icc.mpr zero_le_one)
theorem u8z
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M) (p : U)
    {r : ℝ} (hp : p ∈ baB (ag0 g U) r) :
    (ag0 g U).ball p r =
      (Subtype.val : U → M) ⁻¹' g.ball (p : M) r :=
  fgC g U p
    (jBi g U p hp)
theorem jBj
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M) (p : U)
    {r : ℝ} (hp : p ∈ baB (ag0 g U) r) :
    (Subtype.val : U → M) '' (ag0 g U).ball p r =
      g.ball (p : M) r := by
  rw [u8z g U p hp]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, jBi g U p hp hx⟩, hx, rfl⟩
variable [Qx M] [BorelSpace M] [T3Space M] [SecondCountableTopology M]
theorem oPs
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M) (p : U)
    {r : ℝ} (hp : p ∈ baB (ag0 g U) r) :
    (ag0 g U).e6 ((ag0 g U).ball p r) =
      g.e6 (g.ball (p : M) r) := by
  let h := ag0 g U
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : U → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : Ja (Qa ℝ (Fin 3))
      (Qf (𝓡 3) : U → Type _) :=
    ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace U := EMetricSpace.ofRiemannianMetric (𝓡 3) U
  have hball : Qy (h.ball p r) := by
    change MeasurableSet {q : U | edist p q < ENNReal.ofReal r}
    exact (isOpen_lt (continuous_const.edist continuous_id) continuous_const).measurableSet
  rw [llL g U hball,
    jBj g U p hp]
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.asG
open aaI
variable {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qc (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qd (𝓡 3) ∞ (M k)]
  {g : ∀ k, RiemannianMetric 3 (M k)} {p : ∀ k, M k}
theorem llZ
    (G : asG g p) (D : ∀ k, aO (g k)) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : G.f9.carrier) (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)),
      x ∈ (extChartAt (𝓡 3) q).target →
      (extChartAt (𝓡 3) q).symm x ∈ G.exhaustion k →
      iG.aFc (aax ((g (G.subsequence k)).c7
        (G.embedding k ∘ (extChartAt (𝓡 3) q).symm)) x) =
        (D (G.subsequence k)).aF
          (G.embedding k ((extChartAt (𝓡 3) q).symm x)) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q k x hx agz
  let c := extChartAt (𝓡 3) q
  let U := c.target ∩ c.symm ⁻¹' G.exhaustion k
  have hU : IsOpen U :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) (G.ae9 k)
  have lC (y) (hy : y ∈ U) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm y :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hy.1)
  have hmap (y) (hy : y ∈ U) :
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (G.embedding k) (c.symm y) :=
    G.aRj k ⟨c.symm y, hy.2⟩
  have hsmooth : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (G.embedding k ∘ c.symm) U :=
    fun y hy => ((hmap y hy).contMDiffAt.comp y (lC y hy)).contMDiffWithinAt
  have bEO (y) (hy : y ∈ U) :
      (mfderiv (𝓡 3) (𝓡 3) (G.embedding k ∘ c.symm) y).IsInvertible := by
    rw [mfderiv_comp y ((hmap y hy).mdifferentiableAt (by simp))
      ((lC y hy).mdifferentiableAt (by simp))]
    have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hy.1
    exact (show (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) (c.symm y)).IsInvertible from
      ⟨(hmap y hy).mfderivToContinuousLinearEquiv (by simp), rfl⟩).comp hi
  exact iG.dBB (D (G.subsequence k))
    hU hsmooth bEO ⟨hx, agz⟩
theorem ll0
    (G : asG g p) (D : ∀ k, aO (g k)) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (D0 : aO G.adP) (q : G.f9.carrier)
      (K : Set (EuclideanSpace ℝ (Fin 3))), IsCompact K →
      K ⊆ (extChartAt (𝓡 3) q).target →
      TendstoUniformlyOn
        (fun k x => (D (G.subsequence k)).aF
          (G.embedding k ((extChartAt (𝓡 3) q).symm x)))
        (fun x => D0.aF ((extChartAt (𝓡 3) q).symm x)) atTop K := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 q K hK htarget
  let c := extChartAt (𝓡 3) q
  let B0 := G.adP.c7 c.symm
  have afe : ContinuousOn (aax B0) K := by
    intro x hx
    have hB : ContDiffAt ℝ ∞ B0 x :=
      (G.adP.apf q).contDiffAt
        ((isOpen_extChartAt_target q).mem_nhds (htarget hx))
    have hD : ContDiffAt ℝ ∞ (fderiv ℝ B0) x := hB.fderiv_right (by simp)
    have hJ := hB.continuousAt.prodMk
      (hD.continuousAt.prodMk (hD.fderiv_right (m := ∞) (by simp)).continuousAt)
    exact hJ.continuousWithinAt
  have qO := oPl
    (fun m _ => G.cRq q m K hK htarget)
  have hscalar := oPm hK afe
    (fun x hx => G.adP.aDh q (htarget hx)) qO
  have himage : IsCompact (c.symm '' K) := hK.image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono htarget)
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun j => subset_closure.trans (G.bkG j))
  obtain ⟨j, hj⟩ := himage.elim_directed_cover G.exhaustion G.ae9
    (by rw [G.aR6]; exact subset_univ _) hmono.directed_le
  have abE (x) (hx : x ∈ K) : iG.aFc (aax B0 x) =
      D0.aF (c.symm x) :=
    iG.dBB D0
      (isOpen_extChartAt_target q) (contMDiffOn_extChartAt_symm q)
      (fun y hy => by
        simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
          isInvertible_mfderivWithin_extChartAt_symm hy) (htarget hx)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro delta hdelta
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hscalar delta hdelta,
    eventually_ge_atTop j] with k hk hjk
  intro x hx
  have hsource := G.llZ D q k x
    (htarget hx) (hmono hjk (hj (mem_image_of_mem _ hx)))
  simpa only [abE x hx, hsource] using hk x hx
end PoincareMT.nF.asG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.Proofs.nF.aUz
noncomputable def etj (u a : ℝ)
    (B C : abl) : abl :=
  fun z v w => ada u z v w + a * (B z v w - C z v w)
theorem oSn (u a : ℝ)
    (B C : abl)
    (c : Qw aZ (Qa ℝ (Fin 2)))
    (p : n6) (i j : Fin 3) :
    vh (etj u a B C) c p i j =
      ab6 u c p i j + a *
        (vh B c p i j - vh C c p i j) :=
  rfl
theorem vfm {epsilon : ℝ} (u a : ℝ)
    {B C : abl}
    (hB : akJ epsilon B)
    (hC : akJ epsilon C) :
    akJ epsilon (etj u a B C) := by
  intro q i j
  simp_rw [oSn]
  have abK : Qp ℝ ∞ (fun p : n6 =>
      a * (vh B
          (chartAt (Qa ℝ (Fin 2)) q) p i j -
        vh C
          (chartAt (Qa ℝ (Fin 2)) q) p i j))
      ((chartAt (Qa ℝ (Fin 2)) q).target ×ˢ
        Ioo (-epsilon⁻¹) epsilon⁻¹) := by
    convert ContDiffOn.const_smul a ((hB q i j).sub (hC q i j)) using 1
    funext p
    simp [smul_eq_mul]
  exact (a22 u q i j).contDiffOn.add
    abK
theorem oSo (u a : ℝ)
    (B C : abl)
    (c : Qw aZ (Qa ℝ (Fin 2)))
    (p : n6) (v : Fin 2 → Fin 3) :
    abt u c (etj u a B C) 0 p v =
      a * (vh B c p (v 0) (v 1) -
        vh C c p (v 0) (v 1)) := by
  change vh _ c p (v 0) (v 1) - _ = _
  rw [oSn]
  ring
theorem vfn {epsilon u : ℝ} (hu : u < 1)
    (a : ℝ) {B C : abl}
    (hB : akJ epsilon B)
    (hC : akJ epsilon C)
    (q : aZ) (k : ℕ)
    (p : n6)
    (hp : p ∈ (chartAt (Qa ℝ (Fin 2)) q).target ×ˢ
      Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ∀ v, abt u (chartAt (Qa ℝ (Fin 2)) q)
      (etj u a B C) k p v =
      a * (abt u (chartAt (Qa ℝ (Fin 2)) q) B k p v -
        abt u (chartAt (Qa ℝ (Fin 2)) q) C k p v) := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let S := c.target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹
  have hS : IsOpen S := c.open_target.prod isOpen_Ioo
  induction k generalizing p with
  | zero =>
      intro v
      rw [oSo]
      change a * (_ - _) = a * ((_ - _) - (_ - _))
      ring
  | succ k ih =>
      intro v
      let tail : Fin (2 + k) → Fin 3 := fun b => v b.succ
      have heq : (fun y => abt u c
          (etj u a B C) k y tail) =ᶠ[𝓝 p]
          (fun y => a * (abt u c B k y tail -
            abt u c C k y tail)) := by
        filter_upwards [hS.mem_nhds hp] with y hy
        exact ih y hy tail
      have hb := (fhe hu hB q k tail).contDiffAt
        (hS.mem_nhds hp)
      have hc := (fhe hu hC q k tail).contDiffAt
        (hS.mem_nhds hp)
      have hd := ((hb.differentiableAt (by simp)).hasFDerivAt.sub
        (hc.differentiableAt (by simp)).hasFDerivAt).const_mul a
      have hlead : fderiv ℝ (fun y => abt u c
          (etj u a B C) k y tail) p (oK (v 0)) =
          a * (fderiv ℝ (fun y => abt u c B k y tail) p
            (oK (v 0)) -
          fderiv ℝ (fun y => abt u c C k y tail) p
            (oK (v 0))) := by
        have h := congrArg (fun L : n6 →L[ℝ] ℝ =>
          L (oK (v 0))) (heq.fderiv_eq.trans hd.fderiv)
        exact h
      have bn1 : (∑ i : Fin (2 + k), ∑ j : Fin 3,
          akc u c p j (v 0) (v i.succ) *
            abt u c (etj u a B C)
              k p (Function.update tail i j)) =
          a * ((∑ i : Fin (2 + k), ∑ j : Fin 3,
            akc u c p j (v 0) (v i.succ) *
              abt u c B k p (Function.update tail i j)) -
            (∑ i : Fin (2 + k), ∑ j : Fin 3,
            akc u c p j (v 0) (v i.succ) *
              abt u c C k p (Function.update tail i j))) := by
        simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [ih p hp]
        ring
      change fderiv ℝ _ p _ - _ = a * ((fderiv ℝ _ p _ - _) - (fderiv ℝ _ p _ - _))
      dsimp [c] at hlead bn1 ⊢
      rw [hlead, bn1]
      ring
end PoincareMT.Proofs.nF.aUz
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.Proofs.nF.aUz
open bvM
private theorem oSs {ι β : Type*} [Fintype β]
    {n : ℕ} {f : β → ι → n6 → ℝ}
    {x : ι → n6}
    (hf : ∀ b, akd n (f b) x)
    (hc : ∀ i b, Qq ℝ ∞ (f b i) (x i)) :
    akd n (fun i p => ∑ b, f b i p) x := by
  classical
  intro j hj
  choose C hC using fun b => hf b j hj
  refine ⟨∑ b, C b, fun i => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply (fun b _ =>
    (hc i b).of_le (by exact_mod_cast le_top))]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b _ => hC b i))
theorem vfJ
    {ι : Type*} {n r : ℕ} (u : ι → ℝ) (hu : ∀ i, u i < 1)
    (q : ι → aZ) (s : ι → ℝ)
    (T : ι → n6 → (Fin r → Fin 3) → ℝ)
    (hT : ∀ a, akd (n + 1)
      (fun i p => T i p a) (fun i => (0, s i)))
    (hcT : ∀ i a, Qq ℝ ∞ (fun p => T i p a) (0, s i)) :
    ∀ a, akd n (fun i p => awk (u i)
      (chartAt (Qa ℝ (Fin 2)) (q i)) (T i) p a)
      (fun i => (0, s i)) := by
  intro a
  have hd : akd n
      (fun i => fderiv ℝ (fun p => T i p (fun b => a b.succ)))
      (fun i => (0, s i)) := by
    intro j hj
    obtain ⟨C, hC⟩ := hT (fun b => a b.succ) (j + 1) (by omega)
    refine ⟨C, fun i => ?_⟩
    simpa only [norm_iteratedFDeriv_fderiv] using hC i
  have hcD : ∀ i, Qq ℝ ∞
      (fderiv ℝ (fun p => T i p (fun b => a b.succ))) (0, s i) :=
    fun i => (hcT i _).fderiv_right (by simp)
  have hlead := hd.clm hcD
    (ContinuousLinearMap.apply ℝ ℝ (oK (a 0)))
  have vfK : ∀ i, Qq ℝ ∞ (fun p =>
      fderiv ℝ (fun y => T i y (fun b => a b.succ)) p
        (oK (a 0))) (0, s i) :=
    fun i => (hcD i).clm_apply contDiffAt_const
  let P := fun b : Fin r => fun c : Fin 3 => fun i p =>
    akc (u i) (chartAt (Qa ℝ (Fin 2)) (q i)) p
      c (a 0) (a b.succ) * T i p (Function.update (fun k => a k.succ) b c)
  have hcP : ∀ i b c, Qq ℝ ∞ (P b c i) (0, s i) := by
    intro i b c
    exact (bqS (hu i) (q i) c (a 0) (a b.succ)).contDiffAt.mul
      (hcT i _)
  have hP : ∀ b c, akd n (P b c) (fun i => (0, s i)) := by
    intro b c
    have hG : akd n (fun i p => akc (u i)
        (chartAt (Qa ℝ (Fin 2)) (q i)) p c (a 0) (a b.succ))
        (fun i => (0, s i)) := by
      obtain ⟨C, _, hC⟩ := loj n
      exact fun j hj => ⟨C, fun i => hC (u i) (hu i) (q i) (s i) j hj c (a 0) (a b.succ)⟩
    exact hG.bilinear ((hT _).b4F (Nat.le_succ n))
      (fun i => (bqS (hu i) (q i) c
        (a 0) (a b.succ)).contDiffAt) (fun i => hcT i _)
      (ContinuousLinearMap.mul ℝ ℝ)
  have hsum := oSs
    (fun b => oSs (hP b) (fun i c => hcP i b c))
    (fun i b => ContDiffAt.sum (fun c _ => hcP i b c))
  exact hlead.sub hsum vfK
    (fun i => ContDiffAt.sum (fun b _ => ContDiffAt.sum (fun c _ => hcP i b c)))
theorem vft
    {ι : Type*} (m : ℕ) (epsilon : ι → ℝ) (u : ι → ℝ) (hu : ∀ i, u i < 1)
    (q : ι → aZ) (s : ι → ℝ)
    (hs : ∀ i, s i ∈ Ioo (-(epsilon i)⁻¹) (epsilon i)⁻¹)
    (B : ι → abl)
    (hB : ∀ i, akJ (epsilon i) (B i))
    (hzero : ∀ a, akd m (fun i p => abt
      (u i) (chartAt (Qa ℝ (Fin 2)) (q i)) (B i) 0 p a)
      (fun i => (0, s i))) :
    ∀ k ≤ m, ∀ a, akd (m - k) (fun i p => abt
      (u i) (chartAt (Qa ℝ (Fin 2)) (q i)) (B i) k p a)
      (fun i => (0, s i)) := by
  have hc (i : ι) (k : ℕ) (a : Fin (2 + k) → Fin 3) :
      Qq ℝ ∞ (fun p => abt (u i)
        (chartAt (Qa ℝ (Fin 2)) (q i)) (B i) k p a) (0, s i) := by
    apply (fhe (hu i) (hB i) (q i) k a).contDiffAt
    apply ((chartAt (Qa ℝ (Fin 2)) (q i)).open_target.prod isOpen_Ioo).mem_nhds
    refine ⟨?_, hs i⟩
    rw [← aLa (q i)]
    exact (chartAt (Qa ℝ (Fin 2)) (q i)).map_source (mem_chart_source _ (q i))
  intro k
  induction k with
  | zero =>
      intro _
      simpa only [Nat.sub_zero] using hzero
  | succ k ih =>
      intro hkm
      have hk : k ≤ m := by omega
      have horder : m - (k + 1) + 1 = m - k := by omega
      apply vfJ u hu q s
        (fun i => abt (u i)
          (chartAt (Qa ℝ (Fin 2)) (q i)) (B i) k)
      · simpa only [horder] using ih hk
      · exact fun i a => hc i k a
end PoincareMT.Proofs.nF.aUz
end
section
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.Proofs.nF.aUz
open bvM
theorem vfG
    {ι : Type*} {n r : ℕ} (u : ι → ℝ) (hu : ∀ i, u i < 1)
    (q : ι → aZ) (s : ι → ℝ)
    (T : ι → n6 → (Fin r → Fin 3) → ℝ)
    (hT : ∀ a, akd n (fun i p => T i p a) (fun i => (0, s i)))
    (hD : ∀ a, akd n (fun i p => awk (u i)
      (chartAt (Qa ℝ (Fin 2)) (q i)) (T i) p a) (fun i => (0, s i)))
    (hcT : ∀ i a, Qq ℝ ∞ (fun p => T i p a) (0, s i))
    (hcD : ∀ i a, Qq ℝ ∞ (fun p => awk (u i)
      (chartAt (Qa ℝ (Fin 2)) (q i)) (T i) p a) (0, s i)) :
    ∀ a, akd n (fun i => fderiv ℝ (fun p => T i p a))
      (fun i => (0, s i)) := by
  classical
  let b : Module.Basis (Fin 3) ℝ n6 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
      PoincareMT.nF.iG.avt.toLinearEquiv
  have hb (j : Fin 3) : b j = oK j := by
    exact PoincareMT.nF.iG.c03 j
  intro a
  apply akd.of_basis b
  · intro j
    rw [hb]
    let P := fun c : Fin r => fun d : Fin 3 => fun i p =>
      akc (u i) (chartAt (Qa ℝ (Fin 2)) (q i))
        p d j (a c) * T i p (Function.update a c d)
    have hcP : ∀ i c d, Qq ℝ ∞ (P c d i) (0, s i) := by
      intro i c d
      exact (bqS (hu i) (q i) d j (a c)).contDiffAt.mul
        (hcT i _)
    have hP : ∀ c d, akd n (P c d) (fun i => (0, s i)) := by
      intro c d
      have hG : akd n (fun i p => akc (u i)
          (chartAt (Qa ℝ (Fin 2)) (q i)) p d j (a c))
          (fun i => (0, s i)) := by
        obtain ⟨C, _, hC⟩ := loj n
        exact fun k hk => ⟨C, fun i => hC (u i) (hu i) (q i) (s i) k hk d j (a c)⟩
      exact hG.bilinear (hT _)
        (fun i => (bqS (hu i) (q i) d j (a c)).contDiffAt)
        (fun i => hcT i _) (ContinuousLinearMap.mul ℝ ℝ)
    have hsum := akd.sum
      (fun c => akd.sum (hP c) (fun i d => hcP i c d))
      (fun i c => ContDiffAt.sum (fun d _ => hcP i c d))
    have hlead := (hD (Fin.cons j a)).add hsum (fun i => hcD i _)
      (fun i => ContDiffAt.sum (fun c _ => ContDiffAt.sum (fun d _ => hcP i c d)))
    apply hlead.congr_germ
    intro i
    apply Filter.Eventually.of_forall
    intro p
    simp [awk, P]
  · intro i j
    rw [hb]
    exact ((hcT i a).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
theorem vfH
    {ι : Type*} (m : ℕ) (epsilon : ι → ℝ)
    (q : ι → aZ) (s : ι → ℝ)
    (hs : ∀ i, s i ∈ Ioo (-(epsilon i)⁻¹) (epsilon i)⁻¹)
    (B : ι → abl)
    (hB : ∀ i, akJ (epsilon i) (B i))
    (yJ : ∀ i, ah1 0 (B i) m (q i, s i) ≤ 1) :
    ∀ d k : ℕ, d + k ≤ m → ∀ a, akd d
      (fun i p => abt 0
        (chartAt (Qa ℝ (Fin 2)) (q i)) (B i) k p a)
      (fun i => (0, s i)) := by
  have hc (i : ι) (k : ℕ) (a : Fin (2 + k) → Fin 3) :
      Qq ℝ ∞ (fun p => abt 0
        (chartAt (Qa ℝ (Fin 2)) (q i)) (B i) k p a) (0, s i) := by
    apply (fhe
      (by norm_num : (0 : ℝ) < 1) (hB i) (q i) k a).contDiffAt
    apply ((chartAt (Qa ℝ (Fin 2)) (q i)).open_target.prod isOpen_Ioo).mem_nhds
    refine ⟨?_, hs i⟩
    rw [← aLa (q i)]
    exact (chartAt (Qa ℝ (Fin 2)) (q i)).map_source (mem_chart_source _ (q i))
  intro d
  induction d with
  | zero =>
      intro k hk a
      exact oSr m q s B yJ
        (by omega) a
  | succ d ih =>
      intro k hk a
      have hzero := oSr
        m q s B yJ (by omega : k ≤ m) a
      have hderiv := vfG
        (fun _ : ι => (0 : ℝ)) (fun _ => by norm_num) q s
        (fun i => abt 0
          (chartAt (Qa ℝ (Fin 2)) (q i)) (B i) k)
        (ih k (by omega)) (ih (k + 1) (by omega))
        (fun i b => hc i k b) (fun i b => hc i (k + 1) b) a
      apply akd.c71 _ hderiv
      simpa only [norm_iteratedFDeriv_zero] using hzero 0 (by omega)
theorem vfj
    {ι : Type*} {epsilon : ℝ} (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1)
    (m : ℕ) (hm : m ≤ ⌊epsilon⁻¹⌋₊)
    (q : ι → aZ) (s : ι → ℝ)
    (hs : ∀ i, s i ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (B : ι → abl) (hB : ∀ i, acF epsilon 0 (B i)) :
    ∀ k ≤ m, ∀ a, akd (m - k)
      (fun i p => abt 0
        (chartAt (Qa ℝ (Fin 2)) (q i)) (B i) k p a)
      (fun i => (0, s i)) := by
  have yJ (i : ι) : ah1 0 (B i) m (q i, s i) ≤ 1 := by
    obtain ⟨bound, hbound, hb⟩ := (hB i).2
    have hsq : epsilon ^ 2 ≤ 1 := by
      nlinarith [mul_self_le_mul_self hepsilon.le cQ]
    exact (dbl (by norm_num) (B i) hm
      (q i, s i)).trans ((hb (q i, s i) (hs i)).trans (hbound.le.trans hsq))
  intro k hk a
  exact vfH m (fun _ => epsilon) q s hs B
    (fun i => (hB i).1) yJ (m - k) k (by omega) a
end PoincareMT.Proofs.nF.aUz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.Proofs.nF.bFS
open PoincareMT.nF.iG bvM
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
theorem ve4
    {X : Type v} [Qb X]
    [Qc (Qa ℝ (Fin 3)) X] [Qd (𝓡 3) ∞ X]
    {h : RiemannianMetric 3 X} (g : RiemannianMetric 3 M) (gX : RiemannianMetric 3 X)
    (e : Qt (𝓡 3) (𝓡 3) M X ∞) (N : d9 h)
    (w7 : N.carrier ⊆ e.target) (q : aZ) {s : ℝ} (p : M)
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hp : e.symm (N.cO (q, s)) ∈ (extChartAt (𝓡 3) p).source) :
    (fun x => g.c7 (cIo e N q s) x -
        gX.c7 (aqY N q s) x) =ᶠ[𝓝 0]
      (fun x => (g.c7 (extChartAt (𝓡 3) p).symm
          (bTe e N q s p x) -
        gX.c7 (e ∘ (extChartAt (𝓡 3) p).symm)
          (bTe e N q s p x)).bilinearComp
            (fderiv ℝ (bTe e N q s p) x)
            (fderiv ℝ (bTe e N q s p) x)) := by
  filter_upwards [(fOt e N w7 q s p).mem_nhds
    (ifh e N q hs p hp)] with x hx
  rw [oSf g e N w7 q s p hx,
    oSg gX e N w7 q s p hx]
  ext v w
  rfl
theorem loa
    {ι : Type*} {X : ι → Type v} [∀ i, Qb (X i)]
    [∀ i, Qc (Qa ℝ (Fin 3)) (X i)]
    [∀ i, Qd (𝓡 3) ∞ (X i)]
    {h : ∀ i, RiemannianMetric 3 (X i)} (g : RiemannianMetric 3 M)
    (gX : ∀ i, RiemannianMetric 3 (X i))
    (e : ∀ i, Qt (𝓡 3) (𝓡 3) M (X i) ∞)
    (N : ∀ i, d9 (h i)) (w7 : ∀ i, (N i).carrier ⊆ (e i).target)
    (q : ι → aZ) (s : ι → ℝ) (p : ι → M)
    (hs : ∀ i, s i ∈ Ioo (-(N i).epsilon⁻¹) (N i).epsilon⁻¹)
    (hp : ∀ i, (e i).symm ((N i).cO (q i, s i)) ∈
      (extChartAt (𝓡 3) (p i)).source) (m : ℕ) (stage : ι → ℕ)
    (hmap : akd m
      (fun i => fderiv ℝ (bTe (e i) (N i) (q i) (s i) (p i)))
      (fun _ => 0))
    (yJ : ∀ delta : ℝ, 0 < delta → ∃ K : ℕ, ∀ i, K ≤ stage i →
      ∀ r ≤ m, ‖iteratedFDeriv ℝ r
          ((gX i).c7 ((e i) ∘ (extChartAt (𝓡 3) (p i)).symm))
          (bTe (e i) (N i) (q i) (s i) (p i) 0) -
        iteratedFDeriv ℝ r (g.c7 (extChartAt (𝓡 3) (p i)).symm)
          (bTe (e i) (N i) (q i) (s i) (p i) 0)‖ ≤ delta) :
    ∀ rho : ℝ, 0 < rho → ∃ K : ℕ, ∀ i, K ≤ stage i → ∀ r ≤ m,
      ‖iteratedFDeriv ℝ r (fun x =>
        g.c7 (cIo (e i) (N i) (q i) (s i)) x -
        (gX i).c7 (aqY (N i) (q i) (s i)) x) 0‖ ≤ rho := by
  let psi := fun i => bTe (e i) (N i) (q i) (s i) (p i)
  let B := fun i => (gX i).c7 ((e i) ∘ (extChartAt (𝓡 3) (p i)).symm)
  let L := fun i => g.c7 (extChartAt (𝓡 3) (p i)).symm
  have hzero (i : ι) :=
    ifh (e i) (N i) (q i) (hs i) (p i) (hp i)
  have aad (i : ι) : Qq ℝ ∞ (psi i) 0 :=
    (ifi (e i) (N i) (w7 i)
      (q i) (s i) (p i)).contDiffAt
        ((fOt (e i) (N i) (w7 i)
          (q i) (s i) (p i)).mem_nhds (hzero i))
  have hB (i : ι) : Qq ℝ ∞ (B i) (psi i 0) :=
    (lob (gX i) (e i) (N i) (w7 i)
      (q i) (s i) (p i) (hzero i)).1
  have hL (i : ι) : Qq ℝ ∞ (L i) (psi i 0) :=
    g.aii ((contMDiffOn_extChartAt_symm (p i)).contMDiffAt
      ((isOpen_extChartAt_target (p i)).mem_nhds
        ((extChartAt (𝓡 3) (p i)).map_source (hzero i).2)))
  have hE : ∀ delta : ℝ, 0 < delta → ∃ K : ℕ, ∀ i, K ≤ stage i →
      ∀ r ≤ m, ‖iteratedFDeriv ℝ r (fun y => L i y - B i y) (psi i 0)‖ ≤ delta := by
    intro delta hdelta
    obtain ⟨K, hK⟩ := yJ delta hdelta
    refine ⟨K, fun i hi r hr => ?_⟩
    change ‖iteratedFDeriv ℝ r (L i - B i) (psi i 0)‖ ≤ delta
    rw [iteratedFDeriv_sub_apply
      ((hL i).of_le (by exact_mod_cast le_top))
      ((hB i).of_le (by exact_mod_cast le_top)), norm_sub_rev]
    exact hK i hi r hr
  have htail := oRS m stage hmap aad
    (fun i => (hL i).sub (hB i)) hE
  intro rho jD
  obtain ⟨K, hK⟩ := htail rho jD
  refine ⟨K, fun i hi r hr => ?_⟩
  rw [((ve4 g (gX i) (e i) (N i) (w7 i)
    (q i) (p i) (hs i) (hp i)).iteratedFDeriv ℝ r).eq_of_nhds]
  exact hK i hi r hr
end PoincareMT.Proofs.nF.bFS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.Proofs.nF.bFS
open PoincareMT.nF.iG
variable {M : Type u} {X : Type v} [Qb M] [Qb X]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qc (Qa ℝ (Fin 3)) X]
  [Qd (𝓡 3) ∞ M] [Qd (𝓡 3) ∞ X]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X} {eta : ℝ}
theorem cgp.ve5 (V : cgp g eta)
    (N : d9 h) (Q : ℝ) (hQ : 0 < Q)
    (jg : Q * N.scale ^ 2 = V.scale ^ 2)
    (q : aZ) {s : ℝ}
    (hsV : s ∈ Ioo (-eta⁻¹) eta⁻¹)
    (hsN : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a b : Fin 3) :
    (fun p => vh V.tensor
        (chartAt (Qa ℝ (Fin 2)) q) p a b -
      vh
        (fun z v w => N.scale⁻¹ ^ 2 * oP h N.cO z v w)
        (chartAt (Qa ℝ (Fin 2)) q) p a b) =ᶠ[𝓝 (0, s)]
      (fun p => V.scale⁻¹ ^ 2 *
        (g.c7
            (V.cO ∘ (bfN q ∘ awU s))
            (avt.symm (p - (0, s))) -
          RiemannianMetric.c7 (M13.ado h Q hQ)
            (aqY N q s) (avt.symm (p - (0, s))))
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) := by
  have hV := jCy (g := g)
    V.acz (V.scale⁻¹ ^ 2) q hsV a b
  have hN := jCy (g := h)
    N.acz (N.scale⁻¹ ^ 2) q hsN a b
  have hcancel : V.scale⁻¹ ^ 2 * V.scale ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ V.iO.ne', one_pow]
  have hnormal : V.scale⁻¹ ^ 2 * Q = N.scale⁻¹ ^ 2 := by
    apply (mul_left_inj' (pow_ne_zero 2 N.iO.ne')).mp
    calc
      (V.scale⁻¹ ^ 2 * Q) * N.scale ^ 2 =
          V.scale⁻¹ ^ 2 * (Q * N.scale ^ 2) := by ring
      _ = 1 := by rw [jg, hcancel]
      _ = N.scale⁻¹ ^ 2 * N.scale ^ 2 := by
        rw [← mul_pow, inv_mul_cancel₀ N.iO.ne', one_pow]
  filter_upwards [hV, hN] with p hpV hpN
  refine (congrArg₂ (fun x y : ℝ => x - y) hpV hpN).trans ?_
  let x := avt.symm (p - (0, s))
  let v := EuclideanSpace.basisFun (Fin 3) ℝ a
  let w := EuclideanSpace.basisFun (Fin 3) ℝ b
  change V.scale⁻¹ ^ 2 * g.c7
      (V.cO ∘ (bfN q ∘ awU s)) x v w -
    N.scale⁻¹ ^ 2 * h.c7 (aqY N q s) x v w =
      V.scale⁻¹ ^ 2 * (g.c7
        (V.cO ∘ (bfN q ∘ awU s)) x v w -
      Q * h.c7 (aqY N q s) x v w)
  rw [mul_sub, ← mul_assoc, hnormal]
theorem cgp.oSh (V : cgp g eta)
    (N : d9 h) (Q : ℝ) (hQ : 0 < Q)
    (jg : Q * N.scale ^ 2 = V.scale ^ 2)
    (q : aZ) {s : ℝ}
    (hsV : s ∈ Ioo (-eta⁻¹) eta⁻¹)
    (hsN : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a b : Fin 3) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun p => vh V.tensor
        (chartAt (Qa ℝ (Fin 2)) q) p a b -
      vh
        (fun z v w => N.scale⁻¹ ^ 2 * oP h N.cO z v w)
        (chartAt (Qa ℝ (Fin 2)) q) p a b) (0, s)‖ ≤
      V.scale⁻¹ ^ 2 * ‖avt.symm.toContinuousLinearMap‖ ^ m *
        ‖iteratedFDeriv ℝ m (fun x => g.c7
            (V.cO ∘ (bfN q ∘ awU s)) x -
          RiemannianMetric.c7 (M13.ado h Q hQ)
            (aqY N q s) x) 0‖ := by
  let P := fun x => g.c7
    (V.cO ∘ (bfN q ∘ awU s)) x -
      RiemannianMetric.c7 (M13.ado h Q hQ)
        (aqY N q s) x
  have hxV : awU s 0 ∈
      (chartAt (Qa ℝ (Fin 2)) q).target ×ˢ Ioo (-eta⁻¹) eta⁻¹ := by
    rw [cAM]
    refine ⟨?_, hsV⟩
    rw [← aUz.aLa q]
    exact (chartAt (Qa ℝ (Fin 2)) q).map_source (mem_chart_source _ q)
  have hVP := g.aii
    (lod V.acz q s hxV)
  have hNP := RiemannianMetric.aii
    (M13.ado h Q hQ)
    ((dBS N q s).contMDiffAt
      ((bTf N q s).mem_nhds
        (cgq N q hsN)))
  have hP : Qq ℝ ∞ P 0 := hVP.sub hNP
  rw [((V.ve5 N Q hQ jg q hsV hsN a b).iteratedFDeriv ℝ m).eq_of_nhds]
  have h := avt.symm.oRQ
    (f := P) (0, s) (0, s) m
    (by simpa only [sub_self, map_zero] using
      hP.of_le (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞))
    (V.scale⁻¹ ^ 2) (EuclideanSpace.basisFun (Fin 3) ℝ a)
    (EuclideanSpace.basisFun (Fin 3) ℝ b)
  have ha := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one a
  have hb := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one b
  simpa only [smul_eq_mul, sub_self, map_zero, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (V.scale⁻¹)), ha, hb, mul_one] using h
end PoincareMT.Proofs.nF.bFS
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.Proofs.nF.bFS
variable {M : Type u} {X : Type v} [Qb M] [Qb X]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qc (Qa ℝ (Fin 3)) X]
  [Qd (𝓡 3) ∞ M] [Qd (𝓡 3) ∞ X]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
noncomputable def fhb
    (e : Qt (𝓡 3) (𝓡 3) M X ∞) (N : d9 h)
    (w7 : N.carrier ⊆ e.target) (D : aO g)
    (hscalar : 0 < D.aF (e.symm N.center)) :
    cgp g N.epsilon := by
  classical
  let V : Set M := e.symm '' N.carrier
  have hVopen : IsOpen V :=
    e.toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target N.rO w7
  let H := e.toOpenPartialHomeomorph.symm.homeomorphOfImageSubsetSource
    w7 (rfl : e.symm '' N.carrier = V)
  have oSj (y : N.carrier) : (H y : M) = e.symm y := rfl
  let ePC : aZ × ℝ → M := fun z => e.symm (N.cO z)
  let jCA : M → aZ × ℝ := fun x => N.dD (e x)
  have ve8 : ∀ z : aZ × ℝ,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → N.cO z ∈ e.target :=
    fun z hz => w7 (N.btu z hz)
  have b54 : V ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (w7 hy)
  have hright (y : X) (hy : y ∈ e.target) : e (e.symm y) = y := e.right_inv hy
  have ve9 : MapsTo e V N.carrier := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hright y (w7 hy)]
    exact hy
  have vfa : Qr ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ ePC
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
    e.contMDiffOn_invFun.comp N.acz (fun z hz => ve8 z hz.2)
  have fOu : Qr (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ jCA V :=
    N.afX.comp (e.contMDiffOn_toFun.mono b54) ve9
  refine {
    epsilon_pos := N.epsilon_pos
    aiJ := N.aiJ
    scale := (D.aF (e.symm N.center)) ^ (-1 / 2 : ℝ)
    iO := Real.rpow_pos_of_pos hscalar _
    center := e.symm N.center
    connection := D
    aiy := hscalar
    aye := rfl
    carrier := V
    rO := hVopen
    coordinate := N.coordinate.trans H
    cO := ePC
    cO_eq := ?_
    acz := vfa
    dD := jCA
    aa3 := ?_
    dD_left := ?_
    dD_right := ?_
    afX := fOu
    lK := e.symm '' N.lK
    amF := ?_
    aay := ?_
    abQ := ?_ }
  · intro z
    change H (N.coordinate z) = ePC (z.1, (z.2 : ℝ))
    dsimp [H, ePC]
    change e.symm (N.coordinate z) = e.symm (N.cO (z.1, (z.2 : ℝ)))
    rw [N.cO_eq]
  · rintro _ ⟨y, hy, rfl⟩
    change N.dD (e (e.symm y)) ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    rw [hright y (w7 hy)]
    exact N.aa3 y hy
  · intro z
    have hz := z.2.property
    have ca6 : (N.coordinate z : X) ∈ N.carrier := (N.coordinate z).property
    rw [Homeomorph.trans_apply]
    dsimp [jCA]
    rw [oSj, hright _ (w7 ca6), N.cO_eq z]
    exact N.b1l (z.1, (z.2 : ℝ)) hz
  · rintro _ ⟨y, hy, rfl⟩
    have hyT := w7 hy
    have e8y : e (e.symm y) = y := e.right_inv hyT
    have hw : e (e.symm y) ∈ N.carrier := by
      rw [e8y]
      exact hy
    have jU := N.dD_right (e (e.symm y)) hw
    have hval : (N.coordinate
        ((N.dD (e (e.symm y))).1,
          ⟨(N.dD (e (e.symm y))).2,
            (N.aa3 (e (e.symm y)) hw).2⟩) : X) = e (e.symm y) :=
      congrArg Subtype.val jU
    have hleft : e.symm (e (e.symm y)) = e.symm y := e.left_inv (e.map_target hyT)
    rw [Homeomorph.trans_apply]
    dsimp [jCA]
    apply Subtype.ext
    rw [oSj, hval, hleft]
  · rw [N.amF, image_image]
  · exact ⟨N.center, N.aay, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, N.abQ hy, rfl⟩
@[simp] theorem ae2A
    (e : Qt (𝓡 3) (𝓡 3) M X ∞) (N : d9 h)
    (w7 : N.carrier ⊆ e.target) (D : aO g)
    (hscalar : 0 < D.aF (e.symm N.center)) :
    (fhb e N w7 D hscalar).center = e.symm N.center := rfl
@[simp] theorem ae2B
    (e : Qt (𝓡 3) (𝓡 3) M X ∞) (N : d9 h)
    (w7 : N.carrier ⊆ e.target) (D : aO g)
    (hscalar : 0 < D.aF (e.symm N.center)) (z : aZ × ℝ) :
    (fhb e N w7 D hscalar).cO z =
      e.symm (N.cO z) := rfl
@[simp] theorem ae2C
    (e : Qt (𝓡 3) (𝓡 3) M X ∞) (N : d9 h)
    (w7 : N.carrier ⊆ e.target) (D : aO g)
    (hscalar : 0 < D.aF (e.symm N.center)) :
    (fhb e N w7 D hscalar).carrier = e.symm '' N.carrier := rfl
@[simp] theorem ae2D
    (e : Qt (𝓡 3) (𝓡 3) M X ∞) (N : d9 h)
    (w7 : N.carrier ⊆ e.target) (D : aO g)
    (hscalar : 0 < D.aF (e.symm N.center)) :
    (fhb e N w7 D hscalar).scale =
      (D.aF (e.symm N.center)) ^ (-1 / 2 : ℝ) := rfl
end PoincareMT.Proofs.nF.bFS
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem vb2 (N : d9 g)
    (q : aZ) (s : ℝ) (x v w : Qa ℝ (Fin 3)) :
    N.b51 q s x v w =
      N.b51 q s x w v := by
  simp only [b51,
    RiemannianMetric.dkD, bmK,
    smul_apply, smul_eq_mul, RiemannianMetric.cGz]
  rw [g.symm]
variable [Qx M] [BorelSpace M] [T3Space M]
theorem lmh (N : d9 g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ∃ (h : RiemannianMetric 3 (Qa ℝ (Fin 3)))
      (_D : aO h) (V : Set (Qa ℝ (Fin 3))),
      IsOpen V ∧ 0 ∈ V ∧
        (∀ x ∈ V, ((0, s) + (RiemannianMetric.alu 2).symm x).2 ∈
          Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ∧
        ∀ x ∈ V, h.jd x = N.b51 q s x := by
  let T := (RiemannianMetric.alu 2).symm
  let B := N.bmK q
  let phi := fun x : Qa ℝ (Fin 3) => (0, s) + T x
  let eta := (1 - N.epsilon) / 2
  have jh : 0 < eta := by dsimp [eta]; linarith [N.aiJ]
  have jw : Qj phi := continuous_const.add T.continuous
  have aW0 : Tendsto phi (𝓝 0) (𝓝 (0, s)) := by
    simpa only [phi, map_zero, add_zero] using jw.tendsto 0
  have dbd : Tendsto B (𝓝 (0, s)) (𝓝 (B (0, s))) :=
    (N.fgR q (y := (0, s)) hs).continuousAt
  have hB : Tendsto (fun x => B (phi x)) (𝓝 0) (𝓝 (B (0, s))) :=
    Filter.Tendsto.comp (f := phi) (g := B) dbd aW0
  have cQ : {x | ‖B (phi x) - B (0, s)‖ < eta} ∈ 𝓝 0 := by
    have h := hB (Metric.ball_mem_nhds _ jh)
    change {x | dist (B (phi x)) (B (0, s)) < eta} ∈ 𝓝 0 at h
    simpa only [dist_eq_norm] using h
  have aa9 : {x | (phi x).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹} ∈ 𝓝 0 :=
    (continuous_snd.tendsto (0, s)).comp aW0 (isOpen_Ioo.mem_nhds hs)
  obtain ⟨U, hU, hUopen, h0U⟩ := mem_nhds_iff.mp (inter_mem aa9 cQ)
  have hpos (x : Qa ℝ (Fin 3)) (hx : x ∈ U)
      (v : Qa ℝ (Fin 3)) (hv : v ≠ 0) :
      0 < N.b51 q s x v v := by
    have hw : T v ≠ 0 := by
      intro h
      apply hv
      exact T.injective (h.trans T.map_zero.symm)
    have hn : 0 < ‖T v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    have jG := N.ieF q hs (T v)
    have yJ := (B (phi x) - B (0, s)).le_opNorm₂ (T v) (T v)
    have hnorm := (hU hx).2
    have es6 : |B (phi x) (T v) (T v) - B (0, s) (T v) (T v)| <
        eta * ‖T v‖ ^ 2 := by
      calc
        _ ≤ ‖B (phi x) - B (0, s)‖ * ‖T v‖ ^ 2 := by
          simpa only [sub_apply, Real.norm_eq_abs,
            pow_two, mul_assoc] using yJ
        _ < eta * ‖T v‖ ^ 2 := mul_lt_mul_of_pos_right hnorm hn
    have hl := (abs_lt.mp es6).1
    change 0 < B (phi x) (T v) (T v)
    change (1 - N.epsilon) * ‖T v‖ ^ 2 ≤ B (0, s) (T v) (T v) at jG
    have aby : 0 < (1 - N.epsilon) / 2 * ‖T v‖ ^ 2 := mul_pos jh hn
    dsimp [eta] at hl
    nlinarith [aby]
  obtain ⟨h, D, V, hVopen, h0V, hVU, hVeq⟩ :=
    RiemannianMetric.aIZ hUopen h0U
      (N.b51 q s)
      (fun x hx => (N.oQY q s
        (show (phi x).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from (hU hx).1)).contDiffWithinAt)
      (fun x _ v w => N.vb2 q s x v w) hpos
  exact ⟨h, D, V, hVopen, h0V, fun x hx => (hU (hVU hx)).1, hVeq⟩
theorem vbH :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qx M] [BorelSpace M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N : d9 g) (q : aZ) {s : ℝ},
      s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ h : RiemannianMetric 3 (Qa ℝ (Fin 3)),
      h.jd =ᶠ[𝓝 0] N.b51 q s →
      ∀ r : ℕ, r ≤ 2 → ∀ i j : Fin 3,
      ‖iteratedFDeriv ℝ r (fun x => h.inner x
          (baC i) (baC j)) 0 -
        iteratedFDeriv ℝ r (fun x => ctH x
          (baC i) (baC j)) 0‖ ≤
        C * N.epsilon := by
  obtain ⟨C, hC, hbound⟩ := vb3.{u}
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ g N q s hs h heq r hr i j
  have hscalar : (fun x => h.inner x
      (baC i) (baC j)) =ᶠ[𝓝 0]
      (fun x => N.b51 q s x
        (baC i) (baC j)) := by
    filter_upwards [heq] with x hx
    exact congrArg (fun A => A (baC i)
      (baC j)) hx
  rw [(hscalar.iteratedFDeriv ℝ r).self_of_nhds]
  exact hbound N q hs r hr i j
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff
namespace PoincareMT
theorem vbK
    (x v w : Qa ℝ (Fin 3)) :
    ctH x v w =
      ctH x w v := by
  simp only [ctH,
    RiemannianMetric.dkD, ctI]
  rw [real_inner_comm]
  congr 1
  exact mul_comm _ _
theorem vbL
    (x v : Qa ℝ (Fin 3)) (hv : v ≠ 0) :
    0 < ctH x v v := by
  let T := (RiemannianMetric.alu 2).symm
  have hw : T v ≠ 0 := by
    intro h
    exact hv (T.injective (h.trans T.map_zero.symm))
  change 0 < bFQ (T x) (T v) (T v)
  rw [ctI]
  have ha : 0 < 2 * (16 / (‖(T x).1‖ ^ 2 + 4) ^ 2) := by positivity
  by_cases hh : (T v).1 = 0
  · have ht : (T v).2 ≠ 0 := by
      intro ht
      exact hw (Prod.ext hh ht)
    simpa only [hh, inner_zero_left, mul_zero, zero_add] using mul_self_pos.mpr ht
  · exact add_pos_of_pos_of_nonneg
      (mul_pos ha (real_inner_self_pos.mpr hh)) (mul_self_nonneg _)
noncomputable def jBJ :
    RiemannianMetric 3 (Qa ℝ (Fin 3)) :=
  RiemannianMetric.cyF ctH
    oQN
    vbK vbL
noncomputable def dRm :
    aO jBJ :=
  jBJ.a6k
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qx M] [BorelSpace M]
  [T3Space M] {g : RiemannianMetric 3 M}
theorem vbs
    (N N' : d9 g) (hsep : N.IsSeparating)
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
    let q₀ := (N.dD N.center).1
    let S := range (fun p : aZ => N.cO (p, s))
    let y := N.cO (q₀, (s + N.epsilon⁻¹) / 2)
    have hym : y ∈ N.region s N.epsilon⁻¹ := by
      have hyh : (s + N.epsilon⁻¹) / 2 ∈ Ioo s N.epsilon⁻¹ := by
        constructor <;> linarith [d8e.2]
      have hyd : (s + N.epsilon⁻¹) / 2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
        ⟨hs0.1.trans hyh.1, hyh.2⟩
      refine ⟨N.acj ⟨mem_univ _, hyd⟩, ?_⟩
      simpa only [y, N.aon (q₀, (s + N.epsilon⁻¹) / 2) hyd,
        mem_Ioo] using hyh
    obtain ⟨_, y₁, _, _, _, hpos, _, _, _, _⟩ :=
      N.jBY hsep hs0
    have hBe : connectedComponentIn Sᶜ y₁ = connectedComponentIn Sᶜ y :=
      connectedComponentIn_eq (hpos hym)
    have hxpos : e (q, t) ∈ N.region s N.epsilon⁻¹ := by
      refine ⟨dnG ht, ?_⟩
      rw [a5D (q, t) (hdom ht)]
      exact ⟨hst, (ana ht).2⟩
    have hxB : e (q, t) ∈ connectedComponentIn Sᶜ y := hBe ▸ hpos hxpos
    have hgs := r7 s hs
    have kH := (N.oQz N' hsep aiw adq
      e' dnF cAI ie4 d8e (fun p => h (A.symm p, s))
      hgs.1.continuous (fun p => ⟨(hgs.2.1 p).1,
        (hgs.2.1 p).2.trans (by linarith)⟩) hgs.2.2).2 (e (q, t)) (ca4 ht)
    have hlt := kH.2.mp hxB
    simpa only [fO (q, t) ht, A.symm_apply_apply] using hlt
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
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M]
  [Qx M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
omit [Qx M] [BorelSpace M] [T2Space M] [T3Space M] in
theorem vuz (W : d9 g)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qr 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγW : MapsTo γ (Icc a b) W.carrier) {r : ℝ} (hr : 0 < r)
    (_hrA : r < W.epsilon⁻¹ -
      |(W.dD (γ a)).2|)
    (tO : g.pathELength γ a b <
      ENNReal.ofReal ((W.scale * Real.sqrt (1 - W.epsilon)) * r)) :
    γ b ∈ W.region
      ((W.dD (γ a)).2 - r)
      ((W.dD (γ a)).2 + r) := by
  have xg : 0 < W.scale * Real.sqrt (1 - W.epsilon) := by
    exact mul_pos W.iO
      (Real.sqrt_pos.mpr (by linarith [W.aiJ]))
  have aWY := W.ifQ hab hγ hγW
  have aUe : ENNReal.ofReal
      ((W.scale * Real.sqrt (1 - W.epsilon)) *
        |(W.dD (γ b)).2 -
          (W.dD (γ a)).2|) <
      ENNReal.ofReal ((W.scale * Real.sqrt (1 - W.epsilon)) * r) :=
    aWY.trans_lt tO
  have hreal : W.scale * Real.sqrt (1 - W.epsilon) *
      |(W.dD (γ b)).2 -
        (W.dD (γ a)).2| <
      W.scale * Real.sqrt (1 - W.epsilon) * r := by
    exact (ENNReal.ofReal_lt_ofReal_iff
      (mul_pos xg hr)).mp aUe
  have habs : |(W.dD (γ b)).2 -
      (W.dD (γ a)).2| < r := by
    nlinarith [hreal, xg]
  have fPH := (abs_lt.mp habs)
  refine ⟨hγW ⟨hab, le_rfl⟩, ?_, ?_⟩
  · linarith [fPH.1]
  · linarith [fPH.2]
end PoincareMT.nF
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (ir2)
end PoincareMT.Proofs.M09
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (gFN)
end PoincareMT.Proofs.M09
end
