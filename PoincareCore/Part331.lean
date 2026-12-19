/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecificLimits.Basic
import PoincareCore.Part319
import PoincareCore.Part320
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => Continuous
local notation:max "Qd" => AddCircle
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => ContDiffOn
local notation:max "Qg" => IsManifold
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => MDifferentiableAt
local notation:max "Qj" => ContDiff
local notation:max "Ql" => NormedAddCommGroup
local notation:max "Qm" => TangentSpace
local notation:max "Qn" => HasDerivAt
local notation:max "Qo" => ContMDiffOn
local notation:max "Qp" => LipschitzOnWith
local notation:max "Qq" => IsCompact
local notation:max "Qr" => ContMDiff
local notation:max "Qs" => NormedSpace
local notation:max "Qt" => ContDiffAt
local notation:max "Qu" => HasCompactSupport
local notation:max "Qv" => TangentBundle
local notation:max "Qw" => IsContinuousRiemannianBundle
local notation:max "Qx" => IntervalIntegrable
local notation:max "Qy" => ContMDiffAt
local notation:max "Qz" => LipschitzWith
local notation:max "Ja" => DifferentiableAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem oA6
    (P : oY.ac5 F circumference) (t : ℝ)
    {gamma : ℝ → P.charts.Point} {x : ℝ}
    {Y : (s : ℝ) → Qm (𝓡 (n + 1)) (gamma s)}
    (kN : Qi 𝓘(ℝ, ℝ) (𝓡 (n + 1)) gamma x)
    (hY : Qi 𝓘(ℝ, ℝ) ((𝓡 (n + 1)).prod (𝓡 (n + 1)))
      (fun s => (⟨gamma s, Y s⟩ : Qv (𝓡 (n + 1)) P.charts.Point)) x) :
    Qn (fun s => (P.flow.metric t).inner (gamma s) (Y s)
        (P.charts.aWi (gamma s)))
      ((P.flow.metric t).inner (gamma x)
        (adf (P.flow.connection t) gamma Y x)
        (P.charts.aWi (gamma x))) x := by
  have hZ := ((oY.ck1 P).c8V.mdifferentiableAt
    (by simp)).comp x kN
  have h := oY.bSs (P.flow.connection t) kN hY hZ
  simpa only [u9.oek P t kN, map_zero, add_zero] using h
noncomputable def eML
    (P : oY.ac5 F circumference) (t : ℝ)
    (f : aW → P.charts.Point) (i : Fin 2) (p : aW) : ℝ :=
  (P.flow.metric t).inner (f p)
    (mfderiv (𝓡 2) (𝓡 (n + 1)) f p (EuclideanSpace.single i 1))
    (P.charts.aWi (f p))
theorem oA7
    (P : oY.ac5 F circumference) (t : ℝ)
    {f : aW → P.charts.Point} {p : aW}
    (hf : Qy (𝓡 2) (𝓡 (n + 1)) ∞ f p) (i : Fin 2) :
    Qt ℝ ∞ (eML P t f i) p := by
  have hpush := h8n hf (EuclideanSpace.single i 1)
  have agL := (oY.ck1 P).c8V.contMDiffAt.comp p hf
  have h := (((P.flow.metric t).contMDiff (f p)).comp p hf).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Bundle.Trivial P.charts.Point ℝ) hpush agL
  exact contMDiffAt_iff_contDiffAt.mp (Bundle.contMDiffAt_totalSpace.mp h).2
theorem uem
    (P : oY.ac5 F circumference) (t : ℝ)
    {f : aW → P.charts.Point} {x s : ℝ}
    (hf : Qy (𝓡 2) (𝓡 (n + 1)) ∞ f (g8 x s)) (i : Fin 2) :
    fderiv ℝ (eML P t f i) (g8 x s)
        (EuclideanSpace.single (0 : Fin 2) 1) =
      (P.flow.metric t).inner (f (g8 x s))
        (adf (P.flow.connection t)
          (fun y => f (g8 y s))
          (fun y => mfderiv (𝓡 2) (𝓡 (n + 1)) f (g8 y s)
            (EuclideanSpace.single i 1)) x)
        (P.charts.aWi (f (g8 x s))) := by
  have w8 : Qy 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun y => g8 y s) x := by
    apply contMDiffAt_iff_contDiffAt.mpr
    apply (contDiffAt_piLp 2).mpr
    intro j
    fin_cases j
    · simpa [g8] using! (contDiffAt_id : ContDiffAt ℝ ∞ (id : ℝ → ℝ) x)
    · simpa [g8] using (contDiffAt_const (c := s) : ContDiffAt ℝ ∞ (fun _ : ℝ => s) x)
  have hpush := (h8n hf (EuclideanSpace.single i 1)).comp x w8
  have hpair := oA6 P t
    ((hf.comp x w8).mdifferentiableAt (by simp)) (hpush.mdifferentiableAt (by simp))
  have hscalar := ((oA7 P t hf i).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt x (c9W s x)
  exact hscalar.unique hpair
theorem uen
    (P : oY.ac5 F circumference) (t : ℝ)
    {f : aW → P.charts.Point} {x s : ℝ}
    (hf : Qy (𝓡 2) (𝓡 (n + 1)) ∞ f (g8 x s)) (i : Fin 2) :
    fderiv ℝ (eML P t f i) (g8 x s)
        (EuclideanSpace.single (1 : Fin 2) 1) =
      (P.flow.metric t).inner (f (g8 x s))
        (adf (P.flow.connection t)
          (fun r => f (g8 x r))
          (fun r => mfderiv (𝓡 2) (𝓡 (n + 1)) f (g8 x r)
            (EuclideanSpace.single i 1)) s)
        (P.charts.aWi (f (g8 x s))) := by
  have w8 : Qy 𝓘(ℝ, ℝ) (𝓡 2) ∞ (g8 x) s := by
    apply contMDiffAt_iff_contDiffAt.mpr
    apply (contDiffAt_piLp 2).mpr
    intro j
    fin_cases j
    · simpa [g8] using (contDiffAt_const (c := x) : ContDiffAt ℝ ∞ (fun _ : ℝ => x) s)
    · simpa [g8] using! (contDiffAt_id : ContDiffAt ℝ ∞ (id : ℝ → ℝ) s)
  have hpush := (h8n hf (EuclideanSpace.single i 1)).comp s w8
  have hpair := oA6 P t
    ((hf.comp s w8).mdifferentiableAt (by simp)) (hpush.mdifferentiableAt (by simp))
  have hscalar := ((oA7 P t hf i).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt s (cZT x s)
  exact hscalar.unique hpair
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open Proofs.M09 abq ah8
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem oup
    (D : aO g) (b : M) {f : aW → M}
    {O : Set aW} (hO : IsOpen O)
    (hf : ContMDiffOn (𝓡 2) (𝓡 n) ∞ f O)
    (lC : MapsTo f O (extChartAt (𝓡 n) b).source)
    {ell : ℝ → aW} {J : Set ℝ} (hJ : IsOpen J)
    (hell : ContDiffOn ℝ ∞ ell J) (hmap : MapsTo ell J O)
    (d : aW) (hd : ∀ r ∈ J, HasDerivAt ell d r) {x : ℝ} (hx : x ∈ J) :
    let u := (extChartAt (𝓡 n) b) ∘ f
    let B := g.c7 (extChartAt (𝓡 n) b).symm
    adf D (f ∘ ell)
      (fun r => jV (f ∘ ell) r) x =
      aaf b
        (aco (aaZ B) u
          (fun q => fderiv ℝ u q d) d (ell x)) (f (ell x)) := by
  let c := extChartAt (𝓡 n) b
  let u := c ∘ f
  let B := g.c7 c.symm
  have he : extChartAt (𝓡 n) b =
      (chartAt (EuclideanSpace ℝ (Fin n)) b).toPartialEquiv := by
    ext y <;> simp
  have hu : ContDiffOn ℝ ∞ u O := by
    intro p hp
    have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (f p) :=
      contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using lC hp)
    exact (contMDiffAt_iff_contDiffAt.mp
      (hc.comp p (hf.contMDiffAt (hO.mem_nhds hp)))).contDiffWithinAt
  have kN : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 2 (f ∘ ell) J :=
    (hf.comp hell.contMDiffOn hmap).of_le (WithTop.coe_le_coe.mpr le_top)
  have uvn : MapsTo (f ∘ ell) J
      (chartAt (EuclideanSpace ℝ (Fin n)) b).source := by
    simpa only [he] using lC.comp hmap
  have hacc := u9.oiu D b hJ kN uvn hx
  let z := fun r => u (ell r)
  have hz (r : ℝ) (hr : r ∈ J) : HasDerivAt z (fderiv ℝ u (ell r) d) r :=
    ((hu.contDiffAt (hO.mem_nhds (hmap hr))).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt r (hd r hr)
  have hz' : (deriv z) =ᶠ[𝓝 x] fun r => fderiv ℝ u (ell r) d := by
    filter_upwards [hJ.mem_nhds hx] with r hr
    exact (hz r hr).deriv
  have hdu : ContDiffAt ℝ ∞ (fun p => fderiv ℝ u p d) (ell x) :=
    ((hu.contDiffAt (hO.mem_nhds (hmap hx))).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const
  have kJ : deriv (deriv z) x = fderiv ℝ (fun p => fderiv ℝ u p d) (ell x) d :=
    hz'.deriv_eq.trans (((hdu.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
      (hd x hx)).deriv)
  have guX : adf D (f ∘ ell)
      (fun r => jV (f ∘ ell) r) x =
      aaf b
        (deriv (deriv z) x + ajp B (u (ell x)) (deriv z x) (deriv z x))
        (f (ell x)) := by
    simpa only [c, u, B, z, he, Function.comp_def] using! hacc
  rw [kJ, (hz x hx).deriv] at guX
  exact guX
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "S" => ay3
theorem h7g
    (g : RiemannianMetric n M) (c : ℝ → M) (sigma : ℝ → ℝ)
    (hc : Qc c)
    (uv9 : ∀ x : ℝ, c (x + c9) = c x)
    (uwa : ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ x y : ℝ,
      g.edist (c x) (c y) ≤ ENNReal.ofReal Lc * ENNReal.ofReal |x - y|)
    (oO : Qc sigma)
    (uwb : ∀ x : ℝ, sigma (x + c9) = sigma x + c9)
    (uwc : ∃ Ls : ℝ, 0 ≤ Ls ∧ ∀ x y : ℝ,
      |sigma x - sigma y| ≤ Ls * |x - y|) :
    ∃ A : agw g c (c ∘ sigma),
      A.map = (fun p : aW =>
        c ((1 - p 1) * p 0 + p 1 * sigma (p 0))) ∧ A.area = 0 := by
  obtain ⟨Lc, hLc, hcL⟩ := uwa
  obtain ⟨Ls, hLs, hsL⟩ := uwc
  let ell : aW → ℝ := fun p =>
    (1 - p 1) * p 0 + p 1 * sigma (p 0)
  let F : aW → M := c ∘ ell
  let K : ℝ := 1 + Ls + c9 + |sigma 0| + Ls * c9
  have hP : 0 < c9 := by unfold c9; positivity
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  let K0 : ℝ≥0 := ⟨K, hK⟩
  let Lc0 : ℝ≥0 := ⟨Lc, hLc⟩
  have hSsub : S ⊆ pJ := by
    intro x hx
    simp only [ay3, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, Set.mem_Ioo] at hx
    change 0 ≤ x 0 ∧ x 0 ≤ c9 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1
    have h0 := hx 0 trivial
    have h1 := hx 1 trivial
    exact ⟨h0.1.le, h0.2.le, h1.1.le, h1.2.le⟩
  have aae {p : aW} (hp : p ∈ pJ) :
      0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := hp
  have eNf {p q : aW}
      (hp : p ∈ pJ) (hq : q ∈ pJ) :
      |ell p - ell q| ≤ K * ‖p - q‖ := by
    have hp' := aae hp
    have hq' := aae hq
    have hxp : |p 0 - q 0| ≤ ‖p - q‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) 0
    have hsp : |p 1 - q 1| ≤ ‖p - q‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) 1
    have uwe : |sigma (q 0)| ≤ |sigma 0| + Ls * c9 := by
      calc
        |sigma (q 0)| ≤ |sigma (q 0) - sigma 0| + |sigma 0| := by
          calc
            |sigma (q 0)| = |(sigma (q 0) - sigma 0) + sigma 0| := by ring_nf
            _ ≤ |sigma (q 0) - sigma 0| + |sigma 0| := abs_add_le _ _
        _ ≤ Ls * |q 0 - 0| + |sigma 0| := by
          gcongr
          exact hsL (q 0) 0
        _ ≤ Ls * c9 + |sigma 0| := by
          have hq0 : |q 0 - 0| ≤ c9 := by
            rw [sub_zero, abs_of_nonneg hq'.1]
            exact hq'.2.1
          have hmul := mul_le_mul_of_nonneg_left hq0 hLs
          exact add_le_add hmul (le_refl _)
        _ = |sigma 0| + Ls * c9 := by ring
    have h7i :
        |(1 - p 1) * (p 0 - q 0)| ≤ ‖p - q‖ := by
      rw [abs_mul, abs_of_nonneg (by linarith [hp'.2.2.2])]
      calc
        (1 - p 1) * |p 0 - q 0| ≤ 1 * |p 0 - q 0| :=
          by
            simpa only [one_mul] using
              (mul_le_of_le_one_left (abs_nonneg (p 0 - q 0))
                (sub_le_self _ hp'.2.2.1))
        _ ≤ ‖p - q‖ := by simpa only [one_mul] using hxp
    have k7Y :
        |p 1 * (sigma (p 0) - sigma (q 0))| ≤ Ls * ‖p - q‖ := by
      rw [abs_mul]
      have hsig := hsL (p 0) (q 0)
      have hp1 : |p 1| ≤ 1 := by simpa [abs_of_nonneg hp'.2.2.1] using hp'.2.2.2
      calc
        |p 1| * |sigma (p 0) - sigma (q 0)| ≤
            1 * (Ls * |p 0 - q 0|) := by gcongr
        _ ≤ Ls * ‖p - q‖ := by simpa using (mul_le_mul_of_nonneg_left hxp hLs)
    have uwf :
        |(q 1 - p 1) * q 0| ≤ c9 * ‖p - q‖ := by
      rw [abs_mul]
      have hq0 : |q 0| ≤ c9 := by simpa [abs_of_nonneg hq'.1] using hq'.2.1
      calc
        |q 1 - p 1| * |q 0| ≤ ‖p - q‖ * c9 :=
          mul_le_mul (by simpa only [abs_sub_comm] using hsp) hq0
            (abs_nonneg _) (by positivity)
        _ = c9 * ‖p - q‖ := by ring
    have uwg :
        |(p 1 - q 1) * sigma (q 0)| ≤
          (|sigma 0| + Ls * c9) * ‖p - q‖ := by
      rw [abs_mul]
      calc
        |p 1 - q 1| * |sigma (q 0)| ≤
            ‖p - q‖ * (|sigma 0| + Ls * c9) :=
          mul_le_mul hsp uwe (abs_nonneg _) (by positivity)
        _ = (|sigma 0| + Ls * c9) * ‖p - q‖ := by ring
    have hdecomp : ell p - ell q =
        (1 - p 1) * (p 0 - q 0) +
          p 1 * (sigma (p 0) - sigma (q 0)) +
          (q 1 - p 1) * q 0 + (p 1 - q 1) * sigma (q 0) := by
      dsimp [ell]
      ring
    rw [hdecomp]
    calc
      |(1 - p 1) * (p 0 - q 0) + p 1 * (sigma (p 0) - sigma (q 0)) +
          (q 1 - p 1) * q 0 + (p 1 - q 1) * sigma (q 0)| ≤
          |(1 - p 1) * (p 0 - q 0)| +
            |p 1 * (sigma (p 0) - sigma (q 0))| +
            |(q 1 - p 1) * q 0| + |(p 1 - q 1) * sigma (q 0)| := by
        calc
          _ ≤ |(1 - p 1) * (p 0 - q 0) + p 1 * (sigma (p 0) - sigma (q 0)) +
              (q 1 - p 1) * q 0| + |(p 1 - q 1) * sigma (q 0)| := abs_add_le _ _
          _ ≤ (|(1 - p 1) * (p 0 - q 0)| +
              |p 1 * (sigma (p 0) - sigma (q 0))| +
              |(q 1 - p 1) * q 0|) + |(p 1 - q 1) * sigma (q 0)| := by
            have uwh :
                |(1 - p 1) * (p 0 - q 0) +
                  p 1 * (sigma (p 0) - sigma (q 0)) +
                  (q 1 - p 1) * q 0| ≤
                |(1 - p 1) * (p 0 - q 0)| +
                  |p 1 * (sigma (p 0) - sigma (q 0))| +
                  |(q 1 - p 1) * q 0| := by
              calc
                _ ≤ |(1 - p 1) * (p 0 - q 0) +
                    p 1 * (sigma (p 0) - sigma (q 0))| +
                    |(q 1 - p 1) * q 0| := abs_add_le _ _
                _ ≤ (|(1 - p 1) * (p 0 - q 0)| +
                    |p 1 * (sigma (p 0) - sigma (q 0))|) +
                    |(q 1 - p 1) * q 0| :=
                  add_le_add (abs_add_le _ _) (le_refl _)
                _ = _ := by ring
            exact add_le_add uwh (le_refl _)
          _ = _ := by ring
      _ ≤ K * ‖p - q‖ := by
        dsimp [K]
        nlinarith [h7i, k7Y, uwf, uwg]
  have uwi : Qp K0 ell S := by
    intro p hp q hq
    have hpD : p ∈ pJ := by
      exact hSsub hp
    have hqD : q ∈ pJ := by
      exact hSsub hq
    have h := eNf hpD hqD
    change edist (ell p) (ell q) ≤
      (K0 : ℝ≥0∞) * edist p q
    have h' : ENNReal.ofReal |ell p - ell q| ≤
        ENNReal.ofReal K * ENNReal.ofReal ‖p - q‖ := by
      rw [← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal h
    have hK0 : (K0 : ℝ≥0∞) = ENNReal.ofReal K := by
      change ENNReal.ofNNReal (NNReal.mk K hK) = ENNReal.ofReal K
      rw [ENNReal.ofReal_eq_coe_nnreal hK]
    rw [hK0]
    simpa only [edist_dist, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using h'
  have uwj : ∀ x ∈ S, ∀ y ∈ S,
      g.edist (F x) (F y) ≤
        (Lc0 : ℝ≥0∞) * ENNReal.ofReal |ell x - ell y| := by
    intro x hx y hy
    have h := hcL (ell x) (ell y)
    have uwk : (Lc0 : ℝ≥0∞) = ENNReal.ofReal Lc := by
      change ENNReal.ofNNReal (NNReal.mk Lc hLc) = ENNReal.ofReal Lc
      rw [ENNReal.ofReal_eq_coe_nnreal hLc]
    rw [uwk]
    simpa only [F, Function.comp_apply] using h
  obtain ⟨hzero, _hint, ae1c⟩ :=
    nRQ g a8W
      uwi uwj
  have uwl : ∀ᵐ z ∂volume, z ∈ S → abV g F z = 0 :=
    (ae_restrict_iff' a8W.measurableSet).mp hzero
  have uwm : ∀ᵐ z ∂volume.restrict pJ,
      abV g F z = 0 := by
    apply (ae_restrict_iff' cZR).mpr
    filter_upwards [uwl, cfM] with z hz hzS hzD
    exact hz (hzS.mp hzD)
  have oBi : (∫ z in pJ, abV g F z) = 0 := by
    rw [integral_congr_ae uwm, integral_zero]
  have bzN : Qh F pJ := by
    apply (hc.comp (by fun_prop)).continuousOn
  have uwn : ∀ x s : ℝ,
      F (g8 (x + c9) s) = F (g8 x s) := by
    intro x s
    have uwo : ell (g8 (x + c9) s) =
        ell (g8 x s) + c9 := by
      dsimp [ell, g8]
      rw [uwb x]
      ring
    change c (ell (g8 (x + c9) s)) =
      c (ell (g8 x s))
    rw [uwo, uv9]
  have uwp : ∀ x : ℝ, F (g8 x 0) = c x := by
    intro x
    dsimp [F, ell, Function.comp_def, g8]
    simp
  have uwq : ∀ x : ℝ, F (g8 x 1) = (c ∘ sigma) x := by
    intro x
    dsimp [F, ell, Function.comp_def, g8]
    simp
  have csZ : ∀ p q : pJ,
      g.edist (F p) (F q) ≤
        ENNReal.ofReal (Lc * K) * ENNReal.ofReal ‖(p : aW) - q‖ := by
    intro p q
    have aak := hcL (ell p) (ell q)
    have hell := eNf p.2 q.2
    have hmul := ENNReal.ofReal_le_ofReal hell
    have hnonneg : 0 ≤ K * ‖(p : aW) - q‖ := mul_nonneg hK (norm_nonneg _)
    calc
      g.edist (F p) (F q) ≤ ENNReal.ofReal Lc * ENNReal.ofReal |ell p - ell q| := by
        simpa only [F, Function.comp_apply] using aak
      _ ≤ ENNReal.ofReal Lc * ENNReal.ofReal (K * ‖(p : aW) - q‖) := by
        gcongr
      _ = ENNReal.ofReal (Lc * K) * ENNReal.ofReal ‖(p : aW) - q‖ := by
        rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul hLc]
        ring
  have hfinite : volume S ≠ (⊤ : ENNReal) := by
    rw [← measure_congr cfM]
    exact dmp
  obtain ⟨A, hmap, aeW⟩ := eMJ g F bzN uwn
    uwp uwq (mul_nonneg hLc hK) csZ hfinite
    (show (∫ z in pJ, abV g F z) < 1 by
      rw [oBi]
      norm_num)
  refine ⟨A, hmap, ?_⟩
  change (∫ z in pJ, abV g A.map z) = 0
  rw [hmap]
  exact oBi
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
omit [Qg (𝓡 n) ∞ M] in
theorem udb
    {v : ℝ × aW → M} {t : ℝ} {p : aW}
    (hv : Qi 𝓘(ℝ, ℝ × aW) (𝓡 n) v (t, p)) (d : aW) :
    mfderiv (𝓡 2) (𝓡 n) (fun z => v (t, z)) p d =
      mfderiv 𝓘(ℝ, ℝ × aW) (𝓡 n) v (t, p) (0, d) := by
  have w8 := hasFDerivAt_prodMk_right (𝕜 := ℝ) t p
  have hmd : Qi (𝓡 2) 𝓘(ℝ, ℝ × aW)
      (fun z : aW => (t, z)) p := w8.differentiableAt.mdifferentiableAt
  have hd : mfderiv (𝓡 2) 𝓘(ℝ, ℝ × aW) (fun z : aW => (t, z)) p d =
      (0, d) := by
    rw [mfderiv_eq_fderiv, w8.fderiv]
    rfl
  have hchain := mfderiv_comp_apply p hv hmd d
  rw [hd] at hchain
  exact hchain
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem udc
    {c : ℝ → ℝ → M} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hc : Qo 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun q : ℝ × ℝ => c q.1 q.2) O) {p : ℝ × ℝ} (hp : p ∈ O) :
    Qy 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod (𝓡 n)) ∞
      (fun q : ℝ × ℝ => (⟨c q.1 q.2, jV (c q.1) q.2⟩ :
        Qv (𝓡 n) M)) p := by
  let f := fun q : ℝ × ℝ => c q.1 q.2
  have hfp : Qy 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ f p := hc.contMDiffAt (hO.mem_nhds hp)
  have hv : Qy 𝓘(ℝ, ℝ × ℝ)
      ((𝓘(ℝ, ℝ × ℝ)).prod 𝓘(ℝ, ℝ × ℝ)) ∞
      (fun q : ℝ × ℝ => (⟨q, (0, 1)⟩ : Qv 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) p := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := ((0 : ℝ), (1 : ℝ)))⟩
  have hpush := (hfp.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates hv hfp
  apply hpush.congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hp] with q hq
  have w8 := hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2
  have fJ3 : Qi 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun r : ℝ => (q.1, r)) q.2 := w8.differentiableAt.mdifferentiableAt
  have hder : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun r : ℝ => (q.1, r)) q.2 1 = (0, 1) := by
    rw [mfderiv_eq_fderiv, w8.fderiv]
    rfl
  have hchain := mfderiv_comp_apply q.2
    ((hc.contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp)) fJ3 (1 : ℝ)
  rw [hder] at hchain
  exact congrArg (fun v : Qm (𝓡 n) (c q.1 q.2) =>
    (⟨c q.1 q.2, v⟩ : Qv (𝓡 n) M)) hchain
theorem udd
    {g : RiemannianMetric n M} (D : aO g)
    {c : ℝ → ℝ → M} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hc : Qo 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun q : ℝ × ℝ => c q.1 q.2) O) {t x : ℝ} (hp : (t, x) ∈ O) :
    Qn
      (fun r => (1 / 2 : ℝ) * g.inner (c r x)
        (jV (c r) x) (jV (c r) x))
      (g.inner (c t x)
        (adf D (c t)
          (fun y => jV (fun r => c r y) t) x)
        (jV (c t) x)) t := by
  have w8 : Qy 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun r : ℝ => (r, x)) t :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.prodMk contDiffAt_const)
  have aak : Qi 𝓘(ℝ, ℝ) (𝓡 n) (fun r => c r x) t :=
    ((hc.contMDiffAt (hO.mem_nhds hp)).comp t w8).mdifferentiableAt (by simp)
  have hX := ((udc hO hc hp).comp t w8).mdifferentiableAt
    (by simp)
  have hpair := (oY.bSs D aak hX hX).const_mul (1 / 2 : ℝ)
  have bl7 := oY.h4e D c hO hc hp
  convert! hpair using 1
  rw [← bl7, g.symm (c t x) (jV (c t) x)]
  ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Proofs.lT
theorem ozs
    {O : Set aW} (hO : IsOpen O)
    {u : aW → ℝ} {V : Fin 2 → aW → ℝ}
    (hu : MemLp u 2 (volume.restrict O))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict O))
    (hw : ∀ i, aaK i (V i) u O)
    (q : aW → aW) (Z : Fin 2 → aW → aW)
    (hZ : ∀ i, MemLp (Z i) 2 (volume.restrict O))
    (hq : ∀ i j, aaK i (fun p => Z i p j) (fun p => q p j) O)
    (k : ℝ) (zW : q =ᵐ[volume.restrict O] fun p => lO (k * u p)) :
    ∀ i, ∀ᵐ p ∂volume.restrict O, ‖Z i p‖ ^ 2 = k ^ 2 * (V i p) ^ 2 := by
  let C := fun x : ℝ => Real.cos (k * x)
  let S := fun x : ℝ => Real.sin (k * x)
  have hC : Qj ℝ 1 C := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hS : Qj ℝ 1 S := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hdC (x : ℝ) : deriv C x = -Real.sin (k * x) * k := by
    simpa only [C, mul_one, id_eq] using ((hasDerivAt_id x).const_mul k).cos.deriv
  have hdS (x : ℝ) : deriv S x = Real.cos (k * x) * k := by
    simpa only [S, mul_one, id_eq] using ((hasDerivAt_id x).const_mul k).sin.deriv
  have hK : 0 < |k| + 1 := by positivity
  have hbC (x : ℝ) : |deriv C x| ≤ |k| + 1 := by
    rw [hdC, abs_mul, abs_neg]
    have h := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (k * x)) (abs_nonneg k)
    linarith
  have hbS (x : ℝ) : |deriv S x| ≤ |k| + 1 := by
    rw [hdS, abs_mul]
    have h := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (k * x)) (abs_nonneg k)
    linarith
  have hqC : (fun p => q p 0) =ᵐ[volume.restrict O] fun p => C (u p) := by
    filter_upwards [zW] with p hp
    rw [hp]
    rfl
  have hqS : (fun p => q p 1) =ᵐ[volume.restrict O] fun p => S (u p) := by
    filter_upwards [zW] with p hp
    rw [hp]
    rfl
  intro i
  have k9m := jvD hO hu hV hw hC hK hbC
    ((hZ i).eval_piLp 0) (bWv hqC EventuallyEq.rfl (hq i 0))
  have k9n := jvD hO hu hV hw hS hK hbS
    ((hZ i).eval_piLp 1) (bWv hqS EventuallyEq.rfl (hq i 1))
  filter_upwards [k9m, k9n] with p hpC hpS
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hpC, hpS, hdC, hdS]
  calc
    _ = (Real.sin (k * u p) ^ 2 + Real.cos (k * u p) ^ 2) *
        (k ^ 2 * (V i p) ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped ContDiff Manifold
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
theorem uqu
    {O : Set aW} (hO : IsOpen O) {u v : aW → ℝ} {i : Fin 2}
    (hu : MemLp u 2 (volume.restrict O)) (hv : MemLp v 2 (volume.restrict O))
    (hlocal : ∀ a ∈ O, ∃ U : Set aW,
      IsOpen U ∧ a ∈ U ∧ U ⊆ O ∧ aaK i v u U) :
    aaK i v u O := by
  classical
  choose U hU hmem hUO hw using fun a : O => hlocal a a.property
  intro phi jw hc hs
  have hcover : tsupport phi ⊆ ⋃ a : O, U a := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hs hp⟩, hmem ⟨p, hs hp⟩⟩
  obtain ⟨rho, jD⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓡 2) (isClosed_tsupport phi) U hU hcover
  have hfinite := rho.locallyFinite.finite_nonempty_inter_compact hc
  let J := hfinite.toFinset
  let psi := fun (j : O) p => rho j p * phi p
  have aad (j : O) : Qj ℝ ∞ (psi j) :=
    (contMDiff_iff_contDiff.mp (rho j).contMDiff).mul jw
  have k9p (j : O) : Qu (psi j) := hc.mul_left
  have eM9 (j : O) : tsupport (psi j) ⊆ U j :=
    (tsupport_mul_subset_left (f := (rho j : aW → ℝ)) (g := phi)).trans (jD j)
  have hsum : phi = fun p => ∑ j ∈ J, psi j p := by
    funext p
    by_cases hp : phi p = 0
    · simp only [psi, hp, mul_zero, Finset.sum_const_zero]
    · have hpS := subset_tsupport phi hp
      have hsupport : Function.support (fun j : O => rho j p) ⊆ J := by
        intro j hj
        exact hfinite.mem_toFinset.mpr ⟨p, hj, hpS⟩
      have uqv : ∑ j ∈ J, rho j p = 1 := by
        rw [← finsum_eq_sum_of_support_subset _ hsupport]
        exact rho.sum_eq_one hpS
      simp only [psi, ← Finset.sum_mul, uqv, one_mul]
  let d := fun (f : aW → ℝ) p => fderiv ℝ f p (EuclideanSpace.single i 1)
  have hd (j : O) : Qc (d (psi j)) :=
    ((aad j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc (j : O) : Qu (d (psi j)) :=
    (k9p j).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have a6q (j : O) : MemLp (d (psi j)) 2 (volume.restrict O) :=
    ((hd j).memLp_of_hasCompactSupport (hdc j)).restrict O
  have k80 (j : O) : MemLp (psi j) 2 (volume.restrict O) :=
    ((aad j).continuous.memLp_of_hasCompactSupport (k9p j)).restrict O
  have ozh (j : O) : IntegrableOn (fun p => u p * d (psi j) p) O :=
    hu.integrable_mul (a6q j)
  have uqw (j : O) : IntegrableOn (fun p => v p * psi j p) O :=
    hv.integrable_mul (k80 j)
  have heq (j : O) : (∫ p in O, u p * d (psi j) p) = -(∫ p in O, v p * psi j p) := by
    have h0 : (∫ p in O, u p * d (psi j) p) =
        ∫ p in U j, u p * d (psi j) p := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO.measurableSet (hUO j)
      intro p hp
      have hn : p ∉ tsupport (psi j) := fun h => hp.2 (eM9 j h)
      simp only [d, fderiv_of_notMem_tsupport ℝ hn, zero_apply, mul_zero]
    have h1 : (∫ p in O, v p * psi j p) = ∫ p in U j, v p * psi j p := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO.measurableSet (hUO j)
      intro p hp
      have hn : p ∉ tsupport (psi j) := fun h => hp.2 (eM9 j h)
      rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
    rw [h0, h1]
    exact hw j (psi j) (aad j) (k9p j) (eM9 j)
  have erh (p : aW) : d phi p = ∑ j ∈ J, d (psi j) p := by
    conv_lhs => rw [hsum]
    dsimp only [d]
    rw [fderiv_fun_sum (fun j _ => (aad j).differentiable (by simp) p)]
    simp only [sum_apply]
  change (∫ p in O, u p * d phi p) = -(∫ p in O, v p * phi p)
  calc
    _ = ∑ j ∈ J, ∫ p in O, u p * d (psi j) p := by
      simp_rw [erh, Finset.mul_sum]
      exact integral_finsetSum _ (fun j _ => ozh j)
    _ = -(∑ j ∈ J, ∫ p in O, v p * psi j p) := by
      simp only [heq, Finset.sum_neg_distrib]
    _ = _ := by
      congr 1
      rw [hsum]
      simp_rw [Finset.mul_sum]
      exact (integral_finsetSum _ (fun j _ => uqw j)).symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem oyq {f : aW → ℝ} {K : ℝ≥0}
    (hf : Qp K f pJ) (i : Fin 2) :
    aaK i (fun p => fderiv ℝ f p (EuclideanSpace.single i 1)) f S := by
  obtain ⟨F, hF, heq⟩ := hf.extend_real
  have hv : F =ᵐ[mu] f := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    exact (heq (interior_subset hp)).symm
  have hd : (fun p => lineDeriv ℝ F p (EuclideanSpace.single i 1)) =ᵐ[mu]
      (fun p => fderiv ℝ f p (EuclideanSpace.single i 1)) := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
      ae_restrict_of_ae (hF.ae_differentiableAt (μ := volume))] with p hp hdp
    have iJ : f =ᶠ[𝓝 p] F := by
      filter_upwards [isOpen_interior.mem_nhds hp] with q hq
      exact heq (interior_subset hq)
    rw [hdp.lineDeriv_eq_fderiv, iJ.fderiv_eq]
  exact bWv hv hd
    (gup hF i)
theorem ox3
    {F : Type*} [Ql F] [Qs ℝ F]
    {f : aW → F} {K : ℝ≥0} (hf : Qp K f pJ) :
    MemLp f 2 mu := by
  apply (memLp_two_iff_integrable_sq_norm
    ((hf.continuousOn.mono interior_subset).aestronglyMeasurable
      isOpen_interior.measurableSet)).mpr
  exact (hf.continuousOn.norm.pow 2).integrableOn_compact
    aR3 |>.mono_set interior_subset
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem guu {f : aW → E} {K : ℝ≥0}
    (hf : Qp K f pJ) (b : Fin m) :
    Qp
      (‖PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) b‖₊ * K)
      (fun p => f p b) pJ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) b).lipschitz.comp_lipschitzOnWith hf
theorem h7J {f : aW → E}
    (hdiff : ∀ᵐ p ∂mu, Ja ℝ f p) (i : Fin 2) (b : Fin m) :
    (fun p => fderiv ℝ (fun q => f q b) p (EuclideanSpace.single i 1)) =ᵐ[mu]
      (fun p => (fderiv ℝ f p (EuclideanSpace.single i 1)) b) := by
  filter_upwards [hdiff] with p hp
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) b
  have hd := (P.hasFDerivAt.comp p hp.hasFDerivAt).fderiv
  exact congrArg (fun L => L (EuclideanSpace.single i 1)) hd
theorem unt {f : aW → E} {K : ℝ≥0}
    (hf : Qp K f pJ)
    (hdiff : ∀ᵐ p ∂mu, Ja ℝ f p) (i : Fin 2) :
    MemLp (fun p => fderiv ℝ f p (EuclideanSpace.single i 1)) 2 mu := by
  let : IsFiniteMeasure mu := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono interior_subset).trans_lt aR3.measure_lt_top⟩
  apply MemLp.of_eval_piLp
  intro b
  have hh := (b0L isOpen_interior
    ((guu hf b).mono interior_subset)
    (EuclideanSpace.single i 1)).mono_exponent (p := 2) le_top
  exact (memLp_congr_ae (h7J hdiff i b)).mp hh
theorem unu {f : aW → E} {K : ℝ≥0}
    (hf : Qp K f pJ)
    (hdiff : ∀ᵐ p ∂mu, Ja ℝ f p) (i : Fin 2) (b : Fin m) :
    aaK i (fun p => (fderiv ℝ f p (EuclideanSpace.single i 1)) b)
      (fun p => f p b) S :=
  bWv EventuallyEq.rfl (h7J hdiff i b)
    (oyq (guu hf b) i)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.bgM
theorem uhY
    {X E : Type*} [MeasurableSpace X] [Ql E]
    [InnerProductSpace ℝ E] {mu : Measure X} [IsFiniteMeasure mu]
    (f : ℕ → X → E) (u : X → E) (hf : ∀ j, MemLp (f j) 2 mu) (hu : MemLp u 2 mu)
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ j x, ‖f j x‖ ≤ R)
    (hlim : ∀ᵐ x ∂mu, Tendsto (fun j => f j x) atTop (𝓝 (u x))) :
    Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hu.toLp u)) := by
  have hub : ∀ᵐ x ∂mu, ‖u x‖ ≤ R := hlim.mono fun x hx =>
    le_of_tendsto hx.norm (Eventually.of_forall fun j => hb j x)
  have hdom (j : ℕ) : ∀ᵐ x ∂mu, ‖‖f j x - u x‖ ^ 2‖ ≤ (2 * R) ^ 2 := by
    filter_upwards [hub] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    exact (norm_sub_le _ _).trans (by linarith [hb j x])
  have hpoint : ∀ᵐ x ∂mu, Tendsto (fun j => ‖f j x - u x‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hlim] with x hx
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      (hx.sub_const                                (u x)).norm.pow 2
  have juA := tendsto_integral_of_dominated_convergence (fun _ : X => (2 * R) ^ 2)
    (fun j => ((hf j).aestronglyMeasurable.sub hu.aestronglyMeasurable).norm.pow 2)
    (integrable_const _) hdom hpoint
  have heq (j : ℕ) : ‖(hf j).toLp (f j) - hu.toLp u‖ ^ 2 =
      ∫ x, ‖f j x - u x‖ ^ 2 ∂mu := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf j).toLp (f j)) (hu.toLp u),
      (hf j).coeFn_toLp, hu.coeFn_toLp] with x hx hfx hux
    simp only [hx, Pi.sub_apply, hfx, hux]
  have hsq : Tendsto (fun j => ‖(hf j).toLp (f j) - hu.toLp u‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [heq, integral_zero, Pi.pow_apply, Pi.sub_apply] using juA
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsq.sqrt
theorem uhZ
    {H : Type*} [Ql H] [InnerProductSpace ℝ H]
    {u : ℕ → H} {v : H} (hu : aLL u v)
    {b : ℕ → ℝ} {B : ℝ} (hb : Tendsto b atTop (𝓝 B)) (hbound : ∀ j, ‖u j‖ ^ 2 ≤ b j) :
    ‖v‖ ^ 2 ≤ B := by
  have hl := (hu ((innerSL ℝ) v)).const_mul 2 |>.sub_const (‖v‖ ^ 2)
  have hlim : Tendsto (fun j => 2 * inner ℝ v (u j) - ‖v‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq, two_mul,
      add_sub_cancel_right] using hl
  apply le_of_tendsto_of_tendsto hlim hb
  exact Eventually.of_forall fun j => (show 2 * inner ℝ v (u j) - ‖v‖ ^ 2 ≤ ‖u j‖ ^ 2 by
    nlinarith [real_inner_le_norm v (u j), sq_nonneg (‖u j‖ - ‖v‖)]).trans (hbound j)
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem uh0
    {S : Set aW} (V : ℕ → Fin 2 → aW → E)
    (hV : ∀ j i, MemLp (V j i) 2 (volume.restrict S))
    {C : ℝ} (hC : ∀ j i, (∫ p in S, ‖V j i p‖ ^ 2) ≤ C) :
    ∃ (k : ℕ → ℕ) (W : Fin 2 → Lp E 2 (volume.restrict S)), StrictMono k ∧
      ∀ i, aLL (fun j => (hV (k j) i).toLp (V (k j) i)) (W i) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hnorm (j : ℕ) (i : Fin 2) :
      ‖(hV j i).toLp (V j i)‖ ≤ Real.sqrt (max C 0) := by
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    calc
      _ = ∫ p in S, ‖V j i p‖ ^ 2 := integral_congr_ae
        ((hV j i).coeFn_toLp.mono fun p hp => congrArg (fun v : E => ‖v‖ ^ 2) hp)
      _ ≤ C := hC j i
      _ ≤ max C 0 := le_max_left _ _
  obtain ⟨w0, k0, hk0, hw0⟩ := fKc
    (fun j => (hV j 0).toLp (V j 0)) (fun j => hnorm j 0)
  obtain ⟨w1, k1, hk1, hw1⟩ := fKc
    (fun j => (hV (k0 j) 1).toLp (V (k0 j) 1)) (fun j => hnorm (k0 j) 1)
  refine ⟨k0 ∘ k1, ![w0, w1], hk0.comp hk1, ?_⟩
  intro i
  fin_cases i
  · exact fun L => (hw0 L).comp hk1.tendsto_atTop
  · exact hw1
private theorem eMT
    {S : Set aW} (phi : aW → ℝ) (hp : MemLp phi 2 (volume.restrict S))
    (b : Fin m) (u : Lp E 2 (volume.restrict S)) :
    bqv phi hp (caw.b5x (volume.restrict S) b u) =
      ∫ p in S, phi p * u p b := by
  rw [dmu]
  apply integral_congr_ae
  filter_upwards [caw.fKj (volume.restrict S) b u]
    with p hp
  simp only [hp, smul_eq_mul]
theorem uh1
    {S : Set aW} {u v : ℕ → Lp E 2 (volume.restrict S)}
    {U V : Lp E 2 (volume.restrict S)}
    (hu : aLL u U) (hv : aLL v V) (i : Fin 2) (b : Fin m)
    (hw : ∀ j, aaK i (fun p => v j p b) (fun p => u j p b) S) :
    aaK i (fun p => V p b) (fun p => U p b) S := by
  intro phi jw hc hs
  let azE : aW → ℝ := fun p => fderiv ℝ phi p (EuclideanSpace.single i 1)
  have hp : MemLp phi 2 (volume.restrict S) :=
    (jw.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have hdp : MemLp azE 2 (volume.restrict S) :=
    (((jw.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)).mono_measure Measure.restrict_le_self
  let P := caw.b5x (volume.restrict S) b
  have hup : aLL (fun j => P (u j)) (P U) := fun L => hu (L.comp P)
  have hvp : aLL (fun j => P (v j)) (P V) := fun L => hv (L.comp P)
  have hlim := h7e hvp hup
    (bqv (F := ℝ) azE hdp) (bqv phi hp) (fun j => by
      rw [eMT, eMT]
      simpa only [azE, mul_comm] using hw j phi jw hc hs)
  rw [eMT, eMT] at hlim
  simpa only [azE, mul_comm] using hlim
theorem uh2
    {S : Set aW} (hS : IsOpen S) {f : aW → E} (hf : Qj ℝ 1 f)
    (i : Fin 2) (b : Fin m) : aaK i
      (fun p => (fderiv ℝ f p (EuclideanSpace.single i 1)) b) (fun p => f p b) S := by
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) b
  have hb : Qj ℝ 1 (fun p => f p b) := P.contDiff.comp hf
  have aaj := aaK.of_contDiff (Ω := S) hS (i := i) hb
  have hd : (fun p => fderiv ℝ (fun q => f q b) p (EuclideanSpace.single i 1)) =
      fun p => (fderiv ℝ f p (EuclideanSpace.single i 1)) b := by
    funext p
    have hh := (P.hasFDerivAt.comp p (hf.differentiable (by simp) p).hasFDerivAt).fderiv
    exact congrArg (fun L => L (EuclideanSpace.single i 1)) hh
  rwa [hd] at aaj
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology
namespace PoincareMT
theorem ox0 {Y : Type*} [Qb Y]
    (W : ℝ → Y) {T : ℝ} (hT : 0 < T) (hW : Qh W (Icc (0 : ℝ) T))
    (rP : W 0 = W T) :
    ∃ U : ℝ → Y, Qc U ∧ Function.Periodic U T ∧ EqOn U W (Icc (0 : ℝ) T) := by
  let : Fact (0 < T) := ⟨hT⟩
  let U := fun x : ℝ => AddCircle.liftIco T 0 W (x : Qd T)
  have h0 : U 0 = W 0 :=
    AddCircle.liftIco_zero_coe_apply ⟨le_rfl, hT⟩
  refine ⟨U, (AddCircle.liftIco_zero_continuous rP hW).comp
    (AddCircle.continuous_mk' T), ?_, ?_⟩
  · intro x
    exact congrArg (AddCircle.liftIco T 0 W) (AddCircle.coe_add_period T x)
  · intro x hx
    by_cases hxt : x = T
    · subst x
      change AddCircle.liftIco T 0 W (T : AddCircle T) = W T
      rw [AddCircle.coe_period]
      exact h0.trans rP
    · exact AddCircle.liftIco_zero_coe_apply ⟨hx.1, lt_of_le_of_ne hx.2 hxt⟩
theorem oxZ
    {E : Type*} [PseudoMetricSpace E] (W : ℝ → E) {T : ℝ} (hT : 0 < T)
    (hW : Qh W (Icc (0 : ℝ) T)) {C : Set E}
    (hC : IsClosed C) (hne : C.Nonempty)
    (hae : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) T), W x ∈ C) :
    MapsTo W (Icc (0 : ℝ) T) C := by
  have hd : Qh (fun x => Metric.infDist (W x) C) (Icc (0 : ℝ) T) :=
    (Metric.continuous_infDist_pt C).comp_continuousOn hW
  have hz : (fun x => Metric.infDist (W x) C) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
      (fun _ => (0 : ℝ)) :=
    hae.mono (fun x hx => Metric.infDist_zero_of_mem hx)
  have hclosure : Icc (0 : ℝ) T ⊆ closure (interior (Icc (0 : ℝ) T)) := by
    rw [interior_Icc, closure_Ioo hT.ne]
  have heq := Measure.eqOn_of_ae_eq hz hd continuousOn_const hclosure
  intro x hx
  exact (hC.mem_iff_infDist_zero hne).mpr (heq hx)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
open Proofs.lT
theorem ufO : Function.Periodic aoc c9 := by
  intro x
  ext i
  fin_cases i <;> simp [aoc, c9, Real.sin_add_two_pi, Real.cos_add_two_pi]
theorem k7F
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a : aW) (rho : ℝ) (V : Fin 2 → aW → E) (x s : ℝ) :
    cfN a rho V (g8 x s) =
      (rho * Real.exp (-s) * aoc (x - Real.pi) 0) •
        V 0 (aWn a rho (g8 x s)) +
      (rho * Real.exp (-s) * aoc (x - Real.pi) 1) •
        V 1 (aWn a rho (g8 x s)) := by
  unfold cfN
  rw [ou6]
  simp [g8]
theorem ufP
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a : aW) (rho : ℝ) (V : Fin 2 → aW → E) (s : ℝ) :
    Function.Periodic (fun x => cfN a rho V (g8 x s))
      c9 := by
  intro x
  dsimp only
  rw [k7F, k7F,
    k7E]
  have hx : x + c9 - Real.pi = (x - Real.pi) + c9 := by ring
  rw [hx, ufO]
end PoincareMT
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
theorem dPO {alpha : Type*} [MeasurableSpace alpha]
    {mu : Measure alpha} {f g : alpha → ℝ} (hf : MemLp f 2 mu) (hg : MemLp g 2 mu) :
    (∫ x, f x * g x ∂mu) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂mu) * ∫ x, (g x) ^ 2 ∂mu := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) mu := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) mu := by simpa using hg
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  have aru : (∫ x, |f x| * |g x| ∂mu) ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂mu) * Real.sqrt (∫ x, (g x) ^ 2 ∂mu) := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using hh
  have hn : |∫ x, f x * g x ∂mu| ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂mu) * Real.sqrt (∫ x, (g x) ^ 2 ∂mu) := by
    calc
      _ ≤ ∫ x, |f x * g x| ∂mu := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun x => f x * g x) (μ := mu)
      _ = ∫ x, |f x| * |g x| ∂mu := by simp only [abs_mul]
      _ ≤ _ := aru
  have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))).mpr hn
  simpa only [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
    using hsq
private theorem juW {f : ℝ → ℝ} (hc : Qh f (Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  apply (memLp_two_iff_integrable_sq
    ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mpr
  exact ((hc.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
variable {g : RiemannianMetric 2 Plane} (D : aO g)
def gui (H : Plane → ℝ) : ℝ :=
  ∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1,
    (fderiv ℝ (H ∘ afM) z (1, 0)) ^ 2
def dAr (H : Plane → ℝ) (r : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ H (afM (r, t))‖ ^ 2
theorem ui5 {H : Plane → ℝ} (hHc : Qc H)
    (hHs : Qo (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hE : IntegrableOn (fun x => ‖fderiv ℝ H x‖ ^ 2) aaP)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioo (1 : ℝ) 2,
      bSC D H r ^ 2 ≤
        C ^ 2 * gui H *
          ((r - 1) * dAr H r) ∧
      (bmD D H r - bSC D H r) ^ 2 ≤
        C ^ 2 * gui H *
          ((2 - r) * dAr H r) := by
  obtain ⟨C, hC, hbound⟩ := ui6 D
  refine ⟨C, hC, ?_⟩
  intro r hr
  let U : ℝ → ℝ := fun t => H (afM (r, t))
  let B : ℝ → ℝ := fun t => aVH D H (r, t) (0, 1)
  have hUc : Qc U :=
    hHc.comp (bfx.continuous.comp (continuous_const.prodMk continuous_id))
  have hBs := (h7h D hHs ab7).1
  have hBc : Qh B (Icc (0 : ℝ) 1) :=
    (hBs.continuousOn.clm_apply continuousOn_const).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => hr)
  have hUL := juW hUc.continuousOn
  have hOL : MemLp (fun t => 1 - U t) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    juW (continuous_const.sub hUc).continuousOn
  have hBL := juW hBc
  have fEG : Qh (fderiv ℝ H) aaP :=
    (contMDiffOn_iff_contDiffOn.mp hHs).continuousOn_fderiv_of_isOpen
      a5t (by simp)
  have hdc : Qh (fun t : ℝ => ‖fderiv ℝ H (afM (r, t))‖)
      (Icc (0 : ℝ) 1) :=
    ((fEG.comp bfx.continuous.continuousOn
      (fun _ hz => bWw hz)).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => hr)).norm
  have owg : (∫ t in Ioo (0 : ℝ) 1, B t ^ 2) ≤
      C ^ 2 * dAr H r := by
    have hDi := (juW hdc).integrable_sq
    have h := integral_mono_ae hBL.integrable_sq (hDi.const_mul (C ^ 2))
      (ae_of_all _ (fun t => ?_))
    · simpa only [integral_const_mul, dAr] using h
    · have hb := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mpr
        (hbound H (r, t) hr)
      simpa only [sq_abs, mul_pow] using hb
  have htrace := ui3 hHc hHs hE hinner o9 hr
  have aqO : bSC D H r = ∫ t in Ioo (0 : ℝ) 1, U t * B t := by
    rw [bSC, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  have p8 : bmD D H r = ∫ t in Ioo (0 : ℝ) 1, B t := by
    rw [ov3, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  have yJ : bmD D H r - bSC D H r =
      ∫ t in Ioo (0 : ℝ) 1, (1 - U t) * B t := by
    rw [p8, aqO]
    have hBi : IntegrableOn B (Ioo (0 : ℝ) 1) :=
      (hBc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    erw [← integral_sub hBi (hUL.integrable_mul hBL)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    simp only [Pi.mul_apply]
    ring
  have hBn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, B t ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have hRn : 0 ≤ gui H := integral_nonneg (fun _ => sq_nonneg _)
  constructor
  · rw [aqO]
    calc
      _ ≤ (∫ t in Ioo (0 : ℝ) 1, U t ^ 2) * (∫ t in Ioo (0 : ℝ) 1, B t ^ 2) :=
        dPO hUL hBL
      _ ≤ ((r - 1) * gui H) *
          (C ^ 2 * dAr H r) :=
        mul_le_mul htrace.1 owg hBn (mul_nonneg (sub_pos.mpr hr.1).le hRn)
      _ = _ := by ring
  · rw [yJ]
    calc
      _ ≤ (∫ t in Ioo (0 : ℝ) 1, (1 - U t) ^ 2) * (∫ t in Ioo (0 : ℝ) 1, B t ^ 2) :=
        dPO hOL hBL
      _ ≤ ((2 - r) * gui H) *
          (C ^ 2 * dAr H r) :=
        mul_le_mul htrace.2 owg hBn (mul_nonneg (sub_pos.mpr hr.2).le hRn)
      _ = _ := by ring
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution NNReal
namespace PoincareMT.agK
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem owX {u : Plane → E} {L : ℝ≥0}
    (hu : Qz L u) (v : Plane) :
    LocallyIntegrable (fun x => fderiv ℝ u x v) volume := by
  apply (continuous_const (y := (L : ℝ) * ‖v‖)).locallyIntegrable.mono
    (measurable_fderiv_apply_const ℝ u v).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (mul_nonneg L.coe_nonneg (norm_nonneg v))]
  exact ((fderiv ℝ u x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hu) (norm_nonneg v))
theorem uko {u : Plane → E} {L : ℝ≥0}
    (hu : Qz L u) (i : Fin 2) (b : Fin m) (O : Set Plane) :
    aaK i
      (fun x => (fderiv ℝ u x (EuclideanSpace.single i 1)) b) (fun x => u x b) O := by
  let B : E →L[ℝ] ℝ := EuclideanSpace.proj b
  have hup : Qz (‖B‖₊ * L) (fun x => u x b) := B.lipschitz.comp hu
  apply bWv EventuallyEq.rfl _
    (gup hup i)
  filter_upwards [ae_restrict_of_ae (hu.ae_differentiableAt (μ := volume))] with x hx
  have hd := B.hasFDerivAt.comp x hx.hasFDerivAt
  change lineDeriv ℝ (B ∘ u) x (EuclideanSpace.single i 1) =
    B (fderiv ℝ u x (EuclideanSpace.single i 1))
  rw [hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv]
  rfl
theorem ukp {u : Plane → E} {L : ℝ≥0}
    (hu : Qz L u) {r : ℝ} (hr : 0 < r) (x : Plane) (i : Fin 2) :
    fderiv ℝ (azq hr ⋆[lsmul ℝ ℝ, volume] u) x (EuclideanSpace.single i 1) =
      (azq hr ⋆[lsmul ℝ ℝ, volume]
        (fun y => fderiv ℝ u y (EuclideanSpace.single i 1))) x := by
  simpa only [Set.indicator_univ] using q6.gmy
    MeasurableSet.univ (fun b => uko hu i b univ)
    (by simpa only [Set.indicator_univ] using hu.continuous.locallyIntegrable)
    (by simpa only [Set.indicator_univ] using
      owX hu (EuclideanSpace.single i 1))
    (crc hr) (bOg hr) x (subset_univ _)
theorem uiH
    {u : Plane → E} {L : ℝ≥0} (hu : Qz L u)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hz : Tendsto r atTop (𝓝 0)) :
    ∀ᵐ x ∂volume, ∀ i : Fin 2,
      Tendsto (fun j => fderiv ℝ (azq (hr j) ⋆[lsmul ℝ ℝ, volume] u) x
        (EuclideanSpace.single i 1)) atTop
        (𝓝 (fderiv ℝ u x (EuclideanSpace.single i 1))) := by
  apply ae_all_iff.mpr
  intro i
  have ha := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := fun j => bxz (hr j)) hz
    (Eventually.of_forall fun j => (show r j ≤ 2 * (r j / 2) by linarith))
    (owX hu (EuclideanSpace.single i 1))
  filter_upwards [ha] with x hx
  simp_rw [ukp hu]
  exact hx
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
structure amP (e : M → E) (c0 c1 : ℝ → M) where
  map : aW → M
  a5r : MemLp (e ∘ map) 2 mu
  column : Fin 2 → Lp E 2 mu
  tangent : ∀ i, ∀ᵐ p ∂mu, column i p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (map p))
  bIp : ∀ i b, Poincare.Analysis.Sobolev.Weak.aaK i
    (fun p => column i p b) (fun p => e (map p) b) S
  boundary : ∀ (phi : aW → ℝ), Qj ℝ 1 phi →
    (∫ p in S, phi p • column 1 p) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) • e (map p)) =
        ∫ x in Icc (0 : ℝ) c9,
          phi (g8 x 1) • e (c1 x) - phi (g8 x 0) • e (c0 x)
  aAh : ∀ (phi : aW → ℝ), Qj ℝ 1 phi →
    (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
    (∫ p in S, phi p • column 0 p) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (0 : Fin 2) 1) • e (map p)) = 0
namespace amP
variable {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
def value (A : amP (n := n) e c0 c1) : Lp E 2 mu :=
  A.a5r.toLp (e ∘ A.map)
def energy (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (A : amP (n := n) e c0 c1) : ℝ :=
  ∫ p in S, (B (A.map p) (A.column 0 p) (A.column 0 p) +
    B (A.map p) (A.column 1 p) (A.column 1 p)) / 2
theorem energy_nonneg (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ q v, 0 ≤ B q v v) (A : amP (n := n) e c0 c1) : 0 ≤ A.energy B :=
  integral_nonneg fun p => div_nonneg (add_nonneg (hB _ _) (hB _ _)) (by norm_num)
theorem h7G (hei : IsEmbedding e)
    (A : amP (n := n) e c0 c1) :
    AEStronglyMeasurable A.map mu := by
  let : TopologicalSpace.PseudoMetrizableSpace M := hei.isInducing.pseudoMetrizableSpace
  exact hei.aestronglyMeasurable_comp_iff.mp A.a5r.aestronglyMeasurable
theorem czS (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K)
    (A : amP (n := n) e c0 c1) (i : Fin 2) :
    IntegrableOn (fun p => B (A.map p) (A.column i p) (A.column i p)) S volume := by
  have hcoef := hB.comp_aestronglyMeasurable (A.h7G hei)
  have hc : Qc (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => q.1 q.2 q.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have hm := hc.comp_aestronglyMeasurable (hcoef.prodMk (Lp.aestronglyMeasurable (A.column i)))
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (A.column i))).mp (Lp.memLp (A.column i))
  apply (hi.const_mul K).mono' hm
  filter_upwards with p
  have hop := (B (A.map p)).le_opNorm₂ (A.column i p) (A.column i p)
  have hmul := mul_le_mul_of_nonneg_right (hb (A.map p)) (sq_nonneg ‖A.column i p‖)
  nlinarith
theorem boa (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K)
    (A : amP (n := n) e c0 c1) :
    IntegrableOn (fun p => (B (A.map p) (A.column 0 p) (A.column 0 p) +
      B (A.map p) (A.column 1 p) (A.column 1 p)) / 2) S volume :=
  ((A.czS B hB hei hb 0).add
    (A.czS B hB hei hb 1)).div_const 2
theorem unb
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K)
    (hpos : ∀ q v, 0 ≤ B q v v) {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v) (A : amP (n := n) e c0 c1) (i : Fin 2) :
    ‖A.column i‖ ^ 2 ≤ 2 * C * A.energy B := by
  rw [caw.eqZ]
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (A.column i))).mp (Lp.memLp (A.column i))
  calc
    _ ≤ ∫ p in S, 2 * C * ((B (A.map p) (A.column 0 p) (A.column 0 p) +
        B (A.map p) (A.column 1 p) (A.column 1 p)) / 2) := by
      apply integral_mono_ae hi ((A.boa B hB hei hb).const_mul _)
      filter_upwards [A.tangent i] with p hp
      have hc := atg (A.map p) (A.column i p) hp
      have h0 := mul_nonneg hC (hpos (A.map p) (A.column 0 p))
      have h1 := mul_nonneg hC (hpos (A.map p) (A.column 1 p))
      fin_cases i
      · change ‖A.column 0 p‖ ^ 2 ≤ _
        change ‖A.column 0 p‖ ^ 2 ≤ C * B (A.map p) (A.column 0 p) (A.column 0 p) at hc
        linarith
      · change ‖A.column 1 p‖ ^ 2 ≤ _
        change ‖A.column 1 p‖ ^ 2 ≤ C * B (A.map p) (A.column 1 p) (A.column 1 p) at hc
        linarith
    _ = _ := integral_const_mul _ _
end amP
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
open Proofs.lT Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
theorem jvl
    {E : Type*} [Ql E] [Qs ℝ E] (F : ℝ → E) :
    (∫ t in Icc (-Real.pi) Real.pi, F t) =
      ∫ x in Icc (0 : ℝ) c9, F (x - Real.pi) := by
  have hT : (0 : ℝ) ≤ c9 := by unfold c9; positivity
  have heq : c9 - Real.pi = Real.pi := by unfold c9; ring
  have h := intervalIntegral.integral_comp_sub_right (a := (0 : ℝ)) (b := c9)
    F Real.pi
  simpa only [zero_sub, heq, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    ← integral_Icc_eq_integral_Ioc] using h.symm
theorem h7E
    {m : ℕ} {O : Set aW} (hO : IsOpen O)
    (a : aW) {rho : ℝ} (jD : 0 < rho) (hKO : Metric.closedBall a rho ⊆ O)
    (u : aW → EuclideanSpace ℝ (Fin m))
    (V : Fin 2 → aW → EuclideanSpace ℝ (Fin m))
    (hu : MemLp u 2 (volume.restrict O)) (hV : ∀ i, MemLp (V i) 2 (volume.restrict O))
    (hw : ∀ i b, aaK i (fun p => V i p b) (fun p => u p b) O) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      let r := rho * Real.exp (-s)
      ∀ (phi : aW → ℝ), ContDiff ℝ 1 phi → ∀ i : Fin 2,
        (∫ p in Metric.closedBall a r, phi p • V i p) +
          (∫ p in Metric.closedBall a r,
            fderiv ℝ phi p (EuclideanSpace.single i 1) • u p) =
          r • ∫ x in Icc (0 : ℝ) c9,
            lO (x - Real.pi) i •
              (phi (a + r • lO (x - Real.pi)) •
                u (a + r • lO (x - Real.pi))) := by
  let P := aWn a rho
  let Z := cfN a rho V
  have huK := hu.mono_measure (Measure.restrict_mono hKO le_rfl)
  have hVK (i : Fin 2) := (hV i).mono_measure (Measure.restrict_mono hKO le_rfl)
  obtain ⟨f, hf, hval, hcol⟩ := ou4
    hO (isCompact_closedBall a rho) hKO u V hu hV hw
  obtain ⟨huP, hZ, k7C, k7D⟩ :=
    ou1 a jD u V huK hVK f hf hval hcol
  have p8 (j : ℕ) (x s : ℝ) :
      (f j ∘ P) (g8 (x + c9) s) = (f j ∘ P) (g8 x s) :=
    congrArg (f j) (k7E a rho x s)
  have c9q := k8L
    (fun j => f j ∘ P)
    (fun j => ((hf j).comp (fel a rho)).of_le (by simp))
    p8 (u ∘ P) Z huP hZ k7C k7D
  have hfi (j : ℕ) : MemLp (f j) 2 (volume.restrict (Metric.closedBall a rho)) := by
    apply (memLp_two_iff_integrable_sq_norm (hf j).continuous.aestronglyMeasurable).mpr
    exact ((hf j).continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall a rho)
  have hDi (j : ℕ) (i : Fin 2) : MemLp
      (fun p => fderiv ℝ (f j) p (EuclideanSpace.single i 1)) 2
      (volume.restrict (Metric.closedBall a rho)) := by
    have hc := ((hf j).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := EuclideanSpace.single i 1))
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    exact (hc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall a rho)
  filter_upwards [c9q, ae_restrict_mem measurableSet_Icc] with s hs hsI
  obtain ⟨_, k, W, hk, _, _, hWu, huni, _, _⟩ := hs
  let r := rho * Real.exp (-s)
  have hr : 0 < r := mul_pos jD (Real.exp_pos _)
  have a2A : r ≤ rho := mul_le_of_le_one_right jD.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsI.1))
  have hKK : Metric.closedBall a r ⊆ Metric.closedBall a rho :=
    Metric.closedBall_subset_closedBall a2A
  have huv := huK.mono_measure (Measure.restrict_mono hKK le_rfl)
  have hVv (i : Fin 2) := (hVK i).mono_measure (Measure.restrict_mono hKK le_rfl)
  have um3 := oxH hKK f u
    (fun j => (memLp_two_iff_integrable_sq_norm ((hfi j).sub huK).aestronglyMeasurable).mp
      ((hfi j).sub huK)) hval
  have k8M (i : Fin 2) := oxH hKK
    (fun j p => fderiv ℝ (f j) p (EuclideanSpace.single i 1)) (V i)
    (fun j => (memLp_two_iff_integrable_sq_norm
      ((hDi j i).sub (hVK i)).aestronglyMeasurable).mp ((hDi j i).sub (hVK i))) (hcol i)
  have ad5 (t : ℝ) : P (g8 (t + Real.pi) s) = a + r • lO t := by
    change a + r • lO (t + Real.pi - Real.pi) = _
    rw [add_sub_cancel_right]
  have htrace : TendstoUniformlyOn (fun j t => f (k j) (a + r • lO t))
      (fun t => W (t + Real.pi)) atTop (Icc (-Real.pi) Real.pi) := by
    have hh := (huni.comp (fun t => t + Real.pi)).mono (show
        Icc (-Real.pi) Real.pi ⊆ (fun t => t + Real.pi) ⁻¹' Icc (0 : ℝ) c9 from by
      intro t ht
      change 0 ≤ t + Real.pi ∧ t + Real.pi ≤ c9
      unfold c9
      constructor <;> linarith [ht.1, ht.2])
    simpa +instances only [Function.comp_def, ad5] using! hh
  dsimp only
  intro phi jw i
  have alh := um4 a hr
    (fun j => f (k j)) (fun j => (hf (k j)).of_le (by simp)) u V
    (fun t => W (t + Real.pi)) huv hVv
    (um3.comp hk.tendsto_atTop) (fun i => (k8M i).comp hk.tendsto_atTop) htrace phi jw i
  rw [jvl] at alh
  simp only [sub_add_cancel] at alh
  refine alh.trans (congrArg (fun z => r • z) (integral_congr_ae ?_))
  filter_upwards [hWu] with x hx
  change W x = u (a + r • lO (x - Real.pi)) at hx
  rw [hx]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
theorem otU
    (hcompact : Qq (univ : Set M))
    {c0 c1 : ℝ → ℝ → M}
    (hc0 : akG F c0 (Icc a b))
    (hc1 : akG F c1 (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (A : agw (F.metric s) (fun x => c0 x s) (fun x => c1 x s)) :
    Nonempty (agw (F.metric t) (fun x => c0 x t) (fun x => c1 x t)) := by
  obtain ⟨B, _⟩ := ude F hcompact hs ht A
  obtain ⟨S0, _⟩ := k6Q hc0 (F.metric t) ht hs
  obtain ⟨S1, _⟩ := k6Q hc1 (F.metric t) hs ht
  obtain ⟨C, _⟩ := k6R S0 B
  obtain ⟨D, _⟩ := k6R C S1
  exact ⟨D⟩
theorem k6N
    (hcompact : Qq (univ : Set M))
    {circumference : ℝ} (a0x : 0 < circumference)
    (P : oY.ac5 F circumference)
    {c0 c1 : ℝ → ℝ → P.charts.Point}
    (hc0 : akG P.flow c0 (Icc a b))
    (hc1 : akG P.flow c1 (Icc a b))
    (A : agw (P.flow.metric a) (fun x => c0 x a) (fun x => c1 x a)) :
    ∀ t ∈ Icc a b, Nonempty (agw (P.flow.metric t)
      (fun x => c0 x t) (fun x => c1 x t)) := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : Fact (0 < circumference) := ⟨a0x⟩
  have cPS : Qq (univ : Set P.charts.Point) := isCompact_univ
  intro t ht
  exact otU cPS hc0 hc1
    ⟨le_rfl, ht.1.trans ht.2⟩ ht A
theorem otR
    (hcompact : Qq (univ : Set M))
    {circumference : ℝ} (a0x : 0 < circumference)
    (P : oY.ac5 F circumference)
    {c0 c1 : ℝ → ℝ → P.charts.Point}
    (hc0 : akG P.flow c0 (Icc a b))
    (hc1 : akG P.flow c1 (Icc a b))
    (A : agw (P.flow.metric a) (fun x => c0 x a) (fun x => c1 x a)) :
    ∀ t ∈ Icc a b, 0 ≤ bLC P c0 c1 t :=
  (udf
    (k6N hcompact a0x P hc0 hc1 A)).2.2
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
universe u
namespace PoincareMT
def jus (a b : ℝ) : Set aW :=
  {p | 0 < p 0 ∧ p 0 < c9 ∧ a < p 1 ∧ p 1 < b}
theorem udg (a b : ℝ) : IsOpen (jus a b) := by
  have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))
theorem udh {a b s t u : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hne : s ≠ t)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    s + (t - s) * u ∈ Ioo a b := by
  rcases lt_or_gt_of_ne hne with hst | hts
  · have nW := mul_pos (sub_pos.mpr hst) hu.1
    have tW := mul_pos (sub_pos.mpr hst) (sub_pos.mpr hu.2)
    constructor <;> nlinarith [hs.1, ht.2]
  · have nW := mul_pos (sub_pos.mpr hts) (sub_pos.mpr hu.2)
    have tW := mul_pos (sub_pos.mpr hts) hu.1
    constructor <;> nlinarith [ht.1, hs.2]
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {c : ℝ → ℝ → M}
theorem udi
    (hc : akG F c (Icc a b)) (g : RiemannianMetric n M)
    {S H : ℝ} (hS : 0 ≤ S) (hH : 0 ≤ H)
    (aev : ∀ x ∈ Icc 0 c9, ∀ u ∈ Icc a b,
      g.cV (c x u) (jV (fun y => c y u) x) ≤ S)
    (acn : ∀ x ∈ Icc 0 c9, ∀ u ∈ Icc a b,
      g.cV (c x u) (adK F c u x) ≤ H) :
    ∀ p ∈ jus a b, ∀ q ∈ jus a b,
      g.edist (c (p 0) (p 1)) (c (q 0) (q 1)) ≤
        ENNReal.ofReal (S + H) * ENNReal.ofReal ‖p - q‖ := by
  let : RiemannianBundle (Qm (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro p hp q hq
  have hpx : p 0 ∈ Icc 0 c9 := ⟨hp.1.le, hp.2.1.le⟩
  have hqx : q 0 ∈ Icc 0 c9 := ⟨hq.1.le, hq.2.1.le⟩
  have hpt : p 1 ∈ Icc a b := ⟨hp.2.2.1.le, hp.2.2.2.le⟩
  have hqt : q 1 ∈ Icc a b := ⟨hq.2.2.1.le, hq.2.2.2.le⟩
  have jU (i : Fin 2) : |p i - q i| ≤ ‖p - q‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) i
  calc
    _ ≤ g.edist (c (p 0) (p 1)) (c (q 0) (p 1)) +
        g.edist (c (q 0) (p 1)) (c (q 0) (q 1)) := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal S * ENNReal.ofReal |p 0 - q 0| +
        ENNReal.ofReal H * ENNReal.ofReal |p 1 - q 1| :=
      add_le_add (k6S hc g hpt hS
        (fun x hx => aev x hx _ hpt) hpx hqx)
        (otV hc g hH (acn _ hqx) hpt hqt)
    _ ≤ ENNReal.ofReal S * ENNReal.ofReal ‖p - q‖ +
        ENNReal.ofReal H * ENNReal.ofReal ‖p - q‖ := by
      gcongr <;> exact jU _
    _ = _ := by rw [ENNReal.ofReal_add hS hH, add_mul]
theorem udj
    (hc : akG F c (Icc a b)) (g : RiemannianMetric n M)
    {S H : ℝ} (hS : 0 ≤ S) (hH : 0 ≤ H)
    (aev : ∀ x ∈ Icc 0 c9, ∀ u ∈ Icc a b,
      g.cV (c x u) (jV (fun y => c y u) x) ≤ S)
    (acn : ∀ x ∈ Icc 0 c9, ∀ u ∈ Icc a b,
      g.cV (c x u) (adK F c u x) ≤ H)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {p : aW} (hp : p ∈ ay3) :
    abV g (cHB c s t) p ≤ (2 * (S + H)) ^ 2 * |t - s| := by
  have hp0 : p 0 ∈ Ioo 0 c9 := hp 0 (mem_univ _)
  have hp1 : p 1 ∈ Ioo (0 : ℝ) 1 := hp 1 (mem_univ _)
  by_cases hst : s = t
  · subst t
    have hzero : abV g (cHB c s s) p = 0 := by
      apply nRP g
        (ell := fun q : aW => q 0) (K := ⟨S, hS⟩)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).differentiableAt
      have bV1 := (isOpen_Ioo.preimage
        (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).mem_nhds hp0
      filter_upwards [bV1] with q hq
      simp only [cHB, dAf, sub_self, zero_mul, add_zero,
        ENNReal.coe_nnreal_eq]
      exact k6S hc g hs hS
        (fun x hx => aev x hx s hs) ⟨hq.1.le, hq.2.le⟩ ⟨hp0.1.le, hp0.2.le⟩
    simp [hzero]
  · have hne : t - s ≠ 0 := sub_ne_zero.mpr (fun he => hst he.symm)
    let f : aW → M := fun q => c (q 0) (q 1)
    have acP : cHB c s t =ᶠ[𝓝 p] f ∘ bFr (t - s) s := by
      have bV1 := (isOpen_Ioo.preimage
        (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).mem_nhds hp1
      filter_upwards [bV1] with q hq
      dsimp only [cHB, Function.comp_def, f, bFr, g8]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [k6T ⟨hq.1.le, hq.2.le⟩]
      congr 1
      ring
    have hmem : bFr (t - s) s p ∈ jus a b := by
      have htime := udh hs ht hst hp1
      change 0 < p 0 ∧ p 0 < c9 ∧
        a < (t - s) * p 1 + s ∧ (t - s) * p 1 + s < b
      exact ⟨hp0.1, hp0.2, by linarith [htime.1], by linarith [htime.2]⟩
    rw [cOx g acP,
      otW g f hne s]
    calc
      _ ≤ |t - s| * (2 * (S + H)) ^ 2 := mul_le_mul_of_nonneg_left
        (nRi g (udg a b)
          (add_nonneg hS hH) (udi hc g hS hH aev acn)
          hmem) (abs_nonneg _)
      _ = _ := mul_comm _ _
theorem otX
    (hc : akG F c (Icc a b)) (g : RiemannianMetric n M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ∃ A : agw g (fun x => c x s) (fun x => c x t),
        A.map = cHB c s t ∧ A.area ≤ C * |t - s| := by
  obtain ⟨S, H, hS, hH, aev, acn⟩ := otY hc g
  refine ⟨(2 * (S + H)) ^ 2 * volume.real pJ,
    mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg, ?_⟩
  intro s hs t ht
  obtain ⟨A, hmap⟩ := k6Q hc g hs ht
  refine ⟨A, hmap, ?_⟩
  have hbound : ∀ᵐ p ∂volume.restrict pJ,
      abV g A.map p ≤ (2 * (S + H)) ^ 2 * |t - s| := by
    apply (ae_restrict_iff' cZR).mpr
    filter_upwards [cfM] with p hp hpd
    rw [hmap]
    exact udj hc g hS hH aev acn hs ht (hp.mp hpd)
  have h := k6U
    dmp A.a2y hbound
  change (∫ p in pJ, abV g A.map p) ≤ _
  convert h using 1
  ring
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem jxr
    {gamma : ℝ → d6} (hg : Qj ℝ ∞ gamma) {A B a b : ℝ}
    (hinj : InjOn gamma (Icc A B)) (hab : a ≤ b) (ha : A < a) (hb : b < B)
    (l7 : ∀ t ∈ Ioo A B, deriv gamma t ≠ 0)
    {K : Set d6} (hK : Qq K)
    (kO : ∀ t ∈ Icc a b, gamma t ∉ K) :
    ∃ delta > 0, ∃ H : OpenPartialHomeomorph (ℝ × ℝ) d6,
      Icc a b ×ˢ Ioo (-delta) delta ⊆ H.source ∧
      (∀ q, H q = bkz gamma q) ∧
      Qf ℝ ∞ H H.source ∧ Qf ℝ ∞ H.symm H.target ∧
      ∀ q ∈ H.source, H q ∈ gamma '' Icc A B ∪ K ↔ q.2 = 0 := by
  let l := (A + a) / 2
  let u := (b + B) / 2
  have hAl : A < l := by dsimp only [l]; linarith
  have hla : l < a := by dsimp only [l]; linarith
  have hbu : b < u := by dsimp only [u]; linarith
  have huB : u < B := by dsimp only [u]; linarith
  have hlu : l < u := hla.trans_le hab |>.trans hbu
  have hsub : Icc l u ⊆ Icc A B := Icc_subset_Icc hAl.le huB.le
  obtain ⟨epsilon, hepsilon, F, _, aa9, oA, hF, hFi, _⟩ :=
    oFD hg (hinj.mono hsub)
      (fun t ht => l7 t ⟨hAl.trans_le ht.1, ht.2.trans_lt huB⟩)
  let tail := gamma '' (Icc A l ∪ Icc u B) ∪ K
  have htail : IsClosed tail :=
    (((isCompact_Icc.union isCompact_Icc).image hg.continuous).union hK).isClosed
  have dmP (t : ℝ) (ht : t ∈ Icc a b) : gamma t ∉ tail := by
    rintro (⟨s, hs, heq⟩ | htK)
    · have htI : t ∈ Icc A B := ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
      have hsI : s ∈ Icc A B := by
        rcases hs with hs | hs
        · exact ⟨hs.1, hs.2.trans (hlu.le.trans huB.le)⟩
        · exact ⟨(hAl.le.trans hlu.le).trans hs.1, hs.2⟩
      have hst := hinj hsI htI heq
      subst s
      rcases hs with hs | hs
      · linarith [ht.1, hs.2]
      · linarith [ht.2, hs.1]
    · exact kO t ht htK
  let W := (Ioo l u ×ˢ (univ : Set ℝ)) ∩ (F.source ∩ F ⁻¹' tailᶜ)
  have hW : IsOpen W := (isOpen_Ioo.prod isOpen_univ).inter
    (F.isOpen_inter_preimage htail.isOpen_compl)
  let H := F.restrOpen W hW
  have eNV (q : ℝ × ℝ) : H q = bkz gamma q := oA q
  have mJ : Icc a b ×ˢ ({0} : Set ℝ) ⊆ H.source := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have hz0 : z = 0 := hz
    subst z
    have eNW : t ∈ Icc l u := ⟨hla.le.trans ht.1, ht.2.trans hbu.le⟩
    have hts : (t, (0 : ℝ)) ∈ F.source := aa9 ⟨eNW, ⟨by linarith, hepsilon⟩⟩
    refine ⟨hts, ⟨⟨hla.trans_le ht.1, ht.2.trans_lt hbu⟩, mem_univ _⟩, hts, ?_⟩
    change F (t, 0) ∉ tail
    simpa only [oA, dQd] using dmP t ht
  obtain ⟨X, Y, _, hY, hIX, h0Y, hXY⟩ := generalized_tube_lemma
    isCompact_Icc isCompact_singleton H.open_source mJ
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp
    (hY.mem_nhds (h0Y (mem_singleton (0 : ℝ))))
  refine ⟨delta, hdelta, H, ?_, eNV, hF.mono inter_subset_left,
    hFi.mono inter_subset_left, ?_⟩
  · rintro ⟨t, z⟩ ⟨ht, hz⟩
    exact hXY ⟨hIX ht, hball (by
      simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using abs_lt.mpr hz)⟩
  · intro q hq
    have gvQ : H q ∉ tail := hq.2.2.2
    constructor
    · rintro (⟨t, ht, heq⟩ | hqK)
      · have eNW : t ∈ Ioo l u := by
          have hnot : gamma t ∉ tail := heq ▸ gvQ
          constructor
          · by_contra hn
            exact hnot (Or.inl ⟨t, Or.inl ⟨ht.1, le_of_not_gt hn⟩, rfl⟩)
          · by_contra hn
            exact hnot (Or.inl ⟨t, Or.inr ⟨le_of_not_gt hn, ht.2⟩, rfl⟩)
        have hts : (t, (0 : ℝ)) ∈ F.source :=
          aa9 ⟨⟨eNW.1.le, eNW.2.le⟩, ⟨by linarith, hepsilon⟩⟩
        have heq' : q = (t, 0) := F.injOn hq.1 hts (by
          calc
            F q = H q := rfl
            _ = gamma t := heq.symm
            _ = F (t, 0) := by rw [oA (t, 0), dQd])
        exact congrArg Prod.snd heq'
      · exact False.elim (gvQ (Or.inr hqK))
    · intro hz
      refine Or.inl ⟨q.1, ⟨hAl.le.trans hq.2.1.1.1.le,
        hq.2.1.1.2.le.trans huB.le⟩, ?_⟩
      rw [eNV]
      simp only [bkz, hz, zero_smul, add_zero]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ENNReal Manifold ContDiff
namespace PoincareMT
theorem oEM
    (G : RiemannianMetric 2 d6)
    {alpha : ℝ → d6} (ha : Qj ℝ ∞ alpha) {a b : ℝ}
    (hinj : InjOn alpha (Icc a b))
    (l7 : ∀ p ∈ Ioo a b, deriv alpha p ≠ 0)
    (ow : G.og alpha (Ioo a b))
    {W U V : Set d6} (hW : Qq W)
    (aDB : ∀ p ∈ Ioo a b, alpha p ∉ W)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc a b ∪ W) (hfV : frontier V = frontier U)
    (hK : Qq (closure U)) {gamma : ℝ → d6} {L : ℝ}
    (hc : Qh gamma (Icc 0 L)) (hginj : InjOn gamma (Icc 0 L))
    (abP : MapsTo gamma (Icc 0 L) (closure U))
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ c ∈ Icc 0 L, ∀ d ∈ Icc 0 L, c ≤ d →
      ∀ tau : ℝ → d6, Qh tau (Icc 0 1) →
        tau 0 = gamma c → tau 1 = gamma d → MapsTo tau (Icc 0 1) (closure U) →
        ENNReal.ofReal (d - c) ≤ a7Q G tau 0 1)
    (hstart : gamma 0 ∉ alpha '' Icc a b) (j6 : gamma L = alpha b)
    (aij : ∀ u ∈ Ioo 0 L, gamma u ≠ alpha a) :
    ∀ u ∈ Ioo 0 L, gamma u ∉ alpha '' Icc a b := by
  apply uzP hc
    (isCompact_Icc.image ha.continuous).isClosed hstart
  intro u hu hmem
  obtain ⟨p, hp, hpoint⟩ := hmem
  have hpa : a < p := by
    rcases hp.1.eq_or_lt with heq | hlt
    · exact False.elim (aij u hu (by rw [heq]; exact hpoint.symm))
    · exact hlt
  have hpb : p < b := by
    rcases hp.2.eq_or_lt with heq | hlt
    · have nZ : gamma u = gamma L := by rw [j6, ← heq]; exact hpoint.symm
      have htime := hginj ⟨hu.1.le, hu.2.le⟩ ⟨hu.1.le.trans hu.2.le, le_rfl⟩ nZ
      exact False.elim (hu.2.ne htime)
    · exact hlt
  obtain ⟨_, _, _, iJ⟩ := uMR
    G ha hinj ⟨hpa, hpb⟩ (l7 p ⟨hpa, hpb⟩) ow hW (aDB p ⟨hpa, hpb⟩)
    hU hV hdisj hfU hfV hK hc abP hlip hmin hu hpoint.symm
  filter_upwards [iJ] with t ht
  exact image_mono Ioo_subset_Icc_self ht
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
open ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oHc
    (N : ajz) {u : ℝ × ℝ → d6}
    {S I : Set ℝ} (hS : IsOpen S) (hI : IsOpen I)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ u (S ×ˢ I))
    (ow : ∀ s ∈ S, N.metric.og (fun t => u (s, t)) I)
    {a t : ℝ} (ha : a ∈ S) (ht : t ∈ I) :
    let q : ℝ → d6 := fun r => u (a, r)
    let X : ℝ → d6 := fun r =>
      jV (n := 2) (fun s => u (s, r)) a
    afs N.metric q (afs N.metric q X 1) 1 t =
      -N.connection.curvature (q t) (X t)
        (jV (n := 2) q t) (jV (n := 2) q t) := by
  let S' : Set ℝ := (fun s : ℝ => s + a) ⁻¹' S
  let shift : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + a, p.2)
  have hS' : IsOpen S' := hS.preimage (continuous_id.add continuous_const)
  have hzero : (0 : ℝ) ∈ S' := by simpa only [S', mem_preimage, zero_add] using ha
  have hshift : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ shift :=
    contMDiff_iff_contDiff.mpr (by dsimp only [shift]; fun_prop)
  have gv7 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (u ∘ shift) (S' ×ˢ I) :=
    hu.comp hshift.contMDiffOn (fun p hp => ⟨hp.1, hp.2⟩)
  have cqJ : ∀ s ∈ S', N.metric.og (fun r => (u ∘ shift) (s, r)) I :=
    fun s hs => ow (s + a) hs
  have h := eJo N.metric N.connection
    hS' hI hzero gv7 cqJ ht
  change afs N.metric (fun r => u (0 + a, r))
    (afs N.metric (fun r => u (0 + a, r))
      (fun r => jV (n := 2) (fun s => u (s + a, r)) 0) 1) 1 t +
    N.connection.curvature (u (0 + a, t))
      (jV (n := 2) (fun s => u (s + a, t)) 0)
      (jV (n := 2) (fun r => u (0 + a, r)) t)
      (jV (n := 2) (fun r => u (0 + a, r)) t) = 0 at h
  have aaL : (fun r => jV (n := 2) (fun s => u (s + a, r)) 0) =
      (fun r => jV (n := 2) (fun s => u (s, r)) a) := by
    funext r
    exact (a4e (fun s => u (s + a, r)) 0).trans
      ((deriv_comp_add_const (fun s => u (s, r)) a 0).trans
        ((congrArg (deriv (fun s => u (s, r))) (zero_add a)).trans
          (a4e (fun s => u (s, r)) a).symm))
  erw [zero_add, aaL] at h
  erw [congrFun aaL t] at h
  exact eq_neg_of_add_eq_zero_left h
theorem lge
    {u : ℝ × ℝ → d6} {S I : Set ℝ}
    (hS : IsOpen S) (hI : IsOpen I) (hu : Qf ℝ ∞ u (S ×ˢ I))
    {a t : ℝ} (ha : a ∈ S) (ht : t ∈ I) :
    Qt ℝ ∞ (fun r => jV (n := 2) (fun s => u (s, r)) a) t := by
  let F : ℝ → d6 := fun r => fderiv ℝ u (a, r) (1, 0)
  have eGT := hu.contDiffAt ((hS.prod hI).mem_nhds
    (show (a, t) ∈ S ×ˢ I from ⟨ha, ht⟩))
  have hF : Qt ℝ ∞ F t :=
    (((eGT.fderiv_right (m := ∞) (by simp)).comp t (by fun_prop)).clm_apply contDiffAt_const)
  have heq : (fun r => jV (n := 2) (fun s => u (s, r)) a) =ᶠ[𝓝 t] F := by
    filter_upwards [hI.mem_nhds ht] with r hr
    have hd := ((hu.contDiffAt ((hS.prod hI).mem_nhds ⟨ha, hr⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt (l := u) (f := fun s => (s, r)) a
        ((hasDerivAt_id a).prodMk (hasDerivAt_const a r))
    rw [a4e]
    exact hd.deriv
  exact hF.congr_of_eventuallyEq heq
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
private theorem uHd
    (S T : OpenPartialHomeomorph (ℝ × ℝ) d6)
    {rho : ℝ} (jD : 0 < rho) (agh : S (1, 0) = T (0, 0))
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < rho → |w| < rho →
        (t, z) ∈ S.source ∧ (s, w) ∈ T.source ∧
          (S (t, z) = T (s, w) → t = 1 ∧ s = 0)) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < rho →
      S (t, z) ∈ (fun s => T (s, 0)) '' Icc (0 : ℝ) 1 → z = 0) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ w : ℝ, |w| < rho →
      T (s, w) ∈ (fun t => S (t, 0)) '' Icc (0 : ℝ) 1 → w = 0) := by
  have hz : |(0 : ℝ)| < rho := by simpa only [abs_zero] using jD
  have hbase := hsep 1 (by simp) 0 (by simp) 0 0 hz hz
  constructor
  · rintro t ht z hzr ⟨s, hs, hst⟩
    have h := hsep t ht s hs z 0 hzr hz
    obtain ⟨rfl, rfl⟩ := h.2.2 hst.symm
    exact congrArg Prod.snd (S.injOn h.1 hbase.1 (hst.symm.trans agh.symm))
  · rintro s hs w hwr ⟨t, ht, hts⟩
    have h := hsep t ht s hs 0 w hz hwr
    obtain ⟨rfl, rfl⟩ := h.2.2 hts
    exact congrArg Prod.snd (T.injOn h.2.1 hbase.2.1 (hts.symm.trans agh))
theorem uHe
    {alpha beta : ℝ → d6} (ha : Continuous alpha) (hb : Continuous beta)
    {A0 A B B1 a b : ℝ} (ha0 : A0 ≤ a) (haA : a < A) (hBb : B < b) (hb1 : b ≤ B1)
    (hai : InjOn alpha (Icc A0 A)) (hbi : InjOn beta (Icc B B1))
    (j6 : alpha A = beta B)
    (nZ : ∀ s ∈ Icc A0 A, ∀ t ∈ Icc B B1,
      alpha s = beta t → s = A ∧ t = B)
    {K U : Set d6} (hK : IsCompact K)
    (cHL : ∀ t ∈ Icc a A, alpha t ∉ K)
    (cAb : ∀ t ∈ Icc B b, beta t ∉ K)
    (cW : frontier U = alpha '' Icc A0 A ∪ beta '' Icc B B1 ∪ K)
    (L R : d6 ≃L[ℝ] (ℝ × ℝ)) (G H : OpenPartialHomeomorph ℝ ℝ)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f G.target) (hg : ContDiffOn ℝ ∞ g H.target)
    (hI : Icc a A ⊆ G.source) (hG : StrictMonoOn G G.source)
    (bIx : ∀ t ∈ G.source, L (alpha t) = (G t, f (G t)))
    (gvJ : G '' Icc a A = Icc (G a) (G A)) (h9Q : Icc (G a) (G A) ⊆ G.target)
    (hJ : Icc B b ⊆ H.source) (hH : StrictMonoOn H H.source)
    (bFB : ∀ t ∈ H.source, R (beta t) = (H t, g (H t)))
    (cQM : H '' Icc B b = Icc (H B) (H b)) (uHf : Icc (H B) (H b) ⊆ H.target)
    {ua wa ub wb uc wc ud wd : ℝ}
    (P : aF9 f (G a) (G A) ua wa ub wb)
    (Q : aF9 g (H B) (H b) uc wc ud wd)
    {rho : ℝ} (jD : 0 < rho) :
    let S := P.aIh L.symm G.open_target hf
    let T := Q.aIh R.symm H.open_target hg
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < rho → |w| < rho →
        (t, z) ∈ S.source ∧ (s, w) ∈ T.source ∧
          (S (t, z) = T (s, w) → t = 1 ∧ s = 0)) →
    ∃ delta > 0, delta ≤ rho ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < delta →
        (t, z) ∈ S.source ∧ (S (t, z) ∈ frontier U ↔ z = 0)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < delta →
        (t, z) ∈ T.source ∧ (T (t, z) ∈ frontier U ↔ z = 0) := by
  intro S T hsep
  have c0g := feS L G hf hI
    (hG (hI (left_mem_Icc.mpr haA.le)) (hI (right_mem_Icc.mpr haA.le)) haA).le
    bIx gvJ P
  have c0h := feS R H hg hJ
    (hH (hJ (left_mem_Icc.mpr hBb.le)) (hJ (right_mem_Icc.mpr hBb.le)) hBb).le
    bFB cQM Q
  have agh : S (1, 0) = T (0, 0) := by
    dsimp only [S, T]
    rw [P.dAE, Q.dAE]
    simp only [one_mul, zero_mul, add_zero, add_sub_cancel]
    rw [← bIx A (hI (right_mem_Icc.mpr haA.le)),
      ← bFB B (hJ (left_mem_Icc.mpr hBb.le)),
      L.symm_apply_apply, R.symm_apply_apply, j6]
  obtain ⟨uHg, uHh⟩ := uHd S T jD agh hsep
  have oFj : Icc a A ⊆ Icc A0 A := Icc_subset_Icc ha0 le_rfl
  have oFk : Icc B b ⊆ Icc B B1 := Icc_subset_Icc le_rfl hb1
  have ldZ : alpha '' Icc A0 A = alpha '' Icc A0 a ∪ alpha '' Icc a A := by
    rw [← image_union, Icc_union_Icc_eq_Icc ha0 haA.le]
  have ld0 : beta '' Icc B B1 = beta '' Icc B b ∪ beta '' Icc b B1 := by
    rw [← image_union, Icc_union_Icc_eq_Icc hBb.le hb1]
  have uHi : frontier U = alpha '' Icc A0 A ∪
      (fun t => T (t, 0)) '' Icc (0 : ℝ) 1 ∪ (beta '' Icc b B1 ∪ K) := by
    rw [c0h, cW, ld0]
    ac_rfl
  have uHj : frontier U = beta '' Icc B B1 ∪
      (fun t => S (t, 0)) '' Icc (0 : ℝ) 1 ∪ (alpha '' Icc A0 a ∪ K) := by
    rw [c0g, cW, ldZ]
    ac_rfl
  have ld1 (s : ℝ) (hs : s ∈ Icc a A) : alpha s ∉ beta '' Icc b B1 ∪ K := by
    rintro (⟨t, ht, heq⟩ | feZ)
    · have he := (nZ s (oFj hs) t ⟨hBb.le.trans ht.1, ht.2⟩ heq.symm).2
      exact hBb.not_ge (he ▸ ht.1)
    · exact cHL s hs feZ
  have ld2 (t : ℝ) (ht : t ∈ Icc B b) : beta t ∉ alpha '' Icc A0 a ∪ K := by
    rintro (⟨s, hs, heq⟩ | feZ)
    · have he := (nZ s ⟨hs.1, hs.2.trans haA.le⟩ t (oFk ht) heq).1
      exact haA.not_ge (he ▸ hs.2)
    · exact cAb t ht feZ
  obtain ⟨b0r, b0s, uHk, uHl⟩ :=
    oDR ha hai haA oFj
      ((isCompact_Icc.image hb).union hK) ld1 uHi
      L G hf hI hG bIx gvJ h9Q P jD uHg
  obtain ⟨dmX, fLv, ae1r, uHm⟩ :=
    oDR hb hbi hBb oFk
      ((isCompact_Icc.image ha).union hK) ld2 uHj
      R H hg hJ hH bFB cQM uHf Q jD uHh
  refine ⟨min b0r dmX, lt_min b0s fLv,
    (min_le_left _ _).trans uHk, ?_, ?_⟩
  · exact fun t ht z hz => uHl t ht z (hz.trans_le (min_le_left _ _))
  · exact fun t ht z hz => uHm t ht z (hz.trans_le (min_le_right _ _))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem uG7
    (L R : (ℝ × ℝ) ≃L[ℝ] d6)
    {X Y : Set ℝ} (hX : IsOpen X) (hY : IsOpen Y)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f X) (hg : ContDiffOn ℝ ∞ g Y)
    {a b c d ua wa ub wb uc wc ud wd rho : ℝ}
    (P : aF9 f a b ua wa ub wb)
    (Q : aF9 g c d uc wc ud wd)
    {p w : d6}
    (ldS : L (b, f b) = p) (ldT : R (c, g c) = p)
    (ldU : L (ub, wb) = w) (ldV : R (uc, wc) = w)
    {U : Set d6} (hU : IsOpen U) (jD : 0 < rho) :
    let S := P.aIh L hX hf
    let T := Q.aIh R hY hg
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < rho →
      (t, z) ∈ S.source ∧ (S (t, z) ∈ frontier U ↔ z = 0)) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < rho →
      (t, z) ∈ T.source ∧ (T (t, z) ∈ frontier U ↔ z = 0)) →
    (∀ᶠ r in 𝓝[>] (0 : ℝ), L (a, f a) + r • L (ua, wa) ∈ U) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) (rho / 2),
      (t, z) ∈ S.source ∧ S (t, z) ∈ closure U ∧ (0 < z → S (t, z) ∈ U)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) (rho / 2),
      (t, z) ∈ T.source ∧ T (t, z) ∈ closure U ∧ (0 < z → T (t, z) ∈ U) := by
  intro S T ldY uG8 acX
  obtain ⟨z, hz, hp⟩ := uFf
    L hX hf P jD false acX
  have gvH := oED hU S jD ldY
    ⟨0, by simp, z, hz, hp⟩
  obtain ⟨bSK, heP, uG9⟩ :=
    P.right.eNE (lt_min (half_pos jD) P.radius_pos)
  obtain ⟨fLu, heQ, uHa⟩ :=
    Q.left.eNE (lt_min jD Q.radius_pos)
  let r := min bSK fLu / 2
  have hr : 0 < r := half_pos (lt_min heP heQ)
  have bhb : r < min bSK fLu := half_lt_self (lt_min heP heQ)
  have hP := uG9 r ⟨hr, bhb.trans_le (min_le_left _ _)⟩
  have hQ := uHa r ⟨hr, bhb.trans_le (min_le_right _ _)⟩
  have hzP : P.right.parameter r ∈ Icc (0 : ℝ) (rho / 2) :=
    ⟨hP.2.1.le, (hP.2.2.trans_le (min_le_left _ _)).le⟩
  have uHb : P.right.parameter r ∈ Ioo (-P.radius) P.radius :=
    ⟨by linarith [hP.2.1, P.radius_pos], hP.2.2.trans_le (min_le_right _ _)⟩
  have hzQ : Q.left.parameter r ∈ Ioo (0 : ℝ) rho :=
    ⟨hQ.2.1, hQ.2.2.trans_le (min_le_left _ _)⟩
  have uHc : Q.left.parameter r ∈ Ioo (-Q.radius) Q.radius :=
    ⟨by linarith [hQ.2.1, Q.radius_pos], hQ.2.2.trans_le (min_le_right _ _)⟩
  have hpU : p + r • w ∈ U := by
    have hp := (gvH 1 (by simp) (P.right.parameter r) hzP).2.2 hP.2.1
    change P.aIh L hX hf (1, P.right.parameter r) ∈ U at hp
    rwa [P.gvu L hX hf uHb, P.right.parameter.left_inv hP.1,
      ldS, ldU] at hp
  have h9P : T (0, Q.left.parameter r) ∈ U := by
    change Q.aIh R hY hg (0, Q.left.parameter r) ∈ U
    rw [Q.fLm R hY hg uHc, Q.left.parameter.left_inv hQ.1,
      ldT, ldV]
    exact hpU
  exact ⟨gvH, oED hU T jD uG8
    ⟨0, by simp, Q.left.parameter r, hzQ, h9P⟩⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
private theorem oH9
    {U : Set d6} (hU : IsOpen U)
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6)
    {a b delta sigma : ℝ} (hab : a ≤ b) (hdelta : 0 < delta)
    (oO : sigma = 1 ∨ sigma = -1)
    (hsource : Icc a b ×ˢ Ioo (-delta) delta ⊆ H.source)
    (cW : ∀ q ∈ H.source, H q ∈ frontier U ↔ q.2 = 0)
    (acP : ∀ᶠ q in 𝓝 (a, (0 : ℝ)), H q ∈ closure U ↔ 0 ≤ sigma * q.2) :
    ∀ t ∈ Icc a b, ∀ s ∈ Ioo (0 : ℝ) delta, H (t, sigma * s) ∈ U := by
  have aek : sigma * sigma = 1 := by rcases oO with rfl | rfl <;> norm_num
  have habs : |sigma| = 1 := by rcases oO with rfl | rfl <;> norm_num
  have hsne : sigma ≠ 0 := by intro he; simp [he] at aek
  let D := Icc a b ×ˢ Ioo (0 : ℝ) delta
  let F : ℝ × ℝ → d6 := fun q => H (q.1, sigma * q.2)
  have hDs (q : ℝ × ℝ) (hq : q ∈ D) : (q.1, sigma * q.2) ∈ H.source := by
    apply hsource
    refine ⟨hq.1, abs_lt.mp ?_⟩
    rw [abs_mul, habs, one_mul, abs_of_pos hq.2.1]
    exact hq.2.2
  have feW (q : ℝ × ℝ) (hq : q ∈ D) : F q ∉ frontier U := by
    intro hqf
    have he := (cW _ (hDs q hq)).mp hqf
    exact (mul_ne_zero hsne hq.2.1.ne') he
  have hclosed (q : ℝ × ℝ) (hq : q ∈ D) (hcl : F q ∈ closure U) : F q ∈ U := by
    by_contra hn
    exact feW q hq ⟨hcl, by simpa only [hU.interior_eq] using hn⟩
  obtain ⟨rho, jD, hball⟩ := Metric.mem_nhds_iff.mp acP
  let e := min (delta / 2) (rho / 2)
  have he : 0 < e := lt_min (half_pos hdelta) (half_pos jD)
  have hed : e < delta := (min_le_left _ _).trans_lt (half_lt_self hdelta)
  have her : e < rho := (min_le_right _ _).trans_lt (half_lt_self jD)
  have iJ : (a, sigma * e) ∈ ball (a, (0 : ℝ)) rho := by
    rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_mul, habs,
      one_mul, abs_of_pos he, max_eq_right he.le]
    exact her
  have heD : (a, e) ∈ D := ⟨left_mem_Icc.mpr hab, he, hed⟩
  have heU : F (a, e) ∈ U := hclosed _ heD ((hball iJ).mpr (by
    change 0 ≤ sigma * (sigma * e)
    rw [← mul_assoc, aek, one_mul]
    exact he.le))
  have hconn : IsPreconnected (F '' D) :=
    (isPreconnected_Icc.prod isPreconnected_Ioo).image F
      (H.continuousOn.comp
        (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn
        hDs)
  have hsub : F '' D ⊆ U := hconn.subset_of_closure_inter_subset hU
    ⟨F (a, e), ⟨(a, e), heD, rfl⟩, heU⟩ (by
      rintro p ⟨hp, q, hq, rfl⟩
      exact hclosed q hq hp)
  exact fun t ht s hs => hsub ⟨(t, s), ⟨ht, hs⟩, rfl⟩
theorem oFv
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (uOZ : frontier U = frontier V)
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6)
    {a b delta : ℝ} (hab : a ≤ b) (hdelta : 0 < delta)
    (hsource : Icc a b ×ˢ Ioo (-delta) delta ⊆ H.source)
    (cW : ∀ q ∈ H.source, H q ∈ frontier U ↔ q.2 = 0) :
    ∃ sigma : ℝ, (sigma = 1 ∨ sigma = -1) ∧
      ∀ t ∈ Icc a b, ∀ s ∈ Ioo (0 : ℝ) delta, H (t, sigma * s) ∈ U := by
  have ha : (a, (0 : ℝ)) ∈ H.source :=
    hsource ⟨left_mem_Icc.mpr hab, ⟨by linarith, hdelta⟩⟩
  have w8 : ∀ᶠ q in 𝓝 (a, (0 : ℝ)), H q ∈ frontier U ↔ q.2 = 0 := by
    filter_upwards [H.open_source.mem_nhds ha] with q hq using cW q hq
  rcases fK0 hU hV hdisj uOZ H ha
    ((cW _ ha).mpr rfl) w8 with h | h
  · exact ⟨1, Or.inl rfl, oH9 hU H hab hdelta (Or.inl rfl)
      hsource cW (by simpa only [one_mul] using h)⟩
  · exact ⟨-1, Or.inr rfl, oH9 hU H hab hdelta (Or.inr rfl)
      hsource cW (by simpa only [neg_one_mul, neg_nonneg] using h)⟩
theorem uGP
    {gamma : ℝ → d6} (hg : Qj ℝ ∞ gamma) {T a b : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hab : a ≤ b) (ha : 0 < a) (hb : b < T)
    (l7 : ∀ t ∈ Icc a b, deriv gamma t ≠ 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T) :
    ∃ (delta sigma : ℝ) (H : OpenPartialHomeomorph (ℝ × ℝ) d6),
      0 < delta ∧ (sigma = 1 ∨ sigma = -1) ∧
      (∀ q, H q = bkz gamma q) ∧
      Qf ℝ ∞ H H.source ∧ Qf ℝ ∞ H.symm H.target ∧
      ∀ t ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) delta,
        (t, sigma * s) ∈ H.source ∧ H (t, sigma * s) ∈ closure U ∧
          (0 < s → H (t, sigma * s) ∈ U) := by
  obtain ⟨rho, jD, H, hsource, oA, hH, hHi, w8⟩ :=
    jxm hg j6 hinj hab ha hb l7
  have cW : ∀ q ∈ H.source, H q ∈ frontier U ↔ q.2 = 0 := by
    simpa only [hfU] using w8
  obtain ⟨sigma, oO, as2⟩ := oFv
    hU hV hdisj (hfU.trans hfV.symm) H hab jD hsource cW
  have habs : |sigma| = 1 := by rcases oO with rfl | rfl <;> norm_num
  refine ⟨rho / 2, sigma, H, half_pos jD, oO, oA, hH, hHi, ?_⟩
  intro t ht s hs
  have hsr : s < rho := hs.2.trans_lt (half_lt_self jD)
  refine ⟨hsource ⟨ht, abs_lt.mp ?_⟩, ?_, fun hpos => as2 t ht s ⟨hpos, hsr⟩⟩
  · rw [abs_mul, habs, one_mul, abs_of_nonneg hs.1]
    exact hsr
  · rcases hs.1.eq_or_lt with hs0 | hpos
    · have hs0' : s = 0 := hs0.symm
      rw [hs0', mul_zero, oA, dQd]
      apply frontier_subset_closure
      rw [hfU]
      exact ⟨t, ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩, rfl⟩
    · exact subset_closure (as2 t ht s ⟨hpos, hsr⟩)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ENNReal Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uFd
    (G : RiemannianMetric 2 d6)
    {alpha : ℝ → d6} (ha : Qj ℝ ∞ alpha) {a b : ℝ}
    (hinj : InjOn alpha (Icc a b)) (l7 : ∀ p ∈ Ioo a b, deriv alpha p ≠ 0)
    {W U V : Set d6} (hW : Qq W)
    (aDB : ∀ p ∈ Ioo a b, alpha p ∉ W)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc a b ∪ W) (hfV : frontier V = frontier U)
    (hK : Qq (closure U)) {gamma : ℝ → d6} {L : ℝ}
    (hc : Qh gamma (Icc 0 L)) (hginj : InjOn gamma (Icc 0 L))
    (abP : MapsTo gamma (Icc 0 L) (closure U))
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ c ∈ Icc 0 L, ∀ d ∈ Icc 0 L, c ≤ d →
      ∀ tau : ℝ → d6, Qh tau (Icc 0 1) →
        tau 0 = gamma c → tau 1 = gamma d → MapsTo tau (Icc 0 1) (closure U) →
        ENNReal.ofReal (d - c) ≤ a7Q G tau 0 1)
    (kH : ∀ t ∈ Ioo 0 L, gamma t ∉ W)
    (aCa : ∀ t ∈ Ioo 0 L, gamma t ≠ alpha a ∧ gamma t ≠ alpha b)
    (j6 : gamma L ∉ alpha '' Icc a b)
    (kS : ∃ t ∈ Ioo 0 L, gamma t ∈ alpha '' Icc a b) :
    ∃ u p c : ℝ, ∃ eta : ℝ → d6,
      u ∈ Ioo 0 L ∧ p ∈ Ioo a b ∧ gamma u = alpha p ∧ c ≠ 0 ∧
      Qj ℝ ∞ eta ∧ EqOn eta gamma (Icc u L) ∧ InjOn eta (Icc u L) ∧
      MapsTo eta (Ioo u L) U ∧ G.og eta (Icc u L) ∧
      deriv eta u = c • deriv alpha p ∧
      (∀ t ∈ Icc u L, G.cV (eta t) (deriv eta t) = 1) ∧
      (∀ t ∈ Icc u L, deriv eta t ≠ 0) := by
  obtain ⟨u, p, v, c, hu, hp, hup, lU, ow, _, hv, _, hunit, hcne, hvc⟩ :=
    uFe G ha hinj l7 hW
      aDB hU hV hdisj hfU hfV hK hc abP hlip hmin kH aCa j6 kS
  have hsub : Icc u L ⊆ Icc 0 L := Icc_subset_Icc hu.1.le le_rfl
  obtain ⟨eta, jh, heq, bPc, hdu, _⟩ :=
    oEy G hK hu.2 (hc.mono hsub)
      ow (fun t ht => abP (hsub (Ioo_subset_Icc_self ht)))
  have hderiv : deriv eta u = v :=
    (hdu.derivWithin (uniqueDiffWithinAt_Ioi u)).symm.trans
      (hv.derivWithin (uniqueDiffWithinAt_Ioi u))
  have a0A : G.cV (eta u) (deriv eta u) = 1 := by
    rw [heq (left_mem_Icc.mpr hu.2.le), hderiv]
    exact hunit
  have oM (t : ℝ) (ht : t ∈ Icc u L) :
      G.cV (eta t) (deriv eta t) = 1 := by
    have hd (s : ℝ) (hs : s ∈ Icc u L) :
        HasDerivWithinAt (fun x => G.cV (eta x) (deriv eta x)) 0 (Icc u L) s := by
      have hh := bPc.b8X hs
      change HasDerivAt (fun x => G.cV (eta x) (jV (n := 2) eta x)) 0 s at hh
      simp_rw [a4e] at hh
      exact hh.hasDerivWithinAt
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (show ∀ s ∈ Icc u L, ‖(0 : ℝ)‖ ≤ 0 from fun _ _ => by simp)
      (convex_Icc u L) (left_mem_Icc.mpr hu.2.le) ht
    have ayt : G.cV (eta t) (deriv eta t) =
        G.cV (eta u) (deriv eta u) := by
      simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hh
    exact ayt.trans a0A
  refine ⟨u, p, c, eta, hu, hp, hup, hcne, jh, heq, ?_, ?_, bPc,
    hderiv.trans hvc, oM, ?_⟩
  · intro s hs t ht hst
    apply hginj (hsub hs) (hsub ht)
    rwa [← heq hs, ← heq ht]
  · intro t ht
    rw [heq (Ioo_subset_Icc_self ht)]
    exact (caC hU hV hdisj hfV.symm).1 ▸ lU ht
  · intro t ht hzero
    have hh := oM t ht
    simp only [hzero, RiemannianMetric.cV, map_zero, Real.sqrt_zero] at hh
    exact zero_ne_one hh
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
omit [Qg (𝓡 n) ∞ M] in
theorem k6v
    {gamma beta : ℝ → M} {H : ℝ × (M × M) → M} (x : aW)
    (kN : Qi 𝓘(ℝ, ℝ) (𝓡 n) gamma (x 0))
    (aam : Qi 𝓘(ℝ, ℝ) (𝓡 n) beta (x 0))
    (hH : Qi
      (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) H
        (x 1, gamma (x 0), beta (x 0))) :
    mfderiv (𝓡 2) (𝓡 n)
        (fun p : aW => H (p 1, gamma (p 0), beta (p 0))) x
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) H
        (x 1, gamma (x 0), beta (x 0))
        (0, jV gamma (x 0), jV beta (x 0)) := by
  have hp0 : Qi (𝓡 2) 𝓘(ℝ, ℝ)
      (fun p : aW => p 0) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff
      (n := ∞) |>.contMDiff.contMDiffAt |>.mdifferentiableAt (by simp)
  have hp1 : Qi (𝓡 2) 𝓘(ℝ, ℝ)
      (fun p : aW => p 1) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).contDiff
      (n := ∞) |>.contMDiff.contMDiffAt |>.mdifferentiableAt (by simp)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have hb0 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun p : aW => p 0) x b = 1 := by
    rw [mfderiv_eq_fderiv]
    have hd : fderiv ℝ (fun p : aW => p 0) x =
        (EuclideanSpace.proj 0 : aW →L[ℝ] ℝ) :=
      (show aW →L[ℝ] ℝ from EuclideanSpace.proj 0).fderiv
    rw [hd]
    change (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 = 1
    simp [EuclideanSpace.basisFun_apply]
  have hb1 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun p : aW => p 1) x b = 0 := by
    rw [mfderiv_eq_fderiv]
    have hd : fderiv ℝ (fun p : aW => p 1) x =
        (EuclideanSpace.proj 1 : aW →L[ℝ] ℝ) :=
      (show aW →L[ℝ] ℝ from EuclideanSpace.proj 1).fderiv
    rw [hd]
    change (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 = 0
    simp [EuclideanSpace.basisFun_apply]
  have lbJ : mfderiv (𝓡 2) (𝓡 n)
      (fun p : aW => gamma (p 0)) x b = jV gamma (x 0) := by
    have hc := mfderiv_comp_apply x kN hp0 b
    rw [hb0] at hc
    simpa only [Function.comp_def, jV] using hc
  have uA1 : mfderiv (𝓡 2) (𝓡 n)
      (fun p : aW => beta (p 0)) x b = jV beta (x 0) := by
    have hc := mfderiv_comp_apply x aam hp0 b
    rw [hb0] at hc
    simpa only [Function.comp_def, jV] using hc
  let input : aW → ℝ × (M × M) := fun p =>
    (p 1, gamma (p 0), beta (p 0))
  have anc : Qi (𝓡 2)
      (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) input x :=
    hp1.prodMk ((kN.comp x hp0).prodMk (aam.comp x hp0))
  have lbK : mfderiv (𝓡 2)
      (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) input x b =
        (0, jV gamma (x 0), jV beta (x 0)) := by
    have hprod := mfderiv_prodMk hp1
      ((kN.comp x hp0).prodMk (aam.comp x hp0))
    have hev := congrArg (fun L => L b) hprod
    erw [mfderiv_prodMk (kN.comp x hp0) (aam.comp x hp0)] at hev
    change _ = ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun p : aW => p 1) x) b,
      ((mfderiv (𝓡 2) (𝓡 n) (fun p : aW => gamma (p 0)) x) b,
        (mfderiv (𝓡 2) (𝓡 n) (fun p : aW => beta (p 0)) x) b)) at hev
    simpa only [input, Function.comp_def, hb1, lbJ, uA1] using hev
  have hc := mfderiv_comp_apply x hH anc b
  rw [lbK] at hc
  simpa only [Function.comp_def, input, b] using hc
theorem uA2
    {g : RiemannianMetric n M} {D : aO g}
    {ell left x : ℝ} {p q : M}
    (side : cfk g D ell p q)
    (hx : x - left ∈ Icc (0 : ℝ) ell) :
    g.cV (side.map (x - left))
      (jV (fun y => side.map (y - left)) x) = side.speed := by
  have kH : Qi 𝓘(ℝ, ℝ) (𝓡 n) side.map (x - left) :=
    (side.smooth.contMDiffAt
      (side.aHN.mem_nhds (side.adn hx))).mdifferentiableAt
        (by simp)
  rw [u9.b47 (phi := fun y : ℝ => y - left)
    (x := x) (v := 1) kH ((hasDerivAt_id x).sub_const left), one_smul]
  exact side.epr (x - left) hx
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
omit [T2Space M] in
theorem oC0
    {g : RiemannianMetric n M} {D : aO g}
    {N : ℕ} (polygon : aO2 g D N)
    {gamma : ℝ → M} {U : Set (M × M)} {H : ℝ × (M × M) → M}
    (hH : Qo
      ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ U))
    (kN : Qc gamma)
    (eNp : ∀ x : ℝ, (gamma x, polygon.map x) ∈ U)
    (f : aW → M)
    (hf : f = (fun p : aW =>
      H (p 1, gamma (p 0), polygon.map (p 0)))) :
    Qh f pJ := by
  have hp0 : Qc (fun p : aW => p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hp1 : Qc (fun p : aW => p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  let input : aW → ℝ × (M × M) := fun p =>
    (p 1, (gamma (p 0), polygon.map (p 0)))
  have anc : Qc input := by
    exact hp1.prodMk ((kN.comp hp0).prodMk (polygon.continuous.comp hp0))
  have hmem : ∀ p ∈ pJ,
      input p ∈ Ioo (-1 : ℝ) 2 ×ˢ U := by
    intro p hp
    change p 1 ∈ Ioo (-1 : ℝ) 2 ∧ (gamma (p 0), polygon.map (p 0)) ∈ U
    exact ⟨by
      constructor <;> linarith [hp.2.2.1, hp.2.2.2], eNp (p 0)⟩
  have hc := hH.continuousOn.comp anc.continuousOn hmem
  simpa only [hf, input, Function.comp_def] using hc
omit [T2Space M] in
theorem uBj
    {g : RiemannianMetric n M} {D : aO g}
    {N : ℕ} (polygon : aO2 g D N)
    {gamma : ℝ → M} {H : ℝ × (M × M) → M}
    (uBk : Function.Periodic gamma c9)
    (f : aW → M)
    (hf : f = (fun p : aW =>
      H (p 1, gamma (p 0), polygon.map (p 0)))) :
    ∀ x s : ℝ,
      f (g8 (x + c9) s) =
        f (g8 x s) := by
  intro x s
  rw [hf]
  change H (s, gamma (x + c9), polygon.map (x + c9)) =
    H (s, gamma x, polygon.map x)
  rw [uBk x, polygon.periodic x]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT
theorem uBO
    {Y : Type*} [PseudoEMetricSpace Y] {f : aW → Y}
    {N : ℕ} (hN : 0 < N)
    (hcell : ∀ j : Fin N, ∃ K : ℝ≥0,
      Qp K f (baj j)) :
    ∃ K : ℝ≥0, Qp K f pJ := by
  classical
  let S : ℕ → Set aW := fun k =>
    {p | 0 ≤ p 0 ∧ p 0 ≤ (k : ℝ) * agY N ∧
      0 ≤ p 1 ∧ p 1 ≤ 1}
  have hell : 0 ≤ agY N := (bve hN).le
  have hconvex (k : ℕ) : Convex ℝ (S k) := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ (a • x + b • y) 0 ∧
      (a • x + b • y) 0 ≤ (k : ℝ) * agY N ∧
      0 ≤ (a • x + b • y) 1 ∧ (a • x + b • y) 1 ≤ 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_,
      add_nonneg (mul_nonneg ha hx.2.2.1) (mul_nonneg hb hy.2.2.1), ?_⟩
    · calc
        a * x 0 + b * y 0 ≤ a * ((k : ℝ) * agY N) +
            b * ((k : ℝ) * agY N) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
            (mul_le_mul_of_nonneg_left hy.2.1 hb)
        _ = (k : ℝ) * agY N := by rw [← add_mul, hab, one_mul]
    · calc
        a * x 1 + b * y 1 ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 ha)
            (mul_le_mul_of_nonneg_left hy.2.2.2 hb)
        _ = 1 := by rw [← add_mul, hab, one_mul]
  have hprefix : ∀ k : ℕ, k ≤ N → ∃ K : ℝ≥0, Qp K f (S k) := by
    intro k
    induction k with
    | zero =>
        intro _
        obtain ⟨K, hK⟩ := hcell ⟨0, hN⟩
        refine ⟨K, hK.mono ?_⟩
        intro p hp
        simp only [S, mem_ofPred_eq, Nat.cast_zero, zero_mul] at hp
        change acv N ⟨0, hN⟩ ≤ p 0 ∧
          p 0 ≤ acv N ⟨0, hN⟩ + agY N ∧
          0 ≤ p 1 ∧ p 1 ≤ 1
        simp only [acv, Nat.cast_zero, zero_mul, zero_add] at hp ⊢
        exact ⟨hp.1, hp.2.1.trans hell, hp.2.2⟩
    | succ k ih =>
        intro hk
        obtain ⟨K, hK⟩ := ih (by omega)
        let j : Fin N := ⟨k, by omega⟩
        obtain ⟨L, hL⟩ := hcell j
        have hleft : S (k + 1) ∩ {p | p 0 ≤ (k : ℝ) * agY N} ⊆ S k := by
          intro p hp
          exact ⟨hp.1.1, hp.2, hp.1.2.2⟩
        have hright : S (k + 1) ∩ {p | (k : ℝ) * agY N ≤ p 0} ⊆
            baj j := by
          intro p hp
          change acv N j ≤ p 0 ∧
            p 0 ≤ acv N j + agY N ∧ 0 ≤ p 1 ∧ p 1 ≤ 1
          refine ⟨hp.2, ?_, hp.1.2.2⟩
          have h := hp.1.2.1
          simpa only [acv, j, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            using h
        have a7D := q6.g8q (hconvex (k + 1))
          (fun p : aW => p 0)
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).continuousOn
          ((k : ℝ) * agY N) (hK.mono hleft) (hL.mono hright)
          (fun _ _ _ => rfl)
        refine ⟨max K L, ?_⟩
        simpa only [piecewise_same] using a7D
  obtain ⟨K, hK⟩ := hprefix N le_rfl
  refine ⟨K, ?_⟩
  have hSN : S N = pJ := by
    ext p
    change (0 ≤ p 0 ∧ p 0 ≤ (N : ℝ) * agY N ∧
      0 ≤ p 1 ∧ p 1 ≤ 1) ↔
      (0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1)
    rw [bLm hN]
    rfl
  rwa [hSN] at hK
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
theorem uBd
    (g : RiemannianMetric n M) {f : aW → M}
    {N : ℕ} (hN : 0 < N)
    (hcell : ∀ j : Fin N, ∃ K : ℝ≥0,
      ∀ x ∈ baj j, ∀ y ∈ baj j,
        g.edist (f x) (f y) ≤ (K : ℝ≥0∞) * ENNReal.ofReal ‖x - y‖) :
    ∃ K : ℝ≥0, ∀ x y : pJ,
      g.edist (f x) (f y) ≤
        (K : ℝ≥0∞) * ENNReal.ofReal ‖(x : aW) - y‖ := by
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qm (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qw (Qa ℝ (Fin n))
      (Qm (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have uBP : ∀ j : Fin N, ∃ K : ℝ≥0,
      Qp K f (baj j) := by
    intro j
    obtain ⟨K, hK⟩ := hcell j
    refine ⟨K, ?_⟩
    intro x hx y hy
    change g.edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist x y
    simpa only [edist_dist, dist_eq_norm] using hK x hx y hy
  obtain ⟨K, hK⟩ := uBO hN uBP
  refine ⟨K, ?_⟩
  intro x y
  have h := hK x.property y.property
  change g.edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist (x : aW) y at h
  simpa only [edist_dist, dist_eq_norm] using h
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
theorem k6C (g : RiemannianMetric 3 M) (r : ℝ) :
    IsOpen {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r} := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace lQ M
  let : Bundle.RiemannianBundle (Qm (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qw lQ (Qm (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  exact isOpen_lt continuous_edist continuous_const
theorem uBD
    (g : RiemannianMetric 3 M) (D : aO g)
    {r S : ℝ} (hS : 0 ≤ S) (H : ℝ × (M × M) → M)
    (hH : Qo
      (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ
        {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r}))
    (aDX : ∀ p q : M, g.edist p q < ENNReal.ofReal r →
      H (0, p, q) = p ∧ H (1, p, q) = q ∧
      g.og (fun t => H (t, p, q)) (Ioo (-1 : ℝ) 2) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 2,
        g.cV (H (t, p, q))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H (s, p, q)) t 1) =
            (g.edist p q).toReal) ∧
      g.pathELength (fun t => H (t, p, q)) 0 1 = g.edist p q)
    {N : ℕ} (hN : 0 < N) (gamma : yW (M := M))
    (polygon : aO2 g D N)
    (bWD : csF gamma polygon)
    (hbound : ∀ x ∈ Icc (0 : ℝ) c9,
      g.cV (qo gamma x)
        (jV (qo gamma) x) ≤ S)
    (tO : ∀ x : ℝ,
      g.edist (qo gamma x) (polygon.map x) < ENNReal.ofReal r) :
    ∀ᵐ z ∂volume.restrict pJ,
      g.cV (H (z 1, qo gamma (z 0), polygon.map (z 0)))
        (mfderiv (𝓡 2) (𝓡 3)
          (fun p : aW => H (p 1, qo gamma (p 0),
            polygon.map (p 0))) z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ≤
              2 * S * agY N := by
  have hpair : ∀ j : Fin N, ∀ p ∈ baj j,
      (qo gamma (p 0), (polygon.side j).map
        (p 0 - acv N j)) ∈
          {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r} := by
    intro j p hp
    exact lbM polygon tO j hp
  apply uBg hN polygon rfl
  intro j z hz
  rw [uBi polygon
    (k6C g r) hH
    (Proofs.lT.bn9 gamma).contMDiffOn hpair j hz tO
    (aDX _ _)]
  have am5 := (lbN polygon j hz).self_of_nhds
  rw [← am5]
  apply ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg (by norm_num) hS) (bve hN).le)
  exact oC4 hN polygon
    (Proofs.lT.bn9 gamma)
    (Proofs.lT.bEE gamma) bWD hS hbound (z 0)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
theorem uB1
    (g : RiemannianMetric 3 M) (D : aO g)
    (hcompact : Qq (univ : Set M))
    {Z : Type*} [Qb Z] [CompactSpace Z]
    (Gamma : Z → yW (M := M)) (ahj : Qc Gamma) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ z : Z,
      ∀ polygon other : aO2 g D N,
        csF (Gamma z) polygon →
        csF (Gamma z) other →
        ∀ x : ℝ, other.map x = polygon.map x := by
  obtain ⟨r, hr, huniq⟩ := uB2 g hcompact
  obtain ⟨S, hS, hbound⟩ := jun g Gamma ahj
  obtain ⟨N0, hN0, aIG⟩ := jwM (S := S) hr
  refine ⟨N0, hN0, ?_⟩
  intro N cfS z polygon other bWD abZ
  have hN : 0 < N := hN0.trans_le cfS
  have hell : 0 < agY N := bve hN
  have oM := oC7 hN polygon
    (Proofs.lT.bn9 (Gamma z))
    (Proofs.lT.bEE (Gamma z)) bWD hS (hbound z)
  have acM {p q p' q' : M} (hp : p' = p) (hq : q' = q)
      (hpq : g.edist p q < ENNReal.ofReal r)
      (side : cfk g D (agY N) p q)
      (dmN : cfk g D (agY N) p' q') :
      EqOn dmN.map side.map (Icc (0 : ℝ) (agY N)) := by
    subst p'
    subst q'
    exact huniq hell hpq side dmN
  apply uBY polygon other hN
  intro j s hs
  have hpq : g.edist (polygon.vertices j) (polygon.vertices (finRotate N j)) <
      ENNReal.ofReal r := by
    rw [(polygon.side j).gqV hell.le]
    apply (ENNReal.ofReal_lt_ofReal_iff hr).mpr
    calc
      agY N * (polygon.side j).speed ≤ agY N * S :=
        mul_le_mul_of_nonneg_left (oM j) hell.le
      _ ≤ 2 * S * agY N := by nlinarith [mul_nonneg hS hell.le]
      _ < r := aIG N cfS
  exact acM ((abZ j).trans (bWD j).symm)
    ((abZ (finRotate N j)).trans (bWD (finRotate N j)).symm)
    hpq (polygon.side j) (other.side j) hs
theorem uB3
    (g : RiemannianMetric 3 M) (D : aO g)
    (hcompact : Qq (univ : Set M))
    (X : Set (yW (M := M))) (hX : Qq X) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      ∀ gamma : yW (M := M), gamma ∈ X →
        ∀ polygon other : aO2 g D N,
          csF gamma polygon → csF gamma other →
          ∀ x : ℝ, other.map x = polygon.map x := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp hX
  obtain ⟨N0, hN0, huniq⟩ := uB1 g D hcompact
    (fun gamma : X => gamma.1) continuous_subtype_val
  exact ⟨N0, hN0, fun N hN gamma kN polygon other bWD abZ =>
    huniq N hN ⟨gamma, kN⟩ polygon other bWD abZ⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Filter
open scoped Topology ContDiff ComplexConjugate
namespace Complex
private theorem k5N (L : ℂ →L[ℝ] ℂ) (μ : ℂ)
    (heq : L 1 + I * L I = μ * (L 1 - I * L I)) (v : ℂ) :
    L v = ((L 1 - I * L I) / 2) * (v + μ * conj v) := by
  let p := (L 1 - I * L I) / 2
  change L v = p * (v + μ * conj v)
  have h1 : L 1 = p * (1 + μ) := by
    dsimp [p]
    linear_combination (1 / 2 : ℂ) * heq
  have hI : L I = p * (I - μ * I) := by
    dsimp [p]
    have hh := congrArg (fun a : ℂ => I * a) heq
    simp only [mul_add, mul_sub, ← mul_assoc, I_mul_I, neg_one_mul] at hh
    linear_combination (norm := ring_nf) (-1 / 2 : ℂ) * hh
    simp only [I_sq]
    ring
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    simp only [real_smul, mul_one, re_add_im]
  conv_lhs => rw [hv, map_add, map_smul, map_smul, h1, hI]
  conv_rhs => rw [hv]
  simp only [real_smul, map_add, map_mul, conj_ofReal, conj_I, mul_one]
  ring
theorem orp (L : ℂ →L[ℝ] ℂ) (μ : ℂ)
    (heq : L 1 + I * L I = μ * (L 1 - I * L I)) (v : ℂ) :
    L v = ((L 1 - I * L I) / 2) * (v + μ * conj v) :=
  k5N L μ heq v
private theorem t7p (f g : ℂ ≃ₜ ℂ) (μ : ℂ → ℂ)
    (hf : Differentiable ℝ (f : ℂ → ℂ)) (hfi : Differentiable ℝ (f.symm : ℂ → ℂ))
    (hg : Differentiable ℝ (g : ℂ → ℂ))
    (hfeq : ∀ z, fderiv ℝ (f : ℂ → ℂ) z 1 + I * fderiv ℝ (f : ℂ → ℂ) z I =
      μ z * (fderiv ℝ (f : ℂ → ℂ) z 1 - I * fderiv ℝ (f : ℂ → ℂ) z I))
    (hgeq : ∀ z, fderiv ℝ (g : ℂ → ℂ) z 1 + I * fderiv ℝ (g : ℂ → ℂ) z I =
      μ z * (fderiv ℝ (g : ℂ → ℂ) z 1 - I * fderiv ℝ (g : ℂ → ℂ) z I)) (z : ℂ) :
    Qn (fun y => g (f.symm y))
      (((fderiv ℝ (g : ℂ → ℂ) (f.symm z) 1 -
          I * fderiv ℝ (g : ℂ → ℂ) (f.symm z) I) / 2) /
        ((fderiv ℝ (f : ℂ → ℂ) (f.symm z) 1 -
          I * fderiv ℝ (f : ℂ → ℂ) (f.symm z) I) / 2)) z := by
  let A := fderiv ℝ (f : ℂ → ℂ) (f.symm z)
  let B := fderiv ℝ (g : ℂ → ℂ) (f.symm z)
  let J := fderiv ℝ (f.symm : ℂ → ℂ) z
  let p := (A 1 - I * A I) / 2
  let q := (B 1 - I * B I) / 2
  have hA (v : ℂ) : A v = p * (v + μ (f.symm z) * conj v) :=
    k5N A _ (hfeq _) v
  have hB (v : ℂ) : B v = q * (v + μ (f.symm z) * conj v) :=
    k5N B _ (hgeq _) v
  have hAJ : A.comp J = ContinuousLinearMap.id ℝ ℂ := by
    have hh := ((hf (f.symm z)).hasFDerivAt.comp z (hfi z).hasFDerivAt).fderiv
    simpa only [Function.comp_def, f.apply_symm_apply, fderiv_fun_id] using hh.symm
  have orE (v : ℂ) : A (J v) = v := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hAJ
  have hp : p ≠ 0 := by
    intro hp
    have hh := orE 1
    rw [hA, hp, zero_mul] at hh
    exact zero_ne_one hh
  have hBJ : B.comp J = (q / p) • ContinuousLinearMap.id ℝ ℂ := by
    ext v
    change B (J v) = (q / p) * v
    calc
      _ = q * (J v + μ (f.symm z) * conj (J v)) := hB _
      _ = (q / p) * (p * (J v + μ (f.symm z) * conj (J v))) := by field_simp
      _ = _ := by rw [← hA, orE]
  have hreal : HasFDerivAt (fun y => g (f.symm y))
      ((q / p) • ContinuousLinearMap.id ℝ ℂ) z := by
    convert! ((hg (f.symm z)).hasFDerivAt.comp z (hfi z).hasFDerivAt) using 1
    exact hBJ.symm
  have bKX := hreal.complexOfReal_hasFDerivAt (by
    change (q / p) * I = I * ((q / p) * 1)
    ring)
  have hh : Qn (fun y => g (f.symm y)) (q / p) z := by
    convert! bKX.hasDerivAt using 1
    change q / p = (q / p) * 1
    exact (mul_one _).symm
  exact hh
theorem t7q (f g : ℂ ≃ₜ ℂ) (μ : ℂ → ℂ)
    (hf : Qj ℝ ∞ (f : ℂ → ℂ)) (hfi : Qj ℝ ∞ (f.symm : ℂ → ℂ))
    (hg : Qj ℝ ∞ (g : ℂ → ℂ))
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hg0 : g 0 = 0) (hg1 : g 1 = 1)
    {a b : ℂ} (ha : a ≠ 0)
    (b5s : Tendsto (fderiv ℝ (f : ℂ → ℂ)) (cocompact ℂ)
      (𝓝 (a • ContinuousLinearMap.id ℝ ℂ)))
    (d6i : Tendsto (fderiv ℝ (g : ℂ → ℂ)) (cocompact ℂ)
      (𝓝 (b • ContinuousLinearMap.id ℝ ℂ)))
    (hfeq : ∀ z, fderiv ℝ (f : ℂ → ℂ) z 1 + I * fderiv ℝ (f : ℂ → ℂ) z I =
      μ z * (fderiv ℝ (f : ℂ → ℂ) z 1 - I * fderiv ℝ (f : ℂ → ℂ) z I))
    (hgeq : ∀ z, fderiv ℝ (g : ℂ → ℂ) z 1 + I * fderiv ℝ (g : ℂ → ℂ) z I =
      μ z * (fderiv ℝ (g : ℂ → ℂ) z 1 - I * fderiv ℝ (g : ℂ → ℂ) z I)) : f = g := by
  let H : ℂ → ℂ := fun z => g (f.symm z)
  have hd := t7p f g μ
    (hf.differentiable (by simp)) (hfi.differentiable (by simp))
    (hg.differentiable (by simp)) hfeq hgeq
  have hH : Differentiable ℂ H := fun z => (hd z).differentiableAt
  have aj7 (c : ℂ) :
      (((c • ContinuousLinearMap.id ℝ ℂ) 1 - I * (c • ContinuousLinearMap.id ℝ ℂ) I) / 2) = c := by
    change (c * 1 - I * (c * I)) / 2 = c
    ring_nf
    simp only [I_sq]
    ring
  have abE (u : ℂ → ℂ) (c : ℂ)
      (hl : Tendsto (fderiv ℝ u) (cocompact ℂ) (𝓝 (c • ContinuousLinearMap.id ℝ ℂ))) :
      Tendsto (fun z => (fderiv ℝ u z 1 - I * fderiv ℝ u z I) / 2)
        (cocompact ℂ) (𝓝 c) := by
    have h1 : Tendsto (fun z => fderiv ℝ u z 1) (cocompact ℂ)
        (𝓝 ((c • ContinuousLinearMap.id ℝ ℂ) 1)) :=
      ((continuous_eval_const (1 : ℂ)).tendsto _).comp hl
    have hI : Tendsto (fun z => fderiv ℝ u z I) (cocompact ℂ)
        (𝓝 ((c • ContinuousLinearMap.id ℝ ℂ) I)) :=
      ((continuous_eval_const I).tendsto _).comp hl
    simpa only [aj7] using (h1.sub (hI.const_mul I)).div_const 2
  have t7r : Tendsto (deriv H) (cocompact ℂ) (𝓝 (b / a)) := by
    have hh := ((abE _ b d6i).div (abE _ a b5s) ha).comp
      f.symm.isClosedEmbedding.tendsto_cocompact
    convert! hh using 1
    funext z
    exact (hd z).deriv
  have hconstant (z : ℂ) : deriv H z = b / a :=
    hH.deriv.apply_eq_of_tendsto_cocompact z t7r
  have hzero : f.symm 0 = 0 := f.injective (by simpa only [f.apply_symm_apply] using hf0.symm)
  have hone : f.symm 1 = 1 := f.injective (by simpa only [f.apply_symm_apply] using hf1.symm)
  have axC (z : ℂ) : H z = (b / a) * z := by
    have hdiff (x : ℂ) : Qn (fun y => H y - (b / a) * y) 0 x := by
      convert! (hH x).hasDerivAt.sub ((hasDerivAt_id x).const_mul (b / a)) using 1
      simp only [hconstant, mul_one, sub_self]
    have hh := is_const_of_deriv_eq_zero
      (fun x => (hdiff x).differentiableAt) (fun x => (hdiff x).deriv) z 0
    exact sub_eq_zero.mp (by simpa only [H, hzero, hg0, mul_zero, sub_zero] using hh)
  have hratio : b / a = 1 := by
    have hh := axC 1
    simpa only [H, hone, hg1, mul_one] using hh.symm
  apply Homeomorph.ext
  intro z
  have hh := axC (f z)
  simpa only [H, f.symm_apply_apply, hratio, one_mul] using hh.symm
end Complex
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Icc a b)} {circumference : ℝ}
theorem k3d
    (P : oY.ac5 F circumference) (t : ℝ)
    (disks : d51 P t) (compact : Qq (univ : Set M))
    (loops : ℕ → yW (M := M)) (gamma : yW (M := M))
    (hconv : Tendsto loops atTop (𝓝 gamma))
    (aAc : ∀ n, Nonempty (aok (F.metric t) (loops n))) :
    Nonempty (aok (F.metric t) gamma) ∧
      Tendsto (fun n => als (F.metric t) (loops n)) atTop
        (𝓝 (als (F.metric t) gamma)) := by
  have iJ (epsilon : ℝ) (hepsilon : 0 < epsilon) :=
    hconv.eventually (tVF (F.metric t) compact gamma hepsilon)
  have acM (n : ℕ)
      (A : agw (F.metric t) (qo gamma) (qo (loops n)))
      (hA : Qr (𝓡 2) (𝓡 3) 1 A.map) :
      ∃ _D : aok (F.metric t) gamma,
        |als (F.metric t) (loops n) - als (F.metric t) gamma| ≤ A.area := by
    obtain ⟨Dn⟩ := aAc n
    exact tVE P t disks gamma (loops n) A.map hA
      A.periodic A.bFl A.bLx Dn
  constructor
  · obtain ⟨n, A, hA, _⟩ := (iJ 1 zero_lt_one).exists
    obtain ⟨D, _⟩ := acM n A hA
    exact ⟨D⟩
  · apply Metric.tendsto_nhds.mpr
    intro epsilon hepsilon
    filter_upwards [iJ epsilon hepsilon] with n hn
    obtain ⟨A, hA, cQ⟩ := hn
    obtain ⟨_, hbound⟩ := acM n A hA
    simpa only [Real.dist_eq] using hbound.trans_lt cQ
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem ubF (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    jV (n := n) (fun r => (c x r).1) t =
      (P.charts.split (c x t) (adK P.flow c t x)).1 := by
  let := P.charts.chartedSpace
  have hfst : Qr (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have aak : Qi 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun r => c x r) t := by
    exact (hc.aoa.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, ht⟩)).mdifferentiableAt
        (by simp) |>.comp t
          ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
  have h := mfderiv_comp_apply (f := fun r => c x r)
    (g := (Prod.fst : P.charts.Point → M)) t
    (hfst.mdifferentiableAt (by simp)) aak (1 : ℝ)
  change jV (n := n) (fun r => (c x r).1) t = _ at h
  rw [← P.charts.bmo] at h
  change jV (n := n) (fun r => (c x r).1) t =
    (P.charts.split (c x t) (jV (n := n + 1) (fun r => c x r) t)).1 at h
  rw [hc.equation t ht x] at h
  exact h
theorem k6h (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    Qn (fun r => (chartAt (Qa ℝ (Fin n)) p) (c x r).1)
      (bWr P c p 1 t x) t := by
  let := P.charts.chartedSpace
  have hfst : Qr (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have aak : Qi 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun r => c x r) t := by
    exact (hc.aoa.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, ht⟩)).mdifferentiableAt
        (by simp) |>.comp t
          ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
  have hbase : Qi 𝓘(ℝ, ℝ) (𝓡 n) (fun r => (c x r).1) t :=
    (hfst.mdifferentiableAt (by simp)).comp t aak
  have lC := (mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt hx
  have htime : Qn (fun r => (chartAt (Qa ℝ (Fin n)) p) (c x r).1)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) (c x t).1
        (jV (n := n) (fun r => (c x r).1) t)) t :=
    (lC.hasMFDerivAt.comp t hbase.hasMFDerivAt).hasFDerivAt.hasDerivAt
  rw [ubF P c hc ht] at htime
  exact htime
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped ContDiff Topology BigOperators
namespace PoincareMT
private def bWq {ι V : Type*} [Ql V] [Qs ℝ V]
    (S : ι → Set ℝ) (f : ι → ℝ → V) (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ S i → ‖iteratedFDeriv ℝ m (f i) x‖ ≤ C
private theorem osZ {ι V : Type*} [Ql V] [Qs ℝ V]
    {S : ι → Set ℝ} {f : ι → ℝ → V} {m : ℕ}
    (h : ∀ j ≤ m, bWq S f j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ i x, x ∈ S i →
      ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C := by
  classical
  choose C hC hb using fun j : Fin (m + 1) => h j (by omega)
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro j hj i x hx
  let q : Fin (m + 1) := ⟨j, by omega⟩
  exact (hb q i x hx).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ q))
private theorem uaQ {ι V W : Type*}
    [Ql V] [Qs ℝ V]
    [Ql W] [Qs ℝ W]
    {S : ι → Set ℝ} {f : ι → ℝ → V} {g : ι → ℝ → W} {m : ℕ}
    (hf : ∀ i x, x ∈ S i → Qt ℝ ∞ (f i) x)
    (hg : ∀ i x, x ∈ S i → Qt ℝ ∞ (g i) x)
    (hfb : bWq S f m) (hgb : bWq S g m) :
    bWq S (fun i x => (f i x, g i x)) m := by
  obtain ⟨A, hA, ha⟩ := hfb
  obtain ⟨B, hB, hb⟩ := hgb
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro i x hx
  rw [iteratedFDeriv_prodMk (hf i x hx) (hg i x hx)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m), ContinuousMultilinearMap.opNorm_prod]
  exact max_le ((ha i x hx).trans (le_max_left _ _))
    ((hb i x hx).trans (le_max_right _ _))
private theorem os0 {ι V W : Type*}
    [Ql V] [Qs ℝ V]
    [Ql W] [Qs ℝ W]
    {S : ι → Set ℝ} {f : ι → ℝ → V} {g : V → W} {K : Set V} {m : ℕ}
    (hK : Qq K) (hg : ∀ q ∈ K, Qt ℝ ∞ g q)
    (hf : ∀ i x, x ∈ S i → Qt ℝ ∞ (f i) x)
    (hrange : ∀ i, MapsTo (f i) (S i) K)
    (hbound : ∀ j ≤ m, bWq S f j) :
    bWq S (fun i => g ∘ f i) m := by
  classical
  have hout (j : Fin (m + 1)) : ∃ A : ℝ, ∀ q ∈ K,
      ‖iteratedFDeriv ℝ (j : ℕ) g q‖ ≤ A :=
    hK.exists_bound_of_continuousOn (fun q hq =>
      ((hg q hq).continuousAt_iteratedFDeriv
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).continuousWithinAt)
  choose A hA using hout
  let C : ℝ := ∑ j, max (A j) 0
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => le_max_right _ _)
  obtain ⟨B, hB, hb⟩ := osZ hbound
  refine ⟨m.factorial * C * (max B 1) ^ m, by positivity, ?_⟩
  intro i x hx
  apply Poincare.Analysis.Calculus.cyN
    (hf i x hx) (hg _ (hrange i hx)) m
  · intro j hj
    let q : Fin (m + 1) := ⟨j, by omega⟩
    exact (hA q _ (hrange i hx)).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun l _ => le_max_right (A l) 0) (Finset.mem_univ q)))
  · intro j hj hjm
    exact (hb j hjm i x hx).trans ((le_max_left _ _).trans
      (le_self_pow₀ (le_max_right B 1) (Nat.ne_of_gt hj)))
private theorem os1 {ι V : Type*}
    [Ql V] [Qs ℝ V]
    {S : ι → Set ℝ} {f g : ι → ℝ → V} {m : ℕ}
    (heq : ∀ i x, x ∈ S i → f i =ᶠ[𝓝 x] g i) (h : bWq S f m) :
    bWq S g m := by
  obtain ⟨B, hB, hb⟩ := h
  refine ⟨B, hB, ?_⟩
  intro i x hx
  rw [← ((heq i x hx).iteratedFDeriv ℝ m).eq_of_nhds]
  exact hb i x hx
private theorem uaR {ι V : Type*}
    [Ql V] [Qs ℝ V]
    {S : ι → Set ℝ} {f g : ι → ℝ → V} {m : ℕ}
    (heq : ∀ i x, x ∈ S i → deriv (f i) =ᶠ[𝓝 x] g i)
    (h : bWq S g m) : bWq S f (m + 1) := by
  obtain ⟨B, hB, hb⟩ := os1 (fun i x hx => (heq i x hx).symm) h
  refine ⟨B, hB, ?_⟩
  intro i x hx
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ',
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hb i x hx
private theorem uaS {ι V : Type*}
    [Ql V] [Qs ℝ V]
    {S T : ι → Set ℝ} {f : ι → ℝ → V} {m : ℕ}
    (hST : ∀ i, S i ⊆ T i) (h : bWq T f m) : bWq S f m := by
  obtain ⟨B, hB, hb⟩ := h
  exact ⟨B, hB, fun i x hx => hb i x (hST i hx)⟩
private theorem os2 {ι η V : Type*} [Fintype η]
    [Ql V] [Qs ℝ V]
    {S : ι → Set ℝ} {f : η → ι → ℝ → V} {m : ℕ}
    (hs : ∀ j i x, x ∈ S i → Qt ℝ ∞ (f j i) x)
    (hb : ∀ j, bWq S (f j) m) :
    bWq S (fun i x j => f j i x) m := by
  classical
  choose B hB hbound using hb
  let C := ∑ j, B j
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hB j)
  refine ⟨C, hC, ?_⟩
  intro i x hx
  have hf : Qt ℝ ∞ (fun y j => f j i y) x :=
    contDiffAt_pi.mpr (fun j => hs j i x hx)
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have heq := congrArg (fun T => T v)
    ((ContinuousLinearMap.proj j).iteratedFDeriv_comp_left hf
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))
  change iteratedFDeriv ℝ m (f j i) x v =
    (iteratedFDeriv ℝ m (fun y j => f j i y) x v) j at heq
  rw [← heq]
  exact ((iteratedFDeriv ℝ m (f j i) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hbound j i x hx).trans
      (Finset.single_le_sum (fun l _ => hB l) (Finset.mem_univ j)))
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
private theorem uaT {ι η V : Type*} [Finite η]
    [Ql V] [Qs ℝ V]
    {S : η → ι → Set ℝ} {f : ι → ℝ → V} {m : ℕ}
    (hcover : ∀ i x, ∃ j, x ∈ S j i)
    (hb : ∀ j, bWq (S j) f m) :
    bWq (fun _ => univ) f m := by
  classical
  let := Fintype.ofFinite η
  choose B hB hbound using hb
  refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ => hB j), ?_⟩
  intro i x _
  obtain ⟨j, hj⟩ := hcover i x
  exact (hbound j i x hj).trans
    (Finset.single_le_sum (fun l _ => hB l) (Finset.mem_univ j))
private theorem uaU {κ : Type*} {a b r s : ℝ}
    (hrs : r ≤ s) (hsub : Icc r s ⊆ Ioo a b)
    {v α : κ → ℝ × ℝ → ℝ} {v₀ : κ → ℝ} {B₀ : ℝ}
    (hB₀ : 0 ≤ B₀) (hv₀ : ∀ k, ‖v₀ k‖ ≤ B₀)
    (hv : ∀ k, Qf ℝ ∞ (v k) (Ioo a b ×ˢ univ))
    (hα : ∀ k, Qf ℝ ∞ (α k) (Ioo a b ×ˢ univ))
    (azn : ∀ k t x, t ∈ Ioo a b →
      Qn (fun u => v k (u, x)) (α k (t, x) * v k (t, x)) t)
    (oC : ∀ k x, v k (r, x) = v₀ k) (m : ℕ)
    (hbound : ∀ j ≤ m, bWq (fun _ : κ × Icc r s => univ)
      (fun k x => α k.1 (k.2, x)) j) :
    bWq (fun _ : κ × Icc r s => univ) (fun k x => v k.1 (k.2, x)) m := by
  obtain ⟨C, hC, hb⟩ := osZ hbound
  refine ⟨B₀ * Real.exp ((2 : ℝ) ^ m * C * (s - r)), by positivity, ?_⟩
  intro k x _
  let L := ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ
  let A : ℝ × ℝ → ℝ →L[ℝ] ℝ := fun z => L (α k.1 z)
  have hW : IsOpen (Ioo a b ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hA : Qf ℝ ∞ A (Ioo a b ×ˢ univ) :=
    L.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hα k.1)
  have uaV : ∀ z ∈ Ioo a b ×ˢ (univ : Set ℝ),
      Poincare.ODE.Parameter.ckF (v k.1) z = A z (v k.1 z) := by
    intro z hz
    rw [Poincare.ODE.Parameter.os3
      (((hv k.1).contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)),
      (azn k.1 z.1 z.2 hz.1).deriv]
    simp only [A, L, ContinuousLinearMap.toSpanSingletonLIE_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  have aUl (j : ℕ) (hj : j ≤ m) (t : ℝ) (ht : t ∈ Icc r s) (y : ℝ)
      (_hy : y ∈ (univ : Set ℝ)) :
      ‖iteratedFDeriv ℝ j (fun u => A (t, u)) y‖ ≤ C := by
    change ‖iteratedFDeriv ℝ j (L ∘ fun u => α k.1 (t, u)) y‖ ≤ C
    rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
    exact hb j hj (k.1, ⟨t, ht⟩) y (mem_univ y)
  have h := Poincare.ODE.Linear.os4 m hrs hC
    isOpen_univ hW (fun z hz => ⟨hsub hz.1, hz.2⟩) hA (hv k.1) uaV
    (fun y _ => oC k.1 y) aUl k.2.property (mem_univ x)
  refine h.trans (mul_le_mul (hv₀ k.1) ?_ (Real.exp_nonneg _) hB₀)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right k.2.property.2 r) (by positivity)
theorem uaE
    {κ ι V : Type*} [Finite ι] [Ql V] [Qs ℝ V]
    {a b r s : ℝ} (hrs : r ≤ s) (hsub : Icc r s ⊆ Ioo a b)
    (v α : κ → ℝ × ℝ → ℝ) (v₀ : κ → ℝ)
    (S : ι → κ × Icc r s → Set ℝ)
    (f : ι → ℕ → κ × Icc r s → ℝ → V)
    (R : ι → ∀ j : ℕ, (ℝ × (Fin (j + 2) → V)) → V)
    (A : ι → (Fin 3 → V) → ℝ)
    (ΩR : ι → ∀ j : ℕ, Set (ℝ × (Fin (j + 2) → V)))
    (ΩA : ι → Set (Fin 3 → V))
    (hΩR : ∀ i j, IsOpen (ΩR i j)) (hΩA : ∀ i, IsOpen (ΩA i))
    (hR : ∀ i j, Qf ℝ ∞ (R i j) (ΩR i j))
    (hA : ∀ i, Qf ℝ ∞ (A i) (ΩA i))
    (eqQ : ∀ i j, ∃ K : Set (ℝ × (Fin (j + 2) → V)), Qq K ∧
      K ⊆ ΩR i j ∧ ∀ k x, x ∈ S i k →
        (v k.1 (k.2, x), fun l : Fin (j + 2) => f i l k x) ∈ K)
    (hAcompact : ∀ i, ∃ K : Set (Fin 3 → V), Qq K ∧ K ⊆ ΩA i ∧
      ∀ k x, x ∈ S i k → (fun l : Fin 3 => f i l k x) ∈ K)
    (hcover : ∀ k x, ∃ i, x ∈ S i k)
    (hv : ∀ k, Qf ℝ ∞ (v k) (Ioo a b ×ˢ univ))
    (hα : ∀ k, Qf ℝ ∞ (α k) (Ioo a b ×ˢ univ))
    (hf : ∀ i j k x, x ∈ S i k → Qt ℝ ∞ (f i j k) x)
    (azn : ∀ k t x, t ∈ Ioo a b →
      Qn (fun u => v k (u, x)) (α k (t, x) * v k (t, x)) t)
    (oC : ∀ k x, v k (r, x) = v₀ k)
    (aom : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : κ × Icc r s, ∀ x, |v k.1 (k.2, x)| ≤ B)
    (hfzero : ∀ i j, ∃ B : ℝ, 0 ≤ B ∧ ∀ k x, x ∈ S i k → ‖f i j k x‖ ≤ B)
    (hrec : ∀ i j k x, x ∈ S i k → deriv (f i j k) =ᶠ[𝓝 x]
      fun y => R i j (v k.1 (k.2, y), fun l : Fin (j + 2) => f i l k y))
    (h6B : ∀ i k x, x ∈ S i k → (fun y => α k.1 (k.2, y)) =ᶠ[𝓝 x]
      fun y => A i (fun l : Fin 3 => f i l k y)) :
    ∀ m : ℕ,
      (∃ B : ℝ, 0 ≤ B ∧ ∀ k : κ × Icc r s, ∀ x,
        ‖iteratedFDeriv ℝ m (fun y => v k.1 (k.2, y)) x‖ ≤ B) ∧
      ∀ i j, ∃ B : ℝ, 0 ≤ B ∧ ∀ k x, x ∈ S i k →
        ‖iteratedFDeriv ℝ m (f i j k) x‖ ≤ B := by
  obtain ⟨B₀, hB₀, os5⟩ := aom
  have hv₀ (k : κ) : ‖v₀ k‖ ≤ B₀ := by
    rw [← oC k 0, Real.norm_eq_abs]
    exact os5 (k, ⟨r, left_mem_Icc.mpr hrs⟩) 0
  have hvs (k : κ × Icc r s) (x : ℝ) :
      Qt ℝ ∞ (fun y => v k.1 (k.2, y)) x :=
    ((hv k.1).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨hsub k.2.property, mem_univ x⟩)).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hmain : ∀ m : ℕ,
      bWq (fun _ : κ × Icc r s => univ) (fun k x => v k.1 (k.2, x)) m ∧
      ∀ i j, bWq (S i) (f i j) m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero =>
        constructor
        · exact ⟨B₀, hB₀, fun k x _ => by
            simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using os5 k x⟩
        · intro i j
          simpa only [bWq, norm_iteratedFDeriv_zero] using hfzero i j
      | succ m =>
        have uaX (l : ℕ) (hl : l ≤ m) :
            bWq (fun _ : κ × Icc r s => univ) (fun k x => v k.1 (k.2, x)) l :=
          (ih l (Nat.lt_succ_of_le hl)).1
        have os6 (i : ι) (j l : ℕ) (hl : l ≤ m) : bWq (S i) (f i j) l :=
          (ih l (Nat.lt_succ_of_le hl)).2 i j
        have os7 (i : ι) (j : ℕ) : bWq (S i) (f i j) (m + 1) := by
          apply uaR (hrec i j)
          obtain ⟨K, hK, hKΩ, hKrange⟩ := eqQ i j
          apply os0 hK
            (fun z hz => (hR i j).contDiffAt ((hΩR i j).mem_nhds (hKΩ hz)))
            (fun k x hx => (hvs k x).prodMk
              (contDiffAt_pi.mpr (fun l => hf i l k x hx))) hKrange
          intro l hl
          exact uaQ (fun k x _ => hvs k x)
            (fun k x hx => contDiffAt_pi.mpr (fun q => hf i q k x hx))
            (uaS (fun _ => subset_univ _) (uaX l hl))
            (os2 (fun q k x hx => hf i q k x hx)
              (fun q => os6 i q l hl))
        have uaY (i : ι) (j l : ℕ) (hl : l ≤ m + 1) :
            bWq (S i) (f i j) l := by
          by_cases hlm : l ≤ m
          · exact os6 i j l hlm
          · have heq : l = m + 1 := by omega
            subst l
            exact os7 i j
        have k6g (l : ℕ) (hl : l ≤ m + 1) :
            bWq (fun _ : κ × Icc r s => univ) (fun k x => α k.1 (k.2, x)) l := by
          apply uaT hcover
          intro i
          apply os1 (fun k x hx => (h6B i k x hx).symm)
          obtain ⟨K, hK, hKΩ, hKrange⟩ := hAcompact i
          apply os0 hK
            (fun z hz => (hA i).contDiffAt ((hΩA i).mem_nhds (hKΩ hz)))
            (fun k x hx => contDiffAt_pi.mpr (fun q => hf i q k x hx)) hKrange
          intro j hj
          exact os2 (fun q k x hx => hf i q k x hx)
            (fun q => uaY i q j (hj.trans hl))
        exact ⟨uaU hrs hsub hB₀ hv₀ hv hα azn oC (m + 1) k6g,
          os7⟩
  intro m
  obtain ⟨k6b, aO6⟩ := hmain m
  obtain ⟨B, hB, hb⟩ := k6b
  exact ⟨⟨B, hB, fun k x => hb k x (mem_univ x)⟩, aO6⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aAy
variable {M : Type*} [Qb M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {γ : yW (M := M)}
noncomputable def bLv (S : aAy g connection γ)
    (z : aW) (i : Fin 2) : Qm (𝓡 3) (S.disk.map z) :=
  mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
theorem h4y (S : aAy g connection γ) (i : Fin 2) :
    Qh (fun z => (⟨S.disk.map z, S.bLv z i⟩ :
      Qv (𝓡 3) M)) n7 :=
  (S.cQf.continuousOn_tangentMapWithin le_rfl h4n).comp
    (((tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn) (fun _ hw => hw)
theorem h4z (S : aAy g connection γ)
    {z : aW} (hz : z ∈ Metric.ball (0 : aW) 1) (i : Fin 2) :
    S.bLv z i =
      mfderiv (𝓡 2) (𝓡 3) S.disk.map z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  have hmem : n7 ∈ 𝓝 z :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
  have hd := mfderivWithin_of_mem_nhds (I := 𝓡 2) (I' := 𝓡 3)
    (f := S.disk.map) hmem
  exact congrArg (fun L : Qm (𝓡 2) z →L[ℝ]
    Qm (𝓡 3) (S.disk.map z) => L (EuclideanSpace.basisFun (Fin 2) ℝ i)) hd
theorem jrX [T2Space M] (S : aAy g connection γ) :
    Qr (𝓘(ℝ, ℝ)) (𝓡 3) 1 (S.disk.map ∘ Proofs.lT.lO) ∧
      ∀ θ : ℝ, jV (S.disk.map ∘ Proofs.lT.lO) θ =
        ∑ i : Fin 2, (Proofs.lT.aoc θ) i •
          S.bLv (Proofs.lT.lO θ) i :=
  tQU S.disk.map S.cQf S.bLv
    S.h4y (fun _ hz i => S.h4z hz i)
end PoincareMT.aAy
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Complex Metric
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.atB
variable {M : Type*} [Qb M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
theorem jrO
    (p : M) {f : aW → M} {psi : ℂ → ℂ} {K : Set ℂ} {z d : ℂ}
    (hf : Qo (𝓡 2) (𝓡 3) 1 f n7)
    (hK : UniqueDiffWithinAt ℝ K z) (hz : z ∈ K)
    (aad : Qn psi d z)
    (hmap : MapsTo (orthonormalBasisOneI.repr ∘ psi) K n7)
    (hsource : f (orthonormalBasisOneI.repr (psi z)) ∈ (chartAt lQ p).source)
    (v : ℂ) :
    fderivWithin ℝ ((chartAt lQ p) ∘ f ∘ orthonormalBasisOneI.repr ∘ psi)
        K z v =
      mfderiv (𝓡 3) (𝓡 3) (chartAt lQ p)
        (f (orthonormalBasisOneI.repr (psi z)))
        (mfderivWithin (𝓡 2) (𝓡 3) f n7 (orthonormalBasisOneI.repr (psi z))
          (orthonormalBasisOneI.repr (v * d))) := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let P := e ∘ psi
  let q := chartAt lQ p
  have hP := e.hasFDerivAt.comp z (aad.hasFDerivAt.restrictScalars ℝ)
  have h4i : Qi (𝓘(ℝ, ℂ)) (𝓡 2) P z :=
    hP.differentiableAt.mdifferentiableAt
  have hmap' : MapsTo P K n7 := hmap
  have hfd : MDifferentiableWithinAt (𝓡 2) (𝓡 3) f n7 (P z) :=
    (hf _ (hmap' hz)).mdifferentiableWithinAt one_ne_zero
  have hq : Qi (𝓡 3) (𝓡 3) q (f (P z)) :=
    (mdifferentiable_chart (I := 𝓡 3) p).mdifferentiableAt hsource
  have hfp : MDifferentiableWithinAt (𝓘(ℝ, ℂ)) (𝓡 3) (f ∘ P) K z :=
    hfd.comp z h4i.mdifferentiableWithinAt hmap'
  have k2d := mfderivWithin_comp z hfd h4i.mdifferentiableWithinAt hmap'
    hK.uniqueMDiffWithinAt
  have fIR := mfderiv_comp_mfderivWithin z hq hfp hK.uniqueMDiffWithinAt
  rw [k2d] at fIR
  simp only [mfderivWithin_eq_fderivWithin] at fIR
  have hPd : fderivWithin ℝ P K z v = e (v * d) := by
    rw [hP.hasFDerivWithinAt.fderivWithin hK]
    rfl
  have hh := congrArg (fun T : ℂ →L[ℝ] lQ => T v) fIR
  change fderivWithin ℝ (q ∘ f ∘ P) K z v =
    mfderiv (𝓡 3) (𝓡 3) q (f (P z))
      (mfderivWithin (𝓡 2) (𝓡 3) f n7 (P z) (fderivWithin ℝ P K z v)) at hh
  rw [hPd] at hh
  exact hh
theorem ole
    (p : M) {f : aW → M} {psi : ℂ → ℂ} {K : Set ℂ} {z d : ℂ}
    (hf : Qo (𝓡 2) (𝓡 3) 1 f n7)
    (hK : UniqueDiffWithinAt ℝ K z) (hz : z ∈ K)
    (aad : Qn psi d z) (hd : d ≠ 0)
    (hmap : MapsTo (orthonormalBasisOneI.repr ∘ psi) K n7)
    (hsource : f (orthonormalBasisOneI.repr (psi z)) ∈ (chartAt lQ p).source) :
    fderivWithin ℝ ((chartAt lQ p) ∘ f ∘ orthonormalBasisOneI.repr ∘ psi)
        K z = 0 ↔
      mfderivWithin (𝓡 2) (𝓡 3) f n7 (orthonormalBasisOneI.repr (psi z)) = 0 := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let q := chartAt lQ p
  have hinv : (mfderiv (𝓡 3) (𝓡 3) q
      (f (orthonormalBasisOneI.repr (psi z)))).IsInvertible :=
    ⟨(mdifferentiable_chart (I := 𝓡 3) p).mfderiv hsource, rfl⟩
  constructor
  · intro hzero
    ext v
    have hh := jrO p hf hK hz aad hmap hsource
      (e.symm v / d)
    rw [hzero, zero_apply, div_mul_cancel₀ _ hd] at hh
    have hh' := congrArg (mfderiv (𝓡 3) (𝓡 3) q
      (f (orthonormalBasisOneI.repr (psi z)))).inverse hh
    change (mfderiv (𝓡 3) (𝓡 3) q (f (orthonormalBasisOneI.repr (psi z)))).inverse 0 =
      (mfderiv (𝓡 3) (𝓡 3) q (f (orthonormalBasisOneI.repr (psi z)))).inverse
        ((mfderiv (𝓡 3) (𝓡 3) q (f (orthonormalBasisOneI.repr (psi z))))
          ((mfderivWithin (𝓡 2) (𝓡 3) f n7
            (orthonormalBasisOneI.repr (psi z))) (e (e.symm v)))) at hh'
    simpa only [map_zero, hinv.inverse_apply_self, e.apply_symm_apply, zero_apply]
      using hh'.symm
  · intro hzero
    ext v
    rw [jrO p hf hK hz aad hmap hsource, hzero,
      zero_apply, map_zero]
    rfl
theorem h4j
    (g : RiemannianMetric 3 M) (gE : RiemannianMetric 3 lQ) (p : M)
    {f : aW → M} {psi : ℂ → ℂ} {K : Set ℂ} {z d : ℂ}
    (hf : ContMDiffOn (𝓡 2) (𝓡 3) 1 f n7)
    (abP : ∀ w ∈ ball (0 : aW) 1,
      ∃ c : ℝ, xZ g f w = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hK : UniqueDiffWithinAt ℝ K z) (hz : z ∈ K)
    (aad : HasDerivAt psi d z)
    (hmap : MapsTo (orthonormalBasisOneI.repr ∘ psi) K n7)
    (hsource : f (orthonormalBasisOneI.repr (psi z)) ∈ (chartAt lQ p).source)
    (d7 :
      let q := chartAt lQ p
      let x := orthonormalBasisOneI.repr (psi z)
      ∀ a b : lQ, gE.inner (q (f x)) a b = g.inner (q.symm (q (f x)))
        (mfderiv (𝓡 3) (𝓡 3) q.symm (q (f x)) a)
        (mfderiv (𝓡 3) (𝓡 3) q.symm (q (f x)) b)) (v : ℂ) :
    let q := chartAt lQ p
    let x := orthonormalBasisOneI.repr (psi z)
    let T := fderivWithin ℝ (q ∘ f ∘ orthonormalBasisOneI.repr ∘ psi) K z
    gE.inner (q (f x)) (T v) (T v) =
      bLu g f x * ‖d‖ ^ 2 * ‖v‖ ^ 2 := by
  let q := chartAt lQ p
  let x := orthonormalBasisOneI.repr (psi z)
  let T := fderivWithin ℝ (q ∘ f ∘ orthonormalBasisOneI.repr ∘ psi) K z
  have hc (w : TangentSpace (𝓡 3) (f x)) :
      mfderiv (𝓡 3) (𝓡 3) q.symm (q (f x))
        (mfderiv (𝓡 3) (𝓡 3) q (f x) w) = w := by
    exact congrArg (fun A : TangentSpace (𝓡 3) (f x) →L[ℝ]
      TangentSpace (𝓡 3) (f x) => A w)
      ((mdifferentiable_chart (I := 𝓡 3) p).symm_comp_deriv hsource)
  have hchain : T v = mfderiv (𝓡 3) (𝓡 3) q (f x)
      (mfderivWithin (𝓡 2) (𝓡 3) f n7 x
        (orthonormalBasisOneI.repr (v * d))) :=
    jrO p hf hK hz aad hmap hsource v
  have hm := d7 (T v) (T v)
  change gE.inner (q (f x)) (T v) (T v) =
    g.inner (q.symm (q (f x)))
      (mfderiv (𝓡 3) (𝓡 3) q.symm (q (f x)) (T v))
      (mfderiv (𝓡 3) (𝓡 3) q.symm (q (f x)) (T v)) at hm
  rw [hchain, hc, q.left_inv hsource] at hm
  change gE.inner (q (f x)) (T v) (T v) = _
  calc
    _ = g.inner (f x)
        (mfderivWithin (𝓡 2) (𝓡 3) f n7 x (orthonormalBasisOneI.repr (v * d)))
        (mfderivWithin (𝓡 2) (𝓡 3) f n7 x
          (orthonormalBasisOneI.repr (v * d))) := by rw [hchain]; exact hm
    _ = bLu g f x * ‖orthonormalBasisOneI.repr (v * d)‖ ^ 2 :=
      k2e g f hf abP (show x ∈ n7 from hmap hz) _
    _ = _ := by
      rw [orthonormalBasisOneI.repr.norm_map, norm_mul, mul_pow]
      ring
end PoincareMT.atB
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Filter Bundle Metric
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem fdI {f : aW → M}
    (hf : Qo (𝓡 2) (𝓡 n) 1 f n7) (v : aW) :
    Qh (fun z => (⟨f z,
      mfderivWithin (𝓡 2) (𝓡 n) f n7 z v⟩ : Qv (𝓡 n) M))
      n7 :=
  (hf.continuousOn_tangentMapWithin le_rfl h4n).comp
    (((tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn) (fun _ hz => hz)
theorem tWL (g : RiemannianMetric n M)
    {f : aW → M} (hf : Qo (𝓡 2) (𝓡 n) 1 f n7) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ n7, ∀ v : aW,
      g.cV (f z) (mfderivWithin (𝓡 2) (𝓡 n) f n7 z v) ≤ K * ‖v‖ := by
  let : RiemannianBundle (Qm (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Qw (Qa ℝ (Fin n))
      (Qm (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let S : aW → ℝ := fun z =>
    g.cV (f z)
        (mfderivWithin (𝓡 2) (𝓡 n) f n7 z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) +
      g.cV (f z)
        (mfderivWithin (𝓡 2) (𝓡 n) f n7 z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  have hcol (i : Fin 2) :=
    fdI hf (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hS : Qh S n7 :=
    ((hcol 0).inner_bundle (hcol 0)).sqrt.add ((hcol 1).inner_bundle (hcol 1)).sqrt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : aW) 1).exists_bound_of_continuousOn hS
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro z hz v
  have hsum : S z ≤ max B 0 :=
    (le_abs_self _).trans ((hB z hz).trans (le_max_left _ _))
  have hv : v = v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v).symm
  let D := mfderivWithin (𝓡 2) (𝓡 n) f n7 z
  have hD : D v = v 0 • D (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      v 1 • D (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
    calc
      D v = D (v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1) := congrArg D hv
      _ = _ := by erw [map_add, map_smul, map_smul]
  change ‖D v‖ ≤ max B 0 * ‖v‖
  rw [hD]
  calc
    _ ≤ ‖v 0 • D (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ +
        ‖v 1 • D (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ := norm_add_le _ _
    _ = ‖v 0‖ * ‖D (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ +
        ‖v 1‖ * ‖D (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ := by rw [norm_smul, norm_smul]
    _ ≤ ‖v‖ * (‖D (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ +
        ‖D (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖) := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v 0) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v 1) (norm_nonneg _))
    _ ≤ ‖v‖ * max B 0 := mul_le_mul_of_nonneg_left hsum (norm_nonneg v)
    _ = max B 0 * ‖v‖ := mul_comm _ _
theorem k3p (g : RiemannianMetric n M)
    {f : aW → M} (hf : Qo (𝓡 2) (𝓡 n) 1 f n7) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : c7y,
      g.edist (f x) (f y) ≤ ENNReal.ofReal K * ENNReal.ofReal ‖(x : aW) - y‖ := by
  let : RiemannianBundle (Qm (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨K, hK, hD⟩ := tWL g hf
  refine ⟨K, hK, fun x y => ?_⟩
  let delta : ℝ → aW := AffineMap.lineMap (x : aW) (y : aW)
  have hd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 delta :=
    (AffineMap.contDiff_lineMap (x : aW) (y : aW)).contMDiff
  have hmaps : MapsTo delta (Icc (0 : ℝ) 1) n7 := fun t ht =>
    (convex_closedBall (0 : aW) 1).lineMap_mem x.2 y.2 ht
  have abf := hf.comp hd.contMDiffOn hmaps
  have abx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (f ∘ delta) (Icc 0 1) t 1 =
        mfderivWithin (𝓡 2) (𝓡 n) f n7 (delta t)
          ((y : aW) - (x : aW)) := by
    rw [mfderivWithin_comp t ((hf _ (hmaps ht)).mdifferentiableWithinAt one_ne_zero)
      (hd.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt hmaps
      ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)]
    rw [mfderivWithin_eq_mfderiv
      ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)
      (hd.mdifferentiableAt one_ne_zero)]
    change mfderivWithin (𝓡 2) (𝓡 n) f n7 (delta t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) delta t 1) = _
    congr 1
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using!
      (AffineMap.hasDerivAt_lineMap (a := (x : aW)) (b := (y : aW)) (x := t)).deriv
  have uj : g.pathELength (f ∘ delta) 0 1 ≤
      ENNReal.ofReal (K * ‖(y : aW) - x‖) := by
    change Manifold.pathELength (𝓡 n) (f ∘ delta) 0 1 ≤ _
    rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
    calc
      _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (K * ‖(y : aW) - x‖) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        rw [abx t ht, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hD _ (hmaps ht) _)
      _ = _ := by simp
  have hdist : g.edist (f x) (f y) ≤ g.pathELength (f ∘ delta) 0 1 :=
    Manifold.riemannianEDist_le_pathELength abf
      (by simp [delta]) (by simp [delta]) zero_le_one
  calc
    _ ≤ ENNReal.ofReal (K * ‖(y : aW) - (x : aW)‖) := hdist.trans uj
    _ = _ := by rw [ENNReal.ofReal_mul' (norm_nonneg _), norm_sub_rev]
theorem omG (g : RiemannianMetric n M)
    {f : aW → M} (hf : Qo (𝓡 2) (𝓡 n) 1 f n7) :
    IntegrableOn (abV g f) n7 volume := by
  let : RiemannianBundle (Qm (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Qw (Qa ℝ (Fin n))
      (Qm (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let G : aW → Matrix (Fin 2) (Fin 2) ℝ := fun z i j =>
    g.inner (f z)
      (mfderivWithin (𝓡 2) (𝓡 n) f n7 z (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (mfderivWithin (𝓡 2) (𝓡 n) f n7 z (EuclideanSpace.basisFun (Fin 2) ℝ j))
  have hG : Qh G n7 := continuousOn_pi.mpr fun i =>
    continuousOn_pi.mpr fun j =>
      (fdI hf _).inner_bundle
        (fdI hf _)
  have aeW : Qh (fun z => Real.sqrt (max 0 (G z).det)) n7 :=
    ((continuous_const.max (continuous_id : Qc (id : ℝ → ℝ))).comp_continuousOn
      (continuous_id.matrix_det.comp_continuousOn hG)).sqrt
  apply (aeW.integrableOn_compact (isCompact_closedBall (0 : aW) 1)).congr
  filter_upwards [ep8] with z hz
  have hnhds : n7 ∈ 𝓝 z :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
  simp only [G, abV, xZ, mfderivWithin_of_mem_nhds hnhds]
noncomputable def omH {M : Type u} [Qb M]
    [Qe lQ M] [Qg (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (γ : yW (M := M))
    (f : aW → M) (hf : Qo (𝓡 2) (𝓡 3) 1 f n7)
    (β : q9 ≃ₜ q9) (hb : ∀ z : q9, f z = γ (β z)) :
    aok g γ := by
  let K := Classical.choose (k3p g hf)
  have hK := (Classical.choose_spec (k3p g hf)).1
  have zO := (Classical.choose_spec (k3p g hf)).2
  refine ⟨f, hf.continuousOn, ?_,
    ⟨β, β.symm, β.symm_apply_apply, β.apply_symm_apply,
      β.continuous, β.symm.continuous⟩, hb, K, hK, zO,
    omG g hf, ?_⟩
  · apply (ae_restrict_iff' (isClosed_closedBall.measurableSet)).mp
    filter_upwards [ep8] with z hz
    exact ((hf.mono Metric.ball_subset_closedBall).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt one_ne_zero
  · exact integral_nonneg (fun _ => Real.sqrt_nonneg _)
end PoincareMT
end
section
noncomputable section
open Set Filter Complex
open scoped Topology ContDiff
namespace PoincareMT.avb
open atB
theorem dz2 (p : ℂ) (z : aW) :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let P := aoX p
    fderiv ℝ P z (e 0) = -(P z 1) • e 0 + (P z 0) • e 1 ∧
      fderiv ℝ P z (e 1) = -(P z 0) • e 0 - (P z 1) • e 1 := by
  let E := orthonormalBasisOneI.repr
  have hd := E.toContinuousLinearEquiv.hasFDerivAt.comp z
    (((d5X p (E.symm z)).hasFDerivAt.restrictScalars ℝ).comp z
      E.symm.toContinuousLinearEquiv.hasFDerivAt)
  dsimp only
  erw [hd.fderiv]
  constructor <;> ext i <;> fin_cases i <;>
    simp [E, aoX, Complex.orthonormalBasisOneI_repr_apply,
      Complex.orthonormalBasisOneI_repr_symm_apply, EuclideanSpace.basisFun_apply]
theorem h5V {p : ℂ} (hp : ‖p‖ = 1) (z : aW) :
    (fderiv ℝ (aoX p) z).det =
      Real.exp (-z 1) ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let P := aoX p
  obtain ⟨h0, h1⟩ := dz2 p z
  change LinearMap.det (fderiv ℝ P z).toLinearMap = _
  rw [← LinearMap.det_toMatrix e.toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis]
  change (fderiv ℝ P z (e 0)) 0 * (fderiv ℝ P z (e 1)) 1 -
    (fderiv ℝ P z (e 1)) 0 * (fderiv ℝ P z (e 0)) 1 = _
  rw [h0, h1]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  norm_num [e, EuclideanSpace.basisFun_apply]
  have hn : ‖P z‖ ^ 2 = (P z 0) ^ 2 + (P z 1) ^ 2 := by
    simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
      EuclideanSpace.norm_sq_eq (P z)
  rw [d6d hp] at hn
  nlinarith
private theorem opK (p : ℂ) (z : aW) (i k : Fin 2) :
    fderiv ℝ (fun w => aoX p w i) z
      (EuclideanSpace.basisFun (Fin 2) ℝ k) =
        (fderiv ℝ (aoX p) z (EuclideanSpace.basisFun (Fin 2) ℝ k)) i := by
  have hd := (EuclideanSpace.proj i).hasFDerivAt.comp z
    ((bWn p).differentiable (by simp) z).hasFDerivAt
  exact congrArg (fun L => L (EuclideanSpace.basisFun (Fin 2) ℝ k)) hd.fderiv
theorem t2r (p : ℂ) (z : aW) (i : Fin 2) :
    (∑ k : Fin 2, fderiv ℝ (fun w =>
      (fderiv ℝ (aoX p) w (EuclideanSpace.basisFun (Fin 2) ℝ k)) i)
        z (EuclideanSpace.basisFun (Fin 2) ℝ k)) = 0 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let P := aoX p
  have h00 : (fun w => (fderiv ℝ P w (e 0)) 0) = fun w => -P w 1 := by
    funext w
    rw [(dz2 p w).1]
    simp [P, EuclideanSpace.basisFun_apply]
  have h01 : (fun w => (fderiv ℝ P w (e 1)) 0) = fun w => -P w 0 := by
    funext w
    rw [(dz2 p w).2]
    simp [P, EuclideanSpace.basisFun_apply]
  have h10 : (fun w => (fderiv ℝ P w (e 0)) 1) = fun w => P w 0 := by
    funext w
    rw [(dz2 p w).1]
    simp [P, EuclideanSpace.basisFun_apply]
  have h11 : (fun w => (fderiv ℝ P w (e 1)) 1) = fun w => -P w 1 := by
    funext w
    rw [(dz2 p w).2]
    simp [P, EuclideanSpace.basisFun_apply]
  change (∑ k : Fin 2, fderiv ℝ (fun w => (fderiv ℝ P w (e k)) i) z (e k)) = 0
  fin_cases i
  · rw [Fin.sum_univ_two]
    change fderiv ℝ (fun w => (fderiv ℝ P w (e 0)) 0) z (e 0) +
      fderiv ℝ (fun w => (fderiv ℝ P w (e 1)) 0) z (e 1) = 0
    rw [h00, h01, fderiv_fun_neg, fderiv_fun_neg]
    simp only [neg_apply, opK, P, e]
    rw [(dz2 p z).1, (dz2 p z).2]
    simp [EuclideanSpace.basisFun_apply]
  · rw [Fin.sum_univ_two]
    change fderiv ℝ (fun w => (fderiv ℝ P w (e 0)) 1) z (e 0) +
      fderiv ℝ (fun w => (fderiv ℝ P w (e 1)) 1) z (e 1) = 0
    rw [h10, h11, fderiv_fun_neg]
    simp only [neg_apply, opK, P, e]
    rw [(dz2 p z).1, (dz2 p z).2]
    simp [EuclideanSpace.basisFun_apply]
theorem t2s {p : ℂ} (hp : ‖p‖ = 1)
    (test : aW → ℝ) (ht : Qj ℝ 1 test) (z : aW) (i : Fin 2) :
    (∑ k : Fin 2, fderiv ℝ (fun w =>
      test (aoX p w) *
        (fderiv ℝ (aoX p) w (EuclideanSpace.basisFun (Fin 2) ℝ k)) i)
          z (EuclideanSpace.basisFun (Fin 2) ℝ k)) =
      Real.exp (-z 1) ^ 2 *
        fderiv ℝ test (aoX p z) (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let P := aoX p
  let A := fderiv ℝ P z
  have hP := bWn p
  have hcoef (k : Fin 2) : Ja ℝ (fun w => (fderiv ℝ P w (e k)) i) z :=
    (EuclideanSpace.proj i).differentiableAt.comp z
      (((hP.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiable (by simp) z).clm_apply
        (differentiableAt_const (e k)))
  have hprod (k : Fin 2) : fderiv ℝ (fun w => test (P w) * (fderiv ℝ P w (e k)) i) z (e k) =
      fderiv ℝ test (P z) (A (e k)) * (A (e k)) i +
        test (P z) * fderiv ℝ (fun w => (fderiv ℝ P w (e k)) i) z (e k) := by
    have htp := (ht.differentiable one_ne_zero (P z)).hasFDerivAt.comp z
      (hP.differentiable (by simp) z).hasFDerivAt
    have hd := htp.mul (hcoef k).hasFDerivAt
    dsimp only [Pi.mul_def, Function.comp_def] at hd
    simpa only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, A, P,
      ContinuousLinearMap.comp_apply, mul_comm, add_comm] using
      congrArg (fun L => L (e k)) hd.fderiv
  change (∑ k : Fin 2, fderiv ℝ
    (fun w => test (P w) * (fderiv ℝ P w (e k)) i) z (e k)) = _
  simp_rw [hprod]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, t2r,
    mul_zero, add_zero]
  have hframe : (∑ k : Fin 2, (A (e k)) i • A (e k)) =
      Real.exp (-z 1) ^ 2 • e i := by
    obtain ⟨h0, h1⟩ := dz2 p z
    have hn : (P z 0) ^ 2 + (P z 1) ^ 2 = Real.exp (-z 1) ^ 2 := by
      have hh : ‖P z‖ ^ 2 = (P z 0) ^ 2 + (P z 1) ^ 2 := by
        simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
          EuclideanSpace.norm_sq_eq (P z)
      rw [d6d hp] at hh
      exact hh.symm
    dsimp only [A]
    rw [Fin.sum_univ_two, h0, h1]
    ext j
    fin_cases i <;> fin_cases j <;> norm_num [e, EuclideanSpace.basisFun_apply] <;> nlinarith
  calc
    _ = fderiv ℝ test (P z) (∑ k : Fin 2, (A (e k)) i • A (e k)) := by
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    _ = _ := by rw [hframe, map_smul]; rfl
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff ENNReal
namespace PoincareMT.avb
private def eqF (p : ℂ) (z : aW) : aW :=
  orthonormalBasisOneI.repr (p * orthonormalBasisOneI.repr.symm z)
private theorem jtE (p : ℂ) : Qj ℝ ∞ (eqF p) :=
  orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.comp
    ((contDiff_const.mul contDiff_id).comp
      orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff)
private theorem oqN (p : ℂ) (z : aW) :
    ‖eqF p z‖ = ‖p‖ * ‖z‖ := by
  rw [eqF, orthonormalBasisOneI.repr.norm_map, norm_mul,
    orthonormalBasisOneI.repr.symm.norm_map]
private theorem oqO {p : ℂ} (hp : p ≠ 0) (z : aW) :
    eqF p⁻¹ (eqF p z) = z := by
  simp only [eqF, LinearIsometryEquiv.symm_apply_apply, ← mul_assoc,
    inv_mul_cancel₀ hp, one_mul, LinearIsometryEquiv.apply_symm_apply]
private theorem t5K {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      aER.map (eqF p) ≤ C • aER := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  have hinv : ‖p⁻¹‖ = 1 := by rw [norm_inv, hp, inv_one]
  apply k4h (eqF p) (eqF p⁻¹)
    (jtE p).continuous
    (fun _ _ => ((jtE p⁻¹).of_le (by simp)).contDiffAt)
  · intro z hz
    rw [oqN, hp, hz, one_mul]
  · intro z hz
    rw [oqN, hinv, hz, one_mul]
  · intro z _
    exact oqO hp0 z
  · intro z _
    simpa only [inv_inv] using oqO (inv_ne_zero hp0) z
theorem t5L (p : ℂ) (t : ℝ) :
    aoX p (t • EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      orthonormalBasisOneI.repr (p * orthonormalBasisOneI.repr.symm
        (Proofs.lT.lO t)) := by
  have he : orthonormalBasisOneI.repr.symm
      (t • EuclideanSpace.basisFun (Fin 2) ℝ 0) = (t : ℂ) := by
    simp [EuclideanSpace.basisFun_apply]
  rw [aoX, he, atB.awh,
    mul_comm I (t : ℂ), exp_ofReal_mul_I]
  congr 2
theorem oqH {p : ℂ} (hp : ‖p‖ = 1) {R : ℝ} (hR : R ≤ Real.pi) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (volume.restrict (Icc (-R) R)).map
        (fun t => aoX p (t • EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤
          C • aER := by
  obtain ⟨C, hC, alH⟩ := t5K hp
  have hsub : Icc (-R) R ⊆ Icc (-Real.pi) Real.pi :=
    Icc_subset_Icc (neg_le_neg hR) hR
  have hdom : (volume.restrict (Icc (-R) R)).map Proofs.lT.lO ≤
      aER :=
    Measure.map_mono (Measure.restrict_mono hsub le_rfl)
      Proofs.lT.aDi.continuous.measurable
  have heq : (fun t => aoX p (t • EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
      eqF p ∘ Proofs.lT.lO := funext (t5L p)
  refine ⟨C, hC, ?_⟩
  rw [heq, ← Measure.map_map (jtE p).continuous.measurable
    Proofs.lT.aDi.continuous.measurable]
  exact (Measure.map_mono hdom (jtE p).continuous.measurable).trans alH
theorem t2c {p : ℂ} (hp : ‖p‖ = 1) {R : ℝ} (hR : R ≤ Real.pi)
    (f : ℕ → aW → ℝ)
    (C : ℕ → Lp ℝ 2 aER) (b : Lp ℝ 2 aER)
    (hC : ∀ n, C n =ᵐ[aER] f n)
    (hlim : Tendsto C atTop (𝓝 b)) :
    ∃ (B : ℕ → Lp ℝ 2 (volume.restrict (Icc (-R) R)))
      (B0 : Lp ℝ 2 (volume.restrict (Icc (-R) R))),
      (∀ n, B n =ᵐ[volume.restrict (Icc (-R) R)] fun t =>
        f n (aoX p (t • EuclideanSpace.basisFun (Fin 2) ℝ 0))) ∧
      B0 =ᵐ[volume.restrict (Icc (-R) R)] (fun t =>
        b (aoX p (t • EuclideanSpace.basisFun (Fin 2) ℝ 0))) ∧
      Tendsto B atTop (𝓝 B0) := by
  let P := fun t : ℝ => aoX p (t • EuclideanSpace.basisFun (Fin 2) ℝ 0)
  have hP : Qc P := (bWn p).continuous.comp
    (continuous_id.smul continuous_const)
  obtain ⟨K, hK, hdom⟩ := oqH hp hR
  let T : Lp ℝ 2 aER →L[ℝ]
      Lp ℝ 2 (volume.restrict (Icc (-R) R)) :=
    bg2.b98 P hP.measurable.aemeasurable hK hdom
  have hT (v : Lp ℝ 2 aER) :
      T v =ᵐ[volume.restrict (Icc (-R) R)] fun t => v (P t) :=
    bg2.c9E _ _ _ _ v
  refine ⟨fun n => T (C n), T b, ?_, hT b, (T.continuous.tendsto b).comp hlim⟩
  intro n
  exact (hT (C n)).trans (ae_of_ae_map hP.measurable.aemeasurable
    (ae_mono hdom (Measure.ae_smul_measure (hC n) K)))
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap LineDeriv InnerProductSpace
namespace PoincareMT.avb
open bOV
private theorem t5R {r s a : ℝ}
    (hr : 0 ≤ r) (hs : 0 < s) (hsa : s ≤ a) :
    r ^ (-s) ≤ 1 + r ^ (-a) := by
  by_cases hr0 : r = 0
  · rw [hr0, Real.zero_rpow (neg_ne_zero.mpr hs.ne'),
      Real.zero_rpow (neg_ne_zero.mpr (hs.trans_le hsa).ne')]
    norm_num
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  by_cases hr1 : r ≤ 1
  · exact (Real.rpow_le_rpow_of_exponent_ge hrpos hr1 (neg_le_neg hsa)).trans
      (le_add_of_nonneg_left zero_le_one)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hr1) (neg_nonpos.mpr hs.le)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hr _))
theorem oqS
    (E f : aW → ℝ) (hE : Integrable E) (hE0 : ∀ z, 0 ≤ E z)
    (hf : Integrable f) {U : Set aW} (hU : MeasurableSet U)
    {C s a ρ : ℝ} (hC : 0 ≤ C) (hs : 0 < s) (hsa : s ≤ a) (hρ : 0 < ρ)
    (hgrowth : ∀ᵐ z ∂volume, z ∈ U → |f z| ≤ C * E z)
    (x : aW) (hball : closedBall x ρ ⊆ U)
    (aqO : IntegrableOn (fun z => ‖z - x‖ ^ (-a) * E z) U) :
    Integrable (fun z => |f z| * ‖z - x‖ ^ (-s)) ∧
      (∫ z, |f z| * ‖z - x‖ ^ (-s)) ≤
        C * ((∫ z, E z) + ∫ z in U, ‖z - x‖ ^ (-a) * E z) +
          ρ ^ (-s) * ∫ z, |f z| := by
  let G := fun z => |f z| * ‖z - x‖ ^ (-s)
  let W := fun z => ‖z - x‖ ^ (-a) * E z
  have hG0 (z : aW) : 0 ≤ G z := by dsimp only [G]; positivity
  have hGm : AEStronglyMeasurable G volume := by
    have hm : Measurable (fun z : aW => ‖z - x‖ ^ (-s)) := by fun_prop
    simpa +instances only [G, Real.norm_eq_abs] using! hf.norm.1.mul hm.aestronglyMeasurable
  have hloc : ∀ᵐ z ∂volume.restrict U, G z ≤ C * (E z + W z) := by
    filter_upwards [ae_restrict_mem hU, hgrowth.filter_mono ae_restrict_le] with z hzU hz
    calc
      G z ≤ (C * E z) * ‖z - x‖ ^ (-s) :=
        mul_le_mul_of_nonneg_right (hz hzU) (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ (C * E z) * (1 + ‖z - x‖ ^ (-a)) :=
        mul_le_mul_of_nonneg_left (t5R (norm_nonneg _) hs hsa)
          (mul_nonneg hC (hE0 z))
      _ = C * (E z + W z) := by dsimp only [W]; ring
  have arJ : IntegrableOn (fun z => C * (E z + W z)) U := by
    simpa +instances only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using!
      (hE.integrableOn.add aqO).const_mul C
  have hlocal : IntegrableOn G U := by
    apply arJ.mono' hGm.restrict
    filter_upwards [hloc] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hG0 z)] using hz
  have acH : ∀ᵐ z ∂volume.restrict Uᶜ, G z ≤ ρ ^ (-s) * |f z| := by
    filter_upwards [ae_restrict_mem hU.compl] with z hz
    have hdist : ρ < ‖z - x‖ := by
      have hnot : z ∉ closedBall x ρ := fun h => hz (hball h)
      simpa only [mem_closedBall, dist_eq_norm, not_le] using hnot
    calc
      G z ≤ |f z| * ρ ^ (-s) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hρ hdist.le (neg_nonpos.mpr hs.le)) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have hfi : Integrable (fun z => |f z|) := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have htail : IntegrableOn G Uᶜ := by
    apply (hfi.const_mul (ρ ^ (-s))).integrableOn.mono' hGm.restrict
    filter_upwards [acH] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hG0 z)] using hz
  have ahv : Integrable G := by
    have hi := integrableOn_union.mpr ⟨hlocal, htail⟩
    simpa only [union_compl_self, integrableOn_univ] using hi
  refine ⟨ahv, ?_⟩
  have t5S : (∫ z in U, G z) ≤ C * ((∫ z, E z) + ∫ z in U, W z) := by
    calc
      _ ≤ ∫ z in U, C * (E z + W z) := integral_mono_ae hlocal arJ hloc
      _ = C * ((∫ z in U, E z) + ∫ z in U, W z) := by
        rw [integral_const_mul, integral_add hE.integrableOn aqO]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
        (setIntegral_le_integral hE (ae_of_all _ hE0)) le_rfl) hC
  have jtF : (∫ z in Uᶜ, G z) ≤ ρ ^ (-s) * ∫ z, |f z| := by
    calc
      _ ≤ ∫ z in Uᶜ, ρ ^ (-s) * |f z| :=
        integral_mono_ae htail (hfi.const_mul _).integrableOn acH
      _ = ρ ^ (-s) * ∫ z in Uᶜ, |f z| := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hfi (ae_of_all _ fun z => abs_nonneg (f z)))
          (Real.rpow_nonneg hρ.le _)
  rw [← integral_add_compl hU ahv]
  exact add_le_add t5S jtF
def d6h (F : aW → ℝ) (p : aW) (a : ℝ) : Prop :=
  ∃ r > 0, ∃ B ≥ 0, ∀ x ∈ ball p r,
    IntegrableOn (fun z => ‖z - x‖ ^ (-a) * F z) (ball p (2 * r)) ∧
      (∫ z in ball p (2 * r), ‖z - x‖ ^ (-a) * F z) ≤ B
private theorem d6h.k5r
    {F : aW → ℝ} {p : aW} {a R : ℝ}
    (hF : ∀ z, 0 ≤ F z) (h : d6h F p a) (hR : 0 < R) :
    ∃ r > 0, r ≤ R ∧ ∃ B ≥ 0, ∀ x ∈ ball p r,
      IntegrableOn (fun z => ‖z - x‖ ^ (-a) * F z) (ball p (2 * r)) ∧
        (∫ z in ball p (2 * r), ‖z - x‖ ^ (-a) * F z) ≤ B := by
  obtain ⟨r0, hr0, B, hB, hh⟩ := h
  refine ⟨min r0 R, lt_min hr0 hR, min_le_right _ _, B, hB, ?_⟩
  intro x hx
  obtain ⟨hi, hb⟩ := hh x (ball_subset_ball (min_le_left _ _) hx)
  have hsub : ball p (2 * min r0 R) ⊆ ball p (2 * r0) :=
    ball_subset_ball (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  exact ⟨hi.mono_set hsub, (setIntegral_mono_set hi
    (ae_of_all _ fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hF z))
    hsub.eventuallyLE).trans hb⟩
set_option maxHeartbeats 1400000 in
theorem t5T {N : ℕ} (u : Fin N → ahl 2)
    (d : Fin N → Fin 2 → ahl 2) (f : Fin N → aW → ℝ)
    (hf : ∀ j, Integrable (f j)) {U : Set aW} (hU : IsOpen U)
    {R : ℝ} (hfs : ∀ j, Function.support (f j) ⊆ closedBall (0 : aW) R)
    (aaj : ∀ j i (φ : 𝓢(aW, ℝ)),
      ⟪d j i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u j z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    (heq : ∀ j (φ : 𝓢(aW, ℝ)), Qu φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d j i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f j z * φ z))
    {C a s : ℝ} (hC : 0 ≤ C) (hs : 0 < s) (hs1 : s < 1) (hsa : s ≤ a)
    (hgrowth : ∀ j, ∀ᵐ z ∂volume, z ∈ U →
      |f j z| ≤ C * (∑ k : Fin N, ∑ i : Fin 2, (d k i z) ^ 2))
    {p : aW} (hp : p ∈ U)
    (zQ : d6h (fun z => ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) p a) :
    d6h (fun z => ∑ j : Fin N, ∑ i : Fin 2, |d j i z|) p (s + 1) := by
  classical
  let E := fun z => ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2
  have hE : Integrable E := integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun i _ => (Lp.memLp (d j i)).integrable_sq
  have hE0 (z : aW) : 0 ≤ E z := by dsimp only [E]; positivity
  obtain ⟨R0, hR0, fJm⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  obtain ⟨r0, hr0, hrR, B, hB, cOU⟩ :=
    zQ.k5r hE0 (show 0 < R0 / 4 by positivity)
  have hU0 : ball p (2 * r0) ⊆ U :=
    ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (by linarith)).trans fJm)
  have hb : 1 < s + 1 := by linarith
  have hb2 : s + 1 < 2 := by linarith
  choose rj hrj _hsubj Aj hAj Cj hCj oR using fun j : Fin N =>
    t3o hb hb2 (u j) (d j) (f j) (hf j) hU (hfs j)
      (aaj j) (heq j) hp
  let radii : Finset ℝ := insert r0 (Finset.univ.image rj)
  have hne : radii.Nonempty := ⟨r0, Finset.mem_insert_self _ _⟩
  have hpos : ∀ q ∈ radii, 0 < q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hr0
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact hrj j
  let r := radii.min' hne / 4
  have hr : 0 < r := by dsimp only [r]; exact div_pos (hpos _ (Finset.min'_mem _ _)) (by norm_num)
  have cPZ : r ≤ r0 := by
    have hh := Finset.min'_le radii r0 (Finset.mem_insert_self _ _)
    dsimp only [r]
    linarith
  have oqT (j : Fin N) : 2 * r ≤ rj j := by
    have hh := Finset.min'_le radii (rj j) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    dsimp only [r]
    linarith [hrj j]
  let Fj := fun j : Fin N => C * ((∫ z, E z) + B) + (r0 / 2) ^ (-s) * ∫ z, |f j z|
  have hFj (j : Fin N) : 0 ≤ Fj j := by
    have hi : 0 ≤ ∫ z, E z := integral_nonneg hE0
    have hf0 : 0 ≤ ∫ z, |f j z| := integral_nonneg fun z => abs_nonneg _
    dsimp only [Fj]
    positivity
  let A := ∑ j : Fin N, (Aj j + Cj j * Fj j)
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ =>
    add_nonneg (hAj j) (mul_nonneg (hCj j).le (hFj j))
  refine ⟨r, hr, A, hA, ?_⟩
  intro x hx
  have hx0 : x ∈ ball p r0 := ball_subset_ball cPZ hx
  have hball : closedBall x (r0 / 2) ⊆ ball p (2 * r0) := by
    intro z hz
    have hh := dist_triangle z x p
    have hz' : dist z x ≤ r0 / 2 := hz
    have hx' : dist x p < r0 := hx0
    rw [mem_ball]
    linarith
  have ayH (j : Fin N) : Integrable (fun z => |f j z| * ‖z - x‖ ^ (-s)) ∧
      (∫ z, |f j z| * ‖z - x‖ ^ (-s)) ≤ Fj j := by
    obtain ⟨hi, aq1⟩ := oqS E (f j) hE hE0 (hf j)
      isOpen_ball.measurableSet hC hs hsa (show 0 < r0 / 2 by positivity)
      (by filter_upwards [hgrowth j] with z hz hzU; exact hz (hU0 hzU))
      x hball (cOU x hx0).1
    refine ⟨hi, aq1.trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (cOU x hx0).2) hC) le_rfl
  have hj (j : Fin N) :
      IntegrableOn (fun z => ‖z - x‖ ^ (-(s + 1)) * ∑ i : Fin 2, |d j i z|)
        (ball p (2 * r)) ∧
      (∫ z in ball p (2 * r), ‖z - x‖ ^ (-(s + 1)) * ∑ i : Fin 2, |d j i z|) ≤
        Aj j + Cj j * Fj j := by
    have hxj : x ∈ ball p (rj j) := ball_subset_ball (by linarith [oqT j]) hx
    have hh := oR j x hxj
    rw [show 1 - (s + 1) = -s by ring] at hh
    obtain ⟨hi, aq1⟩ := hh (ayH j).1
    have hsub := ball_subset_ball (α := aW) (x := p) (oqT j)
    refine ⟨hi.mono_set hsub, ?_⟩
    refine (setIntegral_mono_set hi (ae_of_all _ fun z => by positivity)
      hsub.eventuallyLE).trans (aq1.trans ?_)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ayH j).2 (hCj j).le)
  have hsum : (fun z => ‖z - x‖ ^ (-(s + 1)) *
      (∑ j : Fin N, ∑ i : Fin 2, |d j i z|)) =
        (fun z => ∑ j : Fin N, ‖z - x‖ ^ (-(s + 1)) * ∑ i : Fin 2, |d j i z|) := by
    funext z
    exact Finset.mul_sum _ _ _
  constructor
  · rw [hsum]
    exact integrable_finsetSum _ fun j _ => (hj j).1
  · rw [hsum]
    rw [integral_finsetSum _ fun j _ => (hj j).1]
    exact Finset.sum_le_sum fun j _ => (hj j).2
set_option maxHeartbeats 1800000 in
theorem t5U {N : ℕ} (u : Fin N → ahl 2)
    (d : Fin N → Fin 2 → ahl 2) (f v : Fin N → aW → ℝ)
    (hf : ∀ j, Integrable (f j)) {U : Set aW} (hU : IsOpen U)
    {R : ℝ} (hfs : ∀ j, Function.support (f j) ⊆ closedBall (0 : aW) R)
    (aaj : ∀ j i (φ : 𝓢(aW, ℝ)),
      ⟪d j i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u j z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    (heq : ∀ j (φ : 𝓢(aW, ℝ)), Qu φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d j i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f j z * φ z))
    {C B V H α β : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hβ : 0 < β) (hβα : β / 2 < α) (hα1 : α ≤ 1)
    (hgrowth : ∀ j, ∀ᵐ z ∂volume, z ∈ U →
      |f j z| ≤ C * (∑ k : Fin N, ∑ i : Fin 2, (d k i z) ^ 2))
    (hbound : ∀ j, ∀ᵐ z ∂volume, ‖u j z‖ ≤ B)
    (hvalue : ∀ x ∈ U, ∀ j, |v j x| ≤ V)
    (cQ : ∀ x ∈ U, ∀ᵐ z ∂volume, z ∈ U →
      |∑ j : Fin N, f j z * (u j z - v j x)| ≤
        (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) / 2)
    (aru : ∀ x ∈ U, ∀ j, ∀ᵐ z ∂volume, z ∈ U →
      |u j z - v j x| ≤ H * ‖z - x‖ ^ β)
    {p : aW} (hp : p ∈ U)
    (zQ : d6h (fun z => ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) p α) :
    d6h (fun z => ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) p (α + β / 2) := by
  have oR := t5T u d f hf hU hfs aaj heq hC
    (s := α - β / 2) (by linarith) (by linarith) (by linarith) hgrowth hp zQ
  obtain ⟨R0, hR0, fJm⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  obtain ⟨r, hr, hrR, A, hA, d3G⟩ := oR.k5r
    (fun z => by positivity) (show 0 < R0 / 4 by positivity)
  have hsub : ball p (2 * r) ⊆ U := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith)).trans fJm)
  obtain ⟨θ, _hθc, _hθs, hθ⟩ := aqW.eqh isOpen_univ p
    (show 0 ≤ 2 * r by positivity) (subset_univ _)
  let cut : ContDiffBump p := {
    rIn := r
    rOut := 3 * r / 2
    rIn_pos := hr
    rIn_lt_rOut := by linarith }
  let χ : 𝓢(aW, ℝ) := cut.hasCompactSupport.toSchwartzMap cut.contDiff
  have bZE : tsupport χ ⊆ ball p (2 * r) := by
    change tsupport cut ⊆ ball p (2 * r)
    rw [cut.tsupport_eq]
    exact closedBall_subset_ball (by dsimp only [cut]; linarith)
  have c7Y (z : aW) : |χ z| ≤ 1 := by
    change |cut z| ≤ 1
    rw [abs_of_nonneg cut.nonneg]
    exact cut.le_one
  have hα : 0 ≤ α + β / 2 := by linarith
  have aoK : α + β / 2 + 1 - β = α - β / 2 + 1 := by ring
  obtain ⟨K, hK, hstep⟩ := t5G u d f hf isOpen_ball aaj
    (fun j φ hc hs => heq j φ hc (hs.trans hsub)) θ
    (fun z hz => ⟨(hθ z (ball_subset_closedBall hz)).2.1,
      (hθ z (ball_subset_closedBall hz)).2.2⟩)
    hV hH hα (show 0 < r / 2 by positivity) (by linarith : 1 < α + β / 2 + 1 - β)
    hbound χ cut.hasCompactSupport bZE c7Y
  refine ⟨r / 4, by positivity, K + 4 * (α + β / 2) * H * A, by positivity, ?_⟩
  intro x hx
  have hxr : x ∈ ball p r := ball_subset_ball (by linarith) hx
  have hxU : x ∈ U := hsub (ball_subset_ball (by linarith) hx)
  have hball : closedBall x (r / 2) ⊆ ball p (2 * r) := by
    intro z hz
    have hh := dist_triangle z x p
    have hz' : dist z x ≤ r / 2 := hz
    have hx' : dist x p < r / 4 := hx
    rw [mem_ball]
    linarith
  have hflat (z : aW) (hz : ‖z - x‖ < r / 2) (i : Fin 2) :
      fderiv ℝ χ z (EuclideanSpace.single i 1) = 0 := by
    have hzp : z ∈ ball p cut.rIn := by
      have hh := dist_triangle z x p
      have hx' : dist x p < r / 4 := hx
      have hz' : dist z x < r / 2 := by simpa only [dist_eq_norm] using hz
      change dist z p < r
      linarith
    have hone : χ =ᶠ[𝓝 z] fun _ => (1 : ℝ) := cut.eventuallyEq_one_of_mem_ball hzp
    rw [hone.fderiv_eq, fderiv_const_apply, zero_apply]
  have hJ : IntegrableOn (fun z => ‖z - x‖ ^ (-(α + β / 2 + 1 - β)) *
      (∑ j : Fin N, ∑ i : Fin 2, |d j i z|)) (ball p (2 * r)) := by
    simpa only [aoK] using (d3G x hxr).1
  obtain ⟨hi, aq1⟩ := hstep x (fun j => v j x) (hvalue x hxU) hball
    (by filter_upwards [cQ x hxU] with z hz hzU; exact hz (hsub hzU))
    (fun j => by filter_upwards [aru x hxU j] with z hz hzU; exact hz (hsub hzU)) hflat hJ
  have hone (z : aW) (hz : z ∈ ball p (2 * (r / 4))) : χ z = 1 := by
    apply cut.one_of_mem_closedBall
    have hh : dist z p < 2 * (r / 4) := hz
    change dist z p ≤ r
    linarith
  have oqU : (fun z => χ z ^ 2 * ‖z - x‖ ^ (-(α + β / 2)) *
      (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2)) =ᵐ[volume.restrict (ball p (2 * (r / 4)))]
        (fun z => ‖z - x‖ ^ (-(α + β / 2)) *
          (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2)) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    rw [hone z hz, one_pow, one_mul]
  refine ⟨hi.integrableOn.congr oqU, ?_⟩
  rw [← integral_congr_ae oqU]
  refine (setIntegral_le_integral hi (ae_of_all _ fun z => by positivity)).trans (aq1.trans ?_)
  rw [aoK]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (d3G x hxr).2 (by positivity))
theorem t46 {N : ℕ} (u : Fin N → ahl 2)
    (d : Fin N → Fin 2 → ahl 2) (f v : Fin N → aW → ℝ)
    (hf : ∀ j, Integrable (f j)) {U : Set aW} (hU : IsOpen U)
    {R : ℝ} (hfs : ∀ j, Function.support (f j) ⊆ closedBall (0 : aW) R)
    (aaj : ∀ j i (φ : 𝓢(aW, ℝ)),
      ⟪d j i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u j z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    (heq : ∀ j (φ : 𝓢(aW, ℝ)), Qu φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d j i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f j z * φ z))
    {C B V H β : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) (hH : 0 ≤ H) (hβ : 0 < β)
    (hgrowth : ∀ j, ∀ᵐ z ∂volume, z ∈ U →
      |f j z| ≤ C * (∑ k : Fin N, ∑ i : Fin 2, (d k i z) ^ 2))
    (hbound : ∀ j, ∀ᵐ z ∂volume, ‖u j z‖ ≤ B)
    (hvalue : ∀ x ∈ U, ∀ j, |v j x| ≤ V)
    (cQ : ∀ x ∈ U, ∀ᵐ z ∂volume, z ∈ U →
      |∑ j : Fin N, f j z * (u j z - v j x)| ≤
        (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) / 2)
    (aru : ∀ x ∈ U, ∀ j, ∀ᵐ z ∂volume, z ∈ U →
      |u j z - v j x| ≤ H * ‖z - x‖ ^ β)
    {p : aW} (hp : p ∈ U)
    (zQ : d6h (fun z => ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) p β) :
    ∃ a > 1, d6h (fun z => ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) p a := by
  by_contra! hno
  have hseq (n : ℕ) : d6h
      (fun z => ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) p (β + (n : ℝ) * (β / 2)) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using zQ
    | succ n ih =>
      have hα1 : β + (n : ℝ) * (β / 2) ≤ 1 := le_of_not_gt (fun hh => hno _ hh ih)
      have hβα : β / 2 < β + (n : ℝ) * (β / 2) := by
        have hn : 0 ≤ (n : ℝ) * (β / 2) := mul_nonneg (Nat.cast_nonneg n) (by positivity)
        linarith
      have hnext := t5U u d f v hf hU hfs aaj heq
        hC hV hH hβ hβα hα1 hgrowth hbound hvalue cQ aru hp ih
      convert hnext using 1
      push_cast
      ring
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / β)
  have hm : 2 < (n : ℝ) * β := (div_lt_iff₀ hβ).mp hn
  have abo : 1 < β + (n : ℝ) * (β / 2) := by nlinarith
  exact hno _ abo (hseq n)
set_option maxHeartbeats 900000 in
theorem t47 {N : ℕ} (u : Fin N → ahl 2)
    (d : Fin N → Fin 2 → ahl 2) (f v : Fin N → aW → ℝ)
    (hf : ∀ j, Integrable (f j)) {U : Set aW} (hU : IsOpen U)
    {R : ℝ} (hfs : ∀ j, Function.support (f j) ⊆ closedBall (0 : aW) R)
    (aaj : ∀ j i (φ : 𝓢(aW, ℝ)),
      ⟪d j i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u j z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    (heq : ∀ j (φ : 𝓢(aW, ℝ)), Qu φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d j i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f j z * φ z))
    {C a : ℝ} (hC : 0 ≤ C) (ha : 1 < a)
    (hgrowth : ∀ j, ∀ᵐ z ∂volume, z ∈ U →
      |f j z| ≤ C * (∑ k : Fin N, ∑ i : Fin 2, (d k i z) ^ 2))
    (hv : ∀ j, Qh (v j) U)
    (huv : ∀ j, (u j : aW → ℝ) =ᵐ[volume.restrict U] v j)
    {p : aW} (hp : p ∈ U)
    (zQ : d6h (fun z => ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) p a) :
    ∃ r > 0, ball p r ⊆ U ∧ ∀ j, Qf ℝ 1 (v j) (ball p r) := by
  let E := fun z => ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2
  have hE : Integrable E := integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun i _ => (Lp.memLp (d j i)).integrable_sq
  have hE0 (z : aW) : 0 ≤ E z := by dsimp only [E]; positivity
  obtain ⟨R0, hR0, fJm⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  obtain ⟨r, hr, hrR, B, hB, cOU⟩ :=
    zQ.k5r hE0 (show 0 < R0 / 4 by positivity)
  have hsub : ball p (2 * r) ⊆ U := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith)).trans fJm)
  have hrU : ball p r ⊆ U := (ball_subset_ball (by linarith)).trans hsub
  refine ⟨r, hr, hrU, ?_⟩
  intro j
  have ayH (x : aW) (hx : x ∈ ball p r) :
      Integrable (fun z => |f j z| * ‖x - z‖ ^ (-a)) ∧
      (∫ z, |f j z| * ‖x - z‖ ^ (-a)) ≤
        C * ((∫ z, E z) + B) + (r / 2) ^ (-a) * ∫ z, |f j z| := by
    have hball : closedBall x (r / 2) ⊆ ball p (2 * r) := by
      intro z hz
      have hh := dist_triangle z x p
      have hz' : dist z x ≤ r / 2 := hz
      have hx' : dist x p < r := hx
      rw [mem_ball]
      linarith
    obtain ⟨hi, aq1⟩ := oqS E (f j) hE hE0 (hf j)
      isOpen_ball.measurableSet hC (lt_trans zero_lt_one ha) le_rfl
      (show 0 < r / 2 by positivity)
      (by filter_upwards [hgrowth j] with z hz hzU; exact hz (hsub hzU))
      x hball (cOU x hx).1
    rw [show (fun z => |f j z| * ‖x - z‖ ^ (-a)) =
      (fun z => |f j z| * ‖z - x‖ ^ (-a)) by funext z; rw [norm_sub_rev]]
    refine ⟨hi, aq1.trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (cOU x hx).2) hC) le_rfl
  exact t2k (u j) (d j) (f j) (hf j) isOpen_ball (hfs j)
    (aaj j) (fun φ hc hs => heq j φ hc (hs.trans hrU)) (v j) ((hv j).mono hrU)
    (ae_restrict_of_ae_restrict_of_subset hrU (huv j)) ha
    (fun x hx => (ayH x hx).1) (fun x hx => (ayH x hx).2)
theorem t45
    (E : aW → ℝ) (hE : Integrable E) (hE0 : ∀ z, 0 ≤ E z)
    (p : aW) {R β C : ℝ} (hR : 0 < R) (hβ : 0 < β) (hC : 0 ≤ C)
    (avF : ∀ x ∈ ball p R, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ z in closedBall x r, E z) ≤ C * r ^ (2 * β)) :
    d6h E p β := by
  obtain ⟨K, hK, aiL⟩ := t5b hR hβ
    (by linarith : β < 2 * β) hC
  refine ⟨R / 4, by positivity, K, hK, ?_⟩
  intro x hx
  have hxR : x ∈ ball p R := ball_subset_ball (by linarith) hx
  obtain ⟨hi, hb⟩ := aiL x E hE hE0 (avF x hxR)
  have hsub : ball p (2 * (R / 4)) ⊆ closedBall x R := by
    intro z hz
    have hh := dist_triangle z p x
    have hz' : dist z p < 2 * (R / 4) := hz
    have hx' : dist x p < R / 4 := hx
    rw [dist_comm p x] at hh
    rw [mem_closedBall]
    linarith
  exact ⟨hi.mono_set hsub, (setIntegral_mono_set hi
    (ae_of_all _ fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hE0 z))
      hsub.eventuallyLE).trans hb⟩
end PoincareMT.avb
end
section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap
universe u
namespace PoincareMT.aLT
set_option maxHeartbeats 2400000 in
theorem on8 {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    {N : ℕ} (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : Qr (𝓡 3) (𝓡 N) ∞ e) (cqH : Function.Injective e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    {U : Set aW} (hU : IsOpen U) (F : atO e U)
    (hmin : czI g F) (q : aW → M)
    (aVd : Qh q U) (hq : q =ᵐ[volume.restrict U] F.value)
    {x : aW} (hx : x ∈ U) :
    ∃ R ε : ℝ, 0 < R ∧ 0 < ε ∧ closedBall x (8 * R) ⊆ U ∧
      ∃ (gE : RiemannianMetric 3 (Qa ℝ (Fin 3))) (_DE : aO gE)
        (X : atO (fun y : Qa ℝ (Fin 3) => y) (ball x (8 * R))),
        (∀ z, X.value z = extChartAt (𝓡 3) (q x) (q z)) ∧
        (∀ z ∈ ball x (8 * R), q z ∈ (extChartAt (𝓡 3) (q x)).source) ∧
        MapsTo X.value (ball x (8 * R))
          (ball (extChartAt (𝓡 3) (q x) (q x)) (ε / 2)) ∧
        (∀ y ∈ ball (extChartAt (𝓡 3) (q x) (q x)) ε,
          y ∈ (extChartAt (𝓡 3) (q x)).target ∧
            ∀ v w : Qa ℝ (Fin 3), gE.inner y v w =
              g.inner ((extChartAt (𝓡 3) (q x)).symm y)
                (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q x)).symm y v)
                (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q x)).symm y w)) ∧
        (∀ i, F.derivative i =ᵐ[volume.restrict (ball x (8 * R))] fun z =>
          fderiv ℝ (e ∘ (extChartAt (𝓡 3) (q x)).symm)
            (extChartAt (𝓡 3) (q x) (q z)) (X.derivative i z)) ∧
        ∀ (V : Qa ℝ (Fin 3) → Qa ℝ (Fin 3)), Qj ℝ 1 V →
          ∀ CV : NNReal, (∀ y, ‖fderiv ℝ V y‖ ≤ (CV : ℝ)) →
            ∀ (φ : 𝓢(aW, ℝ)), Qu φ → tsupport φ ⊆ ball x R →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
                (∫ z in closedBall x (2 * R), csx gE X.value X.derivative z) ≤
                  ∫ z in closedBall x (2 * R), csx gE
                    (bSw X.value V φ t)
                    (aTj X.value X.derivative V φ t) z := by
  let c := extChartAt (𝓡 3) (q x)
  let a := c (q x)
  obtain ⟨R0, hR0, fJm, X0, hX0, bmh, faP⟩ :=
    tXF e he hinj hU F q aVd hq hx
  obtain ⟨B, CB, W, hB, hCB, hWo, haW, hWt, aUp⟩ :=
    tW9 e he (q x)
  obtain ⟨gE, DE, d7⟩ := fIT g (q x)
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp
    (Filter.Eventually.and (hWo.mem_nhds haW) d7)
  have k3J (y : Qa ℝ (Fin 3)) (hy : y ∈ ball a ε) : y ∈ c.target :=
    hWt (hεW hy).1
  have hcq : ContinuousAt (fun z => c (q z)) x :=
    (contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞)).continuousAt.comp
      (aVd.continuousAt (hU.mem_nhds hx))
  have iJ : ∀ᶠ z in 𝓝 x, X0.value z ∈ ball a (ε / 2) := by
    filter_upwards [hcq.eventually (ball_mem_nhds a (half_pos hε))] with z hz
    rw [hX0 z]
    exact hz
  obtain ⟨η, hη, eql⟩ := Metric.mem_nhds_iff.mp
    (Filter.Eventually.and (ball_mem_nhds x hR0) iJ)
  let R := η / 16
  have hR : 0 < R := by dsimp only [R]; positivity
  have h8η : closedBall x (8 * R) ⊆ ball x η :=
    closedBall_subset_ball (by dsimp only [R]; linarith)
  have ooa : closedBall x (8 * R) ⊆ ball x R0 := fun z hz => (eql (h8η hz)).1
  have h8U : closedBall x (8 * R) ⊆ U := ooa.trans (ball_subset_closedBall.trans fJm)
  have jsQ := ball_subset_closedBall.trans ooa
  let X := restrict_map X0 jsQ
  have csw : MapsTo X.value (ball x (8 * R)) (ball a (ε / 2)) :=
    fun z hz => (eql (h8η (ball_subset_closedBall hz))).2
  have h5s (z : aW) (hz : z ∈ ball x (8 * R)) : X.value z ∈ ball a ε :=
    ball_subset_ball (by linarith) (csw hz)
  have hBψ (y : Qa ℝ (Fin 3)) (hy : y ∈ ball a ε) : e (c.symm y) = B y :=
    (aUp y (hεW hy).1).1.symm
  have aaL (i : Fin 2) : F.derivative i =ᵐ[volume.restrict (ball x (8 * R))]
      fun z => fderiv ℝ (e ∘ c.symm) (c (q z)) (X.derivative i z) :=
    ae_restrict_of_ae_restrict_of_subset jsQ (faP i)
  have tXG : (fun z => B (X.value z)) =ᵐ[volume.restrict (ball x (8 * R))]
      fun z => e (F.value z) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (ball_subset_closedBall.trans h8U) hq, ae_restrict_mem measurableSet_ball] with z hz hzs
    rw [← hBψ _ (h5s z hzs)]
    change e (c.symm (X0.value z)) = e (F.value z)
    rw [hX0 z, c.left_inv (bmh z (jsQ hzs)), hz]
  have tXH (i : Fin 2) : (fun z => fderiv ℝ B (X.value z) (X.derivative i z))
      =ᵐ[volume.restrict (ball x (8 * R))] F.derivative i := by
    filter_upwards [aaL i, ae_restrict_mem measurableSet_ball] with z hz hzs
    rw [(aUp _ (hεW (h5s z hzs)).1).2]
    change fderiv ℝ (e ∘ c.symm) (X0.value z) (X.derivative i z) = F.derivative i z
    rw [hX0 z]
    exact hz.symm
  have hpair (y : Qa ℝ (Fin 3)) (hy : y ∈ ball a ε)
      (v w : Qa ℝ (Fin 3)) :
      aTv g e (c.symm y) (fderiv ℝ B y v) (fderiv ℝ B y w) = gE.inner y v w := by
    have hψ : Qi (𝓡 3) (𝓡 3) c.symm y :=
      ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) (q x) (k3J y hy)).contMDiffAt
        (extChartAt_target_mem_nhds' (k3J y hy))).mdifferentiableAt (by simp)
    rw [(aUp y (hεW hy).1).2, tWK g e c.symm y
      (he.contMDiffAt.mdifferentiableAt (by simp)) hψ (hinj _) v w]
    exact ((hεW hy).2 v w).symm
  refine ⟨R, ε, hR, hε, h8U, gE, DE, X, hX0, ?_, csw, ?_, aaL, ?_⟩
  · intro z hz
    exact bmh z (jsQ hz)
  · intro y hy
    exact ⟨k3J y hy, (hεW hy).2⟩
  · intro V hV CV hCV φ hc hs
    exact tXa cqH g F hmin x hR
      ((closedBall_subset_closedBall (by linarith)).trans h8U)
      X c.symm B hB CB hCB a hε csw hBψ tXG tXH gE hpair V hV CV hCV φ hc hs
end PoincareMT.aLT
end
section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap
namespace PoincareMT.aLT
def dPt {N : ℕ} (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (X : aW → Qa ℝ (Fin N))
    (A : Fin 2 → aW → Qa ℝ (Fin N))
    (V : Qa ℝ (Fin N) → Qa ℝ (Fin N))
    (φ : 𝓢(aW, ℝ)) (z : aW) : ℝ :=
  ∑ i, ((1 / 2 : ℝ) * fderiv ℝ g.jd (X z) (φ z • V (X z)) (A i z) (A i z) +
    g.jd (X z)
      (φ z • fderiv ℝ V (X z) (A i z) +
        fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) • V (X z)) (A i z))
private theorem tYD {N : ℕ} {μ : Measure aW}
    (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (X A : aW → Qa ℝ (Fin N))
    (hX : AEStronglyMeasurable X μ) (hA : MemLp A 2 μ)
    {K : Set (Qa ℝ (Fin N))} (hK : Qq K) (hcap : ∀ᵐ z ∂μ, X z ∈ K) :
    Integrable (fun z => (1 / 2 : ℝ) * g.jd (X z) (A z) (A z)) μ := by
  have hG : Qc g.jd :=
    (contDiff_iff_contDiffAt.mpr g.afL).continuous
  have hpair : Qc (fun p : Qa ℝ (Fin N) × Qa ℝ (Fin N) =>
      g.jd p.1 p.2 p.2) :=
    ((hG.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := g.jd) hG.continuousOn
  have c7T := (memLp_two_iff_integrable_sq_norm hA.1).mp hA
  apply (c7T.const_mul ((1 / 2 : ℝ) * max C 0)).mono'
    ((hpair.comp_aestronglyMeasurable (hX.prodMk hA.1)).const_mul (1 / 2 : ℝ))
  filter_upwards [hcap] with z hz
  have hb := (g.jd (X z)).le_opNorm₂ (A z) (A z)
  have hCz : ‖g.jd (X z)‖ ≤ max C 0 := (hC _ hz).trans (le_max_left _ _)
  calc
    _ = (1 / 2 : ℝ) * ‖g.jd (X z) (A z) (A z)‖ := by simp [norm_mul]
    _ ≤ (1 / 2 : ℝ) * (max C 0 * ‖A z‖ * ‖A z‖) :=
      mul_le_mul_of_nonneg_left (hb.trans (by gcongr)) (by norm_num)
    _ = _ := by ring
set_option maxHeartbeats 2400000 in
theorem tYE {N : ℕ}
    (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (x : aW) {R : ℝ} (hR : 0 < R)
    (X : atO (fun y : Qa ℝ (Fin N) => y) (ball x (8 * R)))
    (a : Qa ℝ (Fin N)) {ε : ℝ} (hε : 0 < ε)
    (csw : MapsTo X.value (ball x (8 * R)) (ball a (ε / 2)))
    (V : Qa ℝ (Fin N) → Qa ℝ (Fin N))
    (hV : Qj ℝ 1 V) (CV : NNReal) (hCV : ∀ y, ‖fderiv ℝ V y‖ ≤ (CV : ℝ))
    (φ : 𝓢(aW, ℝ)) (hc : Qu φ) (hs : tsupport φ ⊆ ball x R) :
    IntegrableOn (dPt g X.value X.derivative V φ) (closedBall x (2 * R)) ∧
      Qn (fun t : ℝ => ∫ z in closedBall x (2 * R), csx g
        (bSw X.value V φ t) (aTj X.value X.derivative V φ t) z)
        (∫ z in closedBall x (2 * R), dPt g X.value X.derivative V φ z) 0 := by
  let K := closedBall x (2 * R)
  let μ := volume.restrict K
  let W := fun z => φ z • V (X.value z)
  let B := fun (i : Fin 2) z => φ z • fderiv ℝ V (X.value z) (X.derivative i z) +
    fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) • V (X.value z)
  have h28 : K ⊆ ball x (8 * R) := closedBall_subset_ball (by linarith)
  have h26 : K ⊆ ball x (6 * R) := closedBall_subset_ball (by linarith)
  have h68 : closedBall x (6 * R) ⊆ ball x (8 * R) := closedBall_subset_ball (by linarith)
  have hφ6 := hs.trans (ball_subset_ball (by linarith : R ≤ 6 * R))
  let Z1 := onK X isOpen_ball x (show 0 ≤ 6 * R by positivity)
    h68 V hV CV hCV φ hc hφ6 1
  have hXm := X.bmw K (isCompact_closedBall _ _) h28
  have hAm (i : Fin 2) := X.a0B i K (isCompact_closedBall _ _) h28
  have hWm : MemLp W 2 μ := by
    apply ((Z1.bmw K (isCompact_closedBall _ _) h26).sub hXm).ae_eq
    exact ae_of_all _ fun z => by
      change X.value z + (1 : ℝ) • W z - X.value z = W z
      simp only [one_smul, add_sub_cancel_left]
  have hBm (i : Fin 2) : MemLp (B i) 2 μ := by
    apply ((Z1.a0B i K (isCompact_closedBall _ _) h26).sub (hAm i)).ae_eq
    exact ae_of_all _ fun z => by
      change X.derivative i z + (1 : ℝ) • B i z - X.derivative i z = B i z
      simp only [one_smul, add_sub_cancel_left]
  obtain ⟨Cφ, hCφ⟩ := hc.exists_bound_of_continuous φ.continuous
  obtain ⟨CV0, tYI⟩ := (isCompact_closedBall a (ε / 2)).exists_bound_of_continuousOn
    hV.continuous.continuousOn
  let L := max Cφ 0 * max CV0 0
  have hL : 0 ≤ L := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have c9I : ∀ᵐ z ∂μ, ‖W z‖ ≤ L := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    rw [show W z = φ z • V (X.value z) from rfl, norm_smul]
    exact mul_le_mul ((hCφ z).trans (le_max_left _ _))
      ((tYI _ (ball_subset_closedBall (csw (h28 hz)))).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  obtain ⟨δ, hδ, hcap⟩ := k3m X.value V hV.continuous φ hc a hε csw
  have w7 : ∀ᵐ z ∂μ, ∀ t : ℝ, |t| < δ → X.value z + t • W z ∈ closedBall a ε := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz t ht
    exact ball_subset_closedBall (hcap t ht (h28 hz))
  let P := fun i z => (1 / 2 : ℝ) * fderiv ℝ g.jd (X.value z) (W z)
      (X.derivative i z) (X.derivative i z) +
    g.jd (X.value z) (B i z) (X.derivative i z)
  let E := fun (i : Fin 2) (t : ℝ) z => (1 / 2 : ℝ) *
    g.jd (X.value z + t • W z)
      (X.derivative i z + t • B i z) (X.derivative i z + t • B i z)
  have hi (i : Fin 2) : Integrable (P i) μ ∧
      Qn (fun t : ℝ => ∫ z, E i t z ∂μ) (∫ z, P i z ∂μ) 0 :=
    tYB g X.value W (X.derivative i) (B i) hXm.1 hWm.1
      (hAm i) (hBm i) hL hδ c9I (closedBall a ε) (isCompact_closedBall a ε) w7
  have hEi (i : Fin 2) (t : ℝ) (ht : |t| < δ) : Integrable (E i t) μ :=
    tYD g _ _ (hXm.1.add (hWm.1.const_smul t))
      ((hAm i).add ((hBm i).const_smul t)) (isCompact_closedBall a ε)
      (w7.mono (fun _ hz => hz t ht))
  have dmg : Integrable (fun z => ∑ i, P i z) μ :=
    integrable_finsetSum _ fun i _ => (hi i).1
  have dPq := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hi i).2)
  have h1T : (∑ i, ∫ z, P i z ∂μ) =
      ∫ z, dPt g X.value X.derivative V φ z ∂μ := by
    exact (integral_finsetSum _ fun i _ => (hi i).1).symm
  have heq : (fun t : ℝ => ∫ z, csx g
      (bSw X.value V φ t) (aTj X.value X.derivative V φ t) z ∂μ)
      =ᶠ[𝓝 0] fun t => ∑ i, ∫ z, E i t z ∂μ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht' : |t| < δ := by simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
    have hpoint : (fun z => csx g
        (bSw X.value V φ t) (aTj X.value X.derivative V φ t) z) =
        fun z => ∑ i, E i t z := by
      funext z
      change (1 / 2 : ℝ) * (∑ i, g.jd (X.value z + t • W z)
        (X.derivative i z + t • B i z) (X.derivative i z + t • B i z)) = _
      exact Finset.mul_sum _ _ _
    rw [hpoint, integral_finsetSum _ fun i _ => hEi i t ht']
  exact ⟨dmg, (dPq.congr_deriv h1T).congr_of_eventuallyEq heq⟩
end PoincareMT.aLT
end
end
section
open Set Metric Filter MeasureTheory
open scoped Topology
namespace PoincareMT.atO
open aqW
private theorem k3U {E : Type*} [PseudoMetricSpace E]
    {S : Set E} (hS : IsClosed S) (hS' : S.Nonempty) {a b : ℝ} (hab : a < b)
    {v : ℝ → E} (hv : Qh v (Icc a b))
    (hmem : ∀ᵐ t ∂volume.restrict (Icc a b), v t ∈ S) : MapsTo v (Icc a b) S := by
  have hzero : (fun t => infDist (v t) S) =ᵐ[volume.restrict (Icc a b)] fun _ => (0 : ℝ) :=
    hmem.mono (fun _ ht => infDist_zero_of_mem ht)
  have heq := Measure.eqOn_of_ae_eq hzero
    ((continuous_infDist_pt S).comp_continuousOn hv) continuousOn_const
    (closure_interior_Icc hab.ne).symm.subset
  intro t ht
  exact (hS.mem_iff_infDist_zero hS').mpr (heq ht)
theorem tXV {M : Type*} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {U : Set aW}
    (F : atO e U) (hU : IsOpen U) (he : IsClosed (range e))
    (x : aW) {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (hRU : closedBall x R ⊆ U) :
    ∀ᵐ r ∂volume.restrict (Icc ε R),
      MemLp (fun t => (-r * Real.sin t) • F.derivative 0 (ad2 x (r, t)) +
        (r * Real.cos t) • F.derivative 1 (ad2 x (r, t))) 2
          (volume.restrict (Icc (-Real.pi) Real.pi)) ∧
      ∃ v : ℝ → Qa ℝ (Fin N),
        Qh v (Icc (-Real.pi) Real.pi) ∧ v (-Real.pi) = v Real.pi ∧
        (v =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
          fun t => e (F.value (ad2 x (r, t)))) ∧
        MapsTo v (Icc (-Real.pi) Real.pi) (range e) ∧
        (∀ j, AbsolutelyContinuousOnInterval (fun t => v t j) (-Real.pi) Real.pi) ∧
        ∀ s ∈ Icc (-Real.pi) Real.pi, ∀ t ∈ Icc (-Real.pi) Real.pi,
          v t - v s = ∫ θ in s..t,
            (-r * Real.sin θ) • F.derivative 0 (ad2 x (r, θ)) +
              (r * Real.cos θ) • F.derivative 1 (ad2 x (r, θ)) := by
  have hπ : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  filter_upwards [ae_all_iff.mpr (fun j => F.tXr hU x hε hR hRU j)]
    with r hr
  choose v hv hvu hvp hvi using fun j => (hr j).2
  let V (t : ℝ) : Qa ℝ (Fin N) := WithLp.toLp 2 (fun j => v j t)
  let d (t : ℝ) := (-r * Real.sin t) • F.derivative 0 (ad2 x (r, t)) +
    (r * Real.cos t) • F.derivative 1 (ad2 x (r, t))
  have hm : MemLp d 2 (volume.restrict (Icc (-Real.pi) Real.pi)) := by
    apply MemLp.of_eval_piLp
    intro j
    exact (hr j).1
  have hcont : Qh V (Icc (-Real.pi) Real.pi) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr (fun j => by
        simpa only [uIcc_of_le hπ.le] using (hv j).continuousOn))
  have hAE : V =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
      fun t => e (F.value (ad2 x (r, t))) := by
    filter_upwards [ae_all_iff.mpr hvu] with t ht
    ext j
    exact ht j
  have hmaps : MapsTo V (Icc (-Real.pi) Real.pi) (range e) :=
    k3U he ⟨e (F.value x), ⟨F.value x, rfl⟩⟩ hπ hcont
      (hAE.mono (fun t ht => ht ▸ mem_range_self _))
  refine ⟨hm, V, hcont, ?_, hAE, hmaps, fun j => hv j, ?_⟩
  · ext j
    exact hvp j
  · intro s hs t ht
    have hdi : IntegrableOn d (Icc (-Real.pi) Real.pi) := hm.integrable (by norm_num)
    have hi : Qx d volume s t :=
      (hdi.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable
    ext j
    change v j t - v j s = (EuclideanSpace.proj j) (∫ θ in s..t, d θ)
    rw [← (EuclideanSpace.proj j).intervalIntegral_comp_comm hi]
    exact hvi j s hs t ht
end PoincareMT.atO
end
section
open Set Metric MeasureTheory Filter
open scoped Topology SchwartzMap
namespace PoincareMT.atO
open aqW
private theorem h5o {f g : aW → ℝ} (hfg : f =ᵐ[volume] g)
    (x : aW) {ε : ℝ} (R : ℝ) (hε : 0 < ε) :
    ∀ᵐ r ∂volume.restrict (Icc ε R),
      (fun t => f (ad2 x (r, t))) =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
        fun t => g (ad2 x (r, t)) := by
  have hp : ∀ᵐ p ∂(volume.restrict (Icc ε R)).prod
      (volume.restrict (Icc (-Real.pi) Real.pi)), f (ad2 x p) = g (ad2 x p) :=
    ae_of_ae_map (csr x).measurable.aemeasurable
      (ae_mono (eL8 x hε)
        (Measure.ae_smul_measure hfg (ENNReal.ofReal ε)⁻¹))
  exact Measure.ae_ae_of_ae_prod hp
theorem tW2 {M : Type*} {N : ℕ} {e : M → Qa ℝ (Fin N)}
    {U : Set aW} (F : atO e U) (hU : IsOpen U)
    (x : aW) {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (hRU : closedBall x R ⊆ U) :
    ∀ᵐ r ∂volume.restrict (Icc ε R),
      ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N),
        (∫ z in closedBall x r, F.derivative i z j * test z +
          e (F.value z) j * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
          r * ∫ θ in (-Real.pi)..Real.pi,
            e (F.value (ad2 x (r, θ))) j * test (ad2 x (r, θ)) *
              Proofs.lT.lO θ i := by
  obtain ⟨θ, hc, hs, hθ⟩ := eqh hU x hR hRU
  have hj (j : Fin N) : ∀ᵐ r ∂volume.restrict (Icc ε R),
      ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2),
        (∫ z in closedBall x r, F.derivative i z j * test z +
          e (F.value z) j * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
          r * ∫ t in (-Real.pi)..Real.pi,
            e (F.value (ad2 x (r, t))) j * test (ad2 x (r, t)) *
              Proofs.lT.lO t i := by
    obtain ⟨u, d, hu, hd, aaj⟩ := F.fJi j θ hc hs
    filter_upwards [tW3 u d aaj x R hε,
      h5o hu x R hε, ae_restrict_mem measurableSet_Icc]
      with r alh agL hrange
    have hball : closedBall x r ⊆ closedBall x R := closedBall_subset_closedBall hrange.2
    have tW4 (t : ℝ) : ad2 x (r, t) ∈ closedBall x R := by
      change dist (ad2 x (r, t)) x ≤ R
      rw [dist_eq_norm]
      simp only [ad2, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hε.le.trans hrange.1), Proofs.lT.amC, mul_one]
      exact hrange.2
    intro test i
    calc
      _ = ∫ z in closedBall x r, d i z * test z +
          u z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hu, ae_restrict_of_ae (hd i),
          ae_restrict_mem isClosed_closedBall.measurableSet] with z huz hdz hz
        rw [huz, hdz, (hθ z (hball hz)).2.1, (hθ z (hball hz)).2.2]
        simp only [one_mul, zero_apply, zero_mul, add_zero]
      _ = r * ∫ t in (-Real.pi)..Real.pi,
          u (ad2 x (r, t)) * test (ad2 x (r, t)) *
            Proofs.lT.lO t i := alh.2 test i
      _ = _ := by
        congr 1
        apply intervalIntegral.integral_congr_ae_restrict
        have hp : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
        rw [uIoc_of_le hp]
        have sO := ae_restrict_of_ae_restrict_of_subset
          Ioc_subset_Icc_self agL
        filter_upwards [sO] with t ht
        rw [ht, (hθ _ (tW4 t)).2.1, one_mul]
  filter_upwards [ae_all_iff.mpr hj] with r hr test i j
  exact hr j test i
end PoincareMT.atO
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Metric Complex
open scoped Topology
namespace PoincareMT
private def fJy : Circle ≃ₜ q9 where
  toFun z := ⟨orthonormalBasisOneI.repr z, by rw [LinearIsometryEquiv.norm_map, z.norm_coe]⟩
  invFun z := ⟨orthonormalBasisOneI.repr.symm z,
    mem_sphere_zero_iff_norm.mpr (by rw [LinearIsometryEquiv.norm_map, z.property])⟩
  left_inv z := Subtype.ext (orthonormalBasisOneI.repr.symm_apply_apply z)
  right_inv z := Subtype.ext (orthonormalBasisOneI.repr.apply_symm_apply z)
  continuous_toFun := (orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk
    (fun z => by
      change ‖orthonormalBasisOneI.repr (z : ℂ)‖ = 1
      rw [LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp z.property)
  continuous_invFun :=
    (orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).subtype_mk
    (fun z => mem_sphere_zero_iff_norm.mpr (by
      change ‖orthonormalBasisOneI.repr.symm (z : aW)‖ = 1
      rw [LinearIsometryEquiv.norm_map, z.property]))
def al7 (t : ℝ) : q9 :=
  ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩
private theorem gti (t : ℝ) :
    al7 t = fJy (Circle.exp t) := by
  apply Subtype.ext
  change Proofs.lT.lO t = orthonormalBasisOneI.repr (Circle.exp t : ℂ)
  ext i
  fin_cases i <;> simp [Proofs.lT.lO,
    Circle.coe_exp, Complex.exp_mul_I, orthonormalBasisOneI_repr_apply,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
theorem jr4 : IsOpenMap al7 := by
  have he : al7 = fJy ∘ Circle.exp := funext gti
  rw [he]
  exact fJy.isOpenMap.comp isLocalHomeomorph_circleExp.isOpenMap
theorem dzI :
    Qc al7 ∧ Function.Surjective al7 := by
  have he : al7 = fJy ∘ Circle.exp := funext gti
  rw [he]
  refine ⟨fJy.continuous.comp Circle.exp.continuous, ?_⟩
  intro z
  refine ⟨Complex.arg (fJy.symm z), ?_⟩
  simp only [Function.comp_apply, Circle.exp_arg, Homeomorph.apply_symm_apply]
def cah (r : ℝ) : ℝ := Real.pi - 2 * aUq r
theorem js7 {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    0 < cah r ∧ cah r < Real.pi := by
  have h0 := Real.arccos_pos.mpr (show r / 2 < 1 by linarith)
  have h1 := Real.arccos_lt_pi_div_two.mpr (show 0 < r / 2 by positivity)
  dsimp only [cah, aUq]
  constructor <;> linarith
theorem t0o : Monotone cah := by
  intro r s hrs
  have h := Real.arccos_le_arccos (show r / 2 ≤ s / 2 by linarith)
  dsimp only [cah, aUq]
  linarith
theorem t0n (θ : ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    let d := cah r
    let s := fun t => al7 (θ + Real.pi + t)
    Continuous s ∧ InjOn s (Icc (-d) d) ∧
      s (-d) = al7 (θ + 2 * aUq r) ∧
      s d = al7 (θ - 2 * aUq r) := by
  dsimp only
  refine ⟨dzI.1.comp
    (continuous_const.add continuous_id), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    change al7 (θ + Real.pi + x) = al7 (θ + Real.pi + y) at hxy
    have hi := Circle.exp_injOn_Icc (a := θ + Real.pi - cah r)
      (b := θ + Real.pi + cah r)
      (by linarith [(js7 hr hr1).2])
    rw [gti, gti] at hxy
    have he := hi (show θ + Real.pi + x ∈ Icc
        (θ + Real.pi - cah r)
        (θ + Real.pi + cah r) by constructor <;> linarith [hx.1, hx.2])
      (show θ + Real.pi + y ∈ Icc
        (θ + Real.pi - cah r)
        (θ + Real.pi + cah r) by constructor <;> linarith [hy.1, hy.2])
      (fJy.injective hxy)
    linarith
  · congr 1
    dsimp only [cah]
    ring
  · have he : θ + Real.pi + cah r =
        (θ - 2 * aUq r) + 2 * Real.pi := by
      dsimp only [cah]
      ring
    rw [he, gti, gti, Circle.exp_add_two_pi]
theorem oo5 (θ : ℝ) {r t : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : t ∈ Icc (-cah r) (cah r)) :
    dist (al7 (θ + Real.pi + t)) (al7 (θ + Real.pi)) ≤ r := by
  have hcenter : Proofs.lT.lO (θ + Real.pi) =
      bAc (θ + Real.pi) (Proofs.lT.lO 0) := by
    rw [gth, add_zero]
  change dist (Proofs.lT.lO (θ + Real.pi + t))
    (Proofs.lT.lO (θ + Real.pi)) ≤ r
  rw [← gth, hcenter, LinearIsometryEquiv.dist_map, dist_eq_norm]
  have t03 := (js7 hr hr1).2.le
  have hct := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) t03 (abs_le.mpr ht)
  have hcos : Real.cos (cah r) = 1 - r ^ 2 / 2 := by
    rw [cah, Real.cos_pi_sub, Real.cos_two_mul,
      show Real.cos (aUq r) = r / 2 from Real.cos_arccos (by linarith) (by linarith)]
    ring
  rw [Real.cos_abs, hcos] at hct
  apply (sq_le_sq₀ (norm_nonneg _) hr.le).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Proofs.lT.lO,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_zero,
    Real.sin_zero, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq t]
end PoincareMT
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal
namespace PoincareMT
private theorem t0C (φ : aW → aW)
    (hφ : Qj ℝ 1 φ)
    (T : Lp ℝ 2 (volume.restrict n7) →L[ℝ] Lp ℝ 2 (volume.restrict n7))
    (hT : ∀ u, T u =ᵐ[volume.restrict n7] fun z => u (φ z)) :
    ∃ R : Fin 2 → (Fin 2 → Lp ℝ 2 (volume.restrict n7)) →L[ℝ]
        Lp ℝ 2 (volume.restrict n7),
      ∀ i d, R i d =ᵐ[volume.restrict n7] fun z =>
        ∑ j : Fin 2, (fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)) j * d j (φ z) := by
  let a (i j : Fin 2) (z : aW) :=
    (fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)) j
  have ha (i j : Fin 2) : Qc (a i j) :=
    (EuclideanSpace.proj j).continuous.comp
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hex (i j : Fin 2) : ∃ C : ℝ, ∀ z ∈ n7, ‖a i j z‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : aW) 1).bddAbove_image
      (ha i j).norm.continuousOn
    exact ⟨C, fun z hz => hC ⟨z, hz, rfl⟩⟩
  choose C hC using hex
  let A (i j : Fin 2) (z : aW) := a i j z • ContinuousLinearMap.id ℝ ℝ
  have hA (i j : Fin 2) : AEStronglyMeasurable (A i j) (volume.restrict n7) :=
    ((ha i j).smul continuous_const).aestronglyMeasurable
  have hbound (i j : Fin 2) : ∀ᵐ z ∂volume.restrict n7, ‖A i j z‖ ≤ C i j := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    simpa only [A, norm_smul, ContinuousLinearMap.norm_id, mul_one] using hC i j z hz
  let L (i j : Fin 2) := Lp.bs1 (A i j) (hA i j) (C i j) (hbound i j)
  let R (i : Fin 2) : (Fin 2 → Lp ℝ 2 (volume.restrict n7)) →L[ℝ]
      Lp ℝ 2 (volume.restrict n7) :=
    ((L i 0).comp T).comp (ContinuousLinearMap.proj 0) +
      ((L i 1).comp T).comp (ContinuousLinearMap.proj 1)
  refine ⟨R, ?_⟩
  intro i d
  filter_upwards [Lp.coeFn_add (L i 0 (T (d 0))) (L i 1 (T (d 1))),
    Lp.c9F (A i 0) (hA i 0) (C i 0) (hbound i 0) (T (d 0)),
    Lp.c9F (A i 1) (hA i 1) (C i 1) (hbound i 1) (T (d 1)),
    hT (d 0), hT (d 1)] with z hz h0 h1 ht0 ht1
  change (L i 0 (T (d 0)) + L i 1 (T (d 1)) : Lp ℝ 2 _) z = _
  rw [hz]
  change L i 0 (T (d 0)) z + L i 1 (T (d 1)) z = _
  rw [h0, h1]
  simp only [A, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, ht0, ht1, Fin.sum_univ_two, a]
private theorem t0D (f : aW → ℝ) (hf : Qj ℝ 1 f)
    (φ : aW → aW) (hφ : Qj ℝ 1 φ) (z : aW) (i : Fin 2) :
    fderiv ℝ (f ∘ φ) z (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      ∑ j : Fin 2, (fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)) j *
        fderiv ℝ f (φ z) (EuclideanSpace.basisFun (Fin 2) ℝ j) := by
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  let v := fderiv ℝ φ z (B i)
  have hv : v = v 0 • B 0 + v 1 • B 1 := by
    ext j
    fin_cases j <;> simp [B, EuclideanSpace.basisFun_apply]
  rw [fderiv_comp z (hf.differentiable one_ne_zero (φ z))
    (hφ.differentiable one_ne_zero z)]
  change fderiv ℝ f (φ z) v = _
  rw [hv, map_add, map_smul, map_smul]
  simp only [Fin.sum_univ_two, smul_eq_mul, v, B]
private theorem t0E (f : aW → ℝ) (hf : Qj ℝ 1 f)
    (u : Lp ℝ 2 (volume.restrict n7))
    (d : Fin 2 → Lp ℝ 2 (volume.restrict n7))
    (b : Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi)))
    (hu : u =ᵐ[volume.restrict n7] f)
    (hd : ∀ i, d i =ᵐ[volume.restrict n7]
      fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (hb : b =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
      fun t => f (Proofs.lT.lO t)) : bvq u d b := by
  have hfa := (Lp.memLp u).ae_eq hu
  have hfd (i : Fin 2) := (Lp.memLp (d i)).ae_eq (hd i)
  have hfb := (Lp.memLp b).ae_eq hb
  have hu' : hfa.toLp f = u := Lp.ext (hfa.coeFn_toLp.trans hu.symm)
  have hd' : (fun i => (hfd i).toLp
      (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i))) = d := by
    funext i
    exact Lp.ext ((hfd i).coeFn_toLp.trans (hd i).symm)
  have hb' : hfb.toLp (fun t => f (Proofs.lT.lO t)) = b :=
    Lp.ext (hfb.coeFn_toLp.trans hb.symm)
  have h := js1 f hf hfa hfd hfb
  rwa [hu', hd', hb'] at h
theorem t0F (φ ψ : aW → aW)
    (hφ : Qj ℝ 1 φ) (hψ : ∀ z ∈ n7, Qt ℝ 1 ψ z)
    (clq : MapsTo φ n7 n7)
    (cQi : MapsTo ψ n7 n7)
    (cHq : ∀ z, ‖z‖ = 1 → ‖φ z‖ = 1)
    (c9J : ∀ z, ‖z‖ = 1 → ‖ψ z‖ = 1)
    (hleft : ∀ z ∈ n7, ψ (φ z) = z)
    (hright : ∀ z ∈ n7, φ (ψ z) = z)
    {u : Lp ℝ 2 (volume.restrict n7)}
    {d : Fin 2 → Lp ℝ 2 (volume.restrict n7)}
    {b : Lp ℝ 2 aER}
    (htrace : bvq u d (a5q b)) :
    ∃ (U : Lp ℝ 2 (volume.restrict n7))
      (D : Fin 2 → Lp ℝ 2 (volume.restrict n7))
      (B : Lp ℝ 2 aER),
      U =ᵐ[volume.restrict n7] (fun z => u (φ z)) ∧
      (∀ i, D i =ᵐ[volume.restrict n7] fun z =>
        ∑ j : Fin 2, (fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)) j * d j (φ z)) ∧
      B =ᵐ[aER] (fun z => b (φ z)) ∧
      bvq U D (a5q B) := by
  obtain ⟨Cd, hCd, hdom⟩ := oo8 φ ψ (fun _ _ => hφ.contDiffAt)
    hψ clq cQi hleft hright
  obtain ⟨Cb, hCb, c9M⟩ := k4h φ ψ hφ.continuous hψ
    cHq c9J hleft hright
  let T : Lp ℝ 2 (volume.restrict n7) →L[ℝ]
      Lp ℝ 2 (volume.restrict n7) :=
    bg2.b98 φ hφ.continuous.measurable.aemeasurable hCd hdom
  let S : Lp ℝ 2 aER →L[ℝ] Lp ℝ 2 aER :=
    bg2.b98 φ hφ.continuous.measurable.aemeasurable hCb c9M
  have hT (v : Lp ℝ 2 (volume.restrict n7)) :
      T v =ᵐ[volume.restrict n7] fun z => v (φ z) :=
    bg2.c9E _ _ _ _ v
  have hS (v : Lp ℝ 2 aER) :
      S v =ᵐ[aER] fun z => v (φ z) :=
    bg2.c9E _ _ _ _ v
  have hpull {P : aW → Prop} (hP : ∀ᵐ z ∂volume.restrict n7, P z) :
      ∀ᵐ z ∂volume.restrict n7, P (φ z) :=
    ae_of_ae_map hφ.continuous.measurable.aemeasurable
      (ae_mono hdom (Measure.ae_smul_measure hP Cd))
  have k4i {P : aW → Prop} (hP : ∀ᵐ z ∂aER, P z) :
      ∀ᵐ z ∂aER, P (φ z) :=
    ae_of_ae_map hφ.continuous.measurable.aemeasurable
      (ae_mono c9M (Measure.ae_smul_measure hP Cb))
  obtain ⟨R, hR⟩ := t0C φ hφ T hT
  refine ⟨T u, fun i => R i d, S b, hT u, fun i => hR i d, hS b, ?_⟩
  obtain ⟨f, A, B, C, hf, hA, hB, hC, a0q, a7x, fdT⟩ :=
    js2 htrace
  have hTA (n : ℕ) : T (A n) =ᵐ[volume.restrict n7] f n ∘ φ :=
    (hT (A n)).trans (hpull (hA n))
  have hRB (n : ℕ) (i : Fin 2) : R i (B n) =ᵐ[volume.restrict n7]
      fun z => fderiv ℝ (f n ∘ φ) z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    filter_upwards [hR i (B n), hpull (hB n 0), hpull (hB n 1)] with z hz h0 h1
    rw [hz, t0D (f n) ((hf n).of_le (by simp)) φ hφ z i]
    simp only [Fin.sum_univ_two, h0, h1]
  have hSC (n : ℕ) : S (C n) =ᵐ[aER] f n ∘ φ :=
    (hS (C n)).trans (k4i (hC n))
  have hPC (n : ℕ) : a5q (S (C n)) =ᵐ[
      volume.restrict (Icc (-Real.pi) Real.pi)]
        fun t => f n (φ (Proofs.lT.lO t)) :=
    (d6a (S (C n))).trans
      (ae_of_ae_map Proofs.lT.aDi.continuous.measurable.aemeasurable (hSC n))
  have eMh (n : ℕ) : bvq (T (A n)) (fun i => R i (B n))
      (a5q (S (C n))) :=
    t0E (f n ∘ φ) (((hf n).of_le (by simp)).comp hφ)
      _ _ _ (hTA n) (hRB n) (hPC n)
  have t0G : Tendsto B atTop (𝓝 d) := tendsto_pi_nhds.mpr a7x
  have dPm (i : Fin 2) : Tendsto (fun n => R i (B n)) atTop (𝓝 (R i d)) :=
    ((R i).continuous.tendsto d).comp t0G
  exact h5C eMh ((T.continuous.tendsto u).comp a0q)
    (fun i v => (dPm i).inner tendsto_const_nhds)
    ((a5q.continuous.tendsto (S b)).comp
      ((S.continuous.tendsto b).comp fdT))
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
theorem tWp (aoN : aLi.{u})
    (compact : Qq (Set.univ : Set M)) (V : cln F)
    (C : bmm V.flow.geometry Gamma zeta)
    {circumference : ℝ} (h : 0 < circumference) (hlt : circumference < 1)
    (z : abk) (q : Set.Icc a b) {s t : ℝ}
    (has : a < s) (hst : s ≤ t) (htb : t < b) :
    |als (F.metric q) ((C.solutions circumference h).projected
        ⟨t, has.le.trans hst, htb.le⟩ z) -
      als (F.metric q) ((C.solutions circumference h).projected
        ⟨s, has.le, hst.trans htb.le⟩ z)| ≤
      Real.exp ((2 * V.flow.geometry.K2) * (b - a)) *
        d53 C * (t - s) := by
  let P := V.flow.geometry.product circumference h
  let S := C.solutions circumference h
  let A := gsZ (P.flow.metric q) (S.shrinking z) has hst htb
  let st : Set.Icc a b := ⟨s, has.le, hst.trans htb.le⟩
  let tt : Set.Icc a b := ⟨t, has.le.trans hst, htb.le⟩
  obtain ⟨data⟩ := onx aoN (F.metric q) (F.connection q)
    compact (S.projected st) (S.hOl st) z
  obtain ⟨D⟩ := data.nonempty
  have gluing := V.disks circumference h q q.2
    (fun x => S.curve z x s) (fun x => S.curve z x t) A
    (S.projected st z) (S.projected tt z) (S.fHl st z) (S.fHl tt z)
  obtain ⟨_, _, hdiff⟩ := onr
    (V.flow.projection circumference h q q.2) gluing D
  exact hdiff.trans (tVY C h hlt z has hst htb q.2)
theorem tWb (ag7 : aVC.{u})
    (aoN : aLi.{u}) (compact : Qq (Set.univ : Set M))
    (V : cln F)
    (C : bmm V.flow.geometry Gamma zeta) (hab : a < b)
    {circumference : ℝ} (h : 0 < circumference) (hlt : circumference < 1)
    (z : abk) (q s t : Set.Icc a b) :
    |als (F.metric q) ((C.solutions circumference h).projected t z) -
      als (F.metric q) ((C.solutions circumference h).projected s z)| ≤
      Real.exp ((2 * V.flow.geometry.K2) * (b - a)) *
        d53 C * |(t : ℝ) - s| := by
  let S := C.solutions circumference h
  let c : ContinuousMap (Set.Icc a b) (yW (M := M)) :=
    ⟨fun r => S.projected r z,
      S.joG.comp (continuous_id.prodMk continuous_const)⟩
  have aeW := tWc ag7 (F.metric q) compact hab c
    (fun r => S.hOl r z)
  exact M65.tWq hab (fun r => als (F.metric q) (c r))
    aeW (fun r v hr hv hrv =>
      tWp aoN compact V C h hlt z q hr.1 hrv hv.2) s t
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
open Proofs.lT
theorem oem
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
    {a b : ℝ} (F : bY 3 M (Icc a b))
    (hcompact : IsCompact (univ : Set M))
    {Gamma : C(abk, yW (M := M))} {zeta : ℝ}
    (A : cGY F Gamma zeta) {circumference : ℝ}
    (P : oY.ac5 F circumference)
    {ι : Type v} [Fintype ι]
    {e : P.charts.Point → EuclideanSpace ℝ ι}
    (he : ContMDiff (𝓡 (3 + 1)) 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ e) :
    let gamma : abk → ℝ → P.charts.Point :=
      fun z => aOo P (qo (A.family z))
    Continuous (fun z : abk × ℝ => e (gamma z.1 z.2)) ∧
      Continuous (fun z : abk × ℝ =>
        deriv (fun y => e (gamma z.1 y)) z.2) ∧
      Continuous (fun z : abk × ℝ =>
        deriv (deriv (fun y => e (gamma z.1 y))) z.2) := by
  classical
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let z0 : abk := ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩
  let : Nonempty M := ⟨qo (A.family z0) 0⟩
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hne⟩ := F.nontrivial
    by_contra! h
    apply hne
    linarith [hs.1, hs.2, ht.1, ht.2]
  obtain ⟨N, i, hi, tCQ, tCR⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨U, rho, hU, hiU, jD, d49, _hmin, _hunique⟩ :=
    czj i tCQ hi tCR
  let V := EuclideanSpace ℝ (Fin N)
  let W := EuclideanSpace ℝ ι
  let f : abk → ℝ → V := fun z x => i (qo (A.family z) x)
  let gamma : abk → ℝ → P.charts.Point :=
    fun z => aOo P (qo (A.family z))
  have lX : Continuous (fun x : ℝ =>
      (⟨lO x, amC x⟩ : q9)) :=
    aDi.continuous.subtype_mk _
  have hbase : Continuous (fun z : abk × ℝ =>
      qo (A.family z.1) z.2) := by
    apply ((d3m (M := M)).comp
      ((A.family.continuous.comp continuous_fst).prodMk
        (lX.comp continuous_snd))).congr
    intro z
    exact ((A.family z.1).boundary ⟨lO z.2, amC z.2⟩).symm
  obtain ⟨oD, hf0, hf1, hf2⟩ :=
    oeo F ⟨le_rfl, hab.le⟩
      (fun z => qo (A.family z)) hbase
      A.gqL A.gqM
      (fun z => (A.dOn z).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hi hU hiU jD d49
  let D : Set (V × ℝ) := U ×ˢ univ
  have hD : IsOpen D := hU.prod isOpen_univ
  let dQ : V × ℝ → W := fun y =>
    e (rho y.1, P.circle.quotient (circumference * y.2 / c9))
  have aaV : ContDiffOn ℝ ∞ dQ D := by
    let := P.charts.chartedSpace
    let := P.circle.chartedSpace
    have hfst : ContMDiff 𝓘(ℝ, V × ℝ) 𝓘(ℝ, V) ∞
        (Prod.fst : V × ℝ → V) := contDiff_fst.contMDiff
    have kW1 : ContMDiffOn 𝓘(ℝ, V × ℝ) (𝓡 3) ∞ (fun y => rho y.1) D :=
      jD.comp hfst.contMDiffOn (fun _ hy => hy.1)
    have aj7 : ContMDiff 𝓘(ℝ, V × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun y : V × ℝ => circumference * y.2 / c9) :=
      contMDiff_iff_contDiff.mpr ((contDiff_const.mul contDiff_snd).div_const _)
    have r7 : ContMDiffOn 𝓘(ℝ, V × ℝ) (𝓡 (3 + 1)) ∞
        (fun y : V × ℝ =>
          (rho y.1, P.circle.quotient (circumference * y.2 / c9))) D :=
      P.charts.bvg.comp_contMDiffOn
        (kW1.prodMk (P.circle.cr3.comp aj7).contMDiffOn)
    exact (he.comp_contMDiffOn r7).contDiffOn
  let r : abk → ℝ → V × ℝ := fun z x => (f z x, x)
  let p : abk → ℝ → V × ℝ := fun z x => (deriv (f z) x, 1)
  let q : abk → ℝ → V × ℝ := fun z x => (deriv (deriv (f z)) x, 0)
  have hrep (z : abk) (x : ℝ) : e (gamma z x) = dQ (r z x) := by
    dsimp only [dQ, r, f, gamma, aOo]
    rw [d49]
  have hmem (z : abk × ℝ) : r z.1 z.2 ∈ D :=
    ⟨hiU (mem_range_self _), mem_univ _⟩
  have hr : Continuous (fun z : abk × ℝ => r z.1 z.2) :=
    hf0.prodMk continuous_snd
  have hp : Continuous (fun z : abk × ℝ => p z.1 z.2) :=
    hf1.prodMk continuous_const
  have hq : Continuous (fun z : abk × ℝ => q z.1 z.2) :=
    hf2.prodMk continuous_const
  have hrd (z : abk) (x : ℝ) : HasDerivAt (r z) (p z x) x :=
    (((oD z).differentiable (by norm_num) x).hasDerivAt).prodMk (hasDerivAt_id x)
  have hpd (z : abk) (x : ℝ) : HasDerivAt (p z) (q z x) x :=
    ((((oD z).deriv' (n := 1)).differentiable (by norm_num) x).hasDerivAt).prodMk
      (hasDerivAt_const x (1 : ℝ))
  have fcE := aaV.fderiv_of_isOpen hD (m := ∞) (by simp)
  have tCS := fcE.fderiv_of_isOpen hD (m := ∞) (by simp)
  have fO (z : abk) (x : ℝ) :
      deriv (fun y => e (gamma z y)) x = fderiv ℝ dQ (r z x) (p z x) := by
    rw [show (fun y => e (gamma z y)) = dQ ∘ r z from funext (hrep z)]
    exact (((aaV.contDiffAt (hD.mem_nhds (hmem (z, x)))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt x (hrd z x)).deriv
  have kJ (z : abk) (x : ℝ) :
      deriv (deriv (fun y => e (gamma z y))) x =
        fderiv ℝ (fderiv ℝ dQ) (r z x) (p z x) (p z x) +
          fderiv ℝ dQ (r z x) (q z x) := by
    rw [show deriv (fun y => e (gamma z y)) =
      (fun y => fderiv ℝ dQ (r z y) (p z y)) from funext (fO z)]
    have hd : HasDerivAt (fun y => fderiv ℝ dQ (r z y))
        (fderiv ℝ (fderiv ℝ dQ) (r z x) (p z x)) x :=
      (((fcE.contDiffAt (hD.mem_nhds (hmem (z, x)))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt x (hrd z x))
    exact (hd.clm_apply (hpd z x)).deriv
  have dlG : Continuous (fun z : abk × ℝ => fderiv ℝ dQ (r z.1 z.2)) :=
    fcE.continuousOn.comp_continuous hr hmem
  have tCT : Continuous
      (fun z : abk × ℝ => fderiv ℝ (fderiv ℝ dQ) (r z.1 z.2)) :=
    tCS.continuousOn.comp_continuous hr hmem
  exact ⟨(aaV.continuousOn.comp_continuous hr hmem).congr (fun z => (hrep z.1 z.2).symm),
    (dlG.clm_apply hp).congr (fun z => (fO z.1 z.2).symm),
    (((tCT.clm_apply hp).clm_apply hp).add (dlG.clm_apply hq)).congr
      (fun z => (kJ z.1 z.2).symm)⟩
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff
namespace PoincareMT
variable {M : Type*} [Qb M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
  {Gamma : ContinuousMap abk (yW (M := M))}
  {zeta circumference : ℝ}
theorem cGY.tC2 (A : cGY F Gamma zeta)
    (P : oY.ac5 F circumference) (z : abk) :
    aik P.flow (fun x _ => aOo P (qo (A.family z)) x) a ≤
      cr1 (F.metric a) Gamma + circumference := by
  have uj : ayZ (F.metric a) (A.family z) ≤
      ayZ (F.metric a) (Gamma z) := sub_nonneg.mp (A.gqN z).1
  have hsup := (joX (F.metric a) Gamma).2.2.2 z
  apply (u9.oel P ((A.dOn z).of_le (by simp)) a).trans
  change ayZ (F.metric a) (A.family z) + circumference ≤ _
  exact add_le_add (uj.trans hsup) le_rfl
theorem cGY.tC3
    (A : cGY F Gamma zeta) (P : oY.ac5 F circumference)
    (z : abk) :
    aDk P.flow
      (fun x _ => aOo P (qo (A.family z)) x) a ≤
        (A.count : ℝ) * Real.pi := by
  have heq : qo (A.family z) = aZx (A.polygon z) :=
    funext (A.eK4 z)
  rw [heq]
  exact oep P a (A.polygon z) A.gqK
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u v w
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {Z : Type w} [Qb Z] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tB1
    (F : bY n M (Icc a b))
    (tau : Z → ℝ) (kB : Qc tau)
    (htime : ∀ z, tau z ∈ Icc a b)
    (gamma : Z → ℝ → M)
    (kN : Qc (fun z : Z × ℝ => gamma z.1 z.2))
    (fO : Qc (fun z : Z × ℝ =>
      bsK (n := n) (gamma z.1) z.2))
    (kJ : Qc (fun z : Z × ℝ =>
      dOm (F.connection (tau z.1)) (gamma z.1) z.2))
    (hC2 : ∀ z, Qr 𝓘(ℝ, ℝ) (𝓡 n) 2 (gamma z))
    {e : M → W} (he : Qr (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qo 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    (hρe : ∀ p, ρ (e p) = p) :
    (∀ z, Qj ℝ 2 (fun x => e (gamma z x))) ∧
    Qc (fun z : Z × ℝ => e (gamma z.1 z.2)) ∧
    Qc (fun z : Z × ℝ =>
      deriv (fun y => e (gamma z.1 y)) z.2) ∧
    Qc (fun z : Z × ℝ =>
      deriv (deriv (fun y => e (gamma z.1 y))) z.2) := by
  have oD (z : Z) : Qj ℝ 2 (fun x => e (gamma z x)) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp (hC2 z)).contDiff
  have hderiv (z : Z) (x : ℝ) : Qn (fun y => e (gamma z y))
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma z x)
        (jV (n := n) (gamma z) x) : W) x := by
    have hchain : fderiv ℝ (fun y => e (gamma z y)) x =
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma z x)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (gamma z) x) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp x (he.mdifferentiable (by simp)).mdifferentiableAt
        ((hC2 z x).mdifferentiableAt (by norm_num))
    exact ((oD z).differentiable (by norm_num) x).hasDerivAt.congr_deriv
      (congrArg (fun L : ℝ →L[ℝ] W => L 1) hchain)
  have hpush : Qc (fun p : Qv (𝓡 n) M =>
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e p.1 p.2 : W)) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := ∞) W 𝓘(ℝ, W)).continuous.comp
      (he.continuous_tangentMap (by simp))
  have hzero : Qc (fun z : Z × ℝ => e (gamma z.1 z.2)) :=
    he.continuous.comp kN
  have fHr : Qc
      (fun z : Z × ℝ => deriv (fun y => e (gamma z.1 y)) z.2) :=
    (hpush.comp fO).congr (fun z => (hderiv z.1 z.2).deriv.symm)
  have hacc : Qc (fun z : Z × ℝ =>
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma z.1 z.2)
        (adf (F.connection (tau z.1)) (gamma z.1)
          (fun y => jV (n := n) (gamma z.1) y) z.2) : W)) :=
    hpush.comp kJ
  have hB : Qh
      (fun z : (ℝ × W) × W =>
        (auE (F.connection z.1.1) e (ρ z.1.2)
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2)
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2) : W))
      ((Icc a b ×ˢ U) ×ˢ univ) :=
    (fHs F he hU hρ).continuousOn
  let bIc : Z × ℝ → (ℝ × W) × W := fun z =>
    ((tau z.1, e (gamma z.1 z.2)), deriv (fun y => e (gamma z.1 y)) z.2)
  have anc : Qc bIc :=
    ((kB.comp continuous_fst).prodMk hzero).prodMk fHr
  have hmem (z : Z × ℝ) : bIc z ∈ ((Icc a b ×ˢ U) ×ˢ univ) :=
    ⟨⟨htime z.1, heU (mem_range_self _)⟩, mem_univ _⟩
  have dyZ := hB.comp_continuous (f := bIc) anc hmem
  have hleft := (boq he hU heU hρ hρe).2.2
  have dxC : Qc (fun z : Z × ℝ =>
      (auE (F.connection (tau z.1)) e (gamma z.1 z.2)
        (jV (n := n) (gamma z.1) z.2)
        (jV (n := n) (gamma z.1) z.2) : W)) := by
    apply dyZ.congr
    intro z
    change auE (F.connection (tau z.1)) e (ρ (e (gamma z.1 z.2)))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e (gamma z.1 z.2))
        (deriv (fun y => e (gamma z.1 y)) z.2))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e (gamma z.1 z.2))
        (deriv (fun y => e (gamma z.1 y)) z.2)) = _
    rw [(hderiv z.1 z.2).deriv]
    erw [hleft (gamma z.1 z.2) (jV (n := n) (gamma z.1) z.2),
      hρe (gamma z.1 z.2)]
  refine ⟨oD, hzero, fHr, ?_⟩
  exact (dxC.add hacc).congr (fun z =>
    (gqT
      (F.connection (tau z.1)) he (hC2 z.1) z.2).symm)
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tNo
    (F : bY n M (Icc a b)) (c : ℝ -> ℝ -> M)
    (hc : aeE F c) (m : Nat)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ L)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (a6x : ∀ i, i < m ->
      (F.metric t).cV (c x t) (abb F c i t x) ≤ L)
    (hRm : ∀ d, d ≤ m -> ∀ v : Fin (4 + d) -> TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) ->
        |(F.connection t).aaC
          (F.connection t).wX d (c x t) v| ≤ K)
    (m5 : ∀ d, d ≤ m + 1 -> ∀ v : Fin (2 + d) -> TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) ->
        |(F.connection t).aaC
          (F.connection t).v9 d (c x t) v| ≤ K)
    (Z : (y : ℝ) -> TangentSpace (𝓡 n) (c y t)) :
    let D := F.connection t
    let w := (F.metric t).cV (c x t) (abb F c m t x)
    |bfm F c D.wX
        (cfB m) t Z x +
      bfm F c D.v9
        (cfC m) t Z x| ≤
      (cZA m : ℝ) * K * L ^ (m + 3) * (1 + w) *
        (F.metric t).cV (c x t) (Z x) := by
  classical
  let D := F.connection t
  let V : Nat -> TangentSpace (𝓡 n) (c x t) := fun i =>
    match i with
    | 0 => afv F c t x
    | r + 1 => abb F c r t x
  let N := fun i => (F.metric t).cV (c x t) (V i)
  let w := N (m + 1)
  let z := (F.metric t).cV (c x t) (Z x)
  let C := K * L ^ (m + 3) * (1 + w) * z
  have hN (i : Nat) : 0 ≤ N i := Real.sqrt_nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have c9f : N 0 = 1 := bxQ F c hc (Ioo_subset_Icc_self ht) x
  have epY (i : Nat) (hi : i ≤ m) : N i ≤ L := by
    cases i with
    | zero => exact c9f.le.trans hL
    | succ i => exact a6x i (by omega)
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have hpow : 1 ≤ L ^ (m + 3) := by
    simpa only [pow_zero] using pow_le_pow_right₀ hL (Nat.zero_le (m + 3))
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (mul_nonneg hK (pow_nonneg hL0 _))
      (add_nonneg zero_le_one (hN (m + 1)))) hz
  have hprod {k : Nat} (s : Finset (Fin k)) (f : Fin k -> Nat)
      (aiL : ∑ i ∈ s, f i ≤ m + 1) (hcard : s.card ≤ m + 3) :
      ∏ i ∈ s, N (f i) ≤ L ^ (m + 3) * (1 + w) := by
    by_cases hex : ∃ i ∈ s, f i = m + 1
    · obtain ⟨i, hi, hfi⟩ := hex
      have hsum := Finset.sum_erase_add s f hi
      have hzero (j : Fin k) (hj : j ∈ s.erase i) : f j = 0 := by
        have hle := Finset.single_le_sum (fun r _ => Nat.zero_le (f r)) hj
        omega
      have hrest : ∏ j ∈ s.erase i, N (f j) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        rw [hzero j hj, c9f]
      rw [← Finset.prod_erase_mul s (fun j => N (f j)) hi, hrest, one_mul, hfi]
      change w ≤ _
      have hw := hN (m + 1)
      change 0 ≤ w at hw
      nlinarith only [hpow, hw]
    · have cQ (i : Fin k) (hi : i ∈ s) : f i ≤ m := by
        have hle := Finset.single_le_sum (fun r _ => Nat.zero_le (f r)) hi
        have hne : f i ≠ m + 1 := fun h => hex ⟨i, hi, h⟩
        omega
      have hp := Finset.prod_le_prod (fun i _ => hN (f i))
        (fun i hi => epY (f i) (cQ i hi))
      have hp' : ∏ i ∈ s, N (f i) ≤ L ^ (m + 3) := by
        exact (hp.trans_eq (Finset.prod_const L)).trans (pow_le_pow_right₀ hL hcard)
      have hw := hN (m + 1)
      change 0 ≤ w at hw
      nlinarith only [hp', hpow, hw]
  have hterm {k : Nat} (T : r6 n M k)
      (hT : vX T) (A : aMr k)
      (aiL : A.weight = m + 1) (hrank : k + A.order ≤ m + 4)
      (hbound : ∀ v : Fin (k + A.order) -> TangentSpace (𝓡 n) (c x t),
        (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) ->
          |D.aaC T A.order (c x t) v| ≤ K) :
      |bmu F c T A t Z x| ≤ C := by
    have hiter (d : Nat) : vX (D.aaC T d) := by
      induction d with
      | zero => exact hT
      | succ d ih => exact M04.aBA D ih
    let vec := fun i => if i = A.test then Z x else V (A.jet i)
    have hb := bz6 (F.metric t)
      (D.aaC T A.order) (hiter _) (c x t) hbound vec
    have hp := hprod (Finset.univ.erase A.test) A.jet
      ((Nat.le_add_left _ _).trans_eq aiL)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]; omega)
    have heq : (∏ i, (F.metric t).cV (c x t) (vec i)) =
        (∏ i ∈ Finset.univ.erase A.test, N (A.jet i)) * z := by
      rw [← Finset.prod_erase_mul Finset.univ
        (fun i => (F.metric t).cV (c x t) (vec i)) (Finset.mem_univ A.test)]
      have hmark : (F.metric t).cV (c x t) (vec A.test) = z := by
        simp only [vec, if_true, z]
      rw [hmark]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      simp only [vec, (Finset.mem_erase.mp hi).1, if_false]
      rfl
    rw [heq] at hb
    change |bmu F c T A t Z x| ≤ _ at hb
    calc
      _ ≤ K * ((∏ i ∈ Finset.univ.erase A.test, N (A.jet i)) * z) := hb
      _ ≤ K * ((L ^ (m + 3) * (1 + w)) * z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hz) hK
      _ = C := by dsimp only [C]; ring
  have hlist {k : Nat} (T : r6 n M k)
      (P : List (Int × aMr k))
      (hP : ∀ q ∈ P, |bmu F c T q.2 t Z x| ≤ C) :
      |bfm F c T P t Z x| ≤ (aLh P : ℝ) * C := by
    induction P with
    | nil => simp [bfm, aLh]
    | cons q P ih =>
      have hp := ih (fun r hr => hP r (List.mem_cons_of_mem q hr))
      have hq := mul_le_mul_of_nonneg_left (hP q List.mem_cons_self) (abs_nonneg (q.1 : ℝ))
      have hcast : |(q.1 : ℝ)| = (q.1.natAbs : ℝ) := by
        simp only [Nat.cast_natAbs, Int.cast_abs]
      rw [← abs_mul, hcast] at hq
      change |(q.1 : ℝ) * bmu F c T q.2 t Z x +
        bfm F c T P t Z x| ≤ _
      calc
        _ ≤ |(q.1 : ℝ) * bmu F c T q.2 t Z x| +
            |bfm F c T P t Z x| := abs_add_le _ _
        _ ≤ (q.1.natAbs : ℝ) * C + (aLh P : ℝ) * C :=
          add_le_add hq hp
        _ = _ := by simp only [aLh, List.map_cons,
          List.sum_cons, Nat.cast_add, add_mul]
  have hs := ojH m
  have hr := hlist D.wX (cfB m) (by
    intro q hq
    exact hterm _ (M04.isSmoothCovariantTensor_riemannEvaluation D) q.2 (hs.1 q hq).1
      (by have := (hs.1 q hq).2; omega) (hRm q.2.order (hs.1 q hq).2))
  have hi := hlist D.v9 (cfC m) (by
    intro q hq
    exact hterm _ (M04.isSmoothCovariantTensor_ricciEvaluation D) q.2 (hs.2.1 q hq).1
      (by have := (hs.2.1 q hq).2; omega) (m5 q.2.order (hs.2.1 q hq).2))
  have al5 : (aLh (cfB m) : ℝ) +
      (aLh (cfC m) : ℝ) ≤
        (cZA m : ℝ) := by exact_mod_cast hs.2.2
  have hsum := (abs_add_le _ _).trans (add_le_add hr hi)
  have hfinal := hsum.trans (by
    simpa only [add_mul] using mul_le_mul_of_nonneg_right al5 hC)
  dsimp only [C, w, N, V] at hfinal
  dsimp only
  simpa only [D, z, mul_assoc] using hfinal
theorem tNp [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ -> ℝ -> M)
    (hc : aeE F c) (m : Nat)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ L)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (a6x : ∀ i, i < m ->
      (F.metric t).cV (c x t) (abb F c i t x) ≤ L)
    (m5 : ∀ d, d ≤ m + 1 -> ∀ v : Fin (2 + d) -> TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) ->
        |(F.connection t).aaC
          (F.connection t).v9 d (c x t) v| ≤ K) :
    let B := (Nat.factorial (m + 3) : ℝ) * K * L ^ (m + 3)
    let w := (F.metric t).cV (c x t) (abb F c m t x)
    (∀ j, j ≤ m ->
      |((ab4 F c t)^[j]) (ajm F c t) x| ≤ B) ∧
    |((ab4 F c t)^[m + 1]) (ajm F c t) x| ≤ B * (1 + w) := by
  classical
  let D := F.connection t
  let V : Nat -> TangentSpace (𝓡 n) (c x t) := fun i =>
    match i with
    | 0 => afv F c t x
    | r + 1 => abb F c r t x
  let N := fun i => (F.metric t).cV (c x t) (V i)
  let w := N (m + 1)
  let ev := fun A : aMr 2 =>
    D.aaC D.v9 A.order (c x t)
      (fun i => V (A.jet i))
  have hN (i : Nat) : 0 ≤ N i := Real.sqrt_nonneg _
  have c9f : N 0 = 1 := bxQ F c hc (Ioo_subset_Icc_self ht) x
  have epY (i : Nat) (hi : i ≤ m) : N i ≤ L := by
    cases i with
    | zero => exact c9f.le.trans hL
    | succ i => exact a6x i (by omega)
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have hpow : 1 ≤ L ^ (m + 3) := by
    simpa only [pow_zero] using pow_le_pow_right₀ hL (Nat.zero_le (m + 3))
  have c9h {k : Nat} (s : Finset (Fin k)) (f : Fin k -> Nat)
      (aiL : ∑ i ∈ s, f i ≤ m) (hcard : s.card ≤ m + 3) :
      ∏ i ∈ s, N (f i) ≤ L ^ (m + 3) := by
    have cQ (i : Fin k) (hi : i ∈ s) : f i ≤ m :=
      (Finset.single_le_sum (fun r _ => Nat.zero_le (f r)) hi).trans aiL
    have hp := Finset.prod_le_prod (fun i _ => hN (f i))
      (fun i hi => epY (f i) (cQ i hi))
    exact (hp.trans_eq (Finset.prod_const L)).trans (pow_le_pow_right₀ hL hcard)
  have k0M {k : Nat} (s : Finset (Fin k)) (f : Fin k -> Nat)
      (aiL : ∑ i ∈ s, f i ≤ m + 1) (hcard : s.card ≤ m + 3) :
      ∏ i ∈ s, N (f i) ≤ L ^ (m + 3) * (1 + w) := by
    by_cases hex : ∃ i ∈ s, f i = m + 1
    · obtain ⟨i, hi, hfi⟩ := hex
      have hsum := Finset.sum_erase_add s f hi
      have hzero (j : Fin k) (hj : j ∈ s.erase i) : f j = 0 := by
        have hle := Finset.single_le_sum (fun r _ => Nat.zero_le (f r)) hj
        omega
      have hrest : ∏ j ∈ s.erase i, N (f j) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        rw [hzero j hj, c9f]
      rw [← Finset.prod_erase_mul s (fun j => N (f j)) hi, hrest, one_mul, hfi]
      change w ≤ _
      have hw := hN (m + 1)
      change 0 ≤ w at hw
      nlinarith only [hpow, hw]
    · have cQ (i : Fin k) (hi : i ∈ s) : f i ≤ m := by
        have hle := Finset.single_le_sum (fun r _ => Nat.zero_le (f r)) hi
        have hne : f i ≠ m + 1 := fun h => hex ⟨i, hi, h⟩
        omega
      have hp := Finset.prod_le_prod (fun i _ => hN (f i))
        (fun i hi => epY (f i) (cQ i hi))
      have hp' := (hp.trans_eq (Finset.prod_const L)).trans (pow_le_pow_right₀ hL hcard)
      have hw := hN (m + 1)
      change 0 ≤ w at hw
      nlinarith only [hp', hpow, hw]
  have hiter (d : Nat) :
      vX (D.aaC D.v9 d) := by
    induction d with
    | zero => exact M04.isSmoothCovariantTensor_ricciEvaluation D
    | succ d ih => exact M04.aBA D ih
  have hterm (A : aMr 2) (horder : A.order ≤ m + 1) :
      (∑ i, A.jet i ≤ m -> |ev A| ≤ K * L ^ (m + 3)) ∧
      (∑ i, A.jet i ≤ m + 1 -> |ev A| ≤ K * L ^ (m + 3) * (1 + w)) := by
    have hb := bz6 (F.metric t)
      (D.aaC D.v9 A.order)
      (hiter _) (c x t) (m5 A.order horder) (fun i => V (A.jet i))
    change |ev A| ≤ K * ∏ i, N (A.jet i) at hb
    have hcard : (Finset.univ : Finset (Fin (2 + A.order))).card ≤ m + 3 := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    constructor
    · intro aiL
      exact hb.trans (mul_le_mul_of_nonneg_left
        (c9h Finset.univ A.jet aiL hcard) hK)
    · intro aiL
      exact (hb.trans (mul_le_mul_of_nonneg_left
        (k0M Finset.univ A.jet aiL hcard) hK)).trans_eq (by ring)
  have hlist (P : List (Int × aMr 2)) {C : ℝ}
      (hP : ∀ q ∈ P, |ev q.2| ≤ C) :
      |bWg F c D.v9 P t x| ≤
        (aLh P : ℝ) * C := by
    induction P with
    | nil => simp [bWg, aLh]
    | cons q P ih =>
      have hp := ih (fun r hr => hP r (List.mem_cons_of_mem q hr))
      have hq := mul_le_mul_of_nonneg_left (hP q List.mem_cons_self) (abs_nonneg (q.1 : ℝ))
      have hcast : |(q.1 : ℝ)| = (q.1.natAbs : ℝ) := by
        simp only [Nat.cast_natAbs, Int.cast_abs]
      rw [← abs_mul, hcast] at hq
      change |(q.1 : ℝ) * ev q.2 +
        bWg F c D.v9 P t x| ≤ _
      calc
        _ ≤ |(q.1 : ℝ) * ev q.2| +
            |bWg F c D.v9 P t x| := abs_add_le _ _
        _ ≤ (q.1.natAbs : ℝ) * C + (aLh P : ℝ) * C :=
          add_le_add hq hp
        _ = _ := by simp only [aLh, List.map_cons,
          List.sum_cons, Nat.cast_add, add_mul]
  have al5 (j : Nat) (hj : j ≤ m + 1) :
      (aLh (bxU j) : ℝ) ≤
        (Nat.factorial (m + 3) : ℝ) := by
    exact_mod_cast (gsk j).2.2.2.trans
      (Nat.factorial_le (by omega : j + 2 ≤ m + 3))
  dsimp only
  constructor
  · intro j hj
    rw [(jq9 F c hc j ht x).1]
    have hbound := hlist (bxU j) (by
      intro q hq
      have hs := (gsk j).1 q hq
      exact (hterm q.2 (by omega)).1 (by omega))
    calc
      _ ≤ (aLh (bxU j) : ℝ) *
          (K * L ^ (m + 3)) := hbound
      _ ≤ (Nat.factorial (m + 3) : ℝ) * (K * L ^ (m + 3)) :=
        mul_le_mul_of_nonneg_right (al5 j (by omega)) (by positivity)
      _ = _ := by ring
  · rw [(jq9 F c hc (m + 1) ht x).1]
    have hbound := hlist (bxU (m + 1)) (by
      intro q hq
      have hs := (gsk (m + 1)).1 q hq
      exact (hterm q.2 hs.2).2 (by omega))
    calc
      _ ≤ (aLh (bxU (m + 1)) : ℝ) *
          (K * L ^ (m + 3) * (1 + w)) := hbound
      _ ≤ (Nat.factorial (m + 3) : ℝ) * (K * L ^ (m + 3) * (1 + w)) :=
        mul_le_mul_of_nonneg_right (al5 (m + 1) le_rfl)
          (mul_nonneg (mul_nonneg hK (pow_nonneg hL0 _))
            (add_nonneg zero_le_one (hN (m + 1))))
      _ = _ := by dsimp only [w, N, V]; ring
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem ojX [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    let D := F.connection t
    let R := D.wX
    let T := D.j7 D.v9
    let U := D.j7 T
    let J := D.j7 R
    let S := afv F c t x
    let H := abb F c 0 t x
    let B := abb F c 1 t x
    let C := abb F c 2 t x
    let q := abB F c t x
    let beta := aiN F c 1 t x
    let oF := aiN F c 2 t x
    let N := (F.metric t).inner (c x t) H B
    let r := ajm F c t
    let E := J (c x t) ![S, H, S, B, S] + R (c x t) ![B, S, B, S] +
      2 * R (c x t) ![H, S, B, H] - 2 * U (c x t) ![S, S, S, B] +
      U (c x t) ![S, B, S, S] - 3 * T (c x t) ![H, S, B] -
      3 * T (c x t) ![S, H, B] + 3 * T (c x t) ![B, S, H]
    deriv (fun s => aiN F c 1 s x) t -
        am2 F c t (aiN F c 1 t) x =
      -2 * oF - 2 * D.e4 (c x t) B B + (2 * q + 6 * r x) * beta +
        12 * N ^ 2 + 6 * ab4 F c t r x * N -
        4 * q * (F.metric t).inner (c x t) C H -
        2 * q * am2 F c t r x + 2 * E := by
  let D := F.connection t
  let R := D.wX
  let T := D.j7 D.v9
  let U := D.j7 T
  let J := D.j7 R
  let S := afv F c t x
  let H := abb F c 0 t x
  let B := abb F c 1 t x
  let C := abb F c 2 t x
  let q := abB F c t
  let r := ajm F c t
  let A : ℝ → ℝ := fun y => r y + q y
  let beta := aiN F c 1 t x
  let oF := aiN F c 2 t x
  let N := (F.metric t).inner (c x t) H B
  let E := J (c x t) ![S, H, S, B, S] + R (c x t) ![B, S, B, S] +
    2 * R (c x t) ![H, S, B, H] - 2 * U (c x t) ![S, S, S, B] +
    U (c x t) ![S, B, S, S] - 3 * T (c x t) ![H, S, B] -
    3 * T (c x t) ![S, H, B] + 3 * T (c x t) ![B, S, H]
  let DTB := adf D (fun s => c x s)
    (fun s => abb F c 1 s x) t
  change deriv (fun s => aiN F c 1 s x) t -
      am2 F c t (aiN F c 1 t) x =
    -2 * oF - 2 * D.e4 (c x t) B B + (2 * q x + 6 * r x) * beta +
      12 * N ^ 2 + 6 * ab4 F c t r x * N -
      4 * q x * (F.metric t).inner (c x t) C H -
      2 * q x * am2 F c t r x + 2 * E
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have htime : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (x, s)) t :=
    ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
  have aak : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (fun s => c x s) t :=
    ((hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp t htime
  have fIF := u9.bsO F c hc 1
  have ep0 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun s => (⟨c x s, abb F c 1 s x⟩ : TangentBundle (𝓡 n) M)) t :=
    ((fIF.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)).comp t htime
  have hdt := (fcP F ht aak ep0 ep0).deriv
  change deriv (fun s => aiN F c 1 s x) t =
    -2 * D.e4 (c x t) B B + (F.metric t).inner (c x t) DTB B +
      (F.metric t).inner (c x t) B DTB at hdt
  rw [(F.metric t).symm (c x t) B DTB] at hdt
  have hpair := tN7 F c hc ht x
  change (F.metric t).inner (c x t) DTB B =
    (F.metric t).inner (c x t) (abb F c 3 t x) B +
      3 * A x * beta + 3 * ab4 F c t A x * N +
      am2 F c t A x * (F.metric t).inner (c x t) S B + E at hpair
  have oD := k0N F c hc 1 ht x
  change am2 F c t (aiN F c 1 t) x =
    2 * (F.metric t).inner (c x t) (abb F c 3 t x) B + 2 * oF at oD
  have ay2 : deriv (fun s => aiN F c 1 s x) t -
      am2 F c t (aiN F c 1 t) x =
    -2 * oF - 2 * D.e4 (c x t) B B + 6 * A x * beta +
      6 * ab4 F c t A x * N +
      2 * am2 F c t A x * (F.metric t).inner (c x t) S B + 2 * E := by
    rw [hdt, oD]
    simp only [hpair]
    ring
  have hA : ContDiff ℝ ∞ A :=
    (czi F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hq : ContDiff ℝ ∞ q :=
    (cG9 F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hr : ContDiff ℝ ∞ r := by
    have heq : (fun y => A y - q y) = r := by
      funext y
      dsimp only [A]
      ring
    have h : ContDiff ℝ ∞ (fun y => A y - q y) := hA.sub hq
    rwa [heq] at h
  have hv : ContDiff ℝ ∞ (oc F c t) :=
    (bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hvi := hv.inv (fun y => (aDl F c hc (Ioo_subset_Icc_self ht) y).ne')
  have cYQ : ContDiff ℝ ∞ (ab4 F c t q) :=
    hvi.mul (contDiff_infty_iff_deriv.mp hq).2
  have kYf : ContDiff ℝ ∞ (ab4 F c t r) :=
    hvi.mul (contDiff_infty_iff_deriv.mp hr).2
  have hsplit (y : ℝ) : ab4 F c t A y =
      ab4 F c t r y + ab4 F c t q y := by
    have hd : HasDerivAt A (deriv r y + deriv q y) y :=
      ((hr.differentiable (by simp) y).hasDerivAt).add
        (hq.differentiable (by simp) y).hasDerivAt
    rw [ab4, hd.deriv]
    dsimp only [ab4]
    ring
  have jq8 : am2 F c t A x =
      am2 F c t r x + am2 F c t q x := by
    have hd : HasDerivAt
        (fun y => ab4 F c t r y + ab4 F c t q y)
        (deriv (ab4 F c t r) x + deriv (ab4 F c t q) x) x :=
      ((kYf.differentiable (by simp) x).hasDerivAt).add
        (cYQ.differentiable (by simp) x).hasDerivAt
    change ab4 F c t (fun y => ab4 F c t A y) x = _
    rw [show (fun y => ab4 F c t A y) =
      (fun y => ab4 F c t r y + ab4 F c t q y) from funext hsplit]
    rw [ab4, hd.deriv]
    dsimp only [am2, ab4]
    ring
  have grI : ab4 F c t q x = 2 * N := by
    have hH := u9.bsO F c hc 0
    have h := cPY F c hc
      (fun z => abb F c 0 z.2 z.1)
      (fun z => abb F c 0 z.2 z.1) hH hH ht x
    change ab4 F c t q x =
      (F.metric t).inner (c x t) B H + (F.metric t).inner (c x t) H B at h
    rw [(F.metric t).symm (c x t) B H] at h
    dsimp only [N]
    linarith only [h]
  have grJ := k0N F c hc 0 ht x
  change am2 F c t q x =
    2 * (F.metric t).inner (c x t) C H + 2 * beta at grJ
  have azZ : (F.metric t).inner (c x t) S B = -q x := by
    rw [(F.metric t).symm (c x t) S B]
    exact tNy F c hc ht x
  rw [hsplit, jq8, grI, grJ, azZ] at ay2
  dsimp only [A] at ay2
  rw [ay2]
  ring
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
set_option maxHeartbeats 800000 in
theorem tNg [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K R B : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (af6 : awg F K K K)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (kq : aiN F c 0 t x ≤ R)
    (fO : aiN F c 1 t x ≤ B)
    (bFf : ∀ v : Fin 5 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          (F.connection t).wX (c x t) v| ≤ K)
    (k0J : ∀ v : Fin 6 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          ((F.connection t).j7
            (F.connection t).wX) (c x t) v| ≤ K)
    (aZC : ∀ v : Fin 4 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          ((F.connection t).j7
            (F.connection t).v9) (c x t) v| ≤ K)
    (fIB : ∀ v : Fin 5 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          ((F.connection t).j7
            ((F.connection t).j7
              (F.connection t).v9)) (c x t) v| ≤ K) :
    let P0 := K * (4 + 32 * (R + 1) + 27 * (B + 1) + 46 * R +
      33 * (R + 1) * (B + 1) + 10 * (R + 1) ^ 3) + 20 * (R + 1) * B
    let C2 := 16 * K + 28 * R + 12 * (B + 1) + 1 + P0 ^ 2
    deriv (fun s => aiN F c 2 s x) t -
        am2 F c t (aiN F c 2 t) x ≤
      -aiN F c 3 t x +
        C2 * aiN F c 2 t x + C2 := by
  let g := F.metric t
  let D := F.connection t
  let p := c x t
  let Rm := D.wX
  let T := D.j7 D.v9
  let U := D.j7 T
  let R1 := D.j7 Rm
  let V : ℕ → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2)
    | 0, z => afv F c z.2 z.1
    | i + 1, z => abb F c i z.2 z.1
  let P : ℕ → ℕ → ℝ → ℝ := fun i j y =>
    g.inner (c y t) (V i (y, t)) (V j (y, t))
  let q := abB F c t
  let r := ajm F c t
  let A := fun y => r y + q y
  let As := ab4 F c t A
  let Ass := ab4 F c t As
  let gsj := ab4 F c t Ass
  let E := fun (i : ℕ) y =>
    let S := V 0 (y, t)
    let H := V 1 (y, t)
    let J1 := V 2 (y, t)
    let Z := V (i + 1) (y, t)
    R1 (c y t) ![S, H, S, Z, S] + Rm (c y t) ![J1, S, Z, S] +
      2 * Rm (c y t) ![H, S, Z, H] - 2 * U (c y t) ![S, S, S, Z] +
      U (c y t) ![S, Z, S, S] - 3 * T (c y t) ![H, S, Z] -
      3 * T (c y t) ![S, H, Z] + 3 * T (c y t) ![Z, S, H]
  let Y : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := fun z =>
    adf D (fun s => c z.1 s)
      (fun s => abb F c 1 s z.1) z.2
  let L := fun y => g.inner (c y t) (Y (y, t)) (V 3 (y, t))
  let comm := Rm p ![V 1 (x, t), V 0 (x, t), V 3 (x, t), V 2 (x, t)] -
    T p ![V 0 (x, t), V 2 (x, t), V 3 (x, t)] -
    T p ![V 2 (x, t), V 0 (x, t), V 3 (x, t)] +
    T p ![V 3 (x, t), V 0 (x, t), V 2 (x, t)]
  let E2 := ab4 F c t (E 2) x - E 3 x + comm
  let N := fun i => g.cV p (V i (x, t))
  let k := N 1
  let u := N 2
  let w := N 3
  let z := N 4
  have hV (i : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, V i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    cases i with
    | zero => exact czy F c hc
    | succ i => exact u9.bsO F c hc i
  have hrec (i : ℕ) (y : ℝ) :
      arh F c t (fun s => V i (s, t)) y = V (i + 1) (y, t) := by
    cases i <;> rfl
  have hP (i j : ℕ) : ContDiff ℝ ∞ (P i j) :=
    (clf F c hc.aoa (V i) (V j) (hV i) (hV j)).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hsym (i j : ℕ) (y : ℝ) : P i j y = P j i y := g.symm _ _ _
  have hpair (i j : ℕ) (y : ℝ) : ab4 F c t (P i j) y =
      P (i + 1) j y + P i (j + 1) y := by
    simpa only [hrec] using
      cPY F c hc (V i) (V j) (hV i) (hV j) ht y
  have hA : ContDiff ℝ ∞ A :=
    (czi F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hq : ContDiff ℝ ∞ q := hP 1 1
  have hr : ContDiff ℝ ∞ r := by
    have heq : (fun y => A y - q y) = r := by funext y; dsimp only [A]; ring
    exact heq ▸ hA.sub hq
  have hv : ContDiff ℝ ∞ (oc F c t) :=
    (bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hsmooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (ab4 F c t f) :=
    (hv.inv (fun y => (aDl F c hc (Ioo_subset_Icc_self ht) y).ne')).mul
      (contDiff_infty_iff_deriv.mp hf).2
  have hAs := hsmooth hA
  have kNT := hsmooth hAs
  have hadd {f h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (y : ℝ) :
      ab4 F c t (fun s => f s + h s) y =
        ab4 F c t f y + ab4 F c t h y := by
    rw [ab4, ((hf.differentiable (by simp) y).hasDerivAt.fun_add
      (hh.differentiable (by simp) y).hasDerivAt).deriv]
    dsimp only [ab4]
    ring
  have jg {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (d y : ℝ) :
      ab4 F c t (fun s => d * f s) y =
        d * ab4 F c t f y := by
    rw [ab4, ((hf.differentiable (by simp) y).hasDerivAt.const_mul d).deriv]
    dsimp only [ab4]
    ring
  have hq1 (y : ℝ) : ab4 F c t q y = 2 * P 1 2 y := by
    change ab4 F c t (P 1 1) y = _
    rw [hpair 1 1 y, hsym 2 1 y]
    ring
  have hq2 (y : ℝ) : am2 F c t q y =
      2 * P 1 3 y + 2 * P 2 2 y := by
    change ab4 F c t (ab4 F c t q) y = _
    rw [show ab4 F c t q = (fun s => 2 * P 1 2 s) from funext hq1,
      jg (hP 1 2), hpair 1 2 y]
    ring
  have hq3 : ab4 F c t (am2 F c t q) x =
      2 * P 1 4 x + 6 * P 2 3 x := by
    rw [show am2 F c t q =
        (fun y => 2 * P 1 3 y + 2 * P 2 2 y) from funext hq2,
      hadd (contDiff_const.mul (hP 1 3)) (contDiff_const.mul (hP 2 2)),
      jg (hP 1 3), jg (hP 2 2), hpair 1 3 x, hpair 2 2 x, hsym 3 2 x]
    ring
  have ojF : As = fun y => ab4 F c t r y +
      ab4 F c t q y := funext fun y => hadd hr hq y
  have jq8 : Ass = fun y => am2 F c t r y +
      am2 F c t q y := by
    dsimp only [Ass]
    rw [ojF]
    exact funext fun y => hadd (hsmooth hr) (hsmooth hq) y
  have tNi : gsj x = ab4 F c t (am2 F c t r) x +
      ab4 F c t (am2 F c t q) x := by
    dsimp only [gsj]
    rw [jq8]
    exact hadd (hsmooth (hsmooth hr)) (hsmooth (hsmooth hq)) x
  have hE := tNj F c hc 2 hK af6 ht x
    bFf k0J aZC fIB
  change DifferentiableAt ℝ (E 2) x ∧
    |ab4 F c t (E 2) x - E 3 x| ≤
      K * (w + 11 * u + 19 * k + 14 * k ^ 2 + 6 * k * u + 2 * k ^ 3 + 3) * w at hE
  have aro (y : ℝ) : L y = P 4 3 y + 3 * A y * P 2 3 y +
      3 * As y * P 1 3 y + Ass y * P 0 3 y + E 2 y :=
    ojG F c hc 2 ht y
  have af3 : g.inner p (Y (x, t)) (V 4 (x, t)) = P 4 4 x +
      3 * A x * P 2 4 x + 3 * As x * P 1 4 x + Ass x * P 0 4 x + E 3 x :=
    ojG F c hc 3 ht x
  have hRHS : ab4 F c t
      (fun y => P 4 3 y + 3 * A y * P 2 3 y + 3 * As y * P 1 3 y +
        Ass y * P 0 3 y + E 2 y) x =
      ab4 F c t (P 4 3) x + 3 * As x * P 2 3 x +
        3 * A x * ab4 F c t (P 2 3) x +
        3 * Ass x * P 1 3 x + 3 * As x * ab4 F c t (P 1 3) x +
        gsj x * P 0 3 x + Ass x * ab4 F c t (P 0 3) x +
        ab4 F c t (E 2) x := by
    have hd : HasDerivAt
        (fun y => P 4 3 y + 3 * A y * P 2 3 y + 3 * As y * P 1 3 y +
          Ass y * P 0 3 y + E 2 y)
        (deriv (P 4 3) x + (3 * deriv A x * P 2 3 x + 3 * A x * deriv (P 2 3) x) +
          (3 * deriv As x * P 1 3 x + 3 * As x * deriv (P 1 3) x) +
          (deriv Ass x * P 0 3 x + Ass x * deriv (P 0 3) x) + deriv (E 2) x) x :=
      (((((hP 4 3).differentiable (by simp) x).hasDerivAt.add
      (((hA.differentiable (by simp) x).hasDerivAt.const_mul 3).mul
        ((hP 2 3).differentiable (by simp) x).hasDerivAt)).add
      (((hAs.differentiable (by simp) x).hasDerivAt.const_mul 3).mul
        ((hP 1 3).differentiable (by simp) x).hasDerivAt)).add
      ((kNT.differentiable (by simp) x).hasDerivAt.mul
        ((hP 0 3).differentiable (by simp) x).hasDerivAt)).add hE.1.hasDerivAt
    rw [ab4, hd.deriv]
    dsimp only [As, Ass, gsj, ab4]
    ring
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hY := h2J D c (V 2) hopen hc.aoa (hV 2)
  have hL := cPY F c hc Y (V 3) hY (hV 3) ht x
  change ab4 F c t L x =
    g.inner p (arh F c t (fun y => Y (y, t)) x) (V 3 (x, t)) +
      g.inner p (Y (x, t)) (V 4 (x, t)) at hL
  rw [show L = (fun y => P 4 3 y + 3 * A y * P 2 3 y +
      3 * As y * P 1 3 y + Ass y * P 0 3 y + E 2 y) from funext aro,
    hRHS, hpair 4 3 x, hpair 2 3 x, hpair 1 3 x, hpair 0 3 x, af3] at hL
  have hcomm := h2N F c hc (V 2) (hV 2) ht x
    (V 3 (x, t))
  change g.inner p
      (adf D (fun s => c x s)
        (fun s => abb F c 2 s x) t) (V 3 (x, t)) =
    g.inner p (arh F c t (fun y => Y (y, t)) x) (V 3 (x, t)) +
      A x * P 3 3 x +
      Rm p ![V 1 (x, t), V 0 (x, t), V 3 (x, t), V 2 (x, t)] -
      T p ![V 0 (x, t), V 2 (x, t), V 3 (x, t)] -
      T p ![V 2 (x, t), V 0 (x, t), V 3 (x, t)] +
      T p ![V 3 (x, t), V 0 (x, t), V 2 (x, t)] at hcomm
  let Q := adf D (fun s => c x s)
    (fun s => abb F c 2 s x) t - V 5 (x, t)
  have hQ : g.inner p Q (V 3 (x, t)) = 4 * A x * P 3 3 x +
      6 * As x * P 2 3 x + 4 * Ass x * P 1 3 x + gsj x * P 0 3 x + E2 := by
    dsimp only [Q]
    simp only [map_sub, sub_apply]
    change _ - P 5 3 x = _
    dsimp only [E2, comm]
    linear_combination hcomm - hL
  have hN (i : ℕ) : 0 ≤ N i := Real.sqrt_nonneg _
  have hN0 : N 0 = 1 := bxQ F c hc (Ioo_subset_Icc_self ht) x
  have bz3 : g.cV p (V 0 (x, t)) = 1 := hN0
  have dl4 (i : ℕ) : N i ^ 2 = P i i x :=
    Real.sq_sqrt ((g.toRiemannianMetric.toCore p).re_inner_nonneg (V i (x, t)))
  have hinner (i j : ℕ) : |P i j x| ≤ N i * N j := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hn (Z : TangentSpace (𝓡 n) p) : ‖Z‖ = g.cV p Z := by
      rw [norm_eq_sqrt_real_inner]
      rfl
    change |inner ℝ (V i (x, t)) (V j (x, t))| ≤ _
    simpa only [hn] using abs_real_inner_le_norm (V i (x, t)) (V j (x, t))
  have m5 (Y Z : TangentSpace (𝓡 n) p) :
      |D.e4 p Y Z| ≤ K * g.cV p Y * g.cV p Z := by
    have h := bz6 g D.v9
      (M04.isSmoothCovariantTensor_ricciEvaluation D) p
      (fun v hv => af6.e4 t (Ioo_subset_Icc_self ht) p
        (v 0) (v 1) (hv 0) (hv 1)) ![Y, Z]
    simpa [aO.v9, Fin.prod_univ_succ, mul_assoc] using h
  have hr0 : |r x| ≤ K := by
    have h := m5 (V 0 (x, t)) (V 0 (x, t))
    rw [bz3, mul_one, mul_one] at h
    simpa only [r, ajm, D, p, V] using h
  have h2O := k0K F c hc hK af6 ht x aZC
  change |ab4 F c t r x| ≤ K * (1 + 2 * k) ∧
    |am2 F c t r x| ≤ K * (1 + 5 * k + 2 * u + 2 * q x) at h2O
  have hr3 := (tNk F c hc hK af6 ht x aZC fIB).2
  change |ab4 F c t (am2 F c t r) x| ≤
    K * (1 + 9 * k + 7 * u + 12 * k ^ 2 + 6 * k * u + 2 * w) at hr3
  have hkq : k ^ 2 = q x := dl4 1
  have hA0 : |A x| ≤ K + k ^ 2 := by
    apply (abs_add_le _ _).trans
    simpa only [← hkq, abs_of_nonneg (sq_nonneg k)] using
      add_le_add hr0 (le_refl (|q x|))
  have hA1 : |As x| ≤ K * (1 + 2 * k) + 2 * k * u := by
    rw [ojF]
    dsimp only
    rw [hq1 x]
    have hp : |2 * P 1 2 x| ≤ 2 * k * u := by
      simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
        using mul_le_mul_of_nonneg_left (hinner 1 2) (by norm_num : (0 : ℝ) ≤ 2)
    exact (abs_add_le _ _).trans (add_le_add h2O.1 hp)
  have hA2 : |Ass x| ≤ K * (1 + 5 * k + 2 * u + 2 * k ^ 2) +
      2 * k * w + 2 * u ^ 2 := by
    rw [jq8]
    dsimp only
    rw [hq2 x]
    have hp : |2 * P 1 3 x + 2 * P 2 2 x| ≤ 2 * k * w + 2 * u ^ 2 := by
      have h := abs_add_le (2 * P 1 3 x) (2 * P 2 2 x)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
      nlinarith only [h, hinner 1 3, hinner 2 2]
    have h := (abs_add_le _ _).trans (add_le_add h2O.2 hp)
    simpa only [← hkq, add_assoc] using h
  have hA3 : |gsj x| ≤
      K * (1 + 9 * k + 7 * u + 12 * k ^ 2 + 6 * k * u + 2 * w) +
        2 * k * z + 6 * u * w := by
    rw [tNi, hq3]
    have hp : |2 * P 1 4 x + 6 * P 2 3 x| ≤ 2 * k * z + 6 * u * w := by
      have h := abs_add_le (2 * P 1 4 x) (6 * P 2 3 x)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at h
      nlinarith only [h, hinner 1 4, hinner 2 3]
    simpa only [add_assoc] using (abs_add_le _ _).trans (add_le_add hr3 hp)
  have hRm := bz6 g Rm
    (M04.isSmoothCovariantTensor_riemannEvaluation D) p
    (af6.cPK t (Ioo_subset_Icc_self ht) p)
    ![V 1 (x, t), V 0 (x, t), V 3 (x, t), V 2 (x, t)]
  have h2T : |Rm p ![V 1 (x, t), V 0 (x, t), V 3 (x, t), V 2 (x, t)]| ≤
      K * k * u * w := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, mul_one] at hRm
    change |Rm p ![V 1 (x, t), V 0 (x, t), V 3 (x, t), V 2 (x, t)]| ≤
      K * (k * (N 0 * (w * u))) at hRm
    simpa only [hN0, one_mul, mul_assoc, mul_comm u w] using hRm
  have hT (v : Fin 3 → TangentSpace (𝓡 n) p) :
      |T p v| ≤ K * ∏ i, g.cV p (v i) :=
    bz6 g T
      (M04.aBA D
        (M04.isSmoothCovariantTensor_ricciEvaluation D)) p
      (af6.e4_derivative t (Ioo_subset_Icc_self ht) p) v
  have hT1 : |T p ![V 0 (x, t), V 2 (x, t), V 3 (x, t)]| ≤ K * u * w := by
    simpa [Fin.prod_univ_succ, bz3, mul_assoc]
      using hT ![V 0 (x, t), V 2 (x, t), V 3 (x, t)]
  have hT2 : |T p ![V 2 (x, t), V 0 (x, t), V 3 (x, t)]| ≤ K * u * w := by
    simpa [Fin.prod_univ_succ, bz3, mul_assoc]
      using hT ![V 2 (x, t), V 0 (x, t), V 3 (x, t)]
  have hT3 : |T p ![V 3 (x, t), V 0 (x, t), V 2 (x, t)]| ≤ K * u * w := by
    simpa [Fin.prod_univ_succ, bz3, mul_assoc, mul_comm u w]
      using hT ![V 3 (x, t), V 0 (x, t), V 2 (x, t)]
  have tNl : |comm| ≤ K * (k * u + 3 * u) * w := by
    apply abs_le.mpr
    constructor
    · dsimp only [comm]
      nlinarith only [(abs_le.mp h2T).1, (abs_le.mp hT1).2,
        (abs_le.mp hT2).2, (abs_le.mp hT3).1]
    · dsimp only [comm]
      nlinarith only [(abs_le.mp h2T).2, (abs_le.mp hT1).1,
        (abs_le.mp hT2).1, (abs_le.mp hT3).2]
  have hE2 : |E2| ≤
      K * (w + 14 * u + 19 * k + 14 * k ^ 2 + 7 * k * u + 2 * k ^ 3 + 3) * w := by
    have h := (abs_add_le (ab4 F c t (E 2) x - E 3 x) comm).trans
      (add_le_add hE.2 tNl)
    dsimp only [E2]
    nlinarith only [h]
  have hprod {f G : ℝ} (hf : |f| ≤ G) (i j : ℕ) :
      f * P i j x ≤ G * (N i * N j) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hf (hinner i j) (abs_nonneg _) ((abs_nonneg _).trans hf)
  have tNm : g.inner p Q (V 3 (x, t)) ≤
      2 * k * z * w + (7 * K + 12 * k ^ 2 + 6 * u) * w ^ 2 +
        (K * (4 + 32 * k + 27 * u + 46 * k ^ 2 + 33 * k * u + 10 * k ^ 3) +
          20 * k * u ^ 2) * w := by
    have h0 := hprod hA0 3 3
    have h1 := hprod hA1 2 3
    have h2 := hprod hA2 1 3
    have h3 := hprod hA3 0 3
    rw [hN0, one_mul] at h3
    rw [hQ]
    nlinarith only [h0, h1, h2, h3, (abs_le.mp hE2).2]
  let fdf := K * (4 + 32 * k + 27 * u + 46 * k ^ 2 + 33 * k * u +
    10 * k ^ 3) + 20 * k * u ^ 2
  let P0 := K * (4 + 32 * (R + 1) + 27 * (B + 1) + 46 * R +
    33 * (R + 1) * (B + 1) + 10 * (R + 1) ^ 3) + 20 * (R + 1) * B
  let C2 := 16 * K + 28 * R + 12 * (B + 1) + 1 + P0 ^ 2
  have hk : 0 ≤ k := hN 1
  have hu : 0 ≤ u := hN 2
  have hw : 0 ≤ w := hN 3
  have hz : 0 ≤ z := hN 4
  have hkR : k ^ 2 ≤ R := by
    change N 1 ^ 2 ≤ R
    rw [dl4 1]
    exact kq
  have huB : u ^ 2 ≤ B := by
    change N 2 ^ 2 ≤ B
    rw [dl4 2]
    exact fO
  have hk1 : k ≤ R + 1 := by nlinarith only [hkR, sq_nonneg (k - 1)]
  have hu1 : u ≤ B + 1 := by nlinarith only [huB, sq_nonneg (u - 1)]
  have hP0 : 0 ≤ P0 := by dsimp only [P0]; positivity
  have hPb : 0 ≤ fdf := by dsimp only [fdf]; positivity
  have c8f : fdf ≤ P0 := by
    dsimp only [fdf, P0]
    gcongr
  have hP2 : fdf ^ 2 ≤ P0 ^ 2 := pow_le_pow_left₀ hPb c8f 2
  have tNn : |D.e4 p (V 3 (x, t)) (V 3 (x, t))| ≤ K * w ^ 2 := by
    simpa only [mul_assoc, ← pow_two] using m5 (V 3 (x, t)) (V 3 (x, t))
  have hdiff := k0L F c hc 2 ht x
  change deriv (fun s => aiN F c 2 s x) t -
      am2 F c t (aiN F c 2 t) x =
    -2 * P 4 4 x - 2 * D.e4 p (V 3 (x, t)) (V 3 (x, t)) +
      2 * g.inner p Q (V 3 (x, t)) at hdiff
  have z8 : deriv (fun s => aiN F c 2 s x) t -
      am2 F c t (aiN F c 2 t) x ≤
    -z ^ 2 + (16 * K + 28 * k ^ 2 + 12 * u + 1) * w ^ 2 + fdf ^ 2 := by
    have bZG : z ^ 2 = P 4 4 x := dl4 4
    dsimp only [fdf]
    nlinarith only [hdiff, tNm, (abs_le.mp tNn).1, bZG,
      sq_nonneg (z - 2 * k * w), sq_nonneg (w - fdf)]
  have hcoef : (16 * K + 28 * k ^ 2 + 12 * u + 1) * w ^ 2 ≤
      (16 * K + 28 * R + 12 * (B + 1) + 1) * w ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hkR, hu1]) (sq_nonneg w)
  change _ ≤ -P 4 4 x + C2 * P 3 3 x + C2
  rw [← dl4 4, ← dl4 3]
  dsimp only [C2]
  nlinarith only [z8, hcoef, hP2, mul_nonneg (sq_nonneg P0) (sq_nonneg w), hK, hR, hB]
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem fcN (F : bY n M (Icc a b))
    {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : Qo 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) :
    IsOpen {z : W × W | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0} := by
  obtain ⟨s, hs, _, _, _⟩ := F.nontrivial
  have ha : a ∈ Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
  let G : W × W → ℝ := fun z => (F.metric a).inner (ρ z.1)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2)
  have u7 : ContDiff ℝ ∞ (fun z : W × W => ((a, z.1), z.2)) := by fun_prop
  have hG : Qh G (U ×ˢ univ) :=
    ((cG1 F hU hρ
      (f := fun _ => 0) contMDiff_const).1.comp u7.contDiffOn
        (fun _ hz => ⟨⟨ha, hz.1⟩, mem_univ _⟩)).continuousOn
  have heq : {z : W × W | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0} =
      (U ×ˢ univ) ∩ G ⁻¹' Ioi 0 := by
    ext z
    refine ⟨fun hz => ⟨⟨hz.1, mem_univ _⟩, (F.metric a).pos (ρ z.1) _ hz.2⟩, ?_⟩
    intro hz
    refine ⟨hz.1.1, ?_⟩
    intro hzero
    have hpos : 0 < G z := hz.2
    simp only [G, hzero, map_zero] at hpos
    exact (lt_irrefl 0) hpos
  rw [heq]
  exact hG.isOpen_inter_preimage (hU.prod isOpen_univ) isOpen_Ioi
theorem oe4 (F : bY n M (Icc a b))
    {e : M → W} (he : Qr (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : Qo 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    {K : Set (W × W)} (hK : Qq K)
    (hsub : K ⊆ {z : W × W | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}) :
    ∃ mu Lambda : ℝ, 0 < mu ∧ 0 < Lambda ∧ ∃ L_A L_B L_D : NNReal,
      (∀ t ∈ Icc a b, ∀ z ∈ K,
        mu ≤ awC F ρ t z.1 z.2 ∧
          awC F ρ t z.1 z.2 ≤ Lambda) ∧
      (∀ t ∈ Icc a b,
        Qp L_A (fun z : W × W => awC F ρ t z.1 z.2) K) ∧
      (∀ t ∈ Icc a b,
        Qp L_B (fun z : W × W => aHn F e ρ t z.1 z.2) K) ∧
      (∀ t ∈ Icc a b, Qp L_D (fun z : W × W =>
        epE (e ∘ ρ) (awC F ρ)
          (aHn F e ρ) t z.1 z.2) K) := by
  let Ω : Set (W × W) := {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
  let A : ℝ × (W × W) → ℝ := fun z => awC F ρ z.1 z.2.1 z.2.2
  let B : ℝ × (W × W) → W := fun z => aHn F e ρ z.1 z.2.1 z.2.2
  let r : W → W := e ∘ ρ
  let D : ℝ × (W × W) → W := fun z =>
    epE r (awC F ρ)
      (aHn F e ρ) z.1 z.2.1 z.2.2
  have hΩ : IsOpen Ω := fcN F hU hρ
  obtain ⟨d5m, dzf, tI9⟩ := d5k F he hU hρ
  have u7 : Qj ℝ ∞
      (fun z : ℝ × (W × W) => ((z.1, z.2.1), z.2.2)) := by fun_prop
  have fc4 := d5m.comp (s := Icc a b ×ˢ Ω) u7.contDiffOn
    (fun _ hz => ⟨hz.1, hz.2⟩)
  have hA : Qf ℝ ∞ A (Icc a b ×ˢ Ω) := fc4
  have fIp := dzf.comp (s := Icc a b ×ˢ Ω) u7.contDiffOn
    (fun _ hz => ⟨hz.1, hz.2⟩)
  have hB : Qf ℝ ∞ B (Icc a b ×ˢ Ω) := fIp
  have hr : Qf ℝ ∞ r U := (he.comp_contMDiffOn hρ).contDiffOn
  have hDr : ContDiffOn ℝ ∞ (fderiv ℝ r) U := hr.fderiv_of_isOpen hU (m := ∞) (by simp)
  have kZM : Qf ℝ ∞ (fderiv ℝ (fderiv ℝ r)) U :=
    hDr.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hz : Qf ℝ ∞ (fun z : ℝ × (W × W) => z.2.1) (Icc a b ×ˢ Ω) :=
    contDiff_snd.fst.contDiffOn
  have hv : Qf ℝ ∞ (fun z : ℝ × (W × W) => z.2.2) (Icc a b ×ˢ Ω) :=
    contDiff_snd.snd.contDiffOn
  have tJa : Qf ℝ ∞ (fun z : ℝ × (W × W) => fderiv ℝ r z.2.1)
      (Icc a b ×ˢ Ω) := hDr.comp hz (fun _ hx => hx.2.1)
  have tJb : Qf ℝ ∞
      (fun z : ℝ × (W × W) => fderiv ℝ (fderiv ℝ r) z.2.1) (Icc a b ×ˢ Ω) :=
    kZM.comp hz (fun _ hx => hx.2.1)
  have kJ : Qf ℝ ∞
      (fun z : ℝ × (W × W) => fderiv ℝ (fderiv ℝ r) z.2.1 z.2.2 z.2.2)
      (Icc a b ×ˢ Ω) := (tJb.clm_apply hv).clm_apply hv
  have hD : Qf ℝ ∞ D (Icc a b ×ˢ Ω) :=
    ((hA.smul kJ).add hB).sub (tJa.clm_apply hB)
  have hcompact : Qq (Icc a b ×ˢ K) := isCompact_Icc.prod hK
  have hKU : Icc a b ×ˢ K ⊆ Icc a b ×ˢ Ω := fun _ hz => ⟨hz.1, hsub hz.2⟩
  obtain ⟨L_A, hLA⟩ := hZ3 (convex_Icc a b) hΩ
    (hA.of_le (by simp)) hcompact hKU
  obtain ⟨L_B, hLB⟩ := hZ3 (convex_Icc a b) hΩ
    (hB.of_le (by simp)) hcompact hKU
  obtain ⟨L_D, hLD⟩ := hZ3 (convex_Icc a b) hΩ
    (hD.of_le (by simp)) hcompact hKU
  have hpos (z : ℝ × (W × W)) (hz : z ∈ Icc a b ×ˢ K) : 0 < A z :=
    tI9 z.1 z.2.1 (hsub hz.2).1 z.2.2 (hsub hz.2).2
  have hbounds : ∃ mu Lambda : ℝ, 0 < mu ∧ 0 < Lambda ∧
      ∀ z ∈ Icc a b ×ˢ K, mu ≤ A z ∧ A z ≤ Lambda := by
    by_cases hne : (Icc a b ×ˢ K).Nonempty
    · obtain ⟨jqm, hA7, hmin⟩ := hcompact.exists_isMinOn hne (hA.mono hKU).continuousOn
      obtain ⟨fIq, dkw, hmax⟩ := hcompact.exists_isMaxOn hne (hA.mono hKU).continuousOn
      exact ⟨A jqm, A fIq, hpos jqm hA7, hpos fIq dkw,
        fun _ hz => ⟨hmin hz, hmax hz⟩⟩
    · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨mu, Lambda, hmu, aA9, hbounds⟩ := hbounds
  have hdist (t : ℝ) (z w : W × W) : dist (t, z) (t, w) = dist z w := by
    change max (dist t t) (dist z w) = dist z w
    simp only [dist_self, max_eq_right dist_nonneg]
  refine ⟨mu, Lambda, hmu, aA9, L_A, L_B, L_D,
    (fun t ht z hz => hbounds (t, z) ⟨ht, hz⟩), ?_, ?_, ?_⟩
  · intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    simpa only [hdist] using hLA.dist_le_mul (t, z) ⟨ht, hz⟩ (t, w) ⟨ht, hw⟩
  · intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    simpa only [hdist] using hLB.dist_le_mul (t, z) ⟨ht, hz⟩ (t, w) ⟨ht, hw⟩
  · intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    simpa only [hdist] using hLD.dist_le_mul (t, z) ⟨ht, hz⟩ (t, w) ⟨ht, hw⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem kXF (F : bY n M (Icc a b))
    {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    {T L : ℝ} (hT : 0 < T) (hTb : a + T ≤ b) {q : ℝ → ℝ → W}
    (hq : ContDiffOn ℝ ∞ (Function.uncurry q) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Function.Periodic (q t) L)
    (anG : ∀ t ∈ Icc 0 T, ∀ x, q t x ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t x) (deriv (q t) x) ≠ 0) :
    let A := fun t x => awC F ρ (a + t) (q t x) (deriv (q t) x)
    let w := fun t x => deriv (A t) x / 2
    ContDiffOn ℝ ∞ (Function.uncurry w) (Icc 0 T ×ˢ univ) ∧
      ∀ t ∈ Icc 0 T, Function.Periodic (w t) L := by
  let A := fun t x => awC F ρ (a + t) (q t x) (deriv (q t) x)
  have hqx := eLc (uniqueDiffOn_Icc hT)
    (m := ∞) (by simp) hq
  have u7 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ =>
      ((a + z.1, q z.1 z.2), deriv (q z.1) z.2)) (Icc 0 T ×ˢ univ) :=
    ((contDiffOn_const.add contDiffOn_fst).prodMk hq).prodMk hqx
  have hmap : MapsTo (fun z : ℝ × ℝ =>
      ((a + z.1, q z.1 z.2), deriv (q z.1) z.2)) (Icc 0 T ×ˢ univ)
      {z : (ℝ × W) × W | z.1.1 ∈ Icc a b ∧ z.1.2 ∈ U ∧
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2 ≠ 0} := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, anG z.1 hz.1 z.2⟩
  have hA : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc 0 T ×ˢ univ) :=
    (d5k F (e := fun _ => 0) contMDiff_const hU hρ).1.comp
      u7 hmap
  have hAx := eLc (uniqueDiffOn_Icc hT)
    (m := ∞) (by simp) hA
  refine ⟨hAx.div_const 2, ?_⟩
  intro t ht x
  have tJc : Function.Periodic (deriv (q t)) L := by
    intro y
    rw [← deriv_comp_add_const, show (fun z => q t (z + L)) = q t from funext (hper t ht)]
  have fIr : Function.Periodic (A t) L := by
    intro y
    dsimp only [A]
    rw [hper t ht y, tJc y]
  change deriv (A t) (x + L) / 2 = deriv (A t) x / 2
  rw [← deriv_comp_add_const, show (fun y => A t (y + L)) = A t from funext fIr]
theorem ohY (F : bY n M (Icc a b))
    {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (t : ℝ)
    {f : ℝ → W} (hf : ContDiff ℝ 2 f)
    (anG : ∀ x, f x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f x) (deriv f x) ≠ 0) :
    let c := fun y (_ : ℝ) => ρ (f y)
    let A := fun x => awC F ρ t (f x) (deriv f x)
    let v := oc F c t
    ∀ x, deriv A x / 2 = -(deriv v x / v x ^ 3) := by
  let c := fun y (_ : ℝ) => ρ (f y)
  let A := fun x => awC F ρ t (f x) (deriv f x)
  let v := oc F c t
  change ∀ x, deriv A x / 2 = -(deriv v x / v x ^ 3)
  have oD : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => c y t) :=
    (hρ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp_contMDiff
      hf.contMDiff (fun x => (anG x).1)
  have abx (x : ℝ) : jV (n := n) (fun y => c y t) x =
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f x) (deriv f x) := by
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (ρ ∘ f) x) 1 = _
    erw [mfderiv_comp x
      ((hρ.contMDiffAt (hU.mem_nhds (anG x).1)).mdifferentiableAt (by simp))
      ((hf.contMDiff x).mdifferentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
    rfl
  have ajq (x : ℝ) : jV (n := n) (fun y => c y t) x ≠ 0 := by
    rw [abx]
    exact (anG x).2
  have hv : ContDiff ℝ 1 v := fHM F c oD ajq
  have alA (x : ℝ) : 0 < v x := Real.sqrt_pos.mpr ((F.metric t).pos _ _ (ajq x))
  have hA : A = fun y => (v y ^ 2)⁻¹ := by
    funext y
    dsimp only [A, awC]
    rw [← abx y]
    exact congrArg (fun z : ℝ => z⁻¹) (oY.cr6 F c t y).symm
  intro x
  have hne : v x ≠ 0 := (alA x).ne'
  have hd : HasDerivAt A (-2 * deriv v x / v x ^ 3) x := by
    rw [hA]
    convert! (((hv.differentiable (by simp) x).hasDerivAt.pow 2).inv
      (pow_ne_zero 2 (alA x).ne')) using 1
    simp only [Pi.pow_apply]
    field_simp [hne]
    ring
  change deriv A x / 2 = -(deriv v x / v x ^ 3)
  rw [hd.deriv]
  ring
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tI2 (F : bY n M (Icc a b))
    {e : M → W} (he : Qr (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qo 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (q : ℝ → ℝ → M) {t x : ℝ}
    (oD : Qr 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => q y t))
    (htime : Qi 𝓘(ℝ, ℝ) (𝓡 n) (fun s => q x s) t)
    (aXY : deriv (fun s => e (q x s)) t =
      awC F ρ t (e (q x t)) (deriv (fun y => e (q y t)) x) •
          deriv (deriv (fun y => e (q y t))) x +
        aHn F e ρ t (e (q x t)) (deriv (fun y => e (q y t)) x)) :
    jV (fun s => q x s) t =
      (oc F q t x ^ 2)⁻¹ •
        adf (F.connection t) (fun y => q y t)
          (fun y => jV (fun z => q z t) y) x := by
  let p := q x t
  let D : Qm (𝓡 n) p →L[ℝ] W := mfderiv (𝓡 n) 𝓘(ℝ, W) e p
  let X := jV (n := n) (fun y => q y t) x
  let V := jV (n := n) (fun s => q x s) t
  let Y := adf (F.connection t) (fun y => q y t)
    (fun y => jV (fun z => q z t) y) x
  let H := auE (F.connection t) e p X X
  let A := (oc F q t x ^ 2)⁻¹
  obtain ⟨_hr, _hDr, hleft⟩ := boq he hU heU hρ hρe
  have oh1 : deriv (fun y => e (q y t)) x =
      D X := by
    have hc : fderiv ℝ (fun y => e (q y t)) x =
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e p).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun y => q y t) x) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp x (he.mdifferentiable (by simp)).mdifferentiableAt
        ((oD x).mdifferentiableAt (by norm_num))
    exact congrArg (fun D : ℝ →L[ℝ] W => D 1) hc
  have tI8 : deriv (fun s => e (q x s)) t =
      D V := by
    have hc : fderiv ℝ (fun s => e (q x s)) t =
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e p).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => q x s) t) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp t (he.mdifferentiable (by simp)).mdifferentiableAt htime
    exact congrArg (fun D : ℝ →L[ℝ] W => D 1) hc
  have hA : awC F ρ t (e (q x t))
      (deriv (fun y => e (q y t)) x) = A := by
    rw [oh1]
    unfold awC
    change ((F.metric t).inner (ρ (e p))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e p) (mfderiv (𝓡 n) 𝓘(ℝ, W) e p X))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e p) (mfderiv (𝓡 n) 𝓘(ℝ, W) e p X)))⁻¹ = A
    erw [hleft p X, hρe p]
    exact congrArg (fun z : ℝ => z⁻¹) (oY.cr6 F q t x).symm
  have hB : aHn F e ρ t (e (q x t))
      (deriv (fun y => e (q y t)) x) = -(A • H) := by
    unfold aHn
    rw [hA, oh1]
    change -(A • auE (F.connection t) e (ρ (e p))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e p) (mfderiv (𝓡 n) 𝓘(ℝ, W) e p X))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e p) (mfderiv (𝓡 n) 𝓘(ℝ, W) e p X))) = _
    erw [hleft p X, hρe p]
  have hacc : deriv (deriv (fun y => e (q y t))) x =
      H + D Y :=
    gqT (F.connection t) he oD x
  have hpush : D V = A • D Y := by
    rw [tI8, hA, hB, hacc, smul_add] at aXY
    calc
      _ = A • H + A • D Y + -(A • H) := aXY
      _ = _ := by abel
  have hpull := congrArg (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e p)) hpush
  dsimp only [D] at hpull
  erw [map_smul, hleft p V, hleft p Y] at hpull
  exact hpull
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Bundle Manifold
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem of5 [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K0 K1 K2 : ℝ}
    (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    (F.metric t).cV (c x t)
      (adf (F.connection t) (fun r => c x r)
        (fun r => adK F c r x) t - abb F c 2 t x) ≤
      2 * ah2 F c t x ^ 3 + (K0 + 4 * K2) * ah2 F c t x +
        4 * K1 + 2 * ah2 F c t x *
          (F.metric t).cV (c x t) (abb F c 1 t x) := by
  let p := c x t
  let g := F.metric t
  let D := F.connection t
  let S := afv F c t x
  let H := adK F c t x
  let B := abb F c 1 t x
  let Q := adf D (fun r => c x r)
    (fun r => adK F c r x) t - abb F c 2 t x
  let A : ℝ → ℝ := fun y => ajm F c t y + abB F c t y
  let k := ah2 F c t x
  let u := g.cV p B
  let N := g.cV p Q
  let C := 2 * k ^ 3 + (K0 + 4 * K2) * k + 4 * K1 + 2 * k * u
  have ht' := Ioo_subset_Icc_self ht
  have hv := aDl F c hc ht' x
  have hS : g.cV p S = 1 := bxQ F c hc ht' x
  have hH : g.cV p H = k := rfl
  have hB : g.cV p B = u := rfl
  have hN : g.cV p Q = N := rfl
  have hk : 0 ≤ k := bIe F c t x
  let : Bundle.RiemannianBundle (Qm (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hn (Z : Qm (𝓡 n) p) : ‖Z‖ = g.cV p Z := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  have hu : 0 ≤ u := by simpa only [hn, hB] using norm_nonneg B
  have hN0 : 0 ≤ N := by simpa only [hn, hN] using norm_nonneg Q
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have m5 : |D.e4 p S S| ≤ K2 := af6.e4 t ht' p S S hS.le hS.le
  have hA : |A x| ≤ K2 + k ^ 2 := by
    have hq := bOJ F c t x
    have hkq : k ^ 2 = abB F c t x := bLo F c t x
    change |D.e4 p S S + abB F c t x| ≤ _
    rw [hkq]
    apply abs_le.mpr
    constructor
    · linarith only [(abs_le.mp m5).1, hq]
    · linarith only [(abs_le.mp m5).2]
  have hDA : |ab4 F c t A x| ≤ K1 + 2 * K2 * k + 2 * k * u := by
    have hd := fcx F c hc af6 ht x
    change |deriv A x| ≤ oc F c t x * (K1 + 2 * K2 * k + 2 * k * u) at hd
    have heq : oc F c t x * ab4 F c t A x = deriv A x := by
      dsimp only [ab4]
      rw [← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
    rw [← heq, abs_mul, abs_of_pos hv] at hd
    exact (mul_le_mul_iff_right₀ hv).mp hd
  have hHZ : |g.inner p H Q| ≤ k * N := by
    change |inner ℝ H Q| ≤ k * N
    simpa only [hn, hH, hN] using abs_real_inner_le_norm H Q
  have hSZ : |g.inner p S Q| ≤ N := by
    change |inner ℝ S Q| ≤ N
    simpa only [hn, hS, hN, one_mul] using abs_real_inner_le_norm S Q
  have hRm : |D.jW p H S Q S| ≤ K0 * k * N := by
    have h := bz6 g D.wX
      (M04.isSmoothCovariantTensor_riemannEvaluation D) p
      (af6.cPK t ht' p) ![H, S, Q, S]
    simpa [aO.wX, Fin.prod_univ_succ,
      hH, hS, hN, mul_assoc] using h
  have cZr (w : Fin 3 → Qm (𝓡 n) p) :
      |D.j7 D.v9 p w| ≤
        K1 * ∏ i, g.cV p (w i) :=
    bz6 g (D.j7 D.v9)
      (M04.aBA D
        (M04.isSmoothCovariantTensor_ricciEvaluation D)) p
      (af6.e4_derivative t ht' p) w
  have ogi : |D.j7 D.v9 p ![S, S, Q]| ≤ K1 * N := by
    simpa [Fin.prod_univ_succ, hS, hN] using cZr ![S, S, Q]
  have ogj : |D.j7 D.v9 p ![Q, S, S]| ≤ K1 * N := by
    simpa [Fin.prod_univ_succ, hS, hN] using cZr ![Q, S, S]
  have hlead : |2 * A x * g.inner p H Q| ≤ 2 * (K2 + k ^ 2) * (k * N) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hHZ
      (abs_nonneg _) (by positivity)
  have hnorm : |ab4 F c t A x * g.inner p S Q| ≤
      (K1 + 2 * K2 * k + 2 * k * u) * N := by
    rw [abs_mul]
    exact mul_le_mul hDA hSZ (abs_nonneg _) (by positivity)
  have aoC := grx F c hc ht x Q
  have hpair : g.inner p Q Q = 2 * A x * g.inner p H Q +
      ab4 F c t A x * g.inner p S Q + D.jW p H S Q S -
        2 * D.j7 D.v9 p ![S, S, Q] +
          D.j7 D.v9 p ![Q, S, S] := by
    dsimp only at aoC
    change g.inner p
      (adf D (fun r => c x r)
        (fun r => adK F c r x) t) Q = _ at aoC
    calc
      g.inner p Q Q = g.inner p
          (adf D (fun r => c x r)
            (fun r => adK F c r x) t) Q -
          g.inner p (abb F c 2 t x) Q := by
        change inner ℝ
          (adf D (fun r => c x r)
            (fun r => adK F c r x) t - abb F c 2 t x) Q =
          inner ℝ _ Q - inner ℝ _ Q
        exact inner_sub_left _ _ _
      _ = _ := by linarith only [aoC]
  have habs : |g.inner p Q Q| ≤ C * N := by
    rw [hpair]
    apply abs_le.mpr
    dsimp only [C]
    constructor
    · nlinarith only [(abs_le.mp hlead).1, (abs_le.mp hnorm).1,
        (abs_le.mp hRm).1, (abs_le.mp ogi).2, (abs_le.mp ogj).1]
    · nlinarith only [(abs_le.mp hlead).2, (abs_le.mp hnorm).2,
        (abs_le.mp hRm).2, (abs_le.mp ogi).1, (abs_le.mp ogj).2]
  have hself : g.inner p Q Q = N ^ 2 := by
    change inner ℝ Q Q = N ^ 2
    simpa only [hn, hN] using real_inner_self_eq_norm_sq Q
  have aek : N ^ 2 ≤ C * N := by
    simpa only [hself, abs_of_nonneg (sq_nonneg N)] using habs
  change N ≤ C
  by_cases hz : N = 0
  · simpa only [hz] using hC
  · have hpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hz)
    nlinarith only [aek, hpos]
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T2Space M] {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tFj
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    {E1 E2 E3 : ℝ} (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hE3 : 0 ≤ E3)
    (hde : ∀ V : TangentSpace (𝓡 n) (c x t),
      Norm.norm (E := W) (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) V) ≤
        E1 * (F.metric t).cV (c x t) V)
    (hE : ∀ V Z : TangentSpace (𝓡 n) (c x t),
      ‖auE (F.connection t) e (c x t) V Z‖ ≤
        E2 * (F.metric t).cV (c x t) V * (F.metric t).cV (c x t) Z)
    (hT : ∀ V Y Z : TangentSpace (𝓡 n) (c x t),
      ‖WithLp.toLp 2 (fun k : ι => (F.connection t).j7
          (fun q w => (F.connection t).k8 (fun z => e z k) q (w 0) (w 1))
          (c x t) ![V, Y, Z])‖ ≤
        E3 * (F.metric t).cV (c x t) V * (F.metric t).cV (c x t) Y *
          (F.metric t).cV (c x t) Z) :
    let eta : ℝ → W := fun y =>
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y t) (adK F c t y)
    let v := oc F c t x
    let k := ah2 F c t x
    let h1 := (F.metric t).cV (c x t) (abb F c 1 t x)
    let h2 := (F.metric t).cV (c x t) (abb F c 2 t x)
    ‖deriv (deriv eta) x‖ ≤
      |deriv (oc F c t) x| * (E2 * k + E1 * h1) +
        v ^ 2 * (E3 * k + E2 * k ^ 2 + 2 * E2 * h1 + E1 * h2) := by
  have hb := kXw F c hc he 0 ht x
    hE1 hE2 hE3 hde hE hT
  dsimp only at hb ⊢
  simpa only [abb, ah2, RiemannianMetric.cV,
    abB, pow_two, mul_assoc] using hb
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle c9, W)
local notation "XR" => C(AddCircle c9, ℝ)
set_option maxHeartbeats 800000 in
theorem tE7
    (F : bY n M (Icc a b)) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (cn : ℕ → ℝ → ℝ → M) (hcn : ∀ j, aeE F (cn j))
    (Rn Sn Hn : ℕ → ℝ → X) (Vn Wn : ℕ → ℝ → XR)
    (a2L : ∀ j t, t ∈ Icc a b → ∀ x : ℝ,
      Rn j t (x : AddCircle c9) = e (cn j x t))
    (bz5 : ∀ j t, t ∈ Icc a b → ∀ x : ℝ, Sn j t (x : AddCircle c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (cn j x t) (afv F (cn j) t x))
    (biO : ∀ j t, t ∈ Icc a b → ∀ x : ℝ, Hn j t (x : AddCircle c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (cn j x t) (adK F (cn j) t x))
    (bmp : ∀ j t, t ∈ Icc a b → ∀ x : ℝ,
      Vn j t (x : AddCircle c9) = oc F (cn j) t x)
    (dOJ : ∀ j t, t ∈ Icc a b → ∀ x : ℝ,
      Wn j t (x : AddCircle c9) = deriv (oc F (cn j) t) x)
    (r s h : ℝ → X) (v g : ℝ → XR)
    (hr : ContinuousOn r (Icc a b)) (hs : ContinuousOn s (Icc a b))
    (hh : ContinuousOn h (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (_hg : ContinuousOn g (Icc a b))
    (hR : TendstoUniformlyOn Rn r atTop (Icc a b))
    (hS : TendstoUniformlyOn Sn s atTop (Icc a b))
    (hH : TendstoUniformlyOn Hn h atTop (Icc a b))
    (hV : TendstoUniformlyOn Vn v atTop (Icc a b))
    (hW : TendstoUniformlyOn Wn g atTop (Icc a b))
    (hrU : ∀ t ∈ Icc a b, ∀ x : ℝ, r t (x : AddCircle c9) ∈ U)
    (alA : ∀ t ∈ Icc a b, ∀ x : ℝ, 0 < v t (x : AddCircle c9)) :
    let c := fun (x t : ℝ) => ρ (r t (x : AddCircle c9))
    let p := fun (t x : ℝ) => v t (x : AddCircle c9) • s t (x : AddCircle c9)
    let Z := fun (t x : ℝ) => (v t (x : AddCircle c9)) ^ 2 •
      (h t (x : AddCircle c9) - aHn F e ρ t
        (r t (x : AddCircle c9)) (p t x)) +
      g t (x : AddCircle c9) • s t (x : AddCircle c9)
    akG F c (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ x : ℝ,
        HasDerivAt (fun y : ℝ => r t (y : AddCircle c9)) (p t x) x ∧
        HasDerivAt (p t) (Z t x) x ∧ oc F c t x = v t (x : AddCircle c9) ∧
        deriv (oc F c t) x = g t (x : AddCircle c9) ∧
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x) =
          h t (x : AddCircle c9)) ∧
      (∀ t ∈ Ioo a b, ∀ x : ℝ, HasDerivAt
        (fun u => r u (x : AddCircle c9)) (h t (x : AddCircle c9)) t) ∧
      ∀ ε > 0, ∃ d > 0, ∀ t ∈ Icc a b, t - a < d → ∀ x : ℝ,
        ‖HSub.hSub (α := W) (β := W) (γ := W)
          (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x))
          (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x a) (adK F c a x))‖ < ε := by
  classical
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  dsimp only
  let c := fun (x t : ℝ) => ρ (r t (x : AddCircle c9))
  let mulC (q : XR × X) : X :=
    ⟨fun z => q.1 z • q.2 z, q.1.continuous.smul q.2.continuous⟩
  have gru : Continuous mulC := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hscalar : Continuous (fun q : (XR × X) × AddCircle c9 => q.1.1 q.2) :=
      continuous_fst.fst.eval continuous_snd
    have bvj : Continuous (fun q : (XR × X) × AddCircle c9 => q.1.2 q.2) :=
      continuous_fst.snd.eval continuous_snd
    exact hscalar.smul bvj
  let Pn := fun j t => mulC (Vn j t, Sn j t)
  let p := fun t => mulC (v t, s t)
  have hp : ContinuousOn p (Icc a b) := gru.comp_continuousOn (hv.prodMk hs)
  have hab : a < b := by
    obtain ⟨u, hu, w, hw, hne⟩ := F.nontrivial
    by_contra hnot
    have heq : a = b := le_antisymm (hu.1.trans hu.2) (le_of_not_gt hnot)
    apply hne
    rw [← heq] at hu hw
    exact (le_antisymm hu.2 hu.1).trans (le_antisymm hw.2 hw.1).symm
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hleft := (boq he hU heU hρ hρe).2.2
  have z4 (j : ℕ) := b9I (b0q (hcn j)) he
  have ofZ (j : ℕ) :=
    epw (b0q (hcn j)) he
  have hW8 (f : ℝ → X)
      (hf : ContinuousOn f (Icc a b)) :
      ContinuousOn (fun z : ℝ × ℝ => f z.2 (z.1 : AddCircle c9))
        (univ ×ˢ Icc a b) :=
    (hf.comp continuous_snd.continuousOn (fun z hz => hz.2)).eval
      ((AddCircle.continuous_mk' c9).comp continuous_fst).continuousOn
  have hquot : IsOpenQuotientMap
      (fun z : Icc a b × ℝ => (z.1, (z.2 : AddCircle c9))) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  have cZq (j : ℕ) : ContinuousOn (Vn j) (Icc a b) := by
    have hlift : ContinuousOn (fun z : ℝ × ℝ => Vn j z.2 (z.1 : AddCircle c9))
        (univ ×ˢ Icc a b) :=
      (bdE F (cn j) (hcn j)).congr (fun z hz => bmp j z.2 hz.2 z.1)
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hquot.continuous_comp_iff.mp
      (hlift.comp_continuous
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
        (fun z => ⟨mem_univ _, z.1.2⟩))
  have fH0 (j : ℕ) : ContinuousOn (Sn j) (Icc a b) := by
    have hlift : ContinuousOn (fun z : ℝ × ℝ => Sn j z.2 (z.1 : AddCircle c9))
        (univ ×ˢ Icc a b) := by
      have hsp := (bdE F (cn j) (hcn j)).inv₀
        (fun z hz => (aDl F (cn j) (hcn j) hz.2 z.1).ne')
      apply (hsp.smul (z4 j).2.2.2.1).congr
      intro z hz
      change Sn j z.2 (z.1 : AddCircle c9) =
        (oc F (cn j) z.2 z.1)⁻¹ • deriv (fun y => e (cn j y z.2)) z.1
      rw [((z4 j).2.1 z.2 hz.2 z.1).deriv]
      rw [bz5 j z.2 hz.2 z.1, afv, map_smul]
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hquot.continuous_comp_iff.mp
      (hlift.comp_continuous
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
        (fun z => ⟨mem_univ _, z.1.2⟩))
  let Vm (j : ℕ) : C(Icc a b, XR) := ⟨fun t => Vn j t, (cZq j).domRestrict⟩
  let Sm (j : ℕ) : C(Icc a b, X) := ⟨fun t => Sn j t, (fH0 j).domRestrict⟩
  let vm : C(Icc a b, XR) := ⟨fun t => v t, hv.domRestrict⟩
  let sm : C(Icc a b, X) := ⟨fun t => s t, hs.domRestrict⟩
  let pmul (q : C(Icc a b, XR) × C(Icc a b, X)) : C(Icc a b, X) :=
    ⟨fun t => mulC (q.1 t, q.2 t), gru.comp (q.1.continuous.prodMk q.2.continuous)⟩
  have tE8 : Continuous pmul := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact gru.comp ((continuous_fst.fst.eval continuous_snd).prodMk
      (continuous_fst.snd.eval continuous_snd))
  have hP : TendstoUniformlyOn Pn p atTop (Icc a b) := by
    apply (hp.tendsto_domRestrict_iff_tendstoUniformlyOn
      (fun j => gru.comp_continuousOn ((cZq j).prodMk (fH0 j)))).mp
    exact (tE8.tendsto (vm, sm)).comp
      (((hv.tendsto_domRestrict_iff_tendstoUniformlyOn cZq).mpr hV).prodMk_nhds
        ((hs.tendsto_domRestrict_iff_tendstoUniformlyOn fH0).mpr hS))
  have a2N (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      e (c x t) = r t (x : AddCircle c9) := by
    have hz := (continuous_eval_const (x : AddCircle c9)).tendsto (r t)
      |>.comp (hR.tendsto_at ht)
    have anG : ∀ j, Rn j t (x : AddCircle c9) ∈ U := by
      intro j
      rw [a2L j t ht]
      exact heU (mem_range_self _)
    have hpost := ((he.continuous.comp_continuousOn hρ.continuousOn)
      _ (hrU t ht x)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall anG⟩)
    have heq : ∀ j, e (ρ (Rn j t (x : AddCircle c9))) =
        Rn j t (x : AddCircle c9) := by
      intro j
      rw [a2L j t ht, hρe]
    exact tendsto_nhds_unique (hpost.congr' (Eventually.of_forall heq)) hz
  have d7 := (cG1 F hU hρ
    (f := fun _ => 0) contMDiff_const).1.continuousOn
  have hunit (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      (F.metric t).inner (c x t)
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t (x : AddCircle c9))
          (s t (x : AddCircle c9)))
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t (x : AddCircle c9))
          (s t (x : AddCircle c9))) = 1 := by
    have hRz := (continuous_eval_const (x : AddCircle c9)).tendsto (r t)
      |>.comp (hR.tendsto_at ht)
    have hSz := (continuous_eval_const (x : AddCircle c9)).tendsto (s t)
      |>.comp (hS.tendsto_at ht)
    have anG (j : ℕ) : ((t, Rn j t (x : AddCircle c9)),
        Sn j t (x : AddCircle c9)) ∈ ((Icc a b ×ˢ U) ×ˢ univ) := by
      refine ⟨⟨ht, ?_⟩, mem_univ _⟩
      change Rn j t (x : AddCircle c9) ∈ U
      rw [a2L j t ht]
      exact heU (mem_range_self _)
    have hlim := (d7 ((t, r t (x : AddCircle c9)), s t (x : AddCircle c9))
      ⟨⟨ht, hrU t ht x⟩, mem_univ _⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_nhds.prodMk_nhds hRz).prodMk_nhds hSz,
          Eventually.of_forall anG⟩)
    have heq (j : ℕ) : (F.metric t).inner (ρ (Rn j t (x : AddCircle c9)))
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (Rn j t (x : AddCircle c9))
          (Sn j t (x : AddCircle c9)))
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (Rn j t (x : AddCircle c9))
          (Sn j t (x : AddCircle c9))) = 1 := by
      rw [a2L j t ht, bz5 j t ht, hleft, hρe]
      exact jpG F (cn j) (hcn j) ht x
    exact tendsto_nhds_unique (hlim.congr' (Eventually.of_forall heq)) tendsto_const_nhds
  have kX5 (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      HasDerivAt (fun y : ℝ => Rn j t (y : AddCircle c9))
        (Pn j t (x : AddCircle c9)) x := by
    have hd := (z4 j).2.1 t ht x
    have abx : jV (fun y => cn j y t) x =
        oc F (cn j) t x • afv F (cn j) t x := by
      simp only [afv, smul_smul,
        mul_inv_cancel₀ (aDl F (cn j) (hcn j) ht x).ne', one_smul]
    rw [abx, map_smul] at hd
    change HasDerivAt _ (Vn j t (x : AddCircle c9) •
      Sn j t (x : AddCircle c9)) x
    rw [bmp j t ht, bz5 j t ht]
    exact hd.congr_of_eventuallyEq (Eventually.of_forall (a2L j t ht))
  have fO (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      HasDerivAt (fun y : ℝ => r t (y : AddCircle c9))
        (p t (x : AddCircle c9)) x :=
    hasDerivAt_of_tendstoUniformly
      ((ContinuousMap.tendsto_iff_tendstoUniformly.mp (hP.tendsto_at ht)).comp
        (fun y : ℝ => (y : AddCircle c9)))
      (Eventually.of_forall (fun j y => kX5 j t ht y))
      (fun y => (continuous_eval_const (y : AddCircle c9)).tendsto (r t)
        |>.comp (hR.tendsto_at ht)) x
  have tE9 (t : ℝ) (ht : t ∈ Icc a b) :
      ContDiff ℝ 1 (fun x : ℝ => r t (x : AddCircle c9)) := by
    apply contDiff_one_iff_hasFDerivAt.mpr
    refine ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (p t (x : AddCircle c9)),
      (ContinuousLinearMap.smulRightL ℝ ℝ W 1).continuous.comp
        ((p t).continuous.comp (AddCircle.continuous_mk' c9)), ?_⟩
    exact fun x => (fO t ht x).hasFDerivAt
  have tFa (t : ℝ) (ht : t ∈ Icc a b) :
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun x => c x t) :=
    (hρ.of_le (by norm_num)).comp_contMDiff (tE9 t ht).contMDiff (hrU t ht)
  have abx (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      jV (fun y => c y t) x =
        v t (x : AddCircle c9) • mfderiv 𝓘(ℝ, W) (𝓡 n) ρ
          (r t (x : AddCircle c9)) (s t (x : AddCircle c9)) := by
    have hchain := mfderiv_comp x
      ((hρ.contMDiffAt (hU.mem_nhds (hrU t ht x))).mdifferentiableAt (by simp))
      (fO t ht x).differentiableAt.mdifferentiableAt
    have hv := congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓡 n) (c x t) => L 1) hchain
    rw [mfderiv_eq_fderiv, (fO t ht x).hasFDerivAt.fderiv] at hv
    change jV (fun y => c y t) x =
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t (x : AddCircle c9))
        ((1 : ℝ) • p t (x : AddCircle c9)) at hv
    simpa only [one_smul, p, mulC, ContinuousMap.coe_mk, map_smul] using! hv
  have ajq (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      (jV (fun y => c y t) x : TangentSpace (𝓡 n) (c x t)) ≠ 0 := by
    have hv := abx t ht x
    rw [hv]
    apply smul_ne_zero (alA t ht x).ne'
    intro hz
    simpa [hz] using hunit t ht x
  have oM (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      oc F c t x = v t (x : AddCircle c9) := by
    change Real.sqrt ((F.metric t).inner (c x t)
      (jV (fun y => c y t) x) (jV (fun y => c y t) x)) = _
    rw [abx t ht x]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hunit t ht x]
    simp only [mul_one]
    rw [← pow_two, Real.sqrt_sq (alA t ht x).le]
  have tFb (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      HasDerivAt (fun y : ℝ => v t (y : AddCircle c9))
        (g t (x : AddCircle c9)) x := by
    apply hasDerivAt_of_tendstoUniformly
      ((ContinuousMap.tendsto_iff_tendstoUniformly.mp (hW.tendsto_at ht)).comp
        (fun y : ℝ => (y : AddCircle c9)))
      (Eventually.of_forall (fun j y => ?_))
      (fun y => (continuous_eval_const (y : AddCircle c9)).tendsto (v t)
        |>.comp (hV.tendsto_at ht)) x
    change HasDerivAt (fun z : ℝ => (Vn j t) (z : AddCircle c9))
      ((Wn j t) (y : AddCircle c9)) y
    rw [dOJ j t ht]
    exact (((fHM F (cn j) ((b0q (hcn j)).wA_regular t ht)
      ((hcn j).immersed t ht)).differentiable (by simp)) y).hasDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall (bmp j t ht))
  have oR (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      deriv (oc F c t) x = g t (x : AddCircle c9) := by
    rw [show oc F c t = (fun y : ℝ => v t (y : AddCircle c9)) from
      funext (oM t ht)]
    exact (tFb t ht x).deriv
  have of0 (q : ℝ → M) (hq : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 q) (x : ℝ) :
      HasDerivAt (fun y => e (q y)) (mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x)
        (jV q x) : W) x := by
    have hd :=
      (((he.of_le (by norm_num)).comp hq).contDiff.differentiable (by norm_num) x).hasDerivAt
    have hchain := mfderiv_comp x (he.mdifferentiable (by simp)).mdifferentiableAt
      ((hq x).mdifferentiableAt (by norm_num))
    rw [mfderiv_eq_fderiv] at hchain
    exact hd.congr_deriv (congrArg (fun L : ℝ →L[ℝ] W => L 1) hchain)
  have hpush (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (jV (fun y => c y t) x) =
        p t (x : AddCircle c9) :=
    ((of0 (fun y => c y t) (tFa t ht) x).congr_of_eventuallyEq
      (Eventually.of_forall (fun y => (a2N t ht y).symm))).unique (fO t ht x)
  have tFc (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (afv F c t x) =
        s t (x : AddCircle c9) := by
    rw [afv, map_smul, hpush t ht x, oM t ht x]
    simp only [p, mulC, ContinuousMap.coe_mk]
    rw [smul_smul, inv_mul_cancel₀ (alA t ht x).ne', one_smul]
  have z8 (q : ℝ → ℝ → M) {t : ℝ}
      (hq : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => q y t))
      (hqi : ∀ x, jV (n := n) (fun y => q y t) x ≠ 0) (x : ℝ) :
      deriv (deriv (fun y => e (q y t))) x =
        HAdd.hAdd (α := W) (β := W) (γ := W)
          (oc F q t x ^ 2 •
            HSub.hSub (α := W) (β := W) (γ := W)
              (mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t)
                (adK F q t x) : W)
              (aHn F e ρ t (e (q x t))
                (deriv (fun y => e (q y t)) x)))
          (deriv (oc F q t) x •
            (mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t)
              (afv F q t x) : W)) := by
    have hvq := (Real.sqrt_pos.mpr ((F.metric t).pos _ _ (hqi x))).ne'
    have tFd : oc F q t x ≠ 0 := by
      change Real.sqrt _ ≠ 0
      exact hvq
    have of1 := (of0 (fun y => q y t) (hq.of_le (by norm_num)) x).deriv
    have hB : aHn F e ρ t (e (q x t)) (deriv (fun y => e (q y t)) x) =
        -((oc F q t x ^ 2)⁻¹ • auE (F.connection t) e (q x t)
          (jV (fun y => q y t) x) (jV (fun y => q y t) x)) := by
      dsimp only [aHn, awC]
      rw [of1, hleft, hρe, ← cr6]
    have kq := fHL F he q hq hqi x
    have hS : (mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t) (afv F q t x) : W) =
        (oc F q t x)⁻¹ • deriv (fun y => e (q y t)) x := by
      rw [afv, map_smul, of1]
    rw [hB]
    ext i
    have hi := congrArg (fun z : W => z i) kq
    have hiS := congrArg (fun z : W => z i) hS
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul] at hi hiS ⊢
    change _ = oc F q t x ^ 2 * (_ - _) +
      deriv (oc F q t) x *
        ((mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t)
          (afv F q t x) : W).ofLp i)
    change _ = (oc F q t x ^ 2)⁻¹ * (_ - _) -
      (deriv (oc F q t) x / oc F q t x ^ 3) * _ at hi
    rw [hiS] at ⊢
    field_simp [hvq, tFd] at hi hiS ⊢
    nlinarith [hi, hiS]
  let Ω : Set (W × W) := {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
  have kXH (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (z : AddCircle c9) :
      (Rn j t z, Pn j t z) ∈ Ω := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨by rw [a2L j t ht]; exact heU (mem_range_self _), ?_⟩
    let E := NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (cn j x t))
    have dlQ :
        E.symm (Sn j t (x : AddCircle c9)) =
          mfderiv (𝓡 n) 𝓘(ℝ, W) e (cn j x t)
            (afv F (cn j) t x) := by
      have tFe := congrArg E.symm (bz5 j t ht x)
      exact tFe
    change mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (Rn j t (x : AddCircle c9))
      (Vn j t (x : AddCircle c9) •
        E.symm (Sn j t (x : AddCircle c9))) ≠ 0
    rw [a2L j t ht, bmp j t ht, dlQ, ← map_smul, hleft,
      afv, smul_smul, mul_inv_cancel₀ (aDl F (cn j) (hcn j) ht x).ne',
      one_smul]
    exact (hcn j).immersed t ht x
  have anG (t : ℝ) (ht : t ∈ Icc a b) (z : AddCircle c9) :
      (r t z, p t z) ∈ Ω := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨hrU t ht x, ?_⟩
    change mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t (x : AddCircle c9))
      (v t (x : AddCircle c9) • s t (x : AddCircle c9)) ≠ 0
    rw [map_smul, ← abx t ht x]
    exact ajq t ht x
  have hpair : Continuous (fun q : X × X => q.1.prodMk q.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_fst.fst.eval continuous_snd).prodMk
      (continuous_fst.snd.eval continuous_snd)
  have hcoeff := (d5k F he hU hρ).2.1.continuousOn
  let Bc (t : ℝ) (ht : t ∈ Icc a b) : C(Ω, W) :=
    ⟨fun z => aHn F e ρ t z.1.1 z.1.2,
      hcoeff.comp_continuous
        ((continuous_const.prodMk continuous_subtype_val.fst).prodMk continuous_subtype_val.snd)
        (fun z => ⟨ht, z.2.1, z.2.2⟩)⟩
  let Zc (t : ℝ) (ht : t ∈ Icc a b) : X :=
    mulC ((v t) ^ 2, h t - (Bc t ht).comp
      ⟨fun z => ⟨(r t z, p t z), anG t ht z⟩,
        ((r t).continuous.prodMk (p t).continuous).subtype_mk _⟩) + mulC (g t, s t)
  have kJ (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      HasDerivAt (fun y : ℝ => p t (y : AddCircle c9))
        (Zc t ht (x : AddCircle c9)) x := by
    let qn (j : ℕ) : C(AddCircle c9, Ω) :=
      ⟨fun z => ⟨(Rn j t z, Pn j t z), kXH j t ht z⟩,
        ((Rn j t).continuous.prodMk (Pn j t).continuous).subtype_mk _⟩
    let q : C(AddCircle c9, Ω) :=
      ⟨fun z => ⟨(r t z, p t z), anG t ht z⟩,
        ((r t).continuous.prodMk (p t).continuous).subtype_mk _⟩
    let inc : C(Ω, W × W) := ⟨Subtype.val, continuous_subtype_val⟩
    have hq : Tendsto qn atTop (𝓝 q) :=
      (inc.isEmbedding_postcomp Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr
        ((hpair.tendsto _).comp ((hR.tendsto_at ht).prodMk_nhds (hP.tendsto_at ht)))
    let zn (j : ℕ) : X := mulC ((Vn j t) ^ 2, Hn j t - (Bc t ht).comp (qn j)) +
      mulC (Wn j t, Sn j t)
    have hz : Tendsto zn atTop (𝓝 (Zc t ht)) :=
      ((gru.tendsto _).comp (((hV.tendsto_at ht).pow 2).prodMk_nhds
        ((hH.tendsto_at ht).sub ((Bc t ht).continuous_postcomp.tendsto _ |>.comp hq)))).add
      ((gru.tendsto _).comp ((hW.tendsto_at ht).prodMk_nhds (hS.tendsto_at ht)))
    apply hasDerivAt_of_tendstoUniformly
      ((ContinuousMap.tendsto_iff_tendstoUniformly.mp hz).comp
        (fun y : ℝ => (y : AddCircle c9)))
      (Eventually.of_forall (fun j y => ?_))
      (fun y => (continuous_eval_const (y : AddCircle c9)).tendsto (p t)
        |>.comp (hP.tendsto_at ht)) x
    have d5q := (b0q (hcn j)).wA_regular t ht
    have hd := (((z4 j).1 t ht).deriv' (n := 1)).differentiable (by norm_num) y
    have heq : (fun y : ℝ => Pn j t (y : AddCircle c9)) =
        deriv (fun y => e (cn j y t)) := by
      funext y
      exact (kX5 j t ht y).deriv.symm.trans
        (congrArg (fun f : ℝ → W => deriv f y) (funext (a2L j t ht)))
    change HasDerivAt (fun y : ℝ => Pn j t (y : AddCircle c9)) _ y
    rw [heq]
    apply hd.hasDerivAt.congr_deriv
    rw [z8 (cn j) d5q ((hcn j).immersed t ht) y]
    change _ = Vn j t (y : AddCircle c9) ^ 2 •
      (Hn j t (y : AddCircle c9) - aHn F e ρ t
        (Rn j t (y : AddCircle c9)) (Pn j t (y : AddCircle c9))) +
      Wn j t (y : AddCircle c9) • Sn j t (y : AddCircle c9)
    rw [bmp j t ht, biO j t ht, a2L j t ht, dOJ j t ht, bz5 j t ht,
      congrFun heq y]
  have czo (t : ℝ) (ht : t ∈ Icc a b) :
      ContDiff ℝ 1 (fun x : ℝ => p t (x : AddCircle c9)) := by
    apply contDiff_one_iff_hasFDerivAt.mpr
    refine ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (Zc t ht (x : AddCircle c9)),
      (ContinuousLinearMap.smulRightL ℝ ℝ W 1).continuous.comp
        ((Zc t ht).continuous.comp (AddCircle.continuous_mk' c9)), ?_⟩
    exact fun x => (kJ t ht x).hasFDerivAt
  have tFf (t : ℝ) (ht : t ∈ Icc a b) :
      ContDiff ℝ 2 (fun x : ℝ => r t (x : AddCircle c9)) := by
    apply (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr
    exact ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (p t (x : AddCircle c9)),
      (ContinuousLinearMap.smulRightL ℝ ℝ W 1).contDiff.comp (czo t ht),
      fun x => (fO t ht x).hasFDerivAt⟩
  have of2 (t : ℝ) (ht : t ∈ Icc a b) :
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun x => c x t) :=
    (hρ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp_contMDiff
      (tFf t ht).contMDiff (hrU t ht)
  have kq (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x) =
        h t (x : AddCircle c9) := by
    have hacc := z8 c (of2 t ht) (ajq t ht) x
    have heq : (fun y => e (c y t)) = (fun y : ℝ => r t (y : AddCircle c9)) :=
      funext (a2N t ht)
    have hder : deriv (fun y : ℝ => r t (y : AddCircle c9)) =
        (fun y : ℝ => p t (y : AddCircle c9)) := funext fun y => (fO t ht y).deriv
    rw [heq, hder, (kJ t ht x).deriv, oM t ht x, oR t ht x,
      tFc t ht x, a2N t ht x] at hacc
    change (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t)
      (adK F c t x) : W) = (h t (x : AddCircle c9) : W)
    apply PiLp.ext
    intro i
    have hi := congrArg (fun z : W => z i) hacc
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    have hi' := add_right_cancel hi
    have hi'' := mul_left_cancel₀ (pow_ne_zero 2 (alA t ht x).ne') hi'
    change (h t (x : AddCircle c9)).ofLp i -
        (aHn F e ρ t (r t (x : AddCircle c9))
          (p t (x : AddCircle c9))).ofLp i =
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t)
        (adK F c t x) : W).ofLp i -
        (aHn F e ρ t (r t (x : AddCircle c9))
          (p t (x : AddCircle c9))).ofLp i at hi''
    exact (sub_left_inj.mp hi'').symm
  have of3 (fn : ℕ → ℝ → X) (f : ℝ → X)
      (hf : TendstoUniformlyOn fn f atTop (Icc a b)) :
      TendstoUniformlyOn (fun (j : ℕ) (z : ℝ × ℝ) => fn j z.2 (z.1 : AddCircle c9))
        (fun z : ℝ × ℝ => f z.2 (z.1 : AddCircle c9)) atTop (univ ×ˢ Icc a b) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf ε hε] with j hj
    intro z hz
    exact (ContinuousMap.dist_apply_le_dist (f := f z.2) (g := fn j z.2)
      (z.1 : AddCircle c9)).trans_lt (hj z.2 hz.2)
  let L1 : W →L[ℝ] ((ℝ × ℝ) →L[ℝ] W) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) W (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let L2 : W →L[ℝ] ((ℝ × ℝ) →L[ℝ] W) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) W (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Dn := fun (j : ℕ) (z : ℝ × ℝ) => L1 (Pn j z.2 (z.1 : AddCircle c9)) +
    L2 (Hn j z.2 (z.1 : AddCircle c9))
  let D := fun z : ℝ × ℝ => L1 (p z.2 (z.1 : AddCircle c9)) +
    L2 (h z.2 (z.1 : AddCircle c9))
  let O := (univ ×ˢ Ioo a b : Set (ℝ × ℝ))
  have hO : IsOpen O := isOpen_univ.prod isOpen_Ioo
  have ck4 : TendstoUniformlyOn Dn D atTop O :=
    ((L1.uniformContinuous.comp_tendstoUniformlyOn (of3 Pn p hP)).add
      (L2.uniformContinuous.comp_tendstoUniformlyOn (of3 Hn h hH))).mono
        (prod_mono_right Ioo_subset_Icc_self)
  have dOL : ContinuousOn D O :=
    ((L1.continuous.comp_continuousOn (hW8 p hp)).add
      (L2.continuous.comp_continuousOn (hW8 h hh))).mono
        (prod_mono_right Ioo_subset_Icc_self)
  have hXg (j : ℕ) (z : ℝ × ℝ) (hz : z ∈ O) :
      HasFDerivAt (fun w : ℝ × ℝ => Rn j w.2 (w.1 : AddCircle c9)) (Dn j z) z := by
    have hd0 := ((ofZ j).1.contDiffAt
      ((isOpen_univ.prod isOpen_interior).mem_nhds
        ⟨mem_univ _, by simpa only [interior_Icc] using hz.2⟩)).differentiableAt (by norm_num)
    have hd := hd0.hasFDerivAt
    have hdx := (hd.comp_hasDerivAt z.1 ((hasDerivAt_id z.1).prodMk
      (hasDerivAt_const z.1 z.2))).unique (by
        simpa +instances only [Function.comp_def, id_eq] using!
          (z4 j).2.1 z.2 (Ioo_subset_Icc_self hz.2) z.1)
    have hdt := (hd.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk
      (hasDerivAt_id z.2))).unique (by
        simpa +instances only [Function.comp_def, id_eq] using!
          ((ofZ j).2 z.2 (by simpa only [interior_Icc] using hz.2) z.1))
    have tFg : fderiv ℝ (fun w : ℝ × ℝ => e (cn j w.1 w.2)) z (1, 0) =
        Pn j z.2 (z.1 : AddCircle c9) := by
      have kLx := kX5 j z.2 (Ioo_subset_Icc_self hz.2) z.1
      have hhj := kLx.congr_of_eventuallyEq
        (Eventually.of_forall (fun y => (a2L j z.2 (Ioo_subset_Icc_self hz.2) y).symm))
      exact hdx.trans (((z4 j).2.1 z.2 (Ioo_subset_Icc_self hz.2) z.1).unique hhj)
    have hdt' : fderiv ℝ (fun w : ℝ × ℝ => e (cn j w.1 w.2)) z (0, 1) =
        Hn j z.2 (z.1 : AddCircle c9) :=
      hdt.trans (biO j z.2 (Ioo_subset_Icc_self hz.2) z.1).symm
    have aj7 : fderiv ℝ (fun w : ℝ × ℝ => e (cn j w.1 w.2)) z = Dn j z := by
      apply ContinuousLinearMap.ext
      intro w
      rw [show w = w.1 • (1, 0) + w.2 • (0, 1) by ext <;> simp]
      simp only [map_add, map_smul, tFg, hdt']
      simp [Dn, L1, L2]
    apply (hd.congr_fderiv aj7).congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hz] with w hw
    exact a2L j w.2 (Ioo_subset_Icc_self hw.2) w.1
  have of4 (z : ℝ × ℝ) (hz : z ∈ O) :
      HasFDerivAt (fun w : ℝ × ℝ => r w.2 (w.1 : AddCircle c9)) (D z) z :=
    hasFDerivAt_of_tendstoUniformlyOn hO ck4 hXg
      (fun w hw => (continuous_eval_const (w.1 : AddCircle c9)).tendsto (r w.2)
        |>.comp (hR.tendsto_at (Ioo_subset_Icc_self hw.2))) hz
  have tFh : ContDiffOn ℝ 1
      (fun z : ℝ × ℝ => r z.2 (z.1 : AddCircle c9)) O := by
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0)
      hO.uniqueDiffOn).mpr
    exact ⟨by norm_num, D, contDiffOn_zero.mpr dOL,
      fun z hz => (of4 z hz).hasFDerivWithinAt⟩
  have htime (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      HasDerivAt (fun u => r u (x : AddCircle c9))
        (h t (x : AddCircle c9)) t := by
    have hd := (of4 (x, t) ⟨mem_univ _, ht⟩).comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    simpa +instances [D, L1, L2, Function.comp_def] using! hd
  have cPV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n) 1
      (fun z : ℝ × ℝ => c z.1 z.2) O :=
    (hρ.of_le (by norm_num)).comp tFh.contMDiffOn
      (fun z hz => hrU z.2 (Ioo_subset_Icc_self hz.2) z.1)
  have bH6 : ContinuousOn (fun z : ℝ × ℝ => c z.1 z.2) (univ ×ˢ Icc a b) :=
    hρ.continuousOn.comp (hW8 r hr) (fun z hz => hrU z.2 hz.2 z.1)
  have tFi : akG F c (Icc a b) := by
    refine ⟨Subset.rfl, ?_, of2, ?_, ajq, bH6, ?_, ?_, ?_⟩
    · intro t _ x
      simp only [c, AddCircle.coe_add_period]
    · simpa only [interior_Icc] using cPV
    · apply d5g he hU heU hρ hρe
        (fun z : ℝ × ℝ => c z.1 z.2)
        (fun z => jV (fun y => c y z.2) z.1) bH6
      exact (hW8 p hp).congr (fun z hz => hpush z.2 hz.2 z.1)
    · apply d5g he hU heU hρ hρe
        (fun z : ℝ × ℝ => c z.1 z.2)
        (fun z => adK F c z.2 z.1) bH6
      exact (hW8 h hh).congr (fun z hz => kq z.2 hz.2 z.1)
    · intro t ht x
      have ht' : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
      have hd := htime t ht' x
      have hchain := mfderiv_comp t
        ((hρ.contMDiffAt (hU.mem_nhds (hrU t (Ioo_subset_Icc_self ht') x))).mdifferentiableAt
          (by simp)) hd.differentiableAt.mdifferentiableAt
      have hval := congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓡 n) (c x t) => L 1) hchain
      rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at hval
      change jV (fun u => c x u) t =
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t (x : AddCircle c9))
          ((1 : ℝ) • h t (x : AddCircle c9)) at hval
      have b0b : jV (fun u => c x u) t =
          mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t (x : AddCircle c9))
            (h t (x : AddCircle c9)) := by
        simpa only [one_smul] using! hval
      rw [← kq t (Ioo_subset_Icc_self ht') x, ← a2N t (Ioo_subset_Icc_self ht') x,
        hleft] at b0b
      exact b0b
  refine ⟨tFi, fun t ht x => ⟨fO t ht x, kJ t ht x,
    oM t ht x, oR t ht x, kq t ht x⟩, htime, ?_⟩
  intro ε hε
  obtain ⟨d, hd, hmod⟩ := Metric.continuousWithinAt_iff.mp (hh a ha) ε hε
  refine ⟨d, hd, ?_⟩
  intro t ht htd x
  rw [kq t ht x, kq a ha x]
  have hdist : dist t a < d := by
    simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] using htd
  have hb := (ContinuousMap.dist_apply_le_dist (f := h t) (g := h a)
    (x : AddCircle c9)).trans_lt (hmod ht hdist)
  simpa only [dist_eq_norm] using! hb
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem kXQ [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K R J v0 : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hJ : 0 ≤ J) (hv0 : 0 < v0)
    (af6 : awg F K K K)
    (awR : ∀ y, oc F c a y = v0)
    (bdD : ∀ r ∈ Ioo a b, ∀ y, abB F c r y ≤ R)
    (cr2 : ∀ r ∈ Ioo a b, ∀ y,
      (F.metric r).cV (c y r) (abb F c 1 r y) ≤
        J / Real.sqrt (r - a))
    {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) :
    deriv (oc F c t) x = -oc F c t x *
      ∫ r in a..t,
        deriv (fun y => ajm F c r y + abB F c r y) x := by
  let V := v0 * Real.exp ((K + R) * (b - a))
  let A : ℝ × ℝ → ℝ := fun z =>
    ajm F c z.2 z.1 + abB F c z.2 z.1
  let Ax : ℝ × ℝ → ℝ := M08.aue A
  let B : ℝ → ℝ := fun r => V * (K + 2 * K * Real.sqrt R) +
    (2 * V * Real.sqrt R * J) * (r - a) ^ (-(1 / 2 : ℝ))
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hV (r : ℝ) (hr : r ∈ Icc a b) (y : ℝ) : oc F c r y ≤ V := by
    have h := (dy5 F c hc af6 y
      (fun s hs => bdD s hs y) ha hr hr.1).2
    rw [awR] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 a) (add_nonneg hK hR))) hv0.le)
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hA : Qf ℝ ∞ A (univ ×ˢ Ioo a b) :=
    czi F c hc
  have hAx : Qf ℝ ∞ Ax (univ ×ˢ Ioo a b) :=
    M08.b48 hopen A hA
  have hdiff (r : ℝ) (hr : r ∈ Ioo a b) (y : ℝ) :
      Qn (fun y => A (y, r)) (Ax (y, r)) y := by
    have hmem : (y, r) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, hr⟩
    have hd : Ja ℝ A (y, r) :=
      (hA.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    exact M08.bkj A (p := (y, r)) hd
  have hbound (r : ℝ) (hr : r ∈ Ioo a b) (y : ℝ) : ‖Ax (y, r)‖ ≤ B r := by
    have hk0 := bIe F c r y
    have hk : ah2 F c r y ≤ Real.sqrt R := by
      nlinarith only [bLo F c r y, bdD r hr y,
        Real.sq_sqrt hR, Real.sqrt_nonneg R]
    have hu : 0 ≤ J / Real.sqrt (r - a) := div_nonneg hJ (Real.sqrt_nonneg _)
    have hco : K + 2 * K * ah2 F c r y +
        2 * ah2 F c r y *
          (F.metric r).cV (c y r) (abb F c 1 r y) ≤
        K + 2 * K * Real.sqrt R + 2 * Real.sqrt R * (J / Real.sqrt (r - a)) := by
      apply add_le_add
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk
          (show 0 ≤ 2 * K by positivity))
      · exact (mul_le_mul_of_nonneg_left (cr2 r hr y) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hu)
    have eLa : 0 ≤ K + 2 * K * Real.sqrt R +
        2 * Real.sqrt R * (J / Real.sqrt (r - a)) := by positivity
    have hp : (r - a) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (r - a))⁻¹ := by
      rw [Real.rpow_neg (sub_nonneg.mpr hr.1.le), ← Real.sqrt_eq_rpow]
    rw [Real.norm_eq_abs, ← (hdiff r hr y).deriv]
    calc
      _ ≤ oc F c r y *
          (K + 2 * K * ah2 F c r y + 2 * ah2 F c r y *
            (F.metric r).cV (c y r) (abb F c 1 r y)) :=
        fcx F c hc af6 hr y
      _ ≤ oc F c r y *
          (K + 2 * K * Real.sqrt R + 2 * Real.sqrt R * (J / Real.sqrt (r - a))) :=
        mul_le_mul_of_nonneg_left hco (aPJ F c r y)
      _ ≤ V * (K + 2 * K * Real.sqrt R +
          2 * Real.sqrt R * (J / Real.sqrt (r - a))) :=
        mul_le_mul_of_nonneg_right (hV r (Ioo_subset_Icc_self hr) y) eLa
      _ = B r := by dsimp only [B]; rw [hp]; ring
  have hpow : Qx (fun r : ℝ => (r - a) ^ (-(1 / 2 : ℝ))) volume a t := by
    simpa only [zero_add, sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - a)
        (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_right a
  have hB : Qx B volume a t :=
    intervalIntegrable_const.add (hpow.const_mul _)
  have hAint (y : ℝ) : Qx (fun r => A (y, r)) volume a t :=
    kWJ F c hc af6 y
      (fun r hr => bdD r hr y) ha ht ht.1
  have kWK : AEStronglyMeasurable (fun r => Ax (x, r))
      (volume.restrict (uIoc a t)) := by
    rw [uIoc_of_le ht.1, ← restrict_Ioo_eq_restrict_Ioc]
    have sO : Qc (fun r : ℝ => (x, r)) := continuous_const.prodMk continuous_id
    have hmaps : MapsTo (fun r : ℝ => (x, r)) (Ioo a t) (univ ×ˢ Ioo a b) := by
      intro r hr
      exact ⟨mem_univ _, hr.1, hr.2.trans_le ht.2⟩
    have hcont : Qh (fun r => Ax (x, r)) (Ioo a t) := by
      simpa only [Function.comp_def] using hAx.continuousOn.comp sO.continuousOn hmaps
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y r => A (y, r)) (F' := fun y r => Ax (y, r))
    (x₀ := x) (s := univ) (bound := B) (a := a) (b := t)
    (by simp) (Eventually.of_forall fun y => (hAint y).def'.aestronglyMeasurable)
    (hAint x) kWK (by
      filter_upwards [volume.ae_ne t] with r hrt
      intro hr y _
      rw [uIoc_of_le ht.1] at hr
      exact hbound r ⟨hr.1, (lt_of_le_of_ne hr.2 hrt).trans_le ht.2⟩ y)
    hB (by
      filter_upwards [volume.ae_ne t] with r hrt
      intro hr y _
      rw [uIoc_of_le ht.1] at hr
      exact hdiff r ⟨hr.1, (lt_of_le_of_ne hr.2 hrt).trans_le ht.2⟩ y)
  have heq (y : ℝ) : Real.log (oc F c t y) =
      Real.log v0 - ∫ r in a..t, A (y, r) := by
    rw [jo2 F c hc af6 y
      (fun r hr => bdD r hr y) ha ht ht.1, awR]
  have hlog := ((c8U F c hc ht).differentiable (by norm_num) x).hasDerivAt.log
    (aDl F c hc ht x).ne'
  have kWM := (hderiv.2.const_sub (Real.log v0)).congr_of_eventuallyEq
    (Eventually.of_forall heq)
  have hI : (∫ r in a..t, Ax (x, r)) =
      ∫ r in a..t,
        deriv (fun y => ajm F c r y + abB F c r y) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne t] with r hrt
    intro hr
    rw [uIoc_of_le ht.1] at hr
    exact (hdiff r ⟨hr.1, (lt_of_le_of_ne hr.2 hrt).trans_le ht.2⟩ x).deriv.symm
  have hid := hlog.unique kWM
  rw [hI] at hid
  exact (div_eq_iff (aDl F c hc ht x).ne').mp hid |>.trans (by ring)
theorem gq9 [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K R J v0 : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hJ : 0 ≤ J) (hv0 : 0 < v0)
    (af6 : awg F K K K)
    (awR : ∀ y, oc F c a y = v0)
    (bdD : ∀ r ∈ Ioo a b, ∀ y, abB F c r y ≤ R)
    (cr2 : ∀ r ∈ Ioo a b, ∀ y,
      (F.metric r).cV (c y r) (abb F c 1 r y) ≤
        J / Real.sqrt (r - a))
    {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) :
    |deriv (oc F c t) x| ≤ (v0 * Real.exp ((K + R) * (b - a))) ^ 2 *
      ((K + 2 * K * Real.sqrt R) * (t - a) +
        4 * Real.sqrt R * J * Real.sqrt (t - a)) := by
  let V := v0 * Real.exp ((K + R) * (b - a))
  let B : ℝ → ℝ := fun r => V * (K + 2 * K * Real.sqrt R) +
    (2 * V * Real.sqrt R * J) * (r - a) ^ (-(1 / 2 : ℝ))
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hV0 : 0 ≤ V := (mul_pos hv0 (Real.exp_pos _)).le
  have hV (r : ℝ) (hr : r ∈ Icc a b) (y : ℝ) : oc F c r y ≤ V := by
    have h := (dy5 F c hc af6 y
      (fun s hs => bdD s hs y) ha hr hr.1).2
    rw [awR] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 a) (add_nonneg hK hR))) hv0.le)
  have hbound (r : ℝ) (hr : r ∈ Ioo a b) :
      ‖deriv (fun y => ajm F c r y + abB F c r y) x‖ ≤ B r := by
    have hk0 := bIe F c r x
    have hk : ah2 F c r x ≤ Real.sqrt R := by
      nlinarith only [bLo F c r x, bdD r hr x,
        Real.sq_sqrt hR, Real.sqrt_nonneg R]
    have hu : 0 ≤ J / Real.sqrt (r - a) := div_nonneg hJ (Real.sqrt_nonneg _)
    have hco : K + 2 * K * ah2 F c r x +
        2 * ah2 F c r x *
          (F.metric r).cV (c x r) (abb F c 1 r x) ≤
        K + 2 * K * Real.sqrt R + 2 * Real.sqrt R * (J / Real.sqrt (r - a)) := by
      apply add_le_add
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk
          (show 0 ≤ 2 * K by positivity))
      · exact (mul_le_mul_of_nonneg_left (cr2 r hr x) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hu)
    have eLa : 0 ≤ K + 2 * K * Real.sqrt R +
        2 * Real.sqrt R * (J / Real.sqrt (r - a)) := by positivity
    have hp : (r - a) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (r - a))⁻¹ := by
      rw [Real.rpow_neg (sub_nonneg.mpr hr.1.le), ← Real.sqrt_eq_rpow]
    rw [Real.norm_eq_abs]
    calc
      _ ≤ oc F c r x *
          (K + 2 * K * ah2 F c r x + 2 * ah2 F c r x *
            (F.metric r).cV (c x r) (abb F c 1 r x)) :=
        fcx F c hc af6 hr x
      _ ≤ oc F c r x *
          (K + 2 * K * Real.sqrt R + 2 * Real.sqrt R * (J / Real.sqrt (r - a))) :=
        mul_le_mul_of_nonneg_left hco (aPJ F c r x)
      _ ≤ V * (K + 2 * K * Real.sqrt R +
          2 * Real.sqrt R * (J / Real.sqrt (r - a))) :=
        mul_le_mul_of_nonneg_right (hV r (Ioo_subset_Icc_self hr) x) eLa
      _ = B r := by dsimp only [B]; rw [hp]; ring
  have hpow : Qx (fun r : ℝ => (r - a) ^ (-(1 / 2 : ℝ))) volume a t := by
    simpa only [zero_add, sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - a)
        (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_right a
  have hB : Qx B volume a t :=
    intervalIntegrable_const.add (hpow.const_mul _)
  have kWN : (∫ r in a..t, (r - a) ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt (t - a) := by
    rw [intervalIntegral.integral_comp_sub_right
      (f := fun r : ℝ => r ^ (-(1 / 2 : ℝ))) a, sub_self,
      integral_rpow (Or.inl (by norm_num))]
    norm_num [← Real.sqrt_eq_rpow]
    ring
  have hBI : (∫ r in a..t, B r) = V *
      ((K + 2 * K * Real.sqrt R) * (t - a) +
        4 * Real.sqrt R * J * Real.sqrt (t - a)) := by
    dsimp only [B]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hpow.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, kWN]
    simp only [smul_eq_mul]
    ring
  have hI := intervalIntegral.norm_integral_le_of_norm_le (f := fun r =>
    deriv (fun y => ajm F c r y + abB F c r y) x)
    ht.1 (by
      filter_upwards [volume.ae_ne t] with r hrt
      intro hr
      exact hbound r ⟨hr.1, (lt_of_le_of_ne hr.2 hrt).trans_le ht.2⟩) hB
  rw [hBI, Real.norm_eq_abs] at hI
  rw [kXQ F c hc hK hR hJ hv0
    af6 awR bdD cr2 ht x, abs_mul, abs_neg,
    abs_of_pos (aDl F c hc ht x)]
  calc
    _ ≤ V * |∫ r in a..t,
        deriv (fun y => ajm F c r y + abB F c r y) x| :=
      mul_le_mul_of_nonneg_right (hV t ht x) (abs_nonneg _)
    _ ≤ V * (V * ((K + 2 * K * Real.sqrt R) * (t - a) +
        4 * Real.sqrt R * J * Real.sqrt (t - a))) :=
      mul_le_mul_of_nonneg_left hI hV0
    _ = _ := by dsimp only [V]; ring
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle c9, W)
local notation "XR" => C(AddCircle c9, ℝ)
set_option maxHeartbeats 800000 in
theorem tDC
    [T2Space M] (F : bY n M (Icc a b)) (hcompact : Qq (univ : Set M))
    {tau s : ℝ} (hat : a < tau) (hts : tau < s) (hsb : s < b)
    {e : M → W} (he : Qr (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qo 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (c : ℕ → ℝ → ℝ → M) (hc : ∀ j, aeE F (c j))
    (R S H : ℕ → C(Icc tau s, X)) (V : ℕ → C(Icc tau s, XR))
    (r sigma h : C(Icc tau s, X)) (v : C(Icc tau s, XR))
    (hR : Tendsto R atTop (𝓝 r)) (hS : Tendsto S atTop (𝓝 sigma))
    (hH : Tendsto H atTop (𝓝 h)) (hV : Tendsto V atTop (𝓝 v))
    (a2L : ∀ j (t : Icc tau s) (x : ℝ),
      R j t (x : Qd c9) = e (c j x t))
    (bz5 : ∀ j (t : Icc tau s) (x : ℝ), S j t (x : Qd c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (afv F (c j) t x))
    (biO : ∀ j (t : Icc tau s) (x : ℝ), H j t (x : Qd c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (adK F (c j) t x))
    (bmp : ∀ j (t : Icc tau s) (x : ℝ),
      V j t (x : Qd c9) = oc F (c j) t x)
    (hrU : ∀ (t : Icc tau s) z, r t z ∈ U)
    (alA : ∀ (t : Icc tau s) z, 0 < v t z)
    (qO : ∀ i : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ j (t : Icc tau s) (x : ℝ),
      (F.metric t).cV (c j x t) (abb F (c j) i t x) ≤ K)
    (oM : ∃ V1 : ℝ, 0 ≤ V1 ∧ ∀ j (t : Icc tau s) (x : ℝ),
      |oc F (c j) t x| + |deriv (oc F (c j) t) x| ≤ V1) :
    ∃ (G : ℕ → ℕ → C(Icc tau s, X)) (η : ℕ → C(Icc tau s, X)),
      η 0 = h ∧
      (∀ i j (t : Icc tau s) (x : ℝ), G i j t (x : Qd c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (abb F (c j) i t x)) ∧
      (∀ i, Tendsto (G i) atTop (𝓝 (η i))) ∧
      ∀ i (t : Icc tau s) (x : ℝ),
        Qn (fun y : ℝ => η i t (y : Qd c9))
          (v t (x : Qd c9) •
            (η (i + 1) t (x : Qd c9) +
              auE (F.connection t) e (ρ (r t (x : Qd c9)))
                (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t (x : Qd c9))
                  (sigma t (x : Qd c9)))
                (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t (x : Qd c9))
                  (η i t (x : Qd c9))))) x := by
  classical
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  let C := Icc tau s
  let : Nonempty C := ⟨⟨tau, le_rfl, hts.le⟩⟩
  let Y := C × Qd c9
  let Path := C(C, X)
  let E := C(C, W)
  let B := fun (t : ℝ) (z p q : W) => auE (F.connection t) e (ρ z)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z p) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z q)
  let A : ℕ → ℕ → ℝ × ℝ → W := fun i j z =>
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j z.1 z.2) (abb F (c j) i z.2 z.1)
  let Ω : Set (ℝ × ℝ) := univ ×ˢ Ioo a b
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have htime (t : C) : t.1 ∈ Ioo a b :=
    ⟨hat.trans_le t.2.1, t.2.2.trans_lt hsb⟩
  have hpush : Qr ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, W) ∞
      (fun p : Qv (𝓡 n) M => (mfderiv (𝓡 n) 𝓘(ℝ, W) e p.1 p.2 : W)) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := ∞) W 𝓘(ℝ, W)).comp
      (he.contMDiff_tangentMap (by simp))
  have hA (i j : ℕ) : Qf ℝ ∞ (A i j) Ω :=
    (hpush.comp_contMDiffOn (bsO F (c j) (hc j) i)).contDiffOn
  have hdx (i j : ℕ) (t : C) (x : ℝ) :
      Qn (fun y => A i j (y, t)) (M08.aue (A i j) (x, t)) x :=
    M08.bkj (A i j) (p := (x, t))
      (((hA i j).contDiffAt (hΩ.mem_nhds ⟨mem_univ _, htime t⟩)).differentiableAt (by simp))
  obtain ⟨E1, E2, E3, ⟨hE1, hE2, hE3⟩, hE⟩ :=
    epv F hcompact he
  choose K hK bKL using qO
  obtain ⟨V1, hV1, oeS⟩ := oM
  let bound (i : ℕ) := V1 * (E2 * K i + E1 * K (i + 1)) +
    V1 ^ 2 * (E3 * K i + E2 * K 0 * K i + 2 * E2 * K (i + 1) + E1 * K (i + 2))
  have hbound (i : ℕ) : 0 ≤ bound i := by
    dsimp only [bound]
    exact add_nonneg
      (mul_nonneg hV1 (add_nonneg (mul_nonneg hE2 (hK i))
        (mul_nonneg hE1 (hK (i + 1)))))
      (mul_nonneg (sq_nonneg V1)
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hE3 (hK i))
          (mul_nonneg (mul_nonneg hE2 (hK 0)) (hK i)))
          (mul_nonneg (mul_nonneg (by norm_num) hE2) (hK (i + 1))))
          (mul_nonneg hE1 (hK (i + 2)))))
  have kJ (i j : ℕ) (t : C) (x : ℝ) :
      ‖deriv (deriv (fun y => A i j (y, t))) x‖ ≤ bound i := by
    have ht := Ioo_subset_Icc_self (htime t)
    have hb := kXw F (c j) (hc j) he i
      (htime t) x hE1 hE2 hE3
      (fun Z => (hE t ht (c j x t) Z 0 0).1)
      (fun Z Q => (hE t ht (c j x t) Z Q 0).2.1)
      (fun Z Q P => (hE t ht (c j x t) Z Q P).2.2)
    have hvx : |deriv (oc F (c j) t) x| ≤ V1 :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans (oeS j t x)
    have hv : oc F (c j) t x ≤ V1 :=
      (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (oeS j t x))
    have hv0 : 0 ≤ oc F (c j) t x := (oY.aDl F (c j) (hc j) ht x).le
    have hk : ah2 F (c j) t x ≤ K 0 := bKL 0 j t x
    have hk0 : 0 ≤ ah2 F (c j) t x := Real.sqrt_nonneg _
    have hni : 0 ≤ (F.metric t).cV (c j x t)
        (abb F (c j) i t x) := Real.sqrt_nonneg _
    have eLd : 0 ≤ (F.metric t).cV (c j x t)
        (abb F (c j) (i + 1) t x) := Real.sqrt_nonneg _
    have hni2 : 0 ≤ (F.metric t).cV (c j x t)
        (abb F (c j) (i + 2) t x) := Real.sqrt_nonneg _
    have tDD : 0 ≤ E2 * K 0 := mul_nonneg hE2 (hK 0)
    apply hb.trans
    dsimp only [bound]
    gcongr <;> first
      | exact hvx
      | exact hv
      | exact hk
      | exact bKL i j t x
      | exact bKL (i + 1) j t x
      | exact bKL (i + 2) j t x
  have descend (f : ℝ × ℝ → W) (hf : Qh f (univ ×ˢ C))
      (hp : ∀ t : C, Function.Periodic (fun x => f (x, t)) c9) :
      ∃ D : Path, ∀ (t : C) (x : ℝ), D t (x : Qd c9) = f (x, t) := by
    let D : C → X := fun t => ⟨(hp t).lift,
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples c9)).continuous_iff.mpr
        (hf.comp_continuous (continuous_id.prodMk continuous_const)
          (fun _ => ⟨mem_univ _, t.2⟩))⟩
    have bvi (t : C) (x : ℝ) : D t (x : Qd c9) = f (x, t) :=
      Function.Periodic.lift_coe (hp t) x
    have hD : Qc D := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      have hquot : IsOpenQuotientMap
          (fun p : C × ℝ => (p.1, (p.2 : Qd c9))) :=
        IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
      apply hquot.continuous_comp_iff.mp
      have hcomp : Qc (fun p : C × ℝ => f (p.2, p.1.1)) :=
        hf.comp_continuous (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
          (fun p => ⟨mem_univ _, p.1.2⟩)
      exact hcomp.congr (fun p => (bvi p.1 p.2).symm)
    exact ⟨⟨D, hD⟩, bvi⟩
  let oeT : C(Qd c9 × C, Y) := ⟨Prod.swap, continuous_swap⟩
  let oeU : C(Y, Qd c9 × C) := ⟨Prod.swap, continuous_swap⟩
  let wA (f : Path) : C(Qd c9, E) := (f.uncurry.comp oeT).curry
  let oeV (f : C(Qd c9, E)) : Path := (f.uncurry.comp oeU).curry
  have ag1 : Qc wA := ContinuousMap.continuous_curry.comp
    ((ContinuousMap.continuous_precomp oeT).comp ContinuousMap.continuous_uncurry)
  have kXx : Qc oeV := ContinuousMap.continuous_curry.comp
    ((ContinuousMap.continuous_precomp oeU).comp ContinuousMap.continuous_uncurry)
  let D := (C × U) × (W × W)
  have hBC : Qh
      (fun z : (ℝ × W) × (W × W) => B z.1.1 z.1.2 z.2.1 z.2.2)
      ((Icc a b ×ˢ U) ×ˢ univ) :=
    (epD F he hU hρ).continuousOn
  let bIc : D → (ℝ × W) × (W × W) :=
    fun z => ((z.1.1.1, z.1.2.1), z.2)
  have fHN : Qc bIc :=
    ((continuous_subtype_val.comp continuous_fst.fst).prodMk
      (continuous_subtype_val.comp continuous_fst.snd)).prodMk continuous_snd
  have hT4 (z : D) : bIc z ∈ ((Icc a b ×ˢ U) ×ˢ univ) :=
    ⟨⟨Ioo_subset_Icc_self (htime z.1.1), z.1.2.2⟩, mem_univ _⟩
  let BC : C(D, W) := ⟨fun z => B z.1.1 z.1.2 z.2.1 z.2.2,
    hBC.comp_continuous (f := bIc) fHN hT4⟩
  have hRU (j : ℕ) (y : Y) : (R j).uncurry y ∈ U := by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective y.2
    change R j y.1 y.2 ∈ U
    rw [← hx, a2L]
    exact heU (mem_range_self _)
  let Rn (j : ℕ) : C(Y, U) :=
    ⟨fun y => ⟨(R j).uncurry y, hRU j y⟩, (R j).uncurry.continuous.subtype_mk _⟩
  let r0 : C(Y, U) :=
    ⟨fun y => ⟨r.uncurry y, hrU y.1 y.2⟩, r.uncurry.continuous.subtype_mk _⟩
  let inc : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hRn : Tendsto Rn atTop (𝓝 r0) := by
    apply (inc.isEmbedding_postcomp Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr
    exact (ContinuousMap.continuous_uncurry.tendsto r).comp hR
  have hSn := (ContinuousMap.continuous_uncurry.tendsto sigma).comp hS
  let bundle (q : C(Y, U) × (C(Y, W) × C(Y, W))) : C(Y, D) :=
    ((ContinuousMap.fst : C(Y, C)).prodMk q.1).prodMk (q.2.1.prodMk q.2.2)
  have d5h : Qc bundle := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.fst.eval continuous_snd)).prodMk
      ((continuous_fst.snd.fst.eval continuous_snd).prodMk
        (continuous_fst.snd.snd.eval continuous_snd))
  let P := {z : ℝ // 0 < z}
  have bB7 (j : ℕ) (y : Y) : 0 < (V j).uncurry y := by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective y.2
    change 0 < V j y.1 y.2
    rw [← hx, bmp]
    exact oY.aDl F (c j) (hc j) (Ioo_subset_Icc_self (htime y.1)) x
  let Vn (j : ℕ) : C(Y, P) :=
    ⟨fun y => ⟨(V j).uncurry y, bB7 j y⟩, (V j).uncurry.continuous.subtype_mk _⟩
  let v0 : C(Y, P) := ⟨fun y => ⟨v.uncurry y, alA y.1 y.2⟩,
    v.uncurry.continuous.subtype_mk _⟩
  let tDE : C(P, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hVn : Tendsto Vn atTop (𝓝 v0) := by
    apply (tDE.isEmbedding_postcomp Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr
    exact (ContinuousMap.continuous_uncurry.tendsto v).comp hV
  let reciprocal : C(P, ℝ) := ⟨fun z => (z.1)⁻¹,
    continuous_subtype_val.inv₀ (fun z => z.2.ne')⟩
  let IV (j : ℕ) : C(Y, ℝ) := reciprocal.comp (Vn j)
  let iv : C(Y, ℝ) := reciprocal.comp v0
  have hIV : Tendsto IV atTop (𝓝 iv) := (reciprocal.continuous_postcomp.tendsto _).comp hVn
  let c8Y (q : C(Y, ℝ) × C(Y, W)) : C(Y, W) :=
    ⟨fun y => q.1 y • q.2 y, q.1.continuous.smul q.2.continuous⟩
  have fcI : Qc c8Y := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hscalar : Qc (fun z : (C(Y, ℝ) × C(Y, W)) × Y => z.1.1 z.2) :=
      continuous_fst.fst.eval continuous_snd
    have bvj : Qc (fun z : (C(Y, ℝ) × C(Y, W)) × Y => z.1.2 z.2) :=
      continuous_fst.snd.eval continuous_snd
    exact hscalar.smul bvj
  have hleft := (boq he hU heU hρ hρe).2.2
  let State (i : ℕ) := {p : (ℕ → Path) × Path //
    (∀ j (t : C) (x : ℝ), p.1 j t (x : Qd c9) = A i j (x, t)) ∧
      Tendsto p.1 atTop (𝓝 p.2)}
  have step (i : ℕ) (Q : State i) : ∃ Q' : State (i + 1),
      ∀ (t : C) (x : ℝ), Qn (fun y : ℝ => Q.1.2 t (y : Qd c9))
        (v t (x : Qd c9) •
          (Q'.1.2 t (x : Qd c9) +
            B t (r t (x : Qd c9)) (sigma t (x : Qd c9))
              (Q.1.2 t (x : Qd c9)))) x := by
    let G := Q.1.1
    let g := Q.1.2
    have cfa := Q.2.1
    have jpk := Q.2.2
    let DX (j : ℕ) := M08.aue (A i j)
    have hDX (j : ℕ) : Qf ℝ ∞ (DX j) Ω :=
      M08.b48 hΩ (A i j) (hA i j)
    have bLc (j : ℕ) (t : C) :
        (fun x => DX j (x, t)) = deriv (fun x => A i j (x, t)) :=
      funext fun x => (hdx i j t x).deriv.symm
    have hper (j : ℕ) (t : C) : Function.Periodic (fun x => DX j (x, t)) c9 := by
      rw [bLc]
      have hp : Function.Periodic (fun x => A i j (x, t)) c9 := by
        intro x
        change A i j (x + c9, t) = A i j (x, t)
        rw [← cfa j t (x + c9), ← cfa j t x, AddCircle.coe_add_period]
      intro x
      rw [← deriv_comp_add_const]
      exact congrArg (fun f : ℝ → W => deriv f x) (funext hp)
    have hDn (j : ℕ) : ∃ Dn : Path, ∀ (t : C) (x : ℝ),
        Dn t (x : Qd c9) = DX j (x, t) :=
      descend (DX j) ((hDX j).continuousOn.mono
        (fun z hz => ⟨mem_univ _, htime ⟨z.2, hz.2⟩⟩)) (hper j)
    choose Dn ck3 using hDn
    have hder (j : ℕ) (x : ℝ) : Qn
        (fun y : ℝ => wA (G j) (y : Qd c9))
        (wA (Dn j) (x : Qd c9)) x := by
      apply gra isOpen_univ _ _ (mem_univ x)
        ((wA (Dn j)).continuous.comp (AddCircle.continuous_mk' c9)).continuousAt
      intro y _hy t
      change HasDerivAt (fun z : ℝ => G j t (z : AddCircle c9))
        (Dn j t (y : Qd c9)) y
      rw [ck3]
      exact (hdx i j t y).congr_of_eventuallyEq (Eventually.of_forall (cfa j t))
    have tDF (j : ℕ) (t : C) : Qz (⟨bound i, hbound i⟩ : ℝ≥0)
        (fun x => DX j (x, t)) := by
      have hs : Qj ℝ ∞ (fun x => DX j (x, t)) :=
        (hDX j).comp_contDiff (contDiff_id.prodMk contDiff_const)
          (fun _ => ⟨mem_univ _, htime t⟩)
      apply lipschitzWith_of_nnnorm_deriv_le (hs.differentiable (by simp))
      intro x
      change ‖deriv (fun y => DX j (y, t)) x‖ ≤ bound i
      rw [bLc]
      exact kJ i j t x
    have zO (j : ℕ) : Qz (⟨bound i, hbound i⟩ : ℝ≥0)
        (fun x : ℝ => wA (Dn j) (x : Qd c9)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      apply (ContinuousMap.dist_le (mul_nonneg (hbound i) dist_nonneg)).mpr
      intro t
      change dist (Dn j t (x : AddCircle c9)) (Dn j t (y : AddCircle c9)) ≤ _
      rw [ck3, ck3]
      exact (tDF j t).dist_le_mul x y
    obtain ⟨dg, hdg, kXy⟩ := jpl
      (fun j => wA (G j)) (fun j => wA (Dn j)) (wA g) hder zO
      ((ag1.tendsto g).comp jpk)
    let d0 := oeV dg
    have ck4 : Tendsto Dn atTop (𝓝 d0) := (kXx.tendsto dg).comp hdg
    let Bn (j : ℕ) : C(Y, W) := BC.comp (bundle (Rn j, (S j).uncurry, (G j).uncurry))
    let b0 : C(Y, W) := BC.comp (bundle (r0, sigma.uncurry, g.uncurry))
    have hBn : Tendsto Bn atTop (𝓝 b0) :=
      (BC.continuous_postcomp.tendsto _).comp ((d5h.tendsto _).comp
        (hRn.prodMk_nhds (hSn.prodMk_nhds
          ((ContinuousMap.continuous_uncurry.tendsto g).comp jpk))))
    let Gn (j : ℕ) : C(Y, W) := c8Y (IV j, (Dn j).uncurry) - Bn j
    let g0 : C(Y, W) := c8Y (iv, d0.uncurry) - b0
    have hGn : Tendsto Gn atTop (𝓝 g0) :=
      ((fcI.tendsto _).comp (hIV.prodMk_nhds
        ((ContinuousMap.continuous_uncurry.tendsto d0).comp ck4))).sub hBn
    have cG4 (j : ℕ) (t : C) (x : ℝ) :
        B t (R j t (x : Qd c9)) (S j t (x : Qd c9))
          (G j t (x : Qd c9)) =
          auE (F.connection t) e (c j x t)
            (afv F (c j) t x) (abb F (c j) i t x) := by
      dsimp only [B]
      rw [a2L, bz5, cfa]
      dsimp only [A]
      erw [hleft (c j x t) (afv F (c j) t x),
        hleft (c j x t) (abb F (c j) i t x), hρe (c j x t)]
    have kXz (j : ℕ) (t : C) (x : ℝ) : Dn j t (x : Qd c9) =
        V j t (x : Qd c9) •
          (A (i + 1) j (x, t) + B t (R j t (x : Qd c9))
            (S j t (x : Qd c9)) (G j t (x : Qd c9))) := by
      rw [ck3, bmp, cG4]
      exact (hdx i j t x).unique
        (hT5 F (c j) (hc j) he i (htime t) x)
    have tDG (j : ℕ) (t : C) (x : ℝ) :
        (Gn j).curry t (x : Qd c9) = A (i + 1) j (x, t) := by
      change (V j t (x : AddCircle c9))⁻¹ • Dn j t (x : AddCircle c9) -
        B t (R j t (x : Qd c9)) (S j t (x : Qd c9))
          (G j t (x : Qd c9)) = _
      have hvj : V j t (x : Qd c9) ≠ 0 :=
        (bB7 j (t, (x : Qd c9))).ne'
      rw [kXz, smul_smul, inv_mul_cancel₀ hvj, one_smul, add_sub_cancel_right]
    refine ⟨⟨(fun j => (Gn j).curry, g0.curry), tDG,
      (ContinuousMap.continuous_curry.tendsto g0).comp hGn⟩, ?_⟩
    intro t x
    have hd := (ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp_hasDerivAt x (kXy x)
    apply hd.congr_deriv
    change dg (x : AddCircle c9) t = v t (x : AddCircle c9) •
      ((v t (x : Qd c9))⁻¹ • dg (x : Qd c9) t -
        B t (r t (x : Qd c9)) (sigma t (x : Qd c9))
          (g t (x : Qd c9)) +
        B t (r t (x : Qd c9)) (sigma t (x : Qd c9))
          (g t (x : Qd c9)))
    rw [sub_add_cancel, smul_smul, mul_inv_cancel₀ (alA t (x : AddCircle c9)).ne',
      one_smul]
  choose next hnext using step
  let initial : State 0 := ⟨(H, h), biO, hH⟩
  let seq : (i : ℕ) → State i := fun i => Nat.rec (motive := State) initial
    (fun j p => next j p) i
  exact ⟨fun i => (seq i).1.1, fun i => (seq i).1.2, rfl,
    fun i => (seq i).2.1, fun i => (seq i).2.2, fun i => hnext i (seq i)⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle c9, W)
theorem tDA
    [T2Space M] (F : bY n M (Icc a b))
    {s t : ℝ} (has : a < s) (hst : s < t)
    {e : M → W} (he : Qr (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U)
    {ρ : W → M} (hρ : Qo 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    (hρe : ∀ p, ρ (e p) = p)
    {c : ℝ → ℝ → M}
    (hc : akG F c (Icc s t))
    (aox : Qo 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun z : ℝ × ℝ => c z.1 z.2) (univ ×ˢ Icc s t)) :
    (∀ i (u : Icc s t),
      Qr 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
        (fun x => (⟨c x u, abb F c i u x⟩ :
          Qv (𝓡 n) M))) ∧
    ∀ i, Qh
      (fun z : ℝ × ℝ =>
        (⟨c z.1 z.2, abb F c i z.2 z.1⟩ :
          Qv (𝓡 n) M)) (univ ×ˢ Icc s t) := by
  classical
  let : Fact (0 < c9) := ⟨Real.two_pi_pos⟩
  let D : Set (ℝ × ℝ) := Icc s t ×ˢ univ
  let q : ℝ → ℝ → W := fun u x => e (c x u)
  let p : ℝ → ℝ → W := fun u => deriv (q u)
  let v : ℝ → ℝ → ℝ := fun u x => oc F c u x
  have hq : Qf ℝ ∞ (Function.uncurry q) D :=
    ((he.comp_contMDiffOn aox).contDiffOn).comp
      (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun _ hz => ⟨mem_univ _, hz.1⟩)
  have hp : Qf ℝ ∞ (Function.uncurry p) D :=
    eLc (uniqueDiffOn_Icc hst) (by simp) hq
  have z4 := b9I hc he
  have a5m (u : ℝ) (hu : u ∈ Icc s t) (x : ℝ) :
      p u x = mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x u)
        (jV (n := n) (fun y => c y u) x) :=
    (z4.2.1 u hu x).deriv
  have hleft := (boq he hU heU hρ hρe).2.2
  let G := fun (u : ℝ) (z w : W) => (F.metric u).inner (ρ z)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z w) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z w)
  have hG : Qf ℝ ∞
      (fun z : (ℝ × W) × W => G z.1.1 z.1.2 z.2)
      ((Icc a b ×ˢ U) ×ˢ univ) :=
    (cG1 F hU hρ
      (contMDiff_const (c := (0 : ℝ)))).1
  have hGq : Qf ℝ ∞ (fun z : ℝ × ℝ => G z.1 (q z.1 z.2) (p z.1 z.2)) D :=
    hG.comp ((contDiffOn_fst.prodMk hq).prodMk hp)
      (fun z hz => ⟨⟨hc.aIH hz.1, heU (mem_range_self _)⟩, mem_univ _⟩)
  have oeP (u : ℝ) (hu : u ∈ Icc s t) (x : ℝ) :
      G u (q u x) (p u x) = (F.metric u).inner (c x u)
        (jV (n := n) (fun y => c y u) x)
        (jV (n := n) (fun y => c y u) x) := by
    dsimp only [G, q]
    rw [a5m u hu x]
    erw [hleft (c x u) (jV (n := n) (fun y => c y u) x), hρe (c x u)]
  have bbN (u : ℝ) (hu : u ∈ Icc s t) (x : ℝ) : 0 < G u (q u x) (p u x) := by
    rw [oeP u hu x]
    exact (F.metric u).pos _ _ (hc.immersed u hu x)
  have ck2 (u : ℝ) (hu : u ∈ Icc s t) (x : ℝ) :
      Real.sqrt (G u (q u x) (p u x)) = v u x := by
    rw [oeP u hu x]
    rfl
  have hv : Qf ℝ ∞ (Function.uncurry v) D :=
    (hGq.sqrt (fun z hz => (bbN z.1 hz.1 z.2).ne')).congr
      (fun z hz => (ck2 z.1 hz.1 z.2).symm)
  have alA (u : ℝ) (hu : u ∈ Icc s t) (x : ℝ) : 0 < v u x :=
    Real.sqrt_pos.mpr ((F.metric u).pos _ _ (hc.immersed u hu x))
  have dlI : Qf ℝ ∞ (fun z : ℝ × ℝ => (v z.1 z.2)⁻¹) D :=
    hv.inv (fun z hz => (alA z.1 hz.1 z.2).ne')
  let B := fun (u : ℝ) (z w r : W) => auE (F.connection u) e (ρ z)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z w) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z r)
  have hB : Qf ℝ ∞
      (fun z : (ℝ × W) × (W × W) => B z.1.1 z.1.2 z.2.1 z.2.2)
      ((Icc a b ×ˢ U) ×ˢ univ) :=
    epD F he hU hρ
  let R0 : ℝ → ℝ → W := fun u x => (v u x)⁻¹ • p u x
  let R : ℕ → ℝ → ℝ → W := fun j => Nat.rec R0
    (fun _ f u x => (v u x)⁻¹ • deriv (f u) x - B u (q u x) (R0 u x) (f u x)) j
  have hR0 : Qf ℝ ∞ (Function.uncurry R0) D := dlI.smul hp
  have hR (j : ℕ) : Qf ℝ ∞ (Function.uncurry (R j)) D := by
    induction j with
    | zero => exact hR0
    | succ j ih =>
      have hd : Qf ℝ ∞ (fun z : ℝ × ℝ => deriv (R j z.1) z.2) D :=
        eLc (uniqueDiffOn_Icc hst)
          (q := R j) (by simp) ih
      have anc : Qf ℝ ∞ (fun z : ℝ × ℝ =>
          ((z.1, q z.1 z.2), (R0 z.1 z.2, R j z.1 z.2))) D :=
        (contDiffOn_fst.prodMk hq).prodMk (hR0.prodMk ih)
      have aB6 : Qf ℝ ∞ (fun z : ℝ × ℝ =>
          B z.1 (q z.1 z.2) (R0 z.1 z.2) (R j z.1 z.2)) D :=
        hB.comp (s := D) (f := fun z : ℝ × ℝ =>
          ((z.1, q z.1 z.2), (R0 z.1 z.2, R j z.1 z.2))) anc
          (fun z hz => ⟨⟨hc.aIH hz.1, heU (mem_range_self _)⟩, mem_univ _⟩)
      change ContDiffOn ℝ ∞ (fun z : ℝ × ℝ =>
        (v z.1 z.2)⁻¹ • deriv (R j z.1) z.2 -
          B z.1 (q z.1 z.2) (R0 z.1 z.2) (R j z.1 z.2)) D
      exact (dlI.smul hd).sub aB6
  have oeQ (j : ℕ) (u : ℝ) (hu : u ∈ Icc s t) : Qj ℝ ∞ (R j u) :=
    (hR j).comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨hu, mem_univ _⟩)
  have aFu (u : ℝ) (hu : u ∈ Icc s t) (x : ℝ) :
      R0 u x = mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x u) (afv F c u x) := by
    dsimp only [R0]
    rw [a5m u hu x]
    exact (map_smul _ _ _).symm
  have hrec (j : ℕ) (u : ℝ) (hu : u ∈ Icc s t) (x : ℝ) :
      Qn (R j u)
        (v u x • (R (j + 1) u x + B u (q u x) (R0 u x) (R j u x))) x := by
    apply ((oeQ j u hu).differentiable (by simp) x).hasDerivAt.congr_deriv
    change deriv (R j u) x = v u x •
      ((v u x)⁻¹ • deriv (R j u) x - B u (q u x) (R0 u x) (R j u x) +
        B u (q u x) (R0 u x) (R j u x))
    rw [sub_add_cancel, smul_smul, mul_inv_cancel₀ (alA u hu x).ne', one_smul]
  have jg (u : ℝ) (z : M) (Y Z : Qm (𝓡 n) z) (r : ℝ) :
      auE (F.connection u) e z (r • Y) Z =
        r • auE (F.connection u) e z Y Z := by
    ext k
    have hek : Qr (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => e q k) :=
      (EuclideanSpace.proj k).contDiff.contMDiff.comp he
    obtain ⟨A, hA⟩ := (M04.cG3 (F.connection u) hek).1 z
    have hrep (Y' Z' : Qm (𝓡 n) z) :
        (F.connection u).k8 (fun q => e q k) z Y' Z' = A ![Y', Z'] := hA ![Y', Z']
    change (F.connection u).k8 (fun q => e q k) z (r • Y) Z =
      r * (F.connection u).k8 (fun q => e q k) z Y Z
    rw [hrep, hrep]
    simpa only [Matrix.vecCons, smul_eq_mul] using A.cons_smul ![Z] r Y
  have d5f (u : ℝ) (hu : u ∈ Icc s t) (x : ℝ) :
      R 1 u x = mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x u) (adK F c u x) := by
    have abx : jV (n := n) (fun y => c y u) x =
        v u x • afv F c u x := by
      change _ = v u x • ((v u x)⁻¹ • _)
      rw [smul_smul, mul_inv_cancel₀ (alA u hu x).ne', one_smul]
    have hcov : adf (F.connection u) (fun y => c y u)
        (afv F c u) x = v u x • adK F c u x := by
      change _ = v u x • ((v u x)⁻¹ • _)
      rw [smul_smul, mul_inv_cancel₀ (alA u hu x).ne', one_smul]
    have aQp : B u (q u x) (R0 u x) (R0 u x) =
        auE (F.connection u) e (c x u)
          (afv F c u x) (afv F c u x) := by
      dsimp only [B, q]
      rw [aFu u hu x]
      erw [hleft (c x u) (afv F c u x), hρe (c x u)]
    have hd := hS8
      (F.connection u) he ((hc.wA_regular u hu).of_le (by norm_num) x)
      (afv F c u)
      (b9M F c (hc.wA_regular u hu) (hc.immersed u hu) x)
    have hd' : Qn (R 0 u)
        (v u x • (HAdd.hAdd (α := W) (β := W) (γ := W)
          (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x u) (adK F c u x))
          (B u (q u x) (R0 u x) (R0 u x)))) x := by
      rw [show R 0 u = (fun y => mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y u)
        (afv F c u y)) from funext (aFu u hu)]
      apply hd.congr_deriv
      change HAdd.hAdd (α := W) (β := W) (γ := W)
        (auE (F.connection u) e (c x u)
          (jV (n := n) (fun y => c y u) x) (afv F c u x))
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x u)
          (adf (F.connection u) (fun y => c y u)
            (afv F c u) x)) = _
      rw [abx, hcov, jg, map_smul, smul_add, aQp]
      exact add_comm _ _
    have h := congrArg (fun w : W => (v u x)⁻¹ • w) ((hrec 0 u hu x).unique hd')
    simp only [smul_smul, inv_mul_cancel₀ (alA u hu x).ne', one_smul] at h
    exact add_right_cancel h
  have cZn {f : ℝ → W} (hf : Function.Periodic f c9) :
      Function.Periodic (deriv f) c9 := by
    intro x
    rw [← deriv_comp_add_const]
    exact congrArg (fun g : ℝ → W => deriv g x) (funext hf)
  have b9K (u : ℝ) (hu : u ∈ Icc s t) : Function.Periodic (q u) c9 :=
    fun x => congrArg e (hc.periodic u hu x)
  have d48 (u : ℝ) (hu : u ∈ Icc s t) : Function.Periodic (p u) c9 :=
    cZn (b9K u hu)
  have cPQ (u : ℝ) (hu : u ∈ Icc s t) : Function.Periodic (v u) c9 := by
    intro x
    rw [← ck2 u hu (x + c9), ← ck2 u hu x, b9K u hu, d48 u hu]
  have oeR (u : ℝ) (hu : u ∈ Icc s t) : Function.Periodic (R0 u) c9 := by
    intro x
    dsimp only [R0]
    rw [cPQ u hu, d48 u hu]
  have hS9 (j : ℕ) (u : ℝ) (hu : u ∈ Icc s t) :
      Function.Periodic (R j u) c9 := by
    induction j with
    | zero => exact oeR u hu
    | succ j ih =>
      intro x
      change (v u (x + c9))⁻¹ • deriv (R j u) (x + c9) -
        B u (q u (x + c9)) (R0 u (x + c9)) (R j u (x + c9)) =
        (v u x)⁻¹ • deriv (R j u) x - B u (q u x) (R0 u x) (R j u x)
      rw [cPQ u hu, cZn ih, b9K u hu, oeR u hu, ih]
  let η : ℕ → C(Icc s t, X) := fun j =>
    { toFun := fun u =>
        ⟨(hS9 (j + 1) u u.property).lift,
          (QuotientAddGroup.isQuotientMap_mk
            (AddSubgroup.zmultiples c9)).continuous_iff.mpr
              (oeQ (j + 1) u u.property).continuous⟩
      continuous_toFun := by
        apply ContinuousMap.continuous_of_continuous_uncurry
        have hquot : IsOpenQuotientMap
            (fun z : Icc s t × ℝ => (z.1, (z.2 : Qd c9))) :=
          IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
        apply hquot.continuous_comp_iff.mp
        exact ((hR (j + 1)).continuousOn.comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
          (fun z => ⟨z.1.2, mem_univ _⟩)).congr (fun _ => rfl) }
  have hη (j : ℕ) (u : Icc s t) (x : ℝ) :
      η j u (x : Qd c9) = R (j + 1) u x := by
    change (hS9 (j + 1) u u.property).lift (x : AddCircle c9) =
      R (j + 1) u x
    exact Function.Periodic.lift_coe (hS9 (j + 1) u u.property) x
  have hzero (u : Icc s t) (x : ℝ) :
      η 0 u (x : Qd c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x u) (adK F c u x) :=
    (hη 0 u x).trans (d5f u u.property x)
  have tDB (j : ℕ) (u : Icc s t) (x : ℝ) :
      Qn (fun y : ℝ => η j u (y : Qd c9))
        (oc F c u x • (η (j + 1) u (x : Qd c9) +
          auE (F.connection u) e (ρ (e (c x u)))
            (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e (c x u))
              (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x u) (afv F c u x)))
            (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e (c x u))
              (η j u (x : Qd c9))))) x := by
    rw [show (fun y : ℝ => η j u (y : AddCircle c9)) = R (j + 1) u
      from funext (hη j u), hη (j + 1) u x, hη j u x]
    have h := hrec (j + 1) u u.property x
    rw [aFu u u.property x] at h
    exact h
  exact (kXu F has hst
    (hc.aIH ⟨hst.le, le_rfl⟩).2 he hU heU hρ hρe hc η hzero tDB).2
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u v w
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  {ι : Type v} [Fintype ι] {Z : Type w} [Qb Z]
local notation "W" => EuclideanSpace ℝ ι
local notation "Y" => C(AddCircle c9, (W × W) × W)
theorem tHq [CompactSpace Z]
    (gamma : Z → ℝ → M)
    (p8 : ∀ z, Function.Periodic (gamma z) c9)
    (hC2 : ∀ z, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (gamma z))
    (ajq : ∀ z x, jV (n := n) (gamma z) x ≠ 0)
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {ρ : W → M} (hρe : ∀ p, ρ (e p) = p)
    (hzero : Continuous (fun z : Z × ℝ => e (gamma z.1 z.2)))
    (fO : Continuous (fun z : Z × ℝ =>
      deriv (fun y => e (gamma z.1 y)) z.2))
    (kJ : Continuous (fun z : Z × ℝ =>
      deriv (deriv (fun y => e (gamma z.1 y))) z.2)) :
    ∃ J : C(Z, Y),
      IsCompact (range (J : Z → Y)) ∧
      (∀ z (x : ℝ), J z (x : AddCircle c9) =
        ((e (gamma z x), deriv (fun y => e (gamma z y)) x),
          deriv (deriv (fun y => e (gamma z y))) x)) ∧
      let K := range (J : Z → Y)
      let bFb : K → ℝ → M := fun k x =>
        ρ ((k.1 (x : AddCircle c9)).1.1)
      (∀ k : K,
        Function.Periodic (bFb k) c9 ∧
        ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (bFb k) ∧
        (∀ x, jV (n := n) (bFb k) x ≠ 0) ∧
        (∀ x, e (bFb k x) = (k.1 (x : AddCircle c9)).1.1) ∧
        (∀ x : ℝ, HasDerivAt (fun y : ℝ => e (bFb k y))
          (k.1 (x : AddCircle c9)).1.2 x) ∧
        (∀ x : ℝ, HasDerivAt (deriv (fun y : ℝ => e (bFb k y)))
          (k.1 (x : AddCircle c9)).2 x) ∧
        (∀ x, deriv (fun y : ℝ => e (bFb k y)) x =
          (k.1 (x : AddCircle c9)).1.2) ∧
        (∀ x, deriv (deriv (fun y : ℝ => e (bFb k y))) x =
          (k.1 (x : AddCircle c9)).2)) ∧
      Continuous (fun p : K × ℝ => e (bFb p.1 p.2)) ∧
      Continuous (fun p : K × ℝ => deriv (fun y => e (bFb p.1 y)) p.2) ∧
      Continuous (fun p : K × ℝ =>
        deriv (deriv (fun y => e (bFb p.1 y))) p.2) ∧
      (∀ z (x : ℝ), bFb (⟨J z, mem_range_self z⟩ : K) x = gamma z x) := by
  classical
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  let f : Z → ℝ → W := fun z x => e (gamma z x)
  have hf (z : Z) : ContDiff ℝ 2 (f z) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp (hC2 z)).contDiff
  have hfper (z : Z) : Function.Periodic (f z) c9 :=
    fun x => congrArg e (p8 z x)
  have d48 (z : Z) : Function.Periodic (deriv (f z)) c9 :=
    (hfper z).a2J ((hf z).differentiable (by norm_num))
  have b5d (z : Z) : Function.Periodic (deriv (deriv (f z))) c9 :=
    (d48 z).a2J
      (((hf z).deriv' (n := 1)).differentiable (by norm_num))
  let q : Z → ℝ → (W × W) × W := fun z x =>
    ((f z x, deriv (f z) x), deriv (deriv (f z)) x)
  have hq : Continuous (fun z : Z × ℝ => q z.1 z.2) :=
    (hzero.prodMk fO).prodMk kJ
  have b9K (z : Z) : Function.Periodic (q z) c9 := fun x =>
    Prod.ext (Prod.ext (hfper z x) (d48 z x)) (b5d z x)
  let J0 : Z → Y := fun z => ⟨(b9K z).lift,
    (QuotientAddGroup.isQuotientMap_mk
      (AddSubgroup.zmultiples c9)).continuous_iff.mpr
        (hq.comp (continuous_const.prodMk continuous_id))⟩
  have ohz (z : Z) (x : ℝ) : J0 z (x : AddCircle c9) = q z x := by
    change (b9K z).lift (x : AddCircle c9) = q z x
    exact Function.Periodic.lift_coe (b9K z) x
  have hJ0 : Continuous J0 := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hquot : IsOpenQuotientMap
        (fun z : Z × ℝ => (z.1, (z.2 : AddCircle c9))) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    apply hquot.continuous_comp_iff.mp
    simpa only [Function.comp_def, Function.uncurry, ohz] using hq
  let J : C(Z, Y) := ⟨J0, hJ0⟩
  have hrep (z : Z) (x : ℝ) : J z (x : AddCircle c9) =
      ((e (gamma z x), deriv (fun y => e (gamma z y)) x),
        deriv (deriv (fun y => e (gamma z y))) x) := ohz z x
  let K := range (J : Z → Y)
  let bFb : K → ℝ → M := fun k x =>
    ρ ((k.1 (x : AddCircle c9)).1.1)
  have z4 (k : K) :
      Function.Periodic (bFb k) c9 ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (bFb k) ∧
      (∀ x, jV (n := n) (bFb k) x ≠ 0) ∧
      (∀ x, e (bFb k x) = (k.1 (x : AddCircle c9)).1.1) ∧
      (∀ x : ℝ, HasDerivAt (fun y : ℝ => e (bFb k y))
        (k.1 (x : AddCircle c9)).1.2 x) ∧
      (∀ x : ℝ, HasDerivAt (deriv (fun y : ℝ => e (bFb k y)))
        (k.1 (x : AddCircle c9)).2 x) ∧
      (∀ x, deriv (fun y : ℝ => e (bFb k y)) x =
        (k.1 (x : AddCircle c9)).1.2) ∧
      (∀ x, deriv (deriv (fun y : ℝ => e (bFb k y))) x =
        (k.1 (x : AddCircle c9)).2) := by
    obtain ⟨z, hz⟩ := k.2
    have hk : bFb k = gamma z := by
      funext x
      change ρ ((k.1 (x : AddCircle c9)).1.1) = gamma z x
      rw [← hz, hrep]
      exact hρe _
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => e (bFb k y))
        (k.1 (x : AddCircle c9)).1.2 x := by
      rw [hk, ← hz, hrep]
      exact ((hf z).differentiable (by norm_num) x).hasDerivAt
    have hdd (x : ℝ) : HasDerivAt (deriv (fun y : ℝ => e (bFb k y)))
        (k.1 (x : AddCircle c9)).2 x := by
      rw [hk, ← hz, hrep]
      exact (((hf z).deriv' (n := 1)).differentiable (by norm_num) x).hasDerivAt
    refine ⟨hk.symm ▸ p8 z, hk.symm ▸ hC2 z, ?_, ?_, hd, hdd,
      fun x => (hd x).deriv, fun x => (hdd x).deriv⟩
    · exact hk.symm ▸ ajq z
    · intro x
      rw [hk, ← hz, hrep]
  have heval : Continuous
      (fun p : K × ℝ => p.1.1 (p.2 : AddCircle c9)) :=
    (continuous_subtype_val.comp continuous_fst).eval
      ((AddCircle.continuous_mk' c9).comp continuous_snd)
  refine ⟨J, isCompact_range J.continuous, hrep, z4, ?_, ?_, ?_, ?_⟩
  · exact heval.fst.fst.congr (fun p => ((z4 p.1).2.2.2.1 p.2).symm)
  · exact heval.fst.snd.congr (fun p => ((z4 p.1).2.2.2.2.2.2.1 p.2).symm)
  · exact heval.snd.congr (fun p => ((z4 p.1).2.2.2.2.2.2.2 p.2).symm)
  · intro z x
    change ρ ((J z (x : AddCircle c9)).1.1) = gamma z x
    rw [hrep]
    exact hρe _
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tIs
    (F : bY n M (Icc a b)) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e) {U : Set W} (hU : IsOpen U)
    (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {t : ℝ} (ht : t ∈ Icc a b) {L0 : ℝ} (hL0 : 0 < L0)
    {γ : ℝ → M} (hγp : Function.Periodic γ L0)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 γ)
    (ajq : ∀ x, jV (n := n) γ x ≠ 0)
    {v0 : ℝ} (hv0 : 0 < v0)
    (oM : ∀ x, oc F (fun y _ => γ y) t x = v0)
    {eps : ℝ} (oQ : 0 < eps) :
    let c := fun x => e (γ x)
    ∃ r : ℝ → W, ∃ m : ℝ, 0 < m ∧ |m - v0| < eps ∧
      ContDiff ℝ ∞ r ∧ Function.Periodic r L0 ∧
      (∀ x, r x ∈ U ∧ e (ρ (r x)) = r x) ∧
      (∀ x, mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r x) (deriv r x) ≠ 0) ∧
      (∀ x, oc F (fun y _ => ρ (r y)) t x = m) ∧
      ∀ x, ‖r x - c x‖ < eps ∧ ‖deriv r x - deriv c x‖ < eps ∧
        ‖deriv (deriv r) x - deriv (deriv c) x‖ < eps := by
  let gamma := fun x : ℝ => γ (x / v0)
  have hinv (x : ℝ) : HasDerivAt (fun y : ℝ => y / v0) (1 / v0) x :=
    (hasDerivAt_id x).div_const v0
  have kZT : ContDiff ℝ 2 (fun x : ℝ => x / v0) := contDiff_id.div_const v0
  have kN : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma := hγ.comp kZT.contMDiff
  have tJT : Function.Periodic gamma (v0 * L0) := by
    intro x
    change γ ((x + v0 * L0) / v0) = γ (x / v0)
    have harg : (x + v0 * L0) / v0 = x / v0 + L0 := by
      field_simp
    rw [harg]
    exact hγp (x / v0)
  have tJU (x : ℝ) : jV (n := n) gamma x =
      (1 / v0) • jV (n := n) γ (x / v0) :=
    b47 (hγ.mdifferentiable (by norm_num) _) (hinv x)
  have tJV (x : ℝ) : jV (n := n) gamma x ≠ 0 := by
    rw [tJU]
    exact smul_ne_zero (one_div_pos.mpr hv0).ne' (ajq _)
  have hunit (x : ℝ) : oc F (fun y _ => gamma y) t x = 1 := by
    change oc F (fun y _ => γ (y / v0)) t x = 1
    rw [cr5 F (fun y _ => γ y)
      (hγ.mdifferentiable (by norm_num) _) (hinv x) (one_div_pos.mpr hv0).le,
      oM]
    exact one_div_mul_cancel hv0.ne'
  let D := 1 + v0 + v0 ^ 2
  let delta := eps / D
  have hD : 0 < D := by dsimp only [D]; positivity
  have hdelta : 0 < delta := div_pos oQ hD
  have tJW : D * delta = eps := mul_div_cancel₀ _ hD.ne'
  have cQ (z : ℝ) (hz : z < D) : z * delta < eps :=
    (mul_lt_mul_of_pos_right hz hdelta).trans_eq tJW
  have ceI : delta < eps := by
    simpa only [one_mul] using
      cQ 1 (by dsimp only [D]; nlinarith only [hv0, sq_nonneg v0])
  have dOX : v0 * delta < eps :=
    cQ v0 (by dsimp only [D]; nlinarith only [sq_nonneg v0])
  have oio : v0 ^ 2 * delta < eps :=
    cQ (v0 ^ 2) (by dsimp only [D]; linarith only [hv0])
  obtain ⟨dlY, oip, tJX, tJY, kZU, tJZ, oiq,
      tJ0, tJ1, iJ⟩ :=
    oie F he hU heU hρ hρe ht
      (mul_pos hv0 hL0) tJT kN tJV hunit hdelta
  let eLG := fun x => e (gamma x)
  let c := fun x => e (γ x)
  let r := fun x => dlY (v0 * x)
  let m := v0 * oip
  have tJ2 : ContDiff ℝ 2 eLG :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp kN).contDiff
  have hlin (x : ℝ) : HasDerivAt (fun y : ℝ => v0 * y) v0 x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul v0
  have abK (f : ℝ → W) (hf : ContDiff ℝ 2 f) :
      (∀ x, deriv (fun y => f (v0 * y)) x = v0 • deriv f (v0 * x)) ∧
      ∀ x, deriv (deriv (fun y => f (v0 * y))) x =
        v0 ^ 2 • deriv (deriv f) (v0 * x) := by
    have fO (x : ℝ) : deriv (fun y => f (v0 * y)) x =
        v0 • deriv f (v0 * x) :=
      ((hf.differentiable (by norm_num) _).hasDerivAt.scomp x (hlin x)).deriv
    refine ⟨fO, ?_⟩
    have heq : deriv (fun y => f (v0 * y)) = fun x => v0 • deriv f (v0 * x) :=
      funext fO
    intro x
    rw [heq]
    have hd := ((hf.differentiable_deriv_two _).hasDerivAt.scomp x (hlin x)).fun_const_smul v0
    simpa only [Function.comp_def, smul_smul, pow_two] using hd.deriv
  have hcc : c = fun x => eLG (v0 * x) := by
    funext x
    dsimp only [c, eLG, gamma]
    rw [mul_div_cancel_left₀ x hv0.ne']
  have oir := abK dlY
    (kZU.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  have ois := abK eLG tJ2
  have hr1 (x : ℝ) : deriv r x = v0 • deriv dlY (v0 * x) := oir.1 x
  have hr2 (x : ℝ) : deriv (deriv r) x =
      v0 ^ 2 • deriv (deriv dlY) (v0 * x) := oir.2 x
  have hc1 (x : ℝ) : deriv c x = v0 • deriv eLG (v0 * x) := by
    rw [hcc]
    exact ois.1 x
  have hc2 (x : ℝ) : deriv (deriv c) x =
      v0 ^ 2 • deriv (deriv eLG) (v0 * x) := by
    rw [hcc]
    exact ois.2 x
  have tJ3 : |m - v0| < eps := by
    have heq : m - v0 = v0 * (oip - 1) := by dsimp only [m]; ring
    rw [heq, abs_mul, abs_of_pos hv0]
    exact (mul_lt_mul_of_pos_left tJY hv0).trans dOX
  have hr : ContDiff ℝ ∞ r := kZU.comp (contDiff_const.mul contDiff_id)
  have hrp : Function.Periodic r L0 := by
    intro x
    change dlY (v0 * (x + L0)) = dlY (v0 * x)
    rw [mul_add]
    exact tJZ (v0 * x)
  have aAt : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun y => ρ (dlY y)) :=
    hρ.comp_contMDiff kZU.contMDiff (fun y => (oiq y).1)
  refine ⟨r, m, mul_pos hv0 tJX, tJ3, hr, hrp,
    fun x => oiq (v0 * x), ?_, ?_, ?_⟩
  · intro x
    change mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (dlY (v0 * x)) (deriv r x) ≠ 0
    erw [hr1, map_smul]
    exact smul_ne_zero hv0.ne' (tJ0 _)
  · intro x
    calc
      oc F (fun y _ => ρ (r y)) t x =
          v0 * oc F (fun y _ => ρ (dlY y)) t (v0 * x) :=
        cr5 F (fun y _ => ρ (dlY y))
          (aAt.mdifferentiable (by simp) _) (hlin x) hv0.le
      _ = m := by rw [tJ1]
  · intro x
    change ‖r x - c x‖ < eps ∧ ‖deriv r x - deriv c x‖ < eps ∧
      ‖deriv (deriv r) x - deriv (deriv c) x‖ < eps
    have hn := iJ (v0 * x)
    change ‖dlY (v0 * x) - eLG (v0 * x)‖ < delta ∧
      ‖deriv dlY (v0 * x) - deriv eLG (v0 * x)‖ < delta ∧
      ‖deriv (deriv dlY) (v0 * x) - deriv (deriv eLG) (v0 * x)‖ < delta at hn
    refine ⟨?_, ?_, ?_⟩
    · change ‖dlY (v0 * x) - c x‖ < eps
      rw [hcc]
      exact hn.1.trans ceI
    · rw [hr1, hc1, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hv0]
      exact (mul_lt_mul_of_pos_left hn.2.1 hv0).trans dOX
    · rw [hr2, hc2, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg v0)]
      exact (mul_lt_mul_of_pos_left hn.2.2 (sq_pos_of_pos hv0)).trans oio
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u v w
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {Z : Type w} [Qb Z] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem joZ
    (F : bY n M (Icc a b))
    (tau : Z → ℝ) (kB : Qc tau)
    (htime : ∀ z, tau z ∈ Icc a b)
    (gamma : Z → ℝ → M)
    (hC2 : ∀ z, Qr 𝓘(ℝ, ℝ) (𝓡 n) 2 (gamma z))
    {e : M → W} (he : Qr (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qo 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    (hρe : ∀ p, ρ (e p) = p)
    (hzero : Qc (fun z : Z × ℝ => e (gamma z.1 z.2)))
    (fO : Qc (fun z : Z × ℝ =>
      deriv (fun y => e (gamma z.1 y)) z.2))
    (kJ : Qc (fun z : Z × ℝ =>
      deriv (deriv (fun y => e (gamma z.1 y))) z.2)) :
    Qc (fun z : Z × ℝ => gamma z.1 z.2) ∧
    Qc (fun z : Z × ℝ =>
      bsK (n := n) (gamma z.1) z.2) ∧
    Qc (fun z : Z × ℝ =>
      dOm (F.connection (tau z.1)) (gamma z.1) z.2) := by
  have kN : Qc (fun z : Z × ℝ => gamma z.1 z.2) :=
    (hρ.continuousOn.comp_continuous hzero
      (fun _ => heU (mem_range_self _))).congr (fun z => hρe (gamma z.1 z.2))
  have oD (z : Z) : Qj ℝ 2 (fun x => e (gamma z x)) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp (hC2 z)).contDiff
  have hderiv (z : Z) (x : ℝ) : Qn (fun y => e (gamma z y))
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma z x)
        (jV (n := n) (gamma z) x) : W) x := by
    have hchain : fderiv ℝ (fun y => e (gamma z y)) x =
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma z x)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (gamma z) x) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp x (he.mdifferentiable (by simp)).mdifferentiableAt
        ((hC2 z x).mdifferentiableAt (by norm_num))
    exact ((oD z).differentiable (by norm_num) x).hasDerivAt.congr_deriv
      (congrArg (fun L : ℝ →L[ℝ] W => L 1) hchain)
  have kYW : Qc (fun z : Z × ℝ =>
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma z.1 z.2)
        (jV (n := n) (gamma z.1) z.2) : W)) :=
    fO.congr (fun z => (hderiv z.1 z.2).deriv)
  have eLb : Qc (fun z : Z × ℝ =>
      bsK (n := n) (gamma z.1) z.2) :=
    continuousOn_univ.mp
      (d5g he hU heU hρ hρe
        (fun z : Z × ℝ => gamma z.1 z.2)
        (fun z => jV (n := n) (gamma z.1) z.2)
        kN.continuousOn kYW.continuousOn)
  have hB : Qh
      (fun z : (ℝ × W) × W =>
        (auE (F.connection z.1.1) e (ρ z.1.2)
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2)
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2) : W))
      ((Icc a b ×ˢ U) ×ˢ univ) :=
    (fHs F he hU hρ).continuousOn
  let bIc : Z × ℝ → (ℝ × W) × W := fun z =>
    ((tau z.1, e (gamma z.1 z.2)), deriv (fun y => e (gamma z.1 y)) z.2)
  have anc : Qc bIc :=
    ((kB.comp continuous_fst).prodMk hzero).prodMk fO
  have hmem (z : Z × ℝ) : bIc z ∈ ((Icc a b ×ˢ U) ×ˢ univ) :=
    ⟨⟨htime z.1, heU (mem_range_self _)⟩, mem_univ _⟩
  have dyZ := hB.comp_continuous (f := bIc) anc hmem
  have hleft := (boq he hU heU hρ hρe).2.2
  have dxC : Qc (fun z : Z × ℝ =>
      (auE (F.connection (tau z.1)) e (gamma z.1 z.2)
        (jV (n := n) (gamma z.1) z.2)
        (jV (n := n) (gamma z.1) z.2) : W)) := by
    apply dyZ.congr
    intro z
    change auE (F.connection (tau z.1)) e (ρ (e (gamma z.1 z.2)))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e (gamma z.1 z.2))
        (deriv (fun y => e (gamma z.1 y)) z.2))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e (gamma z.1 z.2))
        (deriv (fun y => e (gamma z.1 y)) z.2)) = _
    rw [(hderiv z.1 z.2).deriv]
    erw [hleft (gamma z.1 z.2) (jV (n := n) (gamma z.1) z.2),
      hρe (gamma z.1 z.2)]
  have kYX : Qc (fun z : Z × ℝ =>
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma z.1 z.2)
        (adf (F.connection (tau z.1)) (gamma z.1)
          (fun y => jV (n := n) (gamma z.1) y) z.2) : W)) := by
    apply (kJ.sub dxC).congr
    intro z
    simp only [Pi.sub_apply]
    rw [gqT
      (F.connection (tau z.1)) he (hC2 z.1) z.2]
    abel
  refine ⟨kN, eLb, ?_⟩
  exact continuousOn_univ.mp
    (d5g he hU heU hρ hρe
      (fun z : Z × ℝ => gamma z.1 z.2)
      (fun z => adf (F.connection (tau z.1)) (gamma z.1)
        (fun y => jV (n := n) (gamma z.1) y) z.2)
      kN.continuousOn kYX.continuousOn)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem jpY
    (F : bY n M (Icc a b)) {c : ℝ → ℝ → M} {J : Set ℝ}
    (hc : akG F c J) (hi : bom F c J)
    {tau s : ℝ} (hat : a < tau) (hts : tau < s) (abC : Icc tau s ⊆ J)
    {psi : ℝ → ℝ} (aad : Qj ℝ 2 psi) (hpos : ∀ x, 0 < deriv psi x)
    (hshift : ∀ x, psi (x + c9) = psi x + c9)
    {v0 : ℝ} (axB : ∀ x, oc F (fun y t => c (psi y) t) tau x = v0)
    {e : M → W} (he : Qr (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qo 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p) :
    ∃ Q : ℝ → C(Icc tau s, W),
      (∀ x (t : Icc tau s), Q x t = e (c (psi x) t)) ∧
      Qj ℝ ∞ Q ∧
      (∀ t ∈ Icc tau s, Qr 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => c (psi x) t)) ∧
      ∀ k : ℕ, Qh
        (fun z : ℝ × ℝ => iteratedDeriv k (fun x => e (c (psi x) z.2)) z.1)
        (univ ×ˢ Icc tau s) := by
  let d := fun x t => c (psi x) t
  let q := fun x t => e (d x t)
  let v := fun x t => oc F d t x
  let K := fun (i : ℕ) (t x : ℝ) => match i with
    | 0 => afv F c t x
    | i + 1 => abb F c i t x
  let R : ℕ → ℝ → ℝ → W :=
    fun i x t => mfderiv (𝓡 n) 𝓘(ℝ, W) e (d x t) (K i t (psi x))
  let A : (ℝ × W) × (W × W) → ℝ := fun z =>
    (F.connection z.1.1).e4 (ρ z.1.2)
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.1)
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.1) +
      (F.metric z.1.1).inner (ρ z.1.2)
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.2)
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.2)
  let B : (ℝ × W) × (W × W) → W := fun z =>
    auE (F.connection z.1.1) e (ρ z.1.2)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.1)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.2)
  have htime : Icc tau s ⊆ Icc a b := abC.trans hc.aIH
  have awc := jpD F hU hρ
  have d7 := (cG1 F hU hρ
    (contMDiff_const (c := (0 : ℝ)))).1
  have kY0 : Qj ℝ ∞
      (fun z : (ℝ × W) × (W × W) => (z.1, z.2.1)) := by fun_prop
  have kY1 : Qj ℝ ∞
      (fun z : (ℝ × W) × (W × W) => (z.1, z.2.2)) := by fun_prop
  have hYJ := awc.comp (s := (Icc tau s ×ˢ U) ×ˢ univ)
    kY0.contDiffOn
    (fun z hz => ⟨⟨htime hz.1.1, hz.1.2⟩, mem_univ _⟩)
  have hYM := d7.comp (s := (Icc tau s ×ˢ U) ×ˢ univ)
    kY1.contDiffOn
    (fun z hz => ⟨⟨htime hz.1.1, hz.1.2⟩, mem_univ _⟩)
  have hA : Qf ℝ ∞ A ((Icc tau s ×ˢ U) ×ˢ univ) := hYJ.add hYM
  have hB : Qf ℝ ∞ B ((Icc tau s ×ˢ U) ×ˢ univ) :=
    (epD F he hU hρ).mono
      (fun z hz => ⟨⟨htime hz.1.1, hz.1.2⟩, hz.2⟩)
  have hrec := tJD F hc hi hat hts abC
    aad hpos he hU heU hρ hρe
  change ContinuousOn (fun z : ℝ × ℝ => q z.1 z.2) (univ ×ˢ Icc tau s) ∧
    Qh (fun z : ℝ × ℝ => v z.1 z.2) (univ ×ˢ Icc tau s) ∧
    (∀ i, Qh (fun z : ℝ × ℝ => R i z.1 z.2) (univ ×ˢ Icc tau s)) ∧
    (∀ t ∈ Icc tau s, ∀ x, Qn (fun y => q y t) (v x t • R 0 x t) x) ∧
    (∀ i, ∀ t ∈ Icc tau s, ∀ x, Qn (fun y => R i y t)
      (v x t • (B ((t, q x t), (R 0 x t, R i x t)) + R (i + 1) x t)) x) at hrec
  obtain ⟨hq, _hv, hR, cG7, fH1⟩ := hrec
  have hd : akG F d J :=
    epL F hc aad hpos hshift
  have hH := ohi F hc aad hpos
    (hi.cG0 0)
  have hleft := (boq he hU heU hρ hρe).2.2
  have czs (t : ℝ) (ht : t ∈ Icc tau s) (x : ℝ) :
      A ((t, q x t), (R 0 x t, R 1 x t)) =
        ajm F d t x + abB F d t x := by
    have hS := hW7 F c
      ((hc.wA_regular t (abC ht)).mdifferentiable (by norm_num) (psi x))
      ((aad.differentiable (by norm_num) x).hasDerivAt) (hpos x)
    have kq := dOy F c
      ((hc.wA_regular t (abC ht)).mdifferentiable (by norm_num))
      (aad.differentiable (by norm_num)) hpos
      ((b9M F c (hc.wA_regular t (abC ht))
        (hc.immersed t (abC ht)) (psi x)).mdifferentiableAt (by norm_num))
    dsimp only [A, q, R]
    erw [hleft (d x t) (K 0 t (psi x)), hleft (d x t) (K 1 t (psi x)), hρe (d x t)]
    change (F.connection t).e4 (d x t)
        (afv F c t (psi x)) (afv F c t (psi x)) +
      (F.metric t).inner (d x t)
        (adK F c t (psi x)) (adK F c t (psi x)) = _
    rw [← hS, ← kq]
    rfl
  have kY2 (x : ℝ) (t : ℝ) (ht : t ∈ Icc tau s) :
      v x t = v0 * Real.exp (-∫ u in tau..t, A ((u, q x u), (R 0 x u, R 1 x u))) := by
    have hsub : Icc tau t ⊆ J := fun u hu => abC ⟨hu.1, hu.2.trans ht.2⟩
    have hp := kYn F hd hH ht.1 hsub x
    have hInt : (∫ u in tau..t, A ((u, q x u), (R 0 x u, R 1 x u))) =
        ∫ u in tau..t, ajm F d u x + abB F d u x := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hut : u ∈ Icc tau t := by simpa only [uIcc_of_le ht.1] using hu
      exact czs u ⟨hut.1, hut.2.trans ht.2⟩ x
    rw [hInt, ← axB x]
    exact hp
  obtain ⟨Q, V, ae0o, dOR, _hVvalue, _hRvalue, hQ, _hV, _hRp⟩ :=
    og9 hts hU A B hA hB
      q v R v0 hq hR (fun x t _ => heU (mem_range_self (d x t))) kY2 cG7 fH1
  have sO (t : Icc tau s) : Qj ℝ ∞ (fun x => q x t) := by
    let ev : C(Icc tau s, W) →L[ℝ] W := ContinuousMap.evalCLM ℝ t
    have heval := ev.contDiff.comp hQ
    change ContDiff ℝ ∞ (fun x => Q x t) at heval
    have heq : (fun x => Q x t) = fun x => q x t := funext fun x => dOR x t
    rwa [heq] at heval
  have tJE (t : ℝ) (ht : t ∈ Icc tau s) :
      Qr 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => d x t) := by
    have hcomp := hρ.comp_contMDiff (sO ⟨t, ht⟩).contMDiff
      (fun x => heU (mem_range_self (d x t)))
    exact hcomp.congr (fun x => (hρe (d x t)).symm)
  have nQ (k : ℕ) (t : Icc tau s) :
      iteratedDeriv k (fun x => q x t) = fun x => iteratedDeriv k Q x t := by
    induction k with
    | zero =>
      simp only [iteratedDeriv_zero]
      exact funext (fun x => (dOR x t).symm)
    | succ k ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
      funext x
      have hqd := (hQ.differentiable_iteratedDeriv k
        (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k) x).hasDerivAt
      exact ((ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp_hasDerivAt x hqd).deriv
  refine ⟨Q, dOR, hQ, tJE, ?_⟩
  intro k
  have arf : Qc (fun z : ℝ × ℝ => iteratedDeriv k Q z.1) :=
    (hQ.continuous_iteratedDeriv k
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).comp continuous_fst
  have bqd : Qc (fun z : ℝ × ℝ => projIcc tau s hts.le z.2) :=
    continuous_projIcc.comp continuous_snd
  have hcont := continuous_eval.comp (arf.prodMk bqd)
  apply hcont.continuousOn.congr
  intro z hz
  change iteratedDeriv k (fun x => q x z.2) z.1 =
    iteratedDeriv k Q z.1 (projIcc tau s hts.le z.2)
  rw [projIcc_of_mem _ hz.2]
  exact congrFun (nQ k ⟨z.2, hz.2⟩) z.1
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
open amv
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "S" => State ((ℤ × Fin 2) × ι)
theorem tJs
    (F : bY n M (Icc a b)) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e) {U : Set W} (hU : IsOpen U)
    (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {t : ℝ} (ht : t ∈ Icc a b) {γ : ℝ → M}
    (hγp : Function.Periodic γ L) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 γ)
    (ajq : ∀ x, jV (n := n) γ x ≠ 0)
    (hunit : ∀ x, oc F (fun y _ => γ y) t x = 1) :
    let c := fun x => e (γ x)
    let D0 := fun (z : S) (x : ℝ) =>
      WithLp.toLp 2 (akB (L := L) 1 0 (by omega) z (x : AddCircle L))
    let D1 := fun (z : S) (x : ℝ) =>
      WithLp.toLp 2 (akB (L := L) 1 1 (by omega) z (x : AddCircle L))
    ∃ (r : ℕ → ℝ → W) (m : ℕ → ℝ) (w : S) (wn : ℕ → S),
      (∀ j, 1 / 2 ≤ m j ∧ m j ≤ 3 / 2) ∧ Tendsto m atTop (𝓝 1) ∧
      (∀ j, ContDiff ℝ ∞ (r j)) ∧ (∀ j, Function.Periodic (r j) L) ∧
      (∀ j x, r j x ∈ U ∧ e (ρ (r j x)) = r j x) ∧
      (∀ j x, mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r j x) (deriv (r j) x) ≠ 0) ∧
      (∀ j x, oc F (fun y _ => ρ (r j y)) t x = m j) ∧
      (∀ eps > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ x,
        ‖r j x - c x‖ < eps ∧ ‖deriv (r j) x - deriv c x‖ < eps ∧
          ‖deriv (deriv (r j)) x - deriv (deriv c) x‖ < eps) ∧
      (∀ x, D0 w x = c x ∧ D1 w x = deriv c x) ∧
      (∀ j x, D0 (wn j) x = r j x ∧ D1 (wn j) x = deriv (r j) x) ∧
      Tendsto wn atTop (𝓝 w) ∧
      ∀ j, ContDiff ℝ ∞ (fun s : ℝ => arK (L := L) s (wn j)) := by
  classical
  dsimp only
  let c := fun x => e (γ x)
  let eps := fun j : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j
  have oQ (j : ℕ) : 0 < eps j := by dsimp only [eps]; positivity
  have hZ8 (j : ℕ) : eps j ≤ 1 / 2 := by
    have hp : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [eps]
    linarith only [hp]
  have tJP : Tendsto eps atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).const_mul (1 / 2 : ℝ)
  have hZ9 (η : ℝ) (hη : 0 < η) : ∃ N : ℕ, ∀ j ≥ N, eps j < η := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tJP η hη
    refine ⟨N, fun j hj => ?_⟩
    simpa only [Real.dist_eq, sub_zero, abs_of_pos (oQ j)] using hN j hj
  have happ (j : ℕ) := oie
    F he hU heU hρ hρe ht (Fact.out : 0 < L) hγp hγ ajq hunit (oQ j)
  choose r m _hmpos dzo hr hrp a2N kZr hY9 cfw using happ
  have hc : ContDiff ℝ 2 c :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp hγ).contDiff
  have hc1 : ContDiff ℝ 1 (deriv c) := hc.deriv' (n := 1)
  have hcd := hc.differentiable (by norm_num)
  have oik := hc1.differentiable (by norm_num)
  have hcp : Function.Periodic c L := hγp.comp e
  have oil := hcp.a2J hcd
  have tJQ := oil.a2J oik
  have hr2 (j : ℕ) : ContDiff ℝ 2 (r j) :=
    (hr j).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hr1 (j : ℕ) : ContDiff ℝ 1 (deriv (r j)) := (hr2 j).deriv' (n := 1)
  have hrd (j : ℕ) := (hr2 j).differentiable (by norm_num)
  have h0g (j : ℕ) := (hr1 j).differentiable (by norm_num)
  have oim (j : ℕ) := (hrp j).a2J (hrd j)
  have tJR (j : ℕ) := (oim j).a2J (h0g j)
  let lift (g : ℝ → W) (hg : Continuous g) (hp : Function.Periodic g L) :
      C(AddCircle L, W) := ⟨hp.lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff.mpr hg⟩
  let f0 := lift c hc.continuous hcp
  let f1 := lift (deriv c) hc1.continuous oil
  let f2 := lift (deriv (deriv c)) hc1.continuous_deriv_one tJQ
  let fn0 := fun j => lift (r j) (hr j).continuous (hrp j)
  let fn1 := fun j => lift (deriv (r j)) (hr1 j).continuous (oim j)
  let fn2 := fun j => lift (deriv (deriv (r j))) (hr1 j).continuous_deriv_one (tJR j)
  have hconv {f : C(AddCircle L, W)} {fs : ℕ → C(AddCircle L, W)}
      (hfs : ∀ j, ‖fs j - f‖ ≤ eps j) : Tendsto fs atTop (𝓝 f) := by
    apply Metric.tendsto_atTop.mpr
    intro η hη
    obtain ⟨N, hN⟩ := hZ9 η hη
    exact ⟨N, fun j hj => by simpa only [dist_eq_norm] using (hfs j).trans_lt (hN j hj)⟩
  have hfn0 : Tendsto fn0 atTop (𝓝 f0) := by
    apply hconv
    intro j
    apply (ContinuousMap.norm_le _ (oQ j).le).mpr
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (cfw j y).1.le
  have kZt : Tendsto fn2 atTop (𝓝 f2) := by
    apply hconv
    intro j
    apply (ContinuousMap.norm_le _ (oQ j).le).mpr
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (cfw j y).2.2.le
  let E : W ≃L[ℝ] (ι → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  let A := E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)
  obtain ⟨w, wn, hw, hwn, jqn, zW⟩ := tIx
    (A f0) (A f1) (A f2) (fun j => A (fn0 j)) (fun j => A (fn1 j)) (fun j => A (fn2 j))
    (fun x => E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hcd x).hasDerivAt)
    (fun x => E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (oik x).hasDerivAt)
    (fun j x => E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hrd j x).hasDerivAt)
    (fun j x => E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (h0g j x).hasDerivAt)
    (A.continuous.continuousAt.tendsto.comp hfn0)
    (A.continuous.continuousAt.tendsto.comp kZt)
  have hw0 (x : ℝ) : WithLp.toLp 2
      (akB (L := L) 1 0 (by omega) w (x : AddCircle L)) = c x := by
    rw [hw]
    exact E.symm_apply_apply (c x)
  have oin (j : ℕ) (x : ℝ) : WithLp.toLp 2
      (akB (L := L) 1 0 (by omega) (wn j) (x : AddCircle L)) = r j x := by
    rw [hwn j]
    exact E.symm_apply_apply (r j x)
  have fO (z : S) (g : ℝ → W)
      (hz : ∀ x : ℝ, WithLp.toLp 2
        (akB (L := L) 1 0 (by omega) z (x : AddCircle L)) = g x)
      (x : ℝ) : WithLp.toLp 2
        (akB (L := L) 1 1 (by omega) z (x : AddCircle L)) = deriv g x := by
    have hd := E.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (eLg (L := L) (k := 1) (j := 0) (by omega) z x)
    change HasDerivAt (fun y : ℝ => E.symm
      (akB (L := L) 1 0 (by omega) z (y : AddCircle L))) _ x at hd
    have hf : (fun y : ℝ => E.symm
        (akB (L := L) 1 0 (by omega) z (y : AddCircle L))) = g := funext hz
    rw [hf] at hd
    exact hd.deriv.symm
  refine ⟨r, m, w, wn, ?_, ?_, hr, hrp, a2N, kZr, hY9, ?_,
    fun x => ⟨hw0 x, fO w c hw0 x⟩,
    fun j x => ⟨oin j x, fO (wn j) (r j) (oin j) x⟩, jqn, ?_⟩
  · intro j
    have hm := abs_lt.mp (dzo j)
    have kF := hZ8 j
    constructor <;> linarith only [hm.1, hm.2, kF]
  · apply Metric.tendsto_atTop.mpr
    intro η hη
    obtain ⟨N, hN⟩ := hZ9 η hη
    exact ⟨N, fun j hj => by simpa only [Real.dist_eq] using (dzo j).trans (hN j hj)⟩
  · intro η hη
    obtain ⟨N, hN⟩ := hZ9 η hη
    exact ⟨N, fun j hj x => ⟨(cfw j x).1.trans (hN j hj),
      (cfw j x).2.1.trans (hN j hj), (cfw j x).2.2.trans (hN j hj)⟩⟩
  · intro j
    apply zW j
    exact E.toContinuousLinearMap.contDiff.comp (hr j)
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.u9
open amv cfq c88
theorem tF4
    {iota E : Type*} [Countable iota]
    [Ql E] [Qs ℝ E] [SecondCountableTopology E]
    [MeasurableSpace (State iota)] [BorelSpace (State iota)]
    (lambda : iota → NNReal) (w : State iota) {a5n c9a : ℝ}
    (bLs : 0 < a5n) (eLs : 0 < c9a)
    (M : E →L[ℝ] State iota →L[ℝ] State iota)
    (G : ℝ × State iota → E) (Q : ℝ × State iota → State iota)
    (hG : Qj ℝ 1 G) (hQ : Qj ℝ 1 Q) (hzero : G (0, w) = 0)
    (zO : ∀ R : ℝ, 0 ≤ R → ∃ KG KQ : NNReal, ∀ t u v,
      ‖u‖ ≤ R → ‖v‖ ≤ R →
        ‖G (t, u) - G (t, v)‖ ≤ KG * ‖u - v‖ ∧
        ‖Q (t, u) - Q (t, v)‖ ≤ KQ * ‖u - v‖)
    {O : Set (ℝ × State iota)} (hO : IsOpen O) (hw : (0, w) ∈ O)
    (hext : ∀ k : ℕ, ∃ (Gk : ℝ × State iota → E) (Qk : ℝ × State iota → State iota),
      Qj ℝ k Gk ∧ Qj ℝ k Qk ∧
      ∀ t u, 0 ≤ t → (t, u) ∈ O → G (t, u) = Gk (t, u) ∧ Q (t, u) = Qk (t, u)) :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ a5n ∧ T ≤ 1 ∧
      ∃ (F : aiB iota T) (u : State iota → aiB iota T),
        ‖F‖ < c9a / 2 ∧ u w = F ∧ Qt ℝ ∞ u w ∧
        Qt ℝ ∞ (fun w' => avR lambda w' hT.le (u w')) w ∧
        (∀ᶠ w' in 𝓝 w, ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
          u w' t =
            M (G (t, avR lambda w' hT.le (u w') ⟨t, ht⟩))
              (aII lambda w' t + awD hT.le lambda (u w') t -
                aea lambda
                  (avR lambda w' hT.le (u w') ⟨t, ht⟩)) +
              Q (t, avR lambda w' hT.le (u w') ⟨t, ht⟩)) ∧
        (∀ᶠ z : State iota × aiB iota T in 𝓝 (w, F),
          (∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
            z.2 t =
              M (G (t, avR lambda z.1 hT.le z.2 ⟨t, ht⟩))
                (aII lambda z.1 t + awD hT.le lambda z.2 t -
                  aea lambda
                    (avR lambda z.1 hT.le z.2 ⟨t, ht⟩)) +
                Q (t, avR lambda z.1 hT.le z.2 ⟨t, ht⟩)) ↔ u z.1 = z.2) ∧
        (∀ t : Icc (0 : ℝ) T,
          ((t : ℝ), avR lambda w hT.le F t) ∈ O) ∧
        ∀ t : Icc (0 : ℝ) T,
          ‖avR lambda w hT.le F t - aKK lambda (t : ℝ).toNNReal w‖ < c9a := by
  obtain ⟨hXw, ck8, tF5, kYs, kYt, _hTdom1, hdomain⟩ :=
    ogp lambda w
      (ContinuousMap.const Unit) ContinuousMap.continuous_const' hO (fun _ => hw) bLs
  let r0 := min c9a hXw
  have hr0 : 0 < r0 := lt_min eLs ck8
  have kYu : r0 ≤ c9a := min_le_left _ _
  have tF6 : r0 ≤ hXw := min_le_right _ _
  obtain ⟨KG, KQ, hcoeff⟩ := zO (‖w‖ + r0) (by positivity)
  obtain ⟨T1, hT1, hXy, N, _hepsEq, _hprincipal, _hlower, oQ, hsource⟩ :=
    ogq lambda w kYs hr0 M
      (fun t u => G (t, u)) (fun t u => Q (t, u)) hG.continuous hQ.continuous KG KQ
      (fun t _ u v hu hv => (hcoeff t u v hu hv).1)
      (fun t _ u v hu hv => (hcoeff t u v hu hv).2) hzero
  have hXH := hsource.mono (fun _ ht x hx => (ht x).2 hx)
  obtain ⟨r, hr, cPZ, T, hT, eLt, dzh, aaS, cZu⟩ :=
    N.ogr hT1 oQ (show 0 < r0 / 2 by positivity)
  let Nt := N.restrict eLt
  let kappa : ℝ := 2 * Nt.bV9 + 8 * Nt.aI9 * r +
    2 * Nt.aI9 *
      ‖(czp lambda w hT.le).1.toLp (aII lambda w)‖ +
    2 * Nt.aOp * Real.sqrt T
  have kYv : 0 ≤ kappa := by dsimp [kappa]; positivity
  have c9b : kappa < 1 := aaS
  have hz : ‖Nt.czq.toLp (fun t => Nt.toFun t 0)‖ < (1 - kappa) * r / 2 :=
    cZu
  have aaj : ‖Nt.czq.toLp (fun t => Nt.toFun t 0)‖ ≤ (1 - kappa) * r := by
    have hpos := mul_pos (sub_pos.mpr c9b) hr
    linarith only [hz, hpos]
  obtain ⟨F, _U, _D, _E, hF, _hU, _hD, _hE, hfix, _hrest⟩ :=
    Nt.ogt hT.le dzh hr.le c9b aaj
  have d5r := Nt.ogu hT.le dzh hr c9b hz F hF hfix
  have bxR : ‖F‖ < r0 / 2 := by linarith only [d5r, cPZ, hr]
  have lU (t : Icc (0 : ℝ) T) :
      ((t : ℝ), avR lambda w hT.le F t) ∈ O :=
    hdomain T hT.le (eLt.trans hXy) F
      (bxR.trans_le (by gcongr)) t ()
  have hXM := ae_mono
    (Measure.restrict_mono (Ioc_subset_Ioc le_rfl eLt) le_rfl) hXH
  obtain ⟨R, _hR, hrep, hagree⟩ := Nt.ogv hT.le dzh hr.le
    (show 2 * r ≤ r0 by linarith only [cPZ]) M G Q hG hQ hXM
  have kYw : Qt ℝ ∞ R (w, F) :=
    ogw lambda hT.le M G Q R hrep w F hO lU hext
  have bfi : R (w, F) = F := (hagree F hF).trans hfix
  have d5s : ‖F‖ < r := by linarith only [d5r, hr]
  have kYx (A B : aiB iota T) (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) :
      ‖R (w, A) - R (w, B)‖ ≤ kappa * ‖A - B‖ := by
    rw [hagree A hA, hagree B hB]
    exact Nt.grA hT.le dzh hr.le A B hA hB
  obtain ⟨u, huw, hu, hueq, hunique⟩ :=
    ogx R (k := ∞) (by simp) kYw bfi
      d5s kYv c9b kYx
  refine ⟨T, hT, eLt.trans (hXy.trans kYt), dzh, F, u,
    bxR.trans_le (by gcongr), huw, hu, ?_, ?_, ?_, lU, ?_⟩
  · obtain ⟨V0, _, hV0⟩ := jpN lambda hT.le
    have abf : (fun w' => avR lambda w' hT.le (u w')) =
        fun w' => V0 w' + c89 hT.le lambda (u w') := by
      funext w'
      apply ContinuousMap.ext
      intro t
      change aKK lambda (t : ℝ).toNNReal w' + bSt hT.le lambda (u w') t = _
      rw [ContinuousMap.add_apply, hV0]
      rfl
    rw [abf]
    exact V0.contDiff.contDiffAt.add
      ((c89 hT.le lambda).contDiff.contDiffAt.comp w hu)
  · filter_upwards [hueq] with w' hw'
    have h := hrep w' (u w')
    rw [hw'] at h
    exact h
  · filter_upwards [hunique] with z hz
    refine Iff.trans ⟨?_, ?_⟩ hz
    · intro heq
      apply Lp.ext
      filter_upwards [hrep z.1 z.2, heq, ae_restrict_mem measurableSet_Ioc] with t h1 h2 ht
      exact (h1 ⟨ht.1.le, ht.2⟩).trans (h2 ⟨ht.1.le, ht.2⟩).symm
    · intro heq
      have h := hrep z.1 z.2
      rw [heq] at h
      exact h
  · intro t
    have yT : Real.sqrt T ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt dzh
    apply ((dOA lambda w hT.le F).2.2.1 t).trans_lt
    calc
      (Real.sqrt T + 1) * ‖F‖ ≤ 2 * ‖F‖ := by gcongr; linarith only [yT]
      _ < c9a := by linarith only [bxR, kYu]
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT.rH
theorem wEN
    (P : aqZ.{u})
    (E : esx)
    (U : eOw)
    (S : eOx.{u}) (g0 : k5) :
    Nonempty (bTO.{u} g0) := by
  obtain ⟨standard⟩ := E.existence g0
  obtain ⟨unique⟩ := U.estimates g0 standard
  obtain ⟨lK4⟩ := S.lK4 g0
  refine ⟨{ agW := standard
            eba := ⟨unique⟩
            dTO := lK4
            lKI := ?_ }⟩
  intro p nO hg hr _hrUpper A eta theta hA jh lX a4a
  have oq : ∃ model : agj p.setup.n5,
      Nonempty (cuK p.setup.n5 model) := by
    rw [hg]
    exact ⟨standard, ⟨unique⟩⟩
  obtain ⟨model, ⟨wFu⟩⟩ := oq
  exact wFv P p.setup model wFu
    (wO (p.i - 1)) nO A eta theta hr hA jh lX a4a
end PoincareMT.rH
end
