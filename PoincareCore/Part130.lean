/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.UnitInterval
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import PoincareCore.Part123
import PoincareCore.Part124
import PoincareCore.Part127
import PoincareCore.Part126
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => ContDiff
local notation:max "Qh" => ContMDiffAt
local notation:max "Qi" => HasDerivAt
local notation:max "Qj" => ContDiffAt
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => IsCompact
local notation:max "Qm" => NormedAddCommGroup
local notation:max "Qn" => DifferentiableAt
local notation:max "Qo" => OpenPartialHomeomorph
local notation:max "Qp" => MeasurableSpace
local notation:max "Qq" => BorelSpace
local notation:max "Qr" => HasFDerivAt
local notation:max "Qs" => Diffeomorph
local notation:max "Qt" => Continuous
local notation:max "Qu" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.aRH
open abq ah8 aOe
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
def a7s (g : RiemannianMetric n M) (D : aO g)
    (q : ℝ → M) (V : (t : ℝ) → Qb (𝓡 n) (q t)) (t : ℝ) : ℝ :=
  g.inner (q t) (afs g q V 1 t) (afs g q V 1 t) -
    g.inner (q t) (D.curvature (q t) (V t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) (V t)
theorem c7J (g : RiemannianMetric n M) (a : M) {z : M}
    (hz : z ∈ (extChartAt (𝓡 n) a).source) (v w : Qb (𝓡 n) z) :
    g.c7 (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a z)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) z v)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) z w) = g.inner z v w := by
  let c := extChartAt (𝓡 n) a
  have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 n) hz
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hid
  have hv (b : Qb (𝓡 n) z) :
      mfderiv (𝓡 n) (𝓡 n) c.symm (c z) (mfderiv (𝓡 n) (𝓡 n) c z b) = b :=
    congrArg (fun L => L b) hid
  change g.inner (c.symm (c z))
    (mfderiv (𝓡 n) (𝓡 n) c.symm (c z) (mfderiv (𝓡 n) (𝓡 n) c z v))
    (mfderiv (𝓡 n) (𝓡 n) c.symm (c z) (mfderiv (𝓡 n) (𝓡 n) c z w)) = _
  rw [hv, hv, c.left_inv hz]
theorem cYl (g : RiemannianMetric n M) (a : M)
    {x : Qa ℝ (Fin n)} (hx : x ∈ (extChartAt (𝓡 n) a).target) :
    cOJ (g.c7 (extChartAt (𝓡 n) a).symm)
      (aaZ (g.c7 (extChartAt (𝓡 n) a).symm)) x := by
  intro X V W
  exact djO
    (((g.apf a).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hx)).differentiableAt (by simp))
    (g.aDh a hx)
    (Eventually.of_forall fun _ _ _ => g.symm _ _ _) V W X
theorem c7E (g : RiemannianMetric n M) (a : M)
    (x v w : Qa ℝ (Fin n)) :
    aaZ (g.c7 (extChartAt (𝓡 n) a).symm) x v w =
      aaZ (g.c7 (extChartAt (𝓡 n) a).symm) x w v := by
  by_cases hB : Qn ℝ
      (g.c7 (extChartAt (𝓡 n) a).symm) x
  · exact cqW hB
      (Eventually.of_forall fun _ _ _ => g.symm _ _ _) v w
  · simp only [cem, ajp,
      fderiv_zero_of_not_differentiableAt hB, asL]
    simp
theorem kUO
    (g : RiemannianMetric n M) (a : M)
    {q : ℝ → M} {u : ℝ × ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (hq : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) q t)
    (ha : q t ∈ (extChartAt (𝓡 n) a).source)
    (hu : Qn ℝ u (0, t))
    (hbase : (fun s => u (0, s)) =ᶠ[𝓝 t] (extChartAt (𝓡 n) a) ∘ q) :
    a6t (g.c7 (extChartAt (𝓡 n) a).symm) u (0, 1) (0, t) =
      (1 / 2 : ℝ) * (g.cV (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) ^ 2 := by
  have hpoint : u (0, t) = extChartAt (𝓡 n) a (q t) := hbase.self_of_nhds
  have hd := mfderiv_comp t (mdifferentiableAt_extChartAt
    (by simpa only [extChartAt_source] using ha)) hq
  rw [mfderiv_eq_fderiv] at hd
  have hdu := hu.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
  have abx : fderiv ℝ u (0, t) (0, 1) =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
    exact hdu.deriv.symm.trans (hbase.deriv_eq.trans (congrArg (fun L => L 1) hd))
  rw [a6t, abx, hpoint, c7J g a ha]
  congr 1
  symm
  apply Real.sq_sqrt
  by_cases hzero : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1 = 0
  · simp [hzero]
  · exact (g.pos _ _ hzero).le
theorem hL4
    (g : RiemannianMetric n M) (D : aO g) (a : M)
    {q : ℝ → M} {V : (t : ℝ) → Qb (𝓡 n) (q t)}
    {u : ℝ × ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (hq : Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (ha : q t ∈ (extChartAt (𝓡 n) a).source)
    (hV : Qn ℝ (af5 q a V) t)
    (hu : Qj ℝ 2 u (0, t))
    (hbase : (fun s => u (0, s)) =ᶠ[𝓝 t] (extChartAt (𝓡 n) a) ∘ q)
    (aaL : (fun s => fderiv ℝ u (0, s) (1, 0)) =ᶠ[𝓝 t] af5 q a V) :
    dlx (g.c7 (extChartAt (𝓡 n) a).symm)
      (aaZ (g.c7 (extChartAt (𝓡 n) a).symm)) u t =
      a7s g D q V t := by
  let c := extChartAt (𝓡 n) a
  let B := g.c7 c.symm
  let A := aaZ B
  let Y := fun p : ℝ × ℝ => fderiv ℝ u p (1, 0)
  let T := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1
  let L : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) c (q t)
  have hpoint : u (0, t) = c (q t) := hbase.self_of_nhds
  have kU7 : Y (0, t) = L (V t) := aaL.self_of_nhds
  have hcu := crr hq ha
  have w8 : Qi (fun s : ℝ => ((0 : ℝ), s)) (0, 1) t :=
    (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
  have abx : fderiv ℝ u (0, t) (0, 1) = L T := by
    have hdu := (hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t w8
    have hdc := mfderiv_comp t (mdifferentiableAt_extChartAt
      (by simpa only [extChartAt_source] using ha)) (hq.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hdc
    have twP : deriv (c ∘ q) t = L T := congrArg (fun f => f 1) hdc
    rw [← twP, ← hbase.deriv_eq]
    exact hdu.deriv.symm
  have hY1 : Qj ℝ 1 Y (0, t) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hY : DifferentiableAt ℝ Y (0, t) := hY1.differentiableAt (by norm_num)
  have hcov : aco A u Y (0, 1) (0, t) =
      L (afs g q V 1 t) := by
    rw [← hhP A (hu.differentiableAt (by norm_num)) hY w8]
    change aco A (fun s => u (0, s))
      (fun s => fderiv ℝ u (0, s) (1, 0)) 1 t = _
    rw [e98 A _ hbase,
      b4D A _ aaL]
    exact (eJq g a ha hq.continuousAt
      (hcu.differentiableAt (by simp)) hV 1).symm
  have hB := (g.apf a).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds (c.map_source ha))
  have hA : Qn ℝ A (c (q t)) :=
    (aOg hB (g.aDh a
      (c.map_source ha))).differentiableAt (by simp)
  have hR : be2 B (c (q t)) (L (V t)) (L T) (L T) =
      L (D.curvature (q t) (V t) T T) :=
    dM0 g D a ha (V t) T T
  have d7 (v w : Qb (𝓡 n) (q t)) :
      B (c (q t)) (L v) (L w) = g.inner (q t) v w :=
    c7J g a ha v w
  change B (u (0, t)) (aco A u Y (0, 1) (0, t))
    (aco A u Y (0, 1) (0, t)) -
    B (u (0, t)) (aWd A (u (0, t)) (Y (0, t))
      (fderiv ℝ u (0, t) (0, 1)) (fderiv ℝ u (0, t) (0, 1))) (Y (0, t)) = _
  rw [hcov, hpoint, kU7, abx,
    ← dxM hA, hR, d7, d7]
  rfl
end PoincareMT.aRH
end
end
section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology Manifold ContDiff Bundle
namespace Poincare.aCt
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qp M] [Qq M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
private theorem obM
    {R : ℝ} {v : Qa ℝ (Fin n)}
    (hv : v ∈ Metric.ball (0 : Qa ℝ (Fin n)) R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • v ∈ Metric.ball (0 : Qa ℝ (Fin n)) R := by
  rw [Metric.mem_ball, dist_zero_right] at hv ⊢
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt (by simpa using hv)
omit [Qp M] [Qq M] [T3Space M] in
private theorem twc
    (g : PoincareMT.RiemannianMetric n M)
    {R : ℝ} {e : Qa ℝ (Fin n) → M}
    (he : Qd (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    {v : Qa ℝ (Fin n)}
    (hv : v ∈ Metric.ball 0 R)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun u : ℝ => e (u • v)) t 1) = ‖v‖)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    g.edist (e (a • v)) (e v) ≤
    ENNReal.ofReal ‖v‖ * ENNReal.ofReal (1 - a) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let γ : ℝ → M := fun t => e (t • v)
  have aFm : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc a 1) := by
    have hsmooth : Qk (𝓘(ℝ, ℝ)) (𝓡 n) ∞
        (fun t : ℝ => t • v) :=
      contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
    apply (he.comp hsmooth.contMDiffOn ?_).of_le (by simp)
    intro t ht
    exact obM hv ⟨ha.1.trans ht.1, ht.2⟩
  have hlen : g.pathELength γ a 1 =
      ENNReal.ofReal ‖v‖ * ENNReal.ofReal (1 - a) := by
    apply g.cPA
    intro t ht
    exact oM t ⟨ha.1.trans ht.1, ht.2⟩
  have hdist := g.crT aFm
    (show (1 : ℝ) ∈ Icc a 1 by exact ⟨ha.2, le_rfl⟩)
  rw [hlen] at hdist
  simpa only [γ, one_smul] using hdist
omit [Qp M] [Qq M] in
theorem hIk
    (g : PoincareMT.RiemannianMetric n M)
    {p : M}
    {R : ℝ} {e : Qa ℝ (Fin n) → M}
    (he : Qd (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    {v : Qa ℝ (Fin n)}
    (hv : v ∈ aC2 (fun w => g.edist p (e w)) R)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun u : ℝ => e (u • v)) t 1) = ‖v‖)
    (hdist : ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t) :
    ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      a • v ∈ aC2 (fun w => g.edist p (e w)) R := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  intro a ha0 ha1
  have hva : a • v ∈ Metric.ball (0 : Qa ℝ (Fin n)) R := by
    exact obM hv.1 ⟨ha0, ha1⟩
  refine ⟨hva, ?_⟩
  have j4 := hdist a ⟨ha0, ha1⟩
  have acW := twc g he hv.1 oM ⟨ha0, ha1⟩
  have htri := Manifold.riemannianEDist_triangle (I := 𝓡 n)
    (x := p) (y := e (a • v)) (z := e v)
  change g.edist p (e v) ≤
      g.edist p (e (a • v)) + g.edist (e (a • v)) (e v) at htri
  have hsum : ENNReal.ofReal ‖v‖ ≤
      g.edist p (e (a • v)) +
        ENNReal.ofReal ‖v‖ * ENNReal.ofReal (1 - a) := by
    change v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∧
      g.edist p (e v) = ENNReal.ofReal ‖v‖ at hv
    rw [hv.2] at htri
    exact htri.trans (add_le_add le_rfl acW)
  have hsum' : ENNReal.ofReal (a * ‖v‖) +
      ENNReal.ofReal ((1 - a) * ‖v‖) ≤
      g.edist p (e (a • v)) + ENNReal.ofReal ((1 - a) * ‖v‖) := by
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (norm_nonneg v))
      (mul_nonneg (sub_nonneg.mpr ha1) (norm_nonneg v))]
    convert hsum using 1
    · congr 1
      ring
    · apply congrArg (fun z : ℝ≥0∞ =>
        g.edist p (e (a • v)) + z)
      simpa only [mul_comm] using
        (ENNReal.ofReal_mul' (p := 1 - a) (q := ‖v‖)
          (norm_nonneg v))
  have nW : ENNReal.ofReal (a * ‖v‖) ≤ g.edist p (e (a • v)) :=
    ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum'
  have apz : g.edist p (e (a • v)) ≤ ENNReal.ofReal (a * ‖v‖) := by
    calc
      g.edist p (e (a • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal a := j4
      _ = ENNReal.ofReal (a * ‖v‖) := by
        simpa only [mul_comm] using
          (ENNReal.ofReal_mul' (p := a) (q := ‖v‖) (norm_nonneg v)).symm
  change g.edist p (e (a • v)) = ENNReal.ofReal ‖a • v‖
  simpa only [norm_smul, Real.norm_of_nonneg ha0] using (le_antisymm apz nW)
theorem tvK
    (g : PoincareMT.RiemannianMetric n M) (p : M) {R : ℝ}
    (hR : 0 < R) (hcompact : Ql (closure (g.ball p R))) :
    ∃ L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
      ∃ e : Qa ℝ (Fin n) → M,
        (∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
          (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w) ∧
        Qd (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R) ∧
        e 0 = p ∧
        Qr (fun v => (extChartAt (𝓡 n) p) (e v))
          L.toContinuousLinearMap 0 ∧
        (∀ v ∈ Metric.ball 0 R,
          g.og (fun t : ℝ => e (t • v))
            {t : ℝ | t • v ∈ Metric.ball 0 R} ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            g.cV (e (t • v))
              (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun u : ℝ => e (u • v)) t 1) = ‖v‖ ∧
            g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t) ∧
        g.e6 (e '' aVz
          (aC2 (fun v => g.edist p (e v)) R) R) = 0 := by
  obtain ⟨L, e, hL, he, he0, hed, ow⟩ :=
    g.dMs p hR hcompact
  let d : Qa ℝ (Fin n) → ℝ≥0∞ := fun v => g.edist p (e v)
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hd : ContinuousOn d (Metric.ball 0 R) := by
    change ContinuousOn (fun v => EDist.edist p (e v)) (Metric.ball 0 R)
    exact continuous_edist.continuousOn.comp
      (continuous_const.continuousOn.prodMk he.continuousOn)
      (fun _ _ => Set.mem_univ _)
  let S : Set (Qa ℝ (Fin n)) := aC2 d R
  have hS : MeasurableSet S := hL6 hd
  have bER : S ⊆ Metric.ball (0 : Qa ℝ (Fin n)) R := by
    intro v hv
    exact hv.1
  have ab8 : ∀ v ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a • v ∈ S := by
    intro v hv a ha0 ha1
    exact hIk g he hv
      (fun t ht => ((ow v hv.1).2 t ht).1)
      (fun t ht => ((ow v hv.1).2 t ht).2)
      a ha0 ha1
  refine ⟨L, e, hL, he, he0, hed, ow, ?_⟩
  exact tvG g e he hS bER ab8
end Poincare.aCt
end
end
section
noncomputable section
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
open abq ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
def ckV (g : RiemannianMetric n M) (x : M)
    (v : Qb (𝓡 n) x) :
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x :=
  let c := extChartAt (𝓡 n) x
  let L := mfderiv (𝓡 n) (𝓡 n) c x
  L.inverse.comp ((eJC (g.c7 c.symm) (c x) (L v)).comp L)
theorem eKL (g : RiemannianMetric n M)
    (D : aO g) (x : M) (v u : Qb (𝓡 n) x) :
    g.ckV x v u = D.curvature x u v v := by
  have hx := mem_extChartAt_source (I := 𝓡 n) x
  have hcx := (extChartAt (𝓡 n) x).map_source hx
  have hB := (g.apf x).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hcx)
  have hΓ := (aOg hB
    (g.aDh x hcx)).differentiableAt (by simp)
  change (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x) x).inverse
    (eJC (g.c7 (extChartAt (𝓡 n) x).symm)
      (extChartAt (𝓡 n) x x) (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x) x v)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x) x u)) = _
  rw [kPQ hΓ, dM0 g D x hx]
  exact (isInvertible_mfderiv_extChartAt hx).inverse_apply_self _
theorem obG (g : RiemannianMetric n M)
    (D : aO g) (x : M) (v : Qb (𝓡 n) x) :
    g.ckV x v v = 0 := by
  rw [g.eKL D]
  by_contra hne
  have h := g.pos x (D.curvature x v v v) hne
  have hz := D.cec x v (D.curvature x v v v) v
  exact (ne_of_gt h) hz
theorem tvj
    {m : ℕ} {N : Type*} [Qc N]
    [Qe (Qa ℝ (Fin (m + 1))) N] [Qf (𝓡 (m + 1)) ∞ N]
    (g : RiemannianMetric (m + 1) N) (D : aO g) (x : N)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Qa ℝ (Fin (m + 1))))
    (P : Qa ℝ (Fin (m + 1)) ≃L[ℝ] Qb (𝓡 (m + 1)) x)
    (hP : ∀ u v, g.inner x (P u) (P v) = inner ℝ u v) :
    ((LinearMap.toMatrix b.toBasis b.toBasis
      (P.symm.toContinuousLinearMap.comp
        ((g.ckV x (P (b 0))).comp P.toContinuousLinearMap)).toLinearMap
        ).submatrix Fin.succ Fin.succ).trace = D.e4 x (P (b 0)) (P (b 0)) := by
  rw [D.tvk x b P hP]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
    b.coe_toBasis_repr_apply, b.repr_apply_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply]
  change inner ℝ (b i.succ) (P.symm (g.ckV x (P (b 0))
    (P (b j.succ)))) =
    g.inner x (D.curvature x (P (b j.succ)) (P (b 0)) (P (b 0))) (P (b i.succ))
  rw [← hP, P.apply_symm_apply, g.eKL D, g.symm]
theorem obH
    {m : ℕ} {N : Type*} [Qc N]
    [Qe (Qa ℝ (Fin (m + 1))) N] [Qf (𝓡 (m + 1)) ∞ N]
    (g : RiemannianMetric (m + 1) N) (D : aO g) (x : N)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Qa ℝ (Fin (m + 1))))
    (P : Qa ℝ (Fin (m + 1)) →L[ℝ] Qb (𝓡 (m + 1)) x)
    (hi : P.IsInvertible)
    (hP : ∀ u v, g.inner x (P u) (P v) = inner ℝ u v) :
    ((LinearMap.toMatrix b.toBasis b.toBasis
      (P.inverse.comp ((g.ckV x (P (b 0))).comp P) :
        Qa ℝ (Fin (m + 1)) →L[ℝ] Qa ℝ (Fin (m + 1))).toLinearMap
        ).submatrix Fin.succ Fin.succ).trace = D.e4 x (P (b 0)) (P (b 0)) := by
  obtain ⟨Q, hQ⟩ := hi
  have hQa (u) : Q u = P u := congrArg (fun A => A u) hQ
  have hp : ∀ u v, g.inner x (Q u) (Q v) = inner ℝ u v := by
    intro u v
    simpa only [hQa] using hP u v
  have h := g.tvj D x b Q hp
  have hQi : Q.symm.toContinuousLinearMap = P.inverse := by
    rw [← hQ, ContinuousLinearMap.inverse_equiv]
  simpa only [hQi, hQ, hQa] using h
end PoincareMT.RiemannianMetric
end
end
section
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
noncomputable def bCa (x : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  (g.jd x).inverse.comp (innerSL ℝ)
lemma nZp : Qg ℝ ∞ g.bCa := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hI := (g.akx x).contDiffAt_map_inverse.comp x
    (g.afL x)
  exact hI.clm_comp contDiffAt_const
lemma nZq (x v w : Qa ℝ (Fin n)) :
    inner ℝ (g.bCa x v) w = inner ℝ v (g.bCa x w) := by
  have h := g.symm x (g.bCa x v) (g.bCa x w)
  change (g.inner x) ((g.inner x).inverse (innerSL ℝ v))
      ((g.inner x).inverse (innerSL ℝ w)) =
    (g.inner x) ((g.inner x).inverse (innerSL ℝ w))
      ((g.inner x).inverse (innerSL ℝ v)) at h
  rw [(g.akx x).self_apply_inverse,
    (g.akx x).self_apply_inverse] at h
  change inner ℝ v (g.bCa x w) =
    inner ℝ w (g.bCa x v) at h
  rw [real_inner_comm]
  exact h.symm
lemma nZr (x : Qa ℝ (Fin n))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (jG : ∀ v : Qa ℝ (Fin n), a * ‖v‖ ^ 2 ≤ g.inner x v v)
    (j4 : ∀ v : Qa ℝ (Fin n), g.inner x v v ≤ b * ‖v‖ ^ 2)
    (v : Qa ℝ (Fin n)) :
    (1 / b) * ‖v‖ ^ 2 ≤ inner ℝ v (g.bCa x v) ∧
      inner ℝ v (g.bCa x v) ≤ (1 / a) * ‖v‖ ^ 2 := by
  constructor
  · simpa only [one_div_mul_eq_div, bCa, ContinuousLinearMap.comp_apply,
      jd] using
      abq.sZJ ha hb (g.symm x) jG j4 v
  · simpa only [one_div_mul_eq_div, bCa, ContinuousLinearMap.comp_apply,
      jd] using
      abq.sZK ha jG v
lemma sZL (x y : Qa ℝ (Fin n))
    {a : ℝ} (ha : 0 < a)
    (hx : ∀ v : Qa ℝ (Fin n), a * ‖v‖ ^ 2 ≤ g.inner x v v)
    (hy : ∀ v : Qa ℝ (Fin n), a * ‖v‖ ^ 2 ≤ g.inner y v v) :
    ‖g.bCa x - g.bCa y‖ ≤
      ‖g.jd x - g.jd y‖ / a ^ 2 := by
  have h := abq.sZM ha hx hy
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv := ((g.jd x).inverse -
    (g.jd y).inverse).le_opNorm (innerSL ℝ v)
  rw [innerSL_apply_norm] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
lemma nZs {a R H : ℝ} (ha : 0 < a) (hH : 0 ≤ H)
    (hell : ∀ z ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
      a * ‖v‖ ^ 2 ≤ g.inner z v v)
    (hderiv : ∀ z ∈ Metric.ball 0 R, ‖fderiv ℝ g.jd z‖ ≤ H)
    {x y : Qa ℝ (Fin n)} (hx : x ∈ Metric.ball 0 R)
    (hy : y ∈ Metric.ball 0 R) :
    ‖g.bCa x - g.bCa y‖ ≤
      ((H * Real.sqrt (2 * R)) / a ^ 2) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  calc
    _ ≤ ‖g.jd x - g.jd y‖ / a ^ 2 :=
      g.sZL x y ha (hell x hx) (hell y hy)
    _ ≤ ((H * Real.sqrt (2 * R)) * Real.sqrt ‖x - y‖) / a ^ 2 :=
      div_le_div_of_nonneg_right (g.sZI hH hderiv hx hy)
        (sq_nonneg _)
    _ = _ := by simp only [Real.sqrt_eq_rpow]; ring
lemma nZt (x : Qa ℝ (Fin n)) (i j : Fin n) :
    inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
      (g.bCa x (EuclideanSpace.basisFun (Fin n) ℝ j)) =
        g.aJA x i j := by
  have r8 : innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ j) =
      EuclideanSpace.proj j := by
    ext v
    simp only [innerSL_apply_apply, EuclideanSpace.basisFun_inner, PiLp.proj_apply]
  rw [bCa, ContinuousLinearMap.comp_apply, r8,
    EuclideanSpace.basisFun_inner, g.hhW x i j]
  rfl
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option maxHeartbeats 2000000
open Set Filter
open scoped ContDiff Topology Manifold Bundle
namespace PoincareMT.ah8
open abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem eJo
    (g : RiemannianMetric n M) (D : aO g)
    {S I : Set ℝ} (hS : IsOpen S) (hI : IsOpen I) (h0 : (0 : ℝ) ∈ S)
    {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ u (S ×ˢ I))
    (ow : ∀ s ∈ S, RiemannianMetric.og g (fun t => u (s, t)) I)
    {t : ℝ} (ht : t ∈ I) :
    let γ : ℝ → M := fun τ => u (0, τ)
    let J : (τ : ℝ) → TangentSpace (𝓡 n) (γ τ) :=
      fun τ => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => u (s, τ)) 0 1
    afs g γ (afs g γ J 1) 1 t +
      D.curvature (γ t) (J t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 0 := by
  let γ : ℝ → M := fun τ => u (0, τ)
  let J : (τ : ℝ) → TangentSpace (𝓡 n) (γ τ) :=
    fun τ => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => u (s, τ)) 0 1
  let a := γ t
  let c := extChartAt (𝓡 n) a
  let B := g.c7 c.symm
  let q := c ∘ u
  have hut := hu.contMDiffAt ((hS.prod hI).mem_nhds (show (0, t) ∈ S ×ˢ I from ⟨h0, ht⟩))
  have iJ : (S ×ˢ I) ∩ u ⁻¹' c.source ∈ 𝓝 (0, t) :=
    inter_mem ((hS.prod hI).mem_nhds ⟨h0, ht⟩)
      (hut.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a)))
  obtain ⟨S', I', hS', h0', hI', ht', hsub⟩ := mem_nhds_prod_iff'.mp iJ
  have hmem {s r : ℝ} (hs : s ∈ S') (hr : r ∈ I') :
      u (s, r) ∈ c.source := (hsub ⟨hs, hr⟩).2
  have hu' {s r : ℝ} (hs : s ∈ S') (hr : r ∈ I') :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ u (s, r) :=
    hu.contMDiffAt ((hS.prod hI).mem_nhds (hsub ⟨hs, hr⟩).1)
  have hq {s r : ℝ} (hs : s ∈ S') (hr : r ∈ I') : ContDiffAt ℝ ∞ q (s, r) := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (contMDiffAt_extChartAt' (by simpa only [c, extChartAt_source] using hmem hs hr)).comp
      (s, r) (hu' hs hr)
  let T : ℝ × ℝ → EuclideanSpace ℝ (Fin n) := fun p => fderiv ℝ q p (0, 1)
  have hT {s r : ℝ} (hs : s ∈ S') (hr : r ∈ I') : ContDiffAt ℝ ∞ T (s, r) :=
    ((hq hs hr).fderiv_right (by simp)).clm_apply contDiffAt_const
  have fFj {s r : ℝ} (hs : s ∈ S') (hr : r ∈ I') :
      T (s, r) = deriv (fun τ => q (s, τ)) r := by
    have hd := ((hq hs hr).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r s).prodMk (hasDerivAt_id r))
    exact hd.deriv.symm
  let G : crq B S' I' := {
    phase := fun p => (q p, T p)
    smooth := fun p hp => ((hq hp.1 hp.2).prodMk (hT hp.1 hp.2)).contDiffWithinAt
    aKG := h0'
    geodesic := by
      intro s hs r hr
      have hg : g.og (fun τ => u (s, τ)) I' := by
        intro τ hτ
        have hm := (hsub (show (s, τ) ∈ S' ×ˢ I' from ⟨hs, hτ⟩)).1
        exact ow s hm.1 τ hm.2
      have hd := hg.c73 hI' a (fun τ hτ => hmem hs hτ) r hr
      have heq : (fun τ => T (s, τ)) =ᶠ[𝓝 r] deriv (fun τ => q (s, τ)) := by
        filter_upwards [hI'.mem_nhds hr] with τ hτ
        exact fFj hs hτ
      have hw := hd.2.congr_of_eventuallyEq heq
      have hp := hd.1
      change HasDerivAt (fun τ => q (s, τ)) (deriv (fun τ => q (s, τ)) r) r at hp
      change HasDerivAt (fun τ => T (s, τ))
        (-ajp B (q (s, r)) (deriv (fun τ => q (s, τ)) r)
          (deriv (fun τ => q (s, τ)) r)) r at hw
      rw [← fFj hs hr] at hp hw
      exact hp.prodMk hw }
  have hG := sZz (isOpen_extChartAt_target a)
    (g.apf a) (fun x hx => g.aDh a hx)
    (fun x _ v w => g.symm _ _ _) hS' hI' h0' G
    (fun s hs r hr => c.map_source (hmem hs hr)) t ht'
  let Q : ℝ → EuclideanSpace ℝ (Fin n) := fun r => q (0, r)
  let V : ℝ → EuclideanSpace ℝ (Fin n) := _root_.PoincareMT.abq.aTj G
  let V' : ℝ → EuclideanSpace ℝ (Fin n) := aco (aaZ B) Q V 1
  have hQ {r : ℝ} (hr : r ∈ I') : ContDiffAt ℝ ∞ Q r :=
    (hq h0' hr).comp r (contDiffAt_const.prodMk contDiffAt_id)
  have hV {r : ℝ} (hr : r ∈ I') : ContDiffAt ℝ ∞ V r :=
    (G.sZA hS' hI').contDiffAt (hI'.mem_nhds hr)
  have hγ {r : ℝ} (hr : r ∈ I') : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ r :=
    (hu' h0' hr).comp r
      (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk contDiffAt_id))
  have hJ {r : ℝ} (hr : r ∈ I') :
      mfderiv (𝓡 n) (𝓡 n) c (γ r) (J r) = V r := by
    have hsmooth : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun s => u (s, r)) 0 :=
      (hu' h0' hr).comp 0
        (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.prodMk contDiffAt_const))
    have hd := mfderiv_comp 0 (mdifferentiableAt_extChartAt
      (by simpa only [c, extChartAt_source] using hmem h0' hr))
      (hsmooth.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    exact (congrArg (fun L => L 1) hd).symm
  have jjT {r : ℝ} (hr : r ∈ I') :
      (fun τ => mfderiv (𝓡 n) (𝓡 n) c (γ τ) (J τ)) =ᶠ[𝓝 r] V := by
    filter_upwards [hI'.mem_nhds hr] with τ hτ
    exact hJ hτ
  have hV' {r : ℝ} (hr : r ∈ I') : ContDiffAt ℝ ∞ V' r :=
    dxL (u := Q) (V := V)
      (aOg
        ((g.apf a).contDiffAt
          ((isOpen_extChartAt_target a).mem_nhds (c.map_source (hmem h0' hr))))
        (g.aDh a (c.map_source (hmem h0' hr)))) (hQ hr) (hV hr) 1
  have hDJ {r : ℝ} (hr : r ∈ I') :
      mfderiv (𝓡 n) (𝓡 n) c (γ r) (afs g γ J 1 r) = V' r := by
    rw [eJq (u := γ) (V := J) g a (hmem h0' hr) (hγ hr).continuousAt
      ((hQ hr).differentiableAt (by simp))
      (((hV hr).differentiableAt (by simp)).congr_of_eventuallyEq (by
        simpa [c] using jjT hr))]
    exact b4D _ _ (jjT hr) 1
  have nZg : (fun r => mfderiv (𝓡 n) (𝓡 n) c (γ r)
      (afs g γ J 1 r)) =ᶠ[𝓝 t] V' := by
    filter_upwards [hI'.mem_nhds ht'] with r hr
    exact hDJ hr
  have sZB : mfderiv (𝓡 n) (𝓡 n) c (γ t)
      (afs g γ (afs g γ J 1) 1 t) =
      aco (aaZ B) Q V' 1 t := by
    rw [eJq (u := γ) (V := afs g γ J 1)
      g a (hmem h0' ht') (hγ ht').continuousAt
      ((hQ ht').differentiableAt (by simp))
      (((hV' ht').differentiableAt (by simp)).congr_of_eventuallyEq (by
        simpa [c] using nZg))]
    exact b4D _ _ nZg 1
  have aev : mfderiv (𝓡 n) (𝓡 n) c (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = T (0, t) := by
    have hd := mfderiv_comp t (mdifferentiableAt_extChartAt
      (by simpa only [c, extChartAt_source] using hmem h0' ht'))
      ((hγ ht').mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    have hd1 := congrArg (fun L => L 1) hd
    rw [fFj h0' ht']
    exact hd1.symm
  apply (isInvertible_mfderiv_extChartAt (hmem h0' ht')).injective
  rw [map_add, map_zero, sZB]
  rw [← dM0 g D a (hmem h0' ht'), hJ ht', aev]
  exact hG
end PoincareMT.ah8
end
end
section
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.abq
open PoincareMT.aOe PoincareMT.ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem glU
    (g : RiemannianMetric n M)
    {q : ℝ → M} {V W : (s : ℝ) → Qb (𝓡 n) (q s)} {t : ℝ}
    (hq : Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (hV : Qj ℝ ∞ (af5 q (q t) V) t)
    (hW : Qj ℝ ∞ (af5 q (q t) W) t) :
    Qi (fun s => g.inner (q s) (V s) (W s))
      (g.inner (q t) (afs g q V 1 t) (W t) +
        g.inner (q t) (V t) (afs g q W 1 t)) t := by
  let a : M := q t
  let c := extChartAt (𝓡 n) a
  let B := g.c7 c.symm
  let Q : ℝ → Qa ℝ (Fin n) := c ∘ q
  let A : ℝ → Qa ℝ (Fin n) := af5 q a V
  let C : ℝ → Qa ℝ (Fin n) := af5 q a W
  have ha : q t ∈ c.source := by
    simp [a, c, mem_chart_source]
  have hQ : Qj ℝ ∞ Q t := by
    dsimp [Q, c]
    exact crr hq ha
  have hA : Qj ℝ ∞ A t := by
    simpa only [A, a] using hV
  have hC : Qj ℝ ∞ C t := by
    simpa only [C, a] using hW
  have hB : Qj ℝ ∞ B (Q t) := by
    dsimp [B, Q, c]
    exact (g.apf a).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds
        ((extChartAt (𝓡 n) a).map_source ha))
  have aVs : (B (Q t)).IsInvertible := by
    dsimp [B, Q, c]
    exact g.aDh a
      ((extChartAt (𝓡 n) a).map_source ha)
  have hsymm : ∀ᶠ z in 𝓝 (Q t), ∀ u v, B z u v = B z v u := by
    exact Eventually.of_forall (fun _ u v => g.symm _ _ _)
  have cyx : Qi Q (deriv Q t) t :=
    (hQ.differentiableAt (by simp)).hasDerivAt
  have d7 : Qi (fun s => B (Q s))
      (fderiv ℝ B (Q t) (deriv Q t)) t := by
    exact (hB.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t cyx
  have hAd : Qi A
      (af5 q a (afs g q V 1) t +
        crs B Q t (A t)) t := by
    dsimp [A, B, Q, c]
    apply jjL g hq ha
    simpa only [A] using hA.differentiableAt (by simp)
  have hCd : Qi C
      (af5 q a (afs g q W 1) t +
        crs B Q t (C t)) t := by
    dsimp [C, B, Q, c]
    apply jjL g hq ha
    simpa only [C] using hC.differentiableAt (by simp)
  have hpair := (d7.clm_apply hAd).clm_apply hCd
  have hcoef (u v : Qa ℝ (Fin n)) :
      fderiv ℝ B (Q t) (deriv Q t) u v =
        B (Q t) (ajp B (Q t) (deriv Q t) u) v +
          B (Q t) u (ajp B (Q t) (deriv Q t) v) := by
    exact djO (hB.differentiableAt (by simp)) aVs hsymm
      u v (deriv Q t)
  have jjM :
      ((((fderiv ℝ B (Q t)) (deriv Q t)) (A t) +
          (B (Q t)) (af5 q a (afs g q V 1) t +
            (crs B Q t) (A t))) (C t) +
        ((B (Q t)) (A t))
          (af5 q a (afs g q W 1) t +
            (crs B Q t) (C t))) =
      (B (Q t)) (af5 q a (afs g q V 1) t) (C t) +
        (B (Q t)) (A t)
          (af5 q a (afs g q W 1) t) := by
    simp only [crs, cem, neg_apply,
      add_apply, map_add, map_neg]
    rw [hcoef]
    ring
  have sYW := hpair.congr_deriv jjM
  have sYX :
      (B (Q t)) (af5 q a (afs g q V 1) t) (C t) =
        g.inner (q t) (afs g q V 1 t) (W t) := by
    change g.c7 c.symm (c (q t))
      (af5 q a (afs g q V 1) t)
      (af5 q a W t) = _
    exact fa5 g (afs g q V 1) W ha
  have sYY :
      (B (Q t)) (A t) (af5 q a (afs g q W 1) t) =
        g.inner (q t) (V t) (afs g q W 1 t) := by
    change g.c7 c.symm (c (q t))
      (af5 q a V t)
      (af5 q a (afs g q W 1) t) = _
    exact fa5 g V (afs g q W 1) ha
  have sY0 := sYW.congr_of_eventuallyEq (show
      (fun s => g.inner (q s) (V s) (W s)) =ᶠ[𝓝 t]
        (fun s => B (Q s) (A s) (C s)) from ?_)
  · apply sY0.congr_deriv
    rw [sYX, sYY]
  · have iJ := hq.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds ha)
    filter_upwards [iJ] with s hs
    exact (fa5 g V W hs).symm
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Bundle VectorField
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem fC0 (g : RiemannianMetric n M) (x : M) :
    ∃ (gE : RiemannianMetric n (Qa ℝ (Fin n))) (_D : aO gE),
      ∀ᶠ y in 𝓝 (extChartAt (𝓡 n) x x), ∀ u v : Qa ℝ (Fin n),
        gE.inner y u v = g.inner ((extChartAt (𝓡 n) x).symm y)
          (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y u)
          (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm y v) := by
  let c := extChartAt (𝓡 n) x
  have hc (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      Qh (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have hi (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  obtain ⟨gE, DE, V, hVo, hpV, _, heq⟩ :=
    RiemannianMetric.aIZ (isOpen_extChartAt_target x)
      (mem_extChartAt_target x) (g.c7 c.symm)
      (fun y hy => (g.aii (hc y hy)).contDiffWithinAt)
      (fun y _ u v => g.symm (c.symm y) _ _)
      (fun y hy v hv => by
        apply g.pos (c.symm y)
        intro hzero
        apply hv
        apply (hi y hy).injective
        rw [map_zero]
        convert! hzero using 1)
  refine ⟨gE, DE, ?_⟩
  filter_upwards [hVo.mem_nhds hpV] with y hy u v
  exact congrArg (fun B => B u v) (heq y hy)
theorem jjP (D : aO g)
    {X Y Z : (y : M) → Qb (𝓡 n) y} {x : M}
    (hX : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X) x)
    (hY : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) x)
    (hZ : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Z) x) :
    D.abO X Y Z x = D.curvature x (X x) (Y x) (Z x) := by
  let c := extChartAt (𝓡 n) x
  let p := c x
  have hp : c.symm p = x := c.left_inv (mem_extChartAt_source x)
  have hc : Qh (𝓡 n) (𝓡 n) ∞ c.symm p :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x (mem_extChartAt_target x)).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target x))
  have hi : ∀ᶠ y in 𝓝 p, (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    filter_upwards [extChartAt_target_mem_nhds' (mem_extChartAt_target x)] with y hy
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hy
  obtain ⟨gE, DE, hE⟩ := fC0 g x
  have hX' : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X) (c.symm p) := hp.symm ▸ hX
  have hY' : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) (c.symm p) := hp.symm ▸ hY
  have hZ' : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Z) (c.symm p) := hp.symm ▸ hZ
  have hf := DE.nQa D hc hi hE hX' hY' hZ'
  rw [DE.sCd
    (hX'.mpullback_vectorField_preimage hc hi.self_of_nhds (by simp))
    (hY'.mpullback_vectorField_preimage hc hi.self_of_nhds (by simp))
    (hZ'.mpullback_vectorField_preimage hc hi.self_of_nhds (by simp)),
    DE.jf4 D hc hi hE] at hf
  simp only [mpullback_apply, hi.self_of_nhds.self_apply_inverse] at hf
  have h := congrArg (mfderiv (𝓡 n) (𝓡 n) c.symm p) hf
  simp only [hi.self_of_nhds.self_apply_inverse] at h
  exact hp ▸ h.symm
theorem enb (D : aO g) :
    vX D.wX := by
  constructor
  · intro x
    let A : MultilinearMap ℝ (fun _ : Fin 4 => Qb (𝓡 n) x) ℝ :=
      { toFun := D.wX x
        map_update_add' := by
          classical
          intro _ v i a b
          fin_cases i
          · simpa [wX, Function.update, Fin.ext_iff] using
              D.ceb x a b (v 1) (v 2) (v 3)
          · simpa [wX, Function.update, Fin.ext_iff] using
              D.cki x (v 0) a b (v 2) (v 3)
          · simpa [wX, Function.update, Fin.ext_iff] using
              D.cx2 x (v 0) (v 1) a (v 3) b
          · simpa [wX, Function.update, Fin.ext_iff] using
              D.b8Z x (v 0) (v 1) (v 2) a b
        map_update_smul' := by
          classical
          intro _ v i c a
          fin_cases i
          · simpa [wX, Function.update, Fin.ext_iff] using
              D.bnX x c a (v 1) (v 2) (v 3)
          · simpa [wX, Function.update, Fin.ext_iff] using
              D.bxr x c (v 0) a (v 2) (v 3)
          · simpa [wX, Function.update, Fin.ext_iff] using
              D.bN8 x c (v 0) (v 1) a (v 3)
          · simpa [wX, Function.update, Fin.ext_iff] using
              D.bst x c (v 0) (v 1) (v 2) a }
    exact ⟨A, fun _ => rfl⟩
  · intro U hU X hX x hx
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hXi (i : Fin 4) := (hX i).contMDiffAt (hU.mem_nhds hx)
    have hc := (D.nP9 (hXi 0) (hXi 1) (hXi 3)).inner_bundle (hXi 2)
    apply ContMDiffAt.contMDiffWithinAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    have hYi (i : Fin 4) := (hX i).contMDiffAt (hU.mem_nhds hy)
    change g.inner y (D.curvature y (X 0 y) (X 1 y) (X 3 y)) (X 2 y) = _
    rw [D.jjP (hYi 0) (hYi 1) (hYi 3)]
    rfl
end PoincareMT.aO
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.abq
open ah8 Poincare.Riemannian.aVo
variable {E : Type*} [Qm E] [Qu ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem nY0 (x : E) (t : ℝ) (v : E) (s : ℝ) :
    fderiv ℝ (fun z : E × ℝ => z.2 • z.1) (x, t) (v, s) = t • v + s • x := by
  rw [fderiv_fun_smul differentiableAt_snd differentiableAt_fst]
  rw [hasFDerivAt_fst.fderiv, hasFDerivAt_snd.fderiv]
  rfl
theorem sYS
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qg ℝ ∞ Γ)
    (v x : E) (t : ℝ) :
    aco Γ (fun z : E × ℝ => z.2 • z.1)
      (fun z => field Γ v (z.2 • z.1)) (0, 1) (x, t) = 0 := by
  have hq : DifferentiableAt ℝ (fun z : E × ℝ => z.2 • z.1) (x, t) := by fun_prop
  have hY := (dNl hΓ v).differentiable (by simp)
  rw [aco, fderiv_fun_comp (x, t) hY.differentiableAt hq]
  simp only [ContinuousLinearMap.comp_apply, nY0, smul_zero,
    one_smul, zero_add]
  exact fFc hΓ v x t
theorem sYT
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qg ℝ ∞ Γ)
    (v x w : E) (t : ℝ) :
    aco Γ (fun z : E × ℝ => z.2 • z.1)
      (fun z => field Γ v (z.2 • z.1)) (w, 0) (x, t) =
      t • awb Γ (field Γ v) (t • x) w := by
  have hq : DifferentiableAt ℝ (fun z : E × ℝ => z.2 • z.1) (x, t) := by fun_prop
  have hY := (dNl hΓ v).differentiable (by simp)
  rw [aco, fderiv_fun_comp (x, t) hY.differentiableAt hq]
  simp only [ContinuousLinearMap.comp_apply, nY0, zero_smul,
    add_zero, map_smul, smul_apply, awb, smul_add]
theorem jjJ
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hΓ : Qg ℝ ∞ Γ) :
    ∃ T : E → E →L[ℝ] E, Qg ℝ ∞ T ∧
      T 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ x v, T x v = field Γ v x) ∧
      (∀ x, (T x).IsInvertible) ∧
      ∀ x, fderiv ℝ T x x = -(Γ x x).comp (T x) := by
  let Γ' : E → E →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    fun x => (ContinuousLinearMap.compL ℝ E E E).comp (Γ x)
  have hΓ' : Qg ℝ ∞ Γ' := contDiff_const.clm_comp hΓ
  let T := field Γ' (ContinuousLinearMap.id ℝ E)
  have hT : Qg ℝ ∞ T := dNl hΓ' _
  have hT0 : T 0 = ContinuousLinearMap.id ℝ E := goh hΓ' _
  have hA (x : E) : Qt (fun t : ℝ => -(Γ (t • x) x)) :=
    ((hΓ.continuous.comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const).neg
  have hTd (x : E) (t : ℝ) :
      Qi (fun s : ℝ => T (s • x)) (-(Γ (t • x) x).comp (T (t • x))) t := by
    have hd := (hT.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const x)
    have hp := fFc hΓ' (ContinuousLinearMap.id ℝ E) x t
    have hv : fderiv ℝ T (t • x) x = -(Γ (t • x) x).comp (T (t • x)) := by
      exact eq_neg_of_add_eq_zero_left hp
    simpa only [Function.comp_def, id_eq, one_smul, hv] using hd
  have hTv (x v : E) : T x v = field Γ v x := by
    have hY := dNl hΓ v
    have hYd (t : ℝ) : Qi (fun s : ℝ => field Γ v (s • x))
        (-(Γ (t • x) x (field Γ v (t • x)))) t := by
      have hd := (hY.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const x)
      have hp := fFc hΓ v x t
      simpa only [Function.comp_def, id_eq, one_smul,
        eq_neg_of_add_eq_zero_left hp] using hd
    have heq := Poincare.ODE.aOT.fa9
      (A := fun t : ℝ => -(Γ (t • x) x)) (a := -2) (b := 2) (h₀ := 0)
      (by norm_num) (hA x).continuousOn
      (fun t _ => by simpa using (hTd x t).clm_apply (hasDerivAt_const t v))
      (fun t _ => hYd t) (by simp [hT0, goh hΓ])
      (show (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)
    simpa only [one_smul] using heq
  have hTi (x : E) : (T x).IsInvertible := by
    have hinj : Function.Injective (T x) := by
      intro v w hvw
      have heq := Poincare.ODE.aOT.fa9
        (A := fun t : ℝ => -(Γ (t • x) x)) (a := -2) (b := 2) (h₀ := 1)
        (by norm_num) (hA x).continuousOn
        (fun t _ => by simpa using (hTd x t).clm_apply (hasDerivAt_const t v))
        (fun t _ => by simpa using (hTd x t).clm_apply (hasDerivAt_const t w))
        (by simpa only [one_smul] using hvw)
        (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)
      simpa only [zero_smul, hT0, ContinuousLinearMap.id_apply] using heq
    let e := LinearEquiv.ofBijective (T x).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective (f := (T x).toLinearMap)).mp hinj⟩
    exact ⟨e.toContinuousLinearEquiv, rfl⟩
  refine ⟨T, hT, hT0, hTv, hTi, ?_⟩
  intro x
  have hp := fFc hΓ' (ContinuousLinearMap.id ℝ E) x 1
  have hh := eq_neg_of_add_eq_zero_left hp
  ext v
  simpa only [T, Γ', ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    one_smul, hTv, neg_apply, map_neg] using congrArg (fun L => L v) hh
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Bundle VectorField
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin n)) M]
  [Qe (Qa ℝ (Fin n)) N]
  [Qf (𝓡 n) ∞ M] [Qf (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem nY8
    (D : aO g) (D' : aO h) {f : M → N} {x : M}
    (hf : Qh (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {k : ℕ} {S : r6 n M k} {T : r6 n N k}
    (hS : vX S) (hT : vX T)
    (hST : ∀ᶠ y in 𝓝 x, ∀ v,
      S y v = T (f y) (fun i => mfderiv (𝓡 n) (𝓡 n) f y (v i)))
    (v : Fin (k + 1) → Qb (𝓡 n) x) :
    D.j7 S x v =
      D'.j7 T (f x)
        (fun i => mfderiv (𝓡 n) (𝓡 n) f x (v i)) := by
  classical
  let A := mfderiv (𝓡 n) (𝓡 n) f x
  let Y := fun i : Fin k => FiberBundle.extend (Qa ℝ (Fin n)) (A (v i.succ))
  let P := fun i => mpullback (𝓡 n) (𝓡 n) f (Y i)
  have hY (i : Fin k) : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (T% (Y i)) (f x) := FiberBundle.contMDiffAt_extend _ _ _
  have hP (i : Fin k) : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (T% (P i)) x :=
    (hY i).mpullback_vectorField_preimage hf hinv.self_of_nhds (by simp)
  have hPx (i : Fin k) : P i x = v i.succ := by
    simp only [P, Y, A, mpullback_apply, FiberBundle.extend_apply_self,
      hinv.self_of_nhds.inverse_apply_self]
  have hYx (i : Fin k) : Y i (f x) = A (v i.succ) :=
    FiberBundle.extend_apply_self _ _
  have heval : (fun y => S y (fun i => P i y)) =ᶠ[𝓝 x]
      (fun y => T (f y) (fun i => Y i (f y))) := by
    filter_upwards [hST, hinv] with y hy hi
    rw [hy]
    simp only [P, mpullback_apply, hi.self_apply_inverse]
  have hleft := D.ceT hS P x
    (fun i => (hP i).mdifferentiableAt (by simp)) (v 0)
  have hright := D'.ceT hT Y (f x)
    (fun i => (hY i).mdifferentiableAt (by simp)) (A (v 0))
  have hchain := mvfderiv_comp x
    ((hT.ceh hY).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  have hd : mvfderiv (𝓡 n) (fun y => S y (fun i => P i y)) x (v 0) =
      mvfderiv (𝓡 n) (fun y => T y (fun i => Y i y)) (f x) (A (v 0)) := by
    rw [Poincare.aMc heval]
    exact congrArg (fun L => L (v 0)) hchain
  have aFt (i : Fin k) :
      S x (Function.update (fun j => P j x) i (D.connection (P i) x (v 0))) =
      T (f x) (Function.update (fun j => Y j (f x)) i
        (D'.connection (Y i) (f x) (A (v 0)))) := by
    rw [hST.self_of_nhds, D.bZP D' hf hinv d7
      ((hY i).mdifferentiableAt (by simp))]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, hinv.self_of_nhds.self_apply_inverse]
      rfl
    · simp only [Function.update_of_ne hj, P, mpullback_apply,
        hinv.self_of_nhds.self_apply_inverse]
  rw [hd] at hleft
  simp_rw [aFt] at hleft
  have hsource : Fin.cons (v 0) (fun i => P i x) = v := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact hPx j
  have htarget : Fin.cons (A (v 0)) (fun i => Y i (f x)) = fun i => A (v i) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact hYx j
  rw [hsource] at hleft
  rw [htarget] at hright
  exact hleft.trans hright.symm
theorem fFg
    (D : aO g) (D' : aO h) {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : Qd (𝓡 n) (𝓡 n) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {k : ℕ} {S : r6 n M k} {T : r6 n N k}
    (hS : vX S) (hT : vX T)
    (hST : ∀ y ∈ U, ∀ v,
      S y v = T (f y) (fun i => mfderiv (𝓡 n) (𝓡 n) f y (v i)))
    (m : ℕ) {x : M} (hx : x ∈ U) (v : Fin (k + m) → Qb (𝓡 n) x) :
    D.aaC S m x v =
      D'.aaC T m (f x)
        (fun i => mfderiv (𝓡 n) (𝓡 n) f x (v i)) := by
  induction m generalizing x with
  | zero => exact hST x hx v
  | succ m ih =>
      apply D.nY8 D'
        (hf.contMDiffAt (hU.mem_nhds hx))
        (Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => hinv y hy))
        (Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => d7 y hy))
        (D.bdw hS m)
        (D'.bdw hT m)
      exact Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => ih hy)
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin n)) M]
  [Qe (Qa ℝ (Fin n)) N]
  [Qf (𝓡 n) ∞ M] [Qf (𝓡 n) ∞ N]
theorem fFh
    (g : RiemannianMetric n M) (h : RiemannianMetric n N) {k : ℕ}
    (S : r6 n M k) (T : r6 n N k)
    (x : M) (y : N) (e : Qb (𝓡 n) x ≃ₗ[ℝ] Qb (𝓡 n) y)
    (d7 : ∀ u v, h.inner y (e u) (e v) = g.inner x u v)
    (hST : ∀ v, S x v = T y (fun i => e (v i)))
    (A : MultilinearMap ℝ (fun _ : Fin k => Qb (𝓡 n) y) ℝ)
    (hA : ∀ v, T y v = A v) : g.acp S x = h.acp T y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let e' := e.isometryOfInner d7
  have hc := nY9 A e'
    (g.orthonormalBasis x) (h.orthonormalBasis y)
  unfold acp
  apply congrArg Real.sqrt
  simp_rw [hST, hA]
  exact hc
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
structure ceD (g : RiemannianMetric n M)
    (p : M) (r C H : ℝ) where
  e : Qa ℝ (Fin n) → M
  h : RiemannianMetric n (Qa ℝ (Fin n))
  D' : aO h
  he : Qd (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 (2 * r))
  he0 : e 0 = p
  hlocal : ∀ x ∈ Metric.ball 0 (2 * r),
    (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible
  bEK : ∀ x ∈ Metric.ball 0 (2 * r),
    h.jd x = g.c7 e x
  aBS : ∀ x ∈ Metric.ball 0 (2 * r), ∀ v,
    C⁻¹ * ‖v‖ ^ 2 ≤ h.jd x v v ∧
      h.jd x v v ≤ C * ‖v‖ ^ 2
  hderiv : ∀ x ∈ Metric.ball 0 (2 * r),
    ‖fderiv ℝ h.jd x‖ ≤ H
  aru : ∀ x y, x ∈ Metric.ball 0 (2 * r) → y ∈ Metric.ball 0 (2 * r) →
    ‖fderiv ℝ h.jd x - fderiv ℝ h.jd y‖ ≤
      H * ‖x - y‖ ^ (1 / 2 : ℝ)
  c7H : ∀ x ∈ Metric.ball 0 (2 * r), ∀ i : Fin n,
    D'.laplacian (fun y : Qa ℝ (Fin n) => y i) x = 0
  hdist : ∀ x ∈ Metric.ball 0 (2 * r),
    g.edist p (e x) ≤ ENNReal.ofReal (Real.sqrt C * ‖x‖)
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 1)) M] [Qf (𝓡 1) ∞ M]
lemma nZZ (g : RiemannianMetric 1 M)
    {e : Qa ℝ (Fin 1) → M} {x : Qa ℝ (Fin 1)}
    (d7 : ∀ v w : Qa ℝ (Fin 1),
      g.c7 e x v w = inner ℝ v w) :
    (mfderiv (𝓡 1) (𝓡 1) e x).IsInvertible := by
  let A : Qa ℝ (Fin 1) →L[ℝ] Qa ℝ (Fin 1) :=
    mfderiv (𝓡 1) (𝓡 1) e x
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    have h := d7 v v
    change g.inner (e x) (A v) (A v) = inner ℝ v v at h
    rw [hv, map_zero] at h
    exact inner_self_eq_zero.mp h.symm
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩
lemma s0M (g : RiemannianMetric 1 M)
    {e : Qa ℝ (Fin 1) → M} {U : Set (Qa ℝ (Fin 1))}
    (hU : IsOpen U) (hzero : (0 : Qa ℝ (Fin 1)) ∈ U)
    (he : Qd (𝓡 1) (𝓡 1) ∞ e U)
    (hrad : ∀ x ∈ U,
      g.cV (e x) (mfderiv (𝓡 1) (𝓡 1) e x x) = ‖x‖)
    {x : Qa ℝ (Fin 1)} (hx : x ∈ U)
    (v w : Qa ℝ (Fin 1)) :
    g.c7 e x v w = inner ℝ v w := by
  have hdiag (z : Qa ℝ (Fin 1)) (hz : z ∈ U) :
      g.c7 e z z z = inner ℝ z z := by
    have hnonneg : 0 ≤ g.inner (e z) (mfderiv (𝓡 1) (𝓡 1) e z z)
        (mfderiv (𝓡 1) (𝓡 1) e z z) := by
      by_cases hv : mfderiv (𝓡 1) (𝓡 1) e z z = 0
      · simp only [hv, map_zero]
        exact le_rfl
      · exact (g.pos _ _ hv).le
    have aek := congrArg (fun a : ℝ => a ^ 2) (hrad z hz)
    simpa only [cV, c7, ContinuousLinearMap.bilinearComp_apply,
      Real.sq_sqrt hnonneg, real_inner_self_eq_norm_sq]
      using! aek
  have hnonzero (z : Qa ℝ (Fin 1)) (hz : z ∈ U) (hne : z ≠ 0) :
      g.c7 e z v w = inner ℝ v w := by
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one
      (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1) hne v
    obtain ⟨b, rfl⟩ := exists_smul_eq_of_finrank_eq_one
      (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1) hne w
    simp only [map_smul, smul_apply, smul_eq_mul, inner_smul_left, inner_smul_right,
      conj_trivial, hdiag z hz]
  by_cases hne : x ≠ 0
  · exact hnonzero x hx hne
  · have amE : x = 0 := not_ne_iff.mp hne
    subst x
    have hcoeff := (g.aii
      (he.contMDiffAt (hU.mem_nhds hzero))).continuousAt
    have hc : ContinuousAt (fun z ↦ g.c7 e z v w) 0 :=
      (hcoeff.clm_apply continuousAt_const).clm_apply continuousAt_const
    have aeZm : (𝓝[≠] (0 : Qa ℝ (Fin 1))).NeBot :=
      Module.punctured_nhds_neBot ℝ (Qa ℝ (Fin 1)) 0
    exact tendsto_nhds_unique_of_eventuallyEq
      (l := 𝓝[≠] (0 : Qa ℝ (Fin 1)))
      (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds (x := inner ℝ v w)) (by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzero)] with z hzne hz
        exact hnonzero z hz hzne)
theorem s0N [T2Space M]
    (g : RiemannianMetric 1 M) (p : M) {R : ℝ} (hR : 0 < R)
    (hcompact : Ql (closure (g.ball p R))) :
    ∃ e : Qa ℝ (Fin 1) → M,
      Qd (𝓡 1) (𝓡 1) ∞ e (Metric.ball 0 R) ∧ e 0 = p ∧
      (∀ x ∈ Metric.ball 0 R, ∀ v w : Qa ℝ (Fin 1),
        g.c7 e x v w = inner ℝ v w) ∧
      ∀ x ∈ Metric.ball 0 R, g.edist p (e x) ≤ ENNReal.ofReal ‖x‖ := by
  obtain ⟨L, e, hL, he, he0, hed, ow⟩ :=
    g.dMs p hR hcompact
  have hrad (x : Qa ℝ (Fin 1)) (hx : x ∈ Metric.ball 0 R) :
      g.cV (e x) (mfderiv (𝓡 1) (𝓡 1) e x x) = ‖x‖ := by
    have w8 : Qi (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hem : MDifferentiableAt (𝓡 1) (𝓡 1) e ((1 : ℝ) • x) := by
      simpa only [one_smul] using
        (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
    have hd := mfderiv_comp (1 : ℝ) hem w8.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at hd
    have hd1 := congrArg (fun A => A (1 : ℝ)) hd
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => e (t • x)) 1 1 =
      mfderiv (𝓡 1) (𝓡 1) e ((1 : ℝ) • x)
        (fderiv ℝ (fun t : ℝ => t • x) 1 1) at hd1
    simp only [TangentSpace] at hd1
    rw [fderiv_eq_smul_deriv, one_smul, w8.deriv, one_smul] at hd1
    have oM := ((ow x hx).2 1 (by simp)).1
    unfold cV at oM ⊢
    simp only [TangentSpace] at oM ⊢
    rw [one_smul, hd1] at oM
    exact oM
  refine ⟨e, he, he0, ?_, ?_⟩
  · intro x hx v w
    exact g.s0M Metric.isOpen_ball
      (Metric.mem_ball_self hR) he hrad hx v w
  · intro x hx
    simpa only [one_smul, ENNReal.ofReal_one, mul_one] using
      ((ow x hx).2 1 (by simp)).2
theorem s0O [T3Space M]
    (g : RiemannianMetric 1 M) (hcomplete : mC g)
    (p : M) {R : ℝ} (hR : 0 < R) :
    ∃ e : Qa ℝ (Fin 1) → M,
      Qd (𝓡 1) (𝓡 1) ∞ e (Metric.ball 0 R) ∧ e 0 = p ∧
      (∀ x ∈ Metric.ball 0 R, ∀ v w : Qa ℝ (Fin 1),
        g.c7 e x v w = inner ℝ v w) ∧
      ∀ x ∈ Metric.ball 0 R, g.edist p (e x) ≤ ENNReal.ofReal ‖x‖ := by
  have hcompact := g.aEl hcomplete p R
  apply g.s0N p hR
  apply hcompact.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hcompact.isClosed
  exact fun q hq => (show g.edist p q < ENNReal.ofReal R from hq).le
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff
namespace PoincareMT.atf
variable {n : ℕ}
theorem kPJ (f : Qa ℝ (Fin n) → ℝ)
    (x : Qa ℝ (Fin n)) :
    ‖_root_.gradient f x‖ = ‖fderiv ℝ f x‖ := by
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map _
theorem s4q {f : Qa ℝ (Fin n) → ℝ}
    (hf : Qg ℝ ∞ f) (x : Qa ℝ (Fin n)) :
    ‖fderiv ℝ (_root_.gradient f) x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  let J := (InnerProductSpace.toDual ℝ (Qa ℝ (Fin n))).symm
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have heq : fderiv ℝ (_root_.gradient f) x =
      J.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (J.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      (hdf.differentiable (by simp) x).hasFDerivAt).fderiv
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [heq, ContinuousLinearMap.comp_apply]
  change ‖J (fderiv ℝ (fderiv ℝ f) x v)‖ ≤ _
  rw [J.norm_map]
  exact (fderiv ℝ (fderiv ℝ f) x).le_opNorm v
theorem s4r
    {A : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {f : Qa ℝ (Fin n) → ℝ} (hA : Qg ℝ ∞ A)
    (hf : Qg ℝ ∞ f) (x : Qa ℝ (Fin n)) :
    ‖fderiv ℝ (fun y => A y (_root_.gradient f y)) x‖ ≤
      ‖fderiv ℝ A x‖ * ‖fderiv ℝ f x‖ +
        ‖A x‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [fderiv_clm_apply (hA.differentiable (by simp) x)
    ((jkw hf).differentiable (by simp) x)]
  calc
    _ ≤ ‖(A x).comp (fderiv ℝ (_root_.gradient f) x)‖ +
        ‖(fderiv ℝ A x).flip (_root_.gradient f x)‖ := norm_add_le _ _
    _ ≤ ‖A x‖ * ‖fderiv ℝ (_root_.gradient f) x‖ +
        ‖fderiv ℝ A x‖ * ‖_root_.gradient f x‖ := by
      apply add_le_add ((A x).opNorm_comp_le _)
      simpa only [ContinuousLinearMap.opNorm_flip] using
        (fderiv ℝ A x).flip.le_opNorm (_root_.gradient f x)
    _ ≤ ‖A x‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ +
        ‖fderiv ℝ A x‖ * ‖fderiv ℝ f x‖ := by
      rw [kPJ]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (s4q hf x)
          (norm_nonneg (A x))) le_rfl
    _ = _ := by ring
theorem s4s
    {V : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)} (hV : Qn ℝ V x) :
    |∑ i, fderiv ℝ (fun y => V y i) x (EuclideanSpace.basisFun (Fin n) ℝ i)| ≤
      (n : ℝ) * ‖fderiv ℝ V x‖ := by
  have hcomp (i : Fin n) :
      fderiv ℝ (fun y => V y i) x (EuclideanSpace.basisFun (Fin n) ℝ i) =
        (fderiv ℝ V x (EuclideanSpace.basisFun (Fin n) ℝ i)) i := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hV.hasFDerivAt).fderiv
    exact congrArg (fun L => L (EuclideanSpace.basisFun (Fin n) ℝ i)) h
  calc
    _ ≤ ∑ i, |fderiv ℝ (fun y => V y i) x
        (EuclideanSpace.basisFun (Fin n) ℝ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖fderiv ℝ V x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [hcomp, ← Real.norm_eq_abs]
      calc
        _ ≤ ‖fderiv ℝ V x (EuclideanSpace.basisFun (Fin n) ℝ i)‖ :=
          PiLp.norm_apply_le _ i
        _ ≤ ‖fderiv ℝ V x‖ * ‖EuclideanSpace.basisFun (Fin n) ℝ i‖ :=
          (fderiv ℝ V x).le_opNorm _
        _ = ‖fderiv ℝ V x‖ := by
          rw [(EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one, mul_one]
    _ = _ := by simp
end PoincareMT.atf
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem s4t (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ} (hf : Qg ℝ ∞ f)
    (x : Qa ℝ (Fin n)) :
    |g.zR id x * D.laplacian f x| ≤
      (n : ℝ) * (‖fderiv ℝ g.a7y x‖ * ‖fderiv ℝ f x‖ +
        ‖g.a7y x‖ * ‖fderiv ℝ (fderiv ℝ f) x‖) := by
  rw [D.n1A hf]
  exact (atf.s4s
    ((g.hlE.clm_apply
      (atf.jkw hf)).differentiable
        (by simp) x)).trans
    (mul_le_mul_of_nonneg_left
      (atf.s4r
        g.hlE hf x) (Nat.cast_nonneg _))
theorem s4u (D : aO g)
    (f u : Qa ℝ (Fin n) → ℝ) (x : Qa ℝ (Fin n)) :
    g.zR id x * g.inner x (D.gradient f x) (D.gradient u x) =
      fderiv ℝ f x (g.a7y x (_root_.gradient u x)) := by
  have hm : mvfderiv (𝓡 n) f x = fderiv ℝ f x := by
    ext v
    simp [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    rfl
  rw [D.n1B, map_smul, smul_eq_mul, D.aha, hm]
  rfl
theorem s4v (D : aO g)
    (f u : Qa ℝ (Fin n) → ℝ) (x : Qa ℝ (Fin n)) :
    |g.zR id x * g.inner x (D.gradient f x) (D.gradient u x)| ≤
      ‖g.a7y x‖ * ‖fderiv ℝ f x‖ * ‖fderiv ℝ u x‖ := by
  rw [D.s4u, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖fderiv ℝ f x‖ *
        ‖g.a7y x (_root_.gradient u x)‖ :=
      (fderiv ℝ f x).le_opNorm _
    _ ≤ ‖fderiv ℝ f x‖ *
        (‖g.a7y x‖ * ‖_root_.gradient u x‖) :=
      mul_le_mul_of_nonneg_left ((g.a7y x).le_opNorm _)
        (norm_nonneg _)
    _ = _ := by rw [atf.kPJ]; ring
theorem s4d (D : aO g)
    {χ u : Qa ℝ (Fin n) → ℝ} (hχ : Qg ℝ ∞ χ)
    (hu : Qg ℝ ∞ u) (x : Qa ℝ (Fin n)) :
    |g.zR id x * D.laplacian (fun y => χ y * u y) x| ≤
      |χ x| * |g.zR id x * D.laplacian u x| +
      |u x| * (n : ℝ) *
        (‖fderiv ℝ g.a7y x‖ * ‖fderiv ℝ χ x‖ +
          ‖g.a7y x‖ * ‖fderiv ℝ (fderiv ℝ χ) x‖) +
      2 * ‖g.a7y x‖ * ‖fderiv ℝ χ x‖ * ‖fderiv ℝ u x‖ := by
  have heq : g.zR id x * D.laplacian (fun y => χ y * u y) x =
      χ x * (g.zR id x * D.laplacian u x) +
        u x * (g.zR id x * D.laplacian χ x) +
        2 * (g.zR id x *
          g.inner x (D.gradient χ x) (D.gradient u x)) := by
    rw [D.eH4 (contMDiff_iff_contDiff.mpr hχ) (contMDiff_iff_contDiff.mpr hu)]
    ring
  rw [heq]
  calc
    _ ≤ |χ x| * |g.zR id x * D.laplacian u x| +
        |u x| * |g.zR id x * D.laplacian χ x| +
        2 * |g.zR id x *
          g.inner x (D.gradient χ x) (D.gradient u x)| := by
      calc
        _ ≤ |χ x * (g.zR id x * D.laplacian u x) +
              u x * (g.zR id x * D.laplacian χ x)| +
            |2 * (g.zR id x *
              g.inner x (D.gradient χ x) (D.gradient u x))| := abs_add_le _ _
        _ ≤ _ := by
          simpa only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using
            add_le_add
              (abs_add_le (χ x * (g.zR id x * D.laplacian u x))
                (u x * (g.zR id x * D.laplacian χ x)))
              (le_refl |2 * (g.zR id x *
                g.inner x (D.gradient χ x) (D.gradient u x))|)
    _ ≤ _ := by
      have j8 := mul_le_mul_of_nonneg_left (D.s4t hχ x)
        (abs_nonneg (u x))
      have mD := mul_le_mul_of_nonneg_left (D.s4v χ u x)
        (show (0 : ℝ) ≤ 2 by norm_num)
      calc
        _ ≤ |χ x| * |g.zR id x * D.laplacian u x| +
            |u x| * ((n : ℝ) *
              (‖fderiv ℝ g.a7y x‖ * ‖fderiv ℝ χ x‖ +
                ‖g.a7y x‖ * ‖fderiv ℝ (fderiv ℝ χ) x‖)) +
            2 * (‖g.a7y x‖ *
              ‖fderiv ℝ χ x‖ * ‖fderiv ℝ u x‖) :=
          add_le_add (add_le_add le_rfl j8) mD
        _ = _ := by ring
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace PoincareMT.atf
private theorem s15 {u v F t : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hF : 0 ≤ F) (ht : 0 < t)
    (h : u ^ t ≤ F * v ^ t) : u ≤ F ^ (1 / t) * v := by
  apply (Real.rpow_le_rpow_iff hu (mul_nonneg (Real.rpow_nonneg hF _) hv) ht).mp
  rw [Real.mul_rpow (Real.rpow_nonneg hF _) hv, one_div,
    Real.rpow_inv_rpow hF ht.ne']
  exact h
theorem kMt {n : ℕ} (hn : 2 ≤ n)
    {a b P Λ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hP : 0 ≤ P) (hΛ : 0 ≤ Λ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g),
        (∀ x ∈ Metric.ball 0 r, ∀ v : Qa ℝ (Fin n),
          a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
            g.jd x v v ≤ b * ‖v‖ ^ 2) →
        ∀ z : Qa ℝ (Fin n), Metric.closedBall z (r / 2) ⊆ Metric.ball 0 r →
        ∀ f : Qa ℝ (Fin n) → ℝ, Qg ℝ ∞ f → (∀ x, 0 < f x) →
          (∀ p : ℝ, 1 ≤ p → ∀ η : Qa ℝ (Fin n) → ℝ,
            Qg ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Metric.ball 0 r →
            (∫ x, g.inner x (D.gradient (fun y => η y * f y ^ p) x)
              (D.gradient (fun y => η y * f y ^ p) x) ∂g.e6) ≤
              P * p ^ 2 * ((Λ / r ^ 2) * (∫ x, η x ^ 2 * (f x ^ p) ^ 2 ∂g.e6) +
                ∫ x, (f x ^ p) ^ 2 *
                  g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6)) →
          f z ≤ M * r ^ (-(n : ℝ) / 2) *
            (eLpNorm f 2 (volume.restrict (Metric.closedBall z (r / 2)))).toReal := by
  obtain ⟨q, hqeq, hq, C, A, hC, hA, hstep⟩ := s1r hn ha hb hP
  let χ : ℝ := q / 2
  have hχ : 1 < χ := by
    have hq' : (2 : ℝ) < q := by exact_mod_cast hq
    dsimp only [χ]
    linarith
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have kPn : χ = (n : ℝ) / ((n : ℝ) - 1) := by
    dsimp only [χ]
    rw [hqeq]
    ring
  have hα : χ / (2 * (χ - 1)) = (n : ℝ) / 2 := by
    have heq : χ * ((n : ℝ) - 1) = n := by
      rw [kPn]
      exact div_mul_cancel₀ _ hn1
    apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
      (sub_pos.mpr hχ).ne')).mpr
    nlinarith
  let B : ℝ := max 1 (C * (Λ + 4 * A ^ 2 / a))
  let L : ℝ := 4 * χ ^ 2
  have hB : 1 ≤ B := le_max_left _ _
  have hL : 1 ≤ L := by
    have hs : 1 ≤ χ ^ 2 := one_le_pow₀ hχ.le
    dsimp only [L]
    linarith
  obtain ⟨M, hM, hiter⟩ := s1O hχ hB hL
  refine ⟨M, hM, fun r hr hr1 g D hell z hball f hf hpos zQ => ?_⟩
  let ρ := r / 2
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let u : ℕ → ℝ := fun k =>
    (eLpNorm f (ENNReal.ofReal (2 * χ ^ k))
      (volume.restrict (Metric.closedBall z (ρ / (2 : ℝ) ^ k)))).toReal
  have hu (k) : 0 ≤ u k := ENNReal.toReal_nonneg
  have hrad (k : ℕ) : ρ / (2 : ℝ) ^ k ≤ ρ :=
    div_le_self hρ.le (one_le_pow₀ (by norm_num))
  have aor (k : ℕ) : Metric.closedBall z (ρ / (2 : ℝ) ^ k) ⊆
      Metric.closedBall z ρ := Metric.closedBall_subset_closedBall (hrad k)
  have hrec (k : ℕ) : u (k + 1) ≤ ((B / r) * L ^ k) ^ (1 / (2 * χ ^ k)) * u k := by
    have hp : 1 ≤ χ ^ k := one_le_pow₀ hχ.le
    have hp0 : 0 < χ ^ k := pow_pos hχ0 k
    have hkρ : 0 < ρ / (2 : ℝ) ^ k := div_pos hρ (by positivity)
    have hs := hstep r hr g D hell z (ρ / (2 : ℝ) ^ k) hkρ
      ((aor k).trans hball) f hf hpos (χ ^ k) (Λ / r ^ 2) hp
      (div_nonneg hΛ (sq_nonneg r)) (zQ (χ ^ k) hp)
    rw [n0t (fun x => (hpos x).le) q hp0,
      s12 (isCompact_closedBall _ _) hf.continuous
        (fun x => (hpos x).le) hp0] at hs
    have cya : (q : ℝ≥0∞) * ENNReal.ofReal (χ ^ k) =
        ENNReal.ofReal (2 * χ ^ (k + 1)) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul q.coe_nonneg]
      congr 1
      dsimp only [χ]
      rw [pow_succ]
      ring
    have aao : ρ / (2 : ℝ) ^ k / 2 = ρ / (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ, div_div]
    rw [cya, aao] at hs
    change u (k + 1) ^ (2 * χ ^ k) ≤
      C * r * (χ ^ k) ^ 2 * (Λ / r ^ 2 + (A / (ρ / (2 : ℝ) ^ k)) ^ 2 / a) *
        u k ^ (2 * χ ^ k) at hs
    have xg : C * r * (χ ^ k) ^ 2 *
        (Λ / r ^ 2 + (A / (ρ / (2 : ℝ) ^ k)) ^ 2 / a) ≤ (B / r) * L ^ k := by
      have htwo : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul]
        norm_num
      have s16 : (χ ^ k) ^ 2 = (χ ^ 2) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul]
      have j8 : (A / (ρ / (2 : ℝ) ^ k)) ^ 2 / a =
          (4 * A ^ 2 / a) / r ^ 2 * (4 : ℝ) ^ k := by
        dsimp only [ρ]
        rw [div_div_eq_mul_div, div_div_eq_mul_div, div_pow, mul_pow, mul_pow, htwo]
        norm_num
        ring
      have jg : C * r * (χ ^ k) ^ 2 *
          (Λ / r ^ 2 + (A / (ρ / (2 : ℝ) ^ k)) ^ 2 / a) =
          (C / r) * (χ ^ 2) ^ k * (Λ + (4 * A ^ 2 / a) * (4 : ℝ) ^ k) := by
        rw [j8, s16]
        field_simp [hr.ne', ha.ne']
      have s17 : Λ ≤ Λ * (4 : ℝ) ^ k :=
        le_mul_of_one_le_right hΛ (one_le_pow₀ (by norm_num))
      calc
        _ = _ := jg
        _ ≤ (C / r) * (χ ^ 2) ^ k * ((Λ + 4 * A ^ 2 / a) * (4 : ℝ) ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith only [s17]
        _ = (C * (Λ + 4 * A ^ 2 / a) / r) * L ^ k := by
          dsimp only [L]
          rw [mul_pow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (le_max_right _ _) hr.le) (by positivity)
    apply s15 (hu _) (hu _) (by positivity) (by positivity)
    exact hs.trans (mul_le_mul_of_nonneg_right xg (Real.rpow_nonneg (hu _) _))
  have hub := hiter r hr hr1 u hu hrec
  have hpoint : |f z| ≤ M * r ^ (-(χ / (2 * (χ - 1)))) * u 0 := by
    apply s18 hf.continuous.continuousAt hρ hχ
    · intro k
      exact (s10 hf.continuous z _ _).eLpNorm_ne_top
    · intro k
      apply le_trans _ (hub k)
      exact ENNReal.toReal_mono
        (g9u hf.continuous z _ _).eLpNorm_ne_top
        (eLpNorm_mono_measure f (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl))
  simpa only [hα, neg_div, abs_of_pos (hpos z), u, ρ, pow_zero, mul_one, div_one,
    ENNReal.ofReal_ofNat] using hpoint
end PoincareMT.atf
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology BigOperators ENNReal
namespace PoincareMT.atf
open aO.Dirichlet
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem s3E
    {S : Set (Qa ℝ (Fin n))} (hS : Ql S)
    {a b : ℝ} (ha : 0 < a)
    (hell : ∀ x ∈ S, ∀ v : Qa ℝ (Fin n),
      a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
        g.jd x v v ≤ b * ‖v‖ ^ 2)
    {V : Qa ℝ (Fin n) → ℝ} (hV : Qt V)
    (hVn : ∀ x ∈ S, 0 ≤ V x) :
    Real.sqrt (a ^ n) * (∫ x in S, V x) ≤ ∫ x in S, V x ∂g.e6 := by
  let E := Qa ℝ (Fin n)
  let e := OpenPartialHomeomorph.refl E
  have heq : (e : E → E) = id := rfl
  have himage : e '' S = S := by simp only [heq, image_id]
  have hint := g8C (g := g) e
    contMDiffOn_id contMDiffOn_id hS (by simp [e]) hV.measurable
  rw [himage] at hint
  simp only [heq, id_eq] at hint
  change (∫ x in S, V x ∂g.e6) =
    ∫ x in S, V x * g.zR id x at hint
  rw [hint, ← integral_const_mul]
  have hρ : Qt (g.zR id) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (g.aFq contMDiffAt_id
      (by simpa using Function.injective_id)).1.continuousAt
  apply setIntegral_mono_on
    ((continuous_const.mul hV).continuousOn.integrableOn_compact hS)
    ((hV.mul hρ).continuousOn.integrableOn_compact hS) hS.measurableSet
  intro x hx
  change Real.sqrt (a ^ n) * V x ≤ V x * g.zR id x
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (g.fDX x ha (hell x hx)).1 (hVn x hx)
private theorem s3F
    (x : Qa ℝ (Fin n)) (v : Qb (𝓡 n) x) :
    0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le
theorem s3G {a b : ℝ} (ha : 0 < a) (_hb : 0 ≤ b) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ, 0 < r → ∀ K : ℝ, 0 ≤ K →
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g),
        (∀ x ∈ Metric.ball 0 (2 * r), ∀ v : Qa ℝ (Fin n),
          a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
            g.jd x v v ≤ b * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 (2 * r), D.iQ x ≤ K) →
        ∀ f : Qa ℝ (Fin n) → ℝ, Qg ℝ ∞ f →
        ∀ G : ℝ, 0 ≤ G →
          (∀ x ∈ Metric.ball 0 (2 * r), g.cV x (D.gradient f x) ≤ G) →
          (∀ x ∈ Metric.ball 0 (2 * r), D.laplacian f =ᶠ[𝓝 x] fun _ => 0) →
          (∫ x in Metric.closedBall 0 (r / 2),
            ∑ i, ∑ j, (D.k8 f x
              (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) ≤
            A * (K + (r ^ 2)⁻¹) * G ^ 2 *
              volume.real (Metric.closedBall (0 : Qa ℝ (Fin n)) r) := by
  obtain ⟨A0, hA0, j8⟩ := kPb (n := n)
  let A := 4 * Real.sqrt (b ^ n) / Real.sqrt (a ^ n) * ((n : ℝ) + A0 ^ 2 / a)
  refine ⟨A, by dsimp [A]; positivity, fun r hr K hK g D hell kq f hf G hG oR ai3 => ?_⟩
  let S := Metric.closedBall (0 : Qa ℝ (Fin n)) r
  let S' := Metric.closedBall (0 : Qa ℝ (Fin n)) (r / 2)
  let Q := fun x => ∑ i, ∑ j,
    (D.k8 f x (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2
  let q := fun x => g.inner x (D.gradient f x) (D.gradient f x)
  let V := fun x => Real.sqrt (q x)
  let κ := (n : ℝ) * K
  have hκ : 0 ≤ κ := mul_nonneg (Nat.cast_nonneg n) hK
  have hS : Ql S := isCompact_closedBall _ _
  have hS' : Ql S' := isCompact_closedBall _ _
  have bER : S ⊆ Metric.ball 0 (2 * r) := by
    intro x hx
    change dist x 0 < 2 * r
    have hx' : dist x 0 ≤ r := hx
    linarith
  have hinner : S' ⊆ S := Metric.closedBall_subset_closedBall (by linarith)
  obtain ⟨η, hη, hηc, hηS, cel, hone, hderiv⟩ := j8 0 r hr
  have hfs : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := contMDiff_iff_contDiff.mpr hf
  have hηs : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ η := contMDiff_iff_contDiff.mpr hη
  have hq (x) : 0 ≤ q x := s3F x _
  have hQ (x) : 0 ≤ Q x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hqc : Qt q := (D.bBL hfs hfs).continuous
  have hQc : Qt Q := (D.g8z hfs).continuous
  have dM9 (x) : V x ^ 2 = q x := Real.sq_sqrt (hq x)
  have m5 (x) (hx : x ∈ tsupport η) :
      -κ * g.inner x (D.gradient f x) (D.gradient f x) ≤
        D.e4 x (D.gradient f x) (D.gradient f x) := by
    have hbound := D.jjZ x (D.gradient f x) (D.gradient f x)
    have hr : |D.e4 x (D.gradient f x) (D.gradient f x)| ≤
        (n : ℝ) * D.iQ x * q x := by
      change |D.e4 x (D.gradient f x) (D.gradient f x)| ≤
        (n : ℝ) * D.iQ x * Real.sqrt (q x) * Real.sqrt (q x) at hbound
      calc
        _ ≤ (n : ℝ) * D.iQ x * Real.sqrt (q x) * Real.sqrt (q x) := hbound
        _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (hq x)]
    have hk : |D.e4 x (D.gradient f x) (D.gradient f x)| ≤ κ * q x :=
      hr.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (kq x (bER (hηS hx))) (Nat.cast_nonneg n)) (hq x))
    simpa only [neg_mul, q] using (neg_le_neg hk).trans (neg_abs_le _)
  have cGC := D.s1w hηs hfs hηc
    (fun x hx => ai3 x (bER (hηS hx))) m5
  have aiL := n0b D hS hη (Real.continuous_sqrt.comp hqc)
    hηS (fun x _ => by rw [abs_of_nonneg (cel x).1]; exact (cel x).2)
    ha (div_nonneg hA0 hr.le) hκ (fun x hx v => (hell x (bER hx) v).1)
    (fun x _ => hderiv x)
  change κ * (∫ x, η x ^ 2 * V x ^ 2 ∂g.e6) +
    (∫ x, V x ^ 2 * g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6) ≤
      (κ + (A0 / r) ^ 2 / a) * ∫ x in S, V x ^ 2 ∂g.e6 at aiL
  simp_rw [dM9] at aiL
  have jko : 0 ≤ κ * ∫ x, η x ^ 2 * q x ∂g.e6 :=
    mul_nonneg hκ (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hq x))
  have s3H :
      (∫ x, g.inner x (D.gradient η x) (D.gradient η x) * q x ∂g.e6) =
      ∫ x, q x * g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6 :=
    integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  change (∫ x, η x ^ 2 * Q x ∂g.e6) ≤
    2 * κ * (∫ x, η x ^ 2 * q x ∂g.e6) +
      4 * ∫ x, g.inner x (D.gradient η x) (D.gradient η x) * q x ∂g.e6 at cGC
  rw [s3H] at cGC
  have zQ : (∫ x, η x ^ 2 * Q x ∂g.e6) ≤
      4 * (κ + (A0 / r) ^ 2 / a) * ∫ x in S, q x ∂g.e6 := by
    nlinarith only [cGC, aiL, jko]
  have fFq (x) (hx : x ∈ S) : q x ≤ G ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg (q x)) hG).mpr (oR x (bER hx))
    rwa [Real.sq_sqrt (hq x)] at h
  have al5 : (∫ x in S, q x ∂g.e6) ≤
      Real.sqrt (b ^ n) * G ^ 2 * volume.real S := by
    have hle : (∫ x in S, q x ∂g.e6) ≤ ∫ x in S, G ^ 2 ∂g.e6 :=
      setIntegral_mono_on (hqc.continuousOn.integrableOn_compact hS)
        (continuous_const.continuousOn.integrableOn_compact hS) hS.measurableSet fFq
    have hvol := n0c (g := g) hS ha
      (fun x hx => hell x (bER hx)) (V := fun _ => G) continuous_const
    simp only [setIntegral_const, smul_eq_mul] at hvol
    rw [setIntegral_const, smul_eq_mul] at hle
    calc
      _ ≤ g.e6.real S * G ^ 2 := hle
      _ ≤ Real.sqrt (b ^ n) * (volume.real S * G ^ 2) := hvol
      _ = _ := by ring
  have s3I : (∫ x in S', Q x ∂g.e6) ≤
      ∫ x, η x ^ 2 * Q x ∂g.e6 := by
    calc
      _ = ∫ x in S', η x ^ 2 * Q x ∂g.e6 := by
        apply setIntegral_congr_fun hS'.measurableSet
        intro x hx
        change Q x = η x ^ 2 * Q x
        rw [hone x hx]
        ring
      _ ≤ _ := setIntegral_le_integral (D.n0d hηs hfs hηc)
        (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hQ x))
  have jG := s3E (g := g) hS' ha
    (fun x hx => hell x (bER (hinner hx))) hQc (fun x _ => hQ x)
  have hden : 0 < Real.sqrt (a ^ n) := Real.sqrt_pos.mpr (pow_pos ha n)
  have hcoef : κ + (A0 / r) ^ 2 / a ≤
      ((n : ℝ) + A0 ^ 2 / a) * (K + (r ^ 2)⁻¹) := by
    have heq : (A0 / r) ^ 2 / a = (A0 ^ 2 / a) * (r ^ 2)⁻¹ := by
      rw [div_pow]
      ring
    rw [heq]
    dsimp only [κ]
    nlinarith only [mul_nonneg (Nat.cast_nonneg n) (inv_nonneg.mpr (sq_nonneg r)),
      mul_nonneg (div_nonneg (sq_nonneg A0) ha.le) hK]
  change (∫ x in S', Q x) ≤ A * (K + (r ^ 2)⁻¹) * G ^ 2 * volume.real S
  apply (mul_le_mul_iff_right₀ hden).mp
  calc
    _ ≤ ∫ x, η x ^ 2 * Q x ∂g.e6 := jG.trans s3I
    _ ≤ 4 * (κ + (A0 / r) ^ 2 / a) *
        (Real.sqrt (b ^ n) * G ^ 2 * volume.real S) :=
      zQ.trans (mul_le_mul_of_nonneg_left al5 (by positivity))
    _ ≤ 4 * (((n : ℝ) + A0 ^ 2 / a) * (K + (r ^ 2)⁻¹)) *
        (Real.sqrt (b ^ n) * G ^ 2 * volume.real S) := by gcongr
    _ = _ := by
      dsimp [A]
      field_simp [hden.ne']
end PoincareMT.atf
end
end
section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Topology Bundle
open Filter
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private lemma dya
    {E F : Type*} [Qm E] [Qu ℝ E]
    [Qm F] [Qu ℝ F]
    {A : E → E →L[ℝ] E →L[ℝ] F} {x : E}
    (hA : Qn ℝ A x) (u v w : E) :
    fderiv ℝ (fun y ↦ A y v w) x u = fderiv ℝ A x u v w := by
  have h := (hA.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
    (hasFDerivAt_const w x)
  simpa using congrArg (fun L ↦ L u) h.fderiv
private lemma cGB (x u v w : Qa ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ g.inner y v w) x u =
      fderiv ℝ g.jd x u v w :=
  dya ((g.afL x).differentiableAt
    (by simp)) u v w
private lemma s1m (x u v w : Qa ℝ (Fin n)) :
    fderiv ℝ g.jd x u v w =
      fderiv ℝ g.jd x u w v := by
  rw [← cGB, ← cGB]
  congr 2
  exact funext fun y ↦ g.symm y v w
private lemma fFp (x a u v w : Qa ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ fderiv ℝ g.jd y u v w) x a =
      fderiv ℝ (fderiv ℝ g.jd) x a u v w := by
  have hG := ((g.afL x).fderiv_right
    (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have h := ((hG.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  simpa using congrArg (fun L ↦ L a) h.fderiv
private lemma jj3 (x a u v w : Qa ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ g.jd) x a u v w =
      fderiv ℝ (fderiv ℝ g.jd) x a u w v := by
  rw [← fFp, ← fFp]
  congr 2
  exact funext fun y ↦ s1m y u v w
private lemma kO7 (x a u v w : Qa ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ g.jd) x a u v w =
      fderiv ℝ (fderiv ℝ g.jd) x u a v w := by
  have h := (g.afL x).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  exact congrArg (fun L ↦ L v w) (h.eq a u)
private lemma kO8 (D : aO g)
    (x u v w : Qa ℝ (Fin n)) :
    g.inner x (D.aeZ u v x) w = (2⁻¹ : ℝ) *
      (fderiv ℝ g.jd x u v w +
        fderiv ℝ g.jd x v w u -
        fderiv ℝ g.jd x w u v) := by
  have h := D.bZK x u v w
  rw [cGB, cGB, cGB] at h
  change 2 * g.inner x (D.aeZ u v x) w = _ at h
  linarith
lemma nZ8 (D : aO g)
    (x a u v w : Qa ℝ (Fin n)) :
    g.inner x (fderiv ℝ (D.aeZ u v) x a) w =
      (2⁻¹ : ℝ) *
        (fderiv ℝ (fderiv ℝ g.jd) x a u v w +
          fderiv ℝ (fderiv ℝ g.jd) x a v w u -
          fderiv ℝ (fderiv ℝ g.jd) x a w u v) -
      fderiv ℝ g.jd x a (D.aeZ u v x) w := by
  have hG := (g.afL x).differentiableAt (by simp)
  have hC := (D.bZO x u v).differentiableAt (by simp)
  have hG' := ((g.afL x).fderiv_right
    (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hd (b c d : Qa ℝ (Fin n)) :
      Qn ℝ (fun y ↦ fderiv ℝ g.jd y b c d) x :=
    ((hG'.clm_apply (differentiableAt_const b)).clm_apply
      (differentiableAt_const c)).clm_apply (differentiableAt_const d)
  have heq := congrArg (fun f : Qa ℝ (Fin n) → ℝ ↦ fderiv ℝ f x a)
    (funext fun y ↦ D.kO8 y u v w)
  have hleft := ((hG.hasFDerivAt.clm_apply hC.hasFDerivAt).clm_apply
    (hasFDerivAt_const w x)).fderiv
  change fderiv ℝ (fun y ↦ g.inner y (D.aeZ u v y) w)
    x = _ at hleft
  rw [hleft, fderiv_const_mul ((hd u v w).fun_add (hd v w u) |>.fun_sub (hd w u v)),
    fderiv_fun_sub ((hd u v w).fun_add (hd v w u)) (hd w u v),
    fderiv_fun_add (hd u v w) (hd v w u)] at heq
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add, smul_eq_mul] at heq
  rw [fFp, fFp,
    fFp] at heq
  change g.inner x (fderiv ℝ (D.aeZ u v) x a) w +
    fderiv ℝ g.jd x a (D.aeZ u v x) w = _ at heq
  linarith
lemma kO9 (D : aO g)
    (x u b v c : Qa ℝ (Fin n)) :
    D.jW x u b v c =
      (2⁻¹ : ℝ) *
        (fderiv ℝ (fderiv ℝ g.jd) x u c b v -
          fderiv ℝ (fderiv ℝ g.jd) x u v b c -
          fderiv ℝ (fderiv ℝ g.jd) x b c u v +
          fderiv ℝ (fderiv ℝ g.jd) x b v u c) +
      (-fderiv ℝ g.jd x u (D.aeZ b c x) v +
        fderiv ℝ g.jd x b (D.aeZ u c x) v +
        g.inner x (D.aeZ u (D.aeZ b c x) x) v -
        g.inner x (D.aeZ b (D.aeZ u c x) x) v) := by
  unfold jW
  rw [D.bZJ]
  simp only [map_sub, map_add, sub_apply, add_apply]
  rw [D.nZ8, D.nZ8,
    kO7 x b u c v, jj3 x u c v b,
    jj3 x b c v u]
  ring
private lemma s1n (x : Qa ℝ (Fin n))
    (i j : Fin n) :
    g.aJA x i j =
      ∑ k, EuclideanSpace.proj i (g.orthonormalBasis x k) *
        EuclideanSpace.proj j (g.orthonormalBasis x k) := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := congrArg (fun v : Qb (𝓡 n) x ↦ EuclideanSpace.proj j v)
    ((g.orthonormalBasis x).sum_repr' ((g.inner x).inverse (EuclideanSpace.proj i)))
  have hp (k : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      inner ℝ (g.orthonormalBasis x k) ((g.inner x).inverse (EuclideanSpace.proj i)) =
        EuclideanSpace.proj i (g.orthonormalBasis x k) := by
    change g.inner x (g.orthonormalBasis x k) ((g.inner x).inverse (EuclideanSpace.proj i)) = _
    rw [g.symm, (g.akx x).self_apply_inverse]
    rfl
  simpa only [OrthonormalBasis.repr_apply_apply, hp, map_sum, map_smul,
    smul_eq_mul, RiemannianMetric.aJA] using h.symm
lemma kPa (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    D.e4 x u v = ∑ i, ∑ j, g.aJA x i j *
      D.jW x u (EuclideanSpace.basisFun (Fin n) ℝ i) v
        (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  obtain ⟨A, hA⟩ := D.bRY x
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h1 (a c d : Qa ℝ (Fin n)) :
      Function.update ![u, a, v, c] 1 d = ![u, d, v, c] := by
    ext i; fin_cases i <;> simp
  have h3 (a c d : Qa ℝ (Fin n)) :
      Function.update ![u, a, v, c] 3 d = ![u, a, v, d] := by
    ext i; fin_cases i <;> simp
  have hexp (a c : Qa ℝ (Fin n)) :
      A ![u, a, v, c] = ∑ i, ∑ j, (a i * c j) * A ![u, b i, v, b j] := by
    have ha := congrArg (A.toLinearMap ![u, a, v, c] 1) (b.toBasis.sum_repr a)
    simp only [map_sum, map_smul, smul_eq_mul, MultilinearMap.toLinearMap_apply,
      h1, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      b, EuclideanSpace.basisFun_repr] at ha
    rw [← ha]
    apply Finset.sum_congr rfl
    intro i _
    have hc := congrArg (A.toLinearMap ![u, b i, v, c] 3) (b.toBasis.sum_repr c)
    simp only [map_sum, map_smul, smul_eq_mul, MultilinearMap.toLinearMap_apply,
      h3, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      b, EuclideanSpace.basisFun_repr] at hc
    rw [← hc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hA' (a c : Qa ℝ (Fin n)) :
      D.jW x u a v c = A ![u, a, v, c] := hA ![u, a, v, c]
  change (∑ k, D.jW x u (g.orthonormalBasis x k) v
    (g.orthonormalBasis x k)) = _
  simp only [hA']
  conv_lhs => arg 2; ext k; rw [hexp]
  simp_rw [s1n, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  rfl
private lemma s1o (D : aO g)
    {x : Qa ℝ (Fin n)}
    (ai3 : ∀ i : Fin n, D.laplacian (fun y : Qa ℝ (Fin n) ↦ y i) x = 0)
    (v : Qa ℝ (Fin n)) :
    (∑ i, ∑ j, g.aJA x i j *
      (fderiv ℝ g.jd x (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j) v +
        fderiv ℝ g.jd x (EuclideanSpace.basisFun (Fin n) ℝ j)
          v (EuclideanSpace.basisFun (Fin n) ℝ i) -
        fderiv ℝ g.jd x v (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j))) = 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h := congrArg (fun w : Qa ℝ (Fin n) ↦ g.inner x w v)
    (D.nSe ai3)
  have hexp (i : Fin n) : (g.inner x).inverse (EuclideanSpace.proj i) =
      ∑ j, g.aJA x i j • b j := by
    simpa only [b, RiemannianMetric.aJA, PiLp.proj_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr] using
      (b.toBasis.sum_repr ((g.inner x).inverse (EuclideanSpace.proj i))).symm
  have hC (a c : Qa ℝ (Fin n)) :
      abq.aaZ g.jd x a c =
        D.aeZ a c x := by
    exact (D.bbL x a c).symm
  simp_rw [hexp, map_sum, map_smul, sum_apply, smul_apply, hC,
    D.kO8, smul_eq_mul] at h
  simp only [map_zero, zero_apply] at h
  have h' : (2⁻¹ : ℝ) * (∑ i, ∑ j, g.aJA x i j *
      (fderiv ℝ g.jd x (b i) (b j) v +
        fderiv ℝ g.jd x (b j) v (b i) -
        fderiv ℝ g.jd x v (b i) (b j))) = 0 := by
    convert h using 1
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∑ i, ∑ j, g.aJA x i j *
      (fderiv ℝ g.jd x (b i) (b j) v +
        fderiv ℝ g.jd x (b j) v (b i) -
        fderiv ℝ g.jd x v (b i) (b j))) = 0
  linarith
lemma s1p (D : aO g)
    {x : Qa ℝ (Fin n)}
    (ai3 : ∀ᶠ y in 𝓝 x, ∀ i : Fin n,
      D.laplacian (fun z : Qa ℝ (Fin n) ↦ z i) y = 0)
    (a v : Qa ℝ (Fin n)) :
    (∑ i, ∑ j, g.aJA x i j *
      (fderiv ℝ (fderiv ℝ g.jd) x a
          (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j) v +
        fderiv ℝ (fderiv ℝ g.jd) x a
          (EuclideanSpace.basisFun (Fin n) ℝ j) v (EuclideanSpace.basisFun (Fin n) ℝ i) -
        fderiv ℝ (fderiv ℝ g.jd) x a v
          (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j))) =
      -(∑ i, ∑ j, fderiv ℝ (fun y ↦ g.aJA y i j) x a *
        (fderiv ℝ g.jd x (EuclideanSpace.basisFun (Fin n) ℝ i)
            (EuclideanSpace.basisFun (Fin n) ℝ j) v +
          fderiv ℝ g.jd x (EuclideanSpace.basisFun (Fin n) ℝ j)
            v (EuclideanSpace.basisFun (Fin n) ℝ i) -
          fderiv ℝ g.jd x v (EuclideanSpace.basisFun (Fin n) ℝ i)
            (EuclideanSpace.basisFun (Fin n) ℝ j))) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let F (i j : Fin n) (y : Qa ℝ (Fin n)) :=
    fderiv ℝ g.jd y (b i) (b j) v +
      fderiv ℝ g.jd y (b j) v (b i) -
      fderiv ℝ g.jd y v (b i) (b j)
  have hG' := ((g.afL x).fderiv_right
    (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hd (c d e : Qa ℝ (Fin n)) :
      Qn ℝ (fun y ↦ fderiv ℝ g.jd y c d e) x :=
    ((hG'.clm_apply (differentiableAt_const c)).clm_apply
      (differentiableAt_const d)).clm_apply (differentiableAt_const e)
  have hF (i j : Fin n) : Qn ℝ (F i j) x :=
    ((hd (b i) (b j) v).fun_add (hd (b j) v (b i))).fun_sub (hd v (b i) (b j))
  have hI (i j : Fin n) : Qn ℝ (fun y ↦ g.aJA y i j) x :=
    (g.kOK i j).differentiable (by simp) x
  have heq : (fun y ↦ ∑ i, ∑ j, g.aJA y i j * F i j y) =ᶠ[𝓝 x]
      (fun _ ↦ (0 : ℝ)) := ai3.mono fun y hy ↦ D.s1o hy v
  have hzero := congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ L a)
    heq.fderiv_eq
  rw [fderiv_fun_sum (fun i _ ↦ DifferentiableAt.fun_sum (u := Finset.univ) (fun j _ ↦
    (hI i j).fun_mul (hF i j)))] at hzero
  simp_rw [fderiv_fun_sum (fun j _ ↦ (hI _ j).fun_mul (hF _ j)),
    fderiv_fun_mul (hI _ _) (hF _ _)] at hzero
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, fderiv_const_apply,
    zero_apply] at hzero
  have hFd (i j : Fin n) : fderiv ℝ (F i j) x a =
      fderiv ℝ (fderiv ℝ g.jd) x a (b i) (b j) v +
        fderiv ℝ (fderiv ℝ g.jd) x a (b j) v (b i) -
        fderiv ℝ (fderiv ℝ g.jd) x a v (b i) (b j) := by
    dsimp [F]
    rw [fderiv_fun_sub ((hd (b i) (b j) v).fun_add (hd (b j) v (b i)))
      (hd v (b i) (b j)), fderiv_fun_add (hd (b i) (b j) v) (hd (b j) v (b i))]
    simp only [add_apply, sub_apply, fFp]
  simp_rw [hFd, Finset.sum_add_distrib] at hzero
  dsimp [F, b] at hzero
  simpa only [mul_comm] using eq_neg_of_add_eq_zero_left hzero
noncomputable def fFl (D : aO g)
    (x u v : Qa ℝ (Fin n)) : ℝ :=
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  (∑ i, ∑ j, g.aJA x i j *
    (-fderiv ℝ g.jd x u (D.aeZ (b i) (b j) x) v +
      fderiv ℝ g.jd x (b i) (D.aeZ u (b j) x) v +
      g.inner x (D.aeZ u (D.aeZ (b i) (b j) x) x) v -
      g.inner x (D.aeZ (b i) (D.aeZ u (b j) x) x) v)) -
  (2⁻¹ : ℝ) * (∑ i, ∑ j,
    (fderiv ℝ (fun y ↦ g.aJA y i j) x u *
      g.inner x (D.aeZ (b i) (b j) x) v +
    fderiv ℝ (fun y ↦ g.aJA y i j) x v *
      g.inner x (D.aeZ (b i) (b j) x) u))
theorem s1q (D : aO g)
    {x : Qa ℝ (Fin n)}
    (ai3 : ∀ᶠ y in 𝓝 x, ∀ i : Fin n,
      D.laplacian (fun z : Qa ℝ (Fin n) ↦ z i) y = 0)
    (u v : Qa ℝ (Fin n)) :
    D.e4 x u v = -(2⁻¹ : ℝ) *
      (∑ i, ∑ j, g.aJA x i j *
        fderiv ℝ (fderiv ℝ g.jd) x
          (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j) u v) +
      D.fFl x u v := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let S := fderiv ℝ (fderiv ℝ g.jd) x
  let T (a c : Qa ℝ (Fin n)) :=
    ∑ i, ∑ j, g.aJA x i j * S a (b i) (b j) c
  let U (a c : Qa ℝ (Fin n)) :=
    ∑ i, ∑ j, g.aJA x i j * S a c (b i) (b j)
  let J (a c : Qa ℝ (Fin n)) :=
    ∑ i, ∑ j, fderiv ℝ (fun y ↦ g.aJA y i j) x a *
      g.inner x (D.aeZ (b i) (b j) x) c
  have hswap (a c : Qa ℝ (Fin n)) :
      (∑ i, ∑ j, g.aJA x i j * S a (b j) c (b i)) = T a c := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [g.hhW]
    congr 1
    exact jj3 x a (b i) c (b j)
  have jj4 (a c : Qa ℝ (Fin n)) :
      (∑ i, ∑ j, g.aJA x i j * S a (b j) (b i) c) = T a c := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [g.hhW]
  have hU : U v u = U u v := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact kO7 x v u (b i) (b j)
  have hgauge (a c : Qa ℝ (Fin n)) :
      2 * T a c - U a c = -2 * J a c := by
    have h := D.s1p ai3 a c
    change (∑ i, ∑ j, g.aJA x i j *
      (S a (b i) (b j) c + S a (b j) c (b i) - S a c (b i) (b j))) = _ at h
    have hK (i j : Fin n) :
        fderiv ℝ g.jd x (b i) (b j) c +
          fderiv ℝ g.jd x (b j) c (b i) -
          fderiv ℝ g.jd x c (b i) (b j) =
            2 * g.inner x (D.aeZ (b i) (b j) x) c := by
      rw [D.kO8]
      ring
    change (∑ i, ∑ j, g.aJA x i j *
      (S a (b i) (b j) c + S a (b j) c (b i) - S a c (b i) (b j))) =
      -(∑ i, ∑ j, fderiv ℝ (fun y ↦ g.aJA y i j) x a *
        (fderiv ℝ g.jd x (b i) (b j) c +
          fderiv ℝ g.jd x (b j) c (b i) -
          fderiv ℝ g.jd x c (b i) (b j))) at h
    simp only [hK, mul_add, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
    rw [hswap] at h
    have hJ : (∑ i, ∑ j, fderiv ℝ (fun y ↦ g.aJA y i j) x a *
        (2 * g.inner x (D.aeZ (b i) (b j) x) c)) = 2 * J a c := by
      dsimp [J]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hJ] at h
    change T a c + T a c - U a c = -(2 * J a c) at h
    linarith
  have hlast : (∑ i, ∑ j, g.aJA x i j * S (b i) v u (b j)) =
      T v u := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact (kO7 x (b i) v u (b j)).trans
      (jj3 x v (b i) u (b j))
  rw [D.kPa]
  simp_rw [D.kO9]
  dsimp [fFl]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have kF (F : Fin n → Fin n → ℝ) :
      (∑ i, ∑ j, g.aJA x i j * (2⁻¹ * F i j)) =
        2⁻¹ * (∑ i, ∑ j, g.aJA x i j * F i j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [kF]
  change 2⁻¹ * (∑ i, ∑ j, g.aJA x i j * S u (b j) (b i) v) -
    2⁻¹ * U u v - 2⁻¹ * _ +
    2⁻¹ * (∑ i, ∑ j, g.aJA x i j * S (b i) v u (b j)) + _ = _
  rw [jj4, hlast]
  have hu := hgauge u v
  have hv := hgauge v u
  rw [hU] at hv
  change _ = -(2⁻¹ : ℝ) * _ + (_ - (2⁻¹ * J u v + 2⁻¹ * J v u))
  linarith
theorem sZ2 (D : aO g)
    {x : Qa ℝ (Fin n)}
    (ai3 : ∀ᶠ y in 𝓝 x, ∀ i : Fin n,
      D.laplacian (fun z : Qa ℝ (Fin n) ↦ z i) y = 0)
    (u v : Qa ℝ (Fin n)) :
    D.laplacian (fun y ↦ g.inner y u v) x =
      -2 * D.e4 x u v + 2 * D.fFl x u v := by
  have hf (y : Qa ℝ (Fin n)) :
      Qj ℝ ∞ (fun z ↦ g.inner z u v) y :=
    ((g.afL y).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const
  have kJ (a b : Qa ℝ (Fin n)) :
      fderiv ℝ (fderiv ℝ (fun y ↦ g.inner y u v)) x a b =
        fderiv ℝ (fderiv ℝ g.jd) x a b u v := by
    have hd := ((hf x).fderiv_right
      (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
    have happ := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).fderiv
    have heq : (fun y ↦ fderiv ℝ (fun z ↦ g.inner z u v) y b) =
        (fun y ↦ fderiv ℝ g.jd y b u v) :=
      funext fun y ↦ cGB y b u v
    have h := congrArg (fun f : Qa ℝ (Fin n) → ℝ ↦ fderiv ℝ f x a) heq
    rw [happ, fFp] at h
    simpa using h
  rw [D.kKp (hf x) ai3.self_of_nhds]
  simp_rw [kJ]
  have h := D.s1q ai3 u v
  linarith
end PoincareMT.aO
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.fa6
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem bRY
    (D : aO g) (x : M) :
    ∃ A : MultilinearMap ℝ (fun _ : Fin 4 => Qb (𝓡 n) x) ℝ,
      ∀ v, D.jW x (v 0) (v 1) (v 2) (v 3) = A v := by
  let A : MultilinearMap ℝ (fun _ : Fin 4 => Qb (𝓡 n) x) ℝ :=
    { toFun := fun v => D.jW x (v 0) (v 1) (v 2) (v 3)
      map_update_add' := by
        classical
        intro _ v i a b
        fin_cases i
        · simpa [Function.update, Fin.ext_iff] using
            D.ceb x a b (v 1) (v 2) (v 3)
        · simpa [Function.update, Fin.ext_iff] using
            D.cki x (v 0) a b (v 2) (v 3)
        · simpa [Function.update, Fin.ext_iff] using
            D.cx2 x (v 0) (v 1) a (v 3) b
        · simpa [Function.update, Fin.ext_iff] using
            D.b8Z x (v 0) (v 1) (v 2) a b
      map_update_smul' := by
        classical
        intro _ v i c a
        fin_cases i
        · simpa [Function.update, Fin.ext_iff] using
            D.bnX x c a (v 1) (v 2) (v 3)
        · simpa [Function.update, Fin.ext_iff] using
            D.bxr x c (v 0) a (v 2) (v 3)
        · simpa [Function.update, Fin.ext_iff] using
            D.bN8 x c (v 0) (v 1) a (v 3)
        · simpa [Function.update, Fin.ext_iff] using
            D.bst x c (v 0) (v 1) (v 2) a }
  exact ⟨A, by intro v; rfl⟩
theorem goM
    (D : aO g) (x : M)
    (u v w : Qb (𝓡 n) x) :
    g.cV x (D.curvature x u v w) ≤ D.iQ x *
      g.cV x u * g.cV x v * g.cV x w := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let R : Qb (𝓡 n) x := D.curvature x u v w
  have hnorm (q : Qb (𝓡 n) x) : g.cV x q = ‖q‖ := by
    change Real.sqrt (inner ℝ q q) = ‖q‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg q)]
  obtain ⟨A, hA⟩ := bRY D x
  have h := D.kIY x A hA u v R w
  have hself : |D.jW x u v R w| = ‖R‖ ^ 2 := by
    change |inner ℝ R R| = ‖R‖ ^ 2
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
  rw [hself, hnorm R] at h
  rw [hnorm]
  change ‖R‖ ≤ _
  by_cases hR : ‖R‖ = 0
  · rw [hR]
    unfold RiemannianMetric.cV aO.iQ
    positivity
  · have hpos : 0 < ‖R‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR)
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [h]
open aOe ah8 abq
private def d4h (g : RiemannianMetric n M) (q : ℝ → M)
    (P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    (a : M) (t : ℝ) : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  let L : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q t)
  let Q := L.comp (P t)
  Q.inverse.comp ((eJC (g.c7 (extChartAt (𝓡 n) a).symm)
    (extChartAt (𝓡 n) a (q t)) (deriv ((extChartAt (𝓡 n) a) ∘ q) t)).comp Q)
set_option maxHeartbeats 1000000 in
private theorem djQ (D : aO g)
    {q : ℝ → M}
    (P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
    {a : M} {t : ℝ} (ha : q t ∈ (extChartAt (𝓡 n) a).source)
    (hq : Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t) (u : Qa ℝ (Fin n)) :
    d4h g q P a t u = (P t).inverse (D.curvature (q t) (P t u)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) := by
  let L : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q t)
  have hv : deriv ((extChartAt (𝓡 n) a) ∘ q) t =
      L (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
    have hd := mfderiv_comp t (mdifferentiableAt_extChartAt
      (by simpa only [extChartAt_source] using ha)) (hq.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    exact congrArg (fun f => f 1) hd
  have hB := (g.apf a).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds ((extChartAt (𝓡 n) a).map_source ha))
  have hΓ := (aOg hB
    (g.aDh a ((extChartAt (𝓡 n) a).map_source ha))).differentiableAt
      (by simp)
  dsimp only [d4h, ContinuousLinearMap.comp_apply]
  change ((L.comp (P t)).inverse)
    (eJC (g.c7 (extChartAt (𝓡 n) a).symm)
      (extChartAt (𝓡 n) a (q t)) (deriv ((extChartAt (𝓡 n) a) ∘ q) t) (L (P t u))) = _
  rw [kPQ hΓ, hv]
  have kq := dM0 g D a ha (P t u)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
  change be2 (g.c7 (extChartAt (𝓡 n) a).symm)
    (extChartAt (𝓡 n) a (q t)) (L (P t u)) (L (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
      (L (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) = L (D.curvature (q t) (P t u)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) at kq
  rw [kq]
  have hL : L.IsInvertible := isInvertible_mfderiv_extChartAt ha
  rw [hL.inverse_comp_apply_of_left, hL.inverse_apply_self]
private theorem kPR
    {q : ℝ → M}
    {P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {a : M} {t : ℝ} (ha : q t ∈ (extChartAt (𝓡 n) a).source)
    (hq : Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (hPi : (P t).IsInvertible)
    (hP : ∀ u, Qj ℝ ∞ (af5 q a (fun s => P s u)) t) :
    Qj ℝ ∞ (d4h g q P a) t := by
  let L : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    fun s => mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) (q s)
  let Q : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    fun s => (L s).comp (P s)
  have hQ : Qj ℝ ∞ Q t := eJD hP
  have hL : (L t).IsInvertible := isInvertible_mfderiv_extChartAt ha
  have hi := ((hL.comp hPi).contDiffAt_map_inverse (n := ∞)).comp t hQ
  have hqc := crr hq ha
  have hdq : Qj ℝ ∞ (deriv ((extChartAt (𝓡 n) a) ∘ q)) t :=
    (hqc.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hC := (n1R
    ((g.apf a).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds ((extChartAt (𝓡 n) a).map_source ha)))
    (g.aDh a ((extChartAt (𝓡 n) a).map_source ha))).comp t
      (hqc.prodMk hdq)
  exact hi.clm_comp (hC.clm_comp hQ)
set_option maxHeartbeats 1000000 in
private theorem s45
    (D : aO g) {q : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → Qb (𝓡 n) (q t)} {b K c : ℝ}
    (hb : 0 < b) (hI : IsOpen I)
    (hq : Qd 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    (hJ : ∀ t ∈ I, Qj ℝ ∞ (af5 q (q t) J) t)
    (hsub : Icc 0 b ⊆ I)
    (hjac : ∀ t ∈ I, afs g q (afs g q J 1) 1 t =
      -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
    (hK : ∀ t ∈ Icc 0 b, D.iQ (q t) ≤ K)
    (hc : ∀ t ∈ Icc 0 b, g.cV (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = c) :
    ∃ P A : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n),
      P 0 = ContinuousLinearMap.id ℝ _ ∧
      (∀ t ∈ Icc 0 b, (P t).IsInvertible) ∧
      (∀ t ∈ Icc 0 b, ∀ u,
        Qj ℝ ∞ (af5 q (q t) (fun s => P s u)) t ∧
        afs g q (fun s => P s u) 1 t = 0) ∧
      (∀ t ∈ Icc 0 b, ∀ u v, g.inner (q t) (P t u) (P t v) = g.inner (q 0) u v) ∧
      Poincare.ODE.Jacobi.aWV A 0 b (fun t => (P t).inverse (J t))
        (fun t => (P t).inverse (afs g q J 1 t)) ∧
      ContinuousOn A (Icc 0 b) ∧
      ∀ t ∈ Icc 0 b, ∀ u, g.cV (q 0) (A t u) ≤
        (K * c ^ 2) * g.cV (q 0) u := by
  obtain ⟨P, hP0, hPi, hP, hpair⟩ := jfF g hb hI hq hsub
  let A := fun t => d4h g q P (q t) t
  have hqt := fun t ht => hq.contMDiffAt (hI.mem_nhds (show t ∈ I from ht))
  have hA (t : ℝ) (ht : t ∈ I) (u : Qa ℝ (Fin n)) :
      A t u = (P t).inverse (D.curvature (q t) (P t u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) :=
    djQ D P (mem_extChartAt_source _) (hqt t ht) u
  refine ⟨P, A, hP0, hPi, hP, hpair, ?_, ?_, ?_⟩
  · constructor
    · intro t ht
      exact (bZL g hb ht hPi (hqt t (hsub ht))
        (hP t ht) ((hJ t (hsub ht)).differentiableAt (by simp))).hasDerivWithinAt
    · intro t ht
      have hDJ := djR g hI hq hJ (hsub ht) (mem_extChartAt_source _)
      have hd := bZL g hb ht hPi (hqt t (hsub ht))
        (hP t ht) (hDJ.differentiableAt (by simp))
      rw [hjac t (hsub ht), map_neg] at hd
      have heq := hA t (hsub ht) ((P t).inverse (J t))
      rw [(hPi t ht).self_apply_inverse] at heq
      rw [← heq] at hd
      exact hd.hasDerivWithinAt
  · intro t ht
    have hs := kPR (g := g) (mem_extChartAt_source _)
      (hqt t (hsub ht)) (hPi t ht) (fun u => (hP t ht u).1)
    have heq : A =ᶠ[𝓝 t] d4h g q P (q t) := by
      filter_upwards [hI.mem_nhds (hsub ht), (hqt t (hsub ht)).continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓡 n) (q t)).mem_nhds (mem_extChartAt_source _))]
        with s hsI hs
      apply ContinuousLinearMap.ext
      intro u
      exact (hA s hsI u).trans (djQ D P hs (hqt s hsI) u).symm
    exact (hs.continuousAt.congr heq.symm).continuousWithinAt
  · intro t ht u
    have hn (w : Qa ℝ (Fin n)) :
        g.cV (q t) (P t w) = g.cV (q 0) w :=
      congrArg Real.sqrt (hpair t ht w w)
    have hi (w : Qa ℝ (Fin n)) :
        g.cV (q 0) ((P t).inverse w) = g.cV (q t) w := by
      rw [← hn, (hPi t ht).self_apply_inverse]
    rw [hA t (hsub ht), hi]
    have h := goM D (q t) (P t u)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
    rw [hn, hc t ht] at h
    calc
      _ ≤ D.iQ (q t) * g.cV (q 0) u * c * c := h
      _ = D.iQ (q t) * c ^ 2 * g.cV (q 0) u := by ring
      _ ≤ (K * c ^ 2) * g.cV (q 0) u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK t ht) (sq_nonneg c))
          (Real.sqrt_nonneg _)
set_option maxHeartbeats 1000000 in
theorem jjG
    (D : aO g) {q : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → Qb (𝓡 n) (q t)} {b K c : ℝ}
    (hb : 0 < b) (hI : IsOpen I)
    (hq : Qd 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    (hJ : ∀ t ∈ I, Qj ℝ ∞ (af5 q (q t) J) t)
    (hsub : Icc 0 b ⊆ I)
    (hjac : ∀ t ∈ I, afs g q (afs g q J 1) 1 t =
      -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
    (hK : ∀ t ∈ Icc 0 b, D.iQ (q t) ≤ K)
    (hc : ∀ t ∈ Icc 0 b, g.cV (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = c)
    (hJ0 : J 0 = 0) :
    ∃ P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n),
      P 0 = ContinuousLinearMap.id ℝ _ ∧
      (∀ s ∈ Icc 0 b, (P s).IsInvertible) ∧
      (∀ s ∈ Icc 0 b, ∀ u,
        Qj ℝ ∞ (af5 q (q s) (fun r => P r u)) s ∧
        afs g q (fun r => P r u) 1 s = 0) ∧
      (∀ s ∈ Icc 0 b, ∀ u v,
        g.inner (q s) (P s u) (P s v) = g.inner (q 0) u v) ∧
      ∀ t ∈ Icc 0 b,
        g.cV (q 0)
            ((P t).inverse (J t) - t •
              (show EuclideanSpace ℝ (Fin n) from afs g q J 1 0)) ≤
          (K * c ^ 2) * Real.exp (max 1 (K * c ^ 2) * b) * t ^ 3 / 6 *
            g.cV (q 0) (afs g q J 1 0) ∧
        ((K * c ^ 2) * Real.exp (max 1 (K * c ^ 2) * b) * t ^ 2 ≤ 3 →
          t * g.cV (q 0) (afs g q J 1 0) / 2 ≤
            g.cV (q t) (J t) ∧
          g.cV (q t) (J t) ≤
            3 * t * g.cV (q 0) (afs g q J 1 0) / 2) := by
  obtain ⟨P, A, hP0, hPi, hP, hpair, adR, hA, hbound⟩ :=
    s45 D hb hI hq hJ hsub hjac hK hc
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) (q 0)) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) (q 0)
  let e : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) (q 0) :=
    (show EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) (q 0) from
      LinearEquiv.refl ℝ _).toContinuousLinearEquiv
  let R : ℝ → Qb (𝓡 n) (q 0) →L[ℝ] Qb (𝓡 n) (q 0) :=
    fun s => e.toContinuousLinearMap.comp ((A s).comp e.symm.toContinuousLinearMap)
  let y := fun s => e ((P s).inverse (J s))
  let v := fun s => e ((P s).inverse (afs g q J 1 s))
  have d4i (u : Qa ℝ (Fin n)) : ‖e u‖ = g.cV (q 0) u := by
    change ‖e u‖ = Real.sqrt (inner ℝ (e u) (e u))
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have jkC : Poincare.ODE.Jacobi.aWV R 0 b y v := by
    constructor
    · intro s hs
      exact e.hasFDerivAt.comp_hasDerivWithinAt s (adR.djT s hs)
    · intro s hs
      simpa only [R, y, v, Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, map_neg] using
        e.hasFDerivAt.comp_hasDerivWithinAt s (adR.fFB s hs)
  have hR : ContinuousOn R (Icc 0 b) :=
    continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)
  have hC : ∀ s ∈ Icc 0 b, ‖R s‖ ≤ K * c ^ 2 := by
    intro s hs
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg ((Real.sqrt_nonneg _).trans (hK s hs)) (sq_nonneg c))
    intro u
    obtain ⟨w, rfl⟩ := e.surjective u
    simpa only [R, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, d4i] using hbound s hs w
  have hy0 : y 0 = 0 := by simp [y, hJ0]
  have hv0 : ‖v 0‖ =
      g.cV (q 0) (afs g q J 1 0) := by
    change ‖e ((P 0).inverse (afs g q J 1 0))‖ = _
    rw [hP0, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply, d4i]
  refine ⟨P, hP0, hPi, hP, hpair, ?_⟩
  intro t ht
  have hyt : ‖y t‖ = g.cV (q t) (J t) := by
    rw [show y t = e ((P t).inverse (J t)) from rfl, d4i]
    have hp := hpair t ht ((P t).inverse (J t)) ((P t).inverse (J t))
    rw [(hPi t ht).self_apply_inverse] at hp
    exact congrArg Real.sqrt hp.symm
  have awd := Poincare.ODE.Jacobi.n1S jkC hR hC hy0 ht
  constructor
  · have heq : y t - t • v 0 =
        e ((P t).inverse (J t) - t •
          (show EuclideanSpace ℝ (Fin n) from afs g q J 1 0)) := by
      simp only [y, v, hP0, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
        map_sub, map_smul]
    rw [heq, d4i, hv0] at awd
    convert awd using 1
    ring
  · intro cQ
    have jG := Poincare.ODE.Jacobi.s46 jkC hR hC hy0 ht cQ
    have j4 : ‖y t‖ ≤ 3 * t * ‖v 0‖ / 2 := by
      have htri : ‖y t‖ ≤ ‖t • v 0‖ + ‖y t - t • v 0‖ := by
        calc
          ‖y t‖ = ‖(y t - t • v 0) + t • v 0‖ := by congr 1; abel
          _ ≤ ‖y t - t • v 0‖ + ‖t • v 0‖ := norm_add_le _ _
          _ = ‖t • v 0‖ + ‖y t - t • v 0‖ := add_comm _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at htri
      have hnonneg : 0 ≤ ‖v 0‖ := norm_nonneg _
      have hmul := mul_le_mul_of_nonneg_right cQ hnonneg
      have eox := mul_le_mul_of_nonneg_right hmul ht.1
      nlinarith only [awd, htri, eox]
    simpa only [hyt, hv0] using And.intro jG j4
end PoincareMT.fa6
end
end
section
theorem to2
    {E : Type*} [Qm E] [InnerProductSpace ℝ E]
    {u₁ u₂ : E} (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1)
    (hstep : ∀ θ : ℝ, 1 < θ → 2 ≤ θ * ‖u₂ - u₁‖) :
    u₂ = -u₁ := by
  have hdiff : 2 ≤ ‖u₂ - u₁‖ := by
    by_contra hlt
    push Not at hlt
    have hs : 0 ≤ ‖u₂ - u₁‖ := norm_nonneg _
    rcases eq_or_lt_of_le hs with hz | hz
    · linarith [hstep 2 one_lt_two]
    · let s : ℝ := ‖u₂ - u₁‖
      have hθ : 1 < (1 + 2 / s) / 2 := by
        have hdiv : 1 < 2 / s := (lt_div_iff₀ hz).2 (by nlinarith)
        nlinarith
      have to3 : (1 + 2 / s) / 2 < 2 / s := by
        dsimp [s]
        nlinarith
      have hcontra := hstep ((1 + 2 / s) / 2) hθ
      have hprod : ((1 + 2 / s) / 2) * s < 2 := by
        calc
          _ < (2 / s) * s := mul_lt_mul_of_pos_right to3 hz
          _ = 2 := by
            exact div_mul_cancel₀ 2 (show s ≠ 0 from ne_of_gt hz)
      dsimp [s] at hprod hcontra
      linarith
  have hQ4 : (4 : ℝ) ≤ @inner ℝ E _ (u₂ - u₁) (u₂ - u₁) := by
    rw [real_inner_self_eq_norm_sq]
    nlinarith [hdiff]
  have n9t : @inner ℝ E _ (u₂ - u₁) (u₂ - u₁) =
      2 - 2 * @inner ℝ E _ u₁ u₂ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm, h₁, h₂]
    ring
  have to4 : @inner ℝ E _ (u₁ + u₂) (u₁ + u₂) =
      2 + 2 * @inner ℝ E _ u₁ u₂ := by
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_comm, h₁, h₂]
    ring
  have hsum : @inner ℝ E _ (u₁ + u₂) (u₁ + u₂) ≤ 0 := by
    rw [to4]
    rw [n9t] at hQ4
    linarith
  have hzero : u₁ + u₂ = 0 := by
    rw [real_inner_self_eq_norm_sq] at hsum
    exact norm_eq_zero.mp (by nlinarith [hsum, sq_nonneg ‖u₁ + u₂‖])
  exact eq_neg_of_add_eq_zero_right hzero
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem toU
    (g : RiemannianMetric n M) (p : M)
    (e : Qa ℝ (Fin n) → M)
    (ahd : ∀ θ : ℝ, 1 < θ → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ v w : Qa ℝ (Fin n), ‖v‖ < ρ → ‖w‖ < ρ →
        g.edist (e v) (e w) ≤ ENNReal.ofReal (θ * g.cV p (w - v)))
    {u₁ u₂ : Qa ℝ (Fin n)}
    (h₁ : g.cV p u₁ = 1) (h₂ : g.cV p u₂ = 1)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (h : ∀ η : ℝ, 0 < η → η < η₀ →
      g.edist (e (η • u₁)) (e (η • u₂)) = ENNReal.ofReal (2 * η)) :
    u₂ = -u₁ := by
  have hstep : ∀ θ : ℝ, 1 < θ → 2 ≤ θ * g.cV p (u₂ - u₁) := by
    intro θ hθ
    obtain ⟨ρ, hρ, hF9⟩ := ahd θ hθ
    let S := ‖u₁‖ + ‖u₂‖ + 1
    have hS : 0 < S := by dsimp [S]; positivity
    let η := min (η₀ / 2) (ρ / S)
    have hη : 0 < η := lt_min (by linarith) (div_pos hρ hS)
    have to5 : η < η₀ := (min_le_left _ _).trans_lt (by linarith)
    have cQ (u : Qa ℝ (Fin n)) (hu : ‖u‖ < S) : ‖η • u‖ < ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη]
      calc
        η * ‖u‖ ≤ (ρ / S) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ < ρ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hS]
          exact mul_lt_mul_of_pos_left hu hρ
    have hu₁ : ‖u₁‖ < S := by dsimp [S]; linarith [norm_nonneg u₂]
    have hu₂ : ‖u₂‖ < S := by dsimp [S]; linarith [norm_nonneg u₁]
    have hle := hF9 (η • u₁) (η • u₂) (cQ u₁ hu₁) (cQ u₂ hu₂)
    rw [h η hη to5, ← smul_sub] at hle
    have hsmul : g.cV p (η • (u₂ - u₁)) =
        η * g.cV p (u₂ - u₁) := by
      unfold cV
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [show η * (η * g.inner p (u₂ - u₁) (u₂ - u₁)) =
        η ^ 2 * g.inner p (u₂ - u₁) (u₂ - u₁) by ring,
        Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη.le]
    rw [hsmul] at hle
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (show 0 ≤ θ * (η * g.cV p (u₂ - u₁)) by
        unfold cV; positivity)).mp hle
    nlinarith
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hnorm (v : Qb (𝓡 n) p) : ‖v‖ = g.cV p v := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  exact @to2 (Qb (𝓡 n) p) _ _ u₁ u₂
    ((hnorm u₁).trans h₁) ((hnorm u₂).trans h₂)
    (by simpa only [hnorm] using! hstep)
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem gqb
    (g : RiemannianMetric n M) (p : M)
    (z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n))
    (h0 : z 0 = (extChartAt (𝓡 n) p p, v))
    (hz : ∀ t ∈ Ioo (-2 : ℝ) 2,
      (z t).1 ∈ (extChartAt (𝓡 n) p).target ∧
      HasDerivAt z
        (aMY (g.c7
          (extChartAt (𝓡 n) p).symm) (z t)) t) :
    let γ := fun t => (extChartAt (𝓡 n) p).symm (z t).1
    g.og γ (Ioo (-2 : ℝ) 2) ∧ γ 0 = p ∧
      HasDerivAt (fun t => extChartAt (𝓡 n) p (γ t)) v 0 := by
  dsimp only
  refine ⟨g.dx6 p isOpen_Ioo (fun t ht =>
    ⟨(hz t ht).1, (hz t ht).2.fst, (hz t ht).2.snd⟩), ?_, ?_⟩
  · rw [h0]
    exact (extChartAt (𝓡 n) p).left_inv (mem_extChartAt_source p)
  · have heq : (fun t => extChartAt (𝓡 n) p
        ((extChartAt (𝓡 n) p).symm (z t).1)) =ᶠ[𝓝 0] fun t => (z t).1 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 2)] with t ht
      exact (extChartAt (𝓡 n) p).right_inv (hz t ht).1
    have hd : HasDerivAt (fun t => (z t).1) (z 0).2 0 :=
      (hz 0 (by norm_num)).2.fst
    have hd' : HasDerivAt (fun t => (z t).1) v 0 := by
      simpa only [aMY, h0] using hd
    exact hd'.congr_of_eventuallyEq heq
theorem og.comp_add {g : RiemannianMetric n M}
    {γ : ℝ → M} {s : Set ℝ} (hγ : g.og γ s) (a : ℝ) :
    g.og (fun t => γ (t + a)) ((fun t => t + a) ⁻¹' s) := by
  intro t ht
  obtain ⟨p, q, w, hlocal⟩ := hγ (t + a) ht
  refine ⟨p, fun u => q (u + a), fun u => w (u + a), ?_⟩
  have hcont : ContinuousAt (fun u : ℝ => u + a) t := by fun_prop
  filter_upwards [hcont.preimage_mem_nhds hlocal] with u hu
  refine ⟨hu.1, hu.2.1, ?_, ?_⟩
  · simpa only [Function.comp_def, one_smul, id_eq] using!
      hu.2.2.1.scomp u ((hasDerivAt_id u).add_const a)
  · simpa only [Function.comp_def, one_smul, id_eq] using!
      hu.2.2.2.scomp u ((hasDerivAt_id u).add_const a)
theorem og.bip {g : RiemannianMetric n M}
    {γ : ℝ → M} {s : Set ℝ} (hγ : g.og γ s) (a b : ℝ) :
    g.og (fun t => γ (a * t + b)) ((fun t => a * t + b) ⁻¹' s) :=
  (hγ.comp_add b).comp_mul a
theorem n9p [T2Space M]
    {g : RiemannianMetric n M} (p : M)
    {V : Set (Qa ℝ (Fin n))} (e : Qa ℝ (Fin n) → M)
    (hexp : ∀ v ∈ V, ∃ η : ℝ → M,
      g.og η (Icc (0 : ℝ) 1) ∧ η 0 = p ∧
      Qi (fun t => extChartAt (𝓡 n) p (η t)) v 0 ∧ η 1 = e v)
    {γ : ℝ → M} (hγ : g.og γ (Icc (0 : ℝ) 1)) (hγ0 : γ 0 = p)
    {v : Qa ℝ (Fin n)}
    (hγv : Qi (fun t => extChartAt (𝓡 n) p (γ t)) v 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htv : t • v ∈ V) :
    e (t • v) = γ t := by
  obtain ⟨η, hη, hη0, hηv, hη1⟩ := hexp (t • v) htv
  have jg : g.og (fun u => γ (t * u)) (Icc (0 : ℝ) 1) := by
    intro u hu
    exact hγ.comp_mul t u ⟨mul_nonneg ht.1 hu.1,
      (mul_le_mul_of_nonneg_left hu.2 ht.1).trans (by simpa using ht.2)⟩
  have hd : Qi (fun u => extChartAt (𝓡 n) p (γ (t * u))) (t • v) 0 := by
    have hv' : Qi (fun u => extChartAt (𝓡 n) p (γ u)) v (t * 0) := by
      simpa only [mul_zero] using hγv
    simpa only [Function.comp_def, id_eq, mul_one] using!
      hv'.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul t)
  have heq := jg.b4f hη (convex_Icc _ _).isPreconnected
    (t₀ := 0) (by simp) p
    (by simpa only [mul_zero, hγ0] using mem_extChartAt_source p)
    (by simpa only [mul_zero, hγ0] using hη0.symm)
    (hd.deriv.trans hηv.deriv.symm)
  simpa only [mul_one, hη1] using (heq 1 (by simp)).self_of_nhds.symm
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem tps (g : RiemannianMetric n M) (p : M)
    {e : Qa ℝ (Fin n) → M}
    {v : Qa ℝ (Fin n)} {t : ℝ} (ht : t ≠ 0)
    (afr : g.inner (e (t • v))
      (mfderiv (𝓡 n) (𝓡 n) e (t • v) (t • v))
      (mfderiv (𝓡 n) (𝓡 n) e (t • v) v) = g.inner p (t • v) v) :
    g.inner (e (t • v)) (mfderiv (𝓡 n) (𝓡 n) e (t • v) v)
      (mfderiv (𝓡 n) (𝓡 n) e (t • v) v) = g.inner p v v := by
  have hh := afr
  simp only [map_smul, smul_apply, smul_eq_mul] at hh
  exact (mul_left_cancel₀ ht) hh
theorem tpt
    (g : RiemannianMetric n M) (p : M)
    (e : Qo (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (afr : ∀ v ∈ e.source, ∀ w : Qa ℝ (Fin n),
      g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v v)
        (mfderiv (𝓡 n) (𝓡 n) e v w) = g.inner p v w)
    (v : Qa ℝ (Fin n))
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ e.source) :
    Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 (fun t : ℝ => e (t • v)) (Icc 0 1) ∧
      g.pathELength (fun t : ℝ => e (t • v)) 0 1 =
        ENNReal.ofReal (g.cV p v) := by
  have hsmooth : Qk (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (fun t : ℝ => t • v) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
  refine ⟨(he.comp hsmooth.contMDiffOn hv).of_le (by simp), ?_⟩
  rw [aUb,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
  have heq : (fun t => ENNReal.ofReal (g.cV (e (t • v))
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun t : ℝ => e (t • v)) t 1))) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun _ => ENNReal.ofReal (g.cV p v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hchain := mfderiv_comp t
      ((he.contMDiffAt (e.open_source.mem_nhds (hv t (Ioo_subset_Icc_self ht)))).mdifferentiableAt
        (by simp)) (hsmooth.mdifferentiable (by simp) t)
    have hd : mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun t : ℝ => t • v) t 1 = v := by
      rw [mfderiv_eq_fderiv]
      have hh : Qi (fun t : ℝ => t • v) v t := by
        simpa using (hasDerivAt_id t).smul_const v
      rw [hh.hasFDerivAt.fderiv]
      change (1 : ℝ) • v = v
      exact one_smul ℝ v
    have hF8 : mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun t : ℝ => e (t • v)) t 1 =
        mfderiv (𝓡 n) (𝓡 n) e (t • v) v := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, hd] using
        congrArg (fun L => L 1) hchain
    rw [hF8]
    congr 1
    unfold cV
    rw [g.tps p ht.1.ne' (afr (t • v)
      (hv t (Ioo_subset_Icc_self ht)) v)]
  rw [lintegral_congr_ae heq, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo]
  simp
theorem kOU
    (g : RiemannianMetric n M) (p : M)
    (e : Qo (Qa ℝ (Fin n)) M) (he0 : e 0 = p)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (afr : ∀ v ∈ e.source, ∀ w : Qa ℝ (Fin n),
      g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v v)
        (mfderiv (𝓡 n) (𝓡 n) e v w) = g.inner p v w)
    (v : Qa ℝ (Fin n))
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ e.source) :
    g.edist p (e v) ≤ ENNReal.ofReal (g.cV p v) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨hsm, hlen⟩ := g.tpt p e he afr v hv
  rw [← hlen]
  exact riemannianEDist_le_pathELength hsm (by simpa using he0) (by simp) zero_le_one
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private theorem inner_self_nonneg (g : RiemannianMetric n M) (p : M)
    (v : Qa ℝ (Fin n)) : 0 ≤ g.inner p v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos p v hv).le
theorem toW
    (g : RiemannianMetric n M) (p : M) {ε : ℝ} (hε : 0 < ε)
    (v : Qa ℝ (Fin n)) :
    Qr (fun w : Qa ℝ (Fin n) =>
      Real.sqrt (g.inner p w w + ε))
      ((Real.sqrt (g.inner p v v + ε))⁻¹ • g.inner p v) v := by
  have hpos : 0 < g.inner p v v + ε := add_pos_of_nonneg_of_pos
    (inner_self_nonneg g p v) hε
  have afR := (g.inner p : Qa ℝ (Fin n) →L[ℝ]
    Qa ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.clm_apply (hasFDerivAt_id v)
  have h := (afR.add_const ε).sqrt hpos.ne'
  convert! h using 1
  ext w
  change (Real.sqrt (g.inner p v v + ε))⁻¹ * g.inner p v w =
    1 / (2 * Real.sqrt (g.inner p v v + ε)) * (g.inner p v w + g.inner p w v)
  rw [g.symm p w v]
  ring
theorem kOV
    (g : RiemannianMetric n M) (p : M) {ε : ℝ} (hε : 0 < ε) :
    Qg ℝ ∞ (fun w : Qa ℝ (Fin n) =>
      Real.sqrt (g.inner p w w + ε)) := by
  apply ContDiff.sqrt
  · let B : Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ := g.inner p
    change ContDiff ℝ ∞ (fun w => B w w + ε)
    fun_prop
  · intro w
    exact (add_pos_of_nonneg_of_pos (inner_self_nonneg g p w) hε).ne'
theorem kOW
    (g : RiemannianMetric n M) (p : M)
    (e : Qo (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (he' : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (afr : ∀ v ∈ e.source, ∀ w : Qa ℝ (Fin n),
      g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v v)
        (mfderiv (𝓡 n) (𝓡 n) e v w) = g.inner p v w)
    {ε : ℝ} (hε : 0 < ε) {q : M} (hq : q ∈ e.target)
    (u : Qb (𝓡 n) q) :
    |mvfderiv (𝓡 n)
      (fun y => Real.sqrt (g.inner p (e.symm y) (e.symm y) + ε)) q u| ≤
      g.cV q u := by
  let E := Qa ℝ (Fin n)
  let v : E := e.symm q
  let w : E := mfderiv (𝓡 n) (𝓡 n) e.symm q u
  let z : Qb (𝓡 n) q := mfderiv (𝓡 n) (𝓡 n) e v v
  have hv : v ∈ e.source := e.map_target hq
  have cy6 : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), he'.mdifferentiableOn (by simp)⟩
  have wL : mfderiv (𝓡 n) (𝓡 n) e v w = u := by
    exact congrArg (fun L => L u) (cy6.comp_symm_deriv hq)
  have hrad : g.inner q z z = g.inner p v v := by
    have hh := afr v hv v
    change g.inner (e (e.symm q)) z z = g.inner p v v at hh
    rwa [e.right_inv hq] at hh
  have hpair : g.inner q z u = g.inner p v w := by
    have hh := afr v hv w
    rw [wL] at hh
    change g.inner (e (e.symm q)) z u = g.inner p v w at hh
    rwa [e.right_inv hq] at hh
  have hcs : g.inner p v w ^ 2 ≤ g.inner p v v * g.inner q u u := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have h : (g.inner q z u) ^ 2 ≤ g.inner q z z * g.inner q u u := by
      change (inner ℝ z u) ^ 2 ≤ inner ℝ z z * inner ℝ u u
      simpa [pow_two, real_inner_self_eq_norm_sq] using real_inner_mul_inner_self_le z u
    rwa [hrad, hpair] at h
  have hchain : mvfderiv (𝓡 n)
      (fun y => Real.sqrt (g.inner p (e.symm y) (e.symm y) + ε)) q u =
      g.inner p v w / Real.sqrt (g.inner p v v + ε) := by
    have hd := g.toW p hε v
    have hc := mfderiv_comp q
      (mdifferentiableAt_iff_differentiableAt.mpr hd.differentiableAt)
      (cy6.mdifferentiableAt_symm hq)
    rw [mfderiv_eq_fderiv] at hc
    change _ = (fderiv ℝ (fun w : E => Real.sqrt (g.inner p w w + ε)) v).comp
      (mfderiv (𝓡 n) (𝓡 n) e.symm q) at hc
    rw [hd.fderiv] at hc
    have hc' := congrArg (fun L => L u) hc
    simpa only [mvfderiv, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm,
      v, w] using! hc'
  rw [hchain, abs_div, abs_of_pos (Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (inner_self_nonneg g p v) hε))]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (inner_self_nonneg g p v) hε))).mpr
  have hnonneg := inner_self_nonneg g q u
  have aeZH := inner_self_nonneg g p v
  have hs := Real.sq_sqrt (show 0 ≤ g.inner p v v + ε by positivity)
  have hu := Real.sq_sqrt hnonneg
  have bz1 := Real.sqrt_nonneg (g.inner p v v + ε)
  have toX := Real.sqrt_nonneg (g.inner q u u)
  change |g.inner p v w| ≤ Real.sqrt (g.inner q u u) * Real.sqrt (g.inner p v v + ε)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg toX bz1)).mp
  rw [sq_abs, mul_pow, hu, hs]
  nlinarith [mul_nonneg hε.le hnonneg]
theorem tou [T2Space M]
    (g : RiemannianMetric n M) (p : M)
    (e : Qo (Qa ℝ (Fin n)) M)
    (h0 : (0 : Qa ℝ (Fin n)) ∈ e.source) (he0 : e 0 = p)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (he' : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (afr : ∀ v ∈ e.source, ∀ w : Qa ℝ (Fin n),
      g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v v)
        (mfderiv (𝓡 n) (𝓡 n) e v w) = g.inner p v w) :
    ∃ r : ℝ≥0, 0 < r ∧ {q | g.edist p q < r} ⊆ e.target ∧
      ∀ q, g.edist p q < r →
        ENNReal.ofReal (g.cV p (e.symm q)) ≤ g.edist p q := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  have hp : p ∈ e.target := he0 ▸ e.map_source h0
  obtain ⟨c, hc, hcs⟩ := setOfPred_riemannianEDist_lt_subset_nhds (𝓡 n)
    (e.open_target.mem_nhds hp)
  let r : ℝ≥0 := c / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have h3r : 3 * (r : ℝ≥0∞) = c := by
    exact_mod_cast (show (3 : ℝ≥0) * (c / 3) = c by
      rw [mul_div_cancel₀ _ (by norm_num)])
  have hball : ∀ q, g.edist p q < 3 * (r : ℝ≥0∞) → q ∈ e.target := by
    intro q hq
    apply hcs
    simpa only [h3r] using! hq
  have cQ : ∀ q, g.edist p q < r → q ∈ e.target := by
    intro q hq
    apply hball q
    exact hq.trans_le (by nth_rw 1 [← one_mul (r : ℝ≥0∞)]; gcongr; norm_num)
  refine ⟨r, hr, fun q hq => cQ q hq, ?_⟩
  intro q hq
  have hεbound (ε : ℝ) (hε : 0 < ε) :
      EDist.edist (Real.sqrt ε)
        (Real.sqrt (g.inner p (e.symm q) (e.symm q) + ε)) ≤ g.edist p q := by
    let f : M → ℝ := fun y => Real.sqrt (g.inner p (e.symm y) (e.symm y) + ε)
    have hf : ∀ y ∈ e.target, Qh (𝓡 n) (𝓘(ℝ, ℝ)) 1 f y := by
      intro y hy
      exact ((contMDiff_iff_contDiff.mpr
        (g.kOV p hε)).contMDiffAt.comp y
          (he'.contMDiffAt (e.open_target.mem_nhds hy))).of_le (by simp)
    have hbound : ∀ y ∈ e.target,
        ‖mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) f y‖ₑ ≤ (1 : ℝ≥0) := by
      intro y hy
      simp only [ENNReal.coe_one]
      rw [← ENNReal.ofReal_one, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro u
      have hn : ‖mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) f y u‖ = |mvfderiv (𝓡 n) f y u| := by
        change ‖mvfderiv (𝓡 n) f y u‖ = |mvfderiv (𝓡 n) f y u|
        exact Real.norm_eq_abs _
      rw [one_mul, hn]
      exact g.kOW p e he he' afr hε hy u
    have hd := Poincare.kOJ
      (I := 𝓡 n) (p := p) (r := r) (K := 1) (by norm_num)
      (fun y hy => hf y (hball y hy)) (fun y hy => hbound y (hball y hy))
      (x := p) (y := q) (by rw [riemannianEDist_self]; exact_mod_cast hr) hq
    have hep : e.symm p = 0 := by rw [← he0]; exact e.left_inv h0
    simpa [f, hep] using! hd
  have ht : Tendsto (fun ε : ℝ => EDist.edist (Real.sqrt ε)
      (Real.sqrt (g.inner p (e.symm q) (e.symm q) + ε))) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal (g.cV p (e.symm q)))) := by
    have hcont : Qt (fun ε : ℝ => EDist.edist (Real.sqrt ε)
        (Real.sqrt (g.inner p (e.symm q) (e.symm q) + ε))) :=
      Real.continuous_sqrt.edist (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
    simpa [edist_dist, Real.dist_eq, cV, abs_of_nonneg, Real.sqrt_nonneg] using
      hcont.continuousAt.tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε using hεbound ε hε
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle NNReal
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem tqD
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (e : Qo (Qa ℝ (Fin n)) M)
    {z : Qa ℝ (Fin n)}
    (he : Qh (𝓡 n) (𝓡 n) ∞ e z)
    {f : M → ℝ} (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (e z))
    {N A : ℝ} (hN : 0 ≤ N) (hA : 1 ≤ A)
    (oR : g.cV (e z) (D.gradient f (e z)) ≤ N)
    (d7 : ∀ w : Qa ℝ (Fin n),
      g.c7 e z w w ≤ A * ‖w‖ ^ 2) :
    ‖fderiv ℝ (f ∘ e) z‖ ≤ N * A := by
  have hA0 : 0 ≤ A := le_trans (by norm_num) hA
  have hnorm (w : Qa ℝ (Fin n)) :
      g.cV (e z) (mfderiv (𝓡 n) (𝓡 n) e z w) ≤ A * ‖w‖ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg hA0 (norm_nonneg _), ?_⟩
    have hb : g.inner (e z) (mfderiv (𝓡 n) (𝓡 n) e z w)
        (mfderiv (𝓡 n) (𝓡 n) e z w) ≤ A * ‖w‖ ^ 2 := by
      simpa only [RiemannianMetric.c7,
        ContinuousLinearMap.bilinearComp_apply] using! d7 w
    have hAA : A ≤ A ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hAA (sq_nonneg ‖w‖)]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hN hA0)
  intro w
  have heq := congrArg (fun T => T w)
    (mfderiv_comp z (hf.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)))
  rw [mfderiv_eq_fderiv] at heq
  change fderiv ℝ (f ∘ e) z w =
    mvfderiv (𝓡 n) f (e z) (mfderiv (𝓡 n) (𝓡 n) e z w) at heq
  rw [Real.norm_eq_abs, heq]
  exact (D.b4x _ _ _).trans (by
    calc
      _ ≤ N * g.cV (e z) (mfderiv (𝓡 n) (𝓡 n) e z w) :=
        mul_le_mul_of_nonneg_right oR (Real.sqrt_nonneg _)
      _ ≤ N * (A * ‖w‖) := mul_le_mul_of_nonneg_left (hnorm w) hN
      _ = _ := by ring)
theorem tqx
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (e : Qo (Qa ℝ (Fin n)) M)
    {z : Qa ℝ (Fin n)}
    (he : Qh (𝓡 n) (𝓡 n) ∞ e z)
    {d q : M → ℝ} (hq : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ q (e z))
    (ayF : q (e z) = d (e z)) (arJ : ∀ᶠ y in 𝓝 (e z), d y ≤ q y)
    {N A : ℝ} (hN : 0 ≤ N) (hA : 1 ≤ A)
    (oR : g.cV (e z) (D.gradient q (e z)) ≤ N)
    (d7 : ∀ w : Qa ℝ (Fin n),
      g.c7 e z w w ≤ A * ‖w‖ ^ 2)
    {v : Qa ℝ (Fin n)} {B : ℝ}
    (hdir : |mvfderiv (𝓡 n) q (e z) (mfderiv (𝓡 n) (𝓡 n) e z v)| ≤ B) :
    Qn ℝ (q ∘ e) z ∧ (q ∘ e) z = (d ∘ e) z ∧
      (∀ᶠ y in 𝓝 z, (d ∘ e) y ≤ (q ∘ e) y) ∧
      ‖fderiv ℝ (q ∘ e) z‖ ≤ N * A ∧ |fderiv ℝ (q ∘ e) z v| ≤ B := by
  refine ⟨(contMDiffAt_iff_contDiffAt.mp (hq.comp z he)).differentiableAt (by simp),
    ayF, he.continuousAt.tendsto.eventually arJ,
    D.tqD e he hq hN hA oR d7, ?_⟩
  have heq := congrArg (fun T => T v)
    (mfderiv_comp z (hq.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)))
  rw [mfderiv_eq_fderiv] at heq
  change fderiv ℝ (q ∘ e) z v =
    mvfderiv (𝓡 n) q (e z) (mfderiv (𝓡 n) (𝓡 n) e z v) at heq
  simpa only [heq] using hdir
end PoincareMT.aO
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private theorem tn7 (g : RiemannianMetric n M)
    (hc : mC g) (p : M) (v : Qa ℝ (Fin n)) (t : ℝ) :
    ∃ S : Set ℝ, IsOpen S ∧ Convex ℝ S ∧ 0 ∈ S ∧ t ∈ S ∧
      ∃ γ : ℝ → M, g.og γ S ∧ γ 0 = p ∧
        Qi (fun r => extChartAt (𝓡 n) p (γ r)) v 0 := by
  by_cases ht : t = 0
  · subst t
    obtain ⟨δ, hδ, _, γ, hγ, hp, hv⟩ := g.enw p v
    have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
    exact ⟨Ioo (-δ) δ, isOpen_Ioo, convex_Ioo _ _, h0, h0, γ, hγ, hp, hv⟩
  let speed := Real.sqrt (g.c7 (extChartAt (𝓡 n) p).symm
    (extChartAt (𝓡 n) p p) (t • v) (t • v))
  have oM : 0 ≤ speed := Real.sqrt_nonneg _
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hcompact : Ql (closure (g.ball p (speed + 1))) := by
    apply (g.aEl hc p (speed + 1)).of_isClosed_subset
      isClosed_closure
    apply closure_minimal (fun q (h : g.edist p q < ENNReal.ofReal (speed + 1)) => h.le)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  obtain ⟨ε, hε, γ, hγ, hp, hv, _⟩ :=
    g.hg6 p
      (show 0 < speed + 1 by linarith) hcompact (t • v) (by dsimp [speed]; linarith)
  let S := (fun r : ℝ => t⁻¹ * r) ⁻¹' Ioo (-ε) (1 + ε)
  have hS : IsOpen S := isOpen_Ioo.preimage (by fun_prop)
  have hconv : Convex ℝ S := (convex_Ioo (-ε) (1 + ε)).smul_preimage t⁻¹
  have h0 : (0 : ℝ) ∈ S := by dsimp [S]; constructor <;> linarith
  have htS : t ∈ S := by
    change t⁻¹ * t ∈ Ioo (-ε) (1 + ε)
    rw [inv_mul_cancel₀ ht]
    constructor <;> linarith
  refine ⟨S, hS, hconv, h0, htS, (fun r => γ (t⁻¹ * r)), hγ.comp_mul t⁻¹,
    by simpa using hp, ?_⟩
  have hv' : Qi (fun r => extChartAt (𝓡 n) p (γ r)) (t • v) (t⁻¹ * 0) := by
    simpa using hv
  simpa only [Function.comp_def, id_eq, mul_one, smul_smul, inv_mul_cancel₀ ht, one_smul]
    using hv'.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul t⁻¹)
theorem g9a (g : RiemannianMetric n M)
    (hc : mC g) (p : M) (v : Qa ℝ (Fin n)) :
    ∃ γ : ℝ → M, g.og γ univ ∧ γ 0 = p ∧
      Qi (fun t => extChartAt (𝓡 n) p (γ t)) v 0 := by
  classical
  choose S hSo hSc hS0 hSt f hfg hf0 hfd using tn7 g hc p v
  have lV (a b : ℝ) : EqOn (f a) (f b) (S a ∩ S b) := by
    have hfa : g.og (f a) (S a ∩ S b) := fun t ht => hfg a t ht.1
    have hfb : g.og (f b) (S a ∩ S b) := fun t ht => hfg b t ht.2
    have heq := hfa.b4f hfb ((hSc a).inter (hSc b)).isPreconnected
      ⟨hS0 a, hS0 b⟩ p (by rw [hf0]; exact mem_extChartAt_source p)
      ((hf0 a).trans (hf0 b).symm) ((hfd a).deriv.trans (hfd b).deriv.symm)
    exact fun t ht => (heq t ht).self_of_nhds
  let Γ : ℝ → M := fun t => f t t
  have acP (t : ℝ) : Γ =ᶠ[𝓝 t] f t := by
    filter_upwards [(hSo t).mem_nhds (hSt t)] with u hu
    exact lV u t ⟨hSt u, hu⟩
  refine ⟨Γ, ?_, hf0 0, (hfd 0).congr_of_eventuallyEq
    ((acP 0).fun_comp (extChartAt (𝓡 n) p))⟩
  intro t _
  obtain ⟨q, a, w, hlocal⟩ := hfg t t (hSt t)
  refine ⟨q, a, w, ?_⟩
  filter_upwards [hlocal, acP t] with u hu heq
  exact ⟨heq.trans hu.1, hu.2⟩
theorem gnR {g : RiemannianMetric n M}
    {γ : ℝ → M} (hγ : g.og γ univ) :
    Qk 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ := by
  intro t
  let p := γ t
  let v := deriv (fun u => extChartAt (𝓡 n) p (γ u)) t
  obtain ⟨V, δ, Φ, hV, hz, _, hδ, hΦ, oC, an1⟩ :=
    g.gn7 p v
  let z := (extChartAt (𝓡 n) p p, v)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have heq := hγ.jjB (convex_univ : Convex ℝ (univ : Set ℝ)) p hδ
    (fun u hu => ⟨(an1 z hz u hu).1, (an1 z hz u hu).2.1⟩)
    (a := t) (b := t) (mem_univ t) (mem_univ t) (mem_extChartAt_source p)
    (oC z hz) (by simpa only [sub_self] using h0)
  have yA : Qj ℝ ∞ (fun u : ℝ => Φ (z, u - t)) t := by
    have hΦ0 : Qj ℝ ∞ Φ (z, t - t) :=
      hΦ.contDiffAt ((hV.prod isOpen_Ioo).mem_nhds (by
        simpa only [sub_self] using
          (show (z, (0 : ℝ)) ∈ V ×ˢ Ioo (-δ) δ from ⟨hz, h0⟩)))
    have htime : Qj ℝ ∞ (fun u : ℝ => (z, u - t)) t :=
      contDiffAt_const.prodMk (contDiffAt_id.sub contDiffAt_const)
    simpa only [Function.comp_def] using hΦ0.comp t htime
  have htarget : (Φ (z, t - t)).1 ∈ (extChartAt (𝓡 n) p).target := by
    simpa only [sub_self] using (an1 z hz 0 h0).1
  have hsmooth := ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds htarget)).comp t
      (contMDiffAt_iff_contDiffAt.mpr yA.fst)
  exact hsmooth.congr_of_eventuallyEq heq
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Topology
namespace PoincareMT.aO.Dirichlet.Boundary
open Poincare.Analysis.Sobolev
variable {n : ℕ} [NeZero n] {M : Type*} [Qc M]
  [Qp M] [Qq M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
local notation "E" => EuclideanSpace ℝ (Fin n)
omit [Qp M] [Qq M] [T3Space M] in
theorem kTw
    (e : Qo E M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set E} (hK : Ql K) (hKs : K ⊆ e.source) :
    ∃ B : aOi.apg n univ,
      EqOn B.a (as3 g e) K ∧ EqOn B.c (g.zR e) K := by
  have hpos {z : E} (hz : z ∈ e.source) : Matrix.PosDef (as3 g e z) := by
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, fun v hv => ?_⟩
    · apply Matrix.IsHermitian.ext
      intro i j
      simpa only [star_trivial] using eIf (g := g) e he hei hz j i
    · let w : E := WithLp.toLp 2 v
      have hw : w ≠ 0 := by
        intro h
        exact hv (congrArg WithLp.ofLp h)
      have hp := eIg (g := g) e he hei hz w hw
      simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum,
        w, WithLp.ofLp_toLp, mul_left_comm, mul_assoc] using hp
  have hρ : ContDiffOn ℝ ∞ (g.zR e) e.source := by
    have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
      ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
    intro z hz
    exact (g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds hz))
      (hD.mfderiv_injective hz)).1.contDiffWithinAt
  obtain ⟨W, _, hKW, _, _, B, hBA, hBρ⟩ :=
    Poincare.Analysis.Elliptic.gm9 e.open_source hK hKs
      (as3 g e) (g.zR e)
      (b4z e he hei) (fun z hz => hpos hz) hρ
  exact ⟨B, hBA.mono hKW, hBρ.mono hKW⟩
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace NNReal
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qp M] [Qq M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
variable (D : aO g) (Ω : Set M) (hn : 0 < n)
  (hΩ : IsOpen Ω) (hc : Ql (closure Ω))
include hn hΩ hc
theorem tmT (R : ℝ) :
    Set.Finite {i : a5g D Ω | eigenvalue D Ω i ≤ R} := by
  have h := Poincare.Analysis.Dirichlet.fGK.tmU
    (buZ D Ω) (n8S D Ω hn hΩ hc)
    kS9
    (fun f => by rw [n8F]; exact real_inner_self_nonneg)
    (R := max R 0) (le_max_right _ _)
  apply h.subset
  intro i hi
  change eigenvalue D Ω i ≤ max R 0
  exact hi.trans (le_max_left _ _)
theorem tmV {t : ℝ≥0} (ht : 0 < t) :
    bEY D Ω hn hΩ hc t = (toDomainL2 D Ω).comp
      (crS D Ω hn hΩ hc 0 (t : ℝ)) := by
  ext f
  have ht' : 0 < (t : ℝ) := ht
  rw [ContinuousLinearMap.comp_apply,
    toDomainL2_energyHeatSpectralPower D Ω hn hΩ hc 0 ht',
    d4K D Ω hn hΩ hc ht']
  simp
theorem tmW {t : ℝ≥0} (ht : 0 < t) :
    IsCompactOperator (bEY D Ω hn hΩ hc t) := by
  rw [tmV D Ω hn hΩ hc ht]
  exact (n8T D Ω hn hΩ hc).comp_clm
    (crS D Ω hn hΩ hc 0 (t : ℝ))
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace NNReal
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qp M] [Qq M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
variable (D : aO g) (Ω : Set M) (hn : 0 < n)
  (hΩ : IsOpen Ω) (hc : Ql (closure Ω))
private theorem tm8
    (χ : M → ℝ) (hχ : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (L : ℝ)
    (oR : ∀ x ∈ Ω,
      g.inner x (D.gradient χ x) (D.gradient χ x) ≤ L ^ 2 * χ x ^ 2)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) (t : ℝ) (ht : 0 ≤ t) :
    ‖eo3 g Ω hΩ hc χ hχ.continuous (bEY D Ω hn hΩ hc t.toNNReal f)‖ ≤
      Real.exp (L ^ 2 * t) * ‖eo3 g Ω hΩ hc χ hχ.continuous f‖ := by
  let A := eo3 g Ω hΩ hc χ hχ.continuous
  let B := eo4 D Ω hc χ hχ
  let P (s : ℝ) := bEY D Ω hn hΩ hc s.toNNReal f
  let Q (s : ℝ) := a2F D Ω hn hΩ hc 1 s f
  have hpair {s : ℝ} (hs : 0 < s) :
      -(L ^ 2) * ‖A (P s)‖ ^ 2 ≤ ⟪Q s, A (A (P s))⟫_ℝ := by
    let u := crS D Ω hn hΩ hc 0 s f
    have hu : toDomainL2 D Ω u = P s := by
      dsimp [u, P]
      rw [toDomainL2_energyHeatSpectralPower D Ω hn hΩ hc 0 hs,
        d4K D Ω hn hΩ hc hs]
    have hB (v : aeI D Ω) : toDomainL2 D Ω (B v) = A (toDomainL2 D Ω v) :=
      toDomainL2_energyMulSmooth hΩ hc χ hχ v
    have he := kTk D Ω hn hΩ hc 0 hs f (B (B u))
    have hb := kTl hΩ hc χ hχ L oR u
    change -(L ^ 2) * ‖toDomainL2 D Ω (B u)‖ ^ 2 ≤
      ⟪u, B (B u)⟫_ℝ - ⟪toDomainL2 D Ω u, toDomainL2 D Ω (B (B u))⟫_ℝ at hb
    rw [hB, hB, hB, hu] at hb
    rw [d4K D Ω hn hΩ hc hs] at he
    simp only [Nat.zero_add, hB, hu] at he
    exact hb.trans_eq he
  have hderiv {s : ℝ} (hs : 0 < s) :
      Qi (fun r => ‖A (P r)‖ ^ 2) (-2 * ⟪Q s, A (A (P s))⟫_ℝ) s := by
    have hd := A.hasFDerivAt.comp_hasDerivAt s
      (tmX D Ω hn hΩ hc hs f)
    have he : ⟪A (P s), A (Q s)⟫_ℝ = ⟪Q s, A (A (P s))⟫_ℝ := by
      rw [real_inner_comm]
      exact tm9 hΩ hc χ hχ.continuous (Q s) (A (P s))
    convert hd.norm_sq using 1
    dsimp only [Function.comp_def]
    rw [map_neg, inner_neg_right]
    change -2 * ⟪Q s, A (A (P s))⟫_ℝ = 2 * -⟪A (P s), A (Q s)⟫_ℝ
    rw [he]
    ring
  let J (s : ℝ) := Real.exp (-2 * L ^ 2 * s) * ‖A (P s)‖ ^ 2
  let J' (s : ℝ) := Real.exp (-2 * L ^ 2 * s) *
    (-2 * L ^ 2 * ‖A (P s)‖ ^ 2 - 2 * ⟪Q s, A (A (P s))⟫_ℝ)
  have hdJ {s : ℝ} (hs : 0 < s) : Qi J (J' s) s := by
    have he := ((hasDerivAt_id s).const_mul (-2 * L ^ 2)).exp
    simp only [id_eq, mul_one] at he
    change HasDerivAt
      (fun r => Real.exp (-2 * L ^ 2 * r) * ‖A (P r)‖ ^ 2)
      (Real.exp (-2 * L ^ 2 * s) *
        (-2 * L ^ 2 * ‖A (P s)‖ ^ 2 - 2 * ⟪Q s, A (A (P s))⟫_ℝ)) s
    convert! he.mul (hderiv hs) using 1
    ring
  have hJ' {s : ℝ} (hs : 0 < s) : J' s ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
    nlinarith [hpair hs]
  have hP : Qt P :=
    (n8R D Ω hn hΩ hc f).comp (by fun_prop)
  have hJ : Qt J := by
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((A.continuous.comp hP).norm.pow 2)
  have hanti : AntitoneOn J (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hJ.continuousOn
      (f' := J')
    · intro s hs
      exact (hdJ (by simpa only [interior_Ici, mem_Ioi] using hs)).hasDerivWithinAt
    · intro s hs
      exact hJ' (by simpa only [interior_Ici, mem_Ioi] using hs)
  have hbound := hanti (show (0 : ℝ) ∈ Ici 0 from by simp) ht ht
  have hzero : P 0 = f := by simp [P]
  change J t ≤ J 0 at hbound
  dsimp only [J] at hbound
  rw [hzero, mul_zero, Real.exp_zero, one_mul] at hbound
  have aek : ‖A (P t)‖ ^ 2 ≤ (Real.exp (L ^ 2 * t) * ‖A f‖) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg (2 * L ^ 2 * t))
    have he : Real.exp (2 * L ^ 2 * t) * Real.exp (-2 * L ^ 2 * t) = 1 := by
      rw [← Real.exp_add]
      rw [show 2 * L ^ 2 * t + -2 * L ^ 2 * t = 0 by ring, Real.exp_zero]
    rw [← mul_assoc, he, one_mul] at hm
    have he₂ : Real.exp (L ^ 2 * t) ^ 2 = Real.exp (2 * L ^ 2 * t) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    simpa only [mul_pow, he₂] using hm
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).mp aek
theorem tkW
    (ψ : M → ℝ) (hψ : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (L : ℝ) (_hL : 0 ≤ L)
    (oR : ∀ x ∈ Ω, g.inner x (D.gradient ψ x) (D.gradient ψ x) ≤ L ^ 2)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) (t : ℝ) (ht : 0 < t) :
    (eLpNorm (fun x => Real.exp (ψ x) * bEY D Ω hn hΩ hc t.toNNReal f x)
      2 (g.e6.restrict Ω)).toReal ≤
      Real.exp (L ^ 2 * t) *
        (eLpNorm (fun x => Real.exp (ψ x) * f x)
          2 (g.e6.restrict Ω)).toReal := by
  have he : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => Real.exp (ψ x)) :=
    Real.contDiff_exp.contMDiff.comp hψ
  have h := tm8 D Ω hn hΩ hc
    (fun x => Real.exp (ψ x)) he L (tna ψ hψ oR) f t ht.le
  simpa only [tnb] using h
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace NNReal
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} {M : Type*} [Qc M]
  [Qp M] [Qq M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
def aep.crN (φ : aep D Ω) : aep D Ω :=
  φ.fbU - φ
omit [Qp M] [Qq M] [T3Space M] in
@[simp] theorem aep.n7R (φ : aep D Ω) (x : M) :
    φ.crN x = -D.laplacian φ x := by
  change (φ x - D.laplacian φ x) - φ x = _
  ring
omit [Qp M] [Qq M] [T3Space M] in
theorem aep.tiH (φ : aep D Ω) (j : ℕ) (x : M) :
    ((aep.crN)^[j] φ) x =
      (-1 : ℝ) ^ j * ((D.laplacian)^[j] (φ : M → ℝ)) x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', aep.n7R,
      show (((aep.crN)^[j] φ) : M → ℝ) =
        (fun y => (-1 : ℝ) ^ j * ((D.laplacian)^[j] (φ : M → ℝ)) y) from funext ih,
      D.beZ, Function.iterate_succ_apply', pow_succ]
    ring
theorem aep.tiI
    (hΩ : IsOpen Ω) (φ : aep D Ω) (j : ℕ) :
    ‖toDomainL2 D Ω (((aep.crN)^[j]) φ : aeI D Ω)‖ =
      (eLpNorm ((D.laplacian)^[j] (φ : M → ℝ)) 2 g.e6).toReal := by
  rw [kSA hΩ.measurableSet, toL2_coe]
  change ‖(((aep.crN)^[j]) φ).memLp.toLp
    (((aep.crN)^[j]) φ)‖ = _
  rw [Lp.norm_def, eLpNorm_congr_ae (((aep.crN)^[j]) φ).memLp.coeFn_toLp]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards [] with x
  rw [aep.tiH]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
theorem aep.n7S
    (hn : 0 < n) (hΩ : IsOpen Ω) (hc : Ql (closure Ω))
    (φ : aep D Ω) (i : a5g D Ω) :
    (aWc D Ω hn hΩ hc).repr
        (toDomainL2 D Ω (φ.crN : aeI D Ω)) i =
      eigenvalue D Ω i * (aWc D Ω hn hΩ hc).repr
        (toDomainL2 D Ω (φ : aeI D Ω)) i := by
  have h := congrArg (fun f => (aWc D Ω hn hΩ hc).repr f i)
    (n7T hΩ φ)
  rw [jhX] at h
  have he := kL3 D Ω i
  have h' : (1 + eigenvalue D Ω i) * (aWc D Ω hn hΩ hc).repr
      (toDomainL2 D Ω (φ : aeI D Ω)) i = (aWc D Ω hn hΩ hc).repr
      (toDomainL2 D Ω (φ.fbU : aeI D Ω)) i := by
    rw [← h, ← mul_assoc, mul_comm (1 + eigenvalue D Ω i), he, one_mul]
  simp only [aep.crN, UniformSpace.Completion.coe_sub,
    map_sub, lp.coeFn_sub, Pi.sub_apply]
  linarith only [h']
theorem tiJ
    (hn : 0 < n) (hΩ : IsOpen Ω) (hc : Ql (closure Ω))
    (φ : aep D Ω) (t : ℝ≥0) :
    ‖bEY D Ω hn hΩ hc t (toDomainL2 D Ω (φ : aeI D Ω)) -
        toDomainL2 D Ω (φ : aeI D Ω)‖ ≤
      (t : ℝ) * ‖toDomainL2 D Ω (φ.crN : aeI D Ω)‖ := by
  let b := aWc D Ω hn hΩ hc
  let f := toDomainL2 D Ω (φ : aeI D Ω)
  let w := toDomainL2 D Ω (φ.crN : aeI D Ω)
  have hnorm : ‖b.repr (bEY D Ω hn hΩ hc t f - f)‖ ≤
      ‖(t : ℝ) • b.repr w‖ := by
    apply lp.norm_mono (by norm_num)
    intro i
    have apU := n7U D Ω hn hΩ hc i
    have hexp : Real.exp (-eigenvalue D Ω i * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr apU) t.coe_nonneg)
    have hbound : |Real.exp (-eigenvalue D Ω i * (t : ℝ)) - 1| ≤
        (t : ℝ) * eigenvalue D Ω i := by
      rw [abs_of_nonpos (sub_nonpos.mpr hexp)]
      have := Real.add_one_le_exp (-eigenvalue D Ω i * (t : ℝ))
      nlinarith
    have heq : b.repr (bEY D Ω hn hΩ hc t f) i =
        Real.exp (-eigenvalue D Ω i * (t : ℝ)) * b.repr f i :=
      Poincare.Analysis.Dirichlet.Spectral.eKb _ _ _ _ _
    simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, heq, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul]
    change |Real.exp (-eigenvalue D Ω i * (t : ℝ)) * b.repr f i - b.repr f i| ≤
      |(t : ℝ) * b.repr w i|
    rw [← sub_one_mul, abs_mul, show b.repr w i = eigenvalue D Ω i * b.repr f i
      from φ.n7S hn hΩ hc i, abs_mul, abs_mul,
      abs_of_nonneg t.coe_nonneg, abs_of_nonneg apU, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
  simpa only [b.repr.norm_map, norm_smul, Real.norm_of_nonneg t.coe_nonneg] using hnorm
theorem tiK
    (hn : 0 < n) (hΩ : IsOpen Ω) (hc : Ql (closure Ω))
    (φ : aep D Ω) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    a2F D Ω hn hΩ hc j t (toDomainL2 D Ω (φ : aeI D Ω)) =
      bEY D Ω hn hΩ hc t.toNNReal
        (toDomainL2 D Ω (((aep.crN)^[j]) φ : aeI D Ω)) := by
  have azW (k : ℕ) (i : a5g D Ω) :
      (aWc D Ω hn hΩ hc).repr
          (toDomainL2 D Ω (((aep.crN)^[k]) φ : aeI D Ω)) i =
        eigenvalue D Ω i ^ k * (aWc D Ω hn hΩ hc).repr
          (toDomainL2 D Ω (φ : aeI D Ω)) i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', aep.n7S hn hΩ hc, ih,
        pow_succ]
      ring
  apply (aWc D Ω hn hΩ hc).repr.injective
  ext i
  rw [eKc D Ω hn hΩ hc j ht]
  simp only [bEY, Poincare.Analysis.Dirichlet.Spectral.eKb,
    Real.coe_toNNReal _ ht.le, azW]
  change eigenvalue D Ω i ^ j * Real.exp (-eigenvalue D Ω i * t) * _ =
    Real.exp (-eigenvalue D Ω i * t) * (eigenvalue D Ω i ^ j * _)
  ring
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open PoincareMT
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Geometry.Riemannian.aIX
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem tn9
    (g : RiemannianMetric n M) {c : ℝ} (hc : 0 < c)
    {F : M → EuclideanSpace ℝ (Fin n)} (hF : ContMDiff (𝓡 n) (𝓡 n) ∞ F)
    (d7 : ∀ x (v w : TangentSpace (𝓡 n) x),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w) =
        c * g.inner x v w) :
    let J : M → EuclideanSpace ℝ (Fin n) := fun x => (Real.sqrt c)⁻¹ • F x
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ J ∧
      ∀ x (v w : TangentSpace (𝓡 n) x),
        g.inner x v w = inner ℝ (mfderiv (𝓡 n) (𝓡 n) J x v)
          (mfderiv (𝓡 n) (𝓡 n) J x w) := by
  let J : M → EuclideanSpace ℝ (Fin n) := fun x => (Real.sqrt c)⁻¹ • F x
  have hJ : ContMDiff (𝓡 n) (𝓡 n) ∞ J :=
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (Real.sqrt c)⁻¹)).smul hF
  have hdJ (x : M) : mfderiv (𝓡 n) (𝓡 n) J x =
      (Real.sqrt c)⁻¹ • mfderiv (𝓡 n) (𝓡 n) F x :=
    const_smul_mfderiv (hF.mdifferentiable (by simp) x) _
  have hm (x : M) (v w : TangentSpace (𝓡 n) x) :
      g.inner x v w = inner ℝ (mfderiv (𝓡 n) (𝓡 n) J x v)
        (mfderiv (𝓡 n) (𝓡 n) J x w) := by
    have hdv (a : TangentSpace (𝓡 n) x) :
        (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) J x a) =
          (Real.sqrt c)⁻¹ • (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) F x a) := by
      exact congrArg (fun L => (show EuclideanSpace ℝ (Fin n) from L a)) (hdJ x)
    have he := congrArg₂ (inner ℝ) (hdv v) (hdv w)
    rw [real_inner_smul_left, real_inner_smul_right, d7] at he
    have hs : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
    calc
      g.inner x v w = 1 * g.inner x v w := by ring
      _ = ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c) * g.inner x v w := by rw [hs]
      _ = (Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * (c * g.inner x v w)) := by ring
      _ = _ := he.symm
  refine ⟨Poincare.cd8 hJ ?_, hm⟩
  intro x
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) J x
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hne
    have hp := g.pos x v hne
    have hh := congrArg (fun a : EuclideanSpace ℝ (Fin n) => inner ℝ a a) hv
    have hzero : inner ℝ (L v) (L v) = 0 := hh.trans (by simp)
    have hz : g.inner x v v = 0 := (hm x v v).trans hzero
    linarith
  change Function.Bijective L
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
theorem toa
    {m : ℕ} {S : Type*} [Qc S]
    [Qe (Qa ℝ (Fin m)) S] [Qf (𝓡 m) ∞ S]
    {g : RiemannianMetric n M} (D : aO g)
    {c : ℝ} (hc : 0 < c)
    {F : M → Qa ℝ (Fin n)} (hF : Qk (𝓡 n) (𝓡 n) ∞ F)
    (d7 : ∀ x (v w : Qb (𝓡 n) x),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w) =
        c * g.inner x v w)
    {u : M → ℝ} (hu : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (aze : ∀ x (v w : Qb (𝓡 n) x), D.k8 u x v w = g.inner x v w)
    {b : S → M} (hb : Qk (𝓡 m) (𝓡 n) ∞ b)
    (tob : ∀ z, Function.Injective (mfderiv (𝓡 m) (𝓡 n) b z))
    (hunit : ∀ z, g.inner (b z) (D.gradient u (b z)) (D.gradient u (b z)) = 1) :
    ∃ f N : S → Qa ℝ (Fin n),
      (∀ z, f z = (Real.sqrt c)⁻¹ • F (b z)) ∧
      Qk (𝓡 m) (𝓡 n) ∞ f ∧ Qk (𝓡 m) (𝓡 n) ∞ N ∧
      (∀ z, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f z)) ∧
      (∀ z, ‖N z‖ = 1) ∧
      (∀ z, mfderiv (𝓡 m) (𝓡 n) N z = mfderiv (𝓡 m) (𝓡 n) f z) ∧
      ∀ z (v w : Qb (𝓡 m) z),
        g.inner (b z) (mfderiv (𝓡 m) (𝓡 n) b z v) (mfderiv (𝓡 m) (𝓡 n) b z w) =
          inner ℝ (mfderiv (𝓡 m) (𝓡 n) f z v) (mfderiv (𝓡 m) (𝓡 n) f z w) := by
  let J : M → Qa ℝ (Fin n) := fun x => (Real.sqrt c)⁻¹ • F x
  obtain ⟨hJ, gqa⟩ := tn9 g hc hF d7
  obtain ⟨N, hN, _, kTD, kTE⟩ :=
    toc D hJ gqa hu aze hb hunit
  refine ⟨J ∘ b, N, fun _ => rfl, hJ.contMDiff.comp hb, hN, ?_, kTD, kTE, ?_⟩
  · intro z
    rw [mfderiv_comp z (hJ.mdifferentiable (by simp) (b z)) (hb.mdifferentiable (by simp) z)]
    exact ((hJ (b z)).mfderivToContinuousLinearEquiv (by simp)).injective.comp (tob z)
  · intro z v w
    rw [mfderiv_comp z (hJ.mdifferentiable (by simp) (b z)) (hb.mdifferentiable (by simp) z)]
    exact gqa (b z) _ _
end Poincare.Geometry.Riemannian.aIX
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
open Poincare.Geometry.Manifold.ahV
variable {n : Nat} {M : Type*} [Qc M]
  [Qe (Qa Real (Fin (n + 1))) M]
  [Qf (𝓡 (n + 1)) ∞ M]
  {f : M -> Real} (hf : Qk (𝓡 (n + 1)) 𝓘(Real, Real) ∞ f)
  (U : Opens M) (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(Real, Real) f x ≠ 0)
  (c : Real)
private instance : Fact (Module.finrank Real (Qa Real (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem sW9
    (hcompact : Ql ((U : Set M) ∩ f ⁻¹' {c})) :
    CompactSpace (akZ f U c) := by
  constructor
  apply (bHy f U c).isCompact_iff.mpr
  rw [image_univ, emw]
  exact hcompact
theorem sXa
    (hcompact : IsCompact ((U : Set M) ∩ f ⁻¹' {c}))
    (p : akZ f U c) :
    letI := ahu hf U hreg n c
    CompactSpace (Poincare.atD (EuclideanSpace Real (Fin n)) p) := by
  let := ahu hf U hreg n c
  let : CompactSpace (akZ f U c) := sW9 U c hcompact
  exact isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [T3Space M] in
private theorem kKw
    (D : aO g) {f : M → ℝ} {x : M}
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (hreg : g.inner x (D.gradient f x) (D.gradient f x) ≠ 0) :
    Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (D.aBx f)) x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have oR := D.aH7 hf
  have hpair : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x :=
    oR.inner_bundle oR
  exact ((contDiffAt_inv ℝ hreg).contMDiffAt.comp x hpair).smul_section oR
private theorem jdS
    {X : (x : M) → Qb (𝓡 n) x} {U : Set M} (hU : IsOpen U)
    (hX : Qd (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1 (T% X) U)
    {α β : ℝ → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hαU : ∀ t ∈ Ioo a b, α t ∈ U)
    (hα : IsMIntegralCurveOn (I := 𝓡 n) α X (Ioo a b))
    (hβ : IsMIntegralCurveOn (I := 𝓡 n) β X (Ioo a b))
    (oC : α t₀ = β t₀) : EqOn α β (Ioo a b) := by
  let S := {t | α t = β t} ∩ Ioo a b
  suffices hsub : Ioo a b ⊆ S from fun t ht => (hsub ht).1
  apply isPreconnected_Ioo.subset_of_closure_inter_subset (s := Ioo a b) (u := S) _
    ⟨t₀, ⟨ht₀, ⟨oC, ht₀⟩⟩⟩
  · dsimp only [S]
    rw [inter_comm, ← Subtype.image_preimage_val, inter_comm, ← Subtype.image_preimage_val,
      image_subset_image_iff Subtype.val_injective, preimage_ofPred_eq]
    intro t ht
    rw [mem_preimage, ← closure_subtype] at ht
    revert ht t
    apply IsClosed.closure_subset (isClosed_eq _ _)
    · rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      apply ContinuousAt.comp _ continuousAt_subtype_val
      exact (hα.continuousWithinAt ht).continuousAt (Ioo_mem_nhds ht.1 ht.2)
    · rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      apply ContinuousAt.comp _ continuousAt_subtype_val
      exact (hβ.continuousWithinAt ht).continuousAt (Ioo_mem_nhds ht.1 ht.2)
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    have hmem := Ioo_mem_nhds ht.2.1 ht.2.2
    have heq := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (hX.contMDiffAt (hU.mem_nhds (hαU t ht.2)))
      (hα.isMIntegralCurveAt hmem) (hβ.isMIntegralCurveAt hmem) ht.1
    exact (heq.and hmem).mono (fun _ hs => hs)
end PoincareMT.aO
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private structure ckp (D : aO g) (f : M → ℝ)
    (U V : Set M) (l H a b : ℝ) (Φ : ℝ × M → M) : Prop where
  smooth : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ (Ioo a b ×ˢ V)
  initial : ∀ y ∈ V, Φ (0, y) = y
  stays : ∀ y ∈ V, ∀ t ∈ Ioo a b, Φ (t, y) ∈ U
  orbit : ∀ y ∈ V, IsMIntegralCurveOn (I := 𝓡 n) (fun t => Φ (t, y))
    (D.aBx f) (Ioo a b)
  level : ∀ y ∈ V, ∀ t ∈ Ico 0 b, f (Φ (t, y)) = f y + t
  expansion : ∀ y ∈ V, ∀ t ∈ Ico 0 b, ∀ v : Qb (𝓡 n) y,
    mvfderiv (𝓡 n) f y v = 0 →
      g.inner (Φ (t, y)) (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y v)
        (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y v) ≤
      g.inner y v v * Real.exp (2 * (H / l ^ 2) * t)
omit [T3Space M] in
private theorem ckp.mono
    {D : aO g} {f : M → ℝ} {U V W : Set M}
    {l H a b a' b' : ℝ} {Φ : ℝ × M → M}
    (h : ckp D f U V l H a b Φ) (hWV : W ⊆ V)
    (ha : a ≤ a') (hb : b' ≤ b) :
    ckp D f U W l H a' b' Φ := by
  have hsub : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Ioo ha hb
  exact ⟨h.smooth.mono (prod_mono hsub hWV), fun y hy => h.initial y (hWV hy),
    fun y hy t ht => h.stays y (hWV hy) t (hsub ht),
    fun y hy => (h.orbit y (hWV hy)).mono hsub,
    fun y hy t ht => h.level y (hWV hy) t ⟨ht.1, ht.2.trans_le hb⟩,
    fun y hy t ht => h.expansion y (hWV hy) t ⟨ht.1, ht.2.trans_le hb⟩⟩
omit [T3Space M] in
private theorem ckp.congr
    {D : aO g} {f : M → ℝ} {U V : Set M}
    {l H a b : ℝ} {Φ Ψ : ℝ × M → M}
    (hV : IsOpen V) (ha : a < 0) (hb : 0 < b)
    (h : ckp D f U V l H a b Φ)
    (he : EqOn Ψ Φ (Ioo a b ×ˢ V)) :
    ckp D f U V l H a b Ψ := by
  have hev {p : ℝ × M} (hp : p ∈ Ioo a b ×ˢ V) : Ψ =ᶠ[𝓝 p] Φ :=
    Filter.Eventually.mono ((isOpen_Ioo.prod hV).mem_nhds hp) fun z hz => he hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact ((h.smooth.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds hp)).congr_of_eventuallyEq
      (hev hp)).contMDiffWithinAt
  · intro y hy
    exact (he ⟨⟨ha, hb⟩, hy⟩).trans (h.initial y hy)
  · intro y hy t ht
    rw [he ⟨ht, hy⟩]
    exact h.stays y hy t ht
  · intro y hy t ht
    have het : (fun s => Ψ (s, y)) =ᶠ[𝓝 t] (fun s => Φ (s, y)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact he ⟨hs, hy⟩
    have hd := (h.orbit y hy).isMIntegralCurveAt (isOpen_Ioo.mem_nhds ht)
    have hd' := hd.hasMFDerivAt.congr_of_eventuallyEq het
    convert! hd'.hasMFDerivWithinAt using 1
    dsimp only
    rw [he (show (t, y) ∈ Ioo a b ×ˢ V from ⟨ht, hy⟩)]
  · intro y hy t ht
    rw [he ⟨⟨ha.trans_le ht.1, ht.2⟩, hy⟩]
    exact h.level y hy t ht
  · intro y hy t ht v hv
    have ht' : t ∈ Ioo a b := ⟨ha.trans_le ht.1, ht.2⟩
    have hey : (fun z => Ψ (t, z)) =ᶠ[𝓝 y] (fun z => Φ (t, z)) := by
      filter_upwards [hV.mem_nhds hy] with z hz
      exact he ⟨ht', hz⟩
    have hd := hey.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n)
    rw [hd, he ⟨ht', hy⟩]
    exact h.expansion y hy t ht v hv
end PoincareMT.aO
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem ckp.union
    {D : aO g} {f : M → ℝ} {U V W : Set M}
    {l H a b : ℝ} {Φ Ψ : ℝ × M → M}
    (hU : IsOpen U)
    (hX : Qd (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1 (T% (D.aBx f)) U)
    (hV : IsOpen V) (hW : IsOpen W) (ha : a < 0) (hb : 0 < b)
    (hΦ : ckp D f U V l H a b Φ)
    (hΨ : ckp D f U W l H a b Ψ) :
    ∃ Ξ : ℝ × M → M, ckp D f U (V ∪ W) l H a b Ξ := by
  classical
  have heq : ∀ y ∈ V ∩ W, EqOn (fun t => Φ (t, y)) (fun t => Ψ (t, y)) (Ioo a b) := by
    intro y hy
    exact jdS hU hX ⟨ha, hb⟩ (hΦ.stays y hy.1)
      (hΦ.orbit y hy.1) (hΨ.orbit y hy.2)
      ((hΦ.initial y hy.1).trans (hΨ.initial y hy.2).symm)
  let Ξ : ℝ × M → M := fun p => if p.2 ∈ V then Φ p else Ψ p
  have heΦ : EqOn Ξ Φ (Ioo a b ×ˢ V) := fun p hp => if_pos hp.2
  have heΨ : EqOn Ξ Ψ (Ioo a b ×ˢ W) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    by_cases hyV : y ∈ V
    · exact (if_pos hyV).trans (heq y ⟨hyV, hy⟩ ht)
    · exact if_neg hyV
  have hleft := hΦ.congr hV ha hb heΦ
  have hright := hΨ.congr hW ha hb heΨ
  refine ⟨Ξ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, y⟩ ⟨ht, hy | hy⟩
    · exact (hleft.smooth.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨ht, hy⟩)).contMDiffWithinAt
    · exact (hright.smooth.contMDiffAt ((isOpen_Ioo.prod hW).mem_nhds ⟨ht, hy⟩)).contMDiffWithinAt
  · intro y hy
    rcases hy with hy | hy
    · exact hleft.initial y hy
    · exact hright.initial y hy
  · intro y hy
    rcases hy with hy | hy
    · exact hleft.stays y hy
    · exact hright.stays y hy
  · intro y hy
    rcases hy with hy | hy
    · exact hleft.orbit y hy
    · exact hright.orbit y hy
  · intro y hy
    rcases hy with hy | hy
    · exact hleft.level y hy
    · exact hright.level y hy
  · intro y hy
    rcases hy with hy | hy
    · exact hleft.expansion y hy
    · exact hright.expansion y hy
private theorem jgU
    (D : aO g) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {l H : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (oR : ∀ y ∈ U, l ≤ g.cV y (D.gradient f y))
    (agQ : ∀ y ∈ U, ∀ v : Qb (𝓡 n) y,
      mvfderiv (𝓡 n) f y v = 0 → D.k8 f y v v ≤ H * g.inner y v v)
    {K : Set M} (hK : Ql K) (hKU : K ⊆ U) :
    ∃ (V : Set M) (δ : ℝ) (Φ : ℝ × M → M),
      IsOpen V ∧ K ⊆ V ∧ 0 < δ ∧ ckp D f U V l H (-δ) δ Φ := by
  have l7 (y : M) (hy : y ∈ U) :
      g.inner y (D.gradient f y) (D.gradient f y) ≠ 0 := by
    intro hz
    have hzero : g.cV y (D.gradient f y) = 0 := by
      simp only [RiemannianMetric.cV, hz, Real.sqrt_zero]
    linarith [oR y hy]
  have hX : Qd (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1
      (T% (D.aBx f)) U := by
    intro y hy
    exact ((kKw D (hf.contMDiffAt (hU.mem_nhds hy))
      (l7 y hy)).of_le (by simp)).contMDiffWithinAt
  let P : Set M → Prop := fun S =>
    ∃ (V : Set M) (δ : ℝ) (Φ : ℝ × M → M),
      IsOpen V ∧ S ⊆ V ∧ 0 < δ ∧ ckp D f U V l H (-δ) δ Φ
  change P K
  refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
  · refine ⟨∅, 1, Prod.snd, isOpen_empty, subset_rfl, zero_lt_one, ?_⟩
    exact ⟨fun _ hp => False.elim hp.2, fun _ hy => False.elim hy,
      fun _ hy => False.elim hy, fun _ hy => False.elim hy,
      fun _ hy => False.elim hy, fun _ hy => False.elim hy⟩
  · rintro S S' e9N ⟨V, δ, Φ, hV, hSV, hδ, hΦ⟩
    exact ⟨V, δ, Φ, hV, e9N.trans hSV, hδ, hΦ⟩
  · rintro S S' ⟨V, δ, Φ, hV, hSV, hδ, hΦ⟩ ⟨W, ε, Ψ, hW, eny, hε, hΨ⟩
    have hmin : 0 < min δ ε := lt_min hδ hε
    obtain ⟨Ξ, hΞ⟩ := ckp.union hU hX hV hW (by linarith) hmin
      (hΦ.mono Subset.rfl (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
      (hΨ.mono Subset.rfl (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
    exact ⟨V ∪ W, min δ ε, Ξ, hV.union hW, union_subset_union hSV eny, hmin, hΞ⟩
  · intro x hx
    obtain ⟨V, δ, Φ, hV, hxV, _, hδ, hs, hi, hd, he⟩ :=
      D.nSh hU hf hl hH oR agQ
        (hKU hx)
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), V, δ, Φ,
      hV, subset_rfl, hδ, hs, hi, ?_, ?_, ?_, ?_⟩
    · exact fun y hy => (hd y hy).1
    · exact fun y hy => (hd y hy).2
    · exact fun y hy t ht => (he y hy t ht).1
    · exact fun y hy t ht => (he y hy t ht).2
end PoincareMT.aO
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem ckp.tangent
    {D : aO g} {f : M → ℝ} {U V : Set M}
    {l H a b : ℝ} {Φ : ℝ × M → M}
    (hU : IsOpen U) (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hV : IsOpen V) (ha : a < 0) (hb : 0 < b)
    (h : ckp D f U V l H a b Φ)
    {y : M} (hy : y ∈ V) {t : ℝ} (ht : t ∈ Ico 0 b)
    (v : Qb (𝓡 n) y) (hv : mvfderiv (𝓡 n) f y v = 0) :
    mvfderiv (𝓡 n) f (Φ (t, y)) (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y v) = 0 := by
  have ht' : t ∈ Ioo a b := ⟨ha.trans_le ht.1, ht.2⟩
  have kKx : y ∈ U := by
    simpa only [h.initial y hy] using h.stays y hy 0 ⟨ha, hb⟩
  have hΦ := (h.smooth.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨ht', hy⟩)).comp y
    (contMDiffAt_const.prodMk contMDiffAt_id)
  have he : (fun z => f (Φ (t, z))) =ᶠ[𝓝 y] (fun z => f z + t) := by
    filter_upwards [hV.mem_nhds hy] with z hz
    exact h.level z hz t ht
  have hd := he.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))
  have hchain := mvfderiv_comp y
    ((hf.contMDiffAt (hU.mem_nhds (h.stays y hy t ht'))).mdifferentiableAt (by simp))
    (hΦ.mdifferentiableAt (by simp))
  have hadd := mvfderiv_fun_add
    ((hf.contMDiffAt (hU.mem_nhds kKx)).mdifferentiableAt (by simp))
    (mdifferentiableAt_const (c := t))
  have hdv := congrArg (fun L => L v) hd
  change mvfderiv (𝓡 n) (fun z => f (Φ (t, z))) y v =
    mvfderiv (𝓡 n) (fun z => f z + t) y v at hdv
  rw [hadd] at hdv
  simp only [mvfderiv_const, add_zero] at hdv
  exact (congrArg (fun L => L v) hchain).symm.trans (hdv.trans hv)
end PoincareMT.aO
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private theorem ckp.extend
    {D : aO g} {f : M → ℝ} {U V W : Set M}
    {l H s d δ τ : ℝ} {Φ Ψ : ℝ × M → M}
    (hU : IsOpen U) (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hX : Qd (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1 (T% (D.aBx f)) U)
    (hV : IsOpen V) (hW : IsOpen W) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hδ : 0 < δ) (hτ : 0 < τ) (cQ : d < τ)
    (hΦ : ckp D f U V l H (-δ) (s + δ) Φ)
    (hΨ : ckp D f U W l H (-τ) τ Ψ) :
    IsOpen (V ∩ (fun y => Φ (s, y)) ⁻¹' W) ∧
      ∃ ε > 0, ∃ Ξ : ℝ × M → M,
        ckp D f U (V ∩ (fun y => Φ (s, y)) ⁻¹' W)
          l H (-ε) (s + d + ε) Ξ := by
  classical
  let V' := V ∩ (fun y => Φ (s, y)) ⁻¹' W
  have hs' : s ∈ Ioo (-δ) (s + δ) := ⟨by linarith, by linarith⟩
  have hΦs (y : M) (hy : y ∈ V) :
      Qh (𝓡 n) (𝓡 n) ∞ (fun z => Φ (s, z)) y :=
    (hΦ.smooth.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨hs', hy⟩)).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have kKy : IsOpen V' := (show ContinuousOn (fun y => Φ (s, y)) V from
    fun y hy => (hΦs y hy).continuousAt.continuousWithinAt).isOpen_inter_preimage hV hW
  let ε := min δ (τ - d) / 2
  have hε : 0 < ε := half_pos (lt_min hδ (sub_pos.mpr cQ))
  have hεδ : ε < δ := (half_lt_self (lt_min hδ (sub_pos.mpr cQ))).trans_le (min_le_left _ _)
  have hετ : d + ε < τ := by
    have he : ε < τ - d :=
      (half_lt_self (lt_min hδ (sub_pos.mpr cQ))).trans_le (min_le_right _ _)
    linarith
  let η := min δ τ / 2
  have hη : 0 < η := half_pos (lt_min hδ hτ)
  have hηδ : η < δ := (half_lt_self (lt_min hδ hτ)).trans_le (min_le_left _ _)
  have hητ : η < τ := (half_lt_self (lt_min hδ hτ)).trans_le (min_le_right _ _)
  let Q : ℝ × M → M := fun p => Ψ (p.1 - s, Φ (s, p.2))
  have hQs (y : M) (hy : y ∈ V') : Q (s, y) = Φ (s, y) := by
    simpa only [Q, sub_self] using hΨ.initial _ hy.2
  have nSm (y : M) (hy : y ∈ V') :
      IsMIntegralCurveOn (I := 𝓡 n) (fun t => Q (t, y))
        (D.aBx f) {t | t - s ∈ Ioo (-τ) τ} := by
    simpa only [Q, Function.comp_def, sub_eq_add_neg] using (hΨ.orbit _ hy.2).comp_add (-s)
  have hQd (t : ℝ) (y : M) (hy : y ∈ V') (ht : t - s ∈ Ioo (-τ) τ) :
      Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Q (t, y) := by
    have kJ : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
        (fun p : ℝ × M => Φ (s, p.2)) (t, y) :=
      (hΦ.smooth.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨hs', hy.1⟩)).comp
        (t, y) (contMDiffAt_const.prodMk contMDiffAt_snd)
    have hpair : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun p : ℝ × M => (p.1 - s, Φ (s, p.2))) (t, y) :=
      (contMDiffAt_fst.sub contMDiffAt_const).prodMk kJ
    exact (hΨ.smooth.contMDiffAt ((isOpen_Ioo.prod hW).mem_nhds
      (show (t - s, Φ (s, y)) ∈ Ioo (-τ) τ ×ˢ W from ⟨ht, hy.2⟩))).comp (t, y) hpair
  have heq (y : M) (hy : y ∈ V') :
      EqOn (fun t => Φ (t, y)) (fun t => Q (t, y)) (Ioo (s - η) (s + η)) := by
    have hleft : Ioo (s - η) (s + η) ⊆ Ioo (-δ) (s + δ) := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    have hright : Ioo (s - η) (s + η) ⊆ {t | t - s ∈ Ioo (-τ) τ} := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    exact jdS hU hX ⟨by linarith, by linarith⟩
      (fun t ht => hΦ.stays y hy.1 t (hleft ht))
      ((hΦ.orbit y hy.1).mono hleft) ((nSm y hy).mono hright) (hQs y hy).symm
  let Ξ : ℝ × M → M := fun p => if p.1 ≤ s then Φ p else Q p
  have nSn : EqOn Ξ Φ (Ioo (-ε) (s + η) ×ˢ V') := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    by_cases hts : t ≤ s
    · exact if_pos hts
    · exact (if_neg hts).trans (heq y hy ⟨by linarith, ht.2⟩).symm
  have nSo : EqOn Ξ Q (Ioo (s - η) (s + d + ε) ×ˢ V') := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    by_cases hts : t ≤ s
    · exact (if_pos hts).trans (heq y hy ⟨ht.1, by linarith⟩)
    · exact if_neg hts
  refine ⟨kKy, ε, hε, Ξ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, y⟩ ⟨ht, hy⟩
    by_cases hts : t ≤ s
    · have hti : t ∈ Ioo (-δ) (s + δ) := ⟨by linarith [ht.1], by linarith⟩
      have he : Ξ =ᶠ[𝓝 (t, y)] Φ :=
        Filter.Eventually.mono ((isOpen_Ioo.prod kKy).mem_nhds
          (show (t, y) ∈ Ioo (-ε) (s + η) ×ˢ V' from ⟨⟨ht.1, by linarith⟩, hy⟩))
          fun p hp => nSn hp
      exact ((hΦ.smooth.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨hti, hy.1⟩)).congr_of_eventuallyEq
        he).contMDiffWithinAt
    · have hti : t - s ∈ Ioo (-τ) τ := ⟨by linarith, by linarith [ht.2]⟩
      have he : Ξ =ᶠ[𝓝 (t, y)] Q :=
        Filter.Eventually.mono ((isOpen_Ioo.prod kKy).mem_nhds
          (show (t, y) ∈ Ioo (s - η) (s + d + ε) ×ˢ V' from
            ⟨⟨by linarith, ht.2⟩, hy⟩)) fun p hp => nSo hp
      exact ((hQd t y hy hti).congr_of_eventuallyEq he).contMDiffWithinAt
  · intro y hy
    change (if (0 : ℝ) ≤ s then Φ (0, y) else Q (0, y)) = y
    rw [if_pos hs, hΦ.initial y hy.1]
  · intro y hy t ht
    by_cases hts : t ≤ s
    · change (if t ≤ s then Φ (t, y) else Q (t, y)) ∈ U
      rw [if_pos hts]
      exact hΦ.stays y hy.1 t ⟨by linarith [ht.1], by linarith⟩
    · change (if t ≤ s then Φ (t, y) else Q (t, y)) ∈ U
      rw [if_neg hts]
      exact hΨ.stays _ hy.2 (t - s) ⟨by linarith, by linarith [ht.2]⟩
  · intro y hy t ht
    by_cases hts : t ≤ s
    · have hti : t ∈ Ioo (-δ) (s + δ) := ⟨by linarith [ht.1], by linarith⟩
      have he : (fun r => Ξ (r, y)) =ᶠ[𝓝 t] (fun r => Φ (r, y)) := by
        filter_upwards [Ioo_mem_nhds ht.1 (show t < s + η by linarith)] with r hr
        exact nSn ⟨hr, hy⟩
      have hd' := ((hΦ.orbit y hy.1).isMIntegralCurveAt
        (isOpen_Ioo.mem_nhds hti)).hasMFDerivAt.congr_of_eventuallyEq he
      convert! hd'.hasMFDerivWithinAt using 1
      dsimp only
      rw [show Ξ (t, y) = Φ (t, y) from if_pos hts]
    · have hti : t - s ∈ Ioo (-τ) τ := ⟨by linarith, by linarith [ht.2]⟩
      have he : (fun r => Ξ (r, y)) =ᶠ[𝓝 t] (fun r => Q (r, y)) := by
        filter_upwards [Ioo_mem_nhds (show s - η < t by linarith) ht.2] with r hr
        exact nSo ⟨hr, hy⟩
      have hn : {r : ℝ | r - s ∈ Ioo (-τ) τ} ∈ 𝓝 t :=
        (isOpen_Ioo.preimage (continuous_id.sub continuous_const)).mem_nhds hti
      have hd' := ((nSm y hy).isMIntegralCurveAt hn).hasMFDerivAt.congr_of_eventuallyEq he
      convert! hd'.hasMFDerivWithinAt using 1
      dsimp only
      rw [show Ξ (t, y) = Q (t, y) from if_neg hts]
  · intro y hy t ht
    by_cases hts : t ≤ s
    · rw [show Ξ (t, y) = Φ (t, y) from if_pos hts]
      exact hΦ.level y hy.1 t ⟨ht.1, by linarith⟩
    · rw [show Ξ (t, y) = Ψ (t - s, Φ (s, y)) from if_neg hts,
        hΨ.level _ hy.2 (t - s) ⟨by linarith, by linarith [ht.2]⟩,
        hΦ.level y hy.1 s ⟨hs, by linarith⟩]
      ring
  · intro y hy t ht v hv
    by_cases hts : t ≤ s
    · have he : (fun z => Ξ (t, z)) = (fun z => Φ (t, z)) := by
        funext z
        exact if_pos hts
      rw [he, show Ξ (t, y) = Φ (t, y) from if_pos hts]
      exact hΦ.expansion y hy.1 t ⟨ht.1, by linarith⟩ v hv
    · have htime : t - s ∈ Ico 0 τ := ⟨by linarith, by linarith [ht.2]⟩
      have he : (fun z => Ξ (t, z)) = (fun z => Ψ (t - s, Φ (s, z))) := by
        funext z
        exact if_neg hts
      rw [he, show Ξ (t, y) = Ψ (t - s, Φ (s, y)) from if_neg hts]
      let w := mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (s, z)) y v
      have hw : mvfderiv (𝓡 n) f (Φ (s, y)) w = 0 :=
        hΦ.tangent hU hf hV (by linarith only [hδ]) (by linarith only [hs, hδ])
          hy.1 ⟨hs, by linarith only [hδ]⟩ v hv
      have hΨt : Qh (𝓡 n) (𝓡 n) ∞ (fun z => Ψ (t - s, z)) (Φ (s, y)) :=
        (hΨ.smooth.contMDiffAt ((isOpen_Ioo.prod hW).mem_nhds
          (show (t - s, Φ (s, y)) ∈ Ioo (-τ) τ ×ˢ W from
            ⟨⟨by linarith [htime.1], htime.2⟩, hy.2⟩))).comp (Φ (s, y))
          (contMDiffAt_const.prodMk contMDiffAt_id)
      have hdv := congrArg (fun L => L v) (mfderiv_comp y
        (hΨt.mdifferentiableAt (by simp)) ((hΦs y hy.1).mdifferentiableAt (by simp)))
      change mfderiv (𝓡 n) (𝓡 n) (fun z => Ψ (t - s, Φ (s, z))) y v =
        mfderiv (𝓡 n) (𝓡 n) (fun z => Ψ (t - s, z)) (Φ (s, y)) w at hdv
      rw [hdv]
      have hlast := hΨ.expansion _ hy.2 (t - s) htime w hw
      have fO := hΦ.expansion y hy.1 s ⟨hs, by linarith⟩ v hv
      apply hlast.trans
      calc
        g.inner (Φ (s, y)) w w * Real.exp (2 * (H / l ^ 2) * (t - s))
            ≤ (g.inner y v v * Real.exp (2 * (H / l ^ 2) * s)) *
              Real.exp (2 * (H / l ^ 2) * (t - s)) :=
          mul_le_mul_of_nonneg_right fO (Real.exp_pos _).le
        _ = g.inner y v v * Real.exp (2 * (H / l ^ 2) * t) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
end PoincareMT.aO
theorem PoincareMT.aO.nSp
    {n : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {l H : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (oR : ∀ y ∈ U, l ≤ g.cV y (D.gradient f y))
    (agQ : ∀ y ∈ U, ∀ v : Qb (𝓡 n) y,
      mvfderiv (𝓡 n) f y v = 0 → D.k8 f y v v ≤ H * g.inner y v v)
    {a b : ℝ} (sW : Ql {y | y ∈ U ∧ f y ∈ Icc a b})
    {K : Set M} (hK : Ql K) (hKU : K ⊆ U)
    {T : ℝ} (hT : 0 ≤ T)
    (jG : ∀ x ∈ K, a ≤ f x) (j4 : ∀ x ∈ K, f x + T ≤ b) :
    ∃ (V : Set M) (δ : ℝ) (Φ : ℝ × M → M),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ 0 < δ ∧
      Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ
        (Ioo (-δ) (T + δ) ×ˢ V) ∧
      (∀ y ∈ V, Φ (0, y) = y) ∧
      (∀ y ∈ V, (∀ t ∈ Ioo (-δ) (T + δ), Φ (t, y) ∈ U) ∧
        IsMIntegralCurveOn (I := 𝓡 n) (fun t => Φ (t, y))
          (D.aBx f) (Ioo (-δ) (T + δ))) ∧
      ∀ y ∈ V, ∀ t ∈ Icc 0 T,
        f (Φ (t, y)) = f y + t ∧
        ∀ v : Qb (𝓡 n) y, mvfderiv (𝓡 n) f y v = 0 →
          g.inner (Φ (t, y)) (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y v)
            (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y v) ≤
          g.inner y v v * Real.exp (2 * (H / l ^ 2) * t) := by
  let S : Set M := {y | y ∈ U ∧ f y ∈ Icc a b}
  obtain ⟨W, τ, Ψ, hW, hSW, hτ, hΨ⟩ :=
    jgU D hU hf hl hH oR agQ sW
      (show S ⊆ U from fun _ hy => hy.1)
  obtain ⟨V₀, δ₀, Φ₀, hV₀, g8y, hδ₀, hΦ₀⟩ :=
    jgU D hU hf hl hH oR agQ hK hKU
  have hX : Qd (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1
      (T% (D.aBx f)) U := by
    intro y hy
    have hr : g.inner y (D.gradient f y) (D.gradient f y) ≠ 0 := by
      intro hz
      have hn : g.cV y (D.gradient f y) = 0 := by
        simp only [RiemannianMetric.cV, hz, Real.sqrt_zero]
      linarith [oR y hy]
    exact ((kKw D (hf.contMDiffAt (hU.mem_nhds hy)) hr).of_le
      (by simp)).contMDiffWithinAt
  obtain ⟨N, hN⟩ := exists_nat_gt (T / τ)
  have hNp : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hT hτ.le) hN
  let d := T / N
  let s : ℕ → ℝ := fun i => i * d
  have hd : 0 ≤ d := div_nonneg hT hNp.le
  have cQ : d < τ := by
    apply (div_lt_iff₀ hNp).mpr
    have he := (div_lt_iff₀ hτ).mp hN
    nlinarith
  have hs0 : s 0 = 0 := by simp only [s, Nat.cast_zero, zero_mul]
  have hsN : s N = T := by dsimp only [s, d]; field_simp
  have agR (i : ℕ) : 0 ≤ s i := mul_nonneg (Nat.cast_nonneg _) hd
  have hsle (i : ℕ) (hi : i ≤ N) : s i ≤ T := by
    rw [← hsN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd
  have d3s (i : ℕ) : s (i + 1) = s i + d := by dsimp only [s]; push_cast; ring
  have d3t : ∀ i, i ≤ N →
      ∃ (V : Set M) (δ : ℝ) (Φ : ℝ × M → M),
        IsOpen V ∧ K ⊆ V ∧ 0 < δ ∧ ckp D f U V l H (-δ) (s i + δ) Φ := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨V₀, δ₀, Φ₀, hV₀, g8y, hδ₀, by simpa only [hs0, zero_add] using hΦ₀⟩
    | succ i ih =>
      intro hi
      obtain ⟨V, δ, Φ, hV, hKV, hδ, hΦ⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨hV', ε, hε, Ξ, hΞ⟩ :=
        hΦ.extend hU hf hX hV hW (agR i) hd hδ hτ cQ hΨ
      refine ⟨V ∩ (fun y => Φ (s i, y)) ⁻¹' W, ε, Ξ, hV', ?_, hε, ?_⟩
      · intro y hy
        refine ⟨hKV hy, hSW ?_⟩
        have hsi : s i ∈ Ico 0 (s i + δ) := ⟨agR i, by linarith⟩
        refine ⟨hΦ.stays y (hKV hy) (s i) ⟨by linarith [agR i], hsi.2⟩, ?_⟩
        rw [hΦ.level y (hKV hy) (s i) hsi]
        exact ⟨by linarith [jG y hy, agR i],
          by linarith [j4 y hy, hsle i (Nat.le_of_succ_le hi)]⟩
      · simpa only [d3s] using hΞ
  obtain ⟨V, δ, Φ, hV, hKV, hδ, hΦ⟩ := d3t N le_rfl
  rw [hsN] at hΦ
  refine ⟨V, δ, Φ, hV, hKV, ?_, hδ, hΦ.smooth, hΦ.initial, ?_, ?_⟩
  · intro y hy
    simpa only [hΦ.initial y hy] using hΦ.stays y hy 0 ⟨by linarith, by linarith⟩
  · exact fun y hy => ⟨hΦ.stays y hy, hΦ.orbit y hy⟩
  · intro y hy t ht
    have ht' : t ∈ Ico 0 (T + δ) := ⟨ht.1, by linarith [ht.2]⟩
    exact ⟨hΦ.level y hy t ht', hΦ.expansion y hy t ht'⟩
theorem PoincareMT.aO.jgV
    {n : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {l H : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (oR : ∀ y ∈ U, l ≤ g.cV y (D.gradient f y))
    (agQ : ∀ y ∈ U, ∀ v : Qb (𝓡 n) y,
      mvfderiv (𝓡 n) f y v = 0 → D.k8 f y v v ≤ H * g.inner y v v)
    {K S : Set M} (hK : Ql K) (hS : Ql S)
    (hKS : K ⊆ S) (hSU : S ⊆ U)
    {T : ℝ} (hT : 0 ≤ T)
    (adr : ∀ x ∈ K, ∀ y, g.edist x y ≤ ENNReal.ofReal (T / l) → y ∈ S) :
    ∃ (V : Set M) (δ : ℝ) (Φ : ℝ × M → M),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ 0 < δ ∧
      Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ
        (Ioo (-δ) (T + δ) ×ˢ V) ∧
      (∀ y ∈ V, Φ (0, y) = y) ∧
      (∀ y ∈ V, (∀ t ∈ Ioo (-δ) (T + δ), Φ (t, y) ∈ U) ∧
        IsMIntegralCurveOn (I := 𝓡 n) (fun t => Φ (t, y))
          (D.aBx f) (Ioo (-δ) (T + δ))) ∧
      ∀ y ∈ V, ∀ t ∈ Icc 0 T,
        f (Φ (t, y)) = f y + t ∧
        g.edist y (Φ (t, y)) ≤ ENNReal.ofReal (t / l) ∧
        ∀ v : Qb (𝓡 n) y, mvfderiv (𝓡 n) f y v = 0 →
          g.inner (Φ (t, y)) (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y v)
            (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y v) ≤
          g.inner y v v * Real.exp (2 * (H / l ^ 2) * t) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hKU : K ⊆ U := hKS.trans hSU
  obtain ⟨W, τ, Ψ, hW, hSW, hτ, hΨ⟩ :=
    jgU D hU hf hl hH oR agQ hS hSU
  obtain ⟨V₀, δ₀, Φ₀, hV₀, g8y, hδ₀, hΦ₀⟩ :=
    jgU D hU hf hl hH oR agQ hK hKU
  have hX : Qd (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1
      (T% (D.aBx f)) U := by
    intro y hy
    have hr : g.inner y (D.gradient f y) (D.gradient f y) ≠ 0 := by
      intro hz
      have hn : g.cV y (D.gradient f y) = 0 := by
        simp only [RiemannianMetric.cV, hz, Real.sqrt_zero]
      linarith [oR y hy]
    exact ((kKw D (hf.contMDiffAt (hU.mem_nhds hy)) hr).of_le
      (by simp)).contMDiffWithinAt
  obtain ⟨N, hN⟩ := exists_nat_gt (T / τ)
  have hNp : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hT hτ.le) hN
  let d := T / N
  let s : ℕ → ℝ := fun i => i * d
  have hd : 0 ≤ d := div_nonneg hT hNp.le
  have cQ : d < τ := by
    apply (div_lt_iff₀ hNp).mpr
    have he := (div_lt_iff₀ hτ).mp hN
    nlinarith
  have hs0 : s 0 = 0 := by simp only [s, Nat.cast_zero, zero_mul]
  have hsN : s N = T := by dsimp only [s, d]; field_simp
  have agR (i : ℕ) : 0 ≤ s i := mul_nonneg (Nat.cast_nonneg _) hd
  have hsle (i : ℕ) (hi : i ≤ N) : s i ≤ T := by
    rw [← hsN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd
  have d3s (i : ℕ) : s (i + 1) = s i + d := by dsimp only [s]; push_cast; ring
  have d3t : ∀ i, i ≤ N →
      ∃ (V : Set M) (δ : ℝ) (Φ : ℝ × M → M),
        IsOpen V ∧ K ⊆ V ∧ 0 < δ ∧ ckp D f U V l H (-δ) (s i + δ) Φ := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨V₀, δ₀, Φ₀, hV₀, g8y, hδ₀, by simpa only [hs0, zero_add] using hΦ₀⟩
    | succ i ih =>
      intro hi
      obtain ⟨V, δ, Φ, hV, hKV, hδ, hΦ⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨hV', ε, hε, Ξ, hΞ⟩ :=
        hΦ.extend hU hf hX hV hW (agR i) hd hδ hτ cQ hΨ
      refine ⟨V ∩ (fun y => Φ (s i, y)) ⁻¹' W, ε, Ξ, hV', ?_, hε, ?_⟩
      · intro y hy
        refine ⟨hKV hy, hSW ?_⟩
        have aak : Qd 𝓘(ℝ, ℝ) (𝓡 n) ∞
            (fun t => Φ (t, y)) (Ioo (-δ) (s i + δ)) := by
          apply hΦ.smooth.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
          exact fun t ht => ⟨ht, hKV hy⟩
        have hdist := D.gmk isOpen_Ioo aak
          (hΦ.orbit y (hKV hy)) hl (agR i)
          (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          (fun t ht => oR _ (hΦ.stays y (hKV hy) t ht))
        rw [hΦ.initial y (hKV hy), sub_zero] at hdist
        exact adr y hy _ (hdist.trans (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (hsle i (Nat.le_of_succ_le hi)) hl.le)))
      · simpa only [d3s] using hΞ
  obtain ⟨V, δ, Φ, hV, hKV, hδ, hΦ⟩ := d3t N le_rfl
  rw [hsN] at hΦ
  refine ⟨V, δ, Φ, hV, hKV, ?_, hδ, hΦ.smooth, hΦ.initial, ?_, ?_⟩
  · intro y hy
    simpa only [hΦ.initial y hy] using hΦ.stays y hy 0 ⟨by linarith, by linarith⟩
  · exact fun y hy => ⟨hΦ.stays y hy, hΦ.orbit y hy⟩
  · intro y hy t ht
    have ht' : t ∈ Ico 0 (T + δ) := ⟨ht.1, by linarith [ht.2]⟩
    refine ⟨hΦ.level y hy t ht', ?_, hΦ.expansion y hy t ht'⟩
    have aak : Qd 𝓘(ℝ, ℝ) (𝓡 n) ∞
        (fun s => Φ (s, y)) (Ioo (-δ) (T + δ)) :=
      hΦ.smooth.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        (fun s hs => ⟨hs, hy⟩)
    have hdist := D.gmk isOpen_Ioo aak
      (hΦ.orbit y hy) hl ht.1
      (fun s (hs : s ∈ Icc 0 t) => ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)
      (fun s hs => oR _ (hΦ.stays y hy s hs))
    simpa only [hΦ.initial y hy, sub_zero] using hdist
theorem PoincareMT.aO.nSl
    {n : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {l H : ℝ} (hl : 0 < l) (hH : 0 ≤ H)
    (oR : ∀ y ∈ U, l ≤ g.cV y (D.gradient f y))
    (agQ : ∀ y ∈ U, ∀ v : Qb (𝓡 n) y,
      mvfderiv (𝓡 n) f y v = 0 → D.k8 f y v v ≤ H * g.inner y v v)
    (hcomplete : PoincareMT.mC g) (p : M)
    {r R T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) (aMU : r + T / l ≤ R)
    (hball : {y | g.edist p y ≤ ENNReal.ofReal R} ⊆ U) :
    ∃ (V : Set M) (δ : ℝ) (Φ : ℝ × M → M),
      IsOpen V ∧ {y | g.edist p y ≤ ENNReal.ofReal r} ⊆ V ∧ V ⊆ U ∧ 0 < δ ∧
      Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ
        (Ioo (-δ) (T + δ) ×ˢ V) ∧
      (∀ y ∈ V, Φ (0, y) = y) ∧
      (∀ y ∈ V, (∀ t ∈ Ioo (-δ) (T + δ), Φ (t, y) ∈ U) ∧
        IsMIntegralCurveOn (I := 𝓡 n) (fun t => Φ (t, y))
          (D.aBx f) (Ioo (-δ) (T + δ))) ∧
      ∀ y ∈ V, ∀ t ∈ Icc 0 T,
        f (Φ (t, y)) = f y + t ∧
        ∀ v : Qb (𝓡 n) y, mvfderiv (𝓡 n) f y v = 0 →
          g.inner (Φ (t, y)) (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y v)
            (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y v) ≤
          g.inner y v v * Real.exp (2 * (H / l ^ 2) * t) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hrR : r ≤ R := by linarith [div_nonneg hT hl.le]
  obtain ⟨V, δ, Φ, hV, hKV, hVU, hδ, hs, hi, ho, hb⟩ :=
    D.jgV hU hf hl hH
      oR agQ (g.aEl hcomplete p r)
      (g.aEl hcomplete p R)
      (fun y hy => hy.trans (ENNReal.ofReal_le_ofReal hrR)) hball hT (by
        intro x hx y hy
        have htri : g.edist p y ≤ g.edist p x + g.edist x y :=
          Manifold.riemannianEDist_triangle
        apply (htri.trans (add_le_add hx hy)).trans
        rw [← ENNReal.ofReal_add hr (div_nonneg hT hl.le)]
        exact ENNReal.ofReal_le_ofReal aMU)
  exact ⟨V, δ, Φ, hV, hKV, hVU, hδ, hs, hi, ho,
    fun y hy t ht => ⟨(hb y hy t ht).1, (hb y hy t ht).2.2⟩⟩
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
namespace PoincareMT.aO
theorem kKu
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {l : ℝ} (hl : 0 < l) (oR : ∀ y ∈ U, l ≤ g.cV y (D.gradient f y)) :
    Qd (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (D.aBx f)) U := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro y hy
  have hgr := D.aH7 (hf.contMDiffAt (hU.mem_nhds hy))
  have hpair : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun z => g.inner z (D.gradient f z) (D.gradient f z)) y := hgr.inner_bundle hgr
  have hnonzero : g.inner y (D.gradient f y) (D.gradient f y) ≠ 0 := by
    change ⟪D.gradient f y, D.gradient f y⟫_ℝ ≠ 0
    rw [real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖D.gradient f y‖ := hl.trans_le (oR y hy)
    exact pow_ne_zero 2 hpos.ne'
  exact (((contDiffAt_inv ℝ hnonzero).contMDiffAt.comp y hpair).smul_section hgr).contMDiffWithinAt
theorem kKA
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (f h : M → ℝ) (y : M) {l c : ℝ} (hl : 0 < l) (hc : 0 < c)
    (oR : l ≤ g.cV y (D.gradient h y))
    (hunit : g.cV y (D.gradient h y) ≤ 1)
    (hpair : g.inner y (D.gradient f y) (D.gradient h y) ≤ -c) :
    mvfderiv (𝓡 n) f y (D.aBx h y) ≤ -c := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hnorm : 0 < ‖D.gradient h y‖ := hl.trans_le oR
  have a3U : ‖D.gradient h y‖ ≤ 1 := hunit
  have hq : g.inner y (D.gradient h y) (D.gradient h y) = ‖D.gradient h y‖ ^ 2 := by
    change ⟪D.gradient h y, D.gradient h y⟫_ℝ = _
    exact real_inner_self_eq_norm_sq _
  rw [aBx, map_smul, smul_eq_mul, ← D.aha, hq,
    mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ (sq_pos_of_pos hnorm)).mpr
  have hqle : ‖D.gradient h y‖ ^ 2 ≤ 1 := by nlinarith
  nlinarith
end PoincareMT.aO
end
end
section
noncomputable section
open PoincareMT
open scoped ContDiff Manifold Bundle Topology InnerProductSpace
namespace Poincare.Geometry.Riemannian.akh
private abbrev E (n : ℕ) := Qa ℝ (Fin (n + 1))
private def bBS {n : ℕ} (p : ajl n) :
    Qb (𝓡 n) p →L[ℝ] E n :=
  mfderiv (𝓡 n) (𝓡 (n + 1)) ((↑) : ajl n → E n) p
private theorem jfN {n : ℕ} (p : ajl n) :
    (bBS p).range = (ℝ ∙ (p : E n))ᗮ := by
  let : Fact (Module.finrank ℝ (E n) = n + 1) := ⟨by simp [E]⟩
  exact range_mvfderiv_subtypeVal p
private theorem kIu {n : ℕ} (p : ajl n) :
    Function.Injective (bBS p) := by
  let : Fact (Module.finrank ℝ (E n) = n + 1) := ⟨by simp [E]⟩
  exact injective_mvfderiv_subtypeVal_sphere p
private def kIv {n : ℕ} (p : ajl n) :
    Qb (𝓡 n) p ≃L[ℝ] (ℝ ∙ (p : E n))ᗮ := by
  let : FiniteDimensional ℝ (Qb (𝓡 n) p) := by
    unfold TangentSpace
    infer_instance
  let L := (bBS p).toLinearMap
  have hmem (v : Qb (𝓡 n) p) : L v ∈ (ℝ ∙ (p : E n))ᗮ := by
    rw [← jfN]
    exact ⟨v, rfl⟩
  let T := L.codRestrict (ℝ ∙ (p : E n))ᗮ hmem
  have hbij : Function.Bijective T := by
    constructor
    · intro u v huv
      exact kIu p (congrArg Subtype.val huv)
    · rintro ⟨v, hv⟩
      rw [← jfN] at hv
      obtain ⟨w, hw⟩ := hv
      exact ⟨w, Subtype.ext hw⟩
  exact (LinearEquiv.ofBijective T hbij).toContinuousLinearEquiv
private theorem jfO {n : ℕ} (p : ajl n) : ‖(p : E n)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using p.property
private theorem kIw {n : ℕ} (p : ajl n) :
    inner ℝ (p : E n) (p : E n) = 1 := by
  rw [real_inner_self_eq_norm_sq, jfO, one_pow]
private theorem jfP {n : ℕ} (p : ajl n)
    (v : Qb (𝓡 n) p) :
    inner ℝ (p : E n) (bBS p v) = 0 := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  rw [← jfN]
  exact ⟨v, rfl⟩
private theorem nPT {n : ℕ} (p : ajl n)
    (v : Qb (𝓡 n) p) :
    inner ℝ (bBS p v) (p : E n) = 0 := by
  rw [real_inner_comm (p : E n) (bBS p v)]
  exact jfP p v
theorem sBS {n : ℕ} (p q : ajl n)
    (A : Qb (𝓡 n) p ≃L[ℝ] Qb (𝓡 n) q)
    (hA : ∀ u v, (ady n).inner q (A u) (A v) =
      (ady n).inner p u v) :
    ∃ L : E n ≃ₗᵢ[ℝ] E n, L (p : E n) = (q : E n) ∧
      ∀ v, L (mfderiv (𝓡 n) (𝓡 (n + 1)) ((↑) : ajl n → E n) p v) =
        mfderiv (𝓡 n) (𝓡 (n + 1)) ((↑) : ajl n → E n) q (A v) := by
  let P : E n →L[ℝ] Qb (𝓡 n) p :=
    (kIv p).symm.toContinuousLinearMap.comp
      (ℝ ∙ (p : E n))ᗮ.orthogonalProjectionOnto
  have hP (x : E n) : bBS p (P x) =
      ((ℝ ∙ (p : E n))ᗮ.orthogonalProjectionOnto x : E n) := by
    change (kIv p ((kIv p).symm
      ((ℝ ∙ (p : E n))ᗮ.orthogonalProjectionOnto x)) : E n) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hsplit (x : E n) : inner ℝ (p : E n) x • (p : E n) +
      bBS p (P x) = x := by
    rw [hP, ← Submodule.starProjection_unit_singleton ℝ (jfO p)]
    exact (ℝ ∙ (p : E n)).starProjection_add_starProjection_orthogonal x
  let T : E n →ₗ[ℝ] E n :=
    (innerSL ℝ (p : E n)).toLinearMap.smulRight (q : E n) +
      (bBS q).toLinearMap.comp (A.toLinearMap.comp P.toLinearMap)
  have hT (x : E n) : T x = inner ℝ (p : E n) x • (q : E n) +
      bBS q (A (P x)) := rfl
  have kIx (x y : E n) : inner ℝ (T x) (T y) = inner ℝ x y := by
    have hxy : inner ℝ x y = inner ℝ (p : E n) x * inner ℝ (p : E n) y +
        inner ℝ (bBS p (P x)) (bBS p (P y)) := by
      conv_lhs => rw [← hsplit x, ← hsplit y]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, kIw, jfP,
        nPT, mul_one, mul_zero, add_zero]
      ring
    rw [hT, hT, hxy]
    have hAt := hA (P x) (P y)
    change inner ℝ (bBS q (A (P x)))
        (bBS q (A (P y))) =
      inner ℝ (bBS p (P x)) (bBS p (P y)) at hAt
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, kIw, jfP,
      nPT, mul_one, mul_zero, add_zero, hAt]
    ring
  let Li := T.isometryOfInner kIx
  have hsurj : Function.Surjective Li :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp Li.injective
  let L := LinearIsometryEquiv.ofSurjective Li hsurj
  have hLp : L (p : E n) = (q : E n) := by
    change T (p : E n) = (q : E n)
    rw [hT, kIw]
    have hPp : P (p : E n) = 0 := by
      simp [P, Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
    rw [hPp, map_zero, map_zero, one_smul, add_zero]
  refine ⟨L, hLp, ?_⟩
  intro v
  have hPv : P (bBS p v) = v := by
    apply kIu p
    rw [hP]
    exact congrArg Subtype.val
      ((ℝ ∙ (p : E n))ᗮ.orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨bBS p v, by
          rw [← jfN]; exact ⟨v, rfl⟩⟩)
  change T (bBS p v) = _
  rw [hT, jfP, zero_smul, zero_add, hPv]
  rfl
def av0 {n : ℕ} (L : E n ≃ₗᵢ[ℝ] E n) :
    Qs (𝓡 n) (𝓡 n) (ajl n) (ajl n) ∞ := by
  let : Fact (Module.finrank ℝ (E n) = n + 1) := ⟨by simp [E]⟩
  have hL (p : ajl n) : L (p : E n) ∈ ajl n := by
    simpa only [Metric.mem_sphere, dist_zero_right, L.norm_map] using jfO p
  have hLi (p : ajl n) : L.symm (p : E n) ∈ ajl n := by
    simpa only [Metric.mem_sphere, dist_zero_right, L.symm.norm_map] using jfO p
  exact {
    toEquiv := {
      toFun := fun p => ⟨L (p : E n), hL p⟩
      invFun := fun p => ⟨L.symm (p : E n), hLi p⟩
      left_inv := fun p => Subtype.ext (L.symm_apply_apply (p : E n))
      right_inv := fun p => Subtype.ext (L.apply_symm_apply (p : E n)) }
    contMDiff_toFun :=
      (L.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere hL
    contMDiff_invFun :=
      (L.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
        contMDiff_coe_sphere).codRestrict_sphere hLi }
@[simp] theorem aeWY {n : ℕ} (L : E n ≃ₗᵢ[ℝ] E n) (x : ajl n) :
    (av0 L x : E n) = L (x : E n) := rfl
private theorem kIy {n : ℕ} (L : E n ≃ₗᵢ[ℝ] E n) (x : ajl n)
    (v : Qb (𝓡 n) x) :
    bBS (av0 L x) (mfderiv (𝓡 n) (𝓡 n) (av0 L) x v) =
      L (bBS x v) := by
  let : Fact (Module.finrank ℝ (E n) = n + 1) := ⟨by simp [E]⟩
  let ι : ajl n → E n := (↑)
  have hι : Qk (𝓡 n) (𝓡 (n + 1)) ∞ ι := contMDiff_coe_sphere
  have hL : Qk (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ L :=
    L.toContinuousLinearEquiv.contDiff.contMDiff
  have hcomp := mfderiv_comp x
    (hι.contMDiffAt.mdifferentiableAt (by simp))
    ((av0 L).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  have heq : ι ∘ av0 L = L ∘ ι := rfl
  rw [heq, mfderiv_comp x (hL.contMDiffAt.mdifferentiableAt (by simp))
    (hι.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at hcomp
  have hder : fderiv ℝ L (x : E n) = L.toContinuousLinearEquiv.toContinuousLinearMap :=
    L.toContinuousLinearEquiv.fderiv
  rw [hder] at hcomp
  exact (congrArg (fun T => T v) hcomp).symm
theorem fDf {n : ℕ} (L : E n ≃ₗᵢ[ℝ] E n) (x : ajl n)
    (u v : Qb (𝓡 n) x) :
    (ady n).inner (av0 L x)
      (mfderiv (𝓡 n) (𝓡 n) (av0 L) x u)
      (mfderiv (𝓡 n) (𝓡 n) (av0 L) x v) =
        (ady n).inner x u v := by
  change inner ℝ
    (bBS (av0 L x) (mfderiv (𝓡 n) (𝓡 n) (av0 L) x u))
    (bBS (av0 L x) (mfderiv (𝓡 n) (𝓡 n) (av0 L) x v)) =
      inner ℝ (bBS x u) (bBS x v)
  rw [kIy, kIy, L.inner_map_map]
theorem jfH {n : ℕ} (x y : ajl n)
    (A : Qb (𝓡 n) x ≃L[ℝ] Qb (𝓡 n) y)
    (hA : ∀ u v, (ady n).inner y (A u) (A v) =
      (ady n).inner x u v) :
    ∃ L : Qa ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ]
        Qa ℝ (Fin (n + 1)),
      av0 L x = y ∧
      ∀ v, mfderiv (𝓡 n) (𝓡 n) (av0 L) x v = A v := by
  obtain ⟨L, hLx, hLA⟩ := sBS x y A hA
  have hpos : av0 L x = y := Subtype.ext hLx
  refine ⟨L, hpos, ?_⟩
  intro v
  have he := kIy L x v
  change ∀ v, L (bBS x v) = bBS y (A v) at hLA
  rw [hLA] at he
  erw [hpos] at he
  exact kIu y he
end Poincare.Geometry.Riemannian.akh
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.akh
open aOe ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sBd
    (D : aO g) {q : ℝ → M} {I : Set ℝ} {b : ℝ}
    (hb : 0 < b) (hI : IsOpen I)
    (hq : Qd 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I) (hsub : Icc 0 b ⊆ I)
    (V J : (t : ℝ) → Qb (𝓡 n) (q t))
    (hV : ∀ t ∈ I, Qj ℝ ∞ (af5 q (q t) V) t)
    (aum : ∀ t ∈ Icc 0 b, afs g q V 1 t = 0)
    (hunit : g.inner (q 0) (V 0) (V 0) = 1)
    (hJ : ∀ t ∈ I, Qj ℝ ∞ (af5 q (q t) J) t)
    (hjac : ∀ t ∈ Icc 0 b,
      afs g q (afs g q J 1) 1 t =
        -D.curvature (q t) (J t) (V t) (V t))
    (hsec : ∀ t ∈ Icc 0 b, ∀ u v : Qb (𝓡 n) (q t),
      g.inner (q t) u u * g.inner (q t) v v - (g.inner (q t) u v) ^ 2 ≠ 0 →
        D.oH (q t) u v = 1)
    (hJ0 : J 0 = 0)
    (hnormal : g.inner (q 0) (afs g q J 1 0) (V 0) = 0) :
    ∃ P : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n),
      P 0 = ContinuousLinearMap.id ℝ _ ∧
      (∀ t ∈ Icc 0 b, (P t).IsInvertible) ∧
      (∀ t ∈ Icc 0 b, ∀ u v,
        g.inner (q t) (P t u) (P t v) = g.inner (q 0) u v) ∧
      (∀ t ∈ Icc 0 b, J t = Real.sin t • P t (afs g q J 1 0)) ∧
      ∀ t ∈ Icc 0 b, afs g q J 1 t =
        Real.cos t • P t (afs g q J 1 0) := by
  obtain ⟨P, hP0, hPi, hP, hpair⟩ := jfF g hb hI hq hsub
  have hqt (t : ℝ) (ht : t ∈ I) := hq.contMDiffAt (hI.mem_nhds ht)
  have sBv (t : ℝ) (ht : t ∈ Icc 0 b) : (P t).inverse (V t) = V 0 := by
    have hd (s : ℝ) (hs : s ∈ Icc 0 b) :
        HasDerivWithinAt (fun r => (P r).inverse (V r)) 0 (Icc 0 b) s := by
      have h := bZL g hb hs hPi (hqt s (hsub hs))
        (hP s hs) ((hV s (hsub hs)).differentiableAt (by simp))
      simpa only [aum s hs, map_zero] using h.hasDerivWithinAt
    have hc := constant_of_derivWithin_zero (fun s hs => (hd s hs).differentiableWithinAt)
      (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).derivWithin
        (uniqueDiffOn_Icc hb s ⟨hs.1, hs.2.le⟩)) t ht
    simpa only [hP0, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply] using hc
  have hPV (t : ℝ) (ht : t ∈ Icc 0 b) : P t (V 0) = V t := by
    rw [← sBv t ht, (hPi t ht).self_apply_inverse]
  let A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    ContinuousLinearMap.id ℝ _ - (g.inner (q 0) (V 0)).smulRight (V 0)
  have hA (t : ℝ) (ht : t ∈ Icc 0 b) (u : Qa ℝ (Fin n)) :
      (P t).inverse (D.curvature (q t) (P t u) (V t) (V t)) = A u := by
    have hr := D.sBe (q t) 1 (hsec t ht) (V t) (P t u)
    change D.curvature (q t) (P t u) (V t) (V t) = _ at hr
    rw [hr, one_smul, ← hPV t ht, hpair t ht, hpair t ht, hunit, one_smul,
      map_sub, map_smul, (hPi t ht).inverse_apply_self, (hPi t ht).inverse_apply_self]
    dsimp only [A]
    rw [g.symm (q 0) u (V 0)]
    rfl
  let y := fun t => (P t).inverse (J t)
  let v := fun t => (P t).inverse (afs g q J 1 t)
  have adR : Poincare.ODE.Jacobi.aWV (fun _ => A) 0 b y v := by
    constructor
    · intro t ht
      exact (bZL g hb ht hPi (hqt t (hsub ht))
        (hP t ht) ((hJ t (hsub ht)).differentiableAt (by simp))).hasDerivWithinAt
    · intro t ht
      have hDJ := djR g hI hq hJ (hsub ht) (mem_extChartAt_source _)
      have hd := bZL g hb ht hPi (hqt t (hsub ht))
        (hP t ht) (hDJ.differentiableAt (by simp))
      rw [hjac t ht, map_neg] at hd
      have heq := hA t ht ((P t).inverse (J t))
      rw [(hPi t ht).self_apply_inverse] at heq
      rw [heq] at hd
      exact hd.hasDerivWithinAt
  let w := afs g q J 1 0
  have hw : A w = (1 : ℝ) ^ 2 • w := by
    have hn : g.inner (q 0) (V 0) w = 0 := (g.symm _ _ _).trans hnormal
    change w - g.inner (q 0) (V 0) w • V 0 = (1 : ℝ) ^ 2 • w
    rw [hn]
    simp
  have oA (t : ℝ) (ht : t ∈ Icc 0 b) :
      y t = Real.sin t • w ∧ v t = Real.cos t • w := by
    have h := adR.sBb (c := 1) (by norm_num) (w₀ := 0) (by simp) hw
      (by simp [y, hJ0]) (by simp [v, w, hP0]) ht
    simpa using h
  refine ⟨P, hP0, hPi, hpair, ?_, ?_⟩
  · intro t ht
    have h := congrArg (P t) (oA t ht).1
    simpa only [y, (hPi t ht).self_apply_inverse, map_smul] using h
  · intro t ht
    have h := congrArg (P t) (oA t ht).2
    simpa only [v, (hPi t ht).self_apply_inverse, map_smul] using h
end PoincareMT.akh
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace Poincare.Geometry.Riemannian.akh
variable {n : ℕ}
private theorem cOj (x : ajl n) :
    ‖(x : Qa ℝ (Fin (n + 1)))‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property
private theorem g7A (x y : ajl n) :
    InnerProductGeometry.angle (x : Qa ℝ (Fin (n + 1))) y =
      Real.arccos (1 - dist x y ^ 2 / 2) := by
  rw [InnerProductGeometry.angle, cOj, cOj]
  simp only [one_mul, div_one]
  congr 1
  have hsq : dist x y ^ 2 = 2 - 2 * inner ℝ
      (x : Qa ℝ (Fin (n + 1))) y := by
    simp only [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, cOj]
    ring
  linarith
private theorem nPC
    (γ : ℝ → ajl n) (hγ : Qk 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) (a b : ℝ) :
    (ady n).pathELength γ a b =
      ∫⁻ t in Icc a b, ‖deriv (fun s => (γ s : Qa ℝ (Fin (n + 1)))) t‖ₑ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : ajl n → Type _) :=
    ⟨(ady n).toRiemannianMetric⟩
  unfold RiemannianMetric.pathELength
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr
  intro t
  have hchain := mfderiv_comp t
    (contMDiff_coe_sphere.mdifferentiable one_ne_zero (γ t))
    (hγ.mdifferentiable one_ne_zero t)
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Qa ℝ (Fin (n + 1)))
      (fun s => (γ s : Qa ℝ (Fin (n + 1)))) t 1 =
      deriv (fun s => (γ s : Qa ℝ (Fin (n + 1)))) t := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [← hd]
  rw [show (fun s => (γ s : EuclideanSpace ℝ (Fin (n + 1)))) =
    (((↑) : ajl n → EuclideanSpace ℝ (Fin (n + 1))) ∘ γ) from rfl]
  rw [hchain]
  simp only [enorm_eq_nnnorm, ENNReal.coe_inj]
  apply NNReal.eq
  simp only [coe_nnnorm, ContinuousLinearMap.comp_apply]
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  rfl
private theorem sBf
    (γ : ℝ → ajl n) (hγ : Qk 𝓘(ℝ, ℝ) (𝓡 n) 1 γ)
    {a b : ℝ} (hab : a ≤ b) :
    edist (γ a) (γ b) ≤ (ady n).pathELength γ a b := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have hη : Qg ℝ 1 (fun s => (γ s : Qa ℝ (Fin (n + 1)))) :=
    contMDiff_iff_contDiff.mp (contMDiff_coe_sphere.comp hγ)
  rw [nPC γ hγ]
  simpa only [Subtype.edist_eq, edist_comm (γ a : EuclideanSpace ℝ (Fin (n + 1))),
    edist_eq_enorm_sub] using
    enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hη.contDiffOn hab
private theorem sBg (x y : ajl n) :
    InnerProductGeometry.angle (x : Qa ℝ (Fin (n + 1))) y =
      2 * Real.arcsin (dist x y / 2) := by
  have htwo : dist x y ≤ 2 := by
    calc
      dist x y ≤ ‖(x : Qa ℝ (Fin (n + 1)))‖ + ‖(y : Qa ℝ (Fin (n + 1)))‖ :=
        dist_le_norm_add_norm (x : Qa ℝ (Fin (n + 1))) y
      _ = 2 := by rw [cOj, cOj]; norm_num
  have nW : -(1 : ℝ) ≤ dist x y / 2 := by linarith [dist_nonneg (x := x) (y := y)]
  have tW : dist x y / 2 ≤ 1 := by linarith
  have hcos : Real.cos (2 * Real.arcsin (dist x y / 2)) = 1 - dist x y ^ 2 / 2 := by
    rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (Real.arcsin (dist x y / 2)),
      Real.sin_arcsin nW tW]
    ring
  rw [g7A, ← hcos]
  apply Real.arccos_cos
  · exact mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr (div_nonneg dist_nonneg (by norm_num)))
  · linarith [Real.arcsin_le_pi_div_two (dist x y / 2)]
private theorem sBh {c : ℝ} (hc : 1 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ajl n, dist x y < δ →
      InnerProductGeometry.angle (x : Qa ℝ (Fin (n + 1))) y ≤ c * dist x y := by
  let f := fun s : ℝ => 2 * Real.arcsin (s / 2)
  have hd : Qi f 1 0 := by
    have h0 : Qi Real.arcsin 1 (id (0 : ℝ) / 2) := by
      simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    have hh := (h0.comp 0 ((hasDerivAt_id (0 : ℝ)).div_const 2)).const_mul 2
    simpa [f] using hh
  have hlim : Tendsto (fun s : ℝ => f s / s) (𝓝[>] 0) (𝓝 1) := by
    simpa [f, smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have cQ : ∀ᶠ s : ℝ in 𝓝[>] 0, f s / s < c := hlim.eventually (gt_mem_nhds hc)
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp cQ
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  by_cases heq : x = y
  · subst y
    simp [g7A]
  have hpos : 0 < dist x y := dist_pos.mpr heq
  have hh := hsub ⟨hpos, hxy⟩
  rw [sBg]
  exact ((div_lt_iff₀ hpos).mp hh).le
private theorem kIe {a b : ℝ≥0∞}
    (h : ∀ c : ℝ, 1 < c → a ≤ ENNReal.ofReal c * b) : a ≤ b := by
  by_cases hb : b = ⊤
  · simp [hb]
  have hfinite : ENNReal.ofReal (2 : ℝ) * b ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hfinite (h 2 (by norm_num))
  apply (ENNReal.toReal_le_toReal ha hb).mp
  apply (le_iff_forall_one_lt_le_mul₀ ENNReal.toReal_nonneg).mpr
  intro c hc
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) (h c hc)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ c)] at hh
  simpa only [mul_comm] using hh
private theorem sBi
    (γ : ℝ → ajl n) (hγ : Qk 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) :
    ENNReal.ofReal (InnerProductGeometry.angle
      (γ 0 : Qa ℝ (Fin (n + 1))) (γ 1)) ≤
      (ady n).pathELength γ 0 1 := by
  let g := ady n
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : ajl n → Type _) := ⟨g.toRiemannianMetric⟩
  let angle (x y : ajl n) := InnerProductGeometry.angle
    (x : Qa ℝ (Fin (n + 1))) y
  have hnonneg (x y : ajl n) : 0 ≤ angle x y := InnerProductGeometry.angle_nonneg _ _
  apply kIe
  intro c hc
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨δ, hδ, hangle⟩ := sBh (n := n) hc
  let U := fun s : unitInterval => (fun t : unitInterval => γ t) ⁻¹' Metric.ball (γ s) (δ / 2)
  have hUopen : ∀ s, IsOpen (U s) := fun s =>
    Metric.isOpen_ball.preimage (hγ.continuous.comp continuous_subtype_val)
  have hUcover : univ ⊆ ⋃ s, U s := by
    intro s _
    apply mem_iUnion.mpr
    exact ⟨s, by change dist (γ s) (γ s) < δ / 2; rw [dist_self]; positivity⟩
  obtain ⟨t, ht0, dMq, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hUopen hUcover
  have hstep (k : ℕ) : ENNReal.ofReal (angle (γ (t k)) (γ (t (k + 1)))) ≤
      ENNReal.ofReal c * g.pathELength γ (t k) (t (k + 1)) := by
    obtain ⟨s, hts⟩ := hsub k
    have htime : (t k : ℝ) ≤ t (k + 1) := dMq (Nat.le_succ k)
    have hleft : dist (γ (t k)) (γ s) < δ / 2 := hts ⟨le_rfl, htime⟩
    have hright : dist (γ (t (k + 1))) (γ s) < δ / 2 := hts ⟨htime, le_rfl⟩
    have tO : dist (γ (t k)) (γ (t (k + 1))) < δ := by
      have hh := dist_triangle (γ (t k)) (γ s) (γ (t (k + 1)))
      rw [dist_comm (γ s) (γ (t (k + 1)))] at hh
      linarith
    have ahd := sBf γ hγ htime
    calc
      _ ≤ ENNReal.ofReal (c * dist (γ (t k)) (γ (t (k + 1)))) :=
        ENNReal.ofReal_le_ofReal (hangle _ _ tO)
      _ = ENNReal.ofReal c * edist (γ (t k)) (γ (t (k + 1))) := by
        rw [ENNReal.ofReal_mul hc0, edist_dist]
      _ ≤ _ := by gcongr
  have hind (k : ℕ) : ENNReal.ofReal (angle (γ 0) (γ (t k))) ≤
      ENNReal.ofReal c * g.pathELength γ 0 (t k) := by
    induction k with
    | zero =>
        rw [ht0]
        have hzero : angle (γ 0) (γ 0) = 0 := by simp [angle, g7A]
        change ENNReal.ofReal (angle (γ 0) (γ 0)) ≤ _
        rw [hzero, ENNReal.ofReal_zero]
        exact bot_le
    | succ k ih =>
        calc
          _ ≤ ENNReal.ofReal (angle (γ 0) (γ (t k)) + angle (γ (t k)) (γ (t (k + 1)))) :=
            ENNReal.ofReal_le_ofReal (InnerProductGeometry.angle_le_angle_add_angle _ _ _)
          _ = ENNReal.ofReal (angle (γ 0) (γ (t k))) +
              ENNReal.ofReal (angle (γ (t k)) (γ (t (k + 1)))) :=
            ENNReal.ofReal_add (hnonneg _ _) (hnonneg _ _)
          _ ≤ ENNReal.ofReal c * g.pathELength γ 0 (t k) +
              ENNReal.ofReal c * g.pathELength γ (t k) (t (k + 1)) := add_le_add ih (hstep k)
          _ = _ := by
            rw [← mul_add]
            congr 1
            exact Manifold.pathELength_add (I := 𝓡 n) (γ := γ)
              (t k).property.1 (dMq (Nat.le_succ k))
  have hfinal := hind N
  rw [hN N le_rfl] at hfinal
  exact hfinal
private theorem nPD
    (x v : Qa ℝ (Fin (n + 1))) (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (hxv : inner ℝ x v = 0) (a b : ℝ) : ‖a • x + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, hxv, hx, hv]
  simp [Real.norm_eq_abs, sq_abs]
private theorem nPE
    (x y : ajl n) (v : Qa ℝ (Fin (n + 1)))
    (hv : ‖v‖ = 1) (hxv : inner ℝ (x : Qa ℝ (Fin (n + 1))) v = 0)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hy : (y : Qa ℝ (Fin (n + 1))) =
      Real.cos θ • (x : Qa ℝ (Fin (n + 1))) + Real.sin θ • v) :
    (ady n).edist x y ≤ ENNReal.ofReal θ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let η : ℝ → Qa ℝ (Fin (n + 1)) :=
    fun t => Real.cos t • (x : Qa ℝ (Fin (n + 1))) + Real.sin t • v
  have hnorm (t : ℝ) : ‖η t‖ = 1 := by
    have hh := nPD (x : Qa ℝ (Fin (n + 1))) v
      (cOj x) hv hxv (Real.cos t) (Real.sin t)
    dsimp only [η]
    nlinarith [Real.sin_sq_add_cos_sq t, norm_nonneg (η t)]
  have hmem (t : ℝ) : η t ∈ Metric.sphere (0 : Qa ℝ (Fin (n + 1))) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hnorm t
  let γ : ℝ → ajl n := Set.codRestrict η _ hmem
  have hη : ContDiff ℝ 1 η := by dsimp only [η]; fun_prop
  have hγ : Qk 𝓘(ℝ, ℝ) (𝓡 n) 1 γ := hη.contMDiff.codRestrict_sphere hmem
  have hγ0 : γ 0 = x := by apply Subtype.ext; simp [γ, η]
  have hγθ : γ θ = y := by apply Subtype.ext; exact hy.symm
  have hd (t : ℝ) : deriv η t =
      (-Real.sin t) • (x : Qa ℝ (Fin (n + 1))) + Real.cos t • v :=
    (((Real.hasDerivAt_cos t).smul_const (x : Qa ℝ (Fin (n + 1)))).add
      ((Real.hasDerivAt_sin t).smul_const v)).deriv
  have oM (t : ℝ) : ‖deriv η t‖ₑ = 1 := by
    have hh := nPD (x : Qa ℝ (Fin (n + 1))) v
      (cOj x) hv hxv (-Real.sin t) (Real.cos t)
    rw [← hd] at hh
    have hn : ‖deriv η t‖ = 1 := by nlinarith [Real.sin_sq_add_cos_sq t, norm_nonneg (deriv η t)]
    rw [enorm_eq_nnnorm]
    have hnn : ‖deriv η t‖₊ = 1 := NNReal.eq hn
    simp [hnn]
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : ajl n → Type _) :=
    ⟨(ady n).toRiemannianMetric⟩
  have hle : (ady n).edist x y ≤
      (ady n).pathELength γ 0 θ :=
    Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 hγθ hθ
  apply hle.trans_eq
  rw [nPC γ hγ]
  change (∫⁻ t in Icc (0 : ℝ) θ, ‖deriv η t‖ₑ) = ENNReal.ofReal θ
  simp [oM]
private theorem sBk (hn : 1 ≤ n) (x : ajl n) :
    ∃ v : Qa ℝ (Fin (n + 1)), ‖v‖ = 1 ∧
      inner ℝ (x : Qa ℝ (Fin (n + 1))) v = 0 := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let B := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere x)
  let i : Fin n := ⟨0, by omega⟩
  exact ⟨B i, B.orthonormal.norm_eq_one i,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B i).property⟩
private theorem sBl (hn : 1 ≤ n) (x y : ajl n) :
    (ady n).edist x y ≤ ENNReal.ofReal
      (InnerProductGeometry.angle (x : Qa ℝ (Fin (n + 1))) y) := by
  by_cases heq : x = y
  · subst y
    simp [g7A, RiemannianMetric.edist, Manifold.riemannianEDist_self]
  have aF3 : (x : Qa ℝ (Fin (n + 1))) ≠ 0 := ne_zero_of_mem_unit_sphere x
  by_cases hanti : (y : Qa ℝ (Fin (n + 1))) = -x
  · obtain ⟨v, hv, hxv⟩ := sBk hn x
    have hangle : InnerProductGeometry.angle (x : Qa ℝ (Fin (n + 1))) y = Real.pi := by
      rw [hanti, InnerProductGeometry.angle_neg_right]
      simp [InnerProductGeometry.angle_self aF3]
    rw [hangle]
    apply nPE x y v hv hxv Real.pi_pos.le
    simpa using hanti
  let θ := InnerProductGeometry.angle (x : Qa ℝ (Fin (n + 1))) y
  have hθ0 : 0 < θ := by
    apply lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _)
    intro hzero
    apply heq
    apply Subtype.ext
    exact InnerProductGeometry.eq_of_angle_eq_zero_of_norm_eq hzero.symm
      ((cOj x).trans (cOj y).symm)
  have bN7 : θ < Real.pi := by
    apply lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _)
    intro hpi
    have hinner : inner ℝ (x : Qa ℝ (Fin (n + 1))) y = -1 := by
      simpa only [cOj, mul_one] using
        InnerProductGeometry.inner_eq_neg_mul_norm_of_angle_eq_pi hpi
    have hneg := (inner_eq_neg_one_iff_of_norm_eq_one (cOj x) (cOj y)).mp hinner
    apply hanti
    simpa only [neg_neg] using (congrArg Neg.neg hneg).symm
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 bN7
  have hcos : inner ℝ (x : Qa ℝ (Fin (n + 1))) y = Real.cos θ :=
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one (cOj x) (cOj y)
  have hcos' : inner ℝ (y : Qa ℝ (Fin (n + 1))) x = Real.cos θ := by
    rw [real_inner_comm]
    exact hcos
  let w : Qa ℝ (Fin (n + 1)) := y - Real.cos θ • (x : Qa ℝ (Fin (n + 1)))
  have dMr : ‖w‖ = Real.sin θ := by
    have hsq : ‖w‖ ^ 2 = 1 - Real.cos θ ^ 2 := by
      dsimp only [w]
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, hcos',
        cOj, cOj]
      simp only [Real.norm_eq_abs, mul_one, sq_abs, one_pow]
      ring
    nlinarith [Real.sin_sq_add_cos_sq θ, norm_nonneg w]
  have cyn : inner ℝ (x : Qa ℝ (Fin (n + 1))) w = 0 := by
    dsimp only [w]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      cOj, hcos]
    ring
  let v := (Real.sin θ)⁻¹ • w
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), dMr,
      inv_mul_cancel₀ hs.ne']
  have hxv : inner ℝ (x : Qa ℝ (Fin (n + 1))) v = 0 := by
    dsimp only [v]
    rw [real_inner_smul_right, cyn, mul_zero]
  apply nPE x y v hv hxv hθ0.le
  dsimp only [v]
  rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  dsimp only [w]
  module
private theorem sBn (x y : ajl n) :
    ENNReal.ofReal (InnerProductGeometry.angle
      (x : Qa ℝ (Fin (n + 1))) y) ≤ (ady n).edist x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : ajl n → Type _) :=
    ⟨(ady n).toRiemannianMetric⟩
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ, h0, h1, hγ, hlen, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt (I := 𝓡 n) hr zero_lt_one
  have hle := sBi γ hγ
  rw [h0, h1] at hle
  exact hle.trans_lt hlen
theorem cGd
    {n : ℕ} (hn : 1 ≤ n) (x y : ajl n) :
    (ady n).edist x y =
      ENNReal.ofReal (Real.arccos (1 - dist x y ^ 2 / 2)) := by
  rw [← g7A]
  exact le_antisymm (sBl hn x y) (sBn x y)
end Poincare.Geometry.Riemannian.akh
end
end
section
open Set
open scoped Manifold ContDiff Topology InnerProductSpace
namespace Poincare.Geometry.Riemannian.akh
private theorem e9e
    {E : Type*} [Qm E] [InnerProductSpace ℝ E]
    (v x a : E) :
    fderiv ℝ (stereoInvFunAux v) x a =
      (-(‖x‖ ^ 2 + 4)⁻¹ ^ 2 * (2 * ⟪x, a⟫_ℝ)) •
        ((4 : ℝ) • x + (‖x‖ ^ 2 - 4) • v) +
      (‖x‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • a + (2 * ⟪x, a⟫_ℝ) • v) := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hi := (hasFDerivAt_inv (by positivity : ‖x‖ ^ 2 + 4 ≠ 0)).comp x
    (hn.add_const 4)
  have hs := ((hasFDerivAt_id x).const_smul (4 : ℝ)).add
    ((hn.sub_const 4).smul_const v)
  have hd := hi.smul hs
  change HasFDerivAt (stereoInvFunAux v) _ x at hd
  rw [hd.fderiv]
  simp [smul_smul, inv_pow, add_comm, mul_comm, mul_left_comm, mul_assoc]
theorem g7G
    {E : Type*} [Qm E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) {x a b : E}
    (hx : ⟪x, v⟫_ℝ = 0) (ha : ⟪a, v⟫_ℝ = 0) (hb : ⟪b, v⟫_ℝ = 0) :
    ⟪fderiv ℝ (stereoInvFunAux v) x a,
      fderiv ℝ (stereoInvFunAux v) x b⟫_ℝ =
      16 / (‖x‖ ^ 2 + 4) ^ 2 * ⟪a, b⟫_ℝ := by
  have hden : ‖x‖ ^ 2 + 4 ≠ 0 := by positivity
  have hvx : ⟪v, x⟫_ℝ = 0 := by rw [real_inner_comm, hx]
  have hvb : ⟪v, b⟫_ℝ = 0 := by rw [real_inner_comm, hb]
  rw [e9e, e9e]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hx, ha, hvx, hvb, real_inner_self_eq_norm_sq, hv]
  rw [real_inner_comm a x]
  field_simp
  ring
theorem cOo {n : ℕ} (q : ajl n)
    (x a b : Qa ℝ (Fin n)) :
    (ady n).inner ((chartAt (Qa ℝ (Fin n)) q).symm x)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) q).symm x a)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) q).symm x b) =
      16 / (‖x‖ ^ 2 + 4) ^ 2 * ⟪a, b⟫_ℝ := by
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
    ⟨by simp⟩
  let v : ajl n := -q
  let c := chartAt (Qa ℝ (Fin n)) q
  let U : (ℝ ∙ (v : Qa ℝ (Fin (n + 1))))ᗮ ≃ₗᵢ[ℝ]
      Qa ℝ (Fin n) := (OrthonormalBasis.fromOrthogonalSpanSingleton n
    (ne_zero_of_mem_unit_sphere v)).repr
  let A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin (n + 1)) :=
    (ℝ ∙ (v : Qa ℝ (Fin (n + 1))))ᗮ.subtypeL.comp
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have bBT (y : EuclideanSpace ℝ (Fin n)) : ‖A y‖ = ‖y‖ := U.symm.norm_map y
  have fDh (y z : Qa ℝ (Fin n)) :
      ⟪A y, A z⟫_ℝ = ⟪y, z⟫_ℝ := U.symm.inner_map_map y z
  have kIz (y : Qa ℝ (Fin n)) :
      ⟪A y, (v : Qa ℝ (Fin (n + 1)))⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (U.symm y).property
  let f : ajl n → Qa ℝ (Fin (n + 1)) := Subtype.val
  have heq : f ∘ c.symm = stereoInvFunAux (v : Qa ℝ (Fin (n + 1))) ∘ A := by
    funext y
    change ((stereographic' n v).symm y : EuclideanSpace ℝ (Fin (n + 1))) = _
    rw [stereographic'_symm_apply]
    simp [A, U, stereoInvFunAux, smul_add, smul_smul]
  have hc : Qk (𝓡 n) (𝓡 n) ∞ c.symm := by
    have h := contMDiffOn_chart_symm (I := 𝓡 n) (x := q) (n := (∞ : ℕ∞ω))
    have ht : c.target = univ := stereographic'_target v
    rw [show (chartAt (EuclideanSpace ℝ (Fin n)) q).target = univ from ht] at h
    exact contMDiffOn_univ.mp h
  have hf : Qk (𝓡 n) (𝓡 (n + 1)) ∞ f := contMDiff_coe_sphere
  have hder : fderiv ℝ (f ∘ c.symm) x =
      (mfderiv (𝓡 n) (𝓡 (n + 1)) f (c.symm x)).comp
        (mfderiv (𝓡 n) (𝓡 n) c.symm x) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x (hf (c.symm x) |>.mdifferentiableAt (by simp))
      (hc x |>.mdifferentiableAt (by simp))
  have sBW : fderiv ℝ (f ∘ c.symm) x =
      (fderiv ℝ (stereoInvFunAux (v : Qa ℝ (Fin (n + 1)))) (A x)).comp A := by
    rw [heq, fderiv_comp x ((contDiff_stereoInvFunAux (m := (∞ : ℕ∞ω))).differentiable
      (by simp) (A x))
      A.differentiableAt, A.fderiv]
  rw [buU, PoincareMT.RiemannianMetric.a8E]
  change @inner ℝ (EuclideanSpace ℝ (Fin (n + 1))) _
    ((mfderiv (𝓡 n) (𝓡 (n + 1)) f (c.symm x))
      (mfderiv (𝓡 n) (𝓡 n) c.symm x a))
    ((mfderiv (𝓡 n) (𝓡 (n + 1)) f (c.symm x))
      (mfderiv (𝓡 n) (𝓡 n) c.symm x b)) = _
  have h := congrArg (fun T : Qa ℝ (Fin n) →L[ℝ]
    Qa ℝ (Fin (n + 1)) => ⟪T a, T b⟫_ℝ) (hder.symm.trans sBW)
  refine h.trans ?_
  simpa only [ContinuousLinearMap.comp_apply, bBT, fDh] using
    g7G (norm_eq_of_mem_sphere v) (kIz x) (kIz a) (kIz b)
theorem jfV {n : ℕ} (q : ajl n) :
    (ady n).c7
      (chartAt (Qa ℝ (Fin n)) q).symm =
      fun x => (16 / (‖x‖ ^ 2 + 4) ^ 2) •
        (innerSL ℝ : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) := by
  funext x
  ext a b
  exact cOo q x a b
theorem sBX (n j : ℕ) (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ajl n, ∀ x : Qa ℝ (Fin n),
      ‖x‖ ≤ r →
      ‖iteratedFDeriv ℝ j ((ady n).c7
        (chartAt (Qa ℝ (Fin n)) q).symm) x‖ ≤ B := by
  let F : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
    fun x => (16 / (‖x‖ ^ 2 + 4) ^ 2) • innerSL ℝ
  have hF : Qg ℝ ∞ F := by
    let : IsBoundedSMul ℝ (Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ) :=
      NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
        (E := Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    have hs : Qg ℝ ∞ (fun x : Qa ℝ (Fin n) =>
        16 / (‖x‖ ^ 2 + 4) ^ 2) :=
      contDiff_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 2)
        (fun x => by positivity)
    exact hs.smul contDiff_const
  have hcont := ContDiff.continuous_iteratedFDeriv (m := j)
    (by norm_cast; exact le_top : (j : ℕ∞ω) ≤ ∞) hF
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Qa ℝ (Fin n)) r).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro q x hx
  rw [jfV]
  exact (hB x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)).trans
    (le_max_right _ _)
theorem glA {n : ℕ} (q : ajl n)
    {r : ℝ} {x : Qa ℝ (Fin n)} (hx : ‖x‖ ≤ r)
    (v : Qa ℝ (Fin n)) :
    (16 / (r ^ 2 + 4) ^ 2) * ‖v‖ ^ 2 ≤
        (ady n).c7
          (chartAt (Qa ℝ (Fin n)) q).symm x v v ∧
      (ady n).c7
          (chartAt (Qa ℝ (Fin n)) q).symm x v v ≤ ‖v‖ ^ 2 := by
  rw [jfV]
  change (16 / (r ^ 2 + 4) ^ 2) * ‖v‖ ^ 2 ≤
      (16 / (‖x‖ ^ 2 + 4) ^ 2) * ⟪v, v⟫_ℝ ∧
    (16 / (‖x‖ ^ 2 + 4) ^ 2) * ⟪v, v⟫_ℝ ≤ ‖v‖ ^ 2
  rw [real_inner_self_eq_norm_sq]
  have hx2 : ‖x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hlo : 16 / (r ^ 2 + 4) ^ 2 ≤ 16 / (‖x‖ ^ 2 + 4) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hhi : 16 / (‖x‖ ^ 2 + 4) ^ 2 ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (‖x‖ ^ 2)]
  exact ⟨mul_le_mul_of_nonneg_right hlo (sq_nonneg _),
    (mul_le_mul_of_nonneg_right hhi (sq_nonneg _)).trans_eq (one_mul _)⟩
end Poincare.Geometry.Riemannian.akh
end
section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
private theorem ta6 {f : ℝ × ℝ → ℝ}
    (hf : Qj ℝ 1 f 0)
    (hdf : Qr f (ContinuousLinearMap.fst ℝ ℝ ℝ) 0)
    (hzero : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), q.1 = 0 → f q = 0) :
    ∃ δ > 0, ∀ r t : ℝ, |r| < δ → |t| < δ →
      (0 < f (r, t) ↔ 0 < r) ∧ (f (r, t) = 0 ↔ r = 0) := by
  let K : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => (f p.2, p.2.2)
  have hK : Qj ℝ 1 K (0, (0, 0)) :=
    (hf.comp (0, (0, 0)) contDiffAt_snd).prodMk contDiffAt_snd.snd
  have hdS : Qr (fun p : ℝ × (ℝ × ℝ) => p.2)
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (0, (0, 0)) := hasFDerivAt_snd
  have hdK : Qr K (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (0, (0, 0)) := by
    convert! (hdf.comp (0, (0, 0)) hdS).prodMk hdS.snd using 1
  have aQm : ∀ᶠ p in 𝓝 ((0 : ℝ), ((0 : ℝ), (0 : ℝ))),
      (p.2.1 = 0 → (K p).1 = 0) ∧ (p.2.2 = 0 → (K p).2 = 0) := by
    filter_upwards [continuousAt_snd.tendsto.eventually hzero] with p hp
    exact ⟨hp, id⟩
  obtain ⟨δ, hδ, hsign⟩ := Poincare.Analysis.kQ3 hK hdK aQm
  exact ⟨δ, hδ, fun r t hr ht =>
    ⟨(hsign 0 r t (by simpa using hδ) hr ht).1.1,
      (hsign 0 r t (by simpa using hδ) hr ht).1.2.1⟩⟩
theorem ta7
    {g : Plane → ℝ} {a v d : Plane}
    (hg : Qj ℝ 1 g a)
    (hind : LinearIndependent ℝ (![v, d] : Fin 2 → Plane))
    (hv : fderiv ℝ g a v = 1) (hd : fderiv ℝ g a d = 0)
    (hzero : ∀ᶠ t in 𝓝 (0 : ℝ), g (a + t • d) = 0) :
    ∃ ℓ : Plane →ᵃ[ℝ] ℝ, Function.Surjective ℓ ∧ ℓ a = 0 ∧
      ℓ.linear v = 1 ∧ ℓ.linear d = 0 ∧
      ∀ᶠ z in 𝓝 a, (0 < g z ↔ 0 < ℓ z) ∧ (g z = 0 ↔ ℓ z = 0) ∧
        (g z ≤ 0 ↔ ℓ z ≤ 0) := by
  let b := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
  let L := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    b.equivFun.toContinuousLinearEquiv.symm
  have hL (q : ℝ × ℝ) : L q = q.1 • v + q.2 • d := by
    change b.equivFun.symm ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm q) = _
    rw [Module.Basis.equivFun_symm_apply]
    simp [b, Fin.sum_univ_succ, coe_basisOfLinearIndependentOfCardEqFinrank]
  let H : ℝ × ℝ → Plane := fun q => a + L q
  have hH0 : H 0 = a := by simp [H]
  have hdH : Qr H L.toContinuousLinearMap 0 := by
    convert! (L.toContinuousLinearMap.hasFDerivAt (x := (0 : ℝ × ℝ))).const_add a using 1
  have hdg : Qr g (fderiv ℝ g a) (H 0) := by
    simpa only [hH0] using hg.differentiableAt_one.hasFDerivAt
  have hdf : Qr (g ∘ H) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
    have he : (fderiv ℝ g a).comp L.toContinuousLinearMap =
        ContinuousLinearMap.fst ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro q
      change (fderiv ℝ g a) (L q) = q.1
      simp [hL, hv, hd]
    convert! hdg.comp 0 hdH using 1
    exact he.symm
  have hcomp : Qj ℝ 1 (g ∘ H) 0 := by
    apply ContDiffAt.comp _ _ (contDiffAt_const.add L.contDiff.contDiffAt)
    simpa only [map_zero, add_zero] using hg
  have hz : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), q.1 = 0 → (g ∘ H) q = 0 := by
    filter_upwards [continuousAt_snd.tendsto.eventually hzero] with q hq hq0
    simpa [H, hL, hq0] using hq
  obtain ⟨δ, hδ, hsign⟩ := ta6 hcomp hdf hz
  let A : Plane →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap.comp L.symm.toLinearEquiv.toLinearMap
  let ℓ : Plane →ᵃ[ℝ] ℝ := A.toAffineMap - AffineMap.const ℝ Plane (A a)
  have hℓ (z : Plane) : ℓ z = (L.symm (z - a)).1 := by
    simp [ℓ, A, map_sub]
  have hvL : L (1, 0) = v := by simp [hL]
  have hdL : L (0, 1) = d := by simp [hL]
  refine ⟨ℓ, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨a + L (s, 0), ?_⟩
    simp [hℓ]
  · simp [hℓ]
  · simp only [ℓ, AffineMap.sub_linear, LinearMap.toAffineMap_linear,
      AffineMap.const_linear, sub_zero]
    change (L.symm v).1 = 1
    rw [← hvL, L.symm_apply_apply]
  · simp only [ℓ, AffineMap.sub_linear, LinearMap.toAffineMap_linear,
      AffineMap.const_linear, sub_zero]
    change (L.symm d).1 = 0
    rw [← hdL, L.symm_apply_apply]
  · have jU : ContinuousAt (fun z : Plane => L.symm (z - a)) a := by fun_prop
    have ckM : L.symm (a - a) = 0 := by simp
    have agg : {q : ℝ × ℝ | |q.1| < δ ∧ |q.2| < δ} ∈ 𝓝 (0 : ℝ × ℝ) := by
      apply IsOpen.mem_nhds
      · change IsOpen ({q : ℝ × ℝ | |q.1| < δ} ∩ {q : ℝ × ℝ | |q.2| < δ})
        exact (isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_lt (by fun_prop) continuous_const)
      · simpa using And.intro hδ hδ
    have hev : ∀ᶠ z in 𝓝 a, |(L.symm (z - a)).1| < δ ∧
        |(L.symm (z - a)).2| < δ := by
      have h := jU.tendsto.eventually (ckM ▸ agg)
      exact h
    filter_upwards [hev] with z hz
    have hs := hsign (L.symm (z - a)).1 (L.symm (z - a)).2 hz.1 hz.2
    have he : H ((L.symm (z - a)).1, (L.symm (z - a)).2) = z := by
      change a + L (L.symm (z - a)) = z
      rw [L.apply_symm_apply]
      abel
    dsimp only [Function.comp_apply] at hs
    rw [he, ← hℓ] at hs
    exact ⟨hs.1, hs.2, le_iff_le_iff_lt_iff_lt.mpr hs.1⟩
theorem ta8
    (F : OpenPartialHomeomorph (ℝ × ℝ) Plane)
    (hF : ContDiffOn ℝ ∞ F F.source) (hI : ContDiffOn ℝ ∞ F.symm F.target)
    {ε : ℝ} (hε : 0 < ε)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ⊆ F.source)
    (ahd : ∀ t : ℝ, F ((1 - t) * ε, t * ε) =
      (1 - t) • F (ε, 0) + t • F (0, ε))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let a := (1 - t) • F (ε, 0) + t • F (0, ε)
    ∃ ℓ : Plane →ᵃ[ℝ] ℝ, Function.Surjective ℓ ∧ ℓ a = 0 ∧
      ℓ.linear (F (0, ε) - F (ε, 0)) = 0 ∧
      ∀ᶠ z in 𝓝 a, (0 < bva F ε z ↔ 0 < ℓ z) ∧
        (bva F ε z = 0 ↔ ℓ z = 0) ∧ (bva F ε z ≤ 0 ↔ ℓ z ≤ 0) := by
  let q : ℝ × ℝ := ((1 - t) * ε, t * ε)
  let a := F q
  let v := fderiv ℝ F q (1, 0)
  let d := F (0, ε) - F (ε, 0)
  have hq : q ∈ F.source := hsource
    ⟨mul_nonneg (sub_nonneg.mpr ht.2) hε.le, mul_nonneg ht.1 hε.le, by nlinarith⟩
  have hdF := ((hF q hq).contDiffAt (F.open_source.mem_nhds hq)).differentiableAt
    (by simp) |>.hasFDerivAt
  have hInv := (hI (F q) (F.map_source hq)).contDiffAt
    (F.open_target.mem_nhds (F.map_source hq))
  have hdI := hInv.differentiableAt (by simp) |>.hasFDerivAt
  have hleft : Function.LeftInverse (fderiv ℝ F.symm (F q)) (fderiv ℝ F q) := by
    have he := (hdI.comp q hdF).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq (F.eventually_left_inverse hq))
    intro w
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L w) he
  have dNM : HasFDerivAt (bva F ε)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ) + ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (fderiv ℝ F.symm (F q))) (F q) := by
    convert! (hdI.fst.add hdI.snd).sub_const ε using 1
  have hcap : ContDiffAt ℝ 1 (bva F ε) a :=
    ((hInv.fst.add hInv.snd).sub contDiffAt_const).of_le (by simp)
  have hv : fderiv ℝ (bva F ε) a v = 1 := by
    rw [dNM.fderiv]
    change (fderiv ℝ F.symm (F q) (fderiv ℝ F q (1, 0))).1 +
      (fderiv ℝ F.symm (F q) (fderiv ℝ F q (1, 0))).2 = 1
    rw [hleft]
    norm_num
  have hfd : fderiv ℝ F q (-ε, ε) = d :=
    kQ4 F hF hε hsource (fun s _ => ahd s) ht
  have hd : fderiv ℝ (bva F ε) a d = 0 := by
    rw [dNM.fderiv, ← hfd]
    change (fderiv ℝ F.symm (F q) (fderiv ℝ F q (-ε, ε))).1 +
      (fderiv ℝ F.symm (F q) (fderiv ℝ F q (-ε, ε))).2 = 0
    rw [hleft]
    simp
  have kHM : LinearIndependent ℝ (![((1 : ℝ), (0 : ℝ)), (-ε, ε)] : Fin 2 → ℝ × ℝ) := by
    rw [linearIndependent_fin2]
    constructor
    · intro h
      exact hε.ne' (congrArg Prod.snd h)
    · intro c h
      have hcε : c * ε = 0 := congrArg Prod.snd h
      have hc : c = 0 := (mul_eq_zero.mp hcε).resolve_right hε.ne'
      have he := congrArg Prod.fst h
      simp [hc] at he
  have hind : LinearIndependent ℝ (![v, d] : Fin 2 → Plane) := by
    rw [← hfd]
    convert kHM.map_injOn (fderiv ℝ F q).toLinearMap hleft.injective.injOn using 1
    ext k
    fin_cases k <;> rfl
  let path : ℝ → ℝ × ℝ := fun s => ((1 - (t + s)) * ε, (t + s) * ε)
  have abf : Continuous path := by dsimp [path]; fun_prop
  have fF5 : path 0 = q := by simp [path, q]
  have kQ5 : ∀ᶠ s in 𝓝 (0 : ℝ), path s ∈ F.source :=
    abf.continuousAt.eventually (F.open_source.mem_nhds (by rwa [fF5]))
  have w8 (s : ℝ) : F (path s) = a + s • d := by
    dsimp [path, a, q, d]
    rw [ahd, ahd]
    module
  have hzero : ∀ᶠ s in 𝓝 (0 : ℝ), bva F ε (a + s • d) = 0 := by
    filter_upwards [kQ5] with s hs
    rw [← w8, bva, F.left_inv hs]
    dsimp [path]
    ring
  obtain ⟨ℓ, hsurj, ha, -, hld, hsign⟩ :=
    ta7 hcap hind hv hd hzero
  have bgS : a = (1 - t) • F (ε, 0) + t • F (0, ε) := ahd t
  exact ⟨ℓ, hsurj, bgS ▸ ha, hld, bgS ▸ hsign⟩
theorem fFZ
    (f ℓ : Plane →ᵃ[ℝ] ℝ) (hf : Function.Surjective f) (hℓ : Function.Surjective ℓ)
    {a d : Plane} (hd : d ≠ 0) (hfa : f a = 0) (hℓa : ℓ a = 0)
    (hfd : f.linear d = 0) (hℓd : ℓ.linear d = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ℓ = c • f := by
  obtain ⟨z₀, hz₀⟩ := hf 1
  let v := z₀ - a
  have hfv : f.linear v = 1 := by
    change f.linear (z₀ -ᵥ a) = 1
    rw [f.linearMap_vsub, vsub_eq_sub, hz₀, hfa, sub_zero]
  have hind : LinearIndependent ℝ (![v, d] : Fin 2 → Plane) := by
    rw [linearIndependent_fin2]
    refine ⟨hd, ?_⟩
    intro s he
    have h := congrArg f.linear he
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      map_smul, hfd, smul_zero, hfv] at h
    exact one_ne_zero h.symm
  let b := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
  have hrep (z : Plane) : z - a = (b.repr (z - a) 0) • v + (b.repr (z - a) 1) • d := by
    have h := b.sum_repr (z - a)
    simpa only [Fin.sum_univ_two, b, coe_basisOfLinearIndependentOfCardEqFinrank,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h.symm
  have hfz (z : Plane) : f z = b.repr (z - a) 0 := by
    have h := congrArg f.linear (hrep z)
    have he : f.linear (z - a) = f z := by
      change f.linear (z -ᵥ a) = f z
      rw [f.linearMap_vsub, vsub_eq_sub, hfa, sub_zero]
    simpa only [he, map_add, map_smul, hfv, hfd, smul_eq_mul, mul_one, mul_zero,
      add_zero] using h
  have hℓz (z : Plane) : ℓ z = ℓ.linear v * f z := by
    have h := congrArg ℓ.linear (hrep z)
    have he : ℓ.linear (z - a) = ℓ z := by
      change ℓ.linear (z -ᵥ a) = ℓ z
      rw [ℓ.linearMap_vsub, vsub_eq_sub, hℓa, sub_zero]
    simpa only [he, map_add, map_smul, hℓd, smul_eq_mul, mul_zero, zero_mul, add_zero,
      ← hfz, mul_comm] using h
  refine ⟨ℓ.linear v, ?_, ?_⟩
  · intro hzero
    obtain ⟨z, hz⟩ := hℓ 1
    have h := hℓz z
    rw [hzero, zero_mul, hz] at h
    exact one_ne_zero h
  · ext z
    exact hℓz z
namespace aeO.aqm
variable {S : Type*} [Qc S] [T2Space S]
  [Qe (Qa ℝ (Fin 2)) S] [Qf (𝓡 2) ∞ S]
  {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
theorem n4v (i : Bool × Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    let a := (1 - t) • B.aC0 i (B.scale, 0) +
      t • B.aC0 i (0, B.scale)
    ∃ ℓ : Plane →ᵃ[ℝ] ℝ, Function.Surjective ℓ ∧ ℓ a = 0 ∧
      ℓ.linear (B.aC0 i (0, B.scale) -
        B.aC0 i (B.scale, 0)) = 0 ∧
      ∀ᶠ z in 𝓝 a,
        z ∈ chartAt Plane (x i) '' (B.face i).carrier ↔ ℓ z ≤ 0 := by
  obtain ⟨ℓ, hsurj, ha, hd, hsign⟩ := ta8
    (B.aC0 i) (B.jlN i) (B.kQ8 i)
    B.iO (B.crE i) (B.fbs i) ⟨ht.1.le, ht.2.le⟩
  refine ⟨ℓ, hsurj, ha, hd, ?_⟩
  filter_upwards [B.taC i ht, hsign] with z hz hs
  exact hz.trans hs.2.2
theorem ta9 (i : Bool × Bool) :
    B.aC0 i (0, B.scale) - B.aC0 i (B.scale, 0) ≠ 0 := by
  intro he
  have hp := (B.aC0 i).injOn
    (B.crE i ⟨le_rfl, B.iO.le, by simp⟩)
    (B.crE i ⟨B.iO.le, le_rfl, by simp⟩) (sub_eq_zero.mp he)
  exact B.iO.ne' (congrArg Prod.snd hp)
theorem s8m (i : Bool × Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    let a := (1 - t) • B.aC0 i (B.scale, 0) +
      t • B.aC0 i (0, B.scale)
    B.bma i a = 0 ∧
      ∃ s : Bool, ∀ᶠ z in 𝓝 a,
        z ∈ chartAt Plane (x i) '' (B.face i).carrier ↔
          0 ≤ (if s then B.bma i z else -B.bma i z) := by
  let a := (1 - t) • B.aC0 i (B.scale, 0) +
    t • B.aC0 i (0, B.scale)
  let d := B.aC0 i (0, B.scale) - B.aC0 i (B.scale, 0)
  let f := B.bma i
  have fO : f (B.aC0 i (B.scale, 0)) = 0 := by
    apply (B.ceX i).2
    rw [dkU, B.dyp i B.scale ⟨B.iO.le, le_rfl⟩]
    exact left_mem_affineSegment ℝ _ _
  have kJ : f (B.aC0 i (0, B.scale)) = 0 := by
    apply (B.ceX i).2
    rw [dkU, B.dyq i B.scale ⟨B.iO.le, le_rfl⟩]
    exact right_mem_affineSegment ℝ _ _
  have hfa : f a = 0 := by
    have he : a = AffineMap.lineMap (B.aC0 i (B.scale, 0))
        (B.aC0 i (0, B.scale)) t := by
      simp [a, AffineMap.lineMap_apply_module]
    rw [he, AffineMap.apply_lineMap, fO, kJ]
    simp
  have hfd : f.linear d = 0 := by
    change f.linear (B.aC0 i (0, B.scale) -ᵥ
      B.aC0 i (B.scale, 0)) = 0
    rw [f.linearMap_vsub, vsub_eq_sub, fO, kJ, sub_self]
  obtain ⟨ℓ, hsurj, hℓa, hℓd, hmem⟩ := B.n4v i ht
  obtain ⟨c, hc, he⟩ := fFZ f ℓ
    (B.ceX i).1 hsurj (B.ta9 i) hfa hℓa hfd hℓd
  refine ⟨hfa, ?_⟩
  rcases lt_or_gt_of_ne hc with a9Y | hcpos
  · refine ⟨true, ?_⟩
    filter_upwards [hmem] with z hz
    rw [he] at hz
    change _ ↔ c * f z ≤ 0 at hz
    change _ ↔ 0 ≤ f z
    exact hz.trans (by constructor <;> intro h <;> nlinarith)
  · refine ⟨false, ?_⟩
    filter_upwards [hmem] with z hz
    rw [he] at hz
    change _ ↔ c * f z ≤ 0 at hz
    change _ ↔ 0 ≤ -f z
    exact hz.trans (by constructor <;> intro h <;> nlinarith)
end aeO.aqm
end PoincareMT.Topology.Surface
end
section
noncomputable section
open Set
open scoped ContDiff Manifold
namespace Poincare.Manifold.dsF
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "v₀" => (!₂[(1 : ℝ), 0] : E₂)
theorem qBX
    (g : Qs (𝓡 2) (𝓡 2) E₂ E₂ ∞) {L : ℝ}
    (adi : ∀ y, g (!₂[L, y]) = !₂[L, y])
    {Φ : ℝ → E₂ → E₂} (oC : ∀ x, Φ 0 x = x)
    (an1 : ∀ x t, Qi (fun s => Φ s x)
      (fderiv ℝ g (g.symm (Φ t x)) v₀) t) :
    ∀ x : E₂, Φ (x 0 - L) (!₂[L, x 1]) = g x := by
  have hg : Qg ℝ ∞ g := g.contMDiff.contDiff
  have hgi : Qg ℝ ∞ g.symm := g.symm.contMDiff.contDiff
  let V : E₂ → E₂ := fun x => fderiv ℝ g (g.symm x) v₀
  have hV : Qg ℝ ∞ V :=
    ((hg.fderiv_right (by simp)).comp hgi).clm_apply contDiff_const
  intro x
  let a : E₂ := !₂[L, x 1]
  have hη (t : ℝ) : Qi (fun s => g (a + s • v₀))
      (V (g (a + t • v₀))) t := by
    have hd := (hg.differentiable (by simp) (a + t • v₀)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v₀).const_add a)
    simpa only [V, g.symm_apply_apply, one_smul, Function.comp_def, id_eq] using hd
  have heq := Poincare.ODE.dsG isOpen_univ hV.contDiffOn
    isOpen_univ isPreconnected_univ
    (fun t _ => ⟨mem_univ _, an1 a t⟩)
    (fun t _ => ⟨mem_univ _, hη t⟩)
    (a := 0) (mem_univ _) (by simp [a, oC, adi])
  have hpoint : a + (x 0 - L) • v₀ = x := by
    ext i
    fin_cases i <;> simp [a]
  simpa only [hpoint] using heq (mem_univ (x 0 - L))
theorem z1I
    {V : E₂ → E₂} (hV : Qg ℝ ∞ V) {L B T : ℝ}
    (hfix : ∀ x : E₂, x 0 ≤ L ∨ x 1 ≤ B ∨ T ≤ x 1 → V x = v₀)
    {Φ : ℝ → E₂ → E₂} (oC : ∀ x, Φ 0 x = x)
    (an1 : ∀ x t, Qi (fun s => Φ s x) (V (Φ t x)) t)
    {x : E₂} (hx : x 0 ≤ L ∨ x 1 ≤ B ∨ T ≤ x 1) :
    Φ (x 0 - L) (!₂[L, x 1]) = x := by
  let a : E₂ := !₂[L, x 1]
  rcases hx with hx | hx
  · have wL := Poincare.ODE.Plane.j87 hV (an1 a)
      (fun y hy => hfix y (Or.inl hy))
      (a := 0) (by simp [oC, a] : Φ 0 a 0 ≤ L)
      (L - x 0) (sub_nonneg.mpr hx)
    calc
      Φ (x 0 - L) a = a - (L - x 0) • v₀ := by
        simpa only [zero_sub, neg_sub, oC] using wL
      _ = x := by ext i; fin_cases i <;> simp [a]
  · have hη (t : ℝ) : Qi (fun s => a + s • v₀) (V (a + t • v₀)) t := by
      rw [hfix _ (Or.inr (by simpa [a] using hx))]
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v₀).const_add a
    have heq := Poincare.ODE.dsG isOpen_univ hV.contDiffOn
      isOpen_univ isPreconnected_univ
      (fun t _ => ⟨mem_univ _, an1 a t⟩)
      (fun t _ => ⟨mem_univ _, hη t⟩)
      (a := 0) (mem_univ _) (by simp [oC])
    have hpoint : a + (x 0 - L) • v₀ = x := by
      ext i
      fin_cases i <;> simp [a]
    simpa only [hpoint] using heq (mem_univ (x 0 - L))
end Poincare.Manifold.dsF
end
end
section
noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology
namespace Poincare.Manifold.dsF
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "v₀" => (!₂[(1 : ℝ), 0] : E₂)
variable {P : Type*} [Qm P] [Qu ℝ P] [CompleteSpace P]
theorem z1A
    {H : P × E₂ → E₂} (hH : Qg ℝ ∞ H) (hne : ∀ p x, H (p, x) ≠ 0)
    {L R B T : ℝ} (hLR : L < R)
    (hfix : ∀ p x, x 0 ≤ L ∨ R ≤ x 0 ∨ x 1 ≤ B ∨ T ≤ x 1 → H (p, x) = v₀)
    {Φ : P → ℝ → E₂ → E₂}
    (hΦ : Qg ℝ ∞ (fun z : P × (ℝ × E₂) => Φ z.1 z.2.1 z.2.2))
    (oC : ∀ p x, Φ p 0 x = x)
    (an1 : ∀ p x t, Qi (fun s => Φ p s x) (H (p, Φ p t x)) t)
    (hcomp : ∀ p s t x, Φ p (s + t) x = Φ p s (Φ p t x)) :
    ∃ σ ρ κ : P × ℝ → ℝ,
      Qg ℝ ∞ σ ∧ Qg ℝ ∞ ρ ∧ Qg ℝ ∞ κ ∧
      (∀ p y, Φ p (σ (p, y)) (!₂[L, y]) = !₂[R, ρ (p, y)]) ∧
      (∀ p y, 0 < σ (p, y)) ∧
      (∀ p, Function.Bijective (fun y => ρ (p, y))) ∧
      (∀ p y, κ (p, ρ (p, y)) = y) ∧
      (∀ p y, ρ (p, κ (p, y)) = y) ∧
      (∀ p y, 0 < deriv (fun z => ρ (p, z)) y) ∧
      ∀ p y, y ≤ B ∨ T ≤ y → ρ (p, y) = y ∧ σ (p, y) = R - L := by
  obtain ⟨τL, hsL, hL, huL⟩ :=
    mx9 hH hne hfix L (Or.inl le_rfl) hΦ an1
  obtain ⟨τR, hsR, hR, huR⟩ :=
    mx9 hH hne hfix R (Or.inr le_rfl) hΦ an1
  let σ : P × ℝ → ℝ := fun z => τR (z.1, !₂[L, z.2])
  let ρ : P × ℝ → ℝ := fun z => Φ z.1 (σ z) (!₂[L, z.2]) 1
  let κ : P × ℝ → ℝ := fun z => Φ z.1 (τL (z.1, !₂[R, z.2])) (!₂[R, z.2]) 1
  have hpoint (c : ℝ) : Qg ℝ ∞ (fun z : P × ℝ => (!₂[c, z.2] : E₂)) := by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_snd
  have hsσ : Qg ℝ ∞ σ := hsR.comp (contDiff_fst.prodMk (hpoint L))
  have hsρ : Qg ℝ ∞ ρ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp
      (hΦ.comp (contDiff_fst.prodMk (hsσ.prodMk (hpoint L))))
  have hsκ : Qg ℝ ∞ κ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp
      (hΦ.comp (contDiff_fst.prodMk
        ((hsL.comp (contDiff_fst.prodMk (hpoint R))).prodMk (hpoint R))))
  have mD (p : P) (y : ℝ) :
      Φ p (σ (p, y)) (!₂[L, y]) = !₂[R, ρ (p, y)] := by
    ext i
    fin_cases i
    · exact hR p (!₂[L, y])
    · rfl
  have z1B (p : P) (y : ℝ) :
      Φ p (τL (p, !₂[R, y])) (!₂[R, y]) = !₂[L, κ (p, y)] := by
    ext i
    fin_cases i
    · exact hL p (!₂[R, y])
    · rfl
  have hinv (p : P) (t : ℝ) (x : E₂) : Φ p (-t) (Φ p t x) = x := by
    rw [← hcomp, neg_add_cancel, oC]
  have hleft (p : P) (y : ℝ) : κ (p, ρ (p, y)) = y := by
    have wL : Φ p (-σ (p, y)) (!₂[R, ρ (p, y)]) = !₂[L, y] := by
      rw [← mD]
      exact hinv p (σ (p, y)) (!₂[L, y])
    have ht : τL (p, !₂[R, ρ (p, y)]) = -σ (p, y) := by
      symm
      apply huL
      rw [wL]
      rfl
    change Φ p (τL (p, !₂[R, ρ (p, y)])) (!₂[R, ρ (p, y)]) 1 = y
    rw [ht, wL]
    rfl
  have hright (p : P) (y : ℝ) : ρ (p, κ (p, y)) = y := by
    have wL : Φ p (-τL (p, !₂[R, y])) (!₂[L, κ (p, y)]) = !₂[R, y] := by
      rw [← z1B]
      exact hinv p (τL (p, !₂[R, y])) (!₂[R, y])
    have ht : σ (p, κ (p, y)) = -τL (p, !₂[R, y]) := by
      symm
      apply huR
      rw [wL]
      rfl
    change Φ p (σ (p, κ (p, y))) (!₂[L, κ (p, y)]) 1 = y
    rw [ht, wL]
    rfl
  have hbij (p : P) : Function.Bijective (fun y => ρ (p, y)) :=
    ⟨(show Function.LeftInverse (fun y => κ (p, y)) (fun y => ρ (p, y)) from
      hleft p).injective,
      (show Function.RightInverse (fun y => κ (p, y)) (fun y => ρ (p, y)) from
        hright p).surjective⟩
  have hHp (p : P) : Qg ℝ ∞ (fun x => H (p, x)) :=
    hH.comp (contDiff_const.prodMk contDiff_id)
  have mo (p : P) (y : ℝ) : 0 < σ (p, y) := by
    by_contra! hn
    have heq := Poincare.ODE.Plane.j87 (hHp p)
      (an1 p (!₂[L, y])) (a := 0)
      (fun x hx => hfix p x (Or.inl hx))
      (by simp only [oC, Matrix.cons_val_zero]; exact le_rfl)
      (-σ (p, y)) (neg_nonneg.mpr hn)
    have hx := congrArg (fun x : E₂ => x 0) heq
    simp only [zero_sub, neg_neg, oC, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_one] at hx
    have hr := hR p (!₂[L, y])
    change Φ p (σ (p, y)) (!₂[L, y]) 0 = R at hr
    linarith
  have abY (p : P) (y : ℝ) (hy : y ≤ B ∨ T ≤ y) :
      ρ (p, y) = y ∧ σ (p, y) = R - L := by
    have w8 (s : ℝ) : Φ p s (!₂[L, y]) = (!₂[L, y] : E₂) + s • v₀ := by
      have hder (t : ℝ) : Qi (fun u => (!₂[L, y] : E₂) + u • v₀)
          (H (p, (!₂[L, y] : E₂) + t • v₀)) t := by
        rw [hfix p _ (Or.inr (Or.inr (by simpa using hy)))]
        simpa using ((hasDerivAt_id t).smul_const v₀).const_add (!₂[L, y] : E₂)
      exact Poincare.ODE.dsG isOpen_univ (hHp p).contDiffOn
        isOpen_univ isPreconnected_univ
        (fun t _ => ⟨mem_univ _, an1 p (!₂[L, y]) t⟩)
        (fun t _ => ⟨mem_univ _, hder t⟩) (mem_univ 0)
        (by simp [oC]) (mem_univ s)
    have ht : σ (p, y) = R - L := by
      symm
      apply huR
      rw [w8]
      simp
    refine ⟨?_, ht⟩
    change Φ p (σ (p, y)) (!₂[L, y]) 1 = y
    rw [w8]
    simp
  have qBW (p : P) : Qg ℝ ∞ (fun y => ρ (p, y)) :=
    hsρ.comp (contDiff_const.prodMk contDiff_id)
  have z1C (p : P) : Qg ℝ ∞ (fun y => κ (p, y)) :=
    hsκ.comp (contDiff_const.prodMk contDiff_id)
  have hmono (p : P) : StrictMono (fun y => ρ (p, y)) := by
    rcases (qBW p).continuous.strictMono_of_inj (hbij p).injective with h | h
    · exact h
    · have he := h (show B - 1 < B by linarith)
      change ρ (p, B) < ρ (p, B - 1) at he
      rw [(abY p B (Or.inl le_rfl)).1,
        (abY p (B - 1) (Or.inl (by linarith))).1] at he
      linarith
  have hderiv (p : P) (y : ℝ) : 0 < deriv (fun z => ρ (p, z)) y := by
    have hρd := ((qBW p).differentiable (by simp) y).hasDerivAt
    have hκd := ((z1C p).differentiable (by simp) (ρ (p, y))).hasDerivAt
    have hd := hκd.comp y hρd
    have he : ((fun z => κ (p, z)) ∘ fun z => ρ (p, z)) = id :=
      funext (hleft p)
    rw [he] at hd
    have hmul := hd.unique (hasDerivAt_id y)
    have hn : deriv (fun z => ρ (p, z)) y ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hmul
      exact zero_ne_one hmul
    exact lt_of_le_of_ne (hmono p).monotone.deriv_nonneg hn.symm
  exact ⟨σ, ρ, κ, hsσ, hsρ, hsκ, mD, mo, hbij, hleft, hright, hderiv, abY⟩
omit [CompleteSpace P] in
theorem z1E
    {ρ κ : P × ℝ → ℝ} (hρ : Qg ℝ ∞ ρ) (hκ : Qg ℝ ∞ κ)
    (hright : ∀ p y, ρ (p, κ (p, y)) = y)
    (hpos : ∀ p y, 0 < deriv (fun z => ρ (p, z)) y) :
    ∀ p y, 0 < deriv (fun z => κ (p, z)) y := by
  intro p y
  have hsρ : Qg ℝ ∞ (fun z => ρ (p, z)) :=
    hρ.comp (contDiff_const.prodMk contDiff_id)
  have hsκ : Qg ℝ ∞ (fun z => κ (p, z)) :=
    hκ.comp (contDiff_const.prodMk contDiff_id)
  have hd := ((hsρ.differentiable (by simp) (κ (p, y))).hasDerivAt).comp y
    (hsκ.differentiable (by simp) y).hasDerivAt
  have he : ((fun z => ρ (p, z)) ∘ fun z => κ (p, z)) = id := funext (hright p)
  rw [he] at hd
  have hmul := hd.unique (hasDerivAt_id y)
  have yI := hpos p (κ (p, y))
  nlinarith
end Poincare.Manifold.dsF
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
variable {E : Type*} [Qm E] [Qu Real E]
  [FiniteDimensional Real E]
theorem zGu
    {r c : Real} (hc : 0 < c) (hc1 : c ≤ 1)
    (f : E -> E) (hf : Qg Real ∞ f)
    (hinj : InjOn f (closedBall 0 r))
    (hder : ∀ x ∈ closedBall (0 : E) r,
      Function.Bijective (fderiv Real f x)) :
    ∃ F : Qs 𝓘(Real, E) 𝓘(Real, E) E E ∞,
      (∃ K : Set E, Ql K ∧ ∀ x ∉ K, F x = x) ∧
      ∀ x ∈ closedBall (0 : E) r, F (f x) = f (c • x) := by
  let d : Real -> Real := fun t => 1 - t + t * c
  let G : Real × E -> E := fun p => f (d p.1 • p.2)
  have hd (t : Real) (ht : t ∈ Icc (0 : Real) 1) : 0 < d t ∧ d t ≤ 1 := by
    dsimp [d]
    constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hc1),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hc1)]
  have hball (t : Real) (ht : t ∈ Icc (0 : Real) 1)
      (x : E) (hx : x ∈ closedBall (0 : E) r) : d t • x ∈ closedBall (0 : E) r := by
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hd t ht).1]
    exact (mul_le_mul_of_nonneg_right (hd t ht).2 (norm_nonneg x)).trans (by simpa using hx)
  have hG : Qg Real ∞ G := hf.comp
    (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)).smul
      contDiff_snd)
  have hGi (t : Real) (ht : t ∈ Icc (0 : Real) 1) :
      InjOn (fun x => G (t, x)) (closedBall 0 r) := by
    intro x hx y hy hxy
    exact (LinearEquiv.smulOfNeZero Real E (d t) (hd t ht).1.ne').injective
      (hinj (hball t ht x hx) (hball t ht y hy) hxy)
  have hGd (t : Real) (ht : t ∈ Icc (0 : Real) 1)
      (x : E) (hx : x ∈ closedBall (0 : E) r) :
      Function.Bijective (fderiv Real (fun y => G (t, y)) x) := by
    have heq : fderiv Real (fun y => G (t, y)) x =
        (fderiv Real f (d t • x)).comp (d t • ContinuousLinearMap.id Real E) :=
      ((hf.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul (d t))).fderiv
    rw [heq]
    exact (hder _ (hball t ht x hx)).comp
      (LinearEquiv.smulOfNeZero Real E (d t) (hd t ht).1.ne').bijective
  obtain ⟨dQ, _, _, ⟨K, hK, hfix⟩, aR1⟩ :=
    qs4 (isCompact_closedBall 0 r) G hG hGi hGd
  refine ⟨dQ 1, ⟨K, hK, hfix 1⟩, ?_⟩
  intro x hx
  simpa [G, d] using aR1 1 (show (1 : Real) ∈ Icc 0 1 by simp) x hx
theorem qta
    {r : Real} (hr : 0 < r)
    (f : E -> E) (hf : Qg Real ∞ f)
    (hinj : InjOn f (closedBall 0 r))
    (hder : ∀ x ∈ closedBall (0 : E) r,
      Function.Bijective (fderiv Real f x)) :
    ∃ F : Qs 𝓘(Real, E) 𝓘(Real, E) E E ∞,
      ∀ x ∈ closedBall (0 : E) r, F x = f x := by
  have h0 : (0 : E) ∈ closedBall (0 : E) r := mem_closedBall_self hr.le
  obtain ⟨delta, hdelta, Psi, _, _, _, aMq⟩ :=
    zGi f hf (hder 0 h0)
  let c : Real := min 1 (delta / r)
  have hc : 0 < c := lt_min zero_lt_one (div_pos hdelta hr)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcr : c * r ≤ delta := (le_div_iff₀ hr).mp (min_le_right _ _)
  obtain ⟨P, _, hP⟩ := zGu hc hc1 f hf hinj hder
  let A : E ≃L[Real] E := ContinuousLinearEquiv.ofBijective (fderiv Real f 0)
    (LinearMap.ker_eq_bot.mpr (hder 0 h0).1) (LinearMap.range_eq_top.mpr (hder 0 h0).2)
  let B : E ≃L[Real] E := (LinearEquiv.smulOfNeZero Real E c hc.ne').toContinuousLinearEquiv
  let T : Qs 𝓘(Real, E) 𝓘(Real, E) E E ∞ := {
    toEquiv := Equiv.addRight (-f 0)
    contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
    contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  let Q := (((P.trans T).trans (Psi 1)).trans A.symm.toDiffeomorph).trans B.symm.toDiffeomorph
  have hQ (x : E) (hx : x ∈ closedBall (0 : E) r) : Q (f x) = x := by
    have hcx : c • x ∈ closedBall (0 : E) delta := by
      rw [mem_closedBall, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_left hx hc.le).trans hcr
    change B.symm (A.symm (Psi 1 (P (f x) + -f 0))) = x
    rw [hP x hx, ← sub_eq_add_neg, aMq 1 (by simp) _ hcx]
    simp only [sub_self, zero_smul, one_smul, zero_add]
    change B.symm (A.symm (A (c • x))) = x
    rw [A.symm_apply_apply]
    exact B.symm_apply_apply x
  refine ⟨Q.symm, ?_⟩
  intro x hx
  apply Q.injective
  change Q (Q.symm x) = Q (f x)
  rw [Q.apply_symm_apply, hQ x hx]
theorem iHj
    {r : Real} (hr : 0 < r) (f : E -> E)
    (hinj : InjOn f (closedBall 0 r))
    (hloc : ∀ x ∈ closedBall (0 : E) r,
      IsLocalDiffeomorphAt 𝓘(Real, E) 𝓘(Real, E) ∞ f x) :
    ∃ F : Qs 𝓘(Real, E) 𝓘(Real, E) E E ∞,
      ∀ x ∈ closedBall (0 : E) r, F x = f x := by
  let U := {x | IsLocalDiffeomorphAt 𝓘(Real, E) 𝓘(Real, E) ∞ f x}
  obtain ⟨g, V, hg, hV, hball, _, hgf⟩ :=
    Poincare.Analysis.do3 (isCompact_closedBall 0 r)
      (Poincare.moR (f := f)) hloc f
      (fun x (hx : x ∈ U) => hx.contMDiffAt.contDiffAt.contDiffWithinAt)
  have hder (x : E) (hx : x ∈ closedBall 0 r) :
      Function.Bijective (fderiv Real g x) := by
    have heq : g =ᶠ[𝓝 x] f := Filter.eventuallyEq_of_mem (hV.mem_nhds (hball hx)) hgf
    rw [heq.fderiv_eq]
    have h := ((hloc x hx).mfderivToContinuousLinearEquiv (by simp)).bijective
    change Function.Bijective (mfderiv 𝓘(Real, E) 𝓘(Real, E) f x) at h
    simpa only [mfderiv_eq_fderiv, TangentSpace] using h
  obtain ⟨F, hF⟩ := qta hr g hg
    (fun x hx y hy hxy => hinj hx hy
      ((hgf (hball hx)).symm.trans (hxy.trans (hgf (hball hy))))) hder
  exact ⟨F, fun x hx => (hF x hx).trans (hgf (hball hx))⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
variable {E A H M : Type*} [Qm E] [Qu Real E]
  [FiniteDimensional Real E] [Qm A] [Qu Real A]
  [Qc H] [Qc M] [Qe H M] [T2Space M]
  {I : ModelWithCorners Real A H}
theorem mpn
    (e d : Qo E M)
    (he : Qd 𝓘(Real, E) I ∞ e e.source)
    (hei : Qd I 𝓘(Real, E) ∞ e.symm e.target)
    (hd : Qd 𝓘(Real, E) I ∞ d d.source)
    (hdi : Qd I 𝓘(Real, E) ∞ d.symm d.target)
    (he0 : (0 : E) ∈ e.source) (hd0 : (0 : E) ∈ d.source)
    (hcenter : e 0 = d 0) :
    ∃ r : Real, 0 < r ∧ ∃ L : E ≃L[Real] E,
      ∃ K : Set M, Ql K ∧ K ⊆ d.target ∧
      ∃ dQ : Real -> Qs I I M M ∞,
      (∀ x, dQ 0 x = x) ∧
      Qk (𝓘(Real, Real).prod I) I ∞ (fun p : Real × M => dQ p.1 p.2) ∧
      (∀ t x, x ∉ K -> dQ t x = x) ∧
      MapsTo L (closedBall (0 : E) r) d.source ∧
      ∀ x ∈ closedBall (0 : E) r, dQ 1 (e x) = d (L x) := by
  let C := e.trans d.symm
  have hC0 : (0 : E) ∈ C.source := by
    refine ⟨he0, ?_⟩
    change e 0 ∈ d.target
    rw [hcenter]
    exact d.map_source hd0
  have hC : Qd 𝓘(Real, E) 𝓘(Real, E) ∞ C C.source :=
    hdi.comp (he.mono inter_subset_left) inter_subset_right
  have hCi : Qd 𝓘(Real, E) 𝓘(Real, E) ∞ C.symm C.target :=
    hei.comp (hd.mono inter_subset_left) inter_subset_right
  let D : PartialDiffeomorph 𝓘(Real, E) 𝓘(Real, E) E E ∞ := {
    toPartialEquiv := C.toPartialEquiv
    open_source := C.open_source
    open_target := C.open_target
    contMDiffOn_toFun := hC
    contMDiffOn_invFun := hCi }
  have hlocal : IsLocalDiffeomorphAt 𝓘(Real, E) 𝓘(Real, E) ∞ C 0 :=
    ⟨D, hC0, fun _ _ => rfl⟩
  have hCb : Function.Bijective (fderiv Real C 0) := by
    have H := (hlocal.mfderivToContinuousLinearEquiv (by simp)).bijective
    change Function.Bijective (mfderiv 𝓘(Real, E) 𝓘(Real, E) C 0) at H
    simpa only [mfderiv_eq_fderiv, TangentSpace] using H
  obtain ⟨G, V, hG, hV, h0V, hVC, hGC⟩ :=
    Poincare.Analysis.do3 isCompact_singleton C.open_source
      (singleton_subset_iff.mpr hC0) C (by
        intro x hx
        exact (hC.contMDiffAt (C.open_source.mem_nhds hx)).contDiffAt.contDiffWithinAt)
  have hG0 : G 0 = 0 := by
    rw [hGC (h0V (mem_singleton 0))]
    change d.symm (e 0) = 0
    rw [hcenter, d.left_inv hd0]
  have hGb : Function.Bijective (fderiv Real G 0) := by
    have heq : G =ᶠ[𝓝 (0 : E)] C := by
      filter_upwards [hV.mem_nhds (h0V (mem_singleton 0))] with x hx
      exact hGC hx
    rw [heq.fderiv_eq]
    exact hCb
  obtain ⟨rho, jD, S, hS, hSd, Q, hQ0, hQs, a16, zGm⟩ :=
    zGj G hG hGb d.open_source hd0
  obtain ⟨delta, hdelta, ixY⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (h0V (mem_singleton 0)))
  let r := min rho delta
  have hr : 0 < r := lt_min jD hdelta
  let L : E ≃L[Real] E := ContinuousLinearEquiv.ofBijective (fderiv Real G 0)
    (LinearMap.ker_eq_bot.mpr hGb.1) (LinearMap.range_eq_top.mpr hGb.2)
  obtain ⟨hK, hKd, dQ, hi, hs, hfix, jU⟩ :=
    iIs d hd hdi hS hSd Q hQ0 hQs a16
  have hxV (x : E) (hx : x ∈ closedBall (0 : E) r) : x ∈ V :=
    ixY (closedBall_subset_closedBall (min_le_right _ _) hx)
  have hxC (x : E) (hx : x ∈ closedBall (0 : E) r) : x ∈ C.source := hVC (hxV x hx)
  have qs6 (x : E) (hx : x ∈ closedBall (0 : E) r) : G x ∈ d.source := by
    rw [hGC (hxV x hx)]
    exact d.map_target (hxC x hx).2
  have aR1 (x : E) (hx : x ∈ closedBall (0 : E) r) : Q 1 (G x) = L x := by
    have h := zGm 1 (show (1 : Real) ∈ Icc 0 1 by simp) x
      (closedBall_subset_closedBall (min_le_left _ _) hx)
    change Q 1 (G x) = fderiv Real G 0 x
    simpa only [hG0, sub_zero, sub_self, zero_smul, one_smul, zero_add] using h
  refine ⟨r, hr, L, d '' S, hK, hKd, dQ, hi, hs, hfix, ?_, ?_⟩
  · intro x hx
    by_contra hout
    have hnot : L x ∉ S := fun h => hout (hSd h)
    have ayt : L x = G x := (Q 1).injective ((a16 1 (L x) hnot).trans (aR1 x hx).symm)
    exact hout (ayt.symm ▸ qs6 x hx)
  intro x hx
  have heG : d (G x) = e x := by
    rw [hGC (hxV x hx)]
    exact d.right_inv (hxC x hx).2
  rw [← heG, jU 1 (G x) (qs6 x hx), aR1 x hx]
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev P2 := Real × E2
theorem zGE
    {r R : Real} (hr : 0 < r) (hrR : r < R)
    {U : Set E2} (hU : IsOpen U) (f : Real × S1 -> E2)
    (hf : Qk (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞ f)
    (hemb : ∀ t ∈ Icc (-r) r,
      _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (fun p : S1 => f (t, p)))
    (htrace : ∀ t ∈ Icc (-r) r, ∀ p : S1, f (t, p) ∈ U) :
    ∃ K : Set E2, Ql K ∧ K ⊆ U ∧
      ∃ F : Qs 𝓘(Real, P2) 𝓘(Real, P2) P2 P2 ∞,
        (∀ z, (F z).1 = z.1) ∧
        (∀ x, F (0, x) = (0, x)) ∧
        (∀ z ∉ closedBall (0 : Real) R ×ˢ K, F z = z) ∧
        ∀ t ∈ Icc (-r) r, ∀ p : S1, F (t, f (0, p)) = (t, f (t, p)) := by
  obtain ⟨K, hK, hKU, dQ, _, hs, hfix, aR1⟩ :=
    zGt
      (by linarith : -r ≤ r) hU f hf hemb htrace
  let Psi (t : Real) := (dQ 0).symm.trans (dQ t)
  have aMq : Qg Real ∞ (fun z : P2 => Psi z.1 z.2) :=
    hs.comp (contDiff_fst.prodMk ((dQ 0).symm.contMDiff.contDiff.comp contDiff_snd))
  have bWb (x : E2) : Psi 0 x = x := (dQ 0).apply_symm_apply x
  have eYh (t : Real) (x : E2) (hx : x ∉ K) : Psi t x = x := by
    have hsymm : (dQ 0).symm x = x := by
      apply (dQ 0).injective
      change dQ 0 ((dQ 0).symm x) = dQ 0 x
      rw [(dQ 0).apply_symm_apply, hfix 0 x hx]
    change dQ t ((dQ 0).symm x) = x
    rw [hsymm, hfix t x hx]
  obtain ⟨F, ju, hF, _, arE⟩ :=
    msL Psi aMq bWb hK eYh hr hrR
  refine ⟨K, hK, hKU, F, ju, ?_, arE, ?_⟩
  · intro x
    rw [hF 0 (mem_closedBall_self hr.le), bWb]
  · intro t ht p
    have htb : t ∈ closedBall (0 : Real) r := by
      simpa only [mem_closedBall, Real.dist_eq, sub_zero] using abs_le.mpr ht
    rw [hF t htb]
    congr 1
    change dQ t ((dQ 0).symm (f (0, p))) = f (t, p)
    rw [← aR1 0 (by constructor <;> linarith) p, (dQ 0).symm_apply_apply]
    exact aR1 t ht p
end Poincare.Manifold.kG
end
end
