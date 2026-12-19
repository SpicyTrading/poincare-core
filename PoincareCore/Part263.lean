/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Order.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Mathlib.Data.List.Chain
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.Prod
import Mathlib.Topology.NhdsWithin
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import PoincareCore.Part260
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => TangentSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => NormedSpace
local notation:max "Qi" => MDifferentiableAt
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => ContDiffOn
local notation:max "Ql" => IsCompact
local notation:max "Qm" => MeasurableSpace
local notation:max "Qn" => TangentBundle
local notation:max "Qo" => ContDiffAt
local notation:max "Qp" => ContDiff
local notation:max "Qq" => NontriviallyNormedField
local notation:max "Qr" => HasDerivAt
local notation:max "Qs" => ContMDiff
local notation:max "Qt" => ContMDiffAt
local notation:max "Qu" => BorelSpace
local notation:max "Qv" => UniqueDiffOn
local notation:max "Qw" => Continuous
local notation:max "Qx" => Diffeomorph
local notation:max "Qy" => ConnectedSpace
local notation:max "Qz" => PartialDiffeomorph
local notation:max "Ja" => DifferentiableAt
local notation:max "Jb" => TendstoUniformlyOn
local notation:max "Jc" => LocallyConnectedSpace
local notation:max "Jd" => MetricSpace
local notation:max "Je" => LocallyCompactSpace
local notation:max "Jf" => StrictMono
local notation:max "Jg" => OpenPartialHomeomorph
local notation:max "Jh" => NoncompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Filter
open scoped Topology
namespace PoincareMT
theorem uoe
    {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [CompleteSpace E]
    {S : Set X} {v : ℕ → X → E} {C alpha : ℝ} (hC : 0 ≤ C) (aal : 0 < alpha)
    (hcont : ∀ j, ContinuousOn (v j) S)
    (hstep : ∀ j x, x ∈ S →
      dist (v j x) (v (j + 1) x) ≤ C * ((1 / 16 : ℝ) ^ alpha) ^ j)
    (hlip : ∀ j x, x ∈ S → ∀ y, y ∈ S →
      dist (v j x) (v j y) ≤ C * (16 * (1 / 16 : ℝ) ^ alpha) ^ j * dist x y) :
    let q := (1 / 16 : ℝ) ^ alpha
    ∃ V : X → E, TendstoUniformlyOn v V atTop S ∧ ContinuousOn V S ∧
      (∀ j x, x ∈ S → dist (v j x) (V x) ≤ C / (1 - q) * q ^ j) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 →
        dist (V x) (V y) ≤ (2 * C / (1 - q) + C) / q * (dist x y) ^ alpha := by
  intro q
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 16) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) aal
  let V : X → E := fun x => limUnder atTop (fun j => v j x)
  have ht (x : X) (hx : x ∈ S) : Tendsto (fun j => v j x) atTop (𝓝 (V x)) :=
    (cauchySeq_of_le_geometric q C hq1 (fun j => hstep j x hx)).tendsto_limUnder
  have zL (j : ℕ) (x : X) (hx : x ∈ S) :
      dist (v j x) (V x) ≤ C / (1 - q) * q ^ j := by
    have h := dist_le_of_le_geometric_of_tendsto q C hq1
      (fun k => hstep k x hx) (ht x hx) j
    exact h.trans_eq (by ring)
  have hlim : Tendsto (fun j : ℕ => C / (1 - q) * q ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul (C / (1 - q))
  have hunif : TendstoUniformlyOn v V atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro epsilon hepsilon
    filter_upwards [hlim.eventually_lt_const hepsilon] with j hj x hx
    have hh : dist (V x) (v j x) ≤ C / (1 - q) * q ^ j := by
      simpa only [dist_comm] using zL j x hx
    exact hh.trans_lt hj
  refine ⟨V, hunif, hunif.continuousOn (Eventually.of_forall hcont).frequently, zL, ?_⟩
  intro x hx y hy hxy1
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow aal.ne']
  have hd : 0 < dist x y := dist_pos.mpr hxy
  obtain ⟨j, cku, cGq⟩ := exists_nat_pow_near_of_lt_one hd hxy1
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 / 16 : ℝ) < 1)
  have hpow : (16 * q) ^ j * (1 / 16 : ℝ) ^ j = q ^ j := by
    rw [← mul_pow]
    congr 1
    ring
  have hbound : dist (V x) (V y) ≤ (2 * C / (1 - q) + C) * q ^ j := by
    have htri := dist_triangle4 (V x) (v j x) (v j y) (V y)
    have he1 := zL j x hx
    have he2 := zL j y hy
    have hl := (hlip j x hx y hy).trans
      (mul_le_mul_of_nonneg_left cGq (by positivity : 0 ≤ C * (16 * q) ^ j))
    rw [mul_assoc, hpow] at hl
    rw [dist_comm (V x) (v j x)] at htri
    exact (htri.trans (add_le_add (add_le_add he1 hl) he2)).trans_eq (by ring)
  have hroot : q ^ (j + 1) < (dist x y) ^ alpha := by
    have hh := Real.rpow_lt_rpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) _)
      cku aal
    simpa only [q, ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 16)] using hh
  have bj8 : q ^ j ≤ (dist x y) ^ alpha / q := by
    apply (le_div_iff₀ hq).mpr
    simpa only [pow_succ] using hroot.le
  exact hbound.trans ((mul_le_mul_of_nonneg_left bj8
    (by positivity : 0 ≤ 2 * C / (1 - q) + C)).trans_eq (by ring))
end PoincareMT
end
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (kYY)
end PoincareMT.Proofs.M09
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
private theorem ofV (hc : aeE F c)
    {K0 K1 K2 R : ℝ} (af6 : awg F K0 K1 K2)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo a b)
    (hR : abB F c t x ≤ R) :
    |ajm F c t x + abB F c t x| ≤ K2 + R := by
  have hunit := (bxQ F c hc (Ioo_subset_Icc_self ht) x).le
  have m5 : |ajm F c t x| ≤ K2 :=
    af6.e4 t (Ioo_subset_Icc_self ht) (c x t)
      (afv F c t x) (afv F c t x) hunit hunit
  calc
    _ ≤ |ajm F c t x| + |abB F c t x| := abs_add_le _ _
    _ = |ajm F c t x| + abB F c t x := by
      rw [abs_of_nonneg (bOJ F c t x)]
    _ ≤ K2 + R := add_le_add m5 hR
theorem kWJ (hc : aeE F c)
    {K0 K1 K2 R : ℝ} (af6 : awg F K0 K1 K2)
    (x : ℝ) (hR : ∀ r ∈ Ioo a b, abB F c r x ≤ R)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    IntervalIntegrable
      (fun r => ajm F c r x + abB F c r x) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst]
  have sO : Qw (fun r : ℝ => (x, r)) := continuous_const.prodMk continuous_id
  have ahv : Qj (fun z : ℝ × ℝ =>
      ajm F c z.2 z.1 + abB F c z.2 z.1)
      (univ ×ˢ Ioo a b) := (czi F c hc).continuousOn
  have hmaps : MapsTo (fun r : ℝ => (x, r)) (Ioo s t) (univ ×ˢ Ioo a b) := by
    intro r hr
    exact ⟨mem_univ _, hs.1.trans_lt hr.1, hr.2.trans_le ht.2⟩
  have hcont : Qj
      (fun r => ajm F c r x + abB F c r x) (Ioo s t) := by
    simpa +instances only [Function.comp_def] using!
      ahv.comp sO.continuousOn hmaps
  apply (integrable_const (K2 + R)).mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs]
  have hr' : r ∈ Ioo a b := ⟨hs.1.trans_lt hr.1, hr.2.trans_le ht.2⟩
  exact ofV F c hc af6 x hr' (hR r hr')
theorem jo2 (hc : aeE F c)
    {K0 K1 K2 R : ℝ} (af6 : awg F K0 K1 K2)
    (x : ℝ) (hR : ∀ r ∈ Ioo a b, abB F c r x ≤ R)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    Real.log (oc F c t x) = Real.log (oc F c s x) -
      ∫ r in s..t, ajm F c r x + abB F c r x := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hcont : Qj (fun r => oc F c r x) (Icc s t) :=
    (bdE F c hc).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (by intro r hr; exact ⟨mem_univ _, hsub hr⟩)
  have hlog := hcont.log (fun r hr => (aDl F c hc (hsub hr) x).ne')
  have hderiv (r : ℝ) (hr : r ∈ Ioo s t) :
      Qr (fun r => Real.log (oc F c r x))
        (-(ajm F c r x + abB F c r x)) r := by
    have hr' : r ∈ Ioo a b := ⟨hs.1.trans_lt hr.1, hr.2.trans_le ht.2⟩
    have hv := (aDl F c hc (Ioo_subset_Icc_self hr') x).ne'
    convert! (czh F c hc hr' x).log hv using 1
    field_simp
  have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hlog hderiv
    (kWJ F c hc af6 x hR hs ht hst).neg
  rw [intervalIntegral.integral_neg] at avp
  linarith
theorem dy5 (hc : aeE F c)
    {K0 K1 K2 R : ℝ} (af6 : awg F K0 K1 K2)
    (x : ℝ) (hR : ∀ r ∈ Ioo a b, abB F c r x ≤ R)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    oc F c s x * Real.exp (-(K2 + R) * (t - s)) ≤ oc F c t x ∧
      oc F c t x ≤ oc F c s x * Real.exp ((K2 + R) * (t - s)) := by
  let I : ℝ := ∫ r in s..t,
    ajm F c r x + abB F c r x
  have hI : |I| ≤ (K2 + R) * (t - s) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a := s) (b := t) (C := K2 + R)
      (f := fun r => ajm F c r x + abB F c r x) (by
        filter_upwards [volume.ae_ne t] with r hrt
        intro hr
        rw [uIoc_of_le hst] at hr
        have hr' : r ∈ Ioo a b :=
          ⟨hs.1.trans_lt hr.1, (lt_of_le_of_ne hr.2 hrt).trans_le ht.2⟩
        rw [Real.norm_eq_abs]
        exact ofV F c hc af6 x hr' (hR r hr'))
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst), I] using h
  have heq : oc F c t x = oc F c s x * Real.exp (-I) := by
    calc
      _ = Real.exp (Real.log (oc F c t x)) :=
        (Real.exp_log (aDl F c hc ht x)).symm
      _ = Real.exp (Real.log (oc F c s x) - I) := by
        rw [jo2 F c hc af6 x hR hs ht hst]
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (aDl F c hc hs x)]
  rw [heq]
  constructor
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [(abs_le.mp hI).2])) (aPJ F c s x)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [(abs_le.mp hI).1])) (aPJ F c s x)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b T : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem jq5 (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : akG P.flow c (Icc a T))
    (hT : a < T) :
    Qj (fun z : ℝ × ℝ => aoD P c z.2 z.1) (univ ×ˢ Icc a T) := by
  let := P.charts.chartedSpace
  have hB := (oY.ck1 P).c8V.continuous.continuousOn.comp
    hc.continuous (fun _ _ => mem_univ _)
  have hpair := k0D P.flow c hc hT _ _
    hc.bbX hB
  have hinv := (h2j P.flow c hc hT).inv₀
    (fun z hz => (h1W P.flow c hc hz.2 z.1).ne')
  simpa only [Pi.mul_def, Pi.inv_def, aoD, afv,
    map_smul, smul_apply, smul_eq_mul] using hinv.mul hpair
theorem ojw (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : akG P.flow c (Icc a T))
    {t : ℝ} (ht : t ∈ Icc a T) (x : ℝ) : |aoD P c t x| ≤ 1 := by
  let := P.charts.chartedSpace
  let g := P.flow.metric t
  let p := c x t
  let S := afv P.flow c t x
  let B := P.charts.aWi p
  let : RiemannianBundle (Qe (𝓡 (n + 1)) : P.charts.Point → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hS : ‖S‖ = 1 := by
    rw [norm_eq_sqrt_real_inner]
    exact k0B P.flow c hc ht x
  have hB : ‖B‖ = 1 := by
    rw [norm_eq_sqrt_real_inner]
    change Real.sqrt (g.inner p B B) = 1
    rw [(oY.ck1 P).hP8]
    norm_num
  change |inner ℝ S B| ≤ 1
  calc
    _ ≤ ‖S‖ * ‖B‖ := abs_real_inner_le_norm S B
    _ = 1 := by rw [hS, hB, mul_one]
theorem tM4 (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : akG P.flow c (Icc a T))
    (hT : a < T) (hu : ∀ t ∈ Icc a T, ∀ x, 0 < aoD P c t x) (epsilon : ℝ) :
    Qj (fun z : ℝ × ℝ => bml P c epsilon z.2 z.1)
      (univ ×ˢ Icc a T) :=
  (ojx P.flow c hc hT epsilon).div
    (jq5 P c hc hT) (fun z hz => (hu z.2 hz.2 z.1).ne')
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qm M] [Qu M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qy M]
  {K : oz n M} {S : afq K}
theorem yB4
    (G : ahf S) (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hl : Qj l (univ ×ˢ Ioi (0 : ℝ)))
    (hl0 : ∀ z ∈ univ ×ˢ Ioi (0 : ℝ), 0 ≤ l z)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ χ : ℕ → G.limit.carrier.carrier → ℝ,
      (∀ j, Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ (χ j) ∧ HasCompactSupport (χ j) ∧
        ∀ x, χ j x ∈ Icc 0 1) ∧
      (∀ A : Set G.limit.carrier.carrier, Ql A →
        ∀ᶠ j in atTop, ∀ x ∈ A, χ j x = 1) ∧
      ∀ η : ℝ → ℝ, Qp ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo α β →
        Tendsto (fun j => bY.cbL.cSB G.limit.flow
          (fun z => z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z))
          (fun z => χ j z.1 * η z.2)) atTop (𝓝 0) := by
  obtain ⟨V, C, hV, _, hC, χ, hχ, hex, iCr, al5, _, _, aqc⟩ :=
    G.yB2 P hl hl0 hlim hα hαβ
  refine ⟨χ, hχ, iCr, ?_⟩
  intro η hη hηc hηs
  have hu : Qj (fun z : G.limit.carrier.carrier × ℝ =>
      z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z)) (univ ×ˢ Icc α β) :=
    (continuousOn_snd.rpow_const (fun z hz => Or.inl (hα.trans_le hz.2.1).ne')).mul
      ((hl.mono (prod_mono Subset.rfl (fun τ hτ => hα.trans_le hτ.1))).neg.rexp)
  have a7x : Tendsto (fun j : ℕ => C / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  apply bY.cbL.wlr
    G.limit.flow hαβ hV (fun τ hτ => by
      simpa only [interior_Iio, mem_Iio] using neg_neg_of_pos (hα.trans_le hτ.1))
    hu (fun τ hτ x => mul_nonneg (Real.rpow_nonneg (hα.trans_le hτ.1).le _)
      (Real.exp_nonneg _))
    (by simpa only [auP] using al5)
    χ (fun j => (hχ j).1) (fun j => (hχ j).2.1)
    (fun j => (hχ j).2.2) (fun x => tendsto_const_nhds.congr' (by
      filter_upwards [hex x] with j hj
      exact hj.symm))
    (B := fun j => C / ((j : ℝ) + 1)) (fun j => div_nonneg hC (by positivity))
    a7x ?_ hη hηc hηs
  intro j τ hτ
  exact G.yB1 P strictMono_id l hl hlim
    (hα.trans_le hτ.1) (hχ j).1 (hχ j).2.1
    (div_nonneg hC (by positivity))
    (by simpa only [auP] using aqc j τ hτ)
end PoincareMT.ahf
end
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
structure iDg
    (S : aew.{u})
    (k : ℕ) (A T B eta kappa r₀ : ℝ) extends
    aJN S k A T B eta where
  asd : ∀ s (hs : s ∈ Set.Icc (-T) 0)
    (x : ((S.flow k).slice (S.base k).1).carrier),
    x ∈ S.aj2 k A →
    chx
      (S.flow k) (embedding.aaF s hs x) kappa r₀
noncomputable def p8X
    {S : aew.{u}} {k : ℕ}
    {A T T' kappa r₀ B eta : ℝ}
    (e : bAW S k A T kappa r₀) (hT : T' < T)
    (kq : ∀ s (hs : s ∈ Icc (-T') 0)
      (x : ((S.flow k).slice (S.base k).1).carrier),
      x ∈ S.aj2 k A →
      |(S.flow k).aPX
        ((bDy.bMU e hT).aaF s hs x)| ≤
        B * S.scale k)
    (aDz : ∀ s (hs : s ∈ Icc (-T') 0)
      (x : ((S.flow k).slice (S.base k).1).carrier),
      x ∈ S.aj2 k A →
      let p := (bDy.bMU e hT).aaF s hs x
      ((S.flow k).connection p.1).agn p.2 ≤ eta * S.scale k) :
    aJN S k A T' B eta := {
  embedding := bDy.bMU e hT
  aL2 := fun h₀ x hx =>
    bDy.mfU e hT h₀ x hx
  apC := fun s hs x hx => kq s hs x hx
  bA1 := fun s hs x hx => aDz s hs x hx }
noncomputable def mf7
    {S : aew.{u}} {k : ℕ}
    {A T T' kappa r₀ B eta : ℝ}
    (e : bAW S k A T kappa r₀) (hT : T' < T)
    (kq : ∀ s (hs : s ∈ Icc (-T') 0)
      (x : ((S.flow k).slice (S.base k).1).carrier),
      x ∈ S.aj2 k A →
      |(S.flow k).aPX
        ((bDy.bMU e hT).aaF s hs x)| ≤
        B * S.scale k)
    (aDz : ∀ s (hs : s ∈ Icc (-T') 0)
      (x : ((S.flow k).slice (S.base k).1).carrier),
      x ∈ S.aj2 k A →
      let p := (bDy.bMU e hT).aaF s hs x
      ((S.flow k).connection p.1).agn p.2 ≤ eta * S.scale k) :
    iDg S k A T' B eta kappa r₀ := {
  embedding := bDy.bMU e hT
  aL2 := fun h₀ x hx =>
    bDy.mfU e hT h₀ x hx
  apC := fun s hs x hx => kq s hs x hx
  bA1 := fun s hs x hx => aDz s hs x hx
  asd := fun s hs x hx =>
    bDy.yM3 e hT s hs x hx }
end PoincareMT.M30
end
section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.RiemannianMetric.aHG
variable {M : Type*} [Qb M] [T3Space M]
  [Qy M] [Jh M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qm M] [Qu M] {g : RiemannianMetric 3 M}
theorem v9G
    (S : aHG g) (hc : mC g)
    (N : d9 g) (hN : N.epsilon ≤ buV)
    {r : ℝ} (hr : 0 ≤ r)
    (acH : r + (2 * Real.pi) * N.scale < (g.edist S.center N.center).toReal) :
    ∃ γ : ℝ → M, γ 0 ∈ N.lK ∧
      (g.edist (γ 0) N.center).toReal ≤ (2 * Real.pi) * N.scale ∧
      ∀ s t : ℝ, |s| ≤ r → |t| ≤ r →
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| := by
  classical
  let : Bundle.RiemannianBundle (Qe (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qe (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  obtain ⟨A, B, hA, hB, _, _, hdisj, hcover, hfA, _, hcompact, hp, _, _⟩ :=
    S.g7W hc N hN
  let C := (2 * Real.pi) * N.scale
  have hC : 0 ≤ C := mul_nonneg (by positivity) N.iO.le
  have hball := g.aEl hc N.center (r + C + 1)
  have hex : ∃ y, y ∉ closure A ∪ {z | g.edist N.center z ≤ ENNReal.ofReal (r + C + 1)} := by
    by_contra hn
    apply (hcompact.union hball).ne_univ
    push Not at hn
    exact Set.eq_univ_of_forall hn
  obtain ⟨y, hy⟩ := hex
  have hyA : y ∉ closure A := fun h => hy (Or.inl h)
  have dMk : r + C + 1 < (g.edist N.center y).toReal := by
    have hnot : ¬ g.edist N.center y ≤ ENNReal.ofReal (r + C + 1) :=
      fun h => hy (Or.inr h)
    by_contra hn
    exact hnot ((ENNReal.le_ofReal_iff_toReal_le (g.edist_ne_top _ _)
      (by linarith)).mpr (le_of_not_gt hn))
  have hyB : y ∈ B := by
    have hys : y ∉ N.lK := by
      rw [← hfA]
      exact fun h => hyA (frontier_subset_closure h)
    have v9H : y ∈ A ∪ B := by rwa [hcover]
    exact v9H.resolve_left (fun h => hyA (subset_closure h))
  have hpy : S.center ≠ y := by
    rintro rfl
    exact hyA (subset_closure hp)
  have hd : 0 < (g.edist S.center y).toReal :=
    ENNReal.toReal_pos (fun h => hpy (edist_eq_zero.mp h))
      (g.edist_ne_top _ _)
  obtain ⟨σ, hσ0, hσd, ow, _, hdist⟩ :=
    g.cGa hc S.center y hd
  let d := (g.edist S.center y).toReal
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have hlast : d ∈ Icc 0 d := ⟨hd.le, le_rfl⟩
  have mD : ∃ a ∈ Icc 0 d, σ a ∈ N.lK := by
    by_contra hn
    push Not at hn
    have hsub : σ '' Icc 0 d ⊆ A ∪ B := by
      rintro z ⟨a, ha, rfl⟩
      rw [hcover]
      exact hn a ha
    have hconn := isPreconnected_Icc.image σ ow.contMDiffOn.continuousOn
    have hleft := hconn.subset_left_of_subset_union hA hB hdisj hsub
      ⟨S.center, ⟨0, h0, hσ0⟩, hp⟩
    exact Set.disjoint_left.mp hdisj (hleft ⟨d, hlast, hσd⟩) hyB
  obtain ⟨a, ha, has⟩ := mD
  have hdiam : (g.edist (σ a) N.center).toReal ≤ C := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (N.bR1 has N.aay)
    change _ ≤ (ENNReal.ofReal C).toReal at h
    rwa [ENNReal.toReal_ofReal hC] at h
  have lqZ : (g.edist S.center (σ a)).toReal = a := by
    have h := hdist 0 h0 a ha
    rw [hσ0, zero_sub, abs_neg, abs_of_nonneg ha.1] at h
    rw [h, ENNReal.toReal_ofReal ha.1]
  have lq0 : (g.edist (σ a) y).toReal = d - a := by
    have h := hdist a ha d hlast
    rw [hσd, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha.2)] at h
    rw [h, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]
  have hleft : r < a := by
    have h := g.toReal_edist_triangle S.center (σ a) N.center
    rw [lqZ] at h
    change r + C < _ at acH
    linarith
  have hright : r < d - a := by
    have h := g.toReal_edist_triangle N.center (σ a) y
    rw [lq0, show g.edist N.center (σ a) = g.edist (σ a) N.center from
      edist_comm N.center (σ a)] at h
    linarith
  refine ⟨fun t => σ (t + a), by simpa only [zero_add] using has,
    by simpa only [zero_add] using hdiam, ?_⟩
  intro s t hs ht
  have hmem {u : ℝ} (hu : |u| ≤ r) : u + a ∈ Icc 0 d := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hu
    constructor <;> linarith
  simpa only [add_sub_add_right_eq_sub] using
    hdist (s + a) (hmem hs) (t + a) (hmem ht)
end PoincareMT.RiemannianMetric.aHG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
variable {M : Type*} [Qb M] [T3Space M]
  [Qy M] [Jh M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qm M] [Qu M]
theorem RiemannianMetric.aHG.v9g
    {g : RiemannianMetric 3 M} (S : RiemannianMetric.aHG g)
    (hc : mC g) (N : d9 g)
    (hN : N.epsilon ≤ buV) :
    S.center ∉ N.lK := by
  obtain ⟨A, B, _, _, _, _, _, hcover, _, _, _, hcenter, _, _⟩ :=
    S.g7W hc N hN
  have hmem : S.center ∈ A ∪ B := Or.inl hcenter
  rwa [hcover] at hmem
theorem RiemannianMetric.aHG.v9h
    {g : RiemannianMetric 3 M} (S : RiemannianMetric.aHG g)
    (hc : mC g) (N : d9 g)
    (hN : N.epsilon ≤ buV) :
    N.center ≠ S.center := by
  intro heq
  apply S.v9g hc N hN
  simpa only [heq] using N.aay
theorem RiemannianMetric.aHG.v9f
    [T2Space M] [SecondCountableTopology M]
    (K : oz 3 M) (S : RiemannianMetric.aHG (K.flow.metric 0))
    {epsilon : ℝ} (cQ : epsilon ≤ buV) :
    ¬ ∃ N : amh K 0 epsilon, N.center = S.center := by
  rintro ⟨N, hcenter⟩
  exact S.v9h (K.complete 0 le_rfl) N.adU
    (N.aZU.trans_le cQ) (N.bhz.trans hcenter)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.aFB.Positive
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qm M] [Qu M]
  [T2Space M] [T3Space M] [Qy M]
  {g : RiemannianMetric 3 M}
theorem pbv (N : d9 g) (p : M)
    {x : M} (hx : x ∈ N.lK) :
    (g.edist p N.center).toReal - (2 * Real.pi) * N.scale ≤ (g.edist p x).toReal ∧
      (g.edist p x).toReal ≤ (g.edist p N.center).toReal + (2 * Real.pi) * N.scale := by
  have hdiam := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (N.bR1 N.aay hx)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) N.iO.le)] at hdiam
  have h := abs_le.mp ((g.cYB p N.center x).trans hdiam)
  constructor <;> linarith
theorem v8C
    [Jh M] (S : RiemannianMetric.aHG g)
    (N : d9 g) {A B : Set M}
    (hA : IsOpen A) (hB : IsOpen B) (hdisjoint : Disjoint A B)
    (hcover : A ∪ B = N.lKᶜ) (hcenter : S.center ∈ A)
    {r : ℝ} (hr : 0 < r)
    (hinner : r ≤ (g.edist S.center N.center).toReal - (2 * Real.pi) * N.scale) :
    {x | (g.edist S.center x).toReal < r} ⊆ A := by
  have hsubset : {x | (g.edist S.center x).toReal < r} ⊆ A ∪ B := by
    intro x hx
    rw [hcover]
    intro eSe
    exact (not_lt_of_ge (hinner.trans (pbv N S.center eSe).1)) hx
  rcases (S.radial.sDm hr).isPreconnected.subset_or_subset
      hA hB hdisjoint hsubset with hleft | hright
  · exact hleft
  · have hp : S.center ∈ {x | (g.edist S.center x).toReal < r} := by
      simpa only [mem_ofPred_eq, RiemannianMetric.edist,
        Manifold.riemannianEDist_self, ENNReal.toReal_zero] using hr
    exact (Set.disjoint_left.mp hdisjoint hcenter (hright hp)).elim
theorem v8D
    [Jh M] (S : RiemannianMetric.aHG g)
    (N : d9 g) {A : Set M}
    (hcompact : Ql (closure A)) (afW : frontier A = N.lK)
    (hcenter : S.center ∈ A) :
    closure A ⊆ {x | (g.edist S.center x).toReal ≤
      (g.edist S.center N.center).toReal + (2 * Real.pi) * N.scale} := by
  obtain ⟨y, hy, hmax⟩ := hcompact.exists_isMaxOn ⟨S.center, subset_closure hcenter⟩
    (g.aSv S.center).continuousOn
  have hbound : (g.edist S.center y).toReal ≤
      (g.edist S.center N.center).toReal + (2 * Real.pi) * N.scale := by
    by_cases hyp : y = S.center
    · subst y
      simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self,
        ENNReal.toReal_zero]
      exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity) N.iO.le)
    · have lC9 : y ∈ frontier A := by
        refine ⟨hy, ?_⟩
        intro jKq
        apply S.radial.nQD hyp
        exact hmax.isLocalMax (Filter.mem_of_superset
          (isOpen_interior.mem_nhds jKq) (interior_subset.trans subset_closure))
      exact (pbv N S.center (afW ▸ lC9)).2
  exact fun x hx => (hmax hx).trans hbound
theorem v8E
    [Jh M] (S : RiemannianMetric.aHG g)
    (hc : mC g) (N : d9 g)
    (hN : N.epsilon ≤ buV) :
    ∃ A B : Set M,
      IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = N.lKᶜ ∧
      frontier A = N.lK ∧ frontier B = N.lK ∧
      Ql (closure A) ∧ S.center ∈ A ∧
      (∀ r : ℝ, 0 < r →
        r ≤ (g.edist S.center N.center).toReal - (2 * Real.pi) * N.scale →
        {x | (g.edist S.center x).toReal < r} ⊆ A) ∧
      closure A ⊆ {x | (g.edist S.center x).toReal ≤
        (g.edist S.center N.center).toReal + (2 * Real.pi) * N.scale} ∧
      ((N.region (-N.epsilon⁻¹) 0 ⊆ A ∧ N.region 0 N.epsilon⁻¹ ⊆ B) ∨
        (N.region (-N.epsilon⁻¹) 0 ⊆ B ∧ N.region 0 N.epsilon⁻¹ ⊆ A)) := by
  obtain ⟨A, B, hA, hB, hAc, hBc, hdisjoint, hcover, hfA, hfB, hcompact,
    hcenter, _, ao6⟩ := S.g7W hc N hN
  exact ⟨A, B, hA, hB, hAc, hBc, hdisjoint, hcover, hfA, hfB, hcompact,
    hcenter, fun _ hr hi => v8C S N hA hB hdisjoint hcover hcenter hr hi,
    v8D S N hcompact hfA hcenter, ao6⟩
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
set_option maxHeartbeats 2000000 in
theorem yTI [T2Space M]
    (hc : aeE F c) {t : ℝ} (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    am2 F c t (abB F c t) x =
      2 * (F.metric t).inner (c x t)
        (arh F c t (fun y =>
          arh F c t (adK F c t) y) x)
        (adK F c t x) +
      2 * (F.metric t).inner (c x t)
        (arh F c t (adK F c t) x)
        (arh F c t (adK F c t) x) := by
  let Ω : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo a b
  let D := F.connection t
  let H : (y : ℝ) → Qe (𝓡 n) (c y t) :=
    fun y => adK F c t y
  let B : (y : ℝ) → Qe (𝓡 n) (c y t) :=
    fun y => arh F c t (adK F c t) y
  let C : (y : ℝ) → Qe (𝓡 n) (c y t) :=
    fun y => arh F c t B y
  have alA : 0 < oc F c t x :=
    aDl F c hc (Ioo_subset_Icc_self ht) x
  have mhh : adf D (fun y => c y t) H x =
      oc F c t x • B x := by
    dsimp only [B, arh]
    rw [smul_smul, mul_inv_cancel₀ alA.ne', one_smul]
  have aPM (y : ℝ) :
      ab4 F c t (abB F c t) y =
        2 * (F.metric t).inner (c y t) (B y) (H y) := by
    have hv : oc F c t y ≠ 0 :=
      (aDl F c hc (Ioo_subset_Icc_self ht) y).ne'
    have hq := qaw F c hc ht y
    have hDx : adf D (fun z => c z t) H y =
        oc F c t y • B y := by
      dsimp only [B, arh]
      rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
    rw [ab4, hq.deriv]
    rw [hDx]
    simp only [map_smul, smul_apply, smul_eq_mul, H]
    field_simp
  have ewW := dlO F c hc
  have fIF := h3j F c hc
      (fun z => adK F c z.2 z.1) ewW
  have hmem : (x, t) ∈ Ω := ⟨mem_univ _, ht⟩
  have hopen : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have oD : Qi (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ))
      (fun y : ℝ => (y, t)) x :=
    (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
  have hγ : Qi (𝓘(ℝ, ℝ)) (𝓡 n)
      (fun y => c y t) x :=
    (((hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp x oD)
  have hH : Qi (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun y => (⟨c y t, H y⟩ : Qn (𝓡 n) M)) x := by
    have h := (((ewW.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp x oD)
    simpa only [Function.comp_def, H] using h
  have hB : Qi (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun y => (⟨c y t, B y⟩ : Qn (𝓡 n) M)) x := by
    have h := (((fIF.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp x oD)
    simpa only [Function.comp_def, B] using h
  have hpair := bSs D hγ hB hH
  have h3m : adf D (fun y => c y t) B x =
      oc F c t x • C x := by
    dsimp only [C, arh]
    rw [smul_smul, mul_inv_cancel₀ alA.ne', one_smul]
  have yTJ :
      Qr (fun y => ab4 F c t
        (abB F c t) y)
      (2 * ((F.metric t).inner (c x t)
          (adf D (fun y => c y t) B x) (H x) +
        (F.metric t).inner (c x t) (B x)
          (adf D (fun y => c y t) H x))) x := by
    rw [show (fun y => ab4 F c t
        (abB F c t) y) =
      (fun y => 2 * (F.metric t).inner (c y t) (B y) (H y)) from funext aPM]
    exact hpair.const_mul 2
  rw [am2, ab4, yTJ.deriv,
    h3m, mhh]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp
  ring
theorem gsi
    (hc : aeE F c) {t : ℝ} (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    (F.metric t).inner (c x t)
      (arh F c t (adK F c t) x)
      (arh F c t (adK F c t) x) =
      (F.metric t).inner (c x t) (bxT F c t x)
        (bxT F c t x) +
      abB F c t x ^ 2 := by
  let D := F.connection t
  let S : (y : ℝ) → Qe (𝓡 n) (c y t) :=
    fun y => afv F c t y
  let H : (y : ℝ) → Qe (𝓡 n) (c y t) :=
    fun y => adK F c t y
  let B : (y : ℝ) → Qe (𝓡 n) (c y t) :=
    fun y => arh F c t (adK F c t) y
  have alA : 0 < oc F c t x :=
    aDl F c hc (Ioo_subset_Icc_self ht) x
  have mhh : adf D (fun y => c y t) H x =
      oc F c t x • B x := by
    dsimp only [B, arh]
    rw [smul_smul, mul_inv_cancel₀ alA.ne', one_smul]
  have h3n : adf D (fun y => c y t) S x =
      oc F c t x • H x := by
    dsimp only [H, adK, arh]
    rw [smul_smul, mul_inv_cancel₀ alA.ne', one_smul]
  have hmem : (x, t) ∈ (Set.univ ×ˢ Set.Ioo a b : Set (ℝ × ℝ)) :=
    ⟨mem_univ _, ht⟩
  have hopen : IsOpen (Set.univ ×ˢ Set.Ioo a b : Set (ℝ × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have oD : Qi (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ))
      (fun y : ℝ => (y, t)) x :=
    (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
  have hγ := (((hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
    (by simp)).comp x oD)
  have ewW := dlO F c hc
  have hH := ((((ewW.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
    (by simp)).comp x oD))
  have hS := (dO3 F c hc (Ioo_subset_Icc_self ht) x).mdifferentiableAt
    (by simp)
  have hγ' : Qi (𝓘(ℝ, ℝ)) (𝓡 n)
      (fun y => c y t) x := by simpa only [Function.comp_def] using hγ
  have hH' : Qi (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun y => (⟨c y t, H y⟩ : Qn (𝓡 n) M)) x := by
    simpa only [Function.comp_def, H] using hH
  have hS' : Qi (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun y => (⟨c y t, S y⟩ : Qn (𝓡 n) M)) x := by
    simpa only [Function.comp_def, S] using hS
  have hpair := bSs D hγ' hH' hS'
  have hzero : (fun y => (F.metric t).inner (c y t) (H y) (S y)) =
      (fun _ : ℝ => 0) := by
    funext y
    exact gsm F c hc (Ioo_subset_Icc_self ht) y
  change HasDerivAt (fun y => (F.metric t).inner (c y t) (H y) (S y)) _ x at hpair
  rw [hzero] at hpair
  have j1n := hpair.unique (hasDerivAt_const x (0 : ℝ))
  rw [mhh, h3n] at j1n
  simp only [map_smul, smul_apply, smul_eq_mul] at j1n
  have fnl : (F.metric t).inner (c x t) (H x) (H x) =
      abB F c t x := rfl
  rw [fnl] at j1n
  have xg : oc F c t x *
      ((F.metric t).inner (c x t) (B x) (S x) +
        abB F c t x) = 0 := by
    nlinarith [j1n]
  have hBS : (F.metric t).inner (c x t) (B x) (S x) =
      -abB F c t x := by
    have hsum := (mul_eq_zero.mp xg).resolve_left alA.ne'
    linarith
  change (F.metric t).inner (c x t) (B x) (B x) =
    (F.metric t).inner (c x t)
      (B x - (F.metric t).inner (c x t) (B x) (S x) • S x)
      (B x - (F.metric t).inner (c x t) (B x) (S x) • S x) +
      abB F c t x ^ 2
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
  rw [(F.metric t).symm (c x t) (S x) (B x), hBS,
    jpG F c hc (Ioo_subset_Icc_self ht) x]
  ring
set_option maxHeartbeats 5000000 in
theorem yTK [T2Space M]
    (hc : aeE F c) {t : ℝ} (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    (F.metric t).inner (c x t)
      (adf (F.connection t) (fun r => c x r)
        (fun r => adK F c r x) t)
      (adK F c t x) =
      (F.metric t).inner (c x t)
        (arh F c t (fun y =>
          arh F c t (adK F c t) y) x)
        (adK F c t x) +
      2 * (abB F c t x + ajm F c t x) *
        abB F c t x +
      (F.connection t).jW (c x t)
        (adK F c t x) (afv F c t x)
        (adK F c t x) (afv F c t x) -
      2 * (F.connection t).j7
        (F.connection t).v9 (c x t)
        ![afv F c t x, afv F c t x,
          adK F c t x] +
      (F.connection t).j7
        (F.connection t).v9 (c x t) ![
          adK F c t x, afv F c t x,
          afv F c t x] := by
  let Ω : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo a b
  let D := F.connection t
  let S : (z : ℝ × ℝ) → Qe (𝓡 n) (c z.1 z.2) :=
    fun z => afv F c z.2 z.1
  let H : (z : ℝ × ℝ) → Qe (𝓡 n) (c z.1 z.2) :=
    fun z => adK F c z.2 z.1
  let B : (z : ℝ × ℝ) → Qe (𝓡 n) (c z.1 z.2) :=
    fun z => arh F c z.2
      (fun y => adK F c z.2 y) z.1
  let C : (y : ℝ) → Qe (𝓡 n) (c y t) :=
    fun y => arh F c t
      (fun z => arh F c t (adK F c t) z) y
  let A : ℝ × ℝ → ℝ := fun z =>
    ajm F c z.2 z.1 + abB F c z.2 z.1
  have hopen : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ Ω := ⟨mem_univ _, ht⟩
  have oD : Qi (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ))
      (fun y : ℝ => (y, t)) x :=
    (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
  have htime : Qi (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ))
      (fun r : ℝ => (x, r)) t :=
    ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
  have k0V : Ja ℝ (fun y : ℝ => (y, t)) x :=
    differentiableAt_id.prodMk (differentiableAt_const t)
  have afpd : Ja ℝ (fun r : ℝ => (x, r)) t :=
    (differentiableAt_const x).prodMk differentiableAt_id
  have j1m : Qi (𝓘(ℝ, ℝ)) (𝓡 n)
      (fun y : ℝ => c y t) x := by
    exact (((hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp x oD)
  have qaA : Qi (𝓘(ℝ, ℝ)) (𝓡 n)
      (fun r : ℝ => c x r) t := by
    exact (((hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp t htime)
  have dO7 : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, S z⟩ : Qn (𝓡 n) M)) Ω := by
    simpa only [S] using czy F c hc
  have ewW : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, H z⟩ : Qn (𝓡 n) M)) Ω := by
    simpa only [H] using dlO F c hc
  have fIF : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, B z⟩ : Qn (𝓡 n) M)) Ω := by
    simpa only [B] using h3j F c hc
      (fun z => adK F c z.2 z.1) (by
        simpa only [H] using ewW)
  have j1o : Qi (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun y : ℝ => (⟨c y t, S (y, t)⟩ : Qn (𝓡 n) M)) x := by
    exact (((dO7.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp x oD)
  have jpE : Qi (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun y : ℝ => (⟨c y t, H (y, t)⟩ : Qn (𝓡 n) M)) x := by
    exact (((ewW.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp x oD)
  have yTL : Qi (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun y : ℝ => (⟨c y t, B (y, t)⟩ : Qn (𝓡 n) M)) x := by
    exact (((fIF.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp x oD)
  have ecF : Qi (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun r : ℝ => (⟨c x r, S (x, r)⟩ : Qn (𝓡 n) M)) t := by
    exact (((dO7.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp t htime)
  have cZl : Qi (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun r : ℝ => (⟨c x r, H (x, r)⟩ : Qn (𝓡 n) M)) t := by
    exact (((ewW.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp t htime)
  have fH3 : Qk ℝ ∞ A Ω := by
    simpa only [A] using czi F c hc
  have h3k : Qo ℝ ∞ A (x, t) :=
    fH3.contDiffAt (hopen.mem_nhds hmem)
  have qaB : Ja ℝ (fun y : ℝ => A (y, t)) x := by
    simpa only [Function.comp_def] using
      (h3k.differentiableAt (by simp)).comp x k0V
  have iDS : Qr (fun y : ℝ => A (y, t))
      (deriv (fun y : ℝ => A (y, t)) x) x := qaB.hasDerivAt
  have hAS : Qi (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun y : ℝ => (⟨c y t, A (y, t) • S (y, t)⟩ : Qn (𝓡 n) M)) x := by
    rw [mdifferentiableAt_totalSpace]
    refine ⟨j1m, ?_⟩
    let e := trivializationAt (Qa ℝ (Fin n))
      (Qe (𝓡 n)) (c x t)
    let mhj : ℝ → Qa ℝ (Fin n) := fun y =>
      (e ⟨c y t, S (y, t)⟩).2
    have bHz : Qi (𝓘(ℝ, ℝ))
        (𝓘(ℝ, Qa ℝ (Fin n))) mhj x := by
      have gAc := j1o
      rw [mdifferentiableAt_totalSpace] at gAc
      simpa only [mhj] using gAc.2
    have iJ : ∀ᶠ y in 𝓝 x, c y t ∈ e.baseSet :=
      j1m.continuousAt (e.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (c x t)))
    have jU := qaB.mdifferentiableAt.smul bHz
    apply jU.congr_of_eventuallyEq
    filter_upwards [iJ] with y hy
    change (e ⟨c y t, A (y, t) • S (y, t)⟩).2 =
      A (y, t) • mhj y
    simpa only [e.continuousLinearMapAt_apply_of_mem ℝ hy] using
      (e.continuousLinearMapAt ℝ (c y t)).map_smul (A (y, t)) (S (y, t))
  have oM := czh F c hc ht x
  have yTM : ∀ᶠ r in 𝓝 t,
      adf (F.connection r) (fun s => c s r)
          (fun s => S (s, r)) x = oc F c r x • H (x, r) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    have hv := aDl F c hc (Ioo_subset_Icc_self hr) x
    dsimp only [S, H, adK, arh]
    rw [smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
  have hA1 : adf D (fun r => c x r)
      (fun r => adf (F.connection r)
        (fun s => c s r) (fun s => S (s, r)) x) t =
      (-(A (x, t) * oc F c t x)) • H (x, t) +
        oc F c t x •
          adf D (fun r => c x r)
            (fun r => H (x, r)) t := by
    calc
      _ = adf D (fun r => c x r)
          (fun r => oc F c r x • H (x, r)) t :=
        bsN D yTM
      _ = _ := by
        simpa only [A, neg_mul] using dy2 D oM cZl
  have hunit (y : ℝ) :
      adf D (fun r => c y r)
          (fun r => S (y, r)) t = B (y, t) + A (y, t) • S (y, t) := by
    simpa only [D, S, H, B, A] using k0W F c hc ht y
  have hA2 : adf D (fun y => c y t)
      (fun y => adf D (fun r => c y r)
        (fun r => S (y, r)) t) x =
      adf D (fun y => c y t)
        (fun y => B (y, t)) x +
      (deriv (fun y => A (y, t)) x) • S (x, t) +
      A (x, t) • adf D (fun y => c y t)
        (fun y => S (y, t)) x := by
    calc
      _ = adf D (fun y => c y t)
          (fun y => B (y, t) + A (y, t) • S (y, t)) x :=
        bsN D
          (Y := fun y => adf D (fun r => c y r)
            (fun r => S (y, r)) t)
          (Z := fun y => B (y, t) + A (y, t) • S (y, t))
          (Filter.Eventually.of_forall hunit)
      _ = adf D (fun y => c y t)
          (fun y => B (y, t)) x +
          adf D (fun y => c y t)
            (fun y => A (y, t) • S (y, t)) x :=
        jo5 D yTL hAS
      _ = _ := by
        rw [dy2 D iDS j1o]
        abel
  have h3n : adf D (fun y => c y t)
      (fun y => S (y, t)) x = oc F c t x • H (x, t) := by
    dsimp only [S, H, adK, arh]
    rw [smul_smul, mul_inv_cancel₀
      (ne_of_gt (aDl F c hc (Ioo_subset_Icc_self ht) x)), one_smul]
  have hHS : (F.metric t).inner (c x t) (H (x, t)) (S (x, t)) = 0 := by
    simpa only [H, S] using gsm F c hc
      (Ioo_subset_Icc_self ht) x
  have hSH : (F.metric t).inner (c x t) (S (x, t)) (H (x, t)) = 0 := by
    rw [(F.metric t).symm (c x t) (S (x, t)) (H (x, t))]
    exact hHS
  have hHH : (F.metric t).inner (c x t) (H (x, t)) (H (x, t)) =
      abB F c t x := rfl
  have mhk := congrArg (fun V => (F.metric t).inner (c x t) V (H (x, t))) hA1
  have fpM := congrArg (fun V => (F.metric t).inner (c x t) V (H (x, t))) hA2
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at mhk fpM
  rw [hHH] at mhk
  rw [hSH] at fpM
  rw [h3n] at fpM
  simp only [map_smul, smul_apply, smul_eq_mul] at fpM
  rw [hHH] at fpM
  have hcomm := ojL F c S hopen
    (fun z hz => by simpa only [interior_Icc] using hz.2) hc.aoa dO7 hmem
      (H (x, t))
  simp only [map_sub, sub_apply] at hcomm
  have alA : 0 < oc F c t x :=
    aDl F c hc (Ioo_subset_Icc_self ht) x
  have hX : jV (fun s => c s t) x =
      oc F c t x • S (x, t) := by
    dsimp only [S, afv]
    change jV (fun s => c s t) x =
      oc F c t x •
        (oc F c t x)⁻¹ • jV (fun s => c s t) x
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt alA), one_smul]
  have hU : jV (fun r => c x r) t = H (x, t) := by
    simpa only [H] using hc.equation t ht x
  rw [hX, hU] at hcomm
  have yTN : (F.metric t).inner (c x t)
      (D.curvature (c x t) (H (x, t))
        (oc F c t x • S (x, t)) (S (x, t))) (H (x, t)) =
      oc F c t x * D.jW (c x t) (H (x, t))
        (S (x, t)) (H (x, t)) (S (x, t)) := by
    change D.jW (c x t) (H (x, t))
        (oc F c t x • S (x, t)) (H (x, t)) (S (x, t)) =
      oc F c t x * D.jW (c x t) (H (x, t))
        (S (x, t)) (H (x, t)) (S (x, t))
    obtain ⟨R, hR⟩ := (aaH.isSmoothCovariantTensor_riemannEvaluation D).1 (c x t)
    have jg := R.map_smul_univ
      ![1, oc F c t x, 1, 1] ![H (x, t), S (x, t), H (x, t), S (x, t)]
    have heq : (fun i : Fin 4 =>
        ![1, oc F c t x, 1, 1] i •
          ![H (x, t), S (x, t), H (x, t), S (x, t)] i) =
        ![H (x, t), oc F c t x • S (x, t), H (x, t), S (x, t)] := by
      funext i
      fin_cases i <;> simp
    rw [heq] at jg
    rw [← hR, ← hR] at jg
    simpa [aO.wX, Fin.prod_univ_succ] using jg
  obtain ⟨K, hK⟩ :=
    (aaH.aBA D
      (aaH.isSmoothCovariantTensor_ricciEvaluation D)).1 (c x t)
  have fIE (W : Fin 3 → Qe (𝓡 n) (c x t))
      (V : Fin 3 → Qe (𝓡 n) (c x t))
      (i : Fin 3) (f : ℝ)
      (hi : W i = f • V i)
      (hj : ∀ j, j ≠ i → W j = V j) :
      D.j7 D.v9 (c x t) W =
        f * D.j7 D.v9 (c x t) V := by
    have jg := K.map_smul_univ
      (fun j => if j = i then f else 1) V
    have heq : (fun j => (if j = i then f else 1) • V j) = W := by
      funext j
      by_cases hji : j = i
      · subst j
        rw [if_pos (by rfl)]
        exact hi.symm
      · rw [if_neg hji, one_smul, hj j hji]
    rw [heq] at jg
    rw [← hK, ← hK] at jg
    have hprod : ∏ j : Fin 3, (if j = i then f else 1) = f := by
      fin_cases i <;> simp
    simpa only [hprod, smul_eq_mul] using jg
  have fHW : D.j7 D.v9 (c x t) ![
      oc F c t x • S (x, t), S (x, t), H (x, t)] =
      oc F c t x * D.j7 D.v9
        (c x t) ![S (x, t), S (x, t), H (x, t)] := by
    apply fIE ![oc F c t x • S (x, t), S (x, t), H (x, t)]
      ![S (x, t), S (x, t), H (x, t)] 0 (oc F c t x)
    · simp
    · intro j hj
      fin_cases j <;> simp_all
  have eIO : D.j7 D.v9 (c x t) ![
      S (x, t), oc F c t x • S (x, t), H (x, t)] =
      oc F c t x * D.j7 D.v9
        (c x t) ![S (x, t), S (x, t), H (x, t)] := by
    apply fIE ![S (x, t), oc F c t x • S (x, t), H (x, t)]
      ![S (x, t), S (x, t), H (x, t)] 1 (oc F c t x)
    · simp
    · intro j hj
      fin_cases j <;> simp_all
  have k0U : D.j7 D.v9 (c x t) ![
      H (x, t), oc F c t x • S (x, t), S (x, t)] =
      oc F c t x * D.j7 D.v9
        (c x t) ![H (x, t), S (x, t), S (x, t)] := by
    apply fIE ![H (x, t), oc F c t x • S (x, t), S (x, t)]
      ![H (x, t), S (x, t), S (x, t)] 1 (oc F c t x)
    · simp
    · intro j hj
      fin_cases j <;> simp_all
  have h3m : adf D (fun y => c y t)
      (fun y => B (y, t)) x = oc F c t x • C x := by
    dsimp only [B, C, arh]
    rw [smul_smul, mul_inv_cancel₀ alA.ne', one_smul]
  rw [h3m] at fpM
  simp only [map_smul, smul_apply, smul_eq_mul] at fpM
  rw [yTN, fHW, eIO, k0U] at hcomm
  rw [mhk, fpM] at hcomm
  have hfinal : (F.metric t).inner (c x t)
      (adf D (fun r => c x r)
        (fun r => H (x, r)) t) (H (x, t)) =
      (F.metric t).inner (c x t) (C x) (H (x, t)) +
        2 * A (x, t) * abB F c t x +
      D.jW (c x t) (H (x, t)) (S (x, t))
        (H (x, t)) (S (x, t)) -
      2 * D.j7 D.v9 (c x t)
        ![S (x, t), S (x, t), H (x, t)] +
      D.j7 D.v9 (c x t)
        ![H (x, t), S (x, t), S (x, t)] := by
    apply (mul_left_cancel₀ (ne_of_gt alA))
    nlinarith [hcomm]
  simpa only [A, C, D, S, H, add_comm] using hfinal
end PoincareMT.oY
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem jq7 {F : bY n M (Set.Icc a b)} {circumference : ℝ}
    (P : ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) {t : ℝ} (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    Qr (fun s => aoD P c s x)
      (am2 P.flow c t (aoD P c t) x +
        (abB P.flow c t x + ajm P.flow c t x) *
          aoD P c t x) t := by
  let := P.charts.chartedSpace
  let B := P.charts.aWi
  have hP := ck1 P
  have hclosed := Ioo_subset_Icc_self ht
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have hB (p : P.charts.Point) : Qi (𝓡 (n + 1)) (𝓡 (n + 1)).tangent
      (T% B) p := (hP.c8V p).mdifferentiableAt (by simp)
  have oD (y : ℝ) : Qi 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun z => c z t) y :=
    (hc.wA_regular t hclosed y).mdifferentiableAt (by norm_num)
  have aum (y : ℝ) :
      adf (P.flow.connection t) (fun z => c z t)
        (fun z => B (c z t)) y = 0 := by
    rw [dOt (P.flow.connection t) (oD y) B (hB (c y t))]
    exact hP.fHz t (c y t) _
  have fO (y : ℝ) : ab4 P.flow c t (aoD P c t) y =
      (P.flow.metric t).inner (c y t) (adK P.flow c t y) (B (c y t)) := by
    have hp := bSs (P.flow.connection t) (oD y)
      ((dO3 P.flow c hc hclosed y).mdifferentiableAt (by simp))
      ((hB (c y t)).comp y (oD y))
    change HasDerivAt (aoD P c t) _ y at hp
    unfold ab4
    rw [hp.deriv, aum]
    simp only [map_zero, add_zero, adK, arh,
      map_smul, smul_apply, smul_eq_mul]
  have hH : Qi 𝓘(ℝ, ℝ) (𝓡 (n + 1)).tangent
      (fun y => (⟨c y t, adK P.flow c t y⟩ :
        Qn (𝓡 (n + 1)) P.charts.Point)) x := by
    have hs : Qi 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun y : ℝ => (y, t)) x :=
      (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
    exact (((dlO P.flow c hc).contMDiffAt
      (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)).comp x hs
  have kJ : am2 P.flow c t (aoD P c t) x =
      (P.flow.metric t).inner (c x t)
        (arh P.flow c t (adK P.flow c t) x) (B (c x t)) := by
    have hp := bSs (P.flow.connection t) (oD x) hH
      ((hB (c x t)).comp x (oD x))
    unfold am2
    rw [funext fO]
    unfold ab4
    rw [hp.deriv, aum]
    simp only [map_zero, add_zero, arh, map_smul, smul_apply, smul_eq_mul]
  have htime : Qi 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun s : ℝ => (x, s)) t :=
    ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
  have aak := ((hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
    (by simp)).comp t htime
  change MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun s : ℝ => c x s) t at aak
  have hS := (((czy P.flow c hc).contMDiffAt
    (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)).comp t htime
  change MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (n + 1)).tangent
    (fun s : ℝ => (⟨c x s, afv P.flow c s x⟩ :
      Qn (𝓡 (n + 1)) P.charts.Point)) t at hS
  have yTX :
      adf (P.flow.connection t) (fun s => c x s)
        (fun s => B (c x s)) t = 0 := by
    rw [dOt (P.flow.connection t) aak B (hB (c x t))]
    exact hP.fHz t (c x t) _
  have an1 := fcP P.flow
    (γ := fun s => c x s) (Y := fun s => afv P.flow c s x)
    (Z := fun s => B (c x s)) ht aak hS ((hB (c x t)).comp t aak)
  apply an1.congr_deriv
  rw [hP.jrE, yTX, k0W P.flow c hc ht x]
  simp only [mul_zero, zero_add, map_zero, add_zero, map_add, add_apply,
    map_smul, smul_apply, smul_eq_mul]
  rw [kJ]
  change _ + (_ + _) * aoD P c t x = _ + (_ + _) * aoD P c t x
  ring
end PoincareMT.oY
end
end
section
open Set
namespace Poincare
theorem vc2
    {M : Type*} [Qb M] {U P : Set M} (h : U → ℝ)
    (hh : Qw h) (j4 : ∀ x, h x < 1)
    (hclosure : closure P ⊆ U) (kH : ∀ x : U, (1 / 2 : ℝ) < h x → x.val ∈ P)
    {K : Set M} (hK : Ql K) :
    ∃ a : ℝ, 1 / 2 < a ∧ a < 1 ∧ ∀ x : U, a < h x → x.val ∉ K := by
  let C : Set U := (Subtype.val : U → M) ⁻¹' (K ∩ closure P)
  have hC : Ql C :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
      (hK.inter_right isClosed_closure) (by
        intro x hx
        exact ⟨⟨x, hclosure hx.2⟩, rfl⟩)
  obtain ⟨m, hm, hbound⟩ := hC.exists_forall_le'
    (continuous_const.sub hh).continuousOn (fun x _ => sub_pos.mpr (j4 x))
  obtain ⟨a, ha, ha1⟩ := exists_between
    (max_lt (by norm_num : (1 / 2 : ℝ) < 1) (by linarith : 1 - m < 1))
  refine ⟨a, (le_max_left _ _).trans_lt ha, ha1, ?_⟩
  intro x hx hxK
  have hxP := kH x (((le_max_left _ _).trans_lt ha).trans hx)
  have nW := hbound x ⟨hxK, subset_closure hxP⟩
  change m ≤ 1 - h x at nW
  have tW := (le_max_right (1 / 2 : ℝ) (1 - m)).trans_lt ha
  linarith
end Poincare
end
section
open Set Filter
open scoped Topology
theorem oPJ
    {A X : Type*} [Jd X]
    (S : Set A) (f : ℕ → A → X) (d : A → A → ℝ)
    (hcompact : ∀ x ∈ S, ∃ K : Set X, Ql K ∧
      ∀ᶠ n in atTop, f n x ∈ K)
    (hdist : ∀ x ∈ S, ∀ y ∈ S,
      Tendsto (fun n => dist (f n x) (f n y)) atTop (𝓝 (d x y))) :
    ∃ g : A → X,
      (∀ x ∈ S, Tendsto (fun n => f n x)
        (hyperfilter ℕ : Filter ℕ) (𝓝 (g x))) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) = d x y := by
  classical
  have hpoint (x : A) (hx : x ∈ S) :
      ∃ y : X, Tendsto (fun n => f n x)
        (hyperfilter ℕ : Filter ℕ) (𝓝 y) := by
    obtain ⟨K, hK, hf⟩ := hcompact x hx
    have hF : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n x ∈ K :=
      hf.filter_mono Nat.hyperfilter_le_atTop
    obtain ⟨y, _hyK, hy⟩ := hK.ultrafilter_le_nhds'
      ((hyperfilter ℕ).map fun n => f n x) hF
    rw [Ultrafilter.coe_map] at hy
    exact ⟨y, hy⟩
  let g : A → X := fun x =>
    if hx : x ∈ S then Classical.choose (hpoint x hx) else f 0 x
  have hg (x : A) (hx : x ∈ S) :
      Tendsto (fun n => f n x)
        (hyperfilter ℕ : Filter ℕ) (𝓝 (g x)) := by
    simpa only [g, dif_pos hx] using Classical.choose_spec (hpoint x hx)
  refine ⟨g, hg, ?_⟩
  intro x hx y hy
  exact tendsto_nhds_unique ((hg x hx).dist (hg y hy))
    ((hdist x hx y hy).mono_left Nat.hyperfilter_le_atTop)
theorem oRw
    {X : Type*} [Jd X] {p : X} {a : ℝ}
    {arc : ℕ → ℝ → X} {length : ℕ → ℝ}
    (ha : 0 < a) (uj : Tendsto length atTop (𝓝 a))
    (axB : ∀ᶠ n in atTop, arc n 0 = p)
    (hprefix : ∀ T : ℝ, 0 < T → T < a →
      ∃ K : Set X, Ql K ∧
        ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) T, arc n t ∈ K)
    (hdist : ∀ n, ∀ s ∈ Icc (0 : ℝ) (length n),
      ∀ t ∈ Icc (0 : ℝ) (length n),
        dist (arc n s) (arc n t) = |s - t|) :
    ∃ gamma : ℝ → X,
      gamma 0 = p ∧
      Isometry (fun t : Ico (0 : ℝ) a => gamma t.1) ∧
      (∀ s ∈ Ico (0 : ℝ) a, ∀ t ∈ Ico (0 : ℝ) a,
        dist (gamma s) (gamma t) = |s - t|) ∧
      ∀ t ∈ Ico (0 : ℝ) a, Tendsto (fun n => arc n t)
        (hyperfilter ℕ : Filter ℕ) (𝓝 (gamma t)) := by
  have hcompact (t : ℝ) (ht : t ∈ Ico (0 : ℝ) a) :
      ∃ K : Set X, Ql K ∧ ∀ᶠ n in atTop, arc n t ∈ K := by
    have aIi : 0 < (t + a) / 2 := by linarith [ht.1]
    have aFN : (t + a) / 2 < a := by linarith [ht.2]
    have htT : t ≤ (t + a) / 2 := by linarith [ht.2]
    obtain ⟨K, hK, w7⟩ := hprefix ((t + a) / 2) aIi aFN
    exact ⟨K, hK, w7.mono fun _ hn => hn t ⟨ht.1, htT⟩⟩
  have hpair (s : ℝ) (hs : s ∈ Ico (0 : ℝ) a)
      (t : ℝ) (ht : t ∈ Ico (0 : ℝ) a) :
      Tendsto (fun n => dist (arc n s) (arc n t)) atTop (𝓝 |s - t|) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_order.mp uj).1 s hs.2,
      (tendsto_order.mp uj).1 t ht.2] with n hsL htL
    exact (hdist n s ⟨hs.1, hsL.le⟩ t ⟨ht.1, htL.le⟩).symm
  obtain ⟨gamma, kN, d7⟩ :=
    oPJ
      (Ico (0 : ℝ) a) arc (fun s t => |s - t|) hcompact hpair
  have lnL : Tendsto (fun n => arc n 0) atTop (𝓝 p) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [axB] with n hn
    exact hn.symm
  refine ⟨gamma, ?_, ?_, d7, kN⟩
  · exact tendsto_nhds_unique (kN 0 ⟨le_rfl, ha⟩)
      (lnL.mono_left Nat.hyperfilter_le_atTop)
  · apply Isometry.of_dist_eq
    intro s t
    change dist (gamma s.1) (gamma t.1) = dist s.1 t.1
    simpa only [Real.dist_eq] using d7 s.1 s.2 t.1 t.2
theorem oRx
    {X : Type*} [Jd X] {a : ℝ}
    {arc : ℕ → ℝ → X} {gamma : ℝ → X} {length defect : ℕ → ℝ}
    {r : X → ℝ} (hr : Qw r)
    (uj : Tendsto length atTop (𝓝 a))
    (aDz : Tendsto defect atTop (𝓝 0))
    (kN : ∀ t ∈ Ico (0 : ℝ) a, Tendsto (fun n => arc n t)
      (hyperfilter ℕ : Filter ℕ) (𝓝 (gamma t)))
    (hbound : ∀ t ∈ Ico (0 : ℝ) a, ∀ᶠ n in atTop,
      a - t ≤ r (arc n t) ∧ r (arc n t) ≤ length n - t + defect n) :
    ∀ t ∈ Ico (0 : ℝ) a, r (gamma t) = a - t := by
  intro t ht
  have j4 : Tendsto (fun n => length n - t + defect n)
      atTop (𝓝 (a - t)) := by
    simpa only [add_zero] using (uj.sub tendsto_const_nhds).add aDz
  have aao : Tendsto (fun n => r (arc n t)) atTop (𝓝 (a - t)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds j4
      ((hbound t ht).mono fun _ hn => hn.1)
      ((hbound t ht).mono fun _ hn => hn.2)
  exact tendsto_nhds_unique ((hr.tendsto (gamma t)).comp (kN t ht))
    (aao.mono_left Nat.hyperfilter_le_atTop)
end
section
open Set Filter
open scoped Manifold Topology
variable {𝕜 E H M : Type*} [Qq 𝕜]
  [Qc E] [Qh 𝕜 E]
  [Qb H] [Qb M] [Qd H M]
  [Je M]
theorem IsCompact.fNT {K W : Set M} (hK : Ql K)
    (I : ModelWithCorners 𝕜 E H) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ s : Finset M, ∃ C : M → Set M,
      (∀ q ∈ s, q ∈ K ∧ Ql (C q) ∧ q ∈ interior (C q) ∧
        C q ⊆ (extChartAt I q).source ∩ W ∧
        Ql ((extChartAt I q) '' C q) ∧
        (extChartAt I q) '' C q ⊆ (extChartAt I q).target) ∧
      K ⊆ ⋃ q ∈ s, interior (C q) := by
  classical
  have hchoose : ∀ q : M, ∃ C : Set M, Ql C ∧
      (q ∈ K → q ∈ interior C ∧ C ⊆ (extChartAt I q).source ∩ W) := by
    intro q
    by_cases hq : q ∈ K
    · obtain ⟨C, hC, hqC, hCW⟩ := exists_compact_subset
        ((isOpen_extChartAt_source (I := I) q).inter hW)
        ⟨mem_extChartAt_source q, hKW hq⟩
      exact ⟨C, hC, fun _ => ⟨hqC, hCW⟩⟩
    · exact ⟨∅, isCompact_empty, fun h => (hq h).elim⟩
  choose C hC lU using hchoose
  obtain ⟨s, hsK, hcover⟩ := hK.elim_nhds_subcover (fun q => interior (C q))
    (fun q hq => isOpen_interior.mem_nhds (lU q hq).1)
  refine ⟨s, C, ?_, hcover⟩
  intro q hq
  have hqK := hsK q hq
  have hsource : C q ⊆ (extChartAt I q).source :=
    fun x hx => ((lU q hqK).2 hx).1
  refine ⟨hqK, hC q, (lU q hqK).1, (lU q hqK).2, ?_, ?_⟩
  · exact (hC q).image_of_continuousOn ((continuousOn_extChartAt q).mono hsource)
  · rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I q).map_source (hsource hx)
end
section
open Set
namespace Metric
theorem u96
    {Y : Type*} [PseudoMetricSpace Y]
    (djE : ∀ epsilon : ℝ, 0 < epsilon → ∃ K : ℕ,
      ∀ p : Fin (K + 1) → Y, ∃ i j : Fin (K + 1), i ≠ j ∧
        dist (p i) (p j) < epsilon) :
    TotallyBounded (univ : Set Y) := by
  classical
  apply totallyBounded_iff.mpr
  intro epsilon hepsilon
  obtain ⟨K, hK⟩ := djE epsilon hepsilon
  by_contra hcover
  have hnew {n : ℕ} (p : Fin n → Y) :
      ∃ x : Y, ∀ i : Fin n, epsilon ≤ dist x (p i) := by
    by_contra! hbad
    apply hcover
    refine ⟨range p, finite_range p, ?_⟩
    intro x _hx
    obtain ⟨i, hi⟩ := hbad x
    exact mem_iUnion₂.mpr ⟨p i, mem_range_self i, hi⟩
  have acg : ∀ n : ℕ, ∃ p : Fin n → Y,
      ∀ i j : Fin n, i ≠ j → epsilon ≤ dist (p i) (p j) := by
    intro n
    induction n with
    | zero =>
      exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨x, hx⟩ := hnew p
      refine ⟨Fin.cases x p, ?_⟩
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => simpa using hx j
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa [dist_comm] using hx i
        | succ j =>
          have hne : i ≠ j := fun h => hij (congrArg Fin.succ h)
          simpa using hp i j hne
  obtain ⟨p, hp⟩ := acg (K + 1)
  obtain ⟨i, j, hij, lZ⟩ := hK p
  exact (not_le_of_gt lZ) (hp i j hij)
end Metric
namespace UniformSpace.Completion
theorem u94
    {Y : Type*} [PseudoMetricSpace Y] (hY : TotallyBounded (univ : Set Y)) :
    CompactSpace (Completion Y) := by
  have hclosure := (hY.image (uniformContinuous_coe Y)).closure
  have kL : closure (((↑) : Y → Completion Y) '' univ) = univ := by
    simpa only [image_univ] using (denseRange_coe (α := Y)).closure_range
  rw [kL] at hclosure
  exact ⟨hclosure.isCompact_of_isClosed isClosed_univ⟩
end UniformSpace.Completion
end
section
noncomputable section
open Set
open scoped Topology
universe u
namespace PoincareMT.nF
structure au1 {X : Type u} [Jd X]
    (E : UniformSpace.Completion X) (alpha : ℝ) where
  length : ℝ
  length_pos : 0 < length
  length_lt : length < alpha / 4
  point : ℝ → X
  metric : ∀ s ∈ Ioc (0 : ℝ) length, ∀ t ∈ Ioc (0 : ℝ) length,
    dist (point s) (point t) = |s - t|
  radius : ∀ s ∈ Ioc (0 : ℝ) length,
    dist (point s : UniformSpace.Completion X) E = s
namespace au1
variable {X : Type u} [Jd X]
  {E : UniformSpace.Completion X} {alpha : ℝ}
def inward (P : au1 E alpha) (t : ℝ) : X :=
  P.point (P.length - t)
theorem oRL (P : au1 E alpha)
    (s : ℝ) (hs : s ∈ Ico (0 : ℝ) P.length)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) P.length) :
    dist (P.inward s) (P.inward t) = |s - t| := by
  unfold inward
  rw [P.metric _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    show P.length - s - (P.length - t) = -(s - t) by ring, abs_neg]
theorem idZ (P : au1 E alpha)
    (s : ℝ) (hs : s ∈ Ico (0 : ℝ) P.length) :
    dist (P.inward s : UniformSpace.Completion X) E = P.length - s :=
  P.radius _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
theorem jBy (P : au1 E alpha) :
    Qj P.point (Ioc (0 : ℝ) P.length) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hi : Isometry (fun s : Ioc (0 : ℝ) P.length => P.point s.1) := by
    apply Isometry.of_dist_eq
    intro s t
    simpa only [Subtype.dist_eq, Real.dist_eq] using P.metric s.1 s.2 t.1 t.2
  exact hi.continuous
theorem vdD (P Q : au1 E alpha)
    (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) P.length)
    (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) Q.length) :
    |s - t| ≤ dist (P.point s) (Q.point t) ∧
      dist (P.point s) (Q.point t) ≤ s + t := by
  constructor
  · simpa only [UniformSpace.Completion.dist_eq, P.radius s hs, Q.radius t ht] using
      abs_dist_sub_le (P.point s : UniformSpace.Completion X)
        (Q.point t : UniformSpace.Completion X) E
  · simpa only [UniformSpace.Completion.dist_eq, P.radius s hs, Q.radius t ht] using
      dist_triangle_right (P.point s : UniformSpace.Completion X)
        (Q.point t : UniformSpace.Completion X) E
def lnO {a : ℝ} (ha : 0 < a) (cQ : a < alpha / 4)
    (gamma : ℝ → X)
    (d7 : ∀ s ∈ Ico (0 : ℝ) a, ∀ t ∈ Ico (0 : ℝ) a,
      dist (gamma s) (gamma t) = |s - t|)
    (aao : ∀ s ∈ Ico (0 : ℝ) a,
      dist (gamma s : UniformSpace.Completion X) E = a - s) :
    au1 E alpha where
  length := a
  length_pos := ha
  length_lt := cQ
  point := fun s => gamma (a - s)
  metric := by
    intro s hs t ht
    rw [d7 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
      _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      show a - s - (a - t) = -(s - t) by ring, abs_neg]
  radius := by
    intro s hs
    rw [aao _ ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    ring
def idY (P Q : au1 E alpha) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ P.length ∧ c ≤ Q.length ∧
    Set.EqOn P.point Q.point (Ioc (0 : ℝ) c)
end au1
end PoincareMT.nF
end
end
section
open Set
open scoped ContDiff Topology
theorem u8m
    {𝕜 E F : Type*} [Qq 𝕜]
    [Qc E] [Qh 𝕜 E]
    [Qc F] [Qh 𝕜 F]
    {S T : Set E} {f : E → F} {n : ℕ∞ω} {m : ℕ} {B : ℝ} {x : E}
    (hf : Qk 𝕜 n f S) (hS : Qv 𝕜 S) (hm : m ≤ n)
    (hTS : T ⊆ interior S)
    (hbound : ∀ y ∈ T, ‖iteratedFDeriv 𝕜 m f y‖ ≤ B)
    (hx : x ∈ S) (hxT : x ∈ closure T) :
    ‖iteratedFDerivWithin 𝕜 m f S x‖ ≤ B := by
  apply ContinuousWithinAt.closure_le hxT
    (((hf.continuousOn_iteratedFDerivWithin hm hS) x hx).norm.mono
      (hTS.trans interior_subset)) continuousWithinAt_const
  intro y hy
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hS
    ((hf.contDiffAt (mem_interior_iff_mem_nhds.mp (hTS hy))).of_le hm)
    (interior_subset (hTS hy))]
  exact hbound y hy
end
section
open Set Filter Metric
open scoped ContDiff Topology
variable {E F : Type*} [Qc E] [Qh ℝ E]
    [Qc F] [Qh ℝ F] {S : Set E}
theorem oRI
    (hS : Qv ℝ S) (f : ℕ → E → F)
    (hf : ∀ j, Qk ℝ ∞ (f j) S)
    {K : Set E} (hK : Ql K) (hKS : K ⊆ S) (m : ℕ)
    (hbound : ∃ B : ℝ, ∀ᶠ j in atTop, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (f j) S x‖ ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K →
      ‖iteratedFDerivWithin ℝ m (f j) S x‖ ≤ B := by
  classical
  have hc (j : ℕ) : Qj (iteratedFDerivWithin ℝ m (f j) S) K :=
    ((hf j).continuousOn_iteratedFDerivWithin
      (by exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top)) hS).mono hKS
  choose b hb using fun j => hK.exists_bound_of_continuousOn (hc j)
  obtain ⟨B, hB⟩ := hbound
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB
  let C := ∑ j ∈ Finset.range N, max (b j) 0
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => le_max_right _ _
  refine ⟨max B 0 + C, add_nonneg (le_max_right _ _) hC, ?_⟩
  intro j x hx
  by_cases hj : N ≤ j
  · exact (hN j hj x hx).trans ((le_max_left _ _).trans (le_add_of_nonneg_right hC))
  · have hbj : max (b j) 0 ≤ C :=
      Finset.single_le_sum (fun i _ => le_max_right (b i) 0)
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hj))
    exact (hb j x hx).trans ((le_max_left _ _).trans
      (hbj.trans (le_add_of_nonneg_left (le_max_right _ _))))
theorem vdz [Je S]
    (hconv : Convex ℝ S) (hS : Qv ℝ S) (f : ℕ → E → F)
    (hf : ∀ j, Qk ℝ ∞ (f j) S)
    (hbound : ∀ K : Set E, Ql K → K ⊆ S → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ j in atTop, ∀ x ∈ K,
        ‖iteratedFDerivWithin ℝ m (f j) S x‖ ≤ B) (m : ℕ) :
    Equicontinuous (fun j (x : S) => iteratedFDerivWithin ℝ m (f j) S x) := by
  intro x
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hKx
  have hKS : Subtype.val '' K ⊆ S := by rintro _ ⟨z, _, rfl⟩; exact z.property
  obtain ⟨C, hC, bpU⟩ := oRI hS f hf
    (hK.image continuous_subtype_val) hKS (m + 1)
    (hbound _ (hK.image continuous_subtype_val) hKS (m + 1))
  have aRG : ball (x : E) r ∩ S ⊆ Subtype.val '' K := by
    intro z hz
    exact ⟨⟨z, hz.2⟩, hball hz.1, rfl⟩
  have zO (j : ℕ) (y : S) (hy : dist y x < r) :
      ‖iteratedFDerivWithin ℝ m (f j) S (x : E) -
        iteratedFDerivWithin ℝ m (f j) S (y : E)‖ ≤ C * ‖(x : E) - y‖ := by
    apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => ((hf j).differentiableOn_iteratedFDerivWithin
        (ENat.natCast_lt_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl m)
        hS z hz.2).hasFDerivWithinAt.mono inter_subset_right)
      (fun z hz => ?_) ((convex_ball (x : E) r).inter hconv)
      ⟨hy, y.property⟩ ⟨mem_ball_self hr, x.property⟩
    rw [norm_fderivWithin_iteratedFDerivWithin]
    exact bpU j z (aRG hz)
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨min r (ε / (C + 1)), lt_min hr (div_pos hε (by linarith)), ?_⟩
  intro y hy j
  have hyr : dist y x < r := hy.trans_le (min_le_left _ _)
  have hys : dist y x < ε / (C + 1) := hy.trans_le (min_le_right _ _)
  calc
    dist (iteratedFDerivWithin ℝ m (f j) S (x : E))
        (iteratedFDerivWithin ℝ m (f j) S (y : E)) ≤ C * dist y x := by
      simpa only [dist_eq_norm, Subtype.dist_eq, norm_sub_rev] using zO j y hyr
    _ ≤ (C + 1) * dist y x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < ε := by simpa only [mul_comm] using (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hys
end
section
open Set Filter
open scoped ContDiff Topology
theorem TendstoUniformlyOn.u8j
    {𝕜 E F G α : Type*} [Qq 𝕜]
    [Qc E] [Qh 𝕜 E]
    [Qc F] [Qh 𝕜 F]
    [Qc G] [Qh 𝕜 G]
    {l : Filter α} {S K : Set E} {f : α → E → F} {g : E → F}
    {n : ℕ∞ω} {r : ℕ}
    (nQ : Jb
      (fun k => iteratedFDerivWithin 𝕜 r (f k) S)
      (iteratedFDerivWithin 𝕜 r g S) l K)
    (L : F →L[𝕜] G) (hS : Qv 𝕜 S) (hK : K ⊆ S)
    (hf : ∀ᶠ k in l, Qk 𝕜 n (f k) S)
    (hg : Qk 𝕜 n g S) (hr : r ≤ n) :
    Jb
      (fun k => iteratedFDerivWithin 𝕜 r (L ∘ f k) S)
      (iteratedFDerivWithin 𝕜 r (L ∘ g) S) l K := by
  have h := (ContinuousLinearMap.compContinuousMultilinearMapL 𝕜
    (fun _ : Fin r => E) F G L).uniformContinuous.comp_tendstoUniformlyOn nQ
  apply (h.congr ?_).congr_right ?_
  · filter_upwards [hf] with k hk x hx
    exact (L.iteratedFDerivWithin_comp_left (hk x (hK hx)) hS (hK hx) hr).symm
  · intro x hx
    exact (L.iteratedFDerivWithin_comp_left (hg x (hK hx)) hS (hK hx) hr).symm
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace PoincareMT.nF
theorem u9r
    {S X : Type*} [Jd X]
    (E : UniformSpace.Completion X) (x : ℕ → S → X) (q : ℕ → X) (R : ℕ → ℝ)
    (aja : ∀ i, 0 < R i) {a m : ℝ} (hm : 0 < m) (ham : a ≤ m)
    (hcenter : Tendsto
      (fun i => Real.sqrt (R i) * dist (q i : UniformSpace.Completion X) E)
      atTop (𝓝 m))
    (tO : ∀ᶠ i in atTop, ∀ u : S,
      Real.sqrt (R i) * dist (x i u) (q i) ≤ 3 * a / 64) :
    ∀ᶠ i in atTop, ∀ u : S,
      dist (x i u : UniformSpace.Completion X) E / (Real.sqrt (R i))⁻¹ ∈
        Icc (3 * m / 4) (5 * m / 4) := by
  have vcW : ∀ᶠ i in atTop,
      7 * m / 8 < Real.sqrt (R i) * dist (q i : UniformSpace.Completion X) E :=
    (tendsto_order.mp hcenter).1 (7 * m / 8) (by linarith only [hm])
  have vcX : ∀ᶠ i in atTop,
      Real.sqrt (R i) * dist (q i : UniformSpace.Completion X) E < 9 * m / 8 :=
    (tendsto_order.mp hcenter).2 (9 * m / 8) (by linarith only [hm])
  filter_upwards [vcW, vcX, tO] with i nW tW tO
  intro u
  have aao :
      |dist (x i u : UniformSpace.Completion X) E -
        dist (q i : UniformSpace.Completion X) E| ≤ dist (x i u) (q i) := by
    simpa only [UniformSpace.Completion.dist_eq] using
      abs_dist_sub_le (x i u : UniformSpace.Completion X)
        (q i : UniformSpace.Completion X) E
  have yT : 0 ≤ Real.sqrt (R i) := (Real.sqrt_pos.mpr (aja i)).le
  have vcY := mul_le_mul_of_nonneg_left (abs_le.mp aao).1 yT
  have vcZ := mul_le_mul_of_nonneg_left (abs_le.mp aao).2 yT
  have aUe : Real.sqrt (R i) * dist (x i u) (q i) ≤ m / 8 :=
    (tO u).trans (by linarith only [ham, hm])
  rw [div_inv_eq_mul]
  constructor <;> nlinarith only [nW, tW, vcY, vcZ, aUe]
end PoincareMT.nF
end
end
section
open Set Filter
open scoped Topology
namespace Real
theorem vah
    (R : ℝ → ℝ) {eta c B : ℝ} (jh : 0 < eta) (hc : 0 < c)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) eta, c < R t * t ^ 2 ∧ R t * t ^ 2 ≤ B) :
    ∃ rho ∈ Icc c B, ∃ phi : ℕ → ℕ, StrictMono phi ∧
      let d : ℕ → ℝ := fun i => eta / ((phi i : ℝ) + 2)
      (∀ i : ℕ, d i ∈ Ioo (0 : ℝ) eta ∧ 0 < R (d i) ∧
        c < R (d i) * d i ^ 2 ∧ R (d i) * d i ^ 2 ≤ B) ∧
      Tendsto d atTop (𝓝[>] (0 : ℝ)) ∧
      Tendsto (fun i => R (d i)) atTop atTop ∧
      Tendsto (fun i => R (d i) * d i ^ 2) atTop (𝓝 rho) ∧
      Tendsto (fun i => Real.sqrt (R (d i)) * d i) atTop (𝓝 (Real.sqrt rho)) ∧
      Tendsto (fun i => 1 / Real.sqrt (R (d i))) atTop (𝓝[>] (0 : ℝ)) := by
  let t : ℕ → ℝ := fun n => eta / ((n : ℝ) + 2)
  have ht (n : ℕ) : t n ∈ Ioo (0 : ℝ) eta := by
    have hden : 1 < (n : ℝ) + 2 := by
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨div_pos jh (zero_lt_one.trans hden), div_lt_self jh hden⟩
  have dBO (n : ℕ) : 0 < R (t n) :=
    (mul_pos_iff_of_pos_right (sq_pos_of_pos (ht n).1)).mp
      (hc.trans (hbound (t n) (ht n)).1)
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      ((tendsto_add_atTop_iff_nat 2).2
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have aBR : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    simpa only [t, mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := eta)).mul hinv
  have vc0 : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨aBR, Eventually.of_forall fun n => (ht n).1⟩
  have vc1 : Tendsto (fun n => t n ^ 2) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => sq_pos_of_pos (ht n).1⟩
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using aBR.pow 2
  have jG : Tendsto (fun n => c * (t n ^ 2)⁻¹) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr (tendsto_inv_nhdsGT_zero.comp vc1)
  have oRv : Tendsto (fun n => R (t n)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n => c * (t n ^ 2)⁻¹) _ jG
    intro n
    have hh := (div_le_iff₀ (sq_pos_of_pos (ht n).1)).mpr (hbound (t n) (ht n)).1.le
    simpa only [div_eq_mul_inv] using hh
  have lB : Tendsto (fun n => 1 / Real.sqrt (R (t n))) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh := Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp oRv)
      simpa only [Function.comp_def, Real.sqrt_inv, Real.sqrt_zero, one_div] using hh
    · exact Eventually.of_forall fun n =>
        one_div_pos.mpr (Real.sqrt_pos.mpr (dBO n))
  let b : ℕ → ℝ := fun n => R (t n) * t n ^ 2
  have hb (n : ℕ) : b n ∈ Icc c B :=
    ⟨(hbound (t n) (ht n)).1.le, (hbound (t n) (ht n)).2⟩
  obtain ⟨rho, jD, phi, jw, ad7⟩ := isCompact_Icc.tendsto_subseq hb
  have aiA : Tendsto (fun i => Real.sqrt (R (t (phi i))) * t (phi i))
      atTop (𝓝 (Real.sqrt rho)) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp ad7
    apply hh.congr'
    apply Eventually.of_forall
    intro i
    change Real.sqrt (R (t (phi i)) * t (phi i) ^ 2) = _
    rw [Real.sqrt_mul (dBO (phi i)).le, Real.sqrt_sq (ht (phi i)).1.le]
  exact ⟨rho, jD, phi, jw,
    fun i => ⟨ht (phi i), dBO (phi i), hbound (t (phi i)) (ht (phi i))⟩,
    vc0.comp jw.tendsto_atTop, oRv.comp jw.tendsto_atTop,
    ad7, aiA, lB.comp jw.tendsto_atTop⟩
end Real
end
section
open Set
open scoped ContDiff
variable {𝕜 E F G U V : Type*} [Qq 𝕜]
  [Qc E] [Qh 𝕜 E]
  [Qc F] [Qh 𝕜 F]
  [Qc G] [Qh 𝕜 G]
  [Qc U] [Qh 𝕜 U]
  [Qc V] [Qh 𝕜 V]
theorem ContinuousLinearEquiv.vdM
    (L : E ≃L[𝕜] F) (f : F → G) (a x : E) (m : ℕ) :
    ‖iteratedFDeriv 𝕜 m (fun y => f (L (y - a))) x‖ ≤
      ‖iteratedFDeriv 𝕜 m f (L (x - a))‖ * ‖L.toContinuousLinearMap‖ ^ m := by
  have heq := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (mem_univ (L (x - a))) m
  simp only [preimage_univ, iteratedFDerivWithin_univ] at heq
  change ‖iteratedFDeriv 𝕜 m (fun y => (f ∘ L) (y - a)) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub, heq]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv 𝕜 m f (L (x - a))).norm_compContinuousLinearMap_le
      (fun _ : Fin m => L.toContinuousLinearMap)
theorem vdN
    {f : E → U →L[𝕜] V →L[𝕜] G} {x : E} {N : ℕ∞ω}
    (hf : Qo 𝕜 N f x) {m : ℕ} (hm : m ≤ N) (u : U) (v : V) :
    ‖iteratedFDeriv 𝕜 m (fun y => f y u v) x‖ ≤
      ‖u‖ * ‖v‖ * ‖iteratedFDeriv 𝕜 m f x‖ := by
  calc
    _ ≤ ‖v‖ * ‖iteratedFDeriv 𝕜 m (fun y => f y u) x‖ :=
      norm_iteratedFDeriv_clm_apply_const (hf.clm_apply contDiffAt_const) hm
    _ ≤ ‖v‖ * (‖u‖ * ‖iteratedFDeriv 𝕜 m f x‖) :=
      mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_clm_apply_const hf hm) (norm_nonneg v)
    _ = _ := by ring
theorem ContinuousLinearEquiv.oRQ
    (L : E ≃L[𝕜] F) {f : F → U →L[𝕜] V →L[𝕜] G} (a x : E) (m : ℕ)
    (hf : Qo 𝕜 m f (L (x - a))) (c : 𝕜) (u : U) (v : V) :
    ‖iteratedFDeriv 𝕜 m (fun y => c • f (L (y - a)) u v) x‖ ≤
      ‖c‖ * ‖u‖ * ‖v‖ * ‖L.toContinuousLinearMap‖ ^ m *
        ‖iteratedFDeriv 𝕜 m f (L (x - a))‖ := by
  have he : Qo 𝕜 m (fun y => f y u v) (L (x - a)) :=
    (hf.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have h := L.vdM (fun y => c • f y u v) a x m
  rw [iteratedFDeriv_const_smul_apply' he, norm_smul] at h
  calc
    _ ≤ (‖c‖ * (‖u‖ * ‖v‖ * ‖iteratedFDeriv 𝕜 m f (L (x - a))‖)) *
        ‖L.toContinuousLinearMap‖ ^ m := h.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (vdN hf le_rfl u v) (norm_nonneg c))
          (pow_nonneg (norm_nonneg _) m))
    _ = _ := by ring
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.Proofs.nF.bvM
variable {ι E F G H : Type*}
  [Qc E] [Qh ℝ E]
  [Qc F] [Qh ℝ F]
  [Qc G] [Qh ℝ G]
  [Qc H] [Qh ℝ H]
def akd (n : ℕ) (f : ι → E → F) (x : ι → E) : Prop :=
  ∀ m : ℕ, m ≤ n → ∃ C : ℝ, ∀ i,
    ‖iteratedFDeriv ℝ m (f i) (x i)‖ ≤ C
theorem akd.b4F {m n : ℕ} {f : ι → E → F} {x : ι → E}
    (h : akd n f x) (hmn : m ≤ n) :
    akd m f x :=
  fun j hj => h j (hj.trans hmn)
theorem akd.bp8 {n : ℕ} {f : ι → E → F} {x : ι → E}
    (h : akd n f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, m ≤ n → ∀ i,
      ‖iteratedFDeriv ℝ m (f i) (x i)‖ ≤ C := by
  classical
  choose c hc using fun j : Finset.range (n + 1) =>
    h j.1 (Nat.le_of_lt_succ (Finset.mem_range.1 j.2))
  let C : ℝ := ∑ j : Finset.range (n + 1), max (c j) 0
  refine ⟨C, Finset.sum_nonneg (fun j _ => le_max_right _ _), ?_⟩
  intro m hm i
  let j : Finset.range (n + 1) := ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm)⟩
  exact (hc j i).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun k _ => le_max_right _ _) (Finset.mem_univ j)))
theorem akd.congr_germ {n : ℕ} {f g : ι → E → F} {x : ι → E}
    (h : akd n f x) (heq : ∀ i, f i =ᶠ[𝓝 (x i)] g i) :
    akd n g x := by
  intro m hm
  obtain ⟨C, hC⟩ := h m hm
  refine ⟨C, fun i => ?_⟩
  rw [← ((heq i).iteratedFDeriv ℝ m).eq_of_nhds]
  exact hC i
theorem akd.c71 {n : ℕ} {f : ι → E → F} {x : ι → E}
    (hzero : ∃ C : ℝ, ∀ i, ‖f i (x i)‖ ≤ C)
    (h : akd n (fun i => fderiv ℝ (f i)) x) :
    akd (n + 1) f x := by
  intro m hm
  cases m with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hzero
  | succ m =>
      obtain ⟨C, hC⟩ := h m (by omega)
      exact ⟨C, fun i => by simpa only [norm_iteratedFDeriv_fderiv] using hC i⟩
theorem akd.clm {n : ℕ} {f : ι → E → F} {x : ι → E}
    (h : akd n f x)
    (hf : ∀ i, Qo ℝ ∞ (f i) (x i)) (L : F →L[ℝ] G) :
    akd n (fun i y => L (f i y)) x := by
  intro m hm
  obtain ⟨C, hC⟩ := h m hm
  refine ⟨‖L‖ * C, fun i => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left (hf i)
    (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)).trans
      (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg L))
theorem akd.sub {n : ℕ} {f g : ι → E → F} {x : ι → E}
    (hf : akd n f x) (hg : akd n g x)
    (hcf : ∀ i, Qo ℝ ∞ (f i) (x i))
    (hcg : ∀ i, Qo ℝ ∞ (g i) (x i)) :
    akd n (fun i y => f i y - g i y) x := by
  intro m hm
  obtain ⟨C, hC⟩ := hf m hm
  obtain ⟨D, hD⟩ := hg m hm
  refine ⟨C + D, fun i => ?_⟩
  change ‖iteratedFDeriv ℝ m (f i - g i) (x i)‖ ≤ C + D
  rw [iteratedFDeriv_sub_apply
    ((hcf i).of_le (by exact_mod_cast le_top))
    ((hcg i).of_le (by exact_mod_cast le_top))]
  exact (norm_sub_le _ _).trans (add_le_add (hC i) (hD i))
theorem lnP
    (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {x : E}
    (hf : Qo ℝ ∞ f x) (hg : Qo ℝ ∞ g x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (m - j) g x‖ := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn
    (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn
    (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨v, hv, hvo, hxv⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear
    (hfs.mono (fun _ hy => (hv hy).1)) (hgt.mono (fun _ hy => (hv hy).2))
    hvo.uniqueDiffOn hxv (le_refl (m : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hvo hxv] using h
theorem akd.bilinear {n : ℕ} {f : ι → E → F} {g : ι → E → G}
    {x : ι → E} (hf : akd n f x) (hg : akd n g x)
    (hcf : ∀ i, Qo ℝ ∞ (f i) (x i))
    (hcg : ∀ i, Qo ℝ ∞ (g i) (x i)) (B : F →L[ℝ] G →L[ℝ] H) :
    akd n (fun i y => B (f i y) (g i y)) x := by
  obtain ⟨C, hC0, hC⟩ := hf.bp8
  obtain ⟨D, hD0, hD⟩ := hg.bp8
  intro m hm
  refine ⟨‖B‖ * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * C * D,
    fun i => ?_⟩
  refine (lnP B (hcf i) (hcg i) m).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
  apply Finset.sum_le_sum
  intro j hj
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  gcongr
  · exact hC j (hjm.trans hm) i
  · exact hD (m - j) ((Nat.sub_le _ _).trans hm) i
theorem akd.clm_comp {n : ℕ}
    {f : ι → E → G →L[ℝ] H} {g : ι → E → F →L[ℝ] G} {x : ι → E}
    (hf : akd n f x) (hg : akd n g x)
    (hcf : ∀ i, Qo ℝ ∞ (f i) (x i))
    (hcg : ∀ i, Qo ℝ ∞ (g i) (x i)) :
    akd n (fun i y => (f i y).comp (g i y)) x :=
  hf.bilinear hg hcf hcg (ContinuousLinearMap.compL ℝ F G H)
theorem akd.jCq {n : ℕ}
    {f : ι → E → F} {g : ι → F → G} {x : ι → E}
    (hf : akd n (fun i => fderiv ℝ (f i)) x)
    (hg : akd n g (fun i => f i (x i)))
    (hcf : ∀ i, Qo ℝ ∞ (f i) (x i))
    (hcg : ∀ i, Qo ℝ ∞ (g i) (f i (x i))) :
    akd n (fun i => g i ∘ f i) x := by
  obtain ⟨C, _, hC⟩ := hf.bp8
  obtain ⟨D, _, hD⟩ := hg.bp8
  intro m hm
  refine ⟨Nat.factorial m * D * (max C 1) ^ m, fun i => ?_⟩
  apply aF4.cyN
    ((hcg i).of_le (by exact_mod_cast le_top))
    ((hcf i).of_le (by exact_mod_cast le_top))
  · intro j hj
    exact hD j (hj.trans hm) i
  · intro j hjpos hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [← norm_iteratedFDeriv_fderiv]
    exact (hC k (by omega) i).trans
      ((le_max_left C 1).trans
        (le_self_pow₀ (le_max_right C 1) (by omega)))
end PoincareMT.Proofs.nF.bvM
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare
variable {𝕜 E : Type*} [Qq 𝕜]
  [Qc E] [Qh 𝕜 E]
  {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
  [Nonempty U] [Nonempty V]
theorem ifb :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞
      (fun x : U => (⟨x.val, hUV x.property⟩ : V)) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  intro x
  let j : U → V := fun y => ⟨y.val, hUV y.property⟩
  have hi := bHw 𝓘(𝕜, E) V hV ∞ (j x)
  have hx := bHw 𝓘(𝕜, E) U hU ∞ x
  apply (hx.comp 𝓘(𝕜, E) V hi.localInverse_isLocalDiffeomorphAt).congr_of_eventuallyEq
  filter_upwards [hi.localInverse_eventuallyEq_right.comp_tendsto
    hx.contMDiffAt.continuousAt] with y hy
  apply Subtype.ext
  exact hy.symm
theorem oRz (x : U) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (fun y : U => (⟨y.val, hUV y.property⟩ : V)) x =
      ContinuousLinearMap.id 𝕜 E := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, E)) (n := ∞)
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, E)) (n := ∞)
  let j : U → V := fun y => ⟨y.val, hUV y.property⟩
  have hj := ifb (𝕜 := 𝕜) hU hV hUV x
  have hi := bHw 𝓘(𝕜, E) V hV ∞ (j x)
  have hdU : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (Subtype.val : U → E) x =
      ContinuousLinearMap.id 𝕜 E := mfderiv_extChartAt_self
  have hdV : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (Subtype.val : V → E) (j x) =
      ContinuousLinearMap.id 𝕜 E := mfderiv_extChartAt_self
  ext z
  have hcomp := mfderiv_comp_apply x (hi.mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp)) z
  change mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (Subtype.val : U → E) x z =
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (Subtype.val : V → E) (j x)
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) j x z) at hcomp
  rw [hdU, hdV] at hcomp
  exact hcomp.symm
end Poincare
end
section
noncomputable section
namespace PoincareMT.nF
def aYZ (r s d : ℝ) : ℝ :=
  Real.sqrt ((r - s) ^ 2 + r * s * d ^ 2)
theorem oRD {r s d : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    aYZ r s d ^ 2 = (r - s) ^ 2 + r * s * d ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hr hs) (sq_nonneg _)))
theorem u9S (r : ℝ) : aYZ r r 0 = 0 := by
  simp [aYZ]
theorem u9T (r s d : ℝ) :
    aYZ r s d = aYZ s r d := by
  unfold aYZ
  congr 1
  ring
theorem oPU {r s d : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |r - s| ≤ aYZ r s d := by
  apply Real.abs_le_sqrt
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hr hs) (sq_nonneg d))
theorem u9Q {a r s d : ℝ}
    (ha : 0 ≤ a) (hr : a ≤ r) (hs : a ≤ s) :
    a * d ≤ aYZ r s d := by
  apply Real.le_sqrt_of_sq_le
  have hp : a * a ≤ r * s := mul_le_mul hr hs ha (ha.trans hr)
  have hmul := mul_le_mul_of_nonneg_right hp (sq_nonneg d)
  nlinarith only [hmul, sq_nonneg (r - s)]
theorem u9R {b r s d : ℝ}
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hr : r ≤ b) (hs : s ≤ b) (hd : 0 ≤ d) :
    aYZ r s d ≤ |r - s| + b * d := by
  have hb : 0 ≤ b := hr0.trans hr
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (abs_nonneg _) (mul_nonneg hb hd), ?_⟩
  have hp : r * s ≤ b * b := mul_le_mul hr hs hs0 hb
  have hmul := mul_le_mul_of_nonneg_right hp (sq_nonneg d)
  have mD : 0 ≤ |r - s| * (b * d) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg hb hd)
  nlinarith only [hmul, mD, sq_abs (r - s)]
theorem oPV {r s d c : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    aYZ r (c * s) d ^ 2 =
      c ^ 2 * s ^ 2 + r ^ 2 -
        c * (s ^ 2 + r ^ 2 - aYZ r s d ^ 2) := by
  rw [oRD hr (mul_nonneg hc hs), oRD hr hs]
  ring
end PoincareMT.nF
end
end
section
open Set Topology
theorem oRE
    {X : Type*} [Qb X] (U : Set X) (x : X) :
    closure (connectedComponentIn U x) ⊆ connectedComponentIn U x ∪ Uᶜ := by
  by_cases hx : x ∈ U
  · intro y hy
    by_cases hyU : y ∈ U
    · left
      rw [connectedComponentIn_eq_image hx] at hy ⊢
      have hsub : (⟨y, hyU⟩ : U) ∈ closure (connectedComponent (⟨x, hx⟩ : U)) := by
        rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
        exact hy
      exact ⟨⟨y, hyU⟩,
        (isClosed_connectedComponent (x := (⟨x, hx⟩ : U))).closure_eq ▸ hsub, rfl⟩
    · exact Or.inr hyU
  · simp only [connectedComponentIn_eq_empty hx, closure_empty, empty_subset]
theorem vdi
    {X : Type*} [Qb X] [Qy X] [Jc X]
    {S V : Set X} (hS : IsClosed S) (hne : S.Nonempty) (hV : IsOpen V)
    (hSV : S ⊆ V) {x : X} (hx : x ∈ Sᶜ) :
    (connectedComponentIn Sᶜ x ∩ V).Nonempty := by
  by_contra hn
  have hdis : connectedComponentIn Sᶜ x ⊆ Vᶜ := by
    intro y hy hyV
    exact hn ⟨y, hy, hyV⟩
  have hclosure : closure (connectedComponentIn Sᶜ x) ⊆ Vᶜ :=
    closure_minimal hdis hV.isClosed_compl
  have hclosed : IsClosed (connectedComponentIn Sᶜ x) := by
    apply isClosed_of_closure_subset
    intro y hy
    rcases oRE Sᶜ x hy with h | h
    · exact h
    · exact False.elim (hclosure hy (hSV (by simpa only [compl_compl] using h)))
  have hall : connectedComponentIn Sᶜ x = univ :=
    (show IsClopen (connectedComponentIn Sᶜ x) from
      ⟨hclosed, hS.isOpen_compl.connectedComponentIn⟩).eq_univ
        ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨s, hs⟩ := hne
  exact connectedComponentIn_subset Sᶜ x (hall.symm ▸ mem_univ s) hs
theorem vdj
    {X : Type*} [Qb X] [Qy X] [Jc X]
    {S V B₀ B₁ : Set X} (hS : IsClosed S) (hne : S.Nonempty) (hV : IsOpen V)
    (hSV : S ⊆ V) (asY : V \ S = B₀ ∪ B₁)
    (hB₀ : IsPreconnected B₀) (hB₁ : IsPreconnected B₁)
    {x₀ x₁ : X} (hx₀ : x₀ ∈ B₀) (hx₁ : x₁ ∈ B₁) :
    Sᶜ = connectedComponentIn Sᶜ x₀ ∪ connectedComponentIn Sᶜ x₁ := by
  have hsub : B₀ ∪ B₁ ⊆ Sᶜ := by
    rw [← asY]
    exact sdiff_subset_compl V S
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y, hy, hyV⟩ :=
      vdi hS hne hV hSV hx
    have hyB : y ∈ B₀ ∪ B₁ :=
      asY ▸ ⟨hyV, connectedComponentIn_subset Sᶜ x hy⟩
    rcases hyB with hy₀ | hy₁
    · have heq := (connectedComponentIn_eq hy).trans (connectedComponentIn_eq
        (hB₀.subset_connectedComponentIn hx₀ (subset_union_left.trans hsub) hy₀)).symm
      exact Or.inl (heq ▸ mem_connectedComponentIn hx)
    · have heq := (connectedComponentIn_eq hy).trans (connectedComponentIn_eq
        (hB₁.subset_connectedComponentIn hx₁ (subset_union_right.trans hsub) hy₁)).symm
      exact Or.inr (heq ▸ mem_connectedComponentIn hx)
  · exact union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
theorem oRF
    {X : Type*} [Qb X] [Jc X]
    {S B : Set X} (hS : IsClosed S) {x : X}
    (hB : B ⊆ connectedComponentIn Sᶜ x) (hSB : S ⊆ closure B) :
    frontier (connectedComponentIn Sᶜ x) = S := by
  rw [hS.isOpen_compl.connectedComponentIn.frontier_eq]
  apply Subset.antisymm
  · rintro y ⟨cl5, hy⟩
    have h := (oRE Sᶜ x cl5).resolve_left hy
    simpa only [compl_compl] using h
  · intro y hy
    exact ⟨closure_mono hB (hSB hy), fun h => connectedComponentIn_subset Sᶜ x h hy⟩
end
section
open Set Filter
open scoped Topology
theorem IsPreconnected.lnM
    {X : Type*} [Qb X] {A U F : Set X}
    (hA : IsPreconnected A) (hAU : A ⊆ U)
    (hF : ∀ z ∈ F, _root_.connectedComponentIn U z = F)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) : x ∈ F ↔ y ∈ F := by
  constructor
  · intro hxF
    exact hF x hxF ▸ hA.subset_connectedComponentIn hx hAU hy
  · intro hyF
    exact hF y hyF ▸ hA.subset_connectedComponentIn hy hAU hx
theorem JoinedIn.oRA
    {X : Type*} [Qb X] {Y : ℕ → Type*}
    [∀ k, Qb (Y k)]
    (V : ℕ → Set X) (hopen : ∀ k, IsOpen (V k)) (hmono : Monotone V)
    (hcover : (⋃ k, V k) = univ) {S : Set X} {j : ℕ} (hS : S ⊆ V j)
    (e : ∀ k, X → Y k) (T : ∀ k, Set (Y k))
    (hcont : ∀ k, Qj (e k) (V k))
    (hinj : ∀ k, InjOn (e k) (V k))
    (hmap : ∀ k, MapsTo (e k) (V k) (T k)) {x₀ x₁ : X}
    (abf : JoinedIn Sᶜ x₀ x₁) :
    ∀ᶠ k in atTop, ∀ F : Set (Y k),
      (∀ z ∈ F, connectedComponentIn (T k \ e k '' S) z = F) →
      (e k x₀ ∈ F ↔ e k x₁ ∈ F) := by
  obtain ⟨γ, hγ⟩ := abf
  have hcompact : Ql (range γ) := isCompact_range γ.continuous
  obtain ⟨l, hl⟩ := hcompact.elim_directed_cover V hopen (by rw [hcover]; exact subset_univ _)
    hmono.directed_le
  filter_upwards [eventually_ge_atTop (max j l)] with k hk
  intro F hF
  have hSK : S ⊆ V k := hS.trans (hmono ((le_max_left _ _).trans hk))
  have hK : range γ ⊆ V k := hl.trans (hmono ((le_max_right _ _).trans hk))
  have himage : e k '' range γ ⊆ T k \ e k '' S := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hmap k (hK hx), ?_⟩
    rintro ⟨z, hz, heq⟩
    have hzx : z = x := hinj k (hSK hz) (hK hx) heq
    obtain ⟨t, rfl⟩ := hx
    exact hγ t (hzx ▸ hz)
  have hconnected : IsPreconnected (e k '' range γ) :=
    (isPreconnected_range γ.continuous).image (e k) ((hcont k).mono hK)
  have hx₀ : e k x₀ ∈ e k '' range γ :=
    mem_image_of_mem _ ⟨0, γ.source⟩
  have hx₁ : e k x₁ ∈ e k '' range γ :=
    mem_image_of_mem _ ⟨1, γ.target⟩
  exact hconnected.lnM himage hF hx₀ hx₁
theorem vda
    {X : Type*} [Qb X] {Y : ℕ → Type*}
    [∀ k, Qb (Y k)]
    (V : ℕ → Set X) (hopen : ∀ k, IsOpen (V k)) (hmono : Monotone V)
    (hcover : (⋃ k, V k) = univ) {S : Set X} {j : ℕ} (hS : S ⊆ V j)
    (e : ∀ k, X → Y k) (T : ∀ k, Set (Y k))
    (hcont : ∀ k, Qj (e k) (V k))
    (hinj : ∀ k, InjOn (e k) (V k))
    (hmap : ∀ k, MapsTo (e k) (V k) (T k)) {x₀ x₁ : X}
    (ae0 : ∀ᶠ k in atTop, ∃ F : Set (Y k),
      (∀ z ∈ F, connectedComponentIn (T k \ e k '' S) z = F) ∧
      (e k x₀ ∈ F ↔ e k x₁ ∉ F)) :
    ¬ JoinedIn Sᶜ x₀ x₁ := by
  intro abf
  have htail := abf.oRA V hopen hmono hcover hS e T hcont hinj hmap
  obtain ⟨k, hk, F, hF, atY⟩ := (htail.and ae0).exists
  have aap := hk F hF
  tauto
end
section
open Set Filter
open scoped Topology
theorem IsConnected.vc6
    {X : Type*} [Qb X] {S U : Set X}
    (hS : IsConnected S) (hU : IsOpen U) (f : X → ℝ) {B : ℝ}
    (cW : ∀ x ∈ frontier U, f x ≤ B)
    (tW : ∀ x ∈ S, B < f x)
    (nZ : (S ∩ U).Nonempty) : S ⊆ U := by
  let _ : Qy S := Subtype.connectedSpace hS
  have hdisjoint : Disjoint (frontier U) S := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge (cW x hx)) (tW x hy)
  have hclopen : IsClopen ((Subtype.val : S → X) ⁻¹' U) :=
    isClopen_preimage_val hU hdisjoint
  obtain ⟨p, hpS, hpU⟩ := nZ
  have kL := hclopen.eq_univ ⟨⟨p, hpS⟩, hpU⟩
  intro x hx
  have hmem : (⟨x, hx⟩ : S) ∈ (univ : Set S) := mem_univ _
  rw [← kL] at hmem
  exact hmem
theorem vc7
    {X Y : Type*} [Qb X] [Qb Y]
    {I : Type*} {l : Filter I} {U : Set X} (hU : IsOpen U)
    (hcompact : Ql (frontier U)) (f : X → ℝ)
    (hf : Qj f (frontier U))
    {S : Set Y} (hS : IsConnected S)
    (e : I → Y → X) (he : ∀ i, Qj (e i) S)
    {p : Y} (hp : p ∈ S) (hcenter : ∀ i, e i p ∈ U)
    (L : I → ℝ) (hL : Tendsto L l atTop)
    (jG : ∀ᶠ i in l, ∀ x ∈ S, L i ≤ f (e i x)) :
    ∀ᶠ i in l, e i '' S ⊆ U := by
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image hf
  filter_upwards [hL.eventually_gt_atTop B, jG] with i hi hbound
  apply (hS.image (e i) (he i)).vc6 hU f
  · intro x hx
    exact hB (mem_image_of_mem f hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact hi.trans_le (hbound x hx)
  · exact ⟨e i p, ⟨p, hp, rfl⟩, hcenter i⟩
end
section
universe u v
namespace List
theorem vc3 {α : Type u} {β : Type v}
    (l : List α) (C : α → β → Prop) (R : α → α → Prop)
    (E : α → β → α → β → Prop)
    (hl : l.IsChain R)
    (agu : ∀ a ∈ l, ∃ u, C a u)
    (u6 : ∀ a ∈ l, ∀ b ∈ l, R a b →
      ∃ u v, C a u ∧ C b v ∧ E a u b v)
    (lV : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, ∀ u v w z,
      R a b → R b c → E a u b v → E b w c z → v = w) :
    ∃ q : List (α × β), q.map Prod.fst = l ∧
      (∀ p ∈ q, C p.1 p.2) ∧
      q.IsChain (fun p q => E p.1 p.2 q.1 q.2) := by
  revert hl agu u6 lV
  induction l using List.twoStepInduction with
  | nil =>
    intro _ _ _ _
    refine ⟨[], rfl, ?_, IsChain.nil⟩
    intro p hp
    cases hp
  | singleton a =>
    intro _ agu _ _
    obtain ⟨u₀, hu₀⟩ := agu a (by simp)
    refine ⟨[(a, u₀)], rfl, ?_, IsChain.singleton _⟩
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact hu₀
  | cons_cons a b l _ vc4 =>
    intro hl agu u6 lV
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hl
    have ha : a ∈ a :: b :: l := List.mem_cons_self
    have hb : b ∈ a :: b :: l := List.mem_cons_of_mem a List.mem_cons_self
    obtain ⟨u₀, v₀, hu₀, hv₀, huv⟩ := u6 a ha b hb hab
    cases l with
    | nil =>
      refine ⟨[(a, u₀), (b, v₀)], rfl, ?_, List.isChain_pair.mpr huv⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hu₀
      · rcases List.mem_singleton.mp hp with rfl
        exact hv₀
    | cons c l =>
      have hc : c ∈ a :: b :: c :: l :=
        List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self)
      have hbc : R b c := (List.isChain_cons_cons.mp htail).1
      obtain ⟨q, aMB, hqC, hqE⟩ := vc4 b htail
        (fun x hx => agu x (List.mem_cons_of_mem a hx))
        (fun x hx y hy => u6 x (List.mem_cons_of_mem a hx)
          y (List.mem_cons_of_mem a hy))
        (fun x hx y hy z hz => lV x (List.mem_cons_of_mem a hx)
          y (List.mem_cons_of_mem a hy) z (List.mem_cons_of_mem a hz))
      cases q with
      | nil => simp at aMB
      | cons p q =>
        cases q with
        | nil => simp at aMB
        | cons r q =>
          have hp : p.1 = b := (List.cons.inj aMB).1
          have hr : r.1 = c := (List.cons.inj (List.cons.inj aMB).2).1
          have vc5 : E b p.2 c r.2 := by
            have fO := (List.isChain_cons_cons.mp hqE).1
            change E p.1 p.2 r.1 r.2 at fO
            rw [hp, hr] at fO
            exact fO
          have agN : v₀ = p.2 :=
            lV a ha b hb c hc u₀ v₀ p.2 r.2 hab hbc huv vc5
          refine ⟨(a, u₀) :: p :: r :: q, ?_, ?_, ?_⟩
          · change a :: (p :: r :: q).map Prod.fst = a :: b :: c :: l
            exact congrArg (List.cons a) aMB
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hu₀
            · exact hqC x hx
          · apply List.isChain_cons_cons.mpr
            refine ⟨?_, hqE⟩
            change E a u₀ p.1 p.2
            rw [hp, ← agN]
            exact huv
end List
end
section
open Set
universe u
variable {X : Type u} [Qb X]
theorem IsPreconnected.fOp
    {A C : Set X} (hA : IsPreconnected A) {x y : X}
    (hx : x ∈ A) (hxC : x ∈ C) (hy : y ∈ A) (hyC : y ∉ C) :
    ∃ z ∈ A, z ∈ frontier C := by
  by_contra hnone
  push Not at hnone
  have hsubset : A ⊆ interior C ∪ interior Cᶜ := by
    intro z hz
    have hh : z ∈ (frontier C)ᶜ := hnone z hz
    simpa only [compl_frontier_eq_union_interior] using hh
  have hdisj : Disjoint (interior C) (interior Cᶜ) := by
    apply disjoint_left.mpr
    intro z hz hz'
    exact (interior_subset hz') (interior_subset hz)
  rcases hA.subset_or_subset isOpen_interior isOpen_interior hdisj hsubset with h | h
  · exact hyC (interior_subset (h hy))
  · exact (interior_subset (h hx)) hxC
theorem ContinuousOn.vds
    {C : Set X} (hC : IsClosed C) {γ : ℝ → X} {a b : ℝ}
    (hγ : Qj γ (Icc a b)) (hab : a ≤ b)
    (ha : γ a ∈ C) (hb : γ b ∉ C) :
    ∃ t ∈ Ico a b, γ t ∈ frontier C := by
  obtain ⟨z, ⟨t, ht, rfl⟩, hf⟩ :=
    (isPreconnected_Icc.image γ hγ).fOp
      ⟨a, left_mem_Icc.mpr hab, rfl⟩ ha ⟨b, right_mem_Icc.mpr hab, rfl⟩ hb
  have htb : t < b := lt_of_le_of_ne ht.2 (by
    intro he
    subst t
    exact hb (hC.frontier_subset hf))
  exact ⟨t, ⟨ht.1, htb⟩, hf⟩
theorem ContinuousOn.vdt
    {C : Set X} (hC : IsClosed C) {γ : ℝ → X} {a b : ℝ}
    (hγ : Qj γ (Icc a b)) (hab : a ≤ b)
    (ha : γ a ∉ C) (hb : γ b ∈ C) :
    ∃ t ∈ Ioc a b, γ t ∈ frontier C := by
  obtain ⟨z, ⟨t, ht, rfl⟩, hf⟩ :=
    (isPreconnected_Icc.image γ hγ).fOp
      ⟨b, right_mem_Icc.mpr hab, rfl⟩ hb ⟨a, left_mem_Icc.mpr hab, rfl⟩ ha
  have hat : a < t := lt_of_le_of_ne ht.1 (by
    intro he
    subst t
    exact ha (hC.frontier_subset hf))
  exact ⟨t, ⟨hat, ht.2⟩, hf⟩
end
section
open Set
namespace Poincare
variable {X : Type*} [Qb X]
theorem vdk {S : Set X} (hS : IsClosed S)
    {gamma : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (kN : Qj gamma (Icc a b)) (ha : gamma a ∈ S) :
    ∃ t ∈ Icc a b, gamma t ∈ S ∧ ∀ u ∈ Ioc t b, gamma u ∉ S := by
  let F : Set ℝ := Icc a b ∩ gamma ⁻¹' S
  have hF : Ql F := isCompact_Icc.of_isClosed_subset
    (kN.preimage_isClosed_of_isClosed isClosed_Icc hS) inter_subset_left
  obtain ⟨t, ht, hmax⟩ := hF.exists_isGreatest ⟨a, ⟨le_rfl, hab⟩, ha⟩
  refine ⟨t, ht.1, ht.2, ?_⟩
  intro u hu huS
  exact (not_lt_of_ge (hmax ⟨⟨ht.1.1.trans hu.1.le, hu.2⟩, huS⟩)) hu.1
theorem oRG {S U : Set X} (hS : IsClosed S)
    {gamma : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (kN : Qj gamma (Icc a b))
    (hU : MapsTo gamma (Icc a b) U) (ha : gamma a ∈ S) :
    ∃ t ∈ Icc a b, gamma t ∈ S ∧
      ∀ u ∈ Ioc t b, gamma u ∈ connectedComponentIn (U \ S) (gamma b) := by
  obtain ⟨t, ht, htS, aw7⟩ := vdk hS hab kN ha
  refine ⟨t, ht, htS, ?_⟩
  intro u hu
  have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc (ht.1.trans hu.1.le) le_rfl
  have hconn : IsPreconnected (gamma '' Icc u b) :=
    isPreconnected_Icc.image gamma (kN.mono hsub)
  have hcomp : gamma '' Icc u b ⊆ U \ S := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hU (hsub hv), aw7 v ⟨hu.1.trans_le hv.1, hv.2⟩⟩
  exact hconn.subset_connectedComponentIn
    (mem_image_of_mem gamma (right_mem_Icc.mpr hu.2)) hcomp
    (mem_image_of_mem gamma (left_mem_Icc.mpr hu.2))
end Poincare
end
section
open Set
theorem gxA {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hf : Qj f (Icc a b))
    (ha : f a ≤ c) (hb : c < f b) :
    ∃ s ∈ Icc a b, f s = c ∧ ∀ t ∈ Ioc s b, c < f t := by
  let K : Set ℝ := Icc a b ∩ f ⁻¹' {c}
  have hclosed : IsClosed K := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : Ql K := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨s₀, hs₀, d3H⟩ := intermediate_value_Icc hab hf ⟨ha, hb.le⟩
  have hnonempty : K.Nonempty := ⟨s₀, hs₀, d3H⟩
  obtain ⟨s, hs, dmL⟩ := hcompact.exists_isGreatest hnonempty
  refine ⟨s, hs.1, hs.2, ?_⟩
  intro t ht
  by_contra h
  have hft : f t ≤ c := le_of_not_gt h
  have hsubset : Icc t b ⊆ Icc a b := Icc_subset_Icc (hs.1.1.trans ht.1.le) le_rfl
  obtain ⟨v, hv, heq⟩ := intermediate_value_Icc ht.2 (hf.mono hsubset) ⟨hft, hb.le⟩
  have hvs : v ≤ s := dmL ⟨hsubset hv, heq⟩
  exact (not_lt_of_ge hvs) (ht.1.trans_le hv.1)
end
section
namespace Real
open Filter
open scoped Topology
theorem oRH {R v Q eta B : ℝ}
    (jh : 0 < eta) (hB : 0 ≤ B)
    (hQ : exp (3 + (B + 1) / (2 * eta)) / eta ≤ Q)
    (hR : R ≤ B * Q)
    (ab5 : 0 < v → 2 * v * (log v - 3) ≤ R) :
    v < eta * Q := by
  by_contra h
  have hv : eta * Q ≤ v := le_of_not_gt h
  have a3W : 0 < Q :=
    lt_of_lt_of_le (div_pos (exp_pos _) jh) hQ
  have alA : 0 < v := lt_of_lt_of_le (mul_pos jh a3W) hv
  have hexp : exp (3 + (B + 1) / (2 * eta)) ≤ v := by
    calc
      exp (3 + (B + 1) / (2 * eta)) ≤ Q * eta := (div_le_iff₀ jh).mp hQ
      _ = eta * Q := mul_comm _ _
      _ ≤ v := hv
  have hlog := log_le_log (exp_pos _) hexp
  rw [log_exp] at hlog
  have hden : 0 < 2 * eta := by positivity
  have vdl : B + 1 ≤ (log v - 3) * (2 * eta) :=
    (div_le_iff₀ hden).mp (by linarith)
  have vdm : 0 ≤ log v - 3 := by
    have : 0 ≤ (B + 1) / (2 * eta) := by positivity
    linarith
  have ae2r := ab5 alA
  have bxN := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)) vdm
  have abK := mul_le_mul_of_nonneg_right vdl a3W.le
  nlinarith
theorem vdn {α : Type*} {l : Filter α}
    {R v Q : α → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hQ : Tendsto Q l atTop)
    (hv : ∀ᶠ k in l, 0 ≤ v k)
    (hR : ∀ᶠ k in l, R k ≤ B * Q k)
    (ab5 : ∀ᶠ k in l, 0 < v k → 2 * v k * (log (v k) - 3) ≤ R k) :
    Tendsto (fun k ↦ v k / Q k) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hQ.eventually_gt_atTop 0, hv] with k hkQ hkv
    exact ha.trans_le (div_nonneg hkv hkQ.le)
  · intro eta jh
    filter_upwards [hQ.eventually_ge_atTop (exp (3 + (B + 1) / (2 * eta)) / eta),
      hQ.eventually_gt_atTop 0, hR, ab5] with k hkQ vdo hkR vdp
    exact (div_lt_iff₀ vdo).mpr (oRH jh hB hkQ hkR vdp)
end Real
end
section
open Set
namespace UniformSpace.Completion
theorem vdh
    {Y : Type*} [Jd Y] (E : Completion Y)
    (abY : E ∉ range ((↑) : Y → Completion Y))
    (x : Y) {rho : ℝ} (hcompact : Ql (closure (Metric.ball x rho))) :
    rho ≤ dist (x : Completion Y) E := by
  apply le_of_not_gt
  intro cQ
  let K : Set (Completion Y) :=
    ((↑) : Y → Completion Y) '' closure (Metric.ball x rho)
  have hK : Ql K := hcompact.image (continuous_coe Y)
  have hEK : E ∈ K := by
    rw [← hK.isClosed.closure_eq]
    rw [Metric.mem_closure_iff]
    intro epsilon hepsilon
    obtain ⟨q, hq⟩ := denseRange_coe.exists_dist_lt E
      (lt_min hepsilon (sub_pos.mpr cQ))
    have aV6 : q ∈ Metric.ball x rho := by
      have adp := dist_triangle (x : Completion Y) E (q : Completion Y)
      rw [Completion.dist_eq] at adp
      have lZ := hq.trans_le (min_le_right _ _)
      rw [Metric.mem_ball, dist_comm]
      linarith only [adp, lZ]
    exact ⟨(q : Completion Y), ⟨q, subset_closure aV6, rfl⟩,
      hq.trans_le (min_le_left _ _)⟩
  obtain ⟨q, _hq, hqE⟩ := hEK
  exact abY ⟨q, hqE⟩
end UniformSpace.Completion
end
section
open scoped NNReal
theorem LipschitzWith.u91
    {X : Type*} [PseudoMetricSpace X] {r : X → ℝ}
    (hr : LipschitzWith 1 r) {B : ℝ≥0}
    (hB : ∀ x, |r x| ≤ (B : ℝ)) :
    LipschitzWith B (fun x => r x ^ 2 / 2) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hdiff : |r x - r y| ≤ dist x y := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hr.dist_le_mul x y
  have hsum : |r x + r y| ≤ 2 * (B : ℝ) := by
    calc
      _ ≤ |r x| + |r y| := abs_add_le _ _
      _ ≤ (B : ℝ) + B := add_le_add (hB x) (hB y)
      _ = _ := by ring
  rw [Real.dist_eq]
  calc
    |r x ^ 2 / 2 - r y ^ 2 / 2| = |r x - r y| * |r x + r y| / 2 := by
      rw [show r x ^ 2 / 2 - r y ^ 2 / 2 =
        (r x - r y) * (r x + r y) / 2 by ring, abs_div, abs_mul]
      norm_num
    _ ≤ dist x y * (2 * (B : ℝ)) / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul hdiff hsum (abs_nonneg _) dist_nonneg) (by norm_num)
    _ = (B : ℝ) * dist x y := by ring
end
section
theorem ContinuousLinearMap.idX
    {E : Type*} [Qc E] [Qh ℝ E]
    (A B : E →L[ℝ] E →L[ℝ] ℝ) {c tau : ℝ} (hc : 0 < c) (kB : 0 < tau)
    (jG : ∀ v : E, c * ‖v‖ ^ 2 ≤ A v v)
    (yJ : ‖B - A‖ ≤ (tau / (1 + tau)) * c) (v : E) :
    (1 + tau)⁻¹ * A v v ≤ B v v ∧ B v v ≤ (1 + tau) * A v v := by
  let d := tau / (1 + tau)
  have hden : 0 < 1 + tau := by linarith
  have hd : 0 ≤ d := (div_pos kB hden).le
  have bOo : d ≤ tau := (div_le_iff₀ hden).mpr (by nlinarith)
  have aro : (1 + tau)⁻¹ = 1 - d := by
    dsimp only [d]
    field_simp
    ring
  have hnonneg : 0 ≤ A v v :=
    (mul_nonneg hc.le (sq_nonneg ‖v‖)).trans (jG v)
  have heval : |B v v - A v v| ≤ d * A v v := by
    calc
      |B v v - A v v| = ‖(B - A) v v‖ := by simp only [sub_apply, Real.norm_eq_abs]
      _ ≤ ‖B - A‖ * ‖v‖ * ‖v‖ := (B - A).le_opNorm₂ v v
      _ ≤ (d * c) * ‖v‖ ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right yJ (sq_nonneg ‖v‖)]
      _ = d * (c * ‖v‖ ^ 2) := by ring
      _ ≤ d * A v v := mul_le_mul_of_nonneg_left (jG v) hd
  have hb := abs_le.mp heval
  constructor
  · rw [aro]
    nlinarith only [hb.1]
  · nlinarith only [hb.2, mul_le_mul_of_nonneg_right bOo hnonneg]
end
section
open Set Filter
open scoped ContDiff Topology Pointwise
variable {𝕜 T E F : Type*} [Qq 𝕜]
  [Qc T] [Qh 𝕜 T]
  [Qc E] [Qh 𝕜 E]
  [Qc F] [Qh 𝕜 F]
theorem idQ
    {J : Set T} {U : Set E} {f : T × E → F} {n : ℕ∞ω}
    (hJ : Qv 𝕜 J) (hU : IsOpen U)
    (hf : Qk 𝕜 n f (J ×ˢ U))
    {t : T} (ht : t ∈ J) {x : E} (hx : x ∈ U)
    {r : ℕ} (hr : r ≤ n) :
    iteratedFDeriv 𝕜 r (fun y => f (t, y)) x =
      (iteratedFDerivWithin 𝕜 r f (J ×ˢ U) (t, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr 𝕜 T E) := by
  let a : T × E := (t, 0)
  let ι : E →L[𝕜] T × E := ContinuousLinearMap.inr 𝕜 T E
  let S : Set (T × E) := (fun z => a + z) ⁻¹' (J ×ˢ U)
  have dbh : S = (fun z => -a + z) '' (J ×ˢ U) := by
    ext z
    constructor
    · intro hz
      exact ⟨a + z, hz, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [S] using hy
  have hS : Qv 𝕜 S := by
    rw [dbh]
    exact (hJ.prod hU.uniqueDiffOn).image
      (fun z _ => ((hasFDerivAt_id (𝕜 := 𝕜) z).const_add (-a)).hasFDerivWithinAt)
      (fun _ _ => Function.surjective_id.denseRange)
  have hshift : Qk 𝕜 n (fun z : T × E => f (a + z)) S :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  have hpre : ι ⁻¹' S = U := by
    ext y
    simp [S, a, ι, ht]
  have hmem : ι x ∈ S := by
    simpa [S, a, ι, ht] using hx
  have aXZ : a +ᵥ S = J ×ˢ U := by
    ext y
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp [S]
  have hcomp := ι.iteratedFDerivWithin_comp_right hshift hS
    (hpre.symm ▸ hU.uniqueDiffOn) hmem hr
  rw [hpre, iteratedFDerivWithin_of_isOpen _ hU hx,
    iteratedFDerivWithin_comp_add_left, aXZ] at hcomp
  simpa [a, ι, Function.comp_def] using hcomp
theorem TendstoUniformlyOn.bPq
    {α : Type*} {l : Filter α} {J : Set T} {U : Set E} {K : Set (T × E)}
    {f : α → T × E → F} {g : T × E → F} {n : ℕ∞ω} {r : ℕ}
    (nQ : Jb
      (fun k => iteratedFDerivWithin 𝕜 r (f k) (J ×ˢ U))
      (iteratedFDerivWithin 𝕜 r g (J ×ˢ U)) l K)
    (hJ : Qv 𝕜 J) (hU : IsOpen U) (hK : K ⊆ J ×ˢ U)
    (hf : ∀ᶠ k in l, Qk 𝕜 n (f k) (J ×ˢ U))
    (hg : Qk 𝕜 n g (J ×ˢ U)) (hr : r ≤ n) :
    Jb
      (fun k p => iteratedFDeriv 𝕜 r (fun y => f k (p.1, y)) p.2)
      (fun p => iteratedFDeriv 𝕜 r (fun y => g (p.1, y)) p.2) l K := by
  let R := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := F) (fun _ : Fin r => ContinuousLinearMap.inr 𝕜 T E)
  have h := R.uniformContinuous.comp_tendstoUniformlyOn nQ
  apply (h.congr ?_).congr_right ?_
  · filter_upwards [hf] with k hk p hp
    exact (idQ hJ hU hk
      (hK hp).1 (hK hp).2 hr).symm
  · intro p hp
    exact (idQ hJ hU hg
      (hK hp).1 (hK hp).2 hr).symm
end
section
open Set Filter Metric
open scoped Topology
theorem vdq
    {ι E F : Type*} [Qc E] [Qh ℝ E]
    [Qc F] [Qh ℝ F]
    {l : Filter ι} [NeBot l] {S : Set E} (hS : Convex ℝ S)
    {f : ι → E → F} {f' : ι → E → E →L[ℝ] F}
    {g : E → F} {g' : E → E →L[ℝ] F}
    (hf : ∀ i x, x ∈ S → HasFDerivWithinAt (f i) (f' i x) S x)
    (hfg : ∀ x ∈ S, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hf' : TendstoLocallyUniformlyOn f' g' l S)
    {x : E} (hx : x ∈ S) (hg' : ContinuousWithinAt g' S x) :
    HasFDerivWithinAt g (g' x) S x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨T, hT, huniform⟩ :=
    Metric.tendstoLocallyUniformlyOn_iff.mp hf' (ε / 2) (half_pos hε) x hx
  have hcont : {y | dist (g' y) (g' x) < ε / 2} ∈ 𝓝[S] x :=
    hg'.eventually (ball_mem_nhds _ (half_pos hε))
  obtain ⟨δ, hδ, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hT hcont)
  apply Metric.mem_nhdsWithin_iff.mpr
  refine ⟨δ, hδ, fun y hy => ?_⟩
  apply le_of_tendsto (((hfg y hy.2).sub (hfg x hx)).sub_const (g' x (y - x))).norm
  filter_upwards [huniform] with i hi
  have hbound : ∀ z ∈ ball x δ ∩ S, ‖f' i z - g' x‖ ≤ ε := by
    intro z hz
    have iJ : dist (g' z) (g' x) < ε / 2 := (hlocal hz).2
    have akM := hi z (hlocal hz).1
    have adp := dist_triangle (f' i z) (g' z) (g' x)
    simp only [dist_eq_norm] at adp
    rw [dist_eq_norm] at iJ
    rw [dist_eq_norm, norm_sub_rev] at akM
    linarith
  have aJx := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => ((hf i z hz.2).mono inter_subset_right).sub
      (g' x).hasFDerivAt.hasFDerivWithinAt)
    hbound ((convex_ball x δ).inter hS) ⟨mem_ball_self hδ, hx⟩ hy
  simpa only [Pi.sub_apply, map_sub, sub_sub_sub_comm] using aJx
end
section
noncomputable section
open Set
open scoped ContDiff
namespace Poincare
def cAL (a s : ℝ) : ℝ :=
  a * s / ((1 - a) * (1 - s) + a * s)
private theorem fg6 {a s : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < (1 - a) * (1 - s) + a * s :=
  add_pos (mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hs.2)) (mul_pos ha.1 hs.1)
private theorem oRC {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    MapsTo (cAL a) (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) := by
  intro s hs
  refine ⟨div_pos (mul_pos ha.1 hs.1) (fg6 ha hs), ?_⟩
  apply (div_lt_one (fg6 ha hs)).mpr
  linarith [mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hs.2)]
theorem lnN {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    Qk ℝ ∞ (cAL a) (Ioo (0 : ℝ) 1) ∧
      MapsTo (cAL a) (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) ∧
      LeftInvOn (cAL (1 - a)) (cAL a)
        (Ioo (0 : ℝ) 1) ∧
      cAL a (1 / 2) = a ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, (1 / 2 : ℝ) < cAL (1 - a) s ↔ a < s := by
  have hb : 1 - a ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ha.2, by linarith [ha.1]⟩
  refine ⟨?_, oRC ha, ?_, ?_, ?_⟩
  · exact (contDiffOn_const.mul contDiffOn_id).div
      ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).add
        (contDiffOn_const.mul contDiffOn_id)) (fun s hs => (fg6 ha hs).ne')
  · intro s hs
    have hd := (fg6 ha hs).ne'
    have hd' := (fg6 hb (oRC ha hs)).ne'
    dsimp only [cAL] at hd' ⊢
    apply (div_eq_iff hd').mpr
    field_simp [hd]
    ring
  · unfold cAL
    have hd : (1 - a) * (1 - 1 / 2) + a * (1 / 2) = (1 / 2 : ℝ) := by ring
    rw [hd]
    ring
  · intro s hs
    unfold cAL
    rw [lt_div_iff₀ (fg6 hb hs)]
    constructor <;> intro h <;> nlinarith
theorem vdg {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (cAL a) (Ioo (0 : ℝ) 1) := by
  intro s hs t ht hst
  unfold cAL
  rw [div_lt_div_iff₀ (fg6 ha hs) (fg6 ha ht)]
  have hp := mul_pos (mul_pos ha.1 (sub_pos.mpr ha.2)) (sub_pos.mpr hst)
  nlinarith
end Poincare
end
end
section
open Set Filter
open scoped Topology
universe u v
namespace UniformSpace.Completion
variable {X : Type u} [Jd X]
theorem vdd
    {h : X → ℝ} {E : Completion X}
    (htail : ∀ eta : ℝ, 0 < eta → ∃ a : ℝ, a < 1 ∧
      ∀ x : X, a < h x → dist (x : Completion X) E < eta)
    {ι : Type v} {l : Filter ι} {q : ι → X}
    (hq : Tendsto (fun i => h (q i)) l (𝓝 1)) :
    Tendsto (fun i => (q i : Completion X)) l (𝓝 E) := by
  apply Metric.tendsto_nhds.mpr
  intro eta jh
  obtain ⟨a, ha, lZ⟩ := htail eta jh
  exact (hq.eventually (lt_mem_nhds ha)).mono fun i hi => lZ (q i) hi
theorem vde
    (h : X → ℝ) (afe : Qw h)
    (hbelow : ∀ x : X, h x < 1)
    (aV7 : ∀ a : ℝ, a < 1 → ∃ x : X, a < h x)
    (cri : ∀ eta : ℝ, 0 < eta → ∃ a : ℝ, a < 1 ∧
      ∀ x y : X, a < h x → a < h y → dist x y < eta) :
    ∃! E : Completion X,
      E ∉ Set.range ((↑) : X → Completion X) ∧
      (∀ eta : ℝ, 0 < eta → ∃ a : ℝ, a < 1 ∧
        ∀ x : X, a < h x → dist (x : Completion X) E < eta) ∧
      (∀ q : ℕ → X, Tendsto (fun n => h (q n)) atTop (𝓝 1) →
        Tendsto (fun n => (q n : Completion X)) atTop (𝓝 E)) ∧
      Qw (fun x : X => dist (x : Completion X) E) ∧
      (∀ x : X, 0 < dist (x : Completion X) E) ∧
      ∀ x y : X,
        |dist (x : Completion X) E - dist (y : Completion X) E| ≤ dist x y ∧
        dist x y ≤ dist (x : Completion X) E + dist (y : Completion X) E := by
  classical
  have oW (n : ℕ) : 1 - 1 / ((n : ℝ) + 1) < 1 := by
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose q hq using fun n : ℕ =>
    aV7 (1 - 1 / ((n : ℝ) + 1)) (oW n)
  have ao2 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ju : Tendsto (fun n => h (q n)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ao2 tendsto_const_nhds
      (fun n => (hq n).le) (fun n => (hbelow (q n)).le)
  have dM2 : CauchySeq (fun n => (q n : Completion X)) := by
    apply Metric.cauchySeq_iff.mpr
    intro eta jh
    obtain ⟨a, ha, hpair⟩ := cri eta jh
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ju.eventually (lt_mem_nhds ha))
    refine ⟨N, fun m hm n hn => ?_⟩
    simpa only [Completion.dist_eq] using hpair (q m) (q n) (hN m hm) (hN n hn)
  obtain ⟨E, hE⟩ := cauchySeq_tendsto_of_complete dM2
  have htail : ∀ eta : ℝ, 0 < eta → ∃ a : ℝ, a < 1 ∧
      ∀ x : X, a < h x → dist (x : Completion X) E < eta := by
    intro eta jh
    obtain ⟨a, ha, hpair⟩ := cri (eta / 2) (half_pos jh)
    obtain ⟨n, hn⟩ := ((ju.eventually (lt_mem_nhds ha)).and
      (Metric.tendsto_nhds.mp hE (eta / 2) (half_pos jh))).exists
    refine ⟨a, ha, fun x hx => ?_⟩
    have hxn : dist (x : Completion X) (q n : Completion X) < eta / 2 := by
      simpa only [Completion.dist_eq] using hpair x (q n) hx hn.1
    have adp := dist_triangle (x : Completion X) (q n : Completion X) E
    linarith [hn.2]
  have abY : E ∉ Set.range ((↑) : X → Completion X) := by
    rintro ⟨x, hx⟩
    have hqx : Tendsto q atTop (𝓝 x) := by
      apply ((Completion.isUniformEmbedding_coe X).isEmbedding.tendsto_nhds_iff).mpr
      change Tendsto (fun n => (q n : Completion X)) atTop (𝓝 (x : Completion X))
      rw [hx]
      exact hE
    have vdf := afe.continuousAt.tendsto.comp hqx
    exact (hbelow x).ne (tendsto_nhds_unique vdf ju)
  have gye : ∀ s : ℕ → X,
      Tendsto (fun n => h (s n)) atTop (𝓝 1) →
      Tendsto (fun n => (s n : Completion X)) atTop (𝓝 E) := by
    intro s hs
    exact vdd htail hs
  refine ⟨E, ⟨abY, htail, gye, ?_, ?_, ?_⟩, ?_⟩
  · exact (Completion.continuous_coe X).dist continuous_const
  · intro x
    exact dist_pos.mpr fun hx => abY ⟨x, hx⟩
  · intro x y
    constructor
    · simpa only [Completion.dist_eq] using
        abs_dist_sub_le (x : Completion X) (y : Completion X) E
    · simpa only [Completion.dist_eq] using
        dist_triangle_right (x : Completion X) (y : Completion X) E
  · intro F hF
    exact tendsto_nhds_unique (hF.2.2.1 q ju) hE
end UniformSpace.Completion
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PartialDiffeomorph
variable {𝕜 : Type*} [Qq 𝕜]
  {E : Type*} [Qc E] [Qh 𝕜 E]
  {F : Type*} [Qc F] [Qh 𝕜 F]
  {H : Type*} [Qb H]
  {H' : Type*} [Qb H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
  {M : Type u} [Qb M] [Qd H M]
  {N : Type v} [Qb N] [Qd H' N]
def oRT
    (e : Qz I J M N ∞)
    (V : TopologicalSpace.Opens M) (W : TopologicalSpace.Opens N)
    (hV : (V : Set M) ⊆ e.source)
    (hW : e '' (V : Set M) = (W : Set N)) :
    V ≃ₘ⟮I, J⟯ W := by
  let L : V ≃ₜ W := e.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource hV hW
  have htarget : (W : Set N) ⊆ e.target := by
    intro y hy
    rw [← hW] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact e.toPartialEquiv.map_source (hV hx)
  refine {
    toEquiv := L.toEquiv
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff W (L : V → W)).mp
    intro x
    change ContMDiffAt I J ∞ (e ∘ (Subtype.val : V → M)) x
    exact ((e.contMDiffOn (x : M) (hV x.property)).contMDiffAt
      (e.open_source.mem_nhds (hV x.property))).comp x
        (contMDiff_subtype_val (I := I) (U := V) (n := ∞)).contMDiffAt
  · apply (ContMDiff.subtypeVal_comp_iff V (L.symm : W → V)).mp
    intro y
    change ContMDiffAt J I ∞ (e.symm ∘ (Subtype.val : W → N)) y
    exact ((e.symm.contMDiffOn (y : N) (htarget y.property)).contMDiffAt
      (e.open_target.mem_nhds (htarget y.property))).comp y
        (contMDiff_subtype_val (I := J) (U := W) (n := ∞)).contMDiffAt
@[simp] theorem ae2s
    (e : Qz I J M N ∞)
    (V : TopologicalSpace.Opens M) (W : TopologicalSpace.Opens N)
    (hV : (V : Set M) ⊆ e.source)
    (hW : e '' (V : Set M) = (W : Set N)) (x : V) :
    ((oRT e V W hV hW x : W) : N) = e (x : M) := rfl
@[simp] theorem ae2t
    (e : Qz I J M N ∞)
    (V : TopologicalSpace.Opens M) (W : TopologicalSpace.Opens N)
    (hV : (V : Set M) ⊆ e.source)
    (hW : e '' (V : Set M) = (W : Set N)) (y : W) :
    (((oRT e V W hV hW).symm y : V) : M) =
      e.symm (y : N) := rfl
def llq
    (e : PartialDiffeomorph I J H N ∞)
    (V : TopologicalSpace.Opens H) [Nonempty V]
    (W : TopologicalSpace.Opens N)
    (hV : (V : Set H) ⊆ e.source)
    (hW : e '' (V : Set H) = (W : Set N)) :
    letI := V.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    V ≃ₘ⟮I, J⟯ W := by
  letI := V.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let L : V ≃ₜ W := e.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource hV hW
  have htarget : (W : Set N) ⊆ e.target := by
    intro y hy
    rw [← hW] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact e.toPartialEquiv.map_source (hV hx)
  have hsource : ContMDiff I I ∞ (Subtype.val : V → H) :=
    contMDiff_isOpenEmbedding (I := I) (n := ∞)
      V.isOpen.isOpenEmbedding_subtypeVal
  refine {
    toEquiv := L.toEquiv
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff W (L : V → W)).mp
    intro x
    change ContMDiffAt I J ∞ (e ∘ (Subtype.val : V → H)) x
    exact ((e.contMDiffOn (x : H) (hV x.property)).contMDiffAt
      (e.open_source.mem_nhds (hV x.property))).comp x hsource.contMDiffAt
  · have z8 : ContMDiff J I ∞
        ((Subtype.val : V → H) ∘ (L.symm : W → V)) := by
      intro y
      change ContMDiffAt J I ∞ (e.symm ∘ (Subtype.val : W → N)) y
      exact ((e.symm.contMDiffOn (y : N) (htarget y.property)).contMDiffAt
        (e.open_target.mem_nhds (htarget y.property))).comp y
          (contMDiff_subtype_val (I := J) (U := W) (n := ∞)).contMDiffAt
    exact ContMDiff.of_comp_isOpenEmbedding
      V.isOpen.isOpenEmbedding_subtypeVal z8
@[simp] theorem ae2u
    (e : Qz I J H N ∞)
    (V : TopologicalSpace.Opens H) [Nonempty V]
    (W : TopologicalSpace.Opens N)
    (hV : (V : Set H) ⊆ e.source)
    (hW : e '' (V : Set H) = (W : Set N)) (x : V) :
    ((llq e V W hV hW x : W) : N) =
      e (x : H) := rfl
end PartialDiffeomorph
end
end
section
open Set
open scoped ENNReal
universe u v
namespace MeasureTheory.Measure
theorem vdu
    {X : Type u} {Y : Type v} [EMetricSpace X] [EMetricSpace Y]
    [Qm X] [Qu X] [Qm Y] [Qu Y]
    [SecondCountableTopology X] {f : X → Y} (hf : MeasurableEmbedding f)
    {d : ℝ} (hd : 0 ≤ d)
    (hlocal : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W, ∀ z ∈ W, edist (f y) (f z) = edist y z) :
    (hausdorffMeasure d : Measure Y).comap f =
      (hausdorffMeasure d : Measure X) := by
  classical
  choose W amu hxW hdist using hlocal
  obtain ⟨s, hs, hcover⟩ := isLindelof_univ.elim_countable_subcover W amu
    (fun x _ => mem_iUnion.mpr ⟨x, hxW x⟩)
  apply ext_of_biUnion_eq_univ hs (univ_subset_iff.mp hcover)
  intro x _
  ext A hA
  rw [restrict_apply hA, restrict_apply hA,
    comap_apply f hf.injective (fun S hS => hf.measurableSet_image.mpr hS)
      _ (hA.inter (amu x).measurableSet)]
  have hi : Isometry (fun y : W x => f y) := fun y z =>
    hdist x y y.property z z.property
  let B : Set (W x) := (Subtype.val : W x → X) ⁻¹' A
  have himage : (Subtype.val : W x → X) '' B = A ∩ W x := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, z.property⟩
    · intro hy
      exact ⟨⟨y, hy.2⟩, hy.1, rfl⟩
  have vdv : (fun y : W x => f y) '' B = f '' (A ∩ W x) := by
    rw [← himage, image_image]
  rw [← vdv, hi.hausdorffMeasure_image (Or.inl hd), ← himage,
    isometry_subtype_coe.hausdorffMeasure_image (Or.inl hd)]
end MeasureTheory.Measure
end
section
open Set MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace PoincareMT.aRH
theorem vdw
    {F : ℝ → ℝ → ℝ} {I : Set ℝ} {a b : ℝ}
    (hI : IsOpen I) (hab : a ≤ b)
    (hF : Qj (Function.uncurry F) (I ×ˢ Icc a b)) :
    Qj (fun s => ∫ t in a..b, F s t) I := by
  let : Je I := hI.locallyCompactSpace
  let f : I → ℝ → ℝ := fun s t => F s (projIcc a b hab t)
  have hf : Qw (Function.uncurry f) := by
    apply hF.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp ((continuous_projIcc (h := hab)).comp continuous_snd)))
    intro p
    exact ⟨p.1.property, (projIcc a b hab p.2).property⟩
  have hc : Qw (fun s : I => ∫ t in Icc a b, f s t) :=
    continuous_parametric_integral_of_continuous hf isCompact_Icc
  apply continuousOn_iff_continuous_domRestrict.mpr
  have heq : (fun s : I => ∫ t in a..b, F s t) =
      (fun s : I => ∫ t in Icc a b, f s t) := by
    funext s
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp [f, projIcc_of_mem hab ht]
  change Continuous (fun s : I => ∫ t in a..b, F s t)
  rw [heq]
  exact hc
theorem vdx
    {F : ℝ → ℝ → ℝ} {a b s₀ r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    (hF : Qk ℝ 2 (Function.uncurry F)
      (Ioo (s₀ - r) (s₀ + r) ×ˢ Ioo (a - r) (b + r))) :
    Qk ℝ 2 (fun s => ∫ t in a..b, F s t) (Ioo (s₀ - r) (s₀ + r)) := by
  let I := Ioo (s₀ - r) (s₀ + r)
  let J := Ioo (a - r) (b + r)
  have hU : IsOpen (I ×ˢ J) := isOpen_Ioo.prod isOpen_Ioo
  have fHa : Icc a b ⊆ J := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let G : ℝ → ℝ → ℝ := fun s t => deriv (fun σ => F σ t) s
  let K : ℝ → ℝ → ℝ := fun s t => deriv (fun σ => G σ t) s
  have hF1 : Qk ℝ 1 (Function.uncurry F) (I ×ˢ J) :=
    hF.of_le (by norm_num)
  have hG1 : Qk ℝ 1 (Function.uncurry G) (I ×ˢ J) := by
    have hfd : Qk ℝ 1 (fun p => fderiv ℝ (Function.uncurry F) p)
        (I ×ˢ J) := hF.fderiv_of_isOpen hU (by norm_num)
    refine (hfd.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    exact (hMo hF1 hs ht).deriv
  have hK : Qj (Function.uncurry K) (I ×ˢ J) := by
    have hfd := hG1.continuousOn_fderiv_of_isOpen hU le_rfl
    refine (hfd.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    exact (hMo hG1 hs ht).deriv
  have hcK : Qj (fun s => ∫ t in a..b, K s t) I :=
    vdw isOpen_Ioo hab
      (hK.mono (prod_mono subset_rfl fHa))
  have hDF (s : ℝ) (hs : s ∈ I) :
      Qr (fun σ => ∫ t in a..b, F σ t) (∫ t in a..b, G s t) s :=
    fG9 hab hr hF1 hs
  have hDG (s : ℝ) (hs : s ∈ I) :
      Qr (fun σ => ∫ t in a..b, G σ t) (∫ t in a..b, K s t) s :=
    fG9 hab hr hG1 hs
  have hEG : Qk ℝ 1 (fun s => ∫ t in a..b, G s t) I := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun s hs => (hDG s hs).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hcK.congr fun s hs => (hDG s hs).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun s hs => (hDF s hs).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  exact hEG.congr fun s hs => (hDF s hs).deriv
end PoincareMT.aRH
end
end
section
open Set
open scoped Topology
namespace Poincare
theorem vdH
    {X : Type*} [Qb X] {C : Set X} (hC : IsOpen C)
    (hne : C.Nonempty) {f : X → ℝ} (hf : Qj f (closure C))
    (himage : IsOpen (f '' C)) {c : ℝ}
    (cW : ∀ x ∈ frontier C, f x = c) : ¬ Ql (closure C) := by
  intro hcompact
  have oRN (z : X) (hz : IsMaxOn f (closure C) z) : z ∉ C := by
    intro hzC
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (himage.mem_nhds (mem_image_of_mem f hzC))
    have hv : (f z + b) / 2 ∈ Ioo a b :=
      ⟨by linarith [hab.1, hab.2], by linarith [hab.2]⟩
    obtain ⟨y, hy, heq⟩ := hsub hv
    have hle := hz (subset_closure hy)
    change f y ≤ f z at hle
    rw [heq] at hle
    linarith [hab.2]
  have vdI (z : X) (hz : IsMinOn f (closure C) z) : z ∉ C := by
    intro hzC
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (himage.mem_nhds (mem_image_of_mem f hzC))
    have hv : (a + f z) / 2 ∈ Ioo a b :=
      ⟨by linarith [hab.1], by linarith [hab.1, hab.2]⟩
    obtain ⟨y, hy, heq⟩ := hsub hv
    have hle := hz (subset_closure hy)
    change f z ≤ f y at hle
    rw [heq] at hle
    linarith [hab.1]
  obtain ⟨z, hz, dkw⟩ := hcompact.exists_isMaxOn (hne.mono subset_closure) hf
  obtain ⟨w, hw, dRv⟩ := hcompact.exists_isMinOn (hne.mono subset_closure) hf
  have hzc : f z = c := cW z (hC.frontier_eq.symm ▸ ⟨hz, oRN z dkw⟩)
  have hwc : f w = c := cW w (hC.frontier_eq.symm ▸ ⟨hw, vdI w dRv⟩)
  obtain ⟨x, hx⟩ := hne
  have hxc : f x = c := le_antisymm ((dkw (subset_closure hx)).trans_eq hzc)
    (hwc.symm.trans_le (dRv (subset_closure hx)))
  apply oRN x _ hx
  intro y hy
  exact (dkw hy).trans_eq (hzc.trans hxc.symm)
end Poincare
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem jCr (g : RiemannianMetric n M)
    {γ : ℝ → M} {a b c d : ℝ}
    (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b))
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    g.pathELength γ c d =
      ENNReal.ofReal (∫ t in c..d, M04.dQT g γ a b t) := by
  rcases hcd.eq_or_lt with rfl | hcd
  · simp [RiemannianMetric.pathELength]
  rw [M04.ljd g
    (hγ.mono (Icc_subset_Icc hac hdb)) hcd]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hcd.le
  intro t ht
  simp only [M04.dQT,
    mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
    mfderivWithin_of_mem_nhds (Icc_mem_nhds (hac.trans_lt ht.1) (ht.2.trans_le hdb))]
theorem vdX (g : RiemannianMetric n M)
    {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b)) :
    Qj (fun t => g.pathELength γ t b) (Icc a b) := by
  have hint : IntegrableOn (M04.dQT g γ a b) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact (M04.ib6 g hγ hab).integrableOn_Icc
  have hcont := ENNReal.continuous_ofReal.comp_continuousOn
    (intervalIntegral.continuousOn_primitive_interval_left hint)
  rw [uIcc_of_le hab.le] at hcont
  apply hcont.congr
  intro t ht
  exact jCr g hγ ht.1 ht.2 le_rfl
theorem vdY (g : RiemannianMetric n M)
    {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b)) :
    Qj (fun t => g.pathELength γ a t) (Icc a b) := by
  have hint : IntegrableOn (M04.dQT g γ a b) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact (M04.ib6 g hγ hab).integrableOn_Icc
  have hcont := ENNReal.continuous_ofReal.comp_continuousOn
    (intervalIntegral.continuousOn_primitive_interval hint)
  rw [uIcc_of_le hab.le] at hcont
  apply hcont.congr
  intro t ht
  exact jCr g hγ le_rfl ht.1 ht.2
theorem oRU (g : RiemannianMetric n M)
    {γ : ℝ → M} {a b L : ℝ} (hab : a < b)
    (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b))
    (hL : 0 < L) (aMU : ENNReal.ofReal L < g.pathELength γ a b) :
    ∃ t ∈ Ioo a b, g.pathELength γ t b = ENNReal.ofReal L := by
  have hzero : g.pathELength γ b b = 0 := by
    simp [RiemannianMetric.pathELength]
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' hab.le
    (vdX g hab hγ)
    (show ENNReal.ofReal L ∈ Icc (g.pathELength γ b b) (g.pathELength γ a b) by
      rw [hzero]
      exact ⟨bot_le, aMU.le⟩)
  change g.pathELength γ t b = ENNReal.ofReal L at heq
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, heq⟩
  · intro h
    subst t
    exact (ne_of_lt aMU) heq.symm
  · intro h
    subst t
    rw [hzero] at heq
    exact (ENNReal.ofReal_pos.mpr hL).ne' heq.symm
theorem oRV (g : RiemannianMetric n M)
    {γ : ℝ → M} {a b L : ℝ} (hab : a < b)
    (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b))
    (hL : 0 < L) (aMU : ENNReal.ofReal L < g.pathELength γ a b) :
    ∃ t ∈ Ioo a b, g.pathELength γ a t = ENNReal.ofReal L := by
  have hzero : g.pathELength γ a a = 0 := by
    simp [RiemannianMetric.pathELength]
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hab.le
    (vdY g hab hγ)
    (show ENNReal.ofReal L ∈ Icc (g.pathELength γ a a) (g.pathELength γ a b) by
      rw [hzero]
      exact ⟨bot_le, aMU.le⟩)
  change g.pathELength γ a t = ENNReal.ofReal L at heq
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, heq⟩
  · intro h
    subst t
    rw [hzero] at heq
    exact (ENNReal.ofReal_pos.mpr hL).ne' heq.symm
  · intro h
    subst t
    exact (ne_of_lt aMU) heq.symm
end PoincareMT.nF
end
section
open Filter
theorem Filter.vd1
    {Z : ℕ → Type*} (P label : ∀ k, Z k → Prop)
    (h : ∀ᶠ k in atTop, ∃ z, P k z) :
    ∃ sigma : ℕ → ℕ, Jf sigma ∧ ∃ z : ∀ k, Z (sigma k),
      (∀ k, P (sigma k) (z k)) ∧
      ((∀ k, label (sigma k) (z k)) ∨ (∀ k, ¬ label (sigma k) (z k))) := by
  classical
  have hsplit : ∀ᶠ k in atTop,
      (∃ z, P k z ∧ label k z) ∨ (∃ z, P k z ∧ ¬ label k z) := by
    filter_upwards [h] with k hk
    obtain ⟨z, hz⟩ := hk
    by_cases hl : label k z
    · exact Or.inl ⟨z, hz, hl⟩
    · exact Or.inr ⟨z, hz, hl⟩
  rcases frequently_or_distrib.mp hsplit.frequently with hpos | hneg
  · obtain ⟨sigma, hmono, adX⟩ := extraction_of_frequently_atTop hpos
    choose z hP agN using adX
    exact ⟨sigma, hmono, z, hP, Or.inl agN⟩
  · obtain ⟨sigma, hmono, adX⟩ := extraction_of_frequently_atTop hneg
    choose z hP agN using adX
    exact ⟨sigma, hmono, z, hP, Or.inr agN⟩
end
section
open Set
open scoped Topology ContDiff Manifold Bundle
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PoincareMT.nF.Comparison
open aOe ah8 cen aRH
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem vd9
    (g : RiemannianMetric n M) (D : aO g)
    {γ : ℝ → M} {I : Set ℝ} {e : ℝ} (he : 0 < e) (hI : IsOpen I)
    (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    (hsub : Icc (-e) (1 + e) ⊆ I)
    (w : Qa ℝ (Fin n))
    (hsec : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v z : Qe (𝓡 n) (γ t),
      0 ≤ D.jW (γ t) v z v z) :
    ∃ V : ℝ → Qa ℝ (Fin n),
      (∀ t ∈ Ioo (-e) (1 + e), Qo ℝ ∞ (af5 γ (γ t) V) t) ∧
      V 0 = 0 ∧ V 1 = w ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        a7s g D γ V t ≤ g.inner (γ 1) w w := by
  obtain ⟨P, hi, hP, hp⟩ := d2Y g
    (show -e < 1 + e by linarith) hI hγ hsub
  let v := (P 1).inverse w
  let V : ℝ → Qa ℝ (Fin n) := fun t => P t (t • v)
  have h1 : (1 : ℝ) ∈ Icc (-e) (1 + e) := ⟨by linarith, by linarith⟩
  have hv : P 1 v = w := (hi 1 h1).self_apply_inverse w
  have hpair : inner ℝ v v = g.inner (γ 1) w w := by
    rw [← hp 1 h1 v v, hv]
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact d2Z
      (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
      (contDiffAt_id.smul contDiffAt_const)
  · simp [V]
  · simpa [V] using hv
  · intro t ht
    have ht' : t ∈ Ioo (-e) (1 + e) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htI := hsub (Ioo_subset_Icc_self ht')
    have hγt := hγ.contMDiffAt (hI.mem_nhds htI)
    have hder : deriv (fun s : ℝ => s • v) t = v := by
      simpa using ((hasDerivAt_id t).smul_const v).deriv
    have hDV : afs g γ V 1 t = P t v := by
      change afs g γ (fun s => P s (s • v)) 1 t = _
      rw [hMX (W := fun s : ℝ => s • v)
        ht' hi hγt (hP t (Ioo_subset_Icc_self ht'))
        (contDiffAt_id.smul contDiffAt_const), hder]
    have kq := hsec t ht (V t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
    unfold a7s
    rw [hDV, hp t (Ioo_subset_Icc_self ht') v v, hpair]
    exact sub_le_self _ (by simpa only [aO.jW] using kq)
end PoincareMT.nF.Comparison
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace PoincareMT.nF
def bhn (d : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  (d s t ^ 2 - (s - t) ^ 2) / (s * t)
private theorem fg8 {a : ℝ} (ha : 0 < a) :
    Ioc (0 : ℝ) a ∈ 𝓝[>] (0 : ℝ) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ha)] with s hs hsa
  exact ⟨hs, hsa⟩
theorem vem {d : ℝ → ℝ → ℝ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (jG : |s - t| ≤ d s t)
    (j4 : d s t ≤ s + t) :
    bhn d s t ∈ Icc (0 : ℝ) 4 := by
  have hd : 0 ≤ d s t := (abs_nonneg _).trans jG
  have ven : (s - t) ^ 2 ≤ d s t ^ 2 := by
    have hh := mul_le_mul jG jG (abs_nonneg _) hd
    simpa only [← pow_two, sq_abs] using hh
  have ae2x : d s t ^ 2 ≤ (s + t) ^ 2 := by
    have hh := mul_le_mul j4 j4 hd (by linarith : 0 ≤ s + t)
    simpa only [← pow_two] using hh
  refine ⟨div_nonneg (sub_nonneg.mpr ven) (mul_pos hs ht).le, ?_⟩
  change (d s t ^ 2 - (s - t) ^ 2) / (s * t) ≤ 4
  apply (div_le_iff₀ (mul_pos hs ht)).mpr
  nlinarith
theorem oR3
    {d : ℝ → ℝ → ℝ} {S T s t : ℝ}
    (hS : 0 < S) (hT : 0 < T) (hs : 0 < s) (ht : 0 < t)
    (mK : d s t ^ 2 ≥ s ^ 2 + t ^ 2 -
      2 * s * t * ((S ^ 2 + T ^ 2 - d S T ^ 2) / (2 * S * T))) :
    bhn d S T ≤ bhn d s t := by
  have aro :
      s ^ 2 + t ^ 2 - 2 * s * t *
          ((S ^ 2 + T ^ 2 - d S T ^ 2) / (2 * S * T)) =
        (s - t) ^ 2 + s * t * bhn d S T := by
    unfold bhn
    field_simp [hS.ne', hT.ne']
    ring
  rw [aro] at mK
  change bhn d S T ≤ (d s t ^ 2 - (s - t) ^ 2) / (s * t)
  apply (le_div_iff₀ (mul_pos hs ht)).mpr
  nlinarith
theorem veo
    {k : ℝ → ℝ → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hbound : ∀ s ∈ Ioc (0 : ℝ) A, ∀ t ∈ Ioc (0 : ℝ) B,
      k s t ∈ Icc (0 : ℝ) 4)
    (hmono : ∀ S ∈ Ioc (0 : ℝ) A, ∀ T ∈ Ioc (0 : ℝ) B,
      ∀ s ∈ Ioc (0 : ℝ) S, ∀ t ∈ Ioc (0 : ℝ) T, k S T ≤ k s t) :
    ∃ K : ℝ, K ∈ Icc (0 : ℝ) 4 ∧
      (∀ s ∈ Ioc (0 : ℝ) A, ∀ t ∈ Ioc (0 : ℝ) B, k s t ≤ K) ∧
      Tendsto (fun p : ℝ × ℝ => k p.1 p.2)
        ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 K) := by
  let V : Set ℝ := {z | ∃ s ∈ Ioc (0 : ℝ) A, ∃ t ∈ Ioc (0 : ℝ) B, k s t = z}
  have jCt : V.Nonempty := ⟨k A B, A, ⟨hA, le_rfl⟩, B, ⟨hB, le_rfl⟩, rfl⟩
  have emJ : BddAbove V := by
    refine ⟨4, ?_⟩
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact (hbound s hs t ht).2
  let K : ℝ := sSup V
  have j4 (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) A)
      (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) B) : k s t ≤ K :=
    le_csSup emJ ⟨s, hs, t, ht, rfl⟩
  have bKL : K ∈ Icc (0 : ℝ) 4 := by
    constructor
    · exact ((hbound A ⟨hA, le_rfl⟩ B ⟨hB, le_rfl⟩).1).trans
        (j4 A ⟨hA, le_rfl⟩ B ⟨hB, le_rfl⟩)
    · apply csSup_le jCt
      rintro z ⟨s, hs, t, ht, rfl⟩
      exact (hbound s hs t ht).2
  refine ⟨K, bKL, j4, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro l hl
    obtain ⟨z, ⟨S, hS, T, hT, rfl⟩, hz⟩ :=
      exists_lt_of_lt_csSup jCt hl
    filter_upwards [prod_mem_prod (fg8 hS.1)
      (fg8 hT.1)] with p hp
    exact hz.trans_le (hmono S hS T hT p.1 hp.1 p.2 hp.2)
  · intro u hu
    filter_upwards [prod_mem_prod (fg8 hA)
      (fg8 hB)] with p hp
    exact (j4 p.1 hp.1 p.2 hp.2).trans_lt hu
theorem vep
    {d : ℝ → ℝ → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (adp : ∀ s ∈ Ioc (0 : ℝ) A, ∀ t ∈ Ioc (0 : ℝ) B,
      |s - t| ≤ d s t ∧ d s t ≤ s + t)
    (mK : ∀ S ∈ Ioc (0 : ℝ) A, ∀ T ∈ Ioc (0 : ℝ) B,
      ∀ s ∈ Ioc (0 : ℝ) S, ∀ t ∈ Ioc (0 : ℝ) T,
        d s t ^ 2 ≥ s ^ 2 + t ^ 2 -
          2 * s * t * ((S ^ 2 + T ^ 2 - d S T ^ 2) / (2 * S * T))) :
    ∃ K : ℝ, K ∈ Icc (0 : ℝ) 4 ∧
      (∀ s ∈ Ioc (0 : ℝ) A, ∀ t ∈ Ioc (0 : ℝ) B, bhn d s t ≤ K) ∧
      Tendsto (fun p : ℝ × ℝ => bhn d p.1 p.2)
        ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 K) := by
  apply veo hA hB
  · intro s hs t ht
    exact vem hs.1 ht.1 (adp s hs t ht).1 (adp s hs t ht).2
  · intro S hS T hT s hs t ht
    exact oR3 hS.1 hT.1 hs.1 ht.1
      (mK S hS T hT s hs t ht)
theorem ves
    {d : ℝ → ℝ → ℝ} {K S T : ℝ} (hS : 0 < S) (hT : 0 < T)
    (abE : Tendsto (fun p : ℝ × ℝ => bhn d p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 K))
    (mK : ∀ s ∈ Ioc (0 : ℝ) S, ∀ t ∈ Ioc (0 : ℝ) T,
      d s t ^ 2 ≥ s ^ 2 + t ^ 2 -
        2 * s * t * ((S ^ 2 + T ^ 2 - d S T ^ 2) / (2 * S * T))) :
    bhn d S T ≤ K := by
  apply ge_of_tendsto abE
  filter_upwards [prod_mem_prod (fg8 hS)
    (fg8 hT)] with p hp
  exact oR3 hS hT hp.1.1 hp.2.1
    (mK p.1 hp.1 p.2 hp.2)
theorem oRJ {K : ℝ} (hK : K ∈ Icc (0 : ℝ) 4) :
    Real.sqrt K ∈ Icc (0 : ℝ) 2 ∧ (Real.sqrt K) ^ 2 = K := by
  have hnonneg := Real.sqrt_nonneg K
  have aek := Real.sq_sqrt hK.1
  exact ⟨⟨hnonneg, by nlinarith [hK.2]⟩, aek⟩
private theorem oR4 {r : ℝ} (hr : 0 < r) :
    Tendsto (fun h : ℝ => h * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhds_of_tendsto_nhdsWithin tendsto_id
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa only [zero_mul] using hid.mul_const r
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_pos hh hr
private theorem vet (d : ℝ → ℝ → ℝ)
    {h r s : ℝ} (hh : h ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    (d (h * r) (h * s) / h) ^ 2 =
      (r - s) ^ 2 + r * s * bhn d (h * r) (h * s) := by
  unfold bhn
  field_simp [hh, hr, hs]
  ring
private theorem veu (d : ℝ → ℝ → ℝ)
    {h r s : ℝ} (hh : 0 < h) (hr : 0 < r) (hs : 0 < s)
    (hd : 0 ≤ d (h * r) (h * s)) :
    Real.sqrt ((r - s) ^ 2 + r * s * bhn d (h * r) (h * s)) =
      d (h * r) (h * s) / h := by
  rw [← vet d hh.ne' hr.ne' hs.ne']
  exact Real.sqrt_sq (div_nonneg hd hh.le)
theorem oRK
    {d : ℝ → ℝ → ℝ} {A B K r s : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hr : 0 < r) (hs : 0 < s)
    (hnonneg : ∀ x ∈ Ioc (0 : ℝ) A, ∀ y ∈ Ioc (0 : ℝ) B, 0 ≤ d x y)
    (abE : Tendsto (fun p : ℝ × ℝ => bhn d p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 K)) :
    Tendsto (fun h : ℝ => d (h * r) (h * s) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt ((r - s) ^ 2 + r * s * K))) := by
  have aLk := oR4 hr
  have c02 := oR4 hs
  have hpair : Tendsto (fun h : ℝ => (h * r, h * s))
      (𝓝[>] (0 : ℝ)) ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) :=
    aLk.prodMk c02
  have hk : Tendsto (fun h : ℝ => bhn d (h * r) (h * s))
      (𝓝[>] (0 : ℝ)) (𝓝 K) := by
    simpa only [Function.comp_def] using abE.comp hpair
  have baf :
      Tendsto (fun h : ℝ => (r - s) ^ 2 + r * s * bhn d (h * r) (h * s))
        (𝓝[>] (0 : ℝ)) (𝓝 ((r - s) ^ 2 + r * s * K)) :=
    (tendsto_const_nhds (x := (r - s) ^ 2)).add
      ((tendsto_const_nhds (x := r * s)).mul hk)
  have hroot :
      Tendsto (fun h : ℝ => Real.sqrt ((r - s) ^ 2 +
        r * s * bhn d (h * r) (h * s)))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt ((r - s) ^ 2 + r * s * K))) :=
    baf.sqrt
  have heq :
      (fun h : ℝ => Real.sqrt ((r - s) ^ 2 +
        r * s * bhn d (h * r) (h * s))) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun h : ℝ => d (h * r) (h * s) / h) := by
    filter_upwards [self_mem_nhdsWithin,
      aLk.eventually (fg8 hA),
      c02.eventually (fg8 hB)] with h hh hhr hhs
    exact veu d hh hr hs (hnonneg _ hhr _ hhs)
  exact Filter.Tendsto.congr' heq hroot
theorem vdB
    {d : ℝ → ℝ → ℝ} {A B K : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hnonneg : ∀ x ∈ Ioc (0 : ℝ) A, ∀ y ∈ Ioc (0 : ℝ) B, 0 ≤ d x y)
    (abE : Tendsto (fun p : ℝ × ℝ => bhn d p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 K)) :
    Tendsto (fun h : ℝ => d h h / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt K)) := by
  simpa only [mul_one, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    one_mul, zero_add] using
    oRK hA hB
      (r := 1) (s := 1) zero_lt_one zero_lt_one hnonneg abE
end PoincareMT.nF
end
end
section
open Set Filter
open scoped Manifold Topology ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PoincareMT.nF.Comparison
open RiemannianMetric aOe Conjugate.Realization
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
structure fOr (g : RiemannianMetric n M)
    (γ β : ℝ → M) (V : ℝ → Qa ℝ (Fin n)) (a b : ℝ) where
  N : ℕ
  τ : ℕ → ℝ
  α : ℕ → M
  u : ℕ → ℝ × ℝ → Qa ℝ (Fin n)
  ρ : ℝ
  ε : ℝ
  η : ℕ → ℝ → M
  δ : ℕ → ℝ
  N_pos : 0 < N
  b9F : 0 < ρ
  ε_pos : 0 < ε
  d4U : ε ≤ ρ
  left : τ 0 = a
  right : τ N = b
  strict : ∀ i, τ i < τ (i + 1)
  agF : ∀ i ≤ N, τ i ∈ Icc a b
  smooth : ∀ i < N, Qp ℝ 3 (u i)
  iG : ∀ i < N, ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (τ i - ρ) (τ (i + 1) + ρ),
    u i p ∈ (extChartAt (𝓡 n) (α i)).target
  base : ∀ i < N, ∀ t ∈ Icc (τ i) (τ (i + 1)),
    ∀ᶠ s in 𝓝 t, u i (0, s) = extChartAt (𝓡 n) (α i) (γ s)
  field : ∀ i < N, ∀ t ∈ Icc (τ i) (τ (i + 1)), ∀ᶠ s in 𝓝 t,
    fderiv ℝ (u i) (0, s) (1, 0) = af5 γ (α i) V s
  dlv : ∀ i < N, ∀ᶠ s in 𝓝 (0 : ℝ),
    u i (s, τ i) = extChartAt (𝓡 n) (α i) (η i s) ∧
      η i s ∈ (extChartAt (𝓡 n) (α i)).source
  dlw : ∀ i < N, ∀ᶠ s in 𝓝 (0 : ℝ),
    u i (s, τ (i + 1)) = extChartAt (𝓡 n) (α i) (η (i + 1) s) ∧
      η (i + 1) s ∈ (extChartAt (𝓡 n) (α i)).source
  δ_pos : ∀ j, 0 < δ j
  d4V : ∀ j, g.og (η j) (Ioo (-δ j) (δ j))
  kU4 : ∀ j, η j 0 = γ (τ j)
  cPC : ∀ s, η 0 s = γ a
  lnW : ∀ s, η N s = β s
  fcc : ∀ i < N, ∀ t ∈ Icc (τ i - ρ) (τ (i + 1) + ρ),
    γ t ∈ (extChartAt (𝓡 n) (α i)).source
theorem ved [T2Space M]
    (g : RiemannianMetric n M) {γ β : ℝ → M}
    {V : ℝ → Qa ℝ (Fin n)} {a b δβ : ℝ} {I : Set ℝ}
    (hab : a < b) (hI : IsOpen I) (hsub : Icc a b ⊆ I)
    (ow : g.og γ I)
    (hV : ∀ t ∈ I, Qo ℝ ∞ (af5 γ (γ t) V) t)
    (hleft : V a = 0) (hδβ : 0 < δβ)
    (hβ : g.og β (Ioo (-δβ) δβ))
    (hβ0 : β 0 = γ b)
    (hβv : Qr (fun s => extChartAt (𝓡 n) (γ b) (β s)) (V b) 0) :
    Nonempty (fOr g γ β V a b) := by
  classical
  obtain ⟨N, τ, α, r, hN, hr, hτ0, hτN, hmono, fce, cGV⟩ :=
    jnK (I := 𝓡 n) hab hI hsub
      ow.contMDiffOn.continuousOn
  choose δ₀ η₀ hδ₀ hη₀ dlu epg veR using
    (fun j : ℕ => kUL g (γ (τ j)) (V (τ j)))
  let δ : ℕ → ℝ := fun j => if j = N then δβ else δ₀ j
  let η : ℕ → ℝ → M := fun j => if j = N then β else η₀ j
  have hδ (j : ℕ) : 0 < δ j := by
    by_cases hj : j = N
    · simpa [δ, hj] using hδβ
    · simpa [δ, hj] using hδ₀ j
  have hη (j : ℕ) : g.og (η j) (Ioo (-δ j) (δ j)) := by
    by_cases hj : j = N
    · simpa [η, δ, hj] using hβ
    · simpa [η, δ, hj] using hη₀ j
  have hη0 (j : ℕ) : η j 0 = γ (τ j) := by
    by_cases hj : j = N
    · simpa [η, hj, hτN] using hβ0
    · simpa [η, hj] using dlu j
  have hηv (j : ℕ) :
      Qr (fun s => extChartAt (𝓡 n) (γ (τ j)) (η j s)) (V (τ j)) 0 := by
    by_cases hj : j = N
    · simpa [η, hj, hτN] using hβv
    · simpa [η, hj] using epg j
  have aqP : ∀ i : ℕ, ∃ (u : ℝ × ℝ → Qa ℝ (Fin n)) (ρ ε : ℝ),
      i < N → 0 < ρ ∧ ρ < r ∧ 0 < ε ∧ Qp ℝ 3 u ∧
      (∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (τ i - ρ) (τ (i + 1) + ρ),
        u p ∈ (extChartAt (𝓡 n) (α i)).target) ∧
      (∀ t ∈ Icc (τ i) (τ (i + 1)),
        ∀ᶠ s in 𝓝 t, u (0, s) = extChartAt (𝓡 n) (α i) (γ s)) ∧
      (∀ t ∈ Icc (τ i) (τ (i + 1)), ∀ᶠ s in 𝓝 t,
        fderiv ℝ u (0, s) (1, 0) = af5 γ (α i) V s) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), u (s, τ i) = extChartAt (𝓡 n) (α i) (η i s) ∧
        η i s ∈ (extChartAt (𝓡 n) (α i)).source) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ),
        u (s, τ (i + 1)) = extChartAt (𝓡 n) (α i) (η (i + 1) s) ∧
          η (i + 1) s ∈ (extChartAt (𝓡 n) (α i)).source) := by
    intro i
    by_cases hi : i < N
    · obtain ⟨u, ρ, ε, hp⟩ := kUM (hmono i) hr
        (fun t ht => ow t (cGV i hi t (Ioo_subset_Icc_self ht)).1)
        (fun t ht => hV t (cGV i hi t (Ioo_subset_Icc_self ht)).1)
        (fun t ht => by simpa only [extChartAt_source] using
          (cGV           i hi t (Ioo_subset_Icc_self ht)).2.1)
        (hδ i) (hδ (i + 1)) (hη i) (hη (i + 1)) (hη0 i) (hη0 (i + 1))
        (hηv i) (hηv (i + 1))
      exact ⟨u, ρ, ε, fun _ => hp⟩
    · exact ⟨fun _ => 0, 1, 1, fun h => (hi h).elim⟩
  choose u ρf εf hp using aqP
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr hN⟩
  let ρ := (Finset.range N).inf' hne ρf
  let ε := min ρ ((Finset.range N).inf' hne εf)
  have crX (i : ℕ) (hi : i < N) : ρ ≤ ρf i :=
    Finset.inf'_le _ (Finset.mem_range.mpr hi)
  have hεle (i : ℕ) (hi : i < N) : ε ≤ εf i :=
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hi))
  have hρ : 0 < ρ := (Finset.lt_inf'_iff _).mpr fun i hi =>
    (hp i (Finset.mem_range.mp hi)).1
  have hε : 0 < ε := lt_min hρ ((Finset.lt_inf'_iff _).mpr fun i hi =>
    (hp i (Finset.mem_range.mp hi)).2.2.1)
  refine ⟨{
    N := N, τ := τ, α := α, u := u, ρ := ρ, ε := ε, η := η, δ := δ
    N_pos := hN, b9F := hρ, ε_pos := hε, d4U := min_le_left _ _
    left := hτ0, right := hτN, strict := hmono, agF := fce
    smooth := fun i hi => (hp i hi).2.2.2.1
    iG := ?_, base := fun i hi => (hp i hi).2.2.2.2.2.1
    field := fun i hi => (hp i hi).2.2.2.2.2.2.1
    dlv := fun i hi => (hp i hi).2.2.2.2.2.2.2.1
    dlw := fun i hi => (hp i hi).2.2.2.2.2.2.2.2
    δ_pos := hδ, d4V := hη, kU4 := hη0
    cPC := ?_, lnW := ?_, fcc := ?_ }⟩
  · rintro i hi ⟨s, t⟩ ⟨hs, ht⟩
    exact (hp i hi).2.2.2.2.1 (s, t) ⟨⟨by linarith [hs.1, hεle i hi],
      by linarith [hs.2, hεle i hi]⟩, ⟨by linarith [ht.1, crX i hi],
      by linarith [ht.2, crX i hi]⟩⟩
  · intro s
    have h0N : (0 : ℕ) ≠ N := by omega
    have hv : V (τ 0) = 0 := by rw [hτ0]; exact hleft
    simpa [η, h0N, hτ0] using veR 0 hv s
  · intro s
    simp [η]
  · intro i hi t ht
    have hρr := (crX i hi).trans_lt (hp i hi).2.1
    have htr : t ∈ Icc (τ i - r) (τ (i + 1) + r) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [extChartAt_source] using (cGV i hi t htr).2.1
end PoincareMT.nF.Comparison
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem oPO
    (D : aO g) (x : M)
    (hD : D.aaO x)
    (v w : Qe (𝓡 n) x) :
    0 ≤ D.jW x v w v w := by
  have hA : dMi 2 ![![0, 1], ![-1, 0]] := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hh := D.e9l x hD ![v, w] _ hA
  norm_num [Fin.sum_univ_two] at hh
  have fO := M04.awa D x w v v w
  have hlast := M04.ayW D x v w w v
  have hboth := M04.awa D x w v w v
  linarith
end PoincareMT.aO
end
section
universe u
namespace PoincareMT.nF
open Filter
structure amR (epsilon C A D₀ D : ℝ) where
  flow : uO.{u}
  amQ : dnj flow
  time : ℝ
  agF : time ∈ flow.interval
  basepoint : (flow.slice time).carrier
  fNO : D₀ ≤ flow.scalar ⟨time, basepoint⟩
  canonical : cIf flow epsilon C
    (4 * flow.scalar ⟨time, basepoint⟩) time
  endpoint : (flow.slice time).carrier
  fgx : endpoint ∈ (flow.metric time).ball basepoint
    (A * flow.scalar ⟨time, basepoint⟩ ^ (-1 / 2 : ℝ))
  fgy : D * flow.scalar ⟨time, basepoint⟩ < flow.scalar ⟨time, endpoint⟩
theorem u68 {l8 : ℝ}
    (h : ¬ idA.{u} l8) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon ≤ l8 ∧
      ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧
        Nonempty (∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)) := by
  classical
  unfold idA esL at h
  push Not at h
  obtain ⟨epsilon, hepsilon, cQ, C, hC, A, hA, hbad⟩ := h
  refine ⟨epsilon, hepsilon, cQ, C, hC, A, hA, ?_⟩
  have hex : ∀ n : ℕ, Nonempty (amR.{u} epsilon C A
      ((n : ℝ) + 1) ((n : ℝ) + 1)) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨F, aLl, t, ht, x, hx, ae8, y, hy, abo⟩ :=
      hbad ((n : ℝ) + 1) ((n : ℝ) + 1) hn hn
    exact ⟨⟨F, aLl, t, ht, x, hx, ae8, y, hy, abo⟩⟩
  exact ⟨fun n ↦ Classical.choice (hex n)⟩
def u7A {epsilon C A : ℝ}
    (E : ∀ n : ℕ, amR.{u} epsilon C A
      ((n : ℝ) + 1) ((n : ℝ) + 1)) : aew.{u} where
  flow n := (E n).flow
  base n := ⟨(E n).time, (E n).basepoint⟩
  aez n := lt_of_lt_of_le (by positivity) (E n).fNO
  bts := by
    apply tendsto_atTop_mono (fun n ↦ (E n).fNO)
    apply tendsto_atTop_mono (fun n : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    linarith
end PoincareMT.nF
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY
theorem u8h
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {J : Set ℝ} (aeN : ℕ → bY n M J)
    (g : ℝ → RiemannianMetric n M) (D : ∀ t, aO (g t))
    (hJ : Qv ℝ J) (hg : RiemannianMetric.ahF g J)
    (oD : ∀ t ∈ J, ∀ x : M, ∀ r : ℕ, r ≤ 2 → ∀ a c : Fin n,
      Tendsto (fun k => iteratedFDeriv ℝ r
        (fun y => ((aeN k).metric t).c7
          (extChartAt (𝓡 n) x).symm y
          (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ c)) (extChartAt (𝓡 n) x x)) atTop
        (𝓝 (iteratedFDeriv ℝ r
          (fun y => (g t).c7 (extChartAt (𝓡 n) x).symm y
            (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ c)) (extChartAt (𝓡 n) x x))))
    (htime : ∀ t ∈ J, ∀ (x : M) (u v : Qe (𝓡 n) x),
      Tendsto (fun k => derivWithin (fun s => ((aeN k).metric s).inner x u v) J t) atTop
        (𝓝 (derivWithin (fun s => (g s).inner x u v) J t))) :
    ∀ t ∈ J, ∀ (x : M) (u v : Qe (𝓡 n) x),
      HasDerivWithinAt (fun s => (g s).inner x u v) (-2 * (D t).e4 x u v) J t := by
  intro t ht x u v
  have m5 := aO.jBf
    (fun k => (aeN k).connection t) (D t) x u v (oD t ht x)
  have heq (k : ℕ) : derivWithin (fun s => ((aeN k).metric s).inner x u v) J t =
      -2 * ((aeN k).connection t).e4 x u v :=
    ((aeN k).equation t ht x u v).derivWithin (hJ t ht)
  have abE : derivWithin (fun s => (g s).inner x u v) J t = -2 * (D t).e4 x u v := by
    apply tendsto_nhds_unique (htime t ht x u v)
    simpa only [heq] using m5.const_mul (-2)
  rw [← abE]
  exact ((hg.dQ6 ht x u v).differentiableWithinAt
    (by simp)).hasDerivWithinAt
theorem u8i
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {J : Set ℝ} (aeN : ℕ → bY n M J)
    (g : ℝ → RiemannianMetric n M)
    (hJ : Qv ℝ J) (hg : RiemannianMetric.ahF g J)
    (oD : ∀ t ∈ J, ∀ x : M, ∀ r : ℕ, r ≤ 2 → ∀ a c : Fin n,
      Tendsto (fun k => iteratedFDeriv ℝ r
        (fun y => ((aeN k).metric t).c7
          (extChartAt (𝓡 n) x).symm y
          (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ c)) (extChartAt (𝓡 n) x x)) atTop
        (𝓝 (iteratedFDeriv ℝ r
          (fun y => (g t).c7 (extChartAt (𝓡 n) x).symm y
            (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ c)) (extChartAt (𝓡 n) x x))))
    (htime : ∀ t ∈ J, ∀ (x : M) (u v : Qe (𝓡 n) x),
      Tendsto (fun k => derivWithin (fun s => ((aeN k).metric s).inner x u v) J t) atTop
        (𝓝 (derivWithin (fun s => (g s).inner x u v) J t))) :
    ∃ F : bY n M J, F.metric = g := by
  let D : ∀ t, aO (g t) := fun t => ((aeN 0).connection 0).dkL (g t)
  exact ⟨{
    metric := g
    connection := D
    interval := (aeN 0).interval
    nontrivial := (aeN 0).nontrivial
    smooth := hg
    equation := u8h aeN g D hJ hg oD htime }, rfl⟩
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
theorem ahF.c0S
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : ahF g J)
    {f : Qa ℝ (Fin n) → M} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hf : Qg (𝓡 n) (𝓡 n) ∞ f U) :
    Qk ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (g p.1).c7 f p.2)
      (J ×ˢ U) := by
  intro p hp
  have hs := Poincare.Gluing.dOx hg
    ((hf p.2 hp.2).contMDiffAt (hU.mem_nhds hp.2)) hp.1
  have hc := ((contMDiffWithinAt_hom_bundle _).mp hs).2
  simp only [dNh
    (n := n) (M := EuclideanSpace ℝ (Fin n)) (fun _ _ => rfl)] at hc
  have hid : ContMDiffWithinAt 𝓘(ℝ, ℝ × Qa ℝ (Fin n))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun z : ℝ × Qa ℝ (Fin n) => (z.1, z.2)) (J ×ˢ U) p :=
    contDiffWithinAt_fst.contMDiffWithinAt.prodMk contDiffWithinAt_snd.contMDiffWithinAt
  convert (hc.comp p hid
    (show MapsTo (fun z : ℝ × EuclideanSpace ℝ (Fin n) => (z.1, z.2))
      (J ×ˢ U) (J ×ˢ univ) from fun z hz => ⟨hz.1, mem_univ _⟩)).contDiffWithinAt using 1
  rfl
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nF
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem idP
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) {p : Qa ℝ (Fin n)} (hp : p ∈ U)
    {f : Qa ℝ (Fin n) → M} (hf : Qg (𝓡 n) (𝓡 n) ∞ f U)
    (hi : ∀ x ∈ U, (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible) :
    ∃ (g' : RiemannianMetric n (Qa ℝ (Fin n)))
      (_D : aO g'), g'.jd =ᶠ[𝓝 p] g.c7 f := by
  obtain ⟨g', D, V, hVo, hpV, _, heq⟩ :=
    RiemannianMetric.aIZ hU hp (g.c7 f)
      (fun x hx => (g.aii
        ((hf x hx).contMDiffAt (hU.mem_nhds hx))).contDiffWithinAt)
      (fun x _ v w => g.symm (f x) _ _)
      (fun x hx v hv => by
        apply g.pos (f x)
        intro hzero
        apply hv
        apply (hi x hx).injective
        rw [map_zero]
        convert! hzero using 1)
  exact ⟨g', D, Filter.mem_of_superset (hVo.mem_nhds hpV) heq⟩
private theorem oPh
    {n : ℕ} {X : Type*} [Qb X]
    [Qd (Qa ℝ (Fin n)) X] [Qf (𝓡 n) ∞ X]
    (gE : RiemannianMetric n (Qa ℝ (Fin n)))
    (gX : RiemannianMetric n X) (DE : aO gE) (DX : aO gX)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {p : Qa ℝ (Fin n)} (hp : p ∈ U)
    {e : Qa ℝ (Fin n) → X} (he : Qg (𝓡 n) (𝓡 n) ∞ e U)
    (hie : ∀ x ∈ U, (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible)
    (d7 : gE.jd =ᶠ[𝓝 p] gX.c7 e)
    (u v w z : Qa ℝ (Fin n)) :
    DE.jW p u v w z = DX.jW (e p)
      (mfderiv (𝓡 n) (𝓡 n) e p u) (mfderiv (𝓡 n) (𝓡 n) e p v)
      (mfderiv (𝓡 n) (𝓡 n) e p w) (mfderiv (𝓡 n) (𝓡 n) e p z) := by
  apply DE.cqU DX
    ((he p hp).contMDiffAt (hU.mem_nhds hp))
  · exact Filter.mem_of_superset (hU.mem_nhds hp) hie
  · filter_upwards [d7] with x hx a b
    exact congrArg (fun B => B a b) hx
set_option synthInstance.maxHeartbeats 800000 in
set_option maxSynthPendingDepth 12 in
set_option maxHeartbeats 1600000 in
theorem oPa
    {n : ℕ} {α : Type*} {l : Filter α}
    {M : α → Type*} [∀ i, Qb (M i)]
    [∀ i, Qd (Qa ℝ (Fin n)) (M i)]
    [∀ i, Qf (𝓡 n) ∞ (M i)]
    {N : Type*} [Qb N]
    [Qd (Qa ℝ (Fin n)) N] [Qf (𝓡 n) ∞ N]
    {aa1 : ∀ i, RiemannianMetric n (M i)} {g : RiemannianMetric n N}
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {p : Qa ℝ (Fin n)} (hp : p ∈ U)
    {fseq : ∀ i, Qa ℝ (Fin n) → M i}
    (gxF : ∀ i, Qg (𝓡 n) (𝓡 n) ∞ (fseq i) U)
    (oPi : ∀ i x, x ∈ U → (mfderiv (𝓡 n) (𝓡 n) (fseq i) x).IsInvertible)
    {f : Qa ℝ (Fin n) → N} (hf : Qg (𝓡 n) (𝓡 n) ∞ f U)
    (hi : ∀ x ∈ U, (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible)
    (hzero : Tendsto (fun i => (aa1 i).c7 (fseq i) p) l
      (𝓝 (g.c7 f p)))
    (hone : Tendsto (fun i => fderiv ℝ ((aa1 i).c7 (fseq i)) p) l
      (𝓝 (fderiv ℝ (g.c7 f) p)))
    (htwo : Tendsto (fun i => fderiv ℝ (fderiv ℝ
      ((aa1 i).c7 (fseq i))) p) l
      (𝓝 (fderiv ℝ (fderiv ℝ (g.c7 f)) p)))
    (u v w z : Qa ℝ (Fin n)) :
    Tendsto (fun i => (aiq i).jW (fseq i p)
      (mfderiv (𝓡 n) (𝓡 n) (fseq i) p u) (mfderiv (𝓡 n) (𝓡 n) (fseq i) p v)
      (mfderiv (𝓡 n) (𝓡 n) (fseq i) p w) (mfderiv (𝓡 n) (𝓡 n) (fseq i) p z)) l
      (𝓝 (D.jW (f p)
        (mfderiv (𝓡 n) (𝓡 n) f p u) (mfderiv (𝓡 n) (𝓡 n) f p v)
        (mfderiv (𝓡 n) (𝓡 n) f p w) (mfderiv (𝓡 n) (𝓡 n) f p z))) := by
  classical
  choose G DG hG using fun i =>
    idP (aa1 i) hU hp (gxF i) (oPi i)
  obtain ⟨H, DH, hH⟩ := idP g hU hp hf hi
  have h0 : Tendsto (fun i => (G i).jd p) l
      (𝓝 (H.jd p)) := by
    simpa only [(hG _).self_of_nhds, hH.self_of_nhds] using hzero
  have h1 : Tendsto (fun i => fderiv ℝ (G i).jd p) l
      (𝓝 (fderiv ℝ H.jd p)) := by
    simpa only [(hG _).fderiv_eq, hH.fderiv_eq] using hone
  have h2 : Tendsto (fun i => fderiv ℝ (fderiv ℝ (G i).jd) p) l
      (𝓝 (fderiv ℝ (fderiv ℝ H.jd) p)) := by
    simpa only [(hG _).fderiv.fderiv_eq, hH.fderiv.fderiv_eq] using htwo
  have ht := aO.fDi DG DH p u v w z h0 h1 h2
  simpa only [oPh (G _) _ (DG _) (aiq _)
    hU hp (gxF _) (oPi _) (hG _),
    oPh H g DH D hU hp hf hi hH] using ht
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
theorem esS₉₉
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {e f : Qa ℝ (Fin n) → M}
    {x : Qa ℝ (Fin n)} (h : e =ᶠ[𝓝 x] f) :
    g.c7 e x = g.c7 f x := by
  ext v w
  change g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) = _
  rw [h.self_of_nhds, h.mfderiv_eq]
  rfl
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.nF
theorem idK
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {p q : M} {r s S : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hq : q ∈ g.ball p r) (aby : r + s ≤ S) :
    g.ball q s ⊆ g.ball p S := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro x hx
  change g.edist p x < ENNReal.ofReal S
  have hsum : ENNReal.ofReal r + ENNReal.ofReal s ≤ ENNReal.ofReal S := by
    rw [← ENNReal.ofReal_add hr hs]
    exact ENNReal.ofReal_le_ofReal aby
  exact (Manifold.riemannianEDist_triangle.trans_lt (ENNReal.add_lt_add hq hx)).trans_le hsum
theorem llu
    {n : ℕ} {M : Type u} [Qb M]
    [Qm M] [Qu M] [T3Space M] [SecondCountableTopology M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g) (p : M)
    {K δ v r S R ρ : ℝ} (hn : 1 ≤ n) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hv : 0 < v) (hr : 0 < r) (aby : r + 2 * δ ≤ S)
    (llv : R = RiemannianMetric.bz2 n K δ v)
    (hρR : 2 * ρ < R)
    (cQ : ∀ s : ℝ, |s| ≤ 2 * ρ →
      (K * s ^ 2) * Real.exp (max 1 (K * s ^ 2)) ≤ 3)
    (hcompact : Ql (closure (g.ball p S)))
    (kq : ∀ x ∈ g.ball p S, D.iQ x ≤ K)
    (hvol : ∀ q ∈ g.ball p r, ENNReal.ofReal v ≤ g.e6 (g.ball q δ))
    (q : M) (hq : q ∈ g.ball p r) :
    ∃ L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
    ∃ Φ : Qz (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞,
      Φ.source = Metric.ball 0 R ∧ Φ.target = g.ball q R ∧ Φ 0 = q ∧
      (∀ u w, g.c7 (extChartAt (𝓡 n) q).symm
        (extChartAt (𝓡 n) q q) (L u) (L w) = inner ℝ u w) ∧
      HasFDerivAt (fun w => extChartAt (𝓡 n) q (Φ w)) L.toContinuousLinearMap 0 ∧
      (∀ w ∈ Metric.ball 0 R,
        g.og (fun t => Φ (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 R}) ∧
      (∀ w ∈ Metric.ball 0 R, g.edist q (Φ w) = ENNReal.ofReal ‖w‖) ∧
      ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ w,
        (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ g.c7 Φ x w w ∧
          g.c7 Φ x w w ≤ (9 / 4 : ℝ) * ‖w‖ ^ 2 := by
  let : Je M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hsub := idK g hr.le
    (by positivity : 0 ≤ 2 * δ) hq aby
  have jA8 : Ql (closure (g.ball q (2 * δ))) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono hsub)
  obtain ⟨hR, hRδ, L, Φ, hsource, htarget, hzero, hL, hderiv, u7Q, hdist⟩ :=
    g.jnz D q hn hK hδ hv
      jA8 (fun x hx => kq x (hsub hx)) (hvol q hq)
  rw [← llv] at hR hRδ hsource htarget hdist
  have ow : ∀ w ∈ Metric.ball 0 R,
      g.og (fun t => Φ (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 R} :=
    fun w hw t ht => u7Q w (Metric.ball_subset_ball hRδ.le hw) t
      (Metric.ball_subset_ball hRδ.le ht)
  have he : Qg (𝓡 n) (𝓡 n) ∞ Φ (Metric.ball 0 R) := by
    simpa only [hsource] using Φ.contMDiffOn
  have hnorm := g.bZM q
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)))
    hzero hderiv hL
  have ads (w : Qa ℝ (Fin n)) (hw : w ∈ Metric.ball 0 R) :
      g.og (fun t => Φ (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 R} ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          g.cV (Φ (t • w))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => Φ (s • w)) t 1) = ‖w‖ ∧
          g.edist q (Φ (t • w)) ≤ ENNReal.ofReal ‖w‖ * ENNReal.ofReal t := by
    refine ⟨ow w hw, ?_⟩
    intro t ht
    refine ⟨g.esR q L
      hzero hL hderiv ow hw ht, ?_⟩
    have htw : t • w ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)).trans_lt
        (by simpa only [one_mul, Metric.mem_ball, dist_zero_right] using hw)
    rw [hdist _ htw, norm_smul, Real.norm_of_nonneg ht.1, ENNReal.ofReal_mul ht.1, mul_comm]
  have hbound := g.goi D hρR cQ he hnorm ads
    (fun x hx => kq x (hsub (hx.trans_le
      (ENNReal.ofReal_le_ofReal (by linarith : R ≤ 2 * δ)))))
  exact ⟨L, Φ, hsource, htarget, hzero, hL, hderiv, ow, hdist,
    fun x hx w => ((hbound x hx).2 w).2⟩
end PoincareMT.nF
end
section
open Set MeasureTheory
open scoped ENNReal Manifold ContDiff Bundle
universe u
namespace PoincareMT.nF
theorem u7U
    {n : ℕ} {M : Type u} [Qb M]
    [Qm M] [Qu M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M) {r S δ v V : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (aby : r + δ / 2 ≤ S)
    (hv : 0 < v) (hV : 0 ≤ V)
    (j4 : g.e6 (g.ball p S) ≤ ENNReal.ofReal V)
    (jG : ∀ q ∈ g.ball p r,
      ENNReal.ofReal v ≤ g.e6 (g.ball q (δ / 2))) :
    ∃ C : Finset M, (↑C : Set M) ⊆ g.ball p r ∧ C.card ≤ ⌈V / v⌉₊ ∧
      g.ball p r ⊆ ⋃ q ∈ C, g.ball q δ := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qe (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hball (q : M) (s : ℝ) : Metric.eball q (ENNReal.ofReal s) = g.ball q s := by
    ext y
    change g.edist y q < ENNReal.ofReal s ↔ g.edist q y < ENNReal.ofReal s
    rw [show g.edist y q = g.edist q y from Manifold.riemannianEDist_comm]
  have hfinite : g.e6 (g.ball p S) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top j4
  have hreal : (g.e6 (g.ball p S)).toReal ≤ V := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top j4).trans_eq
      (ENNReal.toReal_ofReal hV)
  obtain ⟨C, hC, hcard, _hsep, hcover⟩ :=
    Poincare.jno (g.ball p r)
      (ENNReal.ofReal_pos.mpr hδ) ⌈V / v⌉₊ (by
        intro C hC hsep
        have hbound := Poincare.MeasureTheory.lly
          g.e6 C (r := ENNReal.ofReal (δ / 2))
          (U := g.ball p S) hv hfinite (by
            intro x hx y hy hxy
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              show δ / 2 + δ / 2 = δ by ring]
            exact hsep hx hy hxy) (by
            intro x hx
            rw [hball]
            intro y hy
            change g.edist p y < ENNReal.ofReal S
            have hsum : ENNReal.ofReal r + ENNReal.ofReal (δ / 2) ≤
                ENNReal.ofReal S := by
              rw [← ENNReal.ofReal_add hr.le (half_pos hδ).le]
              exact ENNReal.ofReal_le_ofReal aby
            exact (Manifold.riemannianEDist_triangle.trans_lt
              (ENNReal.add_lt_add (hC hx) hy)).trans_le hsum) (by
            intro q hq
            rw [hball]
            exact jG q (hC hq))
        exact_mod_cast (hbound.trans (div_le_div_of_nonneg_right hreal hv.le)).trans
          (Nat.le_ceil (V / v)))
  refine ⟨C, hC, hcard, ?_⟩
  intro x hx
  obtain ⟨q, hq, hxq⟩ := hcover x hx
  refine mem_iUnion₂.mpr ⟨q, hq, ?_⟩
  change g.edist q x < ENNReal.ofReal δ
  change g.edist x q < ENNReal.ofReal δ at hxq
  simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using hxq
end PoincareMT.nF
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
set_option maxHeartbeats 800000 in
theorem u71
    (n m : ℕ) {rho R : ℝ} (jD : 0 < rho) (atx : rho < R)
    (C : ℕ → ℝ) (hC : ∀ l, 0 ≤ C l) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {M : Type u} [Qb M]
        [Qd (Qa ℝ (Fin n)) M]
        [Qf (𝓡 n) ∞ M]
        (g : RiemannianMetric n M) (D : aO g) (p : M)
        (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
        (dQ : Qz (𝓡 n) (𝓡 n)
          (Qa ℝ (Fin n)) M ∞),
        dQ.source = Metric.ball 0 R →
        dQ 0 = p →
        (∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
          (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w) →
        HasFDerivAt (fun w => extChartAt (𝓡 n) p (dQ w))
          L.toContinuousLinearMap 0 →
        (∀ v ∈ Metric.ball 0 R,
          g.og (fun t => dQ (t • v))
            {t : ℝ | t • v ∈ Metric.ball 0 R}) →
        (∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
          g.cV (dQ (t • v))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => dQ (s • v)) t 1) = ‖v‖) →
        (∀ l ≤ m, ∀ x ∈ Metric.ball 0 R,
          D.aah l (dQ x) ≤ C l) →
        ∀ x ∈ Metric.closedBall (0 : Qa ℝ (Fin n)) rho,
          ‖iteratedFDeriv ℝ m (g.c7 dQ) x‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ :=
    abq.fFi
      n m jD atx C hC
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ g D p L dQ hsource hzero hL hderiv ow oM kq
  let : Bundle.RiemannianBundle
      (Qe (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hR : 0 < R := jD.trans atx
  have he : Qg (𝓡 n) (𝓡 n) ∞ dQ (Metric.ball 0 R) := by
    simpa only [hsource] using dQ.contMDiffOn
  have hi : ∀ x ∈ Metric.ball 0 R,
      (mfderiv (𝓡 n) (𝓡 n) dQ x).IsInvertible := by
    intro x hx
    exact ⟨(dQ.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      (hsource.symm ▸ hx)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have hnorm := g.bZM p
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)))
    hzero hderiv hL
  apply hbound g D dQ he
  · exact hi
  · exact hnorm
  · exact abq.eon
      g he ow oM
  · exact kq
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.nF
private theorem llz {α : Type*} [Fintype α]
    (a : α) {N : ℕ} (hN : Fintype.card α ≤ N) :
    ∃ f : Fin (N + 1) → α, f 0 = a ∧ Function.Surjective f := by
  classical
  let : Nonempty α := ⟨a⟩
  let e : α ↪ Fin N :=
    { toFun := fun x => ⟨(Fintype.equivFin α x).val,
        (Fintype.equivFin α x).isLt.trans_le hN⟩
      inj' := fun x y h => (Fintype.equivFin α).injective
        (Fin.ext (congrArg (fun z : Fin N => z.val) h)) }
  refine ⟨Fin.cases a (Function.invFun e), rfl, ?_⟩
  intro x
  exact ⟨(e x).succ, Function.leftInverse_invFun e.injective x⟩
theorem u7V
    {n : ℕ} {M : Type u} [Qb M] [T3Space M] [PreconnectedSpace M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M) {r R ρ : ℝ} {N : ℕ}
    (hr : 0 < r) (hρ : 0 < ρ) (hρR : 2 * ρ < R)
    (hcover : ∃ C : Finset M, (↑C : Set M) ⊆ g.ball p r ∧ C.card ≤ N ∧
      g.ball p r ⊆ ⋃ q ∈ C, g.ball q (ρ / 4))
    (abp : ∀ q ∈ g.ball p r,
      ∃ L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
      ∃ Φ : Qz (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞,
        Φ.source = Metric.ball 0 R ∧ Φ.target = g.ball q R ∧ Φ 0 = q ∧
        (∀ u w, g.c7 (extChartAt (𝓡 n) q).symm
          (extChartAt (𝓡 n) q q) (L u) (L w) = inner ℝ u w) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) q (Φ w)) L.toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 R,
          g.og (fun t => Φ (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 R}) ∧
        (∀ w ∈ Metric.ball 0 R, g.edist q (Φ w) = ENNReal.ofReal ‖w‖) ∧
        ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ w,
          (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ g.c7 Φ x w w ∧
            g.c7 Φ x w w ≤ (9 / 4 : ℝ) * ‖w‖ ^ 2) :
    Nonempty (axo (fun _ => g) p (-1) 1 r R ρ (1 / 4) (9 / 4) (N + 1)) := by
  classical
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨C, hC, hcard, hcover⟩ := hcover
  let S := insert p C
  have hp : p ∈ g.ball p r := by
    change g.edist p p < ENNReal.ofReal r
    have hself : g.edist p p = 0 := Manifold.riemannianEDist_self
    rw [hself]
    exact ENNReal.ofReal_pos.mpr hr
  have hS : (↑S : Set M) ⊆ g.ball p r := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp
    · exact hC hq
  obtain ⟨f, hfzero, hf⟩ := llz
    (⟨p, Finset.mem_insert_self _ _⟩ : S) (N := N + 1) (by
      simpa only [Fintype.card_coe] using
        (Finset.card_insert_le p C).trans (Nat.add_le_add_right hcard 1))
  choose L Φ hsource htarget hzero hL hderiv ow hdist hcoeff using
    fun q : S => abp q (hS q.property)
  have lP : g.ball p r ⊆ ⋃ q : S, Φ q '' Metric.closedBall 0 (ρ / 4) := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hcover hx)
    let q' : S := ⟨q, Finset.mem_insert_of_mem hq⟩
    have dA0 : x ∈ (Φ q').target := by
      rw [htarget]
      exact hxq.trans_le (ENNReal.ofReal_le_ofReal (by linarith : ρ / 4 ≤ R))
    have c0c : (Φ q').symm x ∈ Metric.ball 0 R := by
      rw [← hsource]
      exact (Φ q').map_target dA0
    have heq := (Φ q').right_inv dA0
    refine mem_iUnion.mpr ⟨q', (Φ q').symm x, ?_, heq⟩
    have hnorm := (congrArg (g.edist (q' : M)) heq).symm.trans
      (hdist q' ((Φ q').symm x) c0c)
    have cQ : ENNReal.ofReal ‖(Φ q').symm x‖ < ENNReal.ofReal (ρ / 4) := by
      rw [← hnorm]
      exact hxq
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ρ / 4)).mp cQ).le
  refine ⟨{
    centre := fun i => f i
    chart := fun i => Φ (f i)
    dRd := congrArg Subtype.val hfzero
    cRo := fun i => hS (f i).property
    source := fun i => hsource (f i)
    target := fun i => htarget (f i)
    map_zero := fun i => hzero (f i)
    normalized := fun i => ⟨L (f i), hL (f i), hderiv (f i)⟩
    esT := fun i => ow (f i)
    fNR := fun i => hdist (f i)
    coefficients := fun i _ _ => hcoeff (f i)
    distances := ?_
    gxC := ?_
    cover := ?_ }⟩
  · intro i x hx y hy
    apply g.toReal_edist_bounds_of_normal_pullback_bounds (f i) (Φ (f i))
      (by positivity) (by linarith) (by norm_num) (by norm_num)
      (hsource (f i)) (htarget (f i)) (hdist (f i))
      (fun z hz v => hcoeff (f i) z ?_ v) hx hy
    exact Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz)
  · intro i
    apply (isCompact_closedBall (0 : Qa ℝ (Fin n)) (ρ / 4)).image_of_continuousOn
    apply (Φ (f i)).contMDiffOn.continuousOn.mono
    rw [hsource]
    exact Metric.closedBall_subset_ball (by linarith)
  · intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp (lP hx)
    obtain ⟨i, rfl⟩ := hf q
    exact mem_iUnion.mpr ⟨i, hq⟩
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology NNReal Manifold ContDiff
universe u
namespace PoincareMT.nF
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Jd (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qf (𝓡 n) ∞ (M k)]
    {g : ∀ k, ℝ → RiemannianMetric n (M k)} {p : ∀ k, M k}
    {T' T : ℝ} {r R ρ a b : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k → axo (g k) (p k)
      T' T (r j) (R j) (ρ j) (a j) (b j) (N j))
private noncomputable def oPf (k j : ℕ) (hjk : j ≤ k) (l : ℕ)
    (x : ball (0 : Qa ℝ (Fin n)) 1) : M k :=
  (cover k j hjk).a6I ⟨l % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ x
noncomputable def c0T (k i : ℕ)
    (x : ball (0 : Qa ℝ (Fin n)) 1) : M k :=
  oPf cover k (min (Nat.unpair i).1 k) (min_le_right _ _)
    (Nat.unpair i).2 x
theorem oPb (k i : ℕ) (hik : (Nat.unpair i).1 ≤ k) :
    c0T cover k i =
      (cover k (Nat.unpair i).1 hik).a6I
        ⟨(Nat.unpair i).2 % (N (Nat.unpair i).1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  funext x
  simp only [c0T, min_eq_left hik]
  rfl
theorem oPg (k j : ℕ) (hjk : j ≤ k) (l : Fin (N j + 1)) :
    c0T cover k (Nat.pair j l) = (cover k j hjk).a6I l := by
  funext x
  simp only [c0T, Nat.unpair_pair, min_eq_left hjk]
  simp only [oPf, Nat.mod_eq_of_lt l.isLt]
theorem llA (k : ℕ) :
    c0T cover k 0 ⟨0, by simp⟩ = p k := by
  change c0T cover k (Nat.pair 0 (0 : Fin (N 0 + 1))) ⟨0, by simp⟩ = _
  rw [oPg cover k 0 (Nat.zero_le k) (0 : Fin (N 0 + 1))]
  simp only [axo.a6I, smul_zero]
  exact ((cover k 0 (Nat.zero_le k)).map_zero 0).trans
    (cover k 0 (Nat.zero_le k)).dRd
theorem u73
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (k i : ℕ) :
    letI : Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n))
        (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isOpen_ball.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (c0T cover k i) :=
  (cover k _ (min_le_right _ _)).gxD (hρ _) (hρR _) _
theorem u74
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (k i : ℕ) :
    Topology.IsOpenEmbedding (c0T cover k i) :=
  (cover k _ (min_le_right _ _)).jA9 (hρ _) (hρR _) _
theorem jBa
    (hdist : ∀ k (x y : M k), edist x y = (g k 0).edist x y)
    (k : ℕ) (x : M k) (s : ℝ) : ball x s = (g k 0).ball x s := by
  ext y
  change dist y x < s ↔ (g k 0).edist x y < ENNReal.ofReal s
  rw [← hdist, edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg, dist_comm]
theorem u75
    (hdist : ∀ k (x y : M k), edist x y = (g k 0).edist x y)
    (hρ : ∀ j, 0 < ρ j) (ha : ∀ j, 0 < a j) (i : ℕ) :
    ∃ L : ℝ≥0, ∃ c : ℝ, 0 < c ∧
      (∀ k, LipschitzWith L (c0T cover k i)) ∧
      ∀ k x y, c * dist x y ≤
        dist (c0T cover k i x) (c0T cover k i y) := by
  classical
  let S := Finset.range ((Nat.unpair i).1 + 1)
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  let upper := fun j => Real.sqrt (b j) * (ρ j / 2)
  let lower := fun j => Real.sqrt (a j) * (ρ j / 2)
  have j4 (j : ℕ) : 0 ≤ upper j := mul_nonneg (Real.sqrt_nonneg _) (half_pos (hρ j)).le
  have jG (j : ℕ) : 0 < lower j := mul_pos (Real.sqrt_pos.2 (ha j)) (half_pos (hρ j))
  let B := S.sup' hS upper
  have hB : 0 ≤ B := (j4 0).trans (Finset.le_sup' upper (by simp [S]))
  let c := S.inf' hS lower
  have hc : 0 < c := (Finset.lt_inf'_iff hS).2 (fun j _ => jG j)
  have hreal (k : ℕ) (x y : M k) : ((g k 0).edist x y).toReal = dist x y := by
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
theorem u76
    (hdist : ∀ k (x y : M k), edist x y = (g k 0).edist x y)
    (hρ : ∀ j, 0 < ρ j) {A : ℝ}
    (aV7 : ∀ B : ℝ, B < A → ∃ j, B < r j) :
    ∀ B : ℝ, 0 < B → B < A → ∃ S : Finset ℕ,
      ∃ K : ℕ → Set (ball (0 : Qa ℝ (Fin n)) 1),
        (∀ i ∈ S, Ql (K i)) ∧
          ∀ᶠ k in atTop, ball (p k) B ⊆ ⋃ i ∈ S, c0T cover k i '' K i := by
  classical
  intro B _hB hBA
  obtain ⟨j, hj⟩ := aV7 B hBA
  let K : Set (ball (0 : Qa ℝ (Fin n)) 1) :=
    {x | ‖(x : Qa ℝ (Fin n))‖ ≤ 1 / 2}
  have hK : Ql K := by
    rw [Subtype.isCompact_iff]
    have himage : Subtype.val '' K = closedBall (0 : Qa ℝ (Fin n)) (1 / 2) := by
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
  have hy' : y ∈ (g k 0).ball (p k) (r j) := by
    rw [← jBa hdist]
    exact ball_subset_ball hj.le hy
  obtain ⟨l, x, hx, hxy⟩ := mem_iUnion.mp ((cover k j hk).idL (hρ j) hy')
  refine mem_iUnion₂.mpr ⟨Nat.pair j l, Finset.mem_image.mpr
    ⟨l, Finset.mem_univ _, rfl⟩, x, hx, ?_⟩
  rw [oPg cover k j hk l]
  exact hxy
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {tau K : ℝ}
theorem u8f
    (F : bY n M (Icc (-tau) 0)) (kB : 0 < tau) (hK : 0 ≤ K)
    (x : M) (kq : ∀ s ∈ Icc (-tau) 0, (F.connection s).iQ x ≤ K)
    {t : ℝ} (ht : t ∈ Icc (-tau) 0) (v : Qe (𝓡 n) x) :
    Real.exp (-2 * (n : ℝ) * K * tau) * (F.metric 0).inner x v v ≤
        (F.metric t).inner x v v ∧
      (F.metric t).inner x v v ≤
        Real.exp (2 * (n : ℝ) * K * tau) * (F.metric 0).inner x v v := by
  have h := M04.jAY F ht
    ⟨by linarith, le_rfl⟩ ht.2 hK x
    (fun s hs => kq s ⟨ht.1.trans hs.1, hs.2⟩) v
  have h0 : 0 ≤ (F.metric 0).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((F.metric 0).pos x v hv).le
  have wL := mul_le_mul_of_nonneg_left h.2
    (Real.exp_pos (-2 * (n : ℝ) * K * (0 - t))).le
  have yI := mul_le_mul_of_nonneg_left h.1
    (Real.exp_pos (2 * (n : ℝ) * K * (0 - t))).le
  have he : Real.exp (-2 * (n : ℝ) * K * (0 - t)) *
      Real.exp (2 * (n : ℝ) * K * (0 - t)) = 1 := by
    rw [← Real.exp_add]
    rw [show -2 * (n : ℝ) * K * (0 - t) + 2 * (n : ℝ) * K * (0 - t) = 0 by ring,
      Real.exp_zero]
  have he' : Real.exp (2 * (n : ℝ) * K * (0 - t)) *
      Real.exp (-2 * (n : ℝ) * K * (0 - t)) = 1 := by
    rw [mul_comm]
    exact he
  rw [← mul_assoc, he, one_mul] at wL
  rw [← mul_assoc, he', one_mul] at yI
  have xg : 0 ≤ 2 * (n : ℝ) * K := by positivity
  have htime : (2 * (n : ℝ) * K) * (0 - t) ≤ (2 * (n : ℝ) * K) * tau :=
    mul_le_mul_of_nonneg_left (by linarith [ht.1]) xg
  constructor
  · apply le_trans _ wL
    apply mul_le_mul_of_nonneg_right _ h0
    apply Real.exp_le_exp.mpr
    nlinarith
  · apply yI.trans
    apply mul_le_mul_of_nonneg_right _ h0
    exact Real.exp_le_exp.mpr htime
theorem jBd
    (F : bY n M (Icc (-tau) 0)) (kB : 0 < tau) (hK : 0 ≤ K)
    (e : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n))
    (kq : ∀ s ∈ Icc (-tau) 0, (F.connection s).iQ (e x) ≤ K)
    {a b : ℝ} (yP : ∀ v,
      a * ‖v‖ ^ 2 ≤ (F.metric 0).c7 e x v v ∧
        (F.metric 0).c7 e x v v ≤ b * ‖v‖ ^ 2)
    {t : ℝ} (ht : t ∈ Icc (-tau) 0) (v : Qa ℝ (Fin n)) :
    (Real.exp (-2 * (n : ℝ) * K * tau) * a) * ‖v‖ ^ 2 ≤
        (F.metric t).c7 e x v v ∧
      (F.metric t).c7 e x v v ≤
        (Real.exp (2 * (n : ℝ) * K * tau) * b) * ‖v‖ ^ 2 := by
  have h := u8f F kB hK (e x) kq ht
    (mfderiv (𝓡 n) (𝓡 n) e x v)
  change Real.exp (-2 * (n : ℝ) * K * tau) *
      (F.metric 0).c7 e x v v ≤ (F.metric t).c7 e x v v ∧
    (F.metric t).c7 e x v v ≤ Real.exp (2 * (n : ℝ) * K * tau) *
      (F.metric 0).c7 e x v v at h
  constructor
  · simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_left (yP v).1 (Real.exp_pos _).le).trans h.1
  · simpa only [mul_assoc] using
      h.2.trans (mul_le_mul_of_nonneg_left (yP v).2 (Real.exp_pos _).le)
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace PoincareMT.nF
theorem u8e
    {E : Type*} [Qc E] [Qh ℝ E]
    {f : ℝ → E} {tau C K D : ℝ} (kB : 0 ≤ tau)
    (hf : Qj f (Icc (-tau) 0))
    (hdiff : ∀ s ∈ Ioo (-tau) 0, Ja ℝ f s)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (oC : ‖f 0‖ ≤ D)
    (hbound : ∀ s ∈ Ioo (-tau) 0, ‖deriv f s‖ ≤ C + K * ‖f s‖)
    {t : ℝ} (ht : t ∈ Icc (-tau) 0) :
    ‖f t‖ ≤ max D 1 * Real.exp ((C + K) * tau) := by
  by_cases hzero : tau = 0
  · subst tau
    have ht0 : t = 0 := le_antisymm ht.2 (by simpa using ht.1)
    subst t
    simpa using oC.trans (le_max_left D 1)
  have h3Z : 0 < tau := lt_of_le_of_ne kB (Ne.symm hzero)
  have hinterior (u : ℝ) (hu : u ∈ Ioo (-tau) 0)
      (v : ℝ) (hv : v ∈ Ioo (-tau) 0) :
      ‖f v‖ ≤ max ‖f u‖ 1 * Real.exp ((C + K) * tau) := by
    have hshift (s : ℝ) (hs : s ∈ Ioo (-tau - u) (-u)) :
        s + u ∈ Ioo (-tau) 0 := by constructor <;> linarith [hs.1, hs.2]
    have hderiv (s : ℝ) (hs : s ∈ Ioo (-tau - u) (-u)) :
        Qr (fun z => f (z + u)) (deriv f (s + u)) s := by
      simpa only [Function.comp_def, id_eq, one_smul] using
        (hdiff _ (hshift s hs)).hasDerivAt.scomp s
        ((hasDerivAt_id s).add_const u)
    have hgr := aaI.fgB
      (convex_Ioo (-tau - u) (-u))
      (show (0 : ℝ) ∈ Ioo (-tau - u) (-u) by constructor <;> linarith [hu.1, hu.2])
      (fun s hs => (hderiv s hs).differentiableAt) hC hK
      (show ‖f (0 + u)‖ ≤ ‖f u‖ by simp)
      (fun s hs => by rw [(hderiv s hs).deriv]; exact hbound _ (hshift s hs))
      (show v - u ∈ Ioo (-tau - u) (-u) by constructor <;> linarith [hv.1, hv.2])
    simp only [sub_add_cancel] at hgr
    apply hgr.trans
    apply mul_le_mul_of_nonneg_left _ (le_max_of_le_left (norm_nonneg _))
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (add_nonneg hC hK)
    exact abs_le.mpr ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩
  have hclosure : closure (Ioo (-tau) (0 : ℝ)) = Icc (-tau) 0 :=
    closure_Ioo (by linarith)
  have h0 : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨by linarith, le_rfl⟩
  have u8g : (0 : ℝ) ∈ closure (Ioo (-tau) 0) := by rwa [hclosure]
  have yP (v : ℝ) (hv : v ∈ Ioo (-tau) 0) :
      ‖f v‖ ≤ max D 1 * Real.exp ((C + K) * tau) := by
    have hcont : ContinuousWithinAt
        (fun u => max ‖f u‖ 1 * Real.exp ((C + K) * tau)) (Ioo (-tau) 0) 0 :=
      (((hf 0 h0).mono Ioo_subset_Icc_self).norm.max continuousWithinAt_const).mul_const _
    have hlim : ‖f v‖ ≤ max ‖f 0‖ 1 * Real.exp ((C + K) * tau) :=
      ContinuousWithinAt.closure_le u8g continuousWithinAt_const hcont
        (fun u hu => hinterior u hu v hv)
    exact hlim.trans (mul_le_mul_of_nonneg_right
      (max_le_max oC le_rfl) (Real.exp_pos _).le)
  exact ContinuousWithinAt.closure_le (by rwa [hclosure])
    ((hf t ht).mono Ioo_subset_Icc_self).norm continuousWithinAt_const yP
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.nF
theorem u7K
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (aa1 : ℕ → RiemannianMetric n M)
    (S : Set M) {B : ℝ} (hB : 0 ≤ B)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, g.edist x y ≤ ENNReal.ofReal B)
    (acM : ∀ c : ℝ, 1 < c → ∀ᶠ k in atTop, ∀ (x : M) (v : Qe (𝓡 n) x),
      (aa1 k).inner x v v ≤ c ^ 2 * g.inner x v v ∧
        g.inner x v v ≤ c ^ 2 * (aa1 k).inner x v v) :
    Jb (fun k (p : M × M) => ((aa1 k).edist p.1 p.2).toReal)
      (fun p => (g.edist p.1 p.2).toReal) atTop (S ×ˢ S) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eta jh
  let c : ℝ := 1 + eta / (2 * (B + 1))
  have hden : 0 < 2 * (B + 1) := by positivity
  have hc : 1 < c := by
    dsimp only [c]
    exact lt_add_of_pos_right _ (div_pos jh hden)
  have hcpos : 0 < c := zero_lt_one.trans hc
  have cQ : (c - 1) * B < eta := by
    calc
      (c - 1) * B < (c - 1) * (2 * (B + 1)) :=
        mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hc)
      _ = eta := by
        dsimp only [c]
        rw [add_sub_cancel_left, div_mul_cancel₀ _ hden.ne']
  filter_upwards [acM c hc] with k hk
  intro p hp
  have yI : (aa1 k).edist p.1 p.2 ≤ ENNReal.ofReal c * g.edist p.1 p.2 := by
    simpa only [id_eq] using g.bSm (aa1 k)
      (F := id) contMDiff_id hcpos (fun x v => by
        simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using (hk x v).1) p.1 p.2
  have ano : g.edist p.1 p.2 ≤ ENNReal.ofReal c * (aa1 k).edist p.1 p.2 := by
    simpa only [id_eq] using (aa1 k).bSm g
      (F := id) contMDiff_id hcpos (fun x v => by
        simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using (hk x v).2) p.1 p.2
  have u7W : g.edist p.1 p.2 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam p.1 hp.1 p.2 hp.2)
  have xg : ENNReal.ofReal c * g.edist p.1 p.2 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top u7W
  have u7X : (aa1 k).edist p.1 p.2 ≠ ⊤ :=
    ne_top_of_le_ne_top xg yI
  have hu : ((aa1 k).edist p.1 p.2).toReal ≤ c * (g.edist p.1 p.2).toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcpos.le] using
      ENNReal.toReal_mono xg yI
  have hl : (g.edist p.1 p.2).toReal ≤ c * ((aa1 k).edist p.1 p.2).toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcpos.le] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u7X) ano
  have hdB : (g.edist p.1 p.2).toReal ≤ B := by
    simpa only [ENNReal.toReal_ofReal hB] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdiam p.1 hp.1 p.2 hp.2)
  have habs : |((aa1 k).edist p.1 p.2).toReal - (g.edist p.1 p.2).toReal| ≤
      (c - 1) * B := by
    apply abs_le.mpr
    constructor
    · by_cases u7Y : ((aa1 k).edist p.1 p.2).toReal ≤ B
      · nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr u7Y)]
      · have hnonneg : 0 ≤ (c - 1) * B := mul_nonneg (sub_nonneg.mpr hc.le) hB
        linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hdB)]
  simpa only [Real.dist_eq, abs_sub_comm] using habs.trans_lt cQ
end PoincareMT.nF
end
section
open Set
namespace PoincareMT.nF
theorem u8w
    {X : Type*} [Qb X] [T2Space X] [PreconnectedSpace X]
    [Jc X] [Je X] [SecondCountableTopology X]
    (p : X) (K : ℕ → Set X) (hK : ∀ j, Ql (K j)) :
    ∃ E : ℕ → Set X,
      (∀ j, IsOpen (E j)) ∧ (∀ j, IsConnected (E j)) ∧
      (∀ j, p ∈ E j) ∧ (∀ j, Ql (closure (E j))) ∧
      (∀ j, closure (E j) ⊆ E (j + 1)) ∧
      (⋃ j, E j) = univ ∧ ∀ j, K j ⊆ E j := by
  classical
  obtain ⟨V, hV, hVc, hVK, joc, bV6, hpV⟩ :=
    Poincare.jd0 p
  have hVmono : Monotone V := monotone_nat_of_le_succ joc
  have w7 (A : Set X) (hA : Ql A) : ∃ j, A ⊆ V j :=
    hA.elim_directed_cover V hV (by rw [bV6]; exact subset_univ _)
      hVmono.directed_le
  obtain ⟨b, hb⟩ := w7 (K 0) (hK 0)
  have hnext (j m : ℕ) : ∃ l, j + 1 ≤ l ∧
      closure (V m) ∪ K (j + 1) ⊆ V l := by
    obtain ⟨l, hl⟩ := w7 (closure (V m) ∪ K (j + 1))
      ((hVK m).union (hK (j + 1)))
    refine ⟨max l (j + 1), le_max_right _ _, ?_⟩
    exact hl.trans (hVmono (le_max_left _ _))
  choose next u8B oPu using hnext
  let a : ℕ → ℕ := fun j => Nat.rec b (fun j m => next j m) j
  have ha (j : ℕ) : j ≤ a j := by
    cases j with
    | zero => exact Nat.zero_le _
    | succ j => exact u8B j (a j)
  refine ⟨fun j => V (a j), fun j => hV (a j), fun j => hVc (a j),
    fun j => hpV (a j), fun j => hVK (a j), ?_, ?_, ?_⟩
  · intro j
    exact subset_union_left.trans (oPu j (a j))
  · apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp bV6 x
    exact ⟨j, hVmono (ha j) hj⟩
  · intro j
    cases j with
    | zero => exact hb
    | succ j => exact subset_union_right.trans (oPu j (a j))
end PoincareMT.nF
end
section
open Set Filter Metric
open scoped Topology NNReal
namespace PoincareMT.nF
theorem u9d
    {n : ℕ} {f : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hdiff : ∀ x ∈ closedBall 0 (ρ / 4), Ja ℝ f x)
    (hzero : ‖f 0‖ < ρ / 16)
    (hderiv : ∀ x ∈ closedBall 0 (ρ / 4),
      ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))‖ ≤ 1 / 4) :
    closedBall 0 (ρ / 8) ⊆ f '' closedBall 0 (ρ / 4) := by
  let E := Qa ℝ (Fin n)
  let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  have akM : ApproximatesLinearOn f L (closedBall 0 (ρ / 4)) (1 / 4) := by
    intro x hx y hy
    change ‖f x - f y - L (x - y)‖ ≤ (1 / 4 : ℝ) * ‖x - y‖
    exact Convex.norm_image_sub_le_of_norm_fderiv_le' hdiff hderiv
      (convex_closedBall (0 : E) (ρ / 4)) hy hx
  let fgE : L.NonlinearRightInverse :=
    { toFun := id
      nnnorm := 1
      bound' := fun x => by simp
      right_inv' := fun _ => rfl }
  have hsurj := akM.surjOn_closedBall_of_nonlinearRightInverse fgE
    (b := 0) (ε := ρ / 4) (by positivity) (subset_refl _)
  have aao : (((fgE.nnnorm : ℝ)⁻¹ - ((1 / 4 : ℝ≥0) : ℝ)) * (ρ / 4)) =
      3 * ρ / 16 := by
    norm_num [fgE]
    ring
  rw [aao] at hsurj
  intro y hy
  apply hsurj
  have cRs : ‖y‖ ≤ ρ / 8 := by
    simpa only [mem_closedBall, dist_zero_right] using hy
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le y (f 0)).trans (by linarith)
theorem u8M
    {n : ℕ} (f : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hdiff : ∀ᶠ k in atTop, ∀ x ∈ closedBall 0 (ρ / 4), Ja ℝ (f k) x)
    (hzero : Tendsto (fun k => f k 0) atTop (𝓝 0))
    (hderiv : Jb (fun k x => fderiv ℝ (f k) x)
      (fun _ => ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)))
      atTop (closedBall 0 (ρ / 4))) :
    ∀ᶠ k in atTop, closedBall 0 (ρ / 8) ⊆ f k '' closedBall 0 (ρ / 4) := by
  have hnorm : Tendsto (fun k => ‖f k 0‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hzero.norm
  have cQ : ∀ᶠ k in atTop, ‖f k 0‖ < ρ / 16 :=
    hnorm.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hdiff, cQ,
    Metric.tendstoUniformlyOn_iff.mp hderiv (1 / 4) (by norm_num)] with k hk h0 hD
  apply u9d hρ hk h0
  intro x hx
  rw [← dist_eq_norm, dist_comm]
  exact (hD x hx).le
end PoincareMT.nF
end
section
open scoped Manifold ContDiff Bundle Topology
open Set Filter
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qm M] [Qu M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
omit [Qf (𝓡 3) ∞ M] [Qm M] [Qu M] [T2Space M] [T3Space M] in
set_option backward.isDefEq.respectTransparency false in
private lemma ve3 {f : M → ℝ} {x : M}
    (hf : Qi (𝓡 3) 𝓘(ℝ, ℝ) f x) (hmin : IsLocalMin f x) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x = 0 := by
  have lC : IsLocalMin (f ∘ (extChartAt (𝓡 3) x).symm)
      ((extChartAt (𝓡 3) x) x) := by
    have htend : Tendsto (extChartAt (𝓡 3) x).symm
        (𝓝 ((extChartAt (𝓡 3) x) x)) (𝓝 x) := by
      simpa only [extChartAt_to_inv] using
        (continuousAt_extChartAt_symm (I := 𝓡 3) x).tendsto
    change ∀ᶠ z in 𝓝 ((extChartAt (𝓡 3) x) x),
      f ((extChartAt (𝓡 3) x).symm ((extChartAt (𝓡 3) x) x)) ≤
        f ((extChartAt (𝓡 3) x).symm z)
    simpa only [extChartAt_to_inv] using htend.eventually hmin
  rw [hf.mfderiv]
  simpa [writtenInExtChartAt, chartAt_self_eq] using lC.fderiv_eq_zero
theorem ve0 (N : nJ g) :
    N.vQ = closure N.core := by
  apply Subset.antisymm
  · intro x hx
    by_contra an3
    have hxnot : x ∉ interior N.vQ := by
      intro hxi
      exact an3 (subset_closure (N.ar6.symm ▸ hxi))
    have hxS : x ∈ N.aa4 := by
      rw [← N.aFw]
      exact (mem_frontier_iff_notMem_interior hx).mpr hxnot
    obtain ⟨U, f, hU, hxU, _, hY, hfx, hf, d, _, hd⟩ :=
      N.bdR x hxS
    have hnonneg : ∀ y ∈ U ∩ (closure N.core)ᶜ, 0 ≤ f y := by
      intro y hy
      by_contra bTc
      have hylt : f y < 0 := lt_of_not_ge bTc
      have hfcont := hf.continuousOn.continuousAt (hU.mem_nhds hy.1)
      have abH : {z | f z < 0} ∈ 𝓝 y :=
        hfcont.preimage_mem_nhds (Iio_mem_nhds hylt)
      have hyY : y ∈ interior N.vQ := by
        apply mem_interior_iff_mem_nhds.mpr
        filter_upwards [hU.mem_nhds hy.1, abH] with z hzU bLR
        exact (hY z hzU).mpr (le_of_lt bLR)
      exact hy.2 (subset_closure (N.ar6.symm ▸ hyY))
    have hmin : IsLocalMin f x := by
      filter_upwards [(hU.inter isClosed_closure.isOpen_compl).mem_nhds
        (show x ∈ U ∩ (closure N.core)ᶜ from ⟨hxU, an3⟩)] with y hy
      simpa only [hfx] using hnonneg y hy
    have hzero := ve3
      (((hf x hxU).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)) hmin
    exact hd (by simp [mvfderiv, hzero])
  · rw [N.ar6]
    exact N.aCB.isClosed.closure_interior_subset
end PoincareMT.nJ
end
section
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem btu (N : d9 g) (z : aZ × ℝ)
    (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    N.cO z ∈ N.carrier :=
  N.acj ⟨mem_univ _, hz⟩
theorem b1l (N : d9 g)
    (z : aZ × ℝ) (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    N.dD (N.cO z) = z :=
  N.aib ⟨mem_univ _, hz⟩
theorem oSd (N : d9 g) {a b : ℝ}
    (ha : -N.epsilon⁻¹ ≤ a) (hb : b ≤ N.epsilon⁻¹) :
    N.region a b = N.cO '' (univ ×ˢ Ioo a b) := by
  ext x
  constructor
  · rintro ⟨hx, hax, hxb⟩
    exact ⟨N.dD x, ⟨mem_univ _, hax, hxb⟩,
      N.aif hx⟩
  · rintro ⟨z, ⟨_, haz, hzb⟩, rfl⟩
    have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨ha.trans_lt haz, hzb.trans_le hb⟩
    exact ⟨N.btu z hz, by
      simpa only [N.b1l z hz] using And.intro haz hzb⟩
theorem aKS (N : d9 g) (a b : ℝ) : IsOpen (N.region a b) := by
  have h := continuous_snd.comp_continuousOn N.afX.continuousOn
  exact h.isOpen_inter_preimage N.rO isOpen_Ioo
theorem cIn (N : d9 g) {a b : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹) :
    Ql (N.cO '' (univ ×ˢ Icc a b)) := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply N.acz.continuousOn.mono
  intro z hz
  exact ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
theorem ctQ (N : d9 g) {a b : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹) :
    N.cO '' (univ ×ˢ Icc a b) ⊆ N.carrier := by
  rintro _ ⟨z, hz, rfl⟩
  exact N.btu z ⟨ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
end PoincareMT.d9
end
section
open Set Manifold IsManifold
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.Proofs.nF.aUz
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
private theorem faQ
    {E : Type*} [Qc E] [Qh ℝ E]
    (g : RiemannianMetric 3 M) {f : E → M} {x : E}
    (hf : Qt 𝓘(ℝ, E) (𝓡 3) ∞ f x) (v w : E) :
    Qo ℝ ∞ (fun y => g.inner (f y)
      (mfderiv 𝓘(ℝ, E) (𝓡 3) f y v)
      (mfderiv 𝓘(ℝ, E) (𝓡 3) f y w)) x := by
  have hg := (g.contMDiff (f x)).comp x hf
  have h := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    (RiemannianMetric.ceO hf v)
    (RiemannianMetric.ceO hf w)
  apply contMDiffAt_iff_contDiffAt.mp
  simpa using (Bundle.contMDiffAt_totalSpace.mp h).2
theorem vff
    (g : RiemannianMetric 3 M) {epsilon : ℝ} {f : e8 → M}
    (hf : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹)) :
    akJ epsilon (oP g f) := by
  intro q a b p hp
  let c := chartAt (Qa ℝ (Fin 2)) q
  let h : n6 → e8 := Prod.map c.symm id
  have hcs : Qt (𝓡 2) (𝓡 2) ∞ c.symm p.1 :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas q) hp.1
  have hh : Qt 𝓘(ℝ, n6)
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ h p := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hcs.prodMap (contMDiffAt_id (I := 𝓘(ℝ, ℝ)) (x := p.2))
  have hf' : Qt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f (h p) :=
    hf.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hp.2⟩)
  have hs := faQ g (hf'.comp p hh)
    (oK a) (oK b)
  have heq : (fun y => g.inner ((f ∘ h) y)
      (mfderiv 𝓘(ℝ, n6) (𝓡 3) (f ∘ h) y
        (oK a))
      (mfderiv 𝓘(ℝ, n6) (𝓡 3) (f ∘ h) y
        (oK b))) =ᶠ[𝓝 p]
      (fun y => vh (oP g f) c y a b) := by
    filter_upwards [(c.open_target.prod isOpen_Ioo).mem_nhds hp] with y hy
    have hcy : Qt (𝓡 2) (𝓡 2) ∞ c.symm y.1 :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas q) hy.1
    have hhy : Qt 𝓘(ℝ, n6)
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ h y := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hcy.prodMap (contMDiffAt_id (I := 𝓘(ℝ, ℝ)) (x := y.2))
    have hfy := hf.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds (show h y ∈
        univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ from ⟨mem_univ _, hy.2⟩))
    rw [mfderiv_comp y (hfy.mdifferentiableAt (by simp))
      (hhy.mdifferentiableAt (by simp))]
    have hderiv : mfderiv 𝓘(ℝ, n6)
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) h y =
        (mfderiv (𝓡 2) (𝓡 2) c.symm y.1).prodMap
          (ContinuousLinearMap.id ℝ ℝ) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      dsimp only [h]
      rw [mfderiv_prodMap (hcy.mdifferentiableAt (by simp)) mdifferentiableAt_id,
        mfderiv_id]
      rfl
    rw [hderiv]
    rfl
  exact (hs.congr_of_eventuallyEq heq.symm).contDiffWithinAt
end PoincareMT.Proofs.nF.aUz
end
section
open scoped Manifold ContDiff Bundle BigOperators InnerProductSpace
namespace PoincareMT.Proofs.nF.aUz
local instance : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem aLa (q : aZ) :
    chartAt (Qa ℝ (Fin 2)) q q = 0 := by
  change stereographic' 2 (-q) q = 0
  dsimp [stereographic']
  simp only [EmbeddingLike.map_eq_zero_iff]
  exact stereographic_neg_apply q
theorem loi (q : aZ)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
    inner ℝ
      (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) (c.symm (c q))
        (mfderiv (𝓡 2) (𝓡 2) c.symm (c q) v))
      (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) (c.symm (c q))
        (mfderiv (𝓡 2) (𝓡 2) c.symm (c q) w)) = inner ℝ v w := by
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-q))).repr
  have hc : c q = 0 := aLa q
  have hderiv : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) => (c.symm x).1)
      ((ℝ ∙ (↑(-q) : EuclideanSpace ℝ (Fin 3)))ᗮ.subtypeL.comp
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap) 0 := by
    have h := hasFDerivAt_stereoInvFunAux_comp_coe
      (↑(-q) : EuclideanSpace ℝ (Fin 3))
    have hzero : U.symm 0 = 0 := map_zero _
    rw [← hzero] at h
    exact h.comp 0 U.symm.toContinuousLinearEquiv.hasFDerivAt
  have htarget : c q ∈ c.target := c.map_source (mem_chart_source _ q)
  have hsymm : MDifferentiableAt (𝓡 2) (𝓡 2) c.symm (c q) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ q) htarget
  have hcoe : MDifferentiableAt (𝓡 2) (𝓡 3)
      (fun x : aZ => x.1) (c.symm (c q)) :=
    (contMDiff_coe_sphere (c.symm (c q))).mdifferentiableAt one_ne_zero
  have hcomp :
      (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) (c.symm (c q))).comp
        (mfderiv (𝓡 2) (𝓡 2) c.symm (c q)) =
      (ℝ ∙ (↑(-q) : EuclideanSpace ℝ (Fin 3)))ᗮ.subtypeL.comp
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [← mfderiv_comp (c q) hcoe hsymm, mfderiv_eq_fderiv, hc]
    exact hderiv.fderiv
  change inner ℝ
    (((mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) (c.symm (c q))).comp
      (mfderiv (𝓡 2) (𝓡 2) c.symm (c q))) v)
    (((mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) (c.symm (c q))).comp
      (mfderiv (𝓡 2) (𝓡 2) c.symm (c q))) w) = _
  rw [hcomp]
  exact U.symm.inner_map_map v w
def a6L (u : ℝ) : Fin 3 → ℝ :=
  ![2 * (1 - u), 2 * (1 - u), 1]
theorem vfy (u : ℝ) (z : e8) :
    ab6 u (chartAt (Qa ℝ (Fin 2)) z.1)
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) =
      Matrix.diagonal (a6L u) := by
  ext a b
  dsimp [ab6, vh, ada]
  rw [loi]
  fin_cases a <;> fin_cases b <;>
    simp [oK, a6L, Matrix.diagonal,
      EuclideanSpace.inner_single_left]
theorem jCE {u : ℝ} (hu : u < 1) (a : Fin 3) :
    0 < a6L u a := by
  fin_cases a <;> simp [a6L] <;> linarith
theorem vfo {u : ℝ} (hu : u < 1)
    (z : e8) :
    (ab6 u (chartAt (Qa ℝ (Fin 2)) z.1)
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2))⁻¹ =
      Matrix.diagonal (fun a => (a6L u a)⁻¹) := by
  rw [vfy]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst b
    simp [Matrix.diagonal, ne_of_gt (jCE hu a)]
  · simp [Matrix.diagonal, hab]
end PoincareMT.Proofs.nF.aUz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Poincare.Geometry.avP.Operator
open scoped Manifold ContDiff Bundle BigOperators Matrix
universe u
namespace PoincareMT.aO
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem vfO
    (D : aO g) (hD : D.adt) (x : M)
    (u v : Qe (𝓡 3) x) :
    D.a1j x * M04.aj1 g x u v ≤
      D.jW x u v u v := by
  classical
  let : Bundle.RiemannianBundle (Qe (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qe (𝓡 3) x) = 3 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 3)), finrank_euclideanSpace]
    simp
  let b := (g.orthonormalBasis x).reindex (finCongr hdim)
  obtain ⟨A, hA⟩ := hD.1.1 x
  have heq (a b c d : Qe (𝓡 3) x) :
      A ![a, b, c, d] = D.jW x a b c d := (hA ![a, b, c, d]).symm
  have fO : ∀ a b c d, A ![a, b, c, d] = -A ![b, a, c, d] := by
    intro a b c d
    rw [heq, heq, (hD.2.2.2.1 x a b c d).2.1,
      (hD.2.2.2.1 x c d a b).1, (hD.2.2.2.1 x c d b a).2.1]
  have hlast : ∀ a b c d, A ![a, b, c, d] = -A ![a, b, d, c] := by
    intro a b c d
    simpa only [heq] using (hD.2.2.2.1 x a b c d).1
  let R := fun i j k l => D.jW x (b i) (b j) (b k) (b l)
  let T := bBQ R
  have hT : T.IsSymmetric := eHy R
    (fun i j k l => (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).2.1)
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  let w : Qa ℝ (Fin 3) := WithLp.toLp 2 (crossProduct (b.repr u) (b.repr v))
  have azW (a c : Qe (𝓡 3) x) :
      dotProduct (b.repr a) (b.repr c) = g.inner x a c := by
    change dotProduct (b.repr a) (b.repr c) = inner ℝ a c
    rw [← b.repr.inner_map_map a c, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm]
  have acN : ‖w‖ ^ 2 = M04.aj1 g x u v := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change dotProduct (crossProduct (b.repr u) (b.repr v))
      (crossProduct (b.repr u) (b.repr v)) = _
    rw [cross_dot_cross, azW, azW, azW, azW, g.symm x v u]
    simp only [M04.aj1, pow_two]
  have adH : D.jW x u v u v = inner ℝ w (T w) := by
    simpa only [heq] using nO1 A b fO hlast u v
  have asM : D.a1j x = hT.eigenvalues hn 2 :=
    D.jCI hD x b
  rw [asM, ← acN, adH, Poincare.lom hT hn]
  calc
    hT.eigenvalues hn 2 * ‖w‖ ^ 2 =
        ∑ i, hT.eigenvalues hn 2 * (inner ℝ (hT.eigenvectorBasis hn i) w) ^ 2 := by
      rw [← Finset.mul_sum, (hT.eigenvectorBasis hn).sum_sq_inner_right w]
    _ ≤ ∑ i, hT.eigenvalues hn i * (inner ℝ (hT.eigenvectorBasis hn i) w) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right
        (hT.eigenvalues_antitone hn (by omega)) (sq_nonneg _)
theorem oSv
    (D : aO g) (hD : D.adt) (x : M)
    (u v : Qe (𝓡 3) x) :
    -(D.agn x) * M04.aj1 g x u v ≤
      D.jW x u v u v := by
  let : Bundle.RiemannianBundle (Qe (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have acN : 0 ≤ M04.aj1 g x u v := by
    have h := real_inner_mul_inner_self_le u v
    change g.inner x u v * g.inner x u v ≤ g.inner x u u * g.inner x v v at h
    exact sub_nonneg.mpr (by simpa only [pow_two] using h)
  have abH : -(D.agn x) ≤ D.a1j x := by
    unfold agn
    linarith [le_max_left (-D.a1j x) 0]
  exact (mul_le_mul_of_nonneg_right abH acN).trans
    (D.vfO hD x u v)
end PoincareMT.aO
end
section
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
universe u v w
namespace Diffeomorph
variable {E : Type u} [Qc E] [Qh ℝ E]
  [CompleteSpace E]
  {H : Type v} [Qb H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {K : Type w} [Qb K] [Qd H K]
  [Qf I ∞ K]
theorem iew
    (A : Qx I I K K ∞) (F : K × ℝ → ℝ)
    (hF : Qs (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F)
    (hpos : ∀ q : K, ∀ s : ℝ,
      0 < deriv (fun r : ℝ => F (q, r)) s)
    (hsurj : ∀ q : K, Function.Surjective (fun s : ℝ => F (q, s))) :
    ∃ D : Qx (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (K × ℝ) (K × ℝ) ∞,
      (∀ z : K × ℝ, D z = (A z.1, F z)) ∧
      (∀ z : K × ℝ,
        (D.symm z).1 = A.symm z.1 ∧ F (D.symm z) = z.2) := by
  classical
  have hmono (q : K) : Jf (fun s : ℝ => F (q, s)) :=
    strictMono_of_deriv_pos (hpos q)
  let G : K × ℝ → K × ℝ := fun z => (A z.1, F z)
  have bqU : Injective G := by
    rintro ⟨q, s⟩ ⟨q', s'⟩ heq
    have hq : q = q' := A.injective (congrArg Prod.fst heq)
    subst q'
    have hs : s = s' := (hmono q).injective (congrArg Prod.snd heq)
    subst s'
    rfl
  have vcC : Surjective G := by
    rintro ⟨p, t⟩
    obtain ⟨s, hs⟩ := hsurj (A.symm p) t
    refine ⟨(A.symm p, s), ?_⟩
    simp [G, hs]
  let e : (K × ℝ) ≃ (K × ℝ) := Equiv.ofBijective G ⟨bqU, vcC⟩
  have oRk (y : K × ℝ) : (e.symm y).1 = A.symm y.1 := by
    have hy := congrArg Prod.fst (e.apply_symm_apply y)
    change A (e.symm y).1 = y.1 at hy
    apply A.injective
    simpa using hy
  have oRl (y : K × ℝ) : F (e.symm y) = y.2 := by
    exact congrArg Prod.snd (e.apply_symm_apply y)
  have yI : Qs (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ e :=
    (A.contMDiff.comp contMDiff_fst).prodMk hF
  have yQ : Qs (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ e.symm := by
    intro y
    let q₀ : K := A.symm y.1
    let s₀ : ℝ := (e.symm y).2
    have ckZ : e.symm y = (q₀, s₀) := Prod.ext (oRk y) rfl
    have hzero : F (q₀, s₀) = y.2 := by
      rw [← ckZ]
      exact oRl y
    let c : PartialEquiv K E := extChartAt I q₀
    let x₀ : E := c q₀
    have bmz : q₀ ∈ c.source := mem_extChartAt_source q₀
    have bW4 : x₀ ∈ c.target := mem_extChartAt_target q₀
    have dbg : c.symm x₀ = q₀ := c.left_inv bmz
    have vcD : Qt 𝓘(ℝ, E) I ∞ c.symm x₀ :=
      (contMDiffOn_extChartAt_symm (I := I) (n := ∞) q₀ x₀ bW4).contMDiffAt
        ((isOpen_extChartAt_target (I := I) q₀).mem_nhds bW4)
    let u₀ : (E × ℝ) × ℝ := ((x₀, y.2), s₀)
    let dQ : (E × ℝ) × ℝ → ℝ := fun z => F (c.symm z.1.1, z.2) - z.1.2
    have hx : Qt 𝓘(ℝ, (E × ℝ) × ℝ) 𝓘(ℝ, E) ∞
        (fun z : (E × ℝ) × ℝ => z.1.1) u₀ :=
      (contDiff_fst.fst : Qp ℝ ∞
        (fun z : (E × ℝ) × ℝ => z.1.1)).contMDiff.contMDiffAt
    have hs : Qt 𝓘(ℝ, (E × ℝ) × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun z : (E × ℝ) × ℝ => z.2) u₀ :=
      contDiff_snd.contMDiff.contMDiffAt
    have ht : Qt 𝓘(ℝ, (E × ℝ) × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun z : (E × ℝ) × ℝ => z.1.2) u₀ :=
      (contDiff_fst.snd : Qp ℝ ∞
        (fun z : (E × ℝ) × ℝ => z.1.2)).contMDiff.contMDiffAt
    have aaV : Qo ℝ ∞ dQ u₀ :=
      (hF.contMDiffAt.comp u₀ ((vcD.comp u₀ hx).prodMk hs)).contDiffAt.sub ht.contDiffAt
    let d : ℝ := deriv (fun s : ℝ => F (q₀, s)) s₀
    have hd : d ≠ 0 := ne_of_gt (hpos q₀ s₀)
    let L : ℝ →L[ℝ] ℝ :=
      fderiv ℝ dQ u₀ ∘L ContinuousLinearMap.inr ℝ (E × ℝ) ℝ
    have ie8 : L 1 = d := by
      have hcomp := (aaV.differentiableAt (by simp)).hasFDerivAt.comp s₀
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (x₀, y.2) s₀)
      have hcomp' := hcomp.hasDerivAt
      change HasDerivAt (fun s : ℝ => dQ ((x₀, y.2), s)) (L 1) s₀ at hcomp'
      have hscalar : Qr (fun s : ℝ => F (q₀, s) - y.2) d s₀ :=
        (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.sub_const y.2
      have ic3 : Qr (fun s : ℝ => F (q₀, s) - y.2) (L 1) s₀ := by
        simpa only [dQ, dbg] using hcomp'
      exact ic3.unique hscalar
    have oRm (v : ℝ) : L v = d * v := by
      calc
        L v = v * L 1 := by simpa using L.map_smul v (1 : ℝ)
        _ = d * v := by rw [ie8, mul_comm]
    let fgE : ℝ →L[ℝ] ℝ := d⁻¹ • ContinuousLinearMap.id ℝ ℝ
    have vcE : L ∘L fgE = ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro v
      simp [fgE, oRm, hd]
    have vcF : fgE ∘L L = ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro v
      simp [fgE, oRm, hd]
    have hLI : L.IsInvertible :=
      ContinuousLinearMap.IsInvertible.of_inverse vcE vcF
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    let psi : E × ℝ → ℝ := aaV.implicitFunction hn hLI
    have aad : Qo ℝ ∞ psi (x₀, y.2) :=
      aaV.contDiffAt_implicitFunction hn hLI
    let P : K × ℝ → E × ℝ := fun z => (c (A.symm z.1), z.2)
    have hA : Qt (I.prod 𝓘(ℝ, ℝ)) I ∞
        (fun z : K × ℝ => A.symm z.1) y :=
      A.symm.contMDiffAt.comp y contMDiffAt_fst
    have hc : Qt I 𝓘(ℝ, E) ∞ c q₀ :=
      contMDiffAt_extChartAt
    have hP : Qt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) ∞ P y :=
      (hc.comp y hA).prodMk_space contMDiffAt_snd
    let B : K × ℝ → K × ℝ := fun z => (A.symm z.1, psi (P z))
    have hB : Qt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ B y :=
      hA.prodMk (aad.contMDiffAt.comp y hP)
    have heq : ∀ᶠ z in 𝓝 y, G (B z) = z := by
      have hsource : ∀ᶠ z in 𝓝 y, A.symm z.1 ∈ c.source :=
        hA.continuousAt.eventually
          ((isOpen_extChartAt_source (I := I) q₀).mem_nhds bmz)
      have bVO : ∀ᶠ z in 𝓝 y, dQ (P z, psi (P z)) = dQ u₀ :=
        hP.continuousAt.eventually (aaV.eventually_apply_implicitFunction hn hLI)
      filter_upwards [hsource, bVO] with z hz hzeq
      apply Prod.ext
      · simp [G, B]
      · change F (A.symm z.1, psi (P z)) = z.2
        have hlocal : F (c.symm (c (A.symm z.1)), psi (P z)) - z.2 = 0 := by
          simpa only [dQ, u₀, P, dbg, hzero, sub_self] using hzeq
        rw [c.left_inv hz] at hlocal
        exact sub_eq_zero.mp hlocal
    have hagree : e.symm =ᶠ[𝓝 y] B := by
      filter_upwards [heq] with z hz
      apply e.injective
      exact (e.apply_symm_apply z).trans hz.symm
    exact hB.congr_of_eventuallyEq hagree
  refine ⟨{ toEquiv := e, contMDiff_toFun := yI, contMDiff_invFun := yQ },
    fun _ => rfl, ?_⟩
  intro z
  exact ⟨oRk z, oRl z⟩
end Diffeomorph
end
end
section
open Set
theorem bW2
    {K : Type*} [Qb K] [Qy K]
    {f g : K → ℝ} (hf : Qw f) (hg : Qw g) (hlt : ∀ q, f q < g q) :
    IsConnected {z : K × ℝ | f z.1 < z.2 ∧ z.2 < g z.1} := by
  let F : K × ℝ → K × ℝ := fun z => (z.1, f z.1 + z.2 * (g z.1 - f z.1))
  have hF : Qw F :=
    continuous_fst.prodMk ((hf.comp continuous_fst).add
      (continuous_snd.mul ((hg.comp continuous_fst).sub (hf.comp continuous_fst))))
  have himage : F '' (univ ×ˢ Ioo (0 : ℝ) 1) =
      {z : K × ℝ | f z.1 < z.2 ∧ z.2 < g z.1} := by
    apply Subset.antisymm
    · rintro _ ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      change f q < f q + t * (g q - f q) ∧ f q + t * (g q - f q) < g q
      have oT : 0 < g q - f q := sub_pos.mpr (hlt q)
      constructor
      · linarith [mul_pos ht.1 oT]
      · nlinarith [mul_pos (sub_pos.mpr ht.2) oT]
    · rintro ⟨q, s⟩ ⟨hlo, hhi⟩
      have oT : 0 < g q - f q := sub_pos.mpr (hlt q)
      refine ⟨(q, (s - f q) / (g q - f q)), ⟨mem_univ _, ?_⟩, ?_⟩
      · exact ⟨div_pos (sub_pos.mpr hlo) oT,
          (div_lt_one oT).mpr (by linarith)⟩
      · apply Prod.ext
        · rfl
        · change f q + (s - f q) / (g q - f q) * (g q - f q) = s
          rw [div_mul_cancel₀ _ oT.ne']
          ring
  rw [← himage]
  exact ((isConnected_univ : IsConnected (univ : Set K)).prod
    (isConnected_Ioo (show (0 : ℝ) < 1 by norm_num))).image F hF.continuousOn
namespace OpenPartialHomeomorph
end OpenPartialHomeomorph
end
section
open Set
open scoped Manifold ContDiff
namespace OpenPartialHomeomorph
theorem oRi
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {K : Type*} [TopologicalSpace K] [ChartedSpace H K]
    [PreconnectedSpace K]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    (e f : OpenPartialHomeomorph (K × ℝ) M) (A : K ≃ₜ K)
    {a b : ℝ} (hab : a < b)
    (hsource : univ ×ˢ Icc a b ⊆ e.source)
    (htarget : MapsTo e (univ ×ˢ Icc a b) f.target)
    (fO : ∀ z : K × ℝ, z.2 ∈ Icc a b →
      (f.symm (e z)).1 = A z.1)
    (he : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) J ∞ e e.source)
    (hei : ContMDiffOn J (I.prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target)
    (hf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) J ∞ f f.source)
    (hfi : ContMDiffOn J (I.prod 𝓘(ℝ, ℝ)) ∞ f.symm f.target) :
    let h : K × ℝ → ℝ := fun z => (f.symm (e z)).2
    let T := (e.restr (univ ×ˢ Ioo a b)).trans f.symm
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ q : K, StrictMonoOn (fun s => σ * h (q, s)) (Icc a b)) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun q : K => h (q, a)) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun q : K => h (q, b)) ∧
      T.source = univ ×ˢ Ioo a b ∧
      T.target = {z : K × ℝ |
        σ * h (A.symm z.1, a) < σ * z.2 ∧
          σ * z.2 < σ * h (A.symm z.1, b)} ∧
      T.target ⊆ f.source ∧
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ T T.source ∧
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ T.symm T.target ∧
      (∀ z ∈ T.source,
        T z = (A z.1, h z) ∧ f (T z) = e z) ∧
      (∀ z ∈ T.target,
        T.symm z = e.symm (f z) ∧
          (T.symm z).1 = A.symm z.1 ∧ e (T.symm z) = f z) := by
  let h : K × ℝ → ℝ := fun z => (f.symm (e z)).2
  let T := (e.restr (univ ×ˢ Ioo a b)).trans f.symm
  have hclosed {z : K × ℝ} (hz : z ∈ univ ×ˢ Ioo a b) :
      z ∈ univ ×ˢ Icc a b := ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
  have bdQ : T.source = univ ×ˢ Ioo a b := by
    dsimp only [T]
    rw [trans_source, e.restr_source' _ (isOpen_univ.prod isOpen_Ioo), symm_source]
    ext z
    change ((z ∈ e.source ∧ z ∈ univ ×ˢ Ioo a b) ∧ e z ∈ f.target) ↔
      z ∈ univ ×ˢ Ioo a b
    constructor
    · exact fun hz => hz.1.2
    · intro hz
      exact ⟨⟨hsource (hclosed hz), hz⟩, htarget (hclosed hz)⟩
  have cAK {z : K × ℝ} (hz : z ∈ T.source) : z ∈ univ ×ˢ Icc a b :=
    hclosed (bdQ ▸ hz)
  have jCn (z : K × ℝ) (hz : z ∈ T.target) :
      z ∈ f.source ∧ f z ∈ e.target := by
    change z ∈ f.source ∧ f z ∈ (e.restr (univ ×ˢ Ioo a b)).target at hz
    exact ⟨hz.1, hz.2.1⟩
  have bTd (z : K × ℝ) (hz : z.2 ∈ Icc a b) : T z = (A z.1, h z) :=
    Prod.ext (fO z hz) rfl
  have sO (t : ℝ) (ht : t ∈ Icc a b) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun q : K => h (q, t)) := by
    have hp : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q : K => (q, t)) :=
      contMDiff_id.prodMk contMDiff_const
    have heq : ContMDiff I J ∞ (fun q : K => e (q, t)) :=
      he.comp_contMDiff hp (fun q => hsource ⟨mem_univ q, ht⟩)
    have jU : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : K => f.symm (e (q, t))) :=
      hfi.comp_contMDiff heq (fun q => htarget ⟨mem_univ q, ht⟩)
    exact contMDiff_snd.comp jU
  have hcont (q : K) : ContinuousOn (fun t : ℝ => h (q, t)) (Icc a b) := by
    have hp : Continuous (fun t : ℝ => (q, t)) := continuous_const.prodMk continuous_id
    have heq : ContinuousOn (fun t : ℝ => e (q, t)) (Icc a b) :=
      e.continuousOn.comp hp.continuousOn (fun _ ht => hsource ⟨mem_univ q, ht⟩)
    exact (f.symm.continuousOn.comp heq
      (fun _ ht => htarget ⟨mem_univ q, ht⟩)).snd
  have hinj (q : K) : InjOn (fun t : ℝ => h (q, t)) (Icc a b) := by
    intro s hs t ht hst
    have hp : f.symm (e (q, s)) = f.symm (e (q, t)) :=
      Prod.ext ((fO (q, s) hs).trans (fO (q, t) ht).symm) hst
    have heq := congrArg f hp
    rw [f.right_inv (htarget ⟨mem_univ q, hs⟩),
      f.right_inv (htarget ⟨mem_univ q, ht⟩)] at heq
    exact congrArg Prod.snd (e.injOn (hsource ⟨mem_univ q, hs⟩)
      (hsource ⟨mem_univ q, ht⟩) heq)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  let d : K → ℝ := fun q => h (q, b) - h (q, a)
  have hd : Continuous d := (sO b hb).continuous.sub (sO a ha).continuous
  have b5n (q : K) (_ : q ∈ (univ : Set K)) : d q ≠ 0 := by
    intro hz
    have heq : h (q, a) = h (q, b) := (sub_eq_zero.mp hz).symm
    exact hab.ne (hinj q ha hb heq)
  have hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ q : K, σ * h (q, a) < σ * h (q, b) := by
    rcases isPreconnected_univ.mapsTo_Ioi_or_Iio hd.continuousOn b5n with hpos | hneg
    · refine ⟨1, Or.inl rfl, ?_⟩
      intro q
      have hq : 0 < h (q, b) - h (q, a) := hpos (mem_univ q)
      simpa only [one_mul] using sub_pos.mp hq
    · refine ⟨-1, Or.inr rfl, ?_⟩
      intro q
      have hq : h (q, b) - h (q, a) < 0 := hneg (mem_univ q)
      simpa only [neg_one_mul] using neg_lt_neg (sub_neg.mp hq)
  obtain ⟨σ, hσ, j6⟩ := hsign
  have dPy : σ ≠ 0 := by
    rcases hσ with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  have oRp (q : K) :
      ContinuousOn (fun s => σ * h (q, s)) (Icc a b) :=
    continuousOn_const.mul (hcont q)
  have hmono (q : K) : StrictMonoOn (fun s => σ * h (q, s)) (Icc a b) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc hab.le (j6 q).le (oRp q)
      (fun _ hs _ ht hst => hinj q hs ht (mul_left_cancel₀ dPy hst))
  have dRu : T.target = {z : K × ℝ |
      σ * h (A.symm z.1, a) < σ * z.2 ∧
        σ * z.2 < σ * h (A.symm z.1, b)} := by
    rw [← T.image_source_eq_target]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have fHQ : w.2 ∈ Ioo a b := (bdQ ▸ hw).2
      have lnG : w.2 ∈ Icc a b := ⟨fHQ.1.le, fHQ.2.le⟩
      change σ * h (A.symm (T w).1, a) < σ * (T w).2 ∧
        σ * (T w).2 < σ * h (A.symm (T w).1, b)
      rw [bTd w lnG]
      simp only [A.symm_apply_apply]
      exact ⟨hmono w.1 ha lnG fHQ.1, hmono w.1 lnG hb fHQ.2⟩
    · intro hz
      change σ * h (A.symm z.1, a) < σ * z.2 ∧
        σ * z.2 < σ * h (A.symm z.1, b) at hz
      let q := A.symm z.1
      have himage := (oRp q).image_Ioo_of_strictMonoOn hab.le (hmono q)
      have bIw : σ * z.2 ∈ (fun s => σ * h (q, s)) '' Ioo a b := by
        rw [himage]
        exact hz
      obtain ⟨s, hs, heq⟩ := bIw
      refine ⟨(q, s), ?_, ?_⟩
      · rw [bdQ]
        exact ⟨mem_univ q, hs⟩
      · rw [bTd (q, s) ⟨hs.1.le, hs.2.le⟩]
        apply Prod.ext
        · exact A.apply_symm_apply z.1
        · exact mul_left_cancel₀ dPy heq
  have hTs : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ T T.source :=
    hfi.comp (he.mono (fun _ hz => hsource (cAK hz)))
      (fun _ hz => htarget (cAK hz))
  have vcM : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ T.symm T.target :=
    hei.comp (hf.mono (fun z hz => (jCn z hz).1))
      (fun z hz => (jCn z hz).2)
  refine ⟨σ, hσ, hmono, sO a ha, sO b hb, bdQ, dRu,
    (fun z hz => (jCn z hz).1), hTs, vcM, ?_, ?_⟩
  · intro z hz
    exact ⟨bTd z (cAK hz).2, f.right_inv (htarget (cAK hz))⟩
  · intro z hz
    refine ⟨rfl, ?_, ?_⟩
    · have hw : (T.symm z).2 ∈ Icc a b := (cAK (T.map_target hz)).2
      have hbase : A (T.symm z).1 = z.1 := by
        have heq := T.right_inv hz
        rw [bTd (T.symm z) hw] at heq
        exact congrArg Prod.fst heq
      calc
        (T.symm z).1 = A.symm (A (T.symm z).1) := (A.symm_apply_apply _).symm
        _ = A.symm z.1 := congrArg A.symm hbase
    · exact e.right_inv (jCn z hz).2
end OpenPartialHomeomorph
end
section
open Set Topology
namespace Poincare.Topology
variable {X : Type*} [Qb X] [Jc X]
theorem ieY {S : Set X} (hS : IsClosed S)
    (a : X) :
    closure (connectedComponentIn Sᶜ a) ⊆ connectedComponentIn Sᶜ a ∪ S := by
  intro x hx
  by_cases hxS : x ∈ S
  · exact Or.inr hxS
  · left
    obtain ⟨y, hyC, hyA⟩ := mem_closure_iff.mp hx
      (connectedComponentIn Sᶜ x) hS.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hxS)
    rw [connectedComponentIn_eq hyA, ← connectedComponentIn_eq hyC]
    exact mem_connectedComponentIn hxS
theorem jB7
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y]
    [T2Space X] {r : ℝ} (hr : 0 < r) {U : Set X} (hU : IsOpen U)
    (e : (Y × Ioo (-r) r) ≃ₜ U) {a b : X}
    (ha : a ∉ range (fun y : Y => (e (y, ⟨0, neg_lt_zero.mpr hr, hr⟩) : X)))
    (hb : b ∉ range (fun y : Y => (e (y, ⟨0, neg_lt_zero.mpr hr, hr⟩) : X)))
    (hne : connectedComponentIn
      (range (fun y : Y => (e (y, ⟨0, neg_lt_zero.mpr hr, hr⟩) : X)))ᶜ a ≠
      connectedComponentIn
        (range (fun y : Y => (e (y, ⟨0, neg_lt_zero.mpr hr, hr⟩) : X)))ᶜ b)
    (cW : range (fun y : Y => (e (y, ⟨0, neg_lt_zero.mpr hr, hr⟩) : X)) ⊆
      frontier (connectedComponentIn
        (range (fun y : Y => (e (y, ⟨0, neg_lt_zero.mpr hr, hr⟩) : X)))ᶜ a) ∩
      frontier (connectedComponentIn
        (range (fun y : Y => (e (y, ⟨0, neg_lt_zero.mpr hr, hr⟩) : X)))ᶜ b)) :
    let S := range (fun y : Y => (e (y, ⟨0, neg_lt_zero.mpr hr, hr⟩) : X))
    let A := connectedComponentIn Sᶜ a
    let B := connectedComponentIn Sᶜ b
    frontier A = S ∧ frontier B = S ∧ IsClopen (A ∪ S ∪ B) ∧
      IsConnected (A ∪ S ∪ B) ∧ A ∪ S ∪ B = connectedComponent a := by
  let S := range (fun y : Y => (e (y, ⟨0, neg_lt_zero.mpr hr, hr⟩) : X))
  let A := connectedComponentIn Sᶜ a
  let B := connectedComponentIn Sᶜ b
  let L := (fun z => (e z : X)) '' {z | (z.2 : ℝ) < 0}
  let R := (fun z => (e z : X)) '' {z | 0 < (z.2 : ℝ)}
  change a ∉ S at ha
  change b ∉ S at hb
  change A ≠ B at hne
  change S ⊆ frontier A ∩ frontier B at cW
  change frontier A = S ∧ frontier B = S ∧ IsClopen (A ∪ S ∪ B) ∧
    IsConnected (A ∪ S ∪ B) ∧ A ∪ S ∪ B = connectedComponent a
  have hS : IsClosed S := (isCompact_range
    (continuous_subtype_val.comp (e.continuous.comp
      (continuous_id.prodMk continuous_const)))).isClosed
  have hA : IsOpen A := hS.isOpen_compl.connectedComponentIn
  have hB : IsOpen B := hS.isOpen_compl.connectedComponentIn
  have hAc : IsConnected A := isConnected_connectedComponentIn_iff.mpr ha
  have hBc : IsConnected B := isConnected_connectedComponentIn_iff.mpr hb
  have hAS : A ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hBS : B ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hdis : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hxA hxB
    exact hne ((connectedComponentIn_eq hxA).trans (connectedComponentIn_eq hxB).symm)
  have hLc : IsConnected L := gxY hr e
  have hRc : IsConnected R := gxZ hr e
  have hLS : L ⊆ Sᶜ := by
    rintro x ⟨z, hz, rfl⟩ ⟨y, hy⟩
    have he := e.injective (Subtype.ext hy)
    have ht := congrArg (fun w : Y × Ioo (-r) r => (w.2 : ℝ)) he
    exact (ne_of_lt hz) ht.symm
  have hRS : R ⊆ Sᶜ := by
    rintro x ⟨z, hz, rfl⟩ ⟨y, hy⟩
    have he := e.injective (Subtype.ext hy)
    have ht := congrArg (fun w : Y × Ioo (-r) r => (w.2 : ℝ)) he
    exact (ne_of_gt hz) ht.symm
  have hSU : S ⊆ U := by rintro x ⟨y, rfl⟩; exact (e _).property
  have hUcover : U ⊆ L ∪ S ∪ R := by
    intro x hx
    obtain ⟨z, hz⟩ := e.surjective ⟨x, hx⟩
    have hzx := congrArg Subtype.val hz
    rcases lt_trichotomy (z.2 : ℝ) 0 with ht | ht | ht
    · exact Or.inl (Or.inl ⟨z, ht, hzx⟩)
    · left; right
      refine ⟨z.1, ?_⟩
      have he : (z.1, (⟨0, neg_lt_zero.mpr hr, hr⟩ : Ioo (-r) r)) = z :=
        Prod.ext rfl (Subtype.ext ht.symm)
      simpa only [he] using hzx
    · exact Or.inr ⟨z, ht, hzx⟩
  have nZ (c : X) (hSc : S ⊆ frontier (connectedComponentIn Sᶜ c)) :
      (L ∩ connectedComponentIn Sᶜ c).Nonempty ∨
        (R ∩ connectedComponentIn Sᶜ c).Nonempty := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    let x : X := e (y, ⟨0, neg_lt_zero.mpr hr, hr⟩)
    have hxS : x ∈ S := ⟨y, rfl⟩
    obtain ⟨z, hzU, hzC⟩ := mem_closure_iff.mp (hSc hxS).1 U hU (hSU hxS)
    rcases hUcover hzU with (hzL | hzS) | hzR
    · exact Or.inl ⟨z, hzL, hzC⟩
    · exact False.elim ((connectedComponentIn_subset Sᶜ c hzC) hzS)
    · exact Or.inr ⟨z, hzR, hzC⟩
  have kH (c : X) {V : Set X} (hc : IsPreconnected V) (hs : V ⊆ Sᶜ)
      (hi : (V ∩ connectedComponentIn Sᶜ c).Nonempty) :
      V ⊆ connectedComponentIn Sᶜ c := by
    obtain ⟨x, hxV, hxC⟩ := hi
    rw [connectedComponentIn_eq hxC]
    exact hc.subset_connectedComponentIn hxV hs
  have vcH : L ⊆ A ∨ R ⊆ A :=
    (nZ a (fun x hx => (cW hx).1)).imp
      (kH a hLc.isPreconnected hLS) (kH a hRc.isPreconnected hRS)
  have vcI : L ⊆ B ∨ R ⊆ B :=
    (nZ b (fun x hx => (cW hx).2)).imp
      (kH b hLc.isPreconnected hLS) (kH b hRc.isPreconnected hRS)
  have hUW : U ⊆ A ∪ S ∪ B := by
    rcases vcH with hLA | hRA <;> rcases vcI with hLB | hRB
    · obtain ⟨x, hx⟩ := hLc.nonempty
      exact False.elim (Set.disjoint_left.mp hdis (hLA hx) (hLB hx))
    · intro x hx
      rcases hUcover hx with (h | h) | h
      · exact Or.inl (Or.inl (hLA h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (hRB h)
    · intro x hx
      rcases hUcover hx with (h | h) | h
      · exact Or.inr (hLB h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (hRA h))
    · obtain ⟨x, hx⟩ := hRc.nonempty
      exact False.elim (Set.disjoint_left.mp hdis (hRA hx) (hRB hx))
  have ctP : closure A = A ∪ S := by
    apply Subset.antisymm (ieY hS a)
    exact union_subset subset_closure (fun x hx => (cW hx).1.1)
  have cAJ : closure B = B ∪ S := by
    apply Subset.antisymm (ieY hS b)
    exact union_subset subset_closure (fun x hx => (cW hx).2.1)
  have bkB : frontier A = S := by
    apply Subset.antisymm ?_ (fun x hx => (cW hx).1)
    intro x hx
    rcases ctP ▸ hx.1 with hxA | hxS
    · exact False.elim (hx.2 (hA.interior_eq.symm ▸ hxA))
    · exact hxS
  have a6D : frontier B = S := by
    apply Subset.antisymm ?_ (fun x hx => (cW hx).2)
    intro x hx
    rcases cAJ ▸ hx.1 with hxB | hxS
    · exact False.elim (hx.2 (hB.interior_eq.symm ▸ hxB))
    · exact hxS
  have jCm : A ∪ S ∪ B = closure A ∪ closure B := by
    rw [ctP, cAJ]
    ext x; simp only [mem_union]; tauto
  have vcJ : IsOpen (A ∪ S ∪ B) := by
    have heq : A ∪ S ∪ B = A ∪ U ∪ B := by
      apply Subset.antisymm
      · exact union_subset (union_subset
          (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inr (hSU h))))
          (fun _ h => Or.inr h)
      · exact union_subset (union_subset
          (fun _ h => Or.inl (Or.inl h)) hUW) (fun _ h => Or.inr h)
    rw [heq]
    exact (hA.union hU).union hB
  have hW : IsClopen (A ∪ S ∪ B) :=
    ⟨jCm ▸ isClosed_closure.union isClosed_closure, vcJ⟩
  have hWc : IsConnected (A ∪ S ∪ B) := by
    rw [jCm]
    apply hAc.closure.union ?_ hBc.closure
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨e (y, ⟨0, neg_lt_zero.mpr hr, hr⟩),
      (cW ⟨y, rfl⟩).1.1, (cW ⟨y, rfl⟩).2.1⟩
  have haW : a ∈ A ∪ S ∪ B := Or.inl (Or.inl (mem_connectedComponentIn ha))
  exact ⟨bkB, a6D, hW, hWc,
    Subset.antisymm (hWc.subset_connectedComponent haW)
      (hW.connectedComponent_subset haW)⟩
end Poincare.Topology
end
section
open Set MeasureTheory
open scoped ContDiff Interval
namespace Real
theorem vcb {L delta : ℝ}
    (hL : 0 < L) (hdelta : 0 < delta) :
    ∃ a b : ℝ, ∃ oF : ℝ → ℝ,
      -L < a ∧ a < 0 ∧ 0 < b ∧ b < L ∧
      Qp ℝ ∞ oF ∧
      (∀ s, s ≤ a → oF s = oF (-L)) ∧
      (∀ s, b ≤ s → oF s = oF L) ∧
      (∀ s, |deriv oF s| ≤ 1) ∧
      (∀ s ∈ Icc (-L) L, |oF s - s| < delta) := by
  let eta := min (L / 8) (delta / 14)
  have jh : 0 < eta := lt_min (by positivity) (by positivity)
  have fJV : eta ≤ L / 8 := min_le_left _ _
  have fLl : eta ≤ delta / 14 := min_le_right _ _
  let ell := L - 2 * eta
  have hell : eta < ell := by dsimp [ell]; linarith
  have ceA : 0 < ell := jh.trans hell
  let H : ℝ → ℝ := fun t => smoothTransition (t / eta)
  have czg : Qp ℝ ∞ H :=
    smoothTransition.contDiff.comp (contDiff_id.div_const eta)
  have a92 : ∀ t ≤ 0, H t = 0 := by
    intro t ht
    exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht jh.le)
  have ePz : ∀ t, eta ≤ t → H t = 1 := by
    intro t ht
    exact smoothTransition.one_of_one_le ((le_div_iff₀ jh).mpr (by simpa using ht))
  have bRP : ∀ t, 0 ≤ H t := fun t => smoothTransition.nonneg (t / eta)
  have bEw : ∀ t, H t ≤ 1 := fun t => smoothTransition.le_one (t / eta)
  let F : ℝ → ℝ := fun t => ∫ u in 0..t, H u
  have ceH : ∀ t, Qr F (H t) t := fun t =>
    (czg.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have bbI : Qp ℝ ∞ F := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t => (ceH t).differentiableAt, ?_⟩
    have hderiv : deriv F = H := funext (fun t => (ceH t).deriv)
    rw [hderiv]
    exact czg
  have avB : ∀ t ≤ 0, F t = 0 := by
    intro t ht
    change (∫ u in 0..t, H u) = 0
    calc
      (∫ u in 0..t, H u) = ∫ _u in 0..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_ge ht]
        exact fun u hu => a92 u hu.2
      _ = 0 := by simp
  have fOo : ∀ t, 0 ≤ t → 0 ≤ F t ∧ F t ≤ t := by
    intro t ht
    constructor
    · exact intervalIntegral.integral_nonneg_of_forall ht bRP
    · have hle := intervalIntegral.integral_mono_on (μ := volume) ht
        (czg.continuous.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) (fun u _hu => bEw u)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hle
  have fg5 : ∀ t, eta ≤ t → F t = F eta + t - eta := by
    intro t ht
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (czg.continuous.intervalIntegrable 0 eta)
      (czg.continuous.intervalIntegrable eta t)
    have hone : (∫ u in eta..t, H u) = t - eta := by
      calc
        (∫ u in eta..t, H u) = ∫ _u in eta..t, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le ht]
          exact fun u hu => ePz u hu.1
        _ = t - eta := by simp
    change (∫ u in 0..t, H u) = (∫ u in 0..eta, H u) + t - eta
    rw [← hsplit, hone]
    ring
  have gyb : ∀ t, |F t - max 0 t| ≤ eta := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · rw [avB t ht, max_eq_left ht, sub_self, abs_zero]
      exact jh.le
    · rw [max_eq_right ht.le, abs_le]
      by_cases hte : t ≤ eta
      · obtain ⟨hnonneg, hle⟩ := fOo t ht.le
        constructor <;> linarith
      · rw [fg5 t (le_of_not_ge hte)]
        obtain ⟨hnonneg, hle⟩ := fOo eta jh.le
        constructor <;> linarith
  let oF : ℝ → ℝ := fun s => -ell + F (s + ell) - F (s - ell)
  have eIt : Qp ℝ ∞ oF :=
    (contDiff_const.add (bbI.comp (contDiff_id.add contDiff_const))).sub
      (bbI.comp (contDiff_id.sub contDiff_const))
  have vcG : ∀ s, deriv oF s = H (s + ell) - H (s - ell) := by
    intro s
    have hp := (((ceH (s + ell)).comp s
      ((hasDerivAt_id s).add_const ell)).const_add (-ell)).fun_sub
      ((ceH (s - ell)).comp s ((hasDerivAt_id s).sub_const ell))
    simpa only [oF, Function.comp_def, id_eq, mul_one] using hp.deriv
  have oRn : ∀ s ≤ -ell, oF s = -ell := by
    intro s hs
    dsimp [oF]
    rw [avB (s + ell) (by linarith), avB (s - ell) (by linarith)]
    ring
  have oRo : ∀ s, ell + eta ≤ s → oF s = ell := by
    intro s hs
    dsimp [oF]
    rw [fg5 (s + ell) (by linarith), fg5 (s - ell) (by linarith)]
    ring
  refine ⟨-ell, ell + eta, oF, ?_, ?_, ?_, ?_, eIt, ?_, ?_, ?_, ?_⟩
  · dsimp [ell]
    linarith
  · linarith
  · positivity
  · dsimp [ell]
    linarith
  · intro s hs
    rw [oRn s hs, oRn (-L) (by dsimp [ell]; linarith)]
  · intro s hs
    rw [oRo s hs, oRo L (by dsimp [ell]; linarith)]
  · intro s
    rw [vcG, abs_le]
    have dm5 := bRP (s + ell)
    have jtB := bEw (s + ell)
    have c9P := bRP (s - ell)
    have oG8 := bEw (s - ell)
    constructor <;> linarith
  · intro s hs
    let Q : ℝ := -ell + max 0 (s + ell) - max 0 (s - ell)
    have akM : |oF s - Q| ≤ 2 * eta := by
      have h1 := abs_le.mp (gyb (s + ell))
      have h2 := abs_le.mp (gyb (s - ell))
      dsimp [oF, Q]
      rw [abs_le]
      constructor <;> linarith
    have bqd : |Q - s| ≤ 2 * eta := by
      dsimp [Q]
      rw [abs_le]
      have nW := hs.1
      have tW := hs.2
      dsimp [ell]
      constructor <;> simp only [max_def] <;> split_ifs <;> linarith
    calc
      |oF s - s| ≤ |oF s - Q| + |Q - s| := abs_sub_le _ _ _
      _ ≤ 2 * eta + 2 * eta := add_le_add akM bqd
      _ < delta := by linarith
end Real
end
section
open Set MeasureTheory
open scoped ContDiff Interval
namespace Real
theorem lmQ {a₀ a b b₀ : ℝ}
    (hleft : a₀ < a) (hab : a < b) (hright : b < b₀) :
    ∃ rho : ℝ → ℝ,
      Qp ℝ ∞ rho ∧ Monotone rho ∧
      (∀ s : ℝ, rho s ∈ Ioo a₀ b₀) ∧
      EqOn rho id (Icc a b) ∧
      (∀ s : ℝ, deriv rho s ∈ Icc 0 1) ∧
      (∀ s : ℝ, s ≤ a₀ → rho s = rho a₀) ∧
      (∀ s : ℝ, b₀ ≤ s → rho s = rho b₀) := by
  let ell : ℝ := (a₀ + a) / 2
  let u : ℝ := (b + b₀) / 2
  have lnH : a₀ < ell := by dsimp [ell]; linarith
  have jii : ell < a := by dsimp [ell]; linarith
  have hbu : b < u := by dsimp [u]; linarith
  have lnI : u < b₀ := by dsimp [u]; linarith
  have oRq : 0 < a - ell := sub_pos.mpr jii
  have oRr : 0 < u - b := sub_pos.mpr hbu
  let w : ℝ → ℝ := fun s =>
    smoothTransition ((s - ell) / (a - ell)) *
      smoothTransition ((u - s) / (u - b))
  have cGT : Qp ℝ ∞ w :=
    (smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (a - ell))).mul
      (smoothTransition.contDiff.comp
        ((contDiff_const.sub contDiff_id).div_const (u - b)))
  have gyc (s : ℝ) : w s ∈ Icc 0 1 := by
    have hl0 := smoothTransition.nonneg ((s - ell) / (a - ell))
    have hl1 := smoothTransition.le_one ((s - ell) / (a - ell))
    have hr0 := smoothTransition.nonneg ((u - s) / (u - b))
    have hr1 := smoothTransition.le_one ((u - s) / (u - b))
    change 0 ≤ smoothTransition ((s - ell) / (a - ell)) *
        smoothTransition ((u - s) / (u - b)) ∧
      smoothTransition ((s - ell) / (a - ell)) *
        smoothTransition ((u - s) / (u - b)) ≤ 1
    constructor
    · exact mul_nonneg hl0 hr0
    · nlinarith [mul_nonneg (sub_nonneg.mpr hl1) hr0]
  have vcO (s : ℝ) (hs : s ≤ ell) : w s = 0 := by
    change smoothTransition ((s - ell) / (a - ell)) *
      smoothTransition ((u - s) / (u - b)) = 0
    rw [smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) oRq.le), zero_mul]
  have vcP (s : ℝ) (hs : u ≤ s) : w s = 0 := by
    change smoothTransition ((s - ell) / (a - ell)) *
      smoothTransition ((u - s) / (u - b)) = 0
    rw [smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) oRr.le), mul_zero]
  have cl4 (s : ℝ) (hs : s ∈ Icc a b) : w s = 1 := by
    have hl : smoothTransition ((s - ell) / (a - ell)) = 1 :=
      smoothTransition.one_of_one_le
        ((le_div_iff₀ oRq).mpr (by linarith [hs.1]))
    have hr : smoothTransition ((u - s) / (u - b)) = 1 :=
      smoothTransition.one_of_one_le
        ((le_div_iff₀ oRr).mpr (by linarith [hs.2]))
    simp only [w, hl, hr, mul_one]
  let rho : ℝ → ℝ := fun s => a + ∫ t in a..s, w t
  have h1j (s : ℝ) : Qr rho (w s) s :=
    (cGT.continuous.integral_hasStrictDerivAt a s).hasDerivAt.const_add a
  have hderiv : deriv rho = w := funext (fun s => (h1j s).deriv)
  have ie9 : Qp ℝ ∞ rho := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun s => (h1j s).differentiableAt, ?_⟩
    rw [hderiv]
    exact cGT
  have cOs : Monotone rho :=
    monotone_of_deriv_nonneg (fun s => (h1j s).differentiableAt)
      (fun s => by rw [hderiv]; exact (gyc s).1)
  have cAE (s : ℝ) (hs : s ≤ ell) : rho s = rho ell := by
    have hzero : (∫ t in s..ell, w t) = 0 := by
      calc
        (∫ t in s..ell, w t) = ∫ _t in s..ell, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hs]
          exact fun t ht => vcO t ht.2
        _ = 0 := by simp
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (cGT.continuous.intervalIntegrable a s)
      (cGT.continuous.intervalIntegrable s ell)
    dsimp only [rho]
    rw [← hsplit, hzero, add_zero]
  have ePj (s : ℝ) (hs : u ≤ s) : rho s = rho u := by
    have hzero : (∫ t in u..s, w t) = 0 := by
      calc
        (∫ t in u..s, w t) = ∫ _t in u..s, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hs]
          exact fun t ht => vcP t ht.1
        _ = 0 := by simp
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (cGT.continuous.intervalIntegrable a u)
      (cGT.continuous.intervalIntegrable u s)
    dsimp only [rho]
    rw [← hsplit, hzero, add_zero]
  have ifa : ell ≤ rho ell := by
    have hcomp := intervalIntegral.integral_mono_on (μ := volume) jii.le
      (cGT.continuous.intervalIntegrable ell a)
      (continuous_const.intervalIntegrable ell a) (fun t _ => (gyc t).2)
    have hint : (∫ t in ell..a, w t) ≤ a - ell := by simpa using hcomp
    dsimp only [rho]
    rw [intervalIntegral.integral_symm ell a]
    linarith
  have dBQ : rho u ≤ u := by
    have hau : a ≤ u := (hab.trans hbu).le
    have hcomp := intervalIntegral.integral_mono_on (μ := volume) hau
      (cGT.continuous.intervalIntegrable a u)
      (continuous_const.intervalIntegrable a u) (fun t _ => (gyc t).2)
    have hint : (∫ t in a..u, w t) ≤ u - a := by simpa using hcomp
    dsimp only [rho]
    linarith
  have lnJ (s : ℝ) : rho s ∈ Ioo a₀ b₀ := by
    have hlo : rho ell ≤ rho s := by
      rcases le_total s ell with hs | hs
      · exact (cAE s hs).ge
      · exact cOs hs
    have hhi : rho s ≤ rho u := by
      rcases le_total s u with hs | hs
      · exact cOs hs
      · exact (ePj s hs).le
    exact ⟨lnH.trans_le (ifa.trans hlo), (hhi.trans dBQ).trans_lt lnI⟩
  have vcQ : EqOn rho id (Icc a b) := by
    intro s hs
    have hint : (∫ t in a..s, w t) = s - a := by
      calc
        (∫ t in a..s, w t) = ∫ _t in a..s, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hs.1]
          exact fun t ht => cl4 t ⟨ht.1, ht.2.trans hs.2⟩
        _ = s - a := by simp
    change a + (∫ t in a..s, w t) = s
    rw [hint]
    ring
  refine ⟨rho, ie9, cOs, lnJ, vcQ, ?_, ?_, ?_⟩
  · intro s
    rw [hderiv]
    exact gyc s
  · intro s hs
    rw [cAE s (hs.trans lnH.le), cAE a₀ lnH.le]
  · intro s hs
    rw [ePj s (lnI.le.trans hs), ePj b₀ lnI.le]
end Real
end
section
open Set
open scoped Manifold ContDiff
namespace OpenPartialHomeomorph
variable {𝕜 : Type*} [Qq 𝕜]
  {E F G : Type*}
  [Qc E] [Qh 𝕜 E]
  [Qc F] [Qh 𝕜 F]
  [Qc G] [Qh 𝕜 G]
  {M N : Type*} [Qb M] [Qd E M]
  [Qb N] [Qd G N] {n : ℕ∞ω}
  [Qf 𝓘(𝕜, E) n M] [Qf 𝓘(𝕜, G) n N]
theorem ieR (e : Jg (M × F) N)
    (he : Qg (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, G) n e e.source)
    (hi : Qg 𝓘(𝕜, G) (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n e.symm e.target)
    (L : (E × F) ≃L[𝕜] G) (c : F) (hc : ∀ x : M, (x, c) ∈ e.source) :
    Manifold.IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, G) n (fun x => e (x, c)) := by
  refine ⟨?_, e.isEmbedding_restrict.comp
    ((isEmbedding_prodMkLeft c).codRestrict e.source hc)⟩
  apply Manifold.IsImmersionOfComplement.isImmersion (F := F)
  intro x
  let d := chartAt E x
  let p := d.prod (Homeomorph.addRight (-c)).toOpenPartialHomeomorph
  let b := (e.symm.trans p).trans L.toHomeomorph.toOpenPartialHomeomorph
  have hp : Qg (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, E × F) n p p.source := by
    have hshift : Qs 𝓘(𝕜, F) 𝓘(𝕜, F) n (fun y : F => y + -c) :=
      (contDiff_id.add contDiff_const).contMDiff
    exact ((contMDiffOn_chart (I := 𝓘(𝕜, E)) (x := x)).comp
      contMDiffOn_fst (fun y hy => hy.1)).prodMk_space
        (hshift.comp_contMDiffOn contMDiffOn_snd)
  have hp' : Qg 𝓘(𝕜, E × F) (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n
      p.symm p.target := by
    have hshift : Qs 𝓘(𝕜, E × F) 𝓘(𝕜, F) n
        (fun y : E × F => y.2 + -(-c)) :=
      (contDiff_snd.add contDiff_const).contMDiff
    exact ((contMDiffOn_chart_symm (I := 𝓘(𝕜, E)) (x := x)).comp
      contDiff_fst.contMDiff.contMDiffOn (fun y hy => hy.1)).prodMk hshift.contMDiffOn
  have hb : b ∈ IsManifold.maximalAtlas 𝓘(𝕜, G) n N := by
    apply b.mem_maximalAtlas_of_contMDiffOn
    · change ContMDiffOn 𝓘(𝕜, G) 𝓘(𝕜, G) n (L ∘ p ∘ e.symm) b.source
      apply L.contDiff.contMDiff.comp_contMDiffOn
      exact hp.comp (hi.mono (fun y hy => hy.1.1)) (fun y hy => hy.1.2)
    · change ContMDiffOn 𝓘(𝕜, G) 𝓘(𝕜, G) n (e ∘ p.symm ∘ L.symm) b.target
      exact he.comp
        (hp'.comp L.symm.contDiff.contMDiff.contMDiffOn (fun y hy => hy.2.1))
        (fun y hy => hy.2.2)
  have hsource (y : M) (hy : y ∈ d.source) : e (y, c) ∈ b.source := by
    refine ⟨⟨e.map_source (hc y), ?_⟩, Set.mem_univ _⟩
    change e.symm (e (y, c)) ∈ p.source
    rw [e.left_inv (hc y)]
    exact ⟨hy, Set.mem_univ _⟩
  apply Manifold.IsImmersionAtOfComplement.mk_of_charts L d b
    (mem_chart_source E x) (hsource x (mem_chart_source E x))
    (IsManifold.chart_mem_maximalAtlas x) hb hsource
  intro v hv
  have hv' : v ∈ d.target := by simpa using hv
  change L (p (e.symm (e (d.symm v, c)))) = L (v, 0)
  rw [e.left_inv (hc _)]
  congr 1
  change (d (d.symm v), c + -c) = (v, 0)
  rw [d.right_inv hv', add_neg_cancel]
end OpenPartialHomeomorph
end
section
open Set MeasureTheory
open scoped ContDiff Interval
namespace Real
theorem vbA {L delta : ℝ} (hL : 0 < L) (hdelta : 0 < delta) :
    ∃ a b : ℝ, ∃ phi : ℝ → ℝ,
      -L < a ∧ b < L ∧ Qp ℝ ∞ phi ∧
      Function.support phi ⊆ Icc a b ∧
      (∀ s, |deriv phi s| ≤ 1) ∧
      (∀ s, |phi s - max 0 (L - |s|)| < delta) := by
  let eta := min (L / 8) (delta / 14)
  have jh : 0 < eta := lt_min (by positivity) (by positivity)
  have fJV : eta ≤ L / 8 := min_le_left _ _
  have fLl : eta ≤ delta / 14 := min_le_right _ _
  let ell := L - 2 * eta
  have hell : eta < ell := by dsimp [ell]; linarith
  have ceA : 0 < ell := jh.trans hell
  let H : ℝ → ℝ := fun t => smoothTransition (t / eta)
  have czg : Qp ℝ ∞ H :=
    smoothTransition.contDiff.comp (contDiff_id.div_const eta)
  have a92 : ∀ t ≤ 0, H t = 0 := by
    intro t ht
    exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht jh.le)
  have ePz : ∀ t, eta ≤ t → H t = 1 := by
    intro t ht
    exact smoothTransition.one_of_one_le ((le_div_iff₀ jh).mpr (by simpa using ht))
  have bRP : ∀ t, 0 ≤ H t := fun t => smoothTransition.nonneg (t / eta)
  have bEw : ∀ t, H t ≤ 1 := fun t => smoothTransition.le_one (t / eta)
  let F : ℝ → ℝ := fun t => ∫ u in 0..t, H u
  have ceH : ∀ t, Qr F (H t) t := fun t =>
    (czg.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have bbI : Qp ℝ ∞ F := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t => (ceH t).differentiableAt, ?_⟩
    have hderiv : deriv F = H := funext (fun t => (ceH t).deriv)
    rw [hderiv]
    exact czg
  have avB : ∀ t ≤ 0, F t = 0 := by
    intro t ht
    change (∫ u in 0..t, H u) = 0
    calc
      (∫ u in 0..t, H u) = ∫ _u in 0..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_ge ht]
        exact fun u hu => a92 u hu.2
      _ = 0 := by simp
  have fOo : ∀ t, 0 ≤ t → 0 ≤ F t ∧ F t ≤ t := by
    intro t ht
    constructor
    · exact intervalIntegral.integral_nonneg_of_forall ht bRP
    · have hle := intervalIntegral.integral_mono_on (μ := volume) ht
        (czg.continuous.intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) (fun u _hu => bEw u)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hle
  have fg5 : ∀ t, eta ≤ t → F t = F eta + t - eta := by
    intro t ht
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (czg.continuous.intervalIntegrable 0 eta)
      (czg.continuous.intervalIntegrable eta t)
    have hone : (∫ u in eta..t, H u) = t - eta := by
      calc
        (∫ u in eta..t, H u) = ∫ _u in eta..t, (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le ht]
          exact fun u hu => ePz u hu.1
        _ = t - eta := by simp
    change (∫ u in 0..t, H u) = (∫ u in 0..eta, H u) + t - eta
    rw [← hsplit, hone]
    ring
  have gyb : ∀ t, |F t - max 0 t| ≤ eta := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · rw [avB t ht, max_eq_left ht, sub_self, abs_zero]
      exact jh.le
    · rw [max_eq_right ht.le, abs_le]
      by_cases hte : t ≤ eta
      · obtain ⟨hnonneg, hle⟩ := fOo t ht.le
        constructor <;> linarith
      · rw [fg5 t (le_of_not_ge hte)]
        obtain ⟨hnonneg, hle⟩ := fOo eta jh.le
        constructor <;> linarith
  let phi : ℝ → ℝ := fun s => F (s + ell) - 2 * F s + F (s - ell)
  have bK0 : Qp ℝ ∞ phi :=
    ((bbI.comp (contDiff_id.add contDiff_const)).sub
      (contDiff_const.mul bbI)).add
      (bbI.comp (contDiff_id.sub contDiff_const))
  have vcK : ∀ s, deriv phi s = H (s + ell) - 2 * H s + H (s - ell) := by
    intro s
    have hp := (((ceH (s + ell)).comp s ((hasDerivAt_id s).add_const ell)).fun_sub
      ((ceH s).const_mul 2)).fun_add
      ((ceH (s - ell)).comp s ((hasDerivAt_id s).sub_const ell))
    simpa only [phi, Function.comp_def, id_eq, mul_one]
      using hp.deriv
  refine ⟨-ell, ell + eta, phi, ?_, ?_, bK0, ?_, ?_, ?_⟩
  · dsimp [ell]
    linarith
  · dsimp [ell]
    linarith
  · intro s hs
    by_contra hnot
    have hnonzero : phi s ≠ 0 := hs
    apply hnonzero
    rcases not_and_or.mp hnot with hleft | hright
    · have hlt : s < -ell := lt_of_not_ge hleft
      dsimp [phi]
      rw [avB (s + ell) (by linarith), avB s (by linarith),
        avB (s - ell) (by linarith)]
      ring
    · have hlt : ell + eta < s := lt_of_not_ge hright
      dsimp [phi]
      rw [fg5 (s + ell) (by linarith), fg5 s (by linarith),
        fg5 (s - ell) (by linarith)]
      ring
  · intro s
    rw [vcK]
    rcases le_or_gt s 0 with hs | hs
    · rw [a92 s hs, a92 (s - ell) (by linarith)]
      simpa only [mul_zero, sub_zero, add_zero, abs_of_nonneg (bRP _)] using bEw (s + ell)
    · by_cases hse : s ≤ eta
      · rw [ePz (s + ell) (by linarith), a92 (s - ell) (by linarith), add_zero,
          abs_le]
        have h0 := bRP s
        have h1 := bEw s
        constructor <;> linarith
      · rw [ePz (s + ell) (by linarith), ePz s (le_of_not_ge hse), abs_le]
        have h0 := bRP (s - ell)
        have h1 := bEw (s - ell)
        constructor <;> linarith
  · intro s
    have vcL : max 0 (s + ell) - 2 * max 0 s + max 0 (s - ell) =
        max 0 (ell - |s|) := by
      rcases le_or_gt 0 s with hs | hs
      · rw [abs_of_nonneg hs, max_eq_right (by linarith : 0 ≤ s + ell), max_eq_right hs]
        by_cases hse : s ≤ ell
        · rw [max_eq_left (by linarith : s - ell ≤ 0),
            max_eq_right (by linarith : 0 ≤ ell - s)]
          ring
        · rw [max_eq_right (by linarith : 0 ≤ s - ell),
            max_eq_left (by linarith : ell - s ≤ 0)]
          ring
      · rw [abs_of_neg hs, max_eq_left hs.le,
          max_eq_left (by linarith : s - ell ≤ 0)]
        simp only [mul_zero, sub_zero, add_zero, sub_neg_eq_add]
        rw [add_comm ell s]
    have akM : |phi s - max 0 (ell - |s|)| ≤ 4 * eta := by
      rw [← vcL]
      have h1 := abs_le.mp (gyb (s + ell))
      have h2 := abs_le.mp (gyb s)
      have h3 := abs_le.mp (gyb (s - ell))
      dsimp [phi]
      rw [abs_le]
      constructor <;> linarith
    have ju : |max 0 (ell - |s|) - max 0 (L - |s|)| ≤ 2 * eta := by
      rw [abs_le]
      dsimp [ell]
      constructor <;> simp only [max_def] <;> split_ifs <;> linarith
    calc
      |phi s - max 0 (L - |s|)| ≤
          |phi s - max 0 (ell - |s|)| +
            |max 0 (ell - |s|) - max 0 (L - |s|)| := abs_sub_le _ _ _
      _ ≤ 4 * eta + 2 * eta := add_le_add akM ju
      _ < delta := by linarith
end Real
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem dRj : (0 : ℝ) ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
  have hpos := inv_pos.mpr N.epsilon_pos
  exact ⟨neg_lt_zero.mpr hpos, hpos⟩
theorem aon (z : e8)
    (hz : z.2 ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    N.dD (N.cO z) = z :=
  N.aib ⟨Set.mem_univ _, hz⟩
theorem an7 {x : M} (hx : x ∈ N.carrier) :
    N.cO (N.dD x) = x :=
  N.aif hx
variable [Qm M] [Qu M] [T3Space M]
theorem a86 : N.carrier ⊆ connectedComponent N.center :=
  N.aNT.subset_connectedComponent
    (N.abQ N.aay)
theorem lnt :
    (connectedComponent N.center \ N.lK).Nonempty := by
  have hpos := inv_pos.mpr N.epsilon_pos
  let z : e8 := ((N.dD N.center).1, N.epsilon⁻¹ / 2)
  have hz : z.2 ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    dsimp [z]
    constructor <;> linarith
  refine ⟨N.cO z, N.a86
    (N.acj ⟨Set.mem_univ _, hz⟩), ?_⟩
  intro hs
  have hzero := ((N.aDr _).mp hs).2
  rw [N.aon z hz] at hzero
  dsimp [z] at hzero
  linarith
theorem jCd : N.IsSeparating ↔ ¬ N.bAz :=
  and_iff_right N.lnt
theorem vct : N.IsSeparating ∨ N.bAz := by
  rw [N.jCd]
  exact (Classical.em _).symm
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT
theorem oQl
    {L : ℝ} (hL : 0 < L)
    (A : ℤ → Qx (𝓡 2) (𝓡 2)
      aZ aZ ∞)
    (D : ℤ → Qx ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞)
    (m p : ℤ → aZ → ℝ)
    (fO : ∀ i : ℤ, ∀ z : e8, (D i z).1 = A i z.1)
    (hmono : ∀ i : ℤ, ∀ q : aZ,
      Jf (fun s : ℝ => (D i (q, s)).2))
    (hshift : ∀ i : ℤ, ∀ q : aZ,
      m i q < -(3 * L / 16) ∧ p i q < -(9 * L / 32))
    (jG : ∀ i : ℤ, ∀ q : aZ, ∀ s : ℝ,
      s ≤ 11 * L / 16 → D i (q, s) = (A i q, s + m i q))
    (j4 : ∀ i : ℤ, ∀ q : aZ, ∀ s : ℝ,
      13 * L / 16 ≤ s → D i (q, s) = (A i q, s + p i q))
    (k : ℤ) :
    ∃ (F : ℤ → Qx ((𝓡 2).prod 𝓘(ℝ, ℝ))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞)
      (B : ℤ → Qx (𝓡 2) (𝓡 2)
        aZ aZ ∞)
      (c : ℤ → aZ → ℝ),
      F k = Diffeomorph.refl ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 ∞ ∧
      B k = Diffeomorph.refl (𝓡 2) aZ ∞ ∧
      (∀ i : ℤ, F i = (D i).trans (F (i + 1)) ∧
        B i = (A i).trans (B (i + 1))) ∧
      (∀ i : ℤ, ∀ z : e8,
        (F i z).1 = B i z.1 ∧ ((F i).symm z).1 = (B i).symm z.1) ∧
      (∀ i : ℤ, ∀ q : aZ,
        Jf (fun s : ℝ => (F i (q, s)).2)) ∧
      (∀ i : ℤ, Qs (𝓡 2) 𝓘(ℝ, ℝ) ∞ (c i)) ∧
      (∀ i : ℤ, k ≤ i →
        (∀ q : aZ, ∀ s : ℝ, 9 * L / 16 ≤ s →
          F i (q, s) = (B i q, s + c i q)) ∧
        (∀ q : aZ, ((i - k : ℤ) : ℝ) * (9 * L / 32) ≤ c i q)) ∧
      (∀ i : ℤ, i ≤ k →
        (∀ q : aZ, ∀ s : ℝ, s ≤ 5 * L / 8 →
          F i (q, s) = (B i q, s + c i q)) ∧
        (∀ q : aZ, c i q ≤ -(((k - i : ℤ) : ℝ) * (3 * L / 16)))) := by
  classical
  let J := (𝓡 2).prod 𝓘(ℝ, ℝ)
  let X : ℤ →
      Qx J J e8 e8 ∞ ×
        Qx (𝓡 2) (𝓡 2) aZ aZ ∞ := fun i =>
    Int.inductionOn' i k
      (Diffeomorph.refl J e8 ∞,
        Diffeomorph.refl (𝓡 2) aZ ∞)
      (fun j _ e => ((D j).symm.trans e.1, (A j).symm.trans e.2))
      (fun j _ e => ((D (j - 1)).trans e.1, (A (j - 1)).trans e.2))
  let F := fun i => (X i).1
  let B := fun i => (X i).2
  have ffm : X k = (Diffeomorph.refl J e8 ∞,
      Diffeomorph.refl (𝓡 2) aZ ∞) := by
    exact Int.inductionOn'_self
  have oQm (i : ℤ) (hi : k ≤ i) :
      X (i + 1) = ((D i).symm.trans (F i), (A i).symm.trans (B i)) := by
    exact Int.inductionOn'_add_one hi
  have oQn (i : ℤ) (hi : i ≤ k) :
      X (i - 1) = ((D (i - 1)).trans (F i), (A (i - 1)).trans (B i)) := by
    exact Int.inductionOn'_sub_one hi
  have hFk : F k = Diffeomorph.refl J e8 ∞ :=
    congrArg Prod.fst ffm
  have hBk : B k = Diffeomorph.refl (𝓡 2) aZ ∞ :=
    congrArg Prod.snd ffm
  have hFs (i : ℤ) (hi : k ≤ i) : F (i + 1) = (D i).symm.trans (F i) :=
    congrArg Prod.fst (oQm i hi)
  have hBs (i : ℤ) (hi : k ≤ i) : B (i + 1) = (A i).symm.trans (B i) :=
    congrArg Prod.snd (oQm i hi)
  have hFp (i : ℤ) (hi : i ≤ k) : F (i - 1) = (D (i - 1)).trans (F i) :=
    congrArg Prod.fst (oQn i hi)
  have hBp (i : ℤ) (hi : i ≤ k) : B (i - 1) = (A (i - 1)).trans (B i) :=
    congrArg Prod.snd (oQn i hi)
  have hrec (i : ℤ) : F i = (D i).trans (F (i + 1)) ∧
      B i = (A i).trans (B (i + 1)) := by
    by_cases hi : k ≤ i
    · rw [hFs i hi, hBs i hi]
      constructor
      · apply Diffeomorph.ext
        intro z
        simp only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.symm_apply_apply]
      · apply Diffeomorph.ext
        intro q
        simp only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.symm_apply_apply]
    · have hj : i + 1 ≤ k := by omega
      simpa only [add_sub_cancel_right] using And.intro (hFp (i + 1) hj) (hBp (i + 1) hj)
  have hDi (i : ℤ) (z : e8) :
      ((D i).symm z).1 = (A i).symm z.1 := by
    apply (A i).injective
    change A i ((D i).symm z).1 = A i ((A i).symm z.1)
    rw [← fO i ((D i).symm z), Diffeomorph.apply_symm_apply,
      Diffeomorph.apply_symm_apply]
  have fN1 (i : ℤ) (q : aZ) (s : ℝ) :
      D i (q, s) = (A i q, (D i (q, s)).2) :=
    Prod.ext (fO i (q, s)) rfl
  have lml (i : ℤ) (q : aZ) (s : ℝ) :
      (D i).symm (q, s) = ((A i).symm q, ((D i).symm (q, s)).2) :=
    Prod.ext (hDi i (q, s)) rfl
  have vaZ (i : ℤ) (q : aZ) :
      Jf (fun s : ℝ => ((D i).symm (q, s)).2) := by
    intro s t hst
    by_contra h
    have hle := (hmono i ((A i).symm q)).monotone (le_of_not_gt h)
    have he (r : ℝ) :
        D i ((A i).symm q, ((D i).symm (q, r)).2) = (q, r) := by
      rw [← lml i q r]
      exact (D i).apply_symm_apply (q, r)
    rw [he t, he s] at hle
    exact (not_le_of_gt hst) hle
  have fgH (i : ℤ) : ∀ z : e8, (F i z).1 = B i z.1 := by
    refine Int.inductionOn' i k ?_ ?_ ?_
    · intro z
      rw [hFk, hBk]
      rfl
    · intro j hj ih z
      rw [hFs j hj, hBs j hj]
      change (F j ((D j).symm z)).1 = B j ((A j).symm z.1)
      rw [ih, hDi]
    · intro j hj ih z
      rw [hFp j hj, hBp j hj]
      change (F j (D (j - 1) z)).1 = B j (A (j - 1) z.1)
      rw [ih, fO]
  have va0 (i : ℤ) (z : e8) :
      ((F i).symm z).1 = (B i).symm z.1 := by
    apply (B i).injective
    change B i ((F i).symm z).1 = B i ((B i).symm z.1)
    rw [← fgH i ((F i).symm z), Diffeomorph.apply_symm_apply,
      Diffeomorph.apply_symm_apply]
  have dAP (i : ℤ) : ∀ q : aZ,
      Jf (fun s : ℝ => (F i (q, s)).2) := by
    refine Int.inductionOn' i k ?_ ?_ ?_
    · intro q s t hst
      simpa only [hFk, Diffeomorph.coe_refl, id_eq] using hst
    · intro j hj ih q s t hst
      rw [hFs j hj]
      change (F j ((D j).symm (q, s))).2 < (F j ((D j).symm (q, t))).2
      rw [lml j q s, lml j q t]
      exact ih ((A j).symm q) (vaZ j q hst)
    · intro j hj ih q s t hst
      rw [hFp j hj]
      change (F j (D (j - 1) (q, s))).2 < (F j (D (j - 1) (q, t))).2
      rw [fN1 (j - 1) q s, fN1 (j - 1) q t]
      exact ih (A (j - 1) q) (hmono (j - 1) q hst)
  let cu : ℝ := 9 * L / 16
  let cd : ℝ := 5 * L / 8
  let cU : ℤ → aZ → ℝ := fun i q => (F i (q, cu)).2 - cu
  let cD : ℤ → aZ → ℝ := fun i q => (F i (q, cd)).2 - cd
  have va1 (i : ℤ) (q : aZ) (s : ℝ) (hs : cu ≤ s) :
      (D i).symm (q, s) = ((A i).symm q, s - p i ((A i).symm q)) := by
    have hp := (hshift i ((A i).symm q)).2
    have harg : 13 * L / 16 ≤ s - p i ((A i).symm q) := by
      dsimp only [cu] at hs
      linarith
    apply (D i).injective
    change D i ((D i).symm (q, s)) = D i ((A i).symm q, s - p i ((A i).symm q))
    rw [Diffeomorph.apply_symm_apply, j4 i _ _ harg]
    simp only [Diffeomorph.apply_symm_apply, sub_add_cancel]
  have hU (i : ℤ) (hi : k ≤ i) :
      (∀ q : aZ, ∀ s : ℝ, cu ≤ s → F i (q, s) = (B i q, s + cU i q)) ∧
      (∀ q : aZ, ((i - k : ℤ) : ℝ) * (9 * L / 32) ≤ cU i q) := by
    refine Int.leInduction (motive := fun i _ =>
      (∀ q : aZ, ∀ s : ℝ, cu ≤ s → F i (q, s) = (B i q, s + cU i q)) ∧
      (∀ q : aZ, ((i - k : ℤ) : ℝ) * (9 * L / 32) ≤ cU i q)) ?_ ?_ i hi
    · simp only [cU, hFk, hBk, Diffeomorph.coe_refl, id_eq, sub_self,
        add_zero, Int.cast_zero, zero_mul, le_refl, implies_true, and_self]
    · intro j hj ih
      have zF (q : aZ) (s : ℝ) (hs : cu ≤ s) :
          F (j + 1) (q, s) =
            (B (j + 1) q, s + (cU j ((A j).symm q) - p j ((A j).symm q))) := by
        rw [hFs j hj]
        change F j ((D j).symm (q, s)) = _
        rw [va1 j q s hs]
        have harg : cu ≤ s - p j ((A j).symm q) := by
          have hp := (hshift j ((A j).symm q)).2
          linarith
        rw [ih.1 _ _ harg]
        apply Prod.ext
        · rw [hBs j hj]
          rfl
        · dsimp only [Prod.snd]
          ring
      have hc (q : aZ) :
          cU (j + 1) q = cU j ((A j).symm q) - p j ((A j).symm q) := by
        change (F (j + 1) (q, cu)).2 - cu = _
        rw [zF q cu le_rfl]
        dsimp only [Prod.snd]
        ring
      constructor
      · intro q s hs
        rw [hc]
        exact zF q s hs
      · intro q
        rw [hc]
        have hh := ih.2 ((A j).symm q)
        have hp := (hshift j ((A j).symm q)).2
        simp only [Int.cast_sub, Int.cast_add, Int.cast_one] at hh ⊢
        nlinarith
  have hV (i : ℤ) (hi : i ≤ k) :
      (∀ q : aZ, ∀ s : ℝ, s ≤ cd → F i (q, s) = (B i q, s + cD i q)) ∧
      (∀ q : aZ, cD i q ≤ -(((k - i : ℤ) : ℝ) * (3 * L / 16))) := by
    refine Int.leInductionDown (motive := fun i _ =>
      (∀ q : aZ, ∀ s : ℝ, s ≤ cd → F i (q, s) = (B i q, s + cD i q)) ∧
      (∀ q : aZ, cD i q ≤ -(((k - i : ℤ) : ℝ) * (3 * L / 16)))) ?_ ?_ i hi
    · simp only [cD, hFk, hBk, Diffeomorph.coe_refl, id_eq, sub_self,
        add_zero, Int.cast_zero, zero_mul, neg_zero, le_refl, implies_true, and_self]
    · intro j hj ih
      have zF (q : aZ) (s : ℝ) (hs : s ≤ cd) :
          F (j - 1) (q, s) =
            (B (j - 1) q, s + (m (j - 1) q + cD j (A (j - 1) q))) := by
        rw [hFp j hj]
        change F j (D (j - 1) (q, s)) = _
        have hs0 : s ≤ 11 * L / 16 := by
          dsimp only [cd] at hs
          linarith
        rw [jG (j - 1) q s hs0]
        have harg : s + m (j - 1) q ≤ cd := by
          have hm := (hshift (j - 1) q).1
          linarith
        rw [ih.1 _ _ harg]
        apply Prod.ext
        · rw [hBp j hj]
          rfl
        · dsimp only [Prod.snd]
          ring
      have hc (q : aZ) :
          cD (j - 1) q = m (j - 1) q + cD j (A (j - 1) q) := by
        change (F (j - 1) (q, cd)).2 - cd = _
        rw [zF q cd le_rfl]
        dsimp only [Prod.snd]
        ring
      constructor
      · intro q s hs
        rw [hc]
        exact zF q s hs
      · intro q
        rw [hc]
        have hh := ih.2 (A (j - 1) q)
        have hm := (hshift (j - 1) q).1
        simp only [Int.cast_sub, Int.cast_one] at hh ⊢
        nlinarith
  let c : ℤ → aZ → ℝ := fun i => if k ≤ i then cU i else cD i
  have hK6 (i : ℤ) : Qs (𝓡 2) 𝓘(ℝ, ℝ) ∞ (c i) := by
    have heval (t : ℝ) : Qs (𝓡 2) 𝓘(ℝ, ℝ) ∞
        (fun q : aZ => (F i (q, t)).2 - t) :=
      (contDiff_id.sub contDiff_const).contMDiff.comp
        (contMDiff_snd.comp ((F i).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)))
    dsimp only [c]
    split_ifs
    · exact heval cu
    · exact heval cd
  refine ⟨F, B, c, hFk, hBk, hrec, fun i z => ⟨fgH i z, va0 i z⟩,
    dAP, hK6, ?_, ?_⟩
  · intro i hi
    simpa only [c, if_pos hi] using hU i hi
  · intro i hi
    by_cases hki : k ≤ i
    · have hik : i = k := le_antisymm hi hki
      subst i
      simpa only [c, if_pos le_rfl, cU, cD, hFk, Diffeomorph.coe_refl,
        id_eq, sub_self] using hV k le_rfl
    · simpa only [c, if_neg hki] using hV i hi
end PoincareMT
end
section
open Set
namespace PoincareMT.ae6
theorem va2 (S : Set ℤ)
    (hne : S.Nonempty) (hS : Set.OrdConnected S) :
    ∃ shape : ae6, shape.active = S := by
  classical
  by_cases hl : BddBelow S
  · have ha := Int.csInf_mem hne hl
    by_cases hu : BddAbove S
    · have hb := Int.csSup_mem hne hu
      refine ⟨.finite (sInf S) (sSup S), ?_⟩
      ext x
      exact ⟨fun hx => hS.out ha hb hx, fun hx => ⟨csInf_le hl hx, le_csSup hu hx⟩⟩
    · refine ⟨.forward (sInf S), ?_⟩
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.mp hu x
        exact hS.out ha hy ⟨hx, hxy.le⟩
      · exact fun hx => csInf_le hl hx
  · by_cases hu : BddAbove S
    · have hb := Int.csSup_mem hne hu
      refine ⟨.backward (sSup S), ?_⟩
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.mp hl x
        exact hS.out hy hb ⟨hyx.le, hx⟩
      · exact fun hx => le_csSup hu hx
    · refine ⟨.aD7, ?_⟩
      ext x
      constructor
      · intro _
        obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.mp hl x
        obtain ⟨z, hz, hxz⟩ := not_bddAbove_iff.mp hu x
        exact hS.out hy hz ⟨hyx.le, hxz.le⟩
      · exact fun _ => mem_univ x
end PoincareMT.ae6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff ENNReal NNReal
universe u
namespace PoincareMT
theorem vbu (s0 : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : ℝ → ℝ, Qp ℝ ∞ φ ∧
      support φ ⊆ Icc (s0 - 5 * δ / 8) (s0 + δ / 8) ∧
      φ s0 = 1 ∧ ∀ s, |deriv φ s| ≤ (2 * a7X) / δ := by
  obtain ⟨ψ, hψ, hsψ, _, hval, hbound⟩ :=
    jBP.choose_spec.2 1 zero_lt_one 1 (by norm_num)
  change ∀ s, |deriv ψ s| ≤ a7X * 1 at hbound
  norm_num at hsψ hval hbound
  let φ : ℝ → ℝ := fun s => ψ (2 * (s - s0) / δ + 1 / 2)
  refine ⟨φ, hψ.comp (by fun_prop), ?_, ?_, ?_⟩
  · intro s hs
    have hp : 2 * (s - s0) / δ + 1 / 2 ∈ Icc (-(3 / 4)) (3 / 4) := hsψ _ hs
    have hl : -(5 / 4 : ℝ) ≤ 2 * (s - s0) / δ := by linarith [hp.1]
    have hu : 2 * (s - s0) / δ ≤ (1 / 4 : ℝ) := by linarith [hp.2]
    have hl' := (le_div_iff₀ hδ).mp hl
    have hu' := (div_le_iff₀ hδ).mp hu
    constructor <;> linarith
  · simpa only [φ, sub_self, mul_zero, zero_div, zero_add] using hval
  · intro s
    have hd : deriv φ s = deriv ψ (2 * (s - s0) / δ + 1 / 2) * (2 / δ) := by
      simpa only [φ, Function.comp_def, mul_one, id_eq] using
        ((hψ.differentiable (by simp) _).hasDerivAt.comp s
          (((((hasDerivAt_id s).sub_const s0).const_mul 2).div_const δ).add_const
            (1 / 2))).deriv
    rw [hd, abs_mul, abs_of_pos (div_pos (by norm_num) hδ)]
    calc
      _ ≤ a7X * (2 / δ) :=
        mul_le_mul_of_nonneg_right (hbound _) (by positivity)
      _ = _ := by ring
namespace d9
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qm M] [Qu M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem vbv (N : d9 g)
    {x y : M} (hx : x ∈ N.carrier) (hy : y ∉ N.carrier) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) *
      (N.epsilon⁻¹ - |(N.dD x).2|) / (2 * a7X)) ≤
      g.edist x y := by
  let s0 := (N.dD x).2
  let δ := N.epsilon⁻¹ - |s0|
  have hδ : 0 < δ := sub_pos.mpr (abs_lt.mpr (N.aa3 x hx).2)
  obtain ⟨φ, hφ, hs, hval, hbound⟩ := vbu s0 hδ
  have ha : -N.epsilon⁻¹ < s0 - 5 * δ / 8 := by
    have heq : δ = N.epsilon⁻¹ - |s0| := rfl
    linarith [neg_abs_le s0]
  have hb : s0 + δ / 8 < N.epsilon⁻¹ := by
    have heq : δ = N.epsilon⁻¹ - |s0| := rfl
    linarith [le_abs_self s0]
  have xg : 0 < N.scale * Real.sqrt (1 - N.epsilon) :=
    mul_pos N.iO (Real.sqrt_pos.mpr (by linarith [N.aiJ]))
  have hC : 0 < 2 * a7X := mul_pos (by norm_num) dnA
  let k : ℝ := ((2 * a7X) / δ) /
    (N.scale * Real.sqrt (1 - N.epsilon))
  have hk : 0 < k := div_pos (div_pos hC hδ) xg
  let K : ℝ≥0 := ⟨k, hk.le⟩
  have hdist := g.dxK
    ((N.jBQ ha hb hφ hs).of_le (by simp))
    (K := K) hk (N.jBR ha hb hφ hs
      (div_pos hC hδ).le hbound) x y
  rw [N.es1 φ hx, N.jBS φ hy,
    hval] at hdist
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal k * g.edist x y := by
    have hK : ENNReal.ofReal k = (K : ℝ≥0∞) := by
      change ENNReal.ofReal (K : ℝ) = (K : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    rw [hK]
    simpa only [edist_dist, Real.dist_eq, sub_zero, abs_one,
      ENNReal.ofReal_one] using hdist
  let r := N.scale * Real.sqrt (1 - N.epsilon) * δ / (2 * a7X)
  have hr : 0 < r := div_pos (mul_pos xg hδ) hC
  have hrk : r * k = 1 := by
    have yT : Real.sqrt (1 - N.epsilon) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith [N.aiJ])).ne'
    dsimp only [r, k]
    field_simp [hδ.ne', dnA.ne', N.iO.ne', yT]
  change ENNReal.ofReal r ≤ g.edist x y
  calc
    _ = ENNReal.ofReal r * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal r * (ENNReal.ofReal k * g.edist x y) :=
      mul_le_mul' le_rfl hone
    _ = g.edist x y := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, hrk, ENNReal.ofReal_one, one_mul]
theorem oQq (N : d9 g)
    {x y : M} (hx : x ∈ N.carrier)
    (hxy : g.edist x y < ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) *
      (N.epsilon⁻¹ - |(N.dD x).2|) / (2 * a7X))) :
    y ∈ N.carrier := by
  by_contra hy
  exact (not_lt_of_ge (N.vbv hx hy)) hxy
end d9
end PoincareMT
end
section
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT.d9
local instance ae2g : Bundle.RiemannianBundle
    (aiK : e8 → Type _) :=
  ⟨a6J.toRiemannianMetric⟩
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qm M] [Qu M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem lmg
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {k : ℕ} (hk : k ≤ ⌊N.epsilon⁻¹⌋₊) (a : Fin (2 + k) → Fin 3) :
    |abt 0
      (chartAt (Qa ℝ (Fin 2)) q) N.azh k (0, s) a| ≤
        (2 : ℝ) ^ (2 + k) * N.epsilon := by
  let b := ctJ q
    (chartAt (Qa ℝ (Fin 2)) q q, s)
  let : FiniteDimensional ℝ
      (aiK ((chartAt (Qa ℝ (Fin 2)) q).symm
        (chartAt (Qa ℝ (Fin 2)) q q), s)) :=
    Module.Finite.of_basis b
  let T := abt 0
    (chartAt (Qa ℝ (Fin 2)) q) N.azh k
      (chartAt (Qa ℝ (Fin 2)) q q, s)
  have a99 : Matrix.of (fun i j => inner ℝ (b i) (b j)) =
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) := by
    ext i j
    simp only [Matrix.of_apply, b]
    rw [cgj, cgj]
    change a6J.inner _ _ _ = _
    exact dRn q
      (chartAt (Qa ℝ (Fin 2)) q q, s) i j
  have hnorm := N.jBN (z := (q, s)) hs hk
  have hbound := fgM
    (c00 T b) b N.epsilon_pos.le
  have ate :
      (∑ u : Fin (2 + k) → Fin 3, ∑ v : Fin (2 + k) → Fin 3,
        (∏ i, (Matrix.of (fun j l => inner ℝ (b j) (b l)))⁻¹ (u i) (v i)) *
          c00 T b (fun i => b (u i)) *
            c00 T b (fun i => b (v i))) ≤ N.epsilon ^ 2 := by
    rw [a99]
    simpa only [dRo, akP, T]
      using hnorm.le
  have h := hbound ate (fun i => b (a i))
  simp only [dRo] at h
  have hprod : (∏ i : Fin (2 + k), ‖b (a i)‖) ≤ (2 : ℝ) ^ (2 + k) := by
    calc
      _ ≤ ∏ _i : Fin (2 + k), (2 : ℝ) := Finset.prod_le_prod
        (fun _ _ => norm_nonneg _) (fun i _ =>
          jBO q s (a i))
      _ = _ := by simp
  have hfinal := h.trans (mul_le_mul_of_nonneg_left hprod N.epsilon_pos.le)
  simpa only [T, aLa, mul_comm] using hfinal
omit [Qm M] [Qu M] [T2Space M] [T3Space M] in
theorem vbt (N : d9 g) :
    2 ≤ ⌊N.epsilon⁻¹⌋₊ := by
  apply (Nat.le_floor_iff (inv_nonneg.mpr N.epsilon_pos.le)).mpr
  have h := N.aiJ
  rw [← one_div, le_div_iff₀ N.epsilon_pos]
  norm_num
  linarith
end PoincareMT.d9
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.ae2
theorem lm4
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {U : Set M}
    (shape : ae6) (ell upper : aZ → ℝ)
    (hell : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ell)
    (j4 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ upper)
    (oT : ∀ q : aZ, ell q < upper q)
    (P : OpenPartialHomeomorph M e8)
    (hsource : P.source = U)
    (htarget : P.target = match shape with
      | .finite _ _ => {z | ell z.1 < z.2 ∧ z.2 < upper z.1}
      | .forward _ => {z | ell z.1 < z.2}
      | .backward _ => {z | z.2 < upper z.1}
      | .aD7 => univ)
    (hP : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ P P.source)
    (hPi : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      P.symm P.target) :
    let phi : aZ → ℝ → ℝ := fun q t => match shape with
      | .finite _ _ => ell q + (upper q - ell q) * t
      | .forward _ => ell q + t / (1 - t)
      | .backward _ => upper q - (1 - t) / t
      | .aD7 => Real.tan (Real.pi * (t - 1 / 2))
    let psi : aZ → ℝ → ℝ := fun q s => match shape with
      | .finite _ _ => (s - ell q) / (upper q - ell q)
      | .forward _ => (s - ell q) / (1 + (s - ell q))
      | .backward _ => 1 / (1 + (upper q - s))
      | .aD7 => Real.arctan s / Real.pi + 1 / 2
    let middle : aZ → ℝ := fun q => match shape with
      | .finite _ _ => (ell q + upper q) / 2
      | .forward _ => ell q + 1
      | .backward _ => upper q - 1
      | .aD7 => 0
    ∃ T : ae2 U,
      (∀ z : e8,
        T.coordinate z = P.symm (z.1, phi z.1 z.2)) ∧
      (∀ x : M, T.inverse x = ((P x).1, psi (P x).1 (P x).2)) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ middle ∧
      (∀ q : aZ, (q, middle q) ∈ P.target) ∧
      T.asu = range (fun q : aZ => P.symm (q, middle q)) := by
  let phi : aZ → ℝ → ℝ := fun q t => match shape with
    | .finite _ _ => ell q + (upper q - ell q) * t
    | .forward _ => ell q + t / (1 - t)
    | .backward _ => upper q - (1 - t) / t
    | .aD7 => Real.tan (Real.pi * (t - 1 / 2))
  let psi : aZ → ℝ → ℝ := fun q s => match shape with
    | .finite _ _ => (s - ell q) / (upper q - ell q)
    | .forward _ => (s - ell q) / (1 + (s - ell q))
    | .backward _ => 1 / (1 + (upper q - s))
    | .aD7 => Real.arctan s / Real.pi + 1 / 2
  let middle : aZ → ℝ := fun q => match shape with
    | .finite _ _ => (ell q + upper q) / 2
    | .forward _ => ell q + 1
    | .backward _ => upper q - 1
    | .aD7 => 0
  change ∃ T : ae2 U,
    (∀ z : e8, T.coordinate z = P.symm (z.1, phi z.1 z.2)) ∧
    (∀ x : M, T.inverse x = ((P x).1, psi (P x).1 (P x).2)) ∧
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ middle ∧
    (∀ q : aZ, (q, middle q) ∈ P.target) ∧
    T.asu = range (fun q : aZ => P.symm (q, middle q))
  have hw (q : aZ) : 0 < upper q - ell q := sub_pos.mpr (oT q)
  have hangle {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      Real.pi * (t - 1 / 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith [Real.pi_pos, ht.1, ht.2]
  have oQO (q : aZ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      (q, phi q t) ∈ P.target := by
    rw [htarget]
    cases shape with
    | finite a b =>
      change ell q < ell q + (upper q - ell q) * t ∧
        ell q + (upper q - ell q) * t < upper q
      constructor <;>
        nlinarith [mul_pos (hw q) ht.1, mul_pos (hw q) (sub_pos.mpr ht.2)]
    | forward a =>
      change ell q < ell q + t / (1 - t)
      have hh := div_pos ht.1 (sub_pos.mpr ht.2)
      linarith
    | backward b =>
      change upper q - (1 - t) / t < upper q
      have hh := div_pos (sub_pos.mpr ht.2) ht.1
      linarith
    | aD7 => exact mem_univ _
  have vbM (q : aZ) (s : ℝ) (hs : (q, s) ∈ P.target) :
      psi q s ∈ Ioo (0 : ℝ) 1 := by
    rw [htarget] at hs
    cases shape with
    | finite a b =>
      change ell q < s ∧ s < upper q at hs
      change 0 < (s - ell q) / (upper q - ell q) ∧
        (s - ell q) / (upper q - ell q) < 1
      refine ⟨div_pos (sub_pos.mpr hs.1) (hw q), (div_lt_one (hw q)).mpr ?_⟩
      linarith [hs.2]
    | forward a =>
      change ell q < s at hs
      have hv : 0 < s - ell q := sub_pos.mpr hs
      have hd : 0 < 1 + (s - ell q) := by linarith
      change 0 < (s - ell q) / (1 + (s - ell q)) ∧
        (s - ell q) / (1 + (s - ell q)) < 1
      exact ⟨div_pos hv hd, (div_lt_one hd).mpr (by linarith)⟩
    | backward b =>
      change s < upper q at hs
      have hv : 0 < upper q - s := sub_pos.mpr hs
      have hd : 0 < 1 + (upper q - s) := by linarith
      change 0 < 1 / (1 + (upper q - s)) ∧ 1 / (1 + (upper q - s)) < 1
      exact ⟨div_pos zero_lt_one hd, (div_lt_one hd).mpr (by linarith)⟩
    | aD7 =>
      have ha := Real.arctan_mem_Ioo s
      have hlo : -(1 / 2 : ℝ) < Real.arctan s / Real.pi :=
        (lt_div_iff₀ Real.pi_pos).mpr (by linarith [ha.1])
      have hhi : Real.arctan s / Real.pi < (1 / 2 : ℝ) :=
        (div_lt_iff₀ Real.pi_pos).mpr (by linarith [ha.2])
      change 0 < Real.arctan s / Real.pi + 1 / 2 ∧
        Real.arctan s / Real.pi + 1 / 2 < 1
      exact ⟨by linarith, by linarith⟩
  have vbN (q : aZ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      psi q (phi q t) = t := by
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    cases shape with
    | finite a b =>
      dsimp only [phi, psi]
      field_simp [(hw q).ne']; ring
    | forward a =>
      dsimp only [phi, psi]
      field_simp [ht1]; ring
    | backward b =>
      dsimp only [phi, psi]
      field_simp [ht0]; ring
    | aD7 =>
      dsimp only [phi, psi]
      rw [Real.arctan_tan (hangle ht).1 (hangle ht).2]
      field_simp [Real.pi_pos.ne']; ring
  have vbO (q : aZ) (s : ℝ) (hs : (q, s) ∈ P.target) :
      phi q (psi q s) = s := by
    rw [htarget] at hs
    cases shape with
    | finite a b =>
      dsimp only [phi, psi]
      field_simp [(hw q).ne']; ring
    | forward a =>
      change ell q < s at hs
      have hd : 1 + (s - ell q) ≠ 0 := ne_of_gt (by linarith)
      dsimp only [phi, psi]
      field_simp [hd]; ring
    | backward b =>
      change s < upper q at hs
      have hd : 1 + (upper q - s) ≠ 0 := ne_of_gt (by linarith)
      dsimp only [phi, psi]
      field_simp [hd]; ring
    | aD7 =>
      dsimp only [phi, psi]
      have heq : Real.pi * (Real.arctan s / Real.pi + 1 / 2 - 1 / 2) =
          Real.arctan s := by
        field_simp [Real.pi_pos.ne']
        ring
      rw [heq, Real.tan_arctan]
  let IC := (𝓡 2).prod 𝓘(ℝ, ℝ)
  let Omega : Set e8 := univ ×ˢ Ioo (0 : ℝ) 1
  let dQ : e8 → e8 := fun z => (z.1, phi z.1 z.2)
  let Psi : e8 → e8 := fun z => (z.1, psi z.1 z.2)
  have he : ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun z : e8 => ell z.1) :=
    hell.comp contMDiff_fst
  have hu : ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun z : e8 => upper z.1) :=
    j4.comp contMDiff_fst
  have hs : ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun z : e8 => z.2) :=
    contMDiff_snd
  have k5S : ContMDiffOn IC 𝓘(ℝ, ℝ) ∞
      (fun z : e8 => phi z.1 z.2) Omega := by
    cases shape with
    | finite a b => exact (he.add ((hu.sub he).mul hs)).contMDiffOn
    | forward a =>
      exact he.contMDiffOn.add (hs.contMDiffOn.div₀
        (contMDiffOn_const.sub hs.contMDiffOn) (fun z hz => (sub_pos.mpr hz.2.2).ne'))
    | backward b =>
      exact hu.contMDiffOn.sub ((contMDiffOn_const.sub hs.contMDiffOn).div₀
        hs.contMDiffOn (fun z hz => hz.2.1.ne'))
    | aD7 =>
      have ha : ContMDiff IC 𝓘(ℝ, ℝ) ∞
          (fun z : e8 => Real.pi * (z.2 - 1 / 2)) :=
        contMDiff_const.mul (hs.sub contMDiff_const)
      intro z hz
      have ht : ContDiffAt ℝ ∞ Real.tan (Real.pi * (z.2 - 1 / 2)) :=
        Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo (hangle hz.2)).ne'
      exact ht.comp_contMDiffWithinAt
        (f := fun w : e8 => Real.pi * (w.2 - 1 / 2))
        (ha z).contMDiffWithinAt
  have vbP : ContMDiffOn IC 𝓘(ℝ, ℝ) ∞
      (fun z : e8 => psi z.1 z.2) P.target := by
    cases shape with
    | finite a b =>
      exact ((hs.sub he).div₀ (hu.sub he) (fun z => (hw z.1).ne')).contMDiffOn
    | forward a =>
      apply (hs.contMDiffOn.sub he.contMDiffOn).div₀
        (contMDiffOn_const.add (hs.contMDiffOn.sub he.contMDiffOn))
      intro z hz
      have hh : ell z.1 < z.2 := by simpa only [htarget, mem_ofPred_eq] using hz
      change 1 + (z.2 - ell z.1) ≠ 0
      linarith
    | backward b =>
      apply contMDiffOn_const.div₀
        (contMDiffOn_const.add (hu.contMDiffOn.sub hs.contMDiffOn))
      intro z hz
      have hh : z.2 < upper z.1 := by simpa only [htarget, mem_ofPred_eq] using hz
      change 1 + (upper z.1 - z.2) ≠ 0
      linarith
    | aD7 =>
      exact (((Real.contDiff_arctan.comp_contMDiff hs).div₀ contMDiff_const
        (fun _ => Real.pi_pos.ne')).add contMDiff_const).contMDiffOn
  have aaV : ContMDiffOn IC IC ∞ dQ Omega := contMDiffOn_fst.prodMk k5S
  have aMq : ContMDiffOn IC IC ∞ Psi P.target := contMDiffOn_fst.prodMk vbP
  have lm5 : MapsTo dQ Omega P.target := fun z hz => oQO z.1 hz.2
  have vbQ : MapsTo Psi P.target Omega :=
    fun z hz => ⟨mem_univ _, vbM z.1 z.2 hz⟩
  have vbR : LeftInvOn Psi dQ Omega := by
    intro z hz
    exact Prod.ext rfl (vbN z.1 hz.2)
  have vbS : LeftInvOn dQ Psi P.target := by
    intro z hz
    exact Prod.ext rfl (vbO z.1 z.2 hz)
  let C : e8 → M := fun z => P.symm (dQ z)
  let D : M → e8 := fun x => Psi (P x)
  have d77 : MapsTo C Omega U := by
    intro z hz
    rw [← hsource]
    exact P.map_target (lm5 hz)
  have baD : MapsTo P U P.target := by
    intro x hx
    apply P.map_source
    rwa [hsource]
  have cIj : MapsTo D U Omega := fun x hx => vbQ (baD hx)
  have hleft : LeftInvOn D C Omega := by
    intro z hz
    change Psi (P (P.symm (dQ z))) = z
    rw [P.right_inv (lm5 hz)]
    exact vbR hz
  have hright : LeftInvOn C D U := by
    intro x hx
    change P.symm (dQ (Psi (P x))) = x
    rw [vbS (baD hx)]
    apply P.left_inv
    rwa [hsource]
  have bPr : ContMDiffOn IC (𝓡 3) ∞ C Omega := hPi.comp aaV lm5
  have cYD : ContMDiffOn (𝓡 3) IC ∞ D U := by
    apply aMq.comp _ baD
    simpa only [hsource] using hP
  let j : aZ × Ioo (0 : ℝ) 1 → e8 :=
    fun z => (z.1, z.2.1)
  have hj : Continuous j := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have b5h (z : aZ × Ioo (0 : ℝ) 1) : j z ∈ Omega :=
    ⟨mem_univ _, z.2.2⟩
  have vbT : Continuous (fun z : aZ × Ioo (0 : ℝ) 1 => C (j z)) :=
    bPr.continuousOn.comp_continuous hj b5h
  have dOL : Continuous (fun x : U => D x.1) :=
    cYD.continuousOn.comp_continuous continuous_subtype_val (fun x => x.2)
  let H : (aZ × Ioo (0 : ℝ) 1) ≃ₜ U :=
    { toFun := fun z => ⟨C (j z), d77 (b5h z)⟩
      invFun := fun x => ((D x.1).1, ⟨(D x.1).2, (cIj x.2).2⟩)
      left_inv := by
        intro z
        have hh := hleft (b5h z)
        apply Prod.ext
        · exact congrArg (fun w : e8 => w.1) hh
        · exact Subtype.ext (congrArg (fun w : e8 => w.2) hh)
      right_inv := by
        intro x
        apply Subtype.ext
        exact hright x.2
      continuous_toFun := vbT.subtype_mk (fun z => d77 (b5h z))
      continuous_invFun := dOL.fst.prodMk
        (dOL.snd.subtype_mk (fun x => (cIj x.2).2)) }
  let T : ae2 U :=
    { homeomorph := H
      coordinate := C
      aLn := fun _ => rfl
      av5 := bPr
      inverse := D
      auh := fun x hx => cIj hx
      tA := hleft
      z7 := hright
      yF := cYD }
  have agG : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ middle := by
    cases shape with
    | finite a b => exact (hell.add j4).div₀ contMDiff_const (fun _ => by norm_num)
    | forward a => exact hell.add contMDiff_const
    | backward b => exact j4.sub contMDiff_const
    | aD7 => exact contMDiff_const
  have hmid (q : aZ) : phi q (1 / 2) = middle q := by
    cases shape with
    | finite a b => norm_num [phi, middle]; ring
    | forward a => norm_num [phi, middle]
    | backward b => norm_num [phi, middle]
    | aD7 => norm_num [phi, middle]
  refine ⟨T, fun _ => rfl, fun _ => rfl, agG, ?_, ?_⟩
  · intro q
    rw [← hmid q]
    exact oQO q ⟨by norm_num, by norm_num⟩
  · change C '' (univ ×ˢ ({1 / 2} : Set ℝ)) =
      range (fun q : aZ => P.symm (q, middle q))
    ext x
    constructor
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have ht' : t = 1 / 2 := ht
      subst t
      exact ⟨q, by simp only [C, dQ, hmid]⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(q, 1 / 2), ⟨mem_univ _, rfl⟩, by simp only [C, dQ, hmid]⟩
end PoincareMT.ae2
end
section
open scoped BigOperators
namespace PoincareMT
theorem oQG
    (u : ℝ) (q : aZ) (p : n6) (s : ℝ) :
    ab6 u (chartAt (Qa ℝ (Fin 2)) q) (p + (0, s)) =
      ab6 u (chartAt (Qa ℝ (Fin 2)) q) p := by
  ext a b
  simp only [bS4, Prod.fst_add, add_zero]
private theorem lm1
    (u : ℝ) (q : aZ) (p : n6) (s : ℝ)
    (a b : Fin 3) :
    fderiv ℝ (fun x => ab6 u
      (chartAt (Qa ℝ (Fin 2)) q) x a b) (p + (0, s)) =
    fderiv ℝ (fun x => ab6 u
      (chartAt (Qa ℝ (Fin 2)) q) x a b) p := by
  have h := fderiv_comp_add_right (𝕜 := ℝ)
    (f := fun x => ab6 u
      (chartAt (Qa ℝ (Fin 2)) q) x a b) (x := p) (0, s)
  simpa only [oQG] using h.symm
theorem vbB
    (u : ℝ) (q : aZ) (p : n6) (s : ℝ)
    (a b d : Fin 3) :
    akc u (chartAt (Qa ℝ (Fin 2)) q)
        (p + (0, s)) a b d =
      akc u (chartAt (Qa ℝ (Fin 2)) q) p a b d := by
  simp only [akc, oQG,
    lm1]
theorem vbC
    (q : aZ) (s : ℝ) (a b d : Fin 3) :
    fderiv ℝ (fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q) p a b d) (0, s) =
    fderiv ℝ (fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q) p a b d) 0 := by
  have h := fderiv_comp_add_right (𝕜 := ℝ)
    (f := fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q) p a b d)
    (x := (0 : n6)) (0, s)
  simpa only [vbB, zero_add] using h.symm
theorem vbD :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : aZ) (s : ℝ) (a b d i : Fin 3),
      |fderiv ℝ (fun p => akc 0
          (chartAt (Qa ℝ (Fin 2)) q) p a b d) (0, s)
          (oK i)| ≤ D := by
  classical
  rcases isEmpty_or_nonempty aZ with he | hn
  · let := he
    exact ⟨1, zero_lt_one, fun q => isEmptyElim q⟩
  let q₀ : aZ := hn.some
  let A : Fin 3 × Fin 3 × Fin 3 × Fin 3 → ℝ := fun a =>
    |fderiv ℝ (fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q₀) p a.1 a.2.1 a.2.2.1) 0
        (oK a.2.2.2)|
  refine ⟨1 + ∑ a, A a, by positivity, ?_⟩
  intro q s a b d i
  rw [vbC,
    fgO 0 q₀ q]
  exact (Finset.single_le_sum (f := A) (fun _ _ => abs_nonneg _) (Finset.mem_univ
    (a, b, d, i))).trans (le_add_of_nonneg_left zero_le_one)
end PoincareMT
end
section
open scoped BigOperators
namespace PoincareMT
noncomputable def bCM :
    n6 ≃L[ℝ] n6 :=
  (ContinuousLinearEquiv.refl ℝ (Qa ℝ (Fin 2))).prodCongr
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv
def bfM (i : Fin 3) : ℝ := if i = 2 then -1 else 1
theorem oQs (i : Fin 3) :
    bCM (oK i) =
      bfM i • oK i := by
  fin_cases i <;> simp [bCM, oK,
    bfM]
theorem oQu
    (f : n6 → ℝ) (a : ℝ)
    (p : n6) (i : Fin 3) :
    fderiv ℝ (fun x => a * f (bCM x)) p
        (oK i) =
      a * bfM i * fderiv ℝ f
        (bCM p) (oK i) := by
  change fderiv ℝ (a • (f ∘ bCM)) p
    (oK i) = _
  rw [fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply,
    bCM.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, oQs, map_smul,
    smul_eq_mul]
  ring
theorem oQr
    (q : aZ) (p : n6) (a b : Fin 3) :
    ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p a b =
      bfM a * bfM b *
        ab6 0 (chartAt (Qa ℝ (Fin 2)) q)
          (bCM p) a b := by
  fin_cases a <;> fin_cases b <;>
    simp [bS4, bCM,
      oK, bfM]
theorem oQv
    (q : aZ) (p : n6) (a b : Fin 3) :
    (ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p)⁻¹ a b =
      bfM a * bfM b *
        (ab6 0 (chartAt (Qa ℝ (Fin 2)) q)
          (bCM p))⁻¹ a b := by
  have hdiag (x : n6) :
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q) x =
        Matrix.diagonal ![32 / (‖x.1‖ ^ 2 + 4) ^ 2,
          32 / (‖x.1‖ ^ 2 + 4) ^ 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bS4, oK,
        Matrix.diagonal, EuclideanSpace.inner_single_left] <;> ring
  rw [hdiag, hdiag, Matrix.inv_diagonal, Matrix.inv_diagonal]
  fin_cases a <;> fin_cases b <;>
    simp [bCM, bfM, Matrix.diagonal]
theorem vbh
    (q : aZ) (p : n6) (a b d : Fin 3) :
    akc 0 (chartAt (Qa ℝ (Fin 2)) q) p a b d =
      bfM a * bfM b * bfM d *
        akc 0 (chartAt (Qa ℝ (Fin 2)) q)
          (bCM p) a b d := by
  let G := ab6 0 (chartAt (Qa ℝ (Fin 2)) q)
  let J := bCM
  let σ := bfM
  have hσ (j : Fin 3) : σ j ^ 2 = 1 := by
    fin_cases j <;> norm_num [σ, bfM]
  have hD (i j k : Fin 3) :
      fderiv ℝ (fun x => G x i j) p (oK k) =
        σ i * σ j * σ k * fderiv ℝ (fun x => G x i j)
          (J p) (oK k) := by
    have hfun : (fun x => G x i j) = (fun x => σ i * σ j * G (J x) i j) := by
      funext x
      exact oQr q x i j
    calc
      _ = fderiv ℝ (fun x => σ i * σ j * G (J x) i j) p
          (oK k) := congrArg
        (fun f : n6 → ℝ =>
          fderiv ℝ f p (oK k)) hfun
      _ = _ := oQu
        (fun x => G x i j) (σ i * σ j) p k
  change (1 / 2 : ℝ) * ∑ j : Fin 3, (G p)⁻¹ a j *
    (fderiv ℝ (fun x => G x d j) p (oK b) +
      fderiv ℝ (fun x => G x b j) p (oK d) -
      fderiv ℝ (fun x => G x b d) p (oK j)) =
    σ a * σ b * σ d * ((1 / 2 : ℝ) * ∑ j : Fin 3, (G (J p))⁻¹ a j *
      (fderiv ℝ (fun x => G x d j) (J p) (oK b) +
        fderiv ℝ (fun x => G x b j) (J p) (oK d) -
        fderiv ℝ (fun x => G x b d) (J p) (oK j)))
  calc
    _ = (1 / 2 : ℝ) * ∑ j : Fin 3, σ a * σ b * σ d * ((G (J p))⁻¹ a j *
        (fderiv ℝ (fun x => G x d j) (J p) (oK b) +
          fderiv ℝ (fun x => G x b j) (J p) (oK d) -
          fderiv ℝ (fun x => G x b d) (J p) (oK j))) := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [show (G p)⁻¹ a j = σ a * σ j * (G (J p))⁻¹ a j from
        oQv q p a j, hD, hD, hD]
      calc
        _ = σ j ^ 2 * (σ a * σ b * σ d * ((G (J p))⁻¹ a j *
            (fderiv ℝ (fun x => G x d j) (J p) (oK b) +
              fderiv ℝ (fun x => G x b j) (J p) (oK d) -
              fderiv ℝ (fun x => G x b d) (J p)
                (oK j)))) := by ring
        _ = _ := by rw [hσ, one_mul]
    _ = _ := by rw [← Finset.mul_sum]; ring
end PoincareMT
end
section
open scoped Manifold ContDiff
open Set Metric
namespace PoincareMT.M25.abJ
abbrev E3 := Qa ℝ (Fin 3)
abbrev E2 := Qa ℝ (Fin 2)
noncomputable def azv (A : E3 ≃ₗᵢ[ℝ] E3) (x : aZ) : aZ :=
  ⟨A x.1, by
    rw [mem_sphere_zero_iff_norm, A.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.2⟩
structure cgm (f : aZ → aZ) where
  isometry : E3 ≃ₗᵢ[ℝ] E3
  isotopy : ℝ → aZ → aZ
  jCf : Qs (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
    (fun p : ℝ × aZ => isotopy p.1 p.2)
  jCg : ∀ t : ℝ, ∃ g : Qx (𝓡 2) (𝓡 2)
    aZ aZ ∞, ∀ x, g x = isotopy t x
  jCh : ∀ x, isotopy 0 x = azv isometry x
  ie6 : ∀ x, isotopy 1 x = f x
def cgn : Prop :=
  ∀ f : Qx (𝓡 2) (𝓡 2) aZ aZ ∞,
    Nonempty (cgm f)
structure aY1 (ψ : aZ × ℝ → E3) (δ : ℝ) where
  side : ℝ
  dBP : side * side = 1
  inside : Set E3
  cl3 : IsOpen inside
  jCi : Bornology.IsBounded inside
  fg4 : IsConnected inside
  oRj : Disjoint inside (ψ '' (univ ×ˢ {0}))
  gya : IsConnected (univ \ (inside ∪ ψ '' (univ ×ˢ {0})))
  d8f : (fun p : aZ × ℝ => ψ (p.1, side * p.2)) ''
    (univ ×ˢ Ioo (-1) 0) ⊆ inside
  radius : ℝ
  chart : E3 → E3
  amf : Qx (𝓡 2) (𝓡 2) aZ aZ ∞
  radial : ℝ → ℝ
  a4n : Qk ℝ ∞ chart (ball 0 radius)
  jCj : InjOn chart (ball 0 radius)
  ie7 : chart '' ball 0 radius =
    inside ∪ (fun p : aZ × ℝ => ψ (p.1, side * p.2)) '' (univ ×ˢ Ico 0 1)
  ctO : ∃ Ψ : E3 → E3, Qk ℝ ∞ Ψ (chart '' ball 0 radius) ∧
    ∀ x ∈ ball 0 radius, Ψ (chart x) = x
  bjd : StrictMonoOn radial (Ico δ 1)
  bqT : ∀ s ∈ Ico δ 1, 0 < radial s
  cIm : ∀ s ∈ Ico δ 1, radial s < radius
  cRC : ∀ (q : aZ) (s : ℝ), s ∈ Ico δ 1 →
    chart (radial s • (amf q).1) = ψ (q, side * s)
def bIR (ψ : aZ × ℝ → E3) : Prop :=
  Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞ ψ (univ ×ˢ Ioo (-1) 1) ∧
    InjOn ψ (univ ×ˢ Ioo (-1) 1) ∧
    ∀ z ∈ (univ ×ˢ Ioo (-1 : ℝ) 1 : Set (aZ × ℝ)),
      Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ψ z)
def ca5 : Prop :=
  ∀ ψ : aZ × ℝ → E3, bIR ψ →
    ∀ δ : ℝ, 0 < δ → δ < 1 → Nonempty (aY1 ψ δ)
end PoincareMT.M25.abJ
end
section
open Set Filter
open scoped Topology
universe u
namespace PoincareMT
theorem uO.vfT
    (F : uO.{u}) (t : ℝ)
    (K : Set (F.slice t).carrier) (hK : Ql K) :
    ∃ B : Finset {b : F.alS // t ∈ (F.box b).interval},
      K ⊆ ⋃ b ∈ B, range ((F.box b.val).forward t b.property) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ F.interval, |s - t| < δ →
        ∀ b ∈ B, s ∈ (F.box b.val).interval := by
  obtain ⟨B, hB⟩ := hK.elim_finite_subcover
    (fun b : {b : F.alS // t ∈ (F.box b).interval} =>
      range ((F.box b.val).forward t b.property))
    (fun b => ((F.box b.val).az5 t b.property).isOpen_range) (by
      intro x _
      obtain ⟨b, ht, y, hy⟩ := F.bIK t x
      exact mem_iUnion.mpr ⟨⟨b, ht⟩, y, hy⟩)
  have agh : {s : ℝ | ∀ b ∈ B, s ∈ (F.box b.val).interval} ∈
      𝓝[F.interval] t := by
    apply (eventually_all_finset B).mpr
    intro b _
    obtain ⟨V, hV, hI⟩ := (F.box b.val).bi9
    have htV : t ∈ V := by
      have ht := b.property
      rw [hI] at ht
      exact ht.2
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hV.mem_nhds htV)] with s hs hsV
    rw [hI]
    exact ⟨hs, hsV⟩
  obtain ⟨δ, hδ, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp agh
  refine ⟨B, hB, δ, hδ, fun s hs hst => hlocal ⟨?_, hs⟩⟩
  simpa only [Metric.mem_ball, Real.dist_eq] using hst
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem uO.vfP
    (F : uO.{u}) (b : F.alS)
    (t : ℝ) (ht : t ∈ (F.box b).interval) (x : (F.box b).carrier.carrier) :
    F.scalar ⟨t, (F.box b).forward t ht x⟩ =
      ((F.box b).flow.connection t).aF x := by
  symm
  exact ((F.box b).flow.connection t).av9
    (F.connection t) isOpen_univ ((F.box b).aa6 t ht).contMDiffOn
    (fun y _ v w => ((F.box b).amg t ht y v w).symm) (mem_univ x)
theorem bY.vfQ
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {J : Set ℝ} (G : bY n M J) (P : kD.{u}) :
    Qw (fun z : J × M => (G.connection z.1.1).aF z.2) := by
  have hscalar : Qj
      (fun z : ℝ × M => (G.connection z.1).aF z.2) (J ×ˢ univ) :=
    (P.azp n M J G).continuousOn
  have hmap : Qw (fun z : J × M => (z.1.val, z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact hscalar.comp_continuous (f := fun z : J × M => (z.1.val, z.2)) hmap
    (fun z => ⟨z.1.property, mem_univ z.2⟩)
theorem uO.vfR
    (F : uO.{u}) (P : kD.{u}) :
    Qw F.scalar := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  obtain ⟨b, ht, y, rfl⟩ := F.bIK t x
  apply ((F.ctu b).continuousAt_iff
    (x := (⟨t, ht⟩, y)) (g := F.scalar)).mp
  have hR := (F.box b).flow.vfQ P
  simpa only [Function.comp_def, F.vfP] using
    hR.continuousAt (x := (⟨t, ht⟩, y))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nF
theorem oTi
    {B C : abl} {a b : ℝ}
    (h : ∀ z : e8, z.2 ∈ Ioo a b → ∀ v w, B z v w = C z v w)
    (c : Jg aZ (Qa ℝ (Fin 2)))
    {p : n6} (hp : p.2 ∈ Ioo a b) (i j : Fin 3) :
    vh B c p i j = vh C c p i j :=
  h (c.symm p.1, p.2) hp _ _
theorem vhD
    {B C : abl} {a b : ℝ}
    (h : ∀ z : e8, z.2 ∈ Ioo a b → ∀ v w, B z v w = C z v w)
    (u : ℝ) (c : Jg aZ (Qa ℝ (Fin 2)))
    (k : ℕ) {p : n6} (hp : p.2 ∈ Ioo a b) :
    abt u c B k p =
      abt u c C k p := by
  induction k generalizing p with
  | zero =>
      funext v
      simp only [abt, oTi h c hp]
  | succ k ih =>
      funext v
      have heq : (fun q => abt u c B k q
          (fun i => v i.succ)) =ᶠ[𝓝 p]
          (fun q => abt u c C k q (fun i => v i.succ)) := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds hp)] with q hq
        exact congrFun (ih hq) _
      have hd := heq.fderiv_eq (𝕜 := ℝ)
      simp only [abt, awk, ih hp]
      apply congrArg (fun r : ℝ => r - _)
      exact congrArg (fun L : n6 →L[ℝ] ℝ =>
        L (oK (v 0))) hd
theorem vhE
    {B C : abl} {a b : ℝ}
    (h : ∀ z : e8, z.2 ∈ Ioo a b → ∀ v w, B z v w = C z v w)
    (u : ℝ) (k : ℕ) {z : e8} (hz : z.2 ∈ Ioo a b) :
    ah1 u B k z = ah1 u C k z := by
  unfold ah1
  apply Finset.sum_congr rfl
  intro j _
  rw [vhD h u _ j hz]
theorem vhF {epsilon : ℝ}
    {B C : abl} (hB : akJ epsilon B)
    (h : ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w, B z v w = C z v w) : akJ epsilon C := by
  intro q i j
  exact (hB q i j).congr (fun p hp =>
    (oTi h _ hp.2 i j).symm)
theorem jCL {epsilon u : ℝ} {B C : abl}
    (hB : acF epsilon u B)
    (h : ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w, B z v w = C z v w) : acF epsilon u C := by
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := hB
  refine ⟨vhF hsmooth h, bound, hbound, ?_⟩
  intro z hz
  rw [← vhE h u _ hz]
  exact nQ z hz
end PoincareMT.nF
end
section
universe u
namespace PoincareMT
namespace abI
variable {F : uO.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem vhB (e : abI F C origin scale I U)
    (s : ℝ) (hs : s ∈ I) (x : C.carrier) : origin + s / scale ∈ F.interval :=
  (F.aXf _).mp ⟨e.forward s hs x⟩
end abI
theorem zS.oSN
    {F : uO.{u}} {t epsilon : ℝ}
    (N : zS F t epsilon)
    {s : ℝ} (hs : s ∈ Set.Ioc (-1 : ℝ) 0) :
    t + s / (N.scale⁻¹ ^ 2) ∈ F.interval :=
  N.alC.vhB s hs N.center
end PoincareMT
end
section
open Set Function Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.nF
variable (F : uO.{u}) {ι : Type v} (b : ι → F.alS)
def dnJ (t : ℝ) (ht : ∀ i, t ∈ (F.box (b i)).interval)
    (q : Σ i, (F.box (b i)).carrier.carrier) : (F.slice t).carrier :=
  (F.box (b q.1)).forward t (ht q.1) q.2
theorem vhp (t : ℝ) (ht : ∀ i, t ∈ (F.box (b i)).interval) :
    range (dnJ F b t ht) = ⋃ i, range ((F.box (b i)).forward t (ht i)) := by
  ext x
  constructor
  · rintro ⟨⟨i, y⟩, hy⟩
    exact mem_iUnion.mpr ⟨i, y, hy⟩
  · intro hx
    obtain ⟨i, y, hy⟩ := mem_iUnion.mp hx
    exact ⟨⟨i, y⟩, hy⟩
theorem vhq (t : ℝ) (ht : ∀ i, t ∈ (F.box (b i)).interval) :
    IsOpen (range (dnJ F b t ht)) := by
  rw [vhp]
  exact isOpen_iUnion fun i => ((F.box (b i)).az5 t (ht i)).isOpen_range
noncomputable def cgr (s t : ℝ)
    (hs : ∀ i, s ∈ (F.box (b i)).interval) (ht : ∀ i, t ∈ (F.box (b i)).interval)
    (htF : t ∈ F.interval) : (F.slice s).carrier → (F.slice t).carrier :=
  Function.extend (dnJ F b s hs) (dnJ F b t ht)
    (fun _ => Classical.choice ((F.aXf t).mpr htF))
theorem gyn (s t : ℝ)
    (hs : ∀ i, s ∈ (F.box (b i)).interval) (ht : ∀ i, t ∈ (F.box (b i)).interval)
    (htF : t ∈ F.interval) (i : ι) (x : (F.box (b i)).carrier.carrier) :
    cgr F b s t hs ht htF ((F.box (b i)).forward s (hs i) x) =
      (F.box (b i)).forward t (ht i) x := by
  have hf : (dnJ F b t ht).FactorsThrough (dnJ F b s hs) := by
    intro a c h
    exact F.aAZ (b a.1) (b c.1) s (hs a.1) (hs c.1)
      a.2 c.2 h t (ht a.1) (ht c.1)
  exact hf.extend_apply _ ⟨i, x⟩
theorem vhr (s t : ℝ)
    (hs : ∀ i, s ∈ (F.box (b i)).interval) (ht : ∀ i, t ∈ (F.box (b i)).interval)
    (hsF : s ∈ F.interval) (htF : t ∈ F.interval) :
    LeftInvOn (cgr F b t s ht hs hsF) (cgr F b s t hs ht htF)
      (range (dnJ F b s hs)) := by
  rintro _ ⟨⟨i, x⟩, rfl⟩
  change cgr F b t s ht hs hsF
    (cgr F b s t hs ht htF ((F.box (b i)).forward s (hs i) x)) = _
  rw [gyn, gyn]
  rfl
theorem vfU (s t : ℝ)
    (hs : ∀ i, s ∈ (F.box (b i)).interval) (ht : ∀ i, t ∈ (F.box (b i)).interval)
    (htF : t ∈ F.interval) :
    Qg (𝓡 3) (𝓡 3) ∞ (cgr F b s t hs ht htF)
      (range (dnJ F b s hs)) := by
  rintro _ ⟨⟨i, x⟩, rfl⟩
  have hopen := ((F.box (b i)).az5 s (hs i)).isOpen_range
  have hinv := ((F.box (b i)).yF s (hs i)).contMDiffAt
    (hopen.mem_nhds ⟨x, rfl⟩)
  have hcomp := ((F.box (b i)).aa6 t (ht i) _).comp _ hinv
  apply (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hopen.mem_nhds ⟨x, rfl⟩] with y hy
  obtain ⟨z, rfl⟩ := hy
  rw [gyn, Function.comp_apply, (F.box (b i)).tA s (hs i) z]
end PoincareMT.nF
end
section
universe u
namespace PoincareMT
theorem cIf.oO8
    {F : uO.{u}} {epsilon C Q Q' s : ℝ}
    (h : cIf F epsilon C Q s)
    (hQ : Q ≤ Q') : cIf F epsilon C Q' s := by
  intro y hy
  exact h y (hQ.trans hy)
theorem c0I.bsk
    {F : uO.{u}} {epsilon C s t : ℝ}
    {x : (F.slice t).carrier} {y : (F.slice s).carrier}
    (h : c0I F epsilon C t x)
    (hst : s ≤ t) (hscalar : F.scalar ⟨t, x⟩ ≤ F.scalar ⟨s, y⟩) :
    c0I F epsilon C s y := by
  intro v hv hvs a hav
  obtain ⟨w, hw, haw, hwv, sO⟩ := h v hv (hvs.trans hst) a hav
  refine ⟨w, hw, haw, hwv, sO.oO8 ?_⟩
  exact mul_le_mul_of_nonneg_left hscalar (by norm_num)
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem aO.d8o {g : RiemannianMetric n M}
    (D D' : aO g) (x : M) :
    D.aF x = D'.aF x := by
  simp only [aO.aF, aO.e4,
    D.bHY D']
end PoincareMT
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qm M] [Qu M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem d8q (N : nJ g) : N.core ⊆ N.carrier := by
  rw [N.ar6]
  exact interior_subset.trans (by rw [N.al8]; exact sdiff_subset)
theorem ls2 (N : nJ g) : 1 < N.aan := by
  obtain ⟨x, hx⟩ := N.aA1
  have hxN := N.d8q hx
  obtain ⟨b, hb, hratio⟩ := N.aKj
  have hself := hratio x hxN x hxN
  have hpos := N.ahx x hxN
  have cX8 : 1 ≤ b := by nlinarith
  exact cX8.trans_lt hb
theorem jEs (N : nJ g) (D : aO g)
    {x : M} (hx : x ∈ N.carrier) : 0 < D.aF x := by
  rw [← N.connection.d8o D x]
  exact N.ahx x hx
theorem vuA (N : nJ g) (D : aO g)
    {x y : M} (hx : x ∈ N.carrier) (hy : y ∈ N.carrier) :
    D.aF y < N.aan * D.aF x := by
  obtain ⟨b, hb, hratio⟩ := N.aKj
  rw [← N.connection.d8o D x, ← N.connection.d8o D y]
  exact (hratio x hx y hy).trans_lt (mul_lt_mul_of_pos_right hb (N.ahx x hx))
theorem c05 (N : nJ g) (D : aO g)
    {C : ℝ} (hC : N.aan ≤ C)
    {x y : M} (hx : x ∈ N.carrier) (hy : y ∈ N.carrier) :
    D.aF y < C * D.aF x :=
  (N.vuA D hx hy).trans_le
    (mul_le_mul_of_nonneg_right hC (N.jEs D hx).le)
theorem vuq (N N' : nJ g)
    (hconn : IsPreconnected (N.carrier ∪ N'.carrier)) :
    (N.carrier ∩ N'.carrier).Nonempty := by
  obtain ⟨x, hx⟩ := N.aA1
  obtain ⟨y, hy⟩ := N'.aA1
  have hxN := N.d8q hx
  have hyN := N'.d8q hy
  obtain ⟨z, _, hz⟩ := hconn N.carrier N'.carrier N.rO N'.rO
    Subset.rfl ⟨x, Or.inl hxN, hxN⟩ ⟨y, Or.inr hyN, hyN⟩
  exact ⟨z, hz⟩
theorem lrO (N N' : nJ g) (D : aO g)
    {C : ℝ} (hC : N.aan ≤ C) (hC' : N'.aan ≤ C)
    (adq : (N.carrier ∩ N'.carrier).Nonempty)
    {x y : M} (hx : x ∈ N.carrier ∪ N'.carrier)
    (hy : y ∈ N.carrier ∪ N'.carrier) :
    D.aF y ≤ C ^ 2 * D.aF x := by
  have eHE : 1 < C := N.ls2.trans_le hC
  have hCpos : 0 < C := lt_trans zero_lt_one eHE
  obtain ⟨z, hz, hz'⟩ := adq
  have aap (K : nJ g) (hK : K.aan ≤ C)
      {a b : M} (ha : a ∈ K.carrier) (hb : b ∈ K.carrier) :
      D.aF b ≤ C ^ 2 * D.aF a := by
    have hpos := K.jEs D ha
    have hsq : C ≤ C ^ 2 := by nlinarith
    exact (K.c05 D hK ha hb).le.trans (mul_le_mul_of_nonneg_right hsq hpos.le)
  have mD (K L : nJ g) (hK : K.aan ≤ C)
      (hL : L.aan ≤ C) (hzK : z ∈ K.carrier) (hzL : z ∈ L.carrier)
      {a b : M} (ha : a ∈ K.carrier) (hb : b ∈ L.carrier) :
      D.aF b ≤ C ^ 2 * D.aF a := by
    calc
      D.aF b ≤ C * D.aF z := (L.c05 D hL hzL hb).le
      _ ≤ C * (C * D.aF a) :=
        mul_le_mul_of_nonneg_left (K.c05 D hK ha hzK).le hCpos.le
      _ = C ^ 2 * D.aF a := by ring
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact aap N hC hx hy
  · exact mD N N' hC hC' hz hz' hx hy
  · exact mD N' N hC' hC hz' hz hx hy
  · exact aap N' hC' hx hy
end PoincareMT.nJ
end
section
open Set Filter
open scoped ContDiff Topology NNReal
namespace PoincareMT.nF
variable {E : Type*} [Qc E] [Qh ℝ E] [CompleteSpace E]
theorem vic
    {D : ℝ × E → E} (hD : Qp ℝ ∞ D)
    {K : Set E} (hK : Ql K)
    (hsupport : ∀ t : ℝ, tsupport (fun x => D (t, x)) ⊆ K)
    {t₀ : ℝ} (hzero : ∀ x : E, D (t₀, x) = 0) :
    ∀ᶠ t in 𝓝 t₀, ∃ e : E ≃ₜ E,
      (e : E → E) = (fun x => x + D (t, x)) ∧
      Qp ℝ ∞ e ∧ Qp ℝ ∞ e.symm ∧
      ∀ x : E, x ∉ K → e x = x := by
  have adi (t : ℝ) : Qp ℝ ∞ (fun x : E => D (t, x)) :=
    hD.comp (contDiff_const.prodMk contDiff_id)
  have aox : Qp ℝ ∞
      (fun p : (ℝ × E) × E => D (p.1.1, p.2)) :=
    hD.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hderiv : Qw
      (fun p : ℝ × E => fderiv ℝ (fun x => D (p.1, x)) p.2) :=
    (aox.fderiv (n := ∞) contDiff_snd (by simp)).continuous
  have vid (x : E) : fderiv ℝ (fun y => D (t₀, y)) x = 0 := by
    have hz : (fun y => D (t₀, y)) = (fun _ : E => (0 : E)) := funext hzero
    rw [hz, fderiv_const_apply]
  obtain ⟨V, hV, lZ⟩ := hK.mem_uniformity_of_prod
    (f := fun t x => fderiv ℝ (fun y => D (t, y)) x)
    (s := (univ : Set ℝ)) hderiv.continuousOn (mem_univ t₀)
    (Metric.dist_mem_uniformity (by norm_num : (0 : ℝ) < 1 / 2))
  have hV' : V ∈ 𝓝 t₀ := by simpa only [nhdsWithin_univ] using hV
  filter_upwards [hV'] with t ht
  have cQ (x : E) : ‖fderiv ℝ (fun y => D (t, y)) x‖ ≤ (1 / 2 : ℝ) := by
    by_cases hx : x ∈ K
    · have hbound := lZ t ht x hx
      change dist (fderiv ℝ (fun y => D (t, y)) x)
        (fderiv ℝ (fun y => D (t₀, y)) x) < (1 / 2 : ℝ) at hbound
      rw [vid, dist_zero_right] at hbound
      exact hbound.le
    · rw [fderiv_of_notMem_tsupport ℝ (f := fun y => D (t, y))
        (fun h => hx (hsupport t h)), norm_zero]
      norm_num
  have hf : Qp ℝ ∞ (fun x : E => x + D (t, x)) :=
    contDiff_id.add (adi t)
  have dxI (x : E) :
      ‖fderiv ℝ (fun y : E => y + D (t, y)) x - ContinuousLinearMap.id ℝ E‖ ≤
        (1 / 2 : ℝ≥0) := by
    have hd : fderiv ℝ (fun y : E => y + D (t, y)) x =
        ContinuousLinearMap.id ℝ E + fderiv ℝ (fun y => D (t, y)) x :=
      ((hasFDerivAt_id x).add
        (((adi t).differentiable (by simp) x).hasFDerivAt)).fderiv
    rw [hd, add_sub_cancel_left]
    simpa using cQ x
  obtain ⟨e, he, hes, hei⟩ :=
    Poincare.Analysis.Calculus.guL
      hf (by norm_num : (1 / 2 : ℝ≥0) < 1) dxI
  refine ⟨e, he, hes, hei, ?_⟩
  intro x hx
  have hz : D (t, x) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => D (t, y))
      (fun h => hx (hsupport t h))
  change (e : E → E) x = x
  rw [he]
  change x + D (t, x) = x
  rw [hz, add_zero]
end PoincareMT.nF
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nF.iG
def avt :
    Qa ℝ (Fin 3) ≃L[ℝ] n6 :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 1)).trans
    ((ContinuousLinearEquiv.refl ℝ (Qa ℝ (Fin 2))).prodCongr
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)))
theorem fhh (v : Qa ℝ (Fin 3)) :
    avt v = (WithLp.toLp 2 ![v 0, v 1], v 2) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> rfl
  · rfl
theorem c03 (i : Fin 3) :
    avt (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      oK i := by
  rw [fhh]
  apply Prod.ext
  · ext j
    fin_cases i <;> fin_cases j <;>
      simp [oK, EuclideanSpace.basisFun_apply]
  · fin_cases i <;>
      simp [oK, EuclideanSpace.basisFun_apply]
def awU (s : ℝ) (x : Qa ℝ (Fin 3)) :
    n6 :=
  avt x + (0, s)
@[simp] theorem cAM (s : ℝ) :
    awU s 0 = (0, s) := by
  simp [awU]
theorem ePI (s : ℝ)
    (x : Qa ℝ (Fin 3)) :
    HasFDerivAt (awU s)
      avt.toContinuousLinearMap x := by
  exact avt.hasFDerivAt.add_const (0, s)
theorem ePJ (s : ℝ) :
    Qp ℝ ∞ (awU s) :=
  avt.contDiff.add contDiff_const
end PoincareMT.nF.iG
end
end
section
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.nF.iG
def cAR {X : ℕ → Type u} (d q : ∀ k, X k → ℝ) (r : ℝ) : Prop :=
  ∃ K : ℝ, ∀ᶠ k in atTop, ∀ x : X k, d k x < r → q k x ≤ K
theorem vqC {X : ℕ → Type u} {d q : ∀ k, X k → ℝ}
    {r s : ℝ} (h : cAR d q s) (hrs : r ≤ s) :
    cAR d q r := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, hK.mono fun k hk x hx => hk x (hx.trans_le hrs)⟩
theorem vkb {X : ℕ → Type u}
    (d q : ∀ k, X k → ℝ) {r₀ L : ℝ}
    (hr₀ : 0 < r₀) (hlocal : cAR d q r₀)
    (tW : ∀ K : ℝ, ∃ᶠ k in atTop, ∃ x : X k, d k x < L ∧ K < q k x) :
    ∃ A : ℝ, 0 < A ∧ A ≤ L ∧
      (∀ r < A, cAR d q r) ∧
      ∃ φ : ℕ → ℕ, Jf φ ∧ ∃ x : ∀ j, X (φ j),
        ∀ j, d (φ j) (x j) < A + 1 / ((j : ℝ) + 1) ∧ (j : ℝ) < q (φ j) (x j) := by
  let S : Set ℝ := {r | cAR d q r}
  have hS : S.Nonempty := ⟨r₀, hlocal⟩
  have j4 : ∀ r ∈ S, r ≤ L := by
    intro r hr
    by_contra hle
    have hLr : L < r := lt_of_not_ge hle
    obtain ⟨K, hK⟩ := hr
    obtain ⟨k, ⟨x, hx, hqx⟩, hk⟩ := ((tW K).and_eventually hK).exists
    exact (not_lt_of_ge (hk x (hx.trans hLr))) hqx
  have hb : BddAbove S := ⟨L, j4⟩
  let A := sSup S
  have agt : 0 < A := hr₀.trans_le (le_csSup hb hlocal)
  have hAL : A ≤ L := csSup_le hS j4
  have hinterior : ∀ r < A, cAR d q r := by
    intro r hr
    obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup hS hr
    exact vqC hs hrs.le
  have daZ (r K : ℝ) (hr : A < r) :
      ∃ᶠ k in atTop, ∃ x : X k, d k x < r ∧ K < q k x := by
    by_contra hnot
    have htail := not_frequently.mp hnot
    have hbound : cAR d q r := by
      refine ⟨K, htail.mono ?_⟩
      intro k hk x hx
      exact le_of_not_gt (fun hq => hk ⟨x, hx, hq⟩)
    exact (not_le_of_gt hr) (le_csSup hb hbound)
  have hfreq (j : ℕ) : ∃ᶠ k in atTop, ∃ x : X k,
      d k x < A + 1 / ((j : ℝ) + 1) ∧ (j : ℝ) < q k x :=
    daZ _ _ (lt_add_of_pos_right A (by positivity))
  obtain ⟨φ, hφ, hx⟩ := extraction_forall_of_frequently hfreq
  choose x hx using hx
  exact ⟨A, agt, hAL, hinterior, φ, hφ, x, hx⟩
theorem vmu {X : ℕ → Type u}
    (d q : ∀ k, X k → ℝ) {A : ℝ} (hA : 0 < A)
    (hinterior : ∀ r < A, cAR d q r)
    {φ : ℕ → ℕ} (hφ : Jf φ) (x : ∀ j, X (φ j))
    (hx : ∀ j, d (φ j) (x j) < A + 1 / ((j : ℝ) + 1) ∧
      (j : ℝ) < q (φ j) (x j))
    {ψ : ℕ → ℕ} (hψ : Jf ψ) :
    sSup {r : ℝ | cAR
      (fun k => d (φ (ψ k))) (fun k => q (φ (ψ k))) r} = A := by
  let S : Set ℝ := {r | cAR
    (fun k => d (φ (ψ k))) (fun k => q (φ (ψ k))) r}
  have hin (r : ℝ) (hr : r < A) : r ∈ S := by
    obtain ⟨K, hK⟩ := hinterior r hr
    exact ⟨K, (hφ.comp hψ).tendsto_atTop.eventually hK⟩
  have hne : S.Nonempty := ⟨A / 2, hin _ (by linarith)⟩
  have j4 : ∀ r ∈ S, r ≤ A := by
    intro r hr
    by_contra hle
    have hAr : A < r := lt_of_not_ge hle
    obtain ⟨K, hK⟩ := hr
    have cQ : ∀ᶠ k in atTop, A + 1 / ((ψ k : ℝ) + 1) < r := by
      have ht := ((tendsto_const_nhds (x := A)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop))
      have ht' : Tendsto (fun k => A + 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 A) := by
        simpa only [add_zero, Function.comp_apply] using ht
      exact ht'.eventually (gt_mem_nhds hAr)
    have abo : ∀ᶠ k in atTop, K < (ψ k : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).eventually (eventually_gt_atTop K)
    obtain ⟨k, hk, hs, hl⟩ := (hK.and (cQ.and abo)).exists
    exact (not_lt_of_ge (hk (x (ψ k)) ((hx (ψ k)).1.trans hs)))
      (hl.trans (hx (ψ k)).2)
  apply le_antisymm
  · exact csSup_le hne j4
  · apply le_of_forall_lt
    intro r hr
    obtain ⟨s, hrs, hsA⟩ := exists_between hr
    exact hrs.trans_le (le_csSup ⟨A, j4⟩ (hin s hsA))
end PoincareMT.nF.iG
end
section
open Set
namespace PoincareMT.nF
variable {X : Type*} [Qb X]
theorem vm8
    (γ : ℝ → X) (V : ℝ → Set X) {a b d : ℝ}
    (hab : a ≤ b) (hd : 0 < d) (hγ : Qj γ (Icc a b))
    (hopen : ∀ s ∈ Icc a b, IsOpen (V s))
    (iJ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |t - s| < d → γ t ∈ V s) :
    ∃ l : List ℝ,
      (∀ s ∈ a :: l, s ∈ Icc a b) ∧
      (a :: l).IsChain (fun s t =>
        d ≤ t - s ∧ γ t ∈ frontier (V s) ∧ MapsTo γ (Ico s t) (V s)) ∧
      MapsTo γ (Icc ((a :: l).getLast (List.cons_ne_nil _ _)) b)
        (V ((a :: l).getLast (List.cons_ne_nil _ _))) := by
  classical
  have hbounded : ∀ n : ℕ, ∀ c ∈ Icc a b, b - c < (n : ℝ) * d →
      ∃ l : List ℝ,
        (∀ s ∈ c :: l, s ∈ Icc a b) ∧
        (c :: l).IsChain (fun s t =>
          d ≤ t - s ∧ γ t ∈ frontier (V s) ∧ MapsTo γ (Ico s t) (V s)) ∧
        MapsTo γ (Icc ((c :: l).getLast (List.cons_ne_nil _ _)) b)
          (V ((c :: l).getLast (List.cons_ne_nil _ _))) := by
    intro n
    induction n with
    | zero =>
      intro c hc aed
      norm_num at aed
      exact (not_lt_of_ge hc.2 aed).elim
    | succ n ih =>
      intro c hc aed
      by_cases hstop : MapsTo γ (Icc c b) (V c)
      · refine ⟨[], ?_, List.IsChain.singleton _, ?_⟩
        · simpa only [List.mem_singleton, forall_eq] using hc
        · simpa only [List.getLast_singleton] using hstop
      · have hex : ∃ t ∈ Icc c b, γ t ∉ V c := by
          by_contra h
          apply hstop
          intro t ht
          by_contra fhJ
          exact h ⟨t, ht, fhJ⟩
        let K : Set ℝ := Icc c b ∩ γ ⁻¹' (V c)ᶜ
        have hK : Ql K := isCompact_Icc.of_isClosed_subset
          ((hγ.mono (Icc_subset_Icc hc.1 le_rfl)).preimage_isClosed_of_isClosed
            isClosed_Icc (hopen c hc).isClosed_compl) inter_subset_left
        obtain ⟨t, ht, fhJ⟩ := hex
        obtain ⟨s, hs, asM⟩ := hK.exists_isLeast ⟨t, ht, fhJ⟩
        have hsab : s ∈ Icc a b := ⟨hc.1.trans hs.1.1, hs.1.2⟩
        have o8 : d ≤ s - c := by
          by_contra h
          apply hs.2
          apply iJ c hc s hsab
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1.1)]
          exact lt_of_not_ge h
        have hcs : c < s := by linarith
        have hprefix : MapsTo γ (Ico c s) (V c) := by
          intro t ht
          by_contra hout
          have hst : s ≤ t := asM ⟨⟨ht.1, ht.2.le.trans hs.1.2⟩, hout⟩
          exact (not_lt_of_ge hst) ht.2
        have hclosed : MapsTo γ (Icc c s) (closure (V c)) := by
          have vrC : Qj γ (closure (Ico c s)) := by
            rw [closure_Ico hcs.ne]
            exact hγ.mono (Icc_subset_Icc hc.1 hs.1.2)
          simpa only [closure_Ico hcs.ne] using
            hprefix.closure_of_continuousOn vrC
        have cW : γ s ∈ frontier (V c) := by
          rw [frontier, (hopen c hc).interior_eq]
          exact ⟨hclosed (right_mem_Icc.mpr hcs.le), hs.2⟩
        have b0R : b - s < (n : ℝ) * d := by
          push_cast at aed
          nlinarith
        obtain ⟨l, c8P, jDx, hlast⟩ := ih s hsab b0R
        refine ⟨s :: l, ?_, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hc
          · exact c8P t ht
        · exact List.isChain_cons_cons.mpr ⟨⟨o8, cW, hprefix⟩, jDx⟩
        · simpa only [List.getLast_cons_cons] using hlast
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / d)
  exact hbounded n a (left_mem_Icc.mpr hab) ((div_lt_iff₀ hd).mp hn)
omit [Qb X] in
theorem vm9
    {γ : ℝ → X} {V : ℝ → Set X} {a b : ℝ} {l : List ℝ}
    (hchain : (a :: l).IsChain (fun s t => MapsTo γ (Ico s t) (V s)))
    (hlast : MapsTo γ (Icc ((a :: l).getLast (List.cons_ne_nil _ _)) b)
      (V ((a :: l).getLast (List.cons_ne_nil _ _)))) :
    MapsTo γ (Icc a b) {x | ∃ s ∈ a :: l, x ∈ V s} := by
  induction l generalizing a with
  | nil =>
    intro t ht
    exact ⟨a, by simp, by simpa only [List.getLast_singleton] using hlast ht⟩
  | cons c l ih =>
    obtain ⟨fO, htail⟩ := List.isChain_cons_cons.mp hchain
    intro t ht
    by_cases htc : t < c
    · exact ⟨a, List.mem_cons_self, fO ⟨ht.1, htc⟩⟩
    · have vrD : MapsTo γ (Icc ((c :: l).getLast (List.cons_ne_nil _ _)) b)
          (V ((c :: l).getLast (List.cons_ne_nil _ _))) := by
        simpa only [List.getLast_cons_cons] using hlast
      obtain ⟨s, hs, hx⟩ := ih htail vrD ⟨le_of_not_gt htc, ht.2⟩
      exact ⟨s, List.mem_cons_of_mem _ hs, hx⟩
end PoincareMT.nF
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
theorem vqv
    (g : RiemannianMetric 3 M) (p : M) {R : ℝ} (hR : 0 < R) :
    ∃ delta : ℝ, 0 < delta ∧ delta < R ∧ ∃ z : Fin 3 → M,
      Function.Injective z ∧ ∀ i, g.edist p (z i) = ENNReal.ofReal delta := by
  let E := Qa ℝ (Fin 3)
  obtain ⟨e, h0, he0, he, he', afr, _hball, _hflow⟩ :=
    g.eHQ p
  obtain ⟨rho, jD, hsource, hdist⟩ :=
    g.fDr p e h0 he0 he he' afr
  obtain ⟨L, hL⟩ := g.eJf p
  have c1e (v w : E) : g.inner p (L v) (L w) = inner ℝ v w := by
    rw [← g.eJe]
    exact hL v w
  have vqw (v : E) : g.cV p (L v) = ‖v‖ := by
    rw [RiemannianMetric.cV, c1e, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg v)]
  let delta := min rho R / 2
  have hdelta : 0 < delta := half_pos (lt_min jD hR)
  have oVT : delta < rho :=
    (half_lt_self (lt_min jD hR)).trans_le (min_le_left _ _)
  have dB9 : delta < R :=
    (half_lt_self (lt_min jD hR)).trans_le (min_le_right _ _)
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let v : Fin 3 → E := fun i => L (delta • b i)
  have aB7 (i : Fin 3) : g.cV p (v i) = delta := by
    change g.cV p (L (delta • b i)) = delta
    rw [vqw, norm_smul, Real.norm_eq_abs, abs_of_pos hdelta,
      b.norm_eq_one i, mul_one]
  have dNP (i : Fin 3) : v i ∈ e.source := by
    apply hsource
    change g.cV p (v i) < rho
    rw [aB7]
    exact oVT
  let z : Fin 3 → M := fun i => e (v i)
  refine ⟨delta, hdelta, dB9, z, ?_, ?_⟩
  · intro i j hij
    have hv : v i = v j := e.injOn (dNP i) (dNP j) hij
    have abK : delta • b i = delta • b j := L.injective hv
    exact b.toBasis.injective (smul_right_injective E hdelta.ne' abK)
  · intro i
    change g.edist p (e (v i)) = ENNReal.ofReal delta
    rw [hdist (v i) (by rw [aB7]; exact oVT), aB7]
end PoincareMT.RiemannianMetric
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
theorem oVJ {U S₀ S₁ : Set M}
    (h : at2 U S₀ S₁) :
    ∃ H : ℝ × aZ → M,
      Qs (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H ∧
      (∀ t : ℝ, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun q => H (t, q)) ∧
        range (fun q => H (t, q)) ⊆ U) ∧
      range (fun q => H (0, q)) = S₀ ∧ range (fun q => H (1, q)) = S₁ := by
  obtain ⟨H, hH, sO, hzero, hone⟩ := h
  let H' : ℝ × aZ → M := fun p => H (Real.smoothTransition p.1, p.2)
  have htime : Qs (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun p : ℝ × aZ => (Real.smoothTransition p.1, p.2)) :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hH' : Qs (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H' :=
    hH.comp_contMDiff htime (fun p =>
      ⟨⟨Real.smoothTransition.nonneg p.1, Real.smoothTransition.le_one p.1⟩, mem_univ _⟩)
  refine ⟨H', hH', ?_, ?_, ?_⟩
  · intro t
    exact sO (Real.smoothTransition t)
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  · simpa only [H', Real.smoothTransition.zero] using hzero
  · simpa only [H', Real.smoothTransition.one] using hone
end PoincareMT.nF
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle InnerProductSpace
namespace PoincareMT.nF
local instance : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
private theorem oVR (q : aZ)
    (v : Qe (𝓡 2) q) (hv : v ≠ 0) :
    0 < Poincare.Gluing.bZ0 (I := 𝓡 2) (J := 𝓡 3)
      (RiemannianMetric.aFI 3) (fun x : aZ => x.1) q v v := by
  change 0 < inner ℝ
    (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) q v)
    (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) q v)
  apply real_inner_self_pos.mpr
  intro hzero
  apply hv
  have hinj : Function.Injective
      (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) q) := by
    convert! injective_mvfderiv_subtypeVal_sphere q using 1
  apply hinj
  simpa only [map_zero] using hzero
noncomputable def bPv : RiemannianMetric 2 aZ where
  inner := Poincare.Gluing.bZ0 (I := 𝓡 2) (J := 𝓡 3)
    (RiemannianMetric.aFI 3) (fun x : aZ => x.1)
  symm q v w := by
    change inner ℝ
      (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) q v)
      (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) q w) = inner ℝ
      (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) q w)
      (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) q v)
    exact real_inner_comm _ _
  pos := oVR
  isVonNBounded q := by
    change Bornology.IsVonNBounded ℝ {v : EuclideanSpace ℝ (Fin 2) |
      Poincare.Gluing.bZ0 (I := 𝓡 2) (J := 𝓡 3)
        (RiemannianMetric.aFI 3) (fun x : aZ => x.1) q v v < 1}
    exact oVS _ (oVR q)
  contMDiff q := Poincare.Gluing.gnU
    (RiemannianMetric.aFI 3) (contMDiff_coe_sphere q)
@[simp] theorem vqs (q : aZ)
    (v w : Qe (𝓡 2) q) :
    bPv.inner q v w = inner ℝ
      (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) q v)
      (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) q w) := rfl
theorem vqt (q : aZ)
    (v : Qe (𝓡 2) q) :
    bPv.cV q v =
      ‖mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) q v‖ := by
  simp only [RiemannianMetric.cV, vqs,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
theorem lry :
    ∃ L : ℝ, 0 < L ∧ ∀ p q : aZ, ∃ γ : ℝ → aZ,
      γ 0 = p ∧ γ 1 = q ∧ Qs 𝓘(ℝ, ℝ) (𝓡 2) 1 γ ∧
      bPv.pathELength γ 0 1 < ENNReal.ofReal L ∧
      γ =ᶠ[𝓝 (0 : ℝ)] (fun _ => p) ∧ γ =ᶠ[𝓝 (1 : ℝ)] (fun _ => q) := by
  have hs : IsConnected (Metric.sphere (0 : Qa ℝ (Fin 3)) 1) :=
    isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ (by norm_num)
  let : Qy aZ := Subtype.connectedSpace hs
  let : Bundle.RiemannianBundle
      (Qe (𝓡 2) : aZ → Type _) :=
    ⟨bPv.toRiemannianMetric⟩
  obtain ⟨o, ho⟩ := hs.nonempty
  let p₀ : aZ := ⟨o, ho⟩
  obtain ⟨r, _, hr⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (univ : Set aZ).Nonempty)
    (bPv.aSv p₀).continuousOn
  let B : ℝ := (bPv.edist p₀ r).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  refine ⟨2 * B + 1, by positivity, ?_⟩
  intro p q
  have hp : (bPv.edist p p₀).toReal ≤ B := by
    have heq : bPv.edist p p₀ = bPv.edist p₀ p :=
      Manifold.riemannianEDist_comm
    rw [heq]
    exact hr (mem_univ p)
  have hq : (bPv.edist p₀ q).toReal ≤ B := hr (mem_univ q)
  have hdist : bPv.edist p q < ENNReal.ofReal (2 * B + 1) := by
    apply (ENNReal.toReal_lt_toReal (bPv.edist_ne_top p q)
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    have adp := bPv.toReal_edist_triangle p p₀ q
    linarith
  exact Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hdist zero_lt_one
noncomputable def aJe : ℝ :=
  Classical.choose lry
theorem cgh : 0 < aJe :=
  (Classical.choose_spec lry).1
theorem lrz (p q : aZ) :
    ∃ γ : ℝ → aZ, γ 0 = p ∧ γ 1 = q ∧
      Qs 𝓘(ℝ, ℝ) (𝓡 2) 1 γ ∧
      bPv.pathELength γ 0 1 < ENNReal.ofReal aJe ∧
      γ =ᶠ[𝓝 (0 : ℝ)] (fun _ => p) ∧ γ =ᶠ[𝓝 (1 : ℝ)] (fun _ => q) :=
  (Classical.choose_spec lry).2 p q
end PoincareMT.nF
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem d8p (g : RiemannianMetric 3 M)
    {U : Set M} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U) :
    ∃ σ : ℝ → M, σ 0 = γ a ∧ σ 1 = γ b ∧
      Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 σ (Icc (0 : ℝ) 1) ∧
      MapsTo σ (Icc (0 : ℝ) 1) U ∧
      g.pathELength σ 0 1 = g.pathELength γ a b := by
  let : Bundle.RiemannianBundle (Qe (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let η : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.lineMap a b
  have hη : MapsTo η (Icc (0 : ℝ) 1) (Icc a b) := by
    change Icc (0 : ℝ) 1 ⊆ η ⁻¹' Icc a b
    rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap]
    simp [hab]
  have hsmooth : Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 (γ ∘ η) (Icc (0 : ℝ) 1) := by
    apply hγ.comp
    · rw [contMDiffOn_iff_contDiffOn]
      exact η.contDiff.contDiffOn
    · exact hη
  have hdiff : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 3) γ (Icc (η 0) (η 1)) := by
    simpa [η, ContinuousAffineMap.coe_lineMap_eq] using
      hγ.mdifferentiableOn one_ne_zero
  refine ⟨γ ∘ η, ?_, ?_, hsmooth, hγU.comp hη, ?_⟩
  · simp [η, ContinuousAffineMap.coe_lineMap_eq]
  · simp [η, ContinuousAffineMap.coe_lineMap_eq]
  · have hmono : MonotoneOn (η : ℝ → ℝ) (Icc (0 : ℝ) 1) := by
      simpa only [η, ContinuousAffineMap.coe_lineMap_eq] using
        (AffineMap.lineMap_mono hab).monotoneOn (Icc (0 : ℝ) 1)
    have heq := Manifold.pathELength_comp_of_monotoneOn
      (I := 𝓡 3) (γ := γ) (f := (η : ℝ → ℝ)) zero_le_one
      hmono η.differentiableOn hdiff
    change Manifold.pathELength (𝓡 3) (γ ∘ η) 0 1 =
      Manifold.pathELength (𝓡 3) γ a b
    simpa [η, ContinuousAffineMap.coe_lineMap_eq] using heq
theorem bIS (g : RiemannianMetric 3 M)
    {U : Set M} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U) :
    adk g U (γ a) (γ b) ≤ g.pathELength γ a b := by
  obtain ⟨σ, h0, h1, hσ, hσU, uj⟩ :=
    d8p g hab hγ hγU
  rw [← uj]
  apply sInf_le
  refine ⟨σ, hσ, h0, h1, ?_, rfl⟩
  rintro x ⟨t, ht, rfl⟩
  exact hσU ht
theorem dRK (g : RiemannianMetric 3 M)
    {U : Set M} {p q : M} {l : ℝ≥0∞}
    (hl : adk g U p q < l) :
    ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = q ∧
      Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
      MapsTo γ (Icc (0 : ℝ) 1) U ∧ g.pathELength γ 0 1 < l := by
  rw [adk] at hl
  obtain ⟨L, ⟨γ, hγ, h0, h1, hU, rfl⟩, hL⟩ := sInf_lt_iff.mp hl
  exact ⟨γ, h0, h1, hγ, fun t ht => hU ⟨t, ht, rfl⟩, hL⟩
theorem lph (g : RiemannianMetric 3 M)
    {U : Set M} {γ : ℝ → M} {a b L : ℝ} (hab : a ≤ b)
    (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hlen : g.pathELength γ a b < ENNReal.ofReal L) :
    ∃ σ : ℕ → ℝ → M,
      (∀ k, σ k 0 = γ a ∧ σ k 1 = γ b ∧
        Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 (σ k) (Icc (0 : ℝ) 1) ∧
        MapsTo (σ k) (Icc (0 : ℝ) 1) U ∧
        g.pathELength (σ k) 0 1 < ENNReal.ofReal L) ∧
      Tendsto (fun k => g.pathELength (σ k) 0 1) atTop
        (𝓝 (adk g U (γ a) (γ b))) := by
  have j4 : adk g U (γ a) (γ b) < ENNReal.ofReal L :=
    (bIS g hab hγ hγU).trans_lt hlen
  have hfinite : adk g U (γ a) (γ b) ≠ ⊤ :=
    ne_top_of_lt (j4.trans_le le_top)
  have akM (k : ℕ) : adk g U (γ a) (γ b) <
      ENNReal.ofReal ((adk g U (γ a) (γ b)).toReal +
        1 / ((k : ℝ) + 1)) := by
    apply (ENNReal.toReal_lt_toReal hfinite ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  choose σ h0 h1 hσ hσU c1d using
    fun k => dRK g (lt_min j4 (akM k))
  refine ⟨σ, fun k => ⟨h0 k, h1 k, hσ k, hσU k,
    (c1d k).trans_le (min_le_left _ _)⟩, ?_⟩
  have ht : Tendsto (fun k : ℕ =>
      ENNReal.ofReal ((adk g U (γ a) (γ b)).toReal +
        1 / ((k : ℝ) + 1))) atTop
      (𝓝 (adk g U (γ a) (γ b))) := by
    have h : Tendsto (fun k : ℕ =>
        ENNReal.ofReal ((adk g U (γ a) (γ b)).toReal +
          1 / ((k : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal ((adk g U (γ a) (γ b)).toReal + 0))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (adk g U (γ a) (γ b)).toReal)).add
          tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa only [add_zero, ENNReal.ofReal_toReal hfinite] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro k
    simpa only [h0 k, h1 k] using
      bIS g zero_le_one (hσ k) (hσU k)
  · intro k
    exact ((c1d k).trans_le (min_le_right _ _)).le
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
structure oUL (g : RiemannianMetric 3 M)
    (U : Set M) (x : M) where
  carrier : d5.{0} 3
  duration : ℝ
  cRJ : 0 < duration
  flow : letI := carrier.topologicalSpace
    letI := carrier.chartedSpace
    letI := carrier.isManifold
    bY 3 carrier.carrier (Icc (-duration) 0)
  embedding : carrier.carrier → M
  bCJ : letI := carrier.topologicalSpace
    Topology.IsOpenEmbedding embedding
  aRj : letI := carrier.topologicalSpace
    letI := carrier.chartedSpace
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ embedding
  image_subset : range embedding ⊆ U
  captures : x ∈ range embedding
  oUl : letI := carrier.topologicalSpace
    letI := carrier.chartedSpace
    letI := carrier.isManifold
    ∀ p v w, g.inner (embedding p)
      (mfderiv (𝓡 3) (𝓡 3) embedding p v)
      (mfderiv (𝓡 3) (𝓡 3) embedding p w) = (flow.metric 0).inner p v w
  nonnegative : letI := carrier.topologicalSpace
    letI := carrier.chartedSpace
    letI := carrier.isManifold
    ∀ t ∈ Icc (-duration) 0, ∀ p,
      aO.aaO (flow.connection t) p
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.nF
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qb M] [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  [Qb N] [Qd (Qa ℝ (Fin n)) N]
  [Qf (𝓡 n) ∞ N]
theorem vr0
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Qx (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q)
    {k : ℕ} (S : r6 n M k)
    (T : r6 n N k)
    (x : M)
    (hST : ∀ v, S x v = T (f x)
      (fun i ↦ mfderiv (𝓡 n) (𝓡 n) f x (v i)))
    (A : MultilinearMap ℝ (fun _ : Fin k ↦ Qe (𝓡 n) (f x)) ℝ)
    (hA : ∀ v, T (f x) v = A v) :
    h.acp T (f x) = (Real.sqrt Q)⁻¹ ^ k * g.acp S x := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let e := M13.cyQ g h f Q hQ hf x
  have cOm (u v : Qe (𝓡 n) x) :
      h.inner (f x) (e u) (e v) = g.inner x u v := by
    change inner ℝ (e u) (e v) = inner ℝ u v
    exact e.inner_map_map u v
  have jg (v : Fin k → Qe (𝓡 n) x) :
      S x v = (Real.sqrt Q) ^ k * T (f x) (fun i ↦ e (v i)) := by
    rw [hST v]
    simp_rw [hA]
    simp only [e, M13.hnY]
    rw [A.map_smul_univ]
    simp only [smul_eq_mul]
    rw [Finset.prod_const]
    simp only [Finset.card_fin]
    have yT : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
    have hpow : (Real.sqrt Q) ^ k * (Real.sqrt Q)⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ yT, one_pow]
    rw [← mul_assoc, hpow, one_mul]
  let c : ℝ := (Real.sqrt Q)⁻¹ ^ k
  have hcpos : 0 < c := by
    dsimp [c]
    exact pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr hQ)) _
  have hcc : c * (Real.sqrt Q) ^ k = 1 := by
    dsimp [c]
    have yT : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
    rw [inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero _ yT)
  let S' : r6 n M k := fun _ v ↦ c * S x v
  have hS' (v : Fin k → Qe (𝓡 n) x) :
      S' x v = T (f x) (fun i ↦ e (v i)) := by
    dsimp [S']
    calc
      c * S x v = c * ((Real.sqrt Q) ^ k * T (f x) (fun i ↦ e (v i))) := by
        rw [jg v]
      _ = T (f x) (fun i ↦ e (v i)) := by
        rw [← mul_assoc, hcc, one_mul]
  have a3U : g.acp S' x = h.acp T (f x) := by
    apply g.fFh h S' T x (f x) e.toLinearEquiv
      cOm hS' A hA
  have vr5 : g.acp S' x = c * g.acp S x := by
    change Real.sqrt (∑ a : Fin k → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
        (c * S x (fun i ↦ g.orthonormalBasis x (a i))) ^ 2) =
      c * Real.sqrt (∑ a : Fin k → Fin (Module.finrank ℝ (Qe (𝓡 n) x)),
        (S x (fun i ↦ g.orthonormalBasis x (a i))) ^ 2)
    calc
      Real.sqrt (∑ a : Fin k → Fin (Module.finrank ℝ (Qe (𝓡 n) x)),
          (c * S x (fun i ↦ g.orthonormalBasis x (a i))) ^ 2) =
          Real.sqrt (c ^ 2 * ∑ a : Fin k → Fin (Module.finrank ℝ (Qe (𝓡 n) x)),
            (S x (fun i ↦ g.orthonormalBasis x (a i))) ^ 2) := by
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = Real.sqrt (c ^ 2) *
          Real.sqrt (∑ a : Fin k → Fin (Module.finrank ℝ (Qe (𝓡 n) x)),
          (S x (fun i ↦ g.orthonormalBasis x (a i))) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg c)]
      _ = c * Real.sqrt (∑ a : Fin k → Fin (Module.finrank ℝ (Qe (𝓡 n) x)),
          (S x (fun i ↦ g.orthonormalBasis x (a i))) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_pos hcpos]
  calc
    h.acp T (f x) = g.acp S' x := a3U.symm
    _ = c * g.acp S x := vr5
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aRl
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
noncomputable def restrictOpen {kind : bkU} {p : akp}
    {S : Set M} (A : aRl kind p S)
    (V : TopologicalSpace.Opens M) (hSV : S ⊆ (V : Set M)) :
    aRl kind p ((Subtype.val : V → M) ⁻¹' S) where
  model := A.model
  az6 := A.az6
  aEV := A.aEV
  aKT := A.aKT
  aXi := A.aXi
  aZO := A.aZO
  forward := A.forward ∘ Subtype.val
  inverse y := ⟨A.inverse y, hSV (A.auh y)⟩
  auh y := A.auh y
  tA x hx := Subtype.ext (A.tA x hx)
  z7 y := A.z7 y
  aa6 := by
    let := A.az6
    let := A.aEV
    let := A.aKT
    exact A.aa6.comp
      (contMDiff_subtype_val (I := 𝓡 3) (U := V)).contMDiffOn
      (fun _ hx => hx)
  yF := by
    let := A.az6
    let := A.aEV
    let := A.aKT
    intro y hy
    apply (ContMDiffWithinAt.subtypeVal_comp_iff V _ univ y).mp
    exact A.yF y hy
end PoincareMT.aRl
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem vtd
    (g : RiemannianMetric n M)
    {b p x : M} {S : Set M} {c e : ℝ≥0∞}
    (mD : ∀ gamma : ℝ → M, gamma 0 = b → gamma 1 = p →
      Qg 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma (Icc (0 : ℝ) 1) →
        ∃ t ∈ Icc (0 : ℝ) 1, gamma t ∈ S)
    (alQ : ∀ y ∈ S, e ≤ g.edist y p)
    (tO : ∀ y ∈ S, g.edist y x ≤ c) :
    g.edist b x + e ≤ g.edist b p + c := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ENNReal.le_of_forall_pos_le_add
  intro eta jh _
  by_cases hp : g.edist b p = ⊤
  · simp only [hp, top_add, le_top]
  obtain ⟨gamma, h0, h1, kN, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt
      (ENNReal.lt_add_right hp (ENNReal.coe_ne_zero.mpr jh.ne'))
  obtain ⟨t, ht, htS⟩ := mD gamma h0 h1 kN
  have hprefix : g.edist b (gamma t) ≤ g.pathELength gamma 0 t :=
    Manifold.riemannianEDist_le_pathELength
      (kN.mono (Icc_subset_Icc le_rfl ht.2)) h0 rfl ht.1
  have dbs : g.edist (gamma t) p ≤ g.pathELength gamma t 1 :=
    Manifold.riemannianEDist_le_pathELength
      (kN.mono (Icc_subset_Icc ht.1 le_rfl)) rfl h1 ht.2
  calc
    g.edist b x + e ≤
        (g.pathELength gamma 0 t + c) + g.pathELength gamma t 1 :=
      add_le_add
        (Manifold.riemannianEDist_triangle.trans (add_le_add hprefix (tO _ htS)))
        ((alQ _ htS).trans dbs)
    _ = (g.pathELength gamma 0 t + g.pathELength gamma t 1) + c := by ac_rfl
    _ = g.pathELength gamma 0 1 + c := by
      rw [show g.pathELength gamma 0 t + g.pathELength gamma t 1 =
        g.pathELength gamma 0 1 from Manifold.pathELength_add ht.1 ht.2]
    _ ≤ (g.edist b p + eta) + c := add_le_add uj.le le_rfl
    _ = (g.edist b p + c) + eta := by ac_rfl
theorem vjW (g : RiemannianMetric n M)
    {b p x : M} {S : Set M} {c e delta : ℝ≥0∞} (hc : c ≠ ⊤)
    (o8 : c + delta ≤ e)
    (mD : ∀ gamma : ℝ → M, gamma 0 = b → gamma 1 = p →
      Qg 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma (Icc (0 : ℝ) 1) →
        ∃ t ∈ Icc (0 : ℝ) 1, gamma t ∈ S)
    (alQ : ∀ y ∈ S, e ≤ g.edist y p)
    (tO : ∀ y ∈ S, g.edist y x ≤ c) :
    g.edist b x + delta ≤ g.edist b p := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply le_of_forall_gt_imp_ge_of_dense
  intro R hR
  obtain ⟨gamma, h0, h1, kN, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hR
  obtain ⟨t, ht, htS⟩ := mD gamma h0 h1 kN
  have hprefix : g.edist b (gamma t) ≤ g.pathELength gamma 0 t :=
    Manifold.riemannianEDist_le_pathELength
      (kN.mono (Icc_subset_Icc le_rfl ht.2)) h0 rfl ht.1
  have dbs : g.edist (gamma t) p ≤ g.pathELength gamma t 1 :=
    Manifold.riemannianEDist_le_pathELength
      (kN.mono (Icc_subset_Icc ht.1 le_rfl)) rfl h1 ht.2
  have vtk : g.edist b x ≤ g.pathELength gamma 0 t + c :=
    Manifold.riemannianEDist_triangle.trans (add_le_add hprefix (tO _ htS))
  have hsum : g.edist b x + (c + delta) ≤ g.pathELength gamma 0 1 + c := by
    calc
      _ ≤ g.edist b x + e := add_le_add le_rfl o8
      _ ≤ (g.pathELength gamma 0 t + c) + g.pathELength gamma t 1 :=
        add_le_add vtk ((alQ _ htS).trans dbs)
      _ = (g.pathELength gamma 0 t + g.pathELength gamma t 1) + c := by ac_rfl
      _ = _ := by rw [show g.pathELength gamma 0 t + g.pathELength gamma t 1 =
        g.pathELength gamma 0 1 from Manifold.pathELength_add ht.1 ht.2]
  apply ENNReal.le_of_add_le_add_right hc
  calc
    (g.edist b x + delta) + c = g.edist b x + (c + delta) := by ac_rfl
    _ ≤ g.pathELength gamma 0 1 + c := hsum
    _ ≤ R + c := add_le_add uj.le le_rfl
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
def ca9 (l : List (d9 g)) (fallback : d9 g) (i : ℤ) :
    d9 g :=
  l.getD i.toNat fallback
structure d8v (N Q : d9 g) (ε : ℝ) : Prop where
  oUX : N.epsilon = ε
  ae3h : Q.epsilon = ε
  lqk : N.region (ε⁻¹ / 2) ε⁻¹ ⊆ Q.carrier
  ae3i : Q.region (-ε⁻¹) (-ε⁻¹ / 2) ⊆ N.carrier
  aX5 : (N.carrier ∩ Q.carrier).Nonempty
  aBY :
    N.region (ε⁻¹ / 2) ε⁻¹ ⊆ Q.carrier ∧
      Q.region (-ε⁻¹) (-ε⁻¹ / 2) ⊆ N.carrier
  aGi :
    N.carrier ∩ Q.carrier ⊆
      N.region (-ε⁻¹ / 2) ε⁻¹ ∩ Q.region (-ε⁻¹) (ε⁻¹ / 2)
  bkI :
    ENNReal.ofReal ((0.99 : ℝ) * N.scale * ε⁻¹) ≤
        g.edist N.center Q.center ∧
      g.edist N.center Q.center ≤
        ENNReal.ofReal ((1.01 : ℝ) * N.scale * ε⁻¹)
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
theorem amn.vjp
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    (x : N.model.carrier) :
    N.aCP.aF x = 6 := by
  let : Bundle.RiemannianBundle
      (Qe (𝓡 3) : N.model.carrier → Type _) :=
    ⟨N.afY.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qe (𝓡 3) x) = 3 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 3)), finrank_euclideanSpace]
    simp
  let b := (N.afY.orthonormalBasis x).reindex (finCongr hdim)
  have hb (i j : Fin 3) : N.afY.inner x (b i) (b j) =
      if i = j then 1 else 0 := by
    change inner ℝ (b i) (b j) = _
    exact b.inner_eq_ite i j
  have hdiag (i : Fin 3) :
      N.aCP.jW x (b i) (b i) (b i) (b i) = 0 := by
    have h := N.aCP.awa x (b i) (b i) (b i) (b i)
    linarith
  have hterm (i j : Fin 3) :
      (if i = j then 0 else 1) =
        N.aCP.jW x (b i) (b j) (b i) (b j) := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true, hdiag]
    · have hp : aO.afl N.afY x (b i) (b j) :=
        ⟨by simp only [hb, ite_true], by simp only [hb, ite_true],
          by simp only [hb, hij, ite_false]⟩
      have h := N.bPl x (b i) (b j) hp
      simpa only [aO.oH, hb, hij, ite_false,
        ite_true, mul_one, zero_pow (by decide : 2 ≠ 0), sub_zero, div_one] using h.symm
  calc
    N.aCP.aF x =
        ∑ i : Fin 3, ∑ j : Fin 3,
          N.aCP.jW x (b i) (b j) (b i) (b j) :=
      N.aCP.e8P x b
    _ = ∑ i : Fin 3, ∑ j : Fin 3, if i = j then 0 else 1 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact (hterm i j).symm
    _ = 6 := by
      simp [Fin.sum_univ_succ]
      norm_num
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
theorem vip
    {X : Type u} [Qb X]
    [Qd (Qa ℝ (Fin 3)) X]
    [Qf (𝓡 3) ∞ X]
    (g₀ : RiemannianMetric 3 X) (D₀ : aO g₀)
    (B : r6 3 X 2) (k j : ℕ) (x : X)
    (hj : j ≤ k) {E : ℝ}
    (hE : aYV g₀ D₀ B k x ≤ E) :
    (g₀.acp (D₀.aaC
      (fun y v ↦ B y v - g₀.inner y (v 0) (v 1)) j) x) ^ 2 ≤ E := by
  unfold aYV at hE
  have hE' : ∑ i ∈ Finset.range k.succ,
      (g₀.acp (D₀.aaC
        (fun y v ↦ B y v - g₀.inner y (v 0) (v 1)) i) x) ^ 2 ≤ E := by
    simpa only [Nat.succ_eq_add_one] using hE
  have af9 := Finset.single_le_sum
    (s := Finset.range k.succ)
    (f := fun i ↦ (g₀.acp (D₀.aaC
      (fun y v ↦ B y v - g₀.inner y (v 0) (v 1)) i) x) ^ 2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
  exact af9.trans hE'
theorem oTA
    {X : Type u} [Qb X]
    [Qd (Qa ℝ (Fin 3)) X]
    [Qf (𝓡 3) ∞ X]
    (g₀ : RiemannianMetric 3 X) (D₀ : aO g₀)
    (B : r6 3 X 2) (k j : ℕ) (x : X)
    (hj : j ≤ k) {epsilon E : ℝ} (hepsilon : 0 < epsilon)
    (hE : aYV g₀ D₀ B k x ≤ E)
    (lpt : E < epsilon ^ 2) :
    g₀.acp (D₀.aaC
      (fun y v ↦ B y v - g₀.inner y (v 0) (v 1)) j) x < epsilon := by
  have hsq := vip g₀ D₀ B k j x hj hE
  have hlt : (g₀.acp (D₀.aaC
      (fun y v ↦ B y v - g₀.inner y (v 0) (v 1)) j) x) ^ 2 < epsilon ^ 2 :=
    hsq.trans_lt lpt
  have hnorm : 0 ≤ g₀.acp (D₀.aaC
      (fun y v ↦ B y v - g₀.inner y (v 0) (v 1)) j) x := by
    exact Real.sqrt_nonneg _
  nlinarith
end PoincareMT
end
section
set_option maxSynthPendingDepth 8
namespace PoincareMT.nF.iG
section Algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def vjn (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun a :=
    { toFun := fun b =>
        { toFun := fun c => (B a c) • B b - (B b c) • B a
          map_add' := by
            intro c d
            ext z
            simp only [map_add, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.add_apply, smul_eq_mul]
            ring
          map_smul' := by
            intro r c
            ext z
            simp only [map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
              smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := by
        intro b c
        ext d z
        simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
          LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
        ring
      map_smul' := by
        intro r b
        ext d z
        simp only [map_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' := by
    intro a b
    ext c d z
    simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    ring
  map_smul' := by
    intro r a
    ext b c d
    simp only [map_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
end Algebra
theorem vjo
    {E : Type*} [Qc E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (fO : ∀ a b c d, T a b c d = -T b a c d)
    (hpair : ∀ a b c d, T a b c d = T c d a b)
    (bFz : ∀ a b c d, T a b c d + T b c a d + T c a b d = 0)
    (hunit : ∀ a b, ‖a‖ = 1 → ‖b‖ = 1 → inner ℝ a b = 0 → T a b a b = 0)
    (a b c d : E) : T a b c d = 0 := by
  have hlast (u v w z : E) : T u v w z = -T u v z w := by
    rw [hpair u v w z, fO w z u v, hpair z w u v]
  have b5c (u v w : E) : T u u v w = 0 := by
    linarith only [fO u u v w]
  have d7j (u v w : E) : T u v w w = 0 := by
    linarith only [hlast u v w w]
  have horth (u v : E) (huv : inner ℝ u v = 0) : T u v u v = 0 := by
    by_cases hu : u = 0
    · simp [hu]
    by_cases hv : v = 0
    · simp [hv]
    have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hn := hunit (‖u‖⁻¹ • u) (‖v‖⁻¹ • v)
      (by simp [norm_smul, norm_inv, hnu])
      (by simp [norm_smul, norm_inv, hnv])
      (by simp [inner_smul_left, inner_smul_right, huv])
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hn
    simpa [mul_eq_zero, hnu, hnv] using hn
  have hdiag (u v : E) : T u v u v = 0 := by
    by_cases hu : u = 0
    · simp [hu]
    have hnu : inner ℝ u u ≠ 0 := ne_of_gt (real_inner_self_pos.mpr hu)
    let r : ℝ := inner ℝ u v / inner ℝ u u
    have lpv : inner ℝ u (v - r • u) = 0 := by
      simp only [inner_sub_right, real_inner_smul_right, r,
        div_mul_cancel₀ _ hnu, sub_self]
    have hz := horth u (v - r • u) lpv
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, b5c, d7j, mul_zero, sub_zero] at hz
    exact hz
  have dlZ (u v w : E) : T u v u w = 0 := by
    have h := hdiag u (v + w)
    simp only [map_add, LinearMap.add_apply, hdiag] at h
    rw [hpair u w u v] at h
    linarith only [h]
  have aA8 (u v w z : E) : T u v w z + T w v u z = 0 := by
    have h := dlZ (u + w) v z
    simpa only [map_add, LinearMap.add_apply, dlZ, zero_add, add_zero,
      add_comm] using h
  have hp1 := aA8 a b c d
  have hp2 := aA8 b c a d
  have hs1 := fO c b a d
  have hs2 := fO a c b d
  have hc := bFz a b c d
  linarith only [hp1, hp2, hs1, hs2, hc]
end PoincareMT.nF.iG
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nF.iG
private abbrev E := Qa ℝ (Fin 3)
private theorem vig
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
    (hB : Ja ℝ B 0) (hU : U ∈ 𝓝 (0 : E))
    (afr : ∀ x ∈ U, ∀ w, B x x w = inner ℝ x w) (v w : E) :
    B 0 v w = inner ℝ v w := by
  have hd := ((hB.hasFDerivAt.clm_apply (hasFDerivAt_id (0 : E))).clm_apply
    (hasFDerivAt_const w 0)).fderiv
  have heq : (fun x => B x x w) =ᶠ[𝓝 (0 : E)] (innerSL ℝ).flip w := by
    filter_upwards [hU] with x hx
    exact afr x hx w
  simp only [id_eq] at hd
  rw [heq.fderiv_eq, ContinuousLinearMap.fderiv] at hd
  have hv := congrArg (fun L => L v) hd
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_zero, zero_add,
    innerSL_apply_apply, ContinuousLinearMap.flip_apply, map_zero,
    zero_apply, add_zero] using hv.symm
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem vih
    (f : Jg E M)
    (hf : Qg (𝓡 3) (𝓡 3) ∞ f f.source)
    (hf' : Qg (𝓡 3) (𝓡 3) ∞ f.symm f.target)
    {x : E} (hx : x ∈ f.source) :
    (mfderiv (𝓡 3) (𝓡 3) f x).IsInvertible := by
  have hdf := (hf.contMDiffAt (f.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdi := (hf'.contMDiffAt
    (f.open_target.mem_nhds (f.map_source hx))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp x hdi hdf
  have hid : (f.symm ∘ f) =ᶠ[𝓝 x] (id : E → E) := by
    filter_upwards [f.open_source.mem_nhds hx] with y hy
    exact f.left_inv hy
  have hleft : (mfderiv (𝓡 3) (𝓡 3) f.symm (f x)).comp
      (mfderiv (𝓡 3) (𝓡 3) f x) = ContinuousLinearMap.id ℝ E := by
    rw [← hcomp, hid.mfderiv_eq, mfderiv_id]
    ext v
    rfl
  apply RiemannianMetric.fGY
  intro v w hvw
  have hv := congrArg (fun L : E →L[ℝ] E => L v) hleft
  have hw := congrArg (fun L : E →L[ℝ] E => L w) hleft
  exact hv.symm.trans ((congrArg
    (mfderiv (𝓡 3) (𝓡 3) f.symm (f x)) hvw).trans hw)
theorem vii
    (g : RiemannianMetric 3 M) (p : M) :
    ∃ R : ℝ, 0 < R ∧ ∃ e : E → M,
      e 0 = p ∧ Qg (𝓡 3) (𝓡 3) ∞ e (ball 0 R) ∧
      (∀ x ∈ ball 0 R, (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible) ∧
      (∀ v w, g.c7 e 0 v w = inner ℝ v w) ∧
      (∀ x ∈ ball 0 R, ∀ w, g.c7 e x x w = inner ℝ x w) := by
  obtain ⟨f, hf0, hfp, hf, hf', afr, _⟩ := g.eHQ p
  obtain ⟨L, hL⟩ := g.eJf p
  have ifL (v w : E) : g.inner p (L v) (L w) = inner ℝ v w := by
    simpa only [g.eJe] using hL v w
  let V : Set E := L ⁻¹' f.source
  have hV : V ∈ 𝓝 (0 : E) := by
    exact L.continuous.continuousAt.preimage_mem_nhds
      (by simpa only [map_zero] using f.open_source.mem_nhds hf0)
  obtain ⟨R, hR, hRV⟩ := Metric.mem_nhds_iff.mp hV
  let e : E → M := f ∘ L
  have fhk : Qs (𝓡 3) (𝓡 3) ∞ L :=
    contMDiff_iff_contDiff.mpr L.contDiff
  have he : Qg (𝓡 3) (𝓡 3) ∞ e (ball 0 R) :=
    hf.comp fhk.contMDiffOn hRV
  have hder (x : E) (hx : x ∈ ball 0 R) :
      mfderiv (𝓡 3) (𝓡 3) e x =
        (mfderiv (𝓡 3) (𝓡 3) f (L x)).comp L.toContinuousLinearMap := by
    have h := mfderiv_comp x
      ((hf.contMDiffAt (f.open_source.mem_nhds (hRV hx))).mdifferentiableAt (by simp))
      ((fhk x).mdifferentiableAt (by simp))
    simpa only [ContinuousLinearEquiv.mfderiv_eq] using h
  have hi (x : E) (hx : x ∈ ball 0 R) :
      (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible := by
    apply RiemannianMetric.fGY
    rw [hder x hx]
    exact (vih f hf hf'
      (hRV hx)).injective.comp L.injective
  have dMg (x : E) (hx : x ∈ ball 0 R) (w : E) :
      g.c7 e x x w = inner ℝ x w := by
    change g.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x x)
      (mfderiv (𝓡 3) (𝓡 3) e x w) = _
    rw [hder x hx]
    exact (afr (L x) (hRV hx) (L w)).trans (ifL x w)
  have hcenter : ∀ v w, g.c7 e 0 v w = inner ℝ v w := by
    apply vig
      ((g.aii
        (he.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR)))).differentiableAt
          (by simp))
      (isOpen_ball.mem_nhds (mem_ball_self hR)) dMg
  refine ⟨R, hR, e, ?_, he, hi, hcenter, dMg⟩
  simpa only [e, Function.comp_apply, map_zero] using hfp
end PoincareMT.nF.iG
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
theorem vjq
    {f : aZ → M}
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (q : aZ) {U : Set M} (hU : IsOpen U) (hqU : f q ∈ U) :
    ∃ (V : Set M) (r : M → aZ),
      IsOpen V ∧ f q ∈ V ∧ V ⊆ U ∧
      Qg (𝓡 3) (𝓡 2) ∞ r V ∧
      ∀ z : aZ, f z ∈ V → r (f z) = z := by
  let h : Manifold.IsImmersionAt (𝓡 2) (𝓡 3) ∞ f q :=
    hf.isImmersion.isImmersionAt q
  let P : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) h.complement).comp
      h.equiv.symm.toContinuousLinearMap
  let p : M → Qa ℝ (Fin 2) :=
    fun y => P ((h.codChart.extend (𝓡 3)) y)
  let r : M → aZ := fun y => (h.domChart.extend (𝓡 2)).symm (p y)
  have hp : Qg (𝓡 3) 𝓘(ℝ, Qa ℝ (Fin 2)) ∞ p
      h.codChart.source :=
    P.contMDiff.comp_contMDiffOn
      (h.codChart.contMDiffOn_extend h.codChart_mem_maximalAtlas)
  have hpf (z : aZ) (hz : z ∈ h.domChart.source) :
      p (f z) = (h.domChart.extend (𝓡 2)) z := by
    have hzt : (h.domChart.extend (𝓡 2)) z ∈ (h.domChart.extend (𝓡 2)).target :=
      (h.domChart.extend (𝓡 2)).map_source (by simpa using hz)
    have heq := h.writtenInCharts hzt
    change (h.codChart.extend (𝓡 3))
        (f ((h.domChart.extend (𝓡 2)).symm ((h.domChart.extend (𝓡 2)) z))) =
      h.equiv ((h.domChart.extend (𝓡 2)) z, 0) at heq
    rw [h.domChart.extend_left_inv hz] at heq
    change P ((h.codChart.extend (𝓡 3)) (f z)) = _
    rw [heq]
    simp [P]
  obtain ⟨O, hO, hOf⟩ :=
    hf.isEmbedding.isInducing.isOpen_iff.mp h.domChart.open_source
  let V : Set M := (U ∩ O) ∩
    (h.codChart.source ∩ p ⁻¹' (h.domChart.extend (𝓡 2)).target)
  have hV : IsOpen V :=
    (hU.inter hO).inter
      (hp.continuousOn.isOpen_inter_preimage h.codChart.open_source
        h.domChart.isOpen_extend_target)
  have hqO : f q ∈ O := by
    have : q ∈ f ⁻¹' O := by rw [hOf]; exact h.mem_domChart_source
    exact this
  have hqV : f q ∈ V := by
    refine ⟨⟨hqU, hqO⟩, h.mem_codChart_source, ?_⟩
    change p (f q) ∈ (h.domChart.extend (𝓡 2)).target
    rw [hpf q h.mem_domChart_source]
    exact (h.domChart.extend (𝓡 2)).map_source (by simpa using h.mem_domChart_source)
  have hrs : Qg 𝓘(ℝ, Qa ℝ (Fin 2)) (𝓡 2) ∞
      (h.domChart.extend (𝓡 2)).symm (h.domChart.extend (𝓡 2)).target := by
    rw [h.domChart.extend_target']
    exact contMDiffOn_extend_symm h.domChart_mem_maximalAtlas
  refine ⟨V, r, hV, hqV, fun _ hy => hy.1.1,
    hrs.comp (hp.mono fun _ hy => hy.2.1) (fun _ hy => hy.2.2), ?_⟩
  intro z hz
  have aVF : z ∈ h.domChart.source := by
    rw [← hOf]
    exact hz.1.2
  change (h.domChart.extend (𝓡 2)).symm (p (f z)) = z
  rw [hpf z aVF]
  exact h.domChart.extend_left_inv aVF
end PoincareMT.nF
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.Generalized.asS
set_option backward.isDefEq.respectTransparency false in
theorem u52
    {n : ℕ} {M : Type u} [Qb M] [T2Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T aUx : ℝ)
    (kB : 0 < aUx) (ko : Icc (T - aUx) T ⊆ J)
    {c b : ℝ} (hc : 0 < c) (hcb : c < b) (hb : b < aUx)
    (g : RiemannianMetric n M) (p q : M) {R C S : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hcompact : Ql (closure (g.ball p R))) (hq : q ∈ g.ball p R)
    (hnorm : ∀ t ∈ Icc c b, ∀ x (v : Qe (𝓡 n) x),
      (F.metric (T - t)).cV x v ≤ C * g.cV x v)
    (hscalar : ∀ t ∈ Icc c b, ∀ x,
      (F.connection (T - t)).aF x ≤ S) :
    ∃ Q : adA F T c b, Nonempty (a1F Q) ∧
      Q.curve c = p ∧ Q.curve b = q ∧
      ag4 F T c b Q.curve ≤
        Real.sqrt b * (S + (C * R / (b - c)) ^ 2) * (b - c) := by
  obtain ⟨γ, hγ, hγ0, hγ1, oM⟩ := g.u53 p q hR hcompact hq
  have hbc : 0 < b - c := sub_pos.mpr hcb
  let α : ℝ → M := fun s => γ ((s ^ 2 - c) / (b - c))
  have hα : Qs 𝓘(ℝ) (𝓡 n) ∞ α :=
    hγ.comp (((contMDiff_id.pow 2).sub contMDiff_const).div_const (b - c))
  obtain ⟨P, hP, _⟩ := xT.fND F jo
    T aUx kB ko b (hc.trans hcb) hb α univ isOpen_univ
      (subset_univ _) hα.contMDiffOn
  have hsub : Icc c b ⊆ Icc 0 b := fun _ ht => ⟨hc.le.trans ht.1, ht.2⟩
  let Q : adA F T c b := {
    curve := P.curve
    nonnegative := hc.le
    ordered := hcb
    bhj := P.bhj
    agF := fun t ht => P.agF t (hsub ht)
    continuous := P.continuous.mono hsub
    regular := P.regular.mono (fun _ ht => ⟨hc.trans ht.1, ht.2⟩)
    a1G := P.a1G.mono_set (by
      rw [uIcc_of_le hcb.le, uIcc_of_le (hc.trans hcb).le]
      exact hsub)
  }
  have hQ (t : ℝ) (ht : 0 ≤ t) : Q.curve t = γ ((t - c) / (b - c)) := by
    change P.curve t = _
    rw [hP]
    dsimp only [α]
    rw [Real.sq_sqrt ht]
  have l7 : Nonempty (a1F Q) := ⟨{
    curve := α
    domain := univ
    acq := isOpen_univ
    adn := subset_univ _
    smooth := hα.contMDiffOn
    agrees := fun s _ => by rw [hQ _ (sq_nonneg s)]
  }⟩
  have hQc : Q.curve c = p := by simpa only [hQ c hc.le, sub_self, zero_div] using hγ0
  have hQb : Q.curve b = q := by
    simpa only [hQ b (hc.trans hcb).le, div_self hbc.ne'] using hγ1
  refine ⟨Q, l7, hQc, hQb, ?_⟩
  have u54 (t : ℝ) (ht : t ∈ Icc c b) :
      aBX F T Q.curve t ≤
        Real.sqrt b * (S + (C * R / (b - c)) ^ 2) := by
    have htpos : 0 < t := hc.trans_le ht.1
    have u7 : (t - c) / (b - c) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ht.1) hbc.le,
        (div_le_one hbc).mpr (sub_le_sub_right ht.2 c)⟩
    have heq : Q.curve =ᶠ[𝓝 t] (fun s => γ ((s - c) / (b - c))) :=
      Filter.eventually_of_mem (Ioi_mem_nhds htpos) (fun s hs => hQ s hs.le)
    have hd : Qr (fun s : ℝ => (s - c) / (b - c)) (1 / (b - c)) t :=
      ((hasDerivAt_id t).sub_const c).div_const (b - c)
    have hmap : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => (s - c) / (b - c)) t 1 =
        (1 / (b - c)) • (1 : ℝ) := by
      rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv]
      change (ContinuousLinearMap.toSpanSingleton ℝ (1 / (b - c))) (1 : ℝ) =
        (1 / (b - c)) * 1
      simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, mul_one]
    have aev : jV (n := n) Q.curve t =
        (1 / (b - c)) • jV (n := n) γ ((t - c) / (b - c)) := by
      unfold jV
      rw [heq.mfderiv_eq]
      have hm := mfderiv_comp_apply (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (I'' := 𝓡 n)
        t (f := fun s : ℝ => (s - c) / (b - c)) (g := γ)
        (hγ.contMDiffAt.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
          (1 : ℝ)
      rw [hmap, map_smul] at hm
      exact hm
    have d7U : g.cV (Q.curve t) (jV Q.curve t) =
        (1 / (b - c)) *
          g.cV (γ ((t - c) / (b - c)))
            (jV γ ((t - c) / (b - c))) := by
      rw [aev, hQ t htpos.le]
      simp only [RiemannianMetric.cV, map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg (1 / (b - c))),
        Real.sqrt_sq (by positivity : 0 ≤ 1 / (b - c))]
    have an1 : (F.metric (T - t)).cV (Q.curve t) (jV Q.curve t) ≤
        C * R / (b - c) := by
      calc
        _ ≤ C * g.cV (Q.curve t) (jV Q.curve t) :=
          hnorm t ht _ _
        _ = C * ((1 / (b - c)) *
            g.cV (γ ((t - c) / (b - c)))
              (jV γ ((t - c) / (b - c)))) := by rw [d7U]
        _ ≤ C * ((1 / (b - c)) * R) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (oM _ u7) (by positivity)) hC
        _ = C * R / (b - c) := by ring
    have zQ : (F.metric (T - t)).inner (Q.curve t)
        (jV Q.curve t) (jV Q.curve t) ≤
          (C * R / (b - c)) ^ 2 := by
      have hnonneg : 0 ≤ (F.metric (T - t)).inner (Q.curve t)
          (jV Q.curve t) (jV Q.curve t) := by
        by_cases hv : jV (n := n) Q.curve t = 0
        · simp [hv]
        · exact ((F.metric (T - t)).pos _ _ hv).le
      have aek : ((F.metric (T - t)).cV (Q.curve t)
          (jV Q.curve t)) ^ 2 =
          (F.metric (T - t)).inner (Q.curve t)
            (jV Q.curve t) (jV Q.curve t) := Real.sq_sqrt hnonneg
      rw [← aek]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) an1 2
    unfold aBX
    calc
      _ ≤ Real.sqrt t * (S + (C * R / (b - c)) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (hscalar t ht _) zQ) (Real.sqrt_nonneg t)
      _ ≤ Real.sqrt b * (S + (C * R / (b - c)) ^ 2) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (add_nonneg hS (sq_nonneg _))
  have hi := intervalIntegral.integral_mono_on hcb.le Q.a1G
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ => Real.sqrt b * (S + (C * R / (b - c)) ^ 2)) volume c b) u54
  simpa only [ag4, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hi
end PoincareMT.Generalized.asS
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ODE
variable {E : Type*} [Qc E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
private noncomputable local instance cIM : Qc (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 : Qh ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qc (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qh ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance d9a :
    Qc (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance euf :
    Qh ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem vDV {a b : ℝ} (hab : a < b)
    {S : Set E} (hS : IsOpen S)
    (B : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (V : ℝ × E → ℝ)
    (hB : Qk ℝ ∞ B (Icc a b ×ˢ S)) (hV : Qk ℝ ∞ V (Icc a b ×ˢ S))
    (hpos : ∀ z ∈ Icc a b ×ˢ S, ∀ v : E, v ≠ 0 → 0 < B z v v)
    (u d : ℝ → E) (hu : Qj u (Icc a b)) (hmem : MapsTo u (Icc a b) S)
    (hud : ∀ s ∈ Ioo a b, Qr u (d s) s)
    (hd : MemLp d 2 (volume.restrict (Icc a b)))
    (hPd : ∀ s ∈ Ioo a b,
      Qr (fun r => PoincareMT.M08.aPc (B (r, u r)) (d r))
        (PoincareMT.M08.aQC
          (PoincareMT.M08.auF (Icc a b) S B (s, u s))
          (PoincareMT.M08.auF (Icc a b) S V (s, u s)) (d s)) s) :
    Qk ℝ ∞ u (Icc a b) ∧ EqOn (derivWithin u (Icc a b)) d (Ioo a b) ∧
      ∀ s ∈ Icc a b,
        HasDerivWithinAt
          (fun r => PoincareMT.M08.aPc (B (r, u r))
            (derivWithin u (Icc a b) r))
          (PoincareMT.M08.aQC
            (PoincareMT.M08.auF (Icc a b) S B (s, u s))
            (PoincareMT.M08.auF (Icc a b) S V (s, u s))
            (derivWithin u (Icc a b) s)) (Icc a b) s := by
  let C := Icc a b
  let DB := PoincareMT.M08.auF C S B
  let DV := PoincareMT.M08.auF C S V
  have hDB : Qk ℝ ∞ DB (C ×ˢ S) :=
    PoincareMT.M08.btF (uniqueDiffOn_Icc hab) hS B hB
  have hDV : Qk ℝ ∞ DV (C ×ˢ S) :=
    PoincareMT.M08.btF (uniqueDiffOn_Icc hab) hS V hV
  let A := fun z : ℝ × E => InnerProductSpace.continuousLinearMapOfBilin (B z)
  let F := fun t (z : E × E) => PoincareMT.M08.aQC (DB (t, z.1)) (DV (t, z.1)) z.2
  have hA : Qk ℝ ∞ A (C ×ˢ S) := contDiffOn_const.clm_comp hB
  have hunit : ∀ z ∈ C ×ˢ S, IsUnit (A z) :=
    fun z hz => PoincareMT.M08.dkt (B z) (hpos z hz)
  let Ω := C ×ˢ (S ×ˢ (univ : Set E))
  let k := fun z : ℝ × (E × E) => (z.1, z.2.1)
  have hk : Qk ℝ ∞ k Ω := contDiffOn_fst.prodMk contDiffOn_snd.fst
  have a29 : MapsTo k Ω (C ×ˢ S) := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hargs : Qk ℝ ∞
      (fun z : ℝ × (E × E) => ((DB (z.1, z.2.1), DV (z.1, z.2.1)), z.2.2)) Ω :=
    ((hDB.comp hk a29).prodMk (hDV.comp hk a29)).prodMk contDiffOn_snd.snd
  have ayH := (PoincareMT.M08.fQu (E := E)).comp_contDiffOn hargs
  have hF : Qk ℝ ∞ (Function.uncurry F) Ω := by
    apply ayH.congr
    intro z _
    rfl
  have r7 : Qj (fun s => (s, u s)) C := continuousOn_id.prodMk hu
  have cA9 : MapsTo (fun s => (s, u s)) C (C ×ˢ S) :=
    fun _ hs => ⟨hs, hmem hs⟩
  have hBc := hB.continuousOn.comp r7 cA9
  have gu9 := hDB.continuousOn.comp r7 cA9
  have oZ8 := hDV.continuousOn.comp r7 cA9
  obtain ⟨cB, hcB⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  obtain ⟨cDB, vDW⟩ := isCompact_Icc.exists_bound_of_continuousOn gu9
  obtain ⟨cDV, vDX⟩ := isCompact_Icc.exists_bound_of_continuousOn oZ8
  let K := |cB| + |cDB| + |cDV|
  have hK : 0 ≤ K := by positivity
  have aq1 : ∀ s ∈ C, ‖B (s, u s)‖ ≤ K ∧ ‖DB (s, u s)‖ ≤ K ∧ ‖DV (s, u s)‖ ≤ K := by
    intro s hs
    have hb := hcB s hs
    have hdb := vDW s hs
    have hdv := vDX s hs
    dsimp only [Function.comp_apply] at hb hdb hdv
    dsimp only [K]
    constructor
    · linarith [le_abs_self cB, abs_nonneg cDB, abs_nonneg cDV]
    constructor
    · linarith [le_abs_self cDB, abs_nonneg cB, abs_nonneg cDV]
    · linarith [le_abs_self cDV, abs_nonneg cB, abs_nonneg cDB]
  have hQ := (PoincareMT.M08.eQV hab.le hK d hd
    (fun s => B (s, u s)) (fun s => DB (s, u s)) (fun s => DV (s, u s))
    hBc gu9 oZ8 aq1).2
  exact vDY hab A F hA hunit hF u d hu hmem hud hd hQ hPd
end ODE
end
section
set_option synthInstance.maxSize 2048
open Set Filter
open scoped ContDiff NNReal Topology
namespace PoincareMT.k6
variable {E : Type*} [Qc E] [Qh ℝ E] [FiniteDimensional ℝ E]
theorem vDK {a b : ℝ} (hab : a < b)
    {U S : Set E} (hU : IsOpen U) (hS : Ql S) (hconvex : Convex ℝ S) (hsub : S ⊆ U)
    (B : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (V : ℝ × E → ℝ)
    (hB : Qk ℝ ∞ B (Icc a b ×ˢ U)) (hV : Qk ℝ ∞ V (Icc a b ×ˢ U))
    (hpos : ∀ z ∈ Icc a b ×ˢ U, ∀ v : E, v ≠ 0 → 0 < B z v v) :
    ∃ m : ℝ, 0 < m ∧ ∃ K : ℝ≥0,
      (∀ z ∈ Icc a b ×ˢ S, ∀ v : E, m * ‖v‖ ^ 2 ≤ B z v v) ∧
      ∀ s ∈ Icc a b,
        LipschitzOnWith K (fun z => B (s, z)) S ∧
        LipschitzOnWith K (fun z => M08.auF (Icc a b) U B (s, z)) S ∧
        LipschitzOnWith K (fun z => M08.auF (Icc a b) U V (s, z)) S := by
  have cQ : Icc a b ×ˢ S ⊆ Icc a b ×ˢ U := prod_mono_right hsub
  obtain ⟨m, hm, atg⟩ := M08.eQU
    (isCompact_Icc.prod hS) B (hB.continuousOn.mono cQ)
    (fun z hz => hpos z (cQ hz))
  have hDB := M08.btF (uniqueDiffOn_Icc hab) hU B hB
  have hDV := M08.btF (uniqueDiffOn_Icc hab) hU V hV
  obtain ⟨K₀, hK₀⟩ := lvT hab hU hS hconvex hsub B hB
  obtain ⟨K₁, hK₁⟩ := lvT hab hU hS hconvex hsub _ hDB
  obtain ⟨K₂, hK₂⟩ := lvT hab hU hS hconvex hsub _ hDV
  refine ⟨m, hm, K₀ + K₁ + K₂, atg, ?_⟩
  intro s hs
  refine ⟨(hK₀ s hs).weaken ?_, (hK₁ s hs).weaken ?_, (hK₂ s hs).weaken ?_⟩
  · exact (le_add_of_nonneg_right (show 0 ≤ K₁ from zero_le)).trans
      (le_add_of_nonneg_right (show 0 ≤ K₂ from zero_le))
  · exact (le_add_of_nonneg_left (show 0 ≤ K₀ from zero_le)).trans
      (le_add_of_nonneg_right (show 0 ≤ K₂ from zero_le))
  · exact le_add_of_nonneg_left (show 0 ≤ K₀ + K₁ from zero_le)
theorem vDL {m β η : ℝ} (hm : 0 < m) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ d ≤ η ∧ ∀ b ∈ Ioc (0 : ℝ) d, 0 < m / 4 - β * b ^ 2 := by
  have hc : ContinuousAt (fun b : ℝ => m / 4 - β * b ^ 2) 0 := by fun_prop
  have hpos : 0 < m / 4 - β * (0 : ℝ) ^ 2 := by simpa using div_pos hm (by norm_num : (0 : ℝ) < 4)
  have ae3 : ∀ᶠ b in 𝓝 (0 : ℝ), 0 < m / 4 - β * b ^ 2 := hc.eventually (Ioi_mem_nhds hpos)
  obtain ⟨ε, hε, hbound⟩ := Metric.eventually_nhds_iff.mp ae3
  refine ⟨min η (ε / 2), lt_min hη (half_pos hε), min_le_left _ _, ?_⟩
  intro b hb
  apply hbound
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hb.1]
  exact (hb.2.trans (min_le_right _ _)).trans_lt (half_lt_self hε)
end PoincareMT.k6
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.k6
variable {E H : Type*} [Qc E] [Qh ℝ E]
  [FiniteDimensional ℝ E] [Qc H] [Qh ℝ H]
theorem vEf
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    {b : ℝ} (hb : 0 < b) (f : ℝ × E → H)
    (hf : Qk ℝ ∞ f (Icc 0 b ×ˢ U)) (q : H)
    (hzero : ∀ y ∈ U, f (0, y) = q) (L : E →L[ℝ] H)
    (hL : Function.Injective L)
    (aev : ∀ y ∈ U, derivWithin (fun s => f (s, y)) (Icc 0 b) 0 = L y) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ d : ℝ, 0 < d ∧ d ≤ b ∧
        ∀ y ∈ V, ∀ s ∈ Ioc 0 d,
          Function.Injective (fderiv ℝ (fun z => f (s, z)) y) := by
  let C := Icc (0 : ℝ) b
  let D := M08.auF C U f
  let A := M08.aYK C U f
  have hC : Qv ℝ C := uniqueDiffOn_Icc hb
  have h0 : (0 : ℝ) ∈ C := ⟨le_rfl, hb.le⟩
  have hD := M08.btF hC hU f hf
  have hA := M08.dOY hC hU f hf
  have asP (y : E) (hy : y ∈ U) : D (0, y) = 0 := by
    have heq : (fun z => f (0, z)) =ᶠ[𝓝 y] fun _ => q := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hzero z hz
    have hd := (M08.bdT hU f hf h0 hy).fderiv
    rw [heq.fderiv_eq, fderiv_const_apply] at hd
    exact hd.symm
  have aj7 : (fun y => A (0, y)) =ᶠ[𝓝 x] L := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ((M08.dzp f hf h0 hy).derivWithin (hC 0 h0)).symm.trans
      (aev y hy)
  have hsp : M08.auF C U A (0, x) = L := by
    have hd := (M08.bdT hU A hA h0 hx).fderiv
    rw [aj7.fderiv_eq, L.fderiv] at hd
    exact hd.symm
  have nQ : M08.aYK C U D (0, x) = L := by
    ext v
    rw [M08.jFT hC hU f hf ⟨h0, hx⟩
      (M08.fim hb hU h0 hx) v]
    exact congrArg (fun M : E →L[ℝ] H => M v) hsp
  obtain ⟨V, hV, hxV, hVU, d, hd, hdb, adX⟩ :=
    vEg hU hx hb D hD asP L hL nQ
  refine ⟨V, hV, hxV, hVU, d, hd, hdb, ?_⟩
  intro y hy s hs
  rw [(M08.bdT hU f hf ⟨hs.1.le, hs.2.trans hdb⟩ (hVU hy)).fderiv]
  exact adX y hy s hs
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem gAl {J C D : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x₀ : M)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) (hDC : D ⊆ C) {s : ℝ} (hs : s ∈ D)
    {z : Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (hz : z.1 ∈ (extChartAt (𝓡 n) x₀).target) :
    M08.aSd F T x₀ D s z = M08.aSd F T x₀ C s z := by
  have hU := isOpen_extChartAt_target (I := 𝓡 n) x₀
  have hB := (M08.bdT hU _
    (M08.btE F T x₀ (fun t ht => htime t (hDC ht))) hs hz).unique
    (M08.bdT hU _
      (M08.btE F T x₀ htime) (hDC hs) hz)
  have hP := (M08.bdT hU _
    (M08.cRW F jo T x₀
      (fun t ht => htime t (hDC ht))) hs hz).unique
    (M08.bdT hU _
      (M08.cRW F jo T x₀ htime) (hDC hs) hz)
  simp only [M08.aSd, hB, hP]
theorem vFM {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x₀ : M)
    {a b s₀ : ℝ} (hab : a < b) (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (hs₀ : s₀ ∈ Icc a b)
    {z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hz₀ : z₀.1 ∈ (extChartAt (𝓡 n) x₀).target) :
    ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ),
      let C := Icc (max a (s₀ - δ)) (min b (s₀ + δ))
      max a (s₀ - δ) < min b (s₀ + δ) ∧
      ∃ α : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ →
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ContinuousOn α (closedBall z₀ r ×ˢ C) ∧
        ∀ z ∈ closedBall z₀ r, α (z, s₀) = z ∧
          (∀ s ∈ C, (α (z, s)).1 ∈ (extChartAt (𝓡 n) x₀).target) ∧
          ContDiffOn ℝ ∞ (fun s => α (z, s)) C ∧
          ∀ s ∈ C, HasDerivWithinAt (fun t => α (z, t))
            (M08.aSd F T x₀ C s (α (z, s))) C s := by
  obtain ⟨δ, hδ, r, hr, hcd, α, hc, hα⟩ := o0l hab
    ((isOpen_extChartAt_target (I := 𝓡 n) x₀).prod isOpen_univ)
    (Function.uncurry (M08.aSd F T x₀ (Icc a b)))
    (M08.eQW F jo T x₀ (uniqueDiffOn_Icc hab) htime)
    hs₀ ⟨hz₀, mem_univ _⟩
  refine ⟨δ, hδ, r, hr, hcd, α, hc, ?_⟩
  intro z hz
  obtain ⟨hi, hmap, hsm, hd⟩ := hα z hz
  refine ⟨hi, fun s hs => (hmap hs).1, hsm, ?_⟩
  intro s hs
  have hsub : Icc (max a (s₀ - δ)) (min b (s₀ + δ)) ⊆ Icc a b :=
    fun t ht => ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
  rw [gAl F jo T x₀ htime hsub hs (hmap hs).1]
  exact hd s hs
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {E : Type v} [Qc E] [Qh ℝ E]
  {C : Set ℝ} {U : Set E} {γ : ℝ × E → G.Point}
theorem o0u (hC : Qv ℝ C) (hU : IsOpen U)
    (hγ : Qg ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E))) (gI n) ∞ γ (C ×ˢ U)) :
    Qg ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E)))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z : ℝ × E => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) (γ z)
        (bcs G (fun r => γ (r, z.2)) C z.1)) (C ×ˢ U) := by
  have aks := hγ.gzO
    hC hU.uniqueDiffOn (1 : ℝ) (k := ∞) (by simp)
  have r8 : Qs (gI n).tangent
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Qn (gI n) G.Point =>
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := G.Horizontal) v.proj (G.e9.aou v.proj v.2)) :=
    G.e9.b5W
  exact r8.comp_contMDiffOn aks
set_option maxHeartbeats 1000000 in
theorem ijg (j5 : aaM.{u} n)
    (hC : Qv ℝ C) (hU : IsOpen U)
    (hγ : Qg ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E))) (gI n) ∞ γ (C ×ˢ U)) :
    Qk ℝ ∞ (fun z : ℝ × E =>
      a4q G (fun r => γ (r, z.2)) C z.1) (C ×ˢ U) := by
  have hα : Qg (𝓘(ℝ, ℝ × E)) (gI n) ∞ γ (C ×ˢ U) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hγ
  have hA : Qg (𝓘(ℝ, ℝ × E))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z : ℝ × E => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) (γ z)
        (bcs G (fun r => γ (r, z.2)) C z.1)) (C ×ˢ U) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact o0u hC hU hγ
  have d7 := G.e9.q8.contMDiff.comp_contMDiffOn hα
  have hpair := d7.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial G.Point ℝ) hA hA
  have hg : Qg (𝓘(ℝ, ℝ × E)) (𝓘(ℝ, ℝ)) ∞
      (fun z => G.e9.q8.inner (γ z)
        (bcs G (fun r => γ (r, z.2)) C z.1)
        (bcs G (fun r => γ (r, z.2)) C z.1)) (C ×ˢ U) := by
    intro z hz
    simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
      using (Bundle.contMDiffWithinAt_totalSpace.mp (hpair z hz)).2
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hscalar := (H.bdO.comp_contMDiffOn hα).contDiffOn
  exact ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul hscalar).add
    (contDiffOn_const.mul hg.contDiffOn)
end PoincareMT.k6
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (dEu)
end PoincareMT.Proofs.M09
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (eTZ)
end PoincareMT.Proofs.M09
end
