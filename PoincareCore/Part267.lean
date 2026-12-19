/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Calculus.Deriv.Mul
import PoincareCore.Part263
import PoincareCore.Part264
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContMDiffOn
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => NormedAddCommGroup
local notation:max "Qg" => IsManifold
local notation:max "Qh" => NormedSpace
local notation:max "Qi" => ContDiffAt
local notation:max "Qj" => ContDiffOn
local notation:max "Qk" => TangentBundle
local notation:max "Ql" => IsCompact
local notation:max "Qm" => ContinuousOn
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => ContMDiffAt
local notation:max "Qp" => MeasurableSpace
local notation:max "Qq" => UniqueDiffOn
local notation:max "Qr" => ConnectedSpace
local notation:max "Qs" => MDifferentiableAt
local notation:max "Qt" => HasDerivAt
local notation:max "Qu" => ContDiff
local notation:max "Qv" => BorelSpace
local notation:max "Qw" => TendstoUniformlyOn
local notation:max "Qx" => NontriviallyNormedField
local notation:max "Qy" => MetricSpace
local notation:max "Qz" => NoncompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem jui (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) :
    Qt (aoD P c t)
      (oc P.flow c t x * (P.flow.metric t).inner (c x t)
        (adK P.flow c t x) (P.charts.aWi (c x t))) x := by
  let := P.charts.chartedSpace
  have hP := oY.ck1 P
  have aak : Qs 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun y => c y t) x :=
    (hc.wA_regular t ht x).mdifferentiableAt (by norm_num)
  have aaL : Qs (𝓡 (n + 1)) (𝓡 (n + 1)).tangent
      (T% P.charts.aWi) (c x t) :=
    (hP.c8V (c x t)).mdifferentiableAt (by simp)
  have aum : adf (P.flow.connection t)
      (fun y => c y t) (fun y => P.charts.aWi (c y t)) x = 0 := by
    rw [oY.dOt (P.flow.connection t) aak
      P.charts.aWi aaL]
    exact hP.fHz t (c x t) _
  have hp := oY.bSs (P.flow.connection t) aak
    ((oY.dO3 P.flow c hc ht x).mdifferentiableAt (by simp))
    (aaL.comp x aak)
  change HasDerivAt (aoD P c t) _ x at hp
  apply hp.congr_deriv
  rw [aum]
  simp only [map_zero, add_zero, adK, arh,
    map_smul, smul_apply, smul_eq_mul]
  have hv := (oY.aDl P.flow c hc ht x).ne'
  field_simp
theorem ubd (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) :
    |deriv (aoD P c t) x| ≤
      oc P.flow c t x * ah2 P.flow c t x := by
  let := P.charts.chartedSpace
  let g := P.flow.metric t
  let p := c x t
  let H := adK P.flow c t x
  let U := P.charts.aWi p
  let : RiemannianBundle (Qd (𝓡 (n + 1)) : P.charts.Point → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hU : ‖U‖ = 1 := by
    rw [norm_eq_sqrt_real_inner]
    change Real.sqrt (g.inner p U U) = 1
    rw [(oY.ck1 P).hP8]
    norm_num
  have hH : ‖H‖ = ah2 P.flow c t x := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  have hpair : |g.inner p H U| ≤ ah2 P.flow c t x := by
    change |inner ℝ H U| ≤ _
    simpa only [hU, hH, mul_one] using abs_real_inner_le_norm H U
  rw [(jui P c hc ht x).deriv, abs_mul,
    abs_of_pos (oY.aDl P.flow c hc ht x)]
  exact mul_le_mul_of_nonneg_left hpair (oY.aPJ P.flow c t x)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
local notation "X" => C(AddCircle c9, ℝ)
theorem ofE
    (F : bY n M (Icc a b)) (hab : a < b)
    {K R m0 V0 : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (af6 : awg F K K K) (hm0 : 0 < m0) (hmV : m0 ≤ V0)
    (c : ℕ → ℝ → ℝ → M) (hc : ∀ j, aeE F (c j))
    (v0n : ℕ → ℝ) (v0 : ℝ) (fHT : ∀ j, v0n j ∈ Icc m0 V0)
    (hv0 : Tendsto v0n atTop (𝓝 v0))
    (z5 : ∀ j x, oc F (c j) a x = v0n j)
    (kq : ∀ j t, t ∈ Ioo a b → ∀ x, abB F (c j) t x ≤ R)
    (V A : ℕ → ℝ → X) (A0 : ℝ → X)
    (bmp : ∀ j t, t ∈ Icc a b → ∀ x : ℝ,
      V j t (x : AddCircle c9) = oc F (c j) t x)
    (d5n : ∀ j t, t ∈ Ioo a b → ∀ x : ℝ,
      A j t (x : AddCircle c9) =
        ajm F (c j) t x + abB F (c j) t x)
    (a0q : ∀ t ∈ Ioo a b, Tendsto (fun j => A j t) atTop (𝓝 (A0 t))) :
    let _ : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
    ∃ v : ℝ → X, ContinuousOn v (Icc a b) ∧
      TendstoUniformlyOn V v atTop (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ x : ℝ, v t (x : AddCircle c9) =
        v0 * Real.exp (-((∫ r in a..t, A0 r) (x : AddCircle c9)))) ∧
      (∀ t ∈ Icc a b, ∀ x : ℝ,
        m0 * Real.exp (-(K + R) * (b - a)) ≤ v t (x : AddCircle c9) ∧
        v t (x : AddCircle c9) ≤ V0 * Real.exp ((K + R) * (b - a))) ∧
      v a = ContinuousMap.const _ v0 := by
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  dsimp only
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hAc (j : ℕ) : ContinuousOn (A j) (Ioo a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hquot : IsOpenQuotientMap
        (fun p : Ioo a b × ℝ => (p.1, (p.2 : AddCircle c9))) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    apply hquot.continuous_comp_iff.mp
    have hcont := (czi F (c j) (hc j)).continuousOn
    have hcomp : Continuous (fun p : Ioo a b × ℝ =>
        ajm F (c j) p.1.1 p.2 + abB F (c j) p.1.1 p.2) :=
      hcont.comp_continuous
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
        (fun p => ⟨mem_univ _, p.1.2⟩)
    exact hcomp.congr (fun p => (d5n j p.1.1 p.1.2 p.2).symm)
  have hAb (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) : ‖A j t‖ ≤ K + R := by
    apply (ContinuousMap.norm_le (A j t) (add_nonneg hK hR)).mpr
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [d5n j t ht x, Real.norm_eq_abs]
    have hu := (bxQ F (c j) (hc j) (Ioo_subset_Icc_self ht) x).le
    have m5 : |ajm F (c j) t x| ≤ K :=
      af6.e4 t (Ioo_subset_Icc_self ht) (c j x t)
        (afv F (c j) t x) (afv F (c j) t x) hu hu
    calc
      _ ≤ |ajm F (c j) t x| + |abB F (c j) t x| :=
        abs_add_le _ _
      _ = |ajm F (c j) t x| + abB F (c j) t x := by
        rw [abs_of_nonneg (bOJ F (c j) t x)]
      _ ≤ K + R := add_le_add m5 (kq j t ht x)
  obtain ⟨hAi, _hA0i, hIc, kXT⟩ :=
    intervalIntegral.ofF
      (fn := A) (f := A0) (μ := volume) (bound := fun _ => K + R) hab.le
      (fun j => by
        rw [← restrict_Ioo_eq_restrict_Icc]
        exact (hAc j).aestronglyMeasurable measurableSet_Ioo)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp intervalIntegrable_const)
      (fun j => by
        rw [← restrict_Ioo_eq_restrict_Icc]
        filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
        exact hAb j t ht)
      (by
        rw [← restrict_Ioo_eq_restrict_Icc]
        filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
        exact a0q t ht)
  let I : ℝ → X := fun t => ∫ r in a..t, A0 r
  let In : ℕ → ℝ → X := fun j t => ∫ r in a..t, A j r
  let ex : C(ℝ, ℝ) := ⟨Real.exp, Real.continuous_exp⟩
  let Ex : C(X, X) := ⟨fun w => ex.comp (-w), ex.continuous_postcomp.comp continuous_neg⟩
  let v : ℝ → X := fun t => v0 • Ex (I t)
  let vn : ℕ → ℝ → X := fun j t => v0n j • Ex (In j t)
  have grq (j : ℕ) : ContinuousOn (In j) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' (a := a) (hAi j) (by
        simpa only [uIcc_of_le hab.le] using ha)
  have hvc : ContinuousOn v (Icc a b) := by
    simpa +instances only [v, I, Function.comp_def, Pi.smul_apply] using!
      (continuousOn_const (c := v0)).smul (Ex.continuous.comp_continuousOn hIc)
  have tEw (j : ℕ) : ContinuousOn (vn j) (Icc a b) := by
    simpa +instances only [vn, Function.comp_def, Pi.smul_apply] using!
      (continuousOn_const (c := v0n j)).smul (Ex.continuous.comp_continuousOn (grq j))
  have tEx : TendstoUniformlyOn vn v atTop (Icc a b) := by
    let P : C(Icc a b, X) := ⟨_, hIc.domRestrict⟩
    let Pn : ℕ → C(Icc a b, X) := fun j => ⟨_, (grq j).domRestrict⟩
    have hP : Tendsto Pn atTop (𝓝 P) :=
      (hIc.tendsto_domRestrict_iff_tendstoUniformlyOn grq).mpr kXT
    have hE := (Ex.continuous_postcomp.tendsto P).comp hP
    have hmul := hv0.smul hE
    apply (hvc.tendsto_domRestrict_iff_tendstoUniformlyOn tEw).mp
    exact hmul
  have heq (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : V j t = vn j t := by
    apply ContinuousMap.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [bmp j t ht x]
    change oc F (c j) t x =
      v0n j * Real.exp (-((∫ r in a..t, A j r) (x : AddCircle c9)))
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab.le]
      exact Icc_subset_Icc le_rfl ht.2
    have aZA : (∫ r in a..t, A j r) (x : AddCircle c9) =
        ∫ r in a..t, ajm F (c j) r x + abB F (c j) r x := by
      have hcomm : (∫ r in a..t, A j r) (x : AddCircle c9) =
          ∫ r in a..t, A j r (x : AddCircle c9) :=
        ((ContinuousMap.evalCLM ℝ (x : AddCircle c9)).intervalIntegral_comp_comm
          ((hAi j).mono_set hsub)).symm
      rw [hcomm]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne t] with r hrt
      intro hr
      rw [uIoc_of_le ht.1] at hr
      exact d5n j r ⟨hr.1, (lt_of_le_of_ne hr.2 hrt).trans_le ht.2⟩ x
    rw [aZA]
    calc
      _ = Real.exp (Real.log (oc F (c j) t x)) :=
        (Real.exp_log (aDl F (c j) (hc j) ht x)).symm
      _ = _ := by
        rw [jo2 F (c j) (hc j) af6 x
          (fun r hr => kq j r hr x) ha ht ht.1, z5 j x,
          sub_eq_add_neg, Real.exp_add, Real.exp_log (hm0.trans_le (fHT j).1)]
  have bE9 : TendstoUniformlyOn V v atTop (Icc a b) :=
    tEx.congr (Eventually.of_forall fun j t ht => (heq j t ht).symm)
  refine ⟨v, hvc, bE9, fun _ _ _ => rfl, ?_, ?_⟩
  · intro t ht x
    have hvl := (continuous_eval_const (x : AddCircle c9)).tendsto (v t)
      |>.comp (bE9.tendsto_at ht)
    have hbound (j : ℕ) :
        m0 * Real.exp (-(K + R) * (b - a)) ≤ V j t (x : AddCircle c9) ∧
        V j t (x : AddCircle c9) ≤ V0 * Real.exp ((K + R) * (b - a)) := by
      rw [bmp j t ht x]
      have h := dy5 F (c j) (hc j) af6 x
        (fun r hr => kq j r hr x) ha ht ht.1
      rw [z5 j x] at h
      constructor
      · refine (mul_le_mul (fHT j).1 ?_ (Real.exp_pos _).le
          (hm0.trans_le (fHT j).1).le).trans h.1
        apply Real.exp_le_exp.mpr
        nlinarith only [ht.2, add_nonneg hK hR]
      · refine h.2.trans (mul_le_mul (fHT j).2 ?_ (Real.exp_pos _).le (hm0.le.trans hmV))
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (add_nonneg hK hR))
    exact ⟨ge_of_tendsto hvl (Eventually.of_forall fun j => (hbound j).1),
      le_of_tendsto hvl (Eventually.of_forall fun j => (hbound j).2)⟩
  · apply ContinuousMap.ext
    intro z
    change v0 * Real.exp (-((∫ r in a..a, A0 r) z)) = v0
    simp only [intervalIntegral.integral_same, ContinuousMap.zero_apply, neg_zero,
      Real.exp_zero, mul_one]
end PoincareMT.u9
end
section
open Set Filter
open scoped ContDiff Topology
theorem TendstoUniformlyOn.yNo
    {𝕜 T E F ι : Type*} [Qx 𝕜]
    [Qf T] [Qh 𝕜 T]
    [Qf E] [Qh 𝕜 E]
    [Qf F] [Qh 𝕜 F]
    {l : Filter ι} {Jk : ι → Set T} {J : Set T} {U : Set E}
    {K : Set (T × E)} {f : ι → T × E → F} {g : T × E → F}
    {n : ℕ∞ω} {r : ℕ}
    (nQ : Qw
      (fun k => iteratedFDerivWithin 𝕜 r (f k) (Jk k ×ˢ U))
      (iteratedFDerivWithin 𝕜 r g (J ×ˢ U)) l K)
    (hJ : Qq 𝕜 J) (hU : IsOpen U) (hK : K ⊆ J ×ˢ U)
    (hJk : ∀ᶠ k in l, Qq 𝕜 (Jk k))
    (hKk : ∀ᶠ k in l, K ⊆ Jk k ×ˢ U)
    (hf : ∀ᶠ k in l, Qj 𝕜 n (f k) (Jk k ×ˢ U))
    (hg : Qj 𝕜 n g (J ×ˢ U)) (hr : r ≤ n) :
    Qw
      (fun k p => iteratedFDeriv 𝕜 r (fun y => f k (p.1, y)) p.2)
      (fun p => iteratedFDeriv 𝕜 r (fun y => g (p.1, y)) p.2) l K := by
  let R := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := F) (fun _ : Fin r => ContinuousLinearMap.inr 𝕜 T E)
  have h := R.uniformContinuous.comp_tendstoUniformlyOn nQ
  apply (h.congr ?_).congr_right ?_
  · filter_upwards [hJk, hKk, hf] with k hkJ hkK hkf p hp
    exact (idQ hkJ hU hkf
      (hkK hp).1 (hkK hp).2 hr).symm
  · intro p hp
    exact (idQ hJ hU hg
      (hK hp).1 (hK hp).2 hr).symm
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
theorem bdZ.pbY
    {kappa : ℝ} {S : ami kappa}
    {G : aFe S} (yP : bdZ G)
    (arc : ∀ k, ℝ → (S.term (G.subsequence k)).carrier.carrier)
    (hbounded : ∀ t : ℝ, ∃ A : ℝ, 0 < A ∧ ∀ᶠ k in atTop,
      arc k t ∈ ((S.term (G.subsequence k)).flow.flow.metric 0).ball
        (S.term (G.subsequence k)).base A)
    (hdist : ∀ s t : ℝ, Tendsto (fun k =>
      (((S.term (G.subsequence k)).flow.flow.metric 0).edist (arc k s) (arc k t)).toReal)
      atTop (𝓝 |s - t|)) :
    ∃ γ : ℝ → G.limit.carrier.carrier, ∀ s t : ℝ,
      (G.limit.flow.flow.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t| := by
  classical
  obtain ⟨e, he, _, hconv⟩ := yP.dTg
  let g := G.limit.flow.flow.metric 0
  let : Qy G.limit.carrier.carrier := G.limit.carrier.aTE g
  let a := fun k t => ((e k).inverse (0, arc k t)).2
  have hbase := fun k => (he k).2
  choose A hA hbound using hbounded
  have hcompact (t : ℝ) : Ql (closure (g.ball G.limit.base (2 * A t))) :=
    g.aLd (G.limit.flow.complete 0 le_rfl)
      G.limit.base (2 * A t)
  have hpre (t : ℝ) : ∀ᶠ k in atTop, a k t ∈ closure (g.ball G.limit.base (2 * A t)) := by
    obtain ⟨j, hj⟩ := G.aoZ (hcompact t)
    have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
    filter_upwards [hbound t, eventually_ge_atTop j,
      hconv.jKw hbase (hA t)
        (by norm_num : (1 : ℝ) < 2)] with k hk hkj hcover
    obtain ⟨z, hz, hzeq⟩ := hcover hk
    have fO1 := hmono hkj (hj (subset_closure hz))
    let E := (e k).baT (mem_Iic.mpr le_rfl) (G.ae9 k)
    have hinv : a k t = z := by
      change E.symm (arc k t) = z
      change E z = arc k t at hzeq
      rw [← hzeq, E.left_inv fO1]
    rw [hinv]
    exact subset_closure hz
  have abE : ∀ t : ℝ, ∃ q : G.limit.carrier.carrier,
      Tendsto (fun k => a k t) (hyperfilter ℕ : Filter ℕ) (𝓝 q) := by
    intro t
    obtain ⟨q, _, hq⟩ := (hcompact t).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map fun k => a k t)
      ((hpre t).filter_mono Nat.hyperfilter_le_atTop)
    rw [Ultrafilter.coe_map] at hq
    exact ⟨q, hq⟩
  choose γ hγ using abE
  have yQ (s t : ℝ) : Tendsto (fun k => dist (a k s) (a k t)) atTop (𝓝 |s - t|) := by
    apply hconv.v9C hbase (fun k => arc k s)
      (fun k => arc k t) (A := max (A s) (A t)) (lt_max_of_lt_left (hA s))
    · exact (hbound s).mono fun k hk =>
        hk.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact (hbound t).mono fun k hk =>
        hk.trans_le (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    · exact hdist s t
  refine ⟨γ, fun s t => ?_⟩
  have hd : dist (γ s) (γ t) = |s - t| :=
    tendsto_nhds_unique ((hγ s).dist (hγ t))
      ((yQ s t).mono_left Nat.hyperfilter_le_atTop)
  rw [← ENNReal.ofReal_toReal (g.edist_ne_top (γ s) (γ t))]
  exact congrArg ENNReal.ofReal hd
theorem bdZ.v9F
    {kappa : ℝ} {S : ami kappa}
    {G : aFe S} (yP : bdZ G)
    (amp : ∀ k, Qz (S.term (G.subsequence k)).carrier.carrier)
    (aWA : ∀ k, RiemannianMetric.aHG
      ((S.term (G.subsequence k)).flow.flow.metric 0))
    (b9 : ∀ k, d9 ((S.term (G.subsequence k)).flow.flow.metric 0))
    (cQ : ∀ k, (b9 k).epsilon ≤ buV)
    {eu8 : ℝ} (dbd : 0 ≤ eu8)
    (iJ : ∀ k, (((S.term (G.subsequence k)).flow.flow.metric 0).edist
      (b9 k).center (S.term (G.subsequence k)).base).toReal ≤ eu8)
    {B : ℝ} (hB : 0 ≤ B) (jg : ∀ k, (b9 k).scale ≤ B)
    (alQ : Tendsto (fun k =>
      (((S.term (G.subsequence k)).flow.flow.metric 0).edist
        (aWA k).center (S.term (G.subsequence k)).base).toReal) atTop atTop) :
    ∃ γ : ℝ → G.limit.carrier.carrier, ∀ s t : ℝ,
      (G.limit.flow.flow.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t| := by
  classical
  let C := (2 * Real.pi) * B + eu8
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (by positivity) hB) dbd
  let d := fun k => (((S.term (G.subsequence k)).flow.flow.metric 0).edist
    (aWA k).center (S.term (G.subsequence k)).base).toReal
  let radius := fun k => (d k - (C + 1)) / 2
  have aao : Tendsto radius atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [alQ.eventually_ge_atTop (2 * a + C + 1)] with k hk
    dsimp [radius, d]
    change 2 * a + C + 1 ≤ d k at hk
    change a ≤ (d k - (C + 1)) / 2
    linarith
  have ko (k : ℕ) : ∃ arc : ℝ → (S.term (G.subsequence k)).carrier.carrier,
      (((S.term (G.subsequence k)).flow.flow.metric 0).edist
        (arc 0) (S.term (G.subsequence k)).base).toReal ≤ C ∧
      ∀ s t : ℝ, |s| ≤ radius k → |t| ≤ radius k →
        ((S.term (G.subsequence k)).flow.flow.metric 0).edist (arc s) (arc t) =
          ENNReal.ofReal |s - t| := by
    let := amp k
    let g := (S.term (G.subsequence k)).flow.flow.metric 0
    by_cases hr : 0 < radius k
    · have hdiam : (2 * Real.pi) * (b9 k).scale ≤ (2 * Real.pi) * B :=
        mul_le_mul_of_nonneg_left (jg k) (by positivity)
      have acH : radius k + (2 * Real.pi) * (b9 k).scale <
          (g.edist (aWA k).center (b9 k).center).toReal := by
        have adp := g.toReal_edist_triangle (aWA k).center (b9 k).center
          (S.term (G.subsequence k)).base
        have hn := iJ k
        change d k ≤ _ at adp
        dsimp [radius, C] at hr ⊢
        linarith
      obtain ⟨arc, _, hbase, hdist⟩ := (aWA k).v9G
        ((S.term (G.subsequence k)).flow.complete 0 le_rfl) (b9 k) (cQ k) hr.le acH
      refine ⟨arc, ?_, hdist⟩
      exact (g.toReal_edist_triangle (arc 0) (b9 k).center
        (S.term (G.subsequence k)).base).trans (add_le_add (hbase.trans hdiam) (iJ k))
    · refine ⟨fun _ => (S.term (G.subsequence k)).base, ?_, ?_⟩
      · simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self,
          ENNReal.toReal_zero] using hC
      · intro s t hs ht
        have hs0 : s = 0 := abs_eq_zero.mp
          (le_antisymm (hs.trans (le_of_not_gt hr)) (abs_nonneg s))
        have ht0 : t = 0 := abs_eq_zero.mp
          (le_antisymm (ht.trans (le_of_not_gt hr)) (abs_nonneg t))
        simp only [hs0, ht0, sub_self, abs_zero, ENNReal.ofReal_zero,
          RiemannianMetric.edist, Manifold.riemannianEDist_self]
  choose arc hbase hdist using ko
  apply yP.pbY arc
  · intro t
    refine ⟨C + |t| + 1, by positivity, ?_⟩
    filter_upwards [aao.eventually_ge_atTop |t|,
      aao.eventually_ge_atTop 0] with k ht h0
    let g := (S.term (G.subsequence k)).flow.flow.metric 0
    let : Qy (S.term (G.subsequence k)).carrier.carrier :=
      (S.term (G.subsequence k)).carrier.aTE g
    have ahG : dist (arc k 0) (arc k t) = |t| := by
      change (g.edist (arc k 0) (arc k t)).toReal = |t|
      rw [hdist k 0 t (by simpa only [abs_zero] using h0) ht]
      simp only [zero_sub, abs_neg, ENNReal.toReal_ofReal (abs_nonneg t)]
    have adp := dist_triangle (S.term (G.subsequence k)).base (arc k 0) (arc k t)
    rw [dist_comm (S.term (G.subsequence k)).base (arc k 0), ahG] at adp
    apply (ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top _ _)).mpr
    change dist (S.term (G.subsequence k)).base (arc k t) < C + |t| + 1
    have hb : dist (arc k 0) (S.term (G.subsequence k)).base ≤ C := hbase k
    linarith
  · intro s t
    apply tendsto_const_nhds.congr'
    filter_upwards [aao.eventually_ge_atTop |s|,
      aao.eventually_ge_atTop |t|] with k hs ht
    rw [hdist k s t hs ht, ENNReal.toReal_ofReal (abs_nonneg _)]
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFB.Positive
theorem v8n
    (P : a6Q.{u}) {a : ℝ} (ha : 0 ≤ a) :
    ∃ L : ℝ, 0 < L ∧
      ∀ {M : Type u} [Qb M]
        [Qe (Qa ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qp M] [Qv M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qr M]
        (K : oz 3 M) (p q : M),
        ¬ Ql (univ : Set M) →
        L * (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ) <
          ((K.flow.metric 0).edist p q).toReal →
        a < Real.sqrt ((K.flow.connection 0).aF q) *
          ((K.flow.metric 0).edist p q).toReal := by
  obtain ⟨C, hC, hbound⟩ := im4 P
    (show 0 < a + 1 by linarith)
  have hCpos : 0 < C := zero_lt_one.trans hC
  refine ⟨(a + 1) * Real.sqrt C, mul_pos (by linarith) (Real.sqrt_pos.mpr hCpos), ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p q amp hd
  have hpos (x : M) : 0 < (K.flow.connection 0).aF x := by
    obtain ⟨N⟩ := P.normalization M K x 0 le_rfl
    exact N.baS ▸ N.iO
  have hp := hpos p
  have hq := hpos q
  have v8o := Real.sqrt_pos.mpr hp
  have v8p := Real.sqrt_pos.mpr hq
  have aoK (x : M) : (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ) =
      (Real.sqrt ((K.flow.connection 0).aF x))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (hpos x).le, ← Real.sqrt_eq_rpow]
  rw [aoK, ← div_eq_mul_inv] at hd
  have hd' := (div_lt_iff₀ v8o).mp hd
  by_contra hn
  have hn := le_of_not_gt hn
  have hmem : p ∈ (K.flow.metric 0).ball q
      ((a + 1) * (K.flow.connection 0).aF q ^ (-1 / 2 : ℝ)) := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt
      ((K.flow.metric 0).edist_ne_top q p)).mpr
    rw [aoK, ← div_eq_mul_inv]
    apply (lt_div_iff₀ v8p).mpr
    let := RiemannianMetric.toMetricSpace (K.flow.metric 0)
    have hcomm : (K.flow.metric 0).edist q p = (K.flow.metric 0).edist p q := edist_comm q p
    rw [hcomm]
    nlinarith
  have hscalar := hbound K q (K.dDh amp) p hmem
  have hroot := Real.sqrt_lt_sqrt hp.le hscalar
  rw [Real.sqrt_mul hCpos.le] at hroot
  have hdist : 0 ≤ ((K.flow.metric 0).edist p q).toReal := ENNReal.toReal_nonneg
  have hmul := mul_le_mul_of_nonneg_right hroot.le hdist
  have j4 := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg C)
  nlinarith [Real.sqrt_pos.mpr hCpos]
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qp M] [Qv M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qr M]
  [Qz M]
omit [Qz M] in
theorem v8q
    {K : oz 3 M} {S : RiemannianMetric.aHG (K.flow.metric 0)}
    {epsilon D D₁ : ℝ} (H : jKp K S epsilon D D₁)
    {r : ℝ} (hr : 0 < r)
    (abY : D * a5L K S.center ^ (-1 / 2 : ℝ) ≤ r) :
    ∃ N : amh K 0 epsilon,
      ((K.flow.metric 0).edist S.center N.center).toReal = r := by
  classical
  let q : RiemannianMetric.aZ := Classical.choice inferInstance
  let x : M := S.radial.toHomeomorph (q, ⟨r, hr⟩)
  have hx : ((K.flow.metric 0).edist S.center x).toReal = r :=
    S.radial.djX (q, ⟨r, hr⟩)
  obtain ⟨N, hN⟩ := H.lC8 x (by
    intro hmem
    have hlt := (ENNReal.lt_ofReal_iff_toReal_lt
      ((K.flow.metric 0).edist_ne_top S.center x)).mp hmem
    rw [hx] at hlt
    exact (not_lt_of_ge abY) hlt)
  exact ⟨N, hN ▸ hx⟩
theorem v8r
    (P : a6Q.{u}) {D a : ℝ} (hD : 1 < D)
    (ha : 0 ≤ a) :
    ∃ R : ℝ, 4 * D ≤ R ∧
      ∀ {M : Type u} [Qb M]
        [Qe (Qa ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qp M] [Qv M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qr M]
        [Qz M]
        (K : oz 3 M) (S : RiemannianMetric.aHG (K.flow.metric 0))
        {epsilon D₁ : ℝ}, jKp K S epsilon D D₁ →
        ∃ N : amh K 0 epsilon,
          ((K.flow.metric 0).edist S.center N.center).toReal =
            R * a5L K S.center ^ (-1 / 2 : ℝ) ∧
          a * N.adU.scale <
            R * a5L K S.center ^ (-1 / 2 : ℝ) := by
  obtain ⟨L, hL, bCO⟩ := v8n P ha
  let R := max (4 * D) (L + 1)
  have hDR : 4 * D ≤ R := le_max_left _ _
  have hLR : L < R := (by linarith : L < L + 1).trans_le (le_max_right _ _)
  refine ⟨R, hDR, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ _ K S epsilon D₁ H
  have aNG : 0 < D := zero_lt_one.trans hD
  have hR : 0 < R := (mul_pos (by norm_num) aNG).trans_le hDR
  have jg : 0 < a5L K S.center ^ (-1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos H.jJ9 _
  obtain ⟨N, hcenter⟩ := v8q H (mul_pos hR jg)
    (mul_le_mul_of_nonneg_right (by linarith : D ≤ R) jg.le)
  refine ⟨N, hcenter, ?_⟩
  have amp : ¬ Ql (univ : Set M) := noncompact_univ M
  have hsep := bCO K S.center N.center amp (by
    change L * a5L K S.center ^ (-1 / 2 : ℝ) < _
    rw [hcenter]
    exact mul_lt_mul_of_pos_right hLR jg)
  have hqpos : 0 < (K.flow.connection 0).aF N.center := by
    simpa only [N.bPO, N.bhz] using
      N.adU.aiy
  have gCS : N.adU.scale =
      (Real.sqrt ((K.flow.connection 0).aF N.center))⁻¹ := by
    rw [N.adU.aye, N.bPO, N.bhz,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hqpos.le, ← Real.sqrt_eq_rpow]
  have hcancel : Real.sqrt ((K.flow.connection 0).aF N.center) *
      N.adU.scale = 1 := by
    rw [gCS, mul_inv_cancel₀ (Real.sqrt_pos.mpr hqpos).ne']
  have h := mul_lt_mul_of_pos_right hsep N.adU.iO
  rw [mul_right_comm (Real.sqrt ((K.flow.connection 0).aF N.center))
    ((K.flow.metric 0).edist S.center N.center).toReal N.adU.scale,
    hcancel, one_mul, hcenter] at h
  exact h
end PoincareMT.aFB.Positive
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
open PoincareMT Poincare.Riemannian.ayY
universe u
theorem PoincareMT.RiemannianMetric.lFL :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 / 2 ∧
      ∀ (M : Type u) [Qb M] [T3Space M]
        [Qr M] [Nonempty M]
        [Qe (Qa ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qp M] [Qv M],
      ∀ (g : PoincareMT.RiemannianMetric 3 M) (D : PoincareMT.aO g),
        PoincareMT.mC g → D.bR0 →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ ρ : ℝ, 0 < ρ ∧
        ∀ N : PoincareMT.d9 g, N.epsilon = ε → ρ ≤ N.scale := by
  classical
  obtain ⟨εg, hεg, oR⟩ := d9.whP.{u}
  refine ⟨min εg buV, lt_min hεg jJ8,
    (min_le_right _ _).trans_lt whQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ g D hc hpos ε hε hεbound
  by_cases hcompact : CompactSpace M
  · let : CompactSpace M := hcompact
    obtain ⟨ρ, hρ, jg⟩ := d9.whL D
    exact ⟨ρ, hρ, fun N _ => jg N⟩
  · let : Qz M := not_compactSpace_iff.mp hcompact
    obtain ⟨P⟩ := g.jf9 D hc hpos
    let : Qy M := g.toMetricSpace
    have hdist (x y : M) : dist x y = (g.edist x y).toReal := rfl
    let : ProperSpace M := g.e9s hc hdist
    obtain ⟨ray, acX, _, _⟩ := jf8 (K := (univ : Set M))
      isClosed_univ (noncompact_univ M) (p := P.center) (by
        intro q _
        obtain ⟨curve, h0, h1, hmin, _⟩ :=
          g.glN hc hdist P.center q
        exact ⟨curve, h0, h1, hmin, fun _ _ => mem_univ _⟩)
    have m5 : D.bKS := by
      intro x v
      exact Finset.sum_nonneg fun i _ => (hpos.nonnegative D) x v (g.orthonormalBasis x i)
    by_contra cQ
    obtain ⟨N₁, hε₁, _⟩ : ∃ N : d9 g, N.epsilon = ε ∧ N.scale < 1 := by
      by_contra! hnone
      exact cQ ⟨1, zero_lt_one, hnone⟩
    have bXb : ¬ ∃ ρ : ℝ, 0 < ρ ∧
        ∀ N : d9 g, N.epsilon = N₁.epsilon → ρ ≤ N.scale := by
      simpa only [hε₁] using cQ
    have whR : N₁.epsilon ≤ buV := by
      rw [hε₁]
      exact hεbound.trans (min_le_right _ _)
    have whS : N₁.epsilon ≤ εg := by
      rw [hε₁]
      exact hεbound.trans (min_le_left _ _)
    obtain ⟨A₁, B₁, hA₁, hB₁, _, _, cq4, a8F, eHP, _,
        c7t, _, _, bHG, o9⟩ :=
      P.sDu D hc N₁ whR bXb
    obtain ⟨N₂, A₂, B₂, _, kJb, _, hA₂, hB₂, _, _, cyp, cOr,
        _, _, d3e, _, _, fDq, aHH, _, hinner, whT, ake⟩ :=
      o9 (N₁.scale / 8) (div_pos N₁.iO (by norm_num))
    have hL₁ : (1 : ℝ) < N₁.epsilon⁻¹ :=
      (one_lt_inv₀ N₁.epsilon_pos).mpr (by linarith [N₁.aiJ])
    have hL₂ : (1 : ℝ) < N₂.epsilon⁻¹ :=
      (one_lt_inv₀ N₂.epsilon_pos).mpr (by linarith [N₂.aiJ])
    obtain ⟨ψ₁, ψ₂, lFM, lFN, _, _, _, _, _, _, _, _, hI₁, hI₂, acM⟩ :=
      d9.whU D hc hdist m5 acX
        N₁ N₂ hA₁ hB₁ cq4 a8F bHG c7t (by norm_num) hL₁
        (c19 1) (jLr 1)
        (fun _ hs => jLs (by norm_num) hs)
        (fun _ hs => jLt (by norm_num) hs)
        hA₂ hB₂ cyp cOr fDq d3e (by norm_num) hL₂
        (c19 1) (jLr 1)
        (fun _ hs => jLs (by norm_num) hs)
        (fun _ hs => jLt (by norm_num) hs)
        aHH hinner whT ake
    obtain ⟨σ, aDT, hsign⟩ : ∃ σ : ℝ,
        ((σ = -1 ∧ ψ₁ = bd1 1) ∨
          (σ = 1 ∧ ψ₁ = fun s => 1 - bd1 1 s)) ∧
        ((σ = -1 ∧ N₁.region (-N₁.epsilon⁻¹) 0 ⊆ A₁) ∨
          (σ = 1 ∧ N₁.region 0 N₁.epsilon⁻¹ ⊆ A₁)) := by
      rcases lFM with ⟨hneg, _, hψ⟩ | ⟨_, hpos, hψ⟩
      · exact ⟨-1, Or.inl ⟨rfl, hψ⟩, Or.inl ⟨rfl, hneg⟩⟩
      · exact ⟨1, Or.inr ⟨rfl, hψ⟩, Or.inr ⟨rfl, hpos⟩⟩
    have lZ := oR N₁ D hc hdist acX whS hA₁ eHP c7t bHG hsign
    have jG := N₁.whV
      D A₁ (by norm_num) hL₁.le aDT lZ hI₁.integrableOn
    have hψ₂ : ψ₂ = bd1 1 ∨
        ψ₂ = fun s => 1 - bd1 1 s :=
      lFN.elim (fun h => Or.inl h.2.2) (fun h => Or.inr h.2.2)
    have hratio := N₁.whW N₂ D hc hdist acX
      A₁ A₂ ψ₁ (by norm_num) hL₂.le hψ₂ hI₂.integrableOn jG acM
    exact (not_lt_of_ge hratio) kJb
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem epZ [T2Space M]
    (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {t : ℝ} (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    Qt (fun s => abB F c s x)
      (d5M F c t x) t := by
  have hmem : (x, t) ∈ (Set.univ ×ˢ Set.Ioo a b : Set (ℝ × ℝ)) :=
    ⟨mem_univ _, ht⟩
  have hopen : IsOpen (Set.univ ×ˢ Set.Ioo a b : Set (ℝ × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have htime : Qs 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun s : ℝ => (x, s)) t :=
    ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
  have hγ : Qs 𝓘(ℝ, ℝ) (𝓡 n) (fun s => c x s) t :=
    ((hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp t htime
  have hH : Qs 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n))
      (fun s => (⟨c x s, adK F c s x⟩ : Qk (𝓡 n) M)) t :=
    (((dlO F c hc).contMDiffAt
      (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)).comp t htime
  have h := fcP F ht hγ hH hH
  apply h.congr_deriv
  rw [(F.metric t).symm (c x t) (adK F c t x)
    (adf (F.connection t) (fun s => c x s)
      (fun s => adK F c s x) t)]
  rw [yTK F c hc ht x]
  dsimp only [d5M]
  rw [yTI F c hc ht x,
    gsi F c hc ht x]
  dsimp only [ajm]
  ring
theorem yTW [T2Space M]
    (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) : okX F c where
  tPY := fun _ ht x => aDl F c hc ht x
  tPZ := fun _ ht x => qaz F c hc ht x
  tP0 := fun _ ht x => czh F c hc ht x
  commutator := fun f hf _ ht x => yTR F c hc f hf ht x
  tP1 := cG9 F c hc
  k1W := fun _ ht x => epZ F c hc ht x
theorem aRX.yTP [T2Space M]
    {F : bY n M (Set.Icc a b)} (G : aRX F)
    (c : ℝ → ℝ → M) (hc : aeE F c) : okY G c where
  wA := yTW F c hc
  jrH := G.jrH c hc
  gsE := G.gsE c hc
  k1W := fun t x => by
    rw [G.yTV c hc t x]
    exact epZ F c hc t.property x
  k1X := fun _ hε t x => G.iDN c hc hε t x
end PoincareMT.oY
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem yTl {F : bY n M (Set.Icc a b)} {circumference : ℝ}
    (P : ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) {K0 K1 K2 : ℝ}
    (af6 : awg P.flow K0 K1 K2) : ok0 P c K2 := by
  let := P.charts.chartedSpace
  refine ⟨?_, fun _ ht x => jq7 P c hc ht x, ?_⟩
  · intro t ht x
    let g := P.flow.metric t
    let p := c x t
    let S := afv P.flow c t x
    let B := P.charts.aWi p
    let : RiemannianBundle (Qd (𝓡 (n + 1)) : P.charts.Point → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hS : ‖S‖ = 1 := by
      rw [norm_eq_sqrt_real_inner]
      exact bxQ P.flow c hc ht x
    have hB : ‖B‖ = 1 := by
      rw [norm_eq_sqrt_real_inner]
      change Real.sqrt (g.inner p B B) = 1
      rw [(ck1 P).hP8]
      norm_num
    change |inner ℝ S B| ≤ 1
    calc
      _ ≤ ‖S‖ * ‖B‖ := abs_real_inner_le_norm S B
      _ = 1 := by rw [hS, hB, mul_one]
  · intro t ht x hu
    have hS : (P.flow.metric t).cV (c x t) (afv P.flow c t x) ≤ 1 :=
      (bxQ P.flow c hc (Ioo_subset_Icc_self ht) x).le
    have m5 : -K2 ≤ ajm P.flow c t x :=
      (abs_le.mp (af6.e4 t (Ioo_subset_Icc_self ht) (c x t) _ _ hS hS)).1
    have hq := bOJ P.flow c t x
    have hcoef : 0 ≤ abB P.flow c t x + ajm P.flow c t x + K2 :=
      by linarith
    rw [(jq7 P c hc ht x).deriv]
    nlinarith only [mul_nonneg hcoef hu]
end PoincareMT.oY
end
section
open Set Filter Metric
open scoped Manifold Topology
variable {𝕜 E H M : Type*} [Qx 𝕜]
  [Qf E] [Qh 𝕜 E]
  [Qb H] [Qb M] [Qe H M]
theorem IsCompact.jCp
    {K W : Set M} (hK : Ql K)
    (I : ModelWithCorners 𝕜 E H) [I.Boundaryless]
    (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ s : Finset M, ∃ r : M → ℝ,
      (∀ q ∈ s, q ∈ K ∧ 0 < r q ∧
        closedBall (extChartAt I q q) (2 * r q) ⊆
          (extChartAt I q).target ∩ (extChartAt I q).symm ⁻¹' W) ∧
      K ⊆ ⋃ q ∈ s, (extChartAt I q).source ∩
        (extChartAt I q) ⁻¹' ball (extChartAt I q q) (r q) := by
  classical
  have hchoose : ∀ q : M, ∃ r : ℝ, 0 < r ∧
      (q ∈ K → closedBall (extChartAt I q q) (2 * r) ⊆
        (extChartAt I q).target ∩ (extChartAt I q).symm ⁻¹' W) := by
    intro q
    by_cases hq : q ∈ K
    · have hopen : IsOpen ((extChartAt I q).target ∩
          (extChartAt I q).symm ⁻¹' W) :=
        (continuousOn_extChartAt_symm (I := I) q).isOpen_inter_preimage
          (isOpen_extChartAt_target q) hW
      have hmem : extChartAt I q q ∈ (extChartAt I q).target ∩
          (extChartAt I q).symm ⁻¹' W := by
        refine ⟨mem_extChartAt_target q, ?_⟩
        simpa only [mem_preimage, extChartAt_to_inv] using hKW hq
      obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hmem)
      refine ⟨R / 2, half_pos hR, fun _ => ?_⟩
      simpa only [show 2 * (R / 2) = R by ring] using hsub
    · exact ⟨1, zero_lt_one, fun h => (hq h).elim⟩
  choose r hr lU using hchoose
  let U := fun q : M => (extChartAt I q).source ∩
    (extChartAt I q) ⁻¹' ball (extChartAt I q q) (r q)
  have hopen (q : M) : IsOpen (U q) :=
    (continuousOn_extChartAt (I := I) q).isOpen_inter_preimage
      (isOpen_extChartAt_source q) isOpen_ball
  have hmem (q : M) : q ∈ U q :=
    ⟨mem_extChartAt_source q, mem_ball_self (hr q)⟩
  obtain ⟨s, hsK, hcover⟩ := hK.elim_nhds_subcover U
    (fun q _ => (hopen q).mem_nhds (hmem q))
  exact ⟨s, r, fun q hq => ⟨hsK q hq, hr q, lU q (hsK q hq)⟩, hcover⟩
theorem IsCompact.oRM
    {K W : Set M} (hK : Ql K) (hne : K.Nonempty)
    (I : ModelWithCorners 𝕜 E H) [I.Boundaryless]
    (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ q : ℕ → M, ∃ r : ℕ → ℝ, (range q).Finite ∧
      (∀ i, q i ∈ K ∧ 0 < r i ∧
        closedBall (extChartAt I (q i) (q i)) (2 * r i) ⊆
          (extChartAt I (q i)).target ∩ (extChartAt I (q i)).symm ⁻¹' W) ∧
      K ⊆ ⋃ i, (extChartAt I (q i)).source ∩
        (extChartAt I (q i)) ⁻¹' ball (extChartAt I (q i) (q i)) (r i) := by
  classical
  obtain ⟨s, r, hs, hcover⟩ := hK.jCp I hW hKW
  obtain ⟨p, hp⟩ := hne
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hcover hp)
  obtain ⟨hqs, _⟩ := mem_iUnion.mp hq
  let : Nonempty s := ⟨⟨q, hqs⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat s
  refine ⟨fun i => (e i).val, fun i => r (e i).val, ?_,
    fun i => hs (e i).val (e i).property, ?_⟩
  · exact s.finite_toSet.subset (range_subset_iff.mpr fun i => (e i).property)
  · intro p hp
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hcover hp)
    obtain ⟨hqs, hpq⟩ := mem_iUnion.mp hq
    obtain ⟨i, hi⟩ := he ⟨q, hqs⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    simpa only [hi] using hpq
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.nF
variable {X : Type u} [Qy X]
  (E : UniformSpace.Completion X) (alpha : ℝ)
theorem oP0
    (K : au1 E alpha → au1 E alpha → ℝ)
    (hK : ∀ P Q : au1 E alpha, K P Q ∈ Icc (0 : ℝ) 4)
    (j4 : ∀ P Q : au1 E alpha, ∀ s ∈ Ioo (0 : ℝ) P.length,
      ∀ t ∈ Ioo (0 : ℝ) Q.length,
        bhn (fun u v => dist (P.point u) (Q.point v)) s t ≤ K P Q)
    (abE : ∀ P Q : au1 E alpha, Tendsto
      (fun p : ℝ × ℝ => bhn (fun s t => dist (P.point s) (Q.point t)) p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (K P Q))) :
    ∃ m : PseudoMetricSpace (au1 E alpha),
      letI := m
      (∀ P Q : au1 E alpha, dist P Q ≤ 2) ∧
      (∀ P Q : au1 E alpha, Tendsto
        (fun p : ℝ × ℝ => bhn (fun s t => dist (P.point s) (Q.point t)) p.1 p.2)
        ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (dist P Q ^ 2))) ∧
      (∀ P Q : au1 E alpha, Tendsto
        (fun h : ℝ => dist (P.point h) (Q.point h) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 (dist P Q))) ∧
      (∀ P Q : au1 E alpha, ∀ r s : ℝ, 0 < r → 0 < s → Tendsto
        (fun h : ℝ => dist (P.point (h * r)) (Q.point (h * s)) / h)
        (𝓝[>] (0 : ℝ))
        (𝓝 (Real.sqrt ((r - s) ^ 2 + r * s * dist P Q ^ 2)))) ∧
      (∀ P Q : au1 E alpha, ∀ s ∈ Ioo (0 : ℝ) P.length,
        ∀ t ∈ Ioo (0 : ℝ) Q.length,
          bhn (fun u v => dist (P.point u) (Q.point v)) s t ≤ dist P Q ^ 2) ∧
      ∀ P Q : au1 E alpha,
        dist P Q = 0 ↔ au1.idY P Q := by
  let delta : au1 E alpha → au1 E alpha → ℝ :=
    fun P Q => Real.sqrt (K P Q)
  have aek (P Q : au1 E alpha) : delta P Q ^ 2 = K P Q :=
    (oRJ (hK P Q)).2
  have ayt (P Q : au1 E alpha) :
      Tendsto (fun h : ℝ => dist (P.point h) (Q.point h) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 (delta P Q)) :=
    vdB
      (d := fun s t => dist (P.point s) (Q.point t)) P.length_pos Q.length_pos
      (fun _ _ _ _ => dist_nonneg) (abE P Q)
  have hself (P : au1 E alpha) : delta P P = 0 := by
    have hz : Tendsto (fun h : ℝ => dist (P.point h) (P.point h) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [dist_self, zero_div] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ)))
    exact tendsto_nhds_unique (ayt P P) hz
  have hcomm (P Q : au1 E alpha) : delta P Q = delta Q P := by
    have h : Tendsto (fun h : ℝ => dist (P.point h) (Q.point h) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 (delta Q P)) := by
      simpa only [dist_comm] using ayt Q P
    exact tendsto_nhds_unique (ayt P Q) h
  have adp (P Q R : au1 E alpha) :
      delta P R ≤ delta P Q + delta Q R := by
    apply le_of_tendsto_of_tendsto (ayt P R) ((ayt P Q).add (ayt Q R))
    filter_upwards [self_mem_nhdsWithin] with h hh
    simpa only [add_div] using
      div_le_div_of_nonneg_right (dist_triangle (P.point h) (Q.point h) (R.point h)) hh.le
  let m : PseudoMetricSpace (au1 E alpha) :=
    { dist := delta
      dist_self := hself
      dist_comm := hcomm
      dist_triangle := adp }
  refine ⟨m, ?_⟩
  let := m
  have hdist (P Q : au1 E alpha) : dist P Q = delta P Q := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q
    exact (oRJ (hK P Q)).1.2
  · intro P Q
    simpa only [hdist, aek] using abE P Q
  · intro P Q
    exact ayt P Q
  · intro P Q r s hr hs
    simpa only [hdist, aek] using
      oRK
        (d := fun u v => dist (P.point u) (Q.point v)) P.length_pos Q.length_pos hr hs
        (fun _ _ _ _ => dist_nonneg) (abE P Q)
  · intro P Q s hs t ht
    simpa only [hdist, aek] using j4 P Q s hs t ht
  · intro P Q
    constructor
    · intro hzero
      have a0F : K P Q = 0 := by
        rw [← aek P Q, ← hdist P Q, hzero]
        norm_num
      let c : ℝ := min (P.length / 2) (Q.length / 2)
      have hc : 0 < c := lt_min (half_pos P.length_pos) (half_pos Q.length_pos)
      have hcP : c < P.length :=
        (min_le_left _ _).trans_lt (half_lt_self P.length_pos)
      have hcQ : c < Q.length :=
        (min_le_right _ _).trans_lt (half_lt_self Q.length_pos)
      refine ⟨c, hc, hcP.le, hcQ.le, ?_⟩
      intro s hs
      have hu := j4 P Q s ⟨hs.1, hs.2.trans_lt hcP⟩
        s ⟨hs.1, hs.2.trans_lt hcQ⟩
      rw [a0F] at hu
      change (dist (P.point s) (Q.point s) ^ 2 - (s - s) ^ 2) / (s * s) ≤ 0 at hu
      simp only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] at hu
      have hsq : dist (P.point s) (Q.point s) ^ 2 ≤ 0 := by
        simpa only [zero_mul] using (div_le_iff₀ (mul_pos hs.1 hs.1)).mp hu
      apply dist_eq_zero.mp
      nlinarith only [hsq, dist_nonneg (x := P.point s) (y := Q.point s)]
    · rintro ⟨c, hc, _hcP, _hcQ, hagree⟩
      have vdC :
          (fun h : ℝ => dist (P.point h) (Q.point h) / h) =ᶠ[𝓝[>] (0 : ℝ)]
            (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hc)] with h hh hhc
        rw [hagree ⟨hh, hhc⟩, dist_self, zero_div]
      have hz : Tendsto (fun h : ℝ => dist (P.point h) (Q.point h) / h)
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        Filter.Tendsto.congr' vdC.symm tendsto_const_nhds
      exact tendsto_nhds_unique (ayt P Q) hz
end PoincareMT.nF
end
end
section
open Set Filter
open scoped ContDiff Topology
theorem TendstoUniformlyOn.fNW
    {E F α : Type*} [Qb E] [Qf F]
    {l : Filter α} {f : α → E → F} {g : E → F} {K : Set E}
    (h : Qw f g l K) (hK : Ql K) (hg : Qm g K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ k in l, ∀ x ∈ K, ‖f k x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg
  refine ⟨max (B + 1) 1, le_max_right _ _, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one] with k hk x hx
  apply le_trans ?_ (le_max_left _ _)
  calc
    ‖f k x‖ = ‖g x + (f k x - g x)‖ := by rw [add_sub_cancel]
    _ ≤ ‖g x‖ + ‖f k x - g x‖ := norm_add_le _ _
    _ ≤ B + 1 := add_le_add (hB x hx) (by
      simpa only [dist_eq_norm, norm_sub_rev] using (hk x hx).le)
end
section
open Set Filter Metric
open scoped ContDiff Topology
theorem vdA
    {E F : ℕ → Type*}
    [∀ i, Qf (E i)] [∀ i, Qh ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, Qf (F i)] [∀ i, Qh ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    (S : ∀ i, Set (E i)) [∀ i, LocallyCompactSpace (S i)]
    (hconv : ∀ i, Convex ℝ (S i)) (hS : ∀ i, Qq ℝ (S i))
    (f : ∀ i, ℕ → E i → F i) (hf : ∀ i j, Qj ℝ ∞ (f i j) (S i))
    (hbound : ∀ i K, Ql K → K ⊆ S i → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ j in atTop, ∀ x ∈ K,
        ‖iteratedFDerivWithin ℝ m (f i j) (S i) x‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ g : ∀ i m, E i → E i [×m]→L[ℝ] F i,
        ∀ i m, TendstoLocallyUniformlyOn
          (fun j => iteratedFDerivWithin ℝ m (f i (σ j)) (S i)) (g i m) atTop (S i) := by
  classical
  let Jet := fun p : ℕ × ℕ => E p.1 [×p.2]→L[ℝ] F p.1
  have hfinite : ∀ p, FiniteDimensional ℝ (Jet p) := by
    rintro ⟨i, m⟩
    dsimp only [Jet]
    induction m with
    | zero =>
      exact (continuousMultilinearCurryFin0 ℝ (E i) (F i)).symm.toLinearEquiv.finiteDimensional
    | succ m ih => exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => E i) (F i)).symm.toLinearEquiv.finiteDimensional
  let := hfinite
  have bVS (i m : ℕ) := vdz
    (hconv i) (hS i) (f i) (hf i) (hbound i) m
  let u : ∀ p : ℕ × ℕ, ℕ → C(S p.1, Jet p) := fun p j =>
    ⟨fun x => iteratedFDerivWithin ℝ p.2 (f p.1 j) (S p.1) x,
      (bVS p.1 p.2).continuous j⟩
  have hc (p : ℕ × ℕ) : Ql (closure (range (u p))) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun v : C(S p.1, Jet p) => (v : S p.1 → Jet p))
      (𝔖 := {K | Ql K}) (fun _ h => h)
      (show Topology.IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
        C(S p.1, Jet p) → UniformOnFun (S p.1) (Jet p) {K | Ql K}) from
        ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, by
          rw [ContinuousMap.range_toUniformOnFunIsCompact]
          exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith⟩)
    · intro K _
      have heq : Equicontinuous (fun v : range (u p) => (v.val : S p.1 → Jet p)) := by
        intro x V hV
        filter_upwards [bVS p.1 p.2 x V hV] with y hy v
        obtain ⟨j, hj⟩ := v.property
        simpa only [← hj, u, ContinuousMap.coe_mk] using hy j
      exact heq.equicontinuousOn K
    · intro K _ x _
      obtain ⟨B, _, hB⟩ := oRI
        (hS p.1) (f p.1) (hf p.1) (isCompact_singleton (x := (x : E p.1)))
        (singleton_subset_iff.mpr x.property) p.2
        (hbound p.1 _ isCompact_singleton (singleton_subset_iff.mpr x.property) p.2)
      refine ⟨closedBall (0 : Jet p) B, isCompact_closedBall _ _, ?_⟩
      rintro v ⟨j, rfl⟩
      simpa only [mem_closedBall, dist_zero_right, u, ContinuousMap.coe_mk] using
        hB j x (mem_singleton _)
  have : ∀ p : ℕ × ℕ, FirstCountableTopology C(S p.1, Jet p) := fun p => by
    have : SigmaCompactSpace (S p.1) := inferInstance
    have : Filter.IsCountablyGenerated (uniformity C(S p.1, Jet p)) := inferInstance
    exact UniformSpace.firstCountableTopology C(S p.1, Jet p)
  obtain ⟨a, _, σ, hσ, hlim⟩ := (isCompact_pi_infinite hc).tendsto_subseq
    (fun j p => subset_closure (mem_range_self (f := u p) j))
  let g : ∀ i m, E i → E i [×m]→L[ℝ] F i :=
    fun i m x => if hx : x ∈ S i then a (i, m) ⟨x, hx⟩ else 0
  refine ⟨σ, hσ, g, fun i m => ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  have hg : g i m ∘ Subtype.val = (a (i, m) : S i → Jet (i, m)) := by
    funext x
    simp only [g, Function.comp_apply, dif_pos x.property]
  rw [hg]
  simpa only [u, Function.comp_apply, ContinuousMap.coe_mk] using
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ((tendsto_pi_nhds.mp hlim) (i, m)))
end
section
open Set Filter
open scoped ContDiff Topology
theorem vdy
    {E F : Type*} [Qf E] [Qh ℝ E]
    [Qf F] [Qh ℝ F]
    {S : Set E} (hconv : Convex ℝ S) (hS : Qq ℝ S)
    (f : ℕ → E → F) (hf : ∀ j, Qj ℝ ∞ (f j) S)
    (g : (m : ℕ) → E → E [×m]→L[ℝ] F)
    (hg : ∀ m, TendstoLocallyUniformlyOn
      (fun j => iteratedFDerivWithin ℝ m (f j) S) (g m) atTop S) :
    ∃ G : E → F, Qj ℝ ∞ G S ∧
      ∀ m, EqOn (iteratedFDerivWithin ℝ m G S) (g m) S := by
  have hcont (m : ℕ) : Qm (g m) S :=
    (hg m).continuousOn (Eventually.of_forall (fun j =>
      (hf j).continuousOn_iteratedFDerivWithin
        (by exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top)) hS)).frequently
  have hderiv (m : ℕ) (x : E) (hx : x ∈ S) :
      HasFDerivWithinAt (g m)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
          (g (m + 1) x)) S x := by
    apply vdq hconv
      (l := atTop) (g := g m)
      (g' := fun y => continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => E) F (g (m + 1) y))
      (f := fun j => iteratedFDerivWithin ℝ m (f j) S)
      (f' := fun j x => continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => E) F (iteratedFDerivWithin ℝ (m + 1) (f j) S x))
    · intro j y hy
      exact ((hf j).differentiableOn_iteratedFDerivWithin
        (ENat.natCast_lt_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl m)
        hS y hy).hasFDerivWithinAt
    · exact fun y hy => (hg m).tendsto_at hy
    · exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => E) F).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn
          (hg (m + 1))
    · exact hx
    · exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => E) F).continuous.continuousAt.comp_continuousWithinAt
          (hcont (m + 1) x hx)
  let G : E → F := fun x => continuousMultilinearCurryFin0 ℝ E F (g 0 x)
  have heq (m : ℕ) : EqOn (iteratedFDerivWithin ℝ m G S) (g m) S := by
    induction m with
    | zero =>
      intro x _
      simp [iteratedFDerivWithin_zero_eq_comp, G]
    | succ m ih =>
      intro x hx
      simp only [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply]
      rw [fderivWithin_congr ih (ih hx), (hderiv m x hx).fderivWithin (hS x hx)]
      exact LinearIsometryEquiv.symm_apply_apply _ _
  have hdiff (m : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ m G S) S :=
    (show DifferentiableOn ℝ (g m) S from
      fun x hx => (hderiv m x hx).differentiableWithinAt).congr (heq m)
  exact ⟨G, contDiffOn_of_continuousOn_differentiableOn
    (fun m _ => (hdiff m).continuousOn) (fun m _ => hdiff m), heq⟩
end
section
open Set Filter
open scoped ContDiff Topology
theorem gxH
    {𝕜 T E F : Type*} [Qx 𝕜]
    [Qf T] [Qh 𝕜 T]
    [Qf E] [Qh 𝕜 E]
    [Qf F] [Qh 𝕜 F]
    (f : T × E → F) (m : ℕ) {J : Set T} {U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) {p : T × E}
    (hpU : p.2 ∈ U) (hpV : p.2 ∈ V) :
    iteratedFDerivWithin 𝕜 m f (J ×ˢ U) p =
      iteratedFDerivWithin 𝕜 m f (J ×ˢ V) p := by
  have iJ : J ×ˢ U =ᶠ[𝓝 p] J ×ˢ V := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hU.mem_nhds hpU),
      continuousAt_snd.preimage_mem_nhds (hV.mem_nhds hpV)] with z hzU hzV
    change z.2 ∈ U at hzU
    change z.2 ∈ V at hzV
    apply propext
    change (z ∈ J ×ˢ U) ↔ (z ∈ J ×ˢ V)
    simp only [mem_prod, hzU, hzV]
  exact iteratedFDerivWithin_congr_set iJ m
end
section
open Set Filter
open scoped ContDiff Topology
theorem oRW
    {E F : Type*} [Qf E] [Qh ℝ E]
    [Qf F] [Qh ℝ F]
    {J : Set ℝ} {U : Set E} {f : ℝ × E → F}
    (hJ : Qq ℝ J) (hU : IsOpen U)
    (hf : Qj ℝ ∞ f (J ×ˢ U))
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) :
    derivWithin (fun s => f (s, x)) J t =
      iteratedFDerivWithin ℝ 1 f (J ×ˢ U) (t, x) (fun _ => (1, 0)) := by
  have hd := (hf.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have hmap : HasDerivWithinAt (fun s : ℝ => (s, x)) (1, 0) J t :=
    (hasDerivWithinAt_id t J).prodMk (hasDerivWithinAt_const t J x)
  have h := hd.comp_hasDerivWithinAt t hmap
    (show MapsTo (fun s : ℝ => (s, x)) J (J ×ˢ U) from fun s hs => ⟨hs, hx⟩)
  change derivWithin (f ∘ fun s => (s, x)) J t = _
  rw [h.derivWithin (hJ t ht)]
  rw [iteratedFDerivWithin_one_apply ((hJ.prod hU.uniqueDiffOn) (t, x) ⟨ht, hx⟩)]
theorem TendstoUniformlyOn.u8k
    {E F α : Type*} [Qf E] [Qh ℝ E]
    [Qf F] [Qh ℝ F]
    {l : Filter α} {J : Set ℝ} {U : Set E} {K : Set (ℝ × E)}
    {f : α → ℝ × E → F} {g : ℝ × E → F}
    (nQ : Qw
      (fun k => iteratedFDerivWithin ℝ 1 (f k) (J ×ˢ U))
      (iteratedFDerivWithin ℝ 1 g (J ×ˢ U)) l K)
    (hJ : Qq ℝ J) (hU : IsOpen U) (hK : K ⊆ J ×ˢ U)
    (hf : ∀ᶠ k in l, Qj ℝ ∞ (f k) (J ×ˢ U))
    (hg : Qj ℝ ∞ g (J ×ˢ U)) :
    Qw
      (fun k p => derivWithin (fun s => f k (s, p.2)) J p.1)
      (fun p => derivWithin (fun s => g (s, p.2)) J p.1) l K := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × E) F
    (fun _ => (1, 0))
  have h := L.uniformContinuous.comp_tendstoUniformlyOn nQ
  apply (h.congr ?_).congr_right ?_
  · filter_upwards [hf] with k hk p hp
    exact (oRW hJ hU hk (hK hp).1 (hK hp).2).symm
  · intro p hp
    exact (oRW hJ hU hg (hK hp).1 (hK hp).2).symm
end
section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace PoincareMT.Proofs.nF.bvM
variable {ι β E F G : Type*}
  [Qf E] [Qh ℝ E]
  [Qf F] [Qh ℝ F]
  [Qf G] [Qh ℝ G]
theorem akd.add {n : ℕ} {f g : ι → E → F} {x : ι → E}
    (hf : akd n f x) (hg : akd n g x)
    (hcf : ∀ i, Qi ℝ ∞ (f i) (x i))
    (hcg : ∀ i, Qi ℝ ∞ (g i) (x i)) :
    akd n (fun i y => f i y + g i y) x := by
  intro m hm
  obtain ⟨C, hC⟩ := hf m hm
  obtain ⟨D, hD⟩ := hg m hm
  refine ⟨C + D, fun i => ?_⟩
  change ‖iteratedFDeriv ℝ m (f i + g i) (x i)‖ ≤ C + D
  rw [iteratedFDeriv_add_apply
    ((hcf i).of_le (by exact_mod_cast le_top))
    ((hcg i).of_le (by exact_mod_cast le_top))]
  exact (norm_add_le _ _).trans (add_le_add (hC i) (hD i))
theorem akd.sum [Fintype β]
    {n : ℕ} {f : β → ι → E → F} {x : ι → E}
    (hf : ∀ b, akd n (f b) x)
    (hc : ∀ i b, Qi ℝ ∞ (f b i) (x i)) :
    akd n (fun i p => ∑ b, f b i p) x := by
  classical
  intro j hj
  choose C hC using fun b => hf b j hj
  refine ⟨∑ b, C b, fun i => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply (fun b _ =>
    (hc i b).of_le (by exact_mod_cast le_top))]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b _ => hC b i))
theorem akd.of_basis [Finite β] [FiniteDimensional ℝ F]
    (b : Module.Basis β ℝ F) {n : ℕ} {f : ι → E → F →L[ℝ] G} {x : ι → E}
    (hf : ∀ a, akd n (fun i p => f i p (b a)) x)
    (hc : ∀ i a, Qi ℝ ∞ (fun p => f i p (b a)) (x i)) :
    akd n f x := by
  classical
  let : Fintype β := Fintype.ofFinite β
  let L (a : β) : G →L[ℝ] F →L[ℝ] G :=
    ContinuousLinearMap.smulRightL ℝ F G (b.coord a).toContinuousLinearMap
  have hsum := akd.sum
    (fun a => (hf a).clm (fun i => hc i a) (L a))
    (fun i a => (L a).contDiff.contDiffAt.comp (x i) (hc i a))
  apply hsum.congr_germ
  intro i
  apply Filter.Eventually.of_forall
  intro p
  ext v
  change (ContinuousLinearMap.apply ℝ G v) (∑ a, L a (f i p (b a))) = f i p v
  rw [map_sum]
  change (∑ a, b.repr v a • f i p (b a)) = f i p v
  simpa only [map_sum, map_smul] using congrArg (f i p) (b.sum_repr v)
end PoincareMT.Proofs.nF.bvM
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.Proofs.nF.bvM
variable {ι E F : Type*}
  [Qf E] [Qh ℝ E]
  [Qf F] [Qh ℝ F]
theorem vdJ
    (n : ℕ) {f : ι → E → F} {x : ι → E}
    {A : ι → E → E →L[ℝ] E →L[ℝ] E}
    {B : ι → F → F →L[ℝ] F →L[ℝ] F}
    (hf : ∀ i, Qi ℝ ∞ (f i) (x i))
    (hA : ∀ i, Qi ℝ ∞ (A i) (x i))
    (hB : ∀ i, Qi ℝ ∞ (B i) (f i (x i)))
    (hAj : akd n A x)
    (hBj : akd n B (fun i => f i (x i)))
    (fO : ∃ C : ℝ, ∀ i, ‖fderiv ℝ (f i) (x i)‖ ≤ C)
    (hEq : ∀ i, ∀ᶠ y in 𝓝 (x i), ∀ u v,
      fderiv ℝ (fderiv ℝ (f i)) y u v =
        fderiv ℝ (f i) y (A i y u v) -
          B i (f i y) (fderiv ℝ (f i) y u) (fderiv ℝ (f i) y v)) :
    akd (n + 1) (fun i => fderiv ℝ (f i)) x := by
  let D := fun i => fderiv ℝ (f i)
  have hD : ∀ i, Qi ℝ ∞ (D i) (x i) :=
    fun i => (hf i).fderiv_right (by simp)
  have hBc : ∀ i, Qi ℝ ∞ (fun y => B i (f i y)) (x i) :=
    fun i => (hB i).comp (x i) (hf i)
  let ete : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E) →L[ℝ] E →L[ℝ] F :=
    ContinuousLinearMap.compL ℝ E E F
  let dbi := (ContinuousLinearMap.flipₗᵢ ℝ E F F).toLinearIsometry.toContinuousLinearMap
  let d8h := (ContinuousLinearMap.flipₗᵢ ℝ E E F).toLinearIsometry.toContinuousLinearMap
  have lnQ : Qu ℝ ∞ ete :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] F)
      (F := (E →L[ℝ] E) →L[ℝ] E →L[ℝ] F) ete
  have vdK : Qu ℝ ∞ dbi :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] F →L[ℝ] F)
      (F := F →L[ℝ] E →L[ℝ] F) dbi
  have vdL : Qu ℝ ∞ d8h :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] F)
      (F := E →L[ℝ] E →L[ℝ] F) d8h
  have bPs : ∀ k, k ≤ n + 1 → akd k D x := by
    intro k
    induction k with
    | zero =>
        intro _ m hm
        have hm0 : m = 0 := by omega
        subst m
        simpa only [norm_iteratedFDeriv_zero] using fO
    | succ k ih =>
        intro hk
        have hkn : k ≤ n := by omega
        have ih := ih (by omega)
        have fE1 := ih.jCq (hBj.b4F hkn) hf hB
        have hpost := ih.clm (G := (E →L[ℝ] E) →L[ℝ] E →L[ℝ] F)
          hD ete
        have faT : ∀ i, Qi ℝ ∞
            (fun y => ete (D i y)) (x i) :=
          fun i => lnQ.contDiffAt.comp (x i) (hD i)
        have hleft := hpost.clm_comp (hAj.b4F hkn) faT hA
        have dNg : ∀ i, Qi ℝ ∞
            (fun y => (ete (D i y)).comp (A i y)) (x i) :=
          fun i => (faT i).clm_comp (hA i)
        have hpre := fE1.clm_comp ih hBc hD
        have dxf : ∀ i, Qi ℝ ∞
            (fun y => (B i (f i y)).comp (D i y)) (x i) :=
          fun i => (hBc i).clm_comp (hD i)
        have aCw := hpre.clm (G := F →L[ℝ] E →L[ℝ] F) dxf dbi
        have d38 : ∀ i, Qi ℝ ∞
            (fun y => dbi ((B i (f i y)).comp (D i y))) (x i) :=
          fun i => vdK.contDiffAt.comp (x i) (dxf i)
        have cyK := aCw.clm_comp ih d38 hD
        have eoh : ∀ i, Qi ℝ ∞
            (fun y => (dbi ((B i (f i y)).comp (D i y))).comp (D i y)) (x i) :=
          fun i => (d38 i).clm_comp (hD i)
        have hright := cyK.clm (G := E →L[ℝ] E →L[ℝ] F) eoh d8h
        have d39 : ∀ i, Qi ℝ ∞
            (fun y => d8h ((dbi ((B i (f i y)).comp (D i y))).comp (D i y))) (x i) :=
          fun i => vdL.contDiffAt.comp (x i) (eoh i)
        apply akd.c71 fO
        apply (hleft.sub hright dNg d39).congr_germ
        intro i
        filter_upwards [hEq i] with y hy
        ext u v
        exact (hy u v).symm
  exact bPs (n + 1) le_rfl
end PoincareMT.Proofs.nF.bvM
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.Proofs.nF.bvM
section Derivative
variable {ι E F : Type*}
  [Qf E] [Qh ℝ E]
  [Qf F] [Qh ℝ F]
theorem akd.fderiv {n : ℕ} {f : ι → E → F} {x : ι → E}
    (h : akd (n + 1) f x) :
    akd n (fun i => fderiv ℝ (f i)) x := by
  intro m hm
  obtain ⟨C, hC⟩ := h (m + 1) (by omega)
  exact ⟨C, fun i => by simpa only [norm_iteratedFDeriv_fderiv] using hC i⟩
end Derivative
variable {ι E : Type*} [Qf E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem akd.lnS {n : ℕ}
    {A : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {x : ι → E}
    (qO : akd (n + 1) A x)
    (hA : ∀ i, Qi ℝ ∞ (A i) (x i)) {a : ℝ} (ha : 0 < a)
    (hell : ∀ i v, a * ‖v‖ ^ 2 ≤ A i (x i) v v) :
    akd n (fun i y => (A i y).inverse) x := by
  obtain ⟨C, hC⟩ := qO 0 (Nat.zero_le _)
  have o9 : akd n
      (fun _ : ι => ContinuousLinearMap.inverse :
        ι → (E →L[ℝ] E →L[ℝ] ℝ) → (E →L[ℝ] ℝ) →L[ℝ] E)
      (fun i => A i (x i)) := by
    intro m hm
    obtain ⟨B, hB⟩ :=
      aF4.hhX (E := E) ha C n m hm
    refine ⟨B, fun i => hB () (A i (x i)) ⟨?_, hell i⟩⟩
    simpa only [norm_iteratedFDeriv_zero] using hC i
  exact qO.fderiv.jCq o9 hA (fun i =>
    (aF4.bu6 ha (hell i)).contDiffAt_map_inverse)
theorem oRR {n : ℕ}
    {A : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {x : ι → E}
    (qO : akd (n + 1) A x)
    (hA : ∀ i, Qi ℝ ∞ (A i) (x i)) {a : ℝ} (ha : 0 < a)
    (hell : ∀ i v, a * ‖v‖ ^ 2 ≤ A i (x i) v v) :
    akd n
      (fun i => abq.aaZ (A i)) x := by
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toLinearIsometry.toContinuousLinearMap
  let d4a :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toLinearIsometry.toContinuousLinearMap
  let C := ContinuousLinearMap.compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ)
    (E →L[ℝ] E →L[ℝ] ℝ) flipL
  let K : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ]
      E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ + d4a.comp C - C.comp d4a)
  let contract : ((E →L[ℝ] ℝ) →L[ℝ] E) →L[ℝ]
      (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ) (E →L[ℝ] E)).comp
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E)
  have hD : ∀ i, Qi ℝ ∞ (fderiv ℝ (A i)) (x i) :=
    fun i => (hA i).fderiv_right (by simp)
  have hK : ∀ i, Qi ℝ ∞ (fun y => K (fderiv ℝ (A i) y)) (x i) :=
    fun i => K.contDiff.contDiffAt.comp (x i) (hD i)
  have hI : ∀ i, Qi ℝ ∞ (fun y => (A i y).inverse) (x i) :=
    fun i => (aF4.bu6 ha
      (hell i)).contDiffAt_map_inverse.comp (x i) (hA i)
  have hjK := qO.fderiv.clm hD K
  have hjI := qO.lnS hA ha hell
  apply (hjI.bilinear hjK hI hK contract).congr_germ
  intro i
  exact Filter.Eventually.of_forall (fun _ => rfl)
end PoincareMT.Proofs.nF.bvM
end
end
section
open Filter
open scoped ContDiff Topology
namespace PoincareMT.Proofs.nF.bvM
variable {ι E F : Type*} [Qf E] [Qh ℝ E]
  [Qf F] [Qh ℝ F]
theorem akd.oRO {n : ℕ} {f : ι → E → F} {x : ι → E}
    (h : akd n f x)
    (hf : ∀ i, Qi ℝ ∞ (f i) (x i)) (c : ι → ℝ)
    {B : ℝ} (hc : ∀ i, ‖c i‖ ≤ B) :
    akd n (fun i y => c i • f i y) x := by
  obtain ⟨C, _hC0, hC⟩ := h.bp8
  intro m hm
  refine ⟨max B 0 * C, fun i => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' ((hf i).of_le (by exact_mod_cast le_top)), norm_smul]
  exact mul_le_mul ((hc i).trans (le_max_left _ _)) (hC m hm i)
    (norm_nonneg _) (le_max_right _ _)
theorem akd.oRP
    {n : ℕ} {f : ι → E → F} {x : ι → E} (h : akd n f x)
    (hf : ∀ i, Qi ℝ ∞ (f i) (x i))
    {c : ℕ → ℝ} {a : ℝ} (hc : Tendsto c atTop (𝓝 a)) (index : ι → ℕ) :
    ∀ rho : ℝ, 0 < rho → ∃ K : ℕ, ∀ i, K ≤ index i → ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m (fun y => (c (index i) - a) • f i y) (x i)‖ ≤ rho := by
  obtain ⟨B, _hB0, hB⟩ := h.bp8
  have hmax : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  intro rho jD
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hc (rho / max B 1) (div_pos jD hmax)
  refine ⟨K, ?_⟩
  intro i hi m hm
  have cQ : |c (index i) - a| < rho / max B 1 := by
    simpa only [Real.dist_eq] using hK (index i) hi
  rw [iteratedFDeriv_const_smul_apply' ((hf i).of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ (rho / max B 1) * max B 1 :=
      mul_le_mul cQ.le ((hB m hm i).trans (le_max_left _ _))
        (norm_nonneg _) (div_pos jD hmax).le
    _ = rho := div_mul_cancel₀ rho hmax.ne'
end PoincareMT.Proofs.nF.bvM
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nF
variable {n : ℕ} {J : Set ℝ}
  {U V : Set (Qa ℝ (Fin n))}
  (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
  [Nonempty U] [Nonempty V]
def gyd :
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    bY n V J →
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    bY n U J := by
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro F
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  exact F.cQ6 U hU
    (fun x => ⟨x.val, hUV x.property⟩)
    (Poincare.ifb (𝕜 := ℝ) hU hV hUV)
theorem oRy :
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ F : bY n V J,
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (t : ℝ) (x : U) (v w : EuclideanSpace ℝ (Fin n)),
      ((gyd hU hV hUV F).metric t).inner x v w =
        (F.metric t).inner ⟨x.val, hUV x.property⟩ v w := by
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro F
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro t x v w
  let j : U → V := fun y => ⟨y.val, hUV y.property⟩
  change (F.metric t).inner (j x) (mfderiv (𝓡 n) (𝓡 n) j x v)
    (mfderiv (𝓡 n) (𝓡 n) j x w) = (F.metric t).inner (j x) v w
  rw [Poincare.oRz (𝕜 := ℝ) hU hV hUV x]
  rfl
theorem vc8 :
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ F : bY n V J,
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (t : ℝ) (x : U),
      ((gyd hU hV hUV F).connection t).aF x =
        (F.connection t).aF ⟨x.val, hUV x.property⟩ := by
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro F
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro t x
  let j : U → V := fun y => ⟨y.val, hUV y.property⟩
  have hj := Poincare.ifb (𝕜 := ℝ) hU hV hUV
  let D := (gyd hU hV hUV F).connection t
  exact D.av9 (F.connection t)
    isOpen_univ hj.contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
theorem vc9 :
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ F : bY n V J,
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (t : ℝ) (x : U),
      ((gyd hU hV hUV F).connection t).aaO x ↔
        (F.connection t).aaO ⟨x.val, hUV x.property⟩ := by
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro F
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro t x
  have hj := Poincare.ifb (𝕜 := ℝ) hU hV hUV
  let D := (gyd hU hV hUV F).connection t
  exact D.bOd (F.connection t)
    isOpen_univ hj.contMDiff.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ x)
end PoincareMT.nF
end
end
section
noncomputable section
namespace PoincareMT.nF
theorem u9x (h : ℝ) (hh : 0 ≤ h) (r s d : ℝ) :
    aYZ (h * r) (h * s) d = h * aYZ r s d := by
  unfold aYZ
  have hid : (h * r - h * s) ^ 2 + (h * r) * (h * s) * d ^ 2 =
      h ^ 2 * ((r - s) ^ 2 + r * s * d ^ 2) := by ring
  rw [hid, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh]
end PoincareMT.nF
end
end
section
open Set
theorem ContinuousOn.vdr
    {X : Type*} [Qb X] {V K F L : Set X}
    (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V) (hL : IsClosed L)
    (hcover : V ⊆ K ∪ F ∪ L) {gamma : ℝ → X}
    (kN : Qm gamma (Icc (0 : ℝ) 1)) (h0 : gamma 0 ∈ V)
    (kO : ∀ t ∈ Icc (0 : ℝ) 1, gamma t ∉ L)
    (bqV : ¬ MapsTo gamma (Icc (0 : ℝ) 1) V) :
    ∃ s ∈ Icc (0 : ℝ) 1, gamma s ∈ F ∧ MapsTo gamma (Icc 0 s) V := by
  let A := Icc (0 : ℝ) 1 ∩ gamma ⁻¹' Vᶜ
  have hA : Ql A := isCompact_Icc.of_isClosed_subset
    (kN.preimage_isClosed_of_isClosed isClosed_Icc hV.isClosed_compl) inter_subset_left
  have hne : A.Nonempty := by
    by_contra h
    apply bqV
    intro t ht
    by_contra htV
    exact h ⟨t, ht, htV⟩
  obtain ⟨c, hc, asM⟩ := hA.exists_isLeast hne
  have hcpos : 0 < c := lt_of_le_of_ne hc.1.1 (by
    intro heq
    exact hc.2 (heq ▸ h0))
  have aeP : MapsTo gamma (Ico (0 : ℝ) c) V := by
    intro t ht
    by_contra htV
    exact (not_lt_of_ge (asM ⟨⟨ht.1, ht.2.le.trans hc.1.2⟩, htV⟩)) ht.2
  have hsome : ∃ s ∈ Ico (0 : ℝ) c, gamma s ∉ K ∪ L := by
    by_contra hh
    push Not at hh
    have hmaps : MapsTo gamma (Ico (0 : ℝ) c) (K ∪ L) := hh
    have hcont : Qm gamma (closure (Ico (0 : ℝ) c)) := by
      rw [closure_Ico hcpos.ne]
      exact kN.mono (Icc_subset_Icc le_rfl hc.1.2)
    have hclosed : MapsTo gamma (Icc (0 : ℝ) c) (K ∪ L) := by
      simpa only [closure_Ico hcpos.ne, (hK.union hL).closure_eq] using
        hmaps.closure_of_continuousOn hcont
    rcases hclosed (right_mem_Icc.mpr hcpos.le) with hkc | hlc
    · exact hc.2 (hKV hkc)
    · exact kO c hc.1 hlc
  obtain ⟨s, hs, hout⟩ := hsome
  refine ⟨s, ⟨hs.1, hs.2.le.trans hc.1.2⟩, ?_, ?_⟩
  · rcases hcover (aeP hs) with (hk | hf) | hl
    · exact False.elim (hout (Or.inl hk))
    · exact hf
    · exact False.elim (hout (Or.inr hl))
  · intro t ht
    exact aeP ⟨ht.1, ht.2.trans_lt hs.2⟩
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
theorem ContinuousLinearMap.u7H
    {E X I : Type*} [Qf E] [Qh ℝ E]
    {l : Filter I} {S : Set X}
    (A : X → E →L[ℝ] E →L[ℝ] ℝ)
    (B C : I → X → E →L[ℝ] E →L[ℝ] ℝ)
    {alpha : ℝ} (aal : 0 < alpha)
    (jG : ∀ x ∈ S, ∀ v, alpha * ‖v‖ ^ 2 ≤ A x v v)
    (abE : Qw B A l S)
    (lower upper : I → ℝ)
    (vdb : Tendsto lower l (𝓝 1))
    (vdc : Tendsto upper l (𝓝 1))
    (jA7 : ∀ᶠ i in l, ∀ x ∈ S, ∀ v,
      lower i * B i x v v ≤ C i x v v ∧ C i x v v ≤ upper i * B i x v v) :
    ∀ c : ℝ, 1 < c → ∀ᶠ i in l, ∀ x ∈ S, ∀ v,
      C i x v v ≤ c ^ 2 * A x v v ∧ A x v v ≤ c ^ 2 * C i x v v := by
  intro c hc
  have hcpos : 0 < c := zero_lt_one.trans hc
  have kB : 0 < c - 1 := sub_pos.mpr hc
  have hconstant : 1 + (c - 1) = c := by ring
  have bgT : 0 < ((c - 1) / (1 + (c - 1))) * alpha := by
    rw [hconstant]
    exact mul_pos (div_pos kB hcpos) aal
  have hinv : c⁻¹ < 1 := (inv_lt_one₀ hcpos).mpr hc
  filter_upwards [(Metric.tendstoUniformlyOn_iff
    (α := E →L[ℝ] E →L[ℝ] ℝ) (β := X) (ι := I)).mp abE _ bgT,
    (tendsto_order.mp vdb).1 (c⁻¹) hinv,
    (tendsto_order.mp vdc).2 c hc, jA7] with i lZ hlo hup hsq
  intro x hx v
  have bkK := ContinuousLinearMap.idX
    (A x) (B i x) aal kB (jG x hx)
    (by
      have hnorm := dist_eq_norm' (A x) (B i x)
      simpa only [hnorm] using (lZ x hx).le) v
  rw [hconstant] at bkK
  have oRB : 0 ≤ A x v v :=
    (mul_nonneg aal.le (sq_nonneg ‖v‖)).trans (jG x hx v)
  have cF7 : 0 ≤ B i x v v :=
    (mul_nonneg (inv_nonneg.mpr hcpos.le) oRB).trans bkK.1
  constructor
  · calc
      C i x v v ≤ upper i * B i x v v := (hsq x hx v).2
      _ ≤ c * B i x v v := mul_le_mul_of_nonneg_right hup.le cF7
      _ ≤ c * (c * A x v v) := mul_le_mul_of_nonneg_left bkK.2 hcpos.le
      _ = c ^ 2 * A x v v := by ring
  · have nW : c⁻¹ * (c⁻¹ * A x v v) ≤ C i x v v :=
      (mul_le_mul_of_nonneg_left bkK.1 (inv_nonneg.mpr hcpos.le)).trans
        ((mul_le_mul_of_nonneg_right hlo.le cF7).trans (hsq x hx v).1)
    have hmul := mul_le_mul_of_nonneg_left nW (sq_nonneg c)
    have hcancel : c ^ 2 * (c⁻¹ * (c⁻¹ * A x v v)) = A x v v := by
      field_simp [hcpos.ne']
    rwa [hcancel] at hmul
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem vdZ
    (g : RiemannianMetric n M) {U : Set M} {x : M}
    {delta e L a b : ℝ} {γ : ℝ → M}
    (hab : a < b)
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b))
    (he : 0 ≤ e) (hL : 0 < L) (aed : e + L < delta)
    (hstart : g.edist x (γ a) ≤ ENNReal.ofReal e)
    (j6 : γ b ∉ U) (w7 : g.ball x delta ⊆ U) :
    ∃ t ∈ Ioo a b, g.pathELength γ a t = ENNReal.ofReal L ∧
      MapsTo γ (Icc a t) (g.ball x delta) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdelta : 0 < delta := (add_pos_of_nonneg_of_pos he hL).trans aed
  have hsum : ENNReal.ofReal e + ENNReal.ofReal L < ENNReal.ofReal delta := by
    rw [← ENNReal.ofReal_add he hL.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hdelta).mpr aed
  have aMU : ENNReal.ofReal L < g.pathELength γ a b := by
    by_contra hnot
    have hlen : g.pathELength γ a b ≤ ENNReal.ofReal L := le_of_not_gt hnot
    have hdist : g.edist (γ a) (γ b) ≤ g.pathELength γ a b :=
      Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab.le
    have adp : g.edist x (γ b) ≤ g.edist x (γ a) + g.edist (γ a) (γ b) :=
      Manifold.riemannianEDist_triangle
    exact j6 (w7 ((adp.trans
      (add_le_add hstart (hdist.trans hlen))).trans_lt hsum))
  obtain ⟨t, ht, uj⟩ := oRV g hab hγ hL aMU
  refine ⟨t, ht, uj, ?_⟩
  intro s hs
  have hsmooth := hγ.mono (Icc_subset_Icc le_rfl (hs.2.trans ht.2.le))
  have hdist : g.edist (γ a) (γ s) ≤ g.pathELength γ a s :=
    Manifold.riemannianEDist_le_pathELength hsmooth rfl rfl hs.1
  have hsub : g.pathELength γ a s ≤ g.pathELength γ a t :=
    Manifold.pathELength_mono le_rfl hs.2
  have adp : g.edist x (γ s) ≤ g.edist x (γ a) + g.edist (γ a) (γ s) :=
    Manifold.riemannianEDist_triangle
  change g.edist x (γ s) < ENNReal.ofReal delta
  exact (adp.trans (add_le_add hstart
    (hdist.trans (hsub.trans_eq uj)))).trans_lt hsum
theorem vd0
    (g : RiemannianMetric n M) {U : Set M} {x : M}
    {delta e L a b : ℝ} {γ : ℝ → M}
    (hab : a < b)
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b))
    (he : 0 ≤ e) (hL : 0 < L) (aed : e + L < delta)
    (hstart : g.edist x (γ b) ≤ ENNReal.ofReal e)
    (j6 : γ a ∉ U) (w7 : g.ball x delta ⊆ U) :
    ∃ t ∈ Ioo a b, g.pathELength γ t b = ENNReal.ofReal L ∧
      MapsTo γ (Icc t b) (g.ball x delta) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdelta : 0 < delta := (add_pos_of_nonneg_of_pos he hL).trans aed
  have hsum : ENNReal.ofReal e + ENNReal.ofReal L < ENNReal.ofReal delta := by
    rw [← ENNReal.ofReal_add he hL.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hdelta).mpr aed
  have aMU : ENNReal.ofReal L < g.pathELength γ a b := by
    by_contra hnot
    have hlen : g.pathELength γ a b ≤ ENNReal.ofReal L := le_of_not_gt hnot
    have hdist : g.edist (γ b) (γ a) ≤ g.pathELength γ a b := by
      change Manifold.riemannianEDist (𝓡 n) (γ b) (γ a) ≤ _
      rw [Manifold.riemannianEDist_comm]
      exact Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab.le
    have adp : g.edist x (γ a) ≤ g.edist x (γ b) + g.edist (γ b) (γ a) :=
      Manifold.riemannianEDist_triangle
    exact j6 (w7 ((adp.trans
      (add_le_add hstart (hdist.trans hlen))).trans_lt hsum))
  obtain ⟨t, ht, uj⟩ := oRU g hab hγ hL aMU
  refine ⟨t, ht, uj, ?_⟩
  intro s hs
  have hsmooth := hγ.mono (Icc_subset_Icc (ht.1.le.trans hs.1) le_rfl)
  have hdist : g.edist (γ b) (γ s) ≤ g.pathELength γ s b := by
    change Manifold.riemannianEDist (𝓡 n) (γ b) (γ s) ≤ _
    rw [Manifold.riemannianEDist_comm]
    exact Manifold.riemannianEDist_le_pathELength hsmooth rfl rfl hs.2
  have hsub : g.pathELength γ s b ≤ g.pathELength γ t b :=
    Manifold.pathELength_mono hs.1 le_rfl
  have adp : g.edist x (γ s) ≤ g.edist x (γ b) + g.edist (γ b) (γ s) :=
    Manifold.riemannianEDist_triangle
  change g.edist x (γ s) < ENNReal.ofReal delta
  exact (adp.trans (add_le_add hstart
    (hdist.trans (hsub.trans_eq uj)))).trans_lt hsum
end PoincareMT.nF
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.nF
theorem vaz
    {f : ℝ → ℝ → ℝ} {K kappa : ℝ}
    (abE : Tendsto (fun p : ℝ × ℝ => f p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 K))
    (aaS : kappa < K) :
    ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 < b ∧
      ∀ s ∈ Ioo (0 : ℝ) a, ∀ t ∈ Ioo (0 : ℝ) b, kappa < f s t := by
  have adX : {p : ℝ × ℝ | kappa < f p.1 p.2} ∈
      (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)) :=
    abE.eventually (Ioi_mem_nhds aaS)
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp adX
  obtain ⟨a, ha, b1k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hA
  obtain ⟨b, hb, dyT⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hB
  exact ⟨a, ha, b, hb, fun s hs t ht =>
    hAB (show (s, t) ∈ A ×ˢ B from ⟨b1k hs, dyT ht⟩)⟩
theorem vd2
    {s t d kappa : ℝ} (aaS : 0 ≤ kappa) (c9b : kappa ≤ 1)
    (ahd : (s - t) ^ 2 + kappa * s * t ≤ d ^ 2) :
    (kappa / 2) * s ^ 2 ≤ d ^ 2 := by
  have xg : 0 ≤ 1 - kappa / 2 := by linarith only [c9b]
  have fO := mul_nonneg xg (sq_nonneg (s - t))
  have kJ := mul_nonneg (div_nonneg aaS (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg t)
  nlinarith only [ahd, fO, kJ]
theorem vaI
    {s t d kappa C sigma Q : ℝ}
    (aaS : 0 < kappa) (c9b : kappa ≤ 1)
    (hd : 0 ≤ d) (hC : 0 ≤ C) (oO : 0 ≤ sigma) (hQ : 0 ≤ Q)
    (ahd : (s - t) ^ 2 + kappa * s * t ≤ d ^ 2)
    (azo : d ≤ C * sigma) (hnormal : Q * sigma ^ 2 ≤ 2) :
    Q * s ^ 2 ≤ 4 * C ^ 2 / kappa := by
  have atg := vd2 aaS.le c9b ahd
  have aek : d ^ 2 ≤ (C * sigma) ^ 2 := by
    have hmul := mul_le_mul azo azo hd (mul_nonneg hC oO)
    simpa only [← pow_two] using hmul
  have abK := mul_le_mul_of_nonneg_left (atg.trans aek) hQ
  have hcap := mul_le_mul_of_nonneg_left hnormal (sq_nonneg C)
  apply (le_div_iff₀ aaS).mpr
  nlinarith only [abK, hcap]
end PoincareMT.nF
end
section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PoincareMT.nF.Comparison
open abq ah8 aOe
  aRH Conjugate.Realization
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
private theorem eJr (g : RiemannianMetric n M)
    (p : M) (v : Qd (𝓡 n) p) : 0 ≤ g.inner p v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos p v hv).le
private theorem fOr.source
    {g : RiemannianMetric n M} {γ β : ℝ → M}
    {V : ℝ → Qa ℝ (Fin n)} {a b : ℝ}
    (R : fOr g γ β V a b)
    {i : ℕ} (hi : i < R.N) {t : ℝ}
    (ht : t ∈ Icc (R.τ i) (R.τ (i + 1))) :
    γ t ∈ (extChartAt (𝓡 n) (R.α i)).source :=
  R.fcc i hi t
    ⟨by linarith [ht.1, R.b9F], by linarith [ht.2, R.b9F]⟩
private theorem fOr.afN
    {g : RiemannianMetric n M} {γ β : ℝ → M}
    {V : ℝ → Qa ℝ (Fin n)} {a b : ℝ}
    (R : fOr g γ β V a b)
    {i : ℕ} (hi : i < R.N) : Icc (R.τ i) (R.τ (i + 1)) ⊆ Icc a b := by
  intro t ht
  exact ⟨(R.agF i (by omega)).1.trans ht.1,
    ht.2.trans (R.agF (i + 1) (by omega)).2⟩
set_option maxHeartbeats 600000 in
theorem fOr.vee [T2Space M]
    {g : RiemannianMetric n M} {γ β : ℝ → M}
    {V : ℝ → Qa ℝ (Fin n)}
    (R : fOr g γ β V 0 1) (D : aO g)
    {I : Set ℝ} (hsub : Icc (0 : ℝ) 1 ⊆ I) (ow : g.og γ I)
    (hV : ∀ t ∈ I, Qi ℝ ∞ (af5 γ (γ t) V) t)
    {L C : ℝ}
    (oM : ∀ t ∈ Icc (0 : ℝ) 1, g.cV (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = L)
    (hindex : ∀ t ∈ Icc (0 : ℝ) 1, a7s g D γ V t ≤ C) :
    ∃ H : ℝ → ℝ, Qi ℝ 2 H 0 ∧ H 0 = L ^ 2 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), g.edist (γ 0) (β s) ≠ ⊤ ∧
        (g.edist (γ 0) (β s)).toReal ^ 2 ≤ H s) ∧
      deriv (deriv H) 0 ≤ 2 * C := by
  classical
  let B := fun i => g.c7 (extChartAt (𝓡 n) (R.α i)).symm
  let A := fun i => aaZ (B i)
  let E : ℕ → ℝ → ℝ := fun i s =>
    ∫ t in (R.τ i)..(R.τ (i + 1)), a6t (B i) (R.u i) (0, 1) (s, t)
  let J : ℕ → ℝ := fun i =>
    ∫ t in (R.τ i)..(R.τ (i + 1)), dlx (B i) (A i) (R.u i) t
  let S : ℝ → ℝ := fun s => ∑ i ∈ Finset.range R.N, E i s
  let H : ℝ → ℝ := fun s => 2 * S s
  have hτ (i : ℕ) (_hi : i < R.N) : R.τ i ≤ R.τ (i + 1) := (R.strict i).le
  have hG (i : ℕ) : Qj ℝ 2 (B i) (extChartAt (𝓡 n) (R.α i)).target :=
    (g.apf (R.α i)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hA (i : ℕ) : Qj ℝ 1 (A i) (extChartAt (𝓡 n) (R.α i)).target := by
    intro x hx
    have hxA : Qi ℝ ∞ (A i) x := aOg
      ((g.apf (R.α i)).contDiffAt
        ((isOpen_extChartAt_target (R.α i)).mem_nhds hx))
      (g.aDh (R.α i) hx)
    exact (hxA.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).contDiffWithinAt
  have ajU (i : ℕ) (hi : i < R.N) :
      ∀ p ∈ Ioo (-R.ε) R.ε ×ˢ Ioo (R.τ i - R.ε) (R.τ (i + 1) + R.ε),
        R.u i p ∈ (extChartAt (𝓡 n) (R.α i)).target := by
    intro p hp
    exact R.iG i hi p ⟨hp.1,
      ⟨by linarith [hp.2.1, R.d4U], by linarith [hp.2.2, R.d4U]⟩⟩
  have hE2 (i : ℕ) (hi : i < R.N) :
      Qj ℝ 2 (E i) (Ioo (-R.ε) R.ε) := by
    have hdensity : Qj ℝ 2 (a6t (B i) (R.u i) (0, 1))
        (Ioo ((0 : ℝ) - R.ε) (0 + R.ε) ×ˢ
          Ioo (R.τ i - R.ε) (R.τ (i + 1) + R.ε)) := by
      apply hMt (hG i) (R.smooth i hi)
      intro p hp
      exact ajU i hi p ⟨by simpa using hp.1, hp.2⟩
    simpa only [zero_sub, zero_add] using
      (vdx
        (F := fun s t => a6t (B i) (R.u i) (0, 1) (s, t))
        (hτ i hi) R.ε_pos hdensity)
  have hS2 : Qj ℝ 2 S (Ioo (-R.ε) R.ε) :=
    ContDiffOn.sum fun i hi => hE2 i (Finset.mem_range.mp hi)
  have h0 : (0 : ℝ) ∈ Ioo (-R.ε) R.ε := ⟨by linarith [R.ε_pos], R.ε_pos⟩
  have hH2 : Qi ℝ 2 H 0 :=
    contDiffAt_const.mul (hS2.contDiffAt (isOpen_Ioo.mem_nhds h0))
  have vef (m : ℕ) :
      (∑ i ∈ Finset.range m, (R.τ (i + 1) - R.τ i)) = R.τ m - R.τ 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have oR0 : (∑ i ∈ Finset.range R.N, (R.τ (i + 1) - R.τ i)) = 1 := by
    simpa only [R.left, R.right, sub_zero] using vef R.N
  have hzero (i : ℕ) (hi : i < R.N) (t : ℝ)
      (ht : t ∈ Icc (R.τ i) (R.τ (i + 1))) :
      a6t (B i) (R.u i) (0, 1) (0, t) = (1 / 2 : ℝ) * L ^ 2 := by
    rw [kUO g (R.α i)
      ((ow.contMDiffAt (hsub (R.afN hi ht))).mdifferentiableAt one_ne_zero)
      (R.source hi ht) ((R.smooth i hi).differentiable (by norm_num) _)
      (R.base i hi t ht), oM t (R.afN hi ht)]
  have hE0 (i : ℕ) (hi : i < R.N) :
      E i 0 = (R.τ (i + 1) - R.τ i) * ((1 / 2 : ℝ) * L ^ 2) := by
    calc
      E i 0 = ∫ _t in (R.τ i)..(R.τ (i + 1)), (1 / 2 : ℝ) * L ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact hzero i hi t (by simpa only [uIcc_of_le (hτ i hi)] using ht)
      _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hH0 : H 0 = L ^ 2 := by
    change 2 * (∑ i ∈ Finset.range R.N, E i 0) = L ^ 2
    calc
      _ = 2 * (∑ i ∈ Finset.range R.N,
          (R.τ (i + 1) - R.τ i) * ((1 / 2 : ℝ) * L ^ 2)) := by
        congr 1
        exact Finset.sum_congr rfl fun i hi => hE0 i (Finset.mem_range.mp hi)
      _ = 2 * ((∑ i ∈ Finset.range R.N, (R.τ (i + 1) - R.τ i)) *
          ((1 / 2 : ℝ) * L ^ 2)) := by rw [← Finset.sum_mul]
      _ = L ^ 2 := by rw [oR0]; ring
  have fG6 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i < R.N,
      (extChartAt (𝓡 n) (R.α i)).symm (R.u i (s, R.τ i)) = R.η i s ∧
      (extChartAt (𝓡 n) (R.α i)).symm (R.u i (s, R.τ (i + 1))) = R.η (i + 1) s := by
    have hfinite : ∀ i ∈ Finset.range R.N, ∀ᶠ s in 𝓝 (0 : ℝ),
        (extChartAt (𝓡 n) (R.α i)).symm (R.u i (s, R.τ i)) = R.η i s ∧
        (extChartAt (𝓡 n) (R.α i)).symm (R.u i (s, R.τ (i + 1))) = R.η (i + 1) s := by
      intro i hi
      filter_upwards [R.dlv i (Finset.mem_range.mp hi),
        R.dlw i (Finset.mem_range.mp hi)] with s hs hs'
      exact ⟨hs.1 ▸ (extChartAt (𝓡 n) (R.α i)).left_inv hs.2,
        hs'.1 ▸ (extChartAt (𝓡 n) (R.α i)).left_inv hs'.2⟩
    simpa only [Finset.mem_range] using (eventually_all_finset (Finset.range R.N)).mpr hfinite
  have arJ : ∀ᶠ s in 𝓝 (0 : ℝ), g.edist (γ 0) (β s) ≠ ⊤ ∧
      (g.edist (γ 0) (β s)).toReal ^ 2 ≤ H s := by
    filter_upwards [fG6, isOpen_Ioo.mem_nhds h0] with s hj hs
    have hmem (i : ℕ) (hi : i < R.N) (t : ℝ)
        (ht : t ∈ Icc (R.τ i) (R.τ (i + 1))) :
        R.u i (s, t) ∈ (extChartAt (𝓡 n) (R.α i)).target :=
      R.iG i hi (s, t) ⟨hs,
        ⟨by linarith [ht.1, R.b9F], by linarith [ht.2, R.b9F]⟩⟩
    let σ : ℕ → ℝ → M := fun i =>
      (extChartAt (𝓡 n) (R.α i)).symm ∘ (fun t => R.u i (s, t))
    have hus (i : ℕ) (hi : i < R.N) : Qu ℝ 3 (fun t => R.u i (s, t)) :=
      (R.smooth i hi).comp (contDiff_const.prodMk contDiff_id)
    have hf (i : ℕ) (hi : i < R.N) (t : ℝ)
        (ht : t ∈ Icc (R.τ i) (R.τ (i + 1))) :
        Qo (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) (R.α i)).symm (R.u i (s, t)) :=
      (contMDiffOn_extChartAt_symm (R.α i)).contMDiffAt
        ((isOpen_extChartAt_target (R.α i)).mem_nhds (hmem i hi t ht))
    have hσ (i : ℕ) (hi : i < R.N) :
        Qc 𝓘(ℝ, ℝ) (𝓡 n) 1 (σ i) (Icc (R.τ i) (R.τ (i + 1))) := by
      intro t ht
      exact (((hf i hi t ht).of_le (by simp)).comp t
        (((hus i hi).of_le (by norm_num)).contDiffAt.contMDiffAt)).contMDiffWithinAt
    have hc (i : ℕ) (hi : i < R.N) : Qm (fun t =>
        g.cV (σ i t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (σ i) t 1))
          (Icc (R.τ i) (R.τ (i + 1))) :=
      g.obO (R.α i)
        (fun _ _ => ((hus i hi).of_le (by norm_num)).contDiffAt) (hmem i hi)
    let l : ℕ → ℝ := fun i => ∫ t in (R.τ i)..(R.τ (i + 1)),
      g.cV (σ i t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (σ i) t 1)
    have hl (i : ℕ) (hi : i < R.N) : 0 ≤ l i :=
      intervalIntegral.integral_nonneg (hτ i hi) (fun _ _ => Real.sqrt_nonneg _)
    have hd (i : ℕ) (hi : i < R.N) :
        g.edist (R.η i s) (R.η (i + 1) s) ≤ ENNReal.ofReal (l i) := by
      rw [← (hj i hi).1, ← (hj i hi).2]
      exact g.eIb (hτ i hi) (hσ i hi) (hc i hi)
    have veg : g.edist (γ 0) (β s) ≤
        ENNReal.ofReal (∑ i ∈ Finset.range R.N, l i) := by
      simpa only [R.cPC, R.lnW] using
        Poincare.aCt.Conjugate.obQ
          g (fun i => R.η i s) l R.N hl hd
    have hfinite : g.edist (γ 0) (β s) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top veg
    refine ⟨hfinite, ?_⟩
    let d := (g.edist (γ 0) (β s)).toReal
    have ePA : 0 ≤ d := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le ePA with hd0 | akF
    · have eLK (i : ℕ) (hi : i < R.N) : 0 ≤ E i s := by
        apply intervalIntegral.integral_nonneg (hτ i hi)
        intro t ht
        change 0 ≤ (1 / 2 : ℝ) *
          B i (R.u i (s, t)) (fderiv ℝ (R.u i) (s, t) (0, 1))
            (fderiv ℝ (R.u i) (s, t) (0, 1))
        exact mul_nonneg (by norm_num) (eJr g _ _)
      have ae2v : 0 ≤ S s := Finset.sum_nonneg fun i hi =>
        eLK i (Finset.mem_range.mp hi)
      change d ^ 2 ≤ 2 * S s
      rw [← hd0]
      nlinarith
    · have hbound := Poincare.aCt.Conjugate.twg
        g R.τ R.α R.u (fun i => R.η i s) akF hτ R.smooth hmem
        (fun i hi => (hj i hi).1) (fun i hi => (hj i hi).2)
        (by simpa only [R.cPC, R.lnW, R.left, R.right,
          sub_zero, one_mul] using (ENNReal.ofReal_toReal hfinite).symm)
      simp only [R.left, R.right, sub_zero, mul_one] at hbound
      change d ^ 2 ≤ 2 * S s
      change (1 / 2 : ℝ) * d ^ 2 ≤ S s at hbound
      linarith
  have fO (i : ℕ) (hi : i < R.N) (s : ℝ) (hs : s ∈ Ioo (-R.ε) R.ε) :
      Qt (E i) (deriv (E i) s) s :=
    (kUP (hτ i hi) R.ε_pos (hG i) (R.smooth i hi)
      (ajU i hi) hs).differentiableAt.hasDerivAt
  have kJ (i : ℕ) (hi : i < R.N) : Qt (deriv (E i)) (J i) 0 := by
    apply kUQ (hτ i hi) R.ε_pos
      (isOpen_extChartAt_target (R.α i)) (fun _ _ _ => g.symm _ _ _)
      (c7E g (R.α i))
      (fun _ hx => cYl g (R.α i) hx)
      (hG i) (hA i) (R.smooth i hi) (ajU i hi)
    · intro t ht
      exact eKG g (R.α i) ow
        (hsub (R.afN hi ht)) (R.source hi ht)
        (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
        (fun s => (hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))
        (R.base i hi t ht)
    · exact eKG g (R.α i) (R.d4V i)
        ⟨by linarith [R.δ_pos i], R.δ_pos i⟩ (R.dlv i hi).self_of_nhds.2
        (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
        (fun s => (hasDerivAt_id s).prodMk (hasDerivAt_const s (R.τ i)))
        ((R.dlv i hi).mono fun _ h => h.1)
    · exact eKG g (R.α i)
        (R.d4V (i + 1))
        ⟨by linarith [R.δ_pos (i + 1)], R.δ_pos (i + 1)⟩
        (R.dlw i hi).self_of_nhds.2
        (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
        (fun s => (hasDerivAt_id s).prodMk (hasDerivAt_const s (R.τ (i + 1))))
        ((R.dlw i hi).mono fun _ h => h.1)
  have oR1 : Qt (deriv S) (∑ i ∈ Finset.range R.N, J i) 0 :=
    oca R.ε_pos fO kJ
  have ife : deriv H =ᶠ[𝓝 (0 : ℝ)] fun s => 2 * deriv S s := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs
    exact (((hS2.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
      (by norm_num)).hasDerivAt.const_mul 2).deriv
  have ifd : deriv (deriv H) 0 = 2 * (∑ i ∈ Finset.range R.N, J i) :=
    ((oR1.const_mul 2).congr_of_eventuallyEq ife).deriv
  have c7I (i : ℕ) (hi : i < R.N) :
      J i ≤ (R.τ (i + 1) - R.τ i) * C := by
    have hCI : Qm (fun t => dlx (B i) (A i) (R.u i) t)
        (Icc (R.τ i) (R.τ (i + 1))) :=
      jnM (isOpen_extChartAt_target (R.α i))
        (hG i) (hA i) (R.smooth i hi)
        (fun t ht => R.iG i hi (0, t) ⟨h0,
          ⟨by linarith [ht.1, R.b9F], by linarith [ht.2, R.b9F]⟩⟩)
    have veh : IntervalIntegrable (fun t => dlx (B i) (A i) (R.u i) t)
        volume (R.τ i) (R.τ (i + 1)) := by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le (hτ i hi)] using hCI
    have hb := intervalIntegral.integral_mono_on (hτ i hi) veh
      (intervalIntegrable_const (c := C)) (fun t ht => by
        have hqt := aVh ow (hsub (R.afN hi ht))
        have hVt := hV t (hsub (R.afN hi ht))
        have hVa := eJJ hqt (mem_extChartAt_source _)
          (R.source hi ht) hVt
        rw [hL4 g D (R.α i) hqt (R.source hi ht)
          (hVa.differentiableAt (by simp))
          (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
          (R.base i hi t ht) (R.field i hi t ht)]
        exact hindex t (R.afN hi ht))
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hb
  have ae2w : (∑ i ∈ Finset.range R.N, J i) ≤ C := by
    calc
      _ ≤ ∑ i ∈ Finset.range R.N, (R.τ (i + 1) - R.τ i) * C :=
        Finset.sum_le_sum fun i hi => c7I i (Finset.mem_range.mp hi)
      _ = (∑ i ∈ Finset.range R.N, (R.τ (i + 1) - R.τ i)) * C :=
        (Finset.sum_mul _ _ _).symm
      _ = C := by rw [oR0, one_mul]
  refine ⟨H, hH2, hH0, arJ, ?_⟩
  rw [ifd]
  linarith
end PoincareMT.nF.Comparison
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
theorem u9G
    (P : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY 3 M (Icc a b))
    (yZ : ∀ t ∈ Icc a b, ∀ x,
      (F.connection t).aaO x)
    (Z : (x : M) → Qd (𝓡 3) x)
    (fba : Qn (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% Z))
    (hZ : ∀ x, ∀ v : Qd (𝓡 3) x, (F.connection b).connection Z x v = v) :
    ∀ x, ∀ v w : Qd (𝓡 3) x, (F.connection b).e4 x v w = 0 := by
  let D := F.connection b
  have hD : D.adt := P.acO 3 M (F.metric b) D
  have hconst : ∀ x, ∀ v : Qd (𝓡 3) x, D.connection Z x v = (1 : ℝ) • v := by
    simpa only [one_smul] using hZ
  have aag (y : M) : D.e4 y (Z y) (Z y) = 0 := by
    unfold aO.e4
    apply Finset.sum_eq_zero
    intro i _
    rw [M04.ayW,
      D.ll6 hD Z fba 1 hconst,
      neg_zero]
  have hsec : ∀ t ∈ Icc a b, (F.connection t).ahW := by
    intro t ht x v w
    exact (F.connection t).oPO x (yZ t ht x) v w
  intro x v w
  have h := bY.Splitting.jBu
    P hab F hsec Z (fba x) (Eventually.of_forall aag) v w
  simpa only [hZ] using h
theorem u9v
    (P : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY 3 M (Icc a b))
    (yZ : ∀ t ∈ Icc a b, ∀ x,
      (F.connection t).aaO x)
    (Z : (x : M) → Qd (𝓡 3) x)
    (fba : Qn (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% Z))
    (hZ : ∀ x, ∀ v : Qd (𝓡 3) x, (F.connection b).connection Z x v = v)
    (p : M) (hscalar : 0 < (F.connection b).aF p) : False := by
  have awc := u9G P hab F yZ Z fba hZ p
  have hzero : (F.connection b).aF p = 0 := by
    unfold aO.aF
    exact Finset.sum_eq_zero fun i _ => awc _ _
  exact (ne_of_gt hscalar) hzero
end PoincareMT.nF
end
section
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace PoincareMT.nF
theorem u9P
    {Y : Type*} [PseudoMetricSpace Y]
    (adp : ∀ x y z : Y, ∀ r s t : ℝ, 0 < r → 0 < s → 0 < t →
      aYZ r t (dist x z) ≤
        aYZ r s (dist x y) + aYZ s t (dist y z)) :
    ∀ x y z : UniformSpace.Completion Y, ∀ r s t : ℝ,
      0 < r → 0 < s → 0 < t →
      aYZ r t (dist x z) ≤
        aYZ r s (dist x y) + aYZ s t (dist y z) := by
  intro x y z r s t hr hs ht
  refine UniformSpace.Completion.induction_on₃ x y z ?_ ?_
  · apply isClosed_le
    · unfold aYZ
      fun_prop
    · unfold aYZ
      fun_prop
  · intro x y z
    simpa only [UniformSpace.Completion.dist_eq] using adp x y z r s t hr hs ht
def b1g (L : Type*) (a b : ℝ) := L × Icc a b
instance ae2f {L : Type*} [Qb L]
    {a b : ℝ} : Qb (b1g L a b) :=
  inferInstanceAs (Qb (L × Icc a b))
section Annulus
variable {L : Type*} [Qy L] {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (adp : ∀ x y z : L, ∀ r s t : ℝ, 0 < r → 0 < s → 0 < t →
      aYZ r t (dist x z) ≤
        aYZ r s (dist x y) + aYZ s t (dist y z))
@[instance_reducible]
def caZ : Qy (b1g L a b) := by
  change MetricSpace (L × Icc a b)
  let d := fun x y : L × Icc a b =>
    aYZ (x.2 : ℝ) (y.2 : ℝ) (dist x.1 y.1)
  have hrad (x y : L × Icc a b) : |(x.2 : ℝ) - y.2| ≤ d x y :=
    oPU (ha.le.trans x.2.property.1)
      (ha.le.trans y.2.property.1)
  have ace (x y : L × Icc a b) : a * dist x.1 y.1 ≤ d x y :=
    u9Q ha.le x.2.property.1 y.2.property.1
  have j4 (x y : L × Icc a b) : d x y ≤ (1 + b) * dist x y := by
    have h := u9R
      (ha.le.trans x.2.property.1) (ha.le.trans y.2.property.1)
      x.2.property.2 y.2.property.2 (dist_nonneg (x := x.1) (y := y.1))
    have h1 : dist x.1 y.1 ≤ dist x y := le_max_left _ _
    have h2 : |(x.2 : ℝ) - y.2| ≤ dist x y := by
      simpa only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq] using
        (le_max_right (dist x.1 y.1) (dist x.2 y.2))
    have hmul := mul_le_mul_of_nonneg_left h1 (ha.le.trans hab)
    dsimp only [d]
    nlinarith only [h, h2, hmul]
  refine MetricSpace.ofDistTopology d ?_ ?_ ?_ ?_ ?_
  · intro x
    dsimp only [d]
    rw [dist_self, u9S]
  · intro x y
    dsimp only [d]
    rw [u9T, dist_comm]
  · intro x y z
    exact adp x.1 y.1 z.1 x.2 y.2 z.2
      (ha.trans_le x.2.property.1) (ha.trans_le y.2.property.1)
      (ha.trans_le z.2.property.1)
  · intro S
    constructor
    · intro hS x hx
      obtain ⟨epsilon, hepsilon, hball⟩ := Metric.isOpen_iff.mp hS x hx
      refine ⟨min a 1 * epsilon, mul_pos (lt_min ha zero_lt_one) hepsilon, ?_⟩
      intro y hxy
      apply hball
      rw [Metric.mem_ball, dist_comm, Prod.dist_eq]
      apply max_lt
      · have hl : d x y < a * epsilon :=
          hxy.trans_le (mul_le_mul_of_nonneg_right (min_le_left a 1) hepsilon.le)
        exact (mul_lt_mul_iff_of_pos_left ha).mp ((ace x y).trans_lt hl)
      · rw [Subtype.dist_eq, Real.dist_eq]
        have hl : d x y < epsilon := by
          have hh := hxy.trans_le
            (mul_le_mul_of_nonneg_right (min_le_right a 1) hepsilon.le)
          simpa only [one_mul] using hh
        exact (hrad x y).trans_lt hl
    · intro hS
      apply Metric.isOpen_iff.mpr
      intro x hx
      obtain ⟨epsilon, hepsilon, hball⟩ := hS x hx
      have hb : 0 < 1 + b := by linarith only [ha, hab]
      refine ⟨epsilon / (1 + b), div_pos hepsilon hb, ?_⟩
      intro y hy
      apply hball y
      have hy' : dist x y < epsilon / (1 + b) := by
        simpa only [Metric.mem_ball, dist_comm] using hy
      have cQ := (lt_div_iff₀ hb).mp hy'
      have hu := j4 x y
      nlinarith only [cQ, hu]
  · intro x y hxy
    have hr : (x.2 : ℝ) = y.2 := by
      have hh := hrad x y
      rw [hxy] at hh
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
    have hl : dist x.1 y.1 = 0 := by
      have hh := ace x y
      rw [hxy] at hh
      have hn : 0 ≤ dist x.1 y.1 := dist_nonneg
      nlinarith only [ha, hh, hn]
    exact Prod.ext (dist_eq_zero.mp hl) (Subtype.ext hr)
theorem u9w (x y : b1g L a b) :
    letI := caZ ha hab adp
    dist x y = aYZ (x.2 : ℝ) (y.2 : ℝ) (dist x.1 y.1) := rfl
theorem oPH [CompactSpace L] :
    letI := caZ ha hab adp
    CompactSpace (b1g L a b) := by
  exact (inferInstance : CompactSpace (L × Icc a b))
theorem oPK :
    letI := caZ ha hab adp
    LipschitzWith 1 (fun x : b1g L a b => (x.2 : ℝ)) := by
  let := caZ ha hab adp
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |(x.2 : ℝ) - y.2| ≤ (1 : ℝ) *
    aYZ (x.2 : ℝ) (y.2 : ℝ) (dist x.1 y.1)
  simpa only [one_mul] using
    (oPU (d := dist x.1 y.1)
      (ha.le.trans x.2.property.1) (ha.le.trans y.2.property.1))
theorem u9U (x z y : b1g L a b)
    (hz : (z.2 : ℝ) ∈ Ioo a b) :
    letI := caZ ha hab adp
    ∀ᶠ c : ℝ in 𝓝 1, ∃ w : b1g L a b,
      dist x w ^ 2 = c ^ 2 * (z.2 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 -
        c * ((z.2 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 - dist x z ^ 2) ∧
      dist y w ^ 2 = c ^ 2 * (z.2 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2 -
        c * ((z.2 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2 - dist y z ^ 2) := by
  let := caZ ha hab adp
  have hmap : Tendsto (fun c : ℝ => c * (z.2 : ℝ)) (𝓝 1) (𝓝 (z.2 : ℝ)) := by
    simpa only [id_eq, one_mul] using
      (tendsto_id : Tendsto (fun c : ℝ => c) (𝓝 1) (𝓝 1)).mul
        (tendsto_const_nhds (x := (z.2 : ℝ)))
  filter_upwards [hmap.eventually (Ioo_mem_nhds hz.1 hz.2),
    Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with c hc mo
  let w : b1g L a b := (z.1, ⟨c * (z.2 : ℝ), hc.1.le, hc.2.le⟩)
  refine ⟨w, ?_, ?_⟩
  · exact oPV (d := dist x.1 z.1)
      (ha.le.trans x.2.property.1) (ha.le.trans z.2.property.1) mo.le
  · exact oPV (d := dist y.1 z.1)
      (ha.le.trans y.2.property.1) (ha.le.trans z.2.property.1) mo.le
end Annulus
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aaI
open Bootstrap
theorem u8l
    {n : ℕ} {α : Type*} (l : Filter α)
    (f : α → ℝ × Qa ℝ (Fin n) → aaT n)
    (J : α → Set ℝ) (U : α → Set (Qa ℝ (Fin n)))
    (T S : α → Set (ℝ × Qa ℝ (Fin n)))
    (hJ : ∀ w, Qq ℝ (J w)) (hU : ∀ w, IsOpen (U w))
    (hf : ∀ w, Qj ℝ ∞ (f w) (J w ×ˢ U w))
    (hT : ∀ w, T w ⊆ interior (J w) ×ˢ U w)
    (hS : ∀ w, S w ⊆ (J w ×ˢ U w) ∩ closure (T w))
    (hrange : ∀ w z, z ∈ interior (J w) ×ˢ U w →
      ah6 2 (f w) z ∈ boI n)
    (aoC : ∀ w z, z ∈ interior (J w) ×ˢ U w →
      deriv (fun t => f w (t, z.2)) z.1 =
        a0J n (ah6 2 (f w) z))
    (ag1 : ∀ q, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in l, ∀ z ∈ T w, ∀ j ≤ q,
      ‖iteratedFDeriv ℝ j (fun x => f w (z.1, x)) z.2‖ ≤ B)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ᶠ w in l, ∀ z ∈ T w, ∀ v, a * ‖v‖ ^ 2 ≤ f w z v v) :
    ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in l, ∀ z ∈ S w,
      ‖iteratedFDerivWithin ℝ m (f w) (J w ×ˢ U w) z‖ ≤ B := by
  have hcompact (j : ℕ) :
      ∃ K : Set (Jet (Qa ℝ (Fin n)) (aaT n) (2 + j)),
        Ql K ∧ K ⊆ (aR2 2 j) ⁻¹' boI n ∧
        ∀ᶠ w in l, MapsTo (ah6 (2 + j) (f w)) (T w) K := by
    obtain ⟨B, hB, hbound⟩ := ag1 (2 + j)
    obtain ⟨K, hK, hKU, agg⟩ := da7 n j ha B
    refine ⟨K, hK, hKU, ?_⟩
    filter_upwards [hbound, hell] with w hw he z hz
    apply agg
    · exact (pi_norm_le_iff_of_nonneg hB).mpr (fun d => hw z hz d (by omega))
    · exact he z hz
  have af9 (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in l, ∀ z ∈ T w,
      ‖iteratedFDeriv ℝ j (fun x => f w (z.1, x)) z.2‖ ≤ B := by
    obtain ⟨B, hB, hb⟩ := ag1 j
    exact ⟨B, hB, hb.mono (fun w hw z hz => hw z hz j le_rfl)⟩
  intro m
  obtain ⟨B, hB, hb⟩ := eqP l
    (bAv n) (bIO n)
    f (fun w => interior (J w)) U T
    (fun w => (hf w).mono (prod_mono interior_subset Subset.rfl))
    (fun _ => isOpen_interior) hU hT hrange aoC af9 hcompact m
  refine ⟨B, hB, ?_⟩
  filter_upwards [hb] with w hw z hz
  apply u8m (hf w)
    ((hJ w).prod (hU w).uniqueDiffOn)
    (by exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top))
    (T := T w) ?_ hw (hS w hz).1 (hS w hz).2
  simpa only [interior_prod_eq, (hU w).interior_eq] using hT w
end PoincareMT.aaI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem eO6 (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M}
    {a : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)}
    (hf : Qs (𝓡 n) (𝓡 n) f (a x))
    (ha : DifferentiableAt ℝ a x) :
    g.c7 (f ∘ a) x =
      (g.c7 f (a x)).bilinearComp (fderiv ℝ a x) (fderiv ℝ a x) := by
  ext v w
  change g.inner (f (a x))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ a) x v)
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ a) x w) =
    g.inner (f (a x))
      (mfderiv (𝓡 n) (𝓡 n) f (a x) (fderiv ℝ a x v))
      (mfderiv (𝓡 n) (𝓡 n) f (a x) (fderiv ℝ a x w))
  rw [mfderiv_comp x hf ha.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl
theorem u72 (g : RiemannianMetric n M) (q : M)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qo (𝓡 n) (𝓡 n) ∞ f x)
    (hx : f x ∈ (extChartAt (𝓡 n) q).source) :
    g.c7 f x =
      (g.c7 (extChartAt (𝓡 n) q).symm
        ((extChartAt (𝓡 n) q) (f x))).bilinearComp
          (fderiv ℝ ((extChartAt (𝓡 n) q) ∘ f) x)
          (fderiv ℝ ((extChartAt (𝓡 n) q) ∘ f) x) := by
  let c := extChartAt (𝓡 n) q
  let a := c ∘ f
  have hc : Qo (𝓡 n) (𝓡 n) ∞ c (f x) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hx)
  have ha : Qi ℝ ∞ a x := (hc.comp x hf).contDiffAt
  have a6y : Qo (𝓡 n) (𝓡 n) ∞ c.symm (a x) :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds (c.map_source hx))
  have heq : c.symm ∘ a =ᶠ[𝓝 x] f := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) q).mem_nhds hx)] with y hy
    exact c.left_inv hy
  rw [← g.esS₉₉ heq]
  exact g.eO6 (a6y.mdifferentiableAt (by simp))
    (ha.differentiableAt (by simp))
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.nF
theorem u70
    {n : ℕ} {M : ℕ → Type u} [∀ k, Qb (M k)]
    [∀ k, Qe (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qg (𝓡 n) ∞ (M k)]
    {g : ∀ k, ℝ → RiemannianMetric n (M k)} {p : ∀ k, M k}
    (D : ∀ k, aO (g k 0))
    {T' T r R ρ a b : ℝ} {N : ℕ}
    (hr : 0 < r) (hρ : 0 < ρ) (hρR : ρ < R)
    (kq : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∀ x ∈ (g k 0).ball (p k) (r + R), (D k).aah l x ≤ C)
    (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      ∀ C : axo (g k) (p k) T' T r R ρ a b N,
        C.idI m B := by
  have hR : 0 < R := hρ.trans hρR
  choose B hB hbound using kq
  obtain ⟨C, hC, nQ⟩ := abq.fFi
    n m hρ hρR B hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [(eventually_all_finite (Set.finite_Iic m)).mpr
    (fun l _ => hbound l)] with k hk
  let g₀ := g k 0
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M k → Type _) :=
    ⟨g₀.toRiemannianMetric⟩
  intro C i x hx
  obtain ⟨L, hL, hderiv⟩ := C.normalized i
  have he : Qc (𝓡 n) (𝓡 n) ∞ (C.chart i) (Metric.ball 0 R) := by
    simpa only [C.source] using (C.chart i).contMDiffOn
  have hnorm := g₀.bZM (C.centre i)
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)))
    (C.map_zero i) hderiv hL
  apply nQ g₀ (D k) (C.chart i) he
  · intro y hy
    exact ⟨((C.chart i).isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      ((C.source i).symm ▸ hy)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  · exact hnorm
  · exact abq.eon g₀ he
      (C.esT i) (fun v hv t ht =>
        g₀.esR (C.centre i) L
          (C.map_zero i) hL hderiv (C.esT i) hv ht)
  · intro l hl y hy
    apply hk l hl (C.chart i y)
    have hpoint : C.chart i y ∈ g₀.ball (C.centre i) R := by
      rw [← C.target]
      exact (C.chart i).map_source ((C.source i).symm ▸ hy)
    change g₀.edist (p k) (C.chart i y) < ENNReal.ofReal (r + R)
    rw [ENNReal.ofReal_add hr.le hR.le]
    exact Manifold.riemannianEDist_triangle.trans_lt
      (ENNReal.add_lt_add (C.cRo i) hpoint)
  · exact hx
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Analysis.Calculus
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT.nF
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qy (M k)]
    [∀ k, Qe (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qg (𝓡 n) ∞ (M k)]
    {g : ∀ k, ℝ → RiemannianMetric n (M k)} {p : ∀ k, M k}
    {T' T : ℝ} {r R ρ a b : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k → axo (g k) (p k)
      T' T (r j) (R j) (ρ j) (a j) (b j) (N j))
local instance : Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
theorem u7E
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (ha : ∀ j, 0 < a j)
    (i : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ t ∈ Ioo T' T,
      ∀ x ∈ ball (0 : Qa ℝ (Fin n)) 1, ∀ v,
        c * ‖v‖ ^ 2 ≤ (g k t).c7
          (adN.aeT (fun _ : ℕ => ball 0 1)
            (fun _ => isOpen_ball) (i := i) (c0T cover k i)) x v v := by
  let j := (Nat.unpair i).1
  refine ⟨a j * (ρ j / 2) ^ 2,
    mul_pos (ha j) (sq_pos_of_pos (half_pos (hρ j))), ?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk t ht x hx v
  rw [oPb cover k i hk]
  exact (cover k j hk).jA6 (hρ j) (hρR j) _ ht hx v
theorem u7F
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j)
    (z8 : ∀ j m, ∃ B : ℝ, ∀ᶠ k in atTop, ∀ hjk : j ≤ k,
      (cover k j hjk).idI m B) (i : ℕ) :
    ax4 (ball (0 : Qa ℝ (Fin n)) 1)
      (fun k => (g k 0).c7
        (adN.aeT (fun _ : ℕ => ball 0 1)
          (fun _ => isOpen_ball) (i := i) (c0T cover k i))) := by
  let j := (Nat.unpair i).1
  let L : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    (ρ j / 2) • ContinuousLinearMap.id ℝ _
  let b5Y := fun k j (hjk : j ≤ k) =>
    (g k 0).c7 ((cover k j hjk).chart
      ⟨(Nat.unpair i).2 % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
  let raw := fun k => b5Y k (min j k) (min_le_right _ _)
  have agz (k : ℕ) (hk : j ≤ k) : raw k = b5Y k j hk := by
    funext x
    simp only [raw, min_eq_left hk]
  have heq (k : ℕ) (hk : j ≤ k) : EqOn
      ((g k 0).c7
        (adN.aeT (fun _ : ℕ => ball 0 1)
          (fun _ => isOpen_ball) (i := i) (c0T cover k i)))
      (fun x => (ρ j / 2) ^ 2 • raw k (L x)) (ball 0 1) := by
    intro x hx
    rw [oPb cover k i hk, agz k hk]
    ext v w
    exact (cover k j hk).fgA (hρ j) (hρR j) _ 0 hx v w
  have hsmooth (k : ℕ) (hk : j ≤ k) (x : Qa ℝ (Fin n))
      (hx : x ∈ ball 0 1) : Qi ℝ ∞ (raw k) (L x) := by
    rw [agz k hk]
    apply (g k 0).aii
    apply (cover k j hk).chart _ |>.contMDiffOn.contMDiffAt
    apply (cover k j hk).chart _ |>.open_source.mem_nhds
    rw [(cover k j hk).source]
    exact (ball_subset_ball (hρR j))
      (axo.b1f (hρ j) ⟨x, hx⟩)
  intro K _hK hKU m
  obtain ⟨B, hB⟩ := z8 j m
  refine ⟨‖(ρ j / 2) ^ 2‖ * (B * ∏ _ : Fin m, ‖L‖), ?_⟩
  filter_upwards [hB, eventually_ge_atTop j] with k hkB hk x hx
  rw [baA isOpen_ball (heq k hk) m (hKU hx)]
  have hcomp : Qi ℝ ∞ (raw k ∘ L) x :=
    (hsmooth k hk x (hKU hx)).comp x L.contDiff.contDiffAt
  change ‖iteratedFDeriv ℝ m (fun x => (ρ j / 2) ^ 2 • (raw k ∘ L) x) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (i := m) (a := (ρ j / 2) ^ 2)
    (hcomp.of_le (by exact_mod_cast le_top))]
  let : IsBoundedSMul ℝ
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
      (E := Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
  apply (ContinuousMultilinearMap.opNorm_smul_le _ _).trans
  rw [dyJ L
    (hsmooth k hk x (hKU hx)) m]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply ((iteratedFDeriv ℝ m (raw k) (L x)).norm_compContinuousLinearMap_le
    (fun _ : Fin m => L)).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  rw [agz k hk]
  apply hkB hk
  exact (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (half_le_self (hρ j).le)))
      (axo.b1f (hρ j) ⟨x, hKU hx⟩)
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.nF
theorem u79
    {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (e : Qa ℝ (Fin n) → M)
    (x : Qa ℝ (Fin n)) {b : ℝ} (hb : 0 ≤ b)
    (j4 : ∀ v, g.c7 e x v v ≤ b * ‖v‖ ^ 2) :
    ‖g.c7 e x‖ ≤ b := by
  apply atf.cyO _ hb
  · intro u v
    exact g.symm _ _ _
  · intro v
    have hnonneg : 0 ≤ g.c7 e x v v := by
      let w := mfderiv (𝓡 n) (𝓡 n) e x v
      change 0 ≤ g.inner (e x) w w
      by_cases hw : w = 0
      · simp [hw]
      · exact (g.pos _ _ hw).le
    rw [abs_of_nonneg hnonneg]
    exact j4 v
theorem u8d
    {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M}
    (he : Qc (𝓡 n) (𝓡 n) ∞ e U)
    {t : ℝ} (ht : t ∈ interior J) (m : ℕ)
    {x : Qa ℝ (Fin n)} (hx : x ∈ U) :
    DifferentiableAt ℝ
      (fun s => iteratedFDeriv ℝ m ((F.metric s).c7 e) x) t := by
  have hB := F.smooth.c0S hU he
  have nQ := aaI.cl0
    (hB.mono (show interior J ×ˢ U ⊆ J ×ˢ U from
      fun _ hz => ⟨interior_subset hz.1, hz.2⟩)) isOpen_interior hU m
  exact ((nQ.contDiffAt ((isOpen_interior.prod hU).mem_nhds ⟨ht, hx⟩)).comp t
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
set_option synthInstance.maxHeartbeats 400000 in
theorem u8a
    (n q : ℕ) (K : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M : Type*} [Qb M]
        [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
        {J : Set ℝ} (F : bY n M J),
        ∀ {U : Set (Qa ℝ (Fin n))}, IsOpen U →
        ∀ {e : Qa ℝ (Fin n) → M}, Qc (𝓡 n) (𝓡 n) ∞ e U →
        (∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible) →
        ∀ {t : ℝ}, t ∈ interior J → ∀ {x : Qa ℝ (Fin n)}, x ∈ U →
        (∀ v, a * ‖v‖ ^ 2 ≤ (F.metric t).c7 e x v v) →
        (∀ v, (F.metric t).c7 e x v v ≤ b * ‖v‖ ^ 2) →
        (∀ s ≤ q + 1, (F.connection t).aah s (e x) ≤ K s) →
        (∀ j, 1 ≤ j → j ≤ q →
          ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ A ^ j) →
        ‖deriv (fun s => iteratedFDeriv ℝ (q + 1)
          ((F.metric s).c7 e) x) t‖ ≤
          C * (1 + ‖iteratedFDeriv ℝ (q + 1)
            ((F.metric t).c7 e) x‖) := by
  obtain ⟨C, hC, hbound⟩ := aaI.c0V
    n q K hK ha hb A hA
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ J F U hU e he hi t ht x hx jG j4 kq qO
  obtain ⟨l, r, eO7, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨s, hls, hst⟩ := exists_between eO7.1
  have hnontriv : (Ioo l r).Nontrivial :=
    ⟨s, ⟨hls, hst.trans eO7.2⟩, t, eO7, ne_of_lt hst⟩
  let F' := Poincare.Geometry.bY.ad8.asr F hsub
    ordConnected_Ioo hnontriv
  exact hbound F' isOpen_Ioo hU he hi eO7 hx jG j4 kq qO
end PoincareMT.nF
end
section
open Set
open scoped ContDiff Topology
namespace PoincareMT.nF
theorem gxG
    {T E F : Type*} [Qf T] [Qh ℝ T]
    [Qf E] [Qh ℝ E]
    [Qf F] [Qh ℝ F]
    {J : Set T} {U : Set E} {f : T × E → F}
    (hJ : Qq ℝ J) (hU : IsOpen U)
    (hf : Qj ℝ ∞ f (J ×ˢ U)) (m : ℕ) :
    Qm (fun z : T × E => iteratedFDeriv ℝ m (fun x => f (z.1, x)) z.2)
      (J ×ˢ U) := by
  let L := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := F) (fun _ : Fin m => ContinuousLinearMap.inr ℝ T E)
  have nQ := hf.continuousOn_iteratedFDerivWithin (m := m)
    (by exact_mod_cast le_top) (hJ.prod hU.uniqueDiffOn)
  apply (L.continuous.comp_continuousOn nQ).congr
  intro z hz
  exact idQ hJ hU hf hz.1 hz.2
    (by exact_mod_cast le_top)
theorem u8c
    {T E F : Type*} [Qf T] [Qh ℝ T]
    [Qf E] [Qh ℝ E]
    [Qf F] [Qh ℝ F]
    {J : Set T} {U : Set E} {f : T × E → F}
    (hJ : Qq ℝ J) (hU : IsOpen U)
    (hf : Qj ℝ ∞ f (J ×ˢ U)) (m : ℕ) {x : E} (hx : x ∈ U) :
    Qm (fun t => iteratedFDeriv ℝ m (fun y => f (t, y)) x) J :=
  (gxG hJ hU hf m).comp
    (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht, hx⟩)
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT.nF
theorem u7T
    (n : ℕ) {K δ v V : ℝ} (hn : 1 ≤ n) (hK : 0 ≤ K)
    (hδ : 0 < δ) (hv : 0 < v) (hV : 0 ≤ V) :
    ∃ R ρ : ℝ, ∃ N : ℕ, 0 < ρ ∧ 2 * ρ < R ∧ R < δ ∧
      ∀ (M : Type u) [Qb M] [Qp M] [Qv M]
        [T3Space M] [SecondCountableTopology M] [PreconnectedSpace M]
        [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
        (g : RiemannianMetric n M) (D : aO g) (p : M)
        (r S : ℝ), 0 < r → r + 2 * δ ≤ S →
        Ql (closure (g.ball p S)) →
        (∀ x ∈ g.ball p S, D.iQ x ≤ K) →
        (∀ q ∈ g.ball p r, ENNReal.ofReal v ≤ g.e6 (g.ball q δ)) →
        g.e6 (g.ball p S) ≤ ENNReal.ofReal V →
        Nonempty (axo (fun _ => g) p (-1) 1 r R ρ (1 / 4) (9 / 4) N) := by
  let R := RiemannianMetric.bz2 n K δ v
  have hR : 0 < R := RiemannianMetric.dyU n K hδ v
  have hRδ : R < δ := RiemannianMetric.dOe n K hδ v
  obtain ⟨ρ, hρ, hρR, cQ⟩ :=
    RiemannianMetric.fa7 hR K
  let w := RiemannianMetric.cza n K δ v ((ρ / 4) / 2)
  have hw : 0 < w :=
    RiemannianMetric.jnC hn hK hδ hv (by positivity)
  refine ⟨R, ρ, ⌈V / w⌉₊ + 1, hρ, hρR, hRδ, ?_⟩
  intro M _ _ _ _ _ _ _ _ g D p r S hr aby hcompact kq hvol j4
  have hI7 (q : M) (hq : q ∈ g.ball p r) :
      ENNReal.ofReal w ≤ g.e6 (g.ball q ((ρ / 4) / 2)) := by
    have hsub := idK g hr.le
      (by positivity : 0 ≤ 2 * δ) hq aby
    exact (g.gqm D q
      hn hK hδ hv (hcompact.of_isClosed_subset isClosed_closure (closure_mono hsub))
      (fun x hx => kq x (hsub hx)) (hvol q hq) (by positivity)
      (by linarith : (ρ / 4) / 2 ≤ δ)).2
  have hcover := u7U g p hr
    (by positivity : 0 < ρ / 4) (by linarith : r + (ρ / 4) / 2 ≤ S)
    hw hV j4 hI7
  exact u7V g p hr hρ hρR hcover
    (llu g D p hn hK hδ hv hr aby
      rfl hρR cQ hcompact kq hvol)
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.nF
variable {n : ℕ} {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
def baB (g : RiemannianMetric n M) (δ : ℝ) : Set M :=
  {p | ∀ r : ℝ, r < δ → Ql (closure (g.ball p r))}
def aYY (g : RiemannianMetric n M) (p : M) (δ : ℝ) : Set M :=
  connectedComponentIn (baB g δ) p
theorem gxN (g : RiemannianMetric n M) :
    Antitone (baB g) := by
  intro δ ε hδε p hp r hr
  exact hp r (hr.trans_le hδε)
theorem gxL (g : RiemannianMetric n M) (p : M) :
    Antitone (aYY g p) := by
  intro δ ε hδε
  exact connectedComponentIn_mono p (gxN g hδε)
theorem jBq (g : RiemannianMetric n M) (p : M) (δ : ℝ) :
    aYY g p δ ⊆ baB g δ :=
  connectedComponentIn_subset _ _
theorem oPz (g : RiemannianMetric n M) {p : M} {δ : ℝ}
    (hp : p ∈ baB g δ) : p ∈ aYY g p δ :=
  mem_connectedComponentIn hp
theorem oPA (g : RiemannianMetric n M) (p : M) (δ : ℝ) :
    IsPreconnected (aYY g p δ) :=
  isPreconnected_connectedComponentIn
private theorem u9a (g : RiemannianMetric n M)
    (p : M) {r : ℝ} (hr : r ≤ 0) : g.ball p r = ∅ := by
  ext x
  simp [RiemannianMetric.ball, ENNReal.ofReal_eq_zero.mpr hr]
theorem u9b (g : RiemannianMetric n M)
    {p q : M} {δ a : ℝ} (hp : p ∈ baB g δ) (ha : 0 ≤ a)
    (hq : q ∈ g.ball p a) : q ∈ baB g (δ - a) := by
  intro r hr
  by_cases hr0 : r ≤ 0
  · rw [u9a g q hr0, closure_empty]
    exact isCompact_empty
  · have hrpos : 0 < r := lt_of_not_ge hr0
    have hsub := idK g ha hrpos.le hq
      (le_refl (a + r))
    exact (hp (a + r) (by linarith)).of_isClosed_subset isClosed_closure
      (closure_mono hsub)
theorem jBp (g : RiemannianMetric n M)
    {p q : M} {δ ε a : ℝ} (hq : q ∈ aYY g p δ)
    (ha : 0 < a) (aby : a + ε ≤ δ) :
    g.ball q a ⊆ aYY g p ε := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hqε : q ∈ aYY g p ε :=
    gxL g p (by linarith) hq
  have aV6 : q ∈ g.ball q a := by
    change g.edist q q < ENNReal.ofReal a
    rw [show g.edist q q = 0 from Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr ha
  have hreg : g.ball q a ⊆ baB g ε := by
    intro x hx
    apply gxN g (show ε ≤ δ - a by linarith)
    exact u9b g (jBq g p δ hq) ha.le hx
  have hsub := (g.isPreconnected_ball q a).subset_connectedComponentIn aV6 hreg
  have heq := connectedComponentIn_eq hqε
  change g.ball q a ⊆ connectedComponentIn (baB g ε) p
  rw [heq]
  exact hsub
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
universe u v
namespace PoincareMT.nF
set_option maxHeartbeats 800000 in
theorem u8L
    {n : ℕ} {Q : Type v} {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    [Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
    (e : ∀ k, ball (0 : EuclideanSpace ℝ (Fin n)) 1 → M k)
    (q : ball (0 : EuclideanSpace ℝ (Fin n)) 1 → Q) (F : ∀ k, Q → M k)
    {L : ℝ≥0} (he : ∀ k, LipschitzWith L (e k))
    {c : ℝ} (hc : 0 < c)
    (jG : ∀ k x y, c * dist x y ≤ dist (e k x) (e k y))
    (hopen : ∀ k, Topology.IsOpenEmbedding (e k))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth :
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n))
          (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        isOpen_ball.isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k))
    (akM : ∀ C, IsCompact C → TendstoUniformlyOn
      (fun k x => dist (F k (q x)) (e k x)) (fun _ => 0) atTop C)
    (bbI : ∀ᶠ k in atTop, ContMDiffOn (𝓡 n) (𝓡 n) ∞
      (adN.aeT (fun _ : ℕ => ball 0 1)
        (fun _ => isOpen_ball) (i := 0) (F k ∘ q)) (closedBall 0 (3 / 4)))
    (nQ : ∀ m, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m
      (adN.azr (fun _ : ℕ => ball 0 1)
        (fun _ => isOpen_ball) (i := 0) (j := 0)
          (fun x => Function.invFun (e k) (F k (q x)))))
      (iteratedFDeriv ℝ m id) atTop (closedBall 0 (1 / 2)))
    (A : Set Q)
    (hA : q '' {x : ball (0 : EuclideanSpace ℝ (Fin n)) 1 |
      x.val ∈ closedBall 0 (1 / 2)} ⊆ A) :
    ∀ᶠ k in atTop, e k '' {x : ball (0 : EuclideanSpace ℝ (Fin n)) 1 |
      x.val ∈ closedBall 0 (1 / 4)} ⊆ F k '' A := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let U : ℕ → Set E := fun _ => ball 0 1
  let : LocallyCompactSpace (ball (0 : E) 1) := isOpen_ball.locallyCompactSpace
  let C : Set (ball (0 : E) 1) := {x | x.val ∈ closedBall 0 (3 / 4)}
  have hCU : closedBall (0 : E) (3 / 4) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  have hC : IsCompact C := by
    apply isOpen_ball.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
      (isCompact_closedBall 0 (3 / 4))
    intro x hx
    exact ⟨⟨x, hCU hx⟩, rfl⟩
  have hreach := adN.llR
    he hc jG hopen hconn hC (akM C hC)
  let a : ℕ → E → E := fun k => adN.azr U
    (fun _ => isOpen_ball) (i := 0) (j := 0)
      (fun x => Function.invFun (e k) (F k (q x)))
  have hdiff : ∀ᶠ k in atTop, ∀ x ∈ closedBall (0 : E) (1 / 2),
      DifferentiableAt ℝ (a k) x := by
    filter_upwards [bbI, hreach] with k hk hr x hx
    have hxB : x ∈ ball (0 : E) (3 / 4) :=
      closedBall_subset_ball (by norm_num) hx
    have hxU : x ∈ ball (0 : E) 1 := hCU (ball_subset_closedBall hxB)
    let xp : Piece U 0 := ⟨x, hxU⟩
    have fNV : xp ∈ C := by
      change x ∈ closedBall (0 : E) (3 / 4)
      exact mem_closedBall.mpr (mem_ball.mp hxB).le
    have hxr : adN.aeT U (fun _ => isOpen_ball)
        (i := 0) (F k ∘ q) x ∈ range (e k) := by
      have heval : adN.aeT U (fun _ => isOpen_ball)
          (i := 0) (F k ∘ q) x = F k (q xp) :=
        adN.a6H U (fun _ => isOpen_ball)
          (i := 0) (F k ∘ q) xp
      rw [heval]
      exact hr xp fNV
    have yA : ContDiffAt ℝ ∞
        (fun y : E => (Function.invFun (e k)
          (adN.aeT U (fun _ => isOpen_ball)
            (i := 0) (F k ∘ q) y)).val) x :=
      adN.jBn (n := n) U (fun _ => isOpen_ball)
        (M := M k) (i := 0) (e := e k)
        (hsmooth k) (hopen k).injective (hopen k).isOpen_range
        (f := adN.aeT U (fun _ => isOpen_ball)
          (i := 0) (F k ∘ q)) (x := x)
        (hk.contMDiffAt (closedBall_mem_nhds_of_mem hxB)) hxr
    change DifferentiableAt ℝ
      (fun y : E => (Function.invFun (e k)
        (adN.aeT U (fun _ => isOpen_ball)
          (i := 0) (F k ∘ q) y)).val) x
    exact yA.differentiableAt (by simp)
  have hvalue : TendstoUniformlyOn a id atTop (closedBall (0 : E) (1 / 2)) := by
    have hj : TendstoUniformlyOn (fun k => iteratedFDeriv ℝ 0 (a k))
        (iteratedFDeriv ℝ 0 id) atTop (closedBall (0 : E) (1 / 2)) := nQ 0
    have hv := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → E)).comp_tendstoUniformlyOn hj
    change TendstoUniformlyOn a id atTop (closedBall (0 : E) (1 / 2)) at hv
    exact hv
  have hzero : Tendsto (fun k => a k 0) atTop (𝓝 (0 : E)) := by
    simpa only [id_eq] using hvalue.tendsto_at (by simp)
  have hderiv : TendstoUniformlyOn (fun k x => fderiv ℝ (a k) x)
      (fun _ => ContinuousLinearMap.id ℝ E) atTop (closedBall 0 (1 / 2)) := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply, fderiv_id] using
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → E)).comp_tendstoUniformlyOn
          (dj5 0 (nQ 1))
  have hdiff' : ∀ᶠ k in atTop, ∀ x ∈ closedBall (0 : E) (2 / 4),
      DifferentiableAt ℝ (a k) x := by convert hdiff using 1; norm_num
  have hderiv' : TendstoUniformlyOn (fun k x => fderiv ℝ (a k) x)
      (fun _ => ContinuousLinearMap.id ℝ E) atTop (closedBall 0 (2 / 4)) := by
    convert hderiv using 1
    norm_num
  have lP : ∀ᶠ k in atTop, closedBall (0 : E) (1 / 4) ⊆
      a k '' closedBall 0 (1 / 2) := by
    convert u8M a (ρ := 2) (by norm_num)
      hdiff' hzero hderiv' using 1
    norm_num
  filter_upwards [lP, hreach] with k hk hr y hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨x, hx, hax⟩ := hk hz
  have hxC : x ∈ closedBall (0 : E) (3 / 4) :=
    closedBall_subset_closedBall (by norm_num) hx
  let xp : ball (0 : E) 1 := ⟨x, hCU hxC⟩
  have fNV : xp ∈ C := by
    change x ∈ closedBall (0 : E) (3 / 4)
    exact hxC
  have hinv : Function.invFun (e k) (F k (q xp)) = z := by
    apply Subtype.ext
    have heval : a k (xp : E) = (Function.invFun (e k) (F k (q xp))).val :=
      adN.dBD U (fun _ => isOpen_ball)
        (i := 0) (j := 0) (fun y => Function.invFun (e k) (F k (q y))) xp
    exact heval.symm.trans hax
  refine ⟨q xp, hA ⟨xp, hx, rfl⟩, ?_⟩
  have hid := Function.invFun_eq (hr xp fNV)
  rw [hinv] at hid
  exact hid.symm
theorem u8x
    {n : ℕ} [Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
    (O : avO (fun _ : ℕ => ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hO : buN (fun _ : ℕ => ball 0 1) (fun _ => isOpen_ball) O)
    {V : ℕ → Set (Quotient O.setoid)}
    (hV : ∀ k, IsOpen (V k)) (hVmono : Monotone V) (bV6 : (⋃ k, V k) = univ)
    {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    (F : ∀ k, Quotient O.setoid → M k)
    (hF :
      letI := atE (fun _ : ℕ => ball 0 1) (fun _ => isOpen_ball) O
      ∀ k, IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (F k) (V k))
    (e : ∀ k, ball (0 : EuclideanSpace ℝ (Fin n)) 1 → M k)
    {i : ℕ} {L : ℝ≥0} (he : ∀ k, LipschitzWith L (e k))
    {c : ℝ} (hc : 0 < c)
    (jG : ∀ k x y, c * dist x y ≤ dist (e k x) (e k y))
    (hopen : ∀ k, Topology.IsOpenEmbedding (e k))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth :
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n))
          (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        isOpen_ball.isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k))
    (akM : ∀ C, IsCompact C → TendstoUniformlyOn
      (fun k x => dist (F k (O.include i x)) (e k x)) (fun _ => 0) atTop C)
    (nQ : ∀ m K, IsCompact K → K ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m
        (adN.azr (fun _ : ℕ => ball 0 1)
          (fun _ => isOpen_ball) (i := i) (j := i)
            (fun x => Function.invFun (e k) (F k (O.include i x)))))
        (iteratedFDeriv ℝ m id) atTop K)
    (j : ℕ)
    (adr : O.include i '' {x : ball (0 : EuclideanSpace ℝ (Fin n)) 1 |
      x.val ∈ closedBall 0 (1 / 2)} ⊆ V j) :
    ∀ᶠ k in atTop, e k '' {x : ball (0 : EuclideanSpace ℝ (Fin n)) 1 |
      x.val ∈ closedBall 0 (1 / 4)} ⊆ F k '' V j := by
  apply u8L e (O.include i) F he hc jG hopen
    hconn hsmooth akM ?_ ?_ (V j) adr
  · exact adN.llS
      (fun _ : ℕ => ball 0 1) (fun _ => isOpen_ball) O hO hV hVmono bV6 F hF i
      (isCompact_closedBall 0 (3 / 4)) (closedBall_subset_ball (by norm_num))
  · intro m
    exact nQ m _ (isCompact_closedBall 0 (1 / 2))
      (closedBall_subset_ball (by norm_num))
end PoincareMT.nF
end
section
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qp M] [Qv M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem ve1 (N : nJ g) {a b : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹) :
    ∃ W : Set M, IsOpen W ∧ N.vQ ⊆ W ∧
      N.j9.cO '' (univ ×ˢ Icc a b) ⊆ W ∧
      Ql (closure W) ∧ closure W ⊆ N.carrier := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin 3)) M
  have hc := N.j9.cIn
    (by simpa only [N.afa] using ha)
    (by simpa only [N.afa] using hb)
  have abC := N.j9.ctQ
    (by simpa only [N.afa] using ha)
    (by simpa only [N.afa] using hb)
  have lP : N.vQ ⊆ N.carrier := by
    rw [N.al8]
    exact sdiff_subset
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between
    (N.aCB.union hc) N.rO
    (union_subset lP (abC.trans N.aoh))
  have hcl : closure (interior L) ⊆ L := hL.isClosed.closure_interior_subset
  exact ⟨interior L, isOpen_interior,
    (subset_union_left.trans hKL), (subset_union_right.trans hKL),
    hL.of_isClosed_subset isClosed_closure hcl, hcl.trans hLV⟩
end PoincareMT.nJ
end
section
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qp M] [Qv M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
omit [T2Space M] in
theorem gyk (N : nJ g) :
    Disjoint N.aa4 N.j9.carrier := by
  apply disjoint_left.mpr
  intro x hxS hxE
  have hxf : x ∈ frontier N.j9.carrier :=
    (N.a87 ▸ hxS).2
  exact hxf.2 (N.j9.rO.interior_eq.symm ▸ hxE)
omit [T2Space M] in
theorem ln8 (N : nJ g) :
    N.aa4 ⊆ N.vQ := by
  intro x hx
  rw [N.al8]
  exact ⟨N.aoY hx, fun he => disjoint_left.mp N.gyk hx he⟩
theorem oSb (N : nJ g) {c : ℝ}
    (hc : -N.epsilon⁻¹ < c) :
    N.aa4 ⊆ closure (N.j9.region (-N.epsilon⁻¹) c) := by
  have oQ : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have emN : -N.epsilon⁻¹ / 2 < N.j9.epsilon⁻¹ := by
    rw [N.afa]
    linarith
  by_cases hdc : -N.epsilon⁻¹ / 2 ≤ c
  · apply N.aUy.trans (closure_mono ?_)
    intro x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans_le hdc⟩
  · let T : Set M := N.j9.cO ''
      (univ ×ˢ Icc c (-N.epsilon⁻¹ / 2))
    have ctR : Ql T :=
      N.j9.cIn
        (by simpa only [N.afa] using hc) emN
    have dbj : T ⊆ N.j9.carrier :=
      N.j9.ctQ
        (by simpa only [N.afa] using hc) emN
    have hsplit : N.j9.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆
        N.j9.region (-N.epsilon⁻¹) c ∪ T := by
      intro x hx
      by_cases hxc : (N.j9.dD x).2 < c
      · exact Or.inl ⟨hx.1, hx.2.1, hxc⟩
      · exact Or.inr ⟨N.j9.dD x,
          ⟨mem_univ _, le_of_not_gt hxc, hx.2.2.le⟩,
          N.j9.aif hx.1⟩
    intro x hxS
    have hx := closure_mono hsplit (N.aUy hxS)
    rw [closure_union, ctR.isClosed.closure_eq] at hx
    rcases hx with hx | hx
    · exact hx
    · exact False.elim (disjoint_left.mp N.gyk hxS (dbj hx))
end PoincareMT.nJ
end
section
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem dRx (N : d9 g) {a b : ℝ}
    (ha : -N.epsilon⁻¹ ≤ a) (hb : b ≤ N.epsilon⁻¹) :
    IsPreconnected (N.region a b) := by
  have hs : IsConnected (Metric.sphere (0 : Qa ℝ (Fin 3)) 1) :=
    isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ (by norm_num)
  let : Qr aZ := Subtype.connectedSpace hs
  rw [N.oSd ha hb]
  apply (isPreconnected_univ.prod isPreconnected_Ioo).image
  apply N.acz.continuousOn.mono
  intro z hz
  exact ⟨mem_univ _, ha.trans_lt hz.2.1, hz.2.2.trans_le hb⟩
theorem bqW (N : d9 g) {x : M} (hx : x ∈ N.carrier) :
    x ∈ N.lK ↔ (N.dD x).2 = 0 := by
  rw [N.amF]
  constructor
  · rintro ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
    have hs0 : s = 0 := hs
    subst s
    have hpos : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
    exact congrArg Prod.snd
      (N.b1l (q, 0) ⟨neg_neg_of_pos hpos, hpos⟩)
  · intro hzero
    exact ⟨N.dD x, ⟨mem_univ _, hzero⟩,
      N.aif hx⟩
theorem etg (N : d9 g) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) : N.lK ⊆ N.region a b := by
  intro x hx
  have hxC := N.abQ hx
  have hzero := (N.bqW hxC).mp hx
  exact ⟨hxC, by simpa only [hzero] using And.intro ha hb⟩
theorem veZ (N : d9 g) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) :
    N.region a b = N.region a 0 ∪ N.lK ∪ N.region 0 b := by
  ext x
  constructor
  · intro hx
    rcases lt_trichotomy (N.dD x).2 0 with hneg | hzero | hpos
    · exact Or.inl (Or.inl ⟨hx.1, hx.2.1, hneg⟩)
    · exact Or.inl (Or.inr ((N.bqW hx.1).mpr hzero))
    · exact Or.inr ⟨hx.1, hpos, hx.2.2⟩
  · rintro ((hx | hx) | hx)
    · exact ⟨hx.1, hx.2.1, hx.2.2.trans hb⟩
    · exact N.etg ha hb hx
    · exact ⟨hx.1, ha.trans hx.2.1, hx.2.2⟩
theorem veT (N : d9 g) {U : Set M}
    (hU : IsOpen U) (hS : N.lK ⊆ U) :
    ∃ a b : ℝ, -N.epsilon⁻¹ < a ∧ a < 0 ∧ 0 < b ∧ b < N.epsilon⁻¹ ∧
      N.region a b ⊆ U := by
  have hpos : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  let O : Set (aZ × ℝ) :=
    (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ∩ N.cO ⁻¹' U
  have hO : IsOpen O := N.acz.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod isOpen_Ioo) hU
  have hSO : (univ : Set aZ) ×ˢ ({0} : Set ℝ) ⊆ O := by
    intro z hz
    have hz0 : z.2 = 0 := hz.2
    refine ⟨⟨mem_univ _, ?_⟩, hS ?_⟩
    · rw [hz0]
      exact ⟨neg_neg_of_pos hpos, hpos⟩
    · rw [N.amF]
      exact mem_image_of_mem _ hz
  obtain ⟨s, t, _, ht, hst, hzt, hprod⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hO hSO
  have cGG : t ∩ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem (ht.mem_nhds (hzt rfl))
      (Ioo_mem_nhds (neg_neg_of_pos hpos) hpos)
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp cGG
  have ha : a / 2 ∈ Ioo a b := ⟨by linarith [hab.1], by linarith [hab.1, hab.2]⟩
  have hb : b / 2 ∈ Ioo a b := ⟨by linarith [hab.1, hab.2], by linarith [hab.2]⟩
  refine ⟨a / 2, b / 2, (hsub ha).2.1, by linarith [hab.1],
    by linarith [hab.2], (hsub hb).2.2, ?_⟩
  intro x hx
  have hz : N.dD x ∈ O := hprod
    ⟨hst (mem_univ _), (hsub ⟨ha.1.trans hx.2.1, hx.2.2.trans hb.2⟩).1⟩
  simpa only [mem_preimage, N.aif hx.1] using hz.2
end PoincareMT.d9
end
section
open scoped Manifold ContDiff Bundle BigOperators InnerProductSpace
namespace PoincareMT.Proofs.nF.aUz
local instance : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
private theorem oSp
    (v x h : Qa ℝ (Fin 3)) :
    fderiv ℝ (stereoInvFunAux v) x h =
      (‖x‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • h + (2 * inner ℝ x h) • v) +
      (-((‖x‖ ^ 2 + 4) ^ 2)⁻¹ * (2 * inner ℝ x h)) •
        ((4 : ℝ) • x + (‖x‖ ^ 2 - 4) • v) := by
  have hd : ‖x‖ ^ 2 + 4 ≠ 0 := by positivity
  have hsq : HasFDerivAt (fun y : Qa ℝ (Fin 3) => ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    simpa only [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hden := (hasFDerivAt_inv hd).comp x (hsq.add_const 4)
  have hnum := ((hasFDerivAt_id x).const_smul (4 : ℝ)).add
    ((hsq.sub_const 4).smul_const v)
  have heq := congrArg (fun L : Qa ℝ (Fin 3) →L[ℝ]
      Qa ℝ (Fin 3) => L h) (hden.smul hnum).fderiv
  change fderiv ℝ (stereoInvFunAux v) x h =
    (‖x‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • h + (2 * inner ℝ x h) • v) +
      ((2 * inner ℝ x h) * -((‖x‖ ^ 2 + 4) ^ 2)⁻¹) •
        ((4 : ℝ) • x + (‖x‖ ^ 2 - 4) • v) at heq
  simpa only [mul_comm] using heq
private theorem vfz
    (v x h k : Qa ℝ (Fin 3))
    (hv : ‖v‖ = 1) (hx : inner ℝ v x = 0)
    (hh : inner ℝ v h = 0) (hk : inner ℝ v k = 0) :
    inner ℝ (fderiv ℝ (stereoInvFunAux v) x h)
      (fderiv ℝ (stereoInvFunAux v) x k) =
      (16 / (‖x‖ ^ 2 + 4) ^ 2) * inner ℝ h k := by
  have hd : ‖x‖ ^ 2 + 4 ≠ 0 := by positivity
  have hx' : inner ℝ x v = 0 := by rw [real_inner_comm, hx]
  have hh' : inner ℝ h v = 0 := by rw [real_inner_comm, hh]
  rw [oSp, oSp]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hx, hx', hh', hk, real_inner_self_eq_norm_sq,
    hv, one_pow, mul_zero, add_zero, zero_add]
  rw [real_inner_comm h x]
  field_simp [hd]
  ring
noncomputable def bkL (x : Qa ℝ (Fin 2)) : ℝ :=
  16 / (‖x‖ ^ 2 + 4) ^ 2
theorem oSq (x : Qa ℝ (Fin 2)) :
    0 < bkL x := by
  unfold bkL
  positivity
theorem jCG (q : aZ)
    (x v w : EuclideanSpace ℝ (Fin 2)) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
    inner ℝ
      (mfderiv (𝓡 2) (𝓡 3) (fun y : aZ => y.1) (c.symm x)
        (mfderiv (𝓡 2) (𝓡 2) c.symm x v))
      (mfderiv (𝓡 2) (𝓡 3) (fun y : aZ => y.1) (c.symm x)
        (mfderiv (𝓡 2) (𝓡 2) c.symm x w)) =
      bkL x * inner ℝ v w := by
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-q))).repr
  let A := (ℝ ∙ (↑(-q) : EuclideanSpace ℝ (Fin 3)))ᗮ.subtypeL.comp
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hderiv : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) => (c.symm y).1)
      ((fderiv ℝ (stereoInvFunAux (↑(-q) : EuclideanSpace ℝ (Fin 3))) (A x)).comp A)
      x :=
    ((contDiff_stereoInvFunAux (v := (↑(-q) : EuclideanSpace ℝ (Fin 3)))
      (m := ∞)).differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
        A.hasFDerivAt
  have htarget : x ∈ c.target := by
    change x ∈ (stereographic' 2 (-q)).target
    rw [stereographic'_target]
    exact Set.mem_univ x
  have hsymm : MDifferentiableAt (𝓡 2) (𝓡 2) c.symm x :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ q) htarget
  have hcoe : MDifferentiableAt (𝓡 2) (𝓡 3)
      (fun y : aZ => y.1) (c.symm x) :=
    (contMDiff_coe_sphere (c.symm x)).mdifferentiableAt one_ne_zero
  have hcomp :
      (mfderiv (𝓡 2) (𝓡 3) (fun y : aZ => y.1) (c.symm x)).comp
        (mfderiv (𝓡 2) (𝓡 2) c.symm x) =
      (fderiv ℝ (stereoInvFunAux (↑(-q) : EuclideanSpace ℝ (Fin 3))) (A x)).comp A := by
    rw [← mfderiv_comp x hcoe hsymm, mfderiv_eq_fderiv]
    exact hderiv.fderiv
  change inner ℝ
    (((mfderiv (𝓡 2) (𝓡 3) (fun y : aZ => y.1) (c.symm x)).comp
      (mfderiv (𝓡 2) (𝓡 2) c.symm x)) v)
    (((mfderiv (𝓡 2) (𝓡 3) (fun y : aZ => y.1) (c.symm x)).comp
      (mfderiv (𝓡 2) (𝓡 2) c.symm x)) w) = _
  rw [hcomp]
  have horth (y : EuclideanSpace ℝ (Fin 2)) :
      inner ℝ (↑(-q) : EuclideanSpace ℝ (Fin 3)) (A y) = 0 := by
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (U.symm y).2
  have hnorm (y : EuclideanSpace ℝ (Fin 2)) : ‖A y‖ = ‖y‖ := U.symm.norm_map y
  have hinner : inner ℝ (A v) (A w) = inner ℝ v w := U.symm.inner_map_map v w
  change inner ℝ
    (fderiv ℝ (stereoInvFunAux (↑(-q) : EuclideanSpace ℝ (Fin 3))) (A x) (A v))
    (fderiv ℝ (stereoInvFunAux (↑(-q) : EuclideanSpace ℝ (Fin 3))) (A x) (A w)) = _
  simpa only [hnorm, hinner, bkL] using
    vfz (↑(-q)) (A x) (A v) (A w)
      (norm_eq_of_mem_sphere (-q)) (horth x) (horth v) (horth w)
theorem fOv (u : ℝ) (q : aZ)
    (p : n6) :
    ab6 u (chartAt (Qa ℝ (Fin 2)) q) p =
      Matrix.diagonal ![2 * (1-u) * bkL p.1,
        2 * (1-u) * bkL p.1, 1] := by
  ext a b
  dsimp [ab6, vh, ada]
  rw [jCG]
  fin_cases a <;> fin_cases b <;>
    simp [oK, Matrix.diagonal, EuclideanSpace.inner_single_left]
end PoincareMT.Proofs.nF.aUz
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.Proofs.nF.aUz
noncomputable def cAN (u : ℝ) {r : ℕ} (a : Fin r → Fin 3) : ℝ :=
  ∏ i : Fin r, (a6L u (a i))⁻¹
theorem ePD {u : ℝ} (hu : u < 1) {r : ℕ}
    (a : Fin r → Fin 3) : 0 < cAN u a := by
  apply Finset.prod_pos
  intro i _
  exact inv_pos.mpr (jCE hu (a i))
theorem fOx {u : ℝ} (hu : u < 1)
    (z : e8) {r : ℕ} (T : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt (Qa ℝ (Fin 2)) z.1)
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) T =
      ∑ a : Fin r → Fin 3, cAN u a * (T a) ^ 2 := by
  classical
  unfold akP
  rw [vfo hu]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · simp [Matrix.diagonal, cAN, pow_two, mul_assoc]
  · intro b _ hba
    have hab : ¬ ∀ i, a i = b i := by
      intro h
      exact hba (funext h).symm
    change (∏ i, if a i = b i then (a6L u (a i))⁻¹ else 0) *
      T a * T b = 0
    simp only [Fintype.prod_ite_zero, if_neg hab, zero_mul]
  · simp
theorem cl6 {u : ℝ} (hu : u < 1)
    (z : e8) {r : ℕ} (T : (Fin r → Fin 3) → ℝ) :
    0 ≤ akP u (chartAt (Qa ℝ (Fin 2)) z.1)
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) T := by
  rw [fOx hu]
  exact Finset.sum_nonneg fun a _ =>
    mul_nonneg (ePD hu a).le (sq_nonneg _)
theorem vfp {theta : ℝ} (lX : 0 < theta)
    (x y : ℝ) : x ^ 2 ≤ (1 + theta) * y ^ 2 +
      (1 + theta⁻¹) * (x - y) ^ 2 := by
  have hs := sq_nonneg (theta * y - (x - y))
  have hid : ((1 + theta) * y ^ 2 + (1 + theta⁻¹) * (x - y) ^ 2) * theta -
      x ^ 2 * theta = (theta * y - (x - y)) ^ 2 := by
    field_simp [ne_of_gt lX]
    ring
  exact (mul_le_mul_iff_right₀ lX).mp (by nlinarith [hs, hid])
theorem vfq {u : ℝ} (hu : u < 1)
    (z : e8) {r : ℕ} (T S : (Fin r → Fin 3) → ℝ)
    {theta : ℝ} (lX : 0 < theta) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) z.1
    let p : n6 := (c z.1, z.2)
    akP u c p T ≤
      (1 + theta) * akP u c p S +
      (1 + theta⁻¹) * akP u c p (fun a => T a - S a) := by
  dsimp only
  simp only [fOx hu]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have h := mul_le_mul_of_nonneg_left
    (vfp lX (T a) (S a))
    (ePD hu a).le
  nlinarith [h]
theorem dbl {u : ℝ} (hu : u < 1)
    (B : abl) {m n : ℕ} (hmn : m ≤ n)
    (z : e8) :
    ah1 u B m z ≤ ah1 u B n z := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hmn 1))
  intro k _ _
  exact cl6 hu z _
noncomputable def fOy (u : ℝ) (B C : abl)
    (order : ℕ) (z : e8) : ℝ :=
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let p : n6 := (c z.1, z.2)
  ∑ k ∈ Finset.range (order + 1), akP u c p
    (fun a => abt u c B k p a -
      abt u c C k p a)
theorem vfr {u : ℝ} (hu : u < 1)
    (B C : abl) (order : ℕ) (z : e8)
    {theta : ℝ} (lX : 0 < theta) :
    ah1 u B order z ≤
      (1 + theta) * ah1 u C order z +
      (1 + theta⁻¹) * fOy u B C order z := by
  unfold ah1 fOy
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  exact vfq hu z _ _ lX
end PoincareMT.Proofs.nF.aUz
end
section
universe u
namespace PoincareMT
open Filter
open scoped _root_.Topology
theorem dnj.vfM
    {F : uO.{u}}
    (h : dnj F)
    {eta B Q t : ℝ} (jh : 0 < eta) (hB : 0 ≤ B)
    (hQ : Real.exp (3 + (B + 1) / (2 * eta)) / eta ≤ Q)
    (ht : t ∈ F.interval) (x : (F.slice t).carrier)
    (hscalar : F.scalar ⟨t, x⟩ ≤ B * Q) :
    (F.connection t).agn x < eta * Q := by
  exact Real.oRH jh hB hQ hscalar (h t ht x).2
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Poincare.Geometry.avP.Operator
open scoped Manifold ContDiff Bundle BigOperators Matrix
namespace PoincareMT.nF
private theorem oSu (f A : Fin 3 → Fin 3 → ℝ)
    (hf : ∀ i j, f i j = -f j i) (hA : ∀ i j, A i j = -A j i) :
    (∑ i, ∑ j, f i j * A i j) =
      2 * ∑ a, f (aFG a) (aFH a) * A (aFG a) (aFH a) := by
  have hdiag (i) : f i i = 0 := by linarith [hf i i]
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Fin.succ_one_eq_two, hdiag, zero_mul,
    zero_add, add_zero, aFG, aFH, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Finset.sum_const, Finset.card_singleton, one_smul]
  rw [hf 1 0, hf 0 2, hf 2 1, hA 1 0, hA 0 2, hA 2 1]
  ring
theorem vfN
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (A : Fin 3 → Fin 3 → ℝ) (hA : ∀ i j, A i j = -A j i) :
    let w : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun i => A (aFG i) (aFH i))
    (∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * R i j k l) =
      4 * inner ℝ w (bBQ R w) := by
  let w : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun i => A (aFG i) (aFH i))
  have kHX (i j) := oSu (R i j) A (hlast i j) hA
  have g7g (a) := oSu
    (fun i j => R i j (aFG a) (aFH a)) A
    (fun i j => fO i j (aFG a) (aFH a)) hA
  calc
    (∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * R i j k l) =
        ∑ i, ∑ j, A i j * (∑ k, ∑ l, R i j k l * A k l) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = 2 * ∑ a, (∑ i, ∑ j, R i j (aFG a) (aFH a) * A i j) *
        A (aFG a) (aFH a) := by
      simp_rw [kHX]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      ring
    _ = 4 * inner ℝ w (bBQ R w) := by
      simp_rw [g7g]
      rw [jfr]
      simp only [dotProduct, Matrix.mulVec, bxm, w,
        Fin.sum_univ_succ, Fin.sum_univ_zero]
      ring
end PoincareMT.nF
universe u
namespace PoincareMT.aO
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem lol
    (D : aO g) (hD : D.adt) (x : M)
    (hsec : ∀ u v : Qd (𝓡 3) x, 0 ≤ D.jW x u v u v) :
    D.aaO x := by
  classical
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qd (𝓡 3) x) = 3 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 3)), finrank_euclideanSpace]
    simp
  let e := finCongr hdim
  let b := (g.orthonormalBasis x).reindex e
  have hpair : afl g x (b 0) (b 1) := by
    change inner ℝ (b 0) (b 0) = 1 ∧ inner ℝ (b 1) (b 1) = 1 ∧
      inner ℝ (b 0) (b 1) = 0
    norm_num [b.inner_eq_ite]
  have asM : 0 ≤ D.a1j x := by
    apply le_csInf
      (show {k : ℝ | ∃ u v : TangentSpace (𝓡 3) x,
        afl g x u v ∧ k = D.jW x u v u v}.Nonempty from
        ⟨_, b 0, b 1, hpair, rfl⟩)
    rintro _ ⟨u, v, _, rfl⟩
    exact hsec u v
  let R := fun i j k l => D.jW x (b i) (b j) (b k) (b l)
  have fO : ∀ i j k l, R i j k l = -R j i k l := by
    intro i j k l
    dsimp only [R]
    rw [(hD.2.2.2.1 x (b i) (b j) (b k) (b l)).2.1,
      (hD.2.2.2.1 x (b k) (b l) (b i) (b j)).1,
      (hD.2.2.2.1 x (b k) (b l) (b j) (b i)).2.1]
  have hlast : ∀ i j k l, R i j k l = -R i j l k :=
    fun i j k l => (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).1
  have hT := eHy R
    (fun i j k l => (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).2.1)
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have dnI : 0 ≤ hT.eigenvalues hn 2 := by
    rw [← D.jCI hD x b]
    exact asM
  have hpos (w : Qa ℝ (Fin 3)) : 0 ≤ inner ℝ w (bBQ R w) := by
    rw [Poincare.lom hT hn]
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (dnI.trans (hT.eigenvalues_antitone hn (by omega))) (sq_nonneg _)
  intro A hA
  let A' : Fin 3 → Fin 3 → ℝ := fun i j => A (e.symm i) (e.symm j)
  have hA' : ∀ i j, A' i j = -A' j i := fun i j => hA (e.symm i) (e.symm j)
  have eoQ : bVG D x A =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        A' i j * A' k l * R i j k l := by
    unfold bVG
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl
    intro l _
    simp only [A', R, b, OrthonormalBasis.reindex_apply]
  rw [eoQ]
  rw [nF.vfN R fO hlast A' hA']
  exact mul_nonneg (by norm_num) (hpos _)
end PoincareMT.aO
end
section
open Set Filter Function
open scoped Manifold ContDiff Topology
universe u v w
namespace Diffeomorph
variable {E : Type u} [Qf E] [Qh ℝ E]
  [CompleteSpace E]
  {H : Type v} [Qb H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {K : Type w} [Qb K] [Qe H K]
  [Qg I ∞ K]
theorem lmV
    (A : Diffeomorph I I K K ∞) (h : K × ℝ → ℝ)
    {a₀ a b b₀ : ℝ} (hleft : a₀ < a) (hab : a < b) (hright : b < b₀)
    (hh : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h
      (univ ×ˢ Ioo a₀ b₀))
    (bxO : ∀ q : K, ∀ s ∈ Ioo a₀ b₀,
      0 < deriv (fun r : ℝ => h (q, r)) s)
    (rho : ℝ → ℝ) (jD : ContDiff ℝ ∞ rho)
    (hrange : ∀ s : ℝ, rho s ∈ Ioo a₀ b₀)
    (hagree : EqOn rho id (Icc a b))
    (gxR : ∀ s : ℝ, deriv rho s ∈ Icc 0 1)
    (iet : ∀ s : ℝ, s ≤ a₀ → rho s = rho a₀)
    (ieu : ∀ s : ℝ, b₀ ≤ s → rho s = rho b₀) :
    let F : K × ℝ → ℝ := fun z => h (z.1, rho z.2) + z.2 - rho z.2
    let aMd : K → ℝ := fun q => h (q, rho a₀) - rho a₀
    let aJv : K → ℝ := fun q => h (q, rho b₀) - rho b₀
    let V : Set (K × ℝ) := {z |
      h (A.symm z.1, a) < z.2 ∧ z.2 < h (A.symm z.1, b)}
    ∃ D : Diffeomorph (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (K × ℝ) (K × ℝ) ∞,
      (∀ z : K × ℝ, D z = (A z.1, F z)) ∧
      (∀ z : K × ℝ,
        (D.symm z).1 = A.symm z.1 ∧ F (D.symm z) = z.2) ∧
      (∀ q : K, ∀ s : ℝ, 0 < deriv (fun r : ℝ => F (q, r)) s) ∧
      (∀ z : K × ℝ, z.2 ∈ Icc a b →
        D z = (A z.1, h z) ∧ D.symm (A z.1, h z) = z) ∧
      (∀ q : K, ∀ s : ℝ, s ≤ a₀ → D (q, s) = (A q, s + aMd q)) ∧
      (∀ q : K, ∀ s : ℝ, b₀ ≤ s → D (q, s) = (A q, s + aJv q)) ∧
      (∀ z : K × ℝ, z.2 ≤ a₀ + aMd (A.symm z.1) →
        D.symm z = (A.symm z.1, z.2 - aMd (A.symm z.1))) ∧
      (∀ z : K × ℝ, b₀ + aJv (A.symm z.1) ≤ z.2 →
        D.symm z = (A.symm z.1, z.2 - aJv (A.symm z.1))) ∧
      D '' (univ ×ˢ Ioo a b) = V ∧
      (∀ z ∈ V, (D.symm z).2 ∈ Ioo a b ∧ h (D.symm z) = z.2) ∧
      let T := D.toHomeomorph.toOpenPartialHomeomorph.restr (univ ×ˢ Ioo a b)
      T.source = univ ×ˢ Ioo a b ∧ T.target = V := by
  classical
  dsimp only
  let F : K × ℝ → ℝ := fun z => h (z.1, rho z.2) + z.2 - rho z.2
  let aMd : K → ℝ := fun q => h (q, rho a₀) - rho a₀
  let aJv : K → ℝ := fun q => h (q, rho b₀) - rho b₀
  let V : Set (K × ℝ) := {z |
    h (A.symm z.1, a) < z.2 ∧ z.2 < h (A.symm z.1, b)}
  have oRs : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : K × ℝ => rho z.2) :=
    jD.comp_contMDiff contMDiff_snd
  have bqd : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : K × ℝ => (z.1, rho z.2)) :=
    contMDiff_fst.prodMk oRs
  have vcR : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : K × ℝ => h (z.1, rho z.2)) :=
    hh.comp_contMDiff bqd (fun z => ⟨mem_univ _, hrange z.2⟩)
  have cyf : ContDiff ℝ ∞
      (fun x : ℝ × (ℝ × ℝ) => x.1 + x.2.1 - x.2.2) :=
    (contDiff_fst.add (contDiff_fst.comp contDiff_snd)).sub
      (contDiff_snd.comp contDiff_snd)
  have hF : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F :=
    cyf.comp_contMDiff
      (vcR.prodMk_space (contMDiff_snd.prodMk_space oRs))
  have hderiv (q : K) (s : ℝ) :
      deriv (fun r : ℝ => F (q, r)) s =
        deriv (fun r : ℝ => h (q, r)) (rho s) * deriv rho s + 1 - deriv rho s := by
    have vcS : DifferentiableAt ℝ (fun r : ℝ => h (q, r)) (rho s) :=
      differentiableAt_of_deriv_ne_zero (ne_of_gt (bxO q (rho s) (hrange s)))
    have dnH := (jD.differentiable (by simp) s).hasDerivAt
    have lnK := ((vcS.hasDerivAt.comp s dnH).fun_add
      (hasDerivAt_id s)).fun_sub dnH
    simpa only [F, Function.comp_def, id_eq] using lnK.deriv
  have hpos (q : K) (s : ℝ) : 0 < deriv (fun r : ℝ => F (q, r)) s := by
    rw [hderiv]
    have hd := bxO q (rho s) (hrange s)
    rcases lt_or_eq_of_le (gxR s).2 with hwlt | hweq
    · have hmul := mul_nonneg hd.le (gxR s).1
      linarith
    · rw [hweq]
      simpa using hd
  have oRt (q : K) (s : ℝ) (hs : s ≤ a₀) : F (q, s) = s + aMd q := by
    dsimp only [F, aMd]
    rw [iet s hs]
    ring
  have oRu (q : K) (s : ℝ) (hs : b₀ ≤ s) : F (q, s) = s + aJv q := by
    dsimp only [F, aJv]
    rw [ieu s hs]
    ring
  have hsurj (q : K) : Function.Surjective (fun s : ℝ => F (q, s)) := by
    intro y
    let sm : ℝ := min a₀ (y - aMd q) - 1
    let sp : ℝ := max b₀ (y - aJv q) + 1
    have hsm : sm ≤ a₀ := by
      dsimp only [sm]
      linarith [min_le_left a₀ (y - aMd q)]
    have hsp : b₀ ≤ sp := by
      dsimp only [sp]
      linarith [le_max_left b₀ (y - aJv q)]
    have vcT : sm ≤ sp :=
      hsm.trans ((hleft.trans (hab.trans hright)).le.trans hsp)
    have hlo : F (q, sm) < y := by
      rw [oRt q sm hsm]
      dsimp only [sm]
      linarith [min_le_right a₀ (y - aMd q)]
    have hhi : y < F (q, sp) := by
      rw [oRu q sp hsp]
      dsimp only [sp]
      linarith [le_max_right b₀ (y - aJv q)]
    have hc : Continuous (fun s : ℝ => F (q, s)) :=
      hF.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨s, _hs, heq⟩ := intermediate_value_Icc vcT hc.continuousOn ⟨hlo.le, hhi.le⟩
    exact ⟨s, heq⟩
  obtain ⟨D, hD, hDi⟩ := iew A F hF hpos hsurj
  have hmono (q : K) : StrictMono (fun s : ℝ => F (q, s)) :=
    strictMono_of_deriv_pos (hpos q)
  have epU (q : K) (s : ℝ) (hs : s ∈ Icc a b) : F (q, s) = h (q, s) := by
    dsimp only [F]
    rw [hagree hs]
    simp
  have jCo (z : K × ℝ) (hz : z.2 ∈ Icc a b) :
      D z = (A z.1, h z) := by
    rw [hD z]
    exact Prod.ext rfl (epU z.1 z.2 hz)
  have jya (q : K) (s : ℝ) (hs : s ≤ a₀) :
      D (q, s) = (A q, s + aMd q) := by
    rw [hD (q, s), oRt q s hs]
  have jyb (q : K) (s : ℝ) (hs : b₀ ≤ s) :
      D (q, s) = (A q, s + aJv q) := by
    rw [hD (q, s), oRu q s hs]
  have vcU (z : K × ℝ) (hz : z.2 ≤ a₀ + aMd (A.symm z.1)) :
      D.symm z = (A.symm z.1, z.2 - aMd (A.symm z.1)) := by
    apply D.injective
    change D (D.symm z) = D (A.symm z.1, z.2 - aMd (A.symm z.1))
    rw [D.apply_symm_apply, jya (A.symm z.1)
      (z.2 - aMd (A.symm z.1)) (by linarith)]
    simp
  have vcV (z : K × ℝ) (hz : b₀ + aJv (A.symm z.1) ≤ z.2) :
      D.symm z = (A.symm z.1, z.2 - aJv (A.symm z.1)) := by
    apply D.injective
    change D (D.symm z) = D (A.symm z.1, z.2 - aJv (A.symm z.1))
    rw [D.apply_symm_apply, jyb (A.symm z.1)
      (z.2 - aJv (A.symm z.1)) (by linarith)]
    simp
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have yQ (z : K × ℝ) (hz : z ∈ V) :
      (D.symm z).2 ∈ Ioo a b ∧ h (D.symm z) = z.2 := by
    change h (A.symm z.1, a) < z.2 ∧ z.2 < h (A.symm z.1, b) at hz
    have hbase := (hDi z).1
    have ju : F (A.symm z.1, (D.symm z).2) = z.2 := by
      rw [← hbase]
      exact (hDi z).2
    have hlo : a < (D.symm z).2 := by
      by_contra hnot
      have hle := (hmono (A.symm z.1)).monotone (le_of_not_gt hnot)
      rw [ju, epU (A.symm z.1) a ha] at hle
      exact (not_le_of_gt hz.1) hle
    have hhi : (D.symm z).2 < b := by
      by_contra hnot
      have hle := (hmono (A.symm z.1)).monotone (le_of_not_gt hnot)
      rw [ju, epU (A.symm z.1) b hb] at hle
      exact (not_le_of_gt hz.2) hle
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    exact (epU (D.symm z).1 (D.symm z).2 ⟨hlo.le, hhi.le⟩).symm.trans (hDi z).2
  have himage : D '' (univ ×ˢ Ioo a b) = V := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change h (A.symm (D x).1, a) < (D x).2 ∧
        (D x).2 < h (A.symm (D x).1, b)
      rw [hD x]
      simp only [A.symm_apply_apply]
      rw [← epU x.1 a ha, ← epU x.1 b hb]
      exact ⟨hmono x.1 hx.2.1, hmono x.1 hx.2.2⟩
    · intro hz
      exact ⟨D.symm z, ⟨mem_univ _, (yQ z hz).1⟩, D.apply_symm_apply z⟩
  let T := D.toHomeomorph.toOpenPartialHomeomorph.restr (univ ×ˢ Ioo a b)
  have bdQ : T.source = univ ×ˢ Ioo a b := by
    dsimp only [T]
    rw [D.toHomeomorph.toOpenPartialHomeomorph.restr_source' _
      (isOpen_univ.prod isOpen_Ioo)]
    simp
  have dRu : T.target = V := by
    calc
      T.target = T '' T.source := T.image_source_eq_target.symm
      _ = D '' (univ ×ˢ Ioo a b) := by rw [bdQ]; rfl
      _ = V := himage
  refine ⟨D, hD, hDi, hpos, ?_, jya, jyb, vcU, vcV,
    himage, yQ, bdQ, dRu⟩
  intro z hz
  refine ⟨jCo z hz, ?_⟩
  rw [← jCo z hz, D.symm_apply_apply]
end Diffeomorph
end
section
open Set
open scoped Manifold ContDiff
namespace OpenPartialHomeomorph
variable {𝕜 : Type*} [Qx 𝕜]
  {E F G : Type*}
  [Qf E] [Qh 𝕜 E]
  [Qf F] [Qh 𝕜 F]
  [Qf G] [Qh 𝕜 G]
  {M N : Type*} [Qb M] [Qe E M]
  [Qb N] [Qe G N] {n : ℕ∞ω}
  [Qg 𝓘(𝕜, E) n M] [Qg 𝓘(𝕜, G) n N]
theorem jBL (e : OpenPartialHomeomorph (M × F) N)
    (he : Qc (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, G) n e e.source)
    (hi : Qc 𝓘(𝕜, G) (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n e.symm e.target)
    (L : (E × F) ≃L[𝕜] G) (f : M → F)
    (hf : Qn 𝓘(𝕜, E) 𝓘(𝕜, F) n f)
    (hsource : ∀ x : M, (x, f x) ∈ e.source) :
    Manifold.IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, G) n (fun x => e (x, f x)) := by
  let h : (M × F) ≃ₜ (M × F) :=
    { toFun := fun z => (z.1, z.2 + f z.1)
      invFun := fun z => (z.1, z.2 - f z.1)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := continuous_fst.prodMk
        (continuous_snd.add (hf.continuous.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.sub (hf.continuous.comp continuous_fst)) }
  have hh : Qn (𝓘(𝕜, E).prod 𝓘(𝕜, F))
      (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n h :=
    contMDiff_fst.prodMk (contDiff_add.contMDiff.comp
      (contMDiff_snd.prodMk_space (hf.comp contMDiff_fst)))
  have hh' : Qn (𝓘(𝕜, E).prod 𝓘(𝕜, F))
      (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n h.symm :=
    contMDiff_fst.prodMk ((contDiff_fst.sub contDiff_snd).contMDiff.comp
      (contMDiff_snd.prodMk_space (hf.comp contMDiff_fst)))
  let d := h.toOpenPartialHomeomorph.trans e
  have hd : Qc (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, G) n d d.source :=
    he.comp hh.contMDiffOn (fun z hz => hz.2)
  have hd' : Qc 𝓘(𝕜, G) (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n d.symm d.target :=
    hh'.comp_contMDiffOn (hi.mono (fun z hz => hz.1))
  have hzero (x : M) : (x, (0 : F)) ∈ d.source := by
    refine ⟨mem_univ _, ?_⟩
    change (x, 0 + f x) ∈ e.source
    simpa only [zero_add] using hsource x
  have sO := d.ieR hd hd' L 0 hzero
  change Manifold.IsSmoothEmbedding _ _ n (fun x => e (x, 0 + f x)) at sO
  simpa only [zero_add] using sO
end OpenPartialHomeomorph
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem lmA {s : ℝ}
    (hs : s ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
      (fun q : aZ => N.cO (q, s)) :=
  N.aMz.ieR N.acz
    N.afX (RiemannianMetric.alu 2) s
      (fun q => ⟨Set.mem_univ q, hs⟩)
theorem cRx :
    Set.range (fun q : aZ => N.cO (q, 0)) = N.lK := by
  rw [N.amF]
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨(q, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
  · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, hx⟩
    have ht' : t = 0 := ht
    subst t
    exact ⟨q, hx⟩
theorem vcj :
    at2 N.carrier N.lK N.lK := by
  have h := N.lmA N.dRj
  refine ⟨fun z => N.cO (z.2, 0),
    (h.contMDiff.comp contMDiff_snd).contMDiffOn, ?_,
    N.cRx, N.cRx⟩
  intro t ht
  refine ⟨h, ?_⟩
  rw [N.cRx]
  exact N.abQ
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qp M] [Qv M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem oQF (N N' : d9 g)
    (H : M → ℝ) (hH : Continuous H)
    (lU : ∀ x ∈ N.carrier, H x = (N.dD x).2)
    {t : ℝ} (ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (oW : ∀ x ∈ N'.carrier,
      H x = t ↔ x ∈ range (fun q : aZ => N.cO (q, t)))
    (f : aZ → ℝ) (hf : Continuous f)
    (hdom : ∀ q, f q ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (abH : ∀ q, f q < 0)
    (r7 : range (fun q : aZ => N.cO (q, t)) =
      range (fun q : aZ => N'.cO (q, f q)))
    (hcenter : t < H N'.center) :
    ∀ x ∈ N'.carrier,
      (H x < t ↔ (N'.dD x).2 < f (N'.dD x).1) ∧
      (t < H x ↔ f (N'.dD x).1 < (N'.dD x).2) := by
  classical
  let : Qr aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let ctL : Set e8 := {z | -N'.epsilon⁻¹ < z.2 ∧ z.2 < f z.1}
  let ca1 : Set e8 := {z | f z.1 < z.2 ∧ z.2 < N'.epsilon⁻¹}
  let a23 := N'.cO '' ctL
  let a5E := N'.cO '' ca1
  have bS7 : ctL ⊆ N'.acG := by
    intro z hz
    exact ⟨mem_univ _, hz.1, hz.2.trans (hdom z.1).2⟩
  have bW1 : ca1 ⊆ N'.acG := by
    intro z hz
    exact ⟨mem_univ _, (hdom z.1).1.trans hz.1, hz.2⟩
  have aec : IsConnected a23 :=
    (bW2 continuous_const hf (fun q => (hdom q).1)).image
      N'.cO (N'.acz.continuousOn.mono bS7)
  have aeB : IsConnected a5E :=
    (bW2 hf continuous_const (fun q => (hdom q).2)).image
      N'.cO (N'.acz.continuousOn.mono bW1)
  have ePn : a23 ⊆ N'.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact N'.acj (bS7 hz)
  have d75 : a5E ⊆ N'.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact N'.acj (bW1 hz)
  have bL3 {x : M} (hx : x ∈ N'.carrier) :
      x ∈ a23 ↔ (N'.dD x).2 < f (N'.dD x).1 := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [N'.aon z (bS7 hz).2] using hz.2
    · intro h
      exact ⟨N'.dD x, ⟨(N'.aa3 x hx).2.1, h⟩,
        N'.an7 hx⟩
  have bL4 {x : M} (hx : x ∈ N'.carrier) :
      x ∈ a5E ↔ f (N'.dD x).1 < (N'.dD x).2 := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [N'.aon z (bW1 hz).2] using hz.1
    · intro h
      exact ⟨N'.dD x, ⟨h, (N'.aa3 x hx).2.2⟩,
        N'.an7 hx⟩
  have ayt {x : M} (hx : x ∈ N'.carrier) :
      H x = t ↔ (N'.dD x).2 = f (N'.dD x).1 := by
    rw [oW x hx, r7]
    constructor
    · rintro ⟨q, rfl⟩
      rw [N'.aon (q, f q) (hdom q)]
    · intro hs
      refine ⟨(N'.dD x).1, ?_⟩
      change N'.cO ((N'.dD x).1, f (N'.dD x).1) = x
      rw [← hs]
      exact N'.an7 hx
  have iex : ∀ x ∈ a23, H x ≠ t := by
    intro x hx heq
    exact (ne_of_lt ((bL3 (ePn hx)).mp hx))
      ((ayt (ePn hx)).mp heq)
  have iey : ∀ x ∈ a5E, H x ≠ t := by
    intro x hx heq
    exact (ne_of_gt ((bL4 (d75 hx)).mp hx))
      ((ayt (d75 hx)).mp heq)
  have agO := (N'.aDr N'.center).mp N'.aay
  have vbz : N'.center ∈ a5E := by
    apply (bL4 agO.1).mpr
    rw [agO.2]
    exact abH _
  have fgN : ∀ x ∈ a5E, t < H x := by
    intro x hx
    exact aeB.isPreconnected.lt_of_ne hH.continuousOn iey
      ⟨N'.center, vbz, hcenter⟩ hx
  let q₀ := (N.dD N.center).1
  have kKx : N.cO (q₀, t) ∈ N'.carrier := by
    have hg : N.cO (q₀, t) ∈ range (fun q => N'.cO (q, f q)) :=
      r7 ▸ mem_range_self q₀
    obtain ⟨q, hq⟩ := hg
    rw [← hq]
    exact N'.acj ⟨mem_univ _, hdom q⟩
  have z8 : (q₀, t) ∈ closure (univ ×ˢ Ioo (-N.epsilon⁻¹) t) := by
    rw [closure_prod_eq, closure_univ, closure_Ioo ht.1.ne]
    exact ⟨mem_univ _, ht.1.le, le_rfl⟩
  have hpoint : N.cO (q₀, t) ∈
      closure (N.cO '' (univ ×ˢ Ioo (-N.epsilon⁻¹) t)) :=
    mem_closure_image (N.acz.continuousOn.continuousAt
      (N.aJf.mem_nhds ⟨mem_univ _, ht⟩)) z8
  obtain ⟨w, hwU, z, hz, rfl⟩ :=
    mem_closure_iff.mp hpoint N'.carrier N'.rO kKx
  have hzD : z ∈ N.acG := ⟨mem_univ _, hz.2.1, hz.2.2.trans ht.2⟩
  have hwH : H (N.cO z) < t := by
    rw [lU _ (N.acj hzD), N.aon z hzD.2]
    exact hz.2.2
  have lm0 : N.cO z ∈ a23 := by
    apply (bL3 hwU).mpr
    rcases lt_trichotomy (N'.dD (N.cO z)).2
        (f (N'.dD (N.cO z)).1) with h | h | h
    · exact h
    · exact False.elim (hwH.ne ((ayt hwU).mpr h))
    · exact False.elim (lt_asymm hwH (fgN _ ((bL4 hwU).mpr h)))
  have iez : ∀ x ∈ a23, H x < t := by
    intro x hx
    exact aec.isPreconnected.gt_of_ne hH.continuousOn iex
      ⟨N.cO z, lm0, hwH⟩ hx
  intro x hx
  have nW (h : (N'.dD x).2 < f (N'.dD x).1) : H x < t :=
    iez x ((bL3 hx).mpr h)
  have tW (h : f (N'.dD x).1 < (N'.dD x).2) : t < H x :=
    fgN x ((bL4 hx).mpr h)
  constructor
  · refine ⟨?_, nW⟩
    intro h
    rcases lt_trichotomy (N'.dD x).2
        (f (N'.dD x).1) with hlt | heq | hgt
    · exact hlt
    · exact False.elim (h.ne ((ayt hx).mpr heq))
    · exact False.elim (lt_asymm h (tW hgt))
  · refine ⟨?_, tW⟩
    intro h
    rcases lt_trichotomy (N'.dD x).2
        (f (N'.dD x).1) with hlt | heq | hgt
    · exact False.elim (lt_asymm h (nW hlt))
    · exact False.elim (h.ne ((ayt hx).mpr heq).symm)
    · exact hgt
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.d9
section d78
variable {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qp M] [Qv M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem vbU
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a : Fin 4 → Fin 3) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
    let E := fun (b : Fin 2 → Fin 3) p =>
      abt 0 c N.azh 0 p b
    abt 0 c N.azh 2 (0, s) a =
      fderiv ℝ (fun p => fderiv ℝ (E (fun j => a j.succ.succ)) p
        (oK (a 1))) (0, s)
        (oK (a 0)) -
      ∑ i : Fin 2, ∑ d : Fin 3,
        fderiv ℝ (fun p => akc 0 c p d (a 1)
          (a i.succ.succ)) (0, s) (oK (a 0)) *
            E (Function.update (fun j => a j.succ.succ) i d) (0, s) := by
  classical
  dsimp only
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
  let E := fun (b : Fin 2 → Fin 3) p =>
    abt 0 c N.azh 0 p b
  have hE (b : Fin 2 → Fin 3) : ContDiffAt ℝ ∞ (E b) (0, s) := by
    apply ((N.esV.1 q (b 0) (b 1)).contDiffAt ?_).sub
      (a22 0 q (b 0) (b 1)).contDiffAt
    rw [bfL]
    exact (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hs⟩
  let F := fun p => fderiv ℝ (E (fun j => a j.succ.succ)) p
    (oK (a 1))
  have hF : DifferentiableAt ℝ F (0, s) :=
    (((hE _).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  let G := fun (i : Fin 2) (d : Fin 3) p =>
    akc 0 c p d (a 1) (a i.succ.succ)
  let B := fun (i : Fin 2) (d : Fin 3) =>
    E (Function.update (fun j => a j.succ.succ) i d)
  have hG (i : Fin 2) (d : Fin 3) : DifferentiableAt ℝ (G i d) (0, s) :=
    (bqS (by norm_num) q d (a 1)
      (a i.succ.succ)).differentiable (by simp) (0, s)
  have hB (i : Fin 2) (d : Fin 3) : DifferentiableAt ℝ (B i d) (0, s) :=
    (hE _).differentiableAt (by simp)
  have hsum : DifferentiableAt ℝ (fun p => ∑ i : Fin 2, ∑ d : Fin 3,
      G i d p * B i d p) (0, s) :=
    DifferentiableAt.fun_sum fun i _ =>
      DifferentiableAt.fun_sum fun d _ => (hG i d).mul (hB i d)
  have hd (i : Fin 2) (d : Fin 3) :
      fderiv ℝ (fun p => G i d p * B i d p) (0, s) =
        B i d (0, s) • fderiv ℝ (G i d) (0, s) := by
    rw [fderiv_fun_mul (hG i d) (hB i d)]
    simp only [G, c, dBL, zero_smul, zero_add]
  change fderiv ℝ (fun p => F p - ∑ i : Fin 2, ∑ d : Fin 3,
      G i d p * B i d p) (0, s) (oK (a 0)) -
      ∑ i : Fin 3, ∑ d : Fin 3,
        akc 0 c (0, s) d (a 0) (a i.succ) *
          abt 0 c N.azh 1 (0, s)
            (Function.update (fun j => a j.succ) i d) = _
  simp only [c, dBL, zero_mul, Finset.sum_const_zero,
    sub_zero]
  rw [fderiv_fun_sub hF hsum]
  simp only [sub_apply]
  congr 1
  rw [fderiv_fun_sum (u := Finset.univ)
    (A := fun (i : Fin 2) p => ∑ d : Fin 3, G i d p * B i d p)
    (fun i _ => DifferentiableAt.fun_sum fun d _ => (hG i d).mul (hB i d))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_sum (u := Finset.univ)
    (A := fun (d : Fin 3) p => G i d p * B i d p)
    (fun d _ => (hG i d).mul (hB i d))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro d _
  rw [hd]
  simp only [smul_apply, smul_eq_mul, G, B, E, c, mul_comm]
private theorem lm6
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (D : ℝ) (hD : 0 ≤ D)
    (hDb : ∀ b d j i : Fin 3,
      |fderiv ℝ (fun p => akc 0
        (chartAt (EuclideanSpace ℝ (Fin 2)) q) p b d j) (0, s)
        (oK i)| ≤ D) (a : Fin 4 → Fin 3) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
    let E := fun (b : Fin 2 → Fin 3) p =>
      abt 0 c N.azh 0 p b
    |fderiv ℝ (fun p => fderiv ℝ (E (fun j => a j.succ.succ)) p
      (oK (a 1))) (0, s)
      (oK (a 0))| ≤ (16 + 24 * D) * N.epsilon := by
  classical
  dsimp only
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
  let E := fun (b : Fin 2 → Fin 3) p =>
    abt 0 c N.azh 0 p b
  let J := fderiv ℝ (fun p => fderiv ℝ (E (fun j => a j.succ.succ)) p
    (oK (a 1))) (0, s)
    (oK (a 0))
  let R := fun (i : Fin 2) (d : Fin 3) =>
    fderiv ℝ (fun p => akc 0 c p d (a 1)
      (a i.succ.succ)) (0, s) (oK (a 0)) *
        E (Function.update (fun j => a j.succ.succ) i d) (0, s)
  have hzero (b : Fin 2 → Fin 3) : |E b (0, s)| ≤ 4 * N.epsilon := by
    simpa only [E, c, Nat.add_zero, pow_succ, pow_zero, one_mul, mul_one,
      show (2 : ℝ) * 2 = 4 by norm_num] using
      N.lmg                    q hs
        (k := 0) (Nat.zero_le _) b
  have htwo :
      |abt 0 c N.azh 2 (0, s) a| ≤
        16 * N.epsilon := by
    have h := N.lmg q hs
      N.vbt a
    norm_num only [show (2 : ℝ) ^ (2 + 2) = 16 by norm_num] at h
    exact h
  have hR (i : Fin 2) (d : Fin 3) : |R i d| ≤ D * (4 * N.epsilon) := by
    dsimp only [R]
    rw [abs_mul]
    exact mul_le_mul (hDb _ _ _ _) (hzero _) (abs_nonneg _) hD
  have hsum : |∑ i : Fin 2, ∑ d : Fin 3, R i d| ≤ 24 * D * N.epsilon := by
    calc
      _ ≤ ∑ i : Fin 2, |∑ d : Fin 3, R i d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 2, ∑ d : Fin 3, |R i d| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 2, ∑ _d : Fin 3, D * (4 * N.epsilon) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => hR i d
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul]; ring
  have heq := N.vbU q hs a
  change abt 0 c N.azh 2 (0, s) a =
    J - ∑ i : Fin 2, ∑ d : Fin 3, R i d at heq
  have hJ : J = abt 0 c N.azh 2
      (0, s) a + ∑ i : Fin 2, ∑ d : Fin 3, R i d := by linarith
  change |J| ≤ _
  rw [hJ]
  exact (abs_add_le _ _).trans ((add_le_add htwo hsum).trans_eq (by ring))
end d78
theorem vaM :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (q : aZ) {s : ℝ},
      s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → ∀ a : Fin 4 → Fin 3,
      let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
      let E := fun (b : Fin 2 → Fin 3) p =>
        abt 0 c N.azh 0 p b
      |fderiv ℝ (fun p => fderiv ℝ (E (fun j => a j.succ.succ)) p
        (oK (a 1))) (0, s)
        (oK (a 0))| ≤ C * N.epsilon := by
  obtain ⟨D, hD, hDb⟩ := vbD
  refine ⟨16 + 24 * D, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ g N q s hs a
  exact lm6 N q hs D hD.le (hDb q s) a
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qp M] [Qv M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem es2 (N : d9 g)
    (hsep : N.IsSeparating) :
    ∃ a b : M,
      a ∈ N.region (-N.epsilon⁻¹) 0 ∧
      b ∈ N.region 0 N.epsilon⁻¹ ∧
      let A := connectedComponentIn N.lKᶜ a
      let B := connectedComponentIn N.lKᶜ b
      N.region (-N.epsilon⁻¹) 0 ⊆ A ∧
      N.region 0 N.epsilon⁻¹ ⊆ B ∧
      A ≠ B ∧
      frontier A = N.lK ∧
      frontier B = N.lK ∧
      A ∪ N.lK ∪ B = connectedComponent N.center := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have agO : range (fun q : aZ =>
      (N.coordinate (q, ⟨0, neg_lt_zero.mpr hL, hL⟩) : M)) =
      N.lK := by
    apply Subset.antisymm
    · rintro x ⟨q, rfl⟩
      apply (N.aDr _).mpr
      refine ⟨(N.coordinate _).property, ?_⟩
      rw [N.dD_left]
    · intro x hx
      obtain ⟨hxc, hx0⟩ := (N.aDr x).mp hx
      refine ⟨(N.dD x).1, ?_⟩
      have he := congrArg Subtype.val (N.dD_right x hxc)
      simpa only [hx0] using he
  have abH : (fun z => (N.coordinate z : M)) ''
      {z | (z.2 : ℝ) < 0} = N.region (-N.epsilon⁻¹) 0 := by
    apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      refine ⟨(N.coordinate z).property, ?_, ?_⟩
      · simpa only [N.dD_left] using z.2.property.1
      · simpa only [N.dD_left, mem_ofPred_eq] using hz
    · intro x hx
      refine ⟨((N.dD x).1,
        ⟨(N.dD x).2, (N.aa3 x hx.1).2⟩),
        hx.2.2, ?_⟩
      exact congrArg Subtype.val (N.dD_right x hx.1)
  have mo : (fun z => (N.coordinate z : M)) ''
      {z | 0 < (z.2 : ℝ)} = N.region 0 N.epsilon⁻¹ := by
    apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      refine ⟨(N.coordinate z).property, ?_, ?_⟩
      · simpa only [N.dD_left, mem_ofPred_eq] using hz
      · simpa only [N.dD_left] using z.2.property.2
    · intro x hx
      refine ⟨((N.dD x).1,
        ⟨(N.dD x).2, (N.aa3 x hx.1).2⟩),
        hx.2.1, ?_⟩
      exact congrArg Subtype.val (N.dD_right x hx.1)
  have oQ5 : IsConnected (N.region (-N.epsilon⁻¹) 0) := by
    rw [← abH]
    exact Poincare.Topology.gxY hL N.coordinate
  have oQ6 : IsConnected (N.region 0 N.epsilon⁻¹) := by
    rw [← mo]
    exact Poincare.Topology.gxZ hL N.coordinate
  obtain ⟨a, ha⟩ := oQ5.nonempty
  obtain ⟨b, hb⟩ := oQ6.nonempty
  have fOj : N.region (-N.epsilon⁻¹) 0 ⊆ N.lKᶜ := by
    intro x hx hxS
    exact Set.disjoint_left.mp
      (N.ca3 _ _ (Or.inl le_rfl)) hxS hx
  have d8c : N.region 0 N.epsilon⁻¹ ⊆ N.lKᶜ := by
    intro x hx hxS
    exact Set.disjoint_left.mp
      (N.ca3 _ _ (Or.inr le_rfl)) hxS hx
  let A := connectedComponentIn N.lKᶜ a
  let B := connectedComponentIn N.lKᶜ b
  have hA : IsOpen A := N.cl2.isOpen_compl.connectedComponentIn
  have hAc : IsConnected A := isConnected_connectedComponentIn_iff.mpr (fOj ha)
  have hAS : A ⊆ N.lKᶜ := connectedComponentIn_subset _ _
  have hBS : B ⊆ N.lKᶜ := connectedComponentIn_subset _ _
  have bW3 : N.region (-N.epsilon⁻¹) 0 ⊆ A :=
    oQ5.isPreconnected.subset_connectedComponentIn ha fOj
  have cAe : N.region 0 N.epsilon⁻¹ ⊆ B :=
    oQ6.isPreconnected.subset_connectedComponentIn hb d8c
  have cW : N.lK ⊆ frontier A ∩ frontier B := by
    intro x hx
    obtain ⟨q, rfl⟩ := agO.symm ▸ hx
    have hn := Poincare.Topology.gx0 hL N.coordinate q
    have hp := Poincare.Topology.gx1 hL N.coordinate q
    rw [abH] at hn
    rw [mo] at hp
    refine ⟨⟨closure_mono bW3 hn, ?_⟩, ⟨closure_mono cAe hp, ?_⟩⟩
    · intro hi
      exact hAS (interior_subset hi) (agO ▸ mem_range_self q)
    · intro hi
      exact hBS (interior_subset hi) (agO ▸ mem_range_self q)
  have hne : A ≠ B := by
    intro heq
    have hclosure : closure A = A ∪ N.lK := by
      apply Subset.antisymm
        (Poincare.Topology.ieY
          N.cl2 a)
      exact union_subset subset_closure (fun _ hx => (cW hx).1.1)
    have o7 : N.carrier ⊆ A ∪ N.lK := by
      intro x hx
      rcases N.c01 hx with (hn | hs) | hp
      · exact Or.inl (bW3 hn)
      · exact Or.inr hs
      · exact Or.inl (heq.symm ▸ cAe hp)
    have dRt : A ∪ N.lK = A ∪ N.carrier :=
      Subset.antisymm (union_subset_union_right A N.abQ)
        (union_subset (fun _ hx => Or.inl hx) o7)
    have hclopen : IsClopen (A ∪ N.lK) :=
      ⟨hclosure ▸ isClosed_closure, dRt.symm ▸ hA.union N.rO⟩
    have hconn : IsConnected (A ∪ N.lK) := hclosure ▸ hAc.closure
    have hcenter : N.center ∈ A ∪ N.lK := Or.inr N.aay
    have hK : A ∪ N.lK = connectedComponent N.center :=
      Subset.antisymm (hconn.subset_connectedComponent hcenter)
        (hclopen.connectedComponent_subset hcenter)
    have hdiff : connectedComponent N.center \ N.lK = A := by
      rw [← hK]
      ext x
      constructor
      · rintro ⟨hxA | hxS, atQ⟩
        · exact hxA
        · exact False.elim (atQ hxS)
      · intro hx
        exact ⟨Or.inl hx, hAS hx⟩
    exact hsep.2 (hdiff.symm ▸ hAc)
  have a7r := Poincare.Topology.jB7 hL N.rO
    N.coordinate (a := a) (b := b)
  dsimp only at a7r
  rw [agO] at a7r
  have hout := a7r (fOj ha) (d8c hb) hne cW
  refine ⟨a, b, ha, hb, bW3, cAe, hne, hout.1, hout.2.1, ?_⟩
  have hcomp := connectedComponent_eq
    (N.a86 ha.1)
  exact hout.2.2.2.2.trans hcomp.symm
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.aaz
theorem jBH
    {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qg (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (C : ℕ → aaz g epsilon) (a b : ℕ → ℤ)
    (hshape : ∀ n, (C n).shape = ae6.finite (a n) (b n))
    (hmono : ∀ n, (C n).shape.active ⊆ (C (n + 1)).shape.active)
    (alI : ∀ n, ∀ i ∈ (C n).shape.active,
      (C (n + 1)).b9 i = (C n).b9 i)
    (hsource : ∀ n, (C n).axq = (C 0).axq) :
    ∃ D : aaz g epsilon,
      D.shape.active = (⋃ n, (C n).shape.active) ∧
      D.axq = (C 0).axq ∧
      ∀ n, ∀ i ∈ (C n).shape.active, D.b9 i = (C n).b9 i := by
  classical
  have lmz : Monotone (fun n => (C n).shape.active) := monotone_nat_of_le_succ hmono
  have oQw {n m : ℕ} (hnm : n ≤ m) {i : ℤ} (hi : i ∈ (C n).shape.active) :
      (C m).b9 i = (C n).b9 i := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => exact (alI m i (lmz hnm hi)).trans ih
  let A := ⋃ n, (C n).shape.active
  have iel : A.Nonempty := by
    obtain ⟨i, hi⟩ := (C 0).aBj
    exact ⟨i, mem_iUnion.mpr ⟨0, hi⟩⟩
  have agh {i j : ℤ} (hi : i ∈ A) (hj : j ∈ A) :
      ∃ n, i ∈ (C n).shape.active ∧ j ∈ (C n).shape.active := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp hi
    obtain ⟨m, hm⟩ := mem_iUnion.mp hj
    exact ⟨max n m, lmz (Nat.le_max_left _ _) hn,
      lmz (Nat.le_max_right _ _) hm⟩
  have vbi : OrdConnected A := by
    constructor
    intro i hi j hj z hz
    obtain ⟨n, hni, hnj⟩ := agh hi hj
    have hiI : i ∈ Icc (a n) (b n) := by simpa only [hshape n, ae6.active] using hni
    have hjI : j ∈ Icc (a n) (b n) := by simpa only [hshape n, ae6.active] using hnj
    refine mem_iUnion.mpr ⟨n, ?_⟩
    simpa only [hshape n, ae6.active] using
      (show z ∈ Icc (a n) (b n) from ⟨hiI.1.trans hz.1, hz.2.trans hjI.2⟩)
  obtain ⟨shape, aaD⟩ := ae6.va2 A iel vbi
  let b9 : ℤ → d9 g := fun i =>
    if h : i ∈ A then (C (mem_iUnion.mp h).choose).b9 i else (C 0).b9 i
  have ach (n : ℕ) (i : ℤ) (hi : i ∈ (C n).shape.active) : b9 i = (C n).b9 i := by
    have hA : i ∈ A := mem_iUnion.mpr ⟨n, hi⟩
    dsimp only [b9]
    rw [dif_pos hA]
    let k := (mem_iUnion.mp hA).choose
    have hk : i ∈ (C k).shape.active := (mem_iUnion.mp hA).choose_spec
    exact (oQw (Nat.le_max_left k n) hk).symm.trans
      (oQw (Nat.le_max_right k n) hi)
  let D : aaz g epsilon :=
    { shape := shape
      b9 := b9
      axq := (C 0).axq
      selected := by
        intro i hi
        rw [aaD] at hi
        obtain ⟨n, hn⟩ := mem_iUnion.mp hi
        rw [ach n i hn, ← hsource n]
        exact (C n).selected i hn
      aBj := aaD ▸ iel
      aaX := by
        intro i hi
        rw [aaD] at hi
        obtain ⟨n, hn⟩ := mem_iUnion.mp hi
        rw [ach n i hn]
        exact (C n).aaX i hn
      boJ := by
        intro i hi j hj hij
        rw [aaD] at hi hj
        obtain ⟨n, hni, hnj⟩ := agh hi hj
        rw [ach n i hni, ach n j hnj]
        exact (C n).boJ hni hnj hij
      aX5 := by
        intro i hi hj
        rw [aaD] at hi hj
        obtain ⟨n, hni, hnj⟩ := agh hi hj
        rw [ach n i hni, ach n (i + 1) hnj]
        exact (C n).aX5 i hni hnj
      aBY := by
        intro i hi hj
        rw [aaD] at hi hj
        obtain ⟨n, hni, hnj⟩ := agh hi hj
        rw [ach n i hni, ach n (i + 1) hnj]
        exact (C n).aBY i hni hnj
      aGi := by
        intro i hi hj
        rw [aaD] at hi hj
        obtain ⟨n, hni, hnj⟩ := agh hi hj
        rw [ach n i hni, ach n (i + 1) hnj]
        exact (C n).aGi i hni hnj
      bcp := by
        intro i hi j hj hij
        rw [aaD] at hi hj
        obtain ⟨n, hni, hnj⟩ := agh hi hj
        rw [ach n i hni, ach n j hnj]
        exact (C n).bcp i hni j hnj hij
      bkI := by
        intro i hi hj
        rw [aaD] at hi hj
        obtain ⟨n, hni, hnj⟩ := agh hi hj
        rw [ach n i hni, ach n (i + 1) hnj]
        exact (C n).bkI i hni hnj }
  exact ⟨D, aaD, rfl, ach⟩
end PoincareMT.aaz
end
section
open scoped BigOperators
namespace PoincareMT
noncomputable def bS3 {r : ℕ} (a : Fin r → Fin 3) : ℝ :=
  ∏ i, bfM (a i)
theorem oQt {r : ℕ} (a : Fin r → Fin 3) :
    bS3 a * bS3 a = 1 := by
  unfold bS3
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  by_cases h : a i = 2 <;> simp [bfM, h]
theorem vbf {r : ℕ} (a : Fin (r + 1) → Fin 3) :
    bS3 a =
      bfM (a 0) *
        bS3 (fun i : Fin r => a i.succ) :=
  Fin.prod_univ_succ _
theorem vbg {r : ℕ}
    (a : Fin r → Fin 3) (i : Fin r) (j : Fin 3) :
    bS3 (Function.update a i j) =
      bS3 a *
        bfM (a i) * bfM j := by
  classical
  let P := ∏ k ∈ Finset.univ.erase i, bfM (a k)
  have hold : bS3 a = bfM (a i) * P :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hnew : bS3 (Function.update a i j) =
      bfM j * P := by
    unfold bS3
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hnew, hold]
  by_cases h : a i = 2 <;> simp [bfM, h]
noncomputable def lmy {r : ℕ}
    (T : n6 → (Fin r → Fin 3) → ℝ)
    (p : n6) (a : Fin r → Fin 3) : ℝ :=
  bS3 a * T (bCM p) a
theorem vbb
    (q : aZ) {r : ℕ}
    (T : n6 → (Fin r → Fin 3) → ℝ)
    (p : n6) (a : Fin (r + 1) → Fin 3) :
    awk 0
        (chartAt (Qa ℝ (Fin 2)) q)
        (lmy T) p a =
      bS3 a *
        awk 0
          (chartAt (Qa ℝ (Fin 2)) q) T
          (bCM p) a := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let J := bCM
  let σ := bfM
  let b : Fin r → Fin 3 := fun i => a i.succ
  have hσ (j : Fin 3) : σ j * σ j = 1 := by
    by_cases hj : j = 2 <;> simp [σ, bfM, hj]
  have hterm (i : Fin r) (j : Fin 3) :
      akc 0 c p j (a 0) (b i) *
          (bS3 (Function.update b i j) *
            T (J p) (Function.update b i j)) =
        bS3 b * σ (a 0) *
          (akc 0 c (J p) j (a 0) (b i) *
            T (J p) (Function.update b i j)) := by
    rw [vbh q p,
      vbg]
    change (σ j * σ (a 0) * σ (b i) *
        akc 0 c (J p) j (a 0) (b i)) *
        (bS3 b * σ (b i) * σ j *
          T (J p) (Function.update b i j)) = _
    calc
      _ = (σ (b i) * σ (b i)) * (σ j * σ j) *
          (bS3 b * σ (a 0) *
            (akc 0 c (J p) j (a 0) (b i) *
              T (J p) (Function.update b i j))) := by ring
      _ = _ := by rw [hσ, hσ]; simp
  unfold awk
  simp only [lmy]
  rw [oQu
    (fun x => T x b) (bS3 b) p (a 0)]
  dsimp only [c, J, σ, b] at hterm
  simp_rw [hterm, ← Finset.mul_sum]
  rw [vbf]
  ring
theorem vbd
    (q : aZ) (p : n6) {r : ℕ}
    (T : (Fin r → Fin 3) → ℝ) :
    akP 0
        (chartAt (Qa ℝ (Fin 2)) q) p
        (fun a => bS3 a * T a) =
      akP 0
        (chartAt (Qa ℝ (Fin 2)) q)
        (bCM p) T := by
  unfold akP
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hprod :
      (∏ i : Fin r,
        (ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p)⁻¹
          (a i) (b i)) =
        bS3 a * bS3 b *
          ∏ i : Fin r,
            (ab6 0 (chartAt (Qa ℝ (Fin 2)) q)
              (bCM p))⁻¹ (a i) (b i) := by
    simp only [bS3, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact oQv q p (a i) (b i)
  rw [hprod]
  calc
    _ = (bS3 a * bS3 a) *
        (bS3 b * bS3 b) *
        ((∏ i : Fin r,
            (ab6 0 (chartAt (Qa ℝ (Fin 2)) q)
              (bCM p))⁻¹ (a i) (b i)) * T a * T b) := by
      ring
    _ = _ := by
      rw [oQt, oQt]
      simp
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace PoincareMT.M25.abJ
section vcx
variable {E : Type*} [Qf E] [Qh ℝ E] [CompleteSpace E]
  {H : Type*} [Qb H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [Qb M] [Qb N]
  [Qe H M] [Qe H N]
private theorem vcy {f : M → N} {x : M}
    (hf : Qo I I ∞ f x)
    (hbij : Bijective (mfderiv I I f x)) :
    map f (𝓝 x) = 𝓝 (f x) := by
  let c := extChartAt I x
  let d := extChartAt I (f x)
  let F := writtenInExtChartAt I I x f
  have hF : Qi ℝ ∞ F (c x) := by
    simpa [F, c, writtenInExtChartAt, I.range_eq_univ, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp hf).2
  have hderiv : mfderiv I I f x = fderiv ℝ F (c x) := by
    rw [mfderiv, if_pos (hf.mdifferentiableAt (by simp))]
    simp [F, c, I.range_eq_univ]
  have bnS : Bijective (fderiv ℝ F (c x)) := by
    rwa [hderiv] at hbij
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ F (c x))
    (LinearMap.ker_eq_bot.mpr bnS.1) (LinearMap.range_eq_top.mpr bnS.2)
  have hstrict : HasStrictFDerivAt F (e : E →L[ℝ] E) (c x) :=
    hF.hasStrictFDerivAt' (hF.differentiableAt (by simp)).hasFDerivAt (by simp)
  have cxT : map c.symm (𝓝 (c x)) = 𝓝 x := by
    simpa [c, I.range_eq_univ] using map_extChartAt_symm_nhdsWithin_range (I := I) x
  have cFU : map d.symm (𝓝 (d (f x))) = 𝓝 (f x) := by
    simpa [d, I.range_eq_univ] using map_extChartAt_symm_nhdsWithin_range (I := I) (f x)
  have hfc : Tendsto (f ∘ c.symm) (𝓝 (c x)) (𝓝 (f x)) :=
    hf.continuousAt.tendsto.comp cxT.le
  have heq : d.symm ∘ F =ᶠ[𝓝 (c x)] f ∘ c.symm := by
    filter_upwards [hfc.eventually
      ((isOpen_extChartAt_source (I := I) (f x)).mem_nhds
        (mem_extChartAt_source (I := I) (f x)))] with y hy
    exact d.left_inv hy
  have hFx : F (c x) = d (f x) := by simp [F, c, d, writtenInExtChartAt]
  calc
    map f (𝓝 x) = map (f ∘ c.symm) (𝓝 (c x)) := by rw [← map_map, cxT]
    _ = map (d.symm ∘ F) (𝓝 (c x)) := map_congr heq.symm
    _ = map d.symm (map F (𝓝 (c x))) := (map_map ..).symm
    _ = map d.symm (𝓝 (F (c x))) := by rw [hstrict.map_nhds_eq_of_equiv]
    _ = 𝓝 (f x) := by rw [hFx, cFU]
private theorem vcz
    [Qg I ∞ M] [Qg I ∞ N]
    {f : M → N} {g : N → M} {x : M}
    (hf : Qo I I ∞ f x)
    (hbij : Bijective (mfderiv I I f x))
    (hleft : ∀ᶠ z in 𝓝 x, g (f z) = z) :
    Qo I I ∞ g (f x) := by
  let c := extChartAt I x
  let d := extChartAt I (f x)
  let F := writtenInExtChartAt I I x f
  have hF : Qi ℝ ∞ F (c x) := by
    simpa [F, c, writtenInExtChartAt, I.range_eq_univ, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp hf).2
  have hderiv : mfderiv I I f x = fderiv ℝ F (c x) := by
    rw [mfderiv, if_pos (hf.mdifferentiableAt (by simp))]
    simp [F, c, I.range_eq_univ]
  have bnS : Bijective (fderiv ℝ F (c x)) := by
    rwa [hderiv] at hbij
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ F (c x))
    (LinearMap.ker_eq_bot.mpr bnS.1) (LinearMap.range_eq_top.mpr bnS.2)
  have hdF : HasFDerivAt F (e : E →L[ℝ] E) (c x) :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  let i := hF.localInverse hdF (by simp)
  have hi : ContDiffAt ℝ ∞ i (F (c x)) := hF.to_localInverse hdF (by simp)
  have hix : i (F (c x)) = c x := hF.localInverse_apply_image hdF (by simp)
  have hFx : F (c x) = d (f x) := by simp [F, c, d, writtenInExtChartAt]
  have hil : ∀ᶠ z in 𝓝 (c x), i (F z) = z :=
    (hF.hasStrictFDerivAt' hdF (by simp)).eventually_left_inverse
  have hc : ContinuousAt c x := continuousAt_extChartAt x
  have heq : g =ᶠ[𝓝 (f x)] fun y => c.symm (i (d y)) := by
    rw [← vcy hf hbij]
    change ∀ᶠ z in 𝓝 x, g (f z) = c.symm (i (d (f z)))
    filter_upwards [hleft, hc.tendsto.eventually hil,
      (isOpen_extChartAt_source (I := I) x).mem_nhds
        (mem_extChartAt_source x)] with z hz hzi hzc
    have hFz : F (c z) = d (f z) := by
      simp only [F, writtenInExtChartAt, Function.comp_apply]
      rw [c.left_inv hzc]
    rw [hz, ← hFz, hzi, c.left_inv hzc]
  have hd : Qo I 𝓘(ℝ, E) ∞ d (f x) := contMDiffAt_extChartAt
  have hi' : Qo 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i (d (f x)) := by
    rw [← hFx]
    exact hi.contMDiffAt
  have hcs : Qo 𝓘(ℝ, E) I ∞ c.symm (i (d (f x))) := by
    rw [← hFx, hix]
    exact (contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target (I := I) x).mem_nhds (mem_extChartAt_target x))
  exact (hcs.comp (f x) (hi'.comp (f x) hd)).congr_of_eventuallyEq heq
end vcx
noncomputable def ePy
    {F : ℝ → aZ → aZ}
    (hF : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × aZ => F p.1 p.2))
    (hFt : ∀ t : ℝ, ∃ g : Diffeomorph (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, g q = F t q) :
    Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (ℝ × aZ) (ℝ × aZ) ∞ := by
  let T : ℝ × aZ → ℝ × aZ := fun p => (p.1, F p.1 p.2)
  have hT : Qn (𝓘(ℝ, ℝ).prod (𝓡 2))
      (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ T := contMDiff_fst.prodMk hF
  have hbij : Bijective T := by
    constructor
    · rintro ⟨t, q⟩ ⟨u, r⟩ h
      have htu : t = u := congrArg Prod.fst h
      subst u
      obtain ⟨g, hg⟩ := hFt t
      have hqr : q = r := by
        apply g.injective
        change g q = g r
        rw [hg q, hg r]
        exact congrArg Prod.snd h
      exact Prod.ext rfl hqr
    · rintro ⟨t, q⟩
      obtain ⟨g, hg⟩ := hFt t
      exact ⟨(t, g.symm q), Prod.ext rfl ((hg _).symm.trans (g.apply_symm_apply q))⟩
  have hderiv : ∀ p, Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2))
      (𝓘(ℝ, ℝ).prod (𝓡 2)) T p) := by
    intro p
    let D : (ℝ × Qa ℝ (Fin 2)) →L[ℝ] Qa ℝ (Fin 2) :=
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) (fun p => F p.1 p.2) p
    let B : Qa ℝ (Fin 2) →L[ℝ] Qa ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡 2) (F p.1) p.2
    have hB : Bijective B := by
      obtain ⟨g, hg⟩ := hFt p.1
      have hfg : F p.1 = g := funext fun q => (hg q).symm
      dsimp [B]
      rw [hfg]
      exact (g.mfderivToContinuousLinearEquiv (by simp) p.2).bijective
    have hD (a : ℝ) (v : Qa ℝ (Fin 2)) :
        D (a, v) = D (a, 0) + B v := by
      have hDv : D (0, v) = B v := by
        have heq := mfderiv_comp p.2 ((hF.mdifferentiable (by simp)) p)
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id :
            Qs (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2))
              (fun q : aZ => (p.1, q)) p.2)
        rw [mfderiv_prod_right] at heq
        exact (congrArg (fun L => L v) heq).symm
      rw [← hDv, ← map_add]
      congr 1
      simp
    have hTD : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2))
        (𝓘(ℝ, ℝ).prod (𝓡 2)) T p =
        (ContinuousLinearMap.fst ℝ ℝ (Qa ℝ (Fin 2))).prod D := by
      rw [show T = (fun p : ℝ × aZ => (p.1, F p.1 p.2)) from rfl,
        mfderiv_prodMk mdifferentiableAt_fst ((hF.mdifferentiable (by simp)) p),
        mfderiv_fst]
      rfl
    rw [hTD]
    constructor
    · rintro ⟨a, v⟩ ⟨b, w⟩ h
      have hab : a = b := congrArg Prod.fst h
      subst b
      have hvw : B v = B w := by
        have hDw : D (a, v) = D (a, w) := congrArg Prod.snd h
        rw [hD a v, hD a w] at hDw
        exact add_left_cancel hDw
      exact Prod.ext rfl (hB.1 hvw)
    · rintro ⟨a, w⟩
      obtain ⟨v, hv⟩ := hB.2 (w - D (a, 0))
      refine ⟨(a, v), Prod.ext rfl ?_⟩
      change D (a, v) = w
      rw [hD, hv]
      abel
  let e : (ℝ × aZ) ≃ (ℝ × aZ) := Equiv.ofBijective T hbij
  have hTi : Qn (𝓘(ℝ, ℝ).prod (𝓡 2))
      (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ e.symm := by
    intro p
    have hinv := vcz (hT (e.symm p)) (hderiv (e.symm p))
      (Filter.Eventually.of_forall e.symm_apply_apply)
    change ContMDiffAt _ _ ∞ e.symm (e (e.symm p)) at hinv
    simpa only [e.apply_symm_apply] using hinv
  exact { toEquiv := e, contMDiff_toFun := hT, contMDiff_invFun := hTi }
@[simp] theorem jCk
    {F : ℝ → aZ → aZ}
    (hF : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × aZ => F p.1 p.2))
    (hFt : ∀ t : ℝ, ∃ g : Diffeomorph (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, g q = F t q) (p : ℝ × aZ) :
    ePy hF hFt p = (p.1, F p.1 p.2) := rfl
@[simp] theorem lnE
    {F : ℝ → aZ → aZ}
    (hF : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × aZ => F p.1 p.2))
    (hFt : ∀ t : ℝ, ∃ g : Diffeomorph (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, g q = F t q) (p : ℝ × aZ) :
    ((ePy hF hFt).symm p).1 = p.1 := by
  have h := congrArg Prod.fst ((ePy hF hFt).apply_symm_apply p)
  simpa only [jCk] using h
end PoincareMT.M25.abJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem bY.vhm
    {n : ℕ} {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {J I : Set ℝ} (G : bY n M J) {γ : ℝ → M}
    (hI : IsOpen I) (hγ : Qc 𝓘(ℝ) (𝓡 n) 1 γ I) :
    Qm (fun z : ℝ × ℝ =>
      (G.metric z.1).cV (γ z.2) (jV γ z.2)) (J ×ˢ I) := by
  have hbase : Qm (fun z : ℝ × ℝ => (z.1, γ z.2)) (J ×ˢ I) :=
    continuous_fst.continuousOn.prodMk
      (hγ.continuousOn.comp continuous_snd.continuousOn fun _ hz => hz.2)
  have hg := G.smooth.continuousOn.comp hbase (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have hv : Qm (fun z : ℝ × ℝ =>
      (⟨γ z.2, jV γ z.2⟩ : Qk (𝓡 n) M)) (J ×ˢ I) :=
    (M08.lli hI hγ).comp
      continuous_snd.continuousOn (fun _ hz => hz.2)
  have heval : Qm (fun z : ℝ × ℝ =>
      (⟨γ z.2, (G.metric z.1).inner (γ z.2)
        (jV γ z.2) (jV γ z.2)⟩ :
        Bundle.TotalSpace ℝ (Bundle.Trivial M ℝ))) (J ×ˢ I) :=
    hg.clm_bundle_apply₂ hv hv
  exact Real.continuous_sqrt.comp_continuousOn
    (((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp_continuousOn heval).snd)
theorem uO.vhk
    (F : uO.{u}) (b : F.alS)
    (s : ℝ) (hs : s ∈ (F.box b).interval)
    (γ : ℝ → (F.box b).carrier.carrier) (v : ℝ)
    (hγ : Qs 𝓘(ℝ) (𝓡 3) γ v) :
    (F.metric s).cV ((F.box b).forward s hs (γ v))
        (jV ((F.box b).forward s hs ∘ γ) v) =
      ((F.box b).flow.metric s).cV (γ v) (jV γ v) := by
  unfold RiemannianMetric.cV jV
  rw [mfderiv_comp v (((F.box b).aa6 s hs).mdifferentiable
    (by norm_num) (γ v)) hγ]
  exact congrArg Real.sqrt ((F.box b).amg s hs (γ v) _ _)
end PoincareMT
end
section
open Set Function Filter
open scoped Topology
universe u v
namespace PoincareMT.nF
variable (F : uO.{u}) {ι : Type v} (b : ι → F.alS)
    (t : ℝ) (ht : ∀ i, t ∈ (F.box (b i)).interval)
    (J : Set ℝ) (hJF : J ⊆ F.interval)
    (hJ : ∀ s ∈ J, ∀ i, s ∈ (F.box (b i)).interval)
noncomputable def oTe :
    J × range (dnJ F b t ht) → F.point :=
  fun z => ⟨z.1.val, cgr F b t z.1.val ht
    (hJ z.1.val z.1.property) (hJF z.1.property) z.2.val⟩
theorem vfV
    (htF : t ∈ F.interval)
    (cRD : ∃ V : Set ℝ, IsOpen V ∧ J = F.interval ∩ V) :
    Topology.IsOpenEmbedding (oTe F b t ht J hJF hJ) := by
  let U := range (dnJ F b t ht)
  let q : (Σ i, J × (F.box (b i)).carrier.carrier) → J × U := fun z =>
    (z.2.1, ⟨(F.box (b z.1)).forward t (ht z.1) z.2.2, ⟨⟨z.1, z.2.2⟩, rfl⟩⟩)
  have oTf (i : ι) : Topology.IsOpenEmbedding
      (fun z : J × (F.box (b i)).carrier.carrier => q ⟨i, z⟩) := by
    have hsp : Topology.IsOpenEmbedding (fun x : (F.box (b i)).carrier.carrier =>
        (⟨(F.box (b i)).forward t (ht i) x, ⟨⟨i, x⟩, rfl⟩⟩ : U)) :=
      Topology.IsOpenEmbedding.of_comp _
        (vhq F b t ht).isOpenEmbedding_subtypeVal
        ((F.box (b i)).az5 t (ht i))
    exact Topology.IsOpenEmbedding.id.prodMap hsp
  have hq : IsOpenQuotientMap q := by
    refine ⟨?_, continuous_sigma (fun i => (oTf i).continuous),
      isOpenMap_sigma.mpr (fun i => (oTf i).isOpenMap)⟩
    rintro ⟨s, x, ⟨⟨i, y⟩, hy⟩⟩
    refine ⟨⟨i, s, y⟩, ?_⟩
    exact Prod.ext rfl (Subtype.ext hy)
  let T := oTe F b t ht J hJF hJ
  have loP (i : ι) : (fun z : J × (F.box (b i)).carrier.carrier => T (q ⟨i, z⟩)) =
      (fun z => (⟨z.1.val, (F.box (b i)).forward z.1.val
        (hJ z.1.val z.1.property i) z.2⟩ : F.point)) := by
    funext z
    exact congrArg (fun x => (⟨z.1.val, x⟩ : F.point))
      (gyn F b t z.1.val ht (hJ z.1.val z.1.property)
        (hJF z.1.property) i z.2)
  have hcomp (i : ι) : Topology.IsOpenEmbedding
      (fun z : J × (F.box (b i)).carrier.carrier => T (q ⟨i, z⟩)) := by
    rw [loP]
    have hinc : Topology.IsOpenEmbedding
        (fun s : J => (⟨s.val, hJ s.val s.property i⟩ : (F.box (b i)).interval)) := by
      apply Topology.IsOpenEmbedding.inclusion (fun s hs => hJ s hs i)
      obtain ⟨V, hV, hJV⟩ := cRD
      have heq : (Subtype.val : (F.box (b i)).interval → ℝ) ⁻¹' J =
          (Subtype.val : (F.box (b i)).interval → ℝ) ⁻¹' V := by
        ext s
        change s.val ∈ J ↔ s.val ∈ V
        rw [hJV]
        have hsF : s.val ∈ F.interval := by
          obtain ⟨W, _, hW⟩ := (F.box (b i)).bi9
          exact ((Set.ext_iff.mp hW s.val).mp s.property).1
        exact and_iff_right hsF
      rw [heq]
      exact hV.preimage continuous_subtype_val
    exact (F.ctu (b i)).comp (hinc.prodMap .id)
  have hT : Continuous T := hq.continuous_comp_iff.mp
    (continuous_sigma fun i => (hcomp i).continuous)
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hT ?_
    (hq.isOpenMap_iff.mpr (isOpenMap_sigma.mpr fun i => (hcomp i).isOpenMap))
  rintro ⟨s, x⟩ ⟨s', y⟩ hxy
  have hs : s = s' := Subtype.ext (congrArg Sigma.fst hxy)
  subst s'
  have hval : cgr F b t s.val ht (hJ s.val s.property) (hJF s.property) x.val =
      cgr F b t s.val ht (hJ s.val s.property) (hJF s.property) y.val :=
    sigma_mk_injective (i := s.val) hxy
  exact Prod.ext rfl (Subtype.ext
    ((vhr F b t s.val ht (hJ s.val s.property)
      htF (hJF s.property)).injOn x.property y.property hval))
end PoincareMT.nF
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem RiemannianMetric.oO7
    {n : ℕ} {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {x y : M} {r : ℝ} (hy : y ∈ g.ball x r) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ Qn 𝓘(ℝ) (𝓡 n) 1 γ ∧
      g.pathELength γ 0 1 < ENNReal.ofReal r ∧
      γ =ᶠ[𝓝 0] (fun _ ↦ x) ∧ γ =ᶠ[𝓝 1] (fun _ ↦ y) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hy zero_lt_one
theorem uO.gxz
    (F : uO.{u}) (P : kD.{u}) (t : ℝ) :
    Continuous (fun x : (F.slice t).carrier ↦ F.scalar ⟨t, x⟩) := by
  exact (Proofs.M09.jAW (F.metric t) (F.connection t).v9
    (P.acO 3 (F.slice t).carrier (F.metric t) (F.connection t)).2.1).continuous
theorem cIf.vhA
    {F : uO.{u}} (P : kD.{u})
    {epsilon C Q t : ℝ}
    (ae8 : cIf F epsilon C Q t)
    (γ : ℝ → (F.slice t).carrier) (hγ : Qm γ (Set.Icc 0 1))
    (hstart : F.scalar ⟨t, γ 0⟩ ≤ Q) (j6 : Q < F.scalar ⟨t, γ 1⟩) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, F.scalar ⟨t, γ s⟩ = Q ∧
      ∀ v ∈ Set.Icc s 1,
        Nonempty (aRg (F := F) t (γ v) epsilon C) := by
  have hscalar : Qm (fun v ↦ F.scalar ⟨t, γ v⟩) (Set.Icc 0 1) :=
    (F.gxz P t).comp_continuousOn hγ
  obtain ⟨s, hs, heq, aw7⟩ :=
    gxA zero_le_one hscalar hstart j6
  refine ⟨s, hs, heq, ?_⟩
  intro v hv
  apply ae8
  rcases eq_or_lt_of_le hv.1 with hvs | hvs
  · simpa [← hvs] using heq.ge
  · exact (aw7 v ⟨hvs, hv.2⟩).le
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
theorem oS5 (F : uO.{u})
    {t t' : ℝ} (ht : t' = t)
    {U : Set (F.slice t).carrier} (hU : IsOpen U)
    (f : (F.slice t).carrier → (F.slice t').carrier)
    (hf : ∀ x ∈ U, (⟨t', f x⟩ : F.point) = ⟨t, x⟩)
    {x : (F.slice t).carrier} (hx : x ∈ U)
    (v w : Qd (𝓡 3) x) :
    (F.metric t').inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
      (mfderiv (𝓡 3) (𝓡 3) f x w) = (F.metric t).inner x v w := by
  subst t'
  have hid : EqOn f id U := fun y hy => eq_of_heq (Sigma.mk.inj_iff.mp (hf y hy)).2
  have heq : f =ᶠ[𝓝 x] id := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hid
  rw [heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)]
  simp only [mfderiv_id]
  change (F.metric t).inner (f x) v w = (F.metric t).inner x v w
  exact congrArg (fun y => (F.metric t).inner y v w) (hid hx)
theorem vgT {F : uO.{u}} {t epsilon : ℝ}
    (N : zS F t epsilon)
    (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (v w : aiK z) :
    avJ N.alC N.cO 0 z v w =
      N.scale⁻¹ ^ 2 * oP (F.metric t) N.cO z v w := by
  have hzero : 0 ∈ Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  have hzN : N.cO z ∈ N.carrier := by
    have heq := N.cO_eq (z.1, ⟨z.2, hz⟩)
    exact heq ▸ (N.coordinate (z.1, ⟨z.2, hz⟩)).property
  simp only [avJ, dif_pos hzero,
    abI.abL, oP]
  congr 1
  exact oS5 F (by simp) N.rO
    (N.alC.forward 0 hzero) (N.bWY hzero) hzN _ _
theorem oST {F : uO.{u}} {t epsilon : ℝ}
    (N : zS F t epsilon) :
    es0 (F.metric t) epsilon N.scale N.cO := by
  have hzero : 0 ∈ Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := N.aj0
  refine ⟨jCL ⟨hsmooth 0 hzero, bound, hbound,
    nQ 0 hzero⟩ (vgT N)⟩
noncomputable def bPt {F : uO.{u}} {t epsilon : ℝ}
    (N : zS F t epsilon) (hepsilon : epsilon < 1 / 2) :
    d9 (F.metric t) where
  epsilon := epsilon
  epsilon_pos := N.epsilon_pos
  aiJ := hepsilon
  scale := N.scale
  iO := N.iO
  center := N.center
  connection := F.connection t
  aiy := N.aiy
  aye := N.bII
  carrier := N.carrier
  rO := N.rO
  coordinate := N.coordinate
  cO := N.cO
  cO_eq := N.cO_eq
  acz := N.acz
  dD := N.dD
  aa3 := fun x hx => ⟨mem_univ _, N.aa3 x hx⟩
  dD_left := N.dD_left
  dD_right := by
    intro x hx
    apply Subtype.ext
    exact (N.cO_eq _).trans (N.dD_right x hx)
  afX := N.afX
  lK := N.lK
  amF := N.amF
  aay := N.aay
  abQ := N.abQ
  aj0 := oST N
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qp M] [Qv M] [T3Space M]
  {g : RiemannianMetric 3 M}
def vuo {X : Set M} (R : fhY g X) : Prop :=
  match R with
  | .cRN _ _ _ _ _ _ => False
  | .dCc _ _ => False
  | .cRO _ _ _ _ => True
  | .dRQ _ _ => True
  | .iG _ => True
  | .fibration _ => True
theorem vq2
    (H : avV g) (D : aO g)
    (R : cIv g H)
    {x y : M} (hx : x ∈ H.X) (hy : y ∈ H.X)
    (abo : H.aan ^ 2 * D.aF x < D.aF y) :
    vuo R.region := by
  obtain ⟨R, lV⟩ := R
  cases R with
  | cRN kind N N' component hunion an4 =>
      change False
      obtain ⟨_, _, hC, hC'⟩ := lV
      have hconn : IsPreconnected (N.carrier ∪ N'.carrier) :=
        hunion ▸ component.connected.isPreconnected
      have hbound := N.lrO N' D hC hC'
        (N.vuq N' hconn)
        (hunion ▸ an4 hx) (hunion ▸ an4 hy)
      exact (not_lt_of_ge hbound) abo
  | dCc N an4 =>
      change False
      obtain ⟨_, hC⟩ := lV
      have hxN := an4 hx
      have hyN := an4 hy
      have hbound := N.lrO N D hC hC ⟨x, hxN, hxN⟩
        (Or.inl hxN) (Or.inl hyN)
      exact (not_lt_of_ge hbound) abo
  | cRO _ _ _ _ => trivial
  | dRQ _ _ => trivial
  | iG _ => trivial
  | fibration _ => trivial
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nJ
open nF
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qp M] [Qv M]
  [T3Space M] {g : RiemannianMetric 3 M}
theorem vhN (N : nJ g) (D : aO g)
    {B Q : ℝ} (hB : N.aan ≤ B) (hQ : 0 < Q)
    {p : M} (hp : p ∈ N.carrier) (hQp : Q ≤ D.aF p) :
    ∃ c ∈ N.core,
      0 < D.aF c ∧
      D.aF c < B * D.aF p ∧
      D.aF p < B * D.aF c ∧
      (∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = c ∧
        Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
        MapsTo γ (Icc (0 : ℝ) 1) N.carrier ∧
        g.pathELength γ 0 1 < ENNReal.ofReal (B * Q ^ (-1 / 2 : ℝ))) ∧
      (∃ γ : ℝ → M, γ 0 = c ∧ γ 1 = p ∧
        Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
        MapsTo γ (Icc (0 : ℝ) 1) N.carrier ∧
        g.pathELength γ 0 1 < ENNReal.ofReal (B * Q ^ (-1 / 2 : ℝ))) := by
  obtain ⟨c, hc⟩ := N.aA1
  have hcN := N.d8q hc
  obtain ⟨bound, _, hratio⟩ := N.aKj
  have hbounded : BddAbove (range (fun z : N.carrier =>
      N.connection.aF z.1)) := by
    refine ⟨bound * N.connection.aF p, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hratio p hp z.1 z.2
  have vuy : D.aF p ≤
      aem g N.connection N.carrier := by
    rw [← N.connection.d8o D p]
    exact le_csSup hbounded ⟨⟨p, hp⟩, rfl⟩
  have aoK := Real.rpow_le_rpow_of_nonpos hQ (hQp.trans vuy)
    (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
  have aR9 :
      ENNReal.ofReal (N.aan *
        aem g N.connection N.carrier ^ (-1 / 2 : ℝ)) ≤
      ENNReal.ofReal (B * Q ^ (-1 / 2 : ℝ)) := by
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left aoK N.axN.le).trans
      (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hQ.le _))
  have hdiam : aog g N.carrier <
      ENNReal.ofReal (B * Q ^ (-1 / 2 : ℝ)) :=
    N.aPT.trans_le aR9
  have hpc : adk g N.carrier p c ≤ aog g N.carrier :=
    le_sSup ⟨(⟨p, hp⟩, ⟨c, hcN⟩), rfl⟩
  have hcp : adk g N.carrier c p ≤ aog g N.carrier :=
    le_sSup ⟨(⟨c, hcN⟩, ⟨p, hp⟩), rfl⟩
  exact ⟨c, hc, N.jEs D hcN,
    N.c05 D hB hp hcN, N.c05 D hB hcN hp,
    dRK g (hpc.trans_lt hdiam),
    dRK g (hcp.trans_lt hdiam)⟩
end PoincareMT.nJ
end
section
open Set Filter
namespace PoincareMT.nF.iG
universe u
theorem vpT
    {X : ℕ → Type u} {d q : ∀ k, X k → ℝ} {A : ℝ}
    (hinterior : ∀ r < A, cAR d q r)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (x : ∀ j, X (φ j))
    (hx : ∀ j, d (φ j) (x j) < A + 1 / ((j : ℝ) + 1) ∧
      (j : ℝ) < q (φ j) (x j)) :
    ∀ n : ℕ, ∃ j : ℕ,
      A - 1 / ((n : ℝ) + 1) < d (φ j) (x j) := by
  intro n
  by_contra hnot
  push Not at hnot
  let r : ℝ := A - 1 / (2 * ((n : ℝ) + 1))
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hr : r < A := by
    dsimp [r]
    have : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    linarith
  obtain ⟨K, hK⟩ := hinterior r hr
  have hKφ : ∀ᶠ j : ℕ in atTop,
      ∀ y : X (φ j), d (φ j) y < r → q (φ j) y ≤ K :=
    hφ.tendsto_atTop.eventually hK
  have hJ : ∀ᶠ j : ℕ in atTop, K < (j : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop K)
  obtain ⟨j, hjK, hj⟩ := (hKφ.and hJ).exists
  have bOo : d (φ j) (x j) ≤ A - 1 / ((n : ℝ) + 1) := hnot j
  have hdr : d (φ j) (x j) < r := by
    dsimp [r]
    have hden : (n : ℝ) + 1 < 2 * ((n : ℝ) + 1) := by linarith
    have kF : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt hn hden
    linarith
  have hq := hjK (x j) hdr
  exact (not_lt_of_ge hq) (hj.trans (hx j).2)
end PoincareMT.nF.iG
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem aaz.oTp
    {ε : ℝ} (C : aaz g ε) {i j : ℤ}
    (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active) (hij : i ≤ j)
    {s : ℝ} (hs : s < ε⁻¹) :
    closure ((C.b9 i).region (-ε⁻¹) s) ∩ (C.b9 j).carrier ⊆
      (C.b9 i).carrier := by
  intro x hx
  rcases hij.eq_or_lt with rfl | hij
  · exact hx.2
  obtain ⟨c, hc, hdis⟩ := C.bcp i hi j hj hij
  have hcN : -(C.b9 i).epsilon⁻¹ < c := by
    rw [C.aaX i hi]
    exact hc.1
  have hsN : s < (C.b9 i).epsilon⁻¹ := by
    rwa [C.aaX i hi]
  let K : Set M := (C.b9 i).cO '' (univ ×ˢ Icc c s)
  have hK : Ql K := (C.b9 i).cIn hcN hsN
  have hinter : (C.b9 i).region (-ε⁻¹) s ∩ (C.b9 j).carrier ⊆ K := by
    intro y hy
    have hcy : c ≤ ((C.b9 i).dD y).2 := by
      by_contra h
      exact Set.disjoint_left.mp hdis hy.2 ⟨hy.1.1, hy.1.2.1, lt_of_not_ge h⟩
    exact ⟨(C.b9 i).dD y, ⟨mem_univ _, hcy, hy.1.2.2.le⟩,
      (C.b9 i).aif hy.1.1⟩
  have hxK : x ∈ K := by
    by_contra hxnot
    obtain ⟨y, hyO, hyW⟩ := mem_closure_iff.mp hx.1 ((C.b9 j).carrier \ K)
      ((C.b9 j).rO.sdiff hK.isClosed) ⟨hx.2, hxnot⟩
    exact hyO.2 (hinter ⟨hyW, hyO.1⟩)
  exact (C.b9 i).ctQ hcN hsN hxK
theorem auu.vhO {X : Set M}
    (T : auu g X) {i : ℤ} (hi : IsLeast T.chain.shape.active i)
    {s : ℝ} (bkN : -T.epsilon⁻¹ < s) (btx : s < T.epsilon⁻¹) :
    frontier ((T.chain.b9 i).region (-T.epsilon⁻¹) s) ∩ T.carrier =
      (T.chain.b9 i).cO '' (univ ×ˢ ({s} : Set ℝ)) := by
  let N := T.chain.b9 i
  have hε : N.epsilon = T.epsilon := T.chain.aaX i hi.1
  have hW : IsOpen (N.region (-T.epsilon⁻¹) s) := N.aKS _ _
  ext x
  constructor
  · intro hx
    have an3 : x ∈ closure (N.region (-T.epsilon⁻¹) s) :=
      frontier_subset_closure hx.1
    have hxnot : x ∉ N.region (-T.epsilon⁻¹) s := (hW.frontier_eq ▸ hx.1).2
    have hxT : x ∈ ⋃ j : {j // j ∈ T.chain.shape.active},
        (T.chain.b9 j.1).carrier := T.aCZ_chain_union ▸ hx.2
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hxT
    have hxN : x ∈ N.carrier :=
      T.chain.oTp hi.1 j.2 (hi.2 j.2)
        btx ⟨an3, hxj⟩
    have hlo : -T.epsilon⁻¹ < (N.dD x).2 := by
      simpa only [hε] using (N.aa3 x hxN).2.1
    have hhi : (N.dD x).2 < T.epsilon⁻¹ := by
      simpa only [hε] using (N.aa3 x hxN).2.2
    have ju : (N.dD x).2 = s := by
      rcases lt_trichotomy (N.dD x).2 s with hlt | heq | hgt
      · exact False.elim (hxnot ⟨hxN, hlo, hlt⟩)
      · exact heq
      · obtain ⟨y, enp, hyW⟩ := mem_closure_iff.mp an3
          (N.region s T.epsilon⁻¹) (N.aKS _ _) ⟨hxN, hgt, hhi⟩
        exact False.elim ((not_lt_of_ge hyW.2.2.le) enp.2.1)
    exact ⟨N.dD x, ⟨mem_univ _, ju⟩,
      N.aif hxN⟩
  · rintro ⟨z, hz, rfl⟩
    have hzs : z.2 = s := hz.2
    have hzN : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [hε, hzs]
      exact ⟨bkN, btx⟩
    have bxJ : z ∈ closure (univ ×ˢ Ioo (-T.epsilon⁻¹) s) := by
      rw [closure_prod_eq, closure_univ, closure_Ioo bkN.ne]
      exact ⟨mem_univ _, by rw [hzs]; exact ⟨bkN.le, le_rfl⟩⟩
    have hcont : ContinuousAt N.cO z :=
      N.acz.continuousOn.continuousAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hzN⟩)
    have himage : N.cO '' (univ ×ˢ Ioo (-T.epsilon⁻¹) s) ⊆
        N.region (-T.epsilon⁻¹) s := by
      rintro y ⟨w, hw, rfl⟩
      have hwN : w.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
        rw [hε]
        exact ⟨hw.2.1, hw.2.2.trans btx⟩
      refine ⟨N.btu w hwN, ?_⟩
      rw [N.b1l w hwN]
      exact hw.2
    have an3 : N.cO z ∈ closure (N.region (-T.epsilon⁻¹) s) :=
      closure_mono himage (hcont.continuousWithinAt.mem_closure_image bxJ)
    have hxnot : N.cO z ∉ N.region (-T.epsilon⁻¹) s := by
      intro hxW
      have hlt := hxW.2.2
      rw [N.b1l z hzN, hzs] at hlt
      exact (lt_irrefl s) hlt
    refine ⟨hW.frontier_eq.symm ▸ And.intro an3 hxnot, ?_⟩
    rw [T.aCZ_chain_union]
    exact mem_iUnion.mpr ⟨⟨i, hi.1⟩, N.btu z hzN⟩
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nF
set_option maxHeartbeats 1600000 in
theorem vmE
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (q : M)
    (V : Set (EuclideanSpace ℝ (Fin 3))) (hV : IsOpen V) [Nonempty V]
    (hcenter : extChartAt (𝓡 3) q q ∈ V)
    (htarget : V ⊆ (extChartAt (𝓡 3) q).target)
    (tau : ℝ) (kB : 0 < tau) :
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∀ (F : bY 3 V (Icc (-tau) 0)),
      (∀ (x : V) v w, (F.metric 0).inner x v w =
        g.c7 (extChartAt (𝓡 3) q).symm x v w) →
      (∀ t ∈ Icc (-tau) 0, ∀ x : V, (F.connection t).aaO x) →
      ∀ {U : Set M}, IsOpen U → q ∈ U → Nonempty (oUL g U q) := by
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  intro F d7 aKe U hU hq
  let c := extChartAt (𝓡 3) q
  have hcq : c.symm (c q) = q := extChartAt_to_inv q
  have hc : ContinuousAt c.symm (c q) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target q))).continuousAt
  have hpre : c.symm ⁻¹' U ∈ 𝓝 (c q) :=
    hc.preimage_mem_nhds (hcq.symm ▸ hU.mem_nhds hq)
  obtain ⟨rho, jD, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hV.mem_nhds hcenter) hpre)
  let W := ball (c q) rho
  have hW : IsOpen W := isOpen_ball
  have hWV : W ⊆ V := fun _ hx => (hball hx).1
  have hWU : ∀ x ∈ W, c.symm x ∈ U := fun _ hx => (hball hx).2
  have hw : c q ∈ W := mem_ball_self jD
  let : Nonempty W := ⟨⟨c q, hw⟩⟩
  let : ConnectedSpace W := Subtype.connectedSpace
    ((convex_ball (c q) rho).isConnected ⟨c q, hw⟩)
  let := hW.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hW.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  let j : W → V := fun x => ⟨x.val, hWV x.property⟩
  have hj : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j :=
    Poincare.ifb hW hV hWV
  let F' := F.cQ6 W hW j hj
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M ∞ := {
    toPartialEquiv := c.symm
    open_source := isOpen_extChartAt_target q
    open_target := isOpen_extChartAt_source q
    contMDiffOn_toFun := contMDiffOn_extChartAt_symm q
    contMDiffOn_invFun := by
      change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) q)
        (extChartAt (𝓡 3) q).source
      simpa only [extChartAt_source] using
        (contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞) (x := q)) }
  let e : W → M := fun x => c.symm x.val
  have he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e := by
    intro x
    exact (Poincare.bHw (𝓡 3) W hW ∞ x).comp (𝓡 3) M
      (d.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (htarget (hWV x.property)))
  have hinj : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    exact c.symm.injOn (htarget (hWV x.property)) (htarget (hWV y.property)) hxy
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let C : d5.{0} 3 := {
    carrier := W
    topologicalSpace := inferInstance
    measurableSpace := inferInstance
    borelSpace := inferInstance
    chartedSpace := hW.isOpenEmbedding_subtypeVal.singletonChartedSpace
    isManifold := inferInstance
    t2Space := inferInstance
    t3Space := inferInstance
    abd := inferInstance
    connected := isConnected_univ }
  refine ⟨{
    carrier := C
    duration := tau
    cRJ := kB
    flow := F'
    embedding := e
    bCJ := he.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
    aRj := he
    image_subset := ?_
    captures := ?_
    oUl := ?_
    nonnegative := ?_ }⟩
  · rintro _ ⟨x, rfl⟩
    exact hWU x.val x.property
  · exact ⟨⟨c q, hw⟩, hcq⟩
  · intro x v w
    have hdj := Poincare.oRz (𝕜 := ℝ) hW hV hWV x
    have aSG : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → EuclideanSpace ℝ (Fin 3)) x =
        ContinuousLinearMap.id ℝ _ := mfderiv_extChartAt_self
    have hde (z : EuclideanSpace ℝ (Fin 3)) :
        mfderiv (𝓡 3) (𝓡 3) e x z = mfderiv (𝓡 3) (𝓡 3) c.symm x.val z := by
      have hd := mfderiv_comp_apply x
        ((d.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (htarget (hWV x.property))).mdifferentiableAt
          (by simp))
        ((Poincare.bHw (𝓡 3) W hW ∞ x).mdifferentiableAt
          (by simp)) z
      change mfderiv (𝓡 3) (𝓡 3) e x z = mfderiv (𝓡 3) (𝓡 3) c.symm x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → EuclideanSpace ℝ (Fin 3)) x z) at hd
      rw [aSG] at hd
      exact hd
    change g.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) =
      (F.metric 0).inner (j x) (mfderiv (𝓡 3) (𝓡 3) j x v) (mfderiv (𝓡 3) (𝓡 3) j x w)
    rw [hdj]
    change g.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) =
      (F.metric 0).inner (j x) v w
    rw [d7, hde, hde]
    rfl
  · intro t ht x
    exact ((F'.connection t).bOd
      (F.connection t) isOpen_univ hj.contMDiff.contMDiffOn
      (fun _ _ _ _ => rfl) (mem_univ x)).2 (aKe t ht (j x))
end PoincareMT.nF
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M]
omit [Qg (𝓡 3) ∞ M] in
theorem idS (U : TopologicalSpace.Opens M)
    (hne : Nonempty U) :
    Qc (𝓡 3) (𝓡 3) ∞
      (U.openPartialHomeomorphSubtypeCoe hne).symm (U : Set M) := by
  let e := U.openPartialHomeomorphSubtypeCoe hne
  intro y hy
  have heq : (Subtype.val ∘ e.symm) =ᶠ[𝓝 y] (id : M → M) := by
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    exact e.right_inv (by simpa only [e,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] using hz)
  apply ContMDiffAt.contMDiffWithinAt
  apply (ContMDiffAt.subtypeVal_comp_iff U e.symm y).mp
  exact contMDiffAt_id.congr_of_eventuallyEq heq
omit [Qg (𝓡 3) ∞ M] in
theorem c0U (U : TopologicalSpace.Opens M) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → M) := by
  intro x
  let hne : Nonempty U := ⟨x⟩
  let e := U.openPartialHomeomorphSubtypeCoe hne
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3) U M ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := by
      exact (contMDiff_subtype_val (I := 𝓡 3) (U := U)).contMDiffOn
    contMDiffOn_invFun := by
      change ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target
      rw [show e.target = (U : Set M) from
        U.openPartialHomeomorphSubtypeCoe_target hne]
      exact idS U hne }
  change IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ d x
  refine ⟨d, ?_, Set.eqOn_refl _ _⟩
  · change x ∈ e.source
    simp only [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source, mem_univ]
def ag0 (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M) :
    RiemannianMetric 3 U :=
  g.atF (Subtype.val : U → M)
    (c0U U)
@[simp] theorem gxB (g : RiemannianMetric 3 M)
    (U : TopologicalSpace.Opens M) (x : U) (v w : Qd (𝓡 3) x) :
    (ag0 g U).inner x v w =
      g.inner (x : M)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x w) := rfl
theorem jDW (g : RiemannianMetric 3 M)
    (U : TopologicalSpace.Opens M) {η : ℝ → U} {a b : ℝ} (hab : a ≤ b)
    (hη : Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc a b)) :
    (ag0 g U).pathELength η a b =
      g.pathELength (Subtype.val ∘ η) a b := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : U → Type _) :=
    ⟨(ag0 g U).toRiemannianMetric⟩
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp only [RiemannianMetric.pathELength, Manifold.pathELength_self]
  have vsG (x : M) (v : Qd (𝓡 3) x) :
      ENNReal.ofReal (g.cV x v) = ‖v‖ₑ := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have vsH (x : U) (v : Qd (𝓡 3) x) :
      ENNReal.ofReal ((ag0 g U).cV x v) = ‖v‖ₑ := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  change Manifold.pathELength (𝓡 3) η a b =
    Manifold.pathELength (𝓡 3) (Subtype.val ∘ η) a b
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
    Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a b) t := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc hab t ht
  have hi : Qs (𝓡 3) (𝓡 3) (Subtype.val : U → M) (η t) :=
    (contMDiff_subtype_val (I := 𝓡 3) (U := U) (n := 1)).mdifferentiable one_ne_zero (η t)
  rw [mfderiv_comp_mfderivWithin t hi
    (hη.mdifferentiableOn one_ne_zero t ht) huniq]
  rw [← vsH, ← vsG]
  rfl
theorem gxJ (g : RiemannianMetric 3 M)
    (U : TopologicalSpace.Opens M) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) (U : Set M)) :
    ∃ η : ℝ → U, Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc a b) ∧
      EqOn (Subtype.val ∘ η) γ (Icc a b) ∧
      (ag0 g U).pathELength η a b = g.pathELength γ a b := by
  let hne : Nonempty U := ⟨⟨γ a, hγU ⟨le_rfl, hab⟩⟩⟩
  let e := U.openPartialHomeomorphSubtypeCoe hne
  let η := e.symm ∘ γ
  have hη : Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc a b) :=
    ((idS U hne).of_le (by simp)).comp hγ hγU
  have heq : EqOn (Subtype.val ∘ η) γ (Icc a b) := by
    intro t ht
    exact e.right_inv (by simpa only [e,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] using hγU ht)
  refine ⟨η, hη, heq, ?_⟩
  rw [jDW g U hab hη]
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.pathELength_congr heq
theorem a2Z (g : RiemannianMetric 3 M)
    (U : TopologicalSpace.Opens M) (p q : U) :
    (ag0 g U).edist p q =
      adk g (U : Set M) (p : M) (q : M) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : U → Type _) :=
    ⟨(ag0 g U).toRiemannianMetric⟩
  apply le_antisymm
  · rw [adk]
    apply le_sInf
    rintro L ⟨γ, hγ, h0, h1, hγU, rfl⟩
    obtain ⟨η, hη, heq, uj⟩ := gxJ g U
      zero_le_one hγ (fun t ht => hγU ⟨t, ht, rfl⟩)
    rw [← uj]
    apply Manifold.riemannianEDist_le_pathELength hη _ _ zero_le_one
    · exact Subtype.ext ((heq (by norm_num)).trans h0)
    · exact Subtype.ext ((heq (by norm_num)).trans h1)
  · apply le_of_forall_gt_imp_ge_of_dense
    intro l hl
    obtain ⟨η, h0, h1, hη, hlen⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt hl
    have hpush : Qc 𝓘(ℝ, ℝ) (𝓡 3) 1
        (Subtype.val ∘ η) (Icc (0 : ℝ) 1) :=
      (contMDiff_subtype_val (I := 𝓡 3) (U := U)).comp_contMDiffOn hη
    have hle := bIS g zero_le_one hpush
      (fun t (_ : t ∈ Icc (0 : ℝ) 1) => (η t).property)
    rw [← jDW g U zero_le_one hη] at hle
    simpa only [Function.comp_apply, h0, h1] using hle.trans hlen.le
end PoincareMT.nF
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M]
theorem oWl (g : RiemannianMetric 3 M)
    {U : Set M} {γ : ℝ → M} {a b : ℝ}
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1))
    (hγU : MapsTo γ (Icc (0 : ℝ) 1) U) (hab : a < b) :
    ∃ σ : ℝ → M, σ a = γ 0 ∧ σ b = γ 1 ∧
      Qn 𝓘(ℝ, ℝ) (𝓡 3) 1 σ ∧ MapsTo σ univ U ∧
      g.pathELength σ a b = g.pathELength γ 0 1 ∧
      σ =ᶠ[𝓝 a] (fun _ => γ 0) ∧ σ =ᶠ[𝓝 b] (fun _ => γ 1) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨a', haa', ha'b⟩ := exists_between hab
  obtain ⟨b', ha'b', hb'b⟩ := exists_between ha'b
  let η (t : ℝ) : ℝ := Real.smoothTransition ((b' - a')⁻¹ * (t - a'))
  have hzero (t : ℝ) (ht : t < a') : η t = 0 := by
    simp only [η, Real.smoothTransition.zero_iff_nonpos]
    apply mul_nonpos_of_nonneg_of_nonpos
    · simpa using ha'b'.le
    · linarith
  have hone (t : ℝ) (ht : b' < t) : η t = 1 := by
    simp only [η, Real.smoothTransition.eq_one_iff_one_le, inv_mul_eq_div]
    rw [one_le_div₀] <;> linarith
  have hη : MapsTo η univ (Icc (0 : ℝ) 1) := by
    intro t _
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨γ ∘ η, by simp [hzero a haa'], by simp [hone b hb'b], ?_,
    hγU.comp hη, ?_, ?_, ?_⟩
  · rw [← contMDiffOn_univ]
    apply hγ.comp
    · rw [contMDiffOn_univ, contMDiff_iff_contDiff]
      fun_prop
    · exact hη
  · rw [← hzero a haa', ← hone b hb'b]
    apply Manifold.pathELength_comp_of_monotoneOn hab.le
    · apply Monotone.monotoneOn
      apply Real.smoothTransition.monotone.comp
      intro t u htu
      dsimp only
      gcongr
    · simp only [η]
      apply (ContDiff.contDiffOn _).differentiableOn one_ne_zero
      fun_prop
    · rw [hzero a haa', hone b hb'b]
      exact hγ.mdifferentiableOn one_ne_zero
  · filter_upwards [Iio_mem_nhds haa'] with t ht
    simp [hzero t ht]
  · filter_upwards [Ioi_mem_nhds hb'b] with t ht
    simp [hone t ht]
theorem fhD (g : RiemannianMetric 3 M)
    {U : Set M} {α β : ℝ → M}
    (hα : Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 α (Icc (0 : ℝ) 1))
    (hβ : Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 β (Icc (0 : ℝ) 1))
    (hαU : MapsTo α (Icc (0 : ℝ) 1) U)
    (hβU : MapsTo β (Icc (0 : ℝ) 1) U) (hjoin : α 1 = β 0) :
    ∃ σ : ℝ → M, σ 0 = α 0 ∧ σ 1 = β 1 ∧
      Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 σ (Icc (0 : ℝ) 1) ∧
      MapsTo σ (Icc (0 : ℝ) 1) U ∧
      g.pathELength σ 0 1 = g.pathELength α 0 1 + g.pathELength β 0 1 := by
  classical
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨α', hα0, _, hα', vso, dbw, _, jEd⟩ :=
    oWl g hα hαU zero_lt_one
  obtain ⟨β', _, hβ2, hβ', vsq, dQS, vsr, _⟩ :=
    oWl g hβ hβU one_lt_two
  have hmatch : α' =ᶠ[𝓝 (1 : ℝ)] β' := by
    have vss : α' =ᶠ[𝓝 (1 : ℝ)] (fun _ => β 0) := by
      simpa only [hjoin] using jEd
    exact vss.trans vsr.symm
  let τ := piecewise (Iic (1 : ℝ)) α' β'
  have hτ : Qn 𝓘(ℝ, ℝ) (𝓡 3) 1 τ :=
    hα'.piecewise_Iic hβ' hmatch
  have hτU : MapsTo τ univ U := by
    intro t _
    by_cases ht : t ≤ 1
    · simp only [τ, piecewise, mem_Iic, if_pos ht]
      exact vso (mem_univ t)
    · simp only [τ, piecewise, mem_Iic, if_neg ht]
      exact vsq (mem_univ t)
  have hτ0 : τ 0 = α 0 := by simp [τ, hα0]
  have hτ2 : τ 2 = β 1 := by simp [τ, hβ2]
  have fO : g.pathELength τ 0 1 = g.pathELength α' 0 1 := by
    apply Manifold.pathELength_congr
    intro t ht
    simp [τ, ht.2]
  have kJ : g.pathELength τ 1 2 = g.pathELength β' 1 2 := by
    apply Manifold.pathELength_congr_Ioo
    intro t ht
    simp [τ, not_le.mpr ht.1]
  have lso : g.pathELength τ 0 2 =
      g.pathELength α 0 1 + g.pathELength β 0 1 := by
    calc
      g.pathELength τ 0 2 = g.pathELength τ 0 1 + g.pathELength τ 1 2 :=
        (Manifold.pathELength_add zero_le_one one_le_two).symm
      _ = g.pathELength α 0 1 + g.pathELength β 0 1 := by
        rw [fO, kJ, dbw, dQS]
  obtain ⟨σ, h0, h1, hσ, hσU, c1d⟩ :=
    d8p g zero_le_two hτ.contMDiffOn
      (fun t _ => hτU (mem_univ t))
  exact ⟨σ, h0.trans hτ0, h1.trans hτ2, hσ, hσU, c1d.trans lso⟩
theorem oWm (g : RiemannianMetric 3 M)
    {U : Set M} {γ α : ℝ → M} {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hα : Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 α (Icc (0 : ℝ) 1))
    (hαU : MapsTo α (Icc (0 : ℝ) 1) U)
    (hα0 : α 0 = γ c) (hα1 : α 1 = γ d) :
    ∃ σ : ℝ → M, σ 0 = γ a ∧ σ 1 = γ b ∧
      Qc 𝓘(ℝ, ℝ) (𝓡 3) 1 σ (Icc (0 : ℝ) 1) ∧
      MapsTo σ (Icc (0 : ℝ) 1) U ∧
      g.pathELength σ 0 1 =
        g.pathELength γ a c + g.pathELength α 0 1 + g.pathELength γ d b := by
  have hleft : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl (hcd.trans hdb)
  have hright : Icc d b ⊆ Icc a b := Icc_subset_Icc (hac.trans hcd) le_rfl
  obtain ⟨β, hβ0, hβ1, hβ, hβU, dQS⟩ :=
    d8p g hac (hγ.mono hleft) (fun _ ht => hγU (hleft ht))
  obtain ⟨η, hη0, hη1, hη, hηU, vsu⟩ :=
    d8p g hdb (hγ.mono hright) (fun _ ht => hγU (hright ht))
  obtain ⟨τ, hτ0, hτ1, hτ, hτU, lso⟩ :=
    fhD g hβ hα hβU hαU (hβ1.trans hα0.symm)
  obtain ⟨σ, hσ0, hσ1, hσ, hσU, c1d⟩ :=
    fhD g hτ hη hτU hηU ((hτ1.trans hα1).trans hη0.symm)
  refine ⟨σ, (hσ0.trans hτ0).trans hβ0, hσ1.trans hη1, hσ, hσU, ?_⟩
  rw [c1d, lso, dQS, vsu]
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.nF
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [T2Space M]
private theorem vrX
    (g : RiemannianMetric n M) (D : aO g)
    (Q : ℝ) (hQ : 0 < Q)
    (x : M) (v : Fin 4 → Qd (𝓡 n) x) :
    (M13.aol D Q hQ).wX x v =
      Q * D.wX x v := by
  have h := M13.d4j g (M13.ado g Q hQ)
    (Diffeomorph.refl (𝓡 n) M ∞) Q
    (M13.aNS g Q hQ) D
    (M13.aol D Q hQ) x
    (v 0) (v 1) (v 2) (v 3)
  change (M13.aol D Q hQ).jW x
      (mfderiv (𝓡 n) (𝓡 n) id x (v 0))
      (mfderiv (𝓡 n) (𝓡 n) id x (v 1))
      (mfderiv (𝓡 n) (𝓡 n) id x (v 2))
      (mfderiv (𝓡 n) (𝓡 n) id x (v 3)) =
        Q * D.jW x (v 0) (v 1) (v 2) (v 3) at h
  simp only [mfderiv_id] at h
  change (M13.aol D Q hQ).jW x
      (v 0) (v 1) (v 2) (v 3) =
        Q * D.jW x (v 0) (v 1) (v 2) (v 3) at h
  exact h
omit [T2Space M] in
private theorem vrY
    (g : RiemannianMetric n M) {k : ℕ}
    (T : r6 n M k) (c : ℝ) (x : M) :
    g.acp (fun y v => c * T y v) x =
      |c| * g.acp T x := by
  unfold RiemannianMetric.acp
  calc
    Real.sqrt (∑ a : Fin k → Fin (Module.finrank ℝ (Qd (𝓡 n) x)),
        (c * T x (fun i => g.orthonormalBasis x (a i))) ^ 2) =
      Real.sqrt (c ^ 2 * ∑ a : Fin k → Fin (Module.finrank ℝ (Qd (𝓡 n) x)),
        (T x (fun i => g.orthonormalBasis x (a i))) ^ 2) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          ring
    _ = Real.sqrt (c ^ 2) *
        Real.sqrt (∑ a : Fin k → Fin (Module.finrank ℝ (Qd (𝓡 n) x)),
          (T x (fun i => g.orthonormalBasis x (a i))) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg c)]
    _ = |c| * g.acp T x := by
          rw [Real.sqrt_sq_eq_abs]
          rfl
theorem vrZ
    (g : RiemannianMetric n M) (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) (m : ℕ) (x : M)
    (v : Fin (4 + m) → Qd (𝓡 n) x) :
    (M13.aol D Q hQ).aaC
        (M13.aol D Q hQ).wX m x v =
      Q * D.aaC D.wX m x v := by
  induction m generalizing x with
  | zero =>
      simpa only [aO.aaC,
        Nat.add_zero] using vrX g D Q hQ x v
  | succ m ih =>
      let DQ := M13.aol D Q hQ
      have hsmooth : vX
          (D.aaC D.wX m) :=
          D.bdw
            D.enb m
      have hlin := aO.d41 DQ
        hsmooth Q
      have hfun : DQ.aaC
          DQ.wX m =
          (fun y z => Q * D.aaC
            D.wX m y z) := by
        funext y z
        exact ih y z
      simp only [aO.aaC] at hlin ⊢
      rw [hfun]
      rw [hlin]
      rfl
theorem oS4
    (g : RiemannianMetric n M) (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) (m : ℕ) (x : M) :
    (M13.aol D Q hQ).aah m x =
      Q * (Real.sqrt Q)⁻¹ ^ (4 + m) * D.aah m x := by
  let DQ := M13.aol D Q hQ
  let S := D.aaC D.wX m
  have z8 : DQ.aaC DQ.wX m =
      (fun y v => Q * S y v) := by
    funext y v
    exact vrZ g D Q hQ m y v
  have hS : vX S :=
    D.bdw
      D.enb m
  obtain ⟨A, hA⟩ := hS.1 x
  have hnorm := vr0 g (M13.ado g Q hQ)
    (Diffeomorph.refl (𝓡 n) M ∞) Q hQ (M13.aNS g Q hQ)
    S S x (by
      intro v
      change S x v = S x (fun i =>
        mfderiv (𝓡 n) (𝓡 n) id x (v i))
      have vr1 : (fun i => mfderiv (𝓡 n) (𝓡 n) id x (v i)) = v := by
        funext i
        simp only [mfderiv_id]
        rfl
      rw [vr1]) A hA
  have hfx : (Diffeomorph.refl (𝓡 n) M ∞) x = x := rfl
  rw [hfx] at hnorm
  change RiemannianMetric.acp (M13.ado g Q hQ)
      (DQ.aaC DQ.wX m) x = _
  rw [z8, vrY, abs_of_pos hQ, hnorm]
  simp only [S, aO.aah]
  ring
end PoincareMT.nF
end
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem oW7 (N : d9 g) {a b : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hab : a < b) (hb : b < N.epsilon⁻¹) :
    closure (N.region a b) = N.cO '' (univ ×ˢ Icc a b) := by
  have hcl : closure ((univ : Set aZ) ×ˢ Ioo a b) = univ ×ˢ Icc a b := by
    rw [closure_prod_eq, closure_univ, closure_Ioo hab.ne]
  have hcompact : Ql (closure ((univ : Set aZ) ×ˢ Ioo a b)) := by
    rw [hcl]
    exact isCompact_univ.prod isCompact_Icc
  have hcont : Qm N.cO
      (closure ((univ : Set aZ) ×ˢ Ioo a b)) := by
    rw [hcl]
    exact N.acz.continuousOn.mono
      (fun _ hz => ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩)
  rw [N.oSd ha.le hb.le]
  have hh := image_closure_of_isCompact hcompact hcont
  rw [hcl] at hh
  exact hh.symm
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem vos
    (l : List (d9 g)) (fallback : d9 g) (ε : ℝ)
    (aaD : (Icc (0 : ℤ) (l.length - 1)).Nonempty)
    (axq : Set (d9 g))
    (hsource : ∀ i ∈ Icc (0 : ℤ) (l.length - 1),
      ∃ N ∈ axq,
        (ca9 l fallback i).btt N)
    (oQ : ∀ i ∈ Icc (0 : ℤ) (l.length - 1),
      (ca9 l fallback i).epsilon = ε)
    (aDj : ∀ i ∈ Icc (0 : ℤ) (l.length - 1),
        ∀ j ∈ Icc (0 : ℤ) (l.length - 1), i ≠ j →
          (ca9 l fallback i).center ≠
            (ca9 l fallback j).center)
    (u6 : ∀ i ∈ Icc (0 : ℤ) (l.length - 1),
        i + 1 ∈ Icc (0 : ℤ) (l.length - 1) →
        d8v (ca9 l fallback i)
          (ca9 l fallback (i + 1)) ε)
    (j8 : ∀ i ∈ Icc (0 : ℤ) (l.length - 1),
        ∀ j ∈ Icc (0 : ℤ) (l.length - 1), i < j →
          ∃ s ∈ Ioo (-ε⁻¹) 0,
            Disjoint (ca9 l fallback j).carrier
              ((ca9 l fallback i).region (-ε⁻¹) s)) :
    ∃ C : aaz g ε,
      C.shape = ae6.finite 0 (l.length - 1) ∧
        C.b9 = ca9 l fallback ∧ C.axq = axq := by
  let active : Set ℤ := Icc (0 : ℤ) (l.length - 1)
  let N : ℤ → d9 g := ca9 l fallback
  let C : aaz g ε :=
    { shape := ae6.finite 0 (l.length - 1)
      b9 := N
      axq := axq
      selected := by
        intro i hi
        exact hsource i hi
      aBj := by
        simpa only [ae6.active] using aaD
      aaX := by
        intro i hi
        exact oQ i hi
      boJ := by
        intro i hi j hj hij
        exact aDj i hi j hj hij
      aX5 := by
        intro i hi hnext
        exact (u6 i hi hnext).aX5
      aBY := by
        intro i hi hnext
        exact (u6 i hi hnext).aBY
      aGi := by
        intro i hi hnext
        exact (u6 i hi hnext).aGi
      bcp := by
        intro i hi j hj hij
        exact j8 i hi j hj hij
      bkI := by
        intro i hi hnext
        exact (u6 i hi hnext).bkI }
  exact ⟨C, rfl, rfl, rfl⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.nF.iG
theorem vi7
    {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qg (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon) (x : N.model.carrier)
    (a b c d : Qd (𝓡 3) x) :
    N.aCP.jW x a b c d =
      N.afY.inner x a c * N.afY.inner x b d -
        N.afY.inner x b c * N.afY.inner x a d := by
  let : Bundle.RiemannianBundle
      (Qd (𝓡 3) : N.model.carrier → Type _) :=
    ⟨N.afY.toRiemannianMetric⟩
  let E := Qd (𝓡 3) x
  let B : LinearMap.BilinForm ℝ E :=
    LinearMap.mk₂ ℝ (fun u v => N.afY.inner x u v)
      (fun u v w => by simp only [map_add, add_apply])
      (fun r v w => by simp only [map_smul, smul_apply])
      (fun u v w => by simp only [map_add])
      (fun r v w => by simp only [map_smul])
  let T := PoincareMT.M13.crx N.aCP x -
    vjn B
  have hT (u v w z : E) : T u v w z =
      N.aCP.jW x u v w z -
        (N.afY.inner x u w * N.afY.inner x v z -
          N.afY.inner x v w * N.afY.inner x u z) := by
    rfl
  have fO (u v w z : E) : T u v w z = -T v u w z := by
    rw [hT, hT, M04.awa N.aCP x u v w z]
    ring
  have hpair (u v w z : E) : T u v w z = T w z u v := by
    rw [hT, hT, M04.cf3 N.aCP x,
      N.afY.symm x w u, N.afY.symm x z v,
      N.afY.symm x z u, N.afY.symm x w v]
    ring
  have bFz (u v w z : E) :
      T u v w z + T v w u z + T w u v z = 0 := by
    simp only [hT]
    rw [N.afY.symm x v u, N.afY.symm x w u,
      N.afY.symm x w v]
    linarith only [M04.cqY N.aCP x u v w z]
  have hunit (u v : E)
      (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) : T u v u v = 0 := by
    have huu : N.afY.inner x u u = 1 := by
      change inner ℝ u u = 1
      rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hvv : N.afY.inner x v v = 1 := by
      change inner ℝ v v = 1
      rw [real_inner_self_eq_norm_sq, hv, one_pow]
    have huv' : N.afY.inner x u v = 0 := by
      change inner ℝ u v = 0
      exact huv
    have bW7 : N.afY.inner x v u = 0 := by
      rw [N.afY.symm x v u, huv']
    have h := N.bPl x u v ⟨huu, hvv, huv⟩
    simp only [aO.oH, huu, hvv, huv',
      one_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, div_one] at h
    rw [hT, h, huu, hvv, bW7, huv', mul_zero]
    norm_num
  exact sub_eq_zero.mp (vjo T fO hpair bFz hunit a b c d)
end PoincareMT.nF.iG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology Uniformity
universe u
namespace PoincareMT.nF.iG
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M]
open PoincareMT.aaI
noncomputable def lpn
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon) (j : ℕ)
    (x : N.model.carrier) : ℝ :=
  N.afY.acp
    (N.aCP.aaC
      (fun y v => N.scale * bax g N.forward y v -
        N.afY.inner y (v 0) (v 1)) j) x
theorem lpp
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    (horder : 2 ≤ ⌊epsilon⁻¹⌋₊)
    (x : N.model.carrier) (j : ℕ) (hj : j ≤ 2) :
    lpn N j x < epsilon := by
  obtain ⟨bound, hbound, d7⟩ := N.aj0
  simpa [lpn] using
    (oTA N.afY N.aCP
      (fun y v => N.scale * bax g N.forward y v)
      ⌊epsilon⁻¹⌋₊ j x (hj.trans horder) N.epsilon_pos (d7 x) hbound)
noncomputable def aFc (J : afh 3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    EuclideanSpace.proj j (J.1.inverse (EuclideanSpace.proj i)) *
      byo J (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)
theorem ctD
    {J : afh 3} (hJ : J.1.IsInvertible) :
    Qi ℝ ∞ aFc J := by
  unfold aFc
  have hI : Qi ℝ ∞
      (fun K : afh 3 => K.1.inverse) J :=
    hJ.contDiffAt_map_inverse.comp J contDiffAt_fst
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  have hentry : Qi ℝ ∞
      (fun K : afh 3 =>
        EuclideanSpace.proj j (K.1.inverse (EuclideanSpace.proj i))) J := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp J
      (hI.clm_apply contDiffAt_const)
  exact hentry.mul (etz hJ
    (EuclideanSpace.basisFun (Fin 3) ℝ i)
    (EuclideanSpace.basisFun (Fin 3) ℝ j))
theorem vij
    {J : afh 3} (hJ : J.1.IsInvertible)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ K : afh 3, dist K J < eta →
        |aFc K - aFc J| < delta := by
  have hcont : ContinuousAt aFc J :=
    (ctD hJ).continuousAt
  obtain ⟨eta, jh, hK⟩ := (Metric.continuousAt_iff.mp hcont) delta hdelta
  refine ⟨eta, jh, ?_⟩
  intro K hdist
  have be0 := hK hdist
  simpa [Real.dist_eq] using be0
theorem llF
    {K : Set (afh 3)} (hK : Ql K)
    (loq : ∀ J ∈ K, J.1.IsInvertible)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ J ∈ K, ∀ L : afh 3, dist L J < eta →
        |aFc L - aFc J| < delta := by
  have afe : ∀ J ∈ K, ContinuousAt aFc J := by
    intro J hJ
    exact (ctD (loq J hJ)).continuousAt
  have huniform :
      {p : afh 3 × afh 3 |
        p.1 ∈ K → dist (aFc p.1)
          (aFc p.2) < delta} ∈
        𝓤 (afh 3) := by
    exact hK.uniformContinuousAt_of_continuousAt aFc
      afe (Metric.dist_mem_uniformity hdelta)
  obtain ⟨eta, jh, iJ⟩ := Metric.mem_uniformity_dist.mp huniform
  refine ⟨eta, jh, ?_⟩
  intro J hJ L hLJ
  have hp : ((J, L) : afh 3 × afh 3) ∈
      {p : afh 3 × afh 3 |
        p.1 ∈ K → dist (aFc p.1)
          (aFc p.2) < delta} := by
    exact iJ (by simpa [dist_comm] using hLJ)
  simpa [Real.dist_eq, abs_sub_comm] using hp hJ
theorem vik
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    (D : aO g)
    {delta : ℝ} (_hdelta : 0 < delta) (ae2U : delta < 1)
    (lZ : ∀ x ∈ N.carrier,
      |D.aF x / N.scale - 6| < delta) :
    ∀ x ∈ N.carrier,
      ∀ y ∈ N.carrier, D.aF x ≤ 2 * D.aF y := by
  intro x hx y hy
  have ae2V := abs_lt.mp (lZ x hx)
  have vil := abs_lt.mp (lZ y hy)
  have jg : 0 < N.scale := N.iO
  have d8r : D.aF x / N.scale < 7 := by
    linarith
  have fGV : 5 < D.aF y / N.scale := by
    linarith
  have ae2W : D.aF x < 7 * N.scale := by
    exact (div_lt_iff₀ jg).mp d8r
  have ae2X : 5 * N.scale < D.aF y := by
    exact (lt_div_iff₀ jg).mp fGV
  linarith
theorem aO.vim
    {n : ℕ} {X : Type u} [Qb X]
    [Qe (Qa ℝ (Fin n)) X]
    [Qg (𝓡 n) ∞ X] [T2Space X]
    {g : RiemannianMetric n X} (D : aO g) (x : X)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qd (𝓡 n) x)) :
    D.aF x = ∑ i, ∑ j,
      (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j *
        D.e4 x (b i) (b j) := by
  let : Bundle.RiemannianBundle
      (Qd (𝓡 n) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact cew (M13.a9V D x) b
    (g.orthonormalBasis x)
theorem RiemannianMetric.oSI {n : ℕ}
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n)) (i j : Fin n) :
    g.aJA x i j =
      (Matrix.of (fun a b => g.inner x
        (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)))⁻¹ i j := by
  let : Bundle.RiemannianBundle
      (Qd (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := congrArg (fun v : Qd (𝓡 n) x =>
      EuclideanSpace.proj j v)
    ((g.orthonormalBasis x).sum_repr'
      ((g.inner x).inverse (EuclideanSpace.proj i)))
  have hp (k : Fin (Module.finrank ℝ (Qd (𝓡 n) x))) :
      inner ℝ (g.orthonormalBasis x k)
          ((g.inner x).inverse (EuclideanSpace.proj i)) =
        EuclideanSpace.proj i (g.orthonormalBasis x k) := by
    change g.inner x (g.orthonormalBasis x k)
      ((g.inner x).inverse (EuclideanSpace.proj i)) = _
    rw [g.symm, (g.akx x).self_apply_inverse]
    rfl
  have hexp : g.aJA x i j =
      ∑ k, EuclideanSpace.proj i (g.orthonormalBasis x k) *
        EuclideanSpace.proj j (g.orthonormalBasis x k) := by
    simpa only [OrthonormalBasis.repr_apply_apply, hp, map_sum, map_smul,
      smul_eq_mul, RiemannianMetric.aJA] using h.symm
  rw [hexp]
  convert! kVG
      (show Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x) from
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (g.orthonormalBasis x) i j using 1
theorem vio
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))}
    (D : aO g) (x : Qa ℝ (Fin 3)) :
    aFc (aax g.jd x) =
      D.aF x := by
  rw [aO.vim D x
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp only [aFc, ePR D]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact RiemannianMetric.oSI g x i j
theorem dBB
    {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qg (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    {U : Set (Qa ℝ (Fin 3))} (hU : IsOpen U)
    {e : Qa ℝ (Fin 3) → M}
    (he : Qc (𝓡 3) (𝓡 3) ∞ e U)
    (hi : ∀ y ∈ U,
      (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible)
    {x : Qa ℝ (Fin 3)} (hx : x ∈ U) :
    aFc (aax (g.c7 e) x) =
      D.aF (e x) := by
  have hcoeff : Qj ℝ ∞ (g.c7 e) U := fun y hy =>
    (g.aii
      (he.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  obtain ⟨gE, DE, V, hV, hxV, hVU, heq⟩ :=
    RiemannianMetric.aIZ hU hx
      (g.c7 e) hcoeff
      (fun y _ u v => g.symm (e y) _ _)
      (fun y hy w hw => by
        apply g.pos (e y)
        intro hz
        apply hw
        apply (hi y hy).injective
        rw [map_zero]
        convert! hz using 1)
  have d7 (y : Qa ℝ (Fin 3)) (hy : y ∈ V)
      (u v : Qa ℝ (Fin 3)) :
      gE.inner y u v = g.inner (e y)
        (mfderiv (𝓡 3) (𝓡 3) e y u)
        (mfderiv (𝓡 3) (𝓡 3) e y v) :=
    congrArg (fun B => B u v) (heq y hy)
  have hB : gE.jd =ᶠ[𝓝 x]
      g.c7 e := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact heq y hy
  rw [← aaI.dnM hB,
    vio DE]
  exact DE.av9 D hV (he.mono hVU)
    d7 hxV
end PoincareMT.nF.iG
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nF
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private theorem vie
    {F : ℝ × aZ → E₃}
    (hF : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E₃) ∞ F)
    {V : Set E₃} (hV : IsOpen V) {r : E₃ → aZ}
    (hr : Qc 𝓘(ℝ, E₃) (𝓡 2) ∞ r V)
    {ρ : E₃ → ℝ} (hρ : Qu ℝ ∞ ρ) (hρV : tsupport ρ ⊆ V) (t₀ : ℝ) :
    Qu ℝ ∞ (fun p : ℝ × E₃ =>
      ρ p.2 • (F (p.1, r p.2) - F (t₀, r p.2))) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p.2 ∈ tsupport ρ
  · have hrp : Qo 𝓘(ℝ, ℝ × E₃) (𝓡 2) ∞ (fun y => r y.2) p :=
      (hr.contMDiffAt (hV.mem_nhds (hρV hp))).comp p
        (contDiff_snd.contMDiff.contMDiffAt)
    have hFt : Qo 𝓘(ℝ, ℝ × E₃) 𝓘(ℝ, E₃) ∞
        (fun y : ℝ × E₃ => F (y.1, r y.2)) p :=
      hF.contMDiffAt.comp p (contDiff_fst.contMDiff.contMDiffAt.prodMk hrp)
    have hF₀ : Qo 𝓘(ℝ, ℝ × E₃) 𝓘(ℝ, E₃) ∞
        (fun y : ℝ × E₃ => F (t₀, r y.2)) p :=
      hF.contMDiffAt.comp p (contMDiffAt_const.prodMk hrp)
    exact (hρ.comp contDiff_snd).contDiffAt.smul (hFt.contDiffAt.sub hF₀.contDiffAt)
  · have hz : (fun y : ℝ × E₃ => ρ y.2) =ᶠ[𝓝 p] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hp).comp_tendsto continuous_snd.continuousAt
    apply (contDiffAt_const (c := (0 : E₃))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    change ρ y.2 = 0 at hy
    simp only [hy, zero_smul]
theorem vif
    {F : ℝ × aZ → E₃}
    (hF : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E₃) ∞ F)
    (t₀ : ℝ) (U : Set E₃)
    (hlocal : ∀ q : aZ, ∃ (V : Set E₃) (r : E₃ → aZ),
      IsOpen V ∧ F (t₀, q) ∈ V ∧ V ⊆ U ∧
      Qc 𝓘(ℝ, E₃) (𝓡 2) ∞ r V ∧
      ∀ z : aZ, F (t₀, z) ∈ V → r (F (t₀, z)) = z) :
    ∃ (D : ℝ × E₃ → E₃) (K : Set E₃),
      Qu ℝ ∞ D ∧ Ql K ∧ K ⊆ U ∧
      (∀ t : ℝ, tsupport (fun x => D (t, x)) ⊆ K) ∧
      (∀ x : E₃, D (t₀, x) = 0) ∧
      ∀ (t : ℝ) (q : aZ), F (t₀, q) + D (t, F (t₀, q)) = F (t, q) := by
  classical
  choose V r hVo hVq hVU hr hret using hlocal
  have cri (q : aZ) : ∃ W : Set E₃,
      IsOpen W ∧ F (t₀, q) ∈ W ∧ closure W ⊆ V q ∧ Ql (closure W) := by
    obtain ⟨W, hWo, hqW, hWV, hWc⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton (hVo q)
        (singleton_subset_iff.mpr (hVq q))
    exact ⟨W, hWo, hqW (mem_singleton _), hWV, hWc⟩
  choose W hWo hWq hWV hWc using cri
  have hF₀ : Qn (𝓡 2) 𝓘(ℝ, E₃) ∞ (fun q => F (t₀, q)) :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have himage : Ql (range (fun q : aZ => F (t₀, q))) := by
    simpa only [image_univ] using isCompact_univ.image hF₀.continuous
  obtain ⟨s, hs⟩ := himage.elim_finite_subcover W hWo (by
    rintro x ⟨q, rfl⟩
    exact mem_iUnion.mpr ⟨q, hWq q⟩)
  let J : Type := {q : aZ // q ∈ s}
  let W' : J → Set E₃ := fun j => W j.1
  have hcover : range (fun q : aZ => F (t₀, q)) ⊆ ⋃ j : J, W' j := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, hxq⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, E₃)) himage.isClosed W' (fun j => hWo j.1) hcover
  let K : Set E₃ := ⋃ j : J, closure (W' j)
  have hK : Ql K := isCompact_iUnion (fun j : J => hWc j.1)
  have hKU : K ⊆ U := by
    intro x hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    exact hVU j.1 (hWV j.1 hxj)
  let D : ℝ × E₃ → E₃ := fun p =>
    ∑ j : J, ρ j p.2 • (F (p.1, r j.1 p.2) - F (t₀, r j.1 p.2))
  have hD : Qu ℝ ∞ D := by
    apply ContDiff.sum
    intro j _
    exact vie hF (hVo j.1) (hr j.1)
      (ρ j).contMDiff.contDiff
      (fun x hx => hWV j.1 (subset_closure (hρ j hx))) t₀
  have hsupport (t : ℝ) : tsupport (fun x => D (t, x)) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    have hz (j : J) : ρ j x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hxρ
      exact hxK (mem_iUnion.mpr ⟨j, subset_closure (hρ j hxρ)⟩)
    exact hx (by simp [D, hz])
  have hzero (x : E₃) : D (t₀, x) = 0 := by simp [D]
  refine ⟨D, K, hD, hK, hKU, hsupport, hzero, ?_⟩
  intro t q
  have hsum : (∑ j : J, ρ j (F (t₀, q))) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_range_self q)
  have hterm (j : J) :
      ρ j (F (t₀, q)) •
        (F (t, r j.1 (F (t₀, q))) - F (t₀, r j.1 (F (t₀, q)))) =
      ρ j (F (t₀, q)) • (F (t, q) - F (t₀, q)) := by
    by_cases hz : ρ j (F (t₀, q)) = 0
    · simp only [hz, zero_smul]
    · have hxρ : F (t₀, q) ∈ tsupport (ρ j) := subset_closure hz
      rw [hret j.1 q (hWV j.1 (subset_closure (hρ j hxρ)))]
  change F (t₀, q) +
    ∑ j : J, ρ j (F (t₀, q)) •
      (F (t, r j.1 (F (t₀, q))) - F (t₀, r j.1 (F (t₀, q)))) = _
  simp_rw [hterm]
  rw [← Finset.sum_smul, hsum, one_smul]
  abel
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
theorem iih (q : G.Point) :
    G.e9.aou q (G.e9.ajt q) = 0 := by
  apply Subtype.ext
  change (G.e9.aou q (G.e9.ajt q)).val = 0
  rw [G.e9.cRj]
  have htime : (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW q
      (G.e9.ajt q)) = (1 : ℝ) := G.e9.ajt_normalized q
  change G.e9.ajt q -
    (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW q
      (G.e9.ajt q)) • G.e9.ajt q = 0
  rw [htime, one_smul, sub_self]
theorem d80 (R : agU G p)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    R.zP s = G.e9.aou (R.curve s)
      (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) R.curve
        (nU τ₁ τ₂) s (1 : ℝ)) := by
  rw [R.a5B s hs, map_add, map_smul,
    iih, smul_zero, zero_add]
  exact (G.e9.bIL (R.curve s)
    (R.zP s)).symm
theorem gzV (R : agU G p) :
    Qc (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (E := G.Horizontal) (R.curve s) (R.zP s))
      (nU τ₁ τ₂) := by
  have ahM : Real.sqrt τ₁ < Real.sqrt τ₂ :=
    Real.sqrt_lt_sqrt p.akW p.ad4
  have hv := (R.smooth.mono R.adn).gzW
    (uniqueDiffOn_Icc ahM) (1 : ℝ) (k := ∞) (by simp)
  have hp : Qn (gI n).tangent
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Qk (gI n) G.Point =>
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := G.Horizontal) v.proj
          (G.e9.aou v.proj v.2)) :=
    G.e9.b5W
  have r8 := hp.comp_contMDiffOn hv
  apply r8.congr
  intro s hs
  exact congrArg (fun v : G.Horizontal (R.curve s) =>
    Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) v)
      (d80 R hs)
theorem dCl (R : agU G p) :
    Nonempty (ahK G R.curve
      (nU τ₁ τ₂) R.zP) :=
  dok (Real.sqrt_lt_sqrt p.akW p.ad4)
    (gzV R)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
theorem iix (j5 : aaM.{u} n)
    (R : agU G p) (H : ℝ × ℝ → G.Point) {r : ℝ} (hr : 0 < r)
    (hH : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ H
      (nU a b ×ˢ Ioo (-r) r))
    (lB : ∀ s ∈ nU a b, ∀ v ∈ Ioo (-r) r,
      G.e9.rW (H (s, v)) = T - s ^ 2)
    (hzero : ∀ s ∈ nU a b, H (s, 0) = R.curve s) :
    ∃ V : aoo G p R, V.afZ = Ioo (-r) r ∧
      ∀ s ∈ nU a b, ∀ v, V.wJ s v = H (s, v) := by
  classical
  let K : ℝ × ℝ → G.Point := fun z =>
    if z.1 ∈ nU a b then H z else R.curve z.1
  have heq (s : ℝ) (hs : s ∈ nU a b) (v : ℝ) : K (s, v) = H (s, v) :=
    if_pos hs
  have hK : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ K
      (nU a b ×ˢ Ioo (-r) r) :=
    hH.congr (fun z hz => heq z.1 hz.1 z.2)
  have htime (s : ℝ) (hs : s ∈ nU a b) (v : ℝ)
      (hv : v ∈ Ioo (-r) r) : G.e9.rW (K (s, v)) = T - s ^ 2 := by
    rw [heq s hs v, lB s hs v hv]
  have hcenter (s : ℝ) : K (s, 0) = R.curve s := by
    by_cases hs : s ∈ nU a b
    · exact (heq s hs 0).trans (hzero s hs)
    · exact if_neg hs
  exact ⟨gzQ j5 R K r hr hK htime hcenter, rfl, heq⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem lxM (E : acB G T x)
    {U : Set (G.Horizontal x)} {O : Set G.Point} {η : ℝ} (hη : 0 ≤ η)
    (w7 : ∀ W ∈ U, ∀ σ ∈ Icc 0 η,
      (W, Real.sqrt σ) ∈ E.domain ∧ E.gamma W (Real.sqrt σ) ∈ O) :
    let metric := G.e9.q8.toRiemannianMetric
    letI : NormedAddCommGroup (G.Horizontal x) :=
      (metric.toCore x).toNormedAddCommGroupOfTopology
        (metric.continuousAt x) (metric.isVonNBounded x)
    letI : InnerProductSpace ℝ (G.Horizontal x) :=
      .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, G.Horizontal x)) (gI n) ∞
      (fun z : ℝ × G.Horizontal x => E.gamma z.2 z.1) (Icc 0 (Real.sqrt η) ×ˢ U) ∧
      ∀ W ∈ U, ∀ s ∈ Icc 0 (Real.sqrt η),
        (W, s) ∈ E.domain ∧ E.gamma W s ∈ O := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  have hmap (W : G.Horizontal x) (hW : W ∈ U) (s : ℝ)
      (hs : s ∈ Icc 0 (Real.sqrt η)) : (W, s) ∈ E.domain ∧ E.gamma W s ∈ O := by
    have hsη : s ^ 2 ≤ η := ((sq_le_sq₀ hs.1 (Real.sqrt_nonneg η)).mpr hs.2).trans_eq
      (Real.sq_sqrt hη)
    simpa only [Real.sqrt_sq hs.1] using w7 W hW (s ^ 2) ⟨sq_nonneg s, hsη⟩
  have hE : ContMDiffOn ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ)))
      (gI n) ∞ (fun z => E.gamma z.1 z.2) E.domain := E.dCi
  exact ⟨hE.comp (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn
    (fun z hz => (hmap z.2 hz.2 z.1 hz.1).1), hmap⟩
theorem vJc (E : acB G T x)
    (b : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b)
    {U K : Set (G.Horizontal x)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {O : Set G.Point} (hlift : ContMDiffOn (gI n) (gI n) ∞ lift O)
    {η : ℝ} (hη : 0 < η)
    (w7 : ∀ W ∈ U, ∀ σ ∈ Icc 0 η,
      (W, Real.sqrt σ) ∈ E.domain ∧ E.gamma W (Real.sqrt σ) ∈ O) :
    let metric := G.e9.q8.toRiemannianMetric
    letI : NormedAddCommGroup (G.Horizontal x) :=
      (metric.toCore x).toNormedAddCommGroupOfTopology
        (metric.continuousAt x) (metric.isVonNBounded x)
    letI : InnerProductSpace ℝ (G.Horizontal x) :=
      .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
    ContDiffOn ℝ ∞ (fun z : ℝ × G.Horizontal x => (lift (E.gamma z.2 z.1)).2.val)
      (Icc 0 (Real.sqrt η) ×ˢ U) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ W ∈ K, ∀ s ∈ Icc 0 (Real.sqrt η),
        ‖derivWithin (fun r => (lift (E.gamma W r)).2.val) (Icc 0 (Real.sqrt η)) s‖ ≤ M := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  obtain ⟨hγ, hmap⟩ := lxM E hη.le w7
  have hL := hlift.comp hγ (fun z hz => (hmap z.2 hz.2 z.1 hz.1).2)
  have hv : ContMDiff (𝓡 n) (𝓡 n) ∞
      (Subtype.val : G.jN.wA b → EuclideanSpace ℝ (Fin n)) :=
    contMDiff_subtype_val
  have jU : ContDiffOn ℝ ∞
      (fun z : ℝ × G.Horizontal x => (lift (E.gamma z.2 z.1)).2.val)
      (Icc 0 (Real.sqrt η) ×ˢ U) := by
    have h := hv.comp_contMDiffOn (fun z hz => (hL z hz).snd)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffOn
  exact ⟨jU, jU.vFa
    (uniqueDiffOn_Icc (Real.sqrt_pos.mpr hη)) isCompact_Icc hU hK hKU⟩
theorem vJd
    (j5 : aaM.{u} n) (E : acB G T x)
    {U K : Set (G.Horizontal x)} (hU : IsOpen U) (hK : Ql K) (hKU : K ⊆ U)
    {O : Set G.Point} {η : ℝ} (hη : 0 < η)
    (w7 : ∀ W ∈ U, ∀ σ ∈ Icc 0 η,
      (W, Real.sqrt σ) ∈ E.domain ∧ E.gamma W (Real.sqrt σ) ∈ O) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ W ∈ K, ∀ s ∈ Icc 0 (Real.sqrt η),
      a4q G (E.gamma W) (Icc 0 (Real.sqrt η)) s ≤ A := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qf (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  have hγ := (lxM E hη.le w7).1
  have hd := ijg j5
    (uniqueDiffOn_Icc (Real.sqrt_pos.mpr hη)) hU hγ
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hd.continuousOn.mono (fun _ hz => ⟨hz.1, hKU hz.2⟩))
  refine ⟨max A 0, le_max_right _ _, ?_⟩
  intro W hW s hs
  have h := hA (s, W) ⟨hs, hW⟩
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (le_max_left _ _))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p) (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n))
noncomputable def c1p (z : ℝ × ℝ) : G.Point :=
  (G.jN.cylinder b).tol9 ((lift (R.curve z.1)).1,
    (G.jN.wA b).bCZ (lift (R.curve z.1)).2 (z.2 • η z.1))
noncomputable def bI1 (z : ℝ × ℝ) : G.Point := by
  classical
  exact if z.1 ∈ tsupport η then c1p R b lift η z else R.curve z.1
theorem d83 {z : ℝ × ℝ} (hz : z.1 ∉ tsupport η) :
    bI1 R b lift η z = R.curve z.1 := by
  simp only [bI1, if_neg hz]
theorem eQI {z : ℝ × ℝ}
    (hz : (G.jN.cylinder b).tol9 (lift (R.curve z.1)) = R.curve z.1) :
    bI1 R b lift η z = c1p R b lift η z := by
  by_cases hs : z.1 ∈ tsupport η
  · simp only [bI1, if_pos hs]
  · rw [d83 R b lift η hs]
    simp only [c1p, image_eq_zero_of_notMem_tsupport hs, smul_zero,
      TopologicalSpace.Opens.cIL, Prod.mk.eta]
    exact hz.symm
theorem vzL
    (hsrc : ∀ s ∈ tsupport η,
      (G.jN.cylinder b).tol9 (lift (R.curve s)) = R.curve s) (s : ℝ) :
    bI1 R b lift η (s, 0) = R.curve s := by
  by_cases hs : s ∈ tsupport η
  · rw [eQI R b lift η (hsrc s hs)]
    simp only [c1p, zero_smul, TopologicalSpace.Opens.cIL,
      Prod.mk.eta, hsrc s hs]
  · exact d83 R b lift η hs
theorem vzK
    (lB : ∀ s ∈ tsupport η, (lift (R.curve s)).1.val =
      G.e9.rW (R.curve s)) {s v : ℝ}
    (hs : s ∈ nU τ₁ τ₂) :
    G.e9.rW (bI1 R b lift η (s, v)) = T - s ^ 2 := by
  by_cases hsupport : s ∈ tsupport η
  · simp only [bI1, if_pos hsupport, c1p,
      (G.jN.cylinder b).asE, lB s hsupport, R.ay6 s hs]
  · rw [d83 R b lift η hsupport, R.ay6 s hs]
theorem vzP {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qc (gI n) (gI n) ∞ lift U)
    (hη : Qu ℝ ∞ η) {z : ℝ × ℝ}
    (hs : z.1 ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) (hz : R.curve z.1 ∈ U)
    (hshift : (lift (R.curve z.1)).2.val + z.2 • η z.1 ∈ G.jN.wA b) :
    Qo ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (c1p R b lift η) z := by
  have hR : Qo ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun w : ℝ × ℝ => R.curve w.1) z :=
    ((R.smooth.mono R.adn _ (Ioo_subset_Icc_self hs)).contMDiffAt
      (Icc_mem_nhds hs.1 hs.2)).comp z contMDiffAt_fst
  have hL := ((hlift _ hz).contMDiffAt (hU.mem_nhds hz)).comp z hR
  have hv : Qo ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
      (𝓘(ℝ, Qa ℝ (Fin n))) ∞ (fun w : ℝ × ℝ => w.2 • η w.1) z :=
    contMDiffAt_snd.smul (hη.contMDiff.contMDiffAt.comp z contMDiffAt_fst)
  have hS := (((G.jN.wA b).dCp _ hshift).contMDiffAt
    ((G.jN.wA b).d84.mem_nhds hshift)).comp z
      (hL.snd.prodMk hv)
  exact (G.jN.cylinder b).smooth.contMDiffAt.comp z (hL.fst.prodMk hS)
theorem vzJ {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qc (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Qu ℝ ∞ η)
    (hsupport : tsupport η ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hsrc : ∀ s ∈ tsupport η, R.curve s ∈ U) {P : Set ℝ}
    (hshift : ∀ s ∈ tsupport η, ∀ v ∈ P,
      (lift (R.curve s)).2.val + v • η s ∈ G.jN.wA b) :
    Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (bI1 R b lift η) (nU τ₁ τ₂ ×ˢ P) := by
  have hbase : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun z : ℝ × ℝ => R.curve z.1) (nU τ₁ τ₂ ×ˢ P) :=
    (R.smooth.mono R.adn).comp contMDiffOn_fst (fun _ hz => hz.1)
  intro z hz
  by_cases d85 : z.1 ∈ tsupport η
  · have hs := hsupport d85
    have hR : Qo ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
        (fun w : ℝ × ℝ => R.curve w.1) z :=
      ((R.smooth.mono R.adn _ (Ioo_subset_Icc_self hs)).contMDiffAt
        (Icc_mem_nhds hs.1 hs.2)).comp z contMDiffAt_fst
    have heq : bI1 R b lift η =ᶠ[𝓝 z] c1p R b lift η := by
      filter_upwards [hR.continuousAt.preimage_mem_nhds (hU.mem_nhds (hsrc _ d85))]
        with w hw
      exact eQI R b lift η (hright _ hw)
    exact ((vzP R b lift η hU hlift hη hs (hsrc _ d85)
      (hshift _ d85 _ hz.2)).congr_of_eventuallyEq heq).contMDiffWithinAt
  · have heq : bI1 R b lift η =ᶠ[𝓝 z] fun w => R.curve w.1 := by
      filter_upwards [((isClosed_tsupport η).isOpen_compl.preimage continuous_fst).mem_nhds
        d85] with w hw
      exact d83 R b lift η hw
    exact (hbase z hz).congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p)
noncomputable def cRS (s : ℝ)
    (Y Z DY DZ : G.Horizontal (R.curve s)) : ℝ :=
  let q := R.curve s
  let A := cAy R s
  G.e9.q8.inner q DY DZ -
    byg G.wC q Y A Z A +
    2 * s * dRX G q A Y Z +
    2 * s ^ 2 * dRY G q Y Z -
    4 * s * cA0 G q Y A Z
noncomputable def aIn {Y Z : ∀ s, G.Horizontal (R.curve s)}
    (EY : ahK G R.curve (nU τ₁ τ₂) Y)
    (EZ : ahK G R.curve (nU τ₁ τ₂) Z) (s : ℝ) : ℝ :=
  cRS R s (Y s) (Z s)
    (as7 G R.curve (nU τ₁ τ₂) Y EY s)
    (as7 G R.curve (nU τ₁ τ₂) Z EZ s)
noncomputable def cA2 {Y : ∀ s, G.Horizontal (R.curve s)}
    (EY : ahK G R.curve (nU τ₁ τ₂) Y)
    (Z : ∀ s, G.Horizontal (R.curve s)) (s : ℝ) : ℝ :=
  G.e9.q8.inner (R.curve s)
    (as7 G R.curve (nU τ₁ τ₂) Y EY s)
    (Z s)
theorem lvd (s : ℝ)
    (Y Z DY DZ DDY : G.Horizontal (R.curve s)) :
    cRS R s Y Z DY DZ +
        dCq R s Y DY DDY Z =
      G.e9.q8.inner (R.curve s) DDY Z +
        G.e9.q8.inner (R.curve s) DY DZ +
        4 * s * arB G.wC (R.curve s) DY Z := by
  unfold cRS dCq
  ring
theorem euh
    (V : aoo G p R) (D : a0L V) (s : ℝ) :
    dR2 V D s =
      aIn R D.aD9 D.aD9 s := by
  let q := R.curve s
  let A := cAy R s
  let Y := axO V s
  have hR : byg G.wC q Y A Y A =
      -byg G.wC q Y A A Y :=
    (G.wC.at1 (G.e9.rW q)).ayW _ _ _ _ _
  unfold dR2 aIn cRS
  dsimp only
  change _ = _ - byg G.wC q Y A Y A + _ + _ - _
  rw [hR]
  unfold dRX
  ring
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem luS (γ : ℝ → G.Point) {a l c r : ℝ}
    (hlc : l < c) (Y Z : ∀ s, G.Horizontal (γ s))
    (hY : Qc (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (γ s) (Y s)) (Icc a c))
    (hZ : Qc (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (γ s) (Z s)) (Icc l r))
    (heq : ∀ s ∈ Icc l c, Y s = Z s) :
    Qc (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (γ s)
        (if s ≤ c then Y s else Z s)) (Icc a r) := by
  have hleft : ∀ s ∈ Icc a c,
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (γ s)
          (if s ≤ c then Y s else Z s) =
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (γ s) (Y s) := by
    intro s hs
    rw [if_pos hs.2]
  have hright : ∀ s ∈ Icc l r,
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (γ s)
          (if s ≤ c then Y s else Z s) =
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (γ s) (Z s) := by
    intro s hs
    by_cases hsc : s ≤ c
    · rw [if_pos hsc, heq s ⟨hs.1, hsc⟩]
    · rw [if_neg hsc]
  intro s hs
  by_cases hsc : s < c
  · have cA8 : s ∈ Icc a c := ⟨hs.1, hsc.le⟩
    apply ((hY s cA8).congr_of_mem hleft cA8).mono_of_mem_nhdsWithin
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    exact ⟨Iio c, Iio_mem_nhds hsc, fun _ ht => ⟨ht.2.1, ht.1.le⟩⟩
  · have hcs : c ≤ s := le_of_not_gt hsc
    have eui : s ∈ Icc l r := ⟨hlc.le.trans hcs, hs.2⟩
    apply ((hZ s eui).congr_of_mem hright eui).mono_of_mem_nhdsWithin
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    exact ⟨Ioi l, Ioi_mem_nhds (hlc.trans_le hcs), fun _ ht => ⟨ht.1.le, ht.2.2⟩⟩
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem vDr {a l c r : ℝ}
    (hal : a ≤ l) (hlc : l < c) (hcr : c < r)
    {f g : ∀ s, G.Horizontal (R.curve s) × G.Horizontal (R.curve s)}
    (hf : bC1 R a c f) (hg : bC1 R l r g)
    (heq : ∀ s ∈ Icc l c, f s = g s) :
    bC1 R a r (fun s => if s ≤ c then f s else g s) := by
  let q := fun s => if s ≤ c then f s else g s
  have har : a < r := (hal.trans_lt hlc).trans hcr
  have hqC : Icc a r ⊆ nU τ₁ τ₂ := by
    intro s hs
    by_cases hsc : s ≤ c
    · exact hf.adn ⟨hs.1, hsc⟩
    · exact hg.adn ⟨hlc.le.trans (le_of_not_ge hsc), hs.2⟩
  have hqY : Qc (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (q s).1)
      (Icc a r) := by
    have h := luS R.curve hlc (fun s => (f s).1)
      (fun s => (g s).1) hf.bWC hg.bWC
      (fun s hs => congrArg Prod.fst (heq s hs))
    convert h using 1
    funext s
    dsimp only [q]
    split_ifs <;> rfl
  have hqP : Qc (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.curve s) (q s).2)
      (Icc a r) := by
    have h := luS R.curve hlc (fun s => (f s).2)
      (fun s => (g s).2) hf.caB hg.caB
      (fun s hs => congrArg Prod.snd (heq s hs))
    convert h using 1
    funext s
    dsimp only [q]
    split_ifs <;> rfl
  obtain ⟨EY⟩ := dok har hqY
  obtain ⟨EP⟩ := dok har hqP
  have hR := R.smooth.mono (hqC.trans R.adn)
  have hlocal {d e : ℝ} (hde : bC1 R d e q)
      (hsub : Icc d e ⊆ Icc a r) :
      ∀ s ∈ Icc d e,
        as7 G R.curve (Icc a r)
          (fun v => (q v).1) EY s = (q s).2 ∧
        ∀ W : G.Horizontal (R.curve s),
          dCq R s (q s).1 (q s).2
            (as7 G R.curve (Icc a r)
              (fun v => (q v).2) EP s) W = 0 := by
    have hEq := hde.lvM
      (bXg EY hsub) (bXg EP hsub)
    intro s hs
    have hDY := cRV EY hsub
      (uniqueDiffOn_Icc hde.ordered s hs) ((hR s (hsub hs)).mdifferentiableWithinAt (by simp))
    have hDP := cRV EP hsub
      (uniqueDiffOn_Icc hde.ordered s hs) ((hR s (hsub hs)).mdifferentiableWithinAt (by simp))
    exact ⟨hDY.trans (hEq.1 s hs), fun W => hDP ▸ hEq.2 s hs W⟩
  have hleft : bC1 R a c q := hf.congr (by
    intro s hs
    simp only [q, if_pos hs.2])
  have hright : bC1 R l r q := hg.congr (by
    intro s hs
    dsimp only [q]
    split_ifs with hsc
    · exact (heq s ⟨hs.1, hsc⟩).symm
    · rfl)
  have hpoint (s : ℝ) (hs : s ∈ Icc a r) := by
    by_cases hsc : s ≤ c
    · exact hlocal hleft (Icc_subset_Icc le_rfl hcr.le) s ⟨hs.1, hsc⟩
    · exact hlocal hright (Icc_subset_Icc hal le_rfl) s
        ⟨hlc.le.trans (le_of_not_ge hsc), hs.2⟩
  exact ⟨har, hqC, hqY, hqP, EY, EP,
    fun s hs => (hpoint s hs).1, fun s hs => (hpoint s hs).2⟩
theorem oZ2 (R : agU G p) :
    luT (bC1 R) where
  restrict hac hcd hdb h := h.restrict hac hcd hdb
  paste hal hlc hcr hf hg heq := vDr hal hlc hcr hf hg heq
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (x₀ : G.jN.wA b)
private noncomputable local instance cIM :
    Qf (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    Qh ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qf
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qh ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance d9a :
    Qf (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance euf :
    Qh ℝ (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem oZN
    (j5 : aaM.{u} n) (hmin : ajV p)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : ContMDiffOn (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {J : Set ℝ} (hJ : IsOpen J) (hJsub : J ⊆ Ioo τ₁ τ₂)
    (hsrc : ∀ t ∈ J, p.curve t ∈ U) {a c : ℝ} (hac : a < c) (dCv : Icc a c ⊆ J) :
    let u := fun t => (lift (p.curve t)).2.val
    let B := bTo (G.jN.wA b) (G.jN.metric b).metric T x₀
    let V := cgH b (fun t => (lift (p.curve t)).1) x₀
    ContDiffOn ℝ ∞ u (Icc a c) ∧ ∀ t ∈ Icc a c,
      HasDerivWithinAt
        (fun s => M08.aPc (B (s, u s)) (derivWithin u (Icc a c) s))
        (M08.aQC (M08.aAB B (t, u t))
          (M08.aAB V (t, u t)) (derivWithin u (Icc a c) t)) (Icc a c) t := by
  let u := fun t => (lift (p.curve t)).2.val
  let B := bTo (G.jN.wA b) (G.jN.metric b).metric T x₀
  let V := cgH b (fun t => (lift (p.curve t)).1) x₀
  let Ω := J ×ˢ (G.jN.wA b : Set (EuclideanSpace ℝ (Fin n)))
  have hΩ : IsOpen Ω := hJ.prod (G.jN.wA b).isOpen
  have hsub : Icc a c ×ˢ (G.jN.wA b : Set _) ⊆ Ω :=
    fun _ hz => ⟨dCv hz.1, hz.2⟩
  have hpos : ∀ t ∈ J, 0 < t := fun _ ht => p.akW.trans_lt (hJsub ht).1
  have htime : ∀ t ∈ J, T - t ∈ (G.jN.interval b).domain := by
    intro t ht
    rw [← c1u p b lift hright (Ioo_subset_Icc_self (hJsub ht)) (hsrc t ht)]
    exact (lift (p.curve t)).1.property
  have hB : ContDiffOn ℝ ∞ B Ω := gzY
    (G.jN.wA b) (G.jN.metric b).metric (G.jN.metric b).smooth
      T x₀ hpos htime
  have hθ := iiX p b lift hright
    (hJsub.trans Ioo_subset_Icc_self) hsrc
  have hV : ContDiffOn ℝ ∞ V Ω :=
    jE6 b (fun t => (lift (p.curve t)).1) x₀ j5 hθ hpos
  have hDB := M08.fip hΩ B hB
  have hDV := M08.fip hΩ V hV
  have hu : ContDiffOn ℝ 1 u (Icc a c) :=
    (vCt p b lift hlift hJsub hsrc).mono dCv
  have ha : τ₁ < a := (hJsub (dCv (left_mem_Icc.mpr hac.le))).1
  have hc : c < τ₂ := (hJsub (dCv (right_mem_Icc.mpr hac.le))).2
  apply ODE.oZO hac B V
    (M08.aAB B) (M08.aAB V) (hB.mono hsub) (hV.continuousOn.mono hsub)
    (hDB.mono hsub) (hDV.mono hsub)
  · exact fun z hz => M08.bPA hΩ B hB (hsub hz)
  · exact fun z hz => M08.bPA hΩ V hV (hsub hz)
  · exact fun z _ v w => lvy
      (G.jN.wA b) (G.jN.metric b).metric T x₀ z v w
  · exact fun z hz v hv => vB9
      (G.jN.wA b) (G.jN.metric b).metric T x₀
        (hpos z.1 (dCv hz.1)) hz.2 v hv
  · exact hu
  · exact fun t _ => (lift (p.curve t)).2.property
  · intro η hη hsupp
    exact vCf p b lift η x₀ j5 hmin hU hlift hright
      ha hac hc hη hsupp (fun t ht => hsrc t (dCv ht))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n))
theorem oY6 (x₀ : G.jN.wA b)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : ContMDiffOn (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (fQi : ∀ t ∈ tsupport η, p.curve t ∈ U)
    {s : ℝ} (hs : s ∈ Ioo τ₁ τ₂) (hsrc : p.curve s ∈ U) :
    let α := fun z : ℝ × ℝ => bhw p b lift η z.2 z.1
    2 * Real.sqrt s * G.e9.q8.inner (α (s, 0))
      (bfR α s 0) (bq3 α s 0) =
      bTo (G.jN.wA b) (G.jN.metric b).metric T x₀
        (s, (lift (p.curve s)).2.val) (deriv (fun t => (lift (p.curve t)).2.val) s) (η s) := by
  let α := fun z : ℝ × ℝ => bhw p b lift η z.2 z.1
  let β := fun t => (G.jN.cylinder b).tol9 (lift (p.curve t))
  have hp := (p.a2Y s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)
  have hL := (((hlift _ hsrc).contMDiffAt (hU.mem_nhds hsrc)).of_le (by simp)).comp s hp
  have fO : (fun t => α (t, 0)) =ᶠ[𝓝 s] β := by
    filter_upwards [hp.continuousAt.preimage_mem_nhds (hU.mem_nhds hsrc)] with t ht
    change bhw p b lift η 0 t = β t
    rw [jE7 p b lift η
      (fun r hr => hright _ (fQi r hr))]
    exact (hright _ ht).symm
  have hd := fO.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := gI n)
  have apA := oZQ p b lift η
    (fun t ht => hright _ (fQi t ht)) s
  change mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun v => α (s, v)) 0 (1 : ℝ) = _ at apA
  have aev := iiU b (fun t => (lift (p.curve t)).1)
    (fun t => (lift (p.curve t)).2) (hL.fst.mdifferentiableAt (by simp))
      (hL.snd.mdifferentiableAt (by simp))
  change aEb G β s = _ at aev
  change 2 * Real.sqrt s * G.e9.q8.inner (α (s, 0))
    (bfR α s 0) (bq3 α s 0) = _
  unfold bfR bq3
  rw [hd, apA, fO.eq_of_nhds]
  change 2 * Real.sqrt s * G.e9.q8.inner (β s)
    (aEb G β s)
    (G.e9.aou (β s)
      (((G.jN.metric b).abS
        (lift (p.curve s)).1 (lift (p.curve s)).2 (η s)).val)) = _
  rw [aev, G.e9.bIL,
    ← (G.jN.metric b).ahN, luD,
    c1u p b lift hright (Ioo_subset_Icc_self hs) hsrc]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {α : ℝ × ℝ → G.Point} {J P : Set ℝ} {T s v : ℝ}
theorem vC6 (hJ : IsOpen J) (hP : IsOpen P)
    (hα : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ α (J ×ˢ P))
    (lB : ∀ z ∈ J ×ˢ P, G.e9.rW (α z) = T - z.1)
    (hs : s ∈ J) (hv : v ∈ P) :
    (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW (α (s, v))
      (mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun r => α (r, v)) s (1 : ℝ))) = -1 := by
  have hγ := (((hα _ ⟨hs, hv⟩).contMDiffAt ((hJ.prod hP).mem_nhds ⟨hs, hv⟩)).mdifferentiableAt
    (by simp)).comp s (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have htime : Qn (gI n) 𝓘(ℝ) ∞ G.e9.rW :=
    G.e9.bdJ
  have hd := ((htime.mdifferentiable (by simp) (α (s, v))).hasMFDerivAt.comp s
    hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  have hc : Qt (fun r => G.e9.rW (α (r, v))) (-1) s := by
    apply (show HasDerivAt (fun r : ℝ => T - r) (-1) s from by
      exact (hasDerivAt_id s).const_sub T).congr_of_eventuallyEq
    filter_upwards [hJ.mem_nhds hs] with r hr
    exact lB (r, v) ⟨hr, hv⟩
  exact hd.unique hc
theorem oZR (hJ : IsOpen J) (hP : IsOpen P)
    (hα : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ α (J ×ˢ P))
    (lB : ∀ z ∈ J ×ˢ P, G.e9.rW (α z) = T - z.1)
    (hs : s ∈ J) (hv : v ∈ P) :
    (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW (α (s, v))
      (mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun u => α (s, u)) v (1 : ℝ))) = 0 := by
  have hγ := (((hα _ ⟨hs, hv⟩).contMDiffAt ((hJ.prod hP).mem_nhds ⟨hs, hv⟩)).mdifferentiableAt
    (by simp)).comp v (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have htime : Qn (gI n) 𝓘(ℝ) ∞ G.e9.rW :=
    G.e9.bdJ
  have hd := ((htime.mdifferentiable (by simp) (α (s, v))).hasMFDerivAt.comp v
    hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  have hc : Qt (fun u => G.e9.rW (α (s, u))) 0 v := by
    apply (hasDerivAt_const v (T - s)).congr_of_eventuallyEq
    filter_upwards [hP.mem_nhds hv] with u hu
    exact lB (s, u) ⟨hs, hu⟩
  exact hd.unique hc
theorem oZP (hJ : IsOpen J) (hP : IsOpen P)
    (hα : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ α (J ×ˢ P))
    (lB : ∀ z ∈ J ×ˢ P, G.e9.rW (α z) = T - z.1)
    (hs : s ∈ J) (hv : v ∈ P) :
    (bq3 α s v).val =
      mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun u => α (s, u)) v (1 : ℝ) := by
  unfold bq3
  rw [G.e9.cRj]
  change mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun u => α (s, u)) v (1 : ℝ) -
    (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW (α (s, v))
      (mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun u => α (s, u)) v (1 : ℝ))) •
        G.e9.ajt (α (s, v)) = _
  rw [oZR hJ hP hα lB hs hv, zero_smul, sub_zero]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
  (v8 : aR5.{u, 0} G.wC G.oZ)
  (hscalar : Qn (gI n) (𝓘(ℝ, ℝ)) ∞
    (afA G.wC))
  (jo : kD.{0}) (T : ℝ) {C : Set ℝ}
  (hC : Qq ℝ C)
  (htime : ∀ s ∈ C, T - s ^ 2 ∈ (G.jN.interval b).domain)
  (x y : G.jN.wA b) {s : ℝ} (hs : s ∈ C) (hsN : C ∈ 𝓝 s)
  (t : (G.oZ.interval (G.jN.interval b)).Point)
  (ht : T - s ^ 2 = t.val)
include v8 hscalar jo hC htime hs hsN ht
theorem vCL (a v d : EuclideanSpace ℝ (Fin n)) :
    let m := M08.ac9 W.flow T x
    let Γ := M08.aEa W.flow T x C
    let P₀ := fun z => M08.ay9 W.flow T x (s, z)
    let q := (G.jN.cylinder b).tol9 (t, y)
    let j := (G.jN.metric b).abS t y
    m (s, y.val) d d +
        m (s, y.val) (M08.be2 Γ (s, y.val) v a v) a -
        m (s, y.val) (fderiv ℝ Γ (s, y.val) (1, 0) v v) a +
        (fderiv ℝ (fderiv ℝ P₀) y.val v v - fderiv ℝ P₀ y.val (Γ (s, y.val) v v)) =
      G.e9.q8.inner q (j d) (j d) +
        byg G.wC q (j v) (j a) (j a) (j v) +
        2 * s ^ 2 * dRY G q (j v) (j v) -
        4 * s * cA0 G q (j v) (j a) (j v) +
        2 * s * cA0 G q (j a) (j v) (j v) := by
  dsimp only
  rw [vBK b W v8 jo T hC htime x y hs hsN t ht,
    vBM b W v8 jo T hC htime x y hs hsN t ht,
    vBL b W v8 hscalar jo T hC htime x y hs t ht,
    eua b W T x y s t ht]
  have hsym := vCl
    ((G.jN.cylinder b).tol9 (t, y))
    ((G.jN.metric b).abS t y v)
    ((G.jN.metric b).abS t y v)
    ((G.jN.metric b).abS t y a)
  simp only [dRX, hsym]
  ring
theorem vCP (a d z : EuclideanSpace ℝ (Fin n)) :
    let m := M08.ac9 W.flow T x
    let P₀ := fun v => M08.ay9 W.flow T x (s, v)
    let q := (G.jN.cylinder b).tol9 (t, y)
    let j := (G.jN.metric b).abS t y
    m (s, y.val) d z - fderiv ℝ P₀ y.val z +
        fderiv ℝ m (s, y.val) (1, 0) a z =
      G.e9.q8.inner q (j d) (j z) -
        2 * s ^ 2 * aKR G q (j z).val +
        4 * s * arB G.wC q (j a) (j z) := by
  dsimp only
  rw [oYY b W v8 hscalar jo T htime x y hs t ht,
    vBN b W v8 jo T hC htime x y hs hsN t ht,
    eua b W T x y s t ht]
end PoincareMT.k6
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qr M] [T3Space M] [SecondCountableTopology M]
theorem yVF {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₂ ≤ iE) (p : adA F T τ₁ τ₂)
    (hp : ccp F T τ₁ τ₂ p) :
    ∃ q : adA F T 0 τ₂,
      (∀ τ ∈ Icc τ₁ τ₂, q.curve τ = p.curve τ) ∧ ccp F T 0 τ₂ q ∧
      ∀ q' : adA F T 0 τ₂,
        (∀ τ ∈ Icc τ₁ τ₂, q'.curve τ = p.curve τ) →
        ccp F T 0 τ₂ q' → ∀ τ ∈ Icc 0 τ₂, q'.curve τ = q.curve τ := by
  obtain ⟨R⟩ := gL5 jo ko acn hτ₂ p hp
  obtain ⟨α, hαC, hα, hαR⟩ := yYi
    jo ko acn hτ₁ hτ₂ p R
  obtain ⟨q, hqα, hq⟩ := yYe F jo T iE τ₂
    (hτ₁.trans p.ordered) hτ₂ ko α hαC hα
  have hqp : ∀ τ ∈ Icc τ₁ τ₂, q.curve τ = p.curve τ := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := hτ₁.le.trans hτ.1
    have hs : Real.sqrt τ ∈ abF τ₁ τ₂ :=
      ⟨Real.sqrt_le_sqrt hτ.1, Real.sqrt_le_sqrt hτ.2⟩
    exact (hqα ⟨hτ0, hτ.2⟩).trans ((hαR hs).trans (iEU R.path hτ))
  refine ⟨q, hqp, hq, ?_⟩
  intro q' yYm hq'
  exact yYn jo ko acn
    hτ₁ p.ordered hτ₂ q' q hq' hq (fun τ hτ ↦ (yYm τ hτ).trans (hqp τ hτ).symm)
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T τ₁ τ₂ : ℝ}
  {p : adA F T τ₁ τ₂}
theorem yZN
    (jo : kD.{u})
    (hmin : aEx F T τ₁ τ₂ p) (R : bGh p)
    (V : dey F T τ₁ τ₂ p) (D : aHY V.toaqx)
    (hzero : by1 V.toaqx D = 0)
    (x : M) (η : ℝ → Qa ℝ (Fin n)) (hη : Qu ℝ ∞ η)
    (hsrc : ∀ s ∈ abF τ₁ τ₂, s ∈ tsupport η →
      V.toaqx.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hleft : η (Real.sqrt τ₁) = 0) (hright : η (Real.sqrt τ₂) = 0)
    (Eη : agB (abF τ₁ τ₂)
      V.toaqx.ac1
      (fun s ↦ oX x (η s) (V.toaqx.ac1 s))) :
    (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
      eXv F T D.aD9
        (gMm V.toaqx D).bCX
        (fun r ↦ oX x (η r) (V.toaqx.ac1 r)) s) = 0 := by
  let A := ed4 V.toaqx
  let Q := gMm V.toaqx D
  have hab := Real.sqrt_lt_sqrt p.nonnegative p.ordered
  have hI := yWT jo hmin R V D hzero x η hη hsrc hleft hright Eη
  have hG := fh3 F jo T hab
    (fun s hs ↦ p.agF _ (deC p hs))
    A.acq A.adn A.curve A.smooth (atq V.toaqx)
    (fun r ↦ oX x (η r) (V.toaqx.ac1 r))
    D.aD9 Q.bCX Eη
  rw [hI] at hG
  simp only [cA2, hleft, hright, oX, map_zero,
    sub_self, zero_sub] at hG
  exact neg_eq_zero.mp hG.symm
set_option maxHeartbeats 1600000 in
theorem yZO
    (jo : kD.{u})
    (hmin : aEx F T τ₁ τ₂ p) (R : bGh p)
    (V : dey F T τ₁ τ₂ p) (D : aHY V.toaqx)
    (hzero : by1 V.toaqx D = 0)
    (x : M) (η : ℝ → Qa ℝ (Fin n)) (hη : Qu ℝ ∞ η)
    (hsrc : ∀ s ∈ abF τ₁ τ₂, s ∈ tsupport η →
      V.toaqx.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (Eη : agB (abF τ₁ τ₂)
      V.toaqx.ac1
      (fun s ↦ oX x (η s) (V.toaqx.ac1 s))) :
    ∀ s ∈ abF τ₁ τ₂,
      eXv F T D.aD9
        (gMm V.toaqx D).bCX
        (fun r ↦ oX x (η r) (V.toaqx.ac1 r)) s = 0 := by
  let a := Real.sqrt τ₁
  let b := Real.sqrt τ₂
  let A := ed4 V.toaqx
  let Q := gMm V.toaqx D
  let f := eXv F T D.aD9 Q.bCX
    (fun r ↦ oX x (η r) (V.toaqx.ac1 r))
  have hab : a < b := Real.sqrt_lt_sqrt p.nonnegative p.ordered
  have htime (s : ℝ) (hs : s ∈ Icc a b) : T - s ^ 2 ∈ J :=
    p.agF _ (deC p hs)
  have hf : Qm f (Icc a b) :=
    (qcU F jo T hab htime
      A.acq A.adn A.curve A.smooth _ _
      D.aD9 Q.bCX Eη).continuousOn
  have af3 (ψ : ℝ → ℝ) (hψ : Qu ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
      (hψs : tsupport ψ ⊆ Ioo a b) : (∫ s in a..b, ψ s • f s) = 0 := by
    let ξ := fun r ↦ ψ r • η r
    have hξ : Qu ℝ ∞ ξ := hψ.smul hη
    have bQm (s : ℝ) (hs : s ∈ abF τ₁ τ₂)
        (hmem : s ∈ tsupport ξ) :
        V.toaqx.ac1 s ∈
          (chartAt (Qa ℝ (Fin n)) x).source :=
      hsrc s hs (tsupport_smul_subset_right ψ η hmem)
    have qcV : ξ a = 0 := by
      have hnot : a ∉ tsupport ψ := fun h ↦ (lt_irrefl a) (hψs h).1
      simp only [ξ, image_eq_zero_of_notMem_tsupport hnot, zero_smul]
    have qcW : ξ b = 0 := by
      have hnot : b ∉ tsupport ψ := fun h ↦ (lt_irrefl b) (hψs h).2
      simp only [ξ, image_eq_zero_of_notMem_tsupport hnot, zero_smul]
    obtain ⟨Eξ⟩ := yWQ jo V D x ξ hξ bQm qcV qcW
    have j2r := yZN jo hmin R V D hzero
      x ξ hξ bQm qcV qcW Eξ
    rw [← j2r]
    apply intervalIntegral.integral_congr_Ioo_of_le hab.le
    intro s hs
    have hsC : s ∈ Icc a b := Ioo_subset_Icc_self hs
    change ψ s • cvF F T A.curve (Icc a b) s
        (atq V.toaqx s) (Q.cCV s)
        (Q.eyX s) (oX x (η s) (A.curve s)) =
      cvF F T A.curve (Icc a b) s
        (atq V.toaqx s) (Q.cCV s)
        (Q.eyX s) (oX x (ψ s • η s) (A.curve s))
    rw [show oX x (ψ s • η s) (A.curve s) =
        ψ s • oX x (η s) (A.curve s) by simp only [oX, map_smul],
      yZM F jo T hab htime A.curve hsC
        (eXg V.toaqx hsC), smul_eq_mul]
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    ((hf.mono Ioo_subset_Icc_self).locallyIntegrableOn (μ := volume) measurableSet_Ioo)
    (fun ψ hψ hψc hψs ↦ by
      rw [← intervalIntegral.integral_eq_integral_of_support_subset
        (f := fun s ↦ ψ s • f s)
        ((Function.support_smul_subset_left ψ f).trans
          ((subset_tsupport ψ).trans (hψs.trans Ioo_subset_Ioc_self)))]
      exact af3 ψ hψ hψc hψs)
  have bZF : f =ᵐ[volume.restrict (Icc a b)] 0 := by
    change ∀ᵐ s ∂volume.restrict (Icc a b), f s = 0
    rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    exact hae
  exact Measure.eqOn_Icc_of_ae_eq volume hab.ne bZF hf continuousOn_const
theorem yZQ (jo : kD.{u})
    (hmin : aEx F T τ₁ τ₂ p) (R : bGh p)
    (V : dey F T τ₁ τ₂ p) (D : aHY V.toaqx)
    (hzero : by1 V.toaqx D = 0) :
    dVO F T τ₁ τ₂ p (aTj V.toaqx) := by
  let A := ed4 V.toaqx
  let Q := gMm V.toaqx D
  let RV := qb5 V.toaqx D R
  have hab := Real.sqrt_lt_sqrt p.nonnegative p.ordered
  refine ⟨RV, Q, ?_, ?_⟩
  · have hleft := mhL V.toaqx
      (Real.sqrt τ₁) (p.curve τ₁)
      (fun _ hu ↦ j1I V.tob2D hu)
    have bix := qb4 V.toaqx
      (show Real.sqrt τ₁ ∈ abF τ₁ τ₂ from ⟨le_rfl, hab.le⟩)
    rw [Real.sq_sqrt p.nonnegative] at bix
    exact bix.symm.trans hleft
  · intro s hs W
    obtain ⟨x, η, hη, hsrc, hvalue⟩ := yZL
      A.acq A.adn A.curve A.smooth hs W
    have aaL := qbI A.acq A.adn
      A.curve A.smooth x η hη hsrc
    obtain ⟨Eη⟩ := iEj hab A.acq A.adn
      A.curve A.smooth (fun r ↦ oX x (η r) (A.curve r)) aaL
    have hz := yZO jo hmin R V D hzero x η hη hsrc Eη s hs
    change cvF F T A.curve (abF τ₁ τ₂) s
      (Q.field s) (Q.cCV s) (Q.eyX s)
      (oX x (η s) (A.curve s)) = 0 at hz
    rw [hvalue] at hz
    exact hz
theorem yZR (jo : kD.{u})
    (R : bGh p) (V : dey F T τ₁ τ₂ p)
    (D : aHY V.toaqx)
    (lvi : dVO F T τ₁ τ₂ p (aTj V.toaqx)) :
    by1 V.toaqx D = 0 := by
  let A := ed4 V.toaqx
  let Q := gMm V.toaqx D
  let RV := qb5 V.toaqx D R
  have hab := Real.sqrt_lt_sqrt p.nonnegative p.ordered
  obtain ⟨R₀, Q₀, _, hres⟩ := lvi
  have yZS (s : ℝ) (hs : s ∈ abF τ₁ τ₂) :
      eXv F T D.aD9 Q.bCX
        (atq V.toaqx) s = 0 := by
    have heq := qcL R₀ RV Q₀ Q hs
      (atq V.toaqx s)
    exact heq.symm.trans (hres s hs _)
  have hleft := mhL V.toaqx
    (Real.sqrt τ₁) (p.curve τ₁)
    (fun _ hu ↦ j1I V.tob2D hu)
  have hright := mhL V.toaqx
    (Real.sqrt τ₂) (p.curve τ₂) (fun _ hu ↦ mhK V hu)
  have hG := fh3 F jo T hab
    (fun s hs ↦ p.agF _ (deC p hs))
    A.acq A.adn A.curve A.smooth _ _
    D.aD9 Q.bCX D.aD9
  have hpair : by1 V.toaqx D =
      ∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
        aIn F T D.aD9 D.aD9 s := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab.le
    intro s hs
    exact euh jo V.toaqx D (Ioo_subset_Icc_self hs)
  have ihZ : (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
      eXv F T D.aD9 Q.bCX
        (atq V.toaqx) s) = 0 := by
    rw [← intervalIntegral.integral_zero (μ := volume) (a := Real.sqrt τ₁) (b := Real.sqrt τ₂)]
    exact intervalIntegral.integral_congr_Ioo_of_le hab.le
      (fun s hs ↦ yZS s (Ioo_subset_Icc_self hs))
  rw [hpair, hG, ihZ]
  simp only [cA2, hleft, hright, map_zero, sub_self]
theorem yVE (jo : kD.{u})
    (hmin : aEx F T τ₁ τ₂ p) (R : bGh p)
    (V : dey F T τ₁ τ₂ p) :
    ∃ D : aHY V.toaqx, ∃ q : ℝ,
      Qt (fun u ↦ deriv (brw V.toaqx) u) q 0 ∧
        q = by1 V.toaqx D ∧
        (q = 0 ↔ dVO F T τ₁ τ₂ p (aTj V.toaqx)) := by
  obtain ⟨D⟩ := cgG V.toaqx
  refine ⟨D, by1 V.toaqx D, ?_, rfl, ?_⟩
  · simpa only [fQm V D, zero_add] using
      iEl jo V.toaqx D R
  · exact ⟨yZQ jo hmin R V D,
      yZR jo R V D⟩
end PoincareMT.acL
end
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qr M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem y6i
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : TangentSpace (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    ∀ W : TangentSpace (𝓡 n) p,
      fderiv ℝ (fun V ↦ A.action V b) Z W =
        2 * Real.sqrt b * (F.metric (T - b)).inner (A.gamma Z b)
          (jV (n := n) (A.gamma Z) b) (A.aGm Z b W) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  intro W
  let E := TangentSpace (𝓡 n) p
  let V := (bGx A Z W b hb hmax).toaqx
  obtain ⟨D, fO⟩ := hL.iir 0 b le_rfl hb hmax.le (A.path Z b hb hmax) V
  have aVp := qe1
    jo aaJ ko A Z b hb hmax V D
  have fq := y5w A Z W b hb hmax
  rw [aVp, add_zero, fq] at fO
  have afT := j25 jo aaJ ko A
  have hpoint := afT.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    (show (Z, b) ∈ Set.univ ×ˢ Set.Ioo 0 iE from ⟨Set.mem_univ _, hb, hmax⟩))
  have hi : ContDiffAt ℝ ∞ (fun Y : E ↦ (Y, b)) Z :=
    contDiffAt_id.prodMk contDiffAt_const
  have sO := hpoint.comp Z hi
  have hfd := (sO.differentiableAt (by simp)).hasFDerivAt
  have w8 : HasDerivAt (fun u : ℝ ↦ Z + u • W) W 0 := by
    have hsmul : HasDerivAt (fun u : ℝ ↦ u • W) W 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const W
    exact hsmul.const_add Z
  have hreal := hfd.comp_hasDerivAt_of_eq 0 w8 (by simp)
  have aRK : brw V = fun u : ℝ ↦ A.action (Z + u • W) b :=
    funext fun u ↦ jGb A Z W b hb hmax u
  rw [aRK] at fO
  exact hreal.unique fO
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qr M] [T3Space M] [SecondCountableTopology M]
set_option backward.isDefEq.respectTransparency false in
theorem qfi {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (b : ℝ) (hb : 0 < b) (hbmax : b < iE) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ (p : M) (A : apa F T iE p)
      (Z : Qd (𝓡 n) p) (τ : ℝ), 0 < τ → τ ≤ b →
      Real.sqrt τ * (4 * (F.metric T).inner p Z Z + 1) ≤
        Real.exp (B * Real.sqrt τ) *
          (2 * A.action Z τ + 4 * C * (Real.sqrt τ) ^ 3 + Real.sqrt τ) := by
  obtain ⟨B, hB, hbound⟩ := qgn F jo T iE aaJ
    ko acn b hb.le hbmax
  obtain ⟨C0, hC0, kq⟩ := acn.2
  let C : ℝ := (n : ℝ) ^ 2 * C0
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) hC0
  refine ⟨B, C, hB, hC, ?_⟩
  intro p A Z τ hτ hτb
  have hmax : τ < iE := hτb.trans_lt hbmax
  let R := j2U jo aaJ ko A Z τ hτ hmax
  let I : Set ℝ := Set.Icc 0 (Real.sqrt τ)
  have fIg : I = abF 0 τ := by
    simp only [I, abF, Real.sqrt_zero]
  have hId : Qq ℝ I := uniqueDiffOn_Icc (Real.sqrt_pos.mpr hτ)
  have hIU : I ⊆ R.path.domain := by rw [fIg]; exact R.path.adn
  have htime (s : ℝ) (hs : s ∈ I) :
      s ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) :=
    ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs.1,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hτ.le hmax)⟩
  let e := blb F T R.path.curve
  let e' : ℝ → ℝ := fun s ↦
    4 * s ^ 2 * mvfderiv (𝓡 n) (F.connection (T - s ^ 2)).aF
      (R.path.curve s) (jV R.path.curve s) -
      4 * s * (F.connection (T - s ^ 2)).e4 (R.path.curve s)
        (jV R.path.curve s) (jV R.path.curve s)
  have hd : ∀ s ∈ I, Qt e (e' s) s := by
    intro s hs
    have hs' : s ∈ abF 0 τ := fIg ▸ hs
    exact j3p F jo T iE aaJ ko
      R.path.curve R.path.domain (abF 0 τ) R.path.acq
      R.path.adn (fIg ▸ hId) R.path.smooth R.aNZ s hs'
      (htime s hs) (R.equation s hs')
  have he : ∀ s ∈ I, 0 ≤ e s := by
    intro s _
    rcases eq_or_ne (jV (n := n) R.path.curve s) 0 with hzero | hne
    · simp [e, blb, hzero]
    · exact ((F.metric (T - s ^ 2)).pos _ _ hne).le
  have hbe : ∀ s ∈ I, |e' s| ≤ B * (e s + 1) := by
    intro s hs
    exact hbound s ⟨hs.1, hs.2.trans (Real.sqrt_le_sqrt hτb)⟩
      (R.path.curve s) (jV R.path.curve s)
  let S : ℝ → ℝ := fun s ↦ (F.connection (T - s ^ 2)).aF (R.path.curve s)
  have hSc : Qm S I := by
    have hg : Qc (𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
        (fun s ↦ (s, R.path.curve s)) I :=
      contMDiffOn_id.prodMk (R.path.smooth.mono hIU)
    exact ((eXA F jo T iE aaJ ko).comp hg
      (fun s hs ↦ ⟨htime s hs, Set.mem_univ _⟩)).continuousOn
  have cYx : ∀ s ∈ I, |S s| ≤ C := by
    intro s hs
    exact y9l jo (F.metric (T - s ^ 2))
      (F.connection (T - s ^ 2)) (R.path.curve s) C0
      ((le_abs_self _).trans (kq (T - s ^ 2)
        (fp0 T aaJ (htime s hs)) (R.path.curve s)))
  have atg := y9k e e' S (Real.sqrt τ) B C
    (Real.sqrt_nonneg τ) hB.le hC (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    he hd hbe hSc cYx
  have cOU : e 0 = 4 * (F.metric T).inner p Z Z := by
    have oC := A.doj Z
    have hcast (x y : M) (h : x = y) (v : Qd (𝓡 n) x) :
        (h ▸ v : TangentSpace (𝓡 n) y) = (show TangentSpace (𝓡 n) y from v) := by
      cases h
      rfl
    simp only [hcast] at oC
    change (F.metric (T - (0 : ℝ) ^ 2)).inner (A.wJ Z 0)
      (jV (A.wJ Z) 0) (jV (A.wJ Z) 0) = _
    rw [oC]
    rw [A.bFX]
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero,
      map_smul, smul_apply, smul_eq_mul]
    ring
  have afT : (∫ s in (0 : ℝ)..Real.sqrt τ, 2 * s ^ 2 * S s + (1 / 2 : ℝ) * e s) =
      A.action Z τ := by
    rw [fp4 A Z τ hτ hmax]
    rfl
  rw [cOU, afT] at atg
  exact atg
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem mki {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (α : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) :
    Qj ℝ ∞ (blb F T α) U := by
  have hbase := contMDiffOn_id.prodMk hα
  have hg := (j2P F T b hb ko).comp hbase
    (fun s hs ↦ ⟨htime hs, Set.mem_univ _⟩)
  have zW := f16 α U hU hα
  have heval : Qc (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞
      (fun s : ℝ ↦ (⟨α s, blb F T α s⟩ :
        Bundle.TotalSpace ℝ (Bundle.Trivial M ℝ))) U :=
    hg.clm_bundle_apply₂ zW zW
  have zQ : Qc (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (blb F T α) U := by
    intro s hs
    exact (Bundle.contMDiffWithinAt_totalSpace.mp (heval s hs)).2
  exact zQ.contDiffOn
theorem qeN {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    {p : M} (A : apa F T iE p)
    (Z : Qd (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (s : ℝ) (hs : s ∈ Set.Icc 0 (Real.sqrt b)) :
    Qt (blb F T (A.wJ Z))
      (4 * s ^ 2 * mvfderiv (𝓡 n) (F.connection (T - s ^ 2)).aF
          (A.wJ Z s) (jV (A.wJ Z) s) -
        4 * s * (F.connection (T - s ^ 2)).e4 (A.wJ Z s)
          (jV (A.wJ Z) s) (jV (A.wJ Z) s)) s := by
  let R := j2U jo aaJ ko A Z b hb hmax
  have hsK : s ∈ abF 0 b := by
    simpa only [abF, Real.sqrt_zero] using hs
  have hK : Qq ℝ (abF 0 b) :=
    uniqueDiffOn_Icc (Real.sqrt_lt_sqrt (by norm_num) hb)
  have htime : s ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) :=
    ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs.1,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  exact j3p F jo T iE aaJ ko
    R.path.curve R.path.domain (abF 0 b) R.path.acq
    R.path.adn hK R.path.smooth R.aNZ s hsK htime (R.equation s hsK)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
  {E : Type} [Qf E] [Qh ℝ E] [FiniteDimensional ℝ E]
theorem qfW {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (f : E × ℝ → M) (U : Set (E × ℝ)) (hU : IsOpen U)
    (hf : Qc (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f U)
    (v : E) (ahG : ∀ r ∈ Set.Icc (0 : ℝ) 1, (v, r) ∈ U)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    ∃ P : adA F T 0 b,
      P.curve = (fun τ ↦ f (v, Real.sqrt τ / Real.sqrt b)) := by
  let α : ℝ → M := fun s ↦ f (v, s / Real.sqrt b)
  let D := (fun s : ℝ ↦ (v, s / Real.sqrt b)) ⁻¹' U
  have hi : Qu ℝ ∞ (fun s : ℝ ↦ (v, s / Real.sqrt b)) :=
    contDiff_const.prodMk (contDiff_id.div_const _)
  have hD : IsOpen D := hU.preimage hi.continuous
  have hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α D :=
    hf.comp hi.contMDiff.contMDiffOn (fun _ hs ↦ hs)
  have hpos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hI : Set.Icc 0 (Real.sqrt b) ⊆ D := by
    intro s hs
    exact ahG (s / Real.sqrt b)
      ⟨div_nonneg hs.1 hpos.le, (div_le_one hpos).mpr hs.2⟩
  obtain ⟨P, hP, _⟩ := fND F jo T iE aaJ ko
    b hb hmax α D hD hI hα
  exact ⟨P, hP⟩
theorem qfV {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (f : E × ℝ → M) (U : Set (E × ℝ)) (hU : IsOpen U)
    (hf : Qc (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f U)
    (V : Set E) (_hV : IsOpen V) (hVU : V ×ˢ Set.Icc (0 : ℝ) 1 ⊆ U) :
    Qj ℝ ∞
      (fun z : E × ℝ ↦ ag4 F T 0 z.2
        (fun τ ↦ f (z.1, Real.sqrt τ / Real.sqrt z.2)))
      (V ×ˢ Set.Ioo 0 iE) := by
  let S : Set ((E × ℝ) × ℝ) := (Set.univ ×ˢ Set.Ioo 0 iE) ×ˢ Set.univ
  let Φ : (E × ℝ) × ℝ → E × ℝ := fun w ↦ (w.1.1, w.2 / Real.sqrt w.1.2)
  let D := S ∩ Φ ⁻¹' U
  let g : (E × ℝ) × ℝ → M := fun w ↦ f (Φ w)
  have hS : IsOpen S := (isOpen_univ.prod isOpen_Ioo).prod isOpen_univ
  have hroot : Qj ℝ ∞ (fun w : (E × ℝ) × ℝ ↦ Real.sqrt w.1.2) S :=
    contDiff_fst.snd.contDiffOn.sqrt (fun w hw ↦ hw.1.2.1.ne')
  have hΦ : Qj ℝ ∞ Φ S :=
    contDiff_fst.fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.div hroot
      (fun w hw ↦ (Real.sqrt_pos.mpr hw.1.2.1).ne'))
  have hD : IsOpen D := hΦ.continuousOn.isOpen_inter_preimage hS hU
  have hg : Qc (𝓘(ℝ, (E × ℝ) × ℝ)) (𝓡 n) ∞ g D :=
    hf.comp (hΦ.mono Set.inter_subset_left).contMDiffOn (fun w hw ↦ hw.2)
  intro z hz
  have hpos : 0 < Real.sqrt z.2 := Real.sqrt_pos.mpr hz.2.1
  have ahG : ∀ r ∈ Set.Icc (0 : ℝ) 1, (z, Real.sqrt z.2 * r) ∈ D := by
    intro r hr
    refine ⟨⟨⟨Set.mem_univ _, hz.2⟩, Set.mem_univ _⟩, ?_⟩
    change (z.1, Real.sqrt z.2 * r / Real.sqrt z.2) ∈ U
    rw [mul_div_cancel_left₀ r hpos.ne']
    exact hVU ⟨hz.1, hr⟩
  have afT := f1Y F jo T iE aaJ ko
    g D hD hg (z, z.2) hz.2 ahG
  have hdiag : Qi ℝ ∞ (fun w : E × ℝ ↦ (w, w.2)) z :=
    contDiffAt_id.prodMk contDiffAt_snd
  exact (afT.comp z hdiag).contDiffWithinAt
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
  {E : Type} [Qf E] [Qh ℝ E] [FiniteDimensional ℝ E]
def eXJ (Ω : Set (E × ℝ)) (iE : ℝ) : Set (E × ℝ) :=
  {z | z.2 ∈ Set.Ioo 0 iE ∧
    ∀ r ∈ Set.Icc (0 : ℝ) 1, (z.1, Real.sqrt z.2 * r) ∈ Ω}
theorem y8x (Ω : Set (E × ℝ)) (hΩ : IsOpen Ω)
    (iE : ℝ) : IsOpen (eXJ Ω iE) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have iJ : ∀ᶠ w : E × ℝ in 𝓝 z,
      ∀ r ∈ Set.Icc (0 : ℝ) 1, (w.1, Real.sqrt w.2 * r) ∈ Ω := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    have hc : Continuous (fun w : (E × ℝ) × ℝ ↦
        (w.1.1, Real.sqrt w.1.2 * w.2)) :=
      continuous_fst.fst.prodMk ((Real.continuous_sqrt.comp continuous_fst.snd).mul continuous_snd)
    exact hc.continuousAt.preimage_mem_nhds (hΩ.mem_nhds (hz.2 r hr))
  filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
    (show z ∈ Set.univ ×ˢ Set.Ioo 0 iE from ⟨Set.mem_univ _, hz.1⟩), iJ] with w hw acW
  exact ⟨hw.2, acW⟩
theorem y8y (Ω : Set (E × ℝ)) (iE : ℝ)
    (z : E × ℝ) (hz : z ∈ eXJ Ω iE) :
    (z.1, Real.sqrt z.2) ∈ Ω := by
  simpa only [mul_one] using hz.2 1 ⟨zero_le_one, le_rfl⟩
set_option backward.isDefEq.respectTransparency false in
theorem y8z (f : E × ℝ → M) (Ω : Set (E × ℝ))
    (hf : Qc (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f Ω) (iE : ℝ) :
    Qc (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ (fun z ↦ f (z.1, Real.sqrt z.2))
      (eXJ Ω iE) := by
  have hi : Qj ℝ ∞ (fun z : E × ℝ ↦ (z.1, Real.sqrt z.2))
      (eXJ Ω iE) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.sqrt (fun _ hz ↦ hz.1.1.ne'))
  exact hf.comp hi.contMDiffOn (fun z hz ↦ y8y Ω iE z hz)
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem y78
    (f : E × ℝ → M) (Ω : Set (E × ℝ)) (hΩ : IsOpen Ω)
    (hf : Qc (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f Ω)
    (iE : ℝ) (z : E × ℝ) (hz : z ∈ eXJ Ω iE)
    (hbij : Function.Bijective (mfderiv (𝓘(ℝ, E)) (𝓡 n)
      (fun x ↦ f (x, Real.sqrt z.2)) z.1)) :
    ∃ e : OpenPartialHomeomorph (E × ℝ) (M × ℝ),
      z ∈ e.source ∧ e.source ⊆ eXJ Ω iE ∧
        Set.EqOn e (fun w ↦ (f (w.1, Real.sqrt w.2), w.2)) e.source ∧
        Qc ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, E × ℝ)) ∞ e.symm e.target := by
  let S := eXJ Ω iE
  have hS := y8x Ω hΩ iE
  let H : E × ℝ → M := fun w ↦ f (w.1, Real.sqrt w.2)
  have hH : Qc (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ H S :=
    y8z f Ω hf iE
  have gMx : Qc ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ H S := by
    convert! hH using 1 <;> simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hd := (gMx.contMDiffAt (hS.mem_nhds hz)).mdifferentiableAt (by simp)
  let L := mfderiv ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) ((𝓡 n).prod (𝓘(ℝ, ℝ)))
    (fun w : E × ℝ ↦ (H w, w.2)) z
  have hLb : Function.Bijective L := by
    dsimp only [L]
    rw [mfderiv_prodMk hd mdifferentiableAt_snd, mfderiv_snd]
    apply (jFX (E := E) (F := Qa ℝ (Fin n)) _
      (mfderiv (𝓘(ℝ, E)) (𝓡 n) (fun x ↦ f (x, Real.sqrt z.2)) z.1) ?_ ?_).mpr hbij
    · intro w
      rfl
    · intro w
      change mfderiv ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (𝓡 n) H z (w, 0) = _
      rw [mfderiv_prod_eq_add_apply hd]
      simp only [map_zero, add_zero, H]
      rfl
  letI : Qe (Qa ℝ (Fin n) × ℝ) (M × ℝ) :=
    prodChartedSpace (Qa ℝ (Fin n)) M ℝ ℝ
  letI : Qg (𝓘(ℝ, Qa ℝ (Fin n) × ℝ)) ∞ (M × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) M ℝ
  let Φ : E × ℝ → M × ℝ := fun w ↦ (H w, w.2)
  have hΦ : Qc (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, Qa ℝ (Fin n) × ℝ)) ∞ Φ S := by
    convert! gMx.prodMk contMDiffOn_snd using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have kL : Function.Bijective (mfderiv (𝓘(ℝ, E × ℝ))
      (𝓘(ℝ, Qa ℝ (Fin n) × ℝ)) Φ z) := by
    convert! hLb using 1 <;> simp only [L, Φ, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    congr 2 <;> simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  obtain ⟨e, hze, hsub, he, hinv, _⟩ := fiE Φ S hS hΦ z hz kL
  refine ⟨e, hze, hsub, he, ?_⟩
  convert! hinv using 1 <;> simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
  {E : Type} [Qf E] [Qh ℝ E] [FiniteDimensional ℝ E]
set_option backward.isDefEq.respectTransparency false in
theorem y7P
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qd (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (f : E × ℝ → M) (Ω : Set (E × ℝ)) (hΩ : IsOpen Ω)
    (hf : Qc (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f Ω)
    (ahG : ∀ s ∈ Set.Icc 0 (Real.sqrt b), ((0 : E), s) ∈ Ω)
    (hbase : ∀ s, f (0, s) = A.wJ Z s)
    (nT : ∀ x, f (x, 0) = p) (v : E) :
    ∃ V : b2D F T 0 b (A.path Z b hb hmax),
      V.toaqx.ac1 = A.wJ Z ∧
      (∀ s u, V.wJ s u = f (u • v, s)) ∧
      ∀ u, brw V.toaqx u =
        ag4 F T 0 b (fun t ↦ f (u • v, Real.sqrt t)) := by
  let k : ℝ × ℝ → E × ℝ := fun z ↦ (z.2 • v, z.1)
  let W := k ⁻¹' Ω
  have hk : Qu ℝ ∞ k := (contDiff_snd.smul contDiff_const).prodMk contDiff_fst
  have hW : IsOpen W := hΩ.preimage hk.continuous
  have hg : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ (f ∘ k) W := by
    convert! hf.comp hk.contMDiff.contMDiffOn (fun _ hz ↦ hz) using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have iJ : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ s ∈ Set.Icc 0 (Real.sqrt b), (s, u) ∈ W := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hmem : (s, (0 : ℝ)) ∈ W := by
      simpa only [W, Set.mem_preimage, k, zero_smul] using ahG s hs
    exact continuous_swap.continuousAt.preimage_mem_nhds (hW.mem_nhds hmem)
  obtain ⟨ρ, hρ, czd⟩ := Metric.mem_nhds_iff.mp iJ
  have agg : Set.Icc 0 (Real.sqrt b) ×ˢ Set.Ioo (-ρ) ρ ⊆ W := by
    intro z hz
    apply czd (show z.2 ∈ Metric.ball (0 : ℝ) ρ from ?_) z.1 hz.1
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, Set.mem_Ioo] using hz.2
  have hcenter : ∀ s ∈ Set.Icc 0 (Real.sqrt b), (f ∘ k) (s, 0) = A.wJ Z s := by
    intro s _
    simpa only [Function.comp_apply, k, zero_smul] using hbase s
  have hleft : ∀ u ∈ Set.Ioo (-ρ) ρ, (f ∘ k) (0, u) = (f ∘ k) (0, 0) := by
    intro u _
    simp only [Function.comp_apply, k, nT]
  obtain ⟨V, _, hVf, _, hVa⟩ := j20
    jo aaJ ko A Z b hb hmax (f ∘ k) W hW hg ρ hρ agg hcenter hleft
  refine ⟨V, ?_, hVf, hVa⟩
  funext s
  change V.wJ s 0 = A.wJ Z s
  simpa only [Function.comp_apply, k, zero_smul] using (hVf s 0).trans
    (show (f ∘ k) (s, 0) = A.wJ Z s by
      simpa only [Function.comp_apply, k, zero_smul] using hbase s)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem l1N {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T iE : ℝ) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (α β : ℝ → M) (D : Set ℝ)
    (hD : IsOpen D) (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α D)
    (hβ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β D)
    (htime : D ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE))
    (b c : ℝ) (hI : Set.Icc 0 b ⊆ D) (hc : c ∈ Set.Ioo 0 b) (heq : α c = β c) :
    ∃ r : ℝ, 0 < r ∧ r < c ∧ c + r < b ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ d, 0 < d → d < r → ∃ γ : ℝ → M,
        Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ D ∧
        Set.EqOn γ α (Set.Iic (c - d)) ∧ Set.EqOn γ β (Set.Ici (c + d)) ∧
        ∀ s ∈ Set.Icc (c - d) (c + d),
          |aM7 F T α s| ≤ C ∧
          |aM7 F T β s| ≤ C ∧
          |aM7 F T γ s| ≤ C := by
  let p := α c
  let e := chartAt E p
  let y := e p
  have hyp : y ∈ e.target := e.map_source (mem_chart_source E p)
  obtain ⟨R, hR, hRK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds hyp)
  let K := Metric.closedBall y R
  have hK : Ql K := isCompact_closedBall y R
  have hKt : K ⊆ e.target := hRK
  let W := (D ∩ α ⁻¹' e.source) ∩ (D ∩ β ⁻¹' e.source)
  have hW : IsOpen W := (hα.continuousOn.isOpen_inter_preimage hD e.open_source).inter
    (hβ.continuousOn.isOpen_inter_preimage hD e.open_source)
  have hcD : c ∈ D := hI (Set.Ioo_subset_Icc_self hc)
  have hcW : c ∈ W := by
    refine ⟨⟨hcD, mem_chart_source E p⟩, hcD, ?_⟩
    change β c ∈ e.source
    rw [← heq]
    exact mem_chart_source E p
  let f : ℝ → E := fun s ↦ e (α s)
  let g : ℝ → E := fun s ↦ e (β s)
  have hf : Qj ℝ ∞ f W :=
    (contMDiffOn_chart.comp (hα.mono (fun _ hs ↦ hs.1.1)) (fun _ hs ↦ hs.1.2)).contDiffOn
  have hg : Qj ℝ ∞ g W :=
    (contMDiffOn_chart.comp (hβ.mono (fun _ hs ↦ hs.2.1)) (fun _ hs ↦ hs.2.2)).contDiffOn
  let V := (W ∩ f ⁻¹' Metric.ball y R) ∩ ((W ∩ g ⁻¹' Metric.ball y R) ∩ Set.Ioo 0 b)
  have hV : IsOpen V := (hf.continuousOn.isOpen_inter_preimage hW Metric.isOpen_ball).inter
    ((hg.continuousOn.isOpen_inter_preimage hW Metric.isOpen_ball).inter isOpen_Ioo)
  have hcV : c ∈ V := by
    refine ⟨⟨hcW, ?_⟩, ⟨hcW, ?_⟩, hc⟩
    · exact Metric.mem_ball_self hR
    · change e (β c) ∈ Metric.ball (e (α c)) R
      rw [heq]
      exact Metric.mem_ball_self hR
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hcV)
  have hrI : Set.Icc (c - r) (c + r) ⊆ V := by
    simpa only [Real.closedBall_eq_Icc] using hrV
  have hleft := (hrI (show c - r ∈ Set.Icc (c - r) (c + r) from ⟨le_rfl, by linarith⟩)).2.2
  have hright := (hrI (show c + r ∈ Set.Icc (c - r) (c + r) from ⟨by linarith, le_rfl⟩)).2.2
  have hrc : r < c := by linarith [hleft.1]
  have y8o : c + r < b := hright.2
  have hrW : Set.Icc (c - r) (c + r) ⊆ W := fun s hs ↦ (hrI hs).1.1
  have hrD : Set.Icc (c - r) (c + r) ⊆ D := fun s hs ↦ (hrW hs).1.1
  have hfK (s : ℝ) (hs : s ∈ Set.Icc (c - r) (c + r)) : f s ∈ K :=
    Metric.ball_subset_closedBall (hrI hs).1.2
  have hgK (s : ℝ) (hs : s ∈ Set.Icc (c - r) (c + r)) : g s ∈ K :=
    Metric.ball_subset_closedBall (hrI hs).2.1.2
  obtain ⟨L, _, hL⟩ := y7X f g W hW hf hg c r hr hrW
    (congrArg e heq)
  obtain ⟨Cj, hCj, y8p⟩ := y8q F jo T iE aaJ ko p
    (Set.Icc (c - r) (c + r)) K isCompact_Icc hK (hrD.trans htime) hKt L
  have hda := ix1 F jo T iE aaJ ko α D hD hα htime
  have hdb := ix1 F jo T iE aaJ ko β D hD hβ htime
  obtain ⟨Ca, hCa⟩ := isCompact_Icc.exists_bound_of_continuousOn (hda.continuousOn.mono hI)
  obtain ⟨Cb, hCb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hdb.continuousOn.mono hI)
  let C := |Cj| + |Ca| + |Cb|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have jRQ : Ca ≤ C := by dsimp [C]; linarith [le_abs_self Ca, abs_nonneg Cj, abs_nonneg Cb]
  have y8r : Cb ≤ C := by dsimp [C]; linarith [le_abs_self Cb, abs_nonneg Cj, abs_nonneg Ca]
  have y8s : Cj ≤ C := by dsimp [C]; linarith [le_abs_self Cj, abs_nonneg Ca, abs_nonneg Cb]
  refine ⟨r, hr, hrc, y8o, C, hC, ?_⟩
  intro d hd hdr
  let γ := eer (n := n) α β p c r d
  let k := bAF f g c d
  have hkK (s : ℝ) (hs : s ∈ Set.Icc (c - r) (c + r)) : k s ∈ K :=
    lw3 f g c d s K (convex_closedBall y R) (hfK s hs) (hgK s hs)
  have hαs (s : ℝ) (hs : s ∈ Set.Icc (c - r) (c + r)) : α s ∈ e.source := (hrW hs).1.2
  have hβs (s : ℝ) (hs : s ∈ Set.Icc (c - r) (c + r)) : β s ∈ e.source := (hrW hs).2.2
  have hγ := y8e α β p c r d hr hd hdr D hD hrD hα hβ hαs hβs
    (fun s hs ↦ hKt (hkK s (Set.Ioo_subset_Icc_self hs)))
  refine ⟨γ, hγ, ?_, ?_, ?_⟩
  · intro s hs
    exact qf4 α β p c r d hr hd hαs s hs
  · intro s hs
    exact qf5 α β p c r d hr hd hβs s hs
  · intro s hs
    have hsI : s ∈ Set.Icc (c - r) (c + r) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsO : s ∈ Set.Ioo (c - r) (c + r) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsB : s ∈ Set.Icc 0 b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨(hCa s hsB).trans jRQ, (hCb s hsB).trans y8r, ?_⟩
    have he : γ =ᶠ[𝓝 s] (fun t ↦ e.symm (k t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hsO] with t ht
      exact j3i α β p c r d t (Set.Ioo_subset_Icc_self ht)
    have hkd : Qt k (deriv k s) s :=
      (((qfU f g c d W hf hg).contDiffAt
        (hW.mem_nhds (hrW hsI))).differentiableAt (by simp)).hasDerivAt
    rw [gIx F T γ _ s he,
      y8t F T p k s (deriv k s) hkd (hKt (hkK s hsI))]
    exact (y8p s hsI (k s) (hkK s hsI) (deriv k s) (hL d hd hdr.le s hs)).trans y8s
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter
universe u v
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {P : Type v} [Qf P] [Qh ℝ P] {J : Set ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem y8c (F : bY n M J) (T iE : ℝ)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J) (p : M)
    (C : (P × E) × ℝ → ℝ) (U : Set ((P × E) × ℝ))
    (hU : IsOpen U) (hC : ContDiffOn ℝ ∞ C U)
    (z0 : (P × E) × ℝ) (hz0 : z0 ∈ U)
    (hy0 : z0.1.2 ∈ (chartAt E p).target) (ht0 : 0 < z0.2) (cbd : z0.2 < iE) :
    ∃ W : Set ((P × E) × ℝ), IsOpen W ∧ z0 ∈ W ∧
      W ⊆ U ∩ ((Set.univ ×ˢ (chartAt E p).target) ×ˢ Set.Ioo 0 iE) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ W,
        let q := (chartAt E p).symm z.1.2
        let f : M × ℝ → ℝ := fun w ↦ C ((z.1.1, (chartAt E p) w.1), w.2)
        |deriv (fun s ↦ f (q, s)) z.2| ≤ B ∧
        aTL F T f z.2 q ≤ B ∧
        ∀ v : TangentSpace (𝓡 n) q,
          (F.connection (T - z.2)).k8 (fun x ↦ f (x, z.2)) q v v ≤
            B * (F.metric (T - z.2)).inner q v v := by
  classical
  let e := chartAt E p
  let S := U ∩ ((Set.univ ×ˢ e.target) ×ˢ Set.Ioo 0 iE)
  have hS : IsOpen S := hU.inter ((isOpen_univ.prod e.open_target).prod isOpen_Ioo)
  have hzS : z0 ∈ S := ⟨hz0, ⟨Set.mem_univ _, hy0⟩, ht0, cbd⟩
  let G : (P × E) × ℝ → E →L[ℝ] E →L[ℝ] ℝ :=
    fun z ↦ aqy F T p (Real.sqrt z.2, z.1.2)
  let L := eXG C
  let H := mlj F T p C
  let d : (P × E) × ℝ → ℝ := fun z ↦ fderiv ℝ C z ((0, 0), 1)
  have hG : ContDiffOn ℝ ∞ G S :=
    (bGy F T iE aaJ ko p).comp
      ((contDiffOn_snd.sqrt (fun z hz ↦ hz.2.2.1.ne')).prodMk
        contDiff_fst.snd.contDiffOn) (fun z hz ↦
          ⟨⟨(neg_neg_of_pos (Real.sqrt_pos.mpr aaJ)).trans_le (Real.sqrt_nonneg _),
            Real.sqrt_lt_sqrt hz.2.2.1.le hz.2.2.2⟩, hz.2.1.2⟩)
  have hL := (j3d C U hU hC).contDiffAt (hU.mem_nhds hz0)
  have hH := (y68 F T iE aaJ ko p C U hU hC).contDiffAt
    (hS.mem_nhds hzS)
  have hd : ContDiffAt ℝ ∞ d z0 :=
    ((hC.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const).contDiffAt
      (hU.mem_nhds hz0)
  obtain ⟨c, hc, V, hV, hzV, atg⟩ := y85
    G z0 ((hG.contDiffAt (hS.mem_nhds hzS)).continuousAt)
      (fun u hu ↦ bUs F T p (Real.sqrt z0.2, z0.1.2) hy0 u hu)
  let D := max ‖L z0‖ (max ‖H z0‖ |d z0|) + 1
  have hD : 0 ≤ D := by
    have := le_max_left ‖L z0‖ (max ‖H z0‖ |d z0|)
    have := norm_nonneg (L z0)
    dsimp only [D]
    linarith
  have hLD : ‖L z0‖ < D := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hHD : ‖H z0‖ < D := lt_of_le_of_lt
    ((le_max_left _ _).trans (le_max_right _ _)) (lt_add_one _)
  have hdD : |d z0| < D := lt_of_le_of_lt
    ((le_max_right _ _).trans (le_max_right _ _)) (lt_add_one _)
  have iJ : ∀ᶠ z in 𝓝 z0,
      z ∈ S ∧ z ∈ V ∧ ‖L z‖ ≤ D ∧ ‖H z‖ ≤ D ∧ |d z| ≤ D := by
    filter_upwards [hS.mem_nhds hzS, hV.mem_nhds hzV,
      hL.continuousAt.norm.eventually (isOpen_Iio.mem_nhds hLD),
      hH.continuousAt.norm.eventually (isOpen_Iio.mem_nhds hHD),
      hd.continuousAt.abs.eventually (isOpen_Iio.mem_nhds hdD)] with z hz hzV hLz hHz hdz
    exact ⟨hz, hzV, hLz.le, hHz.le, hdz.le⟩
  obtain ⟨W, hWsub, hW, hzW⟩ := mem_nhds_iff.mp iJ
  let B := max D (max ((n : ℝ) * D ^ 2 / c) (D / c))
  have hDB : D ≤ B := le_max_left _ _
  have hGB : (n : ℝ) * D ^ 2 / c ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hHB : D / c ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨W, hW, hzW, fun z hz ↦ (hWsub hz).1, B, hD.trans hDB, ?_⟩
  intro z hz
  obtain ⟨hzS, hzV, hLz, hHz, hdz⟩ := hWsub hz
  let q := e.symm z.1.2
  let f : M × ℝ → ℝ := fun w ↦ C ((z.1.1, e w.1), w.2)
  have hy := hzS.2.1.2
  have ht := hzS.2.2.1
  obtain ⟨fO, kJ, htime⟩ := y65 F T iE aaJ ko
    p C U hU hC z.1.1 z.1.2 z.2 hy ht hzS.2.2.2 hzS.1
  have d7 (u : E) : G z u u = (F.metric (T - z.2)).inner q
      (aaf p u q) (aaf p u q) := by
    rw [aUn p u z.1.2 hy]
    change (F.metric (T - (Real.sqrt z.2) ^ 2)).inner q _ _ = _
    rw [Real.sq_sqrt ht.le]
    rfl
  have y86 (v : TangentSpace (𝓡 n) q) :
      (mvfderiv (𝓡 n) (fun x ↦ f (x, z.2)) q v) ^ 2 ≤
        (D ^ 2 / c) * (F.metric (T - z.2)).inner q v v := by
    obtain ⟨u, hu⟩ := (epy p z.1.2 hy).2 v
    have hu' : aaf p u q = v :=
      (aUn p u z.1.2 hy).trans hu
    rw [← hu', fO, ← d7]
    exact y87 (G z) c D hc hD (atg z hzV) (L z) hLz u
  have dxe (v : TangentSpace (𝓡 n) q) :
      (F.connection (T - z.2)).k8 (fun x ↦ f (x, z.2)) q v v ≤
        (D / c) * (F.metric (T - z.2)).inner q v v := by
    obtain ⟨u, hu⟩ := (epy p z.1.2 hy).2 v
    have hu' : aaf p u q = v :=
      (aUn p u z.1.2 hy).trans hu
    rw [← hu', kJ, ← d7]
    exact y88 (G z) c D hc hD (atg z hzV) (H z) hHz u
  refine ⟨?_, ?_, ?_⟩
  · have aI4 : deriv (fun s ↦ f (q, s)) z.2 = d z := htime
    exact (by rwa [aI4] : |deriv (fun s ↦ f (q, s)) z.2| ≤ D).trans hDB
  · letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric (T - z.2)).toRiemannianMetric⟩
    let b := (F.metric (T - z.2)).orthonormalBasis q
    have hb (i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) q))) :
        (F.metric (T - z.2)).inner q (b i) (b i) = 1 := by
      change inner ℝ (b i) (b i) = 1
      simp
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) q) = n := by
      change Module.finrank ℝ E = n
      simp
    apply le_trans _ hGB
    calc
      aTL F T f z.2 q ≤
          ∑ _i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) q)), D ^ 2 / c := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [hb i, mul_one] using y86 (b i)
      _ = (n : ℝ) * D ^ 2 / c := by simp [hdim, mul_div_assoc]
  · intro v
    have hv : 0 ≤ (F.metric (T - z.2)).inner q v v := by
      rcases eq_or_ne v 0 with rfl | hne
      · simp
      · exact ((F.metric (T - z.2)).pos q v hne).le
    exact (dxe v).trans (mul_le_mul_of_nonneg_right hHB hv)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qr M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem gMI [T2Space M]
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) (x : M) :
    ∃ Z : Qd (𝓡 n) p, A.gamma Z b = x ∧
      aEx F T 0 b (A.path Z b hb hmax) := by
  obtain ⟨q, hq0, hqb, aKC⟩ := hL.lQY 0 b le_rfl hb hmax.le p x
  obtain ⟨Z, heq, _⟩ := gMK jo hL aaJ ko
    A b hb hmax q hq0 aKC
  have aeG : Set.EqOn q.curve (A.path Z b hb hmax).curve (Set.Icc 0 b) := by
    rw [A.aFA]
    exact heq
  exact ⟨Z, (heq (show b ∈ Set.Icc 0 b from ⟨hb.le, le_rfl⟩)).symm.trans hqb,
    (j26 q (A.path Z b hb hmax) aeG).mp aKC⟩
theorem qfj (hL : an6 F T iE)
    (A : apa F T iE p) (Z : Qd (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    aat F T p (A.gamma Z b) b ≤ A.action Z b / (2 * Real.sqrt b) := by
  have h0 : (A.path Z b hb hmax).curve 0 = p :=
    (congrFun (A.aFA Z b hb hmax) 0).trans (A.bfQ Z)
  have j6 := congrFun (A.aFA Z b hb hmax) b
  have h := cve hL hb hmax.le (A.path Z b hb hmax) h0 j6
  simpa only [A.aFA, apa.action] using h
theorem iFq (hL : an6 F T iE)
    (A : apa F T iE p) (Z : Qd (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    aat F T p (A.gamma Z b) b = A.action Z b / (2 * Real.sqrt b) ↔
      aEx F T 0 b (A.path Z b hb hmax) := by
  have h0 : (A.path Z b hb hmax).curve 0 = p :=
    (congrFun (A.aFA Z b hb hmax) 0).trans (A.bfQ Z)
  have j6 := congrFun (A.aFA Z b hb hmax) b
  have hden : 0 < 2 * Real.sqrt b := mul_pos zero_lt_two (Real.sqrt_pos.mpr hb)
  constructor
  · intro heq q hq0 hqb
    have h := cve hL hb hmax.le q (hq0.trans h0) (hqb.trans j6)
    rw [heq] at h
    have afT := (div_le_div_iff_of_pos_right hden).mp h
    simpa only [A.aFA, apa.action] using afT
  · intro hmin
    have h := mkW hL hb hmax.le (A.path Z b hb hmax) h0 j6 hmin
    simpa only [A.aFA, apa.action] using h
end PoincareMT.xT
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
noncomputable section
universe u
namespace PoincareMT.aaE.Variation.Frame
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
theorem mkM {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (htime : ∀ s ∈ U, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (C : Set ℝ) (hC : Ql C) (hCU : C ⊆ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ C, ∀ v : Qd (𝓡 n) (γ t),
      ∃ A : bGA F T γ U t v,
        Ioo (t - d) (t + d) ⊆ A.domain := by
  classical
  choose W r hW hmem hWU hr adR using fun t : C ↦
    iFn F T γ U hU htime hγ t (hCU t.property)
  obtain ⟨S, hS⟩ := hC.elim_finite_subcover W hW
    (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, hmem ⟨t, ht⟩⟩)
  have hbound (S : Finset C) : ∃ d : ℝ, 0 < d ∧ ∀ i ∈ S, d ≤ r i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i S _ ih =>
      obtain ⟨d, hd, hdi⟩ := ih
      refine ⟨min d (r i), lt_min hd (hr i), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hdi j hj)
  obtain ⟨d, hd, hdi⟩ := hbound S
  refine ⟨d, hd, ?_⟩
  intro t ht v
  obtain ⟨i, hi, hti⟩ := mem_iUnion₂.mp (hS ht)
  obtain ⟨P, hPU, hP₀, hP⟩ := adR i t hti v
  let A : bGA F T γ U t v := {
    domain := Ioo (t - r i) (t + r i)
    acq := isOpen_Ioo
    blx := isPreconnected_Ioo
    bbc := ⟨by linarith [hr i], by linarith [hr i]⟩
    aIH := hPU
    field := P
    adapted := hP
    cn8 := hP₀ }
  refine ⟨A, ?_⟩
  intro s hs
  change t - r i < s ∧ s < t + r i
  have hle := hdi i hi
  constructor <;> linarith [hs.1, hs.2]
private theorem mkN (D : Set ℝ) (hD : IsOpen D)
    (a c s₀ : ℝ) (hs₀ : s₀ ∈ Icc a c) (h₀ : s₀ ∈ D) (r : ℝ) (hr : 0 < r)
    (hstep : ∀ t ∈ Icc a c, t ∈ D → Ioo (t - r) (t + r) ⊆ D) :
    Icc a c ⊆ D := by
  let C := Icc a c
  let : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let A : Set C := {t | (t : ℝ) ∈ D}
  have hopen : IsOpen A := hD.preimage continuous_subtype_val
  have hcompl : IsOpen Aᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hN : Ioo ((t : ℝ) - r) ((t : ℝ) + r) ∈ 𝓝 (t : ℝ) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [continuousAt_subtype_val.preimage_mem_nhds hN] with z hz
    change (z : ℝ) ∉ D
    intro hzD
    apply ht
    exact hstep z z.property hzD ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have bFk : A = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hcompl, hopen⟩
    ⟨⟨s₀, hs₀⟩, h₀⟩
  intro s hs
  have hm : (⟨s, hs⟩ : C) ∈ A := by rw [bFk]; trivial
  exact hm
theorem mkC {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (htime : ∀ s ∈ U, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (hγ : Qc 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (a c s₀ : ℝ) (hCU : Icc a c ⊆ U) (hs₀ : s₀ ∈ Icc a c)
    (v₀ : Qd (𝓡 n) (γ s₀)) :
    ∃ (D : Set ℝ) (P : ∀ t, Qd (𝓡 n) (γ t)),
      IsOpen D ∧ IsPreconnected D ∧ Icc a c ⊆ D ∧ D ⊆ U ∧
        P s₀ = v₀ ∧ aL5 F T γ P D := by
  let A := iFl F T γ U hU htime hγ s₀ (hCU hs₀) v₀
  obtain ⟨d, hd, bql⟩ := mkM F T γ U hU htime hγ
    (Icc a c) isCompact_Icc hCU
  have hcover : Icc a c ⊆ A.domain := by
    apply mkN A.domain A.acq a c s₀ hs₀
      A.bbc d hd
    intro t ht htA
    obtain ⟨B, hB⟩ := bql t ht (A.field t)
    exact hB.trans (mkK F T γ U hU htime hγ
      s₀ (hCU hs₀) v₀ t htA B)
  exact ⟨A.domain, A.field, A.acq, A.blx, hcover,
    A.aIH, A.cn8, A.adapted⟩
end PoincareMT.aaE.Variation.Frame
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 2)) M] [Qg (𝓡 2) ∞ M]
local instance afr6 : Qf (Qa ℝ (Fin 2) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afr7 : Qh ℝ (Qa ℝ (Fin 2) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afr8 : Qf
    (Qa ℝ (Fin 2) →L[ℝ] Qa ℝ (Fin 2) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afr9 : Qh ℝ
    (Qa ℝ (Fin 2) →L[ℝ] Qa ℝ (Fin 2) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 2600000 in
theorem j1Y {J : Set ℝ} {F : bY 2 M J}
    {T τ₁ τ₂ : ℝ}
    (aoS : Qn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2))
    (htime : ∀ r ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂), T - r ^ 2 ∈ interior J)
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p)
    (D : aHY V)
    (atM : ∀ r ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂),
      ∀ W : Qd (𝓡 2) (V.ac1 r),
        aUN F T V.ac1
          (abF τ₁ τ₂) D.aNZ r W = 0) {s : ℝ}
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    a2O (abF τ₁ τ₂) V.afZ
        (a2O (abF τ₁ τ₂) V.afZ
          (aME V)) (s, 0) =
      derivWithin (bC0 V D) (abF τ₁ τ₂) s +
        bDB V D s := by
  let C := abF τ₁ τ₂
  let I := Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)
  let x := V.ac1 s
  let e := extChartAt (𝓡 2) x
  let U := e.target
  let O := aVU F T x
  let Ω := bUq V x ∩ Prod.fst ⁻¹' I
  let G := ac9 F T x
  let P := ay9 F T x
  let Γ := Frame.cif G
  let q := aDu V x
  have hC : Qq ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have hsC : s ∈ C := Ioo_subset_Icc_self hs
  have hsN : C ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hO : IsOpen O := aTO F T x
  have hΩ : IsOpen Ω := (cn5 V x).inter
    (isOpen_Ioo.preimage continuous_fst)
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin 2)) x).source :=
    mem_chart_source _ _
  have hsΩ : (s, (0 : ℝ)) ∈ Ω := ⟨⟨V.aA2 ⟨hsC, hzero⟩, hx⟩, hs⟩
  have hG : Qj ℝ ∞ G O := bhO F T x
  have hP : Qj ℝ ∞ P O := cKA F T aoS x
  have hpos : ∀ z ∈ O, ∀ v : Qa ℝ (Fin 2), v ≠ 0 → 0 < G z v v :=
    fun z hz ↦ drD F T x hz
  have hΓ : Qj ℝ ∞ Γ O :=
    Frame.j3v G O hO hG hpos
  have hq : Qj ℝ ∞ q Ω := (cCX V x).mono inter_subset_left
  have hmap : MapsTo (fun z ↦ (z.1, q z)) Ω O := by
    intro z hz
    refine ⟨cUd (htime z.1 hz.2), e.map_source ?_⟩
    have hsrc : V.wJ z.1 z.2 ∈
        (chartAt (Qa ℝ (Fin 2)) x).source := hz.1.2
    simpa only [e, extChartAt_source] using hsrc
  have hsym (z : ℝ × Qa ℝ (Fin 2)) (hz : z ∈ O)
      (v w : Qa ℝ (Fin 2)) : G z v w = G z w v :=
    eXr F T x hz v w
  have qgR (z : ℝ × Qa ℝ (Fin 2)) (hz : z ∈ O) :
      ∀ᶠ q in 𝓝 z, ∀ v w, G q v w = G q w v := by
    filter_upwards [hO.mem_nhds hz] with q hq
    exact hsym q hq
  have lV (z : ℝ × Qa ℝ (Fin 2)) (hz : z ∈ O)
      (y v w : Qa ℝ (Fin 2)) :
      fderiv ℝ (fun a ↦ G (z.1, a)) z.2 y v w = G z (Γ z y v) w + G z v (Γ z y w) := by
    rw [(bPA hO G hG hz).fderiv]
    exact Frame.zaA G z
      (((hG z hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
      (qgR z hz) (hpos z hz) y v w
  have bl7 (z : ℝ × Qa ℝ (Fin 2)) (hz : z ∈ O)
      (v w : Qa ℝ (Fin 2)) : Γ z v w = Γ z w v :=
    Frame.zaB G z
      (((hG z hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
      (qgR z hz) v w
  have hid := iiY hΩ hO G P Γ q hG hP hΓ hq hmap
    hsym lV bl7 hsΩ
  dsimp only at hid
  rw [mh1 V D hs hx (htime s hs),
    mh3 aoS V D hs hx (htime s hs),
    atM s hs, sub_zero] at hid
  have b0m : ∀ᶠ u in 𝓝 (0 : ℝ), (s, u) ∈ Ω :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hsΩ)
  have iiZ : (fun u ↦ aME V (s, u)) =ᶠ[𝓝 (0 : ℝ)]
      (fun u ↦ dCt G P q (s, u)) := by
    filter_upwards [b0m] with u hu
    exact (mhZ V hu.1).symm
  have hL := b6e aoS V
  have hL' := b0C hC isOpen_Ioo _ hL
  have fO : (fun u ↦ a2O C V.afZ
      (aME V) (s, u)) =ᶠ[𝓝 (0 : ℝ)]
      (fun u ↦ deriv (fun v ↦ aME V (s, v)) u) := by
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with u hu
    exact (czC isOpen_Ioo _ hL hsC hu).deriv.symm
  have z8 := (czC isOpen_Ioo _ hL' hsC hzero).deriv.symm
  have dbQ := (z8.trans fO.deriv_eq).trans iiZ.deriv.deriv_eq
  have dCw : ∀ᶠ r in 𝓝 s, (r, (0 : ℝ)) ∈ Ω :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hsΩ)
  have eJl : (fun r ↦ dSc G Γ q (r, 0)) =ᶠ[𝓝 s]
      bC0 V D := by
    filter_upwards [dCw] with r hr
    exact mh0 V D (Ioo_subset_Icc_self hr.2)
      hr.1.2 (htime r hr.2)
  rw [eJl.deriv_eq, ← derivWithin_of_mem_nhds hsN] at hid
  exact dbQ.trans hid
end PoincareMT.aaE.Variation.Geometry
end
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
def dGo {J : Set ℝ} (F : bY n M J)
    (T b s0 : ℝ) (q0 : Qk (𝓡 n) M) : Set ℝ :=
  ⋃ A : cKF F T b s0 q0, A.domain
noncomputable def fqa {J : Set ℝ} (F : bY n M J)
    (T b s0 : ℝ) (q0 : Qk (𝓡 n) M) (s : ℝ) : M := by
  classical
  exact if hs : s ∈ dGo F T b s0 q0 then
    (Classical.choose (Set.mem_iUnion.mp hs)).curve s else q0.proj
theorem mlp {J : Set ℝ} (F : bY n M J)
    (T b s0 : ℝ) (q0 : Qk (𝓡 n) M) :
    IsOpen (dGo F T b s0 q0) :=
  isOpen_iUnion (fun A ↦ A.acq)
theorem y7i {J : Set ℝ} (F : bY n M J)
    (T b s0 : ℝ) (q0 : Qk (𝓡 n) M) :
    IsPreconnected (dGo F T b s0 q0) :=
  isPreconnected_iUnion ⟨s0, Set.mem_iInter.mpr (fun A ↦ A.bbc)⟩
    (fun A ↦ A.blx)
theorem y7j {J : Set ℝ} (F : bY n M J)
    (T b s0 : ℝ) (q0 : Qk (𝓡 n) M) :
    dGo F T b s0 q0 ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b) := by
  intro s hs
  obtain ⟨A, hsA⟩ := Set.mem_iUnion.mp hs
  exact A.agF hsA
theorem cKF.eep {J : Set ℝ}
    {F : bY n M J} {T b s0 : ℝ} {q0 : Qk (𝓡 n) M}
    (A : cKF F T b s0 q0) :
    A.domain ⊆ dGo F T b s0 q0 :=
  fun _ hs ↦ Set.mem_iUnion.mpr ⟨A, hs⟩
theorem cKF.y7k {J : Set ℝ} [T2Space M]
    {F : bY n M J} {T b s0 : ℝ} {q0 : Qk (𝓡 n) M}
    (A B : cKF F T b s0 q0)
    (jo : kD.{u}) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) :
    Set.EqOn (aQr (n := n) A.curve) (aQr (n := n) B.curve)
      (A.domain ∩ B.domain) := by
  exact mlq F jo T b hb ko A.curve B.curve
    (A.domain ∩ B.domain) (A.acq.inter B.acq)
    (A.blx.ordConnected.inter B.blx.ordConnected).isPreconnected
    (fun _ hs ↦ A.agF hs.1) (A.isLocal.mono Set.inter_subset_left)
    (B.isLocal.mono Set.inter_subset_right) s0 ⟨A.bbc, B.bbc⟩
    (A.cT9.trans B.cT9.symm)
theorem qfI {J : Set ℝ} [T2Space M]
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (s0 : ℝ) (q0 : Qk (𝓡 n) M)
    (A : cKF F T b s0 q0) :
    Set.EqOn (fqa F T b s0 q0) A.curve A.domain := by
  intro s hs
  have hsD := A.eep hs
  let B := Classical.choose (Set.mem_iUnion.mp hsD)
  have hsB : s ∈ B.domain := Classical.choose_spec (Set.mem_iUnion.mp hsD)
  have hp := B.y7k A jo hb ko ⟨hsB, hs⟩
  unfold fqa
  rw [dif_pos hsD]
  exact congrArg Bundle.TotalSpace.proj hp
theorem qfJ {J : Set ℝ} [T2Space M]
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (s0 : ℝ) (q0 : Qk (𝓡 n) M)
    (A : cKF F T b s0 q0) (s : ℝ) (hs : s ∈ A.domain) :
    fqa F T b s0 q0 =ᶠ[𝓝 s] A.curve := by
  filter_upwards [A.acq.mem_nhds hs] with t ht
  exact qfI F jo T b hb ko s0 q0 A ht
theorem mlr {J : Set ℝ} [T2Space M]
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (s0 : ℝ) (q0 : Qk (𝓡 n) M) :
    cC1 F T (fqa F T b s0 q0)
      (dGo F T b s0 q0) := by
  apply cC1.fp8
  intro s hs
  obtain ⟨A, hsA⟩ := Set.mem_iUnion.mp hs
  exact ⟨A.curve, A.domain, A.acq, hsA, A.isLocal,
    qfJ F jo T b hb ko s0 q0 A s hsA⟩
noncomputable def j3e {J : Set ℝ} [T2Space M]
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (s0 : ℝ) (hs0 : s0 ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (q0 : Qk (𝓡 n) M) : cKF F T b s0 q0 where
  domain := dGo F T b s0 q0
  acq := mlp F T b s0 q0
  blx := y7i F T b s0 q0
  bbc := by
    obtain ⟨A⟩ := qfK F jo T b hb ko s0 hs0 q0
    exact A.eep A.bbc
  agF := y7j F T b s0 q0
  curve := fqa F T b s0 q0
  isLocal := mlr F jo T b hb ko s0 q0
  cT9 := by
    obtain ⟨A⟩ := qfK F jo T b hb ko s0 hs0 q0
    exact (mlf (qfJ F jo T b hb
      ko s0 q0 A s0 A.bbc)).eq_of_nhds.trans A.cT9
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "Z" => ℝ × (V × V)
local notation "Q" => ℝ × TangentBundle (𝓡 n) M
theorem y7D {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (z0 : Q) (htime : z0.1 ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) :
    ∃ (O : Set Q) (r : ℝ), IsOpen O ∧ z0 ∈ O ∧ 0 < r ∧
      ∀ z ∈ O, ∃ A : cKF F T b z.1 z.2,
        A.domain = Set.Ioo (z.1 - r) (z.1 + r) := by
  let p := z0.2.proj
  let B : Set Q := Set.univ ×ˢ {q : Qk (𝓡 n) M | q.proj ∈ (chartAt V p).source}
  let c : Q → Z := fun z ↦ (z.1, bGz p z.2)
  have hB : IsOpen B := isOpen_univ.prod ((chartAt V p).open_source.preimage
    (FiberBundle.continuous_proj V (Qd (𝓡 n))))
  have hc : Qm c B := continuous_fst.continuousOn.prodMk
    ((hP9 p).comp continuous_snd.continuousOn (fun _ hz ↦ hz.2))
  obtain ⟨A⟩ := mlv F jo T b hb ko p (c z0)
    ⟨htime, (chartAt V p).map_source (mem_chart_source V p)⟩
  let O := B ∩ c ⁻¹' A.neighborhood
  have hO : IsOpen O := hc.isOpen_inter_preimage hB A.a5x
  refine ⟨O, A.radius, hO, ⟨⟨Set.mem_univ _, mem_chart_source V p⟩, A.aCc⟩,
    A.radius_pos, ?_⟩
  intro z hz
  let S : cKF F T b z.1 z.2 := {
    domain := Set.Ioo (z.1 - A.radius) (z.1 + A.radius)
    acq := isOpen_Ioo
    blx := isPreconnected_Ioo
    bbc := ⟨by linarith [A.radius_pos], by linarith [A.radius_pos]⟩
    agF := fun s hs ↦ A.agF (c z) hz.2 s hs
    curve := A.curve (c z)
    isLocal := A.mlw jo hb ko (c z) hz.2
    cT9 := (A.cT9 (c z) hz.2).trans (eLQ p z.2 hz.1.2)
  }
  exact ⟨S, rfl⟩
theorem y7E {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (K : Set Q) (hK : Ql K)
    (htime : ∀ z ∈ K, z.1 ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K,
      ∃ A : cKF F T b z.1 z.2,
        Set.Ioo (z.1 - r) (z.1 + r) ⊆ A.domain := by
  classical
  choose O r hO hmem hr adR using fun z : K ↦
    y7D F jo T b hb ko z (htime z z.property)
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover O hO (fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hmem ⟨z, hz⟩⟩)
  have hbound (S : Finset K) : ∃ d : ℝ, 0 < d ∧ ∀ i ∈ S, d ≤ r i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨d, hd, hdi⟩ := ih
      refine ⟨min d (r i), lt_min hd (hr i), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hdi j hj)
  obtain ⟨d, hd, hdi⟩ := hbound S
  refine ⟨d, hd, ?_⟩
  intro z hz
  obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hS hz)
  obtain ⟨A, hA⟩ := adR i z hzi
  refine ⟨A, ?_⟩
  rw [hA]
  intro s hs
  have hle := hdi i hi
  constructor <;> linarith [hs.1, hs.2]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem y6L {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    {p : M} (A : apa F T iE p)
    (G : OpenPartialHomeomorph (TangentSpace (𝓡 n) p × ℝ) (M × ℝ))
    (htarget : G.target ⊆ Set.univ ×ˢ Set.Ioo 0 iE)
    (hinv : letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
      ContMDiffOn ((𝓡 n).prod (𝓘(ℝ, ℝ)))
        ((𝓘(ℝ, TangentSpace (𝓡 n) p)).prod (𝓘(ℝ, ℝ))) ∞ G.symm G.target) :
    ContMDiffOn ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞
      (fun w ↦ A.action (G.symm w).1 w.2 / (2 * Real.sqrt w.2)) G.target := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  intro w hw
  have ht := (htarget hw).2
  have afT : ContDiffAt ℝ ∞
      (fun v : TangentSpace (𝓡 n) p × ℝ ↦ A.action v.1 v.2) ((G.symm w).1, w.2) :=
    (j25 jo aaJ ko A).contDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨Set.mem_univ _, ht⟩)
  have hmap : ContMDiffAt ((𝓡 n).prod (𝓘(ℝ, ℝ)))
      (𝓘(ℝ, TangentSpace (𝓡 n) p × ℝ)) ∞
      (fun z : M × ℝ ↦ ((G.symm z).1, z.2)) w := by
    convert! (hinv.contMDiffAt (G.open_target.mem_nhds hw)).fst.prodMk contMDiffAt_snd using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hnum := afT.contMDiffAt.comp w hmap
  have hroot : ContMDiffAt ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞
      (fun z : M × ℝ ↦ Real.sqrt z.2) w :=
    (Real.contDiffAt_sqrt ht.1.ne').contMDiffAt.comp w contMDiffAt_snd
  exact (hnum.div₀ (contMDiffAt_const.mul hroot)
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr ht.1).ne')).contMDiffWithinAt
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
structure bGA {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (U : Set ℝ) (s0 : ℝ) (v0 : Qd (𝓡 n) (γ s0)) where
  domain : Set ℝ
  acq : IsOpen domain
  blx : IsPreconnected domain
  bbc : s0 ∈ domain
  aIH : domain ⊆ U
  field : ∀ t, Qd (𝓡 n) (γ t)
  adapted : aL5 F T γ field domain
  cn8 : field s0 = v0
theorem iFm {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (s0 : ℝ) (hs0 : s0 ∈ U) (v0 : Qd (𝓡 n) (γ s0)) :
    Nonempty (bGA F T γ U s0 v0) := by
  obtain ⟨W, d, _, hsW, _, hd, dCK⟩ :=
    iFn F T b hb ko γ U hU htime hγ s0 hs0
  obtain ⟨P, hPU, hP0, hP⟩ := dCK s0 hsW v0
  exact ⟨{
    domain := Set.Ioo (s0 - d) (s0 + d)
    acq := isOpen_Ioo
    blx := isPreconnected_Ioo
    bbc := ⟨by linarith, by linarith⟩
    aIH := hPU
    field := P
    adapted := hP
    cn8 := hP0
  }⟩
theorem bGA.eqOn {J : Set ℝ} [T2Space M] {F : bY n M J}
    {T : ℝ} {γ : ℝ → M} {U : Set ℝ} {s0 : ℝ} {v0 : Qd (𝓡 n) (γ s0)}
    (A B : bGA F T γ U s0 v0)
    (b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U) :
    ∀ t ∈ A.domain ∩ B.domain, A.field t = B.field t := by
  exact iFo F T b hb ko γ A.field B.field (A.domain ∩ B.domain)
    (A.acq.inter B.acq)
    (A.blx.ordConnected.inter B.blx.ordConnected).isPreconnected
    (fun _ ht ↦ htime (A.aIH ht.1))
    (hγ.mono (fun _ ht ↦ A.aIH ht.1))
    (A.adapted.mono Set.inter_subset_left) (B.adapted.mono Set.inter_subset_right)
    s0 ⟨A.bbc, B.bbc⟩ (A.cn8.trans B.cn8.symm)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem f1U (γ : ℝ → M) (P : ∀ t, Qd (𝓡 n) (γ t))
    (f : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U) (hf : Qj ℝ ∞ f U)
    (hP : Qc (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun t ↦ (⟨γ t, P t⟩ : Qk (𝓡 n) M)) U) :
    Qc (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun t ↦ (⟨γ t, f t • P t⟩ : Qk (𝓡 n) M)) U := by
  intro s hs
  let p := γ s
  let V := U ∩ γ ⁻¹' (chartAt E p).source
  have hV : IsOpen V := hγ.continuousOn.isOpen_inter_preimage hU (chartAt E p).open_source
  have hsV : s ∈ V := ⟨hs, mem_chart_source E p⟩
  have hq : ∀ t ∈ V, γ t ∈ (chartAt E p).source := fun _ ht ↦ ht.2
  let v : ℝ → E := fun t ↦ mfderiv (𝓡 n) (𝓡 n) (chartAt E p) (γ t) (P t)
  have hv := fpZ p γ P V (hP.mono Set.inter_subset_left) hq
  have hfv := (hf.mono Set.inter_subset_left).smul hv
  have hlocal : Qc (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun t ↦ (⟨γ t, aaf p (f t • v t) (γ t)⟩ : Qk (𝓡 n) M)) V :=
    (dy6 p (fun t ↦ f t • v t) V hfv).comp
      (contMDiffOn_id.prodMk (hγ.mono Set.inter_subset_left)) (fun t ht ↦ ⟨ht, ht.2⟩)
  apply ((hlocal.contMDiffAt (hV.mem_nhds hsV)).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hV.mem_nhds hsV] with t ht
  have hrep := bms p (γ t) (P t) ht.2
  change (⟨γ t, f t • P t⟩ : TangentBundle (𝓡 n) M) =
    ⟨γ t, (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) (γ t)).inverse (f t • v t)⟩
  rw [map_smul]
  change (⟨γ t, f t • P t⟩ : TangentBundle (𝓡 n) M) =
    ⟨γ t, f t • aaf p (v t) (γ t)⟩
  rw [hrep]
set_option backward.isDefEq.respectTransparency false in
theorem mkw {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (P : ∀ t, Qd (𝓡 n) (γ t)) (f : ℝ → ℝ)
    (K U : Set ℝ) (hU : IsOpen U)
    (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U) (hf : Qj ℝ ∞ f U)
    (hP : Qc (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun t ↦ (⟨γ t, P t⟩ : Qk (𝓡 n) M)) U)
    (HP : agB (n := n) K γ P)
    (HY : agB (n := n) K γ (fun t ↦ f t • P t))
    (s : ℝ) (hs : s ∈ K) (hsU : s ∈ U) (hKd : UniqueDiffWithinAt ℝ K s)
    (htime : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) :
    ajM F (fun r ↦ T - r ^ 2) γ (fun t ↦ f t • P t) K HY s =
      deriv f s • P s + f s • ajM F (fun r ↦ T - r ^ 2) γ P K HP s := by
  let p := γ s
  let e := chartAt E p
  let V := U ∩ γ ⁻¹' e.source
  have hV : IsOpen V := hγ.continuousOn.isOpen_inter_preimage hU e.open_source
  have hsV : s ∈ V := ⟨hsU, mem_chart_source E p⟩
  have hq : ∀ t ∈ V, γ t ∈ e.source := fun _ ht ↦ ht.2
  let v : ℝ → E := fun t ↦ mfderiv (𝓡 n) (𝓡 n) e (γ t) (P t)
  have hv := fpZ p γ P V (hP.mono Set.inter_subset_left) hq
  have ck2 : ∀ t ∈ V, aaf p (v t) (γ t) = P t :=
    fun t ht ↦ bms p (γ t) (P t) ht.2
  have hfv := (hf.mono Set.inter_subset_left).smul hv
  have y5Z : ∀ t ∈ K ∩ V, aaf p (f t • v t) (γ t) = f t • P t := by
    intro t ht
    change (mfderiv (𝓡 n) (𝓡 n) e (γ t)).inverse (f t • v t) = _
    rw [map_smul]
    exact congrArg (fun x : Qd (𝓡 n) (γ t) ↦ f t • x) (ck2 t ht.2)
  have y50 := fp6 F T b hb ko p γ P K V HP
    hV (hγ.mono Set.inter_subset_left) hq v hv (fun t ht ↦ ck2 t ht.2)
    s hs hsV hKd htime
  have y51 := fp6 F T b hb ko p γ
    (fun t ↦ f t • P t) K V HY hV (hγ.mono Set.inter_subset_left) hq
    (fun t ↦ f t • v t) hfv y5Z s hs hsV hKd htime
  have hfd := ((hf.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)).hasDerivAt
  have hvd := ((hv.contDiffAt (hV.mem_nhds hsV)).differentiableAt (by simp)).hasDerivAt
  have hd : deriv (fun t ↦ f t • v t) s = deriv f s • v s + f s • deriv v s :=
    (hfd.smul hvd).deriv.trans (add_comm _ _)
  rw [y51, y50, hd, qe9]
  change (mfderiv (𝓡 n) (𝓡 n) e (γ s)).inverse _ =
    deriv f s • P s + f s • (mfderiv (𝓡 n) (𝓡 n) e (γ s)).inverse _
  simp only [map_add, map_smul, smul_add]
  rw [show (mfderiv (𝓡 n) (𝓡 n) e (γ s)).inverse (v s) = P s from ck2 s hsV]
  abel
set_option backward.isDefEq.respectTransparency false in
theorem aL5.qeQ {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (P : ∀ t, Qd (𝓡 n) (γ t)) (K U : Set ℝ)
    (hU : IsOpen U) (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (hP : aL5 F T γ P U) (H : agB (n := n) K γ P)
    (s : ℝ) (hs : s ∈ K) (hsU : s ∈ U) (hKd : UniqueDiffWithinAt ℝ K s)
    (htime : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) :
    ajM F (fun r ↦ T - r ^ 2) γ P K H s =
      (-(2 * s)) • cmz jo (F.connection (T - s ^ 2)) (γ s) (P s) := by
  let A := ajM F (fun r ↦ T - r ^ 2) γ P K H s
  let B := (-(2 * s)) • cmz jo (F.connection (T - s ^ 2)) (γ s) (P s)
  have hpair (w : Qd (𝓡 n) (γ s)) :
      (F.metric (T - s ^ 2)).inner (γ s) (A - B) w = 0 := by
    have h := mkx F T b hb ko γ P K U H
      hU hγ hP.smooth s hs hsU hKd htime (hP.equation s hsU) w
    simp only [A, B, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
      gzU]
    exact sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  by_contra hne
  exact (ne_of_gt ((F.metric (T - s ^ 2)).pos (γ s) (A - B) hne)) (hpair (A - B))
theorem aL5.qeG {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (P : ∀ t, Qd (𝓡 n) (γ t)) (f : ℝ → ℝ)
    (K U : Set ℝ) (hU : IsOpen U)
    (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U) (hf : Qj ℝ ∞ f U)
    (hP : aL5 F T γ P U)
    (HP : agB (n := n) K γ P)
    (HY : agB (n := n) K γ (fun t ↦ f t • P t))
    (s : ℝ) (hs : s ∈ K) (hsU : s ∈ U) (hKd : UniqueDiffWithinAt ℝ K s)
    (htime : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) :
    ajM F (fun r ↦ T - r ^ 2) γ (fun t ↦ f t • P t) K HY s =
      deriv f s • P s - (2 * s * f s) •
        cmz jo (F.connection (T - s ^ 2)) (γ s) (P s) := by
  rw [mkw F T b hb ko γ P f K U hU hγ hf hP.smooth
    HP HY s hs hsU hKd htime,
    aL5.qeQ F jo T b hb ko γ P K U hU hγ
      hP HP s hs hsU hKd htime, smul_smul]
  rw [show f s * -(2 * s) = -(2 * s * f s) by ring, neg_smul, ← sub_eq_add_neg]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "Q" => EuclideanSpace ℝ (Fin n)
noncomputable def fp7 (A : apa F T iE p)
    (Z W : Qd (𝓡 n) p) (z : ℝ × ℝ) : Qk (𝓡 n) M :=
  aQr (n := n) (A.wJ (Z + z.2 • W)) z.1
noncomputable def eXC (A : apa F T iE p)
    (Z W : Qd (𝓡 n) p) (x : M) (z : ℝ × ℝ) : Q × Q :=
  bGz x (fp7 A Z W z)
set_option backward.isDefEq.respectTransparency false in
theorem y5z (A : apa F T iE p)
    (Z W : Qd (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    Qc (𝓘(ℝ, ℝ × ℝ)) ((𝓡 n).prod (𝓡 n)) ∞ (fp7 A Z W)
      (bGx A Z W b hb hmax).awH := by
  let V := (bGx A Z W b hb hmax).toaqx
  have hH : Qc (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞
      (fun z ↦ V.wJ z.1 z.2) V.awH := by
    convert! V.azM using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact y5A _ _ V.aKW hH
set_option backward.isDefEq.respectTransparency false in
theorem mkq (A : apa F T iE p)
    (Z W : Qd (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) (x : M) :
    Qj ℝ ∞ (eXC A Z W x)
      ((bGx A Z W b hb hmax).awH ∩
        (fun z : ℝ × ℝ ↦ A.wJ (Z + z.2 • W) z.1) ⁻¹' (chartAt Q x).source) := by
  let V := (bGx A Z W b hb hmax).toaqx
  have hH : Qc (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞
      (fun z ↦ V.wJ z.1 z.2) V.awH := by
    convert! V.azM using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact y5B _ _ V.aKW hH x
theorem y5C
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z : Qd (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (x : M) (s : ℝ) (hs : s ∈ abF 0 b)
    (hx : A.wJ Z s ∈ (chartAt Q x).source) :
    Qt (fun r ↦ bGz x (aQr (n := n) (A.wJ Z) r))
      (aWu (aqy F T x) (a3n F T x)
        (s, bGz x (aQr (n := n) (A.wJ Z) s))) s := by
  let R := qeZ A Z b hb hmax
  let U := R.domain ∩ R.curve ⁻¹' (chartAt Q x).source
  have hU : IsOpen U := R.smooth.continuousOn.isOpen_inter_preimage R.acq
    (chartAt Q x).open_source
  have hsU : s ∈ U := ⟨R.adn hs, hx⟩
  let a : ℝ → Q := fun r ↦ (chartAt Q x) (A.wJ Z r)
  have heq : (fun r ↦ bGz x (aQr (n := n) (A.wJ Z) r))
      =ᶠ[𝓝 s] (fun r ↦ (a r, deriv a r)) := by
    filter_upwards [hU.mem_nhds hsU] with r hr
    have hd := (R.smooth.contMDiffAt (R.acq.mem_nhds hr.1)).mdifferentiableAt (by simp)
    apply Prod.ext
    · rfl
    · exact (bWa x R.curve r hr.2 hd).deriv.symm
  have azn := mkl jo aaJ ko A Z b hb hmax
    x s hs hx
  rw [heq.eq_of_nhds]
  exact azn.congr_of_eventuallyEq heq
set_option backward.isDefEq.respectTransparency false in
theorem y5D
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z W : TangentSpace (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (x : M) (s : ℝ) (hs : s ∈ abF 0 b)
    (hx : A.wJ Z s ∈ (chartAt Q x).source) :
    let P := eXC A Z W x
    let D : ℝ → Q × Q := fun r ↦ deriv (fun u ↦ P (r, u)) 0
    let B := aWu (aqy F T x) (a3n F T x)
    HasDerivAt D (fderiv ℝ B (s, P (s, 0)) (0, D s)) s := by
  let V := (bGx A Z W b hb hmax).toaqx
  let H : ℝ × ℝ → M := fun z ↦ V.wJ z.1 z.2
  let Ω := V.awH ∩ H ⁻¹' (chartAt Q x).source
  let P := eXC A Z W x
  let B := aWu (aqy F T x) (a3n F T x)
  have hH : ContMDiffOn (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ H V.awH := by
    convert! V.azM using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hΩ : IsOpen Ω := hH.continuousOn.isOpen_inter_preimage V.aKW
    (chartAt Q x).open_source
  have hP : ContDiffOn ℝ ∞ P Ω := mkq A Z W b hb hmax x
  have hsΩ : (s, (0 : ℝ)) ∈ Ω := by
    refine ⟨V.aA2 ⟨hs, neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩, ?_⟩
    change A.wJ (Z + (0 : ℝ) • W) s ∈ (chartAt Q x).source
    simpa only [zero_smul, add_zero] using hx
  let U := Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) ×ˢ (chartAt Q x).target
  let S : Set (ℝ × (Q × Q)) := {z | (z.1, z.2.1) ∈ U}
  have hU : IsOpen U := isOpen_Ioo.prod (chartAt Q x).open_target
  have hS : IsOpen S := hU.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hB : ContDiffOn ℝ ∞ B S := euj _ _ U hU
    (bGy F T iE aaJ ko x)
    (dGm F jo T iE aaJ ko x)
    (fun z hz v hv ↦ bUs F T x z hz.2 v hv)
  have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
  have htime : s ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) :=
    ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs0,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have hsS : (s, P (s, 0)) ∈ S := ⟨htime, (chartAt Q x).map_source hsΩ.2⟩
  have azn : ∀ᶠ u in 𝓝 (0 : ℝ), HasDerivAt (fun r ↦ P (r, u)) (B (s, P (s, u))) s := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hΩ.mem_nhds hsΩ)] with u hu
    exact y5C jo aaJ ko A
      (Z + u • W) b hb hmax x s hs hu.2
  exact qe0 P B s (hP.contDiffAt (hΩ.mem_nhds hsΩ))
    ((hB.contDiffAt (hS.mem_nhds hsS)).differentiableAt (by simp)) azn
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y5t
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z W : TangentSpace (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (x0 : M) (s : ℝ) (hs : s ∈ abF 0 b)
    (hx : A.wJ Z s ∈ (chartAt E x0).source) :
    let f : ℝ × ℝ → E := fun z ↦ (chartAt E x0) (A.wJ (Z + z.2 • W) z.1)
    let Y : ℝ → E := fun r ↦ deriv (fun u ↦ f (r, u)) 0
    let B := aWu (aqy F T x0) (a3n F T x0)
    HasDerivAt (fun r ↦ (Y r, deriv Y r))
      (fderiv ℝ B (s, cmB f (s, 0)) (0, (Y s, deriv Y s))) s := by
  let V := (bGx A Z W b hb hmax).toaqx
  let H : ℝ × ℝ → M := fun z ↦ V.wJ z.1 z.2
  let Ω := V.awH ∩ H ⁻¹' (chartAt E x0).source
  let f : ℝ × ℝ → E := fun z ↦ (chartAt E x0) (H z)
  let B := aWu (aqy F T x0) (a3n F T x0)
  have hH : ContMDiffOn (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ H V.awH := by
    convert! V.azM using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hΩ : IsOpen Ω := hH.continuousOn.isOpen_inter_preimage V.aKW
    (chartAt E x0).open_source
  have hf : ContDiffOn ℝ ∞ f Ω :=
    (contMDiffOn_chart.comp (hH.mono Set.inter_subset_left) (fun z hz ↦ hz.2)).contDiffOn
  have hsΩ : (s, (0 : ℝ)) ∈ Ω := by
    refine ⟨V.aA2 ⟨hs, neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩, ?_⟩
    change A.wJ (Z + (0 : ℝ) • W) s ∈ (chartAt E x0).source
    simpa only [zero_smul, add_zero] using hx
  let U := Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) ×ˢ (chartAt E x0).target
  let S : Set (ℝ × (E × E)) := {z | (z.1, z.2.1) ∈ U}
  have hU : IsOpen U := isOpen_Ioo.prod (chartAt E x0).open_target
  have hS : IsOpen S :=
    hU.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hB : ContDiffOn ℝ ∞ B S := euj _ _ U hU
    (bGy F T iE aaJ ko x0)
    (dGm F jo T iE aaJ ko x0)
    (fun z hz v hv ↦ bUs F T x0 z hz.2 v hv)
  have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
  have htime : s ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) :=
    ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs0,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have hsS : (s, cmB f (s, 0)) ∈ S :=
    ⟨htime, (chartAt E x0).map_source hsΩ.2⟩
  have azn : ∀ᶠ u in 𝓝 (0 : ℝ), HasDerivAt (fun r ↦ cmB f (r, u))
      (B (s, cmB f (s, u))) s := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hΩ.mem_nhds hsΩ)] with u hu
    exact mkl jo aaJ ko A
      (Z + u • W) b hb hmax x0 s hs hu.2
  exact lv7 f B Ω hΩ hf s hsΩ
    ((hB.contDiffAt (hS.mem_nhds hsS)).differentiableAt (by simp)) azn
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "Q" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y5E (A : apa F T iE p)
    (Z : Qd (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (V : aqx F T 0 b (A.path Z b hb hmax)) :
    dex V =
      (F.metric (T - b)).inner (A.wJ Z (Real.sqrt b))
        (jV (A.wJ Z) (Real.sqrt b)) (atq V (Real.sqrt b)) -
      (F.metric T).inner p ((2 : ℝ) • Z) (atq V 0) := by
  let K := abF 0 b
  let U := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH
  have hzero : (0 : ℝ) ∈ Set.Ioo (-V.radius) V.radius :=
    ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hK : K = Set.Icc 0 (Real.sqrt b) := by simp only [K, abF, Real.sqrt_zero]
  have chz : Qq ℝ K := hK ▸ uniqueDiffOn_Icc (Real.sqrt_pos.mpr hb)
  have hU : IsOpen U := V.aKW.preimage (continuous_id.prodMk continuous_const)
  have hKU : K ⊆ U := fun s hs ↦ V.aA2 ⟨hs, hzero⟩
  have hβ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ V.ac1 U :=
    V.azM.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hs ↦ hs)
  have heq : Set.EqOn V.ac1 (A.wJ Z) K := by
    intro s hs
    have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
    have aJh := hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)
    exact (V.azL s hs 0 hzero).trans ((V.at_zero (s ^ 2)).trans
      ((congrFun (A.aFA Z b hb hmax) (s ^ 2)).trans
        (A.azL Z s ⟨hs0, aJh⟩).symm))
  have hv (s : ℝ) (hs : s ∈ K) :
      (acy (n := n) V.ac1 K s : Q) = jV (A.wJ Z) s := by
    have hdβ := (hβ.contMDiffAt (hU.mem_nhds (hKU hs))).mdifferentiableAt (by simp)
    have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
    have hdA := (dCA A Z s
      ⟨hs0, hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩).mdifferentiableAt (by simp)
    exact (cnv V.ac1 K s (chz s hs) hdβ).trans
      (j2V heq hs (chz s hs) hdβ hdA)
  have hvalue (s : ℝ) (hs : s ∈ K) :
      (F.metric (T - s ^ 2)).inner (V.ac1 s)
        (acy V.ac1 K s) (atq V s) =
      (F.metric (T - s ^ 2)).inner (A.wJ Z s)
        (jV (A.wJ Z) s) (atq V s) := by
    have ht : (V.ac1 s,
        ((acy V.ac1 K s : Q), (atq V s : Q))) =
        (A.wJ Z s, ((jV (A.wJ Z) s : Q),
          (atq V s : Q))) := Prod.ext (heq hs) (Prod.ext (hv s hs) rfl)
    exact congrArg (fun q : M × (Q × Q) ↦ (F.metric (T - s ^ 2)).inner q.1 q.2.1 q.2.2) ht
  have h0K : (0 : ℝ) ∈ K := by rw [hK]; exact ⟨le_rfl, Real.sqrt_nonneg b⟩
  have hbK : Real.sqrt b ∈ K := by rw [hK]; exact ⟨Real.sqrt_nonneg b, le_rfl⟩
  unfold dex
  dsimp only
  rw [Real.sqrt_zero, hvalue _ hbK, hvalue _ h0K, Real.sq_sqrt hb.le]
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero,
    eQZ]
  rw [A.bFX Z]
set_option backward.isDefEq.respectTransparency false in
theorem j2Y [Qr M]
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qd (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (f : ℝ × ℝ → M) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hf : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ f U)
    (ρ : ℝ) (hρ : 0 < ρ) (hI : Set.Icc 0 (Real.sqrt b) ×ˢ Set.Ioo (-ρ) ρ ⊆ U)
    (hcenter : ∀ s ∈ Set.Icc 0 (Real.sqrt b), f (s, 0) = A.wJ Z s) :
    Qt (fun u ↦ ag4 F T 0 b (fun t ↦ f (Real.sqrt t, u)))
      ((F.metric (T - b)).inner (A.wJ Z (Real.sqrt b))
        (jV (A.wJ Z) (Real.sqrt b))
        (jV (fun u ↦ f (Real.sqrt b, u)) 0) -
      (F.metric T).inner p ((2 : ℝ) • Z) (jV (fun u ↦ f (0, u)) 0)) 0 := by
  obtain ⟨V, _, hVf, _, hVa⟩ := j2Z
    jo aaJ ko A Z b hb hmax f U hU hf ρ hρ hI hcenter
  obtain ⟨D, fO⟩ := hL.iir 0 b le_rfl hb hmax.le (A.path Z b hb hmax) V
  rw [qe1 jo aaJ ko
    A Z b hb hmax V D, add_zero, y5E A Z b hb hmax V] at fO
  have aaL (s : ℝ) : (atq V s : Q) = jV (fun u ↦ f (s, u)) 0 :=
    congrArg (fun γ : ℝ → M ↦ (jV γ 0 : Q)) (funext (hVf s))
  rw [aaL (Real.sqrt b), aaL 0, show brw V =
    (fun u ↦ ag4 F T 0 b (fun t ↦ f (Real.sqrt t, u))) from funext hVa] at fO
  exact fO
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T a b iE : ℝ}
theorem qeV {P : adA F T a b}
    (V : aqx F T a b P) (s : ℝ) (hs : s ∈ abF a b) :
    Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (V.wJ s) V.afZ := by
  exact V.azM.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun _ hu ↦ V.aA2 ⟨hs, hu⟩)
theorem j1S (hb : 0 < b) {P : adA F T 0 b}
    (V : aqx F T 0 b P) (u : ℝ) (hu : u ∈ V.afZ) :
    brw V u =
      ag4 F T 0 b (fun t ↦ V.wJ (Real.sqrt t) u) := by
  apply dEu F T 0 b hb.le
  intro t ht
  have hs : Real.sqrt t ∈ abF 0 b := by
    simpa only [abF, Real.sqrt_zero] using
      (show Real.sqrt t ∈ Set.Icc 0 (Real.sqrt b) from
        ⟨Real.sqrt_nonneg t, Real.sqrt_le_sqrt ht.2.le⟩)
  simpa only [Real.sq_sqrt ht.1.le] using (V.azL (Real.sqrt t) hs u hu).symm
set_option backward.isDefEq.respectTransparency false in
theorem qeW
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (hb : 0 < b) (hmax : b < iE)
    {P : adA F T 0 b} (V : aqx F T 0 b P)
    (u : ℝ) (hu : u ∈ V.afZ) :
    Qi ℝ ∞ (brw V) u := by
  let f : ℝ × ℝ → M := fun z ↦ V.wJ z.2 z.1
  let U := Prod.swap ⁻¹' V.awH
  have hU : IsOpen U := V.aKW.preimage continuous_swap
  have hV : Qc (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞
      (fun z : ℝ × ℝ ↦ V.wJ z.1 z.2) V.awH := by
    convert! V.azM using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hf : Qc (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ f U :=
    hV.comp (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffOn (fun _ hz ↦ hz)
  have ahG (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
      (u, Real.sqrt b * r) ∈ U := by
    change (Real.sqrt b * r, u) ∈ V.awH
    apply V.aA2
    refine ⟨?_, hu⟩
    simpa only [abF, Real.sqrt_zero] using
      (show Real.sqrt b * r ∈ Set.Icc 0 (Real.sqrt b) from
        ⟨mul_nonneg (Real.sqrt_nonneg b) hr.1,
          mul_le_of_le_one_right (Real.sqrt_nonneg b) hr.2⟩)
  have afT := f1Y F jo T iE aaJ ko
    f U hU hf (u, b) ⟨hb, hmax⟩ ahG
  have hsmooth : Qi ℝ ∞
      (fun v ↦ ag4 F T 0 b (fun t ↦ V.wJ (Real.sqrt t) v)) u :=
    afT.comp u (contDiffAt_id.prodMk contDiffAt_const)
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
  exact j1S hb V v hv
theorem y5y [Qr M]
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (hb : 0 < b) (hmax : b < iE) {P : adA F T 0 b}
    (V : b2D F T 0 b P) (p : M) (hP0 : P.curve 0 = p)
    (u : ℝ) (hu : u ∈ V.toaqx.afZ) :
    aat F T p (V.wJ (Real.sqrt b) u) b ≤
      brw V.toaqx u / (2 * Real.sqrt b) := by
  let D := (fun s : ℝ ↦ (s, u)) ⁻¹' V.awH
  have hD : IsOpen D := V.aKW.preimage (continuous_id.prodMk continuous_const)
  have hKD : Set.Icc 0 (Real.sqrt b) ⊆ D := by
    intro s hs
    apply V.aA2
    exact ⟨by simpa only [abF, Real.sqrt_zero] using hs, hu⟩
  have hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (fun s ↦ V.wJ s u) D :=
    V.azM.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hs ↦ hs)
  obtain ⟨Q, hQ, _⟩ := fND F jo T iE aaJ
    ko b hb hmax (fun s ↦ V.wJ s u) D hD hKD hα
  have h0 : (0 : ℝ) ∈ abF 0 b := by
    simp only [abF, Real.sqrt_zero, Set.mem_Icc, le_refl,
      Real.sqrt_nonneg, and_self]
  have hQ0 : Q.curve 0 = p := by
    rw [hQ]
    change V.wJ (Real.sqrt 0) u = p
    rw [Real.sqrt_zero, V.azL 0 h0 u hu, zero_pow two_ne_zero,
      V.cPC u hu, hP0]
  have hQb : Q.curve b = V.wJ (Real.sqrt b) u := congrFun hQ b
  have acM := cve hL hb hmax.le Q hQ0 hQb
  rw [hQ, ← j1S hb V.toaqx u hu] at acM
  exact acM
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators RealInnerProductSpace
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
noncomputable def b7d {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (p : M) (s : ℝ) (A Y W : Qd (𝓡 n) p) : ℝ :=
  let D := F.connection (T - s ^ 2)
  (F.metric (T - s ^ 2)).inner p W W + D.jW p Y A A Y +
    2 * s ^ 2 * D.k8 D.aF p Y Y -
    4 * s * aOD D p Y A Y +
    2 * s * aOD D p A Y Y
theorem qeP {J : Set ℝ} {F : bY n M J}
    {T a b : ℝ} {p : adA F T a b}
    (V : aqx F T a b p) (D : aHY V) (s : ℝ) :
    bDB V D s =
      b7d F T (V.ac1 s) s
        (acy (n := n) V.ac1 (abF a b) s)
        (atq V s)
        (ajM F (fun r ↦ T - r ^ 2) V.ac1
          (atq V) (abF a b) D.aD9 s) := rfl
theorem jFj {g : RiemannianMetric n M}
    (jo : kD.{u}) (D : aO g) (p : M)
    (A v : Qd (𝓡 n) p) (f : ℝ) :
    D.jW p (f • v) A A (f • v) =
      f ^ 2 * D.jW p v A A v := by
  let B := f1X D (jo.acO n M g D).1 p A A
  have hB (w z : Qd (𝓡 n) p) : B w z = D.jW p A w A z :=
    gMG D _ p A A w z
  rw [fp5 jo D p (f • v) A A (f • v),
    fp5 jo D p v A A v, ← hB, ← hB]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
theorem jFk {g : RiemannianMetric n M}
    (jo : kD.{u}) (D : aO g) (p : M)
    (A v : Qd (𝓡 n) p) (f : ℝ) :
    aOD D p (f • v) A (f • v) =
      f ^ 2 * aOD D p v A v := by
  have m5 := (jo.acO n M g D).2.1
  have hD := (jo.acO n M g D).2.2.1 2 D.v9 m5
  let B := (hD.1 p).choose
  have heq : (fun i : Fin 3 ↦ ![f, 1, f] i • ![v, A, v] i) = ![f • v, A, f • v] := by
    funext i
    fin_cases i <;> simp
  have h := B.map_smul_univ ![f, 1, f] ![v, A, v]
  rw [heq] at h
  change B ![f • v, A, f • v] = _ at h
  rw [← (hD.1 p).choose_spec, ← (hD.1 p).choose_spec] at h
  simpa only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, one_mul, smul_eq_mul, pow_two, aOD] using h
theorem jFl {g : RiemannianMetric n M}
    (jo : kD.{u}) (D : aO g) (p : M)
    (A v : Qd (𝓡 n) p) (f : ℝ) :
    aOD D p A (f • v) (f • v) =
      f ^ 2 * aOD D p A v v := by
  have m5 := (jo.acO n M g D).2.1
  have hD := (jo.acO n M g D).2.2.1 2 D.v9 m5
  let B := (hD.1 p).choose
  have heq : (fun i : Fin 3 ↦ ![1, f, f] i • ![A, v, v] i) = ![A, f • v, f • v] := by
    funext i
    fin_cases i <;> simp
  have h := B.map_smul_univ ![1, f, f] ![A, v, v]
  rw [heq] at h
  change B ![A, f • v, f • v] = _ at h
  rw [← (hD.1 p).choose_spec, ← (hD.1 p).choose_spec] at h
  simpa only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, one_mul, smul_eq_mul, pow_two, aOD] using h
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem y5e {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (A : TangentSpace (𝓡 n) p) (f fp : ℝ) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
    ∀ e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p),
      (∑ i, b7d F T p s A (f • e i)
        (fp • e i - (2 * s * f) • cmz jo (F.connection (T - s ^ 2)) p (e i))) =
        (n : ℝ) * fp ^ 2 - 4 * s * f * fp * (F.connection (T - s ^ 2)).aF p +
          f ^ 2 * (4 * s ^ 2 * (F.connection (T - s ^ 2)).z6 p +
            2 * s ^ 2 * (F.connection (T - s ^ 2)).laplacian
              (F.connection (T - s ^ 2)).aF p -
            (F.connection (T - s ^ 2)).e4 p A A) := by
  let g := F.metric (T - s ^ 2)
  let D := F.connection (T - s ^ 2)
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro e
  let L := cmz jo D p
  have hf := b1D jo D
  obtain ⟨H, hH⟩ := mkj F T b hb ko p s hs
    D.aF hf.contMDiffOn
  have dw9 (v : TangentSpace (𝓡 n) p) :
      D.k8 D.aF p (f • v) (f • v) =
        f ^ 2 * D.k8 D.aF p v v := by
    rw [hH, hH]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hone (i : Fin n) : g.inner p (e i) (e i) = 1 := by
    change ⟪e i, e i⟫ = (1 : ℝ)
    exact e.inner_eq_one i
  have hnorm (i : Fin n) :
      g.inner p (fp • e i - (2 * s * f) • L (e i))
        (fp • e i - (2 * s * f) • L (e i)) =
      fp ^ 2 - 4 * s * f * fp * D.e4 p (e i) (e i) +
        4 * s ^ 2 * f ^ 2 * g.inner p (L (e i)) (L (e i)) := by
    have hsym : g.inner p (e i) (L (e i)) = g.inner p (L (e i)) (e i) := g.symm p _ _
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hone, hsym,
      gzU, L]
    ring
  have m5 := jFi jo D p e
  have bPh := luW jo D p e
  have hR := luX jo D p A e
  have ibN := y5j F T b hb ko p s hs
    D.aF hf.contMDiffOn e
  have hDiv := y5k
    F jo T b hb ko p s hs A e
  have luY := luZ jo D p A e
  change (∑ i, (g.inner p (fp • e i - (2 * s * f) • L (e i))
      (fp • e i - (2 * s * f) • L (e i)) + D.jW p (f • e i) A A (f • e i) +
      2 * s ^ 2 * D.k8 D.aF p (f • e i) (f • e i) -
      4 * s * aOD D p (f • e i) A (f • e i) +
      2 * s * aOD D p A (f • e i) (f • e i))) = _
  simp_rw [hnorm, jFj jo D, dw9,
    jFk jo D, jFl jo D]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [m5, bPh, hR, ibN, hDiv, luY]
  ring
end PoincareMT.xT
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (aM7)
end PoincareMT.Proofs.M09
end
