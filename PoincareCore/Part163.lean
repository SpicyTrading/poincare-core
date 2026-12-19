/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import PoincareCore.Part156
import PoincareCore.Part157
import PoincareCore.Part158
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => MeasurableSpace
local notation:max "Qh" => HasDerivAt
local notation:max "Qi" => IsCompact
local notation:max "Qj" => ContMDiffAt
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => DifferentiableAt
local notation:max "Qm" => BorelSpace
local notation:max "Qn" => ContDiffAt
local notation:max "Qo" => PreconnectedSpace
local notation:max "Qp" => MDifferentiableAt
local notation:max "Qq" => ContDiffOn
local notation:max "Qr" => NormedAddCommGroup
local notation:max "Qs" => MeasurableSet
local notation:max "Qt" => IsContinuousRiemannianBundle
local notation:max "Qu" => OpenPartialHomeomorph
local notation:max "Qv" => ContinuousOn
local notation:max "Qw" => HasFDerivAt
local notation:max "Qx" => ConnectedSpace
local notation:max "Qy" => ContinuousAt
local notation:max "Qz" => LocallyConnectedSpace
local notation:max "Ja" => SimplyConnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
open Set Manifold
open scoped Topology ContDiff Bundle
noncomputable section
namespace PoincareMT.o4I
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "I" => 𝓡 n
local notation "J" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 n)
theorem vRU
    (X : ℝ → (x : M) → Qb I x) {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hX : Qf J (ModelWithCorners.prod I 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (Bundle.TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))
      (Ico 0 T₀ ×ˢ univ)) :
    ∃ T > 0, T ≤ T₀ / 2 ∧ ∃ dQ : ℝ → Diffeomorph I I M M ∞,
      dQ 0 = Diffeomorph.refl I M ∞ ∧
      Qf J I ∞ (fun q : ℝ × M => dQ q.1 q.2) (Ico 0 T ×ˢ univ) ∧
      ∀ t ∈ Ico 0 T, ∀ x : M,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s => dQ s x) (Ico 0 T) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (dQ t x))) := by
  apply o4J.vRV
    (fun q : M × ℝ => X q.2 q.1) (half_pos hT₀)
  intro k
  obtain ⟨Y, hY, hEq⟩ := k0w.vRF
    (k + 1) X hT₀ (hX.of_le (by
      simpa only [Nat.cast_succ] using
        ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl (k + 1)))
  exact ⟨Y, hY, fun q hq => hEq q.2 ⟨hq.1, hq.2.le⟩ q.1⟩
theorem vRW
    {g : ℝ → RiemannianMetric n M} {background : RiemannianMetric n M}
    (D : ∀ t : ℝ, aO (g t)) (B : aO background)
    {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hW : Qf J (ModelWithCorners.prod I 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (Bundle.TotalSpace.mk' E q.2
          (anS.btI (D q.1) B q.2) : TangentBundle I M))
      (Ico 0 T₀ ×ˢ univ)) :
    ∃ T > 0, T ≤ T₀ / 2 ∧ ∃ dQ : ℝ → Diffeomorph I I M M ∞,
      dQ 0 = Diffeomorph.refl I M ∞ ∧
      Qf J I ∞ (fun q : ℝ × M => dQ q.1 q.2) (Ico 0 T ×ˢ univ) ∧
      ∀ t ∈ Ico 0 T, ∀ x : M,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s => dQ s x) (Ico 0 T) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (-(anS.btI (D t) B (dQ t x)))) := by
  have hneg : Qf J (ModelWithCorners.prod I 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (Bundle.TotalSpace.mk' E q.2
          (-(anS.btI (D q.1) B q.2)) : TangentBundle I M))
      (Ico 0 T₀ ×ˢ univ) := by
    intro q hq
    exact lzl.vRa
      D B (hW q hq)
  exact vRU
    (fun t x => -(anS.btI (D t) B x)) hT₀ hneg
end PoincareMT.o4I
end
end
section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem fET
    (g : RiemannianMetric n M) (a : M) {y : M}
    (hy : y ∈ (extChartAt (𝓡 n) a).source) (v w : Qb (𝓡 n) y) :
    g.c7 (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y v)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y w) = g.inner y v w := by
  have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 n) hy
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hid
  have dkx := congrArg (fun L => L v) hid
  have dky := congrArg (fun L => L w) hid
  simp only [ContinuousLinearMap.comp_apply] at dkx dky
  change g.inner ((extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y v))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y w)) = _
  rw [dkx, dky]
  exact congrArg (fun z => g.inner z v w) ((extChartAt (𝓡 n) a).left_inv hy)
private theorem eI0
    (g : RiemannianMetric n M) {Ψ : M → M} {x : M}
    (hΨ : ContMDiffAt (𝓡 n) (𝓡 n) ∞ Ψ x)
    (a : M) (ha : Ψ x ∈ (extChartAt (𝓡 n) a).source)
    (v w : TangentSpace (𝓡 n) x) :
    let c := extChartAt (𝓡 n) a
    let d := extChartAt (𝓡 n) x
    g.c7 c.symm (c (Ψ x))
      (fderiv ℝ (c ∘ Ψ ∘ d.symm) (d x) v)
      (fderiv ℝ (c ∘ Ψ ∘ d.symm) (d x) w) =
        g.inner (Ψ x) (mfderiv (𝓡 n) (𝓡 n) Ψ x v) (mfderiv (𝓡 n) (𝓡 n) Ψ x w) := by
  let c := extChartAt (𝓡 n) a
  let d := extChartAt (𝓡 n) x
  have hc : MDifferentiableAt (𝓡 n) (𝓡 n) c (Ψ x) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ha)
  have hd : MDifferentiableAt (𝓡 n) (𝓡 n) d.symm (d x) :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
        (extChartAt_target_mem_nhds x)).mdifferentiableAt (by simp)
  have d31 : mfderiv (𝓡 n) (𝓡 n) d.symm (d x) = ContinuousLinearMap.id ℝ _ := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
  have hΨd : MDifferentiableAt (𝓡 n) (𝓡 n) Ψ (d.symm (d x)) := by
    simpa only [d, extChartAt_to_inv] using hΨ.mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (𝓡 n) (𝓡 n) c (Ψ (d.symm (d x))) := by
    simpa only [d, extChartAt_to_inv] using hc
  have hderiv := mfderiv_comp (d x) hcd (hΨd.comp (d x) hd)
  rw [mfderiv_comp (d x) hΨd hd, d31, ContinuousLinearMap.comp_id] at hderiv
  rw [mfderiv_eq_fderiv] at hderiv
  change fderiv ℝ (c ∘ Ψ ∘ d.symm) (d x) =
    (mfderiv (𝓡 n) (𝓡 n) c (Ψ (d.symm (d x)))).comp
      (mfderiv (𝓡 n) (𝓡 n) Ψ (d.symm (d x))) at hderiv
  rw [show d.symm (d x) = x from extChartAt_to_inv x] at hderiv
  dsimp only
  rw [hderiv]
  exact fET g a ha _ _
variable {J : Set ℝ} (F : bY n M J)
theorem v5H
    (hJ : IsOpen J) {f : ℝ × M → ℝ} {Φ : ℝ → M → M}
    (hf : Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ univ))
    (hs : Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun z : ℝ × M => Φ z.1 z.2) (J ×ˢ univ))
    (hΦ : ∀ s ∈ J, ∀ y, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun r => Φ r y) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-((F.connection s).gradient (fun z => f (s, z)) (Φ s y)))))
    {t : ℝ} (ht : t ∈ J) (x : M) (v w : Qb (𝓡 n) x) :
    Qh (fun s => (F.metric s).inner (Φ s x)
      (mfderiv (𝓡 n) (𝓡 n) (Φ s) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ s) x w))
      (-2 * (F.connection t).e4 (Φ t x)
          (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x w) -
        2 * (F.connection t).k8 (fun y => f (t, y)) (Φ t x)
          (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x w)) t := by
  let c := extChartAt (𝓡 n) (Φ t x)
  let d := extChartAt (𝓡 n) x
  let q : ℝ × Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
    fun z => c (Φ z.1 (d.symm z.2))
  let G : Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
    mpullback (𝓡 n) (𝓡 n) c.symm ((F.connection t).gradient (fun y => f (t, y)))
  let B : ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
    fun z => (F.metric z.1).c7 c.symm z.2
  have fRk {s : ℝ} (hsJ : s ∈ J) (y : M) :
      Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
        (fun z : ℝ × M => Φ z.1 z.2) (s, y) :=
    hs.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hsJ, mem_univ y⟩)
  have hF {s : ℝ} (hsJ : s ∈ J) : Qk (𝓡 n) (𝓡 n) ∞ (Φ s) :=
    fun y => (fRk hsJ y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hft : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => f (t, y)) :=
    fun y => (hf.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)).comp
      y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hdx : d.symm (d x) = x := extChartAt_to_inv x
  have hqt : q (t, d x) = c (Φ t x) := by simp only [q, hdx]
  have hct : q (t, d x) ∈ c.target := by rw [hqt]; exact mem_extChartAt_target _
  have hd : Qj (𝓡 n) (𝓡 n) ∞ d.symm (d x) :=
    (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt (extChartAt_target_mem_nhds x)
  have acg : Qj 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) (𝓡 n) ∞
      (fun z : ℝ × Qa ℝ (Fin n) => Φ z.1 (d.symm z.2)) (t, d x) := by
    have hp : Qj 𝓘(ℝ, ℝ × Qa ℝ (Fin n))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun z : ℝ × Qa ℝ (Fin n) => (z.1, d.symm z.2)) (t, d x) :=
      (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst).prodMk
        (hd.comp (t, d x) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd))
    exact (fRk ht _).comp (t, d x) hp
  have hc : Qj (𝓡 n) (𝓡 n) ∞ c (Φ t (d.symm (d x))) := by
    rw [hdx]
    exact contMDiffAt_extChartAt' (mem_chart_source _ _)
  have hq : Qn ℝ ∞ q (t, d x) :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp (t, d x) acg)
  have hG : Ql ℝ G (q (t, d x)) :=
    (RiemannianMetric.g98 hft (Φ t x) hct).differentiableAt (by simp)
  have hB : Ql ℝ B (t, q (t, d x)) :=
    ((F.cux hJ (isOpen_extChartAt_target (Φ t x))
      (contMDiffOn_extChartAt_symm (I := 𝓡 n) (Φ t x))).contDiffAt
      ((hJ.prod (isOpen_extChartAt_target (Φ t x))).mem_nhds ⟨ht, hct⟩)).differentiableAt (by simp)
  have hout : ∀ᶠ y in 𝓝 (d x), Φ t (d.symm y) ∈ c.source :=
    ((hF ht _).comp (d x) hd).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) (Φ t x)).mem_nhds
        (by simpa only [Function.comp_apply, hdx] using mem_extChartAt_source (I := 𝓡 n) (Φ t x)))
  have htime : ∀ᶠ y in 𝓝 (d x),
      Qh (fun s => q (s, y)) (-G (q (t, y))) t := by
    filter_upwards [hout] with y hy
    have hc' := ((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞)
      (by simpa only [c, extChartAt_source] using hy)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hh := hc'.comp t (hΦ t ht (d.symm y))
    have oR := RiemannianMetric.kNO
      (D := F.connection t) (f := fun z => f (t, z)) (Φ t x) (c.map_source hy)
    change G (c (Φ t (d.symm y))) =
      mfderiv (𝓡 n) (𝓡 n) c (c.symm (c (Φ t (d.symm y))))
        ((F.connection t).gradient (fun z => f (t, z))
          (c.symm (c (Φ t (d.symm y))))) at oR
    rw [c.left_inv hy] at oR
    change HasDerivAt (fun s => c (Φ s (d.symm y))) (-G (c (Φ t (d.symm y)))) t
    rw [oR, hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
    apply hh.congr_mfderiv
    ext
    change (mfderiv (𝓡 n) (𝓡 n) c (Φ t (d.symm y)))
      ((1 : ℝ) • -((F.connection t).gradient (fun z => f (t, z)) (Φ t (d.symm y)))) =
        (1 : ℝ) • -((mfderiv (𝓡 n) (𝓡 n) c (Φ t (d.symm y)))
          ((F.connection t).gradient (fun z => f (t, z)) (Φ t (d.symm y))))
    simp only [one_smul, map_neg]
  have hqx : Ql ℝ (fun y => q (t, y)) (d x) :=
    (hq.differentiableAt (by simp)).comp (d x)
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hcomp : fderiv ℝ (fun y => -G (q (t, y))) (d x) =
      -((fderiv ℝ G (q (t, d x))).comp (fderiv ℝ (fun y => q (t, y)) (d x))) := by
    rw [fderiv_fun_neg]
    congr 1
    simpa only [Function.comp_def] using (hG.hasFDerivAt.comp (d x) hqx.hasFDerivAt).fderiv
  have hv := abq.fEV hq htime v
  have hw := abq.fEV hq htime w
  rw [hcomp] at hv hw
  have hBq := hB.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk htime.self_of_nhds)
  have hm := (hBq.clm_apply hv).clm_apply hw
  have oD := (hB.hasFDerivAt.comp (q (t, d x))
    ((hasFDerivAt_const (c := t) _).prodMk (hasFDerivAt_id _))).fderiv
  have d7 := RiemannianMetric.o9D
    (D := F.connection t) hft (Φ t x) hct
    (fderiv ℝ (fun y => q (t, y)) (d x) v)
    (fderiv ℝ (fun y => q (t, y)) (d x) w)
  have hpoint : c.symm (q (t, d x)) = Φ t x := by rw [hqt]; exact extChartAt_to_inv _
  have hderiv : (mfderiv (𝓡 n) (𝓡 n) c.symm (q (t, d x))).comp
      (fderiv ℝ (fun y => q (t, y)) (d x)) = mfderiv (𝓡 n) (𝓡 n) (Φ t) x := by
    have hcancel : c.symm ∘ (fun y => q (t, y)) =ᶠ[𝓝 (d x)] Φ t ∘ d.symm := by
      filter_upwards [hout] with y hy
      exact c.left_inv hy
    have hcs := (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n)
      (n := ∞) (Φ t x) hct).contMDiffAt (extChartAt_target_mem_nhds' hct)
    have heq := hcancel.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n)
    rw [mfderiv_comp (d x) (hcs.mdifferentiableAt (by simp))
      hqx.mdifferentiableAt, mfderiv_eq_fderiv] at heq
    rw [mfderiv_comp (d x) ((hF ht).mdifferentiable (by simp) _)
      (hd.mdifferentiableAt (by simp))] at heq
    have hdi : mfderiv (𝓡 n) (𝓡 n) d.symm (d x) = ContinuousLinearMap.id ℝ _ := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
    rw [hdi, ContinuousLinearMap.comp_id] at heq
    change (mfderiv (𝓡 n) (𝓡 n) c.symm (q (t, d x)) :
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)).comp
        (fderiv ℝ (fun y => q (t, y)) (d x)) =
      (mfderiv (𝓡 n) (𝓡 n) (Φ t) (d.symm (d x)) :
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) at heq
    rw [hdx] at heq
    exact heq
  have gCp := congrArg (fun L => L v) hderiv
  have faV := congrArg (fun L => L w) hderiv
  simp only [ContinuousLinearMap.comp_apply] at gCp faV
  have hBt := hB.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (q (t, d x))))
  have v5I := (hBt.clm_apply (hasDerivAt_const t
    (fderiv ℝ (fun y => q (t, y)) (d x) v))).clm_apply
    (hasDerivAt_const t (fderiv ℝ (fun y => q (t, y)) (d x) w))
  have m5 := ((F.equation t ht (c.symm (q (t, d x)))
    (mfderiv (𝓡 n) (𝓡 n) c.symm (q (t, d x))
      (fderiv ℝ (fun y => q (t, y)) (d x) v))
    (mfderiv (𝓡 n) (𝓡 n) c.symm (q (t, d x))
      (fderiv ℝ (fun y => q (t, y)) (d x) w))).hasDerivAt (hJ.mem_nhds ht)).unique v5I
  simp only [map_zero, add_zero] at m5
  erw [hpoint, gCp, faV] at m5
  let H : M → Qa ℝ (Fin n) → Qa ℝ (Fin n) → ℝ :=
    (F.connection t).k8 (fun y => f (t, y))
  change fderiv ℝ (fun y => B (t, y)) (q (t, d x)) (G (q (t, d x)))
      (fderiv ℝ (fun y => q (t, y)) (d x) v)
      (fderiv ℝ (fun y => q (t, y)) (d x) w) +
    B (t, q (t, d x)) (fderiv ℝ G (q (t, d x))
      (fderiv ℝ (fun y => q (t, y)) (d x) v))
      (fderiv ℝ (fun y => q (t, y)) (d x) w) +
    B (t, q (t, d x)) (fderiv ℝ (fun y => q (t, y)) (d x) v)
      (fderiv ℝ G (q (t, d x)) (fderiv ℝ (fun y => q (t, y)) (d x) w)) =
    2 * H (c.symm (q (t, d x)))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (q (t, d x))
        (fderiv ℝ (fun y => q (t, y)) (d x) v))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (q (t, d x))
        (fderiv ℝ (fun y => q (t, y)) (d x) w)) at d7
  erw [hpoint, gCp, faV] at d7
  have fea := congrArg (fun L => L (G (q (t, d x)))) oD
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply] at fea
  have hsplit : ((1 : ℝ), -G (q (t, d x))) =
      (1, (0 : EuclideanSpace ℝ (Fin n))) - (0, G (q (t, d x))) := by simp
  have hm' := hm.congr_deriv (show _ =
      -2 * (F.connection t).e4 (Φ t x)
        (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x w) -
      2 * (F.connection t).k8 (fun y => f (t, y)) (Φ t x)
        (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x w) from by
    simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg, add_apply]
    erw [hsplit, map_sub]
    simp only [sub_apply]
    erw [← fea]
    dsimp only [H, Function.comp_def, id_eq] at d7 ⊢
    linear_combination -m5 - d7)
  apply hm'.congr_of_eventuallyEq
  have htx : Qy (fun s => Φ s x) t := by
    have hi : Qy (fun s : ℝ => (s, x)) t :=
      continuousAt_id.prodMk continuousAt_const
    have h := Filter.Tendsto.comp (fRk ht x).continuousAt hi
    exact h
  filter_upwards [hJ.mem_nhds ht, htx.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓡 n) (Φ t x)).mem_nhds
      (mem_extChartAt_source _))] with s hsJ hsx
  simpa +instances only [q, B, c, d, Function.comp_def, extChartAt_to_inv, id_eq] using
    (eI0 (F.metric s) (hF hsJ x) (Φ t x) hsx v w).symm
end PoincareMT.bY
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem eXu {C : Set ℝ} {α : ℝ → M}
    {Y : ∀ s, Qb (𝓡 n) (α s)}
    (E : agB C α Y)
    (hα : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α C) :
    Qf (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (Y s)) C := by
  have h := E.smooth.comp (contMDiffOn_id.prodMk hα) (fun s hs ↦ E.arY s hs)
  apply h.congr
  intro s hs
  change Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (α s) (Y s) =
    Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (E.extension s (α s))
  rw [E.agrees s hs]
theorem yYZ {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂} (R : bGh p)
    {Y : ∀ τ, Qb (𝓡 n) (p.curve τ)} (Q : bJJ R.path Y)
    (hres : ∀ s ∈ abF τ₁ τ₂,
      ∀ W : Qb (𝓡 n) (R.path.curve s), fpP R Q s W = 0) :
    bQn F T R.path.curve (abF τ₁ τ₂)
      (Real.sqrt τ₁) (Real.sqrt τ₂) (fun s ↦ (Q.field s, Q.cCV s)) := by
  refine ⟨Real.sqrt_lt_sqrt p.nonnegative p.ordered, Subset.rfl,
    eXu Q.extension (R.path.smooth.mono R.path.adn),
    eXu Q.bCX
      (R.path.smooth.mono R.path.adn), Q.extension, Q.bCX,
    fun _ _ ↦ rfl, ?_⟩
  intro s hs W
  exact hres s hs W
set_option maxHeartbeats 1500000 in
theorem yVI {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) {T τ₁ τ₂ : ℝ}
    (p : adA F T τ₁ τ₂) (R : bGh p)
    (Z : Qb (𝓡 n) (p.curve τ₁)) :
    ∃ Y : ∀ τ, Qb (𝓡 n) (p.curve τ),
      dVO F T τ₁ τ₂ p Y ∧ f1h R Y Z ∧
        ∀ Y' : ∀ τ, Qb (𝓡 n) (p.curve τ),
          dVO F T τ₁ τ₂ p Y' → f1h R Y' Z →
            ∀ τ ∈ Icc τ₁ τ₂, Y' τ = Y τ := by
  have hab : Real.sqrt τ₁ < Real.sqrt τ₂ := Real.sqrt_lt_sqrt p.nonnegative p.ordered
  have ha : Real.sqrt τ₁ ∈ abF τ₁ τ₂ := ⟨le_rfl, hab.le⟩
  have htime (s : ℝ) (hs : s ∈ abF τ₁ τ₂) : T - s ^ 2 ∈ J :=
    p.agF (s ^ 2) (deC p hs)
  let hbase : R.path.curve (Real.sqrt τ₁) = p.curve τ₁ :=
    iEU R.path ⟨le_rfl, p.ordered.le⟩
  let Z₀ : Qb (𝓡 n) (R.path.curve (Real.sqrt τ₁)) := hbase.symm ▸ Z
  obtain ⟨z, hz, hz₀⟩ := yY0 F jo T hab htime R.path.curve
    R.path.acq R.path.adn R.path.smooth (0, Z₀)
  obtain ⟨EY, EP, hY, hP⟩ := hz.equations
  let Y := f1I R.path (fun s ↦ (z s).1)
  let Q : bJJ R.path Y :=
    yY1 R.path (fun s ↦ (z s).1) (fun s ↦ (z s).2) EY EP hY
  have fO (s : ℝ) (hs : s ∈ abF τ₁ τ₂) :
      Q.cCV s = (z s).2 := hY s hs
  have kJ (s : ℝ) : Q.eyX s =
      ajM F (fun r ↦ T - r ^ 2) R.path.curve
        (fun r ↦ (z r).2) (abF τ₁ τ₂) EP s := rfl
  have hzero : Y τ₁ = 0 := yY2 R.path (fun s ↦ (z s).1)
    (congrArg Prod.fst hz₀)
  have hres : ∀ s ∈ abF τ₁ τ₂,
      ∀ W : Qb (𝓡 n) (R.path.curve s), fpP R Q s W = 0 := by
    intro s hs W
    change cvF F T R.path.curve (abF τ₁ τ₂) s
      (z s).1 (Q.cCV s) (Q.eyX s) W = 0
    rw [fO s hs, kJ]
    exact hP s hs W
  refine ⟨Y, ⟨R, Q, hzero, hres⟩, ⟨Q, ?_⟩, ?_⟩
  · exact (fO _ ha).trans (congrArg Prod.snd hz₀)
  · intro Y' hY' hZ'
    obtain ⟨Q', hzero', fDW⟩ := yY3 hY' R
    obtain ⟨Q₀, hQ₀⟩ := hZ'
    have a1l : Q'.cCV (Real.sqrt τ₁) = Z₀ :=
      (mjB Q' Q₀ ha).trans hQ₀
    have yY4 : Q'.field (Real.sqrt τ₁) = 0 := by
      rw [Q'.agrees _ ha, f1y (n := n), Real.sq_sqrt p.nonnegative, hzero']
    have oC : (Q'.field (Real.sqrt τ₁), Q'.cCV (Real.sqrt τ₁)) =
        z (Real.sqrt τ₁) := by
      rw [hz₀, yY4, a1l]
    have heq := yY5 jo htime R.path.acq R.path.adn
      R.path.smooth (yYZ R Q' fDW) hz oC
    apply yY6 Q' Q
    intro s hs
    exact congrArg (fun v : Qb (𝓡 n) (R.path.curve s) ↦
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (R.path.curve s) v)
        (show Q'.field s = Q.field s from congrArg Prod.fst (heq hs))
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem zjB (F : bY n M J)
    {f : M × ℝ → ℝ} {t : ℝ} (ht : t ∈ interior J)
    (hf : Qf ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (univ ×ˢ J))
    (x : M) :
    Qh (fun s ↦ F.dVE f s x)
      (-(2 * (F.connection t).laplacian (fun y ↦ f (y, t)) x -
          (F.metric t).inner x ((F.connection t).gradient (fun y ↦ f (y, t)) x)
            ((F.connection t).gradient (fun y ↦ f (y, t)) x) +
          (F.connection t).aF x) + deriv (fun s ↦ f (x, s)) t +
        -t * (2 * deriv (fun s ↦ (F.connection s).laplacian (fun y ↦ f (y, s)) x) t -
          deriv (fun s ↦ (F.metric s).inner x
            ((F.connection s).gradient (fun y ↦ f (y, s)) x)
            ((F.connection s).gradient (fun y ↦ f (y, s)) x)) t +
          deriv (fun s ↦ (F.connection s).aF x) t)) t := by
  have hL := (F.qjH ht hf x).differentiableAt.hasDerivAt
  have hN := (F.mmY ht hf x).differentiableAt.hasDerivAt
  have hR := (F.gwk ht x).differentiableAt.hasDerivAt
  have hsmooth := hf.contMDiffAt (prod_mem_nhds Filter.univ_mem
    (mem_interior_iff_mem_nhds.mp ht) : univ ×ˢ J ∈ 𝓝 (x, t))
  have hs : Qj 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s ↦ f (x, s)) t :=
    hsmooth.comp t (contMDiffAt_const.prodMk contMDiffAt_id)
  have hF := (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have h := ((((hasDerivAt_id t).neg).mul (((hL.const_mul 2).sub hN).add hR)).add
    hF).sub_const (n : ℝ)
  apply h.congr_deriv
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq]
  ring
theorem zjC (F : bY n M J)
    {f : M × ℝ → ℝ} {t : ℝ} (ht : t ∈ interior J) (ht0 : t < 0)
    (hf : Qf ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (univ ×ˢ J))
    (aXY : ∀ y, F.eSG f t y = 0) (x : M) :
    deriv (fun s ↦ F.dVE f s x) t +
      (F.connection t).bQp (fun y ↦ f (y, t)) (F.dVE f t) x =
        2 * -t * (F.connection t).iF7 (fun y ↦ f (y, t))
          (1 / (2 * -t)) x := by
  have hφ : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ f (y, t)) :=
    contMDiffOn_univ.mp (hf.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun y _ ↦ ⟨mem_univ y, interior_subset ht⟩))
  have hL := F.zjD ht hf aXY x
  have hN := F.zjE ht hf aXY x
  have hR := (F.gwk ht x).deriv
  have hF := aXY x
  rw [(F.zjB ht hf x).deriv,
    F.zjF hφ x,
    (F.connection t).zjA]
  dsimp only [aO.bQp, eSG] at hL hN hF ⊢
  rw [← (F.connection t).aha (fun y ↦ f (y, t)) x
    ((F.connection t).gradient (fun y ↦ f (y, t)) x)]
  have htne : t ≠ 0 := ne_of_lt ht0
  linear_combination (norm := (field_simp [htne]; ring))
    (-2 * t) * hL + t * hN - t * hR + hF
theorem zjG (F : bY n M J)
    {f : M × ℝ → ℝ} {t : ℝ} (ht : t ∈ interior J) (ht0 : t < 0)
    (hf : Qf ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (univ ×ˢ J))
    (aXY : ∀ y, F.eSG f t y = 0)
    (hzero : ∀ s ∈ J, ∀ y, F.dVE f s y = 0)
    (x : M) (u v : Qb (𝓡 n) x) :
    (F.connection t).e4 x u v +
      (F.connection t).k8 (fun y ↦ f (y, t)) x u v +
      (1 / (2 * t)) * (F.metric t).inner x u v = 0 := by
  have hφ : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ f (y, t)) :=
    contMDiffOn_univ.mp (hf.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun y _ ↦ ⟨mem_univ y, interior_subset ht⟩))
  have heq : (fun s ↦ F.dVE f s x) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [show ∀ᶠ s in 𝓝 t, s ∈ J from mem_interior_iff_mem_nhds.mp ht]
      with s hs using hzero s hs x
  have htime : deriv (fun s ↦ F.dVE f s x) t = 0 := by
    rw [heq.deriv_eq, deriv_const]
  have oD : F.dVE f t = fun _ ↦ 0 :=
    funext (hzero t (interior_subset ht))
  have hsq := F.zjC ht ht0 hf aXY x
  rw [htime, oD, aO.qjI, zero_add] at hsq
  have aDz := ((F.connection t).zjH hφ
    (1 / (2 * -t)) x).mp ((mul_eq_zero.mp hsq.symm).resolve_left
      (mul_ne_zero (by norm_num) (neg_ne_zero.mpr (ne_of_lt ht0)))) u v
  simpa only [mul_neg, div_neg, neg_mul, sub_neg_eq_add] using aDz
theorem zjI (F : bY n M (Iio 0))
    {f : M × ℝ → ℝ}
    (hf : Qf ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (univ ×ˢ Iio 0))
    (aXY : ∀ t < 0, ∀ y, F.eSG f t y = 0)
    (hzero : ∀ t < 0, ∀ y, F.dVE f t y = 0) :
    ∀ t < 0, ∀ x : M, ∀ u v : Qb (𝓡 n) x,
      (F.connection t).e4 x u v +
        (F.connection t).k8 (fun y ↦ f (y, t)) x u v +
        (1 / (2 * t)) * (F.metric t).inner x u v = 0 := by
  intro t ht x u v
  exact F.zjG
    (by simpa only [interior_Iio, mem_Iio] using ht) ht hf (aXY t ht) hzero x u v
end PoincareMT.bY
end
section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.akq
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qg M] [Qm M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qx M]
theorem qh3
    (S : akq 3 M) (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : M,
      S.potential p - C * (S.metric.edist p x).toReal +
        (S.metric.edist p x).toReal ^ 2 / 4 ≤ S.potential x := by
  obtain ⟨C, hC, ads⟩ := S.zd0
  let G := S.metric.cV p (S.connection.gradient S.potential p)
  refine ⟨G + C, add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hC, ?_⟩
  intro x
  by_cases hpx : p = x
  · subst x
    let := S.metric.toMetricSpace
    have heq : S.metric.edist p p = 0 := by change edist p p = 0; exact edist_self p
    simp [heq]
  have hd : 0 < (S.metric.edist p x).toReal := by
    let := S.metric.toMetricSpace
    change 0 < dist p x
    exact dist_pos.mpr hpx
  let L := (S.metric.edist p x).toReal
  obtain ⟨γ, hγ0, hγL, ow, oM, hmin⟩ :=
    S.metric.cGa S.complete p x hd
  let I : Set ℝ := {s | ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ S.metric.og γ U}
  have hI : IsOpen I := by
    apply isOpen_iff_mem_nhds.mpr
    rintro s ⟨U, hU, hs, eKK⟩
    apply Filter.mem_of_superset (hU.mem_nhds hs)
    intro t ht
    exact ⟨U, hU, ht, eKK⟩
  have hsub : Icc 0 L ⊆ I := fun s hs => ow.eJj hs
  have qh4 : S.metric.og γ I := by
    rintro s ⟨U, hU, hs, eKK⟩
    exact eKK s hs
  have hF (s : ℝ) (hs : s ∈ I) : Qn ℝ 2 (S.potential ∘ γ) s :=
    contMDiffAt_iff_contDiffAt.mp ((S.b2G _).comp s
      ((Conjugate.Realization.aVh qh4 hs).of_le (by norm_cast)))
  let q := deriv (S.potential ∘ γ)
  have hq : Qv q (Icc 0 L) := by
    intro s hs
    exact ((hF s (hsub hs)).derivWithin (m := 1)
      (by norm_num)).continuousAt.continuousWithinAt
  have bj8 (s : ℝ) (hs : s ∈ Icc 0 L) : q 0 + s / 2 - C ≤ q s := by
    apply ads γ I s hI
      ((Icc_subset_Icc_right hs.2).trans hsub) qh4 hs.1
      (fun t ht => oM t ((Icc_subset_Icc_right hs.2) ht))
    simpa only [zero_sub, abs_neg, abs_of_nonneg hs.1] using
      hmin 0 ⟨le_rfl, hd.le⟩ s hs
  have avp : (∫ s in (0 : ℝ)..L, q s) = S.potential (γ L) - S.potential (γ 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.le
      (fun s hs => ((hF s (hsub hs)).continuousAt).continuousWithinAt)
    · intro s hs
      exact ((hF s (hsub (Ioo_subset_Icc_self hs))).differentiableAt (by norm_num)).hasDerivAt
    · exact hq.intervalIntegrable_of_Icc hd.le
  have hB6 : q 0 * L + L ^ 2 / 4 - C * L ≤
      S.potential x - S.potential p := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hd.le
      (((continuous_const.add (continuous_id.div_const 2)).sub continuous_const).intervalIntegrable 0 L)
      (hq.intervalIntegrable_of_Icc hd.le) bj8
    change (∫ s in (0 : ℝ)..L, q 0 + s / 2 - C) ≤ ∫ s in (0 : ℝ)..L, q s at h
    rw [avp, hγL, hγ0] at h
    have am5 : (∫ s in (0 : ℝ)..L, q 0 + s / 2 - C) =
        q 0 * L + L ^ 2 / 4 - C * L := by
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.le
        (f := fun s : ℝ => q 0 * s + s ^ 2 / 4 - C * s)
        (f' := fun s : ℝ => q 0 + s / 2 - C)
        (by fun_prop : ContinuousOn (fun s : ℝ => q 0 * s + s ^ 2 / 4 - C * s) (Icc 0 L))
        (fun s _ => by
          convert (((hasDerivAt_id s).const_mul (q 0)).add
            (((hasDerivAt_id s).pow 2).div_const 4)).sub
              ((hasDerivAt_id s).const_mul C) using 1
          · rfl
          · simp only [id_eq]
            ring)
        (((continuous_const.add (continuous_id.div_const 2)).sub continuous_const).intervalIntegrable 0 L)
      simpa using hi
    rw [am5] at h
    exact h
  have hq0 : -G ≤ q 0 := by
    have hγd := (ow.contMDiffAt (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, hd.le⟩)).mdifferentiableAt
      (by norm_num : (1 : ℕ∞ω) ≠ 0)
    have hder : Qh (S.potential ∘ γ)
        (mvfderiv (𝓡 3) S.potential (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1)) 0 :=
      (((S.b2G _).mdifferentiableAt (by norm_num)).hasMFDerivAt.comp 0
        hγd.hasMFDerivAt).hasFDerivAt.hasDerivAt
    have h := S.connection.b4x S.potential (γ 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1)
    rw [oM 0 ⟨le_rfl, hd.le⟩, mul_one, ← hder.deriv, hγ0] at h
    exact (abs_le.mp h).1
  have hmul := mul_le_mul_of_nonneg_right hq0 hd.le
  change S.potential p - (G + C) * L + L ^ 2 / 4 ≤ S.potential x
  nlinarith only [hB6, hmul]
theorem mmA
    (S : akq 3 M) (a : ℝ) :
    Qi {x : M | S.potential x ≤ a} := by
  let p : M := Classical.choice (inferInstance : Nonempty M)
  obtain ⟨C, hC, hbound⟩ := S.qh3 p
  let R := 8 * |a - S.potential p| + 16 * C ^ 2 + 1
  apply (S.metric.aEl S.complete p R).of_isClosed_subset
    (isClosed_le S.b2G.continuous continuous_const)
  intro x hx
  let d := (S.metric.edist p x).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have h := hbound x
  change S.potential x ≤ a at hx
  have hsq : d ^ 2 ≤ 8 * |a - S.potential p| + 16 * C ^ 2 := by
    have habs := le_abs_self (a - S.potential p)
    have hs := sq_nonneg (d - 4 * C)
    change S.potential p - C * d + d ^ 2 / 4 ≤ S.potential x at h
    nlinarith only [h, hx, habs, hs]
  have hdR : d ≤ R := by
    dsimp only [R]
    nlinarith [sq_nonneg (d - 1 / 2)]
  change S.metric.edist p x ≤ ENNReal.ofReal R
  rw [← ENNReal.ofReal_toReal (S.metric.edist_ne_top p x)]
  exact ENNReal.ofReal_le_ofReal hdR
end PoincareMT.akq
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle BigOperators InnerProductSpace
namespace PoincareMT.aO
variable {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
omit [T2Space M] in
private theorem zeP (D : aO g)
    (hD : D.adt) (x : M)
    (b : letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
      OrthonormalBasis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) :
    D.z6 x = ∑ i, ∑ j, (D.e4 x (b i) (b j)) ^ 2 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := hD.2.1.1 x
  have hs {ι : Type} [Fintype ι] (v : ι → TangentSpace (𝓡 3) x) :
      (∑ a : Fin 2 → ι, A (fun i => v (a i)) * A (fun i => v (a i))) =
        ∑ i, ∑ j, (D.e4 x (v i) (v j)) ^ 2 := by
    rw [Fintype.sum_equiv (finTwoArrowEquiv ι)
      (fun a => A (fun i => v (a i)) * A (fun i => v (a i)))
      (fun p => (D.e4 x (v p.1) (v p.2)) ^ 2) (fun a => ?_),
      Fintype.sum_prod_type]
    rw [← hA]
    rw [pow_two]
    rfl
  have he := glC A A (g.orthonormalBasis x) b
  rw [hs, hs] at he
  exact he
theorem zeQ
    (D : aO g) (hD : D.adt) (x : M)
    (N : Qb (𝓡 3) x) (hN : g.inner x N N = 1)
    (hzero : ∀ u v w, D.jW x N u v w = 0) :
    D.z6 x = (1 / 2 : ℝ) * D.aF x ^ 2 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 3) x) := by
    unfold TangentSpace
    infer_instance
  have hframe : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => N)) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have hij : i = j := Subtype.ext (i.2.trans j.2.symm)
    rw [if_pos hij]
    exact hN
  obtain ⟨b, hb⟩ := hframe.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ (TangentSpace (𝓡 3) x) = Fintype.card (Fin 3) from
      finrank_euclideanSpace_fin)
  have hb0 : b 0 = N := hb 0 (by simp)
  have z₁ (u v w) : D.jW x (b 0) u v w = 0 := by rw [hb0]; exact hzero u v w
  have z₂ (u v w) : D.jW x u (b 0) v w = 0 := by
    rw [D.awa, z₁, neg_zero]
  have z₃ (u v w) : D.jW x u v (b 0) w = 0 := by
    rw [(hD.2.2.2.1 x u v (b 0) w).2.1, z₁]
  have d₁ (u v w) : D.jW x u u v w = 0 := by
    linarith [D.awa x u u v w]
  have d₂ (u v w) : D.jW x u v w w = 0 := by
    linarith [D.ayW x u v w w]
  let K := D.jW x (b 1) (b 2) (b 1) (b 2)
  have hswap : D.jW x (b 2) (b 1) (b 2) (b 1) = K := by
    rw [D.awa, D.ayW x (b 1) (b 2), neg_neg]
  have awc (i j : Fin 3) : D.e4 x (b i) (b j) =
      if i = j ∧ i ≠ 0 then K else 0 := by
    rw [D.gKQ hD x b]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ, z₁, z₂, z₃, d₁, d₂, hswap, K]
  have hR : D.aF x = 2 * K := by
    rw [D.e8P x b]
    simp [Fin.sum_univ_succ, z₁, z₂, d₁, hswap, K]
    ring
  rw [D.zeP hD x b, hR]
  simp [awc, Fin.sum_univ_succ]
  ring
theorem zeL
    (D : aO g) (hD : D.adt)
    {f : M → ℝ} (hf : Qk (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hu : RiemannianMetric.aJ6 D f)
    (hz : RiemannianMetric.aIC D f) (x : M) :
    D.z6 x = (1 / 2 : ℝ) * D.aF x ^ 2 := by
  exact D.zeQ hD x (D.gradient f x)
    (hu x) (RiemannianMetric.g99 hf hz x)
end PoincareMT.aO
end
end
section
noncomputable section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem j35
    (D : aO g) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : RiemannianMetric.aJ6 D f)
    (hzero : RiemannianMetric.aIC D f)
    (hc : mC g) (p : M) :
    let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
    let gC := g.aFF p
    let fC : C → ℝ := f ∘ Subtype.val
    ConnectedSpace C ∧ mC gC ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fC ∧
      RiemannianMetric.aJ6 gC.abj fC ∧
      RiemannianMetric.aIC gC.abj fC := by
  let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
  let gC := g.aFF p
  let DC := gC.abj
  let incl : C → M := Subtype.val
  let fC : C → ℝ := f ∘ incl
  have hi : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ incl :=
    Poincare.auM (𝓡 n) C
  have hinv (x : C) : (mfderiv (𝓡 n) (𝓡 n) incl x).IsInvertible :=
    ⟨hi.mfderivToContinuousLinearEquiv (by simp) x, rfl⟩
  have d7 (x : C) (v w : TangentSpace (𝓡 n) x) :
      gC.inner x v w = g.inner (incl x)
        (mfderiv (𝓡 n) (𝓡 n) incl x v) (mfderiv (𝓡 n) (𝓡 n) incl x w) := rfl
  have hpush (x : C) :
      mfderiv (𝓡 n) (𝓡 n) incl x (DC.gradient fC x) = D.gradient f (incl x) := by
    rw [DC.cX1 D
      (hi.mdifferentiable (by simp) x) (hf.mdifferentiable (by simp) (incl x))
      (hinv x) (d7 x)]
    exact (hinv x).self_apply_inverse _
  refine ⟨inferInstance, ?_, hf.comp hi.contMDiff, ?_, ?_⟩
  · exact RiemannianMetric.jey isClosed_connectedComponent
      g gC d7 hc
  · intro x
    change gC.inner x (DC.gradient fC x) (DC.gradient fC x) = 1
    rw [d7, hpush]
    exact hunit (incl x)
  · intro x v w
    change DC.k8 (f ∘ incl) x v w = 0
    rw [DC.cx3 D (hi.contMDiff x)
      (Eventually.of_forall hinv) (Eventually.of_forall d7) (hf (incl x))]
    exact hzero (incl x) _ _
theorem zhG
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) (p : M) (t : ℝ)
    (q : Poincare.atD (Qa ℝ (Fin n)) p) :
    at3 ((F.baq p).connection t) q =
      at3 (F.connection t) q.1 := by
  let C := Poincare.atD (Qa ℝ (Fin n)) p
  let hi := Poincare.auM (𝓡 n) C
  let L := (hi.mfderivToContinuousLinearEquiv (by simp) q).toLinearEquiv
  have awc (v w : Qb (𝓡 n) q) :
      ((F.baq p).connection t).e4 q v w =
        (F.connection t).e4 q.1 (L v) (L w) :=
    ((F.baq p).connection t).bgB
      (F.connection t) isOpen_univ hi.contMDiff.contMDiffOn
      (fun _ _ _ _ => rfl) (mem_univ q) v w
  have hker : bcv (F.connection t) q.1 =
      (bcv ((F.baq p).connection t) q).map L.toLinearMap := by
    ext v
    rw [Submodule.mem_map_equiv, a9b, a9b]
    constructor
    · intro hv w
      rw [awc, L.apply_symm_apply]
      exact hv _
    · intro hv w
      obtain ⟨z, rfl⟩ := L.surjective w
      have hz := hv z
      rw [awc, L.apply_symm_apply] at hz
      exact hz
  unfold at3
  rw [hker, LinearEquiv.finrank_map_eq]
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
open Set Filter TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M] {g : RiemannianMetric (n + 1) M}
theorem ziI
    {D : aO g} {r φ : M → ℝ}
    (hr : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ r)
    (hu : aJ6 D r) (hz : aIC D r)
    (hφ : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ φ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hr (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    letI := alx hr (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    let h := arI hr (⊤ : Opens M)
      (fun x _ => awM hu x) 0 g
    ∀ (y : aty r) (u v : TangentSpace (𝓡 n) y),
      h.abj.k8 (φ ∘ aFs r) y u v =
        D.k8 φ (aFs r y)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) (aFs r) y u)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) (aFs r) y v) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
  let := ahu hr (⊤ : Opens M) hreg n 0
  let := alx hr (⊤ : Opens M) hreg n 0
  let h := arI hr (⊤ : Opens M) hreg 0 g
  let Dh := h.abj
  have hi := aTb hr (⊤ : Opens M) hreg n 0
  have hm := d2y hr (⊤ : Opens M) hreg 0 g
  dsimp only
  intro y u v
  obtain ⟨B, hn, hB⟩ := Induced.nYd D Dh hi y
    (Eventually.of_forall hm) u v
  have oW : r ∘ aFs r = fun _ : aty r => 0 :=
    funext fun z => z.2
  have hnormal : g.inner (aFs r y) (D.gradient r (aFs r y)) B = 0 := by
    have he := hB r (hr (aFs r y))
    rw [oW, hz] at he
    have hconst : Dh.k8 (fun _ => (0 : ℝ)) y u v = 0 := by
      simp only [aO.k8, aO.axg,
        mvfderiv_const, zero_apply, sub_zero]
    rw [hconst, zero_add] at he
    exact he.symm
  have hker : B ∈ (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) r (aFs r y)).ker := by
    change mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) r (aFs r y) B = 0
    exact (D.aha r (aFs r y) B).symm.trans hnormal
  have hrange := e8w hr (⊤ : Opens M) hreg n 0 y
  have a5y : B ∈ (mfderiv (𝓡 n) (𝓡 (n + 1)) (aFs r) y).range := by
    rw [hrange]
    exact hker
  obtain ⟨w, hw⟩ := a5y
  change mfderiv (𝓡 n) (𝓡 (n + 1)) (aai r (⊤ : Opens M) 0) y w = B at hw
  have aQp : B = 0 := by
    have he := hn w
    rw [hw] at he
    by_contra hne
    exact (ne_of_gt (g.pos (aFs r y) B hne)) he
  have he := hB φ (hφ (aFs r y))
  simpa only [aQp, map_zero, add_zero] using he
theorem qjf
    {D : aO g} {r φ : M → ℝ} {lambda : ℝ}
    (hr : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ r)
    (hu : aJ6 D r) (hz : aIC D r)
    (hφ : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) 2 φ)
    (adR : ∀ x, ∀ u v : TangentSpace (𝓡 (n + 1)) x,
      D.e4 x u v + D.k8 φ x u v = lambda * g.inner x u v) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hr (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    letI := alx hr (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    let h := arI hr (⊤ : Opens M)
      (fun x _ => awM hu x) 0 g
    ∀ (y : aty r) (u v : TangentSpace (𝓡 n) y),
      h.abj.e4 y u v +
        h.abj.k8 (φ ∘ aFs r) y u v =
          lambda * h.inner y u v := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
  let := ahu hr (⊤ : Opens M) hreg n 0
  let := alx hr (⊤ : Opens M) hreg n 0
  have c8G := D.j3G hφ adR
  dsimp only
  intro y u v
  rw [(eI1 hr hu hz y).2.2.1,
    ziI hr hu hz c8G]
  exact adR (aFs r y) _ _
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Topology
namespace PoincareMT.aO.Dirichlet
variable {M : Type*} [Qc M] [Qg M] [Qm M]
  [T3Space M] [Qo M] [CompactSpace M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
def mnk (D : aO g) :
    aep D univ →ₗ[ℝ] aep D univ where
  toFun f := ⟨D.laplacian f, D.bBM f.smooth,
    HasCompactSupport.of_compactSpace _, subset_univ _⟩
  map_add' f h := by
    apply Subtype.ext
    funext x
    exact D.laplacian_add f.smooth h.smooth x
  map_smul' c f := by
    apply Subtype.ext
    funext x
    exact D.beZ c f x
def ezg (D : aO g) :
    aep D univ →ₗ[ℝ] Lp ℝ 2 (g.e6.restrict univ) :=
  (LpToLpRestrictCLM M ℝ ℝ g.e6 2 univ).toLinearMap.comp
    ((aEN D univ).comp (mnk D))
omit [Qo M] in
theorem qjR (D : aO g) (f : aep D univ) :
    (ezg D f : M → ℝ) =ᵐ[g.e6.restrict univ]
      D.laplacian f := by
  have af3 := ((mnk D f).memLp.coeFn_toLp).filter_mono
    (ae_mono (Measure.restrict_le_self (s := (univ : Set M))))
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ univ
    (aEN D univ (mnk D f)), af3] with x hx hy
  exact hx.trans hy
omit [Qo M] in
theorem zkP (D : aO g)
    (i : a5g D univ) (hi : eigenvalue D univ i ≠ 0) :
    aWc D univ (by norm_num) isOpen_univ (by simpa using isCompact_univ) i ∈
      LinearMap.range (ezg D) := by
  obtain ⟨U, hU, bKY, hUeq⟩ := zkQ D i
  let f : aep D univ :=
    ⟨U, hU, HasCompactSupport.of_compactSpace _, subset_univ _⟩
  refine ⟨(-(eigenvalue D univ i)⁻¹) • f, ?_⟩
  apply Lp.ext
  have g9b : U =ᵐ[g.e6.restrict univ]
      (aWc D univ (by norm_num) isOpen_univ
        (by simpa using isCompact_univ) i : M → ℝ) :=
    bKY.filter_mono (ae_mono Measure.restrict_le_self)
  filter_upwards [qjR D (-(eigenvalue D univ i)⁻¹ • f), g9b]
    with x hx hy
  rw [hx]
  change D.laplacian (fun y => -(eigenvalue D univ i)⁻¹ * U y) x = _
  rw [D.beZ]
  have he := hUeq x
  rw [← hy]
  field_simp
  nlinarith
theorem zkB (D : aO g)
    (F : Lp ℝ 2 (g.e6.restrict univ))
    (hF : (∫ x, F x ∂g.e6) = 0) :
    F ∈ closure (Set.range (ezg D)) := by
  classical
  let b := aWc D univ (by norm_num) isOpen_univ (by simpa using isCompact_univ)
  apply mem_closure_of_tendsto (b.hasSum_repr F)
  apply Eventually.of_forall
  intro s
  change ∑ i ∈ s, b.repr F i • b i ∈ LinearMap.range (ezg D)
  apply Submodule.sum_mem
  intro i _
  by_cases hi : eigenvalue D univ i = 0
  · have hz := nUN D F hF i hi
    change b.repr F i = 0 at hz
    rw [hz, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (zkP D i hi)
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem pQQ (D : aO g)
    (x : M) :
    D.z6 x = (1 / 2 : ℝ) * (D.aF x) ^ 2 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hd : Module.finrank ℝ (Qb (𝓡 2) x) = 2 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace]
    simp
  let b := g.orthonormalBasis x
  have hinner (i j) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  have awc (i j) :
      D.e4 x (b i) (b j) = D.aF x / 2 * g.inner x (b i) (b j) :=
    D.dcv x (b i) (b j)
  unfold z6
  change (∑ i, ∑ j, (D.e4 x (b i) (b j)) ^ 2) = _
  simp only [awc, hinner, mul_ite, mul_one, mul_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, hd, nsmul_eq_mul]
  ring
end PoincareMT.aO
namespace PoincareMT.bY
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {J : Set ℝ}
theorem mnf (F : bY 2 M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M) :
    Qj (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.connection p.1).aF p.2) (t, x) := by
  have h := F.pmB
    (T := fun s => (F.connection s).v9) (k := 0) (x := x) ht
    (fun s => (F.connection s).c7i)
    (fun X hX => F.er5 ht (hX 0) (hX 1))
    (X := Fin.elim0) (fun i => Fin.elim0 i)
  exact h
theorem gDa (F : bY 2 M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M) :
    Qh (fun s => (F.connection s).aF x)
      ((F.connection t).laplacian (F.connection t).aF x +
        ((F.connection t).aF x) ^ 2) t := by
  convert F.gwk ht x using 1
  rw [(F.connection t).pQQ]
  ring
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {M : Type*} [Qc M] [Qo M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
omit [Qo M] in
theorem j3H (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qk (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {γ : ℝ → M} {I : Set ℝ} (ow : g.og γ I)
    {C t : ℝ} (ht : t ∈ I)
    (oM : g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = C) :
    Qh (deriv (f ∘ γ))
      ((lambda - D.aF (γ t) / 2) * C ^ 2) t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hs := D.dMC isOpen_univ
    (D.dGu hf adR).contMDiffOn ow ht (mem_univ _)
  rw [D.gM7 adR] at hs
  have hnorm : g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = C ^ 2 := by
    have hnonneg : 0 ≤ g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) := by
      change 0 ≤ inner ℝ (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)
      exact real_inner_self_nonneg
    have hh := congrArg (fun r : ℝ => r ^ 2) oM
    rwa [RiemannianMetric.cV, Real.sq_sqrt hnonneg] at hh
  rw [hnorm] at hs
  convert hs using 1
  ring
theorem zlb (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qk (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {γ : ℝ → M} {I : Set ℝ} (hI : IsOpen I) (ow : g.og γ I)
    {C : ℝ} (oM : ∀ s ∈ I,
      g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s 1) = C)
    {t : ℝ} (ht : t ∈ I) :
    Qh (deriv (deriv (f ∘ γ)))
      (-(D.aF (γ t) * C ^ 2 / 2) * deriv (f ∘ γ) t) t := by
  have hf1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) 1 f := hf.of_le (by norm_num)
  have hF : Qh (f ∘ γ) (deriv (f ∘ γ) t) t := by
    apply DifferentiableAt.hasDerivAt
    exact (contMDiffAt_iff_contDiffAt.mp ((hf1 (γ t)).comp t
      (ow.contMDiffAt ht))).differentiableAt (by simp)
  have heq : deriv (deriv (f ∘ γ)) =ᶠ[𝓝 t] fun s =>
      (lambda - D.aF (γ t) / 2 * Real.exp (f (γ s) - f (γ t))) * C ^ 2 := by
    filter_upwards [hI.mem_nhds ht] with s hs
    rw [(D.j3H hf adR ow hs (oM s hs)).deriv,
      D.fql hf adR (γ t) (γ s)]
    ring
  have hexp := ((hF.sub_const (f (γ t))).exp).const_mul (D.aF (γ t) / 2)
  have hd := (hexp.const_sub lambda).mul_const (C ^ 2)
  apply (hd.congr_of_eventuallyEq heq).congr_deriv
  simp only [Function.comp_apply, sub_self, Real.exp_zero]
  ring
end PoincareMT.aO
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {M : Type*} [Qc M] [Qo M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem mnn (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qk (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {p : M} (hp : D.gradient f p = 0) (x : M) :
    g.inner x (D.gradient f x) (D.gradient f x) =
      2 * lambda * (f x - f p) -
        D.aF p * (Real.exp (f x - f p) - 1) := by
  obtain ⟨C, hC⟩ := D.j4g hf adR
  have he := (hC x).trans (hC p).symm
  rw [hp] at he
  simp only [map_zero, add_zero] at he
  rw [D.fql hf adR p x] at he
  nlinarith
theorem zlr (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (aaY : 0 < lambda)
    (hf : Qk (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {p : M} (hp : D.gradient f p = 0)
    (hR : 0 ≤ D.aF p) (hbound : D.aF p ≤ 2 * lambda) :
    IsMinOn f univ p := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro x _
  have he := D.mnn hf adR hp x
  have hnorm : 0 ≤ g.inner x (D.gradient f x) (D.gradient f x) := by
    change 0 ≤ inner ℝ (D.gradient f x) (D.gradient f x)
    exact real_inner_self_nonneg
  by_contra h
  have hneg : f x - f p < 0 := sub_neg.mpr (lt_of_not_ge h)
  rcases eq_or_lt_of_le hR with hz | hpos
  · rw [← hz] at he
    have hm := mul_neg_of_pos_of_neg (show 0 < 2 * lambda by positivity) hneg
    nlinarith
  · have hexp := mul_lt_mul_of_pos_left (Real.add_one_lt_exp hneg.ne) hpos
    have hsign := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbound) hneg.le
    nlinarith
theorem zls (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (aaY : 0 < lambda)
    (hf : Qk (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {p : M} (hp : D.gradient f p = 0) (hbound : 2 * lambda ≤ D.aF p) :
    IsMaxOn f univ p := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro x _
  have he := D.mnn hf adR hp x
  have hnorm : 0 ≤ g.inner x (D.gradient f x) (D.gradient f x) := by
    change 0 ≤ inner ℝ (D.gradient f x) (D.gradient f x)
    exact real_inner_self_nonneg
  by_contra h
  have hpos : 0 < f x - f p := sub_pos.mpr (lt_of_not_ge h)
  have hR : 0 < D.aF p := (by positivity : 0 < 2 * lambda).trans_le hbound
  have hexp := mul_lt_mul_of_pos_left (Real.add_one_lt_exp hpos.ne') hR
  have hsign := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbound) hpos.le
  nlinarith
theorem zlu (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (aaY : 0 < lambda)
    (hf : Qk (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {p : M} (hp : D.gradient f p = 0) (hR : 0 ≤ D.aF p) :
    IsMinOn f univ p ∨ IsMaxOn f univ p := by
  rcases le_total (D.aF p) (2 * lambda) with h | h
  · exact Or.inl (D.zlr aaY hf adR hp hR h)
  · exact Or.inr (D.zls aaY hf adR hp h)
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {M : Type*} [Qc M] [Qo M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem zlo (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (aaY : 0 < lambda)
    (hf : Qk (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {p q : M} (hp : D.gradient f p = 0) (hq : D.gradient f q = 0)
    (hpq : f p < f q) : 4 * lambda < D.aF p + D.aF q := by
  obtain ⟨C, hC⟩ := D.j4g hf adR
  have he := (hC q).trans (hC p).symm
  rw [hp, hq] at he
  simp only [map_zero, add_zero] at he
  have hR := D.fql hf adR p q
  have hdiff : 0 < f q - f p := sub_pos.mpr hpq
  have zQ : D.aF p * (Real.exp (f q - f p) - 1) =
      2 * lambda * (f q - f p) := by
    rw [hR] at he
    nlinarith
  have hexp : 0 < Real.exp (f q - f p) - 1 := by
    have h := Real.exp_lt_exp.mpr hdiff
    rw [Real.exp_zero] at h
    linarith
  have hpos : 0 < D.aF p := by
    apply pos_of_mul_pos_left (b := Real.exp (f q - f p) - 1) _ hexp.le
    rw [zQ]
    positivity
  have hstrict := mul_lt_mul_of_pos_left
    (iF9.zld hdiff) hpos
  have hleft : D.aF p * (2 * (Real.exp (f q - f p) - 1)) =
      (f q - f p) * (4 * lambda) := by nlinarith [zQ]
  have hright : D.aF p * ((f q - f p) * (Real.exp (f q - f p) + 1)) =
      (f q - f p) * (D.aF p + D.aF q) := by
    rw [hR]
    ring
  rw [hleft, hright] at hstrict
  exact (mul_lt_mul_iff_right₀ hdiff).mp hstrict
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
namespace aO
variable [Qo M] {g : RiemannianMetric 2 M}
theorem j4a (D : aO g)
    (hc : mC g) {f : M → ℝ} {lambda : ℝ}
    (hf : Qk (𝓡 2) 𝓘(ℝ, ℝ) 2 f) (aaY : 0 < lambda)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (yZ : ∀ x : M, D.aaO x)
    (aBm : ∃ x : M, D.iQ x ≠ 0) :
    CompactSpace M := by
  obtain ⟨A, C, hA, hC⟩ := D.zjL hf adR
  obtain ⟨k, hk, m5⟩ := D.zjM f (2 * lambda)
    (mul_pos (by norm_num) aaY) yZ aBm A C hA hC
  exact g.jnv D hc hk m5
end aO
namespace akq
variable [Qg M] [Qm M] [T2Space M]
  [SecondCountableTopology M] [Qx M]
theorem compactSpace (S : akq 2 M) : CompactSpace M := by
  exact S.connection.j4a S.complete S.b2G
    (by norm_num : (0 : ℝ) < 1 / 2) S.bMT S.cUe S.a6N
end akq
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M] [Qx M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem eus
    (hC : ai0.{u}) (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    {t : ℝ} (ht : t ∈ Ioc a b) (x y : M) :
    at3 (F.connection t) x = at3 (F.connection t) y := by
  exact vMf isOpen_univ isConnected_univ F.connection F.smooth
    (fun r _ => hC.acO n M (F.metric r) (F.connection r))
    (fun r hr z _ v => Finset.sum_nonneg fun i _ =>
      hsec r hr z v ((F.metric r).orthonormalBasis z i))
    (fun k hk => o24 hC hab F hk)
    (fun k hk => o2K hC hab F hk
      (fun r hr => hsec r ⟨hr.1.le, hr.2.le⟩)) ht (mem_univ x) (mem_univ y)
theorem o2Y
    (hC : ai0.{u}) (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (x : M) : AntitoneOn (fun t => at3 (F.connection t) x) (Icc a b) := by
  exact vMg isOpen_univ isConnected_univ F.connection F.smooth
    (fun r _ => hC.acO n M (F.metric r) (F.connection r))
    (fun r hr z _ v => Finset.sum_nonneg fun i _ =>
      hsec r hr z v ((F.metric r).orthonormalBasis z i))
    (fun k hk => o24 hC hab F hk)
    (fun k hk => o2K hC hab F hk
      (fun r hr => hsec r ⟨hr.1.le, hr.2.le⟩)) (mem_univ x)
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY.Splitting
open Poincare.bY.Splitting _root_.PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma jGF
    {E : Type*} [Qr E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (K : Submodule ℝ E)
    (hB : (A + K.starProjection).IsInvertible)
    (hdim : Module.finrank ℝ A.ker = Module.finrank ℝ K) (c : K) :
    A ((A + K.starProjection).inverse c) = 0 := by
  let L : A.ker →ₗ[ℝ] K :=
    K.orthogonalProjectionOnto.toLinearMap.comp A.ker.subtype
  have hL : Function.Injective L := by
    intro x y hxy
    apply Subtype.ext
    apply hB.injective
    change A x + K.starProjection x = A y + K.starProjection y
    rw [show A x = 0 from x.property, show A y = 0 from y.property, zero_add, zero_add]
    exact congrArg Subtype.val hxy
  obtain ⟨z, hz⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hL c
  have dCK : (A + K.starProjection) z = c := by
    change A z + K.starProjection z = c
    rw [show A z = 0 from z.property, zero_add]
    exact congrArg Subtype.val hz
  rw [hB.inverse_apply_eq.mpr dCK.symm]
  exact z.property
omit [Qe (𝓡 n) ∞ M] in
theorem vLF
    {E : Type*} [Qr E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A : M → E →L[ℝ] E} {U : Set M} (hU : IsOpen U)
    (hA : Qf (𝓡 n) 𝓘(ℝ, E →L[ℝ] E) ∞ A U) {p : M} (hp : p ∈ U)
    (hsym : (A p).toLinearMap.IsSymmetric)
    (hdim : ∀ q ∈ U, Module.finrank ℝ (A q).ker = Module.finrank ℝ (A p).ker)
    (v : E) (hv : A p v = 0) :
    ∃ (V : Set M) (s : M → E), IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      Qf (𝓡 n) 𝓘(ℝ, E) ∞ s V ∧ s p = v ∧ ∀ q ∈ V, A q (s q) = 0 := by
  let K := (A p).ker
  let B := fun q => A q + K.starProjection
  have hBp : (B p).IsInvertible := lyc (A p) hsym
  have iJ : ∀ᶠ q in 𝓝 p, IsUnit (B q) :=
    ((hA.continuousOn.continuousAt (hU.mem_nhds hp)).add_const K.starProjection).eventually
      (Units.isOpen.mem_nhds (ContinuousLinearMap.isUnit_iff_bijective.mpr hBp.bijective))
  obtain ⟨V, hVB, hVo, hpV⟩ := mem_nhds_iff.mp iJ
  let W := V ∩ U
  have hB (q : M) (hq : q ∈ W) : (B q).IsInvertible := by
    rcases hVB hq.1 with ⟨e, he⟩
    exact ⟨ContinuousLinearEquiv.ofUnit e, he⟩
  refine ⟨W, fun q => (B q).inverse v, hVo.inter hU, ⟨hpV, hp⟩,
    inter_subset_right, ?_, ?_, ?_⟩
  · intro q hq
    have hBq : Qj (𝓡 n) 𝓘(ℝ, E →L[ℝ] E) ∞ B q :=
      ((hA q hq.2).contMDiffAt (hU.mem_nhds hq.2)).add contMDiffAt_const
    exact (((hB q hq).contDiffAt_map_inverse.contMDiffAt.comp q hBq).clm_apply
      contMDiffAt_const).contMDiffWithinAt
  · apply hBp.inverse_apply_eq.mpr
    change v = A p v + K.starProjection v
    rw [hv, zero_add, K.starProjection_mem_subspace_eq_self ⟨v, hv⟩]
  · intro q hq
    exact jGF (A q) K (hB q hq) (hdim q hq.2) ⟨v, hv⟩
def jGG (D : aO g) (p x : M) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  let B := (cgk D x).compl₁₂ (e.symmL ℝ x).toLinearMap
    (e.symmL ℝ x).toLinearMap
  (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap
lemma lyd (D : aO g) (p x : M)
    (v w : Qa ℝ (Fin n)) :
    jGG D p x v w =
      D.e4 x (aOj p v x) (aOj p w x) := by
  change cgk D x _ _ = _
  exact bS8 _ _ _ _
def dSm (D : aO g) (p x : M) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  InnerProductSpace.continuousLinearMapOfBilin (jGG D p x)
lemma fQU (D : aO g) (p x : M)
    (v w : Qa ℝ (Fin n)) :
    inner ℝ (dSm D p x v) w =
      D.e4 x (aOj p v x) (aOj p w x) := by
  rw [dSm, InnerProductSpace.continuousLinearMapOfBilin_apply,
    lyd]
private lemma vLG (D : aO g)
    (hD : D.adt) (p : M) {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) p).baseSet) :
    Qj (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)) ∞ (dSm D p) x := by
  have hB : Qj (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ) ∞ (jGG D p) x := by
    apply bkb
    intro v
    apply bkb
    intro w
    let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
    have h := hD.2.1.2 e.baseSet e.open_baseSet
      ![aOj p v, aOj p w]
      (by intro i; fin_cases i <;> exact fun y hy =>
        (epo p _ hy).contMDiffWithinAt)
    simpa only [lyd, v9,
      Matrix.cons_val_zero, Matrix.cons_val_one] using
      (h x hx).contMDiffAt (e.open_baseSet.mem_nhds hx)
  exact contMDiffAt_const.clm_comp hB
lemma gAJ (D : aO g)
    (p : M) {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) p).baseSet) (v : Qa ℝ (Fin n)) :
    dSm D p x v = 0 ↔
      ∀ w, D.e4 x (aOj p v x) w = 0 := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  constructor
  · intro hv w
    have h := fQU D p x v (e.continuousLinearMapAt ℝ x w)
    rw [hv, inner_zero_left] at h
    change 0 = D.e4 x (aOj p v x)
      (e.symmL ℝ x (e.continuousLinearMapAt ℝ x w)) at h
    rw [e.symmL_continuousLinearMapAt hx] at h
    exact h.symm
  · intro hv
    apply ext_inner_right ℝ
    intro w
    rw [fQU, hv, inner_zero_left]
lemma jGH (D : aO g)
    (p : M) {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) p).baseSet) :
    Module.finrank ℝ (dSm D p x).ker = at3 D x := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  let L := e.continuousLinearEquivAt ℝ x hx
  have hker : (dSm D p x).ker =
      (bcv D x).map L.toLinearEquiv.toLinearMap := by
    ext v
    rw [Submodule.mem_map_equiv, a9b]
    change dSm D p x v = 0 ↔ _
    rw [gAJ D p hx]
    change (∀ w, D.e4 x (aOj p v x) w = 0) ↔
      ∀ w, D.e4 x (L.symm v) w = 0
    rw [show L.symm v = aOj p v x from
      congrFun (e.symm_continuousLinearEquivAt_eq hx) v]
  rw [hker, LinearEquiv.finrank_map_eq]
  rfl
theorem lye (D : aO g)
    (hD : D.adt) {x : M}
    (hdim : ∀ᶠ y in 𝓝 x, at3 D y = at3 D x)
    (v : Qb (𝓡 n) x) (hv : ∀ w, D.e4 x v w = 0) :
    ∃ (U : Set M) (V : (y : M) → Qb (𝓡 n) y),
      IsOpen U ∧ x ∈ U ∧
      Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) U ∧ V x = v ∧
      ∀ y ∈ U, ∀ w, D.e4 y (V y) w = 0 := by
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qb (𝓡 n)) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (Qb (𝓡 n)) x
  obtain ⟨W, vLH, hWo, hxW⟩ := mem_nhds_iff.mp hdim
  let U := W ∩ e.baseSet
  have hU : IsOpen U := hWo.inter e.open_baseSet
  have hxU : x ∈ U := ⟨hxW, hx⟩
  let A := dSm D x
  have hA : Qf (𝓡 n) 𝓘(ℝ, E →L[ℝ] E) ∞ A U := fun y hy =>
    (vLG D hD x hy.2).contMDiffWithinAt
  have hsym : (A x).toLinearMap.IsSymmetric := by
    intro u w
    change inner ℝ (A x u) w = inner ℝ u (A x w)
    conv_rhs => rw [real_inner_comm]
    rw [fQU, fQU]
    exact (hD.2.2.2.1 x _ _ 0 0).2.2.2
  have bXi (y : M) (hy : y ∈ U) :
      Module.finrank ℝ (A y).ker = Module.finrank ℝ (A x).ker := by
    rw [jGH D x hy.2,
      jGH D x hx]
    exact vLH hy.1
  let v₀ := e.continuousLinearMapAt ℝ x v
  have hv₀ : A x v₀ = 0 := by
    apply (gAJ D x hx v₀).mpr
    change ∀ w, D.e4 x (e.symmL ℝ x (e.continuousLinearMapAt ℝ x v)) w = 0
    rw [e.symmL_continuousLinearMapAt hx]
    exact hv
  obtain ⟨O, s, hOo, xQ, hOU, hs, hsx, fMU⟩ :=
    vLF hU hA hxU hsym bXi v₀ hv₀
  let V : (y : M) → Qb (𝓡 n) y := fun y => e.symmL ℝ y (s y)
  refine ⟨O, V, hOo, xQ, ?_, ?_, ?_⟩
  · intro y hy
    have hs' : Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
        (fun z : M => TotalSpace.mk' E z (s z)) y := by
      rw [contMDiffAt_totalSpace]
      exact ⟨contMDiffAt_id, (hs y hy).contMDiffAt (hOo.mem_nhds hy)⟩
    exact ((e.contMDiffAt_symmL (IB := 𝓡 n) (n := ∞) (hOU hy).2).clm_bundle_apply
      hs').contMDiffWithinAt
  · change e.symmL ℝ x (s x) = v
    rw [hsx]
    exact e.symmL_continuousLinearMapAt hx v
  · intro y hy
    exact (gAJ D x (hOU hy).2 (s y)).mp (fMU y hy)
end PoincareMT.bY.Splitting
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
noncomputable def l6D
    {A : l5.{u}} (C : aAY A)
    (g : RiemannianMetric 3 A.carrier) : RiemannianMetric 3 C.carrier.carrier :=
  (Classical.choice (ljS C g)).val
theorem pUL
    {A : l5.{u}} (C : aAY A)
    (g : RiemannianMetric 3 A.carrier) (x : C.carrier.carrier)
    (v w : Qb (𝓡 3) x) :
    g.inner (C.inclusion x) (mfderiv (𝓡 3) (𝓡 3) C.inclusion x v)
      (mfderiv (𝓡 3) (𝓡 3) C.inclusion x w) =
        (l6D C g).inner x v w :=
  (Classical.choice (ljS C g)).property x v w
theorem x8W
    {A : l5.{u}} (C : aAY A)
    [Ja C.carrier.carrier] :
    Nonempty (dq6 C.carrier.carrier ≃ₗ[ℤ] ULift.{u} ℤ) := by
  let : CompactSpace C.carrier.carrier := ⟨C.compact⟩
  obtain ⟨e⟩ :=
    Proofs.M02.Topology.eya C.basepoint
  exact ⟨e.trans ULift.moduleEquiv.symm⟩
theorem pUK
    {A : l5.{u}} (C : aAY A)
    (x y : C.carrier.carrier) : Nonempty (Path x y) := by
  let : Qx C.carrier.carrier := connectedSpace_iff_univ.mpr C.connected
  let : LocallyPathConnectedSpace C.carrier.carrier :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 3)) C.carrier.carrier
  let : PathConnectedSpace C.carrier.carrier :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  exact ⟨PathConnectedSpace.somePath x y⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe v
namespace PoincareMT.je
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qg M] [Qm M]
  [T3Space M] [SecondCountableTopology M]
theorem xyv {g : RiemannianMetric 3 M}
    (N : nJ g) :
    ∃ Lambda : ℝ, 1 < Lambda ∧ ∃ nu : ℝ, 0 < nu ∧
      ∀ (X : Type v) [Qc X]
        [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
        [Qg X] [Qm X] [T3Space X],
      ∀ (h : RiemannianMetric 3 X) (D : aO h)
        (e : Qu M X),
        Qf (𝓡 3) (𝓡 3) 1 e e.source → N.carrier ⊆ e.source →
        (∀ x ∈ e.source, ∀ v : Qb (𝓡 3) x,
          h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤
            Lambda * g.cV x v) →
        (∀ x ∈ N.carrier,
          |D.aF (e x) - N.connection.aF x| ≤ nu) →
        0 < aem h D (e '' N.carrier) ∧
        aog h (e '' N.carrier) <
          ENNReal.ofReal (N.aan *
            aem h D (e '' N.carrier) ^ (-1 / 2 : ℝ)) ∧
        m7 h (e '' N.carrier) <
          ENNReal.ofReal N.aan *
            ENNReal.ofReal (aem h D (e '' N.carrier) ^ (-3 / 2 : ℝ)) := by
  obtain ⟨Lambda, aA9, nu, hnu, aby⟩ := xyw N
  have alq : 0 < Lambda := zero_lt_one.trans aA9
  refine ⟨Lambda, aA9, nu, hnu, ?_⟩
  intro X _ _ _ _ _ _ h D e hf hsource d7 hscalar
  have hsup := xyy N h D e hscalar
  obtain ⟨mo, bs4, z9⟩ := aby _ hsup
  refine ⟨mo, ?_, ?_⟩
  · exact (g.gFR h e N.rO
      (hf.mono hsource) alq (fun x hx v => d7 x (hsource hx) v)).trans_lt bs4
  · exact (nD.dEt
      g h e hf alq d7 N.rO.measurableSet hsource).trans_lt z9
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
open nD Proofs.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
private theorem xEE {epsilon : ℝ}
    (D : abl) (hD : acF epsilon 0 D) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (q : aZ) (z : ℝ),
      z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ → ∀ j ≤ Nat.floor epsilon⁻¹, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh D (chartAt E₂ q) y a b) (0, z)‖ ≤ L := by
  let m := Nat.floor epsilon⁻¹
  obtain ⟨A, _, yJ⟩ := irF m
  obtain ⟨G, _, a99⟩ := jPH 0 m
  let L0 := A * Real.sqrt (epsilon ^ 2 / (1 / 2 : ℝ) ^ (2 + m)) + G
  refine ⟨max 1 L0, le_max_left _ _, ?_⟩
  intro q z hz j hj a b
  have hcenter : (0, z) ∈ (chartAt E₂ q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    refine ⟨?_, hz⟩
    simpa only [aVm] using (chartAt E₂ q).map_source (mem_chart_source E₂ q)
  have hsD := (hD.1 q a b).contDiffAt
    (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hcenter)
  have hsG : Qn ℝ ∞ (fun y => ab6 0 (chartAt E₂ q) y a b) (0, z) :=
    (dT4 0 q a b).contDiffAt
  have h := yJ epsilon D hD le_rfl q z hz j hj a b
  rw [aVm, fun_iteratedFDeriv_sub_apply
    (hsD.of_le (by exact_mod_cast le_top)) (hsG.of_le (by exact_mod_cast le_top))] at h
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add h (a99 q z j hj a b))).trans
    (le_max_right _ _)
theorem pHu {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (D : abl) (hD : acF epsilon 0 D) :
    ∃ rho : ℝ, 0 < rho ∧ ∃ sigma : ℝ, 0 < sigma ∧ sigma ≤ 1 / 2 ∧
      ∀ B : abl, akJ epsilon B →
      (∀ (q : aZ) (z : ℝ), z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
        ∀ j ≤ Nat.floor epsilon⁻¹, ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh B (chartAt E₂ q) y a b -
              vh D (chartAt E₂ q) y a b) (0, z)‖ ≤ rho) →
      ∀ beta : ℝ, |beta - 1| ≤ sigma →
        acF epsilon 0 (fun z v w => beta * B z v w) := by
  obtain ⟨eta, jh, cmi⟩ := pHD
    hepsilon D hD
  obtain ⟨L, hL, biT⟩ := xEE D hD
  let K : Set n6 := ({0} : Set E₂) ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹
  obtain ⟨A, hA, aUl⟩ := flJ
    (isCompact_singleton (x := (0 : ℝ)))
    (by rintro u rfl; norm_num : ({0} : Set ℝ) ⊆ Iio 1)
    (isCompact_singleton.prod isCompact_Icc : Qi K) (Nat.floor epsilon⁻¹)
  let delta := eta / (A + 1)
  have hdelta : 0 < delta := div_pos jh (by positivity)
  have cQ : A * delta ≤ eta := by
    have heq : (A + 1) * delta = eta := by dsimp only [delta]; field_simp
    nlinarith
  let rho := delta / 4
  let sigma := min (1 / 2 : ℝ) (delta / (4 * (L + 1)))
  have jD : 0 < rho := div_pos hdelta (by norm_num)
  have hden : 0 < 4 * (L + 1) := by linarith
  have oO : 0 < sigma := lt_min (by norm_num) (div_pos hdelta hden)
  have dqv : sigma ≤ 1 / 2 := min_le_left _ _
  have ajC : 2 * rho + sigma * L ≤ delta := by
    have h := (le_div_iff₀ hden).mp
      (min_le_right (1 / 2 : ℝ) (delta / (4 * (L + 1))))
    change sigma * (4 * (L + 1)) ≤ delta at h
    dsimp only [rho]
    nlinarith
  refine ⟨rho, jD, sigma, oO, dqv, ?_⟩
  intro B hB nQ beta aam
  have h8P : |beta| ≤ 2 := by
    have h := abs_le.mp (aam.trans dqv)
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  let T : abl := fun z v w => beta * B z v w
  have hT : akJ epsilon T := hB.const_mul
  apply cmi T hT
  intro z hz k hk a
  have hcenter : (0, z.2) ∈ (chartAt E₂ z.1).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    refine ⟨?_, hz⟩
    simpa only [aVm] using
      (chartAt E₂ z.1).map_source (mem_chart_source E₂ z.1)
  have h := aUl 0 (mem_singleton 0) z.1 T D epsilon hT hD.1 (0, z.2)
    ⟨mem_singleton 0, hz.1.le, hz.2.le⟩ hcenter delta hdelta.le
    (fun j hj i l => ?_) k hk a
  · simpa only [aVm] using h.trans cQ
  · have hnew := (hB z.1 i l).contDiffAt
      (((chartAt E₂ z.1).open_target.prod isOpen_Ioo).mem_nhds hcenter)
    have hold := (hD.1 z.1 i l).contDiffAt
      (((chartAt E₂ z.1).open_target.prod isOpen_Ioo).mem_nhds hcenter)
    have hw := jTc hnew hold beta 1 j
    simp only [one_mul] at hw
    apply hw.trans
    exact (add_le_add
      (mul_le_mul h8P (nQ z.1 z.2 hz j hj i l) (norm_nonneg _) (by norm_num))
      (mul_le_mul aam (biT z.1 z.2 hz j hj i l) (norm_nonneg _) oO.le)).trans
      ajC
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.je
open nD Proofs.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
theorem xEu
    {gamma : ℝ} (kN : 0 < gamma) (T : ℝ) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ u ∈ Icc (-T) 0,
      ∀ (B C : abl),
      akJ (3 * gamma) B →
      akJ (3 * gamma) C →
      (∀ z : e8, z.2 ∈ Ioo (-(3 * gamma)⁻¹) (3 * gamma)⁻¹ →
        ah1 u C (Nat.floor (3 * gamma)⁻¹) z ≤ 2 * gamma ^ 2) →
      (∀ q : aZ, ∀ r ∈ Ioo (-(3 * gamma)⁻¹) (3 * gamma)⁻¹,
        ∀ j ≤ Nat.floor (3 * gamma)⁻¹, ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh B (chartAt E₂ q) y a b -
            vh C (chartAt E₂ q) y a b) (0, r)‖ ≤ kappa) →
      ∀ z : e8, z.2 ∈ Ioo (-(3 * gamma)⁻¹) (3 * gamma)⁻¹ →
        ah1 u B (Nat.floor (3 * gamma)⁻¹) z ≤ 6 * gamma ^ 2 := by
  let m := Nat.floor (3 * gamma)⁻¹
  let K : Set V := ({0} : Set E₂) ×ˢ Icc (-(3 * gamma)⁻¹) (3 * gamma)⁻¹
  obtain ⟨A, hA, hbound⟩ := flJ
    (isCompact_Icc : Qi (Icc (-T) 0))
    (fun _ hu => hu.2.trans_lt zero_lt_one)
    (isCompact_singleton.prod isCompact_Icc : Qi K) m
  let W : ℝ := ∑ k ∈ Finset.range (m + 1), ((3 : ℝ) ^ (2 + k)) ^ 2
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let eta := min 1 (gamma ^ 2 / (W + 1))
  have jh : 0 < eta := lt_min zero_lt_one (div_pos (sq_pos_of_pos kN) (by positivity))
  have a0o : eta ≤ 1 := min_le_left _ _
  have ad7 : (W + 1) * eta ≤ gamma ^ 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < W + 1)).mp
      (min_le_right (1 : ℝ) (gamma ^ 2 / (W + 1)))
    change eta * (W + 1) ≤ gamma ^ 2 at h
    simpa only [mul_comm] using h
  have yJ : W * eta ^ 2 ≤ gamma ^ 2 := by
    have ivV : eta ^ 2 ≤ eta := by nlinarith only [jh.le, a0o]
    calc
      _ ≤ W * eta := mul_le_mul_of_nonneg_left ivV hW
      _ ≤ (W + 1) * eta := mul_le_mul_of_nonneg_right (by linarith) jh.le
      _ ≤ _ := ad7
  let kappa := eta / (A + 1)
  have aaS : 0 < kappa := div_pos jh (by positivity)
  have cQ : A * kappa ≤ eta := by
    have hid : (A + 1) * kappa = eta := by dsimp only [kappa]; field_simp
    nlinarith only [hid, aaS]
  refine ⟨kappa, aaS, ?_⟩
  intro u hu B C hB hC hbase hcoeff z hz
  have hcenter : (0, z.2) ∈ (chartAt E₂ z.1).target ×ˢ
      Ioo (-(3 * gamma)⁻¹) (3 * gamma)⁻¹ := by
    refine ⟨?_, hz⟩
    simpa only [aVm] using
      (chartAt E₂ z.1).map_source (mem_chart_source E₂ z.1)
  have xGh (k : ℕ) (hk : k ≤ m) (a : Fin (2 + k) → Fin 3) :
      |abt u (chartAt E₂ z.1) B k
          (chartAt E₂ z.1 z.1, z.2) a -
        abt u (chartAt E₂ z.1) C k
          (chartAt E₂ z.1 z.1, z.2) a| ≤ eta := by
    have h := hbound u hu z.1 B C (3 * gamma) hB hC (0, z.2)
      ⟨mem_singleton 0, hz.1.le, hz.2.le⟩ hcenter kappa aaS.le
      (hcoeff z.1 z.2 hz) k hk a
    simpa only [aVm] using h.trans cQ
  have h := jSZ hu.2 B C m z
    (theta := 1) zero_lt_one xGh
  norm_num only [one_add_one_eq_two, inv_one] at h
  change ah1 u B m z ≤ _
  change ah1 u B m z ≤
    2 * ah1 u C m z + 2 * W * eta ^ 2 at h
  have hb := hbase z hz
  change ah1 u C m z ≤ 2 * gamma ^ 2 at hb
  nlinarith only [h, hb, yJ]
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
def ayO (lambda c : ℝ) (z : e8) : e8 :=
  (z.1, lambda * z.2 + c)
theorem eUV (lambda c : ℝ) :
    Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (ayO lambda c) := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => lambda * s + c) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact contMDiff_fst.prodMk (h.contMDiff.comp contMDiff_snd)
theorem ivT (lambda c : ℝ) (z : e8)
    (v : aiK z) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (ayO lambda c) z v = bDr lambda v := by
  have hs : Qp ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun q : e8 => lambda * q.2 + c) z :=
    (mdifferentiableAt_const.mul mdifferentiableAt_snd).add mdifferentiableAt_const
  have hd : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun q : e8 => lambda * q.2 + c) z =
        lambda • mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd z := by
    change mvfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun q : e8 => lambda * q.2 + c) z =
        lambda • mvfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) Prod.snd z
    have hmul : Qp ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
        (fun q : e8 => lambda * q.2) z :=
      mdifferentiableAt_const.mul mdifferentiableAt_snd
    erw [mvfderiv_fun_add hmul mdifferentiableAt_const, mvfderiv_const, add_zero,
      mvfderiv_fun_mul mdifferentiableAt_const mdifferentiableAt_snd]
    simp only [mvfderiv_const, smul_zero, add_zero]
  erw [ayO, mfderiv_prodMk mdifferentiableAt_fst hs,
    hd, mfderiv_fst, mfderiv_snd]
  rfl
noncomputable def awJ (lambda c : ℝ) (B : abl) :
    abl := fun z v w =>
  B (ayO lambda c z) (bDr lambda v) (bDr lambda w)
theorem ew6
    (lambda c : ℝ) (B : e8 → V →L[ℝ] V →L[ℝ] ℝ)
    (q : aZ) (p : V) (a b : Fin 3) :
    vh
        (awJ lambda c (fun z v w => B z v w)) (chartAt E₂ q) p a b =
      aNf lambda a * aNf lambda b *
        vh (fun z v w => B z v w) (chartAt E₂ q)
          (aCj lambda c p) a b := by
  let L := mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm p.1
  have hL (i : Fin 3) :
      bDr lambda (L (oK i).1,
          (oK i).2) =
        aNf lambda i •
          (L (oK i).1, (oK i).2) := by
    fin_cases i <;> simp [bDr, aNf, oK]
  change B ((chartAt E₂ q).symm p.1, lambda * p.2 + c)
      (bDr lambda (L (oK a).1,
        (oK a).2))
      (bDr lambda (L (oK b).1,
        (oK b).2)) = _
  rw [hL, hL]
  simp only [map_smul, smul_apply, smul_eq_mul]
  change _ = aNf lambda a * aNf lambda b *
    B ((chartAt E₂ q).symm p.1, lambda * p.2 + c)
      (L (oK a).1, (oK a).2)
      (L (oK b).1, (oK b).2)
  ring
theorem xvW (lambda c u : ℝ) (q : aZ)
    (p : V) (a b : Fin 3) :
    aNf lambda a * aNf lambda b *
        ab6 u (chartAt E₂ q) (aCj lambda c p) a b -
      ab6 u (chartAt E₂ q) p a b =
        (lambda ^ 2 - 1) * (if a = 2 ∧ b = 2 then (1 : ℝ) else 0) := by
  rw [ewj, ewj]
  fin_cases a <;> fin_cases b <;>
    simp [aNf, aCj, Matrix.diagonal]
  ring
theorem lXB
    (lambda c u : ℝ) (B : e8 → V →L[ℝ] V →L[ℝ] ℝ)
    (q : aZ) (p : V) (a : Fin 2 → Fin 3) :
    abt u (chartAt E₂ q)
        (awJ lambda c (fun z v w => B z v w)) 0 p a =
      cCq lambda c
        (abt u (chartAt E₂ q) (fun z v w => B z v w) 0) p a +
      (lambda ^ 2 - 1) * (if a 0 = 2 ∧ a 1 = 2 then (1 : ℝ) else 0) := by
  simp only [abt,
    ew6, cCq,
    Nat.add_zero, Fin.prod_univ_two]
  have h := xvW lambda c u q p (a 0) (a 1)
  nlinarith only [h]
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare.Analysis.Calculus
universe u
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private noncomputable def gHN (i l : Fin 3) :
    (E₃ →L[ℝ] E₃ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ l)).comp
    (ContinuousLinearMap.apply ℝ (E₃ →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ i))
private theorem xwZ (i l : Fin 3) :
    ‖gHN i l‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro B
  simpa only [gHN, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one,
    mul_one, one_mul] using B.le_opNorm₂
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ l)
variable {M : Type u} [Qc M] [Qd E₃ M]
  [Qe (𝓡 3) ∞ M] [T2Space M]
theorem xws
    {g0 : RiemannianMetric 3 M} (N : d9 g0)
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹)
    (p : M) {H : Set E₃} (hH : Qi H)
    (hHt : H ⊆ (extChartAt (𝓡 3) p).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g h : RiemannianMetric 3 M) (eta : ℝ), 0 ≤ eta →
      (∀ x ∈ H, ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y =>
        g.c7 (extChartAt (𝓡 3) p).symm y -
          h.c7 (extChartAt (𝓡 3) p).symm y) x‖ ≤ eta) →
      ∀ (q : aZ) (z : ℝ), z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
        N.cO (q, z) ∈ (extChartAt (𝓡 3) p).source →
        (extChartAt (𝓡 3) p) (N.cO (q, z)) ∈ H →
        ∀ j ≤ m, ∀ i l : Fin 3, ‖iteratedFDeriv ℝ j (fun y =>
          vh (oP g N.cO)
              (chartAt E₂ q) y i l -
            vh (oP h N.cO)
              (chartAt E₂ q) y i l) (0, z)‖ ≤ C * eta := by
  classical
  obtain ⟨D, hD, bfd⟩ := ivW N m hm p hH hHt
  choose B hB hbound using fun j : Fin (m + 1) =>
    dEs (E := E₃) (F := E₃) (G := ℝ) j hD
  let B0 : ℝ := ∑ j : Fin (m + 1), B j
  let L0 : ℝ := max 1 ‖bTT‖
  have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun j _ => hB j
  have hL0 : 1 ≤ L0 := le_max_left _ _
  refine ⟨B0 * L0 ^ m, mul_nonneg hB0 (pow_nonneg (zero_le_one.trans hL0) _), ?_⟩
  intro g h eta jh nQ q z hz hsource hcenter j hj i l
  let c := extChartAt (𝓡 3) p
  let phi := N.bhF q z
  let f := c ∘ phi
  let T : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ := fun y =>
    g.c7 c.symm y - h.c7 c.symm y
  have aW0 : phi 0 = N.cO (q, z) :=
    congrArg N.cO (dT5 q z)
  have hf0 : f 0 = c (N.cO (q, z)) := congrArg c aW0
  have jw : Qj (𝓡 3) (𝓡 3) ∞ phi 0 :=
    N.cnp q z (by simpa using hz)
  have lC : phi 0 ∈ c.source := by rw [aW0]; exact hsource
  have hf : Qn ℝ ∞ f 0 := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_extChartAt (I := 𝓡 3) (x := p) (n := ∞)).contMDiffAt
      (by simpa only [extChartAt_source] using
        (isOpen_extChartAt_source p).mem_nhds lC)).comp 0 jw)
  have htarget : f 0 ∈ c.target := by rw [hf0]; exact hHt hcenter
  have hT : Qn ℝ ∞ T (f 0) :=
    ((g.apf p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds htarget)).sub
      ((h.apf p).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds htarget))
  have cnu (r : ℕ) (hr : r ≤ j) : ‖iteratedFDeriv ℝ r T (f 0)‖ ≤ eta := by
    rw [hf0]
    exact nQ _ hcenter r (hr.trans hj)
  let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let P := fun x => (T (f x)).bilinearComp (fderiv ℝ f x) (fderiv ℝ f x)
  have hP : Qn ℝ ∞ P 0 := hf.ewk hT
  have b0y : ‖iteratedFDeriv ℝ j P 0‖ ≤ B j' * eta :=
    hbound j' f T 0 hf hT (fun r hr => bfd q z hz hsource hcenter r (by omega))
      eta jh cnu
  let F0 : n6 → ℝ := fun y =>
    vh (oP g N.cO)
        (chartAt E₂ q) y i l -
      vh (oP h N.cO)
        (chartAt E₂ q) y i l
  have heq : (fun x : E₃ => F0 (a4y x + (0, z)))
      =ᶠ[𝓝 (0 : E₃)] (gHN i l) ∘ P := by
    have iJ := jw.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source p).mem_nhds lC)
    have mJ : ∀ᶠ x : E₃ in 𝓝 0, x 2 + z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      have hc : Qy (fun x : E₃ => x 2 + z) 0 :=
        ((EuclideanSpace.proj 2 : E₃ →L[ℝ] ℝ).continuous.add continuous_const).continuousAt
      exact hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa using hz))
    filter_upwards [iJ, mJ] with x hx bSi
    exact pHM N g h q z p bSi hx i l
  have hscalar := (gHN i l).contDiff.contDiffAt.comp 0 hP
  have hFE := hscalar.congr_of_eventuallyEq heq
  have cBT : ‖iteratedFDeriv ℝ j
      (fun x : E₃ => F0 (a4y x + (0, z))) 0‖ ≤ B0 * eta := by
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    calc
      _ ≤ ‖gHN i l‖ * ‖iteratedFDeriv ℝ j P 0‖ :=
        (gHN i l).norm_iteratedFDeriv_comp_left hP
          (by exact_mod_cast le_top)
      _ ≤ 1 * ‖iteratedFDeriv ℝ j P 0‖ := mul_le_mul_of_nonneg_right
        (xwZ i l) (norm_nonneg _)
      _ ≤ B j' * eta := by simpa only [one_mul] using b0y
      _ ≤ B0 * eta := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun r _ => hB r) (Finset.mem_univ j')) jh
  have hlin : ‖bTT‖ ^ j ≤ L0 ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ hL0 hj)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j
        (fun x : E₃ => F0 (a4y x + (0, z))) 0‖ *
          ‖bTT‖ ^ j :=
      fVf F0 z j
        (hFE.of_le (by exact_mod_cast le_top))
    _ ≤ (B0 * eta) * L0 ^ m :=
      mul_le_mul cBT hlin (pow_nonneg (norm_nonneg _) _) (mul_nonneg hB0 jh)
    _ = (B0 * L0 ^ m) * eta := by ring
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M] [Qd E₃ M]
  [Qe (𝓡 3) ∞ M] [T3Space M]
theorem xvE
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    (t : Icc a b) (N : d9 (F.metric t.val))
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹)
    {K : Set M} (hK : Qi K) (hNK : N.carrier ⊆ K)
    (lambda : Icc a b → ℝ) (aaY : Qy lambda t)
    {rho : ℝ} (jD : 0 < rho) :
    ∀ᶠ s : Icc a b in 𝓝 t, ∀ (q : aZ) (z : ℝ),
      z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (fun z v w =>
              lambda s * oP (F.metric s.val) N.cO z v w)
              (chartAt E₂ q) y i l -
            vh (fun z v w =>
              lambda t * oP (F.metric t.val) N.cO z v w)
              (chartAt E₂ q) y i l) (0, z)‖ < rho := by
  obtain ⟨D, hD, bfd⟩ := xvF N m hm
  let L := |lambda t| + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  let eta := min 1 (rho / (2 * (L + D + 1)))
  have hden : 0 < 2 * (L + D + 1) := by linarith
  have jh : 0 < eta := lt_min zero_lt_one (div_pos jD hden)
  have a0o : eta ≤ 1 := min_le_left _ _
  have cQ : (L + D) * eta < rho := by
    have h := (le_div_iff₀ hden).mp
      (min_le_right (1 : ℝ) (rho / (2 * (L + D + 1))))
    change eta * (2 * (L + D + 1)) ≤ rho at h
    nlinarith
  have aiL : ∀ᶠ s in 𝓝 t, |lambda s - lambda t| < eta :=
    (aaY.sub continuousAt_const).abs.eventually
      (Iio_mem_nhds (by
        change |lambda t - lambda t| < eta
        simpa only [sub_self, abs_zero] using jh))
  filter_upwards [xvG hab F t N m hm hK hNK jh, aiL]
    with s hs aiL q z hz j hj i l
  have fIL : |lambda s| ≤ L := by
    have h := abs_sub_abs_le_abs_sub (lambda s) (lambda t)
    dsimp only [L]
    linarith
  have hcenter : (0, z) ∈ (chartAt E₂ q).target ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    refine ⟨?_, hz⟩
    simpa only [aVm] using (chartAt E₂ q).map_source (mem_chart_source E₂ q)
  have hnew := (b2g
    (F.metric s.val) N.acz q i l).contDiffAt
      (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hcenter)
  have hold := (b2g
    (F.metric t.val) N.acz q i l).contDiffAt
      (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hcenter)
  change ‖iteratedFDeriv ℝ j (fun y =>
    lambda s * vh (oP (F.metric s.val)
        N.cO) (chartAt E₂ q) y i l -
      lambda t * vh (oP (F.metric t.val)
        N.cO) (chartAt E₂ q) y i l) (0, z)‖ < rho
  apply (jTc hnew hold (lambda s) (lambda t) j).trans_lt
  calc
    _ ≤ L * eta + eta * D := add_le_add
      (mul_le_mul fIL (hs q z hz j hj i l).le (norm_nonneg _) hL.le)
      (mul_le_mul aiL.le (bfd q z hz j hj i l) (norm_nonneg _) jh.le)
    _ = (L + D) * eta := by ring
    _ < rho := cQ
theorem xvH
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    (t : Icc a b) (N : d9 (F.metric t.val))
    {K : Set M} (hK : Qi K) (hNK : N.carrier ⊆ K)
    (lambda : Icc a b → ℝ) (aaY : Qy lambda t)
    (hvalue : lambda t = N.scale⁻¹ ^ 2) :
    ∀ᶠ s : Icc a b in 𝓝 t, acF N.epsilon 0
      (fun z v w => lambda s *
        oP (F.metric s.val) N.cO z v w) := by
  let D : abl := fun z v w => N.scale⁻¹ ^ 2 *
    oP (F.metric t.val) N.cO z v w
  obtain ⟨eta, jh, cmi⟩ := pHD
    N.epsilon_pos D N.aj0.close
  let K0 : Set n6 := ({0} : Set E₂) ×ˢ Icc (-N.epsilon⁻¹) N.epsilon⁻¹
  obtain ⟨A, hA, aUl⟩ := flJ
    (isCompact_singleton (x := (0 : ℝ)))
    (by rintro u rfl; norm_num : ({0} : Set ℝ) ⊆ Iio 1)
    (isCompact_singleton.prod isCompact_Icc : Qi K0) (Nat.floor N.epsilon⁻¹)
  let rho := eta / (A + 1)
  have jD : 0 < rho := div_pos jh (by positivity)
  have cQ : A * rho ≤ eta := by
    have heq : (A + 1) * rho = eta := by dsimp only [rho]; field_simp
    nlinarith
  filter_upwards [xvE hab F t N
    (Nat.floor N.epsilon⁻¹) le_rfl hK hNK lambda aaY jD] with s hs
  let B : abl := fun z v w => lambda s *
    oP (F.metric s.val) N.cO z v w
  have hB : akJ N.epsilon B :=
    (b2g
      (F.metric s.val) N.acz).const_mul
  apply cmi B hB
  intro z hz k hk a
  have hcenter : (0, z.2) ∈ (chartAt E₂ z.1).target ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    refine ⟨?_, hz⟩
    simpa only [aVm] using
      (chartAt E₂ z.1).map_source (mem_chart_source E₂ z.1)
  have h := aUl 0 (mem_singleton 0) z.1 B D N.epsilon hB
    N.aj0.close.1 (0, z.2) ⟨mem_singleton 0, hz.1.le, hz.2.le⟩
    hcenter rho jD.le (fun j hj i l => ?_) k hk a
  · simpa only [aVm] using h.trans cQ
  · simpa only [hvalue] using (hs z.1 z.2 hz j hj i l).le
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare.Analysis.Calculus
open Poincare.Geometry.Riemannian.akh
universe u
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
private noncomputable def iv9 (i l : Fin 3) :
    (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (oK l)).comp
    (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) (oK i))
private theorem xxr (i l : Fin 3) :
    ‖iv9 i l‖ ≤ 1 := by
  have hb (j : Fin 3) : ‖oK j‖ = 1 := by
    fin_cases j <;> simp [oK, Prod.norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro B
  simpa only [iv9, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, hb, mul_one, one_mul] using
      B.le_opNorm₂ (oK i) (oK l)
variable {M : Type u} [Qc M] [Qd E₃ M]
  [Qe (𝓡 3) ∞ M]
theorem xxt
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    {g0 : RiemannianMetric 3 M} (N : d9 g0)
    (z0 : e8) (hz0 : z0.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (R : ℝ) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ W : Set e8, W ∈ 𝓝 z0 ∧
      ∀ z ∈ W, z.2 ∈ Icc (-R) R → ∀ t ∈ Icc a b, ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (oP (F.metric t) N.cO)
            (chartAt E₂ z.1) y i l) (0, z.2)‖ ≤ B := by
  classical
  let p := N.cO z0
  let c := extChartAt (𝓡 3) p
  obtain ⟨H, hH, hpH, hHt⟩ := exists_compact_subset
    (isOpen_extChartAt_target (I := 𝓡 3) p) (mem_extChartAt_target (I := 𝓡 3) p)
  obtain ⟨D, hD, fVe⟩ := N.psY
    p z0.1 z0.2 R (m + 1) hz0 (mem_extChartAt_source p)
  obtain ⟨A, hA, dEK⟩ := xxj hab F
    (isOpen_extChartAt_target p) (contMDiffOn_extChartAt_symm p) hH hHt m
  choose B hB hbound using fun j : Fin (m + 1) =>
    dEs (E := V) (F := E₃) (G := ℝ) j hD
  let B0 := ∑ j : Fin (m + 1), B j
  have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun j _ => hB j
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hmap : Qy N.cO z0 :=
    (N.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz0⟩)).continuousAt
  have lC : ∀ᶠ z in 𝓝 z0, N.cO z ∈ c.source :=
    hmap.tendsto.eventually ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
  have irB : ∀ᶠ z in 𝓝 z0, c (N.cO z) ∈ H :=
    ((continuousAt_extChartAt p).comp hmap).tendsto.eventually
      (mem_interior_iff_mem_nhds.mp hpH)
  have mJ : ∀ᶠ z : e8 in 𝓝 z0,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    continuous_snd.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hz0)
  let W : Set e8 := {z | N.cO z ∈ c.source ∧
    c (N.cO z) ∈ H ∧ z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
    (z.2 ∈ Icc (-R) R → ∀ j ≤ m + 1,
      ‖iteratedFDeriv ℝ j (fun y : V =>
        c (N.cO ((chartAt E₂ z.1).symm y.1, y.2))) (0, z.2)‖ ≤ D)}
  have hW : W ∈ 𝓝 z0 := by
    filter_upwards [lC, irB, mJ, fVe] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨max 1 (B0 * A), le_max_left _ _, W, hW, ?_⟩
  intro z hz hzR t ht j hj i l
  rcases hz with ⟨eRd, hzH, cmo, irC⟩
  let phi : V → M := fun y => N.cO ((chartAt E₂ z.1).symm y.1, y.2)
  let f : V → E₃ := c ∘ phi
  let x : V := (0, z.2)
  let T := (F.metric t).c7 c.symm
  have jtL : phi x = N.cO z := by simp only [phi, x, a9O]
  have hfx : f x = c (N.cO z) := congrArg c jtL
  have hN : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ N.cO
      ((chartAt E₂ z.1).symm x.1, x.2) := by
    simpa only [x, a9O] using N.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, cmo⟩)
  have jw : Qj 𝓘(ℝ, V) (𝓡 3) ∞ phi x :=
    hN.comp x (byl z.1 x)
  have flN : phi x ∈ c.source := by rw [jtL]; exact eRd
  have hf : Qn ℝ ∞ f x := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_extChartAt (I := 𝓡 3) (x := p) (n := ∞)).contMDiffAt
      (by simpa only [extChartAt_source] using
        (isOpen_extChartAt_source p).mem_nhds flN)).comp x jw)
  have hT : Qn ℝ ∞ T (f x) :=
    ((F.metric t).apf p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (by rw [hfx]; exact hHt hzH))
  have cnu (r : ℕ) (hr : r ≤ j) : ‖iteratedFDeriv ℝ r T (f x)‖ ≤ A := by
    rw [hfx]
    exact dEK t ht _ hzH r (hr.trans hj)
  let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let P := fun y => (T (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y)
  have hP : Qn ℝ ∞ P x := hf.ewk hT
  have b0y : ‖iteratedFDeriv ℝ j P x‖ ≤ B j' * A :=
    hbound j' f T x hf hT
      (fun r hr => irC hzR r (hr.trans (Nat.add_le_add_right hj 1))) A hA0 cnu
  have heq : (fun y => vh
      (oP (F.metric t) N.cO) (chartAt E₂ z.1) y i l)
      =ᶠ[𝓝 x] (iv9 i l) ∘ P := by
    have iJ := jw.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_source p).mem_nhds flN)
    have xxu : ∀ᶠ y : V in 𝓝 x, y.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      continuous_snd.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds cmo)
    filter_upwards [iJ, xxu] with y hy irD
    exact xxi (F.metric t) N.cO z.1 p y
      ((N.acz.contMDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, irD⟩)).mdifferentiableAt
          (by simp)) hy i l
  rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
  calc
    _ ≤ ‖iv9 i l‖ * ‖iteratedFDeriv ℝ j P x‖ :=
      (iv9 i l).norm_iteratedFDeriv_comp_left hP
        (by exact_mod_cast le_top)
    _ ≤ 1 * ‖iteratedFDeriv ℝ j P x‖ := mul_le_mul_of_nonneg_right
      (xxr i l) (norm_nonneg _)
    _ ≤ B j' * A := by simpa only [one_mul] using b0y
    _ ≤ B0 * A := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun r _ => hB r) (Finset.mem_univ j')) hA0
    _ ≤ max 1 (B0 * A) := le_max_right _ _
theorem lXL
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    {g0 : RiemannianMetric 3 M} (N : d9 g0)
    {R : ℝ} (hR : R < N.epsilon⁻¹) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ Icc a b, ∀ q : aZ,
      ∀ z ∈ Icc (-R) R, ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (oP (F.metric t) N.cO)
            (chartAt E₂ q) y i l) (0, z)‖ ≤ B := by
  classical
  let K : Set e8 := univ ×ˢ Icc (-R) R
  have hK : Qi K := isCompact_univ.prod isCompact_Icc
  let P (B : ℝ) (z : e8) : Prop :=
    ∀ t ∈ Icc a b, ∀ j ≤ m, ∀ i l : Fin 3,
      ‖iteratedFDeriv ℝ j (fun y =>
        vh (oP (F.metric t) N.cO)
          (chartAt E₂ z.1) y i l) (0, z.2)‖ ≤ B
  have hlocal (q : e8) : ∃ B : ℝ, 1 ≤ B ∧
      ∃ W : Set e8, W ∈ 𝓝 q ∧ ∀ z ∈ K, z ∈ W → P B z := by
    by_cases hq : q ∈ K
    · have mJ : q.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
        ⟨(neg_lt_neg hR).trans_le hq.2.1, hq.2.2.trans_lt hR⟩
      obtain ⟨B, hB, W, hW, hbound⟩ :=
        xxt hab F N q mJ R m
      exact ⟨B, hB, W, hW, fun z hz hzW => hbound z hzW hz.2⟩
    · exact ⟨1, le_rfl, Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hq,
        fun _ hz hzW => False.elim (hzW hz)⟩
  choose B hB W hW hbound using hlocal
  obtain ⟨S, _, hcover⟩ := hK.elim_nhds_subcover W (fun q _ => hW q)
  have hB0 (q : e8) : 0 ≤ B q := zero_le_one.trans (hB q)
  have hsum : 0 ≤ ∑ q ∈ S, B q := Finset.sum_nonneg fun q _ => hB0 q
  refine ⟨1 + ∑ q ∈ S, B q, by linarith, ?_⟩
  intro t ht q z hz j hj i l
  obtain ⟨p, hp, hzp⟩ : ∃ p ∈ S, (q, z) ∈ W p := by
    simpa only [mem_iUnion, exists_prop] using hcover (show (q, z) ∈ K from ⟨mem_univ _, hz⟩)
  calc
    _ ≤ B p := hbound p (q, z) ⟨mem_univ _, hz⟩ hzp t ht j hj i l
    _ ≤ ∑ x ∈ S, B x := Finset.single_le_sum (fun x _ => hB0 x) hp
    _ ≤ 1 + ∑ x ∈ S, B x := by linarith
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
theorem xOo
    {M : Type u} [Qc M] [T3Space M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qx M] (g : RiemannianMetric 3 M) (hcomplete : mC g)
    (amp : ¬Qi (univ : Set M)) (o : M) {D : ℝ} (hD : 0 ≤ D) :
    ∃ (y z : M) (d : ℝ), 10 * (D + 1) < d ∧
      (g.edist o y).toReal = d ∧ (g.edist y z).toReal = d ∧
      (g.edist o z).toReal = 2 * d := by
  let := g.toMetricSpace
  let := g.a0j hcomplete
  have acH : ∃ z : M, 20 * (D + 1) < dist o z := by
    by_contra! h
    apply amp
    apply (isCompact_closedBall o (20 * (D + 1))).of_isClosed_subset isClosed_univ
    intro x _
    simpa only [mem_closedBall, dist_comm] using h x
  obtain ⟨z, hz⟩ := acH
  change 20 * (D + 1) < (g.edist o z).toReal at hz
  have uj : 0 < (g.edist o z).toReal :=
    lt_trans (by positivity : 0 < 20 * (D + 1)) hz
  obtain ⟨gamma, hzero, j6, _, _, hmin⟩ :=
    g.cGa hcomplete o z uj
  let d := (g.edist o z).toReal / 2
  have hd : 0 < d := half_pos uj
  have agG : d ∈ Icc 0 (g.edist o z).toReal := by
    dsimp only [d]
    constructor <;> linarith
  have hstart : (0 : ℝ) ∈ Icc 0 (g.edist o z).toReal := ⟨le_rfl, uj.le⟩
  have ax8 : (g.edist o z).toReal ∈ Icc 0 (g.edist o z).toReal :=
    ⟨uj.le, le_rfl⟩
  refine ⟨gamma d, z, d, ?_, ?_, ?_, ?_⟩
  · change 10 * (D + 1) < (g.edist o z).toReal / 2
    linarith
  · rw [← hzero, hmin 0 hstart d agG, ENNReal.toReal_ofReal (abs_nonneg _),
      zero_sub, abs_neg, abs_of_pos hd]
  · rw [← j6, hmin d agG _ ax8, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonpos (sub_nonpos.mpr agG.2)]
    dsimp only [d]
    ring
  · dsimp only [d]
    ring
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
open nD PoincareMT.Proofs.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem xo4
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ rho : ℝ, 0 < rho ∧ ∃ sigma : ℝ, 0 < sigma ∧ sigma ≤ 1 / 2 ∧
      ∀ D : abl, acF epsilon 0 D →
      ∀ B : abl, akJ (2 * epsilon) B →
      (∀ (q : aZ) (z : ℝ), z ∈ Ioo (-(2 * epsilon)⁻¹) (2 * epsilon)⁻¹ →
        ∀ j ≤ Nat.floor (2 * epsilon)⁻¹, ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh B (chartAt E₂ q) y a b -
              vh D (chartAt E₂ q) y a b) (0, z)‖ ≤ rho) →
      ∀ beta : ℝ, |beta - 1| ≤ sigma →
        acF (2 * epsilon) 0 (fun z v w => beta * B z v w) := by
  obtain ⟨eta, jh, cmi⟩ := xoh hepsilon
  obtain ⟨L, hL, biT⟩ := xpu epsilon
  let K : Set n6 :=
    ({0} : Set E₂) ×ˢ Icc (-(2 * epsilon)⁻¹) (2 * epsilon)⁻¹
  obtain ⟨A, hA, aUl⟩ := flJ
    (isCompact_singleton (x := (0 : ℝ)))
    (by rintro u rfl; norm_num : ({0} : Set ℝ) ⊆ Iio 1)
    (isCompact_singleton.prod isCompact_Icc : Qi K) (Nat.floor (2 * epsilon)⁻¹)
  let delta := eta / (A + 1)
  have hdelta : 0 < delta := div_pos jh (by positivity)
  have cQ : A * delta ≤ eta := by
    have heq : (A + 1) * delta = eta := by dsimp only [delta]; field_simp
    nlinarith
  let rho := delta / 4
  let sigma := min (1 / 2 : ℝ) (delta / (4 * (L + 1)))
  have jD : 0 < rho := div_pos hdelta (by norm_num)
  have hden : 0 < 4 * (L + 1) := by linarith
  have oO : 0 < sigma := lt_min (by norm_num) (div_pos hdelta hden)
  have dqv : sigma ≤ 1 / 2 := min_le_left _ _
  have ajC : 2 * rho + sigma * L ≤ delta := by
    have h := (le_div_iff₀ hden).mp
      (min_le_right (1 / 2 : ℝ) (delta / (4 * (L + 1))))
    change sigma * (4 * (L + 1)) ≤ delta at h
    dsimp only [rho]
    nlinarith
  have hinv : (2 * epsilon)⁻¹ ≤ epsilon⁻¹ := inv_anti₀ hepsilon (by linarith)
  have horder := Nat.floor_mono hinv
  have hdomain : Ioo (-(2 * epsilon)⁻¹) (2 * epsilon)⁻¹ ⊆
      Ioo (-epsilon⁻¹) epsilon⁻¹ := fun _ hz =>
    ⟨(neg_le_neg hinv).trans_lt hz.1, hz.2.trans_le hinv⟩
  refine ⟨rho, jD, sigma, oO, dqv, ?_⟩
  intro D hD B hB nQ beta aam
  have hDs : akJ (2 * epsilon) D :=
    hD.1.dT6 hepsilon (by linarith)
  have h8P : |beta| ≤ 2 := by
    have h := abs_le.mp (aam.trans dqv)
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  let T : abl := fun z v w => beta * B z v w
  have hT : akJ (2 * epsilon) T := hB.const_mul
  apply cmi D hD T hT
  intro z hz k hk a
  have hcenter : (0, z.2) ∈ (chartAt E₂ z.1).target ×ˢ
      Ioo (-(2 * epsilon)⁻¹) (2 * epsilon)⁻¹ := by
    refine ⟨?_, hz⟩
    simpa only [aVm] using
      (chartAt E₂ z.1).map_source (mem_chart_source E₂ z.1)
  have h := aUl 0 (mem_singleton 0) z.1 T D (2 * epsilon) hT hDs (0, z.2)
    ⟨mem_singleton 0, hz.1.le, hz.2.le⟩ hcenter delta hdelta.le
    (fun j hj i l => ?_) k hk a
  · simpa only [aVm] using h.trans cQ
  · have hnew := (hB z.1 i l).contDiffAt
      (((chartAt E₂ z.1).open_target.prod isOpen_Ioo).mem_nhds hcenter)
    have hold := (hDs z.1 i l).contDiffAt
      (((chartAt E₂ z.1).open_target.prod isOpen_Ioo).mem_nhds hcenter)
    have hw := jTc hnew hold beta 1 j
    simp only [one_mul] at hw
    apply hw.trans
    exact (add_le_add
      (mul_le_mul h8P (nQ z.1 z.2 hz j hj i l) (norm_nonneg _) (by norm_num))
      (mul_le_mul aam (biT D hD z.1 z.2 (hdomain hz) j (hj.trans horder) i l)
        (norm_nonneg _) oO.le)).trans ajC
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
universe u v
namespace PoincareMT.je
open nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
private noncomputable def fW3 (a b : Fin 3) :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ b)).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ a))
theorem xoi
    (m : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Type u) (X : Type v)
      [TopologicalSpace M] [TopologicalSpace X] [ChartedSpace E M] [ChartedSpace E X]
      [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ X]
      (g : RiemannianMetric 3 M) (N : d9 g)
      (h : RiemannianMetric 3 X) (psi : PartialDiffeomorph (𝓡 3) (𝓡 3) M X ∞),
      N.carrier ⊆ psi.source →
      ∀ (c : PartialDiffeomorph (𝓡 3) (𝓡 3) M E ∞)
        (q : aZ) (s : ℝ), s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      N.cO (q, s) ∈ c.source →
      let f := (c : M → E) ∘ N.bhF q s
      let B := fun y => N.scale⁻¹ ^ 2 •
        (h.c7 (psi ∘ c.symm) y - g.c7 c.symm y)
      (∀ j ≤ m + 1, ‖iteratedFDeriv ℝ j f 0‖ ≤ D) →
      ∀ rho : ℝ, 0 ≤ rho →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j B (f 0)‖ ≤ rho) →
      ∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (fun z v w => N.scale⁻¹ ^ 2 *
              oP h (psi ∘ N.cO) z v w)
              (chartAt E₂ q) y a b -
            vh (fun z v w => N.scale⁻¹ ^ 2 *
              oP g N.cO z v w)
              (chartAt E₂ q) y a b) (0, s)‖ ≤ C * rho := by
  obtain ⟨B0, hB0, hbound⟩ := xoj m hD
  let E0 : ℝ := ∑ ab : Fin 3 × Fin 3, ‖fW3 ab.1 ab.2‖
  let L0 : ℝ := max 1 ‖bTT‖
  let C0 : ℝ := E0 * B0 * L0 ^ m
  have hE0 : 0 ≤ E0 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL0 : 1 ≤ L0 := le_max_left _ _
  have hC0 : 0 ≤ C0 := mul_nonneg (mul_nonneg hE0 hB0)
    (pow_nonneg (zero_le_one.trans hL0) _)
  refine ⟨C0 + 1, by positivity, ?_⟩
  intro M X _ _ _ _ _ _ g N h psi hsource c q s hs hc f B aO6 rho jD bfW j hj a b
  have aW0 : N.bhF q s 0 = N.cO (q, s) :=
    congrArg N.cO (dT5 q s)
  have hf0 : f 0 = c (N.cO (q, s)) := congrArg c aW0
  have hf : ContDiffAt ℝ ∞ f 0 := contMDiffAt_iff_contDiffAt.mp
    ((c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds
      (aW0 ▸ hc))).comp 0
        (N.cnp q s (by simpa using hs)))
  have hfmem : f 0 ∈ c.target := hf0 ▸ c.map_source hc
  have hci := c.contMDiffOn_invFun.contMDiffAt (c.open_target.mem_nhds hfmem)
  have hinv : c.symm (f 0) = N.cO (q, s) :=
    (congrArg (fun y : E => c.symm y) hf0).trans (c.left_inv hc)
  have aad : ContMDiffAt (𝓡 3) (𝓡 3) ∞ psi (c.symm (f 0)) := by
    rw [hinv]
    exact psi.contMDiffOn_toFun.contMDiffAt
      (psi.open_source.mem_nhds (hsource (N.a4z hs)))
  have aHj : ContDiffAt ℝ ∞ B (f 0) :=
    ((h.aii (aad.comp _ hci)).sub
      (g.aii hci)).const_smul (N.scale⁻¹ ^ 2)
  let P := fun x => (B (f x)).bilinearComp (fderiv ℝ f x) (fderiv ℝ f x)
  have hP : ContDiffAt ℝ ∞ P 0 := hf.ewk aHj
  have b0y : ‖iteratedFDeriv ℝ j P 0‖ ≤ B0 * rho :=
    hbound f B 0 hf aHj aO6 rho jD bfW j hj
  let F0 : n6 → ℝ := fun y =>
    vh (fun z v w => N.scale⁻¹ ^ 2 *
        oP h (psi ∘ N.cO) z v w) (chartAt E₂ q) y a b -
      vh (fun z v w => N.scale⁻¹ ^ 2 *
        oP g N.cO z v w) (chartAt E₂ q) y a b
  have heq : (fun x : E => F0 (a4y x + (0, s)))
      =ᶠ[𝓝 (0 : E)] (fW3 a b) ∘ P := by
    exact xok N h psi hsource c q s hs hc a b
  have hscalar := (fW3 a b).contDiff.contDiffAt.comp 0 hP
  have hFE := hscalar.congr_of_eventuallyEq heq
  have hE : ‖fW3 a b‖ ≤ E0 :=
    Finset.single_le_sum (fun ab _ => norm_nonneg (fW3 ab.1 ab.2))
      (Finset.mem_univ (a, b))
  have cBT : ‖iteratedFDeriv ℝ j
      (fun x : E => F0 (a4y x + (0, s))) 0‖ ≤
        E0 * B0 * rho := by
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    calc
      _ ≤ ‖fW3 a b‖ * ‖iteratedFDeriv ℝ j P 0‖ :=
        (fW3 a b).norm_iteratedFDeriv_comp_left hP
          (by exact_mod_cast le_top)
      _ ≤ E0 * (B0 * rho) := mul_le_mul hE b0y (norm_nonneg _) hE0
      _ = _ := by ring
  have hlin : ‖bTT‖ ^ j ≤ L0 ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ hL0 hj)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j
        (fun x : E => F0 (a4y x + (0, s))) 0‖ *
          ‖bTT‖ ^ j :=
      fVf F0 s j (hFE.of_le (by exact_mod_cast le_top))
    _ ≤ (E0 * B0 * rho) * L0 ^ m :=
      mul_le_mul cBT hlin (pow_nonneg (norm_nonneg _) _) (by positivity)
    _ = C0 * rho := by dsimp only [C0]; ring
    _ ≤ (C0 + 1) * rho := mul_le_mul_of_nonneg_right (by linarith) jD
end PoincareMT.je
end
section
open Set Filter TopologicalSpace VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.je
open Poincare.Geometry.Manifold.ahV bY.Splitting
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} (D : aO g) (U : Opens M)
  {h : RiemannianMetric n U} (E : aO h)
  (d7 : ∀ (x : U) (v w : Qb (𝓡 n) x),
    h.inner x v w = g.inner x.val v w)
include d7 in
theorem lV9 (x : U) :
    E.aF x = D.aF x.val ∧
    (∀ v w z a, E.jW x v w z a = D.jW x.val v w z a) ∧
    (∀ v w, E.e4 x v w = D.e4 x.val v w) ∧
    bcv E x = bcv D x.val ∧
    at3 E x = at3 D x.val := by
  have hm (y : U) (_ : y ∈ (univ : Set U)) (v w : Qb (𝓡 n) y) :
      h.inner y v w = g.inner y.val
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) y v)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) y w) := by
    simpa only [bVA] using d7 y v w
  have hr (v w : Qb (𝓡 n) x) : E.e4 x v w = D.e4 x.val v w := by
    simpa only [bVA] using
      E.bgB D isOpen_univ contMDiff_subtype_val.contMDiffOn
        hm (mem_univ x) v w
  have hk : bcv E x = bcv D x.val := by
    ext v
    simp only [a9b, hr]
    rfl
  refine ⟨E.av9 D isOpen_univ
    contMDiff_subtype_val.contMDiffOn hm (mem_univ x), ?_, hr, hk, ?_⟩
  · intro v w z a
    simpa only [bVA] using
      E.bdj D isOpen_univ
        contMDiff_subtype_val.contMDiffOn hm (mem_univ x) v w z a
  · unfold at3
    rw [hk]
    rfl
omit [Qe (𝓡 n) ∞ M] in
theorem jS4
    (V : (x : M) → Qb (𝓡 n) x) (x : U) :
    mpullback (𝓡 n) (𝓡 n) (Subtype.val : U → M) V x = V x.val := by
  unfold mpullback
  rw [a6g]
  change (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).inverse (V x.val) = _
  rw [ContinuousLinearMap.inverse_id]
  rfl
include d7 in
theorem pFk
    (V : (x : M) → Qb (𝓡 n) x) (x : U)
    (hV : Qp (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% V) x.val)
    (v : Qb (𝓡 n) x) :
    E.connection (mpullback (𝓡 n) (𝓡 n) (Subtype.val : U → M) V) x v =
      D.connection V x.val v := by
  have hm : ∀ᶠ y : U in 𝓝 x, ∀ a b : Qb (𝓡 n) y,
      h.inner y a b = g.inner y.val
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) y a)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) y b) :=
    Eventually.of_forall fun y a b => by
      simpa only [bVA] using d7 y a b
  have hi : ∀ᶠ y : U in 𝓝 x,
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) y).IsInvertible :=
    Eventually.of_forall fun y => by
      rw [a6g]
      exact ⟨ContinuousLinearEquiv.refl ℝ (Qa ℝ (Fin n)), rfl⟩
  have he := E.bZP D
    contMDiff_subtype_val.contMDiffAt hi hm hV v
  rw [a6g] at he
  change E.connection (mpullback (𝓡 n) (𝓡 n) (Subtype.val : U → M) V) x v =
    (ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))).inverse
      (D.connection V x.val v) at he
  rw [ContinuousLinearMap.inverse_id] at he
  exact he
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal BigOperators
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xpN
    {M : Type*} [Qc M] [Qd E M]
    [Qe (𝓡 3) ∞ M] [T2Space M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hsec : ∀ x v w, aO.afl g x v w →
      D.oH x v w = 1)
    (x : M) (v : Qb (𝓡 3) x) : D.e4 x v v = 2 * g.inner x v v := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hunit (i) : g.inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    simp
  have hsum := b.sum_inner_mul_inner v v
  change (∑ i, g.inner x v (b i) * g.inner x (b i) v) = g.inner x v v at hsum
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := by simp [TangentSpace]
  calc
    D.e4 x v v = ∑ i, (g.inner x v v - g.inner x (b i) v * g.inner x v (b i)) := by
      change (∑ i, D.jW x v (b i) v (b i)) = _
      simp only [rH.jN5 D hsec, hunit, mul_one]
    _ = 3 * g.inner x v v - g.inner x v v := by
      rw [Finset.sum_sub_distrib]
      simp_rw [mul_comm (g.inner x (b _) v)]
      rw [hsum]
      simp [hdim]
    _ = 2 * g.inner x v v := by ring
theorem xpO
    {M : Type*} [Qc M] [Qd E M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon)
    (p x : N.model.carrier) :
    N.afY.edist p x ≤ ENNReal.ofReal (Real.sqrt 15) := by
  let : CompactSpace N.model.carrier := ⟨N.bSX⟩
  let : Qo N.model.carrier := ⟨N.ctt.isPreconnected⟩
  have m5 (y : N.model.carrier) (v : Qb (𝓡 3) y) :
      2 * N.afY.inner y v v ≤ N.aCP.e4 y v v :=
    (xpN N.aCP N.bPl y v).ge
  have hd := N.afY.jnu N.aCP
    N.afY.lO4 (by norm_num : (0 : ℝ) < 2) m5 p x
  norm_num at hd ⊢
  exact hd
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
universe u
namespace PoincareMT.alE.bnc
variable {F : kW.{u}} (W : al9 F)
theorem jXi :
    ∃ A : Set (c3g W), A.Countable ∧
      ∀ t ∈ W.interval, t ∉ F.lG → ∀ x : (slice W t).carrier,
        ∃ a ∈ A, ∃ ht : t ∈ a.box.interval,
          ∃ y : a.box.carrier.carrier, a.box.forward t ht y = x := by
  let U (a : c3g W) : Set W.interval :=
    Subtype.val ⁻¹' Ioo a.left a.right
  have hU : ∀ a, IsOpen (U a) := fun _ => isOpen_Ioo.preimage continuous_subtype_val
  have hcover : {t : W.interval | t.val ∉ F.lG} ⊆ ⋃ a, U a := by
    intro t ht
    obtain ⟨a, ha⟩ := ybh W t.property ht
    exact mem_iUnion.mpr ⟨a, ha.2⟩
  obtain ⟨A, hA, ybi⟩ :=
    (HereditarilyLindelofSpace.isLindelof
      {t : W.interval | t.val ∉ F.lG}).elim_countable_subcover U hU hcover
  refine ⟨A, hA, ?_⟩
  intro t ht l7 x
  obtain ⟨a, ha, hta⟩ := mem_iUnion₂.mp (ybi (show (⟨t, ht⟩ : W.interval) ∈
    {s : W.interval | s.val ∉ F.lG} from l7))
  have cTK : t ∈ a.box.interval := ⟨ht, hta⟩
  obtain ⟨y, hy⟩ := a.pVJ t cTK x
  exact ⟨a, ha, cTK, y, hy⟩
end PoincareMT.alE.bnc
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
private theorem lMv {S : l5.{u}}
    {g h : RiemannianMetric 3 S.carrier}
    (he : ∀ x v w, g.inner x v w = h.inner x v w) : g = h := by
  have hi : g.inner = h.inner := by
    funext x
    ext v w
    exact he x v w
  cases g
  cases h
  congr
theorem az4.aPW
    {S : ℝ → l5.{u}}
    {g : ∀ t, RiemannianMetric 3 (S t).carrier} {a b : ℝ}
    (A : az4 S g a b) : A.flow.metric a = g a := by
  apply lMv
  intro x v w
  have hid : (⇑(A.identify ⟨a, le_rfl, A.ordered.le⟩)) = id :=
    funext A.bqI
  have hpair := congrArg (fun f : (S a).carrier → (S a).carrier =>
    (g a).inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
      (mfderiv (𝓡 3) (𝓡 3) f x w)) hid
  simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] at hpair
  have he := A.amg ⟨a, le_rfl, A.ordered.le⟩ x v w
  exact he.symm.trans hpair
namespace alE.bnc.dVg
variable {F : kW.{u}} {W : al9 F} {T : ℝ}
    {hT : T ∈ F.lG} {hTW : T ∈ W.interval}
    [Nonempty (F.slice T).carrier] (A : dVg W hT hTW)
theorem yaz (hr : A.right ∈ W.interval) :
    ∃ H : bY 3 (brq.carrier hT).carrier A.interval,
      EqOn (F.event T hT).gJI.metric H.metric (A.interval ∩ Iio T) ∧
      EqOn ((F.event T hT).iAi (A.fZI hr).flow).metric H.metric
        (A.interval ∩ Ici T) := by
  let B := A.fZI hr
  let G : bY 3 (F.slice T).carrier (Ico T A.right) :=
    Poincare.Geometry.bY.ad8.asr B.flow Ico_subset_Icc_self
      ordConnected_Ico
      ⟨T, ⟨le_rfl, A.dVh⟩, (T + A.right) / 2,
        ⟨by linarith [A.dVh], by linarith [A.dVh]⟩,
        by linarith [A.dVh]⟩
  have hG : G.metric T = F.metric T := B.aPW
  obtain ⟨H, hpre, hpost⟩ := (F.event T hT).pVw A.dVh G hG
  have hsub : A.interval ⊆ Ico (F.event T hT).kQ A.right := by
    intro t ht
    exact ⟨(A.l7d.trans ht.2.1).le, ht.2.2⟩
  refine ⟨Poincare.Geometry.bY.ad8.asr H hsub
    A.aJd A.cAw, ?_, ?_⟩
  · intro t ht
    exact hpre (A.eV9 ht)
  · intro t ht
    exact hpost ⟨ht.2, ht.1.2.2⟩
theorem yaA
    (L : a6O 3 (F.slice T).carrier)
    (yP : ∀ t ∈ W.interval, t ≤ T) :
    ∃ H : bY 3 (brq.carrier hT).carrier A.interval,
      EqOn (F.event T hT).gJI.metric H.metric (A.interval ∩ Iio T) ∧
      ∀ (x : (brq.carrier hT).carrier) (v w : Qb (𝓡 3) x),
        (H.metric T).inner x v w =
          (F.metric T).inner ((F.event T hT).abT.dd2 x)
            (mfderiv (𝓡 3) (𝓡 3) (F.event T hT).abT.dd2 x v)
            (mfderiv (𝓡 3) (𝓡 3) (F.event T hT).abT.dd2 x w) := by
  obtain ⟨d, hd, G₀, hG₀⟩ := L.1 (F.metric T)
  let G : bY 3 (F.slice T).carrier (Ico T (T + d)) :=
    G₀.translate (-T)
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      ordConnected_Ico
      ⟨T, ⟨le_rfl, by linarith⟩, T + d / 2,
        ⟨by linarith, by linarith⟩, by linarith⟩
  have hG : G.metric T = F.metric T := by
    change G₀.metric (T + -T) = F.metric T
    simpa only [add_neg_cancel] using hG₀
  obtain ⟨H, hpre, hpost⟩ := (F.event T hT).pVw (by linarith : T < T + d) G hG
  have hsub : A.interval ⊆ Ico (F.event T hT).kQ (T + d) := by
    intro t ht
    exact ⟨(A.l7d.trans ht.2.1).le, lt_of_le_of_lt (yP t ht.1) (by linarith)⟩
  refine ⟨Poincare.Geometry.bY.ad8.asr H hsub
    A.aJd A.cAw, ?_, ?_⟩
  · intro t ht
    exact hpre (A.eV9 ht)
  · intro x v w
    change (H.metric T).inner x v w = _
    rw [← hpost (show T ∈ Ico T (T + d) from ⟨le_rfl, by linarith⟩)]
    change (G.metric T).inner ((F.event T hT).abT.dd2 x) _ _ = _
    rw [hG]
    rfl
end alE.bnc.dVg
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qg M] [Qm M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem pWl (Q : arM H)
    (K : aRs Q.extension) (e : av6 K) (q : ℝ)
    (nW : ∃ x ∈ K.component, Q.arD x ≤ q) :
    ∃ (n : ℕ) (X : Set (Q.extension.extended.slice T).carrier),
      IsClosed X ∧ IsConnected X ∧ X ⊆ K.component ∧
      Subtype.val '' e.tail n ⊆ X ∧ ¬ Qi X ∧
      (∀ x ∈ X, q ≤ Q.arD x) ∧
      (∃ x ∈ X, Q.arD x = q) ∧ Qi (frontier X) ∧
      ∀ x ∈ frontier X, Q.arD x = q := by
  by_cases hstrict : ∃ x ∈ K.component, Q.arD x < q
  · exact Q.jXw K e q hstrict
  · let : Qz (Q.extension.extended.slice T).carrier :=
      ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) _
    have hclosed : IsClosed K.component := K.arX ▸ isClosed_connectedComponent
    have hopen : IsOpen K.component := K.arX ▸ isOpen_connectedComponent
    have cW : frontier K.component = ∅ := (show IsClopen K.component from ⟨hclosed, hopen⟩).frontier_eq
    have hbound : ∀ x ∈ K.component, q ≤ Q.arD x :=
      fun x hx => le_of_not_gt (fun h => hstrict ⟨x, hx, h⟩)
    obtain ⟨x, hx, nW⟩ := nW
    refine ⟨0, K.component, hclosed, K.arX ▸ isConnected_connectedComponent,
      subset_rfl, ?_, e.l7l, hbound,
      ⟨x, hx, le_antisymm nW (hbound x hx)⟩, ?_, ?_⟩
    · rintro y ⟨z, _, rfl⟩
      exact z.property
    · rw [cW]
      exact isCompact_empty
    · intro y hy
      rw [cW] at hy
      exact hy.elim
end PoincareMT.arM
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qg M] [Qm M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} (D : aO g) (rho : ℝ)
theorem boZ.ybO :
    {x | D.aF x ≤ rho⁻¹ ^ 2} ⊆ boZ D rho :=
  fun x hx => ⟨x, hx, mem_connectedComponent⟩
theorem boZ.l7n {x : M}
    (hx : x ∈ boZ D rho) :
    connectedComponent x ⊆ boZ D rho := by
  obtain ⟨y, hy, hxy⟩ := hx
  intro z hz
  exact ⟨y, hy, (connectedComponent_eq hxy).symm ▸ hz⟩
theorem boZ.isClopen :
    IsClopen (boZ D rho) := by
  let : Qz M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) M
  have hopen : IsOpen (boZ D rho) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      (boZ.l7n D rho hx)
  refine ⟨isOpen_compl_iff.mp ?_, hopen⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  apply Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
  intro y hy aMC
  apply hx
  apply boZ.l7n D rho aMC
  rw [← connectedComponent_eq hy]
  exact mem_connectedComponent
theorem boZ.ybP
    (hcompact : Qi {x | D.aF x ≤ rho⁻¹ ^ 2}) :
    ∃ points : Finset M,
      (∀ x ∈ points, D.aF x ≤ rho⁻¹ ^ 2) ∧
      boZ D rho = ⋃ x ∈ points, connectedComponent x := by
  classical
  let : Qz M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) M
  obtain ⟨s, hs, hcover⟩ := alE.Terminal.ybD
    {x | D.aF x ≤ rho⁻¹ ^ 2} hcompact
  refine ⟨s, fun x hx => hs hx, ?_⟩
  apply Subset.antisymm
  · rintro x ⟨y, hy, hxy⟩
    obtain ⟨z, hzs, hyz⟩ := hcover y hy
    exact mem_iUnion₂.mpr ⟨z, hzs, hyz ▸ hxy⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    exact ⟨y, hs hy, hxy⟩
end PoincareMT
namespace PoincareMT.arM
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qg M] [Qm M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
theorem ybQ (Q : arM H) (rho : ℝ) :
    ∃ points : Finset (Q.extension.extended.slice T).carrier,
      (∀ x ∈ points, Q.arD x ≤ rho⁻¹ ^ 2) ∧
      boZ (Q.extension.extended.connection T) rho =
        ⋃ x ∈ points, connectedComponent x := by
  have h := boZ.ybP
    (Q.extension.extended.connection T) rho (Q.gIT (rho⁻¹ ^ 2))
  simpa only [Q.bcI] using h
end PoincareMT.arM
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology BigOperators
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT.d9
local instance : Bundle.RiemannianBundle
    (aiK : e8 → Type _) :=
  ⟨a6J.toRiemannianMetric⟩
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qg M] [Qm M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem l77
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {k : ℕ} (hk : k ≤ ⌊N.epsilon⁻¹⌋₊) (a : Fin (2 + k) → Fin 3) :
    (abt 0
      (chartAt (Qa ℝ (Fin 2)) q) N.azh k (0, s) a) ^ 2 ≤
        (2 : ℝ) ^ (2 + k) * N.epsilon ^ 2 := by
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
    exact dRn q _ i j
  have hnorm := N.jBN (z := (q, s)) hs hk
  have ate :
      (∑ u : Fin (2 + k) → Fin 3, ∑ v : Fin (2 + k) → Fin 3,
        (∏ i, (Matrix.of (fun j l => inner ℝ (b j) (b l)))⁻¹ (u i) (v i)) *
          c00 T b (fun i => b (u i)) *
            c00 T b (fun i => b (v i))) ≤ N.epsilon ^ 2 := by
    rw [a99]
    simpa only [dRo, akP, T]
      using hnorm.le
  have h := fgM
    (c00 T b) b N.epsilon_pos.le ate (fun i => b (a i))
  simp only [dRo] at h
  have hb (i : Fin 3) : ‖b i‖ ^ 2 ≤ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [b]
    rw [cgj]
    change a6J.inner _ _ _ ≤ _
    rw [dRn, bS4,
      aLa]
    fin_cases i <;> norm_num [oK]
  have hprod : (∏ i : Fin (2 + k), ‖b (a i)‖) ^ 2 ≤ (2 : ℝ) ^ (2 + k) := by
    rw [← Finset.prod_pow]
    calc
      _ ≤ ∏ _i : Fin (2 + k), (2 : ℝ) :=
        Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun i _ => hb (a i))
      _ = _ := by simp
  have hsq := mul_self_le_mul_self (abs_nonneg (T a)) h
  have hfinal : T a ^ 2 ≤ (2 : ℝ) ^ (2 + k) * N.epsilon ^ 2 := by
    have cOF := mul_le_mul_of_nonneg_left hprod (sq_nonneg N.epsilon)
    nlinarith only [hsq, cOF, sq_abs (T a)]
  simpa only [T, aLa] using hfinal
theorem pW1
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a : Fin 2 → Fin 3) :
    |abt 0 (chartAt (Qa ℝ (Fin 2)) q)
      N.azh 0 (0, s) a| ≤ 2 * N.epsilon := by
  have h := N.l77 q hs (Nat.zero_le _) a
  norm_num only [Nat.add_zero, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) N.epsilon_pos.le)).mp (by
    rw [sq_abs]
    nlinarith only [h])
theorem ydP
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a : Fin 3 → Fin 3) :
    |abt 0 (chartAt (Qa ℝ (Fin 2)) q)
      N.azh 1 (0, s) a| ≤ 3 * N.epsilon := by
  have h := N.l77 q hs
    (Nat.le_trans (by decide : 1 ≤ 2) N.fkh) a
  norm_num only [show (2 : ℝ) ^ (2 + 1) = 8 by norm_num] at h
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) N.epsilon_pos.le)).mp (by
    rw [sq_abs]
    nlinarith only [h, sq_nonneg N.epsilon])
theorem ydR
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a : Fin 4 → Fin 3) :
    |abt 0 (chartAt (Qa ℝ (Fin 2)) q)
      N.azh 2 (0, s) a| ≤ 4 * N.epsilon := by
  have h := N.l77 q hs
    N.fkh a
  norm_num only [show (2 : ℝ) ^ (2 + 2) = 16 by norm_num] at h
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) N.epsilon_pos.le)).mp (by
    rw [sq_abs]
    nlinarith only [h])
end PoincareMT.d9
end
end
section
noncomputable section
set_option maxRecDepth 3000
open Set
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT
private theorem ydE (p v : n6) :
    fderiv ℝ (fun z : n6 => 32 / (‖z.1‖ ^ 2 + 4) ^ 2) p v =
      -128 * inner ℝ p.1 v.1 / (‖p.1‖ ^ 2 + 4) ^ 3 := by
  have hpos : 0 < ‖p.1‖ ^ 2 + 4 := by positivity
  have o9 := (hasDerivAt_const (‖p.1‖ ^ 2) (32 : ℝ)).div
    (((hasDerivAt_id (‖p.1‖ ^ 2)).add_const (4 : ℝ)).pow 2)
      (pow_ne_zero _ hpos.ne')
  have h := o9.comp_hasFDerivAt p
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.norm_sq
  have heq := congrArg (fun L => L v) h.fderiv
  simp only [Function.comp_def, Pi.div_apply, Pi.pow_apply, id_eq, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', innerSL_apply_apply,
    smul_eq_mul] at heq
  rw [heq]
  field_simp
  ring
private theorem pWX (q : aZ) (p v : n6)
    (a b : Fin 3) :
    fderiv ℝ (fun z => ab6 0
      (chartAt (Qa ℝ (Fin 2)) q) z a b) p v =
      (-128 * inner ℝ p.1 v.1 / (‖p.1‖ ^ 2 + 4) ^ 3) *
        inner ℝ (oK a).1 (oK b).1 := by
  have xg : Ql ℝ
      (fun z : n6 => 32 / (‖z.1‖ ^ 2 + 4) ^ 2) p := by
    have o9 : Ql ℝ (fun x : ℝ => 32 / (x + 4) ^ 2) (‖p.1‖ ^ 2) := by
      fun_prop (disch := positivity)
    have hinner : Ql ℝ (fun z : n6 => ‖z.1‖ ^ 2) p :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).differentiableAt.norm_sq
        (𝕜 := ℝ)
    exact o9.comp (f := fun z : n6 => ‖z.1‖ ^ 2)
      (g := fun x : ℝ => 32 / (x + 4) ^ 2) p hinner
  have heq : (fun z => ab6 0
      (chartAt (Qa ℝ (Fin 2)) q) z a b) =
      fun z => (32 / (‖z.1‖ ^ 2 + 4) ^ 2) *
        inner ℝ (oK a).1 (oK b).1 +
        (oK a).2 * (oK b).2 := by
    funext z
    rw [bS4]
    ring
  rw [heq, fderiv_add_const, fderiv_mul_const xg, smul_apply,
    ydE]
  simp only [smul_eq_mul]
  ring
theorem ydC (q : aZ) (s : ℝ)
    (u v : n6) (a b : Fin 3) :
    fderiv ℝ (fderiv ℝ (fun p => ab6 0
      (chartAt (Qa ℝ (Fin 2)) q) p a b)) (0, s) u v =
      -2 * inner ℝ u.1 v.1 *
        inner ℝ (oK a).1 (oK b).1 := by
  let L : n6 →L[ℝ] ℝ :=
    (innerSL ℝ v.1).comp
      (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ)
  have hL (p : n6) : L p = inner ℝ p.1 v.1 := by
    change inner ℝ v.1 p.1 = _
    exact real_inner_comm _ _
  have xg : Ql ℝ
      (fun p : n6 => -128 / (‖p.1‖ ^ 2 + 4) ^ 3) (0, s) := by
    have o9 : Ql ℝ (fun x : ℝ => -128 / (x + 4) ^ 3)
        (‖(0 : Qa ℝ (Fin 2))‖ ^ 2) := by
      fun_prop (disch := norm_num)
    have hinner : Ql ℝ (fun z : n6 => ‖z.1‖ ^ 2)
        (0, s) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).differentiableAt.norm_sq
        (𝕜 := ℝ)
    exact o9.comp (f := fun z : n6 => ‖z.1‖ ^ 2)
      (g := fun x : ℝ => -128 / (x + 4) ^ 3) (0, s) hinner
  have heq : (fun p => fderiv ℝ (fun z => ab6 0
      (chartAt (Qa ℝ (Fin 2)) q) z a b) p v) =
      fun p => ((-128 / (‖p.1‖ ^ 2 + 4) ^ 3) * L p) *
        inner ℝ (oK a).1 (oK b).1 := by
    funext p
    rw [pWX, hL]
    ring
  have hd := (a22 0 q a b).contDiffAt (x := (0, s)) |>.fderiv_right
    (m := ∞) (by simp)
  have bdo := fderiv_clm_apply (hd.differentiableAt (by simp))
    (differentiableAt_const v)
  have hcomp := congrArg (fun f : n6 → ℝ => fderiv ℝ f (0, s) u) heq
  rw [bdo] at hcomp
  rw [((xg.hasFDerivAt.fun_mul L.hasFDerivAt).mul_const
    (inner ℝ (oK a).1
      (oK b).1)).fderiv] at hcomp
  simp only [ContinuousLinearMap.flip_apply, fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, add_apply, smul_apply, smul_eq_mul,
    hL, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, inner_zero_left,
    zero_smul, zero_mul, zero_apply, add_zero] at hcomp
  norm_num at hcomp
  rw [hcomp]
  ring
theorem ydF (q : aZ)
    (p : n6) (a b d : Fin 3) :
    akc 0 (chartAt (Qa ℝ (Fin 2)) q) p a b d =
      (-2 / (‖p.1‖ ^ 2 + 4)) *
        (inner ℝ (oK a).1 (oK d).1 *
            inner ℝ p.1 (oK b).1 +
          inner ℝ (oK a).1 (oK b).1 *
            inner ℝ p.1 (oK d).1 -
          inner ℝ (oK b).1 (oK d).1 *
            inner ℝ p.1 (oK a).1) := by
  have hpos : 0 < ‖p.1‖ ^ 2 + 4 := by positivity
  have a99 : ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p =
      Matrix.diagonal (fun i : Fin 3 => if i = 2 then 1 else
        32 / (‖p.1‖ ^ 2 + 4) ^ 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [bS4, Matrix.diagonal,
        oK, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left, PiLp.single_apply, Fin.ext_iff] <;> ring
  have hinv : (ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p)⁻¹ =
      Matrix.diagonal (fun i : Fin 3 => if i = 2 then 1 else
        (‖p.1‖ ^ 2 + 4) ^ 2 / 32) := by
    apply Matrix.inv_eq_left_inv
    rw [a99, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.diagonal, Fin.ext_iff] <;> field_simp
  simp only [akc, hinv, pWX]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    norm_num [Fin.ext_iff,
      oK, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, PiLp.single_apply] <;>
    field_simp <;> ring
theorem ydG
    (q : aZ) (s : ℝ) (a b d i : Fin 3) :
    fderiv ℝ (fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q) p a b d) (0, s)
      (oK i) =
      (-1 / 2 : ℝ) *
        (inner ℝ (oK a).1 (oK d).1 *
            inner ℝ (oK i).1 (oK b).1 +
          inner ℝ (oK a).1 (oK b).1 *
            inner ℝ (oK i).1 (oK d).1 -
          inner ℝ (oK b).1 (oK d).1 *
            inner ℝ (oK i).1 (oK a).1) := by
  let L (j : Fin 3) : n6 →L[ℝ] ℝ :=
    (innerSL ℝ (oK j).1).comp
      (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ)
  have hL (j : Fin 3) (p : n6) :
      L j p = inner ℝ p.1 (oK j).1 := by
    change inner ℝ (oK j).1 p.1 = _
    exact real_inner_comm _ _
  let V :=
    inner ℝ (oK a).1 (oK d).1 • L b +
      inner ℝ (oK a).1 (oK b).1 • L d -
      inner ℝ (oK b).1 (oK d).1 • L a
  have xg : Ql ℝ
      (fun p : n6 => -2 / (‖p.1‖ ^ 2 + 4)) (0, s) := by
    have o9 : Ql ℝ (fun x : ℝ => -2 / (x + 4))
        (‖(0 : Qa ℝ (Fin 2))‖ ^ 2) := by
      fun_prop (disch := norm_num)
    have hinner : Ql ℝ (fun z : n6 => ‖z.1‖ ^ 2)
        (0, s) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).differentiableAt.norm_sq
        (𝕜 := ℝ)
    exact o9.comp (f := fun z : n6 => ‖z.1‖ ^ 2)
      (g := fun x : ℝ => -2 / (x + 4)) (0, s) hinner
  have heq : (fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q) p a b d) =
      fun p => (-2 / (‖p.1‖ ^ 2 + 4)) * V p := by
    funext p
    rw [ydF]
    simp only [V, sub_apply, add_apply, smul_apply, smul_eq_mul, hL]
  rw [heq]
  have hd := (xg.hasFDerivAt.fun_mul V.hasFDerivAt).fderiv
  rw [hd]
  simp only [add_apply, smul_apply, smul_eq_mul,
    V, hL, sub_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_add, inner_zero_left, mul_zero, add_zero, sub_zero, zero_mul]
  norm_num
theorem ydH
    (q : aZ) (s : ℝ) (b d i : Fin 3) :
    (∑ a : Fin 3, |fderiv ℝ (fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q) p a b d) (0, s)
      (oK i)|) ≤ 1 / 2 := by
  simp only [ydG]
  fin_cases b <;> fin_cases d <;> fin_cases i <;>
    norm_num [Fin.sum_univ_succ, oK, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, PiLp.single_apply]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qg M] [Qm M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem ybT (Q : arM H)
    (cap : nJ (Q.extension.extended.metric T))
    {X : Set (Q.extension.extended.slice T).carrier}
    (hclosed : IsClosed X) (hsub : X ⊆ cap.carrier) : Qi X := by
  by_cases hX : X.Nonempty
  · obtain ⟨x, hx⟩ := hX
    obtain ⟨bound, hbound, hratio⟩ := cap.aKj
    apply (Q.gIT (bound * cap.connection.aF x)).of_isClosed_subset
      hclosed
    intro y hy
    change (Q.extension.extended.connection T).aF y ≤
      bound * cap.connection.aF x
    rw [← cap.connection.aMm (Q.extension.extended.connection T) y]
    exact hratio x (hsub hx) y (hsub hy)
  · simpa only [Set.not_nonempty_iff_eq_empty.mp hX] using isCompact_empty
theorem ybU (Q : arM H)
    (C : avV (Q.extension.extended.metric T))
    (R : cIv (Q.extension.extended.metric T) C)
    (hclosed : IsClosed C.X) (amp : ¬ Qi C.X) :
    (∃ iG : auu (Q.extension.extended.metric T) C.X,
      iG.epsilon = C.epsilon) ∨
    ∃ capped : aKh (Q.extension.extended.metric T),
      C.X ⊆ capped.carrier ∧ capped.cap.epsilon = C.epsilon ∧
      capped.iG.epsilon = C.epsilon ∧ capped.cap.aan ≤ C.aan := by
  rcases R with ⟨R, hR⟩
  cases R with
  | cRN kind as9 azi component hunion an4 =>
      exact (amp (component.compact.of_isClosed_subset hclosed an4)).elim
  | cRO certificate kind component an4 =>
      exact (amp (certificate.compact.of_isClosed_subset hclosed an4)).elim
  | dCc cap an4 =>
      exact (amp (Q.ybT cap hclosed an4)).elim
  | dRQ certificate an4 =>
      exact Or.inr ⟨certificate, an4, hR.1, hR.2.1, hR.2.2.1⟩
  | iG iG => exact Or.inl ⟨iG, hR⟩
  | fibration fibration =>
      exact (amp (fibration.compact.of_isClosed_subset hclosed
        fibration.aCA)).elim
end PoincareMT.arM
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aGO
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qg M] [Qm M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
  (K : aIR N.limit.extension (F.parameters.delta T))
theorem gJ8 (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0) :
    T + s / (K.scale⁻¹ ^ 2) ∈ G.interval := by
  have hm := N.limit.extension.eVy
    (K.alC.fY8 ⟨K.center⟩ s ⟨hs.1, hs.2.le⟩)
  exact hm.resolve_right (by
    have hh := div_neg_of_neg_of_pos hs.2 K.alC.iO
    simp only [mem_singleton_iff]
    linarith)
def pYj : abI G
    (N.limit.extension.extended.slice T) T (K.scale⁻¹ ^ 2) (Ioo (-1 : ℝ) 0) K.carrier :=
  N.limit.extension.fZ7
    (K.alC.pYi (show Ioo (-1 : ℝ) 0 ⊆ Ioc (-1 : ℝ) 0 from
      fun _ hs => ⟨hs.1, hs.2.le⟩)) (gJ8 K)
def foL : rJ F (N.limit.extension.extended.slice T)
    T (K.scale⁻¹ ^ 2) (Ioo (-1 : ℝ) 0) K.carrier :=
  B.history.toSurgeryOpenCylinder I.akS.cvl
    (Subset.antisymm H.dFp H.dFq)
    (pYj K) ordConnected_Ioo isOpen_Ioo (gJ8 K)
theorem yhn (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0)
    (x : (N.limit.extension.extended.slice T).carrier) :
    (B.foL K).forward s hs x =
      B.history.forward (T + s / (K.scale⁻¹ ^ 2)) (gJ8 K s hs)
        (N.limit.extension.inverse _ (gJ8 K s hs)
          (K.alC.forward s ⟨hs.1, hs.2.le⟩ x)) := rfl
theorem yhj (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0)
    (x : (N.limit.extension.extended.slice T).carrier) (hx : x ∈ K.carrier)
    (v w : Qb (𝓡 3) x) :
    (B.foL K).abL s hs x v w =
      K.alC.abL s ⟨hs.1, hs.2.le⟩ x v w := by
  exact (B.history.toSurgeryOpenCylinder_pullbackInner I.akS.cvl
    (Subset.antisymm H.dFp H.dFq)
    (pYj K) ordConnected_Ioo isOpen_Ioo (gJ8 K)
    K.rO s hs x hx v w).trans
      (N.limit.extension.yho _ (gJ8 K)
        K.rO s hs x hx v w)
theorem yhp (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0)
    (ht : T + s / (K.scale⁻¹ ^ 2) ∈ Ico H.reference.kQ T)
    (x : (N.limit.extension.extended.slice T).carrier) (hx : x ∈ K.carrier) :
    (B.foL K).forward s hs x =
      (B.aL3 ⟨T + s / (K.scale⁻¹ ^ 2), ht⟩).symm (N.limit.bek x) := by
  rw [B.yhn,
    N.limit.yhf K x hx s hs ht]
  exact B.pU4 ⟨T + s / (K.scale⁻¹ ^ 2), ht⟩ (N.limit.bek x)
theorem yhq (sigma : Ico H.reference.kQ T)
    (t : Ico sigma.val T) (x : M) :
    (B.aL3
      ⟨t.val, sigma.property.1.trans t.property.1, t.property.2⟩).symm x =
      I.akS.bX2
        ⟨sigma.val, B.cvk.le.trans sigma.property.1, sigma.property.2⟩ t
        ((B.aL3 sigma).symm x) := by
  let r : Ico I.akS.start T :=
    ⟨sigma.val, B.cvk.le.trans sigma.property.1, sigma.property.2⟩
  let y := (I.akS.identify r).symm ((B.aL3 sigma).symm x)
  have hs := B.edl sigma y
  have ht := B.edl
    ⟨t.val, sigma.property.1.trans t.property.1, t.property.2⟩ y
  have hs' : B.bhE y = x := by
    simpa only [y, r, Diffeomorph.apply_symm_apply] using hs
  apply (B.aL3
    ⟨t.val, sigma.property.1.trans t.property.1, t.property.2⟩).injective
  exact ((B.aL3
    ⟨t.val, sigma.property.1.trans t.property.1, t.property.2⟩).apply_symm_apply x).trans
      (hs'.symm.trans ht)
theorem yhl (sigma : Ico H.reference.kQ T)
    (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0)
    (ht : T + s / (K.scale⁻¹ ^ 2) ∈ Ico sigma.val T)
    (x : (N.limit.extension.extended.slice T).carrier) (hx : x ∈ K.carrier) :
    (B.foL K).forward s hs x =
      I.akS.bX2
        ⟨sigma.val, B.cvk.le.trans sigma.property.1, sigma.property.2⟩
        ⟨T + s / (K.scale⁻¹ ^ 2), ht⟩
        ((B.aL3 sigma).symm (N.limit.bek x)) :=
  (B.yhp K s hs ⟨sigma.property.1.trans ht.1, ht.2⟩ x hx).trans
    (B.yhq sigma ⟨_, ht⟩ _)
end PoincareMT.aGO
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.cKj
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
  (V : aTG F.parameters F.slice F.metric T)
  (hV : ∀ a b hab hJ hfree, ∀ s t : ℝ, ∀ hs : s ∈ Icc a b, ∀ ht : t ∈ Icc a b,
    ∀ hs' : s ∈ Ico V.kQ T, ∀ ht' : t ∈ Ico V.kQ T, ∀ x,
      (F.am3 a b hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
        (V.abr ⟨s, hs'⟩ x) = V.abr ⟨t, ht'⟩ x)
def extension : aC8 F where
  extended := flow I V hV
  bhC := fun _ ht => ⟨F.ao7 ht, ENNReal.ofReal_lt_top⟩
  alW := rfl
  aZ0 := rfl
  a1T := rfl
  identify := fun t ht => ajG.bel F T (ba5 (F.slice 0))
    (bcB (F.metric 0) T) t (I.azJ ▸ ht).2
  amg := fun t ht x v w => ajG.jXs F T
    (ba5 (F.slice 0)) (bcB (F.metric 0) T) t
      (I.azJ ▸ ht).2 x v w
  bXF := by
    intro t ht
    change t ∈ insert T F.lG ↔ t ∈ F.lG
    simp only [mem_insert_iff, (I.azJ ▸ ht).2.ne, false_or]
  eaU := by
    intro a b hab hJ hfree hJ' aGM s t x
    exact ajG.fZN F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) I.azJ hab hJ' aGM
        (I.azJ ▸ hJ ⟨hab.le, le_rfl⟩).2 hJ hfree s t x
  dcH := by
    intro U hU _hne _hne' hU'
    rfl
  evS := by
    intro U hU hU' _hne _hne'
    exact ajG.pXn F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) U hU (I.azJ ▸ F.aiI hU).2
  eaV := by
    intro U hU hU' _hne _hne' t ht ht'
    have hUT : U < T := (I.azJ ▸ F.aiI hU).2
    refine (Set.image_congr (fun x _ => ?_)).trans
      (ajG.jXS F T (ba5 (F.slice 0))
        (bcB (F.metric 0) T) U hU hUT)
    exact ajG.jXU F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) U hU hUT t x
  eaW := by
    intro U hU hU' _hne _hne' t ht ht' x _hx
    have hUT : U < T := (I.azJ ▸ F.aiI hU).2
    exact (ajG.pXo F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) U hU hUT x).symm.trans
        (congrArg (ajG.cnZ F T (ba5 (F.slice 0))
          (bcB (F.metric 0) T) U hU hUT).abT.map
            (ajG.jXU F T (ba5 (F.slice 0))
              (bcB (F.metric 0) T) U hU hUT t x).symm)
  eTh := by
    intro U hU _he _he' _hU'
    obtain ⟨x⟩ := I.b2v U (F.aiI hU)
    exact isEmptyElim x
theorem l8j : fUc (extension I V hV) := by
  constructor
  · intro U hU _hne _hne' hU'
    exact ajG.pXp F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) U hU (I.azJ ▸ F.aiI hU).2
  · intro U hU _he _he' _hU'
    obtain ⟨x⟩ := I.b2v U (F.aiI hU)
    exact isEmptyElim x
end PoincareMT.alE.cKj
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
include hd in
theorem pXC : Pairwise (fun i j =>
    Disjoint ((R i).cn0 U hU).source ((R j).cn0 U hU).source) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rw [(R i).fZ3] at hxi
  rw [(R j).fZ3] at hxj
  exact Set.disjoint_left.mp (hd hij) hxi hxj
def cvm : Poincare.Gluing.avO
    (Piece U (fun i => (R i).output.carrier)) :=
  overlaps (fun i => (R i).cn0 U hU) (pXC I R U hU hd)
theorem gJY (i j : Option ι) :
    Qf (𝓡 3) (𝓡 3) ∞ ((cvm I R U hU hd).transition i j)
      ((cvm I R U hU hd).transition i j).source :=
  yfe _ _ (fun i => (R i).pXD U hU)
    (fun i => (R i).pXE U hU) i j
include hc in
theorem gJZ (i j : Option ι) :
    IsClosed {p : Piece U (fun i => (R i).output.carrier) i ×
        Piece U (fun i => (R i).output.carrier) j |
      (cvm I R U hU hd).Rel ⟨i, p.1⟩ ⟨j, p.2⟩} :=
  yff _ _ (fun i => (R i).yfg U hU (hc i)) i j
def iAM := l8w (S.cKh U g) (fun i => (R i).metric)
theorem l8x (i j : Option ι)
    (x : Piece U (fun i => (R i).output.carrier) i)
    (hx : x ∈ ((cvm I R U hU hd).transition i j).source)
    (a b : Qb (𝓡 3) x) :
    (iAM I R U i).inner x a b =
      (iAM I R U j).inner ((cvm I R U hU hd).transition i j x)
        (mfderiv (𝓡 3) (𝓡 3) ((cvm I R U hU hd).transition i j) x a)
        (mfderiv (𝓡 3) (𝓡 3) ((cvm I R U hU hd).transition i j) x b) :=
  yfh _ _ (fun i => (R i).pXD U hU)
    (fun i => (R i).pXE U hU)
    (S.cKh U g) (fun i => (R i).metric)
    (fun i x hx a b => ((R i).yfi U hU x hx a b).symm) i j x hx a b
variable [Countable ι]
@[implicit_reducible]
def vY : l5.{u} :=
  carrier (cvm I R U hU hd) (gJY I R U hU hd)
    (gJZ I R U hU hd hc)
def bUi : RiemannianMetric 3 (vY I R U hU hd hc).carrier :=
  metric (cvm I R U hU hd) (gJY I R U hU hd)
    (gJZ I R U hU hd hc) (iAM I R U)
    (l8x I R U hU hd)
end PoincareMT.alE.Terminal.Gluing
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
namespace d9
def jYa (N : d9 g) : aZ ≃ₜ N.lK where
  toFun θ := ⟨N.cO (θ, 0), by
    rw [N.amF]
    exact mem_image_of_mem _ ⟨mem_univ _, rfl⟩⟩
  invFun x := (N.dD x.val).1
  left_inv θ := congrArg Prod.fst (adY.bPV N (θ, 0)
    ⟨mem_univ _, neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩)
  right_inv x := by
    apply Subtype.ext
    have hx := (adY.b2a N).mp x.property
    simpa only [← hx.2, Prod.mk.eta] using adY.bk7 N hx.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact N.acz.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) (fun θ =>
        ⟨mem_univ _, neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩)
  continuous_invFun :=
    (N.afX.continuousOn.comp_continuous continuous_subtype_val
      (fun x => N.abQ x.property)).fst
@[simp] theorem aflL (N : d9 g) (θ : aZ) :
    (N.jYa θ).val = N.cO (θ, 0) := rfl
@[simp] theorem aflM (N : d9 g)
    (x : N.lK) : N.jYa.symm x = (N.dD x.val).1 := rfl
end d9
namespace aCQ
variable {K : agd} {g₀ : k5}
  {I : aPV K g} (R : aCQ g₀ I)
def iAR (x : Metric.sphere (0 : cZ) R.cKk) :
    I.b9.lK :=
  ⟨R.bm5 (R.at6 x.val), by
    obtain ⟨y, hy, he⟩ := R.l8G.subset (mem_image_of_mem _ x.property)
    rw [← he, R.b6U (I.dFG hy)]
    exact hy⟩
theorem jX6
    (x : Metric.sphere (0 : cZ) R.cKk) :
    R.collapse (R.iAR x).val = R.at6 x.val := by
  apply R.eUC
  exact image_subset_range _ _
    (R.l8G.subset (mem_image_of_mem _ x.property))
theorem yfM : Function.Bijective R.iAR := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply R.dqo.injOn
      (R.cvo (Metric.sphere_subset_closedBall x.property))
      (R.cvo (Metric.sphere_subset_closedBall y.property))
    exact (R.jX6 x).symm.trans
      ((congrArg (fun p : I.b9.lK => R.collapse p.val) hxy).trans
        (R.jX6 y))
  · intro y
    obtain ⟨x, hx, hxy⟩ := R.l8G.superset
      (mem_image_of_mem _ y.property)
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change R.bm5 (R.at6 x) = y.val
    rw [hxy]
    exact R.b6U (I.dFG y.property)
variable [Qg M] [Qm M] [T2Space M] [T3Space M] [SecondCountableTopology M]
theorem yfN : Continuous R.iAR := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx := (R.iAR x).property
  have hy := I.dFG hx
  have he := R.jX6 x
  have hy' : R.at6 x.val ∈ R.collapse '' (I.bMM : Set M) :=
    he ▸ mem_image_of_mem _ hy
  have hi := (R.eb3 _ hy').contMDiffAt
    ((R.jX3 I.bMM subset_rfl).mem_nhds hy')
  exact hi.continuousAt.comp
    (f := fun z : Metric.sphere (0 : cZ) R.cKk => R.at6 z.val)
    ((R.c2I.continuousOn.comp_continuous
      (continuous_subtype_val (p := fun z : cZ =>
        z ∈ Metric.sphere 0 R.cKk))
      (fun z => R.cvo
        (Metric.sphere_subset_closedBall z.property))).continuousAt)
def pXO :
    Metric.sphere (0 : cZ) R.cKk ≃ₜ I.b9.lK := by
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective R.iAR R.yfM)
    R.yfN
def gJ2 :
    Metric.sphere (0 : cZ) R.cKk ≃ₜ aZ :=
  R.pXO.trans I.b9.jYa.symm
theorem yfC
    (x : Metric.sphere (0 : cZ) R.cKk) :
    I.b9.cO (R.gJ2 x, 0) = R.bm5 (R.at6 x.val) := by
  have h := I.b9.jYa.apply_symm_apply (R.pXO x)
  exact congrArg Subtype.val h
end aCQ
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.bpd
theorem yhD {B : ℝ≥0∞} {a b : ℝ}
    (ha : a ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B}) (hab : a < b)
    (hJ : Ico a b ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B})
    (hb : b ∉ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B}) : B ≠ ⊤ ∧ b = B.toReal := by
  have hb0 : 0 ≤ b := ha.1.trans hab.le
  have hbB : B ≤ ENNReal.ofReal b := le_of_not_gt (fun h => hb ⟨hb0, h⟩)
  have hfinite : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbB
  have hlo : B.toReal ≤ b := ENNReal.toReal_le_of_le_ofReal hb0 hbB
  have haB : a < B.toReal := (ENNReal.ofReal_lt_iff_lt_toReal ha.1 hfinite).mp ha.2
  refine ⟨hfinite, le_antisymm ?_ hlo⟩
  by_contra h
  have hBb : B.toReal < b := lt_of_not_ge h
  let t := (B.toReal + b) / 2
  have ht : t ∈ Ico a b := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have hbound := (ENNReal.ofReal_lt_iff_lt_toReal (hJ ht).1 hfinite).mp (hJ ht).2
  dsimp [t] at hbound
  linarith
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
  (C : l5.{u}) {B : ℝ≥0∞}
  (R : bY 3 C.carrier {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < B})
include I
theorem cSO (hB : ENNReal.ofReal T < B)
    (aBT : B ≠ ⊤ → ∀ L s : ℝ, s < B.toReal →
      ∃ t ∈ Ioo (max T s) B.toReal, ∃ x : C.carrier,
        L < (R.connection t).iQ x)
    (a b : ℝ) (ha : a ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B})
    (hstart : a = 0 ∨ a ∈ ajG.bUf F T) (hab : a < b)
    (hJ : Ico a b ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B})
    (hfree : Disjoint (ajG.bUf F T) (Ioo a b))
    (j6 : b ∈ ajG.bUf F T ∨ b ∉ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B}) :
    ∀ L s : ℝ, s < b → ∃ t ∈ Ioo (max a s) b,
      ∃ x : (ajG.slice F T C R t).carrier,
        L < (ajG.connection F T C R t).iQ x := by
  rcases j6 with ae3 | hout
  · exact ajG.pXk F T C R I a b ha.1 hstart hab hfree
      (mem_insert_iff.mp ae3).symm
  · obtain ⟨hfinite, rfl⟩ := yhD ha hab hJ hout
    have hTB : T < B.toReal := (ENNReal.ofReal_lt_iff_lt_toReal I.a6V.le hfinite).mp hB
    have hTa : T ≤ a := by
      by_contra h
      exact disjoint_left.mp hfree (mem_insert T F.lG) ⟨lt_of_not_ge h, hTB⟩
    have haT : a ≤ T := by
      rcases hstart with rfl | ae3
      · exact I.a6V.le
      · rcases mem_insert_iff.mp ae3 with rfl | hold
        · exact le_rfl
        · exact (I.azJ ▸ F.aiI hold).2.le
    have heq : a = T := le_antisymm haT hTa
    subst a
    intro L s hs
    obtain ⟨t, ht, x, hx⟩ := aBT hfinite L s hs
    have htT : T ≤ t := ((le_max_left T s).trans_lt ht.1).le
    refine ⟨t, ht, ajG.dFD F T C R t htT x, ?_⟩
    rw [ajG.ybu F T C R t htT]
    exact hx
end PoincareMT.alE.bpd
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M51
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem wCO (q : M) (z y : Qa ℝ (Fin 3))
    (hy : y + z ∈ (extChartAt (𝓡 3) q).target) :
    mfderiv (𝓡 3) (𝓡 3) (fun w => (extChartAt (𝓡 3) q).symm (w + z)) y =
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm (y + z) := by
  have hc := (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hy)
  have ht : ContDiff ℝ ∞ (fun w : Qa ℝ (Fin 3) => w + z) :=
    contDiff_id.add contDiff_const
  rw [show (fun w => (extChartAt (𝓡 3) q).symm (w + z)) =
    (extChartAt (𝓡 3) q).symm ∘ (fun w => w + z) from rfl,
    mfderiv_comp y (hc.mdifferentiableAt (by simp))
      (ht.contMDiff.mdifferentiable (by simp) y)]
  simp only [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  ext v
  rfl
theorem pnt (g : RiemannianMetric 3 M) (q : M)
    (z : Qa ℝ (Fin 3)) (hz : z ∈ (extChartAt (𝓡 3) q).target) :
    ∃ (G : RiemannianMetric 3 (Qa ℝ (Fin 3))) (DG : aO G),
      (∀ D : aO g,
        DG.iQ 0 = D.iQ ((extChartAt (𝓡 3) q).symm z)) ∧
      ∀ k : ℕ, ∀ a b : Fin 3,
        iteratedFDeriv ℝ k (fun y => G.inner y
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) 0 =
        iteratedFDeriv ℝ k (bmZ g q a b) z := by
  let c := extChartAt (𝓡 3) q
  let U := (fun y : Qa ℝ (Fin 3) => y + z) ⁻¹' c.target
  let B := fun y => g.c7 c.symm (y + z)
  have hU : IsOpen U := (isOpen_extChartAt_target (I := 𝓡 3) q).preimage
    (continuous_id.add continuous_const)
  have hzero : (0 : Qa ℝ (Fin 3)) ∈ U := by
    change 0 + z ∈ c.target
    rw [zero_add]
    exact hz
  have hB : Qq ℝ ∞ B U := by
    intro y hy
    apply ContDiffAt.contDiffWithinAt
    exact ((g.apf q).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hy)).comp y
        (contDiffAt_id.add contDiffAt_const)
  have hsymm : ∀ y ∈ U, ∀ v w, B y v w = B y w v := by
    intro y _ v w
    exact g.symm _ _ _
  have hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < B y v v := by
    intro y hy v hv
    apply g.pos
    intro hzero
    have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) hy
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinv
    apply hv
    apply hinv.injective
    rw [map_zero]
    exact hzero
  obtain ⟨G, DG, V, hV, aNU, hVU, hG⟩ :=
    RiemannianMetric.aIZ hU hzero B hB hsymm hpos
  have acP : G.jd =ᶠ[𝓝 0] B :=
    Filter.mem_of_superset (hV.mem_nhds aNU) hG
  have hcoeff : G.jd =ᶠ[𝓝 0]
      g.c7 (fun y => c.symm (y + z)) := by
    filter_upwards [acP, hU.mem_nhds hzero] with y hy hyU
    rw [hy]
    ext v w
    change g.inner _ (mfderiv (𝓡 3) (𝓡 3) c.symm (y + z) v)
        (mfderiv (𝓡 3) (𝓡 3) c.symm (y + z) w) =
      g.inner _ (mfderiv (𝓡 3) (𝓡 3) (fun y => c.symm (y + z)) y v)
        (mfderiv (𝓡 3) (𝓡 3) (fun y => c.symm (y + z)) y w)
    rw [wCO q z y hyU]
    rfl
  refine ⟨G, DG, ?_, ?_⟩
  · intro D
    have hc := (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hz)
    have he : Qj (𝓡 3) (𝓡 3) ∞ (fun y => c.symm (y + z)) 0 := by
      apply hc.comp_of_eq (x := (0 : Qa ℝ (Fin 3)))
        ((contDiffAt_id.add contDiffAt_const).contMDiffAt)
      simp
    simpa only [zero_add] using DG.oaz D he hcoeff
  · intro k a b
    have heq : (fun y => G.inner y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 0]
        (fun y => bmZ g q a b (y + z)) := by
      filter_upwards [acP] with y hy
      exact congrArg (fun C => C (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) hy
    rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_comp_add_right, zero_add]
end PoincareMT.M51
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
structure edA {F : kW.{u}} {T : ℝ}
    (L : aRq F T) (H : apc L.cvl) where
  reference : a5T H.generalized T (F.slice L.start).carrier
  edB : L.start < reference.kQ
  ahN : reference.flow.metric = L.flow.metric
  a9U : HEq reference.flow.connection L.flow.connection
  maS : ∀ t ht x,
    H.history.forward t (reference.bwm ht) (reference.forward t ht x) =
      L.identify ⟨t, edB.le.trans ht.1, ht.2⟩ x
namespace btn
variable (P : btn.{u}) {F : kW.{u}} {T : ℝ}
  {L : aRq F T} (R : dFO L)
include P
theorem yst (a : ℝ) (ha : L.start < a) (haT : a < T) :
    ∃ D : edA L R.history, D.reference.kQ = a := by
  let H := R.history
  let J := Ico a T
  have htime (t : ℝ) (ht : t ∈ J) : t ∈ H.generalized.interval := by
    rw [H.aPg]
    exact ⟨(F.ao7 L.ea6).trans (ha.le.trans ht.1), ht.2⟩
  let f (t : ℝ) (ht : t ∈ J) : Diffeomorph (𝓡 3) (𝓡 3)
      (F.slice L.start).carrier (H.generalized.slice t).carrier ∞ :=
    (L.identify ⟨t, L.dVu ha ht⟩).trans
      (H.jY6 t (htime t ht) (L.gKx ha t ht)).symm
  have eLo (t : ℝ) (ht : t ∈ J) (x : (F.slice L.start).carrier) :
      H.history.forward t (htime t ht) (f t ht x) =
        L.identify ⟨t, L.dVu ha ht⟩ x := by
    exact (H.jY6 t (htime t ht) (L.gKx ha t ht)).apply_symm_apply _
  let e := L.p1s ha
  have lB (t : ℝ) (ht : t ∈ J) : 0 + t / 1 ∈ H.generalized.interval := by
    simpa only [div_one, zero_add] using htime t ht
  obtain ⟨d, hd, d7⟩ := H.cJP (F.slice L.start) 0 1 J univ
    isOpen_univ lB e (by
      intro s hs
      have bFv : 0 + s / 1 ∉ F.lG := by
        simpa only [div_one, zero_add] using L.gKx ha s hs
      rw [eb9 F _ bFv]
      exact subset_univ _)
  have heq (t : ℝ) (ht : t ∈ J) : d.forward t ht =
      ⇑(f (0 + t / 1) (by simpa only [div_one, zero_add] using ht)) := by
    funext x
    apply (H.history.az5 (0 + t / 1) (lB t ht)).injective
    exact (hd t ht x (mem_univ x)).trans
      (eLo _ (by simpa only [div_one, zero_add] using ht) x).symm
  have hpoint : (fun p : J × (F.slice L.start).carrier =>
      (⟨p.1.1, f p.1.1 p.1.2 p.2⟩ : H.generalized.point)) =
      (fun p : J × (univ : Set (F.slice L.start).carrier) =>
        d.aaF p.1.1 p.1.2 p.2.1) ∘
        (Homeomorph.prodCongr (Homeomorph.refl J)
          (Homeomorph.Set.univ (F.slice L.start).carrier).symm) := by
    funext p
    dsimp [abI.aaF]
    rw [heq]
    exact congrArg (fun s : J => (⟨s.1, f s.1 s.2 p.2⟩ : H.generalized.point))
      (show p.1 = (⟨0 + p.1.1 / 1, by simpa only [div_one, zero_add] using p.1.2⟩ : J)
        from Subtype.ext (by simp only [div_one, zero_add]))
  have aMg (t : ℝ) (ht : t ∈ J) (x : (F.slice L.start).carrier)
      (v w : Qb (𝓡 3) x) :
      (H.generalized.metric t).inner (f t ht x)
        (mfderiv (𝓡 3) (𝓡 3) (f t ht) x v)
        (mfderiv (𝓡 3) (𝓡 3) (f t ht) x w) = (L.flow.metric t).inner x v w := by
    have h := d7 t ht x (mem_univ x) v w
    dsimp only [abI.abL, rJ.abL] at h
    rw [heq] at h
    simp only [e, aRq.p1s, one_mul] at h
    have h' := h.trans (L.amg ⟨0 + t / 1, by
      simpa only [div_one, zero_add] using L.dVu ha ht⟩ x v w)
    have hvalue := congrArg (fun s : J =>
      (H.generalized.metric s.1).inner (f s.1 s.2 x)
        (mfderiv (𝓡 3) (𝓡 3) (f s.1 s.2) x v)
        (mfderiv (𝓡 3) (𝓡 3) (f s.1 s.2) x w))
      (show (⟨t, ht⟩ : J) = ⟨0 + t / 1, by simpa using ht⟩ from
        Subtype.ext (by simp))
    exact hvalue.trans (h'.trans (by simp only [div_one, zero_add]))
  have hscalar (t : ℝ) (ht : t ∈ J) (x : (F.slice L.start).carrier) :
      (H.generalized.connection t).aF (f t ht x) =
        (L.flow.connection t).aF x := by
    rw [← H.aBH t (htime t ht), eLo t ht x]
    have hhom : ame (L.flow.metric t) (F.metric t)
        (L.identify ⟨t, L.dVu ha ht⟩) 1 := by
      intro y v w
      simpa only [one_mul] using
        L.amg ⟨t, L.dVu ha ht⟩ y v w
    have hc := P.m13.bkE _ _ (L.flow.metric t) (F.metric t)
      (L.identify ⟨t, L.dVu ha ht⟩) 1 zero_lt_one hhom
    simpa only [div_one] using hc.scalar_eq (L.flow.connection t) (F.connection t) x
  let reference : a5T H.generalized T (F.slice L.start).carrier := {
    kQ := a
    fYL := htime a ⟨le_rfl, haT⟩
    ag9 := haT
    bwm := fun t ht => htime t ht
    flow := L.ysu ha haT
    forward := fun t ht => f t ht
    inverse := fun t ht => (f t ht).symm
    az5 := fun t ht => (f t ht).toHomeomorph.isOpenEmbedding
    aa6 := fun t ht => (f t ht).contMDiff
    yF := fun t ht => (f t ht).symm.contMDiff
    xRq := fun t ht => (f t ht).surjective
    tA := fun t ht => (f t ht).left_inv
    z7 := fun t ht => (f t ht).right_inv
    amg := aMg
    aBH := hscalar
    btZ := fun p => ⟨p.1.1, f p.1.1 p.1.2 p.2⟩
    fnO := fun _ => rfl
    l2z := fun _ => HEq.rfl
    jVv := by
      rw [hpoint]
      exact d.embedding.comp (Homeomorph.prodCongr (Homeomorph.refl J)
        (Homeomorph.Set.univ (F.slice L.start).carrier).symm).isEmbedding
    iyn := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        exact q.1.2
      · intro hp
        exact ⟨(⟨p.1, hp⟩, (f p.1 hp).symm p.2), by simp⟩
    aAZ := by
      intro t ht x
      obtain ⟨b, y, δ, hδ, hv⟩ := d.aAZ t ht x (mem_univ x)
      refine ⟨b, y, δ, hδ, ?_⟩
      intro s hs hst
      obtain ⟨hb, yI⟩ := hv s hs hst
      rw [heq] at yI
      have h' : ∃ hb : 0 + s / 1 ∈ (H.generalized.box b).interval,
          f (0 + s / 1) (by simpa only [div_one, zero_add] using hs) x =
            (H.generalized.box b).forward (0 + s / 1) hb y := ⟨hb, yI⟩
      have fMp : (⟨0 + s / 1, by
          simpa only [div_one, zero_add] using (show s ∈ J from hs)⟩ : J) = ⟨s, hs⟩ :=
        Subtype.ext (by simp)
      exact (congrArg (fun q : J => ∃ hb : q.1 ∈ (H.generalized.box b).interval,
        f q.1 q.2 x = (H.generalized.box b).forward q.1 hb y) fMp).mp h' }
  exact ⟨⟨reference, ha, rfl, HEq.rfl, eLo⟩, rfl⟩
theorem ysv : Nonempty (edA L R.history) := by
  obtain ⟨a, ha, haT⟩ := exists_between L.start_lt
  obtain ⟨D, _⟩ := P.yst R a ha haT
  exact ⟨D⟩
end btn
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aDq.asS
noncomputable def jYs (F : uO.{u})
    (T : ℝ) (x : (F.slice T).carrier) (r : ℝ) :
    TopologicalSpace.Opens (F.slice T).carrier :=
  ⟨(F.metric T).ball x r, aaH.bcl (F.metric T) x r⟩
def maN (r : ℝ) (hr : 0 < r) : mO where
  domain := Icc (-r ^ 2) 0
  ordConnected := ordConnected_Icc
  nontrivial := ⟨-r ^ 2, ⟨le_rfl, neg_nonpos.mpr (sq_nonneg r)⟩,
    0, ⟨neg_nonpos.mpr (sq_nonneg r), le_rfl⟩,
    ne_of_lt (neg_lt_zero.mpr (sq_pos_of_pos hr))⟩
theorem yrY (T r : ℝ) (hr : 0 < r) :
    (l9.ap5 T 1 zero_lt_one (maN r hr)).domain =
      Icc (T - r ^ 2) T := by
  ext t
  change (∃ s ∈ Icc (-r ^ 2) 0, am6 1 T s = t) ↔ _
  simp only [am6, div_one, mem_Icc]
  constructor
  · rintro ⟨s, ⟨hs, hs'⟩, rfl⟩
    constructor <;> linarith
  · rintro ⟨ht, ht'⟩
    exact ⟨t - T, ⟨by linarith, by linarith⟩, by ring⟩
variable {F : uO.{u}} (G : l9.boH F)
  (acC : avd.{u} 3)
  {T r : ℝ} (x : (F.slice T).carrier) (hr : 0 < r)
  (e : abI F (F.slice T) T 1 (Icc (-r ^ 2) 0)
    ((F.metric T).ball x r))
  (hI : Icc (T - r ^ 2) T ⊆ F.interval)
  (hbase : ∀ h y, y ∈ (F.metric T).ball x r →
    e.aaF 0 h y = (⟨T, y⟩ : F.point))
  (kq : ∀ s hs y, y ∈ (F.metric T).ball x r →
    F.aPX (e.aaF s hs y) ≤ r⁻¹ ^ 2)
noncomputable def fYn :
    byh G.toacL T ((G.ag2 T).identification x) r
      (l9.ap5 T 1 e.iO (maN r hr))
      (jYs F T x r) := by
  let J := maN r hr
  let K := l9.ap5 T 1 e.iO J
  let U := jYs F T x r
  have hK : K.domain = Icc (T - r ^ 2) T := yrY T r hr
  have htime : K.domain ⊆ F.interval := hK ▸ hI
  have hzero : (0 : ℝ) ∈ J.domain := ⟨neg_nonpos.mpr (sq_nonneg r), le_rfl⟩
  have yP : T ∈ K.domain := hK ▸ ⟨by nlinarith [sq_nonneg r], le_rfl⟩
  let E := l9.clZ G.realization (U := U) (J := J) e htime
  let f : U → (G.realization.slices T).Point :=
    (G.ag2 T).identification ∘ Subtype.val
  have hf : Qk (𝓡 3) (𝓡 3) ∞ f :=
    (G.ag2 T).identification.contMDiff.comp contMDiff_subtype_val
  refine {
    radius_pos := hr
    dQ7 := hK
    aKG := yP
    embedding := E
    metric := l9.eO3 G.realization (U := U) (J := J) e htime
    aSP := f
    d7Q :=
      (G.ag2 T).identification.toHomeomorph.isEmbedding.comp .subtypeVal
    da4 := ?_
    based := ?_
    ic9 := hf.contMDiffOn
    jAF := ?_
    apC := ?_
  }
  · have he : range f = (G.ag2 T).identification '' (F.metric T).ball x r := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z.val, z.property, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
    exact he.trans (aXs.eVl G acC T x r)
  · intro c
    have he := l9.dUR G.realization (U := U) (J := J)
      e ⟨0, hzero⟩ c
    have hc : E.tol9 (⟨T, yP⟩, c) = e.aaF 0 hzero c.val := by
      simpa [E, l9.clZ, l9.bCH,
        am6] using he
    exact (hc.trans (hbase hzero c.val c.property)).trans
      ((G.ag2 T).b5T c.val).symm
  · intro c
    have hd := mfderiv_comp c
      ((G.ag2 T).identification.contMDiff _ |>.mdifferentiableAt (by simp))
      (contMDiff_subtype_val (n := ∞) c |>.mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) f c = _ at hd
    rw [hd]
    exact ((G.ag2 T).identification.mfderivToContinuousLinearEquiv
      (by simp) c.val).injective.comp
        (Poincare.l9.Realization.gxt U c)
  · intro t c
    let s := l9.bCH T 1 e.iO J t
    have he : E.tol9 (t, c) = e.aaF s.val s.property c.val := rfl
    rw [he]
    exact (aXs.yrZ G acC (T + s.val / 1)
      (e.forward s.val s.property c.val)).le.trans (kq s.val s.property c.val c.property)
end PoincareMT.aDq.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
local notation "GeneralizedFlowCarrierConclusion" => PoincareMT.bDt
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
private theorem yjM
    {L B K : Set ℝ} (hLK : L ⊆ K) (hLB : L ⊆ B)
    (hopen : IsOpen {t : K | t.val ∈ L}) (p : L) :
    map (Set.inclusion hLB) (𝓝 p) =
      𝓝[{t : B | t.val ∈ K}] (Set.inclusion hLB p) := by
  obtain ⟨O, hO, hLO⟩ := isOpen_induced_iff.mp hopen
  have hrange : range (Set.inclusion hLB) = {t : B | t.val ∈ L} := by
    ext t
    constructor
    · rintro ⟨s, rfl⟩
      exact s.property
    · intro ht
      exact ⟨⟨t.val, ht⟩, rfl⟩
  have hpO : p.val ∈ O := by
    have hp : (⟨p.val, hLK p.property⟩ : K) ∈ {t : K | t.val ∈ L} := p.property
    rwa [← hLO] at hp
  have hemb : Topology.IsEmbedding (Set.inclusion hLB) := Topology.IsEmbedding.inclusion hLB
  have hmap := hemb.map_nhds_eq p
  rw [hmap, hrange]
  apply nhdsWithin_eq_nhdsWithin (s := (Subtype.val : B → ℝ) ⁻¹' O) hpO
    (hO.preimage continuous_subtype_val)
  ext t
  constructor
  · rintro ⟨htL, htO⟩
    exact ⟨hLK htL, htO⟩
  · rintro ⟨htK, htO⟩
    refine ⟨?_, htO⟩
    have ht : (⟨t.val, htK⟩ : K) ∈ (Subtype.val : K → ℝ) ⁻¹' O := htO
    rwa [hLO] at ht
variable {F : uO.{u}}
  (R : GeneralizedFlowCarrierConclusion (bT8 F))
  {C : l5.{u}} {a q : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
theorem yjN
    (hI : (ap5 a q e.iO J).domain ⊆ F.interval)
    (p : (R.oZ.interval (ap5 a q e.iO J)).Point × U) :
    map (ato R e) (𝓝 p) =
      𝓝[R.e9.rW ⁻¹'
        (ap5 a q e.iO J).domain] (ato R e p) := by
  obtain ⟨D⟩ := iA3 R e hI p
  let K := ap5 a q e.iO J
  let pL : (R.oZ.interval D.interval).Point × U :=
    (⟨p.1.val, D.aCc⟩, p.2)
  let pB : (R.oZ.interval (bdP F D.box)).Point ×
      (F.box D.box).carrier.carrier :=
    (⟨p.1.val, D.b0J D.aCc⟩, D.wA p.2)
  let inc := aGP (R.oZ.interval D.interval)
    (R.oZ.interval K) D.subset
  let buR := aGP (R.oZ.interval D.interval)
    (R.oZ.interval (bdP F D.box)) D.b0J
  have hinc : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ inc :=
    R.foR _ _ D.subset D.bi9
  have hmap : map (Prod.map inc (id : U → U)) (𝓝 pL) = 𝓝 p :=
    (hinc.isOpenMap.prodMap IsOpenMap.id).map_nhds_eq
      (hinc.contMDiff.continuous.prodMap continuous_id).continuousAt
  have oD : map D.wA (𝓝 p.2) = 𝓝 (D.wA p.2) := by
    apply Poincare.bVy D.wA_smooth
    let L : Qa ℝ (Fin 3) ≃ₗ[ℝ] Qa ℝ (Fin 3) :=
      LinearEquiv.ofInjectiveEndo
        (mfderiv (𝓡 3) (𝓡 3) D.wA p.2).toLinearMap D.wA_injective
    exact L.bijective
  have htime : map buR (𝓝 pL.1) =
      𝓝[{t : (R.oZ.interval (bdP F D.box)).Point |
        t.val ∈ K.domain}] pB.1 :=
    yjM D.subset D.b0J D.bi9 pL.1
  let V : Set ((R.oZ.interval (bdP F D.box)).Point ×
      (F.box D.box).carrier.carrier) := {z | z.1.val ∈ K.domain}
  have agg : map (Prod.map buR D.wA) (𝓝 pL) = 𝓝[V] pB := by
    rw [nhds_prod_eq, ← Filter.prod_map_map_eq', htime, oD]
    have hV : V = {t | t.val ∈ K.domain} ×ˢ univ := by
      ext z
      simp only [V, mem_ofPred_eq, mem_prod, mem_univ, and_true]
    rw [hV, nhdsWithin_prod_eq, nhdsWithin_univ]
  have hbase : ato R e p = blp F R D.box pB :=
    D.eWg.eq_of_nhds
  calc
    _ = map (ato R e ∘ Prod.map inc id) (𝓝 pL) := by
      rw [← map_map, hmap]
    _ = map (blp F R D.box ∘ Prod.map buR D.wA) (𝓝 pL) :=
      Filter.map_congr D.eWg
    _ = map (blp F R D.box) (𝓝[V] pB) := by rw [← map_map, agg]
    _ = 𝓝[R.e9.rW ⁻¹' K.domain]
        (blp F R D.box pB) :=
      (F.ctu D.box).map_nhdsWithin_preimage_eq
        (R.e9.rW ⁻¹' K.domain) pB
    _ = _ := congrArg (nhdsWithin · (R.e9.rW ⁻¹' K.domain)) hbase.symm
theorem pYy
    (hI : (ap5 a q e.iO J).domain ⊆ F.interval)
    (p : (R.oZ.interval (ap5 a q e.iO J)).Point × U) :
    range (ato R e) ∈
      𝓝[R.e9.rW ⁻¹'
        (ap5 a q e.iO J).domain] (ato R e p) := by
  rw [← yjN R e hI p]
  exact range_mem_map
end PoincareMT.Proofs.wI
end
section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT.adY
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
noncomputable def fmN (g₀ : k5)
    (x : cZ) : e8 :=
  ((bcG g₀ x).1, aGN g₀ x)
noncomputable def cTl (g₀ : k5)
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g) : cZ → M :=
  N.cO ∘ fmN g₀
theorem xkM (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) :
    Qj (𝓡 3) IC ∞ (fmN g₀) x := by
  have hA := (gGV g₀ x (by simpa using hx)).contMDiffAt
    (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  exact hA.fst.prodMk (eb6 g₀ hx).contMDiffAt
theorem lVe (g₀ : k5)
    (theta : aZ) {x : cZ} (hx : x ≠ 0)
    (lC : (bcG g₀ x).1 ∈ (chartAt E₂ theta).source) :
    ∀ᶠ p in nhds x, (bcG g₀ p).1 ∈ (chartAt E₂ theta).source := by
  have hA := (gGV g₀ x (by simpa using hx)).contMDiffAt
    (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  exact hA.fst.continuousAt.preimage_mem_nhds ((chartAt E₂ theta).open_source.mem_nhds lC)
theorem lVf (g₀ : k5)
    (theta : aZ) (s : ℝ) (p : cZ) :
    ahr (cu1 g₀ theta s p) + s =
      aGN g₀ p := by
  change (aqK (aqK.symm
    ((chartAt E₂ theta) (bcG g₀ p).1,
      aGN g₀ p - s))).2 + s = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact sub_add_cancel _ _
theorem pD4 (g₀ : k5)
    (theta : aZ) (s : ℝ) {p : cZ}
    (lC : (bcG g₀ p).1 ∈ (chartAt E₂ theta).source) :
    aw9 theta s (cu1 g₀ theta s p) =
      fmN g₀ p := by
  apply Prod.ext
  · change (chartAt E₂ theta).symm ((aqK (aqK.symm
      ((chartAt E₂ theta) (bcG g₀ p).1,
        aGN g₀ p - s))).1) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (chartAt E₂ theta).left_inv lC
  · exact lVf g₀ theta s p
theorem xkN (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) :
    bf4 g₀ (aoH g₀) (fmN g₀ x) = x := by
  have hr : 0 < acJ g₀ ‖x‖ := eTG g₀ (norm_pos_iff.mpr hx)
  have hs : (fmN g₀ x).2 < aoH g₀ := by
    change g₀.s9.radius + 4 - acJ g₀ ‖x‖ <
      g₀.s9.radius + 4
    linarith
  rw [dUx g₀ _ _ hs]
  have hh : aoH g₀ - aGN g₀ x =
      (bcG g₀ x).2 := by
    dsimp [aoH, aGN, bcG]
    ring
  change blg g₀ ((bcG g₀ x).1,
    aoH g₀ - aGN g₀ x) = x
  rw [hh]
  exact pCv g₀ x hx
noncomputable def lVg (g₀ : k5)
    (theta : aZ) (s : ℝ) : E₃ → cZ :=
  bf4 g₀ (aoH g₀) ∘ aw9 theta s
theorem xkO (g₀ : k5)
    (theta : aZ) (s : ℝ) {p : E₃}
    (hp : ahr p + s < 2) :
    Qj (𝓡 3) (𝓡 3) ∞ (lVg g₀ theta s) p := by
  have htip : (aw9 theta s p).2 < aoH g₀ := by
    change ahr p + s < g₀.s9.radius + 4
    linarith [g₀.s9.radius_pos]
  exact ((fWK g₀ _ _ htip).contMDiffAt
    ((isOpen_lt continuous_snd continuous_const).mem_nhds htip)).comp p
      (dcx theta s p)
theorem xkP (g₀ : k5)
    (theta : aZ) (s : ℝ) {p : E₃}
    (hp : ahr p + s < 2) :
    g₀.metric.c7 (lVg g₀ theta s) p =
      asv p := by
  let A := aw9 theta s
  have htip : (A p).2 < aoH g₀ := by
    change ahr p + s < g₀.s9.radius + 4
    linarith [g₀.s9.radius_pos]
  have aKo := ((fWK g₀ _ (A p) htip).contMDiffAt
    ((isOpen_lt continuous_snd continuous_const).mem_nhds htip)).mdifferentiableAt (by simp)
  have hA := (dcx theta s p).mdifferentiableAt (by simp)
  have hd := mfderiv_comp p aKo hA
  apply cg4
  intro i j
  change g₀.metric.inner (bf4 g₀ (aoH g₀) (A p))
    (mfderiv (𝓡 3) (𝓡 3) (bf4 g₀ (aoH g₀) ∘ A) p
      (EuclideanSpace.basisFun (Fin 3) ℝ i))
    (mfderiv (𝓡 3) (𝓡 3) (bf4 g₀ (aoH g₀) ∘ A) p
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) = _
  rw [hd]
  change g₀.metric.inner (bf4 g₀ (aoH g₀) (A p))
    (mfderiv IC (𝓡 3) (bf4 g₀ (aoH g₀)) (A p)
      (mfderiv (𝓡 3) IC A p (EuclideanSpace.basisFun (Fin 3) ℝ i)))
    (mfderiv IC (𝓡 3) (bf4 g₀ (aoH g₀)) (A p)
      (mfderiv (𝓡 3) IC A p (EuclideanSpace.basisFun (Fin 3) ℝ j))) = _
  rw [pCf g₀ (A p) hp]
  exact jSk theta s p i j
variable {M : Type u} [Qc M] [Qd E₃ M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem xkn (g₀ : k5)
    (N : d9 g) {x : cZ} (hx : x ≠ 0)
    (ju : aGN g₀ x ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qj (𝓡 3) (𝓡 3) ∞ (cTl g₀ N) x :=
  (cSZ N (z := fmN g₀ x)
    ⟨Set.mem_univ _, ju⟩).comp x (xkM g₀ hx)
theorem pD5 (g : RiemannianMetric 3 M)
    {f k : E₃ → M} {x : E₃} (heq : f =ᶠ[nhds x] k) :
    g.c7 f x = g.c7 k x := by
  have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change g.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
    (mfderiv (𝓡 3) (𝓡 3) f x w) = _
  rw [heq.self_of_nhds, hd]
  rfl
theorem xkQ (g₀ : k5)
    (N : d9 g) (theta : aZ) (s : ℝ)
    {x : cZ} (hx : x ≠ 0)
    (lC : (bcG g₀ x).1 ∈ (chartAt E₂ theta).source)
    (ju : aGN g₀ x ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    (aZW N).c7 (cTl g₀ N) x =
      (amj (fun z v w => byE N z v w) theta s
        (cu1 g₀ theta s x)).bilinearComp
          (fderiv ℝ (cu1 g₀ theta s) x)
          (fderiv ℝ (cu1 g₀ theta s) x) := by
  let dQ := cu1 g₀ theta s
  have aaV := lVh g₀ theta s hx lC
  have hmem : dQ x ∈ aL0 N s := by
    change ahr (dQ x) + s ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    rw [lVf]
    exact ju
  have heq : aku N theta s ∘ dQ =ᶠ[nhds x] cTl g₀ N := by
    filter_upwards [lVe g₀ theta hx lC] with p hp
    change N.cO (aw9 theta s (dQ p)) =
      N.cO (fmN g₀ p)
    rw [pD4 g₀ theta s hp]
  rw [← pD5 (aZW N) heq,
    eO6 _ (a9g N theta s hmem) aaV,
    evk N theta s hmem]
theorem xkR (g₀ : k5)
    (theta : aZ) (s : ℝ) {x : cZ} (hx : x ≠ 0)
    (lC : (bcG g₀ x).1 ∈ (chartAt E₂ theta).source)
    (ju : aGN g₀ x < 2) :
    g₀.metric.jd x =
      (asv (cu1 g₀ theta s x)).bilinearComp
        (fderiv ℝ (cu1 g₀ theta s) x)
        (fderiv ℝ (cu1 g₀ theta s) x) := by
  let dQ := cu1 g₀ theta s
  have aaV := lVh g₀ theta s hx lC
  have hh : ahr (dQ x) + s < 2 := by
    rw [lVf]
    exact ju
  have heq : lVg g₀ theta s ∘ dQ =ᶠ[nhds x] id := by
    filter_upwards [lVe g₀ theta hx lC,
      isOpen_compl_singleton.mem_nhds (by simpa using hx : x ∈ ({0}ᶜ : Set E₃))] with p hp hp0
    change bf4 g₀ (aoH g₀)
      (aw9 theta s (dQ p)) = p
    rw [pD4 g₀ theta s hp]
    exact xkN g₀ (by simpa using hp0)
  have hid : g₀.metric.c7 id x = g₀.metric.jd x := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change g₀.metric.inner x (mfderiv (𝓡 3) (𝓡 3) id x v)
      (mfderiv (𝓡 3) (𝓡 3) id x w) = _
    rw [mfderiv_id]
    rfl
  rw [← hid, ← pD5 g₀.metric heq,
    eO6 _ (xkO g₀ theta s hh) aaV,
    xkP g₀ theta s hh]
theorem xkS (g₀ : k5)
    (N : d9 g) {x : cZ} (hx : x ≠ 0)
    (ju : aGN g₀ x ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hx₂ : aGN g₀ x < 2) :
    (fun p => (aZW N).c7 (cTl g₀ N) p -
      g₀.metric.jd p) =ᶠ[nhds x]
      fun p => (aVP (fun z v w => byE N z v w)
        (bcG g₀ x).1 (aGN g₀ x)
        (cu1 g₀ (bcG g₀ x).1
          (aGN g₀ x) p)).bilinearComp
            (fderiv ℝ (cu1 g₀ (bcG g₀ x).1
              (aGN g₀ x)) p)
            (fderiv ℝ (cu1 g₀ (bcG g₀ x).1
              (aGN g₀ x)) p) := by
  let theta := (bcG g₀ x).1
  let s := aGN g₀ x
  have hnonzero : ∀ᶠ p in nhds x, p ≠ (0 : cZ) :=
    isOpen_compl_singleton.mem_nhds hx
  have ach : ∀ᶠ p in nhds x,
      aGN g₀ p ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (fmF g₀).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds ju)
  have htwo : ∀ᶠ p in nhds x, aGN g₀ p < 2 :=
    (isOpen_lt (fmF g₀) continuous_const).mem_nhds hx₂
  filter_upwards [hnonzero, ach, htwo,
    lVe g₀ theta hx (mem_chart_source E₂ _)] with p hp xkT hp₂ ewL
  rw [xkQ g₀ N theta s hp ewL xkT,
    xkR g₀ theta s hp ewL hp₂]
  have zL := congrFun (dDw
    (fun z v w => byE N z v w) theta s)
      (cu1 g₀ theta s p)
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [sub_apply, ContinuousLinearMap.bilinearComp_apply]
  rw [← zL]
  rfl
theorem xkh (g₀ : k5)
    {K : Set cZ} (hK : Qi K) (hK0 : ∀ x ∈ K, x ≠ 0)
    (xkU : ∀ x ∈ K, aGN g₀ x < 2) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {M' : Type u} [Qc M'] [Qd E₃ M'] [Qe (𝓡 3) ∞ M']
        {g' : RiemannianMetric 3 M'} (N : d9 g'),
        m ≤ ⌊N.epsilon⁻¹⌋₊ →
        (∀ x ∈ K, aGN g₀ x ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) →
        ∀ x ∈ K, ∀ j : ℕ, j ≤ m →
          ‖iteratedFDeriv ℝ j (fun p =>
            (aZW N).c7 (cTl g₀ N) p -
              g₀.metric.jd p) x‖ ≤ C * N.epsilon := by
  classical
  choose D hD bfd using fun j : Fin (m + 1) => jLa j
  let D0 : ℝ := 1 + ∑ j : Fin (m + 1), D j
  have hD0 : 0 < D0 := by
    have hsum : 0 ≤ ∑ j : Fin (m + 1), D j :=
      Finset.sum_nonneg (fun j _ => (hD j).le)
    dsimp [D0]
    linarith
  have fWE (j : Fin (m + 1)) : D j ≤ D0 := by
    have h := Finset.single_le_sum (f := D) (fun j _ => (hD j).le) (Finset.mem_univ j)
    dsimp [D0]
    linarith
  obtain ⟨Q, hQ, bsX⟩ := xkV g₀ hK hK0 (m + 1)
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  let L : ℝ := 2 ^ m * 2 ^ m * m.factorial * Q ^ m * Q * Q
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨1 + L * D0, le_add_of_nonneg_right (mul_nonneg hL hD0.le), ?_⟩
  intro M' _ _ _ g' N horder ju x hx j hj
  let B : abl := fun z v w => byE N z v w
  let z : e8 := fmN g₀ x
  let dQ := cu1 g₀ z.1 z.2
  have hB : acF N.epsilon 0 B := N.aj0.close
  have hz : z.2 ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := ju x hx
  have bi2 : dQ x = 0 := xkW g₀ x
  have aaV : Qn ℝ ∞ dQ x := xkX g₀ (hK0 x hx)
  have hBs : Qn ℝ ∞ (aVP B z.1 z.2) (dQ x) := by
    rw [bi2]
    exact gDm hB z hz
  have hBj (l : ℕ) (hl : l ≤ j) :
      ‖iteratedFDeriv ℝ l (aVP B z.1 z.2) (dQ x)‖ ≤ D0 * N.epsilon := by
    rw [bi2]
    let l' : Fin (m + 1) := ⟨l, Nat.lt_succ_of_le (hl.trans hj)⟩
    exact (bfd l' N.epsilon_pos hB ((hl.trans hj).trans horder) z hz).trans
      (mul_le_mul_of_nonneg_right (fWE l') N.epsilon_pos.le)
  have nQ := peR aaV hBs j
    (mul_nonneg hD0.le N.epsilon_pos.le) hQ hBj
    (fun l _ hl => bsX x hx l (by omega))
  have hconstant : (2 : ℝ) ^ j * 2 ^ j * j.factorial * Q ^ j * Q * Q ≤ L := by
    dsimp [L]
    gcongr <;> norm_num
  have heq := xkS g₀ N (hK0 x hx) hz (xkU x hx)
  rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
  exact nQ.trans ((mul_le_mul_of_nonneg_right hconstant
    (mul_nonneg hD0.le N.epsilon_pos.le)).trans (by nlinarith [N.epsilon_pos]))
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT.M32
section d78
end d78
theorem xTE :
    ∃ J : ℝ, 0 < J ∧ ∀ (q : aZ) (s : ℝ) (r : ℕ), r ≤ 3 →
      ∀ a b c : Fin 3,
        ‖iteratedFDeriv ℝ r (fun p => akc 0
          (chartAt (Qa ℝ (Fin 2)) q) p a b c) (0, s)‖ ≤ J := by
  classical
  rcases isEmpty_or_nonempty aZ with he | hn
  · let := he
    exact ⟨1, zero_lt_one, fun q => isEmptyElim q⟩
  let q₀ : aZ := hn.some
  let A : Fin 4 × Fin 3 × Fin 3 × Fin 3 → ℝ := fun a =>
    ‖iteratedFDeriv ℝ a.1 (fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q₀) p a.2.1 a.2.2.1 a.2.2.2) 0‖
  refine ⟨1 + ∑ a, A a, by positivity, ?_⟩
  intro q s r hr a b c
  have hshift : iteratedFDeriv ℝ r (fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q) p a b c) (0, s) =
      iteratedFDeriv ℝ r (fun p => akc 0
        (chartAt (Qa ℝ (Fin 2)) q) p a b c) 0 := by
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
      (f := fun p => akc 0
        (chartAt (Qa ℝ (Fin 2)) q) p a b c) r (0, s) 0
    simpa only [fTl, zero_add] using h.symm
  rw [hshift, fgO 0 q₀ q]
  let i : Fin 4 × Fin 3 × Fin 3 × Fin 3 := (⟨r, by omega⟩, a, b, c)
  exact (Finset.single_le_sum (f := A) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
section d78
end d78
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
theorem xSw
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qg M] [Qm M] [T2Space M] [T3Space M]
    {g : RiemannianMetric 3 M} (N : d9 g) (hN : N.IsSeparating)
    {U : Set M}
    (aAc : ∀ K₀ : Set M, K₀ ⊆ U → (interior K₀).Nonempty →
      frontier K₀ ⊆ N.lK → ¬ Qi K₀)
    {R : ℝ} (hR : 2 * Real.pi + 3 < R)
    (hcompact : Qi (closure (g.ball N.center (2 * R * N.scale))))
    (lU : closure (g.ball N.center (2 * R * N.scale)) ⊆ U) :
    ∃ b63 cb5 : M,
      b63 ∈ g.ball N.center (2 * R * N.scale) \ g.ball N.center (R * N.scale) ∧
      cb5 ∈ g.ball N.center (2 * R * N.scale) \ g.ball N.center (R * N.scale) ∧
      ¬ JoinedIn N.lKᶜ b63 cb5 := by
  classical
  let : Qz M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  have afe : Continuous (fun y => g.edist N.center y) :=
    continuous_const.edist continuous_id
  have aja : 0 < R := by linarith [Real.pi_pos]
  have hRs : 0 < R * N.scale := mul_pos aja N.iO
  have aMf : (1 : ℝ) < N.epsilon⁻¹ :=
    (one_lt_inv₀ N.epsilon_pos).mpr (N.aiJ.trans (by norm_num))
  let q := (N.dD N.center).1
  have hpoint (a : ℝ) (ha : |a| = 1) :
      N.cO (q, a) ∈ N.carrier ∧
        (N.dD (N.cO (q, a))).2 = a ∧
        g.edist N.center (N.cO (q, a)) ≤
          ENNReal.ofReal ((2 * Real.pi + 2) * N.scale) := by
    have aHQ := abs_le.mp ha.le
    have hdom : (q, a) ∈ N.acG :=
      ⟨mem_univ _, by constructor <;> linarith [aHQ.1, aHQ.2]⟩
    have hmem := N.acj hdom
    have hinv := N.aib hdom
    refine ⟨hmem, congrArg Prod.snd hinv, ?_⟩
    have hd := N.lFO hmem N.aay
    have hcomm : g.edist N.center (N.cO (q, a)) =
        g.edist (N.cO (q, a)) N.center := Manifold.riemannianEDist_comm
    rw [hcomm]
    simpa only [hinv, ha, mul_one] using hd
  let vNeg := N.cO (q, (-1 : ℝ))
  let vPos := N.cO (q, (1 : ℝ))
  have hm := hpoint (-1) (by norm_num)
  have hp := hpoint 1 (by norm_num)
  have iyA : vNeg ∈ N.region (-N.epsilon⁻¹) 0 := by
    refine ⟨hm.1, ?_⟩
    rw [hm.2.1]
    constructor <;> linarith
  have ecU : vPos ∈ N.region 0 N.epsilon⁻¹ := by
    refine ⟨hp.1, ?_⟩
    rw [hp.2.1]
    exact ⟨zero_lt_one, aMf⟩
  have pPp : vNeg ∉ N.lK := fun h =>
    Set.disjoint_left.mp
      (N.ca3 (-N.epsilon⁻¹) 0 (Or.inl le_rfl)) h iyA
  have jVL : vPos ∉ N.lK := fun h =>
    Set.disjoint_left.mp
      (N.ca3 0 N.epsilon⁻¹ (Or.inr le_rfl)) h ecU
  have hchoose (v : M) (hv : v ∉ N.lK)
      (hd : g.edist N.center v ≤ ENNReal.ofReal ((2 * Real.pi + 2) * N.scale)) :
      ∃ y ∈ connectedComponentIn N.lKᶜ v,
        y ∈ g.ball N.center (2 * R * N.scale) \ g.ball N.center (R * N.scale) := by
    obtain ⟨z, hz, byN⟩ := pPq
      N.cl2 aAc hcompact lU hv
    have acH : ENNReal.ofReal (2 * R * N.scale) ≤ g.edist N.center z :=
      le_of_not_gt (fun h => byN (subset_closure h))
    have aby : (2 * Real.pi + 2) * N.scale < R * N.scale :=
      mul_lt_mul_of_pos_right (by linarith) N.iO
    have hlo : g.edist N.center v ≤ ENNReal.ofReal (3 * R * N.scale / 2) :=
      hd.trans (ENNReal.ofReal_le_ofReal (aby.le.trans (by nlinarith [hRs])))
    have hhi : ENNReal.ofReal (3 * R * N.scale / 2) ≤ g.edist N.center z :=
      (ENNReal.ofReal_le_ofReal (by nlinarith [hRs])).trans acH
    obtain ⟨y, hy, hvalue⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn hv) hz afe.continuousOn ⟨hlo, hhi⟩
    dsimp only at hvalue
    refine ⟨y, hy, ?_⟩
    change g.edist N.center y < ENNReal.ofReal (2 * R * N.scale) ∧
      ¬ g.edist N.center y < ENNReal.ofReal (R * N.scale)
    rw [hvalue]
    constructor
    · exact (ENNReal.ofReal_lt_ofReal_iff
        (mul_pos (mul_pos (by norm_num) aja) N.iO)).mpr
        (by nlinarith [hRs])
    · exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (by nlinarith [hRs]))
  obtain ⟨b63, hym, xSx⟩ := hchoose vNeg pPp hm.2.2
  obtain ⟨cb5, hyp, xSy⟩ := hchoose vPos jVL hp.2.2
  refine ⟨b63, cb5, xSx, xSy, ?_⟩
  rintro ⟨gamma, kN⟩
  let l28 := connectedComponentIn N.lKᶜ vNeg
  let pPr := connectedComponentIn N.lKᶜ vPos
  let W := (l28 ∪ range gamma) ∪ pPr
  have hW : IsPreconnected W := by
    have xSz : IsPreconnected l28 := isPreconnected_connectedComponentIn
    have xSA : IsPreconnected pPr := isPreconnected_connectedComponentIn
    have hleft : IsPreconnected (l28 ∪ range gamma) :=
      xSz.union' ⟨b63, hym, ⟨0, gamma.source⟩⟩ (isPreconnected_range gamma.continuous)
    exact hleft.union' ⟨cb5, Or.inr ⟨1, gamma.target⟩, hyp⟩ xSA
  have iyB : vNeg ∈ W := Or.inl (Or.inl (mem_connectedComponentIn pPp))
  have l29 : vPos ∈ W := Or.inr (mem_connectedComponentIn jVL)
  have xO : W ⊆ connectedComponent N.center := by
    rw [connectedComponent_eq (N.bhJ hm.1)]
    exact hW.subset_connectedComponent iyB
  have kO : Disjoint W N.lK := by
    apply Set.disjoint_left.mpr
    rintro y ((hy | ⟨t, rfl⟩) | hy) hyS
    · exact connectedComponentIn_subset N.lKᶜ vNeg hy hyS
    · exact kN t hyS
    · exact connectedComponentIn_subset N.lKᶜ vPos hy hyS
  exact N.fnR hN hW xO kO
    ⟨⟨vNeg, iyB, iyA⟩, ⟨vPos, l29, ecU⟩⟩
end PoincareMT.M32
end
section
noncomputable section
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T}
def gI3 (horn : apt E epsilon) : Opens (E.extended.slice T).carrier :=
  ⟨horn.carrier \ horn.aa4, horn.l2Q⟩
theorem xZH (horn : apt E epsilon) :
    Nonempty ((aZ × Ioo (0 : ℝ) 1) ≃ₜ horn.gI3) := by
  let inc : Ioo (0 : ℝ) 1 → Ico (0 : ℝ) 1 := Set.inclusion Ioo_subset_Ico_self
  let f : aZ × Ioo (0 : ℝ) 1 → (E.extended.slice T).carrier :=
    fun z => horn.coordinate (z.1, inc z.2)
  have hf : IsEmbedding f :=
    IsEmbedding.subtypeVal.comp (horn.coordinate.isEmbedding.comp
      (IsEmbedding.id.prodMap (IsEmbedding.inclusion Ioo_subset_Ico_self)))
  have hrange : range f = horn.carrier \ horn.aa4 := by
    rw [horn.gIU]
    ext x
    constructor
    · rintro ⟨⟨q, t⟩, rfl⟩
      refine ⟨(q, (t : ℝ)), ⟨mem_univ _, t.property⟩, ?_⟩
      exact (horn.aLn (q, inc t)).symm
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      exact ⟨(q, ⟨t, ht⟩), horn.aLn _⟩
  exact ⟨hf.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩
theorem xZI (horn : apt E epsilon) :
    Ja horn.gI3 := by
  let : Ja aZ :=
    Poincare.Topology.eG2 (by norm_num)
  let : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num⟩
  let : Ja (aZ × Ioo (0 : ℝ) 1) :=
    gCz _ _
  obtain ⟨e⟩ := horn.xZH
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace
end PoincareMT.apt
end
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bF2
def space (a s : ℝ) (z : e8) : e8 := (z.1, a * z.2 + s)
def pullback (a s : ℝ) (B : abl) : abl :=
  fun z v w => B (space a s z) (v.1, a * v.2) (w.1, a * w.2)
theorem l5w {c a : ℝ} (hca : c * a ^ 2 = 1)
    (s v : ℝ) :
    (fun z x y => c * pullback a s (ada v) z x y) =
      ada (1 - c * (1 - v)) := by
  funext z x y
  dsimp only [pullback, space, ada]
  linear_combination x.2 * y.2 * hca
theorem pS9 {c a u : ℝ} (hca : c * a ^ 2 = 1) (hu : u ≠ 1)
    (s v : ℝ) (order : ℕ) (z : e8) :
    ah1 u
        (fun z x y => c * pullback a s (ada v) z x y) order z =
      2 * ((c * (1 - v) - (1 - u)) / (1 - u)) ^ 2 := by
  rw [l5w hca]
  have hh := aho.pTa hu
    (1 - c * (1 - v)) 1 order z
  simpa only [one_mul, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero,
    sub_sub_cancel] using hh
theorem v7Q {c : ℝ} (hc : 0 < c) :
    c * (Real.sqrt c)⁻¹ ^ 2 = 1 := by
  rw [inv_pow, Real.sq_sqrt hc.le]
  exact mul_inv_cancel₀ hc.ne'
end PoincareMT.bF2
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.cuD
theorem x3I {ε δ c bound : ℝ}
    (hε : 0 < ε) (hεδ : 2 * ε ≤ δ) (s : ℝ)
    {B : abl} (hB : akJ ε B)
    (nQ : ∀ z : e8, z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ →
      ah1 0 B ⌊(2 * ε)⁻¹⌋₊ z ≤ bound)
    (hsub : MapsTo (fun t : ℝ => t + s)
      (Ioo (-δ⁻¹) δ⁻¹) (Ioo (-ε⁻¹) ε⁻¹))
    (aed : 2 * c ^ 2 * bound + 6 * (c - 1) ^ 2 < δ ^ 2) :
    acF δ 0 (fun z v w => c * pullback s B z v w) := by
  have hsmooth := fTb s hB hsub
  refine ⟨?_, 2 * c ^ 2 * bound + 6 * (c - 1) ^ 2, aed, ?_⟩
  · intro q i j
    exact contDiffOn_const.mul (hsmooth q i j)
  · intro z hz
    have hδ : 0 < δ := lt_of_lt_of_le (by positivity : 0 < 2 * ε) hεδ
    have horder : ⌊δ⁻¹⌋₊ ≤ ⌊(2 * ε)⁻¹⌋₊ :=
      Nat.floor_mono ((inv_le_inv₀ hδ (by positivity)).2 hεδ)
    have hold : ah1 0 (pullback s B) ⌊δ⁻¹⌋₊ z ≤ bound := by
      rw [in7]
      exact (aEd.dDj (by norm_num)
        B (space s z) horder).trans (nQ _ (hsub hz))
    have jg := aho.l5t
      (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 1) hsmooth c ⌊δ⁻¹⌋₊ z hz
    simp only [sub_zero, mul_one, div_one] at jg
    have hmul := mul_le_mul_of_nonneg_left hold (show 0 ≤ 2 * c ^ 2 by positivity)
    exact jg.trans (by nlinarith)
theorem x3J {ε δ c A : ℝ}
    (hε : 0 < ε) (hεδ : 2 * ε ≤ δ) (hc : 0 ≤ c) (aNQ : c ≤ 2)
    (hA : 0 ≤ A) (fHS : |c - 1| ≤ A * ε) (s : ℝ)
    {B : abl} (hB : akJ ε B)
    (nQ : ∀ z : e8, z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ →
      ah1 0 B ⌊(2 * ε)⁻¹⌋₊ z ≤ 4 * ε ^ 2)
    (hsub : MapsTo (fun t : ℝ => t + s)
      (Ioo (-δ⁻¹) δ⁻¹) (Ioo (-ε⁻¹) ε⁻¹))
    (aed : (32 + 6 * A ^ 2) * ε ^ 2 < δ ^ 2) :
    acF δ 0 (fun z v w => c * pullback s B z v w) := by
  apply x3I hε hεδ s hB nQ hsub
  have hc2 : c ^ 2 ≤ 4 := by nlinarith
  have zL : (c - 1) ^ 2 ≤ A ^ 2 * ε ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg (c - 1)) (mul_nonneg hA hε.le)).2 fHS
    simpa only [sq_abs, mul_pow] using hh
  have hh := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ε)
  nlinarith
end PoincareMT.cuD
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aho
theorem x57
    {ε c d s : ℝ} (hε : 0 < ε) (hc : 1 ≤ c) (aNQ : c ≤ 6 / 5)
    (hcε : c - 1 ≤ ε / 4) (hdε : d ≤ ε / 4)
    (hs : -d ≤ s) (c2H : s ≤ 0)
    {B : abl} (hB : acF ε 0 B)
    (z : e8) (hz : z.2 ∈ Ioo (-(2 * ε)⁻¹) (2 * ε)⁻¹) :
    ah1 s (fun z v w => c * B z v w) ⌊(2 * ε)⁻¹⌋₊ z ≤
      (7 / 2 : ℝ) * ε ^ 2 := by
  have aaj : ε ≤ 2 * ε := by linarith
  have hz' := aEd.bC8 hε aaj hz
  have horder : ⌊(2 * ε)⁻¹⌋₊ ≤ ⌊ε⁻¹⌋₊ :=
    Nat.floor_mono ((inv_le_inv₀ (by positivity) hε).2 aaj)
  have hold : ah1 0 B ⌊(2 * ε)⁻¹⌋₊ z ≤ ε ^ 2 :=
    (aEd.dDj (by norm_num) B z horder).trans
      ((hB.2.choose_spec.2 z hz').trans hB.2.choose_spec.1.le)
  have aWf := l5t c2H (by norm_num)
    hB.1 c ⌊(2 * ε)⁻¹⌋₊ z hz'
  have hden : 0 < 1 - s := by linarith
  have x5G : |c * (1 - (0 : ℝ)) - (1 - s)| ≤ ε / 4 := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hratio : |(c * (1 - (0 : ℝ)) - (1 - s)) / (1 - s)| ≤ ε / 4 := by
    rw [abs_div, abs_of_pos hden]
    apply (div_le_iff₀ hden).2
    nlinarith
  have x5H : ((c * (1 - (0 : ℝ)) - (1 - s)) / (1 - s)) ^ 2 ≤ (ε / 4) ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ ε / 4 by positivity)).2 hratio
  have hc2 : c ^ 2 ≤ (36 / 25 : ℝ) := by nlinarith
  have jg := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ε)
  have cQ : (c - 1) ^ 2 ≤ (ε / 4) ^ 2 := by nlinarith
  have hold' := mul_le_mul_of_nonneg_left hold (show 0 ≤ 2 * c ^ 2 by positivity)
  nlinarith
theorem x5g {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c d : ℝ},
      1 ≤ c → c ≤ 6 / 5 → c - 1 ≤ ε / 4 → d ≤ ε / 4 →
      ∀ (B₀ : abl) (B : ℝ → abl),
        acF ε 0 B₀ →
        (∀ s ∈ Ioc (-1 : ℝ) 0 ∩ Ici (-d), akJ (2 * ε) (B s)) →
        (∀ s ∈ Ioc (-1 : ℝ) 0 ∩ Ici (-d), ∀ z : e8,
          z.2 ∈ Ioo (-(2 * ε)⁻¹) (2 * ε)⁻¹ → ∀ j ≤ ⌊(2 * ε)⁻¹⌋₊, ∀ a b : Fin 3,
            ‖iteratedFDeriv ℝ j (fun y =>
              vh (B s)
                  (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
                vh (fun z v w => c * B₀ z v w)
                  (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ η) →
        aiP (2 * ε) (Ioc (-1 : ℝ) 0 ∩ Ici (-d)) B := by
  obtain ⟨C, hC, hbound⟩ := bmS.gCU
    (J := Icc (-(2 * ε)⁻¹) (2 * ε)⁻¹) isCompact_Icc ⌊(2 * ε)⁻¹⌋₊
  let η := Real.sqrt (ε ^ 2 / (100 * (C + 1)))
  have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
  have boi : η ^ 2 = ε ^ 2 / (100 * (C + 1)) := Real.sq_sqrt (by positivity)
  have b8W : (100 * (C + 1)) * η ^ 2 = ε ^ 2 := by
    rw [boi, mul_div_cancel₀ _ (by positivity)]
  have hCη : C * η ^ 2 ≤ ε ^ 2 / 100 := by nlinarith [sq_nonneg η]
  refine ⟨η, hη, ?_⟩
  intro c d hc aNQ hcε hdε B₀ B lZ hsmooth nQ
  let l5U : abl := fun z v w => c * B₀ z v w
  have abK : akJ (2 * ε) l5U := by
    intro q a b
    exact (contDiffOn_const.mul (lZ.1 q a b)).mono
      (prod_mono subset_rfl (aEd.bC8 hε (by linarith)))
  refine ⟨hsmooth, (39 / 10 : ℝ) * ε ^ 2, by nlinarith [sq_pos_of_pos hε], ?_⟩
  intro s hs z hz
  have hsone : s < 1 := by linarith [hs.1.2]
  have zL : ah1 s
      (bmS.cJc s (B s) l5U) ⌊(2 * ε)⁻¹⌋₊ z ≤ C * η ^ 2 := by
    apply hbound s ⟨hs.1.1.le, hs.1.2⟩ _ z ⟨hz.1.le, hz.2.le⟩ η hη.le
    · intro a b
      simp only [bmS.dDm]
      have hp : (0, z.2) ∈ (chartAt (Qa ℝ (Fin 2)) z.1).target ×ˢ
          Ioo (-(2 * ε)⁻¹) (2 * ε)⁻¹ := by
        rw [bfL]
        exact ⟨mem_univ _, hz⟩
      have hn := ((chartAt (Qa ℝ (Fin 2)) z.1).open_target.prod
        isOpen_Ioo).mem_nhds hp
      exact ((hsmooth s hs z.1 a b).contDiffAt hn).sub ((abK z.1 a b).contDiffAt hn)
    · simpa only [bmS.dDm] using nQ s hs z hz
  have hold := x57 hε hc aNQ hcε hdε
    hs.2 hs.1.2 lZ z hz
  have aqO := bmS.fjZ hsone
    (B s) l5U (hsmooth s hs) abK ⌊(2 * ε)⁻¹⌋₊ z hz
    (show (0 : ℝ) < 1 / 20 by norm_num)
  nlinarith
end PoincareMT.aho
end
section
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aho.byV
open adY
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private theorem x1X (g : RiemannianMetric 3 E) (x : E) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : Fin 3, g.cV x (e i) ≤ c := by
  let c : ℝ := 1 + ∑ i : Fin 3, g.cV x (e i)
  have hsum : 0 ≤ ∑ i : Fin 3, g.cV x (e i) :=
    Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  refine ⟨c, by dsimp [c]; linarith, ?_⟩
  intro i
  have h := Finset.single_le_sum (fun j _ => Real.sqrt_nonneg
    (g.inner x (e j) (e j))) (Finset.mem_univ i)
  change g.cV x (e i) ≤ ∑ j : Fin 3, g.cV x (e j) at h
  dsimp [c]
  linarith
theorem x1Y
    {g : RiemannianMetric 3 E} (D : aO g) (x : E) (k j m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : r6 3 E k),
      vX T → ∀ ρ : ℝ, 0 ≤ ρ →
      (∀ r ≤ j + m, g.acp (D.aaC T r) x ≤ ρ) →
      ∀ a : Fin (k + m) → Fin 3,
        ‖iteratedFDeriv ℝ j
          (aXp (D.aaC T m) a) x‖ ≤
            C * ρ := by
  classical
  induction j using Nat.strong_induction_on generalizing m with
  | h j ih =>
      cases j with
      | zero =>
          obtain ⟨c, hc, hframe⟩ := x1X g x
          refine ⟨c ^ (k + m), pow_pos hc _, ?_⟩
          intro T hT ρ hρ hbound a
          rw [norm_iteratedFDeriv_zero]
          obtain ⟨A, hA⟩ := (D.bdw hT m).1 x
          have h := bSa g _ x A hA (fun i => e (a i))
          have hp : (∏ i : Fin (k + m), g.cV x (e (a i))) ≤ c ^ (k + m) := by
            calc
              _ ≤ ∏ _i : Fin (k + m), c :=
                Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) (fun i _ => hframe (a i))
              _ = _ := by simp
          exact h.trans ((mul_le_mul (hbound m (by omega)) hp
            (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) hρ).trans_eq (mul_comm _ _))
      | succ j =>
          obtain ⟨A, hA, aUl⟩ := ih j (Nat.lt_succ_self j) (m + 1)
          choose B hB a34 using fun l : Fin (j + 1) => ih l l.isLt m
          choose G hG a1t using fun l : Fin (j + 1) =>
            jOc g (K := {x}) isCompact_singleton l
          let B0 : ℝ := 1 + ∑ l : Fin (j + 1), B l
          have hB0 : 0 < B0 := by
            have hsum : 0 ≤ ∑ l : Fin (j + 1), B l :=
              Finset.sum_nonneg (fun l _ => (hB l).le)
            dsimp [B0]
            linarith
          have fC5 (l : Fin (j + 1)) : B l ≤ B0 := by
            have h := Finset.single_le_sum (fun z _ => (hB z).le) (Finset.mem_univ l)
            dsimp [B0]
            linarith
          let S : ℝ := ∑ l : Fin (j + 1), (j.choose l : ℝ) * G l * B0
          have hS : 0 ≤ S := by
            apply Finset.sum_nonneg
            intro l _
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hG l).le) hB0.le
          refine ⟨3 * (A + 3 * (k + m : ℕ) * S), by positivity, ?_⟩
          intro T hT ρ hρ hbound a
          let Tm := D.aaC T m
          have hTm : vX Tm :=
            D.bdw hT m
          have nW (l : ℕ) (hl : l ≤ j) (b : Fin (k + m) → Fin 3) :
              ‖iteratedFDeriv ℝ l (aXp Tm b) x‖ ≤ B0 * ρ := by
            let l' : Fin (j + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
            exact (a34 l' T hT ρ hρ (fun r hr => hbound r (by
              dsimp [l'] at hr
              omega)) b).trans (mul_le_mul_of_nonneg_right (fC5 l') hρ)
          have ad7 (i b c : Fin 3) (a : Fin (k + m) → Fin 3) :
              ‖iteratedFDeriv ℝ j (fun p => cBP g b i c p *
                aXp Tm a p) x‖ ≤ S * ρ := by
            have h := Poincare.Analysis.Calculus.dDl
              (x := x) (ewa g b i c).contDiffAt
              (cSY hTm a).contDiffAt j
            simp only [smul_eq_mul] at h
            apply h.trans
            rw [← Fin.sum_univ_eq_sum_range]
            calc
              _ ≤ ∑ l : Fin (j + 1), (j.choose l : ℝ) * G l * (B0 * ρ) := by
                apply Finset.sum_le_sum
                intro l _
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left (a1t l b i c x (mem_singleton x))
                    (Nat.cast_nonneg _)
                · exact nW (j - l) (Nat.sub_le _ _) a
                · exact norm_nonneg _
                · exact mul_nonneg (Nat.cast_nonneg _) (hG l).le
              _ = S * ρ := by simp only [S, Finset.sum_mul, mul_assoc]
          have dSJ (i : Fin 3) :
              ‖iteratedFDeriv ℝ j (fun p =>
                fderiv ℝ (aXp Tm a) p (e i)) x‖ ≤
                  (A + 3 * (k + m : ℕ) * S) * ρ := by
            let Q (l : Fin (k + m)) (b : Fin 3) (p : E) :=
              cBP g b i (a l) p *
                aXp Tm (Function.update a l b) p
            have hQ (l : Fin (k + m)) (b : Fin 3) : Qn ℝ ∞ (Q l b) x :=
              (ewa g b i (a l)).contDiffAt.mul
                (cSY hTm _).contDiffAt
            have esl : Qn ℝ ∞ (fun p => ∑ l, ∑ b, Q l b p) x :=
              ContDiffAt.sum (fun l _ => ContDiffAt.sum (fun b _ => hQ l b))
            have hsum : ‖iteratedFDeriv ℝ j (fun p => ∑ l, ∑ b, Q l b p) x‖ ≤
                3 * (k + m : ℕ) * S * ρ := by
              calc
                _ ≤ ∑ l : Fin (k + m),
                    ‖iteratedFDeriv ℝ j (fun p => ∑ b, Q l b p) x‖ :=
                  cJz _
                    (fun l => ContDiffAt.sum (fun b _ => hQ l b)) j
                _ ≤ ∑ l : Fin (k + m), ∑ b : Fin 3,
                    ‖iteratedFDeriv ℝ j (Q l b) x‖ :=
                  Finset.sum_le_sum (fun l _ => cJz _ (hQ l) j)
                _ ≤ ∑ _l : Fin (k + m), ∑ _b : Fin 3, S * ρ :=
                  Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun b _ =>
                    ad7 i b (a l) (Function.update a l b)))
                _ = _ := by simp; ring
            have heq : (fun p => fderiv ℝ (aXp Tm a) p (e i)) =
                fun p => aXp
                  (D.aaC T (m + 1)) (Fin.cons i a) p +
                    ∑ l, ∑ b, Q l b p := by
              funext p
              have h := iqJ D hTm (Fin.cons i a) p
              simpa only [Fin.cons_zero, Fin.cons_succ, Tm,
                aO.aaC, Q] using (eq_sub_iff_add_eq.mp h).symm
            rw [heq, fun_iteratedFDeriv_add_apply
              ((cSY
                (D.bdw hT (m + 1)) _).contDiffAt.of_le
                  (by exact_mod_cast le_top))
              (esl.of_le (by exact_mod_cast le_top))]
            exact (norm_add_le _ _).trans
              ((add_le_add (aUl T hT ρ hρ (fun r hr => hbound r (by omega)) _)
                hsum).trans_eq (by ring))
          calc
            _ ≤ ∑ i : Fin 3, ‖iteratedFDeriv ℝ j (fun p =>
                fderiv ℝ (aXp Tm a) p (e i)) x‖ :=
              iqM (cSY hTm a).contDiffAt j
            _ ≤ ∑ _i : Fin 3, (A + 3 * (k + m : ℕ) * S) * ρ :=
              Finset.sum_le_sum (fun i _ => dSJ i)
            _ = _ := by simp; ring
theorem x1Z
    {g : RiemannianMetric 3 E} (D : aO g) (x : E) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : E → Bilin), ContDiff ℝ ∞ B →
      ∀ ρ : ℝ, 0 ≤ ρ →
      (∀ r ≤ m, g.acp (D.aaC (k := 2)
        (fun y v => B y (v 0) (v 1)) r) x ≤ ρ) →
      ‖iteratedFDeriv ℝ m B x‖ ≤ C * ρ := by
  obtain ⟨C, hC, hbound⟩ := x1Y D x 2 m 0
  refine ⟨9 * C, by positivity, ?_⟩
  intro B hB ρ hρ hnorm
  have aqt (a b : Fin 3) :
      ‖iteratedFDeriv ℝ m (fun y => B y (e a) (e b)) x‖ ≤ C * ρ := by
    exact hbound _ (ebg hB) ρ hρ
      (by simpa only [Nat.add_zero] using hnorm) ![a, b]
  have h := aaI.es5
    e hB.contDiffAt m aqt
  norm_num only [Fintype.card_fin] at h
  exact h.trans_eq (by ring)
end PoincareMT.aho.byV
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
open Set
namespace PoincareMT.nD
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M]
theorem wZL (P : a6O n M)
    (g0 : RiemannianMetric n M) (D0 : aO g0)
    {B τ : ℝ} (hB : 0 < B) (_hτ : 0 < τ)
    (cQ : 16 * (n : ℝ) ^ 6 * B * τ ≤ 1 / 2)
    (oC : ∀ x : M, D0.iQ x ≤ B) :
    ∃ T : ℝ, τ < T ∧ ∃ F : bY n M (Ico 0 T), F.metric 0 = g0 := by
  classical
  by_contra hno
  let S : Set ℝ := {T | 0 < T ∧ ∃ F : bY n M (Ico 0 T), F.metric 0 = g0}
  obtain ⟨T0, hT0, F0, hF0⟩ := P.1 g0
  have dQj : T0 ∈ S := ⟨hT0, F0, hF0⟩
  have hSne : S.Nonempty := ⟨T0, dQj⟩
  have j4 : ∀ T ∈ S, T ≤ τ := by
    intro T hT
    by_contra h
    exact hno ⟨T, lt_of_not_ge h, hT.2⟩
  have bqa : BddAbove S := ⟨τ, j4⟩
  have fma : 0 < sSup S := hT0.trans_le (le_csSup bqa dQj)
  have cB1 : sSup S ≤ τ := csSup_le hSne j4
  let F : (T : S) → bY n M (Ico 0 (T : ℝ)) := fun T => T.property.2.choose
  have lP9 (T : S) : (F T).metric 0 = g0 := T.property.2.choose_spec
  have lV (T T' : S) : EqOn (F T).metric (F T').metric
      (Ico 0 (T : ℝ) ∩ Ico 0 (T' : ℝ)) := by
    apply P.2.1 _ _ (F T) (F T')
      ⟨⟨le_rfl, T.property.1⟩, fun _ ht => ht.1⟩
      ⟨⟨le_rfl, T'.property.1⟩, fun _ ht => ht.1⟩
    exact (lP9 T).trans (lP9 T').symm
  have hcover : ∀ t ∈ Ico 0 (sSup S), ∃ T : S, t ∈ Ico 0 (T : ℝ) := by
    intro t ht
    obtain ⟨T, hT, htT⟩ := exists_lt_of_lt_csSup hSne ht.2
    exact ⟨⟨T, hT⟩, ht.1, htT⟩
  obtain ⟨G, hG⟩ := wZM (fun T : S => (T : ℝ)) F
    ⟨T0, dQj⟩ lV fma hcover
  have pwJ : G.metric 0 = g0 :=
    (hG ⟨T0, dQj⟩ ⟨⟨le_rfl, fma⟩, le_rfl, hT0⟩).trans (lP9 _)
  have wZN (x : M) : (G.connection 0).iQ x ≤ B := by
    rw [irR pwJ (G.connection 0) D0]
    exact oC x
  have a1t : ∀ t ∈ Ico 0 (sSup S), ∀ x : M,
      (G.connection t).iQ x ≤ 2 * B := by
    intro t ht
    have htτ : t ≤ τ := ht.2.le.trans cB1
    have fbV : 16 * (n : ℝ) ^ 6 * B * t ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left htτ (by positivity)).trans cQ
    exact pwK G hB wZN ht fbV
  obtain ⟨T', hT', G', hG'⟩ := P.2.2 (sSup S) fma G ⟨2 * B, a1t⟩
  have hnew : T' ∈ S := ⟨fma.trans hT', G',
    (hG' ⟨le_rfl, fma⟩).symm.trans pwJ⟩
  exact (not_lt_of_ge (le_csSup bqa hnew)) hT'
theorem pwL (P : a6O n M)
    (g0 : RiemannianMetric n M) (D0 : aO g0)
    {B τ : ℝ} (hB : 0 < B) (hτ : 0 < τ)
    (cQ : 16 * (n : ℝ) ^ 6 * B * τ ≤ 1 / 2)
    (oC : ∀ x : M, D0.iQ x ≤ B) :
    ∃ F : bY n M (Icc 0 τ), F.metric 0 = g0 ∧
      ∀ t ∈ Icc 0 τ, ∀ x : M, (F.connection t).iQ x ≤ 2 * B := by
  obtain ⟨T, hT, F, hF⟩ := wZL P g0 D0 hB hτ cQ oC
  have hsub : Icc 0 τ ⊆ Ico 0 T := fun _ ht => ⟨ht.1, ht.2.trans_lt hT⟩
  have hne : (Icc 0 τ).Nontrivial :=
    ⟨0, ⟨le_rfl, hτ.le⟩, τ, ⟨hτ.le, le_rfl⟩, ne_of_lt hτ⟩
  let G := Poincare.Geometry.bY.ad8.asr F hsub ordConnected_Icc hne
  refine ⟨G, hF, ?_⟩
  have aYE (x : M) : (F.connection 0).iQ x ≤ B := by
    rw [irR hF (F.connection 0) D0]
    exact oC x
  intro t ht
  have fbV : 16 * (n : ℝ) ^ 6 * B * t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans cQ
  exact pwK F hB aYE (hsub ht) fbV
end PoincareMT.nD
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.nD
open aaI aaI.Bootstrap
variable {E V : Type*} [Qr E] [NormedSpace ℝ E]
  [Qr V] [NormedSpace ℝ V]
  {n : ℕ} {Q : Jet E V n → V} {Ω : Set (Jet E V n)}
  (hΩ : IsOpen Ω) (hQ : Qq ℝ ∞ Q Ω)
  {f : ℝ × E → V} {T : ℝ}
  (hf : Qq ℝ ∞ f (Ioo 0 T ×ˢ univ))
  (hc : ∀ j, Qv
    (fun p : ℝ × E => iteratedFDeriv ℝ j (fun x => f (p.1, x)) p.2)
    (Ico 0 T ×ˢ univ))
  (hrange : ∀ p ∈ Ico 0 T ×ˢ univ, ah6 n f p ∈ Ω)
  (aoC : ∀ p ∈ Ioo 0 T ×ˢ univ,
    deriv (fun t => f (t, p.2)) p.1 = Q (ah6 n f p))
include hΩ hQ hf hc hrange aoC
theorem wQ7 (j : ℕ) :
    Qq ℝ ∞
      (fun p : ℝ × E => iteratedFDeriv ℝ j (fun x => f (p.1, x)) p.2)
      (Ico 0 T ×ˢ univ) := by
  have hfinite : ∀ r : ℕ, ∀ k, Qq ℝ r
      (fun p : ℝ × E => iteratedFDeriv ℝ k (fun x => f (p.1, x)) p.2)
      (Ico 0 T ×ˢ univ) := by
    intro r
    induction r with
    | zero => exact fun k => contDiffOn_zero.mpr (hc k)
    | succ r ih =>
      intro k
      change ContDiffOn ℝ ((r : ℕ∞ω) + 1) _ _
      apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
        ((uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ)).mpr
      refine ⟨by simp, ebw n Q f k, ?_, ?_⟩
      · exact jPx hΩ hQ
          (by exact_mod_cast le_top) ih hrange k
      · intro p hp
        exact ptq hΩ hQ hf hc hrange aoC k hp
  exact contDiffOn_infty.mpr (fun r => hfinite r j)
theorem lN0 :
    Qq ℝ ∞ f (Ico 0 T ×ˢ univ) := by
  have hzero := wQ7 hΩ hQ hf hc hrange aoC 0
  exact (continuousMultilinearCurryFin0 ℝ E V).toContinuousLinearEquiv.contDiff.comp_contDiffOn
    hzero
theorem lN1
    {p : ℝ × E} (hp : p ∈ Ico 0 T ×ˢ univ) :
    HasDerivWithinAt (fun t => f (t, p.2)) (Q (ah6 n f p)) (Ico 0 T) p.1 := by
  have hd := ptq hΩ hQ hf hc hrange aoC 0 hp
  have abf : HasDerivWithinAt (fun t : ℝ => (t, p.2)) (1, 0) (Ico 0 T) p.1 :=
    (hasDerivWithinAt_id p.1 (Ico 0 T)).prodMk
      (hasDerivWithinAt_const p.1 (Ico 0 T) p.2)
  have hmap : MapsTo (fun t : ℝ => (t, p.2)) (Ico 0 T) (Ico 0 T ×ˢ univ) :=
    fun _ ht => ⟨ht, mem_univ p.2⟩
  have ht := hd.comp_hasDerivWithinAt p.1 abf hmap
  let L : (E [×0]→L[ℝ] V) →L[ℝ] V :=
    (continuousMultilinearCurryFin0 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivWithinAt p.1 ht
  convert! h using 1
  simp [L, ebw, ebx, eby, operator]
end PoincareMT.nD
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.nD
open aaI aaI.Bootstrap
variable {E V : Type*} [Qr E] [NormedSpace ℝ E]
  [Qr V] [NormedSpace ℝ V]
theorem wQ8
    {n : ℕ} {Q : Jet E V n → V} {Ω : Set (Jet E V n)}
    (hΩ : IsOpen Ω) (hQ : Qq ℝ ∞ Q Ω)
    {f : ℝ × E → V} {U : Set ℝ} (hU : IsOpen U)
    (hf : Qq ℝ ∞ f (U ×ˢ univ))
    (hrange : ∀ p ∈ U ×ˢ univ, ah6 n f p ∈ Ω)
    (aoC : ∀ p ∈ U ×ˢ univ,
      deriv (fun t => f (t, p.2)) p.1 = Q (ah6 n f p))
    (j : ℕ) {p : ℝ × E} (hp : p ∈ U ×ˢ univ) :
    Qw (fun z : ℝ × E => iteratedFDeriv ℝ j (fun x => f (z.1, x)) z.2)
      (ebw n Q f j p) p := by
  have hd := ((aaI.cl0 hf hU isOpen_univ j).contDiffAt
    ((hU.prod isOpen_univ).mem_nhds hp)).differentiableAt (by simp)
  have heq : fderiv ℝ
      (fun z : ℝ × E => iteratedFDeriv ℝ j (fun x => f (z.1, x)) z.2) p =
      ebw n Q f j p := by
    rw [lN2 hd]
    rw [gFG hΩ hQ hf hU isOpen_univ hrange aoC j hp]
    rfl
  simpa only [heq] using hd.hasFDerivAt
variable {n : ℕ} {Q : Jet E V n → V} {Ω : Set (Jet E V n)}
  (hΩ : IsOpen Ω) (hQ : Qq ℝ ∞ Q Ω)
  {f : ℝ × E → V} {a b c : ℝ}
  (hf : Qq ℝ ∞ f ((Ioo a b \ {c}) ×ˢ univ))
  (hc : ∀ j, Qv
    (fun p : ℝ × E => iteratedFDeriv ℝ j (fun x => f (p.1, x)) p.2)
    (Ioo a b ×ˢ univ))
  (hrange : ∀ p ∈ Ioo a b ×ˢ univ, ah6 n f p ∈ Ω)
  (aoC : ∀ p ∈ (Ioo a b \ {c}) ×ˢ univ,
    deriv (fun t => f (t, p.2)) p.1 = Q (ah6 n f p))
include hΩ hQ hf hc hrange aoC
theorem ptt (j : ℕ) {p : ℝ × E}
    (hp : p ∈ Ioo a b ×ˢ univ) :
    Qw (fun z : ℝ × E => iteratedFDeriv ℝ j (fun x => f (z.1, x)) z.2)
      (ebw n Q f j p) p := by
  apply wQ9 (c := c) (hc j) _ _ hp
  · exact (jPx hΩ hQ (r := 0) (by simp)
      (fun k => contDiffOn_zero.mpr (hc k)) hrange j).continuousOn
  · intro q hq hqc
    apply wQ8 hΩ hQ
      (isOpen_Ioo.sdiff isClosed_singleton) hf
      (fun z hz => hrange z ⟨hz.1.1, hz.2⟩) aoC j
    exact ⟨⟨hq.1, hqc⟩, hq.2⟩
theorem wRa (j : ℕ) :
    Qq ℝ ∞
      (fun p : ℝ × E => iteratedFDeriv ℝ j (fun x => f (p.1, x)) p.2)
      (Ioo a b ×ˢ univ) := by
  have hfinite : ∀ r : ℕ, ∀ k, Qq ℝ r
      (fun p : ℝ × E => iteratedFDeriv ℝ k (fun x => f (p.1, x)) p.2)
      (Ioo a b ×ˢ univ) := by
    intro r
    induction r with
    | zero => exact fun k => contDiffOn_zero.mpr (hc k)
    | succ r ih =>
      intro k
      change ContDiffOn ℝ ((r : ℕ∞ω) + 1) _ _
      apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
        (isOpen_Ioo.prod isOpen_univ).uniqueDiffOn).mpr
      refine ⟨by simp, ebw n Q f k, ?_, ?_⟩
      · exact jPx hΩ hQ
          (by exact_mod_cast le_top) ih hrange k
      · intro p hp
        have hd := ptt hΩ hQ hf hc hrange aoC k hp
        exact hd.hasFDerivWithinAt
  exact contDiffOn_infty.mpr (fun r => hfinite r j)
theorem wRb :
    Qq ℝ ∞ f (Ioo a b ×ˢ univ) := by
  have hz := wRa hΩ hQ hf hc hrange aoC 0
  exact (continuousMultilinearCurryFin0 ℝ E V).toContinuousLinearEquiv.contDiff.comp_contDiffOn hz
theorem wRc
    {p : ℝ × E} (hp : p ∈ Ioo a b ×ˢ univ) :
    Qh (fun t => f (t, p.2)) (Q (ah6 n f p)) p.1 := by
  have hd := ptt hΩ hQ hf hc hrange aoC 0 hp
  have abf : Qh (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have ht := hd.comp_hasDerivAt p.1 abf
  let L : (E [×0]→L[ℝ] V) →L[ℝ] V :=
    (continuousMultilinearCurryFin0 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt p.1 ht
  convert! h using 1
  simp [L, ebw, ebx, eby, operator]
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nD
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T3Space M] [Qg M] [Qm M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem wOI
    (p : (G).point) {Q epsilon C : ℝ} (hQ : 0 < Q)
    (N : nJ (M13.ado (F.metric p.1) Q hQ))
    (hepsilon : N.epsilon = epsilon) (hconstant : N.aan ≤ C)
    (lP : bwa R p ∈ N.core) :
    aRg (F := G) p.1 p.2 epsilon C := by
  let : T25Space M := T3Space.t25Space
  let : T2Space M := T25Space.t2Space
  let t : I.domain := ⟨p.1, bPX R p⟩
  let N' := N.cJC Q⁻¹ (inv_pos.mpr hQ)
  have fPr : ame
      (M13.ado (M13.ado (F.metric p.1) Q hQ)
        Q⁻¹ (inv_pos.mpr hQ)) ((G).metric p.1) (R.product.ag2 t) 1 := by
    intro x v w
    have hm := irh R.product t x v w
    simp only [M13.bHZ, ← mul_assoc, inv_mul_cancel₀ hQ.ne', one_mul]
    convert! hm using 1
    simp only [t, one_mul]
  obtain ⟨H, he, hC, hD, bk8, _⟩ :=
    N'.gFo (R.product.ag2 t) fPr ((G).connection p.1)
  apply aRg.cap H (he.trans hepsilon) (hC.trans_le hconstant) hD
  rw [bk8]
  refine ⟨bwa R p, lP, ?_⟩
  exact ebq R t p.2
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u
namespace PoincareMT.aO
theorem wOR
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    (hD : D.aaO x) (v w : Qb (𝓡 n) x) :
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
namespace PoincareMT.nD
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qc L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qd (Qa ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qe (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qg L.carrier.carrier := L.carrier.measurableSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qm L.carrier.carrier := L.carrier.borelSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    T2Space L.carrier.carrier := L.carrier.t2Space
private local instance {J : Set ℝ} {L : akC.{u} J} :
    T3Space L.carrier.carrier := L.carrier.t3Space
private local instance {J : Set ℝ} {L : akC.{u} J} :
    SecondCountableTopology L.carrier.carrier := L.carrier.abd
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qx L.carrier.carrier := L.connectedSpace
theorem psj {J : Set ℝ} (L : akC.{u} J) :
    mC (L.flow.metric 0) ∧
      (∀ x : L.carrier.carrier, ∀ v : Qb (𝓡 3) x,
        0 ≤ (L.flow.connection 0).e4 x v v) ∧
      (L.flow.connection 0).aF L.base = 1 := by
  refine ⟨L.complete 0 L.zero_mem, ?_, L.bC9⟩
  intro x v
  exact M04.c0D (L.flow.connection 0) x
    ((L.flow.connection 0).wOR x
      (L.au2 0 L.zero_mem x)) v
theorem psk
    (L : akC.{u} (acV ⊤)) {kappa delta C : ℝ}
    (A : cS4 L kappa)
    (N : d93 A.certificate.solution 0 L.base delta C) :
    ∃ H : nJ (L.flow.metric 0), H.epsilon = delta ∧ H.aan ≤ C ∧
      H.connection = L.flow.connection 0 ∧ L.base ∈ H.core := by
  let f := Diffeomorph.refl (𝓡 3) L.carrier.carrier ∞
  have hf : ame (A.certificate.solution.flow.metric 0)
      (L.flow.metric 0) f 1 := by
    intro x v w
    change (L.flow.metric 0).inner x (mfderiv (𝓡 3) (𝓡 3) id x v)
      (mfderiv (𝓡 3) (𝓡 3) id x w) = _
    rw [mfderiv_id]
    simp only [ContinuousLinearMap.id_apply, one_mul, A.certificate.ahN 0 le_rfl]
  obtain ⟨H, hepsilon, hC, hD, lP, _⟩ :=
    N.cap.gFo f hf (L.flow.connection 0)
  refine ⟨H, hepsilon.trans N.aaX, hC.trans_le N.eOI, hD, ?_⟩
  rw [lP]
  exact ⟨L.base, N.contains, rfl⟩
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
local notation "basis" => EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable local instance afb5 : Qr Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afb6 : NormedSpace ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
theorem lLW
    {A B : l5.{u}}
    {g : ℝ → RiemannianMetric 3 A.carrier} {gT : RiemannianMetric 3 B.carrier}
    {f : A.carrier → B.carrier} {V : Set A.carrier} {T : ℝ}
    (hlim : a6T A B g gT f V T)
    (q : A.carrier) (hq : q ∈ V) {U : Set E} (hU : IsOpen U)
    (lC : U ⊆ (extChartAt (𝓡 3) q).target)
    (hV : (extChartAt (𝓡 3) q).symm '' U ⊆ V)
    (hf : Qf (𝓡 3) (𝓡 3) ∞ (f ∘ (extChartAt (𝓡 3) q).symm) U)
    (k : ℕ) {K : Set E} (hK : Qi K) (hKU : K ⊆ U)
    {eta : ℝ} (jh : 0 < eta) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, T - d < t → t < T → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k ((g t).c7 (extChartAt (𝓡 3) q).symm) x -
        iteratedFDeriv ℝ k (gT.c7
          (f ∘ (extChartAt (𝓡 3) q).symm)) x‖ < eta := by
  classical
  have cQ : 0 < eta / 10 := div_pos jh (by norm_num)
  have hKV : (extChartAt (𝓡 3) q).symm '' K ⊆ V := (image_mono hKU).trans hV
  choose d hd hbound using fun i j : Fin 3 =>
    hlim q hq K hK (hKU.trans lC) hKV k i j (eta / 10) cQ
  let delta := Finset.univ.inf' Finset.univ_nonempty
    (fun p : Fin 3 × Fin 3 => d p.1 p.2)
  have hdelta : 0 < delta :=
    (Finset.lt_inf'_iff _).mpr (fun p _ => hd p.1 p.2)
  have hle (i j : Fin 3) : delta ≤ d i j :=
    Finset.inf'_le _ (Finset.mem_univ (i, j))
  refine ⟨delta, hdelta, ?_⟩
  intro t ht hT x hx
  have hc := ((g t).apf q).contDiffAt
    ((isOpen_extChartAt_target q).mem_nhds (lC (hKU hx)))
  have hf' := gT.aii (hf.contMDiffAt (hU.mem_nhds (hKU hx)))
  have hk : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  rw [← iteratedFDeriv_sub_apply (hc.of_le hk) (hf'.of_le hk)]
  have aqt (i j : Fin 3) :
      ‖iteratedFDeriv ℝ k (fun y =>
        (((g t).c7 (extChartAt (𝓡 3) q).symm -
          gT.c7 (f ∘ (extChartAt (𝓡 3) q).symm)) y) (basis i) (basis j))
        x‖ ≤ eta / 10 := by
    have hc' := (hc.clm_apply (contDiffAt_const (c := basis i))).clm_apply
      (contDiffAt_const (c := basis j))
    have hf'' := (hf'.clm_apply (contDiffAt_const (c := basis i))).clm_apply
      (contDiffAt_const (c := basis j))
    change ‖iteratedFDeriv ℝ k (fun y =>
      ((g t).c7 (extChartAt (𝓡 3) q).symm y) (basis i) (basis j) -
        (gT.c7 (f ∘ (extChartAt (𝓡 3) q).symm) y)
          (basis i) (basis j)) x‖ ≤ eta / 10
    rw [fun_iteratedFDeriv_sub_apply (hc'.of_le hk) (hf''.of_le hk)]
    exact (hbound i j t (by linarith [hle i j]) hT x hx).le
  have hnorm := aaI.es5
    basis (hc.sub hf') k aqt
  exact hnorm.trans_lt (by norm_num; linarith)
theorem wMr
    {g0 : k5} {K : agd} {P : aEX}
    {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
    (event : amG g0 K P slice metric T)
    (q : (slice event.kQ).carrier) (hq : q ∈ interior event.acu)
    {U : Set E} (hU : IsOpen U) (lC : U ⊆ (extChartAt (𝓡 3) q).target)
    (hret : (extChartAt (𝓡 3) q).symm '' U ⊆ interior event.acu)
    (k : ℕ) {L : Set E} (hL : Qi L) (hLU : L ⊆ U)
    {eta : ℝ} (jh : 0 < eta) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, T - d < t → t < T → ∀ x ∈ L,
      ‖iteratedFDeriv ℝ k
          ((event.aiO.metric t).c7 (extChartAt (𝓡 3) q).symm) x -
        iteratedFDeriv ℝ k ((metric T).c7
          (event.abT.map ∘ (extChartAt (𝓡 3) q).symm)) x‖ < eta := by
  apply lLW (wMt event)
    q hq hU lC hret _ k hL hLU jh
  exact (event.abT.agA.mono interior_subset).comp
    ((contMDiffOn_extChartAt_symm q).mono lC)
    (fun x hx => hret (mem_image_of_mem _ hx))
end PoincareMT.rH
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.RiemannianMetric.fDu
open ah8 aOe abq
open g7r
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option maxHeartbeats 1200000 in
theorem tuo [T2Space M]
    (g : RiemannianMetric n M) (D : aO g)
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ x : M, ∀ u v : Qb (𝓡 n) x,
      -K ≤ D.oH x u v)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.c7 e 0 a b = inner ℝ a b)
    (ads : ∀ v ∈ Metric.ball 0 R,
      g.og (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hv0 : v ≠ 0)
    (hi : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e v))
    (hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖)
    (w : Qa ℝ (Fin n)) :
    g.c7 e v
        (w + ajp (g.c7 e) v v w) w ≤
      (1 + K * ‖v‖ ^ 2 / 3) * g.c7 e v w w := by
  obtain ⟨S, a, _, h0, ha, _, hdom⟩ := glr hv w
  let q : ℝ → M := fun r => e (r • v)
  let J : (r : ℝ) → Qb (𝓡 n) (q r) := fun r =>
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (r • (v + s • w))) 0 1
  have htime (r : ℝ) (hr : r ∈ Ioo (-a) a) : r • v ∈ Metric.ball 0 R := by
    simpa only [zero_smul, add_zero] using hdom 0 h0 r hr
  have bzO : g.og q (Ioo (-a) a) :=
    fun r hr => ads v hv r (htime r hr)
  have hJ : ∀ r ∈ Ioo (-a) a, Qn ℝ ∞ (af5 q (q r) J) r :=
    fun r hr => fC9 he v w (htime r hr)
  have hzero : (0 : ℝ) ∈ Ioo (-a) a := by constructor <;> linarith
  have bHF :
      g.cV (q 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = ‖v‖ := by
    have abx := eHD v
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds (htime 0 hzero))).mdifferentiableAt
        (by simp))
    change g.cV (e ((0 : ℝ) • v))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = ‖v‖
    rw [abx]
    change Real.sqrt (g.c7 e ((0 : ℝ) • v) v v) = ‖v‖
    rw [zero_smul, hnorm, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  have oM : ∀ r ∈ Icc (0 : ℝ) 1,
      g.cV (q r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) = ‖v‖ := by
    intro r hr
    have ht : r ∈ Ioo (-a) a := by constructor <;> linarith [hr.1, hr.2]
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-a) a).isPreconnected
      (fun s hs => (bzO.b8X hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (bzO.b8X hs).deriv) ht hzero
    exact hconst.trans bHF
  have hjac : ∀ r ∈ Icc (0 : ℝ) 1,
      afs g q (afs g q J 1) 1 r =
        -D.curvature (q r) (J r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) := by
    intro r hr
    exact eq_neg_of_add_eq_zero_left (g.g7q D he ads hv w hr)
  have hsub : Icc (-a / 2) ((a + 1) / 2) ⊆ Ioo (-a) a := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hbound := Conjugate.tuk D
    (by linarith : -a / 2 < 0) (by linarith : 1 < (a + 1) / 2)
    isOpen_Ioo bzO hsub hJ hjac
    (dMn e v w) (norm_pos_iff.mpr hv0) oM
    (by simpa only [q, zero_smul, one_smul] using hmin) hK
    (fun t _ => hsec (q t))
  change g.inner (q 1) (afs g q J 1 1) (J 1) ≤
    (1 + K * ‖v‖ ^ 2 / 3) * g.inner (q 1) (J 1) (J 1) at hbound
  rw [jfA g he hv hi w] at hbound
  have aaL := d2X v w
    ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp))
  change J 1 = mfderiv (𝓡 n) (𝓡 n) e v w at aaL
  rw [aaL] at hbound
  have hpair := congrArg (fun z : Qa ℝ (Fin n) => g.inner (e z)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w))
      (one_smul ℝ v)
  exact hbound.trans_eq (congrArg (fun a : ℝ => (1 + K * ‖v‖ ^ 2 / 3) * a) hpair)
end PoincareMT.RiemannianMetric.fDu
end
end
section
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tsB
    {f : Qa ℝ (Fin n) → M} {R a : ℝ}
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 R))
    (hbij : ∀ x ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    {v : Qa ℝ (Fin n)} {N : ℕ} (hN : 0 < N)
    (aby : ‖v‖ + 4 * (N : ℝ) * ‖v‖ < R)
    (ha : 0 < a) (hiter : ‖v‖ + 2 * ((2 : ℝ) ^ N * (a + ‖v‖)) < R)
    {d : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hd : Qq ℝ ∞ d {x | ‖v‖ + 2 * ‖x‖ < R})
    (hdmem : MapsTo d {x | ‖v‖ + 2 * ‖x‖ < R} (Metric.ball 0 R))
    (czb : EqOn (f ∘ d) f {x | ‖v‖ + 2 * ‖x‖ < R}) (bV4 : d 0 = v)
    (crV : ∀ x ∈ {x | ‖v‖ + 2 * ‖x‖ < R}, ‖d x - v‖ ≤ 2 * ‖x‖)
    (kUy : ∀ m : ℕ, 0 < m → m ≤ N → ¬EqOn (d^[m]) id (Metric.ball 0 a))
    (y : Fin (N + 1) → Metric.ball (0 : Qa ℝ (Fin n)) R)
    (hyzero : (y 0 : Qa ℝ (Fin n)) = 0)
    (hJ6 : (y ⟨1, by omega⟩ : EuclideanSpace ℝ (Fin n)) = v)
    (bgC : ∀ i, ‖(y i : Qa ℝ (Fin n))‖ ≤ 2 * (i : ℝ) * ‖v‖)
    (aDQ : ∀ i : Fin N, ∃ l : ℝ → Metric.ball (0 : Qa ℝ (Fin n)) R,
      Qv l (Icc 0 1) ∧ l 0 = y i.castSucc ∧ l 1 = y i.succ ∧
      EqOn (fun t => f (l t)) (fun t : ℝ => f (t • v)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(l t : Qa ℝ (Fin n)) - y i.castSucc‖ ≤ 2 * ‖v‖ * t) :
    Injective (fun i => (y i : Qa ℝ (Fin n))) := by
  have hstep := oaQ hf hbij hN aby hd.continuousOn
    hdmem czb bV4 y hyzero hJ6 bgC aDQ
  have hiterates := oaR d
    (fun i => (y i : Qa ℝ (Fin n))) hyzero hstep
  have biL (i j : Fin (N + 1)) (hij : i < j) (heq : y i = y j) : False := by
    have kUF : ∀ i : Fin N, ∃ l : ℝ → Metric.ball (0 : Qa ℝ (Fin n)) R,
        Qv l (Icc 0 1) ∧ l 0 = y i.castSucc ∧ l 1 = y i.succ ∧
        EqOn (fun t => f (l t)) (fun t : ℝ => f (t • v)) (Icc 0 1) := by
      intro i
      obtain ⟨l, hl, hzero, hone, r8, _⟩ := aDQ i
      exact ⟨l, hl, hzero, hone, r8⟩
    obtain ⟨k, hkpos, bIa⟩ :=
      tsY hf hbij y kUF i j hij heq
    have hkN : k.val ≤ N := by omega
    have aqe : d^[k.val] 0 = 0 := by rw [hiterates k, bIa, hyzero]
    exact kUy k hkpos hkN
      (tsX hf hbij hd czb crV N ha hiter k hkN aqe)
  intro i j heq
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (biL i j hij (Subtype.ext heq)).elim
  · exact hij
  · exact (biL j i hij (Subtype.ext heq.symm)).elim
def c8O (s : ℝ) (N : ℕ) : ℝ := s / (16 * (2 : ℝ) ^ N)
def c8N (s : ℝ) (N : ℕ) : ℝ :=
  s / (1024 * ((N : ℝ) + 1) ^ 4 * (4 : ℝ) ^ N)
theorem oaN {s : ℝ} (hs : 0 < s) (N : ℕ) :
    0 < c8O s N := by
  unfold c8O
  positivity
theorem tsE {s : ℝ} (hs : 0 < s) (N : ℕ) :
    0 < c8N s N := by
  unfold c8N
  positivity
theorem oaO {s ell : ℝ} (hs : 0 < s) (hell : 0 ≤ ell)
    (N : ℕ) (tO : ell ≤ c8N s N) :
    ell + 4 * (N : ℝ) * ell < s ∧
    ell + 2 * ((2 : ℝ) ^ N * (c8O s N + ell)) < s := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hbase : (1 : ℝ) ≤ N + 1 := by linarith
  have hp4 : ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 4 := by
    nlinarith [sq_nonneg (N : ℝ), sq_nonneg ((N : ℝ) ^ 2)]
  have aeZP : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 4 := hbase.trans hp4
  have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have aCV : (2 : ℝ) ^ N ≤ (4 : ℝ) ^ N := by gcongr; norm_num
  have aeZQ : (1 : ℝ) ≤ (4 : ℝ) ^ N := htwo.trans aCV
  have hden : 0 < 1024 * ((N : ℝ) + 1) ^ 4 * (4 : ℝ) ^ N := by positivity
  have hcap : ell * (1024 * ((N : ℝ) + 1) ^ 4 * (4 : ℝ) ^ N) ≤ s :=
    (le_div_iff₀ hden).mp tO
  have tta : 1024 * (2 : ℝ) ^ N ≤
      1024 * ((N : ℝ) + 1) ^ 4 * (4 : ℝ) ^ N := by
    calc
      _ ≤ 1024 * (4 : ℝ) ^ N := by gcongr
      _ ≤ _ := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) N]
  have ttb : 1024 * (N : ℝ) ≤
      1024 * ((N : ℝ) + 1) ^ 4 * (4 : ℝ) ^ N := by
    calc
      _ ≤ 1024 * ((N : ℝ) + 1) ^ 4 := by nlinarith
      _ ≤ _ := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ N + 1 by positivity) 4]
  have aeZR : 1024 * (2 : ℝ) ^ N * ell ≤ s := by
    nlinarith [mul_le_mul_of_nonneg_right tta hell]
  have cPB : 1024 * (N : ℝ) * ell ≤ s := by
    nlinarith [mul_le_mul_of_nonneg_right ttb hell]
  have aeZS : 1024 * ell ≤ s := by nlinarith [mul_le_mul_of_nonneg_right htwo hell]
  have ttc : (2 : ℝ) ^ N * c8O s N = s / 16 := by
    unfold c8O
    field_simp
  constructor
  · nlinarith
  · rw [mul_add, ttc]
    nlinarith
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold BigOperators
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
  {γ : ℝ → Qa ℝ (Fin n)} {I : Set ℝ}
theorem trL
    (afr : ∀ x w : Qa ℝ (Fin n), g.inner x x w = inner ℝ x w)
    (a b : Qa ℝ (Fin n)) : g.inner 0 a b = inner ℝ a b := by
  have hB := (g.afL 0).differentiableAt (by simp)
  have hleft := (hB.hasFDerivAt.clm_apply (hasFDerivAt_id 0)).clm_apply
    (hasFDerivAt_const b 0)
  have hright := (hasFDerivAt_id (0 : Qa ℝ (Fin n))).inner ℝ
    (hasFDerivAt_const b 0)
  have heq : (fun y => g.jd y y b) =ᶠ[𝓝 0]
      (fun y => inner ℝ y b) := Filter.Eventually.of_forall fun y => afr y b
  have hd := congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ => L a)
    (hleft.fderiv.symm.trans (heq.fderiv_eq.trans hright.fderiv))
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply,
    zero_apply, map_zero, zero_add, add_zero, id_eq,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, inner_zero_right,
    jd] at hd
  convert! hd using 1
private theorem og.fG0
    (hγ : g.og γ I) (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    Qh γ (deriv γ t) t ∧ Qh (deriv γ)
      (-ajp g.jd (γ t) (deriv γ t) (deriv γ t)) t := by
  have hcoeff : g.c7 id = g.jd := by
    ext x a b
    simp only [c7, mfderiv_id, jd]
    rfl
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, hcoeff, id_eq] using
    hγ.c73 hI (γ t) (by simp) t ht
theorem og.oay
    (hγ : g.og γ I) (hI : IsOpen I) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ I) (hne : γ a ≠ γ b)
    {t : ℝ} (ht : t ∈ Icc a b) : deriv γ t ≠ 0 := by
  intro hz
  let V := fun s => g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
  have hV (s : ℝ) (hs : s ∈ Icc a b) : Qh V 0 s :=
    hγ.b8X (hsub hs)
  have aBR : V t = 0 := by
    dsimp only [V]
    rw [mfderiv_eq_fderiv]
    change g.cV (γ t) (fderiv ℝ γ t (1 : ℝ)) = 0
    rw [fderiv_eq_smul_deriv, one_smul, hz]
    simp [cV]
  have hzero (s : ℝ) (hs : s ∈ Icc a b) : deriv γ s = 0 := by
    have hv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hV r hr).hasDerivWithinAt)
      (fun r _ => show ‖(0 : ℝ)‖ ≤ 0 by simp) ht hs
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hv
    have hvs : V s = 0 := hv.trans aBR
    dsimp only [V] at hvs
    rw [mfderiv_eq_fderiv] at hvs
    change g.cV (γ s) (fderiv ℝ γ s (1 : ℝ)) = 0 at hvs
    rw [fderiv_eq_smul_deriv, one_smul] at hvs
    by_contra hsne
    have hp : 0 < g.cV (γ s) (deriv γ s) :=
      Real.sqrt_pos.mpr (g.pos _ _ hsne)
    linarith
  have rP := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hγ.fG0 hI (hsub hs)).1.differentiableAt)
    (fun s hs => show ‖deriv γ s‖ ≤ 0 by rw [hzero s hs]; simp)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at rP
  exact hne rP.symm
private theorem og.trM
    (hγ : g.og γ I) (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    Ql ℝ (deriv (fun s => ‖γ s‖ ^ 2)) t := by
  have heq : deriv (fun s => ‖γ s‖ ^ 2) =ᶠ[𝓝 t]
      (fun s => 2 * inner ℝ (γ s) (deriv γ s)) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact ((hγ.fG0 hI hs).1.norm_sq).deriv
  exact (((hγ.fG0 hI ht).1.differentiableAt.inner ℝ
    (hγ.fG0 hI ht).2.differentiableAt).const_mul 2).congr_of_eventuallyEq heq
theorem og.trN
    (D : aO g)
    (afr : ∀ x w : Qa ℝ (Fin n), g.inner x x w = inner ℝ x w)
    (hnorm : ∀ a b : Qa ℝ (Fin n), g.inner 0 a b = inner ℝ a b)
    (hγ : g.og γ I) (hI : IsOpen I)
    {S : Set ℝ} (hS : Convex ℝ S) (hsub : S ⊆ I) {K : ℝ}
    (cQ : ∀ t ∈ S, ‖γ t‖ ≤ Poincare.ODE.Jacobi.a5b K / 4)
    (kq : ∀ t ∈ S, ∀ r ∈ Icc (0 : ℝ) 1, D.iQ (r • γ t) ≤ K) :
    ConvexOn ℝ S (fun t => ‖γ t‖ ^ 2) := by
  apply convexOn_of_deriv2_nonneg hS
  · intro t ht
    exact ((hγ.fG0 hI (hsub ht)).1.continuousAt.norm.pow 2).continuousWithinAt
  · intro t ht
    exact ((hγ.fG0 hI (hsub (interior_subset ht))).1.norm_sq).differentiableAt.differentiableWithinAt
  · intro t ht
    exact (hγ.trM hI
      (hsub (interior_subset ht))).differentiableWithinAt
  · intro t ht
    exact (sq_nonneg _).trans (hγ.oav D afr hnorm hI
      (hsub (interior_subset ht)) (cQ t (interior_subset ht)) (kq t (interior_subset ht)))
theorem og.trO
    (D : aO g)
    (afr : ∀ x w : Qa ℝ (Fin n), g.inner x x w = inner ℝ x w)
    (hnorm : ∀ a b : Qa ℝ (Fin n), g.inner 0 a b = inner ℝ a b)
    (hγ : g.og γ I) (hI : IsOpen I) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ I) (hne : γ a ≠ γ b) {K : ℝ}
    (cQ : ∀ t ∈ Icc a b, ‖γ t‖ ≤ Poincare.ODE.Jacobi.a5b K / 4)
    (kq : ∀ t ∈ Icc a b, ∀ r ∈ Icc (0 : ℝ) 1,
      D.iQ (r • γ t) ≤ K) :
    StrictConvexOn ℝ (Icc a b) (fun t => ‖γ t‖ ^ 2) := by
  apply strictConvexOn_of_deriv2_pos (convex_Icc a b)
  · intro t ht
    exact ((hγ.fG0 hI (hsub ht)).1.continuousAt.norm.pow 2).continuousWithinAt
  · intro t ht
    have ht' := interior_subset ht
    have hpos : 0 < ‖deriv γ t‖ ^ 2 := sq_pos_of_pos
      (norm_pos_iff.mpr (hγ.oay hI hab hsub hne ht'))
    exact hpos.trans_le (hγ.oav D afr hnorm hI
      (hsub ht') (cQ t ht') (kq t ht'))
theorem trP
    (D : aO g)
    (afr : ∀ x w : Qa ℝ (Fin n), g.inner x x w = inner ℝ x w)
    (hnorm : ∀ a b : Qa ℝ (Fin n), g.inner 0 a b = inner ℝ a b)
    {ι : Type*} (s : Finset ι) (q : ι → ℝ → Qa ℝ (Fin n))
    (ow : ∀ i ∈ s, g.og (q i) I) (hI : IsOpen I)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I)
    {j : ι} (hj : j ∈ s) (hne : q j a ≠ q j b) {K : ℝ}
    (cQ : ∀ i ∈ s, ∀ t ∈ Icc a b, ‖q i t‖ ≤ Poincare.ODE.Jacobi.a5b K / 4)
    (kq : ∀ i ∈ s, ∀ t ∈ Icc a b, ∀ r ∈ Icc (0 : ℝ) 1,
      D.iQ (r • q i t) ≤ K) :
    StrictConvexOn ℝ (Icc a b) (fun t => ∑ i ∈ s, ‖q i t‖ ^ 2) := by
  have hc (i : ι) (hi : i ∈ s) := (ow i hi).trN D afr hnorm hI
    (convex_Icc a b) hsub (cQ i hi) (kq i hi)
  have hjc := (ow j hj).trO D afr hnorm hI hab hsub hne
    (cQ j hj) (kq j hj)
  refine ⟨convex_Icc a b, ?_⟩
  intro x hx y hy hxy c d hcpos akF hcd
  have hlt := Finset.sum_lt_sum
    (fun i hi => (hc i hi).2 hx hy hcpos.le akF.le hcd)
    ⟨j, hj, hjc.2 hx hy hxy hcpos akF hcd⟩
  simpa only [Finset.sum_add_distrib, Finset.smul_sum] using hlt
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
  {G : RiemannianMetric n (Qa ℝ (Fin n))}
namespace RiemannianMetric
theorem tsy
    (g : RiemannianMetric n M) (Dg : aO g)
    {e : Qa ℝ (Fin n) → M} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hbound : ∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
      ‖v‖ / 2 ≤ g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ∧
        g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ 3 * ‖v‖ / 2)
    (afr : ∀ x ∈ Metric.ball 0 R, ∀ v,
      g.c7 e x x v = inner ℝ x v) :
    ∃ (G : RiemannianMetric n (Qa ℝ (Fin n))) (DG : aO G),
      (∀ x ∈ Metric.closedBall 0 r,
        G.jd =ᶠ[𝓝 x] g.c7 e) ∧
      (∀ x v : Qa ℝ (Fin n), ‖v‖ / 2 ≤ G.cV x v ∧
        G.cV x v ≤ 3 * ‖v‖ / 2) ∧
      (∀ x v, G.inner x x v = inner ℝ x v) ∧
      (∀ x, R ≤ ‖x‖ → G.jd x = innerSL ℝ) ∧
      ∀ x ∈ Metric.closedBall 0 r, DG.iQ x = Dg.iQ (e x) := by
  obtain ⟨G, hag, hnorm, dMg, hflat⟩ :=
    trV g hr hrR he hbound afr
  let DG := G.a6k
  refine ⟨G, DG, hag, hnorm, dMg, hflat, ?_⟩
  intro x hx
  have hxR : x ∈ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hrR hx
  exact DG.oaz Dg
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hxR)) (hag x hx)
end RiemannianMetric
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ttI
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    {K C : ℝ} (hK : 0 ≤ K) (kq : ∀ x : M, D.iQ x ≤ K)
    (hC : 0 < C) (hCK : C ≤ Poincare.ODE.Jacobi.a5b K)
    {S : Set M} (hS : Qi S) (hSne : S.Nonempty) :
    ∃ p ∈ S, 0 < g.aVj hc C p ∧
      ∀ q ∈ S, g.aVj hc C p ≤ g.aVj hc C q := by
  have hlsc := g.nQu D hc hK kq hC hCK
  obtain ⟨p, hp, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hSne hS
    (hlsc.lowerSemicontinuousOn S)
  exact ⟨p, hp, g.jnF hc hC p, hmin⟩
theorem sC8
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    {K C : ℝ} (hK : 0 ≤ K) (kq : ∀ x : M, D.iQ x ≤ K)
    (hC : 0 < C) (hCK : C ≤ Poincare.ODE.Jacobi.a5b K)
    {S : Set M} (hS : Qi S) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ S, r ≤ g.aVj hc C p := by
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · subst S
    exact ⟨1, zero_lt_one, by simp⟩
  · obtain ⟨p, _, hp, hmin⟩ :=
      g.ttI D hc hK kq hC hCK hS hSne
    exact ⟨g.aVj hc C p, hp, hmin⟩
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem oa4
    (g : RiemannianMetric n M) (hc : mC g) {C : ℝ}
    (hC : 0 ≤ C) (p : M) {v : Qa ℝ (Fin n)}
    (hv : g.cV p v < g.aVj hc C p) :
    g.edist p (g.a91 hc p v) = ENNReal.ofReal (g.cV p v) := by
  let R := C + 1
  have hR : 0 < R := by dsimp [R]; linarith
  have hρR : g.aVj hc C p ≤ R :=
    (g.oa8 hc hC p).trans (by dsimp [R]; linarith)
  obtain ⟨L, e, hL, _, he0, hed, ow⟩ :=
    g.fGW hc p hR
  have hnorm : g.cV p v = ‖L.symm v‖ := by
    simpa using g.d4S p L hL (L.symm v)
  have hvρ : L.symm v ∈ Metric.ball 0 (g.aVj hc C p) := by
    simpa [hnorm] using hv
  have hρ : 0 < g.aVj hc C p := (Real.sqrt_nonneg _).trans_lt hv
  have hcover := Poincare.aCt.fb8 g p hR
    (g.aLd hc p R) L e hL he0 hed
    (fun w hw => (ow w hw).1)
  have hmin := (g.jnx p hρ hρR hcover
    (fun w hw => by
      have h := ((ow w (Metric.ball_subset_ball hρR hw)).2 1 (by simp)).2
      simpa using h)
    (g.obb hc p hR hC hρR
      le_rfl L e hL he0 hed (fun w hw => (ow w hw).1))).2 (L.symm v) hvρ
  have heq := g.eKD hc p hR L e he0 hed
    (fun w hw => (ow w hw).1) (Metric.ball_subset_ball hρR hvρ)
  simp only [L.apply_symm_apply] at heq
  rw [heq, hnorm]
  exact hmin
omit [T3Space M] in
private theorem ckU (g : RiemannianMetric n M) (p : M)
    (t : ℝ) (v : Qa ℝ (Fin n)) :
    g.cV p (t • v) = |t| * g.cV p v := by
  simp only [cV, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
theorem oa5
    (g : RiemannianMetric n M) (hc : mC g) (p : M)
    (v : Qa ℝ (Fin n)) (t : ℝ) :
    g.a91 hc p (t • v) = g.a5c hc p v t := by
  obtain ⟨ow, hp, hd⟩ := g.b4y hc p v
  have jg : g.og (fun s => g.a5c hc p v (t * s))
      (Icc (0 : ℝ) 1) := fun s _ => ow.comp_mul t s (mem_univ _)
  have hds : Qh (fun s => extChartAt (𝓡 n) p
      (g.a5c hc p v (t * s))) (t • v) 0 := by
    have hd' : Qh (fun s => extChartAt (𝓡 n) p
        (g.a5c hc p v s)) v (t * 0) := by simpa using hd
    simpa only [Function.comp_def, id_eq, mul_one] using
      hd'.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul t)
  simpa only [mul_one] using g.hK7 hc p (t • v)
    jg (by simpa using hp) hds
theorem kUI
    (g : RiemannianMetric n M) (hc : mC g) (p : M)
    (v : Qa ℝ (Fin n)) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    g.edist (g.a5c hc p v s) (g.a5c hc p v t) ≤
      ENNReal.ofReal (|s - t| * g.cV p v) := by
  obtain ⟨ow, hp, hd⟩ := g.b4y hc p v
  have cqJ : g.og (g.a5c hc p v) (Icc (0 : ℝ) 1) :=
    fun u _ => ow u (mem_univ u)
  apply Poincare.aCt.fDK g cqJ _ hs ht
  intro u hu
  exact (Poincare.aCt.enu g cqJ hu
    (by simp : (0 : ℝ) ∈ Icc 0 1)).trans
    (Poincare.aCt.eH6 g cqJ (by simp) hp hd).symm
private theorem obd
    (g : RiemannianMetric n M) (hc : mC g) {C : ℝ}
    (hC : 0 ≤ C) (p : M) {v w : Qa ℝ (Fin n)}
    (heq : g.a91 hc p v = g.a91 hc p w)
    (hlt : g.cV p w < g.cV p v) :
    g.aVj hc C p ≤ (g.cV p v + g.cV p w) / 2 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let a := g.cV p v
  let b := g.cV p w
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha : 0 < a := hb.trans_lt hlt
  by_contra hnot
  have hmr : (a + b) / 2 < g.aVj hc C p := lt_of_not_ge hnot
  have hma : (a + b) / 2 < a := by linarith
  obtain ⟨s, hms, hs⟩ := exists_between (lt_min hma hmr)
  have hsa : s < a := hs.trans_le (min_le_left _ _)
  have hsr : s < g.aVj hc C p := hs.trans_le (min_le_right _ _)
  have agR : 0 < s := by linarith
  have ht : s / a ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg agR.le ha.le, (div_le_one ha).mpr hsa.le⟩
  have hnorm : g.cV p ((s / a) • v) = s := by
    rw [ckU, abs_of_nonneg ht.1]
    change s / a * a = s
    exact div_mul_cancel₀ s ha.ne'
  have hmin := g.oa4
    hc hC p (by rw [hnorm]; exact hsr)
  rw [g.oa5, hnorm] at hmin
  have tO := g.kUI hc p w
    (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
  have eKE : g.edist p (g.a91 hc p v) ≤ ENNReal.ofReal b := by
    rw [heq]
    simpa only [a91, (g.b4y hc p w).2.1,
      sub_zero, zero_sub, abs_neg, abs_one, one_mul] using tO
  have htail := g.kUI hc p v
    (by simp : (1 : ℝ) ∈ Icc 0 1) ht
  have cfi : g.edist (g.a91 hc p v) (g.a5c hc p v (s / a)) ≤
      ENNReal.ofReal (a - s) := by
    have halg : |1 - s / a| * a = a - s := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
      field_simp
    change g.edist (g.a91 hc p v) (g.a5c hc p v (s / a)) ≤
      ENNReal.ofReal (|1 - s / a| * a) at htail
    rw [halg] at htail
    exact htail
  have adp : g.edist p (g.a5c hc p v (s / a)) ≤
      ENNReal.ofReal b + ENNReal.ofReal (a - s) :=
    (edist_triangle p (g.a91 hc p v)
      (g.a5c hc p v (s / a))).trans (add_le_add eKE cfi)
  rw [hmin, ← ENNReal.ofReal_add hb (sub_nonneg.mpr hsa.le)] at adp
  have hsle : s ≤ b + (a - s) :=
    (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp adp
  linarith
theorem ttL
    (g : RiemannianMetric n M) (hc : mC g) {C : ℝ}
    (hC : 0 ≤ C) (p : M) {v w : Qa ℝ (Fin n)}
    (hne : v ≠ w) (heq : g.a91 hc p v = g.a91 hc p w) :
    g.aVj hc C p ≤ (g.cV p v + g.cV p w) / 2 := by
  rcases lt_trichotomy (g.cV p v) (g.cV p w) with hlt | he | hgt
  · have h := g.obd hc hC p heq.symm hlt
    simpa only [add_comm] using h
  · have h := g.oa9 hc hC p hne heq
    rw [he, max_self] at h
    linarith
  · exact g.obd hc hC p heq hgt
theorem oa6
    (g : RiemannianMetric n M) (hc : mC g) {C R : ℝ}
    (hC : 0 ≤ C) (p : M)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (e : Qa ℝ (Fin n) → M) (he0 : e 0 = p)
    (hed : Qw (fun v => extChartAt (𝓡 n) p (e v)) L.toContinuousLinearMap 0)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t : ℝ | t • v ∈ Metric.ball 0 R})
    (afr : ∀ z ∈ Metric.ball 0 R, ∀ a : Qa ℝ (Fin n),
      g.inner (e z) (mfderiv (𝓡 n) (𝓡 n) e z z)
        (mfderiv (𝓡 n) (𝓡 n) e z a) = inner ℝ z a)
    {v w : Qa ℝ (Fin n)}
    (hv : v ∈ Metric.ball 0 R) (hw : w ∈ Metric.ball 0 R)
    (hne : v ≠ w) (heq : e v = e w) :
    g.aVj hc C (e v) ≤ (‖v‖ + ‖w‖) / 2 := by
  have ahG (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball 0 R) :
      g.og (fun t : ℝ => e (t • z)) (Icc (0 : ℝ) 1) := by
    intro t ht
    apply ow z hz t
    simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)).trans_lt (by simpa using hz)
  have yP (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball 0 R) :
      Qh (fun t : ℝ => extChartAt (𝓡 n) (e z) (e (t • z)))
        (mfderiv (𝓡 n) (𝓡 n) e z z) 1 := by
    have hd := jnD
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
    have hd' : Qw (fun x => extChartAt (𝓡 n) (e z) (e x))
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) e z) ((1 : ℝ) • z) := by simpa using hd
    simpa only [Function.comp_def, id_eq, one_smul] using!
      hd'.comp_hasDerivAt 1 ((hasDerivAt_id (1 : ℝ)).smul_const z)
  have z5 (z : Qa ℝ (Fin n)) :
      Qh (fun t : ℝ => extChartAt (𝓡 n) p (e (t • z))) (L z) 0 := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, one_smul, id_eq] using
      hed.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℝ)).smul_const z) (by simp)
  have ttM : mfderiv (𝓡 n) (𝓡 n) e v v ≠ mfderiv (𝓡 n) (𝓡 n) e w w := by
    intro abx
    have htw : Qh (fun t : ℝ => extChartAt (𝓡 n) (e v) (e (t • w)))
        (mfderiv (𝓡 n) (𝓡 n) e w w) 1 := by rw [heq]; exact yP w hw
    have acP := (ahG v hv).b4f (ahG w hw)
      (convex_Icc (0 : ℝ) 1).isPreconnected (t₀ := 1) (by simp) (e v)
      (by simp)
      (by simpa using heq) ((yP v hv).deriv.trans (abx.trans htw.deriv.symm))
    have hder := ((acP 0 (by simp)).fun_comp (extChartAt (𝓡 n) p)).deriv_eq
    simp only [Function.comp_def] at hder
    rw [(z5 v).deriv, (z5 w).deriv] at hder
    exact hne (L.injective hder)
  have ano (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball 0 R) :
      g.a91 hc (e z) (-mfderiv (𝓡 n) (𝓡 n) e z z) = p := by
    have hrev : g.og (fun t : ℝ => e ((-1 * t + 1) • z))
        (Icc (0 : ℝ) 1) := by
      intro t ht
      apply (ahG z hz).bip (-1) 1 t
      change -1 * t + 1 ∈ Icc (0 : ℝ) 1
      constructor <;> linarith [ht.1, ht.2]
    have hd := jnD
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
    have hd' : Qw (fun x => extChartAt (𝓡 n) (e z) (e x))
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) e z) ((-(1 : ℝ) * 0 + 1) • z) := by simpa using hd
    have hs : Qh (fun t : ℝ => (-1 * t + 1) • z) (-z) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-1)).add_const 1).smul_const z
    have ttN : Qh (fun t : ℝ => extChartAt (𝓡 n) (e z)
        (e ((-1 * t + 1) • z))) (-mfderiv (𝓡 n) (𝓡 n) e z z) 0 := by
      simpa only [Function.comp_def, map_neg] using! hd'.comp_hasDerivAt 0 hs
    have h := g.hK7 hc (e z)
      (-mfderiv (𝓡 n) (𝓡 n) e z z) hrev (by simp) ttN
    simpa [he0] using h
  have biL :
      g.a91 hc (e v) (-mfderiv (𝓡 n) (𝓡 n) e v v) =
        g.a91 hc (e v) (-mfderiv (𝓡 n) (𝓡 n) e w w) := by
    have ttO : g.a91 hc (e v) (-mfderiv (𝓡 n) (𝓡 n) e w w) = p := by
      rw [heq]
      exact ano w hw
    exact (ano v hv).trans ttO.symm
  have hnorm (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball 0 R) :
      g.cV (e z) (-mfderiv (𝓡 n) (𝓡 n) e z z) = ‖z‖ := by
    simp only [cV, map_neg, neg_apply, neg_neg, afr z hz z,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  have h := g.ttL hc hC (e v)
    (fun h => ttM (neg_injective h)) biL
  rw [hnorm v hv] at h
  have fG4 : g.cV (e v) (-mfderiv (𝓡 n) (𝓡 n) e w w) = ‖w‖ := by
    rw [heq]
    exact hnorm w hw
  rwa [fG4] at h
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.hIy
open aOe ah8 abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem hIZ
    (g : RiemannianMetric n M) {q : ℝ → M}
    {V : (t : ℝ) → Qb (𝓡 n) (q t)} {a b t : ℝ}
    (hq : Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ q (a * t + b))
    (hV : Ql ℝ (af5 q (q (a * t + b)) V) (a * t + b)) :
    afs g (fun s => q (a * s + b))
      (fun s => V (a * s + b)) 1 t =
      a • afs g q V 1 (a * t + b) := by
  let c := extChartAt (𝓡 n) (q (a * t + b))
  have aak := (crr hq (mem_extChartAt_source _)).differentiableAt
    (by simp)
  have u7 : Qh (fun s : ℝ => a * s + b) a t := by
    simpa only [mul_one, id_eq] using! ((hasDerivAt_id t).const_mul a).add_const b
  have h := hhP
    (aaZ (g.c7 c.symm))
    (c := fun s => a * s + b) (t := t) aak hV u7
  unfold afs
  dsimp only
  change (mfderiv (𝓡 n) (𝓡 n) c (q (a * t + b))).inverse
      (aco _ ((c ∘ q) ∘ (fun s => a * s + b))
        ((af5 q (q (a * t + b)) V) ∘ (fun s => a * s + b)) 1 t) = _
  rw [h]
  simp only [aco, fderiv_eq_smul_deriv, one_smul, map_smul,
    smul_apply, ← smul_add]
  rfl
theorem trl
    (g : RiemannianMetric n M) (q : ℝ → M)
    (V : (t : ℝ) → Qb (𝓡 n) (q t)) (a t : ℝ) :
    afs g q (fun s => a • V s) 1 t =
      a • afs g q V 1 t := by
  unfold afs aco
  simp only [map_smul]
  rw [show (fun s => a • mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (q t)) (q s)
      (V s)) = a • (fun s => mfderiv (𝓡 n) (𝓡 n)
        (extChartAt (𝓡 n) (q t)) (q s) (V s)) from rfl,
    fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply, ← smul_add, map_smul]
theorem kUf
    (g : RiemannianMetric n M) {q : ℝ → M} {I : Set ℝ}
    {V : (t : ℝ) → Qb (𝓡 n) (q t)} {a b t : ℝ}
    (hI : IsOpen I) (hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I)
    (hV : ∀ s ∈ I, Qn ℝ ∞ (af5 q (q s) V) s)
    (ht : a * t + b ∈ I) :
    afs g (fun s => q (a * s + b))
      (afs g (fun s => q (a * s + b))
        (fun s => V (a * s + b)) 1) 1 t =
      a ^ 2 • afs g q (afs g q V 1) 1
        (a * t + b) := by
  have iJ : ∀ᶠ s in 𝓝 t, a * s + b ∈ I :=
    (show ContinuousAt (fun s : ℝ => a * s + b) t by fun_prop).preimage_mem_nhds
      (hI.mem_nhds ht)
  have heq : afs g (fun s => q (a * s + b))
      (fun s => V (a * s + b)) 1 =ᶠ[𝓝 t]
      (fun s => a • afs g q V 1 (a * s + b)) := by
    filter_upwards [iJ] with s hs
    exact hIZ g (hq.contMDiffAt (hI.mem_nhds hs))
      ((hV _ hs).differentiableAt (by simp))
  rw [g.g7B _ heq,
    trl]
  rw [hIZ g (hq.contMDiffAt (hI.mem_nhds ht))
    ((djR g hI hq hV ht
      (mem_extChartAt_source _)).differentiableAt (by simp)), smul_smul, pow_two]
theorem gql {q : ℝ → M} {a b t : ℝ}
    (hq : Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ q (a * t + b)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => q (a * s + b)) t 1 =
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q (a * t + b) 1 := by
  have hp : Qh (fun s : ℝ => a * s + b) a t := by
    simpa only [mul_one, id_eq] using! ((hasDerivAt_id t).const_mul a).add_const b
  have hd := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 n) t
      (hq.mdifferentiableAt (by simp)) hp.differentiableAt.mdifferentiableAt)
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (q ∘ (fun s => a * s + b)) t 1 =
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q (a * t + b)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => a * s + b) t 1) at hd
  have hp' : fderiv ℝ (fun s : ℝ => a * s + b) t 1 = a := by
    rw [fderiv_eq_smul_deriv, one_smul, hp.deriv]
  erw [mfderiv_eq_fderiv, hp'] at hd
  exact hd.trans (by simpa only [smul_eq_mul, mul_one] using
    (mfderiv          𝓘(ℝ, ℝ) (𝓡 n) q (a * t + b)).map_smul a (1 : ℝ))
private theorem trm (g : RiemannianMetric n M) (D : aO g)
    (x : M) (u v : Qb (𝓡 n) x) :
    D.curvature x u (-v) (-v) = D.curvature x u v v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  change D.jW x u (-v) w (-v) = D.jW x u v w v
  rw [show -v = (-1 : ℝ) • v by simp,
    D.bxr, D.bst]
  ring
theorem oak [T2Space M]
    (g : RiemannianMetric n M) (D : aO g) {γ : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → Qb (𝓡 n) (γ t)} {a b c C : ℝ}
    (ha : a < 0) (hb : 1 < b) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hI : IsOpen I) (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    (ow : g.og γ I) (hsub : Icc a b ⊆ I)
    (hJ : ∀ t ∈ I, Qn ℝ ∞ (af5 γ (γ t) J) t)
    (hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g γ (afs g γ J 1) 1 t =
        -D.curvature (γ t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1))
    (hJ1 : J 1 = 0) (eKx : afs g γ J 1 1 ≠ 0)
    (hC : 0 < C)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = C)
    (hmin : g.edist (γ 0) (γ 1) = ENNReal.ofReal C) : J c ≠ 0 := by
  let f : ℝ → ℝ := fun s => -1 * s + 1
  let γr := γ ∘ f
  let Jr : (t : ℝ) → Qb (𝓡 n) (γr t) := fun t => J (f t)
  let Ir := f ⁻¹' I
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hIr : IsOpen Ir := hI.preimage hf.continuous
  have hγr : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γr Ir :=
    hγ.comp hf.contMDiff.contMDiffOn (fun _ ht => ht)
  have eot : Icc (1 - b) (1 - a) ⊆ Ir := by
    intro t ht
    apply hsub
    dsimp [f]
    constructor <;> linarith [ht.1, ht.2]
  have h01 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ∈ Icc (0 : ℝ) 1 := by
    dsimp [f]
    constructor <;> linarith [ht.1, ht.2]
  have hI3 : Icc (0 : ℝ) 1 ⊆ I :=
    fun t ht => hsub ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
  have hJr : ∀ t ∈ Ir, Qn ℝ ∞ (af5 γr (γr t) Jr) t := by
    intro t ht
    exact (hJ (f t) ht).comp t hf.contDiffAt
  have trn : g.og γr Ir := ow.bip (-1) 1
  have tro : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g γr (afs g γr Jr 1) 1 t =
        -D.curvature (γr t) (Jr t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γr t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γr t 1) := by
    intro t ht
    have hqt := hγ.contMDiffAt (hI.mem_nhds (hI3 (h01 t ht)))
    dsimp only [γr, Jr, Function.comp_def, f]
    rw [kUf g hI hγ hJ (hI3 (h01 t ht))]
    norm_num only [neg_one_sq, one_smul]
    rw [hjac _ (h01 t ht), gql hqt]
    simp only [neg_smul, one_smul, trm]
    rfl
  have trp : Jr 0 = 0 := by
    change (J (-1 * 0 + 1) : EuclideanSpace ℝ (Fin n)) = 0
    rw [show (-1 : ℝ) * 0 + 1 = 1 by ring]
    exact hJ1
  have trq : afs g γr Jr 1 0 ≠ 0 := by
    have hq := hγ.contMDiffAt (hI.mem_nhds (hI3 (show (1 : ℝ) ∈ Icc 0 1 by simp)))
    have hd := hIZ g (a := -1) (b := 1) (t := 0)
      (by simpa using hq) (by simpa using (hJ 1 (hI3 (by simp))).differentiableAt (by simp))
    dsimp only [γr, Jr, Function.comp_def, f]
    rw [hd]
    change ((-1 : ℝ) • afs g γ J 1 (-1 * 0 + 1) :
      Qa ℝ (Fin n)) ≠ 0
    rw [show (-1 : ℝ) * 0 + 1 = 1 by ring]
    simpa using eKx
  have trr : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (γr t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γr t 1) = C := by
    intro t ht
    have hqt := hγ.contMDiffAt (hI.mem_nhds (hI3 (h01 t ht)))
    dsimp only [γr, Function.comp_def, f]
    rw [gql hqt]
    simpa only [neg_smul, one_smul, RiemannianMetric.cV, map_neg,
      neg_apply, neg_neg] using oM (f t) (h01 t ht)
  have jnq : g.edist (γr 0) (γr 1) = ENNReal.ofReal C := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hcomm : g.edist (γ 1) (γ 0) = g.edist (γ 0) (γ 1) :=
      Manifold.riemannianEDist_comm
    simpa [γr, f] using hcomm.trans hmin
  have hn := Conjugate.kUh g D
    (a := 1 - b) (b := 1 - a) (c := 1 - c)
    (by linarith) (by linarith) (by constructor <;> linarith [hc.1, hc.2])
    hIr hγr trn eot hJr tro trp trq hC trr jnq
  change (J (-1 * (1 - c) + 1) : EuclideanSpace ℝ (Fin n)) ≠ 0 at hn
  rw [show -1 * (1 - c) + 1 = c by ring] at hn
  exact hn
end PoincareMT.hIy
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin (m + 1))) M] [Qe (𝓡 (m + 1)) ∞ M]
theorem oaf
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    {e : Qa ℝ (Fin (m + 1)) → M}
    {U : Set (Qa ℝ (Fin (m + 1)))}
    (hU : IsOpen U) (h0 : (0 : Qa ℝ (Fin (m + 1))) ∈ U)
    (he : Qf (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e U)
    (ow : ∀ v ∈ U, g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : Qa ℝ (Fin (m + 1)),
      g.inner (e 0) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 u)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 v) = inner ℝ u v)
    (θ : Qa ℝ (Fin (m + 1))) (hθ : ‖θ‖ = 1)
    {b t k : ℝ} (hb : 0 < b) (ht : t ∈ Ioo 0 b) (hk : 0 ≤ k)
    (hsub : ∀ s ∈ Icc 0 b, s • θ ∈ U)
    (hi : ∀ s ∈ Icc 0 b,
      Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (s • θ)))
    (m5 : ∀ s ∈ Ioo 0 b, ∀ v : Qb (𝓡 (m + 1)) (e (s • θ)),
      -(m : ℝ) * k ^ 2 * g.inner (e (s • θ)) v v ≤ D.e4 (e (s • θ)) v v)
    (B : Qu (Qa ℝ (Fin (m + 1))) M)
    (heB : EqOn e B B.source)
    (hB : Qf (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ B B.source)
    (hBi : Qf (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ B.symm B.target)
    (htB : t • θ ∈ B.source)
    (afr : ∀ᶠ y in 𝓝 (t • θ), ∀ v : Qa ℝ (Fin (m + 1)),
      g.inner (e y) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e y y)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e y v) = inner ℝ y v) :
    D.laplacian (fun y => ‖B.symm y‖) (e (t • θ)) ≤ (m : ℝ) / t + (m : ℝ) * k := by
  have ht' : t ∈ Icc 0 b := ⟨ht.1.le, ht.2.le⟩
  have hρ := g.aFq
    (he.contMDiffAt (hU.mem_nhds (hsub t ht'))) (hi t ht')
  exact g.tqR D hm θ hθ ht hk
    (hρ.1.differentiableAt (by simp)) hρ.2
    (fun u hu v hv huv => g.kUc D hm hU h0 he ow
      d7 θ hθ hb (sq_nonneg k) hsub hi m5 hu hv huv)
    B heB hB hBi htB afr
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ocm
    (g : RiemannianMetric n M) {p x : M} {ε : ℝ} (hε : 0 < ε)
    {γ : ℝ → M} (hγ : g.og γ (Ioo (-ε) (1 + ε)))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = x)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p x)
    {δ : ℝ} (hδ : 0 < δ) (aqE : δ ≤ 1 / 2)
    {R : ℝ} (hR : (g.edist p x).toReal < R)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (e : Qa ℝ (Fin n) → M)
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) (γ δ)).symm
      (extChartAt (𝓡 n) (γ δ) (γ δ)) (L v) (L w) = inner ℝ v w)
    (he0 : e 0 = γ δ)
    (hed : Qw (fun v => extChartAt (𝓡 n) (γ δ) (e v))
      L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R}) :
    ∃ v : Qa ℝ (Fin n),
      v ∈ Metric.ball 0 R ∧ ‖v‖ = (1 - δ) * (g.edist p x).toReal ∧ e v = x ∧
      (g.edist p (γ δ)).toReal + ‖v‖ = (g.edist p x).toReal ∧
      (∀ t ∈ Icc (-δ / (1 - δ)) 1,
        (fun s : ℝ => e (s • v)) =ᶠ[𝓝 t] (fun s => γ ((1 - δ) * s + δ))) := by
  have hδ1 : δ < 1 := by linarith
  have hc : 0 < 1 - δ := sub_pos.mpr hδ1
  have ocq : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, hδ1.le⟩
  let q := γ δ
  let η := fun t : ℝ => γ ((1 - δ) * t + δ)
  have hη : g.og η (Ioo (-ε) (1 + ε)) := by
    intro t ht
    exact hγ.bip (1 - δ) δ t
      ⟨by dsimp; nlinarith [ht.1], by dsimp; nlinarith [ht.2]⟩
  have hη0 : η 0 = q := by simp [η, q]
  have hη1 : η 1 = x := by simpa [η] using hγ1
  have hunit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 - δ) * t + δ ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hqx : g.edist q x = ENNReal.ofReal (1 - δ) * g.edist p x := by
    have h := hmin δ ocq 1 (by norm_num)
    simpa only [hγ1, abs_of_nonpos (sub_nonpos.mpr hδ1.le), neg_sub] using h
  have bRU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (η s) (η t) = ENNReal.ofReal |s - t| * g.edist q x := by
    intro s hs t ht
    dsimp only [η]
    rw [hmin _ (hunit hs) _ (hunit ht), hqx,
      show (1 - δ) * s + δ - ((1 - δ) * t + δ) =
        (1 - δ) * (s - t) by ring, abs_mul, abs_of_pos hc,
      ENNReal.ofReal_mul hc.le]
    ring
  let w := deriv (fun t => extChartAt (𝓡 n) q (η t)) 0
  let v := L.symm w
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have hw : Qh (fun t => extChartAt (𝓡 n) q (η t)) w 0 :=
    (hη.aQV h0 q
      (by simpa only [hη0] using mem_extChartAt_source q)).1
  have hLv : L v = w := L.apply_symm_apply w
  have hnorm : g.cV q w = ‖v‖ := by
    rw [← hLv]
    unfold cV
    rw [← g.bHH q (L v) (L v), hL,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  have oM := hη.bxn hε hη0 hw bRU
  rw [hnorm, hqx] at oM
  have aB7 : ‖v‖ = (1 - δ) * (g.edist p x).toReal := by
    have h := congrArg ENNReal.toReal oM
    simpa only [ENNReal.toReal_ofReal (norm_nonneg v), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le] using h
  have hv : v ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right, aB7]
    have hn := ENNReal.toReal_nonneg (a := g.edist p x)
    nlinarith
  have oL : g.og η (Icc (-δ / (1 - δ)) 1) := by
    intro t ht
    have hlo : -δ ≤ t * (1 - δ) := (div_le_iff₀ hc).mp ht.1
    exact hγ.bip (1 - δ) δ t
      ⟨by dsimp; nlinarith, by dsimp; nlinarith [ht.2]⟩
  have hrad : g.og (fun t : ℝ => e (t • v))
      (Icc (-δ / (1 - δ)) 1) := by
    intro t ht
    apply ow v hv t
    change t • v ∈ Metric.ball 0 R
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hlo : -1 ≤ -δ / (1 - δ) := (le_div_iff₀ hc).mpr (by linarith)
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨hlo.trans ht.1, ht.2⟩
    exact (mul_le_mul_of_nonneg_right ht' (norm_nonneg v)).trans_lt
      (by simpa only [one_mul, Metric.mem_ball, dist_zero_right] using hv)
  have kUm : Qh (fun t : ℝ => extChartAt (𝓡 n) q (e (t • v))) w 0 := by
    have dyS : Qh (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hcomp := hed.comp_hasDerivAt_of_eq 0 dyS (by simp)
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, hLv] using hcomp
  have hz : (0 : ℝ) ∈ Icc (-δ / (1 - δ)) 1 :=
    ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) hc.le, by norm_num⟩
  have heq := hrad.b4f oL (convex_Icc _ _).isPreconnected
    (t₀ := 0) hz q
    (by simpa only [zero_smul, he0] using mem_extChartAt_source q)
    (by simpa only [zero_smul, he0] using hη0.symm)
    (kUm.deriv.trans hw.deriv.symm)
  refine ⟨v, hv, aB7, ?_, ?_, heq⟩
  · simpa only [one_smul, hη1] using
      (heq 1 ⟨hz.1.trans (by norm_num), le_rfl⟩).self_of_nhds
  · have hpq : g.edist p q = ENNReal.ofReal δ * g.edist p x := by
      have h := hmin 0 (by norm_num) δ ocq
      simpa only [hγ0, zero_sub, abs_neg, abs_of_pos hδ] using h
    rw [hpq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, aB7]
    ring
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
open aOe ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem kUn
    (g : RiemannianMetric n M) (D : aO g) {p : M} {R : ℝ}
    {e : Qa ℝ (Fin n) → M}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R)) (he0 : e 0 = p)
    (oC : (mfderiv (𝓡 n) (𝓡 n) e 0).IsInvertible)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    (oM : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1) = ‖v‖)
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hv0 : v ≠ 0)
    {q : ℝ} (hq : 1 < q) (hqR : q * ‖v‖ < R)
    (hmin : g.edist p (e (q • v)) = ENNReal.ofReal (q * ‖v‖)) :
    (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := by
  apply fGY
  apply (injective_iff_map_eq_zero _).mpr
  change ∀ w : EuclideanSpace ℝ (Fin n), mfderiv (𝓡 n) (𝓡 n) e v w = 0 → w = 0
  intro w hw
  by_contra hw0
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let z := q • v
  have hz : z ∈ Metric.ball 0 R := by
    simpa only [z, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hq0.le]
      using hqR
  have hz0 : z ≠ 0 := smul_ne_zero hq0.ne' hv0
  let I : Set ℝ := {t : ℝ | t • z ∈ Metric.ball 0 R}
  let γ : ℝ → M := fun t => e (t • z)
  let J : (t : ℝ) → Qb (𝓡 n) (γ t) :=
    fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (t • (z + s • w))) 0 1
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg v)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
  have as4 : Qj (𝓡 n) (𝓡 n) ∞ e 0 :=
    he.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hR))
  have hI : IsOpen I := Metric.isOpen_ball.preimage (by fun_prop)
  have hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I := by
    apply he.comp
    · apply contMDiffOn_iff_contDiffOn.mpr
      fun_prop
    · exact fun _ ht => ht
  have hJ : ∀ t ∈ I, Qn ℝ ∞ (af5 γ (γ t) J) t := by
    intro t ht
    exact kUj z w
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds ht)) (mem_extChartAt_source _)
  have hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g γ (afs g γ J 1) 1 t =
        -D.curvature (γ t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) := by
    intro t ht
    exact eq_neg_of_add_eq_zero_left (g.g7q D he ow hz w ht)
  have hJ0 : J 0 = 0 := dMn e z w
  have hMh : afs g γ J 1 0 ≠ 0 := by
    rw [g.glx as4 z w]
    intro hzero
    apply hw0
    apply oC.injective
    simpa only [map_zero] using hzero
  have hc : q⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr hq0, (inv_lt_one₀ hq0).mpr hq⟩
  obtain ⟨a, b, ha, hb, hab⟩ := tw7 hz
  have hn := Conjugate.kUh g D ha hb hc hI hγ
    (ow z hz) hab hJ hjac hJ0 hMh (norm_pos_iff.mpr hz0)
    (oM z hz) (by
      simpa only [γ, z, zero_smul, one_smul, he0, norm_smul,
        Real.norm_of_nonneg hq0.le] using hmin)
  apply hn
  have hcv : q⁻¹ • z = v := by
    dsimp only [z]
    rw [smul_smul, inv_mul_cancel₀ hq0.ne', one_smul]
  have hec : Qp (𝓡 n) (𝓡 n) e (q⁻¹ • z) := by
    rw [hcv]
    exact (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp)
  have aaL := em4 z w q⁻¹ hec
  change J q⁻¹ = mfderiv (𝓡 n) (𝓡 n) e (q⁻¹ • z) (q⁻¹ • w) at aaL
  rw [aaL, hcv, map_smul, hw, smul_zero]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Manifold ContDiff Topology Bundle
namespace Poincare.aCt
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qg M] [Qm M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem tvH
    (g : PoincareMT.RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {e : Qa ℝ (Fin n) → M}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hcover : e '' aC2 (fun v => g.edist p (e v)) R = g.ball p R)
    (j8 : g.e6 (e '' aVz
      (aC2 (fun v => g.edist p (e v)) R) R) = 0)
    (hinj : InjOn e
      (aC2 (fun v => g.edist p (e v)) R \
        aVz (aC2 (fun v => g.edist p (e v)) R) R)) :
    g.e6 (g.ball p r) =
      ∫⁻ θ : Metric.sphere (0 : Qa ℝ (Fin n)) 1,
        (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (n - 1)) *
          (aC2 (fun v => g.edist p (e v)) R \
            aVz (aC2 (fun v => g.edist p (e v)) R) R).indicator
            (fun x => ENNReal.ofReal (g.zR e x))
            (t • (θ : Qa ℝ (Fin n)))) ∂volume.toSphere := by
  let S := aC2 (fun v => g.edist p (e v)) R
  let T := aVz S R
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hS : Qs S := by
    apply hL6
    change ContinuousOn (fun v => EDist.edist p (e v)) (Metric.ball 0 R)
    exact continuous_edist.continuousOn.comp
      (continuous_const.continuousOn.prodMk he.continuousOn)
      (fun _ _ => Set.mem_univ _)
  have hball := tvI
    g p hcover j8 hr hrR
  have hSD : Qs (S \ T) :=
    hS.diff (hL7 hS)
  have aA8 := PoincareMT.RiemannianMetric.tvJ
    g hn Metric.isOpen_ball he hSD (fun _ hx => hx.1.1) hinj r
  rw [hball]
  simpa only [S, T] using aA8
theorem oag
    (g : PoincareMT.RiemannianMetric n M) (p : M) (hn : 1 ≤ n) {R : ℝ}
    (hR : 0 < R) (hcompact : Qi (closure (g.ball p R))) :
    ∃ L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
      ∃ e : Qa ℝ (Fin n) → M,
        (∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
          (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w) ∧
        Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R) ∧
        e 0 = p ∧
        Qw (fun v => (extChartAt (𝓡 n) p) (e v))
          L.toContinuousLinearMap 0 ∧
        (∀ v ∈ Metric.ball 0 R,
          g.og (fun t : ℝ => e (t • v))
            {t : ℝ | t • v ∈ Metric.ball 0 R} ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            g.cV (e (t • v))
              (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun u : ℝ => e (u • v)) t 1) = ‖v‖ ∧
            g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t) ∧
        g.e6 (e '' aVz
          (aC2 (fun v => g.edist p (e v)) R) R) = 0 ∧
        InjOn e (aC2 (fun v => g.edist p (e v)) R \
          aVz (aC2 (fun v => g.edist p (e v)) R) R) ∧
        ∀ r : ℝ, 0 < r → r ≤ R →
          g.e6 (g.ball p r) =
            ∫⁻ θ : Metric.sphere (0 : Qa ℝ (Fin n)) 1,
              (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (n - 1)) *
                (aC2 (fun v => g.edist p (e v)) R \
                  aVz
                    (aC2 (fun v => g.edist p (e v)) R) R).indicator
                  (fun x => ENNReal.ofReal (g.zR e x))
                  (t • (θ : Qa ℝ (Fin n)))) ∂volume.toSphere := by
  obtain ⟨L, e, hL, he, he0, hed, ow, j8⟩ :=
    tvK g p hR hcompact
  have hcover := fb8
    g p hR hcompact L e hL he0 hed (fun v hv => (ow v hv).1)
  have hinj := tvy
    g p he0 hed (fun v hv => (ow v hv).1)
    (fun v hv => ((ow v hv).2 0 (by simp)).1)
  exact ⟨L, e, hL, he, he0, hed, ow, j8, hinj,
    fun _ hr hrR => tvH g p hn hr hrR he hcover j8 hinj⟩
end Poincare.aCt
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology Bundle
namespace Poincare.aCt
variable {E : Type*} [Qr E] [NormedSpace ℝ E]
  [Qg E] [Qm E] [FiniteDimensional ℝ E] [Nontrivial E]
theorem tv3 (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) =
      ∫ θ : Metric.sphere (0 : E) 1,
        (∫ t in Ioi (0 : ℝ),
          t ^ (Module.finrank ℝ E - 1) * f (t • (θ : E))) ∂μ.toSphere := by
  have hms : Qs ({0}ᶜ : Set E) :=
    (measurableSet_singleton (0 : E)).compl
  let F : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ :=
    fun p => f ((p.2 : ℝ) • (p.1 : E))
  have jg (x : ({0}ᶜ : Set E)) :
      F (homeomorphUnitSphereProd E x) = f (x : E) := by
    have hn : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp [F, smul_smul, mul_inv_cancel₀ hn]
  have hi : Integrable (f ∘ Subtype.val) (μ.comap (Subtype.val : ({0}ᶜ : Set E) → E)) :=
    (integrableOn_iff_comap_subtypeVal hms).mp hf.integrableOn
  have hcomp : F ∘ homeomorphUnitSphereProd E = f ∘ Subtype.val := by
    funext x
    exact jg x
  have hFi : Integrable F
      (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) :=
    (μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
      (Homeomorph.measurableEmbedding _)).mp (by
        simpa only [hcomp] using hi)
  have fO : (∫ x, f x ∂μ) =
      ∫ x : ({0}ᶜ : Set E), f (x : E) ∂μ.comap Subtype.val := by
    rw [integral_subtype_comap hms, restrict_compl_singleton]
  rw [fO]
  calc
    (∫ x : ({0}ᶜ : Set E), f (x : E) ∂μ.comap Subtype.val) =
        ∫ p, F p ∂(μ.toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
      rw [← μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) F]
      exact integral_congr_ae (Eventually.of_forall fun x => (jg x).symm)
    _ = _ := by
      rw [integral_prod _ hFi]
      apply integral_congr_ae
      filter_upwards [] with θ
      have fG8 : Measurable (fun t : Ioi (0 : ℝ) =>
          ENNReal.ofReal ((t : ℝ) ^ (Module.finrank ℝ E - 1))) := by fun_prop
      rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul fG8
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      calc
        _ = ∫ t : Ioi (0 : ℝ),
            (t : ℝ) ^ (Module.finrank ℝ E - 1) * f ((t : ℝ) • (θ : E))
              ∂Measure.comap Subtype.val volume := by
          apply integral_congr_ae
          filter_upwards [] with t
          rw [ENNReal.toReal_ofReal (pow_nonneg t.property.le _)]
          rfl
        _ = _ := integral_subtype_comap measurableSet_Ioi
          (fun t : ℝ => t ^ (Module.finrank ℝ E - 1) * f (t • (θ : E)))
theorem tv4 (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (r : ℝ) (hf : IntegrableOn f (Metric.ball 0 r) μ) :
    (∫ x in Metric.ball 0 r, f x ∂μ) =
      ∫ θ : Metric.sphere (0 : E) 1,
        (∫ t in Ioo (0 : ℝ) r,
          t ^ (Module.finrank ℝ E - 1) * f (t • (θ : E))) ∂μ.toSphere := by
  have hind := (integrable_indicator_iff measurableSet_ball).mpr hf
  rw [← integral_indicator measurableSet_ball, tv3 μ hind]
  apply integral_congr_ae
  filter_upwards [] with θ
  have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
  rw [← integral_indicator measurableSet_Ioo,
    ← integral_indicator (measurableSet_Ioi (a := (0 : ℝ)))]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · have htpos : 0 < t := ht
    have hnorm : ‖t • (θ : E)‖ = t := by
      rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos htpos]
    by_cases htr : t < r
    · have hmem : t • (θ : E) ∈ Metric.ball (0 : E) r := by
        simpa [Metric.mem_ball, dist_eq_norm, hnorm] using htr
      simp [indicator_of_mem, ht, htr, htpos, hmem, mem_Ioo]
    · have hmem : t • (θ : E) ∉ Metric.ball (0 : E) r := by
        simpa [Metric.mem_ball, dist_eq_norm, hnorm] using htr
      simp [indicator_of_notMem, ht, htr, hmem, mem_Ioo]
  · have hnot : t ∉ Ioo (0 : ℝ) r := fun h => ht h.1
    simp [indicator_of_notMem, ht, hnot]
end Poincare.aCt
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg M] [Qm M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem kUZ
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M}
    {U s : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hs : Qs s) (hsU : s ⊆ U) (hinj : InjOn f s) :
    Measure.map (s.domRestrict f)
      (Measure.comap (Subtype.val : s → Qa ℝ (Fin n))
        (volume.withDensity (fun x => ENNReal.ofReal (g.zR f x)))) =
      g.e6.restrict (f '' s) := by
  have hemb := ContinuousOn.measurableEmbedding hs (hf.continuousOn.mono hsU) hinj
  have hcoe := MeasurableEmbedding.subtype_coe hs
  ext t ht
  rw [hemb.map_apply, hcoe.comap_apply, Measure.restrict_apply ht]
  have hpre : Qs
      ((Subtype.val : s → Qa ℝ (Fin n)) '' ((s.domRestrict f) ⁻¹' t)) :=
    hcoe.measurableSet_image.mpr (hemb.measurable ht)
  rw [withDensity_apply _ hpre]
  rw [← g.gqn hpre
    (fun x hx => ?_) (hinj.mono (Subtype.coe_image_subset _ _))]
  · congr 1
    ext y
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨hz, ⟨z, z.property, rfl⟩⟩
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨⟨x, hx⟩, hy, rfl⟩, rfl⟩
  · exact (hf.contMDiffAt (hU.mem_nhds (hsU (Subtype.coe_image_subset _ _ hx)))).mdifferentiableAt
      (by simp)
theorem tv5
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M}
    {U s : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hs : Qs s) (hsU : s ⊆ U) (hinj : InjOn f s)
    (F : M → ℝ) :
    (∫ y in f '' s, F y ∂g.e6) =
      ∫ x in s, F (f x) * g.zR f x := by
  have hemb := ContinuousOn.measurableEmbedding hs (hf.continuousOn.mono hsU) hinj
  rw [← g.kUZ hU hf hs hsU hinj, hemb.integral_map]
  change (∫ x : s, F (f x) ∂Measure.comap Subtype.val
    (volume.withDensity (fun x => ENNReal.ofReal (g.zR f x)))) = _
  rw [integral_subtype_comap hs (fun x => F (f x))]
  have hρ : Qv (g.zR f) s := fun x hx =>
    (g.hIw
      (hf.contMDiffAt (hU.mem_nhds (hsU hx)))).continuousWithinAt
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (μ := volume) (f := fun x => ENNReal.ofReal (g.zR f x))
    ((ENNReal.continuous_ofReal.comp_continuousOn hρ).aemeasurable hs)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun x => F (f x)) hs]
  apply setIntegral_congr_fun hs
  intro x _
  simp [zR, ENNReal.toReal_ofReal, Real.sqrt_nonneg,
    smul_eq_mul, mul_comm]
theorem kUY
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M}
    {U s : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hs : Qs s) (hsU : s ⊆ U) (hinj : InjOn f s)
    (F : M → ℝ) :
    IntegrableOn F (f '' s) g.e6 ↔
      IntegrableOn (fun x => F (f x) * g.zR f x) s := by
  have hemb := ContinuousOn.measurableEmbedding hs (hf.continuousOn.mono hsU) hinj
  rw [IntegrableOn, ← g.kUZ hU hf hs hsU hinj,
    hemb.integrable_map_iff]
  change Integrable ((fun x => F (f x)) ∘ Subtype.val)
    (Measure.comap (Subtype.val : s → Qa ℝ (Fin n))
      (volume.withDensity (fun x => ENNReal.ofReal (g.zR f x)))) ↔ _
  rw [← integrableOn_iff_comap_subtypeVal hs, IntegrableOn, restrict_withDensity hs]
  have hρ : Qv (g.zR f) s := fun x hx =>
    (g.hIw
      (hf.contMDiffAt (hU.mem_nhds (hsU hx)))).continuousWithinAt
  have hm := ((ENNReal.continuous_ofReal.comp_continuousOn hρ).aemeasurable
    (μ := volume) hs).ennreal_toNNReal
  have h := integrable_withDensity_iff_integrable_smul₀
    (μ := volume.restrict s) (g := fun x => F (f x)) hm
  have hcoe (x : Qa ℝ (Fin n)) :
      ((ENNReal.ofReal (g.zR f x)).toNNReal : ℝ) =
        g.zR f x := by
    change (ENNReal.ofReal _).toReal = _
    exact ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  simpa [IntegrableOn, ENNReal.coe_toNNReal, NNReal.smul_def, hcoe, mul_comm] using h
theorem tv6
    (g : RiemannianMetric n M) (hn : 1 ≤ n)
    {f : Qa ℝ (Fin n) → M}
    {U s : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hs : Qs s) (hsU : s ⊆ U) (hinj : InjOn f s)
    (r : ℝ) {F : M → ℝ}
    (hF : IntegrableOn F (f '' (s ∩ Metric.ball 0 r)) g.e6) :
    (∫ y in f '' (s ∩ Metric.ball 0 r), F y ∂g.e6) =
      ∫ θ : Metric.sphere (0 : Qa ℝ (Fin n)) 1,
        (∫ t in Ioo (0 : ℝ) r, t ^ (n - 1) *
          s.indicator (fun x => F (f x) * g.zR f x)
            (t • (θ : Qa ℝ (Fin n)))) ∂volume.toSphere := by
  have : NeZero n := ⟨by omega⟩
  have hsd : Qs (s ∩ Metric.ball 0 r) :=
    hs.inter Metric.isOpen_ball.measurableSet
  have hFi := (g.kUY hU hf hsd
    (inter_subset_left.trans hsU) (hinj.mono inter_subset_left) F).mp hF
  have hind : IntegrableOn
      (s.indicator (fun x => F (f x) * g.zR f x))
      (Metric.ball 0 r) := by
    rw [IntegrableOn, integrable_indicator_iff hs, IntegrableOn,
      Measure.restrict_restrict hs]
    exact hFi
  rw [g.tv5 hU hf hsd
    (inter_subset_left.trans hsU) (hinj.mono inter_subset_left)]
  have aA8 := Poincare.aCt.tv4
    (volume : Measure (Qa ℝ (Fin n))) r hind
  rw [integral_indicator hs, Measure.restrict_restrict hs] at aA8
  simpa only [finrank_euclideanSpace_fin] using aA8
end PoincareMT.RiemannianMetric
namespace Poincare.aCt
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg M] [Qm M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem jnT
    (g : PoincareMT.RiemannianMetric n M) (p : M)
    {e : Qa ℝ (Fin n) → M} {R r : ℝ}
    (hcover : e '' aC2 (fun v => g.edist p (e v)) R = g.ball p R)
    (j8 : g.e6 (e '' aVz
      (aC2 (fun v => g.edist p (e v)) R) R) = 0)
    (hr : 0 < r) (hrR : r ≤ R) :
    g.ball p r =ᵐ[g.e6]
      e '' ((aC2 (fun v => g.edist p (e v)) R \
        aVz (aC2 (fun v => g.edist p (e v)) R) R) ∩
          Metric.ball 0 r) := by
  let S := aC2 (fun v => g.edist p (e v)) R
  let T := aVz S R
  have himage := jny g p hcover hr hrR
  change e '' (S ∩ Metric.ball 0 r) = g.ball p r at himage
  have jm2 : ∀ᵐ x ∂g.e6, x ∉ e '' T := by
    apply ae_iff.mpr
    simpa only [not_not, T, S, ofPred_mem_eq] using j8
  filter_upwards [jm2] with x hx
  apply propext
  rw [← himage]
  constructor
  · rintro ⟨v, ⟨hvS, hvr⟩, rfl⟩
    exact ⟨v, ⟨⟨hvS, fun hvT => hx ⟨v, hvT, rfl⟩⟩, hvr⟩, rfl⟩
  · rintro ⟨v, ⟨⟨hvS, _⟩, hvr⟩, rfl⟩
    exact ⟨v, ⟨hvS, hvr⟩, rfl⟩
theorem tqY
    (g : PoincareMT.RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {e : Qa ℝ (Fin n) → M}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hcover : e '' aC2 (fun v => g.edist p (e v)) R = g.ball p R)
    (j8 : g.e6 (e '' aVz
      (aC2 (fun v => g.edist p (e v)) R) R) = 0)
    (hinj : InjOn e
      (aC2 (fun v => g.edist p (e v)) R \
        aVz (aC2 (fun v => g.edist p (e v)) R) R))
    {F : M → ℝ} (hF : IntegrableOn F (g.ball p r) g.e6) :
    (∫ x in g.ball p r, F x ∂g.e6) =
      ∫ θ : Metric.sphere (0 : Qa ℝ (Fin n)) 1,
        (∫ t in Ioo (0 : ℝ) r, t ^ (n - 1) *
          (aC2 (fun v => g.edist p (e v)) R \
            aVz (aC2 (fun v => g.edist p (e v)) R) R).indicator
            (fun x => F (e x) * g.zR e x)
            (t • (θ : Qa ℝ (Fin n)))) ∂volume.toSphere := by
  let S := aC2 (fun v => g.edist p (e v)) R
  let T := aVz S R
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hS : Qs S := by
    apply hL6
    change ContinuousOn (fun v => EDist.edist p (e v)) (Metric.ball 0 R)
    exact continuous_edist.continuousOn.comp
      (continuous_const.continuousOn.prodMk he.continuousOn)
      (fun _ _ => Set.mem_univ _)
  have hSD : Qs (S \ T) :=
    hS.diff (hL7 hS)
  have heq := jnT g p hcover j8 hr hrR
  have hFi : IntegrableOn F (e '' ((S \ T) ∩ Metric.ball 0 r)) g.e6 := by
    simpa only [IntegrableOn, Measure.restrict_congr_set heq] using hF
  rw [setIntegral_congr_set heq]
  exact g.tv6 hn Metric.isOpen_ball he hSD
    (fun _ hx => hx.1.1) hinj r hFi
end Poincare.aCt
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin (m + 1))) M] [Qe (𝓡 (m + 1)) ∞ M]
theorem txL
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    {e : Qa ℝ (Fin (m + 1)) → M}
    {U : Set (Qa ℝ (Fin (m + 1)))}
    (hU : IsOpen U) (h0 : (0 : Qa ℝ (Fin (m + 1))) ∈ U)
    (he : Qf (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e U)
    (ow : ∀ v ∈ U, g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : Qa ℝ (Fin (m + 1)),
      g.inner (e 0) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 u)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 v) = inner ℝ u v)
    (θ : Qa ℝ (Fin (m + 1))) (hθ : ‖θ‖ = 1)
    {b : ℝ} (hb : 0 < b) (hsub : ∀ s ∈ Icc 0 b, s • θ ∈ U)
    (hi : ∀ s ∈ Icc 0 b,
      Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (s • θ)))
    (m5 : ∀ s ∈ Ioo 0 b, ∀ v : Qb (𝓡 (m + 1)) (e (s • θ)),
      0 ≤ D.e4 (e (s • θ)) v v)
    {s : ℝ} (hs : s ∈ Ioo 0 b) :
    g.zR e (s • θ) ≤ 1 := by
  have hi0 : Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0) := by
    intro u v huv
    have h := d7 (u - v) (u - v)
    simp only [map_sub, huv, sub_self, map_zero] at h
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)
      (E := Qa ℝ (Fin (m + 1)))).mp h.symm)
  have hρ := (g.aFq
    (he.contMDiffAt (hU.mem_nhds h0)) hi0).1
  have w8 : ContinuousAt (fun t : ℝ => t • θ) 0 := by fun_prop
  have hlim : Tendsto (fun t : ℝ => g.zR e (t • θ))
      (𝓝[>] 0) (𝓝 1) := by
    have hρ' : Qy (g.zR e) ((0 : ℝ) • θ) := by
      simpa only [zero_smul] using hρ.continuousAt
    have H := (hρ'.comp (f := fun t : ℝ => t • θ) w8).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Function.comp_def, zero_smul,
      g.hL8 e d7] using! H
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hs.1)] with t ht hts
  have ht' : t ∈ Ioo 0 b := ⟨ht, hts.trans hs.2⟩
  have h := g.kUc D hm hU h0 he ow d7
    θ hθ hb (κ := 0) le_rfl hsub hi
    (fun r hr v => by simpa using m5 r hr v) ht' hs hts.le
  simp only [fb9] at h
  have htpos : 0 < t := ht
  have hprod : 0 < s ^ m * t ^ m := mul_pos (pow_pos hs.1 m) (pow_pos htpos m)
  nlinarith
theorem txM
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    {e : Qa ℝ (Fin (m + 1)) → M} {R : ℝ} (hR : 0 < R)
    (he : Qf (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e (Metric.ball 0 R))
    (ow : ∀ v ∈ Metric.ball 0 R, g.og (fun s : ℝ => e (s • v))
      {s | s • v ∈ Metric.ball 0 R})
    (d7 : ∀ u v : Qa ℝ (Fin (m + 1)),
      g.inner (e 0) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 u)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 v) = inner ℝ u v)
    (hi : ∀ v ∈ Metric.ball 0 R,
      Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e v))
    (m5 : ∀ x : M, ∀ v : Qb (𝓡 (m + 1)) x, 0 ≤ D.e4 x v v)
    {x : Qa ℝ (Fin (m + 1))} (hx : x ∈ Metric.ball 0 R) :
    g.zR e x ≤ 1 := by
  by_cases hx0 : x = 0
  · subst x
    exact (g.hL8 e d7).le
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hxR : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  let θ := ‖x‖⁻¹ • x
  have hθ : ‖θ‖ = 1 := norm_smul_inv_norm hx0
  have wL : ‖x‖ • θ = x := by
    dsimp [θ]
    rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
  obtain ⟨b, hxb, hbR⟩ := exists_between hxR
  have hb : 0 < b := hxpos.trans hxb
  have hsub (s : ℝ) (hs : s ∈ Icc 0 b) : s • θ ∈ Metric.ball 0 R := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1,
      hθ, mul_one]
    exact hs.2.trans_lt hbR
  have H := g.txL D hm Metric.isOpen_ball
    (Metric.mem_ball_self hR) he ow d7 θ hθ hb hsub
    (fun s hs => hi _ (hsub s hs)) (fun s _ v => m5 _ v) ⟨hxpos, hxb⟩
  simpa only [wL] using H
variable [Qg M] [Qm M] [T3Space M]
theorem txK
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    {e : Qa ℝ (Fin (m + 1)) → M} {R : ℝ} (hR : 0 < R)
    (he : Qf (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e (Metric.ball 0 R))
    (ow : ∀ v ∈ Metric.ball 0 R, g.og (fun s : ℝ => e (s • v))
      {s | s • v ∈ Metric.ball 0 R})
    (d7 : ∀ u v : Qa ℝ (Fin (m + 1)),
      g.inner (e 0) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 u)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 v) = inner ℝ u v)
    (hi : ∀ v ∈ Metric.ball 0 R,
      Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e v))
    (hinj : InjOn e (Metric.ball 0 R))
    (himage : e '' Metric.ball 0 R = g.ball (e 0) R)
    (m5 : ∀ x : M, ∀ v : Qb (𝓡 (m + 1)) x, 0 ≤ D.e4 x v v)
    (hvol : g.e6 (g.ball (e 0) R) =
      ENNReal.ofReal (axf (m + 1) * R ^ (m + 1))) :
    ∀ x ∈ Metric.ball 0 R, g.zR e x = 1 := by
  have apo := g.gqn
    Metric.isOpen_ball.measurableSet
    (fun x hx => (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hx)).mdifferentiableAt
      (by simp)) hinj
  rw [himage, hvol] at apo
  have hbound : ∀ x ∈ Metric.ball 0 R, ENNReal.ofReal (g.zR e x) ≤ 1 := by
    intro x hx
    exact ENNReal.ofReal_le_one.mpr
      (g.txM D hm hR he ow d7 hi m5 hx)
  have hae : (fun x => ENNReal.ofReal (g.zR e x)) =ᵐ[
      volume.restrict (Metric.ball 0 R)] (fun _ => 1) := by
    apply ae_eq_of_ae_le_of_lintegral_le
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono hbound)
    · rw [← apo]
      exact ENNReal.ofReal_ne_top
    · exact measurable_const.aemeasurable
    · simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, ← apo]
      exact (gqt (m + 1) hR).le
  have hc : Qv (fun x => ENNReal.ofReal (g.zR e x))
      (Metric.ball 0 R) := by
    intro x hx
    exact (ENNReal.continuous_ofReal.continuousAt.comp
      (g.aFq
        (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hx)) (hi x hx)).1.continuousAt
      ).continuousWithinAt
  have hpoint := Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball hc continuousOn_const
  intro x hx
  exact ENNReal.ofReal_eq_one.mp (hpoint hx)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem txF
    (g : RiemannianMetric n M) (hc : mC g) (p : M) :
    ∃ R : ℝ, 0 < R ∧ ∃ e : Qa ℝ (Fin n) → M,
      e 0 = p ∧ Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R) ∧
      (∀ u w : Qa ℝ (Fin n), g.inner (e 0) (mfderiv (𝓡 n) (𝓡 n) e 0 u)
        (mfderiv (𝓡 n) (𝓡 n) e 0 w) = inner ℝ u w) ∧
      (∀ v ∈ Metric.ball 0 R,
        g.og (fun t : ℝ => e (t • v))
          {t : ℝ | t • v ∈ Metric.ball 0 R}) ∧
      (∀ v ∈ Metric.ball 0 R, Injective (mfderiv (𝓡 n) (𝓡 n) e v)) ∧
      InjOn e (Metric.ball 0 R) ∧
      ∀ r : ℝ, 0 < r → r ≤ R → e '' Metric.ball 0 r = g.ball p r := by
  have hcompact := g.aLd hc p 1
  obtain ⟨L, e, hL, he, he0, hed, ow⟩ :=
    g.dMs p
      (by norm_num : (0 : ℝ) < 1) hcompact
  have as4 : Qj (𝓡 n) (𝓡 n) ∞ e 0 :=
    he.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simp))
  let c := extChartAt (𝓡 n) p
  let F : Qa ℝ (Fin n) → Qa ℝ (Fin n) := c ∘ e
  have hc0 : e 0 ∈ c.source := by simpa only [he0] using mem_extChartAt_source p
  have hF : Qn ℝ ∞ F 0 := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (by simpa only [c, extChartAt_source] using hc0)).comp 0
      as4)
  have hFd : Qw F L.toContinuousLinearMap 0 := hed
  let H := hF.toOpenPartialHomeomorph F hFd (by simp)
  have h0H : (0 : Qa ℝ (Fin n)) ∈ H.source :=
    hF.mem_toOpenPartialHomeomorph_source hFd (by simp)
  have hunit : IsUnit (fderiv ℝ F 0) := by
    rw [hFd.fderiv, ContinuousLinearMap.isUnit_iff_bijective]
    exact L.bijective
  have iJ : ∀ᶠ x in 𝓝 (0 : Qa ℝ (Fin n)),
      x ∈ Metric.ball 0 1 ∧ x ∈ H.source ∧ e x ∈ c.source ∧
        IsUnit (fderiv ℝ F x) := by
    filter_upwards [Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1),
      H.open_source.mem_nhds h0H,
      as4.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓡 n) p).mem_nhds hc0),
      (hF.continuousAt_fderiv (by simp)).preimage_mem_nhds
        (Units.isOpen.mem_nhds hunit)] with x hx hH hc hunit
    exact ⟨hx, hH, hc, hunit⟩
  obtain ⟨R, hR, aJ4⟩ := Metric.mem_nhds_iff.mp iJ
  have hsub : Metric.ball (0 : Qa ℝ (Fin n)) R ⊆ Metric.ball 0 1 :=
    fun x hx => (aJ4 hx).1
  have hinj : InjOn e (Metric.ball 0 R) := by
    intro x hx y hy hxy
    apply H.injOn (aJ4 hx).2.1 (aJ4 hy).2.1
    change F x = F y
    exact congrArg c hxy
  have hMZ : ∀ x ∈ Metric.ball 0 R, Injective (mfderiv (𝓡 n) (𝓡 n) e x) := by
    intro x hx u w huw
    have hd := mfderiv_comp x
      (mdifferentiableAt_extChartAt
        (by simpa only [c, extChartAt_source] using (aJ4 hx).2.2.1))
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hsub hx))).mdifferentiableAt
        (by simp))
    rw [mfderiv_eq_fderiv] at hd
    have hFi := (ContinuousLinearMap.isUnit_iff_bijective.mp (aJ4 hx).2.2.2).1
    apply hFi
    change fderiv ℝ (c ∘ e) x u = fderiv ℝ (c ∘ e) x w
    rw [hd]
    exact congrArg (mfderiv (𝓡 n) (𝓡 n) c (e x)) huw
  have hnorm := g.hhm as4 he0 hed hL
  refine ⟨min R 1, lt_min hR (by norm_num), e, he0,
    he.mono (Metric.ball_subset_ball (min_le_right _ _)), hnorm, ?_, ?_,
    hinj.mono (Metric.ball_subset_ball (min_le_left _ _)), ?_⟩
  · intro v hv t ht
    exact (ow v (Metric.ball_subset_ball (min_le_right R 1) hv)).1 t
      (Metric.ball_subset_ball (min_le_right R 1) ht)
  · intro v hv
    exact hMZ v (Metric.ball_subset_ball (min_le_left R 1) hv)
  · intro r hr hrR
    have hr1 : r ≤ 1 := hrR.trans (min_le_right _ _)
    have aQe : Metric.ball (0 : Qa ℝ (Fin n)) r ⊆ Metric.ball 0 1 :=
      Metric.ball_subset_ball hr1
    have hcover := Poincare.aCt.fb8
      g p (by norm_num : (0 : ℝ) < 1) hcompact L e hL he0 hed
      (fun v hv => (ow v hv).1)
    exact (g.jnx p hr hr1 hcover
      (fun v hv => by
        simpa only [one_smul, ENNReal.ofReal_one, mul_one] using
          ((ow v (aQe hv)).2 1 ⟨by norm_num, le_rfl⟩).2)
      (hinj.mono (Metric.ball_subset_ball (hrR.trans (min_le_left _ _))))).1
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
theorem nYI
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ u w, g.c7 e 0 u w = inner ℝ u w)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R)
    (hflat : ∀ t ∈ Icc (0 : ℝ) 1, D.iQ (e (t • v)) = 0)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1) = ‖v‖) :
    g.c7 e v = innerSL ℝ := by
  have hdiag (w : Qa ℝ (Fin n)) :
      g.c7 e v w w = inner ℝ w w := by
    have zL := g.nYJ D he hnorm ow hv
      (fun t ht => (hflat t ht).le) oM w
    have hz : |g.c7 e v w w - ‖w‖ ^ 2| = 0 := by
      apply le_antisymm _ (abs_nonneg _)
      simpa only [zero_mul, zero_div, add_zero] using zL
    rw [real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  ext u w
  have hs : g.c7 e v w u = g.c7 e v u w :=
    g.symm (e v) _ _
  have hp := hdiag (u + w)
  simp only [map_add, add_apply, inner_add_left, inner_add_right,
    hdiag, hs, real_inner_comm w u] at hp
  rw [real_inner_comm u w] at hp
  change g.c7 e v u w = inner ℝ u w
  linarith
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem jjD (g : RiemannianMetric n M) (p : M) :
    ∃ e : Qu (Qa ℝ (Fin n)) M,
      (0 : Qa ℝ (Fin n)) ∈ e.source ∧ e 0 = p ∧
      Qf (𝓡 n) (𝓡 n) ∞ e e.source ∧
      Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      (∀ y ∈ e.source, ∀ w, g.c7 e y y w = inner ℝ y w) ∧
      g.c7 e 0 = innerSL ℝ ∧
      abq.aaZ (g.c7 e) 0 = 0 := by
  obtain ⟨f, hf0, hfp, hf, hfi, afr, _⟩ := g.eHQ p
  obtain ⟨L, hL⟩ := g.eJf p
  let e := L.toHomeomorph.toOpenPartialHomeomorph.trans f
  have he0 : (0 : Qa ℝ (Fin n)) ∈ e.source :=
    ⟨Set.mem_univ _, by simpa using hf0⟩
  have he : Qf (𝓡 n) (𝓡 n) ∞ e e.source := by
    change ContMDiffOn (𝓡 n) (𝓡 n) ∞ (f ∘ L) e.source
    exact hf.comp (contMDiff_iff_contDiff.mpr L.contDiff).contMDiffOn
      (fun x hx => hx.2)
  have hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target := by
    change ContMDiffOn (𝓡 n) (𝓡 n) ∞ (L.symm ∘ f.symm) e.target
    exact (contMDiff_iff_contDiff.mpr L.symm.contDiff).comp_contMDiffOn
      (hfi.mono fun x hx => hx.1)
  have hG : ∀ y ∈ e.source, ∀ w,
      g.c7 e y y w = inner ℝ y w := by
    intro y hy w
    have hfd : Qp (𝓡 n) (𝓡 n) f (L y) :=
      (hf.contMDiffAt (f.open_source.mem_nhds hy.2)).mdifferentiableAt (by simp)
    have hLd : Qp (𝓡 n) (𝓡 n) L y :=
      mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt
    have hd := mfderiv_comp y hfd hLd
    have hLm : mfderiv (𝓡 n) (𝓡 n) L y = L.toContinuousLinearMap := by
      simpa only [mfderiv_eq_fderiv] using L.hasFDerivAt.fderiv
    rw [hLm] at hd
    have hpull : g.c7 e y y w =
        g.c7 f (L y) (L y) (L w) := by
      unfold c7
      simp only [ContinuousLinearMap.bilinearComp_apply]
      change g.inner (f (L y)) (mfderiv (𝓡 n) (𝓡 n) (f ∘ L) y y)
        (mfderiv (𝓡 n) (𝓡 n) (f ∘ L) y w) = _
      rw [hd]
      rfl
    rw [hpull]
    change g.inner (f (L y)) (mfderiv (𝓡 n) (𝓡 n) f (L y) (L y))
      (mfderiv (𝓡 n) (𝓡 n) f (L y) (L w)) = _
    rw [afr (L y) hy.2 (L w), ← g.eJe]
    exact hL y w
  have hcoeff : Qq ℝ ∞ (g.c7 e) e.source :=
    fun y hy => (g.aii
      (he.contMDiffAt (e.open_source.mem_nhds hy))).contDiffWithinAt
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  refine ⟨e, he0, ?_, he, hei, hG, ?_, ?_⟩
  · change f (L 0) = p
    simpa only [map_zero] using hfp
  · apply abq.sYu
      ((hcoeff.contDiffAt (e.open_source.mem_nhds he0)).differentiableAt (by simp))
    filter_upwards [e.open_source.mem_nhds he0] with y hy
    exact hG y hy
  · apply abq.sYv
      e.open_source he0 (g.c7 e) hcoeff
      (fun y _ v w => g.symm (e y) _ _) ?_ hG
    intro y hy v hv
    apply g.pos (e y)
    intro hz
    apply hv
    apply hD.mfderiv_injective hy
    rw [map_zero]
    convert! hz using 1
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Metric
open scoped ContDiff Topology BigOperators Manifold
namespace PoincareMT.abq
open Poincare.Riemannian.aVo
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
def gol (n m : ℕ) (r : ℝ) (C : ℕ → ℝ) : ℝ :=
  n * n * (n * n * bB8 m
    (fun j => bB8 j C (fun _ => max 1 r)) (fun _ => max 1 r))
theorem nY2 (n m : ℕ) (r : ℝ) (C : ℕ → ℝ) :
    0 ≤ gol n m r C := by
  unfold gol
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (eJp ..))
theorem sY6
    (D : aO g)
    (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
    (h0 : ∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w)
    (ow : ∀ x : Qa ℝ (Fin n), ∀ t : ℝ,
      aaZ g.jd (t • x) x x = 0)
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hT : ContDiff ℝ ∞ T) (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (m : ℕ) (C : ℕ → ℝ) {r : ℝ}
    (hC : ∀ q ≤ m, ∀ J : Fin 4 → Fin n, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
      ‖iteratedFDeriv ℝ q (bu7 D 0 (fun i => b (J i))) x‖ ≤ C q)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : Qa ℝ (Fin n)} (hx : x ∈ ball 0 r) :
    ‖iteratedFDeriv ℝ m
      (fun y => fa8 (aaZ g.jd) T (t, y)) x‖ ≤
      gol n m r C := by
  classical
  let Γ := aaZ g.jd
  have hΓ : ContDiff ℝ ∞ Γ := by
    rw [contDiff_iff_contDiffAt]
    exact fun y => aOg (g.afL y)
      (g.akx y)
  have htx : t • x ∈ ball (0 : Qa ℝ (Fin n)) r := by
    have hnorm : ‖t • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)).trans_eq (one_mul _)
    simpa only [mem_ball, dist_zero_right] using hnorm.trans_lt (by simpa using hx)
  let K := bB8 m
    (fun j => bB8 j C (fun _ => max 1 r)) (fun _ => max 1 r)
  apply sY7 b
    ((nYW hΓ hT hTi).comp (contDiff_const.prodMk contDiff_id))
    m
  intro j a
  have he : (fun y => inner ℝ (b a) (fa8 Γ T (t, y) (b j))) =
      fun y => ∑ i, ∑ k, b.repr y i * (b.repr y k *
        bu7 D 0 ![b j, b i, b a, b k] (t • y)) := by
    funext y
    rw [real_inner_comm, sYH hΓ ow hTv,
      nYR D h0 hTi hTv,
      sYV D b hTv]
  simp only [Function.comp_def, id_eq]
  rw [he]
  let L : Fin n → Qa ℝ (Fin n) →L[ℝ] ℝ := fun i => innerSL ℝ (b i)
  let c (i k : Fin n) (y : Qa ℝ (Fin n)) :=
    bu7 D 0 ![b j, b i, b a, b k] (t • y)
  have hc (i k) : ContDiff ℝ ∞ (c i k) :=
    (hg9 D 0 _).comp (contDiff_id.const_smul t)
  have hcb (i k) (q : ℕ) (hq : q ≤ m) : ‖iteratedFDeriv ℝ q (c i k) x‖ ≤ C q := by
    have hv : (fun l => b (![j, i, a, k] l)) = ![b j, b i, b a, b k] := by
      ext l
      fin_cases l <;> rfl
    have hh := hC q hq ![j, i, a, k] (t • x) htx
    rw [hv] at hh
    dsimp only [c]
    rw [iteratedFDeriv_comp_const_smul t
      ((hg9 D 0 _).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl q))]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1 q)]
    exact ((mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1 ht.2) (norm_nonneg _)).trans_eq
      (one_mul _)).trans hh
  have hL (i) : ‖L i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [L, innerSL_apply_apply, b.norm_eq_one, one_mul] using norm_inner_le_norm (b i) v
  have hx' : ‖x‖ ≤ r := by simpa using (mem_ball.mp hx).le
  have hinner (i k) (q : ℕ) (hq : q ≤ m) :
      ‖iteratedFDeriv ℝ q (fun y => L k y * c i k y) x‖ ≤
        bB8 q C (fun _ => max 1 r) := by
    simpa only [mul_one] using kOz
      (L k) (hL k) (hc i k) q C hx' (s := 1) zero_le_one
      (fun v hv => by simpa only [mul_one] using hcb i k v (hv.trans hq))
  have hterm (i k) : ‖iteratedFDeriv ℝ m (fun y => L i y * (L k y * c i k y)) x‖ ≤ K := by
    simpa only [mul_one] using kOz
      (L i) (hL i) ((L k).contDiff.mul (hc i k)) m
      (fun q => bB8 q C (fun _ => max 1 r)) hx' (s := 1) zero_le_one
      (fun q hq => by simpa only [mul_one] using hinner i k q hq)
  have hm : (m : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hs (i) := cyM
    (fun k => (((L i).contDiff.mul ((L k).contDiff.mul (hc i k))).of_le hm).contDiffAt)
    (hterm i)
  have hall := cyM
    (fun i => ContDiffAt.sum (fun k _ =>
      (((L i).contDiff.mul ((L k).contDiff.mul (hc i k))).of_le hm).contDiffAt)) hs
  simpa only [Fintype.card_fin, mul_assoc, L, c, OrthonormalBasis.repr_apply_apply,
    innerSL_apply_apply] using hall
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.atf
open aO.Dirichlet
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem s4C {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (f : Qa ℝ (Fin n) → ℝ) (c : ℝ) (x : Qa ℝ (Fin n)) :
    D.laplacian (fun y => f y - c) x = D.laplacian f x := by
  have hd (y : Qa ℝ (Fin n)) :
      mvfderiv (𝓡 n) (fun z => f z - c) y = mvfderiv (𝓡 n) f y := by
    ext v
    simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    exact congrArg (fun A => A v) (fderiv_sub_const (𝕜 := ℝ) (f := f) (x := y) c)
  simp only [aO.laplacian, aO.k8,
    aO.axg, hd]
theorem s0Z
    {n : ℕ} (hn : 2 ≤ n) {R K ε : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hε : 0 < ε) :
    let B₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
    ∃ s ρ : ℝ, 0 < s ∧ s ≤ 1 / 4 ∧ 4 * s < R ∧ 0 < ρ ∧ ρ ≤ s / 2 ∧
      ∀ (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (D : aO g),
        (∀ x ∈ Metric.ball 0 R, ∀ v : EuclideanSpace ℝ (Fin n),
          (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ g.jd x v v ∧
            g.jd x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) →
        (∀ x w, g.jd x x w = inner ℝ x w) →
        (∀ x ∈ Metric.ball 0 R, D.iQ x ≤ K) →
        ∃ w : Fin n → aeI D (Metric.ball 0 (2 * s)),
          (∀ (i : Fin n) (φ : aep D (Metric.ball 0 (2 * s))),
            (∫ x, (x i + (toL2 D (Metric.ball 0 (2 * s)) (w i)) x) *
              D.laplacian φ x ∂g.e6) = 0) ∧
          ∀ U : Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
            (∀ i, ContDiffOn ℝ ∞ (U i) (Metric.ball 0 (2 * s))) →
            (∀ i, U i =ᵐ[g.e6.restrict (Metric.ball 0 (2 * s))]
              fun x => x i + (toL2 D (Metric.ball 0 (2 * s)) (w i)) x) →
            ∃ F : OpenPartialHomeomorph
                (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
              (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
                (fun x => aMl U x - aMl U 0) ∧
              F.source = Metric.ball 0 ρ ∧ Metric.ball 0 (ρ / 4) ⊆ F.target ∧
              ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
              F 0 = 0 ∧ F.symm 0 = 0 ∧
              (∀ x ∈ F.source,
                ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 2) ∧
              (∀ x ∈ F.source, ∀ i : Fin n,
                D.laplacian (fun y => F y i) x = 0) ∧
              ∀ y ∈ F.target, ‖g.c7 F.symm y - B₀‖ < ε := by
  classical
  dsimp only
  let : NeZero n := ⟨by omega⟩
  let α : ℝ := ε / 16
  let β : ℝ := min (1 / 2) (ε / 24)
  let τ : ℝ := β / Real.sqrt n
  have hα : 0 < α := by dsimp only [α]; positivity
  have hβ : 0 < β := by dsimp only [β]; positivity
  have eJA : β ≤ 1 / 2 := min_le_left _ _
  have hβε : β ≤ ε / 24 := min_le_right _ _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n1E : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hτ : 0 < τ := div_pos hβ n1E
  have d3Q : Real.sqrt n * τ = β := by
    dsimp only [τ]
    field_simp [ne_of_gt n1E]
  have yJ : 4 * α + 6 * β < ε := by dsimp only [α]; linarith
  obtain ⟨s, hs, fFn, hsR, aaj⟩ :=
    s2k hn hR hK hτ
  obtain ⟨t, ht, htR, ht1, cQ⟩ :=
    sZ6 (n := n) hR hK hα
  rcases cQ with ⟨hδ0, hδ1, hδα, s4D, h2δα, hS0, hSα, jg, hconn, hframe⟩
  let ρ : ℝ := min (s / 2) t
  have hρ : 0 < ρ := lt_min (by positivity) ht
  have hρs : ρ ≤ s / 2 := min_le_left _ _
  have hρt : ρ ≤ t := min_le_right _ _
  have hρΩ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ Metric.ball 0 (2 * s) :=
    Metric.ball_subset_ball (by linarith)
  refine ⟨s, ρ, hs, fFn, hsR, hρ, hρs, fun g D hell afr kq => ?_⟩
  choose w hw hdiff using aaj g D hell afr kq
  obtain ⟨T, -, -, -, -, -, d7, -⟩ := hframe g D afr hell kq
  have s4E (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 ρ)
      (v : EuclideanSpace ℝ (Fin n)) :
      |g.jd x v v - ‖v‖ ^ 2| ≤ α * ‖v‖ ^ 2 := by
    exact (d7 x (Metric.ball_subset_closedBall ((Metric.ball_subset_ball hρt) hx)) v).trans
      (mul_le_mul_of_nonneg_right s4D (sq_nonneg ‖v‖))
  refine ⟨w, hw, fun U hUs hU => ?_⟩
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => aMl U x - aMl U 0
  have hf : ContDiffOn ℝ ∞ f (Metric.ball 0 ρ) :=
    (s05 (fun i => (hUs i).mono hρΩ)).sub contDiffOn_const
  have hf0 : f 0 = 0 := by simp only [f, sub_self]
  have yI (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 ρ) :
      ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ β := by
    dsimp only [f]
    rw [fderiv_sub_const]
    calc
      _ ≤ Real.sqrt n * τ := s09
        (fun i => ((hUs i).contDiffAt (Metric.isOpen_ball.mem_nhds (hρΩ hx))).differentiableAt
          (by simp)) hτ.le
        (fun i => hdiff i (U i) (hUs i) (hU i) x ((Metric.ball_subset_ball hρs) hx))
      _ = β := d3Q
  have kF (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 ρ) :
      ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 2 :=
    (yI x hx).trans eJA
  have hUh (i : Fin n) : ∀ x ∈ Metric.ball 0 (2 * s), D.laplacian (U i) x = 0 := by
    apply ji7 Metric.isOpen_ball
      (contMDiffOn_iff_contDiffOn.mpr (hUs i))
    intro φ
    have heq := e9R Metric.isOpen_ball (hU i)
      ((D.cyq φ).trans φ.support_subset)
    calc
      _ = ∫ x, (x i + (toL2 D (Metric.ball 0 (2 * s)) (w i)) x) *
          D.laplacian φ x ∂g.e6 := by simpa only [mul_comm] using heq
      _ = 0 := hw i φ
  obtain ⟨F, hFeq, hsource, hball, hFi, fFo⟩ := s0q hρ hf hf0 kF
  have hF : ContDiffOn ℝ ∞ F F.source := by simpa only [hFeq, hsource] using hf
  refine ⟨F, hFeq, hsource, hball, hF, hFi, ?_, fFo, ?_, ?_, ?_⟩
  · simpa only [hFeq] using hf0
  · simpa only [hFeq, hsource] using kF
  · intro x hx i
    have hxρ : x ∈ Metric.ball 0 ρ := by simpa only [hsource] using hx
    have heq : (fun y => F y i) = (fun y => U i y - U i 0) := by
      funext y
      rw [hFeq]
      simp only [f, PiLp.sub_apply, s04]
    rw [heq, s4C]
    exact hUh i x (hρΩ hxρ)
  · intro y hy
    have hyρ : F.symm y ∈ Metric.ball 0 ρ := by
      simpa only [hsource] using F.map_target hy
    have lZ : ‖fderiv ℝ F (F.symm y) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ β := by
      simpa only [hFeq] using yI (F.symm y) hyρ
    exact (RiemannianMetric.s4F hα.le hβ.le eJA
      g F hF hy (s4E (F.symm y) hyρ) lZ).trans_lt yJ
end PoincareMT.atf
end
end
section
open Set Filter
open scoped Topology Manifold ContDiff ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qo M]
theorem toY (g : RiemannianMetric n M)
    {D : Set M} (hD : Qi D) (cW : (frontier D).Nonempty)
    {x : M} (hx : x ∈ interior D) :
    ∃ y ∈ frontier D, 0 < (g.edist x y).toReal ∧
      ∀ z ∈ frontier D, (g.edist x y).toReal ≤ (g.edist x z).toReal := by
  have hcompact : Qi (frontier D) :=
    hD.of_isClosed_subset isClosed_frontier hD.isClosed.frontier_subset
  obtain ⟨y, hy, hmin⟩ := hcompact.exists_isMinOn cW
    (g.aSv x).continuousOn
  refine ⟨y, hy, ?_, hmin⟩
  have hxy : x ≠ y := by
    intro heq
    exact hy.2 (heq ▸ hx)
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  exact ENNReal.toReal_pos (ne_of_gt (edist_pos.mpr hxy)) (g.edist_ne_top x y)
theorem to0
    (g : RiemannianMetric n M) (hc : mC g)
    {D : Set M} {x : M} (hx : x ∈ interior D) {r : ℝ}
    (cW : ∀ z ∈ frontier D, r ≤ (g.edist x z).toReal) :
    g.ball x r ⊆ interior D := by
  intro q hq
  have hqr : (g.edist x q).toReal < r := ENNReal.toReal_lt_of_lt_ofReal hq
  obtain ⟨ε, hε, γ, ow, hγ0, hγ1, hmin⟩ :=
    g.bzJ hc x q
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hconn : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ (ow.contMDiffOn.continuousOn.mono hI)
  have hdisjoint : Disjoint (γ '' Icc (0 : ℝ) 1) (frontier D) := by
    apply disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ hz
    have hdist := hmin 0 (by simp) t ht
    rw [hγ0, zero_sub, abs_neg, abs_of_nonneg ht.1] at hdist
    have kTJ : (g.edist x (γ t)).toReal = t * (g.edist x q).toReal := by
      rw [hdist, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1]
    have hle : (g.edist x (γ t)).toReal ≤ (g.edist x q).toReal := by
      rw [kTJ]
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg ht.2
    exact (not_le_of_gt (hle.trans_lt hqr)) (cW (γ t) hz)
  have hsubset := Poincare.Topology.beV
    hconn hdisjoint ⟨x, ⟨0, by simp, hγ0⟩, hx⟩
  apply hsubset
  exact ⟨1, by simp, hγ1⟩
theorem to1
    (g : RiemannianMetric n M) (hc : mC g)
    {D : Set M} {x : M} (hx : x ∈ interior D) {r : ℝ}
    (cW : ∀ z ∈ frontier D, r ≤ (g.edist x z).toReal)
    {q : M} (hq : q ∉ interior D) : r ≤ (g.edist x q).toReal := by
  by_contra h
  have hball : q ∈ g.ball x r :=
    (ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top x q)).mpr (lt_of_not_ge h)
  exact hq (g.to0 hc hx cW hball)
theorem n9s
    (g : RiemannianMetric n M) (hc : mC g)
    {D : Set M} (hD : Qi D) (cW : (frontier D).Nonempty)
    {x : M} (hx : x ∈ interior D) :
    ∃ y ∈ frontier D, 0 < (g.edist x y).toReal ∧
      (∀ z ∈ frontier D, (g.edist x y).toReal ≤ (g.edist x z).toReal) ∧
      ∃ γ : ℝ → M, γ 0 = x ∧ γ (g.edist x y).toReal = y ∧
        g.og γ (Icc (0 : ℝ) (g.edist x y).toReal) ∧
        (∀ t ∈ Icc (0 : ℝ) (g.edist x y).toReal,
          g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) ∧
        (∀ s ∈ Icc (0 : ℝ) (g.edist x y).toReal,
          ∀ t ∈ Icc (0 : ℝ) (g.edist x y).toReal,
            g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) ∧
        MapsTo γ (Ico (0 : ℝ) (g.edist x y).toReal) (interior D) := by
  obtain ⟨y, hy, hL, gnV⟩ := g.toY hD cW hx
  obtain ⟨γ, hγ0, hγL, ow, oM, hmin⟩ :=
    g.cGa hc x y hL
  refine ⟨y, hy, hL, gnV, γ, hγ0, hγL, ow, oM, hmin, ?_⟩
  have hconn : IsPreconnected (γ '' Ico (0 : ℝ) (g.edist x y).toReal) :=
    isPreconnected_Ico.image γ
      (ow.contMDiffOn.continuousOn.mono Ico_subset_Icc_self)
  have hdisjoint : Disjoint (γ '' Ico (0 : ℝ) (g.edist x y).toReal)
      (frontier D) := by
    apply disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ hz
    have hdist := hmin 0 ⟨le_rfl, hL.le⟩ t ⟨ht.1, ht.2.le⟩
    rw [hγ0, zero_sub, abs_neg, abs_of_nonneg ht.1] at hdist
    have kTJ : (g.edist x (γ t)).toReal = t := by
      rw [hdist, ENNReal.toReal_ofReal ht.1]
    exact (not_le_of_gt ht.2) (kTJ ▸ gnV (γ t) hz)
  have hsubset := Poincare.Topology.beV
    hconn hdisjoint ⟨x, ⟨0, ⟨le_rfl, hL⟩, hγ0⟩, hx⟩
  intro t ht
  exact hsubset ⟨t, ht, rfl⟩
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M] [Qo M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem tqa
    (g : RiemannianMetric n M) (p x q : M) {γ : ℝ → M}
    (hγ0 : γ 0 = x) (hγq : γ (g.edist x q).toReal = q)
    (hmin : ∀ s ∈ Icc (0 : ℝ) (g.edist x q).toReal,
      ∀ t ∈ Icc (0 : ℝ) (g.edist x q).toReal,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    {T : ℝ} (hT : 0 ≤ T) (hTq : T ≤ (g.edist x q).toReal) :
    (∀ t ∈ Icc (0 : ℝ) T, (g.edist x (γ t)).toReal ≤ T) ∧
      T - ((g.edist p x).toReal + (g.edist x q).toReal - (g.edist p q).toReal) ≤
        (g.edist p (γ T)).toReal - (g.edist p x).toReal := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (g.edist x q).toReal :=
    ⟨le_rfl, hT.trans hTq⟩
  have cY9 : T ∈ Icc (0 : ℝ) (g.edist x q).toReal := ⟨hT, hTq⟩
  constructor
  · intro t ht
    have heq := congrArg ENNReal.toReal (hmin 0 h0 t ⟨ht.1, ht.2.trans hTq⟩)
    simp only [hγ0, zero_sub, abs_neg, abs_of_nonneg ht.1,
      ENNReal.toReal_ofReal ht.1] at heq
    exact heq.le.trans ht.2
  · have heq := congrArg ENNReal.toReal
      (hmin T cY9 (g.edist x q).toReal ⟨hT.trans hTq, le_rfl⟩)
    simp only [hγq, abs_of_nonpos (sub_nonpos.mpr hTq), neg_sub,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hTq)] at heq
    have adp := g.toReal_edist_triangle p (γ T) q
    linarith
theorem n93
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (p x q : M) {T ε H : ℝ} (hT : 0 < T) (hTq : T ≤ (g.edist x q).toReal)
    {u : M → ℝ} (hu : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (zL : ∀ y, (g.edist x y).toReal ≤ T → |u y - (g.edist p y).toReal| ≤ ε)
    (agQ : ∀ y, (g.edist x y).toReal ≤ T → ∀ v : Qb (𝓡 n) y,
      D.k8 u y v v ≤ H * g.inner y v v) :
    ∃ w : Qb (𝓡 n) x, g.cV x w = 1 ∧
      g.inner x (D.gradient u x) w ≤
        -1 + ((g.edist p x).toReal + (g.edist x q).toReal -
          (g.edist p q).toReal + 2 * ε) / T + H * T / 2 := by
  obtain ⟨γ, hγ0, hγq, hγ, oM, hmin⟩ :=
    g.cGa hc x q (hT.trans_le hTq)
  have hsub : Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) (g.edist x q).toReal :=
    fun t ht => ⟨ht.1, ht.2.trans hTq⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hlast : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  obtain ⟨hball, dMo⟩ :=
    tqa g p x q hγ0 hγq hmin hT.le hTq
  let F : ℝ → ℝ := u ∘ γ
  let V := fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1
  let A := fun t => D.k8 u (γ t) (V t) (V t)
  let d := fun t => (g.edist p (γ t)).toReal
  let E := (g.edist p x).toReal + (g.edist x q).toReal - (g.edist p q).toReal
  have fO (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Qh F (deriv F t) t := by
    apply DifferentiableAt.hasDerivAt
    apply (contMDiffAt_iff_contDiffAt.mp
      (((hu (γ t)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp t
        (hγ.contMDiffAt (hsub ht)))).differentiableAt (by simp)
  have kJ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      Qh (deriv F) (A t) t :=
    D.dMC isOpen_univ hu.contMDiffOn
      hγ (hsub ⟨ht.1.le, ht.2.le⟩) (mem_univ _)
  have hA (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : A t ≤ H := by
    have hunit : g.inner (γ t) (V t) (V t) = 1 :=
      Real.sqrt_eq_one.mp (oM t (hsub ⟨ht.1.le, ht.2.le⟩))
    have hb := agQ (γ t) (hball t ⟨ht.1.le, ht.2.le⟩) (V t)
    simpa only [hunit, mul_one] using hb
  have jG : 1 - (E + 2 * ε) / T - H * T / 2 ≤ deriv F 0 := by
    apply Poincare.Analysis.tqb hT fO kJ hA
      (d := d) (zL (γ 0) (hball 0 h0)) (zL (γ T) (hball T hlast))
    simpa only [d, E, hγ0] using dMo
  let v : Qb (𝓡 n) x := V 0
  have hv : g.cV x v = 1 := by
    have hv0 := oM 0 (hsub h0)
    change g.cV (γ 0) v = 1 at hv0
    rw [hγ0] at hv0
    exact hv0
  have hdu : deriv F 0 = mvfderiv (𝓡 n) u x v := by
    have heq := congrArg (fun L => L (1 : ℝ))
      (mfderiv_comp 0 ((hu (γ 0)).mdifferentiableAt (by simp))
        ((hγ.contMDiffAt (hsub h0)).mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at heq
    change deriv F 0 = mvfderiv (𝓡 n) u (γ 0) v at heq
    rw [hγ0] at heq
    exact heq
  refine ⟨-v, ?_, ?_⟩
  · simpa only [cV, map_neg, neg_apply, neg_neg] using hv
  · rw [map_neg, D.aha, ← hdu]
    dsimp only [E] at jG
    linarith
theorem tqc
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (p x q : M) {T ε H : ℝ} (hT : 0 < T) (hTq : T ≤ (g.edist x q).toReal)
    {u : M → ℝ} (hu : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (zL : ∀ y, (g.edist x y).toReal ≤ T → |u y - (g.edist p y).toReal| ≤ ε)
    (agQ : ∀ y, (g.edist x y).toReal ≤ T → ∀ v : Qb (𝓡 n) y,
      D.k8 u y v v ≤ H * g.inner y v v) :
    1 - ((g.edist p x).toReal + (g.edist x q).toReal -
      (g.edist p q).toReal + 2 * ε) / T - H * T / 2 ≤
        g.cV x (D.gradient u x) := by
  obtain ⟨w, hw, hpair⟩ :=
    g.n93 D hc p x q hT hTq hu zL agQ
  have hcs := D.b4x u x w
  rw [← D.aha, hw, mul_one] at hcs
  have habs := neg_le_abs (g.inner x (D.gradient u x) w)
  linarith
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Topology BoundedContinuousFunction
namespace PoincareMT.aO.Dirichlet.Boundary
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg M] [Qm M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
private theorem tnS
    (u v : aeI D Ω)
    (heq : ∀ w : aeI D Ω, ⟪u, w⟫_ℝ - ⟪toL2 D Ω u, toL2 D Ω w⟫_ℝ =
      ⟪toL2 D Ω v, toL2 D Ω w⟫_ℝ)
    (φ : aep D Ω) :
    (∫ x, D.laplacian φ x * toL2 D Ω u x ∂g.e6) =
      -(∫ x, φ x * toL2 D Ω v x ∂g.e6) := by
  have h := heq (φ : aeI D Ω)
  rw [real_inner_comm (φ : aeI D Ω) u, jg6, toL2_coe] at h
  have hleft : ⟪φ.bZT, toL2 D Ω u⟫_ℝ =
      (∫ x, φ x * toL2 D Ω u x ∂g.e6) -
        ∫ x, D.laplacian φ x * toL2 D Ω u x ∂g.e6 := by
    rw [L2.inner_def]
    calc
      (∫ x, inner ℝ (φ.bZT x) (toL2 D Ω u x) ∂g.e6) =
          ∫ x, (φ x - D.laplacian φ x) * toL2 D Ω u x ∂g.e6 := by
        apply integral_congr_ae
        filter_upwards [φ.e9U.coeFn_toLp] with x hx
        rw [show φ.bZT x = φ x - D.laplacian φ x from hx]
        simp [mul_comm]
      _ = _ := by
        have h₁ := φ.memLp.integrable_mul (Lp.memLp (toL2 D Ω u))
        have h₂ := φ.nSP.integrable_mul (Lp.memLp (toL2 D Ω u))
        simpa only [Pi.mul_apply, sub_mul] using integral_sub h₁ h₂
  rw [hleft, ← e9V, ← e9V] at h
  linarith
private theorem tnT
    (hΩ : IsOpen Ω) {U W : M → ℝ}
    (hUs : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ U Ω)
    (hWs : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ W Ω)
    (aaj : ∀ φ : aep D Ω,
      (∫ x, D.laplacian φ x * U x ∂g.e6) =
        -(∫ x, φ x * W x ∂g.e6))
    {x : M} (hx : x ∈ Ω) : D.laplacian U x = -W x := by
  obtain ⟨V, hVs, hVc, -, hVU⟩ := dMM hΩ hUs hx
  obtain ⟨Z, hZs, -, -, hZW⟩ := dMM hΩ hWs hx
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
    (inter_mem (hΩ.mem_nhds hx) (inter_mem hVU hZW))
  let R : M → ℝ := fun y => D.laplacian V y + Z y
  have hRs : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ R :=
    (D.bBM hVs).add hZs
  let φ : aep D Ω := ⟨fun y => b y * R y,
    b.contMDiff.mul hRs, b.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans (fun y hy => (hb hy).1)⟩
  have kL4 (ψ : M → ℝ) (hψ : tsupport ψ ⊆ tsupport (φ : M → ℝ)) :
      (∫ y, ψ y * U y ∂g.e6) = ∫ y, ψ y * V y ∂g.e6 := by
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ tsupport ψ
    · rw [(hb (tsupport_mul_subset_left (hψ hy))).2.1]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have gnB : (∫ y, φ y * W y ∂g.e6) =
      ∫ y, φ y * Z y ∂g.e6 := by
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ tsupport (φ : M → ℝ)
    · rw [(hb (tsupport_mul_subset_left hy)).2.2]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have heq := aaj φ
  rw [kL4 (D.laplacian φ) (D.cyq φ), gnB] at heq
  have alh := g8A (D := D)
    φ.smooth hVs φ.hasCompactSupport hVc
  have hzero : (∫ y, b y * (R y * R y) ∂g.e6) = 0 := by
    have hi : Integrable (fun y => φ y * D.laplacian V y) g.e6 :=
      D.c67 φ.smooth hVs φ.hasCompactSupport
    have hj : Integrable (fun y => φ y * Z y) g.e6 :=
      (φ.smooth.continuous.mul hZs.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_right
    calc
      _ = ∫ y, φ y * D.laplacian V y + φ y * Z y ∂g.e6 := by
        congr 1
        funext y
        change b y * (R y * R y) = (b y * R y) * D.laplacian V y + (b y * R y) * Z y
        dsimp only [R]
        ring
      _ = (∫ y, φ y * D.laplacian V y ∂g.e6) +
          ∫ y, φ y * Z y ∂g.e6 := integral_add hi hj
      _ = 0 := by
        rw [alh]
        have hcomm : (∫ y, V y * D.laplacian φ y ∂g.e6) =
            ∫ y, D.laplacian φ y * V y ∂g.e6 := by
          congr 1
          funext y
          ring
        rw [hcomm, heq]
        ring
  have hRx : R x = 0 := by
    by_contra hRx
    let : g.e6.IsOpenPosMeasure := b9a
    have hpos := integral_pos_of_integrable_nonneg_nonzero (μ := g.e6)
      (b.continuous.mul (hRs.continuous.mul hRs.continuous))
      ((b.continuous.mul (hRs.continuous.mul hRs.continuous)).integrable_of_hasCompactSupport
        b.hasCompactSupport.mul_right)
      (fun y => mul_nonneg b.nonneg (mul_self_nonneg (R y)))
      (x := x) (by simpa only [Pi.mul_apply, b.eq_one, one_mul] using mul_ne_zero hRx hRx)
    exact hpos.ne' hzero
  have bgJ := D.aUf hVU
  dsimp only [R] at hRx
  rw [bgJ, hZW.eq_of_nhds] at hRx
  linarith
variable [NeZero n] (D : aO g) (S : Poincare.Manifold.auB n Ω)
theorem jmB (k : ℕ) (t : ℝ) (ht : 0 < t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) (x : M) (hx : x ∈ Ω) :
    D.laplacian (av1 D S k t ht f : M → ℝ) x =
      -av1 D S (k + 1) t ht f x := by
  let hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let u := crS D Ω hn S.isOpen S.isCompact_closure k t f
  let v := crS D Ω hn S.isOpen S.isCompact_closure (k + 1) t f
  have hpair (w : aeI D Ω) :
      ⟪u, w⟫_ℝ - ⟪toL2 D Ω u, toL2 D Ω w⟫_ℝ =
        ⟪toL2 D Ω v, toL2 D Ω w⟫_ℝ := by
    have h := kTk D Ω hn S.isOpen S.isCompact_closure k ht f w
    rw [← toDomainL2_energyHeatSpectralPower D Ω hn S.isOpen S.isCompact_closure k ht f,
      ← toDomainL2_energyHeatSpectralPower D Ω hn S.isOpen S.isCompact_closure (k + 1) ht f,
      enV S.isOpen.measurableSet, enV S.isOpen.measurableSet] at h
    exact h
  have hae (j : ℕ) : (av1 D S j t ht f : M → ℝ) =ᵐ[g.e6.restrict Ω]
      toL2 D Ω (crS D Ω hn S.isOpen S.isCompact_closure j t f) := by
    have h := toDomainL2_ae (crS D Ω hn S.isOpen S.isCompact_closure j t f)
    rw [toDomainL2_energyHeatSpectralPower D Ω hn S.isOpen S.isCompact_closure j ht f] at h
    exact (eo1 D S j t ht f).trans h
  apply tnT S.isOpen
    (fbT D S k t ht f)
    (fbT D S (k + 1) t ht f) _ hx
  intro φ
  rw [e9R S.isOpen (hae k)
    ((D.cyq φ).trans φ.support_subset),
    e9R S.isOpen (hae (k + 1)) φ.support_subset]
  exact tnS u v hpair φ
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Topology BoundedContinuousFunction
namespace PoincareMT.aO.Dirichlet.Boundary
open Poincare.Analysis.Sobolev
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg M] [Qm M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
local notation "E" => EuclideanSpace ℝ (Fin n)
private def cY4 (D : aO g) (Ω : Set M) (j : ℕ) :
    Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] aeI D Ω :=
  (ceE D Ω).comp ((buZ D Ω) ^ j)
private theorem toDomainL2_resolventEnergyPower (D : aO g) (j : ℕ)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    toDomainL2 D Ω (cY4 D Ω j f) =
      ((buZ D Ω) ^ (j + 1)) f := by
  rw [pow_succ']
  rfl
private theorem tnZ (D : aO g) (j : ℕ)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    cY4 D Ω j (buZ D Ω f) =
      cY4 D Ω (j + 1) f := by
  simp only [cY4, ContinuousLinearMap.comp_apply, pow_succ,
    mul_apply_eq_comp]
private theorem tn0 (D : aO g)
    (hΩ : IsOpen Ω) (j : ℕ) (f : Lp ℝ 2 (g.e6.restrict Ω))
    (w : aeI D Ω) :
    ⟪cY4 D Ω (j + 1) f, w⟫_ℝ -
        ⟪toL2 D Ω (cY4 D Ω (j + 1) f), toL2 D Ω w⟫_ℝ =
      ⟪toL2 D Ω (cY4 D Ω j (f - buZ D Ω f)),
        toL2 D Ω w⟫_ℝ := by
  rw [map_sub, tnZ, map_sub, inner_sub_left]
  congr 1
  rw [← enV hΩ.measurableSet, toDomainL2_resolventEnergyPower]
  exact gm4 _ _
variable [NeZero n]
private theorem tn1
    (D : aO g)
    (e : Qu E M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (χ : M → ℝ) (hχ : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ e.target)
    (hflat : ∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0)
    {U : Set E} (hU : IsOpen U) (hUs : U ⊆ e.source)
    (hone : ∀ z ∈ U, χ (e z) = 1) (hΩ : IsOpen Ω)
    (B : aOi.apg n univ)
    (hBA : EqOn B.a (as3 g e) U)
    (hBρ : EqOn B.c (g.zR e) U) (r : ℕ) :
    ∀ {V : Set E}, IsOpen V → Qi (closure V) → closure V ⊆ U →
      ∀ f : Lp ℝ 2 (g.e6.restrict Ω),
        Euclidean.ac4 r 2
          (azX e (fun y => χ y * toL2 D Ω (cY4 D Ω r f) y))
          (V ∩ {z : E | 0 < z 0}) := by
  let H : Set E := {z | 0 < z 0}
  have hH : IsOpen H := aPG.ayw
  induction r with
  | zero =>
    intro V _ _ _ f
    apply Euclidean.ac4.kTy.mpr
    exact (fGM e he hei χ hχ hc hs hflat
      (cY4 D Ω 0 f)).1.1.mono_measure
        (Measure.restrict_mono inter_subset_right le_rfl)
  | succ r ih =>
    intro V hV hVc hVU f
    obtain ⟨W, hW, hVW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hVc hU hVU
    have fGQ : W ⊆ U := subset_closure.trans hWU
    let u := cY4 D Ω (r + 1) f
    let v := cY4 D Ω r (f - buZ D Ω f)
    obtain ⟨hu0, heq⟩ := n9d e he hei χ hχ hc hs hflat
      hW hWc (hWU.trans hUs) (fun z hz => hone z (fGQ hz)) B
      (hBA.mono fGQ) (hBρ.mono fGQ) u v
      (tn0 D hΩ r f)
    have hE7 : Qi (closure (W ∩ H)) :=
      hWc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
    have hf := b9A.hE8 r
      (hW.inter hH) hE7 (ih hW hWc hWU (f - buZ D Ω f)) B.d3A
    exact (aPG.kTz r B hW hV hVc hVW
      hu0 hf heq).le_succ
private theorem tn2 (D : aO g)
    (S : Poincare.Manifold.auB n Ω) (x : closure Ω) :
    ∃ (e : Qu E M) (χ : M → ℝ) (V : Set E),
      (x : M) ∈ e.target ∧ e.symm x ∈ V ∧ IsOpen V ∧
      Qi (closure V) ∧ closure V ⊆ e.source ∧
      Qf (𝓡 n) (𝓡 n) ∞ e e.source ∧
      Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ e.target ∧ (∀ z ∈ V, χ (e z) = 1) ∧
      (∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0) ∧
      ∀ r : ℕ, ∀ f : Lp ℝ 2 (g.e6.restrict Ω),
        Euclidean.ac4 r 2
          (azX e (fun y => χ y * toL2 D Ω (cY4 D Ω r f) y))
          (V ∩ {z : E | 0 < z 0}) := by
  obtain ⟨e, χ, W, hx, hxW, hW, hWc, hWs, he, hei, hχ, hc, hs, hone, hflat, _⟩ :=
    kTu D S x
  obtain ⟨U, hU, hxU, hUW, hUc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e.symm x)) hW (singleton_subset_iff.mpr hxW)
  have eKn : U ⊆ W := subset_closure.trans hUW
  have hUs : closure U ⊆ e.source := hUW.trans (subset_closure.trans hWs)
  obtain ⟨B, hBA, hBρ⟩ := kTw (g := g) e he hei hUc hUs
  obtain ⟨V, hV, hxV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e.symm x)) hU hxU
  refine ⟨e, χ, V, hx, hxV (mem_singleton _), hV, hVc,
    hVU.trans (subset_closure.trans hUs), he, hei, hχ, hc, hs,
    fun z hz => hone z (eKn (hVU (subset_closure hz))), hflat, ?_⟩
  intro r
  exact tn1 D e he hei χ hχ hc hs hflat hU
    (subset_closure.trans hUs) (fun z hz => hone z (eKn hz)) S.isOpen B
    (hBA.mono subset_closure) (hBρ.mono subset_closure) r hV hVc hVU
private theorem tn3 (D : aO g)
    (S : Poincare.Manifold.auB n Ω)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) (x : closure Ω) :
    ∃ V : Set M, IsOpen V ∧ (x : M) ∈ V ∧
      ∃ F : M → ℝ, Qv F V ∧
        F =ᵐ[g.e6.restrict (V ∩ Ω)]
          (toL2 D Ω (cY4 D Ω (n + 1) f) : M → ℝ) ∧
        ∀ y ∈ V, y ∉ Ω → F y = 0 := by
  obtain ⟨e, χ, W, hx, hxW, hW, hWc, hWs, he, hei, hχ, hc, hs, hone, hflat, hreg⟩ :=
    tn2 D S x
  obtain ⟨V, hV, hxV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e.symm x)) hW (singleton_subset_iff.mpr hxW)
  obtain ⟨ψ, hψ, hψc, _, bbH, hψs⟩ :=
    aOi.apg.bzR hVc hW hVW
  let u := cY4 D Ω (n + 1) f
  let U := azX e (fun y => χ y * toL2 D Ω u y)
  let H : Set E := {z | 0 < z 0}
  have hH : IsOpen H := aPG.ayw
  have hVH : IsOpen (V ∩ H) := hV.inter hH
  have hVW' : V ⊆ W := subset_closure.trans hVW
  have hVs' : V ⊆ e.source := hVW'.trans (subset_closure.trans hWs)
  have hu0 : Weak.aLR 2 U H := fGM e he hei χ hχ hc hs hflat u
  have hw0 := aPG.fGP hH hu0 hψ hψc
  have hwk := b9A.cfe (n + 1)
    hH hW (hreg (n + 1) f) hψ hψc hψs
  obtain ⟨F, hF, hUF, hzero⟩ := dyO.jna
    hψc.mul_right hw0 hwk
  have apV : F =ᵐ[volume.restrict (V ∩ H)] fun z => toL2 D Ω u (e z) := by
    filter_upwards [ae_restrict_of_ae hUF, ae_restrict_mem hVH.measurableSet] with z hz hzV
    change H.indicator (ψ * U) z = F z at hz
    rw [indicator_of_mem hzV.2, Pi.mul_apply, bbH z (subset_closure hzV.1), one_mul] at hz
    dsimp only [U] at hz
    rw [b9z e _ (hVs' hzV.1), hone z (hVW' hzV.1), one_mul] at hz
    exact hz.symm
  have hVt : e '' V ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source (hVs' hz)
  have himage : e '' V ∩ Ω = e '' (V ∩ H) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzΩ⟩
      exact ⟨z, ⟨hz, (hflat z (hVs' hz)).mp hzΩ⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzH⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (hflat z (hVs' hz)).mpr hzH⟩
  refine ⟨e '' V, e.isOpen_image_of_subset_source hV hVs',
    ⟨e.symm x, hxV (mem_singleton _), e.right_inv hx⟩, fun y => F (e.symm y),
    hF.comp_continuousOn (e.symm.continuousOn.mono hVt), ?_, ?_⟩
  · rw [himage]
    exact g.kKJ e he hei hVH
      (inter_subset_left.trans hVs') apV
  · rintro y ⟨z, hz, rfl⟩ hyΩ
    dsimp only
    rw [e.left_inv (hVs' hz)]
    exact hzero z (not_lt.mp (fun h => hyΩ ((hflat z (hVs' hz)).mpr h)))
omit [NeZero n] in
private theorem tn4
    (hΩ : IsOpen Ω) (hc : Qi (closure Ω)) (v : M → ℝ)
    (hlocal : ∀ x : closure Ω, ∃ V : Set M, IsOpen V ∧ (x : M) ∈ V ∧
      ∃ F : M → ℝ, Qv F V ∧
        F =ᵐ[g.e6.restrict (V ∩ Ω)] v ∧
        ∀ y ∈ V, y ∉ Ω → F y = 0) :
    ∃ F : M → ℝ, Continuous F ∧ HasCompactSupport F ∧
      F =ᵐ[g.e6.restrict Ω] v ∧ ∀ x ∉ Ω, F x = 0 := by
  classical
  let : g.e6.IsOpenPosMeasure := b9a
  choose V hVo hxV G hGc hE6 aoQ using hlocal
  have lV (i j : closure Ω) : EqOn (G i) (G j) (V i ∩ V j) := by
    have tn5 : EqOn (G i) (G j) ((V i ∩ V j) ∩ Ω) := by
      have hi : (V i ∩ V j) ∩ Ω ⊆ V i ∩ Ω := fun _ h => ⟨h.1.1, h.2⟩
      have hj : (V i ∩ V j) ∩ Ω ⊆ V j ∩ Ω := fun _ h => ⟨h.1.2, h.2⟩
      apply Measure.eqOn_open_of_ae_eq (μ := g.e6)
        (Filter.EventuallyEq.trans
          (ae_restrict_of_ae_restrict_of_subset hi (hE6 i))
          (Filter.EventuallyEq.symm
            (ae_restrict_of_ae_restrict_of_subset hj (hE6 j))))
        (((hVo i).inter (hVo j)).inter hΩ)
        ((hGc i).mono (fun _ h => h.1.1)) ((hGc j).mono (fun _ h => h.1.2))
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact tn5 ⟨hx, hxΩ⟩
    · rw [aoQ i x hx.1 hxΩ, aoQ j x hx.2 hxΩ]
  let F : M → ℝ := fun x => if hx : x ∈ closure Ω then G ⟨x, hx⟩ x else 0
  have hzero (x : M) (hx : x ∉ Ω) : F x = 0 := by
    dsimp only [F]
    split_ifs with hxc
    · exact aoQ ⟨x, hxc⟩ x (hxV ⟨x, hxc⟩) hx
    · rfl
  have hFG (i : closure Ω) : EqOn F (G i) (V i) := by
    intro x hx
    by_cases hxc : x ∈ closure Ω
    · simpa only [F, dif_pos hxc] using lV ⟨x, hxc⟩ i ⟨hxV ⟨x, hxc⟩, hx⟩
    · simp only [F, dif_neg hxc]
      exact (aoQ i x hx (fun h => hxc (subset_closure h))).symm
  have hFc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ closure Ω
    · let i : closure Ω := ⟨x, hx⟩
      have heq : F =ᶠ[𝓝 x] G i :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨V i, (hVo i).mem_nhds (hxV i), hFG i⟩
      exact ((hGc i).continuousAt ((hVo i).mem_nhds (hxV i))).congr_of_eventuallyEq heq
    · have heq : F =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        exact hzero y (fun h => hy (subset_closure h))
      exact continuousAt_const.congr_of_eventuallyEq heq
  have hs : tsupport F ⊆ closure Ω := by
    apply closure_mono
    intro x hx
    by_contra hn
    exact hx (hzero x hn)
  obtain ⟨s, hcover⟩ := hc.elim_finite_subcover V hVo (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  have bBY (i : closure Ω) : F =ᵐ[g.e6.restrict (V i ∩ Ω)] v :=
    (Filter.EventuallyEq.trans
      ((ae_restrict_iff' ((hVo i).inter hΩ).measurableSet).mpr
        (ae_of_all _ fun x hx => hFG i hx.1)) (hE6 i))
  have hall : ∀ᵐ x ∂g.e6, ∀ i : s, x ∈ V i.1 ∩ Ω → F x = v x :=
    ae_all_iff.mpr fun i => ae_imp_of_ae_restrict (bBY i.1)
  refine ⟨F, hFc, hc.of_isClosed_subset isClosed_closure hs,
    (ae_restrict_iff' hΩ.measurableSet).mpr ?_, hzero⟩
  filter_upwards [hall] with x hx hxΩ
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover (subset_closure hxΩ))
  exact hx ⟨i, hi⟩ ⟨hxi, hxΩ⟩
private theorem tn6 (D : aO g)
    (S : Poincare.Manifold.auB n Ω)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    ∃ F : M →ᵇ ℝ, (F : M → ℝ) =ᵐ[g.e6.restrict Ω]
      (((buZ D Ω) ^ (n + 2)) f : M → ℝ) ∧
      ∀ x ∉ Ω, F x = 0 := by
  obtain ⟨F, hFc, fb1, bBY, avB⟩ := tn4
    S.isOpen S.isCompact_closure
    (toL2 D Ω (cY4 D Ω (n + 1) f))
    (tn3 D S f)
  obtain ⟨C, hC⟩ := fb1.exists_bound_of_continuous hFc
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup F hFc C hC, ?_, avB⟩
  have h := toDomainL2_ae (cY4 D Ω (n + 1) f)
  rw [toDomainL2_resolventEnergyPower] at h
  exact bBY.trans h.symm
theorem tnY (D : aO g)
    (S : Poincare.Manifold.auB n Ω) :
    ∃ T : Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] (M →ᵇ ℝ),
      ∀ f : Lp ℝ 2 (g.e6.restrict Ω),
        (T f : M → ℝ) =ᵐ[g.e6.restrict Ω]
          (((buZ D Ω) ^ (n + 2)) f : M → ℝ) ∧
        ∀ x : M, x ∉ Ω → T f x = 0 := by
  classical
  let : IsFiniteMeasure (g.e6.restrict Ω) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt
      (g.cy3 S.isCompact_closure)).ne
  let P := (buZ D Ω) ^ (n + 2)
  choose F bBY avB using tn6 D S
  let J : (M →ᵇ ℝ) →L[ℝ] Lp ℝ 2 (g.e6.restrict Ω) :=
    BoundedContinuousFunction.toLp 2 (g.e6.restrict Ω) ℝ
  have hJ (f : Lp ℝ 2 (g.e6.restrict Ω)) : J (F f) = P f := by
    apply Lp.ext
    exact (BoundedContinuousFunction.coeFn_toLp 2 _ ℝ (F f)).trans (bBY f)
  have huniq {A B : M →ᵇ ℝ} (h : J A = J B)
      (hA : ∀ x ∉ Ω, A x = 0) (hB : ∀ x ∉ Ω, B x = 0) : A = B := by
    apply kTA (g := g) S.isOpen _ hA hB
    exact (BoundedContinuousFunction.coeFn_toLp 2 _ ℝ A).symm.trans
      ((Filter.EventuallyEq.of_eq (congrArg (fun v : Lp ℝ 2
        (g.e6.restrict Ω) => (v : M → ℝ)) h)).trans
        (BoundedContinuousFunction.coeFn_toLp 2 _ ℝ B))
  let T : Lp ℝ 2 (g.e6.restrict Ω) →ₗ[ℝ] (M →ᵇ ℝ) :=
    { toFun := F
      map_add' := by
        intro f h
        apply huniq
        · change J (F (f + h)) = J (F f + F h)
          simp only [map_add, hJ]
        · exact avB (f + h)
        · intro x hx
          simp [avB f x hx, avB h x hx]
      map_smul' := by
        intro c f
        apply huniq
        · change J (F (c • f)) = J (c • F f)
          simp only [map_smul, hJ]
        · exact avB (c • f)
        · intro x hx
          simp [avB f x hx] }
  have hTc : Continuous T := by
    apply T.continuous_of_seq_closed_graph
    intro u f G hu hG
    have dli : Tendsto (fun i => J (T (u i))) atTop (𝓝 (J G)) :=
      (J.continuous.tendsto G).comp hG
    have kTC : Tendsto (fun i => J (T (u i))) atTop (𝓝 (P f)) := by
      have heq : (fun i => J (T (u i))) = P ∘ u := funext fun i => hJ (u i)
      rw [heq]
      exact (P.continuous.tendsto f).comp hu
    apply huniq
    · change J G = J (T f)
      rw [show J (T f) = P f from hJ f]
      exact tendsto_nhds_unique dli kTC
    · intro x hx
      have heval : Tendsto (fun i => T (u i) x) atTop (𝓝 (G x)) :=
        ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto G).comp hG
      have gp9 : (fun i => T (u i) x) = fun _ => (0 : ℝ) :=
        funext fun i => avB (u i) x hx
      rw [gp9] at heval
      exact tendsto_nhds_unique heval tendsto_const_nhds
    · exact avB f
  exact ⟨⟨T, hTc⟩, fun f => ⟨bBY f, avB f⟩⟩
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace PoincareMT.aO.Dirichlet.Boundary
variable {n : ℕ} [NeZero n] {M : Type*} [Qc M]
  [Qg M] [Qm M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
  (D : aO g) (S : Poincare.Manifold.auB n Ω)
def bCi (k : ℕ) (t : ℝ) :
    Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] (M →ᵇ ℝ) :=
  if ht : 0 < t then av1 D S k t ht else 0
theorem crP (k : ℕ) {t : ℝ} (ht : 0 < t) :
    bCi D S k t = av1 D S k t ht := by
  simp only [bCi, dif_pos ht]
private theorem tnO (k : ℕ) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) :
    (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure 0 s).comp
      (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure k t) =
    a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure k (s + t) := by
  ext f : 1
  apply (aWc D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure).repr.injective
  ext i
  simp only [ContinuousLinearMap.comp_apply,
    eKc D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure k (add_pos hs ht),
    eKc D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure k ht,
    eKc D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure 0 hs, pow_zero, one_mul, mul_add, Real.exp_add]
  ring
private theorem n9b (k : ℕ) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) :
    (av1 D S 0 s hs).comp
      (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure k t) =
    bCi D S k (s + t) := by
  rw [crP D S k (add_pos hs ht)]
  ext f : 1
  apply kTx D S k (s + t) (add_pos hs ht) f
  · have h := eo1 D S 0 s hs
      (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure k t f)
    change _ =ᵐ[g.e6.restrict Ω]
      ((a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure 0 s).comp
        (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
          S.isOpen S.isCompact_closure k t) f : M → ℝ) at h
    rw [tnO D S k s t hs ht] at h
    exact h
  · exact eKj D S 0 s hs _
theorem gp1 (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Qh (bCi D S k)
      (-bCi D S (k + 1) t) t := by
  let a := t / 2
  have ha : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  have hta : 0 < t - a := sub_pos.mpr hat
  let P := a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure
  let C := av1 D S 0 a ha
  have hdP : Qh (fun s : ℝ => P k (s - a)) (-P (k + 1) (t - a)) t := by
    have h := Poincare.Analysis.Dirichlet.Spectral.jmN
      (aWc D Ω (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure)
      (fGE D Ω (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure)
      k hta
    convert! h.scomp t ((hasDerivAt_id t).sub_const a) using 1
    simp only [one_smul, P, a2F]
  have hd : Qh (fun s : ℝ => C.comp (P k (s - a)))
      (-bCi D S (k + 1) t) t := by
    have h := (hasDerivAt_const t C).clm_comp hdP
    have xg := n9b D S (k + 1) a (t - a) ha hta
    have hsum : a + (t - a) = t := by ring
    rw [hsum] at xg
    change C.comp (P (k + 1) (t - a)) = _ at xg
    convert! h using 1
    simp only [ContinuousLinearMap.zero_comp, zero_add, ContinuousLinearMap.comp_neg, xg]
  have heq : bCi D S k =ᶠ[𝓝 t] fun s => C.comp (P k (s - a)) := by
    filter_upwards [Ioi_mem_nhds hat] with s hs
    have xg := n9b D S k a (s - a) ha (sub_pos.mpr hs)
    have hsum : a + (s - a) = s := by ring
    simpa only [hsum] using xg.symm
  convert! hd.congr_of_eventuallyEq heq using 1
theorem tmr (k : ℕ) :
    Qq ℝ ∞ (bCi D S k) (Ioi 0) := by
  have hall : ∀ m : ℕ, ∀ j : ℕ,
      Qq ℝ m (bCi D S j) (Ioi 0) := by
    intro m
    induction m with
    | zero =>
      intro j
      simp only [Nat.cast_zero, contDiffOn_zero]
      intro t ht
      exact (gp1 D S j ht).continuousAt.continuousWithinAt
    | succ m ih =>
      intro j
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun t ht =>
        (gp1 D S j ht).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      apply (ih (j + 1)).neg.congr
      intro t ht
      exact (gp1 D S j ht).deriv
  exact contDiffOn_infty.mpr (fun m => hall m k)
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology InnerProductSpace BoundedContinuousFunction
namespace PoincareMT.aO.Dirichlet
open Boundary Poincare.Analysis.Dirichlet.Kernel
variable {n : ℕ} [NeZero n] {M : Type*} [Qc M]
  [Qg M] [Qm M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
  (D : aO g) (S : Poincare.Manifold.auB n Ω)
private theorem n8J (k : ℕ) (t : ℝ) (ht : 0 < t)
    (x : M) (hx : x ∉ Ω) :
    aOk (av1 D S k t ht) x = 0 := by
  apply ext_inner_right ℝ
  intro f
  rw [cGS, inner_zero_left]
  exact eKj D S k t ht f x hx
private theorem tmj (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : M) :
    aOk (av1 D S 0 (s + t) (add_pos hs ht)) x =
      bEY D Ω (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure
        t.toNNReal (aOk (av1 D S 0 s hs) x) := by
  apply ext_inner_right ℝ
  intro f
  rw [cGS, fGF D S 0 s t hs ht]
  rw [(hA8 D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure t.toNNReal).isSymmetric.apply_clm]
  exact (cGS (av1 D S 0 s hs) x _).symm
def aEs (t : ℝ) (ht : 0 < t) (x y : M) : ℝ :=
  inner ℝ (aOk (av1 D S 0 (t / 2) (half_pos ht)) x)
    (aOk (av1 D S 0 (t / 2) (half_pos ht)) y)
theorem d4N (t : ℝ) (ht : 0 < t) :
    Continuous (fun p : M × M => aEs D S t ht p.1 p.2) := by
  have h := kTb (av1 D S 0 (t / 2) (half_pos ht))
    (kTc D S 0 (t / 2) (half_pos ht))
  exact (h.comp continuous_fst).inner (h.comp continuous_snd)
theorem jm0 (t : ℝ) (ht : 0 < t) (x y : M) :
    aEs D S t ht x y = aEs D S t ht y x :=
  real_inner_comm _ _
theorem jmS (t : ℝ) (ht : 0 < t) (x y : M)
    (h : x ∉ Ω ∨ y ∉ Ω) : aEs D S t ht x y = 0 := by
  rcases h with hx | hy
  · rw [aEs, n8J D S 0 _ _ x hx, inner_zero_left]
  · rw [aEs, n8J D S 0 _ _ y hy, inner_zero_right]
theorem tmk (t : ℝ) (ht : 0 < t) (x y : M) :
    aEs D S t ht x y = av1 D S 0 (t / 2) (half_pos ht)
      (aOk (av1 D S 0 (t / 2) (half_pos ht)) y) x :=
  cGS _ _ _
theorem jm1 (t : ℝ) (ht : 0 < t) (x : M) :
    aEs D S t ht x =ᵐ[g.e6.restrict Ω]
      (aOk (E := Lp ℝ 2 (g.e6.restrict Ω))
        (av1 D S 0 t ht) x : M → ℝ) := by
  have kF : 0 < t / 2 := half_pos ht
  have hfac := tmj D S (t / 2) (t / 2) kF kF x
  simp only [add_halves] at hfac
  have hae := eo1 D S 0 (t / 2) kF
    (aOk (av1 D S 0 (t / 2) kF) x)
  rw [d4K D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure kF, ← hfac] at hae
  filter_upwards [hae] with y hy
  rw [jm0 D S t ht x y,
    tmk]
  exact hy
theorem n8t (t : ℝ) (ht : 0 < t)
    (x : M) (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    (∫ y, aEs D S t ht x y * f y ∂(g.e6.restrict Ω)) =
      av1 D S 0 t ht f x := by
  rw [← cGS (av1 D S 0 t ht) x f, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [jm1 D S t ht x] with y hy
  simp [hy, mul_comm]
end PoincareMT.aO.Dirichlet
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 1)) M] [Qe (𝓡 1) ∞ M]
theorem nL3 (e : ℝ ≃ M)
    (he : Qk 𝓘(ℝ, ℝ) (𝓡 1) ∞ e)
    (hne : ∀ t, deriv (fun u => extChartAt (𝓡 1) (e t) (e u)) t ≠ 0) :
    Qk (𝓡 1) 𝓘(ℝ, ℝ) ∞ e.symm := by
  intro p
  let t := e.symm p
  have hpt : e t = p := e.apply_symm_apply p
  let c := extChartAt (𝓡 1) p
  let F : ℝ → Qa ℝ (Fin 1) := fun u => c (e u)
  have hp : e t ∈ c.source := by rw [hpt]; exact mem_extChartAt_source p
  have hF : Qn ℝ ∞ F t := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (I := 𝓡 1) (n := ∞)
      (by simpa only [c, extChartAt_source] using hp)).comp t (he t))
  have hd := (hF.differentiableAt (by simp)).hasDerivAt
  have hw : deriv F t ≠ 0 := by simpa only [F, c, hpt] using hne t
  let L := ContinuousLinearMap.toSpanSingleton ℝ (deriv F t)
  have hL : Function.Bijective L := ⟨smul_left_injective ℝ hw, fun w =>
    exists_smul_eq_of_finrank_eq_one
      (finrank_euclideanSpace_fin : Module.finrank ℝ (Qa ℝ (Fin 1)) = 1)
      hw w⟩
  let A : ℝ ≃L[ℝ] Qa ℝ (Fin 1) :=
    (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  have hdA : Qw F (A : ℝ →L[ℝ] Qa ℝ (Fin 1)) t := hd.hasFDerivAt
  let f := hF.toOpenPartialHomeomorph F hdA (by simp)
  have hft : t ∈ f.source := hF.mem_toOpenPartialHomeomorph_source hdA (by simp)
  have hcp : c p = F t := by dsimp only [F]; rw [hpt]
  have htarget : F t ∈ f.target := f.map_source hft
  have hinv : ContDiffAt ℝ ∞ f.symm (F t) := hF.to_localInverse hdA (by simp)
  have hcomp : Qj (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun q => f.symm (c q)) p := by
    have hinv' : Qn ℝ ∞ f.symm (c p) := hcp ▸ hinv
    exact hinv'.contMDiffAt.comp p (contMDiffAt_extChartAt' (mem_chart_source _ p))
  have jmH : ∀ᶠ r in 𝓝 t, e r ∈ c.source :=
    (he t).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp)
  have hsrc : ∀ᶠ y in 𝓝 (F t), e (f.symm y) ∈ c.source := by
    have g8K : f.symm (F t) = t := f.left_inv hft
    apply (hinv.continuousAt.tendsto.mono_right ?_).eventually jmH
    rw [g8K]
  have bH6 : Qy c p := (contMDiffAt_extChartAt' (I := 𝓡 1)
    (n := ∞) (mem_chart_source _ p)).continuousAt
  have iJ : e.symm =ᶠ[𝓝 p] fun q => f.symm (c q) := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 1) p).mem_nhds
      (mem_extChartAt_source (I := 𝓡 1) p),
      bH6.preimage_mem_nhds (by rw [hcp]; exact f.open_target.mem_nhds htarget),
      (show Tendsto c (𝓝 p) (𝓝 (F t)) by rw [← hcp]; exact bH6).eventually hsrc]
      with q hq tjI jmI
    apply e.injective
    rw [e.apply_symm_apply]
    apply c.injOn hq jmI
    exact (f.right_inv tjI).symm
  exact hcomp.congr_of_eventuallyEq iJ
theorem tjJ (g : RiemannianMetric 1 M)
    (e : ℝ ≃ M) (he : Qk 𝓘(ℝ, ℝ) (𝓡 1) ∞ e)
    (hi : Qk (𝓡 1) 𝓘(ℝ, ℝ) ∞ e.symm)
    (hunit : ∀ t, g.cV (e t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) e t 1) = 1)
    (x : M) (v w : Qb (𝓡 1) x) :
    g.inner x v w = mvfderiv (𝓡 1) e.symm x v * mvfderiv (𝓡 1) e.symm x w := by
  obtain ⟨t, rfl⟩ := e.surjective x
  let V := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) e t 1
  have hz6 : g.inner (e t) V V = 1 := by
    have hh := congrArg (fun r : ℝ => r ^ 2) (hunit t)
    have hpos : 0 ≤ g.inner (e t) V V := by
      by_cases hz : V = 0
      · simp [hz]
      · exact (g.pos _ _ hz).le
    rw [cV, Real.sq_sqrt hpos] at hh
    simpa only [one_pow] using hh
  have hVne : V ≠ 0 := by
    intro hz
    simp only [hz, map_zero] at hz6
    exact zero_ne_one hz6
  have heq : e.symm ∘ e = id := funext e.symm_apply_apply
  have hd := congrArg (fun L => L 1) (mvfderiv_comp t
    (hi.mdifferentiable (by simp) (e t)) (he.mdifferentiable (by simp) t))
  rw [heq, mvfderiv, mfderiv_id] at hd
  have hz7 : mvfderiv (𝓡 1) e.symm (e t) V = 1 := hd.symm
  have hdim : Module.finrank ℝ (Qa ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hdim hVne v
  obtain ⟨b, hb⟩ := exists_smul_eq_of_finrank_eq_one hdim hVne w
  rw [← ha, ← hb]
  simp only [map_smul, smul_apply, smul_eq_mul, hz6, hz7, mul_one]
  exact mul_comm b a
variable [T3Space M] [Qo M] [NoncompactSpace M]
theorem nXg (g : RiemannianMetric 1 M) (hc : mC g) :
    ∃ e : M ≃ ℝ, Qk (𝓡 1) 𝓘(ℝ, ℝ) ∞ e ∧
      Qk 𝓘(ℝ, ℝ) (𝓡 1) ∞ e.symm ∧
      ∀ x (v w : Qb (𝓡 1) x),
        g.inner x v w = mvfderiv (𝓡 1) e x v * mvfderiv (𝓡 1) e x w := by
  classical
  have : Nonempty M := by
    by_contra hn
    have : IsEmpty M := not_nonempty_iff.mp hn
    exact noncompact_univ M isCompact_univ
  let p : M := Classical.arbitrary M
  obtain ⟨v, hv⟩ := exists_ne (0 : Qa ℝ (Fin 1))
  let s := g.cV p v
  have hs : 0 < s := Real.sqrt_pos.mpr (g.pos p v hv)
  let w := s⁻¹ • v
  have hw : w ≠ 0 := smul_ne_zero (inv_ne_zero hs.ne') hv
  have hnorm : g.cV p w = 1 := by
    simp only [w, cV, map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      abs_of_pos (inv_pos.mpr hs)]
    exact inv_mul_cancel₀ hs.ne'
  obtain ⟨γ, aFm, tjK, hγ, hγ0, hγd⟩ :=
    g.tjD hc p w hw
  let e := Equiv.ofBijective γ tjK
  have he : Qk 𝓘(ℝ, ℝ) (𝓡 1) ∞ e := aFm
  have hunit : ∀ t, g.cV (e t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) e t 1) = 1 := by
    intro t
    exact (g58 g hγ hγ0 hγd t).trans hnorm
  have hne : ∀ t, deriv (fun u => extChartAt (𝓡 1) (e t) (e u)) t ≠ 0 := by
    intro t hz
    have fDb := (jd5 g hγ
      (hγ.aQV (mem_univ t) (γ t) (mem_extChartAt_source _)).1).trans
        (hunit t)
    change deriv (fun u => extChartAt (𝓡 1) (γ t) (γ u)) t = 0 at hz
    simp only [hz, cV, map_zero, Real.sqrt_zero] at fDb
    exact zero_ne_one fDb
  have hi := nL3 e he hne
  exact ⟨e.symm, hi, he, tjJ g e he hi hunit⟩
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace PoincareMT
theorem sGC
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {beta : ℝ → M} {a b : ℝ → ℝ}
    {A B C : ℝ≥0} (ha : LipschitzWith A a) (hb : LipschitzWith B b)
    {S : Set ℝ} (hS : Convex ℝ S) (haS : ∀ t, a t ∈ S) (hbS : ∀ t, b t ∈ S)
    (aam : ∀ s ∈ S, ∀ t ∈ S,
      g.edist (beta s) (beta t) ≤ C * ENNReal.ofReal |s - t|)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic
      (fun t => beta (q6.cko a b (u, t))) acA) :
    IntegrableOn (abV g (eH2 beta a b))
      ((closedBall (0 : aW) (1 / 2))ᶜ ∩ n7) volume ∧
      (∫ z in (closedBall (0 : aW) (1 / 2))ᶜ ∩ n7,
        abV g (eH2 beta a b) z) = 0 := by
  let Q := (closedBall (0 : aW) (1 / 2))ᶜ ∩ ball (0 : aW) 1
  have hQ : IsOpen Q := isClosed_closedBall.isOpen_compl.inter isOpen_ball
  have hnorm (z : aW) (hz : z ∈ Q) : 1 / 2 < ‖z‖ ∧ ‖z‖ < 1 := by
    simpa only [Q, mem_inter_iff, mem_compl_iff, mem_closedBall, mem_ball,
      dist_zero_right, not_le] using hz
  obtain ⟨_, hi, hzero⟩ := sG1
    g (F := eH2 beta a b) hQ.measurableSet (by
      intro z hz
      have hn : z ≠ 0 := by
        intro heq
        have h := (hnorm z hz).1
        rw [heq, norm_zero] at h
        norm_num at h
      obtain ⟨theta, K, U, hU, zO, heq⟩ := nRT ha hb hp hn
      obtain ⟨V, hVU, hV, hzV⟩ := _root_.mem_nhds_iff.mp (inter_mem hU (hQ.mem_nhds hz))
      let ell : aW → ℝ := fun w =>
        q6.cko a b (2 * ‖w‖ - 1, theta w)
      have hmem (w : aW) (hw : w ∈ V) : ell w ∈ S :=
        q6.kJ8 hS haS hbS
          ⟨by linarith [(hnorm w (hVU hw).2).1], by linarith [(hnorm w (hVU hw).2).2]⟩
      refine ⟨ell, V, K, C, hV, hzV, zO.mono (fun w hw => (hVU hw).1), ?_⟩
      intro x hx y hy
      rw [heq x ⟨(hnorm x (hVU hx).2).1.le, (hnorm x (hVU hx).2).2.le⟩,
        heq y ⟨(hnorm y (hVU hy).2).1.le, (hnorm y (hVU hy).2).2.le⟩]
      exact aam _ (hmem x hx) _ (hmem y hy))
  have heq : Q =ᵐ[volume]
      ((closedBall (0 : aW) (1 / 2))ᶜ ∩ n7 : Set aW) := by
    filter_upwards [q6.cYd volume (0 : aW) 1] with z hz
    exact congrArg (fun b : Prop => z ∈ (closedBall (0 : aW) (1 / 2))ᶜ ∧ b) hz
  refine ⟨(integrableOn_congr_set_ae heq).mp hi, ?_⟩
  rwa [← setIntegral_congr_set heq]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Metric
open scoped Topology NNReal ENNReal
namespace PoincareMT
theorem sGB
    {E : Type*} [PseudoEMetricSpace E] {beta : ℝ → E} {a b : ℝ → ℝ}
    {A B C : ℝ≥0} (ha : LipschitzWith A a) (hb : LipschitzWith B b)
    {S : Set ℝ} (hS : Convex ℝ S) (haS : ∀ t, a t ∈ S) (hbS : ∀ t, b t ∈ S)
    (aam : LipschitzOnWith C beta S)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic
      (fun t => beta (q6.cko a b (u, t))) acA) :
    ∃ K : ℝ≥0, LipschitzOnWith K (eH2 beta a b)
      {z : aW | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
  let Q := {z : aW | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hQ : Qi Q := by
    have heq : Q = closedBall (0 : aW) 1 ∩ {z : aW | 1 / 2 ≤ ‖z‖} := by
      ext z
      simp only [Q, mem_ofPred_eq, mem_inter_iff, mem_closedBall, dist_zero_right]
      exact and_comm
    rw [heq]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hmem (theta : aW → ℝ) (z : aW) (hz : z ∈ Q) :
      q6.cko a b (2 * ‖z‖ - 1, theta z) ∈ S :=
    q6.kJ8 hS haS hbS ⟨by linarith [hz.1], by linarith [hz.2]⟩
  apply q6.fDH hQ
  · intro z hz
    have hn : z ≠ 0 := by
      intro heq
      have h := hz.1
      rw [heq, norm_zero] at h
      norm_num at h
    obtain ⟨theta, K, U, hU, zO, heq⟩ := nRT ha hb hp hn
    refine ⟨C * K, U ∩ Q, inter_mem (nhdsWithin_le_nhds hU) self_mem_nhdsWithin, ?_⟩
    intro x hx y hy
    rw [heq x hx.2, heq y hy.2]
    exact (aam.comp (zO.mono inter_subset_left)
      (fun w hw => hmem theta w hw.2)) hx hy
  · intro x hx y hy
    have h := aam (hmem cez x hx) (hmem cez y hy)
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) h
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open Proofs.lT
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem kKf (C : ℝ × (M × M) → M)
    (γ₀ γ₁ : yW (M := M)) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    b4u C γ₀ γ₁ (r • lO t) =
      C (1 - ay0 r, qo γ₁ t, qo γ₀ t) := by
  have hnorm : ‖r • lO t‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, amC, mul_one]
  have hrad : aCW (r • lO t) = lO t := by
    rw [aCW, hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [b4u, hnorm, hrad]
  rfl
theorem sHn (C : ℝ × (M × M) → M)
    (γ₀ γ₁ : yW (M := M)) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (hF : Qp (𝓡 2) (𝓡 3) (b4u C γ₀ γ₁) (r • lO t))
    (hC : Qp (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
      (1 - ay0 r, qo γ₁ t, qo γ₀ t)) :
    mfderiv (𝓡 2) (𝓡 3) (b4u C γ₀ γ₁) (r • lO t) (lO t) =
      -deriv ay0 r •
        mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
          (1 - ay0 r, qo γ₁ t, qo γ₀ t)
          (1, 0, 0) := by
  let δ : ℝ → aW := fun s => s • lO t
  have hδ : Qh δ (lO t) r := by
    simpa +instances only [one_smul] using! (hasDerivAt_id r).smul_const (lO t)
  have hδM := hδ.differentiableAt.mdifferentiableAt
  have hδv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) δ r 1 = lO t := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! hδ.deriv
  let χ := fun s => 1 - ay0 s
  have hχd : Qh χ (-deriv ay0 r) r := by
    simpa +instances only [zero_sub] using! (hasDerivAt_const r (1 : ℝ)).sub
      (eHX.differentiable (by norm_num) r).hasDerivAt
  have hχ := hχd.differentiableAt.mdifferentiableAt
  have hi : Qp 𝓘(ℝ, ℝ)
      (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3)))
      (fun s => (χ s, qo γ₁ t, qo γ₀ t)) r :=
    hχ.prodMk (mdifferentiableAt_const.prodMk mdifferentiableAt_const)
  have heq : b4u C γ₀ γ₁ ∘ δ =ᶠ[𝓝 r]
      (fun s => C (χ s, qo γ₁ t, qo γ₀ t)) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact kKf C γ₀ γ₁ hs t
  have hd := congrArg (fun D => D (1 : ℝ))
    (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3))
  erw [mfderiv_comp_apply r hF hδM, hδv] at hd
  have hc := mfderiv_comp_apply_of_eq r hC hi rfl (1 : ℝ)
  erw [mfderiv_prodMk hχ (mdifferentiableAt_const.prodMk mdifferentiableAt_const),
    mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_const] at hc
  simp only [mfderiv_const] at hc
  have hχv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) χ r 1 = -deriv ay0 r := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! hχd.deriv
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s => C (χ s, qo γ₁ t, qo γ₀ t)) r 1 =
    mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
      (χ r, qo γ₁ t, qo γ₀ t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) χ r 1, 0, 0) at hc
  rw [hχv] at hc
  apply hd.trans (hc.trans ?_)
  have hv : (-deriv ay0 r, 0, 0) = -deriv ay0 r •
      ((1, 0, 0) : ℝ × (lQ × lQ)) := by simp
  erw [hv, map_smul]
theorem sHo (C : ℝ × (M × M) → M)
    (γ₀ γ₁ : yW (M := M)) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (hF : Qp (𝓡 2) (𝓡 3) (b4u C γ₀ γ₁) (r • lO t))
    (hC : Qp (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
      (1 - ay0 r, qo γ₁ t, qo γ₀ t)) :
    mfderiv (𝓡 2) (𝓡 3) (b4u C γ₀ γ₁) (r • lO t)
        (r • aoc t) =
      mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
        (1 - ay0 r, qo γ₁ t, qo γ₀ t)
        (0, jV (qo γ₁) t, jV (qo γ₀) t) := by
  let δ : ℝ → aW := fun s => r • lO s
  have hδ : Qh δ (r • aoc t) t := (b4w t).const_smul r
  have hδM := hδ.differentiableAt.mdifferentiableAt
  have hδv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) δ t 1 = r • aoc t := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! hδ.deriv
  have hγ₀ := (bn9 γ₀ t).mdifferentiableAt one_ne_zero
  have hγ₁ := (bn9 γ₁ t).mdifferentiableAt one_ne_zero
  have hi : Qp 𝓘(ℝ, ℝ)
      (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3)))
      (fun s => (1 - ay0 r, qo γ₁ s, qo γ₀ s)) t :=
    mdifferentiableAt_const.prodMk (hγ₁.prodMk hγ₀)
  have heq : b4u C γ₀ γ₁ ∘ δ =
      (fun s => C (1 - ay0 r, qo γ₁ s, qo γ₀ s)) :=
    funext (kKf C γ₀ γ₁ hr)
  have hd := mfderiv_comp_apply t hF hδM (1 : ℝ)
  erw [heq, hδv] at hd
  have hc := mfderiv_comp_apply_of_eq t hC hi rfl (1 : ℝ)
  erw [mfderiv_prodMk mdifferentiableAt_const (hγ₁.prodMk hγ₀),
    mfderiv_prodMk hγ₁ hγ₀] at hc
  simp only [mfderiv_const] at hc
  exact hd.symm.trans hc
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qc M] [T2Space M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
omit [T2Space M] in
theorem nRY (g : RiemannianMetric 3 M)
    {gamma : yW (M := M)} (D : aok g gamma) (x y : c7y) :
    g.edist (D.map (aPu x)) (D.map (aPu y)) ≤
      ENNReal.ofReal D.axD * ENNReal.ofReal ‖(x : aW) - y‖ := by
  have hmem (z : c7y) : aPu z.val ∈ n7 := by
    change z.val ∈ aPu ⁻¹' n7
    rw [jgG]
    exact z.property
  have h := D.bZR ⟨aPu x, hmem x⟩
    ⟨aPu y, hmem y⟩
  simpa only [← map_sub, aPu.norm_map] using h
noncomputable def kKd (g : RiemannianMetric 3 M)
    {gamma : yW (M := M)} (D : aok g gamma) :
    aok g gamma where
  map := fun z => D.map (aPu z)
  b4t := D.b4t.comp aPu.continuous.continuousOn
    (fun z hz => by
      change z ∈ aPu ⁻¹' n7
      rwa [jgG])
  beY := nRZ g
    D.aLK (nRY g D)
  reparameterization := jgI.trans D.reparameterization
  aBy := fun z => D.aBy (jgI.map z)
  axD := D.axD
  aLK := D.aLK
  bZR := nRY g D
  a2y := sGE g D.map D.a2y
  bKV := by
    change 0 ≤ ∫ z in n7, abV g (fun w => D.map (aPu w)) z
    rw [nRJ]
    exact D.bKV
theorem sHg (g : RiemannianMetric 3 M)
    {gamma : yW (M := M)} (D : aok g gamma) :
    (kKd g D).area = D.area := nRJ g D.map
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qc M] [T2Space M] [SecondCountableTopology M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem sG6 (g : RiemannianMetric 3 M)
    {γ₀ γ₁ : yW (M := M)} (D : aok g γ₀)
    (hD : ∀ z : q9, D.map z = γ₀ z)
    (C : ℝ × (M × M) → M) (h0 : ∀ p q, C (0, p, q) = q)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : q9,
      Qj (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (t, γ₁ z, γ₀ z)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ n7 ∩ {z | (1 / 2 : ℝ) ≤ ‖z‖},
      ∀ y ∈ n7 ∩ {z | (1 / 2 : ℝ) ≤ ‖z‖},
        g.edist (b4u C γ₀ γ₁ x) (b4u C γ₀ γ₁ y) ≤
          ENNReal.ofReal L * ENNReal.ofReal ‖x - y‖ := by
  apply sG7 g D (b4u C γ₀ γ₁)
    (rho := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  · intro z hz
    exact nRs g D hD C h0 (by norm_num) (by norm_num) hz
  · intro z hz
    exact nRr C γ₀ γ₁ hC
      (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hz))
theorem sF2 (g : RiemannianMetric 3 M)
    {γ₀ γ₁ : yW (M := M)} (D : aok g γ₀)
    (hD : ∀ z : q9, D.map z = γ₀ z)
    (C : ℝ × (M × M) → M) (h0 : ∀ p q, C (0, p, q) = q)
    (h1 : ∀ z : q9, C (1, γ₁ z, γ₀ z) = γ₁ z)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : q9,
      Qj (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (t, γ₁ z, γ₀ z)) :
    ∃ D' : aok g γ₁,
      (∀ z : q9, D'.map z = γ₁ z) ∧
      D'.area = D.area + ∫ z in (closedBall (0 : aW) (1 / 2 : ℝ))ᶜ ∩ n7,
        abV g (b4u C γ₀ γ₁) z := by
  classical
  let σ : b4v := {
    map := id
    inverse := id
    tA := fun _ => rfl
    z7 := fun _ => rfl
    continuous_map := continuous_id
    bp3 := continuous_id }
  obtain ⟨L, hL, zO⟩ := sG6 g D hD C h0 hC
  have hint := (sGW g (1 / 2 : ℝ) hL zO).1
  obtain ⟨D', hmap, aeW⟩ := kJ7 g D
    (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (b4u C γ₀ γ₁) σ
    (fun z hz => nRs g D hD C h0 (by norm_num) le_rfl hz)
    (nRq C γ₀ γ₁ h1) hL zO hint
  refine ⟨D', ?_, aeW⟩
  intro z
  have hz : (z : aW) ∉ closedBall (0 : aW) (1 / 2 : ℝ) := by
    simp only [mem_closedBall, dist_zero_right, z.property]
    norm_num
  rw [hmap, piecewise_eq_of_notMem _ _ _ hz]
  exact nRq C γ₀ γ₁ h1 z
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M P : Type*} [Qc M] [Qc P]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qd (Qa ℝ (Fin (n+1))) P] [Qe (𝓡 (n+1)) ∞ P]
  (g : RiemannianMetric n M) (G : RiemannianMetric (n+1) P)
  (D : aO g) (DG : aO G)
  (e : (M × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ,ℝ), 𝓡 (n+1)⟯ P)
  (d7 : ∀ (z : M × ℝ) (v w : Qb ((𝓡 n).prod 𝓘(ℝ,ℝ)) z),
    G.inner (e z)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z v)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z w) =
      g.inner z.1 v.1 w.1 + v.2*w.2)
include d7 in
private theorem jjh (z : M × ℝ) :
    (∀ v w : Qb (𝓡 n) z.1,
      DG.e4 (e z)
        (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z (v, 0))
        (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z (w, 0)) =
          D.e4 z.1 v w) ∧
    DG.aF (e z) = D.aF z.1 ∧
    ∀ {K : ℝ}, 0 ≤ K →
      (∀ v w : Qb (𝓡 n) z.1, -K ≤ D.oH z.1 v w) →
      ∀ v w : Qb (𝓡 (n+1)) (e z), -K ≤ DG.oH (e z) v w := by
  let i : M → P := fun x => e (x,z.2)
  let h : P → ℝ := Prod.snd ∘ e.symm
  have hh : Qk (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ h := contMDiff_snd.comp e.symm.contMDiff
  have hi : Qk (𝓡 n) (𝓡 (n+1)) ∞ i :=
    e.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hid (x : M) (v : Qb (𝓡 n) x) :
      mfderiv (𝓡 n) (𝓡 (n+1)) i x v =
        mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e (x,z.2) (v,0) := by
    change mfderiv (𝓡 n) (𝓡 (n+1)) (e ∘ fun x => (x,z.2)) x v = _
    erw [mfderiv_comp_apply _ (e.contMDiff.mdifferentiable (by simp) _)
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const), mfderiv_prod_left]
    rfl
  have hm (x : M) (v w : Qb (𝓡 n) x) :
      g.inner x v w = G.inner (i x)
        (mfderiv (𝓡 n) (𝓡 (n+1)) i x v) (mfderiv (𝓡 n) (𝓡 (n+1)) i x w) := by
    rw [hid,hid]
    change g.inner x v w = G.inner (e (x,z.2)) _ _
    rw [d7]
    simp
  obtain ⟨hu,hz⟩ := jji g G DG e d7
  have ho (x : M) (v : Qb (𝓡 n) x) :
      G.inner (i x) (DG.gradient h (i x)) (mfderiv (𝓡 n) (𝓡 (n+1)) i x v) = 0 := by
    rw [DG.aha]
    have hc := mfderiv_comp_apply x (hh.mdifferentiable (by simp) _) (hi.mdifferentiable (by simp) _) v
    have he : h ∘ i = fun _ => z.2 := by ext x; simp [h,i]
    rw [he,mfderiv_const] at hc
    exact hc.symm
  obtain ⟨_,hR⟩ := dxY.nXO
    DG D hi hm hh hu hz ho z.1
  let L := (mfderiv (𝓡 n) (𝓡 (n+1)) i z.1).toLinearMap
  have hL (u v) : G.inner (i z.1) (L u) (L v) = g.inner z.1 u v := (hm _ _ _).symm
  have hn := nXQ hh hz (i z.1)
  have htrace := dxY.nXM DG D (i z.1) z.1 L hL
    (DG.gradient h (i z.1)) (hu _) (ho _) hR hn
  refine ⟨?_, htrace.2.1.symm, ?_⟩
  · intro v w
    simpa only [L, ContinuousLinearMap.coe_coe, hid] using (htrace.1 v w).symm
  intro K hK hsec
  exact dxY.sWS DG D (i z.1) z.1 L hL
    (DG.gradient h (i z.1)) (hu _) (ho _) hR hn hK hsec
include d7 in
theorem nX4 (z : M × ℝ) (v w : Qb (𝓡 n) z.1) :
    DG.e4 (e z)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z (v, 0))
      (mfderiv ((𝓡 n).prod 𝓘(ℝ,ℝ)) (𝓡 (n+1)) e z (w, 0)) =
        D.e4 z.1 v w :=
  (jjh g G D DG e d7 z).1 v w
include d7 in
theorem d34 (z : M × ℝ) :
    DG.aF (e z) = D.aF z.1 :=
  (jjh g G D DG e d7 z).2.1
end PoincareMT.RiemannianMetric
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem sr0 (g : RiemannianMetric n M) (D : aO g) :
    let := aAN (n := n) (M := M)
    let := aKB (n := n) (M := M)
    ∀ z : M × ℝ, (c69 g).abj.aF
      (bN9 (n := n) (M := M) z) = D.aF z.1 := by
  let := aAN (n := n) (M := M)
  let := aKB (n := n) (M := M)
  dsimp only
  intro z
  exact (jjh g (c69 g) D (c69 g).abj
    (bN9 (n := n) (M := M)) (eHa g) z).2.1
theorem srZ (g : RiemannianMetric n M)
    (D : aO g)
    (hsec : ∀ x (v w : TangentSpace (𝓡 n) x), -1 ≤ D.oH x v w) :
    let := aAN (n := n) (M := M)
    let := aKB (n := n) (M := M)
    ∀ z : M × ℝ, ∀ v w : TangentSpace (𝓡 (n+1)) z,
      -1 ≤ (c69 g).abj.oH z v w := by
  let := aAN (n := n) (M := M)
  let := aKB (n := n) (M := M)
  dsimp only
  intro z
  let e := bN9 (n := n) (M := M)
  obtain ⟨x,rfl⟩ := e.surjective z
  exact (jjh g (c69 g) D (c69 g).abj
    e (eHa g) x).2.2 zero_le_one (hsec x.1)
end PoincareMT.RiemannianMetric
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [Qe (𝓡 n) ∞ M] in
theorem jhc {v : ℝ × aZ → M}
    {ε s : ℝ} (hv : Qf ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ v
      (Ioo (-ε) ε ×ˢ univ)) (hs : s ∈ Ioo (-ε) ε) :
    Qk (𝓡 2) (𝓡 n) ∞ (fun p => v (s, p)) := by
  intro p
  have h : Qj ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ v (s, p) :=
    hv.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ p⟩)
  exact h.comp p (contMDiffAt_const.prodMk contMDiffAt_id)
theorem sIU (g : RiemannianMetric n M)
    {v : ℝ × aZ → M} {ε : ℝ} (hε : 0 < ε)
    (hv : Qf ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ v
      (Ioo (-ε) ε ×ˢ univ)) :
    Ql ℝ (fun s => aOV g (fun p => v (s, p))) 0 := by
  let E := fun q : ℝ × aZ => aPv g (fun p => v (q.1, p)) q.2
  have hE : Qf ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ E (Ioo (-ε) ε ×ˢ univ) := by
    intro q hq
    exact (nSU g v q
      (hv.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq))).contMDiffWithinAt
  have hd := q6.sIV
    (μ := auC.e6) hε hE
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩)]
    with s hs
  exact nSV g (fun p => v (s, p))
    (jhc hv hs)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open scoped Manifold ContDiff Bundle
namespace Poincare.Geometry.Riemannian.akh
open PoincareMT
theorem kIq
    {n : ℕ} {M : Type*} [Qc M] [T2Space M] [CompactSpace M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    (hsec : ∀ (x : M) (u v : Qb (𝓡 n) x),
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
        g.abj.oH x u v = 1)
    (p : M) (q : ajl n) :
    ∃ F : Qu M (ajl n),
      p ∈ F.source ∧ F p = q ∧
      Qf (𝓡 n) (𝓡 n) ∞ F F.source ∧
      Qf (𝓡 n) (𝓡 n) ∞ F.symm F.target ∧
      ∀ x ∈ F.source, ∀ v w : Qb (𝓡 n) x,
        g.inner x v w = (ady n).inner (F x)
          (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w) :=
  PoincareMT.akh.jfU g (ady n)
    g.abj (ady n).abj hsec
    emZ p q
end Poincare.Geometry.Riemannian.akh
end
end
section
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M] [Qx M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M] {g : RiemannianMetric (n + 1) M}
theorem g97
    {D : aO g} {f : M → ℝ} (hc : mC g)
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hu : aJ6 D f) (hz : aIC D f) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    let h := arI hf (⊤ : Opens M)
      (fun x _ => awM hu x) 0 g
    Nonempty (aty f) ∧ ConnectedSpace (aty f) ∧ mC h ∧
    ∃ Φ : ℝ → M → M,
      ∃ e : (aty f × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M,
        (∀ x, Φ 0 x = x) ∧
        (∀ x, IsMIntegralCurve (fun t => Φ t x) (D.gradient f)) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
          (fun z : ℝ × M => Φ z.1 z.2) ∧
        (∀ z, e z = Φ z.2 (aFs f z.1)) ∧
        (∀ z, f (e z) = z.2) ∧
        (∀ (z : aty f × ℝ) (v w : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
          g.inner (e z) (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z v)
            (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z w) =
              h.inner z.1 v.1 w.1 + v.2 * w.2) ∧
        (∀ x, (e.symm x).2 = f x) ∧
        (∀ x, aFs f (e.symm x).1 = Φ (-f x) x) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
  letI := ahu hf (⊤ : Opens M) hreg n 0
  letI := alx hf (⊤ : Opens M) hreg n 0
  refine ⟨sWg hc hf hu hz, sWl hc hf hu hz,
    sWo g hf (awM hu) hc, ?_⟩
  obtain ⟨Φ, e, h0, hΦ, hs, he, htime, oW⟩ :=
    nXI hc hf hu hz
  refine ⟨Φ, e, h0, hΦ, hs, he, ?_, ?_, htime, oW⟩
  · intro z
    have hh := htime (e z)
    rw [e.symm_apply_apply] at hh
    exact hh.symm
  · have heq : (e : aty f × ℝ → M) =
        (fun z => Φ z.2 (aFs f z.1)) := funext he
    rw [heq]
    exact nXK hf hu hz hs hΦ h0
end PoincareMT.RiemannianMetric
end
