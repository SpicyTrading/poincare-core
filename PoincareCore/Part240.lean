/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.UniformConvergence
import PoincareCore.Part236
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => ContMDiffOn
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => OpenPartialHomeomorph
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => IsManifold
local notation:max "Qh" => MDifferentiableAt
local notation:max "Qi" => NormedAddCommGroup
local notation:max "Qj" => ContDiffOn
local notation:max "Qk" => ContinuousOn
local notation:max "Ql" => HasCompactSupport
local notation:max "Qm" => ContMDiff
local notation:max "Qn" => HasDerivAt
local notation:max "Qo" => NormedSpace
local notation:max "Qp" => IsCompact
local notation:max "Qq" => MeasurableSpace
local notation:max "Qr" => ContMDiffAt
local notation:max "Qs" => ConnectedSpace
local notation:max "Qt" => ContDiff
local notation:max "Qu" => BorelSpace
local notation:max "Qv" => AffineBasis
local notation:max "Qw" => TendstoLocallyUniformly
local notation:max "Qx" => DifferentiableAt
local notation:max "Qy" => Continuous
local notation:max "Qz" => PartialDiffeomorph
local notation:max "Ja" => TangentBundle
local notation:max "Jb" => PreconnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem umO
    (g : RiemannianMetric n M) (e : M → E)
    (he : Qm (𝓡 n) (𝓡 m) 1 e) (yA : q6.aKE (n := n) e) (p : M) :
    ∃ (U : Set M) (B : M → E →L[ℝ] E →L[ℝ] ℝ),
      IsOpen U ∧ p ∈ U ∧ Qk B U ∧
      (∀ q v, 0 ≤ B q v v) ∧ (∀ q v w, B q v w = B q w v) ∧
      ∀ (f : aW → M), Qm (𝓡 2) (𝓡 n) 1 f →
        ∀ z, f z ∈ U → ∀ i j : Fin 2,
          B (f z) (fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
            (fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ j)) =
              xZ g f z i j := by
  obtain ⟨b, hb, L, hL⟩ := yA p
  let c := chartAt (Qa ℝ (Fin n)) b
  have hb' : p ∈ c.source := by simpa only [extChartAt_source] using hb
  have hL' : (fun q => L (e q)) =ᶠ[𝓝 p] c := by
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using hL
  have hsource : IsOpen c.source := c.open_source
  obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp
    (inter_mem (hsource.mem_nhds hb') hL')
  let B : M → E →L[ℝ] E →L[ℝ] ℝ := fun q =>
    (g9r g c (c q)).bilinearComp L L
  have hc : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_chart b
  have hci : Qb (𝓡 n) (𝓡 n) 1 c.symm c.target := contMDiffOn_chart_symm
  have d7 : Qk (fun q => g9r g c (c q)) U :=
    (sQy g c hci).comp
        (c.continuousOn.mono (fun q hq => (hUsub hq).1))
        (fun q hq => c.map_source (hUsub hq).1)
  refine ⟨U, B, hUopen, hpU, ?_, ?_, ?_, ?_⟩
  · apply continuousOn_clm_apply.mpr
    intro v
    apply continuousOn_clm_apply.mpr
    intro w
    exact (d7.clm_apply continuousOn_const).clm_apply continuousOn_const
  · intro q v
    exact (g.toRiemannianMetric.toCore (c.symm (c q))).re_inner_nonneg _
  · intro q v w
    exact g.symm _ _ _
  · intro f hf z hz i j
    have gud : (c ∘ f) =ᶠ[𝓝 z] (L ∘ (e ∘ f)) := by
      filter_upwards [hf.continuous.continuousAt (hUopen.mem_nhds hz)] with y hy
      exact (hUsub hy).2.symm
    have hd : Qx ℝ (e ∘ f) z :=
      (contMDiff_iff_contDiff.mp (he.comp hf)).differentiable (by simp) z
    have hdf : fderiv ℝ (c ∘ f) z = L.comp (fderiv ℝ (e ∘ f) z) := by
      rw [gud.fderiv_eq, fderiv_comp z L.differentiableAt hd, L.fderiv]
    rw [sQz g c hc hf.continuous.continuousAt (hUsub hz).1,
      hdf]
    rfl
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
local notation "V" => EuclideanSpace ℝ (Fin 2)
theorem urH
    (f : M → V) (hf : Qm (𝓡 n) (𝓡 2) ∞ f) :
    ∃ (d : ℕ) (e : M → Qa ℝ (Fin d))
      (R : Qa ℝ (Fin d) →L[ℝ] V),
      Qm (𝓡 n) (𝓡 d) ∞ e ∧ IsClosedEmbedding e ∧
      q6.aKE (n := n) e ∧ R ∘ e = f := by
  classical
  obtain ⟨d0, e0, he0, hi0, hr0⟩ := q6.fEa (n := n) (M := M)
  let F := Qa ℝ (Fin d0) × V
  let d := Module.finrank ℝ F
  let A : F ≃L[ℝ] Qa ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let w : M → F := fun p => (e0 p, f p)
  let e := A ∘ w
  have hw : Qm (𝓡 n) 𝓘(ℝ, F) ∞ w := he0.prodMk_space hf
  have he : Qm (𝓡 n) (𝓡 d) ∞ e := A.toDiffeomorph.contMDiff.comp hw
  have hwi : Function.Injective w := by
    intro p q hpq
    exact hi0.injective (congrArg Prod.fst hpq)
  have hei : IsClosedEmbedding e := he.continuous.isClosedEmbedding (A.injective.comp hwi)
  let R : Qa ℝ (Fin d) →L[ℝ] V :=
    (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin d0)) V).comp A.symm.toContinuousLinearMap
  refine ⟨d, e, R, he, hei, ?_, ?_⟩
  · intro p
    obtain ⟨b, hb, L, hL⟩ := hr0 p
    let S : Qa ℝ (Fin d) →L[ℝ] Qa ℝ (Fin n) :=
      L.comp ((ContinuousLinearMap.fst ℝ (Qa ℝ (Fin d0)) V).comp
        A.symm.toContinuousLinearMap)
    refine ⟨b, hb, S, ?_⟩
    filter_upwards [hL] with q hq
    simpa only [S, e, w, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, A.symm_apply_apply,
      ContinuousLinearMap.coe_fst'] using hq
  · funext p
    simp only [R, e, w, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, A.symm_apply_apply, ContinuousLinearMap.coe_snd']
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ul6 (H : Plane → ℝ) (x : Plane) :
    |g.inner x (D.gradient H x) (D.gradient H x)| ≤
      ‖(g.jd x).inverse‖ * ‖fderiv ℝ H x‖ ^ 2 := by
  have hdf : mvfderiv (𝓡 2) H x = fderiv ℝ H x := by
    simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    rfl
  have oR : D.gradient H x = (g.jd x).inverse (fderiv ℝ H x) := by
    unfold aO.gradient
    rw [hdf]
    rfl
  rw [D.aha, hdf, oR]
  calc
    |fderiv ℝ H x ((g.jd x).inverse (fderiv ℝ H x))| ≤
        ‖fderiv ℝ H x‖ * ‖(g.jd x).inverse (fderiv ℝ H x)‖ :=
      (fderiv ℝ H x).le_opNorm _
    _ ≤ ‖fderiv ℝ H x‖ *
        (‖(g.jd x).inverse‖ * ‖fderiv ℝ H x‖) :=
      mul_le_mul_of_nonneg_left ((g.jd x).inverse.le_opNorm _)
        (norm_nonneg _)
    _ = _ := by ring
theorem owl (H : Plane → ℝ) (x : Plane) :
    0 ≤ g.inner x (D.gradient H x) (D.gradient H x) := by
  by_cases h : D.gradient H x = 0
  · simp [h]
  · exact (g.pos x _ h).le
theorem k8w {H : Plane → ℝ}
    (hHs : Qb (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP) :
    Qk (fun x => g.inner x (D.gradient H x) (D.gradient H x)) aaP := by
  intro x hx
  obtain ⟨V, hVs, -, -, hVH⟩ := dMM a5t hHs hx
  have heq : (fun y => g.inner y (D.gradient V y) (D.gradient V y)) =ᶠ[𝓝 x]
      (fun y => g.inner y (D.gradient H y) (D.gradient H y)) := by
    filter_upwards [hVH.eventually_nhds] with y hy
    simp only [aO.gradient, Poincare.aMc hy]
  exact ((D.bsj hVs hVs).continuousAt.congr_of_eventuallyEq
    heq.symm).continuousWithinAt
theorem oxl (w : aeI D aaP)
    {H : Plane → ℝ} (hHs : Qb (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP bcb
        bqx bs5 w : Plane → ℝ)) :
    IntegrableOn (fun x => g.inner x (D.gradient H x) (D.gradient H x))
      aaP g.e6 := by
  let rho : Plane → ℝ := g.zR id
  have jD : Qy rho := continuous_iff_continuousAt.mpr fun x =>
    (g.aFq (f := id) (x := x) contMDiffAt_id
      (by simpa using Function.injective_id)).1.continuousAt
  have eIz (x : Plane) : 0 ≤ rho x := Real.sqrt_nonneg _
  have hIc : Qy (fun x : Plane => (g.jd x).inverse) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hi : (g.jd x).IsInvertible := by
      convert! g.akx x
    exact (hi.contDiffAt_map_inverse.comp x (g.afL x)).continuousAt
  let B : Plane → ℝ := fun x => |rho x| * ‖(g.jd x).inverse‖
  have hBc : Qy B := by
    dsimp only [B]
    have hn : Qy (fun A : (Plane →L[ℝ] ℝ) →L[ℝ] Plane => ‖A‖) := by
      convert! (continuous_norm (E := (Plane →L[ℝ] ℝ) →L[ℝ] Plane)) using 1
    exact jD.abs.mul (hn.comp hIc)
  obtain ⟨p, hp, hmax⟩ := dAq.exists_isMaxOn
    guk.nonempty hBc.continuousOn
  have hEc := k8w D hHs
  have aqO : IntegrableOn
      (fun x => rho x * g.inner x (D.gradient H x) (D.gradient H x)) aaP := by
    apply ((ju3 D w hHs aXS).const_mul (B p)).mono'
      ((jD.continuousOn.mul hEc).aestronglyMeasurable a5t.measurableSet)
    filter_upwards [ae_restrict_mem a5t.measurableSet] with x hx
    have hB : B x ≤ B p := hmax (((csL x).mpr hx).le)
    calc
      ‖rho x * g.inner x (D.gradient H x) (D.gradient H x)‖ =
          |rho x| * |g.inner x (D.gradient H x) (D.gradient H x)| := by
        rw [Real.norm_eq_abs, abs_mul]
      _ ≤ |rho x| * (‖(g.jd x).inverse‖ * ‖fderiv ℝ H x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (ul6 D H x) (abs_nonneg _)
      _ = B x * ‖fderiv ℝ H x‖ ^ 2 := by dsimp [B]; ring
      _ ≤ B p * ‖fderiv ℝ H x‖ ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg _)
  have hmu : g.e6 = volume.withDensity (fun x => ENNReal.ofReal (rho x)) := by
    have h := g.dxu (OpenPartialHomeomorph.refl Plane)
      contMDiffOn_id contMDiffOn_id
    simpa [rho] using h
  rw [IntegrableOn, hmu, restrict_withDensity a5t.measurableSet]
  apply (integrable_withDensity_iff_integrable_smul₀'
    ((ENNReal.continuous_ofReal.comp jD).aemeasurable) (by simp)).mpr
  simpa only [IntegrableOn, Function.comp_def, ENNReal.toReal_ofReal (eIz _), smul_eq_mul]
    using! aqO
theorem ulK (w : aeI D aaP)
    {H : Plane → ℝ} (hHs : Qb (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP bcb
        bqx bs5 w : Plane → ℝ)) :
    0 < ∫ x in aaP, g.inner x (D.gradient H x) (D.gradient H x)
      ∂g.e6 := by
  have hnon : ¬ ∃ c : ℝ, EqOn H (fun _ => c) aaP := by
    rintro ⟨c, hc⟩
    apply ujE D w c
    apply aXS.symm.trans
    filter_upwards [ae_restrict_mem a5t.measurableSet] with x hx
    exact hc hx
  obtain ⟨x, hx, oR⟩ := ujI D hHs hnon
  let E : Plane → ℝ := fun y => g.inner y (D.gradient H y) (D.gradient H y)
  let U := aaP ∩ E ⁻¹' Ioi 0
  have hEc := k8w D hHs
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (a5t.mem_nhds hy.1)
      ((hEc.continuousAt (a5t.mem_nhds hy.1)).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds hy.2))
  have hUsub : U ⊆ Function.support E ∩ aaP := by
    intro y hy
    exact ⟨ne_of_gt hy.2, hy.1⟩
  let : g.e6.IsOpenPosMeasure := b9a
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (owl D H))
    (oxl D w hHs aXS)).mpr
  exact (hU.measure_pos g.e6 ⟨x, hx, g.pos x _ oR⟩).trans_le
    (measure_mono hUsub)
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.afq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
noncomputable def fpu (t : ℝ) : ℕ :=
  if ht : t < 1 then Classical.choose (mdi t ht) else 0
theorem iCD {t : ℝ} (ht : t < 1) :
    t ∈ cia (fpu t) := by
  simpa only [fpu, dif_pos ht] using
    Classical.choose_spec (mdi t ht)
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qq M] [Qu M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qs M] {K : oz n M}
noncomputable def jZ9 (S : afq K)
    (P : agf K) (t : ℝ) :
    RiemannianMetric n (S.ar9 P 0).apv.f9.carrier :=
  (S.cCQ P (fpu t)).metric t
theorem mdj (S : afq K)
    (P : agf K) (j : ℕ) {t : ℝ}
    (ht : t ∈ cia j) :
    S.jZ9 P t = (S.cCQ P j).metric t :=
  S.yDw P _ j
    (iCD (p5d j ht)) ht
theorem yDW (S : afq K)
    (P : agf K) :
    RiemannianMetric.ahF (S.jZ9 P) (Iio 1) := by
  intro p hp
  let j := fpu p.1
  have hj : p.1 ∈ cia j := iCD hp.1
  have hn : cia j ×ˢ
      (univ : Set (S.ar9 P 0).apv.f9.carrier) ∈ 𝓝 p :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hj, mem_univ _⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply ((S.cCQ P j).smooth.contMDiffAt hn).congr_of_eventuallyEq
  filter_upwards [hn] with q hq
  simp only [S.mdj P j hq.1]
noncomputable def drq (S : afq K)
    (P : agf K) :
    bY n (S.ar9 P 0).apv.f9.carrier (Iio 1) where
  metric := S.jZ9 P
  connection t := (S.cCQ P (fpu t)).connection t
  interval := ordConnected_Iio
  nontrivial := ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  smooth := S.yDW P
  equation := by
    intro t ht x v w
    let j := fpu t
    have hj : t ∈ cia j := iCD ht
    have hd := ((S.cCQ P j).equation t hj x v w).hasDerivAt
      (isOpen_Ioo.mem_nhds hj)
    apply HasDerivAt.hasDerivWithinAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hj] with s hs
    rw [S.mdj P j hs]
theorem yDD (S : afq K)
    (P : agf K) (j : ℕ) {t : ℝ}
    (ht : t ∈ cia j) :
    (S.drq P).metric t = (S.cCQ P j).metric t := by
  change S.jZ9 P t = _
  exact S.mdj P j ht
theorem yDX (S : afq K)
    (P : agf K) {t : ℝ} (ht : t < 1) :
    mC ((S.drq P).metric t) := by
  change mC ((S.cCQ P (fpu t)).metric t)
  exact S.yDx P _ (iCD ht)
noncomputable def jZ8 (S : afq K)
    (P : agf K) :
    bY n (S.ar9 P 0).apv.f9.carrier (Iio 0) :=
  (S.drq P).translate 1
    (by rintro t ⟨s, hs, rfl⟩; change s + 1 < 1; change s < 0 at hs; linarith)
    ordConnected_Iio ⟨-2, by norm_num, -1, by norm_num, by norm_num⟩
theorem yDO (S : afq K)
    (P : agf K) {t : ℝ} (ht : t < 0) :
    mC ((S.jZ8 P).metric t) := by
  simpa only [jZ8, bY.translate] using
    S.yDX P (t := t + 1) (by linarith)
end PoincareMT.afq
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
open Poincare.Analysis.acI.aq7
namespace PoincareMT.bY.aAD
variable {n : ℕ} {M : Type*} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
  (e : Qe (Qa ℝ (Fin n)) M)
  (he : Qb (𝓡 n) (𝓡 n) ∞ e e.source)
  (hei : Qb (𝓡 n) (𝓡 n) ∞ e.symm e.target)
include he hei
theorem yCr
    {u φ : l9 n → ℝ} {z : l9 n}
    (hu : DifferentiableAt ℝ u z) (hφ : DifferentiableAt ℝ φ z)
    (hz : z ∈ domain J e) (hτ : 0 < z.2) :
    let v := fun y : l9 n => y.2 ^ (-(n : ℝ) / 2) * Real.exp (-u y)
    Canonical.ait (fun y => density F e y * v y) z * φ z +
      (∑ i, Canonical.wW i v z *
        ∑ j, bMp F e i j z * Canonical.wW j φ z) =
    z.2 ^ (-(n : ℝ) / 2) * (density F e z * Real.exp (-u z) *
      ((-deriv (fun τ => u (z.1, τ)) z.2 +
        (F.connection (-z.2)).aF (e z.1) -
          (n : ℝ) / (2 * z.2)) * φ z -
        fderiv ℝ (fun x => φ (x, z.2)) z.1
          (((F.metric (-z.2)).c7 e z.1).inverse
            (fderiv ℝ (fun x => u (x, z.2)) z.1)))) := by
  dsimp only
  have ht : Canonical.ait u z = deriv (fun τ => u (z.1, τ)) z.2 := by
    exact (hu.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv.symm
  have hs (i : Fin n) : Canonical.wW i
      (fun y : l9 n => y.2 ^ (-(n : ℝ) / 2) * Real.exp (-u y)) z =
      -(z.2 ^ (-(n : ℝ) / 2) * Real.exp (-u z)) * Canonical.wW i u z := by
    change fderiv ℝ _ z (EuclideanSpace.single i 1, 0) = _
    rw [p4N hu hτ]
    simp only [mul_zero, zero_sub, mul_neg, Canonical.wW,
      Canonical.ajA, neg_mul]
  have hpair : (∑ i, Canonical.wW i u z *
      ∑ j, bMp F e i j z * Canonical.wW j φ z) =
      density F e z * fderiv ℝ (fun x => φ (x, z.2)) z.1
        (((F.metric (-z.2)).c7 e z.1).inverse
          (fderiv ℝ (fun x => u (x, z.2)) z.1)) := by
    calc
      _ = ∑ i, ∑ j, bMp F e i j z *
          Canonical.wW j u z * Canonical.wW i φ z := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        have hsymm := aO.Dirichlet.eIf
          (g := F.metric (-z.2)) e he hei hz.1 j i
        change _ * (aO.Dirichlet.as3
          (F.metric (-z.2)) e z.1 j i * _) = _
        rw [hsymm]
        dsimp only [bMp]
        ring
      _ = _ := by
        have hsu (i) : fderiv ℝ (fun x => u (x, z.2)) z.1
            (EuclideanSpace.single i 1) = Canonical.wW i u z :=
          evq hu i
        have hsφ (i) : fderiv ℝ (fun x => φ (x, z.2)) z.1
            (EuclideanSpace.single i 1) = Canonical.wW i φ z :=
          evq hφ i
        simpa only [hsu, hsφ, bMp, density] using
          (aO.Dirichlet.cYh
            (g := F.metric (-z.2)) e z.1
              (fderiv ℝ (fun x => u (x, z.2)) z.1)
              (fderiv ℝ (fun x => φ (x, z.2)) z.1))
  rw [yCl F e he hei hu hz hτ, ht]
  simp only [hs, mul_assoc, ← Finset.mul_sum]
  rw [hpair]
  ring
end PoincareMT.bY.aAD
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qq M] [Qu M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qs M]
  {K : oz n M} {S : afq K}
theorem yBV
    (G : ahf S) (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hlim : TendstoLocallyUniformlyOn (fun k z => G.aA5 k z.1 z.2)
      l atTop (univ ×ˢ Ioi (0 : ℝ))) {τ eyD : ℝ} (hτ : 0 < τ)
    (hV : Tendsto
      (fun k => bjB K.flow 0 S.reference (S.scale (G.subsequence k) * τ))
      atTop (𝓝 eyD)) :
    (∫⁻ x, ENNReal.ofReal (τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)))
      ∂(G.limit.flow.metric (-τ)).e6) ≤ ENNReal.ofReal eyD := by
  let F (k : ℕ) (x : M) : ℝ≥0∞ := ENNReal.ofReal
    (τ ^ (-(n : ℝ) / 2) * Real.exp (-aat K.flow 0 S.reference x
      (S.scale (G.subsequence k) * τ)))
  have hF : ∀ k, Qy (F k) := fun k =>
    ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      (P.cvt S.reference (S.scale (G.subsequence k) * τ)
        (mul_pos (S.iO _) hτ)).neg))
  have ajC (k : ℕ) : (∫⁻ x, F k x
      ∂((S.rescaling (G.subsequence k)).flow.metric (-τ)).e6) =
      ENNReal.ofReal (bjB K.flow 0 S.reference (S.scale (G.subsequence k) * τ)) := by
    simpa only [auP] using
      S.p4y P (G.subsequence k) hτ
  have mc0 : Tendsto
      (fun k => ∫⁻ x, F k x ∂((S.rescaling (G.subsequence k)).flow.metric (-τ)).e6)
      atTop (𝓝 (ENNReal.ofReal eyD)) := by
    simpa only [ajC] using ENNReal.tendsto_ofReal hV
  have hlocal (U : Set G.limit.carrier.carrier) (hU : IsOpen U) (hUc : Qp (closure U)) :
      (∫⁻ x in U, ENNReal.ofReal (τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)))
        ∂(G.limit.flow.metric (-τ)).e6) ≤ ENNReal.ofReal eyD := by
    apply Poincare.Analysis.yBW n
    intro C hC
    have hconv := G.p4E P hlim hτ
      hU.measurableSet hUc
    have hprod := ENNReal.Tendsto.mul tendsto_const_nhds
      (Or.inl (pow_ne_zero n (ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans hC))))
      mc0 (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    apply le_of_tendsto_of_tendsto hconv hprod
    filter_upwards [G.p4F (neg_neg_of_pos hτ) hC
      hU hUc F hF] with k hk
    exact hk.2.trans (mul_le_mul' le_rfl (by
      simpa only [setLIntegral_univ] using
        (lintegral_mono_set (μ := ((S.rescaling (G.subsequence k)).flow.metric (-τ)).e6)
          (f := F k) (subset_univ (G.bUo k '' U)))))
  calc
    _ = ∫⁻ x in ⋃ j, G.exhaustion j,
        ENNReal.ofReal (τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)))
          ∂(G.limit.flow.metric (-τ)).e6 := by
      rw [G.aR6, setLIntegral_univ]
    _ = ⨆ j, ∫⁻ x in G.exhaustion j,
        ENNReal.ofReal (τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)))
          ∂(G.limit.flow.metric (-τ)).e6 :=
      setLIntegral_iUnion_of_directed _ (fun i j => ⟨max i j,
        G.auQ (le_max_left _ _), G.auQ (le_max_right _ _)⟩)
    _ ≤ ENNReal.ofReal eyD := iSup_le fun j =>
      hlocal (G.exhaustion j) (G.ae9 j) (G.aWt j)
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qq M] [Qu M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qs M]
  {K : oz n M} {S : afq K}
  (G : ahf S)
theorem yBU
    (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hl : Qk l (univ ×ˢ Ioi (0 : ℝ)))
    (hl0 : ∀ z ∈ univ ×ˢ Ioi (0 : ℝ), 0 ≤ l z)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ η : G.limit.carrier.carrier → ℝ,
        Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ η ∧ Ql η ∧
        (∀ x, η x ∈ Icc 0 1) ∧
        (∀ x, ((G.limit.flow.metric (-α)).edist G.limit.base x).toReal ≤ R → η x = 1) ∧
        (tsupport η ⊆ {x |
          ((G.limit.flow.metric (-α)).edist G.limit.base x).toReal ≤ 5 * R}) ∧
        ∀ τ ∈ Icc α β,
          (∫⁻ x, ENNReal.ofReal
            (τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) *
              |(G.limit.flow.metric (-τ)).inner x
                ((G.limit.flow.connection (-τ)).gradient (fun y => l (y, τ)) x)
                ((G.limit.flow.connection (-τ)).gradient η x)|)
              ∂m7 (G.limit.flow.metric (-τ))) ≤ ENNReal.ofReal (C / R) := by
  let : Jb G.limit.carrier.carrier :=
    ⟨G.limit.carrier.connected.isPreconnected⟩
  obtain ⟨B, hB, b0k⟩ :=
    G.yBO P hl hl0 hlim hα hαβ
  let H := α ^ (-(n : ℝ) / 2) * Real.sqrt (3 / α) * bOC
  have hH : 0 ≤ H := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hα.le _) (Real.sqrt_nonneg _)) gpV.le
  refine ⟨H * B, mul_nonneg hH hB, fun R hR => ?_⟩
  have aja : 0 < R := zero_lt_one.trans_le hR
  have m5 : ∀ t < 0, ∀ x : G.limit.carrier.carrier,
      ∀ v : Qc (𝓡 n) x, 0 ≤ (G.limit.flow.connection t).e4 x v v := by
    intro t ht x v
    exact ((G.limit.flow.connection t).aH9
      (G.limit.flow.connection t).bRZ x
      (G.limit.au2 t ht x) v).1
  obtain ⟨η, hη, hc, hrange, hone, hsupp, j8⟩ :=
    G.limit.flow.wlE m5 G.limit.base hα
      (G.limit.complete (-α) (neg_neg_of_pos hα)) hR
  refine ⟨η, hη, hc, hrange, hone, hsupp, fun τ hτ => ?_⟩
  have bOD : 0 < τ := hα.trans_le hτ.1
  let g := G.limit.flow.metric (-τ)
  let D := G.limit.flow.connection (-τ)
  have oR : ∀ᵐ x ∂m7 g,
      g.cV x (D.gradient (fun y => l (y, τ)) x) ≤
        Real.sqrt (3 / τ) * Real.sqrt (l (x, τ)) := by
    rw [auP]
    exact G.yBv P
      (σ := id) strictMono_id l hlim bOD
  have hpow : τ ^ (-(n : ℝ) / 2) ≤ α ^ (-(n : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hα hτ.1
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by norm_num))
  have yT : Real.sqrt (3 / τ) ≤ Real.sqrt (3 / α) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) hα hτ.1)
  have hpoint : ∀ᵐ x ∂m7 g,
      τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) *
          |g.inner x (D.gradient (fun y => l (y, τ)) x) (D.gradient η x)| ≤
        (H / R) * (Real.sqrt (l (x, τ)) * Real.exp (-l (x, τ))) := by
    filter_upwards [oR] with x hx
    have hg := hx.trans (mul_le_mul_of_nonneg_right yT (Real.sqrt_nonneg _))
    have hi : |g.inner x (D.gradient (fun y => l (y, τ)) x) (D.gradient η x)| ≤
        g.cV x (D.gradient (fun y => l (y, τ)) x) *
          g.cV x (D.gradient η x) := by
      let : Bundle.RiemannianBundle (Qc (𝓡 n) : G.limit.carrier.carrier → Type _) :=
        ⟨g.toRiemannianMetric⟩
      exact abs_real_inner_le_norm
        (D.gradient (fun y => l (y, τ)) x : Qc (𝓡 n) x)
        (D.gradient η x : Qc (𝓡 n) x)
    have hi' := hi.trans (mul_le_mul hg (j8 τ hτ.1 x) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    calc
      _ ≤ (α ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ))) *
          ((Real.sqrt (3 / α) * Real.sqrt (l (x, τ))) * (bOC / R)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)) hi'
          (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg hα.le _) (Real.exp_nonneg _))
      _ = _ := by dsimp [H]; ring
  have hBτ : (∫⁻ x, ENNReal.ofReal (Real.sqrt (l (x, τ)) * Real.exp (-l (x, τ)))
      ∂m7 g) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (b0k τ hτ).1
      (ae_of_all _ (fun x => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal (b0k τ hτ).2
  calc
    (∫⁻ x, ENNReal.ofReal (τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) *
        |g.inner x (D.gradient (fun y => l (y, τ)) x) (D.gradient η x)|)
        ∂m7 g) ≤
      ∫⁻ x, ENNReal.ofReal ((H / R) *
        (Real.sqrt (l (x, τ)) * Real.exp (-l (x, τ)))) ∂m7 g :=
      lintegral_mono_ae (hpoint.mono (fun x hx => ENNReal.ofReal_le_ofReal hx))
    _ = ENNReal.ofReal (H / R) * (∫⁻ x,
        ENNReal.ofReal (Real.sqrt (l (x, τ)) * Real.exp (-l (x, τ)))
          ∂m7 g) := by
      simp_rw [ENNReal.ofReal_mul (div_nonneg hH aja.le)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (H / R) * ENNReal.ofReal B := by gcongr
    _ = ENNReal.ofReal ((H * B) / R) := by
      rw [← ENNReal.ofReal_mul (div_nonneg hH aja.le)]
      congr 1
      ring
end PoincareMT.ahf
end
section
noncomputable section
open Set Metric
open Poincare.Riemannian.ayY
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qd M] [T2Space M] [T3Space M]
  [Qs M] [NoncompactSpace M] [Qq M] [Qu M]
  [Qf (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
theorem yIL
    (g : RiemannianMetric 3 M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    let f := a7u p
    ∃ l : ℝ, 0 < l ∧ ∀ W : ℝ, 0 ≤ W →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧
        ∀ (ε r : ℝ), 0 < ε → 0 < r → ε ≤ ε₀ → W < ε⁻¹ →
        ∀ Φ : e8 → M,
          IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
            (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) →
          (∀ z ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹, ∀ w ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹,
            Φ z = Φ w ↔ w = z ∨ w = (-z.1, z.2)) →
          acF ε 0
            (fun z v w => r⁻¹ ^ 2 * oP g Φ z v w) →
        ∀ q₀ : _root_.PoincareMT.aZ, 2 ≤ f (Φ (q₀, 0)) →
          (2 * W + 4 * (Real.pi + 1)) * r ≤ 1 / 2 →
          p ∉ Φ '' (univ ×ˢ Icc (-ε⁻¹ / 2) (ε⁻¹ / 2)) →
          let U := {x | 1 / 2 < f x ∧ f x < f (Φ (q₀, 0)) + 1 + 1 / 2}
          ∃ (u : M → ℝ) (V : Set M) (Q : M → M),
            ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
            (∀ x ∈ aDP p (f (Φ (q₀, 0)) + 2), 0 < f x →
              |u x - f x| ≤ min r (1 / 8)) ∧
            1 < u (Φ (q₀, 0)) ∧ u (Φ (q₀, 0)) < f (Φ (q₀, 0)) + 1 ∧
            (∀ x ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0) ∧
            IsCompact {x | x ∈ U ∧ u x ∈ Icc 1 (u (Φ (q₀, 0)))} ∧
            IsOpen V ∧ {x | x ∈ U ∧ u x = u (Φ (q₀, 0))} ⊆ V ∧ V ⊆ U ∧
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ Q V ∧
            MapsTo Q {x | x ∈ U ∧ u x = u (Φ (q₀, 0))} {x | x ∈ U ∧ u x = 1} ∧
            SurjOn Q {x | x ∈ U ∧ u x = u (Φ (q₀, 0))} {x | x ∈ U ∧ u x = 1} ∧
            InjOn Q {x | x ∈ U ∧ u x = u (Φ (q₀, 0))} ∧
            (∀ x ∈ U, u x = u (Φ (q₀, 0)) → ∀ v : TangentSpace (𝓡 3) x,
              mvfderiv (𝓡 3) u x v = 0 →
              g.cV (Q x) (mfderiv (𝓡 3) (𝓡 3) Q x v) ≤
                2 * g.cV x v) ∧
            ∀ (q : _root_.PoincareMT.aZ) (t : ℝ), t ∈ Icc (-W) W →
              Φ (q, t) ∈ U ∧ g.cV (Φ (q, t)) (D.gradient u (Φ (q, t))) ≤ 2 ∧
              (l / 2) * r ≤ |mvfderiv (𝓡 3) u (Φ (q, t))
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ (q, t) (0, 1))| := by
  let := g.toMetricSpace
  let f := a7u p
  obtain ⟨l, hl, hsmooth⟩ := g.p6t D hc hsec p
  refine ⟨l, hl, ?_⟩
  intro W hW
  obtain ⟨ε₀, hε₀, gLg, aIm⟩ :=
    cvx.mea
      (G := 2) hl (by norm_num) hW
  refine ⟨ε₀, hε₀, gLg, ?_⟩
  intro ε r hε hr au7 c3w Φ hΦ aiS lZ q₀ hcenter jg aKQ
  let x₀ := Φ (q₀, 0)
  let C := aDP p (f x₀ + 2)
  let U := {x | 1 / 2 < f x ∧ f x < f x₀ + 1 + 1 / 2}
  obtain ⟨u, H, V, Q, _, hu, yJ, j4, agQ, ads, hcpos, hcb,
    l7, hcompact, hV, iCP, hVU, hQ, hmaps, edR, hinj, hbound⟩ :=
    hsmooth x₀ hcenter (min r (1 / 8)) (lt_min hr (by norm_num)) (min_le_right _ _)
  refine ⟨u, V, Q, hu, yJ, hcpos, hcb, l7, hcompact, hV, iCP, hVU,
    hQ, hmaps, edR, hinj, hbound, ?_⟩
  intro q t ht
  have hz : t ∈ Ioo (-ε⁻¹) ε⁻¹ :=
    ⟨(neg_lt_neg c3w).trans_le ht.1, ht.2.trans_lt c3w⟩
  have hd := cvx.toReal_edist_center_le g Φ hε
    ((au7.trans gLg).trans (by norm_num)) hr hΦ.contMDiffOn lZ q₀ (z := (q, t)) hz
  have a8Z : dist (Φ (q, t)) x₀ ≤ 1 / 2 :=
    hd.trans ((mul_le_mul_of_nonneg_right (by linarith [(abs_le.mpr ht : |t| ≤ W)]) hr.le).trans jg)
  have hH9 : |f (Φ (q, t)) - f x₀| ≤ dist (Φ (q, t)) x₀ := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (d3c p).dist_le_mul (Φ (q, t)) x₀
  have aE5 := hH9.trans a8Z
  have bTG : 1 ≤ f (Φ (q, t)) := by linarith [(abs_le.mp aE5).1]
  have hxU : Φ (q, t) ∈ U := by
    constructor
    · linarith
    · linarith [(abs_le.mp aE5).2]
  have hxC : Φ (q, t) ∈ C :=
    (ceu (by linarith : 0 ≤ f x₀ + 2)).mp (by linarith [hxU.2])
  have hpC : p ∈ C := e9o p (f x₀ + 2)
    (by simp only [mem_closedBall, dist_self]; linarith)
  have hconvex (γ : ℝ → M) (L : ℝ) (hγ : g.og γ (Icc 0 L))
      (h0 : γ 0 ∈ C) (hL : γ L ∈ C) : MapsTo γ (Icc 0 L) C :=
    glH
      (fun ray acX _ => g.e9q
        D hc hsec (fun _ _ => rfl) acX hγ) h0 hL
  have ha := aIm g D hc Φ hε hr au7 hΦ aiS lZ hu hpC hconvex agQ aKQ
    (z := (q, t)) hz (abs_le.mpr ht) hxC (ads _ hxC bTG).1
    (ads _ hxC bTG).2 (j4 _ hxC)
  refine ⟨hxU, j4 _ hxC, ?_⟩
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr)] at ha
  have hmul := mul_le_mul_of_nonneg_right ha hr.le
  simpa only [mul_assoc, inv_mul_cancel₀ hr.ne', mul_one, mul_left_comm r⁻¹] using hmul
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open PoincareMT.axo
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space
theorem yMb
    {n : ℕ} {s' s : ℝ}
    (aEf : axa n s' s)
    (axL : bvE.{0})
    {J : ℕ → Set ℝ}
    (aeN : ∀ k, bY n (aEf.sequence.carrier k).carrier (J k))
    (d7 : ∀ k, (aeN k).metric = (aEf.sequence.flow k).flow.metric)
    {W : Set ℝ} (hW : IsOpen W) (cKv : W.OrdConnected)
    (ko : Ioo s' s ⊆ W)
    (htime : ∀ a b : ℝ, Icc a b ⊆ W → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (kq : ∀ a b : ℝ, Icc a b ⊆ W →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
        ∀ t ∈ Icc a b, ∀ x : (aEf.sequence.carrier k).carrier,
          ((aeN k).connection t).iQ x ≤ C)
    {R ρ a b : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k →
      axo (aEf.sequence.flow k).flow.metric
        (aEf.sequence.flow k).base s' s ((j : ℝ) + 1)
        (R j) (ρ j) (a j) (b j) (N j))
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, 2 * ρ j < R j)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    ∃ G : adL aEf.sequence,
      letI : TopologicalSpace G.f9.carrier := G.f9.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) G.f9.carrier :=
        G.f9.chartedSpace
      letI : IsManifold (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
      ∃ F : bY n G.f9.carrier W,
        F.metric = G.m4.flow.metric ∧
        G.f9.aio (F.metric 0) ∧
        ∀ q' : G.f9.carrier, ∀ m : ℕ,
          ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsCompact K →
          K ⊆ W ×ˢ (extChartAt (𝓡 n) q').target → TendstoUniformlyOn
            (fun k => iteratedFDeriv ℝ m
              (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
                ((aeN (G.subsequence k)).metric z.1).c7
                  ((fun x => ((G.embedding k).toFun (0, x)).2) ∘
                    (extChartAt (𝓡 n) q').symm) z.2))
            (iteratedFDeriv ℝ m
              (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
                (F.metric z.1).c7
                  (extChartAt (𝓡 n) q').symm z.2)) atTop K := by
  classical
  let : ∀ k, MetricSpace (aEf.sequence.carrier k).carrier :=
    fun k => (aEf.sequence.carrier k).aTE ((aEf.sequence.flow k).w9 0)
  have hzero : (0 : ℝ) ∈ W := ko aEf.aTF
  have z8 := yMc
    aEf axL aeN d7 hW cKv hzero htime kq cover hρ hρR ha hb
  have kF : ∀ j, ρ j / 2 ≤ R j := by
    intro j
    linarith [hρ j, hρR j]
  let U := fun _ : ℕ => ball (0 : EuclideanSpace ℝ (Fin n)) 1
  have hU : ∀ i, IsOpen (U i) := fun _ => isOpen_ball
  let : ∀ i, Nonempty (Piece U i) := fun _ => ⟨⟨0, by simp [U]⟩⟩
  let e := blw cover
  choose L c hc hL jG using mfD cover hρ ha
  have mo (i : ℕ) (t : ℝ) (ht : t ∈ W) :=
    p7Q cover hρ kF i t
      ((z8 i).2.2 t ht)
  apply yMd aEf.sequence aEf.aTF
    hW cKv ko aeN d7 htime U hU e L
    (by
      intro k i
      have hdist := (hL i k).dist_le_mul
      let : MetricSpace (aEf.sequence.carrier k).carrier :=
        (aEf.sequence.carrier k).aTE ((aeN k).metric 0)
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [d5.eWZ, d7, anZ.w9, e] using
        hdist x y) c hc
    (by
      intro k i x y
      simpa only [d5.eWZ, d7, anZ.w9, e] using
        jG i k x y)
    (mfE cover hρ kF)
    (mfF cover hρ kF)
    (by
      intro i j x y
      obtain ⟨B, hB⟩ := mfG cover L
        (fun k i => hL i k) i j x y
      refine ⟨B, fun k => ?_⟩
      simpa only [d5.eWZ, d7, anZ.w9, e] using hB k)
    (i₀ := 0) ⟨0, by simp [U]⟩ (gLw cover)
  · intro A hA
    obtain ⟨v, K, hK, hcov⟩ := mfH cover hρ A hA
    refine ⟨v, K, hK, ?_⟩
    filter_upwards [hcov] with k hk
    simpa only [d5.dDV, d7, anZ.w9,
      e, gLw] using hk
  · intro i K _ hKU
    obtain ⟨d, hd, hbound⟩ := mo i 0 hzero
    refine ⟨d, hd, ?_⟩
    simpa only [d7] using hbound.mono
      (fun k hk x hx v => hk x (hKU hx) v)
  · intro i
    simpa only [d7] using
      p7R
        cover hρ kF i hW (z8 i).1 (z8 i).2.1
  · intro t ht i x hx
    obtain ⟨d, hd, hbound⟩ := mo i t ht
    refine ⟨d, hd, ?_⟩
    simpa only [d7] using hbound.mono (fun k hk v => hk x hx v)
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.a0P
theorem wbK
    (P : aXn.{u})
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 200) :
    ∃ delta C : ℝ, 0 < delta ∧ delta < epsilon ∧ 0 < C ∧
      ∀ {M : Type u} [Qd M]
        [Qf (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qq M] [Qu M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [Qs M]
        (K : oz 3 M) (_model : ais K)
        (t : ℝ), t ≤ 0 →
          ∃ cap : nJ (K.flow.metric t),
            cap.epsilon = epsilon ∧ cap.aan = C ∧
            cap.connection = K.flow.connection t ∧ Qp (closure cap.carrier) ∧
            Qp (closure cap.carrier \ cap.core) ∧
            ∀ x : M, x ∉ cap.core →
              ∃ N : amh K t delta, N.center = x := by
  refine ⟨epsilon / 2, P.fSR.bXt (epsilon / 2), half_pos hepsilon,
    by linarith, P.fSR.fSs (half_pos hepsilon), ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K model t ht
  exact P.fSR.lEk model ht hepsilon cQ
end PoincareMT.a0P
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem v9l
    (P : a6Q.{u})
    {D : ℝ} (hD : 1 < D) :
    ∃ D₁ : ℝ, 1 < D₁ ∧
      ∀ {M : Type u} [Qd M]
        [Qf (Qa ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qq M] [Qu M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qs M]
        (K : oz 3 M) (p : M),
        ¬ Qp (Set.univ : Set M) →
        (∀ x ∈ (K.flow.metric 0).ball p
            (D * (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ)),
          ∀ a b : Qc (𝓡 3) x,
            (K.flow.connection 0).oH x a b <
              D₁ * (K.flow.connection 0).aF p) ∧
        ENNReal.ofReal
            (D₁ ^ (-3 / 2 : ℝ) * (K.flow.connection 0).aF p ^ (-3 / 2 : ℝ)) <
          m7 (K.flow.metric 0)
            ((K.flow.metric 0).ball p
              (D * (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ))) ∧
        m7 (K.flow.metric 0)
            ((K.flow.metric 0).ball p
              (D * (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ))) <
          ENNReal.ofReal
            (D₁ ^ (3 / 2 : ℝ) * (K.flow.connection 0).aF p ^ (-3 / 2 : ℝ)) := by
  obtain ⟨C, hC, acn⟩ := v9N P
    (lt_trans zero_lt_one hD)
  obtain ⟨v, V, hv, _, z9⟩ := pa5 P hD
  let D₁ : ℝ := max (max C v⁻¹) V + 1
  have hCD : C ≤ D₁ := by
    have h₁ := le_max_left C v⁻¹
    have h₂ := le_max_left (max C v⁻¹) V
    dsimp [D₁]
    linarith
  have hvD : v⁻¹ ≤ D₁ := by
    have h₁ := le_max_right C v⁻¹
    have h₂ := le_max_left (max C v⁻¹) V
    dsimp [D₁]
    linarith
  have hVD : V ≤ D₁ := by
    have := le_max_right (max C v⁻¹) V
    dsimp [D₁]
    linarith
  have hD₁ : 1 < D₁ := hC.trans_le hCD
  have v92 : 0 < D₁ := lt_trans zero_lt_one hD₁
  have aoK : D₁ ≤ D₁ ^ (3 / 2 : ℝ) :=
    Real.self_le_rpow_of_one_le hD₁.le (by norm_num)
  have jG : D₁ ^ (-3 / 2 : ℝ) ≤ v := by
    rw [neg_div, Real.rpow_neg v92.le]
    exact inv_le_of_inv_le₀ hv (hvD.trans aoK)
  have j4 : V ≤ D₁ ^ (3 / 2 : ℝ) := hVD.trans aoK
  refine ⟨D₁, hD₁, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p amp
  have aLq := K.dDh amp
  obtain ⟨N⟩ := P.normalization M K p 0 le_rfl
  have hR : 0 < (K.flow.connection 0).aF p := N.baS ▸ N.iO
  have jg : 0 ≤ (K.flow.connection 0).aF p ^ (-3 / 2 : ℝ) :=
    Real.rpow_nonneg hR.le _
  obtain ⟨lDt, lDu⟩ := z9 K p aLq
  refine ⟨?_, ?_, ?_⟩
  · intro x hx a b
    apply (le_abs_self _).trans_lt
    exact (acn K p aLq x hx a b).trans_le
      (mul_le_mul_of_nonneg_right hCD hR.le)
  · exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right jG jg)).trans_lt lDt
  · exact lDu.trans_le (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right j4 jg))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : ℕ → Type u} [∀ k, Qd (M k)]
  [∀ k, Qf (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qg (𝓡 3) ∞ (M k)] [∀ k, Qq (M k)]
  [∀ k, Qu (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
  [∀ k, SecondCountableTopology (M k)] [∀ k, Qs (M k)]
theorem v9t
    (P : a6Q.{u})
    (K : ∀ k, oz 3 (M k)) (p q : ∀ k, M k)
    (aLq : ∀ k, ¬ aWx (K k))
    (aiA : ∀ k, ((K k).flow.connection 0).aF (p k) = 1)
    (alQ : Tendsto (fun k => (((K k).flow.metric 0).edist (q k) (p k)).toReal)
      atTop atTop) :
    Tendsto (fun k => Real.sqrt (((K k).flow.connection 0).aF (q k)) *
      (((K k).flow.metric 0).edist (q k) (p k)).toReal) atTop atTop := by
  apply tendsto_atTop.2
  intro A
  obtain ⟨L, _, hL⟩ := v9r P
    (A := max 0 A) (le_max_left _ _)
  filter_upwards [(tendsto_atTop.1 alQ) (L + 1)] with k hk
  exact (le_max_right 0 A).trans
    (hL (K k) (p k) (q k) (aLq k) (aiA k) (by linarith)).le
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wao
    (P : a6Q.{u}) {A : ℝ} (hA : 0 ≤ A) :
    ∃ L : ℝ, 0 < L ∧
      ∀ {M : Type u} [Qd M]
        [Qf (Qa ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qq M] [Qu M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qs M]
        (K : oz 3 M) (p q : M),
        ¬ aWx K →
        L < Real.sqrt ((K.flow.connection 0).aF p) *
          ((K.flow.metric 0).edist q p).toReal →
        A < Real.sqrt ((K.flow.connection 0).aF q) *
          ((K.flow.metric 0).edist q p).toReal := by
  obtain ⟨C, hC, hbound⟩ := im4 P (show 0 < A + 1 by linarith)
  have hCpos : 0 < C := zero_lt_one.trans hC
  refine ⟨(A + 1) * Real.sqrt C, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p q aLq hd
  obtain ⟨N⟩ := P.normalization M K q 0 le_rfl
  have hR : 0 < (K.flow.connection 0).aF q := N.baS ▸ N.iO
  have yT : 0 < Real.sqrt ((K.flow.connection 0).aF q) :=
    Real.sqrt_pos.mpr hR
  by_contra hn
  push Not at hn
  have hp : p ∈ (K.flow.metric 0).ball q
      ((A + 1) * (K.flow.connection 0).aF q ^ (-1 / 2 : ℝ)) := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt ((K.flow.metric 0).edist_ne_top q p)).mpr
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hR.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    apply (lt_div_iff₀ yT).mpr
    nlinarith
  have hscalar := hbound K q aLq p hp
  have hroot := Real.sqrt_le_sqrt hscalar.le
  rw [Real.sqrt_mul hCpos.le] at hroot
  have hdist : 0 ≤ ((K.flow.metric 0).edist q p).toReal := ENNReal.toReal_nonneg
  have eMB : (A + 1) * Real.sqrt C < (A + 1) * Real.sqrt C := by
    calc
      (A + 1) * Real.sqrt C < Real.sqrt ((K.flow.connection 0).aF p) *
          ((K.flow.metric 0).edist q p).toReal := hd
      _ ≤ (Real.sqrt C * Real.sqrt ((K.flow.connection 0).aF q)) *
          ((K.flow.metric 0).edist q p).toReal := mul_le_mul_of_nonneg_right hroot hdist
      _ = Real.sqrt C * (Real.sqrt ((K.flow.connection 0).aF q) *
          ((K.flow.metric 0).edist q p).toReal) := by ring
      _ ≤ Real.sqrt C * A := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg C)
      _ < (A + 1) * Real.sqrt C := by nlinarith [Real.sqrt_pos.mpr hCpos]
  exact (lt_irrefl _) eMB
end PoincareMT
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
noncomputable section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.axo
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
local instance aft0 (k : ℕ) : Qd (S.carrier k).carrier :=
  (S.carrier k).topologicalSpace
local instance aft1 (k : ℕ) :
    Qf (Qa ℝ (Fin n)) (S.carrier k).carrier :=
  (S.carrier k).chartedSpace
local instance aft2 (k : ℕ) : Qg (𝓡 n) ∞ (S.carrier k).carrier :=
  (S.carrier k).isManifold
local instance ancientNormal_sourceMetric (k : ℕ) : MetricSpace (S.carrier k).carrier :=
  (S.carrier k).aTE ((S.flow k).w9 0)
theorem ioM
    {J : ℕ → Set ℝ} (aeN : ∀ k, bY n (S.carrier k).carrier (J k))
    (d7 : ∀ k, (aeN k).metric = (S.flow k).flow.metric)
    {δ : ℝ} (hδ : 0 < δ)
    (htime : ∀ s t : ℝ, t < δ → ∀ᶠ k in atTop, Icc s t ⊆ J k)
    {R ρ a b : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k → axo (S.flow k).flow.metric
      (S.flow k).base T' T ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j))
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (ha : ∀ j, 0 < a j)
    (z8 : ∀ i : ℕ,
      let raw := fun k (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
        ((S.flow k).flow.metric z.1).c7
          ((cover k (min (Nat.unpair i).1 k) (min_le_right _ _)).chart
            ⟨(Nat.unpair i).2 % (N (min (Nat.unpair i).1 k) + 1),
              Nat.mod_lt _ (Nat.succ_pos _)⟩) z.2
      a2s (Iio δ ×ˢ ball 0 (ρ (Nat.unpair i).1)) raw ∧
      (∀ K : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsCompact K →
        K ⊆ Iio δ ×ˢ ball 0 (ρ (Nat.unpair i).1) → ∀ d : ℕ, ∃ B : ℝ,
          ∀ᶠ k in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ d (raw k) z‖ ≤ B) ∧
      (∀ t ∈ Iio δ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
        ∀ x ∈ ball 0 (ρ (Nat.unpair i).1), ∀ v,
          c * ‖v‖ ^ 2 ≤ raw k (t, x) v v)) :
    ∃ G : al3 S.carrier (fun k => (aeN k).metric)
        (fun k => (S.flow k).base) δ,
      letI := G.f9.topologicalSpace
      letI := G.f9.chartedSpace
      letI := G.f9.isManifold
      G.f9.aio (G.m4.metric 0) := by
  classical
  let U := fun _ : ℕ => ball (0 : EuclideanSpace ℝ (Fin n)) 1
  have hU : ∀ i, IsOpen (U i) := fun _ => isOpen_ball
  let : ∀ i, Nonempty (Piece U i) := fun _ => ⟨⟨0, by simp [U]⟩⟩
  let e := blw cover
  choose L c hc hL jG using mfD cover hρ ha
  have mo (i : ℕ) (t : ℝ) (ht : t ∈ Iio δ) :=
    p7Q cover hρ hρR i t
      ((z8 i).2.2 t ht)
  apply adN.zlU
    S.carrier aeN (fun k => (S.flow k).base) hδ htime U hU e L
    (by
      intro k i
      have hdist := (hL i k).dist_le_mul
      let : MetricSpace (S.carrier k).carrier :=
        (S.carrier k).aTE ((aeN k).metric 0)
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [d5.eWZ, d7, anZ.w9, e] using
        hdist x y) c hc
    (by
      intro k i x y
      simpa only [d5.eWZ, d7, anZ.w9, e] using
        jG i k x y)
    (mfE cover hρ hρR)
    (mfF cover hρ hρR)
    (by
      intro i j x y
      obtain ⟨B, hB⟩ := mfG cover L
        (fun k i => hL i k) i j x y
      refine ⟨B, fun k => ?_⟩
      simpa only [d5.eWZ, d7, anZ.w9, e] using hB k)
    (i₀ := 0) ⟨0, by simp [U]⟩ (gLw cover)
  · intro R hR
    obtain ⟨s, K, hK, hcov⟩ := mfH cover hρ R hR
    refine ⟨s, K, hK, ?_⟩
    filter_upwards [hcov] with k hk
    simpa only [d5.dDV, d7, anZ.w9,
      e, gLw] using hk
  · intro i K _ hKU
    obtain ⟨d, hd, hbound⟩ := mo i 0 hδ
    refine ⟨d, hd, ?_⟩
    simpa only [d7] using hbound.mono
      (fun k hk x hx v => hk x (hKU hx) v)
  · intro i
    simpa only [d7] using
      p7R
        cover hρ hρR i isOpen_Iio (z8 i).1 (z8 i).2.1
  · intro t ht i x hx
    obtain ⟨d, hd, hbound⟩ := mo i t ht
    refine ⟨d, hd, ?_⟩
    simpa only [d7] using hbound.mono (fun k hk v => hk x hx v)
end PoincareMT.axo
end
end
section
set_option backward.isDefEq.respectTransparency true
namespace PoincareMT
theorem zmn
    {n : ℕ} {T' T : ℝ} (H : axa n T' T)
    (axL : bvE.{0}) :
    Nonempty (b17 H) := by
  apply H.zmo
  intro A R ρ a b N hA hρ hρR ha hb I bF6 hI m
  obtain ⟨B, _, hbound⟩ :=
    H.qkb
      axL bF6 hI (N := N) hA hρ hρR ha hb.le m
  exact ⟨B, hbound⟩
theorem wWu
    {n : ℕ} {T' T : ℝ} (H : axa n T' T)
    (jo : kD.{0}) :
    Nonempty (b17 H) :=
  zmn H jo.bfE
end PoincareMT
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open Poincare.Analysis.acI.aq7
namespace PoincareMT.bY.aAD
variable {n : ℕ} {M : Type*} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
  (e : Qe (Qa ℝ (Fin n)) M)
  (he : Qb (𝓡 n) (𝓡 n) ∞ e e.source)
  (hei : Qb (𝓡 n) (𝓡 n) ∞ e.symm e.target)
include he hei
theorem wlY {z : l9 n} (hz : z ∈ domain J e) (i : Fin n) :
    drift F e i z * density F e z =
      ∑ j, Canonical.wW j
        (fun y => principal F e i j y * density F e y) z := by
  have heq (j) : (fun y => principal F e i j y * density F e y) =ᶠ[𝓝 z]
      bMp F e j i := by
    filter_upwards [(cyL e).mem_nhds hz] with y hy
    rw [lGG, pg8 F e he hei hy.1]
    exact mul_comm _ _
  have hd (j) : Canonical.wW j
      (fun y => principal F e i j y * density F e y) z =
      Canonical.wW j (bMp F e j i) z := by
    exact congrArg (fun L : l9 n →L[ℝ] ℝ => L (Canonical.ajA j))
      (heq j).fderiv_eq
  simp only [hd]
  dsimp only [drift]
  field_simp [(dpl F e he hei hz.1).ne']
theorem wlZ
    {U : Set (l9 n)} (hU : IsOpen U) (hUD : U ⊆ domain J e)
    {u : l9 n → ℝ} (hu : Qj ℝ ∞ u U)
    {z : l9 n} (hz : z ∈ U) :
    (∑ i, Canonical.wW i
      (fun y => ∑ j, bMp F e i j y * Canonical.wW j u y) z) =
      density F e z * (F.connection (-z.2)).laplacian
        (fun y => u (e.symm y, z.2)) (e z.1) := by
  obtain ⟨v, hv, hvu⟩ := Poincare.Analysis.wl0 hU hu hz
  have hd (j) : Canonical.wW j v =ᶠ[𝓝 z] Canonical.wW j u := by
    filter_upwards [hvu.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun L : l9 n →L[ℝ] ℝ => L (Canonical.ajA j)) hy
  have aqc (i) :
      (fun y => ∑ j, bMp F e i j y * Canonical.wW j v y) =ᶠ[𝓝 z]
      (fun y => ∑ j, bMp F e i j y * Canonical.wW j u y) := by
    filter_upwards [Filter.eventually_all.mpr hd] with y hy
    simp only [hy]
  have hsum : (∑ i, Canonical.wW i
      (fun y => ∑ j, bMp F e i j y * Canonical.wW j v y) z) =
      ∑ i, Canonical.wW i
        (fun y => ∑ j, bMp F e i j y * Canonical.wW j u y) z := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun L : l9 n →L[ℝ] ℝ => L (Canonical.ajA i))
      (aqc i).fderiv_eq
  have hmap : ContinuousAt (fun y : M => (e.symm y, z.2)) (e z.1) :=
    (e.continuousAt_symm (e.map_source (hUD hz).1)).prodMk continuousAt_const
  have hs : (fun y => v (e.symm y, z.2)) =ᶠ[𝓝 (e z.1)]
      (fun y => u (e.symm y, z.2)) := by
    have hmap' : Tendsto (fun y : M => (e.symm y, z.2)) (𝓝 (e z.1)) (𝓝 z) := by
      simpa only [ContinuousAt, e.left_inv (hUD hz).1, Prod.eta] using hmap
    exact hvu.comp_tendsto hmap'
  rw [← hsum, pg6 F e he hei hv (hUD hz),
    (F.connection (-z.2)).aUf hs]
theorem wl1
    {U : Set (l9 n)} (hU : IsOpen U) (hUD : U ⊆ domain J e)
    {u : l9 n → ℝ} (hu : Qj ℝ ∞ u U)
    {z : l9 n} (hz : z ∈ U) :
    (Canonical.dDB (principal F e) (drift F e)).operator
      (fun y => density F e y * u y) z =
      density F e z * (Canonical.ait u z -
        (F.connection (-z.2)).laplacian (fun y => u (e.symm y, z.2)) (e z.1) +
        (F.connection (-z.2)).aF (e z.1) * u z) := by
  have hρ := (dlh F e he hei).mono hUD
  rw [Canonical.wl2 hU
    (fun i j => (fkz F e he hei i j).mono hUD)
    (fun i => (fTs F e he hei i).mono hUD) hρ hu
    (fun y hy i => wlY F e he hei (hUD hy) i) hz]
  have htime : Canonical.ait (fun y => density F e y * u y) z =
      Canonical.ait (density F e) z * u z +
        density F e z * Canonical.ait u z := by
    rw [Canonical.ait, fderiv_fun_mul
      ((hρ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
      ((hu.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))]
    simp only [add_apply, smul_apply, smul_eq_mul, Canonical.ait]
    ring
  have hdiv := wlZ F e he hei hU hUD hu hz
  simp only [lGG] at hdiv
  rw [htime, lGE F e he hei (hUD hz), hdiv]
  ring
theorem wl3
    {U : Set (l9 n)} (hU : IsOpen U) (hUD : U ⊆ domain J e)
    {u : l9 n → ℝ} (hu : Qj ℝ ∞ u U)
    (aaj : ∀ φ : l9 n → ℝ, Qt ℝ ∞ φ → Ql φ →
      tsupport φ ⊆ U → (∫ z in U, density F e z * u z *
        (-Canonical.ait φ z - (F.connection (-z.2)).laplacian
          (fun y => φ (e.symm y, z.2)) (e z.1))) = 0)
    {z : l9 n} (hz : z ∈ U) :
    Canonical.ait u z -
      (F.connection (-z.2)).laplacian (fun y => u (e.symm y, z.2)) (e z.1) +
      (F.connection (-z.2)).aF (e z.1) * u z = 0 := by
  let C := Canonical.dDB (principal F e) (drift F e)
  let w := fun z => density F e z * u z
  have hw : Qj ℝ ∞ w U := ((dlh F e he hei).mono hUD).mul hu
  have hC : C.bv3 U := Canonical.lGJ hU
    (fun i j => (fkz F e he hei i j).mono hUD)
    (fun i => (fTs F e he hei i).mono hUD)
  have adR : Canonical.cg6 C w U := by
    refine ⟨hw.continuousOn.locallyIntegrableOn hU.measurableSet, ?_⟩
    intro φ hφ hφc hφU
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [Canonical.Coefficients.pha C φ
        (fun hs => hy (hφU hs)), mul_zero])]
    convert aaj φ hφ hφc hφU using 1
    apply setIntegral_congr_fun hU.measurableSet
    intro y hy
    dsimp only [w, C]
    rw [pg9 F e he hei hφ (hUD hy)]
  have hop := (Canonical.wl4 hU C hC hw).mp adR z hz
  rw [wl1 F e he hei hU hUD hu hz] at hop
  exact (mul_eq_zero.mp hop).resolve_left (dpl F e he hei (hUD hz).1).ne'
end PoincareMT.bY.aAD
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open Poincare.Analysis.acI.aq7
namespace PoincareMT.bY.cbL
variable {n : ℕ} {M : Type*} [Qd M] [T3Space M]
  [Qq M] [Qu M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
def fTt
    (e : Qe (Qa ℝ (Fin n)) M)
    (ψ : l9 n → ℝ) : M × ℝ → ℝ :=
  (e.target ×ˢ univ).indicator (fun z => ψ (e.symm z.1, z.2))
theorem lGK
    (e : Qe (Qa ℝ (Fin n)) M)
    (ψ : l9 n → ℝ) {z : M × ℝ} (hz : z.1 ∈ e.target) :
    fTt e ψ z = ψ (e.symm z.1, z.2) :=
  indicator_of_mem (show z ∈ e.target ×ˢ univ from ⟨hz, mem_univ _⟩) _
private theorem phb
    (e : Qe (Qa ℝ (Fin n)) M)
    {ψ : l9 n → ℝ} (hc : Ql ψ)
    (hs : tsupport ψ ⊆ e.source ×ˢ univ) :
    Qp ((fun z : l9 n => (e z.1, z.2)) '' tsupport ψ) := by
  apply hc.isCompact.image_of_continuousOn
  have yI : Qk (fun z : l9 n => (e z.1, z.2))
      (e.source ×ˢ univ) :=
    (e.continuousOn.comp continuous_fst.continuousOn
      (fun z hz => hz.1)).prodMk continuous_snd.continuousOn
  exact yI.mono hs
theorem phc
    (e : Qe (Qa ℝ (Fin n)) M)
    {ψ : l9 n → ℝ} (hc : Ql ψ)
    (hs : tsupport ψ ⊆ e.source ×ˢ univ) :
    tsupport (fTt e ψ) ⊆
      (fun z : l9 n => (e z.1, z.2)) '' tsupport ψ := by
  apply closure_minimal _ (phb e hc hs).isClosed
  intro z hz
  have htarget : z.1 ∈ e.target := by
    by_contra h
    exact hz (indicator_of_notMem (fun hz' => h hz'.1) _)
  refine ⟨(e.symm z.1, z.2), subset_tsupport ψ ?_, ?_⟩
  · simpa only [Function.mem_support, lGK e ψ htarget] using hz
  · simp only [e.right_inv htarget, Prod.eta]
theorem phd
    (e : Qe (Qa ℝ (Fin n)) M)
    {ψ : l9 n → ℝ} {T : Set ℝ} (hc : Ql ψ)
    (hs : tsupport ψ ⊆ e.source ×ˢ T) :
    tsupport (fTt e ψ) ⊆ e.target ×ˢ T := by
  have hs' := hs.trans (prod_mono Subset.rfl (subset_univ T))
  intro z hz
  obtain ⟨y, hy, rfl⟩ := phc e hc hs' hz
  exact ⟨e.map_source (hs hy).1, (hs hy).2⟩
theorem wl8
    (e : Qe (Qa ℝ (Fin n)) M)
    {ψ : l9 n → ℝ} (hc : Ql ψ)
    (hs : tsupport ψ ⊆ e.source ×ˢ univ) :
    Ql (fTt e ψ) :=
  (phb e hc hs).of_isClosed_subset
    (isClosed_tsupport _) (phc e hc hs)
theorem wl9
    (e : Qe (Qa ℝ (Fin n)) M)
    (hei : Qb (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {ψ : l9 n → ℝ} (hψ : Qt ℝ ∞ ψ)
    (hc : Ql ψ) (hs : tsupport ψ ⊆ e.source ×ˢ univ) :
    Qm ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fTt e ψ) := by
  intro z
  by_cases hz : z.1 ∈ e.target
  · have hmap : Qr ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, l9 n) ∞
        (fun y : M × ℝ => (e.symm y.1, y.2)) z :=
      ((hei.contMDiffAt (e.open_target.mem_nhds hz)).comp z
        contMDiffAt_fst).prodMk_space contMDiffAt_snd
    apply (hψ.contMDiff.contMDiffAt.comp z hmap).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto z) (e.open_target.mem_nhds hz)] with y hy
    exact lGK e ψ hy
  · apply contMDiffAt_const.congr_of_eventuallyEq
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro hz'
    exact hz (phd e hc hs hz').1
theorem wma
    (e : Qe (Qa ℝ (Fin n)) M)
    {ψ : l9 n → ℝ} (hs : tsupport ψ ⊆ e.source ×ˢ univ) :
    cuE e (fTt e ψ) = ψ := by
  funext z
  by_cases hz : z.1 ∈ e.source
  · rw [iov e _ hz,
      lGK e ψ (e.map_source hz), e.left_inv hz]
  · rw [show ψ z = 0 from image_eq_zero_of_notMem_tsupport (fun h => hz (hs h).1)]
    exact indicator_of_notMem (fun h => hz h.1) _
theorem wmb
    (F : bY n M (Iio (0 : ℝ)))
    (e : Qe (Qa ℝ (Fin n)) M)
    (he : Qb (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qb (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {u : l9 n → ℝ} (hu : Qk u (e.source ×ˢ Ioi (0 : ℝ)))
    {ψ : l9 n → ℝ} (hψ : Qt ℝ ∞ ψ)
    (hc : Ql ψ) (hs : tsupport ψ ⊆ e.source ×ˢ Ioi (0 : ℝ)) :
    IntegrableOn (fun z : l9 n => aAD.density F e z * u z *
      (-Canonical.ait ψ z - (F.connection (-z.2)).laplacian
        (fun y => ψ (e.symm y, z.2)) (e z.1))) (e.source ×ˢ Ioi (0 : ℝ)) := by
  let D := e.source ×ˢ Ioi (0 : ℝ)
  let a := aAD.principal F e
  let b := aAD.drift F e
  let A := fun z => aAD.density F e z * u z *
    Canonical.dDC a b ψ z
  have hden : Qj ℝ ∞ (aAD.density F e) D := by
    simpa only [aAD.eSH] using
      aAD.dlh F e he hei
  have ha (i j) : Qj ℝ ∞ (a i j) D := by
    simpa only [aAD.eSH] using
      aAD.fkz F e he hei i j
  have hb (i) : Qj ℝ ∞ (b i) D := by
    simpa only [aAD.eSH] using
      aAD.fTs F e he hei i
  have hd (i) : Qt ℝ ∞ (Canonical.wW i ψ) :=
    (hψ.fderiv_right (by simp)).clm_apply contDiff_const
  have hdd (i j) : Qt ℝ ∞ (Canonical.wW j (Canonical.wW i ψ)) :=
    ((hd i).fderiv_right (by simp)).clm_apply contDiff_const
  have ht : Qt ℝ ∞ (Canonical.ait ψ) :=
    (hψ.fderiv_right (by simp)).clm_apply contDiff_const
  have hop : Qj ℝ ∞ (Canonical.dDC a b ψ) D :=
    (ht.contDiffOn.neg.sub (ContDiffOn.sum (fun i _ => ContDiffOn.sum
      (fun j _ => (ha i j).mul (hdd i j).contDiffOn)))).sub
      (ContDiffOn.sum (fun i _ => (hb i).mul (hd i).contDiffOn))
  have hAc : Qk A D := (hden.continuousOn.mul hu).mul hop.continuousOn
  have hsA : Function.support A ⊆ tsupport ψ := by
    intro z hz
    by_contra hzψ
    exact hz (by
      dsimp only [A]
      rw [Canonical.phe a b ψ hzψ, mul_zero])
  have hAi : Integrable A := (integrableOn_iff_integrable_of_support_subset hsA).mp
    ((hAc.mono hs).integrableOn_compact hc.isCompact)
  apply hAi.integrableOn.congr_fun _ (e.open_source.prod isOpen_Ioi).measurableSet
  intro z hz
  have hz' : z ∈ aAD.domain (Iio (0 : ℝ)) e := by
    simpa only [aAD.eSH] using hz
  dsimp only [A]
  rw [aAD.lGH F e he hei hψ hz']
  dsimp only [Canonical.dDC, a, b]
  ring
theorem phf
    (F : bY n M (Iio (0 : ℝ)))
    (e : Qe (Qa ℝ (Fin n)) M)
    (he : Qb (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qb (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {u : M × ℝ → ℝ} (hu : Qk u (univ ×ˢ Ioi (0 : ℝ)))
    (aaj : ∀ φ : M × ℝ → ℝ,
      Qm ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ → Ql φ →
      tsupport φ ⊆ univ ×ˢ Ioi (0 : ℝ) → cSB F u φ = 0)
    {ψ : l9 n → ℝ} (hψ : Qt ℝ ∞ ψ)
    (hc : Ql ψ) (hs : tsupport ψ ⊆ e.source ×ˢ Ioi (0 : ℝ)) :
    (∫ z in e.source ×ˢ Ioi (0 : ℝ),
      aAD.density F e z * u (e z.1, z.2) *
        (-Canonical.ait ψ z - (F.connection (-z.2)).laplacian
          (fun y => ψ (e.symm y, z.2)) (e z.1))) = 0 := by
  have hs' := hs.trans (prod_mono Subset.rfl (subset_univ (Ioi (0 : ℝ))))
  let φ := fTt e ψ
  have hφ := wl9 e hei hψ hc hs'
  have hφc := wl8 e hc hs'
  have hφs := phd e hc hs
  have hpull : cuE e φ = ψ := wma e hs'
  have huc : Qk (fun z : l9 n => u (e z.1, z.2))
      (e.source ×ˢ Ioi (0 : ℝ)) :=
    hu.comp ((e.continuousOn.comp continuous_fst.continuousOn
      (fun z hz => hz.1)).prodMk continuous_snd.continuousOn)
      (fun z hz => ⟨mem_univ _, hz.2⟩)
  have hBi := wmb F e he hei huc hψ hc hs
  have fGU : IntegrableOn (fun z : l9 n =>
      (F.metric (-z.2)).zR e z.1 * u (e z.1, z.2) *
        (-Canonical.ait (cuE e φ) z -
          (F.connection (-z.2)).laplacian
            (fun y => cuE e φ (e.symm y, z.2)) (e z.1)))
      (e.source ×ˢ Ioi (0 : ℝ)) := by
    rw [hpull]
    exact hBi
  have bix := pg5 F e he hei hu hφ hφc hφs fGU
  rw [aaj φ hφ hφc (hφs.trans (prod_mono (subset_univ _) Subset.rfl)), hpull] at bix
  exact neg_eq_zero.mp bix.symm
theorem wmc
    (F : bY n M (Iio (0 : ℝ))) {l : M × ℝ → ℝ}
    (hl : Qk l (univ ×ˢ Ioi (0 : ℝ)))
    (aaj : ∀ φ : M × ℝ → ℝ,
      Qm ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ → Ql φ →
      tsupport φ ⊆ univ ×ˢ Ioi (0 : ℝ) →
      cSB F (fun z => z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z)) φ = 0) :
    Qb ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ l (univ ×ˢ Ioi (0 : ℝ)) := by
  let u : M × ℝ → ℝ := fun z => z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z)
  have hu : Qk u (univ ×ˢ Ioi (0 : ℝ)) :=
    (continuousOn_snd.rpow_const (fun z hz => Or.inl (ne_of_gt hz.2))).mul
      (Real.continuous_exp.comp_continuousOn hl.neg)
  intro z hz
  let e := (chartAt (Qa ℝ (Fin n)) z.1).symm
  have he : Qb (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart_symm
  have hei : Qb (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart
  let D := e.source ×ˢ Ioi (0 : ℝ)
  have hD : IsOpen D := e.open_source.prod isOpen_Ioi
  have wmd : D ⊆ aAD.domain (Iio (0 : ℝ)) e := by
    rw [aAD.eSH]
  have hlc : Qk (fun y : l9 n => l (e y.1, y.2)) D :=
    hl.comp ((e.continuousOn.comp continuous_fst.continuousOn
      (fun y hy => hy.1)).prodMk continuous_snd.continuousOn)
      (fun y hy => ⟨mem_univ _, hy.2⟩)
  have hc : Qj ℝ ∞ (fun y : l9 n => l (e y.1, y.2)) D := by
    apply aAD.wl7 F e he hei
      hD wmd (fun y hy => hy.2) hlc
    intro ψ hψ hψc hψD
    have hp := phf F e he hei hu aaj hψ hψc hψD
    simpa only [u, mul_assoc] using hp
  have hp : z.1 ∈ e.target := mem_chart_source _ z.1
  have hx : (e.symm z.1, z.2) ∈ D := ⟨e.map_target hp, hz.2⟩
  have hmap : Qr ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, l9 n) ∞
      (fun y : M × ℝ => (e.symm y.1, y.2)) z :=
    ((hei.contMDiffAt (e.open_target.mem_nhds hp)).comp z
      contMDiffAt_fst).prodMk_space contMDiffAt_snd
  apply (((hc.contDiffAt (hD.mem_nhds hx)).contMDiffAt.comp z hmap).congr_of_eventuallyEq
    ?_).contMDiffWithinAt
  filter_upwards [(continuous_fst.tendsto z) (e.open_target.mem_nhds hp)] with y hy
  change l y = l (e (e.symm y.1), y.2)
  rw [e.right_inv hy]
end PoincareMT.bY.cbL
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY.cbL
variable {n : ℕ} {M : Type*} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem lGC (χ : M → ℝ) (η : ℝ → ℝ) :
    tsupport (fun z : M × ℝ => χ z.1 * η z.2) ⊆ tsupport χ ×ˢ tsupport η := by
  apply closure_minimal ?_ ((isClosed_tsupport χ).prod (isClosed_tsupport η))
  intro z hz
  exact ⟨subset_tsupport χ (mul_ne_zero_iff.mp hz).1,
    subset_tsupport η (mul_ne_zero_iff.mp hz).2⟩
def pgT {α β : ℝ} {χ : M → ℝ} {η : ℝ → ℝ}
    (hχ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (hχc : Ql χ)
    (hη : Qt ℝ ∞ η) (hηc : Ql η)
    (hηs : tsupport η ⊆ Ioo α β) : bSk (n := n) ((univ : Set M) ×ˢ Ioo α β) :=
  ⟨fun z => χ z.1 * η z.2,
    (hχ.comp contMDiff_fst).mul (hη.contMDiff.comp contMDiff_snd),
    ((hχc.isCompact.prod hηc.isCompact).of_isClosed_subset (isClosed_tsupport _)
      (lGC χ η)),
    (lGC χ η).trans (prod_mono (subset_univ _) hηs)⟩
theorem wlL (F : bY n M J)
    {χ : M → ℝ} {η : ℝ → ℝ}
    (hη : Qt ℝ ∞ η) (z : M × ℝ) :
    bmW F (fun z => χ z.1 * η z.2) z =
      deriv η z.2 * χ z.1 + η z.2 * (F.connection (-z.2)).laplacian χ z.1 := by
  unfold bmW
  dsimp only
  rw [deriv_const_mul _ (hη.differentiable (by simp) z.2)]
  have heq : (fun x => χ x * η z.2) = (fun x => η z.2 * χ x) :=
    funext (fun x => mul_comm _ _)
  rw [heq, (F.connection (-z.2)).beZ]
  rw [mul_comm (χ z.1)]
section Measure
variable [Qq M] [Qu M] [T3Space M]
theorem wls
    (F : bY n M J) {u : M × ℝ → ℝ} {τ : ℝ}
    (hu : Qy (fun x => u (x, τ)))
    {χ : M → ℝ} {η : ℝ → ℝ}
    (hχ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (hχc : Ql χ)
    (hη : Qt ℝ ∞ η) :
    (∫ x, u (x, τ) * bmW F (fun z => χ z.1 * η z.2) (x, τ)
      ∂(F.metric (-τ)).e6) =
      deriv η τ * (∫ x, u (x, τ) * χ x ∂(F.metric (-τ)).e6) +
      η τ * (∫ x, u (x, τ) * (F.connection (-τ)).laplacian χ x
        ∂(F.metric (-τ)).e6) := by
  have hi : Integrable (fun x => u (x, τ) * χ x) (F.metric (-τ)).e6 :=
    (hu.mul hχ.continuous).integrable_of_hasCompactSupport hχc.mul_left
  have hj := (F.connection (-τ)).glM
    hu hχ hχc
  have heq : (fun x => u (x, τ) * bmW F (fun z => χ z.1 * η z.2) (x, τ)) =
      (fun x => deriv η τ * (u (x, τ) * χ x) +
        η τ * (u (x, τ) * (F.connection (-τ)).laplacian χ x)) := by
    funext x
    rw [wlL F hη]
    ring
  rw [heq, integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul,
    integral_const_mul]
end Measure
end PoincareMT.bY.cbL
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
open PoincareMT.aaE.Variation.Geometry
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem epz {g : RiemannianMetric n M}
    (D : aO g) (p : M) {γ : ℝ → M} {x : ℝ}
    (hγ : Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ x)
    (hsource : γ x ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    {U : Set ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (v : ℝ → Qa ℝ (Fin n)) (hv : Qj ℝ ∞ v U) :
    adf D γ (fun r ↦ aaf p (v r) (γ r)) x =
      aaf p (deriv v x) (γ x) +
        D.connection (aaf p (v x)) (γ x) (jV γ x) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let W := fun r q ↦ aaf p (v r) q
  have hW : Qh ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n))
      (fun z : ℝ × M ↦ (⟨z.2, W z.1 z.2⟩ : Ja (𝓡 n) M)) (x, γ x) :=
    ((dy6 p v U hv).contMDiffAt
      (prod_mem_nhds (hU.mem_nhds hx)
        ((chartAt (Qa ℝ (Fin n)) p).open_source.mem_nhds hsource))).mdifferentiableAt
      (by simp)
  let L := (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) (γ x)).inverse
  have htime : Qn (fun r ↦ W r (γ x)) (aaf p (deriv v x) (γ x)) x :=
    L.hasFDerivAt.comp_hasDerivAt x
      (((hv x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have heq := (jpe W (γ x) x hW).unique htime
  rw [jpf D hγ W hW, heq]
theorem h4e {g : RiemannianMetric n M}
    (D : aO g) (c : ℝ → ℝ → M)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hc : Qb (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ (fun z : ℝ × ℝ ↦ c z.1 z.2) Ω)
    {x t : ℝ} (hxt : (x, t) ∈ Ω) :
    adf D (fun s ↦ c x s)
        (fun s ↦ jV (fun y ↦ c y s) x) t =
      adf D (fun y ↦ c y t)
        (fun y ↦ jV (fun s ↦ c y s) t) x := by
  let p := c x t
  let e := chartAt (Qa ℝ (Fin n)) p
  let U := Ω ∩ (fun z : ℝ × ℝ ↦ c z.1 z.2) ⁻¹' e.source
  have hU : IsOpen U := hc.continuousOn.isOpen_inter_preimage hΩ e.open_source
  have hbase : c x t ∈ e.source := mem_chart_source _ p
  have hz : (x, t) ∈ U := ⟨hxt, hbase⟩
  let q : ℝ × ℝ → Qa ℝ (Fin n) := fun z ↦ e (c z.1 z.2)
  have hq : Qj ℝ ∞ q U :=
    (contMDiffOn_chart.comp (hc.mono Set.inter_subset_left) (fun z hz ↦ hz.2)).contDiffOn
  have bsL (z : ℝ × ℝ) (hz : z ∈ U) :
      Qh (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) (fun z : ℝ × ℝ ↦ c z.1 z.2) z :=
    ((hc z hz.1).contMDiffAt (hΩ.mem_nhds hz.1)).mdifferentiableAt (by simp)
  have hfst (z : ℝ × ℝ) : Qh (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ))
      (fun r : ℝ ↦ (r, z.2)) z.1 :=
    (differentiableAt_id.prodMk (differentiableAt_const z.2)).mdifferentiableAt
  have hsnd (z : ℝ × ℝ) : Qh (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ))
      (fun r : ℝ ↦ (z.1, r)) z.2 :=
    ((differentiableAt_const z.1).prodMk differentiableAt_id).mdifferentiableAt
  have hX (z : ℝ × ℝ) (hz : z ∈ U) :
      aaf p (aaE.Variation.Geometry.aue q z) (c z.1 z.2) =
        jV (fun r ↦ c r z.2) z.1 :=
    xT.bOK p (fun r ↦ c r z.2) z.1
      (aaE.Variation.Geometry.aue q z) hz.2
      (by simpa only [Function.comp_def] using (bsL z hz).comp z.1 (hfst z))
      (aaE.Variation.Geometry.bkj q
        (((hq z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)))
  have hT (z : ℝ × ℝ) (hz : z ∈ U) :
      aaf p (aaE.Variation.Geometry.apJ q z) (c z.1 z.2) =
        jV (fun r ↦ c z.1 r) z.2 :=
    xT.bOK p (fun r ↦ c z.1 r) z.2
      (aaE.Variation.Geometry.apJ q z) hz.2
      (by simpa only [Function.comp_def] using (bsL z hz).comp z.2 (hsnd z))
      (aaE.Variation.Geometry.bCn q
        (((hq z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)))
  let V := (fun r : ℝ ↦ (x, r)) ⁻¹' U
  let W := (fun r : ℝ ↦ (r, t)) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
  have hW : IsOpen W := hU.preimage (continuous_id.prodMk continuous_const)
  let v : ℝ → Qa ℝ (Fin n) := fun r ↦ aaE.Variation.Geometry.aue q (x, r)
  let w : ℝ → Qa ℝ (Fin n) := fun r ↦ aaE.Variation.Geometry.apJ q (r, t)
  have hA := aaE.Variation.Geometry.b48 hU q hq
  have hB := aaE.Variation.Geometry.b5a hU q hq
  have hv : Qj ℝ ∞ v V :=
    hA.comp (contDiffOn_const.prodMk contDiffOn_id) (fun r hr ↦ hr)
  have hw : Qj ℝ ∞ w W :=
    hB.comp (contDiffOn_id.prodMk contDiffOn_const) (fun r hr ↦ hr)
  have hleft : adf D (fun s ↦ c x s)
        (fun s ↦ jV (fun y ↦ c y s) x) t =
      aaf p (deriv v t) (c x t) +
        D.connection (aaf p (v t)) (c x t) (jV (fun s ↦ c x s) t) := by
    calc
      _ = adf D (fun s ↦ c x s)
          (fun s ↦ aaf p (v s) (c x s)) t := bsN D
          (γ := fun s ↦ c x s) (Y := fun s ↦ jV (fun y ↦ c y s) x)
          (Z := fun s ↦ aaf p (v s) (c x s)) (x := t) (by
            filter_upwards [hV.mem_nhds hz] with s hs
            exact (hX (x, s) hs).symm)
      _ = _ := epz D p (γ := fun s ↦ c x s) (x := t)
        (by simpa only [Function.comp_def] using (bsL (x, t) hz).comp t (hsnd (x, t)))
        hbase hV hz v hv
  have hright : adf D (fun y ↦ c y t)
        (fun y ↦ jV (fun s ↦ c y s) t) x =
      aaf p (deriv w x) (c x t) +
        D.connection (aaf p (w x)) (c x t) (jV (fun y ↦ c y t) x) := by
    calc
      _ = adf D (fun y ↦ c y t)
          (fun y ↦ aaf p (w y) (c y t)) x := bsN D
          (γ := fun y ↦ c y t) (Y := fun y ↦ jV (fun s ↦ c y s) t)
          (Z := fun y ↦ aaf p (w y) (c y t)) (x := x) (by
            filter_upwards [hW.mem_nhds hz] with y hy
            exact (hT (y, t) hy).symm)
      _ = _ := epz D p (γ := fun y ↦ c y t) (x := x)
        (by simpa only [Function.comp_def] using (bsL (x, t) hz).comp x (hfst (x, t)))
        hbase hW hz w hw
  have hdv : deriv v t = aaE.Variation.Geometry.apJ (aaE.Variation.Geometry.aue q) (x, t) :=
    (aaE.Variation.Geometry.bCn (aaE.Variation.Geometry.aue q)
      (((hA (x, t) hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))).deriv
  have hdw : deriv w x = aaE.Variation.Geometry.aue (aaE.Variation.Geometry.apJ q) (x, t) :=
    (aaE.Variation.Geometry.bkj (aaE.Variation.Geometry.apJ q)
      (((hB (x, t) hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))).deriv
  have aaL (a : Qa ℝ (Fin n)) :=
    ((biP p a).contMDiffAt (e.open_source.mem_nhds hbase)).mdifferentiableAt
      (by simp)
  have bl7 := D.connection.torsion_eq_zero_iff.mp D.aTg (aaL (w x)) (aaL (v t))
  rw [cZw p (w x) (v t) (c x t) hbase] at bl7
  have hconn := sub_eq_zero.mp bl7
  rw [hleft, hright, hdv, hdw,
    aaE.Variation.Geometry.iDR q ((hq (x, t) hz).contDiffAt (hU.mem_nhds hz)),
    ← hT (x, t) hz, ← hX (x, t) hz]
  exact congrArg (_ + ·) hconn
end PoincareMT.oY
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
set_option maxHeartbeats 800000 in
theorem fHI
    (g : RiemannianMetric n M) (D : aO g)
    {circumference : ℝ} (C : a37 circumference)
    (P : bqh C n M)
    (G : RiemannianMetric (n + 1) P.Point) (DG : aO G)
    (hG : ∀ (q : P.Point) (V W : Qc (𝓡 (n + 1)) q),
      G.inner q V W = g.inner q.1 (P.split q V).1 (P.split q W).1 +
        C.abN.inner q.2 (P.split q V).2 (P.split q W).2)
    (p : M) (v w : Qa ℝ (Fin n)) (r s : ℝ) (q : P.Point)
    (hq : q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    P.split q (DG.connection (P.aHO p w s) q
      (P.aHO p v r q)) =
        (D.connection (PoincareMT.aaE.Variation.Geometry.aaf p w) q.1
          (PoincareMT.aaE.Variation.Geometry.aaf p v q.1), 0) := by
  let := P.chartedSpace
  let : RiemannianBundle (Qc (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let E := Qa ℝ (Fin n)
  let X := fun u : E => PoincareMT.aaE.Variation.Geometry.aaf p u
  let A := fun (u : E) (a : ℝ) => P.aHO p u a
  have hfst : Qm (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.Point → M) :=
    contMDiff_fst.comp P.aI7
  have hopen : IsOpen {z : P.Point | z.1 ∈ (chartAt E p).source} :=
    (chartAt E p).open_source.preimage hfst.continuous
  have hA (u : E) (a : ℝ) : Qr (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      (T% (A u a)) q :=
    (P.c9p p u a).contMDiffAt (hopen.mem_nhds hq)
  have hX (u : E) : Qr (𝓡 n) (𝓡 n).tangent ∞ (T% (X u)) q.1 :=
    (PoincareMT.aaE.Variation.Geometry.biP p u).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hq)
  have hinner (u v : E) (a b : ℝ) (z : P.Point) :
      G.inner z (A u a z) (A v b z) = g.inner z.1 (X u z.1) (X v z.1) + a * b := by
    rw [hG]
    dsimp only [A]
    rw [P.bor, P.bor]
    simp only [map_smul, smul_apply, smul_eq_mul, (d47 C).gq3,
      mul_one, X]
    rw [mul_comm a b]
  have hd (u v w : E) (a b c : ℝ) :
      mvfderiv (𝓡 (n + 1)) (fun z => G.inner z (A v b z) (A w c z)) q (A u a q) =
        mvfderiv (𝓡 n) (fun x => g.inner x (X v x) (X w x)) q.1 (X u q.1) := by
    let f : M → ℝ := fun x => g.inner x (X v x) (X w x)
    have hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) f q.1 :=
      ((hX v).inner_bundle (hX w)).mdifferentiableAt (by simp)
    have he : (fun z => G.inner z (A v b z) (A w c z)) =
        fun z : P.Point => f z.1 + b * c := funext (hinner v w b c)
    rw [he]
    change mvfderiv (𝓡 (n + 1)) (fun z => (f ∘ Prod.fst) z + b * c) q (A u a q) = _
    rw [mvfderiv_fun_add (hf.comp q (hfst.mdifferentiableAt (by simp)))
      mdifferentiableAt_const, mvfderiv_const, add_zero]
    have h := mvfderiv_comp_apply (f := (Prod.fst : P.Point → M)) (g := f) q hf
      (hfst.mdifferentiableAt (by simp)) (A u a q)
    change mvfderiv (𝓡 (n + 1)) (f ∘ Prod.fst) q (A u a q) = _
    rw [h, ← P.bmo]
    change mvfderiv (𝓡 n) f q.1 (P.split q (P.aHO p u a q)).1 = _
    rw [P.bor]
  have hb (u v : E) (a b : ℝ) :
      VectorField.mlieBracket (𝓡 (n + 1)) (A u a) (A v b) q = 0 :=
    P.eyO p u v a b q hq
  have hbx (u v : E) : VectorField.mlieBracket (𝓡 n) (X u) (X v) q.1 = 0 :=
    PoincareMT.aaE.Variation.Geometry.cZw p u v q.1 hq
  have hpair (z : E) (l : ℝ) :
      G.inner q (DG.connection (A w s) q (A v r q)) (A z l q) =
        g.inner q.1 (D.connection (X w) q.1 (X v q.1)) (X z q.1) := by
    have h := aaH.ffI DG (X := A v r) (Y := A w s) (Z := A z l)
      ((hA v r).mdifferentiableAt (by simp)) ((hA w s).mdifferentiableAt (by simp))
      ((hA z l).mdifferentiableAt (by simp))
    have hs := aaH.ffI D (X := X v) (Y := X w) (Z := X z)
      ((hX v).mdifferentiableAt (by simp)) ((hX w).mdifferentiableAt (by simp))
      ((hX z).mdifferentiableAt (by simp))
    simp only [hb, map_zero, zero_apply, sub_zero, add_zero, hd] at h
    simp only [hbx, map_zero, zero_apply, sub_zero, add_zero] at hs
    linarith only [h, hs]
  let U := DG.connection (A w s) q (A v r q)
  let V := (P.split q).symm (D.connection (X w) q.1 (X v q.1), 0)
  have af3 (W : Qc (𝓡 (n + 1)) q) : G.inner q U W = G.inner q V W := by
    obtain ⟨z, l, hz⟩ := P.dy7 p q hq W
    rw [← hz]
    have hV : G.inner q V (A z l q) =
        g.inner q.1 (D.connection (X w) q.1 (X v q.1)) (X z q.1) := by
      rw [hG]
      dsimp only [V, A]
      rw [ContinuousLinearEquiv.apply_symm_apply, P.bor]
      simp only [map_zero, zero_apply, add_zero]
      rfl
    exact (hpair z l).trans hV.symm
  have heq : U = V := by
    by_contra hne
    have hzero : G.inner q (U - V) (U - V) = 0 := by
      rw [(G.inner q).map_sub U V]
      change G.inner q U (U - V) - G.inner q V (U - V) = 0
      exact sub_eq_zero.mpr (af3 (U - V))
    exact (ne_of_gt (G.pos q (U - V) (sub_ne_zero.mpr hne))) hzero
  change P.split q U = _
  rw [heq]
  exact (P.split q).apply_symm_apply _
end PoincareMT.oY
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.Variation.Geometry
  (miq iEr qbW be2 dCt qbX)
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qs M] [T3Space M] [SecondCountableTopology M]
theorem qgn {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T iE : ℝ) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (b : ℝ) (hb : 0 ≤ b) (hbmax : b < iE) :
    ∃ A : ℝ, 0 < A ∧ ∀ s ∈ Set.Icc 0 (Real.sqrt b), ∀ (x : M)
      (V : Qc (𝓡 n) x),
      |4 * s ^ 2 * mvfderiv (𝓡 n) (F.connection (T - s ^ 2)).aF x V -
        4 * s * (F.connection (T - s ^ 2)).e4 x V V| ≤
        A * ((F.metric (T - s ^ 2)).inner x V V + 1) := by
  obtain ⟨C1, hC1, hderiv⟩ :=
    mjw F jo T iE aaJ ko acn
      1 b hb hbmax
  obtain ⟨K, hK, hbound⟩ := acn.2
  let B : ℝ := (n : ℝ) * K
  let C : ℝ := (n : ℝ) ^ 2 * C1
  let H : ℝ := Real.sqrt b
  let A0 : ℝ := 2 * H ^ 2 * C + 4 * H * B
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg n) hK
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) hC1.le
  have hA0 : 0 ≤ A0 := by dsimp [A0, H]; positivity
  refine ⟨A0 + 1, by linarith, ?_⟩
  intro s hs x V
  have hs2 : s ^ 2 ∈ Set.Icc 0 b := by
    refine ⟨sq_nonneg s, ?_⟩
    nlinarith [Real.sq_sqrt hb, hs.1, hs.2, Real.sqrt_nonneg b]
  have ht : T - s ^ 2 ∈ Set.Icc (T - iE) T := by
    constructor <;> linarith [hs2.1, hs2.2]
  let g := F.metric (T - s ^ 2)
  let D := F.connection (T - s ^ 2)
  let e : ℝ := g.inner x V V
  have he : 0 ≤ e := by
    rcases eq_or_ne V 0 with rfl | hV
    · simp [e]
    · exact (g.pos x V hV).le
  have hdR : |mvfderiv (𝓡 n) D.aF x V| ≤ C * Real.sqrt e := by
    apply (lVJ jo g D x V).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hderiv (s ^ 2) hs2 x) (sq_nonneg _))
      (Real.sqrt_nonneg _)
  have awc : |D.e4 x V V| ≤ B * e :=
    y9u jo g D x V K
      ((le_abs_self _).trans (hbound (T - s ^ 2) ht x))
  have h := lt8 s H B C e _ _ hs.1 hs.2 hB hC he hdR awc
  exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [A0]; linarith) (by linarith))
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "P" => ModelWithCorners.prod (𝓘(ℝ, ℝ)) (𝓡 n)
theorem mkk (γ : ℝ → M) (U K : Set ℝ)
    (hU : IsOpen U) (hKU : K ⊆ U) (hK : Qp K) (hKd : UniqueDiffOn ℝ K)
    (hγ : Qb (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U) :
    Nonempty (agB (n := n) K γ
      (acy (n := n) γ K)) := by
  classical
  let W : ℝ → Set ℝ := fun t ↦ U ∩ γ ⁻¹' (chartAt V (γ t)).source
  have hW (t : ℝ) : IsOpen (W t) :=
    hγ.continuousOn.isOpen_inter_preimage hU (chartAt V (γ t)).open_source
  obtain ⟨S, _, hcover⟩ := hK.elim_nhds_subcover W (fun t ht ↦
    (hW t).mem_nhds ⟨hKU ht, mem_chart_source V (γ t)⟩)
  have asK : K ⊆ ⋃ i : S, W i := by
    intro s hs
    obtain ⟨t, htS, ht⟩ := Set.mem_iUnion₂.mp (hcover hs)
    exact Set.mem_iUnion.mpr ⟨⟨t, htS⟩, ht⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ))
    hK.isClosed (fun i : S ↦ W i) (fun i ↦ hW i) asK
  let a : S → ℝ → V := fun i s ↦ (chartAt V (γ i)) (γ s)
  let v : S → ℝ → V := fun i ↦ deriv (a i)
  have ha (i : S) : Qj ℝ ∞ (a i) (W i) :=
    (contMDiffOn_chart.comp (hγ.mono Set.inter_subset_left) (fun _ ht ↦ ht.2)).contDiffOn
  have hv (i : S) : ContDiffOn ℝ ∞ (v i) (W i) := (ha i).deriv_of_isOpen (hW i) (by simp)
  let X : S → ℝ → (x : M) → Qc (𝓡 n) x :=
    fun i s ↦ aaf (γ i) (v i s)
  let D : Set (ℝ × M) := ⋂ i : S,
    ((tsupport (ρ i))ᶜ ×ˢ Set.univ) ∪ (W i ×ˢ (chartAt V (γ i)).source)
  have hD : IsOpen D := isOpen_iInter_of_finite fun i ↦
    ((isClosed_tsupport (ρ i)).isOpen_compl.prod isOpen_univ).union
      ((hW i).prod (chartAt V (γ i)).open_source)
  have r7 : ∀ s ∈ K, (s, γ s) ∈ D := by
    intro s hs
    apply Set.mem_iInter.mpr
    intro i
    by_cases hi : s ∈ tsupport (ρ i)
    · exact Or.inr ⟨hρ i hi, (hρ i hi).2⟩
    · exact Or.inl ⟨hi, Set.mem_univ _⟩
  let Y : ℝ → (x : M) → Qc (𝓡 n) x :=
    fun s x ↦ ∑ i : S, ρ i s • X i s x
  have hY : Qb P ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × M ↦ (⟨z.2, Y z.1 z.2⟩ : Ja (𝓡 n) M)) D :=
    j2N (fun i s ↦ ρ i s)
      (fun i ↦ (ρ i).contMDiff.contDiff) (fun i ↦ W i)
      (fun i ↦ (chartAt V (γ i)).source) (fun i ↦ hW i)
      (fun i ↦ (chartAt V (γ i)).open_source) X
      (fun i ↦ dy6 (γ i) (v i) (W i) (hv i))
  refine ⟨{
    extension := Y
    domain := D
    acq := hD
    arY := r7
    smooth := hY
    agrees := ?_
  }⟩
  intro s hs
  have hgd : Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ s :=
    (hγ.contMDiffAt (hU.mem_nhds (hKU hs))).mdifferentiableAt (by simp)
  rw [cnv γ K s (hKd s hs) hgd]
  have hsum : ∑ i : S, ρ i s = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hs
  calc
    Y s (γ s) = ∑ i : S, ρ i s • jV γ s := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : ρ i s = 0
      · simp [hi]
      · have hsi : s ∈ W i := hρ i (subset_tsupport (ρ i) (Function.mem_support.mpr hi))
        have had : Qn (a i) (v i s) s :=
          ((ha i).contDiffAt ((hW i).mem_nhds hsi)).differentiableAt (by simp) |>.hasDerivAt
        rw [show X i s (γ s) = jV γ s from
          bOK (γ i) γ s (v i s) hsi.2 hgd had]
    _ = (∑ i : S, ρ i s) • jV γ s := (Finset.sum_smul ..).symm
    _ = jV γ s := by rw [hsum, one_smul]
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
  {V : Type*} [Qi V] [Qo ℝ V]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem qfH (p : M) (f : M → V) (φ : E → V)
    (hφ : Qx ℝ φ ((chartAt E p) p))
    (heq : f =ᶠ[𝓝 p] (fun q ↦ φ ((chartAt E p) q))) (X : Qc (𝓡 n) p) :
    mvfderiv (𝓡 n) f p X = fderiv ℝ φ ((chartAt E p) p) X := by
  have hc := (mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt (mem_chart_source E p)
  have h := (hφ.mdifferentiableAt.hasMFDerivAt.comp p hc.hasMFDerivAt).mfderiv
  rw [mfderiv_eq_fderiv] at h
  change mfderiv (𝓡 n) (𝓘(ℝ, V)) (fun q ↦ φ ((chartAt E p) q)) p =
    (fderiv ℝ φ ((chartAt E p) p)).comp (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) p) at h
  rw [mvfderiv, heq.mfderiv_eq, h, mlm]
  rfl
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem qfC
    (p q : M) (hq : q ∈ (chartAt E p).source) (c : M → E)
    (hc : Qh (𝓡 n) (𝓡 n) c q) :
    Qh (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (T% (fun x ↦ aaf p (c x) x)) q := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  have hsum : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (T% (fun x ↦ ∑ i, b.repr (c x) i • aaf p (b i) x)) q := by
    apply MDifferentiableAt.sum_section
    intro i _
    have ha : Qh (𝓡 n) (𝓘(ℝ, ℝ)) (fun x ↦ b.repr (c x) i) q :=
      (b.coord i).toContinuousLinearMap.mdifferentiableAt.comp q hc
    have hv := ((biP p (b i)).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hq)).mdifferentiableAt (by simp)
    exact ha.smul_section hv
  apply hsum.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun x ↦ congrArg (Bundle.TotalSpace.mk x)
    (congrFun (j3a p c b) x)
set_option backward.isDefEq.respectTransparency false in
theorem y7a {g : RiemannianMetric n M}
    (D : aO g) (p q : M) (hq : q ∈ (chartAt E p).source)
    (c : M → E) (hc : Qh (𝓡 n) (𝓡 n) c q)
    (X : Qc (𝓡 n) q) (A : E →L[ℝ] E)
    (hA : ∀ v : E, D.connection (aaf p v) q X = aaf p (A v) q) :
    D.connection (fun x ↦ aaf p (c x) x) q X =
      aaf p (A (c q) + mvfderiv (𝓡 n) c q X) q := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  let a := fun i x ↦ b.repr (c x) i
  have ha (i : Fin (Module.finrank ℝ E)) :
      Qh (𝓡 n) (𝓘(ℝ, ℝ)) (a i) q :=
    (b.coord i).toContinuousLinearMap.mdifferentiableAt.comp q hc
  have hframe (i : Fin (Module.finrank ℝ E)) :
      Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (aaf p (b i))) q :=
    ((biP p (b i)).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have h := mlc D (fun x ↦ aaf p (c x) x)
    (fun i ↦ aaf p (b i)) a q X
    (qfC p q hq c hc) hframe ha
    (Filter.Eventually.of_forall (congrFun (j3a p c b)))
  have hder (i : Fin (Module.finrank ℝ E)) :
      mvfderiv (𝓡 n) (a i) q X = b.repr (mvfderiv (𝓡 n) c q X) i :=
    gMO (b.coord i).toContinuousLinearMap c q hc X
  rw [h]
  simp only [hA, hder, Finset.sum_add_distrib]
  let L : E →L[ℝ] Qc (𝓡 n) q :=
    (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) q).inverse
  change (∑ i, a i q • L (A (b i))) +
      (∑ i, b.repr (mvfderiv (𝓡 n) c q X) i • L (b i)) =
    L (A (c q) + mvfderiv (𝓡 n) c q X)
  simp only [a, ← map_smul, ← map_sum, b.sum_repr, map_add]
theorem qfv {g : RiemannianMetric n M}
    (D : aO g) (p q : M) (hq : q ∈ (chartAt E p).source)
    (c : M → E) (hc : Qh (𝓡 n) (𝓡 n) c q)
    (σ : (x : M) → Qc (𝓡 n) x)
    (heq : σ =ᶠ[𝓝 q] (fun x ↦ aaf p (c x) x))
    (X : Qc (𝓡 n) q) (A : E →L[ℝ] E)
    (hA : ∀ v : E, D.connection (aaf p v) q X = aaf p (A v) q) :
    D.connection σ q X = aaf p (A (c q) + mvfderiv (𝓡 n) c q X) q := by
  have hv := qfC p q hq c hc
  have hσ : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% σ) q := by
    apply hv.congr_of_eventuallyEq
    filter_upwards [heq] with x hx
    exact congrArg (Bundle.TotalSpace.mk x) hx
  rw [D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hv (by simp) heq]
  exact y7a D p q hq c hc X A hA
theorem y7b (p : M) (f : M → E) (y v : E)
    (hy : y ∈ (chartAt E p).target)
    (hf : Qh (𝓡 n) (𝓡 n) f ((chartAt E p).symm y)) :
    mvfderiv (𝓡 n) f ((chartAt E p).symm y)
        (aaf p v ((chartAt E p).symm y)) =
      fderiv ℝ (fun z ↦ f ((chartAt E p).symm z)) y v := by
  rw [aUn p v y hy]
  have h := mfderiv_comp y hf
    ((mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt_symm hy)
  rw [mfderiv_eq_fderiv] at h
  exact (congrArg (fun L ↦ L v) h).symm
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
theorem y7d {J : Set ℝ} (F : bY n M J)
    (time : ℝ → ℝ) (p : M) (γ : ℝ → M) (v : ℝ → V)
    (U I : Set ℝ) (hU : IsOpen U) (hIU : I ⊆ U) (hI : UniqueDiffOn ℝ I)
    (hv : Qj ℝ ∞ v U)
    (hγ : ∀ s ∈ I, Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ s)
    (ha : ∀ s ∈ I, Qn (fun t ↦ (chartAt V p) (γ t)) (v s) s)
    (hq : ∀ s ∈ I, γ s ∈ (chartAt V p).source)
    (E : agB (n := n) I γ (acy (n := n) γ I))
    (s : ℝ) (hs : s ∈ I) (w : V) (hdv : Qn v w s) :
    ajM F time γ (acy γ I) I E s =
      aaf p w (γ s) +
        (F.connection (time s)).connection (aaf p (v s)) (γ s)
          (acy γ I s) := by
  rw [dp5 F time γ _ I E
    (mle p γ v U I hU hIU hI hv hγ ha hq) s hs
      (hI s hs) (hγ s hs)]
  exact y6Z F time p γ v U I hU hIU hI
    hv hγ ha hq s hs w hdv
set_option backward.isDefEq.respectTransparency false in
theorem y7e {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) (p : M) (s : ℝ)
    (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (x : M) (hx : x ∈ (chartAt V p).source) (v w : V) :
    let B := (aWu (aqy F T p)
      (a3n F T p) (s, ((chartAt V p) x, v))).2
    (F.metric (T - s ^ 2)).inner x
        (aaf p B x + (F.connection (T - s ^ 2)).connection
          (aaf p v) x (aaf p v x)) (aaf p w x) -
      2 * s ^ 2 * mvfderiv (𝓡 n) (F.connection (T - s ^ 2)).aF x
        (aaf p w x) +
      4 * s * (F.connection (T - s ^ 2)).e4 x
        (aaf p v x) (aaf p w x) = 0 := by
  let B := (aWu (aqy F T p)
    (a3n F T p) (s, ((chartAt V p) x, v))).2
  have ht := (chartAt V p).map_source hx
  have h := qft F jo T b hb ko p s hs
    ((chartAt V p) x) v w ht
  rw [← aUn p B _ ht,
    ← aUn p v _ ht,
    ← aUn p w _ ht] at h
  let Q : M → ℝ := fun q ↦
    (F.metric (T - s ^ 2)).inner q
        (aaf p B q + (F.connection (T - s ^ 2)).connection
          (aaf p v) q (aaf p v q)) (aaf p w q) -
      2 * s ^ 2 * mvfderiv (𝓡 n) (F.connection (T - s ^ 2)).aF q
        (aaf p w q) +
      4 * s * (F.connection (T - s ^ 2)).e4 q
        (aaf p v q) (aaf p w q)
  change Q ((chartAt V p).symm ((chartAt V p) x)) = 0 at h
  change Q x = 0
  exact (congrArg Q ((chartAt V p).left_inv hx)).symm.trans h
set_option backward.isDefEq.respectTransparency false in
theorem mlk {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (γ : ℝ → M) (v : ℝ → V)
    (U I : Set ℝ) (hU : IsOpen U) (hIU : I ⊆ U) (hI : UniqueDiffOn ℝ I)
    (hv : Qj ℝ ∞ v U)
    (hγ : ∀ s ∈ I, Qh (𝓘(ℝ, ℝ)) (𝓡 n) γ s)
    (ha : ∀ s ∈ I, Qn (fun t ↦ (chartAt V p) (γ t)) (v s) s)
    (hq : ∀ s ∈ I, γ s ∈ (chartAt V p).source)
    (E : agB (n := n) I γ (acy (n := n) γ I))
    (s : ℝ) (hs : s ∈ I) (htime : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (w : V) (hdv : Qn v w s) :
    aTN F T γ I E s ↔
      w = (aWu (aqy F T p)
        (a3n F T p) (s, ((chartAt V p) (γ s), v s))).2 := by
  let B := (aWu (aqy F T p)
    (a3n F T p) (s, ((chartAt V p) (γ s), v s))).2
  let g := F.metric (T - s ^ 2)
  let L : V →L[ℝ] Qc (𝓡 n) (γ s) :=
    (mfderiv (𝓡 n) (𝓡 n) (chartAt V p) (γ s)).inverse
  have abx : acy γ I s = L (v s) :=
    ((mle p γ v U I hU hIU hI hv hγ ha hq).agrees s hs).symm
  have hpull := y7d F (fun r ↦ T - r ^ 2)
    p γ v U I hU hIU hI hv hγ ha hq E s hs w hdv
  have hp (z : V) := y7e F jo T b hb ko
    p s htime (γ s) (hq s hs) (v s) z
  have hlinv : (mfderiv (𝓡 n) (𝓡 n) (chartAt V p) (γ s)).IsInvertible :=
    ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv (hq s hs), rfl⟩
  constructor
  · intro heq
    have he := heq (L (w - B))
    unfold aUN at he
    rw [hpull, abx] at he
    have heB := hp (w - B)
    have hzero : g.inner (γ s) (L (w - B)) (L (w - B)) = 0 := by
      change g.inner (γ s) (L w + _) (L (w - B)) - _ + _ = 0 at he
      change g.inner (γ s) (L B + _) (L (w - B)) - _ + _ = 0 at heB
      rw [map_add, add_apply] at he heB
      have ifm : g.inner (γ s) (L w) (L (w - B)) -
          g.inner (γ s) (L B) (L (w - B)) = 0 := by
        change g.inner (γ s) (L B) (L (w - B)) +
          g.inner (γ s) ((F.connection (T - s ^ 2)).connection
            (aaf p (v s)) (γ s) (L (v s))) (L (w - B)) -
          2 * s ^ 2 * cJL F (fun r ↦ T - r ^ 2) γ s
            (L (w - B)) +
          4 * s * (F.connection (T - s ^ 2)).e4 (γ s) (L (v s)) (L (w - B)) = 0 at heB
        linarith
      calc
        _ = g.inner (γ s) (L w) (L (w - B)) -
            g.inner (γ s) (L B) (L (w - B)) :=
          congrArg (fun A : Qc (𝓡 n) (γ s) →L[ℝ] ℝ ↦ A (L (w - B)))
            (map_sub ((g.inner (γ s)).comp L) w B)
        _ = 0 := ifm
    have bZW : L (w - B) = 0 := by
      by_contra hne
      exact (ne_of_gt (g.pos (γ s) (L (w - B)) hne)) hzero
    have hwb : w - B = 0 := by
      apply hlinv.inverse.injective
      exact bZW.trans L.map_zero.symm
    exact sub_eq_zero.mp hwb
  · intro heq W
    obtain ⟨z, hz⟩ := hlinv.inverse.surjective W
    change L z = W at hz
    rw [← hz]
    unfold aUN
    rw [hpull, abx, heq]
    exact hp z
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
local notation "Q" => EuclideanSpace ℝ (Fin n)
noncomputable def mlg (H : ℝ × ℝ → M) (z : ℝ × ℝ) : Ja (𝓡 n) M :=
  aQr (n := n) (fun s ↦ H (s, z.2)) z.1
set_option backward.isDefEq.respectTransparency false in
theorem y5A (H : ℝ × ℝ → M) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hH : Qb (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ H U) :
    Qb (𝓘(ℝ, ℝ × ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (mlg (n := n) H) U := by
  have hswap : Qt ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.prodMk contDiff_fst
  have hHU : Qb (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ (H ∘ Prod.swap) (Prod.swap ⁻¹' U) :=
    hH.comp hswap.contMDiff.contMDiffOn (fun _ hz ↦ hz)
  have zW := fd6 (H ∘ Prod.swap) (Prod.swap ⁻¹' U)
    (hU.preimage hswap.continuous) hHU
  exact zW.comp hswap.contMDiff.contMDiffOn (fun _ hz ↦ hz)
theorem y62 (H : ℝ × ℝ → M) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hH : Qb (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ H U)
    (p : M) (z : ℝ × ℝ) (hz : z ∈ U) (hp : H z ∈ (chartAt Q p).source) :
    bGz p (mlg (n := n) H z) =
      cmB (fun w ↦ (chartAt Q p) (H w)) z := by
  have sO : Qh (𝓘(ℝ, ℝ)) (𝓡 n) (fun s ↦ H (s, z.2)) z.1 :=
    ((hH.contMDiffAt (hU.mem_nhds hz)).comp z.1
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  apply Prod.ext
  · rfl
  · exact (bWa p (fun s ↦ H (s, z.2)) z.1 hp sO).deriv.symm
theorem y5B (H : ℝ × ℝ → M) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hH : Qb (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ H U) (p : M) :
    Qj ℝ ∞ (fun z ↦ bGz p (mlg (n := n) H z))
      (U ∩ H ⁻¹' (chartAt Q p).source) := by
  let Ω := U ∩ H ⁻¹' (chartAt Q p).source
  have hΩ : IsOpen Ω := hH.continuousOn.isOpen_inter_preimage hU (chartAt Q p).open_source
  have hc : Qj ℝ ∞ (fun z ↦ (chartAt Q p) (H z)) Ω :=
    (contMDiffOn_chart.comp (hH.mono Set.inter_subset_left) (fun _ hz ↦ hz.2)).contDiffOn
  apply (qe5 _ Ω hΩ hc).congr
  intro z hz
  exact y62 H U hU hH p z hz.1 hz.2
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem fp6 {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (γ : ℝ → M) (Y : ∀ s, Qc (𝓡 n) (γ s))
    (K U : Set ℝ) (E : agB K γ Y)
    (hU : IsOpen U) (hγ : Qb (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (hq : ∀ s ∈ U, γ s ∈ (chartAt V p).source)
    (v : ℝ → V) (hv : Qj ℝ ∞ v U)
    (heq : ∀ s ∈ K ∩ U, aaf p (v s) (γ s) = Y s)
    (s : ℝ) (hs : s ∈ K) (hsU : s ∈ U) (hKd : UniqueDiffWithinAt ℝ K s)
    (htime : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) :
    ajM F (fun r ↦ T - r ^ 2) γ Y K E s =
      aaf p
        (deriv v s + a9u (aqy F T p)
          (s, (chartAt V p) (γ s)) (deriv (fun r ↦ (chartAt V p) (γ r)) s) (v s))
        (γ s) := by
  let a : ℝ → V := fun r ↦ (chartAt V p) (γ r)
  have ha : Qj ℝ ∞ a U :=
    (contMDiffOn_chart.comp hγ hq).contDiffOn
  have had : Qn a (deriv a s) s :=
    ((ha.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)).hasDerivAt
  have hvd : Qn v (deriv v s) s :=
    ((hv.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)).hasDerivAt
  have hgd := (hγ.contMDiffAt (hU.mem_nhds hsU)).mdifferentiableAt (by simp)
  have abx : acy (n := n) γ K s = aaf p (deriv a s) (γ s) :=
    (cnv γ K s hKd hgd).trans
      (bOK p γ s (deriv a s) (hq s hsU) hgd had).symm
  have hpull := mj7 F (fun r ↦ T - r ^ 2)
    p γ Y K U E s hs hU hsU hKd hgd v hv (fun r hr ↦ hq r hr.2) heq (deriv v s) hvd
  have hconn := een F T b hb ko p s htime
    (a s) ((chartAt V p).map_source (hq s hsU)) (deriv a s) (v s)
  dsimp only [a] at hconn
  rw [(chartAt V p).left_inv (hq s hsU)] at hconn
  rw [abx, ← hconn] at hpull
  exact hpull.trans ((mfderiv (𝓡 n) (𝓡 n) (chartAt V p) (γ s)).inverse.map_add _ _).symm
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem mkG {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (y : E) (hy : y ∈ (chartAt E p).target) (a v w : E) :
    let x := (chartAt E p).symm y
    (F.metric (T - s ^ 2)).inner x
      (aaf p (c3C (aqy F T p) (s, y) a v) x +
        (F.connection (T - s ^ 2)).connection (aaf p v) x (aaf p a x))
      (aaf p w x) =
        -(2 * s) * (F.connection (T - s ^ 2)).e4 x
          (aaf p v x) (aaf p w x) := by
  dsimp only
  have h := mld (aqy F T p) (s, y)
    (fun z hz ↦ bUs F T p (s, y) hy z hz) a v w
  rw [gMC F T b hb ko p s hs y v w hy] at h
  have hsum :
      aqy F T p (s, y)
          (c3C (aqy F T p) (s, y) a v) w +
        aqy F T p (s, y)
          (a9u (aqy F T p) (s, y) a v) w =
        -(2 * s) * (F.connection (T - s ^ 2)).e4 ((chartAt E p).symm y)
          (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y v)
          (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y w) := by
    rw [h]
    ring
  rw [← een F T b hb ko p s hs y hy a v]
  simp only [map_add, add_apply, aUn p _ y hy]
  exact hsum
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
export PoincareMT.aaE.Variation.Geometry
  (eeq iFy qfw qfx)
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "Z" => ℝ × (V × V)
structure j3g {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (p : M) (z0 : Z) where
  neighborhood : Set Z
  a5x : IsOpen neighborhood
  aCc : z0 ∈ neighborhood
  y9R : ∀ z ∈ neighborhood,
    z.1 ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b) ∧ z.2.1 ∈ (chartAt V p).target
  radius : ℝ
  radius_pos : 0 < radius
  curve : Z → ℝ → M
  f18 : Qb ((𝓘(ℝ, Z)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
    (fun q : Z × ℝ ↦ curve q.1 q.2)
    {q | q.1 ∈ neighborhood ∧ q.2 - q.1.1 ∈ Set.Ioo (-radius) radius}
  cT9 : ∀ z ∈ neighborhood, aQr (n := n) (curve z) z.1 =
    (⟨(chartAt V p).symm z.2.1,
      (mfderiv (𝓡 n) (𝓡 n) (chartAt V p).symm z.2.1) z.2.2⟩ : Ja (𝓡 n) M)
  agF : ∀ z ∈ neighborhood, ∀ s ∈ Set.Ioo (z.1 - radius) (z.1 + radius),
    s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)
  aNZ : ∀ z ∈ neighborhood,
    agB (n := n) (Set.Ioo (z.1 - radius) (z.1 + radius)) (curve z)
      (acy (n := n) (curve z) (Set.Ioo (z.1 - radius) (z.1 + radius)))
  equation : ∀ z (hz : z ∈ neighborhood), ∀ s ∈ Set.Ioo (z.1 - radius) (z.1 + radius),
    aTN F T (curve z) (Set.Ioo (z.1 - radius) (z.1 + radius))
      (aNZ z hz) s
set_option backward.isDefEq.respectTransparency false in
theorem mlv {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) (p : M) (z0 : Z)
    (hz0 : z0.1 ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b) ∧
      z0.2.1 ∈ (chartAt V p).target) :
    Nonempty (j3g F T b p z0) := by
  let e := chartAt V p
  obtain ⟨beta, W, d, hW, hzW, hWS, hd, aam, edt, cNW⟩ :=
    y7K F jo T b hb ko p z0 hz0
  let Q : Set (Z × ℝ) := {q | q.1 ∈ W ∧ q.2 - q.1.1 ∈ Set.Ioo (-d) d}
  let I : Z → Set ℝ := fun z ↦ Set.Ioo (z.1 - d) (z.1 + d)
  let a : Z → ℝ → V := fun z s ↦ (beta (z, s - z.1)).1
  let v : Z → ℝ → V := fun z s ↦ (beta (z, s - z.1)).2
  let c : Z → ℝ → M := fun z s ↦ e.symm (a z s)
  have hoff (z : Z) (s : ℝ) (hs : s ∈ I z) : s - z.1 ∈ Set.Ioo (-d) d := by
    constructor <;> linarith [hs.1, hs.2]
  have h0 (z : Z) : z.1 ∈ I z := by constructor <;> linarith
  have htarget : ∀ z ∈ W, ∀ s ∈ I z, a z s ∈ e.target :=
    fun z hz s hs ↦ (cNW z hz (s - z.1) (hoff z s hs)).1.2
  have htime : ∀ z ∈ W, I z ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b) := by
    intro z hz s hs
    have h := (cNW z hz (s - z.1) (hoff z s hs)).1.1
    simpa only [add_sub_cancel] using h
  have hderiv : ∀ z ∈ W, ∀ s ∈ I z,
      Qn (fun r ↦ beta (z, r - z.1))
        (aWu (aqy F T p) (a3n F T p)
          (s, beta (z, s - z.1))) s := by
    intro z hz s hs
    have h := (cNW z hz (s - z.1) (hoff z s hs)).2.scomp s
      ((hasDerivAt_id s).sub_const z.1)
    convert! h using 1
    simp only [one_smul, add_sub_cancel]
  have ha : ∀ z ∈ W, ∀ s ∈ I z, Qn (a z) (v z s) s := by
    intro z hz s hs
    exact (ContinuousLinearMap.fst ℝ V V).hasFDerivAt.comp_hasDerivAt s (hderiv z hz s hs)
  have hdv : ∀ z ∈ W, ∀ s ∈ I z, Qn (v z)
      (aWu (aqy F T p) (a3n F T p)
        (s, (a z s, v z s))).2 s := by
    intro z hz s hs
    exact (ContinuousLinearMap.snd ℝ V V).hasFDerivAt.comp_hasDerivAt s (hderiv z hz s hs)
  have hv : ∀ z ∈ W, Qj ℝ ∞ (v z) (I z) := by
    intro z hz
    apply contDiff_snd.contDiffOn.comp
      (aam.comp (contDiff_const.prodMk (contDiff_id.sub contDiff_const)).contDiffOn
        (fun s hs ↦ ⟨hz, hoff z s hs⟩))
    exact fun _ _ ↦ Set.mem_univ _
  have hmap : Qt ℝ ∞ (fun q : Z × ℝ ↦ (q.1, q.2 - q.1.1)) :=
    contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.comp contDiff_fst))
  have hac : Qj ℝ ∞ (fun q : Z × ℝ ↦ a q.1 q.2) Q :=
    contDiff_fst.contDiffOn.comp (aam.comp hmap.contDiffOn (fun q hq ↦ hq))
      (fun _ _ ↦ Set.mem_univ _)
  have hc : Qb ((𝓘(ℝ, Z)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
      (fun q : Z × ℝ ↦ c q.1 q.2) Q := by
    have ham : Qb ((𝓘(ℝ, Z)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
        (fun q : Z × ℝ ↦ a q.1 q.2) Q := by
      convert! hac.contMDiffOn using 1 <;>
        simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    apply contMDiffOn_chart_symm.comp ham
    intro q hq
    exact (cNW q.1 hq.1 (q.2 - q.1.1) hq.2).1.2
  have z5 : ∀ z ∈ W, aQr (n := n) (c z) z.1 =
      (⟨e.symm z.2.1, (mfderiv (𝓡 n) (𝓡 n) e.symm z.2.1) z.2.2⟩ :
        Ja (𝓡 n) M) := by
    intro z hz
    have hpos : a z z.1 = z.2.1 := by
      change (beta (z, z.1 - z.1)).1 = z.2.1
      rw [sub_self, edt z hz]
    have abx : v z z.1 = z.2.2 := by
      change (beta (z, z.1 - z.1)).2 = z.2.2
      rw [sub_self, edt z hz]
    have hcv := ep9 p (a z) (I z) z.1 (v z z.1)
      (isOpen_Ioo.uniqueDiffOn z.1 (h0 z)) (ha z hz z.1 (h0 z)) (htarget z hz z.1 (h0 z))
    have ars : acy (n := n) (c z) (I z) z.1 = jV (c z) z.1 := by
      unfold acy jV
      rw [mfderivWithin_of_isOpen isOpen_Ioo (h0 z)]
    rw [ars, hpos, abx] at hcv
    apply Bundle.TotalSpace.ext (congrArg e.symm hpos)
    exact heq_of_eq hcv
  let ext := fun z (hz : z ∈ W) ↦ iFz p (a z) (v z) (I z) (I z)
    isOpen_Ioo (Set.Subset.refl _) isOpen_Ioo.uniqueDiffOn (hv z hz) (ha z hz) (htarget z hz)
  refine ⟨{
    neighborhood := W
    a5x := hW
    aCc := hzW
    y9R := fun z hz ↦ hWS hz
    radius := d
    radius_pos := hd
    curve := c
    f18 := hc
    cT9 := z5
    agF := htime
    aNZ := ext
    equation := ?_
  }⟩
  intro z hz s hs
  exact qfA F jo T b hb ko p (a z) (v z) (I z) (I z)
    isOpen_Ioo (Set.Subset.refl _) isOpen_Ioo.uniqueDiffOn (hv z hz) (ha z hz) (htarget z hz)
    (htime z hz) (hdv z hz) s hs
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
structure y9w {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (p : M) (Z0 : Qc (𝓡 n) p) where
  radius : ℝ
  radius_pos : 0 < radius
  neighborhood : Set (Qc (𝓡 n) p)
  a5x : IsOpen neighborhood
  aCc : Z0 ∈ neighborhood
  curve : Qc (𝓡 n) p → ℝ → M
  f18 :
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    Qb ((𝓘(ℝ, Qc (𝓡 n) p)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
      (fun z ↦ curve z.1 z.2) (neighborhood ×ˢ Set.Ioo (-radius) radius)
  aTy : ∀ Z ∈ neighborhood, curve Z 0 = p
  doj : ∀ Z (hZ : Z ∈ neighborhood),
    (aTy Z hZ) ▸ jV (n := n) (curve Z) 0 = (2 : ℝ) • Z
  agF : ∀ s ∈ Set.Ioo (-radius) radius, T - s ^ 2 ∈ J
  aNZ : ∀ Z ∈ neighborhood,
    agB (n := n) (Set.Ioo (-radius) radius) (curve Z)
      (acy (n := n) (curve Z) (Set.Ioo (-radius) radius))
  equation : ∀ Z (hZ : Z ∈ neighborhood), ∀ s ∈ Set.Ioo (-radius) radius,
    aTN F T (curve Z) (Set.Ioo (-radius) radius)
      (aNZ Z hZ) s
set_option backward.isDefEq.respectTransparency false in
theorem y9x {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (Z0 : Qc (𝓡 n) p) :
    Nonempty (y9w F T p Z0) := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let e := chartAt E p
  let L : Qc (𝓡 n) p →L[ℝ] E := mfderiv (𝓡 n) (𝓡 n) e p
  let q : Qc (𝓡 n) p → E × E := fun Z ↦ (e p, (2 : ℝ) • L Z)
  have hq : Qt ℝ ∞ q := contDiff_const.prodMk (L.contDiff.const_smul (2 : ℝ))
  obtain ⟨beta, W, d, hW, hq0, _, hd, aam, edt, j3q⟩ :=
    y7I F jo T b hb ko p
      (e p) ((2 : ℝ) • L Z0) (e.map_source (mem_chart_source E p))
  let N : Set (Qc (𝓡 n) p) := q ⁻¹' W
  let I : Set ℝ := Set.Ioo (-d) d
  let a : Qc (𝓡 n) p → ℝ → E := fun Z s ↦ (beta (q Z, s)).1
  let v : Qc (𝓡 n) p → ℝ → E := fun Z s ↦ (beta (q Z, s)).2
  let c : Qc (𝓡 n) p → ℝ → M := fun Z s ↦ e.symm (a Z s)
  have hN : IsOpen N := hW.preimage hq.continuous
  have hZ0 : Z0 ∈ N := hq0
  have hI : IsOpen I := isOpen_Ioo
  have h0 : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hd, hd⟩
  have hmap : Qt ℝ ∞
      (fun z : Qc (𝓡 n) p × ℝ ↦ (q z.1, z.2)) :=
    (hq.comp contDiff_fst).prodMk contDiff_snd
  have cie : Qj ℝ ∞
      (fun z : Qc (𝓡 n) p × ℝ ↦ beta (q z.1, z.2)) (N ×ˢ I) :=
    aam.comp hmap.contDiffOn (fun z hz ↦ ⟨hz.1, hz.2⟩)
  have hy : ∀ Z ∈ N, ∀ s ∈ I, a Z s ∈ e.target :=
    fun Z hZ s hs ↦ (j3q (q Z) hZ s hs).2.1
  have htime : I ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b) :=
    fun s hs ↦ (j3q (q Z0) hZ0 s hs).1
  have ha : ∀ Z ∈ N, ∀ s ∈ I, Qn (a Z) (v Z s) s := by
    intro Z hZ s hs
    exact (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt s
      (j3q (q Z) hZ s hs).2.2
  have hdv : ∀ Z ∈ N, ∀ s ∈ I, Qn (v Z)
      (aWu (aqy F T p) (a3n F T p)
        (s, (a Z s, v Z s))).2 s := by
    intro Z hZ s hs
    exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt s
      (j3q (q Z) hZ s hs).2.2
  have hv : ∀ Z ∈ N, Qj ℝ ∞ (v Z) I := by
    intro Z hZ
    exact contDiff_snd.contDiffOn.comp
      (aam.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun s hs ↦ ⟨hZ, hs⟩)) (fun _ _ ↦ Set.mem_univ _)
  have hc : Qb ((𝓘(ℝ, Qc (𝓡 n) p)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
      (fun z ↦ c z.1 z.2) (N ×ˢ I) := by
    have faZ : Qj ℝ ∞
        (fun z : Qc (𝓡 n) p × ℝ ↦ a z.1 z.2) (N ×ˢ I) :=
      contDiff_fst.contDiffOn.comp cie (fun _ _ ↦ Set.mem_univ _)
    have haM : Qb ((𝓘(ℝ, Qc (𝓡 n) p)).prod (𝓘(ℝ, ℝ)))
        (𝓡 n) ∞ (fun z ↦ a z.1 z.2) (N ×ˢ I) := by
      convert! faZ.contMDiffOn using 1 <;>
        simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiffOn_chart_symm.comp haM
      (fun z hz ↦ hy z.1 hz.1 z.2 hz.2)
  have hstart : ∀ Z ∈ N, c Z 0 = p := by
    intro Z hZ
    change e.symm (beta (q Z, 0)).1 = p
    rw [edt (q Z) hZ]
    exact e.left_inv (mem_chart_source E p)
  have z5 : ∀ Z (hZ : Z ∈ N),
      (hstart Z hZ) ▸ jV (n := n) (c Z) 0 = (2 : ℝ) • Z := by
    intro Z hZ
    have abx := ep9 p (a Z) I 0 (v Z 0)
      (hI.uniqueDiffOn 0 h0) (ha Z hZ 0 h0) (hy Z hZ 0 h0)
    have ajC : acy (n := n) (c Z) I 0 =
        jV (n := n) (c Z) 0 := by
      unfold acy jV
      rw [mfderivWithin_of_isOpen hI h0]
    rw [ajC] at abx
    have hz : a Z 0 = e p := congrArg Prod.fst (edt (q Z) hZ)
    have hvz : v Z 0 = (2 : ℝ) • L Z := congrArg Prod.snd (edt (q Z) hZ)
    have hinv := congrArg (fun A : Qc (𝓡 n) p →L[ℝ]
        Qc (𝓡 n) p ↦ A Z)
      ((mdifferentiable_chart (I := 𝓡 n) p).symm_comp_deriv (mem_chart_source E p))
    have hcast (x y : M) (h : x = y) (w : Qc (𝓡 n) x) :
        (h ▸ w : TangentSpace (𝓡 n) y) = (show TangentSpace (𝓡 n) y from w) := by
      cases h
      rfl
    rw [hcast _ _ (hstart Z hZ) (jV (n := n) (c Z) 0)]
    change jV (n := n) (c Z) 0 = (2 : ℝ) • Z
    calc
      _ = mfderiv (𝓡 n) (𝓡 n) e.symm (a Z 0) (v Z 0) := abx
      _ = mfderiv (𝓡 n) (𝓡 n) e.symm (e p) ((2 : ℝ) • L Z) := by rw [hz, hvz]
      _ = (2 : ℝ) • Z := by rw [map_smul]; exact congrArg ((2 : ℝ) • ·) hinv
  let ext := fun Z (hZ : Z ∈ N) ↦
    iFz p (a Z) (v Z) I I hI (Set.Subset.refl I)
      hI.uniqueDiffOn (hv Z hZ) (ha Z hZ) (hy Z hZ)
  refine ⟨{
    radius := d
    radius_pos := hd
    neighborhood := N
    a5x := hN
    aCc := hZ0
    curve := c
    f18 := hc
    aTy := hstart
    doj := z5
    agF := fun s hs ↦ ko (fp0 T hb (htime hs))
    aNZ := ext
    equation := ?_
  }⟩
  intro Z hZ s hs
  exact qfA F jo T b hb ko p (a Z) (v Z)
    I I hI (Set.Subset.refl I) hI.uniqueDiffOn (hv Z hZ) (ha Z hZ) (hy Z hZ)
    htime (hdv Z hZ) s hs
end PoincareMT.xT
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
noncomputable section
universe u
namespace PoincareMT.aaE.Variation.Frame
open PoincareMT.aaE.aun
open PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local instance afth : Qi (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afti : Qo ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aftj :
    Qi (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aftk :
    Qo ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem za1
    {J : Set ℝ} (F : bY n M J) (T s : ℝ) (x y : M)
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (ht : T - s ^ 2 ∈ interior J) (v w : Qa ℝ (Fin n)) :
    (F.connection (T - s ^ 2)).connection (oX x w) y (oX x v y) =
      oX x (bly (ac9 F T x)
        (s, extChartAt (𝓡 n) x y) v w) y := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro z
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
  let u := e.continuousLinearMapAt ℝ y z
  have hu : oX x u y = z := e.symmL_continuousLinearMapAt hy z
  have h := za9 F T s x y hy ht v w u
  rw [a5H F T hy, hu] at h
  exact h
theorem zaD
    {J : Set ℝ} (F : bY n M J) (T s : ℝ) (x y : M)
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (ht : T - s ^ 2 ∈ interior J) (v w : Qa ℝ (Fin n)) :
    fderiv ℝ (ac9 F T x) (s, extChartAt (𝓡 n) x y) (1, 0) v w =
      4 * s * (F.connection (T - s ^ 2)).e4 y (oX x v y) (oX x w y) := by
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by
    simpa only [extChartAt_source] using hy
  have hz : (s, extChartAt (𝓡 n) x y) ∈ aVU F T x :=
    ⟨cUd ht, (extChartAt (𝓡 n) x).map_source hy'⟩
  have hG := (((bhO F T x) _ hz).contDiffAt
    ((aTO F T x).mem_nhds hz)).differentiableAt (by simp)
  have hc := hG.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s (extChartAt (𝓡 n) x y)))
  have heval := (hc.clm_apply (hasDerivAt_const s v)).clm_apply (hasDerivAt_const s w)
  have h := heval.unique (gMc F T hy ht v w)
  simpa only [Function.comp_def, map_zero, add_zero,
    ContinuousLinearMap.zero_apply, zero_add, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply] using h
end PoincareMT.aaE.Variation.Frame
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter
universe u v
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
  {P : Type v} [Qi P] [Qo ℝ P] [FiniteDimensional ℝ P]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem j2M
    (α : ℝ → M) (Y : ∀ s, P →L[ℝ] Qc (𝓡 n) (α s))
    (U K : Set ℝ) (hU : IsOpen U) (hK : Qp K) (hKU : K ⊆ U)
    (hα : Qb (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hY : ∀ z : P, Qb (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨α s, Y s z⟩ : Ja (𝓡 n) M)) U) :
    ∃ (f : ℝ × P → M) (Ω : Set (ℝ × P)) (N : Set P),
      IsOpen Ω ∧ IsOpen N ∧ (0 : P) ∈ N ∧ K ×ˢ N ⊆ Ω ∧
        Qb (𝓘(ℝ, ℝ × P)) (𝓡 n) ∞ f Ω ∧
        (∀ s, f (s, 0) = α s) ∧
        (∀ s, Y s = 0 → ∀ z, f (s, z) = α s) ∧
        ∀ s ∈ K, ∀ z : P,
          (jV (n := n) (fun u : ℝ ↦ f (s, u • z)) 0 : E) = Y s z := by
  classical
  let W : ℝ → Set ℝ := fun t ↦ U ∩ α ⁻¹' (chartAt E (α t)).source
  have hW (t : ℝ) : IsOpen (W t) :=
    hα.continuousOn.isOpen_inter_preimage hU (chartAt E (α t)).open_source
  obtain ⟨S, _, hcover⟩ := hK.elim_nhds_subcover W (fun t ht ↦
    (hW t).mem_nhds ⟨hKU ht, mem_chart_source E (α t)⟩)
  have asK : K ⊆ ⋃ i : S, W i := by
    intro s hs
    obtain ⟨t, htS, ht⟩ := Set.mem_iUnion₂.mp (hcover hs)
    exact Set.mem_iUnion.mpr ⟨⟨t, htS⟩, ht⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ))
    hK.isClosed (fun i : S ↦ W i) (fun i ↦ hW i) asK
  let B : S → ℝ → P →L[ℝ] E := fun i s ↦
    (mfderiv (𝓡 n) (𝓡 n) (chartAt E (α i)) (α s)).comp (Y s)
  have hB (i : S) : Qj ℝ ∞ (B i) (W i) := by
    apply contDiffOn_clm_apply.mpr
    intro z
    have h := (cP9 (α i)).comp
      ((hY z).mono (show W i ⊆ U from Set.inter_subset_left)) (fun s hs ↦ hs.2)
    exact h.contDiffOn.snd
  have aqP (i : S) (s : ℝ) (z : P) :
      aaf (α i) (ρ i s • B i s z) (α s) = ρ i s • Y s z := by
    by_cases hz : ρ i s = 0
    · simp only [hz, zero_smul, aaf, VectorField.mpullback, map_zero]
    · have hsi := hρ i (subset_tsupport (ρ i) (Function.mem_support.mpr hz))
      change (mfderiv (𝓡 n) (𝓡 n) (chartAt E (α i)) (α s)).inverse
        (ρ i s • mfderiv (𝓡 n) (𝓡 n) (chartAt E (α i)) (α s) (Y s z)) = _
      rw [map_smul]
      exact congrArg (fun v : Qc (𝓡 n) (α s) ↦ ρ i s • v)
        (bms (α i) (α s) (Y s z) hsi.2)
  have hfinite (L : Finset S) :
      ∃ (f : ℝ × P → M) (Ω : Set (ℝ × P)), IsOpen Ω ∧
        (∀ s ∈ K, (s, (0 : P)) ∈ Ω) ∧
        Qb (𝓘(ℝ, ℝ × P)) (𝓡 n) ∞ f Ω ∧
        (∀ s, f (s, 0) = α s) ∧
        (∀ s, Y s = 0 → ∀ z, f (s, z) = α s) ∧
        ∀ s ∈ K, ∀ z : P,
          (jV (n := n) (fun u : ℝ ↦ f (s, u • z)) 0 : E) =
            ∑ i ∈ L, ρ i s • Y s z := by
    induction L using Finset.induction_on with
    | empty =>
      refine ⟨fun z ↦ α z.1, U ×ˢ Set.univ, hU.prod isOpen_univ,
        fun s hs ↦ ⟨hKU hs, Set.mem_univ _⟩, ?_, fun _ ↦ rfl,
        fun _ _ _ ↦ rfl, ?_⟩
      · exact hα.comp contDiff_fst.contMDiff.contMDiffOn (fun z hz ↦ hz.1)
      · intro s hs z
        simp only [Finset.sum_empty, jV, mfderiv_const, zero_apply]
    | @insert i L hi ih =>
      obtain ⟨f, Ω, hΩ, hKΩ, hf, hcenter, nT, aev⟩ := ih
      have lC : ∀ s ∈ K ∩ tsupport (ρ i),
          f (s, 0) ∈ (chartAt E (α i)).source := by
        intro s hs
        rw [hcenter]
        exact (hρ i hs.2).2
      obtain ⟨V, hV, _, hKV, hg⟩ := qfx
        (α i) (W i) (hW i) (ρ i) (ρ i).contMDiff.contDiff (hρ i)
        (B i) (hB i) f Ω hΩ hf K hKΩ lC
      let g := eeq (α i) (W i) (ρ i) (B i) f
      refine ⟨g, V, hV, hKV, hg, ?_, ?_, ?_⟩
      · intro s
        exact (qfw (α i) (W i) (ρ i) (B i) f s).trans
          (hcenter s)
      · intro s hYs z
        have aQp : B i s z = 0 := by
          change mfderiv (𝓡 n) (𝓡 n) (chartAt E (α i)) (α s) (Y s z) = 0
          rw [hYs]
          exact (mfderiv (𝓡 n) (𝓡 n) (chartAt E (α i)) (α s)).map_zero
        exact (iFy (α i) (W i) (ρ i) (B i) f
          (s, z) (Or.inr aQp)).trans (nT s hYs z)
      · intro s hs z
        have ajQ : ρ i s ≠ 0 → s ∈ W i ∧ f (s, 0) ∈ (chartAt E (α i)).source := by
          intro hne
          have hsi := hρ i (subset_tsupport (ρ i) (Function.mem_support.mpr hne))
          exact ⟨hsi, by rw [hcenter]; exact hsi.2⟩
        have hd := qfG (α i) (W i) (ρ i) (B i) f s z
          ((hf.contMDiffAt (hΩ.mem_nhds (hKΩ s hs))).mdifferentiableAt (by simp)) ajQ
        change jV (n := n) (fun u : ℝ ↦ g (s, u • z)) 0 = _ at hd
        rw [aev s hs z, hcenter, aqP] at hd
        rw [hd, Finset.sum_insert hi]
        exact add_comm _ _
  obtain ⟨f, Ω, hΩ, hKΩ, hf, hcenter, nT, aev⟩ := hfinite Finset.univ
  have iJ : ∀ᶠ z : P in 𝓝 0, ∀ s ∈ K, (s, z) ∈ Ω := by
    apply hK.eventually_forall_of_forall_eventually
    intro s hs
    exact (hΩ.preimage (continuous_swap (X := P) (Y := ℝ))).mem_nhds (hKΩ s hs)
  obtain ⟨N, bqs, hN, h0N⟩ := mem_nhds_iff.mp iJ
  refine ⟨f, Ω, N, hΩ, hN, h0N, fun z hz ↦ bqs hz.2 z.1 hz.1,
    hf, hcenter, nT, ?_⟩
  intro s hs z
  have hsum : ∑ i : S, ρ i s = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hs
  calc
    _ = ∑ i : S, ρ i s • Y s z := aev s hs z
    _ = (∑ i : S, ρ i s) • Y s z := Finset.sum_smul.symm
    _ = Y s z := by rw [hsum, one_smul]
end PoincareMT.aaE.Variation.Geometry
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem mh9 {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (aoS : Qm (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2))
    (ko : Icc (T - iE) T ⊆ J) (hτ₂ : τ₂ ≤ iE)
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p)
    (D : aHY V) :
    Qn (cC2 V)
      (dex V + dVN V D) 0 := by
  let a := Real.sqrt τ₁
  let b := Real.sqrt τ₂
  let C := abF τ₁ τ₂
  let raw := fun s ↦ a2O C V.afZ (aME V) (s, 0)
  let B := cA7 V
  let dB := derivWithin B C
  let R := fun s ↦ aUN F T V.ac1 C
    D.aNZ s (atq V s)
  have hab : a < b := Real.sqrt_lt_sqrt p.nonnegative p.ordered
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc hab
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have z8 : Qk raw C :=
    (b0C hC isOpen_Ioo (aME V)
      (b6e aoS V)).continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ ⟨hs, hzero⟩)
  have hB : Qj ℝ ∞ B C := gzZ V
  have hdB : ContinuousOn dB C := (hB.derivWithin hC (m := ∞) (by simp)).continuousOn
  have dCu : IntervalIntegrable raw volume a b := z8.intervalIntegrable_of_Icc hab.le
  have b1E : IntervalIntegrable dB volume a b := hdB.intervalIntegrable_of_Icc hab.le
  have hid (s : ℝ) (hs : s ∈ Ioo a b) : raw s = dB s - R s :=
    gz0 aoS ko hτ₂ V D hs
  have mia : IntervalIntegrable R volume a b := by
    apply (b1E.sub dCu).congr_uIoo
    intro s hs
    rw [uIoo_of_le hab.le] at hs
    have h := hid s hs
    linarith
  have avp : (∫ s in a..b, dB s) = B b - B a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hB.continuousOn
      (fun s hs ↦ (((hB s (Ioo_subset_Icc_self hs)).differentiableWithinAt
        (by simp)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) b1E
  have hvalue : (∫ s in a..b, raw s) =
      dex V + dVN V D := by
    calc
      (∫ s in a..b, raw s) = ∫ s in a..b, dB s + -R s :=
        intervalIntegral.integral_congr_Ioo_of_le hab.le (fun s hs ↦ by
          simpa only [sub_eq_add_neg] using hid s hs)
      _ = (∫ s in a..b, dB s) + ∫ s in a..b, -R s :=
        intervalIntegral.integral_add b1E mia.neg
      _ = _ := by rw [avp]; rfl
  have h := ml2 aoS V hzero
  change HasDerivAt (cC2 V) (∫ s in a..b, raw s) 0 at h
  rwa [hvalue] at h
end PoincareMT.aaE.Variation.Geometry
namespace PoincareMT.oz
open aaE.aun aaE.Variation.Geometry
variable {M : Type*} [Qd M]
  [Qf (Qa ℝ (Fin 2)) M] [Qg (𝓡 2) ∞ M]
  [Qq M] [Qu M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qs M]
theorem zaS (K : oz 2 M)
    {τ : ℝ} {p : adA K.flow 0 0 τ}
    (V : aqx K.flow 0 0 τ p) (D : aHY V) :
    Qn (fun u => chR K.flow 0 τ (fun s => V.wJ s u))
      (dex V + dVN V D) 0 := by
  have ko : Icc (0 - τ) 0 ⊆ Iic (0 : ℝ) := fun _ ht => ht.2
  have h := mh9 K.fqd
    ko (le_refl τ) V D
  have heq : cC2 V =
      (fun u => chR K.flow 0 τ (fun s => V.wJ s u)) :=
    funext (qgJ V)
  rw [heq] at h
  exact h
theorem zak (K : oz 2 M)
    {τ : ℝ} {p : adA K.flow 0 0 τ}
    (V : aqx K.flow 0 0 τ p) :
    ∃ D : aHY V,
      Qn (fun u => chR K.flow 0 τ (fun s => V.wJ s u))
        (dex V + dVN V D) 0 := by
  obtain ⟨D⟩ := cgG V
  exact ⟨D, K.zaS V D⟩
end PoincareMT.oz
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
open aaE.aun
def eec {C U : Set ℝ} (hU : IsOpen U) (hCU : C ⊆ U)
    (x : M) (α : ℝ → M) (c : ℝ → Qa ℝ (Fin n))
    (hc : Qj ℝ ∞ c U)
    (hsrc : MapsTo α C (chartAt (Qa ℝ (Fin n)) x).source)
    (Y : ∀ s, Qc (𝓡 n) (α s))
    (hY : ∀ s ∈ C, oX x (c s) (α s) = Y s) :
    agB C α Y := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
  apply gL9 e c hU hCU hsrc hc.contMDiffOn
  intro s hs
  rw [← e.symmL_apply (R := ℝ) (hsrc hs)]
  exact hY s hs
theorem iEx {C U : Set ℝ} (hU : IsOpen U) (hCU : C ⊆ U)
    (x : M) (α : ℝ → M) (c : ℝ → Qa ℝ (Fin n))
    (hc : Qj ℝ ∞ c U)
    (hsrc : MapsTo α C (chartAt (Qa ℝ (Fin n)) x).source)
    (Y : ∀ s, Qc (𝓡 n) (α s))
    (hY : ∀ s ∈ C, oX x (c s) (α s) = Y s)
    (s : ℝ) {y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    (eec hU hCU x α c hc hsrc Y hY).extension s y =
      oX x (c s) y :=
  (Bundle.Trivialization.symmL_apply (R := ℝ)
    (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x) hy _).symm
theorem miG {C U : Set ℝ} (hU : IsOpen U) (hCU : C ⊆ U)
    (x : M) (α : ℝ → M) (c : ℝ → Qa ℝ (Fin n))
    (hc : Qj ℝ ∞ c U)
    (hsrc : MapsTo α C (chartAt (Qa ℝ (Fin n)) x).source)
    (Y : ∀ s, Qc (𝓡 n) (α s))
    (hY : ∀ s ∈ C, oX x (c s) (α s) = Y s)
    {s : ℝ} (hs : s ∈ U) {y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    deriv (fun r ↦ (eec hU hCU x α c hc hsrc Y hY).extension r y) s =
      oX x (deriv c s) y := by
  let : Qi (Qc (𝓡 n) y) :=
    inferInstanceAs (Qi (Qa ℝ (Fin n)))
  let : Qo ℝ (Qc (𝓡 n) y) :=
    inferInstanceAs (Qo ℝ (Qa ℝ (Fin n)))
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
  have hd := ((hc s hs).contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)
  have heq : (fun r ↦ (eec hU hCU x α c hc hsrc Y hY).extension r y) =
      fun r ↦ e.symmL ℝ y (c r) :=
    funext (fun r ↦ iEx hU hCU x α c hc hsrc Y hY r hy)
  rw [heq]
  exact ((e.symmL ℝ y).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).deriv
set_option maxHeartbeats 1000000 in
theorem iEg {J C U : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) (hU : IsOpen U) (hCU : C ⊆ U)
    (x : M) (α : ℝ → M) (c : ℝ → Qa ℝ (Fin n))
    (hc : Qj ℝ ∞ c U)
    (hsrc : MapsTo α C (chartAt (Qa ℝ (Fin n)) x).source)
    (Y : ∀ s, Qc (𝓡 n) (α s))
    (hY : ∀ s ∈ C, oX x (c s) (α s) = Y s)
    (E : agB C α Y) {s : ℝ} (hs : s ∈ C)
    (hC : UniqueDiffWithinAt ℝ C s)
    (hα : Qh (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    ajM F time α Y C E s =
      oX x (deriv c s) (α s) +
        (F.connection (time s)).connection (oX x (c s)) (α s)
          (oX x (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (α s)) := by
  let E₀ := eec hU hCU x α c hc hsrc Y hY
  rw [dp5 F time E E₀ hs hC hα]
  have heq : E₀.extension s =ᶠ[𝓝 (α s)] oX x (c s) := by
    filter_upwards [(chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds (hsrc hs)]
      with y hy
    exact iEx hU hCU x α c hc hsrc Y hY s hy
  have hE := (deA E₀ (E₀.arY s hs)).mdifferentiableAt
    (by simp)
  have hframe := ((aXO x (c s) (α s) (hsrc hs)).contMDiffAt
    ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds (hsrc hs))).mdifferentiableAt
      (by simp)
  have hcov := (F.connection (time s)).connection.isCovariantDerivativeOn.congr_of_eventuallyEq
    hE hframe univ_mem heq
  have abx : acy (n := n) α C s =
      oX x (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (α s) := by
    unfold acy oX
    rw [mfderivWithin_eq_mfderiv hC.uniqueMDiffWithinAt hα,
      dGf (hsrc hs) hα]
    exact (Bundle.Trivialization.symmL_continuousLinearMapAt
      (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x) (hsrc hs) _).symm
  unfold ajM
  rw [miG hU hCU x α c hc hsrc Y hY (hCU hs) (hsrc hs), hcov, abx]
theorem eXf {J C U : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) (hU : IsOpen U)
    (x : M) (α : ℝ → M) (c : ℝ → Qa ℝ (Fin n))
    (hc : Qj ℝ ∞ c U)
    (hsrc : MapsTo α (C ∩ U) (chartAt (Qa ℝ (Fin n)) x).source)
    (Y : ∀ s, Qc (𝓡 n) (α s))
    (hY : ∀ s ∈ C ∩ U, oX x (c s) (α s) = Y s)
    (E : agB C α Y) {s : ℝ} (hs : s ∈ C) (hsU : s ∈ U)
    (hC : UniqueDiffWithinAt ℝ C s)
    (hα : Qh (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    ajM F time α Y C E s =
      oX x (deriv c s) (α s) +
        (F.connection (time s)).connection (oX x (c s)) (α s)
          (oX x (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (α s)) := by
  have hD := hC.inter (hU.mem_nhds hsU)
  rw [f1s F time inter_subset_left E hC hD hα]
  exact iEg F time hU inter_subset_right x α c hc
    hsrc Y hY (deE inter_subset_left E) ⟨hs, hsU⟩ hD hα
end PoincareMT.aaE.Variation.Geometry
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type*} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
def ml5 {C : Set ℝ} {α : ℝ → M}
    {Y : ∀ s, Qc (𝓡 n) (α s)}
    (E : agB C α Y) (f : ℝ → ℝ) (hf : Qt ℝ ∞ f) :
    agB C α (fun s ↦ f s • Y s) where
  extension := fun s y ↦ f s • E.extension s y
  domain := E.domain
  acq := E.acq
  arY := E.arY
  smooth z hz := (fpS E (f := id)
    hz contDiffAt_id hf.contDiffAt).contMDiffWithinAt
  agrees s hs := by rw [E.agrees s hs]
theorem mkw {J C : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) {α : ℝ → M}
    {Y : ∀ s, Qc (𝓡 n) (α s)}
    (E : agB C α Y)
    (f : ℝ → ℝ) (hf : Qt ℝ ∞ f)
    (H : agB C α (fun s ↦ f s • Y s))
    {s : ℝ} (hs : s ∈ C) (hC : UniqueDiffWithinAt ℝ C s)
    (hα : Qh (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    ajM F time α (fun r ↦ f r • Y r) C H s =
      deriv f s • Y s + f s • ajM F time α Y C E s := by
  let : Qi (Qc (𝓡 n) (α s)) :=
    inferInstanceAs (Qi (Qa ℝ (Fin n)))
  let : Qo ℝ (Qc (𝓡 n) (α s)) :=
    inferInstanceAs (Qo ℝ (Qa ℝ (Fin n)))
  rw [dp5 F time H
    (ml5 E f hf) hs hC hα]
  have hd := ((hf.differentiable (by simp)) s).hasDerivAt.smul
    (dVR E (E.arY s hs)).hasDerivAt
  change HasDerivAt (fun r ↦ f r • E.extension r (α s))
    (f s • deriv (fun r ↦ E.extension r (α s)) s + deriv f s • E.extension s (α s)) s at hd
  have hc := (F.connection (time s)).connection.isCovariantDerivativeOnUniv.smul_const (f s)
    ((deA E (E.arY s hs)).mdifferentiableAt (by simp))
  simp only [ajM, ml5]
  rw [hd.deriv]
  change f s • deriv (fun r ↦ E.extension r (α s)) s + deriv f s • E.extension s (α s) +
      ((F.connection (time s)).connection (f s • E.extension s) (α s))
        (acy α C s) = _
  rw [hc, E.agrees s hs]
  simp only [ContinuousLinearMap.smul_apply, smul_add]
  abel
end PoincareMT.aaE.Variation.Geometry
end
end
section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem qgW {J : Set ℝ} {F : bY n M J}
    {T τ : ℝ} {q : adA F T 0 τ} (S : a1F q) :
    chR F T τ S.curve = ag4 F T 0 τ q.curve := by
  rw [← (fpj q).2]
  apply intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_nonneg τ)
  intro s hs
  have heq : S.curve =ᶠ[𝓝 s] fun r => q.curve (r ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact S.agrees r (by simpa only [abF, Real.sqrt_zero]
      using Ioo_subset_Icc_self hr)
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
  simp only [axb, jV, hd, heq.eq_of_nhds]
  congr 2
  exact congrArg (fun x : M => (F.metric (T - s ^ 2)).inner x
    ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun r => q.curve (r ^ 2)) s) 1)
    ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun r => q.curve (r ^ 2)) s) 1)) heq.eq_of_nhds
end PoincareMT.aaE.Variation.Geometry
namespace PoincareMT.oz
open aaE aaE.aun
open aaE.Variation aaE.Variation.Geometry
variable {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin 2)) M] [Qg (𝓡 2) ∞ M]
  [Qq M] [Qu M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qs M]
private theorem zaN (K : oz 2 M)
    {C : Set ℝ} {α : ℝ → M} (hα : Qb (𝓘(ℝ, ℝ)) (𝓡 2) ∞ α C)
    (E : agB C α (acy (n := 2) α C)) :
    Qk (fun s => (K.flow.metric (-(s ^ 2))).inner (α s)
      (acy (n := 2) α C s) (acy (n := 2) α C s)) C := by
  have aaL := E.smooth.comp (contMDiffOn_id.prodMk hα) (fun s hs => E.arY s hs)
  have hA : Qb (𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin 2)) (α s)
        (acy (n := 2) α C s)) C := by
    apply aaL.congr
    intro s hs
    dsimp only [Function.comp_def, id_eq]
    rw [E.agrees s hs]
  exact (drA K.flow (fun s : ℝ => -(s ^ 2)) α
    (fun s => acy (n := 2) α C s)
    (fun s => acy (n := 2) α C s)
    (contMDiffOn_id.pow 2).neg hα hA hA
    (fun s _ => neg_nonpos.mpr (sq_nonneg s))).continuousOn
private theorem zaO (K : oz 2 M)
    {τ : ℝ} (hτ : 0 < τ) {α : ℝ → M}
    (hα : Qk α (Icc 0 (Real.sqrt τ))) :
    Qk (fun s => (K.flow.connection (-(s ^ 2))).aF (α s))
      (Icc 0 (Real.sqrt τ)) := by
  apply (K.mlW hτ).comp
    ((continuous_id.pow 2).neg.continuousOn.prodMk hα)
  intro s hs
  have hsq := (sq_le_sq₀ hs.1 (Real.sqrt_nonneg τ)).mpr hs.2
  rw [Real.sq_sqrt hτ.le] at hsq
  exact ⟨⟨neg_le_neg hsq, neg_nonpos.mpr (sq_nonneg s)⟩, mem_univ _⟩
theorem zaJ (K : oz 2 M)
    {τ m : ℝ} (hτ : 0 < τ) (q : adA K.flow 0 0 τ)
    (S : a1F q)
    (E : agB (Icc 0 (Real.sqrt τ)) S.curve
      (acy (n := 2) S.curve (Icc 0 (Real.sqrt τ))))
    (atM : ∀ s ∈ Ioo 0 (Real.sqrt τ),
      aTN K.flow 0 S.curve (Icc 0 (Real.sqrt τ)) E s)
    (yP : acy (n := 2) S.curve (Icc 0 (Real.sqrt τ)) (Real.sqrt τ) = 0)
    (afT : ag4 K.flow 0 0 τ q.curve = 2 * Real.sqrt τ * m)
    (D : ℝ → ℝ) (hD : IntervalIntegrable D volume 0 (Real.sqrt τ))
    (htrace : ∀ s ∈ Ioo 0 (Real.sqrt τ),
      (Real.sqrt τ) ^ 2 * D s =
        2 - 4 * s ^ 2 * (K.flow.connection (-(s ^ 2))).aF (S.curve s) +
          2 * s ^ 4 * ((K.flow.connection (-(s ^ 2))).laplacian
            (K.flow.connection (-(s ^ 2))).aF (S.curve s) +
              (K.flow.connection (-(s ^ 2))).aF (S.curve s) ^ 2) -
          s ^ 2 * (K.flow.connection (-(s ^ 2))).e4 (S.curve s)
            (acy (n := 2) S.curve (Icc 0 (Real.sqrt τ)) s)
            (acy (n := 2) S.curve (Icc 0 (Real.sqrt τ)) s))
    (hindex : 0 ≤ ∫ s in 0..Real.sqrt τ, D s) :
    τ * (K.flow.connection (-τ)).aF (S.curve (Real.sqrt τ)) + m ≤ 2 := by
  let c := Real.sqrt τ
  let C := Icc (0 : ℝ) c
  let A := acy (n := 2) S.curve C
  let R := fun s => (K.flow.connection (-(s ^ 2))).aF (S.curve s)
  let V := fun s => (K.flow.metric (-(s ^ 2))).inner (S.curve s) (A s) (A s)
  let a6G := fun s => (K.flow.connection (-(s ^ 2))).laplacian
    (K.flow.connection (-(s ^ 2))).aF (S.curve s) + R s ^ 2
  let gradient := fun s =>
    mvfderiv (𝓡 2) (K.flow.connection (-(s ^ 2))).aF (S.curve s) (A s)
  let e4 := fun s => (K.flow.connection (-(s ^ 2))).e4 (S.curve s) (A s) (A s)
  have hc : 0 < c := Real.sqrt_pos.mpr hτ
  have ml7 : C ⊆ S.domain := by
    simpa only [C, c, abF, Real.sqrt_zero] using S.adn
  have hα : Qb (𝓘(ℝ, ℝ)) (𝓡 2) ∞ S.curve C := S.smooth.mono ml7
  have hRc : Qk R C := K.zaO hτ hα.continuousOn
  have hVc : Qk V C := K.zaN hα E
  have qgX (s : ℝ) (hs : s ∈ Ioo 0 c) :
      Qh (𝓘(ℝ, ℝ)) (𝓡 2) S.curve s :=
    ((S.smooth s (ml7 (Ioo_subset_Icc_self hs))).contMDiffAt
      (S.acq.mem_nhds (ml7 (Ioo_subset_Icc_self hs)))).mdifferentiableAt (by simp)
  have hR (s : ℝ) (hs : s ∈ Ioo 0 c) :
      Qn R (-2 * s * a6G s + gradient s) s := by
    exact K.zaP
      (by simpa only [C, interior_Icc] using hs) (ne_of_gt hs.1) (qgX s hs)
  have hV (s : ℝ) (hs : s ∈ Ioo 0 c) :
      Qn V (-4 * s * e4 s + 4 * s ^ 2 * gradient s) s := by
    exact K.zaQ E
      (by simpa only [C, interior_Icc] using hs) (ne_of_gt hs.1) (qgX s hs) (atM s hs)
  have zaR : V c = 0 := by
    simp only [V, A, C, c, yP, map_zero]
  have hact : (∫ s in 0..c, V s / 2 + 2 * s ^ 2 * R s) = 2 * c * m := by
    calc
      _ = chR K.flow 0 τ S.curve := by
        apply intervalIntegral.integral_congr_Ioo_of_le hc.le
        intro s hs
        have abx : A s = jV (n := 2) S.curve s := by
          simp only [A, C, acy, jV,
            mfderivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
        have hscalar := congrArg (fun t : ℝ => (K.flow.connection t).aF (S.curve s))
          (zero_sub (s ^ 2))
        simp only [axb, V, R, abx, zero_sub, hscalar]
        ring
      _ = ag4 K.flow 0 0 τ q.curve := qgW S
      _ = 2 * c * m := afT
  have hbound := aaE.Variation.mlZ hc
    (Real.sq_sqrt hτ.le).symm R V a6G gradient e4 D
    hRc hVc hR hV hD htrace zaR hact hindex
  have lB : -(c ^ 2) = -τ := congrArg Neg.neg (Real.sq_sqrt hτ.le)
  have j6 := congrArg (fun t : ℝ => (K.flow.connection t).aF (S.curve c)) lB
  change τ * (K.flow.connection (-(c ^ 2))).aF (S.curve c) + m ≤ 2 at hbound
  rw [j6] at hbound
  exact hbound
end PoincareMT.oz
end
end
section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {E : Type*} [Qi E] [Qo ℝ E]
local instance afsk : Qi (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsl : Qo ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afsm : Qi (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsn : Qo ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afso : Qi (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsp : Qo ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance afsq : Qi (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsr : Qo ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
def dSc (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E) (q : ℝ × ℝ → E) (p : ℝ × ℝ) : ℝ :=
  G (p.1, q p) (aue q p)
    (a71 Γ q (apJ q) p)
set_option maxHeartbeats 1400000 in
theorem qbZ
    {Ω : Set (ℝ × ℝ)} {O : Set (ℝ × E)} (hΩ : IsOpen Ω) (hO : IsOpen O)
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E) (q : ℝ × ℝ → E)
    (hG : ContDiffOn ℝ ∞ G O) (hΓ : ContDiffOn ℝ ∞ Γ O)
    (hq : ContDiffOn ℝ ∞ q Ω) (hmap : MapsTo (fun p ↦ (p.1, q p)) Ω O)
    (lV : ∀ z ∈ O, ∀ y v w : E,
      fderiv ℝ (fun x ↦ G (z.1, x)) z.2 y v w =
        G z (Γ z y v) w + G z v (Γ z y w))
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    let z := (p.1, q p)
    let A := aue q p
    let Z := a71 Γ q (apJ q) p
    HasDerivAt (fun r ↦ dSc G Γ q (r, p.2))
      (G z (bcu Γ q (aue q) p) Z +
        G z A (bcu Γ q (a71 Γ q (apJ q)) p) +
        fderiv ℝ G z (1, 0) A Z) p.1 := by
  let A := aue q
  let Y := apJ q
  let Z := a71 Γ q Y
  have hA : ContDiffOn ℝ ∞ A Ω := b48 hΩ q hq
  have hY : ContDiffOn ℝ ∞ Y Ω := b5a hΩ q hq
  have hZ : ContDiffOn ℝ ∞ Z Ω := j1j hΩ Γ q Y hΓ hq hY hmap
  have hqd := ((hq p hp).contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hAd := ((hA p hp).contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hZd := ((hZ p hp).contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hGd := ((hG _ (hmap hp)).contDiffAt (hO.mem_nhds (hmap hp))).differentiableAt (by simp)
  have r7 : HasDerivAt (fun r : ℝ ↦ (r, q (r, p.2))) (1, A p) p.1 :=
    (hasDerivAt_id p.1).prodMk (bkj q hqd)
  have hGc : HasDerivAt (fun r : ℝ ↦ G (r, q (r, p.2)))
      (fderiv ℝ G (p.1, q p) (1, A p)) p.1 := hGd.hasFDerivAt.comp_hasDerivAt p.1 r7
  have hsp := (bPA hO G hG (hmap hp)).fderiv
  have hc := lV (p.1, q p) (hmap hp) (A p) (A p) (Z p)
  rw [hsp] at hc
  change fderiv ℝ G (p.1, q p) (0, A p) (A p) (Z p) = _ at hc
  have fEb : fderiv ℝ G (p.1, q p) (1, A p) (A p) (Z p) =
      G (p.1, q p) (Γ (p.1, q p) (A p) (A p)) (Z p) +
        G (p.1, q p) (A p) (Γ (p.1, q p) (A p) (Z p)) +
        fderiv ℝ G (p.1, q p) (1, 0) (A p) (Z p) := by
    rw [show ((1 : ℝ), A p) = (1, (0 : E)) + (0, A p) by simp,
      map_add, add_apply, add_apply, hc]
    ring
  have h := miw
    (fun r ↦ G (r, q (r, p.2))) (Γ (p.1, q p))
    (fderiv ℝ G (p.1, q p) (1, 0)) (fderiv ℝ G (p.1, q p) (1, A p))
    hGc (bkj A hAd) (bkj Z hZd) fEb
  exact h
set_option maxHeartbeats 1600000 in
theorem iiY
    {Ω : Set (ℝ × ℝ)} {O : Set (ℝ × E)} (hΩ : IsOpen Ω) (hO : IsOpen O)
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (P : ℝ × E → ℝ)
    (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E) (q : ℝ × ℝ → E)
    (hG : ContDiffOn ℝ ∞ G O) (hP : ContDiffOn ℝ ∞ P O)
    (hΓ : ContDiffOn ℝ ∞ Γ O) (hq : ContDiffOn ℝ ∞ q Ω)
    (hmap : MapsTo (fun p ↦ (p.1, q p)) Ω O)
    (hsym : ∀ z ∈ O, ∀ v w : E, G z v w = G z w v)
    (lV : ∀ z ∈ O, ∀ y v w : E,
      fderiv ℝ (fun x ↦ G (z.1, x)) z.2 y v w =
        G z (Γ z y v) w + G z v (Γ z y w))
    (bl7 : ∀ z ∈ O, ∀ v w : E, Γ z v w = Γ z w v)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    let z := (p.1, q p)
    let A := aue q p
    let Y := apJ q p
    let Z := a71 Γ q (apJ q) p
    let DY := bcu Γ q (apJ q) p
    let DA := bcu Γ q (aue q) p
    let P₀ := fun x ↦ P (p.1, x)
    deriv (fun u ↦ deriv (fun v ↦ dCt G P q (p.1, v)) u) p.2 =
      deriv (fun r ↦ dSc G Γ q (r, p.2)) p.1 +
      (G z DY DY + G z (be2 Γ z Y A Y) A -
        G z (fderiv ℝ Γ z (1, 0) Y Y) A +
        (fderiv ℝ (fderiv ℝ P₀) (q p) Y Y - fderiv ℝ P₀ (q p) (Γ z Y Y))) -
      (G z DA Z - fderiv ℝ P₀ (q p) Z + fderiv ℝ G z (1, 0) A Z) := by
  have hd := (qbX hΩ hO G P Γ q
    hG hP hΓ hq hmap hsym lV bl7 hp).deriv
  have hb := (qbZ hΩ hO G Γ q hG hΓ hq hmap lV hp).deriv
  dsimp only at hd hb ⊢
  rw [hd, hb, hsym _ (hmap hp)
    (bcu Γ q (a71 Γ q (apJ q)) p)
    (aue q p)]
  ring
end PoincareMT.aaE.Variation.Geometry
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem y6m {J : Set ℝ} {F : bY n M J}
    {T iE : ℝ} (aaJ : 0 < iE) {p : M} (A : apa F T iE p)
    (R : ℝ) (_hR : 0 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ δ < iE ∧ ∀ τ, 0 < τ → τ < δ →
      Set.InjOn (fun Z ↦ A.gamma Z τ) {Z | (F.metric T).cV p Z ≤ R} ∧
      ∀ Z : Qc (𝓡 n) p, (F.metric T).cV p Z ≤ R →
        Function.Bijective (A.aGm Z τ) := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let E := Qc (𝓡 n) p
  let Q := Qa ℝ (Fin n)
  letI : FiniteDimensional ℝ E :=
    VectorBundle.finiteDimensional ℝ Q (Qc (𝓡 n) : M → Type _) p
  let c := chartAt Q p
  let a : E × ℝ → M := fun z ↦ A.wJ z.1 z.2
  let U := A.awH ∩ a ⁻¹' c.source
  let f : E × ℝ → Q := fun z ↦ c (a z)
  have ha : Qb (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ a A.awH := by
    convert! A.azM using 1 <;>
      simp only [E, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hU : IsOpen U := ha.continuousOn.isOpen_inter_preimage A.aKW c.open_source
  have hf : Qj ℝ ∞ f U :=
    (contMDiffOn_chart.comp (ha.mono Set.inter_subset_left) (fun z hz ↦ hz.2)).contDiffOn
  have aO7 (Z : E) : (Z, (0 : ℝ)) ∈ U := by
    refine ⟨A.aA2 ⟨Set.mem_univ _, le_rfl, Real.sqrt_pos.mpr aaJ⟩, ?_⟩
    change A.wJ Z 0 ∈ c.source
    rw [A.bFX]
    exact mem_chart_source Q p
  have hzero (Z : E) : f (Z, 0) = c p := by
    change c (A.wJ Z 0) = c p
    rw [A.bFX]
  let D : E →L[ℝ] Q := mfderiv (𝓡 n) (𝓡 n) c p
  have hD : Function.Bijective D :=
    (mdifferentiable_chart (I := 𝓡 n) p).mfderiv_bijective (mem_chart_source Q p)
  have y6G : Function.Bijective ((2 : ℝ) • D) := by
    constructor
    · intro v w hvw
      apply hD.1
      exact (smul_right_injective (M := Q) (by norm_num : (2 : ℝ) ≠ 0)) hvw
    · intro v
      obtain ⟨w, hw⟩ := hD.2 ((2 : ℝ)⁻¹ • v)
      refine ⟨w, ?_⟩
      change (2 : ℝ) • D w = v
      rw [hw, smul_smul]
      norm_num
  let L : E ≃L[ℝ] Q :=
    (LinearEquiv.ofBijective ((2 : ℝ) • D).toLinearMap y6G).toContinuousLinearEquiv
  have nQ (Z : E) : Qn (fun s ↦ f (Z, s)) (L Z) 0 := by
    have hsmooth := (dCA A Z 0
      ⟨le_rfl, Real.sqrt_pos.mpr aaJ⟩).mdifferentiableAt (by simp)
    have h := bWa p (A.wJ Z) 0 (aO7 Z).2 hsmooth
    change HasDerivAt (fun s ↦ c (A.wJ Z s))
      (mfderiv (𝓡 n) (𝓡 n) c (A.wJ Z 0)
        (jV (A.wJ Z) 0 : Q)) 0 at h
    rw [eQZ, A.bFX] at h
    convert! h using 1
    exact (map_smul D (2 : ℝ) Z).symm
  let K : Set E := {Z | (F.metric T).cV p Z ≤ R}
  have bQc : K = Metric.closedBall (0 : E) R := by
    ext Z
    simp only [K, Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
    rw [norm_eq_sqrt_real_inner]
    rfl
  have hK : IsCompact K := by rw [bQc]; exact isCompact_closedBall (0 : E) R
  have hconv : Convex ℝ K := by rw [bQc]; exact convex_closedBall (0 : E) R
  obtain ⟨d, hd, cQ⟩ := y6H f U hU hf aO7
    (c p) hzero L nQ K hK hconv
  let δ := min (iE / 2) (d ^ 2)
  have hδ : 0 < δ := lt_min (by linarith) (sq_pos_of_pos hd)
  have qfo : δ < iE := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨δ, hδ, qfo, ?_⟩
  intro τ hτ hτδ
  have f10 := hτδ.trans qfo
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsd : Real.sqrt τ < d := by
    have h := Real.sqrt_lt_sqrt hτ.le (hτδ.trans_le (min_le_right _ _))
    simpa only [Real.sqrt_sq hd.le] using h
  obtain ⟨hinj, hbij⟩ := cQ (Real.sqrt τ) hs hsd
  have heq : (fun Z : E ↦ A.wJ Z (Real.sqrt τ)) = fun Z ↦ A.gamma Z τ := by
    funext Z
    simpa only [Real.sq_sqrt hτ.le] using A.azL Z (Real.sqrt τ)
      ⟨hs.le, Real.sqrt_lt_sqrt hτ.le f10⟩
  constructor
  · intro Z hZ W hW j6
    apply hinj hZ hW
    change c (A.wJ Z (Real.sqrt τ)) = c (A.wJ W (Real.sqrt τ))
    rw [congrFun heq Z, congrFun heq W]
    exact congrArg c j6
  · intro Z hZ
    obtain ⟨hZU, mk7⟩ := hbij Z hZ
    have hq : A.gamma Z τ ∈ c.source := by
      have h := hZU.2
      change A.wJ Z (Real.sqrt τ) ∈ c.source at h
      rwa [congrFun heq Z] at h
    have hγ : Qh (𝓘(ℝ, E)) (𝓡 n) (fun W ↦ A.gamma W τ) Z :=
      ((A.bwt.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨Set.mem_univ _, hτ, f10⟩)).comp Z
          (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
    have hc := (mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt hq
    have hchain : fderiv ℝ (fun y ↦ f (y, Real.sqrt τ)) Z =
        (mfderiv (𝓡 n) (𝓡 n) c (A.gamma Z τ)).comp (A.aGm Z τ) := by
      have hh : HasFDerivAt (fun y ↦ c (A.gamma y τ))
          ((mfderiv (𝓡 n) (𝓡 n) c (A.gamma Z τ)).comp (A.aGm Z τ)) Z :=
        (hc.hasMFDerivAt.comp Z hγ.hasMFDerivAt).hasFDerivAt
      have hfτ : (fun y ↦ f (y, Real.sqrt τ)) = fun y ↦ c (A.gamma y τ) := by
        funext y
        exact congrArg c (congrFun heq y)
      rw [hfτ]
      exact hh.fderiv
    have j28 := (mdifferentiable_chart (I := 𝓡 n) p).mfderiv_bijective hq
    rw [hchain] at mk7
    constructor
    · intro v w hvw
      exact mk7.1 (congrArg (mfderiv (𝓡 n) (𝓡 n) c (A.gamma Z τ)) hvw)
    · intro v
      obtain ⟨w, hw⟩ := mk7.2 (mfderiv (𝓡 n) (𝓡 n) c (A.gamma Z τ) v)
      exact ⟨w, j28.1 hw⟩
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem qe7 {g : RiemannianMetric n M}
    (D : aO g) (f : M → ℝ) (p : M)
    (hf : ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f (chartAt E p).source)
    (U V : TangentSpace (𝓡 n) p) :
    let φ : E → ℝ := fun y ↦ f ((chartAt E p).symm y)
    D.k8 f p U V = fderiv ℝ (fun y ↦ fderiv ℝ φ y V) ((chartAt E p) p) U -
      fderiv ℝ φ ((chartAt E p) p) (D.connection (aaf p V) p U) := by
  let φ : E → ℝ := fun y ↦ f ((chartAt E p).symm y)
  let ψ : E → ℝ := fun y ↦ fderiv ℝ φ y V
  have hφ : ContDiffOn ℝ ∞ φ (chartAt E p).target :=
    (hf.comp contMDiffOn_chart_symm (fun y hy ↦ (chartAt E p).map_target hy)).contDiffOn
  have hψ : ContDiffOn ℝ ∞ ψ (chartAt E p).target :=
    (hφ.fderiv_of_isOpen (chartAt E p).open_target (by simp)).clm_apply contDiffOn_const
  have hp : (chartAt E p) p ∈ (chartAt E p).target :=
    (chartAt E p).map_source (mem_chart_source E p)
  have heq : f =ᶠ[𝓝 p] (fun q ↦ φ ((chartAt E p) q)) := by
    filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with q hq
    exact congrArg f ((chartAt E p).left_inv hq).symm
  have hinner : (fun q ↦ mvfderiv (𝓡 n) f q (aaf p V q)) =ᶠ[𝓝 p]
      (fun q ↦ ψ ((chartAt E p) q)) := by
    filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with q hq
    have hdiff : MDifferentiableAt (𝓡 n) (𝓘(ℝ, ℝ)) f
        ((chartAt E p).symm ((chartAt E p) q)) := by
      rw [(chartAt E p).left_inv hq]
      exact (hf.contMDiffAt ((chartAt E p).open_source.mem_nhds hq)).mdifferentiableAt (by simp)
    have h := fcA p f ((chartAt E p) q) V
      ((chartAt E p).map_source hq) hdiff
    convert! h using 1
    rw [(chartAt E p).left_inv hq]
  have fO := fis p
    (fun q ↦ mvfderiv (𝓡 n) f q (aaf p V q)) ψ
    ((hψ.contDiffAt ((chartAt E p).open_target.mem_nhds hp)).differentiableAt (by simp)) hinner U
  have kJ := fis p f φ
    ((hφ.contDiffAt ((chartAt E p).open_target.mem_nhds hp)).differentiableAt (by simp)) heq
    (D.connection (aaf p V) p U)
  rw [qfF, aO.axg, ccs,
    fO, kJ]
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem zcr (jo : kD.{u})
    {g : RiemannianMetric n M} (D : aO g) (p : M) (V W : E) :
    Qj ℝ ∞ (fun y : E ↦ D.e4 ((chartAt E p).symm y)
      (aaf p V ((chartAt E p).symm y))
      (aaf p W ((chartAt E p).symm y))) (chartAt E p).target := by
  have hf : Qb (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun q : M ↦ D.e4 q (aaf p V q) (aaf p W q))
      (chartAt E p).source := by
    have h := (jo.acO n M g D).2.1.2
      (chartAt E p).source (chartAt E p).open_source
      (fun i : Fin 2 ↦ aaf p (![V, W] i))
      (fun i ↦ biP p (![V, W] i))
    simpa [aO.v9] using h
  exact (hf.comp contMDiffOn_chart_symm
    (fun y hy ↦ (chartAt E p).map_target hy)).contDiffOn
set_option backward.isDefEq.respectTransparency false in
theorem j22 {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (V W : E) :
    fderiv ℝ (aqy F T p) (s, (chartAt E p) p) (1, 0) V W =
      4 * s * (F.connection (T - s ^ 2)).e4 p V W := by
  have hy := (chartAt E p).map_source (mem_chart_source E p)
  have h := gMC F T b hb ko p s hs ((chartAt E p) p) V W hy
  rw [← aUn p V ((chartAt E p) p) hy,
    ← aUn p W ((chartAt E p) p) hy] at h
  rw [(chartAt E p).left_inv (mem_chart_source E p)] at h
  simpa only [ccs] using h
theorem j21 {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (U V W : E) :
    fderiv ℝ (fun y : E ↦ fderiv ℝ (aqy F T p) (s, y) (1, 0))
        ((chartAt E p) p) U V W =
      4 * s * fderiv ℝ (fun y : E ↦ (F.connection (T - s ^ 2)).e4
        ((chartAt E p).symm y) (aaf p V ((chartAt E p).symm y))
        (aaf p W ((chartAt E p).symm y))) ((chartAt E p) p) U := by
  let H : E → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    fderiv ℝ (aqy F T p) (s, y) (1, 0)
  let r : E → ℝ := fun y ↦ (F.connection (T - s ^ 2)).e4 ((chartAt E p).symm y)
    (aaf p V ((chartAt E p).symm y))
    (aaf p W ((chartAt E p).symm y))
  have hy := (chartAt E p).map_source (mem_chart_source E p)
  have hH : Qx ℝ H ((chartAt E p) p) := by
    have hG : ContDiffAt ℝ ∞ (aqy F T p) (s, (chartAt E p) p) :=
      (bGy F T b hb ko p).contDiffAt
      ((isOpen_Ioo.prod (chartAt E p).open_target).mem_nhds ⟨hs, hy⟩)
    exact (((hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).comp
      ((chartAt E p) p) ((hasFDerivAt_const s ((chartAt E p) p)).prodMk
        (hasFDerivAt_id ((chartAt E p) p))).differentiableAt).clm_apply
          (differentiableAt_const ((1, 0) : ℝ × E))
  have hr : Qx ℝ r ((chartAt E p) p) :=
    ((zcr jo (F.connection (T - s ^ 2)) p V W).contDiffAt
      ((chartAt E p).open_target.mem_nhds hy)).differentiableAt (by simp)
  have heq : (fun y ↦ H y V W) =ᶠ[𝓝 ((chartAt E p) p)] (fun y ↦ (4 * s) * r y) := by
    filter_upwards [(chartAt E p).open_target.mem_nhds hy] with y hy'
    dsimp only [H, r]
    rw [gMC F T b hb ko p s hs y V W hy',
      aUn p V y hy', aUn p W y hy']
  have hleft := (hH.hasFDerivAt.clm_apply (hasFDerivAt_const V ((chartAt E p) p))).clm_apply
    (hasFDerivAt_const W ((chartAt E p) p))
  have hright := hr.hasFDerivAt.const_mul (4 * s)
  have h := (hleft.congr_of_eventuallyEq heq.symm).unique hright
  simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L U) h
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T b iE : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y5Q {P : adA F T 0 b}
    (V : b2D F T 0 b P) (D : aHY V.toaqx)
    (h0 : (0 : ℝ) ∈ abF 0 b) :
    cCU V.toaqx D 0 h0 = 0 := by
  let I := V.toaqx.afZ
  let η := V.wJ 0
  have hI : IsOpen I := isOpen_Ioo
  have hz : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hc (r : ℝ) (hr : r ∈ I) : η r = P.curve 0 := by
    have h := V.azL 0 h0 r hr
    simpa only [zero_pow two_ne_zero, V.cPC r hr] using h
  have hη : Qb (𝓘(ℝ, ℝ)) (𝓡 n) ∞ η I :=
    V.azM.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ hr ↦ V.aA2 ⟨h0, hr⟩)
  have hd (r : ℝ) (hr : r ∈ I) : Qh (𝓘(ℝ, ℝ)) (𝓡 n) η r :=
    (hη.contMDiffAt (hI.mem_nhds hr)).mdifferentiableAt (by simp)
  have hv (r : ℝ) (hr : r ∈ I) : acy (n := n) η I r = 0 := by
    have heq : η =ᶠ[𝓝 r] fun _ ↦ P.curve 0 := by
      filter_upwards [hI.mem_nhds hr] with t ht
      exact hc t ht
    rw [cnv η I r (hI.uniqueDiffOn r hr) (hd r hr)]
    have h := iDM (n := n) heq
    simpa only [jV, mfderiv_const, zero_apply] using h
  have lC (r : ℝ) (hr : r ∈ I ∩ I) :
      η r ∈ (chartAt E (P.curve 0)).source := by
    rw [hc r hr.1]
    exact mem_chart_source E (P.curve 0)
  have hrep (r : ℝ) (hr : r ∈ I ∩ I) :
      aaf (P.curve 0) 0 (η r) = acy (n := n) η I r := by
    rw [hv r hr.1]
    exact (mfderiv (𝓡 n) (𝓡 n) (chartAt E (P.curve 0)) (η r)).inverse.map_zero
  have h := qew F (fun _ ↦ T) (P.curve 0)
    η (acy (n := n) η I) I I (D.c1o 0 h0)
    0 hz hI hz (hI.uniqueDiffOn 0 hz) (hd 0 hz) (fun _ ↦ (0 : E)) contDiffOn_const
    lC hrep 0 (hasDerivAt_const 0 (0 : E)) rfl
  simpa only [cCU, zero_pow two_ne_zero, sub_zero,
    aaf, VectorField.mpullback, map_zero] using h
set_option backward.isDefEq.respectTransparency false in
theorem y5R {P : adA F T 0 b}
    (hb : 0 < b) (V : b2D F T 0 b P)
    (D : aHY V.toaqx) :
    cKx V.toaqx D =
      (F.metric (T - b)).inner (V.toaqx.ac1 (Real.sqrt b))
        (acy V.toaqx.ac1 (abF 0 b)
          (Real.sqrt b))
        (cCU V.toaqx D (Real.sqrt b)
          ⟨Real.sqrt_le_sqrt hb.le, le_rfl⟩) := by
  have hzero (s : ℝ) (hs : s ∈ abF 0 b) (heq : s = 0) :
      cCU V.toaqx D s hs = 0 := by
    subst s
    exact y5Q V D hs
  unfold cKx
  dsimp only
  rw [hzero (Real.sqrt 0) _ Real.sqrt_zero, map_zero, sub_zero, Real.sq_sqrt hb.le]
set_option backward.isDefEq.respectTransparency false in
theorem qe6 {p : M}
    (A : apa F T iE p) (Z : Qc (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (V : b2D F T 0 b (A.path Z b hb hmax))
    (D : aHY V.toaqx)
    (hbase : V.toaqx.ac1 = A.wJ Z) :
    cKx V.toaqx D =
      (2 * Real.sqrt b) * (F.metric (T - b)).inner (A.gamma Z b)
        (jV (A.gamma Z) b)
        (cCU V.toaqx D (Real.sqrt b)
          ⟨Real.sqrt_le_sqrt hb.le, le_rfl⟩) := by
  let c := Real.sqrt b
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have aJh : c < Real.sqrt iE := Real.sqrt_lt_sqrt hb.le hmax
  have hKd : UniqueDiffOn ℝ (abF 0 b) := by
    simpa only [abF, Real.sqrt_zero] using uniqueDiffOn_Icc hc
  have hcK : c ∈ abF 0 b := ⟨Real.sqrt_le_sqrt hb.le, le_rfl⟩
  have hβd := (dCA A Z c
    ⟨hc.le, aJh⟩).mdifferentiableAt (by simp)
  have hv : (acy (n := n) V.toaqx.ac1
      (abF 0 b) c : E) = (2 * c) • jV (A.gamma Z) b := by
    rw [hbase, cnv (A.wJ Z)
      (abF 0 b) c (hKd c hcK) hβd,
      gMH A Z c ⟨hc, aJh⟩]
    rw [show c ^ 2 = b from Real.sq_sqrt hb.le]
  have hp : V.toaqx.ac1 c = A.gamma Z b := by
    rw [hbase, A.azL Z c ⟨hc.le, aJh⟩, show c ^ 2 = b from Real.sq_sqrt hb.le]
  rw [y5R hb V D]
  change (F.metric (T - b)).inner (V.toaqx.ac1 c) _ _ = _
  rw [hv, hp, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
export PoincareMT.aaE.Variation.Geometry
  (bms eem)
end PoincareMT.xT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY.aRX
variable {n : ℕ} {M : Type*} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem qkO {F : bY n M (Set.Icc a b)}
    (G : aRX F) (p : M)
    (v w z : Qa ℝ (Fin n)) (q : G.charts.Point)
    (hq : q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    G.metric.inner q
      (G.connection.connection (G.charts.aHO p w 0) q
        (G.charts.aHO p v 0 q))
      (G.charts.aHO p z 0 q) =
    (F.metric q.2).inner q.1
      ((F.connection q.2).connection
        (PoincareMT.aaE.Variation.Geometry.aaf p w) q.1
        (PoincareMT.aaE.Variation.Geometry.aaf p v q.1))
      (PoincareMT.aaE.Variation.Geometry.aaf p z q.1) := by
  let := G.charts.chartedSpace
  let : Bundle.RiemannianBundle (Qc (𝓡 (n + 1)) : G.charts.Point → Type _) :=
    ⟨G.metric.toRiemannianMetric⟩
  let C := G.charts
  let E := Qa ℝ (Fin n)
  let X := fun u : E => PoincareMT.aaE.Variation.Geometry.aaf p u
  let A := fun u : E => C.aHO p u 0
  have hU : IsOpen {r : C.Point | r.1 ∈ (chartAt E p).source} :=
    (chartAt E p).open_source.preimage C.bT9.continuous
  have hA (u : E) : Qr (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (T% (A u)) q :=
    (C.c9p p u 0).contMDiffAt (hU.mem_nhds hq)
  have hX (u : E) : Qr (𝓡 n) (𝓡 n).tangent ∞ (T% (X u)) q.1 :=
    (PoincareMT.aaE.Variation.Geometry.biP p u).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hq)
  have hd (u v w : E) :
      mvfderiv (𝓡 (n + 1)) (fun r => G.metric.inner r (A v r) (A w r)) q (A u q) =
        mvfderiv (𝓡 n) (fun x => (F.metric q.2).inner x (X v x) (X w x)) q.1
          (X u q.1) := by
    have h := C.j4t (fun r => G.metric.inner r (A v r) (A w r)) q
      (((hA v).inner_bundle (hA w)).mdifferentiableAt (by simp)) (X u q.1)
    simpa only [A, X, C, aJa.aHO, zero_smul, add_zero,
      G.iDU] using h
  have hb (u v : E) : VectorField.mlieBracket (𝓡 (n + 1)) (A u) (A v) q = 0 :=
    C.eyO p u v 0 0 q hq
  have hbx (u v : E) : VectorField.mlieBracket (𝓡 n) (X u) (X v) q.1 = 0 :=
    PoincareMT.aaE.Variation.Geometry.cZw p u v q.1 hq
  have h := aaH.ffI G.connection (X := A v) (Y := A w) (Z := A z)
    ((hA v).mdifferentiableAt (by simp)) ((hA w).mdifferentiableAt (by simp))
    ((hA z).mdifferentiableAt (by simp))
  have hs := aaH.ffI (F.connection q.2) (X := X v) (Y := X w) (Z := X z)
    ((hX v).mdifferentiableAt (by simp)) ((hX w).mdifferentiableAt (by simp))
    ((hX z).mdifferentiableAt (by simp))
  simp only [hb, map_zero, zero_apply, sub_zero, add_zero, hd] at h
  simp only [hbx, map_zero, zero_apply, sub_zero, add_zero] at hs
  linarith only [h, hs]
theorem zoM {F : bY n M (Set.Icc a b)}
    (G : aRX F)
    (B : ℝ → (p : M) → Qc (𝓡 n) p)
    (q : G.charts.Point)
    (hB : Qr (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      (T% (G.charts.a1y B)) q)
    (V : Qc (𝓡 n) q.1) :
    (G.charts.split q
      (G.connection.connection (G.charts.a1y B) q
        (G.charts.horizontal q V))).1 =
      (F.connection q.2).connection (B q.2) q.1 V := by
  let := G.charts.chartedSpace
  let : Bundle.RiemannianBundle (Qc (𝓡 (n + 1)) : G.charts.Point → Type _) :=
    ⟨G.metric.toRiemannianMetric⟩
  let C := G.charts
  let E := Qa ℝ (Fin n)
  let p := q.1
  let D := F.connection q.2
  let g := F.metric q.2
  let U := (C.split q (G.connection.connection (C.a1y B) q (C.horizontal q V))).1
  let Z := D.connection (B q.2) p V
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  let L := (mdifferentiable_chart (I := 𝓡 n) p).mfderiv hp
  have hvalue (W : Qc (𝓡 n) p) :
      PoincareMT.aaE.Variation.Geometry.aaf p (L W) p = W := by
    have hi : (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) p).IsInvertible := ⟨L, rfl⟩
    exact hi.inverse_apply_self W
  have ad7 (W : Qc (𝓡 n) p) :
      C.aHO p (L W) 0 q = C.horizontal q W := by
    dsimp only [aJa.aHO]
    rw [zero_smul, add_zero]
    exact congrArg (C.horizontal q) (hvalue W)
  have hBs := C.zoN B q hB
  have af3 (W : Qc (𝓡 n) p) : g.inner p U W = g.inner p Z W := by
    let Y := PoincareMT.aaE.Variation.Geometry.aaf p (L W)
    let A := C.aHO p (L W) 0
    have hYs : Qr (𝓡 n) (𝓡 n).tangent ∞ (T% Y) p :=
      (PoincareMT.aaE.Variation.Geometry.biP p (L W)).contMDiffAt
        ((chartAt E p).open_source.mem_nhds hp)
    have hopen : IsOpen {r : C.Point | r.1 ∈ (chartAt E p).source} :=
      (chartAt E p).open_source.preimage C.bT9.continuous
    have hA : Qr (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (T% A) q :=
      (C.c9p p (L W) 0).contMDiffAt (hopen.mem_nhds hp)
    have hAq : A q = C.horizontal q W := ad7 W
    have hYq : Y p = W := hvalue W
    have hd := C.j4t
      (fun r => G.metric.inner r (C.a1y B r) (A r)) q
      ((hB.inner_bundle hA).mdifferentiableAt (by simp)) V
    have sO (x : M) :
        G.metric.inner (x, q.2) (C.a1y B (x, q.2)) (A (x, q.2)) =
          g.inner x (B q.2 x) (Y x) := by
      simp only [A, aJa.aHO, zero_smul, add_zero,
        aJa.a1y]
      exact G.iDU (x, q.2) (B q.2 x) (Y x)
    simp_rw [sO] at hd
    have h := aaH.bFF G.connection
      (FiberBundle.extend (Qa ℝ (Fin (n + 1))) (C.horizontal q V))
      (hB.mdifferentiableAt (by simp)) (hA.mdifferentiableAt (by simp))
    have hs := aaH.bFF D (FiberBundle.extend E V)
      (hBs.mdifferentiableAt (by simp)) (hYs.mdifferentiableAt (by simp))
    simp only [FiberBundle.extend_apply_self] at h hs
    have nT := G.qkO p (L V) (L W) (L (B q.2 p)) q hp
    change G.metric.inner q
      (G.connection.connection A q (C.aHO p (L V) 0 q))
      (C.aHO p (L (B q.2 p)) 0 q) =
        g.inner p (D.connection Y p (PoincareMT.aaE.Variation.Geometry.aaf p (L V) p))
          (PoincareMT.aaE.Variation.Geometry.aaf p (L (B q.2 p)) p) at nT
    rw [ad7, ad7, hvalue, hvalue] at nT
    have kJ : G.metric.inner q (C.a1y B q)
        (G.connection.connection A q (C.horizontal q V)) =
          g.inner p (B q.2 p) (D.connection Y p V) := by
      rw [G.metric.symm, g.symm]
      exact nT
    change mvfderiv (𝓡 (n + 1))
        (fun r => G.metric.inner r (C.a1y B r) (A r)) q (C.horizontal q V) =
      G.metric.inner q (G.connection.connection (C.a1y B) q (C.horizontal q V))
        (A q) + G.metric.inner q (C.a1y B q)
        (G.connection.connection A q (C.horizontal q V)) at h
    rw [hd, kJ, hAq, G.ahN] at h
    simp only [C, aJa.horizontal, ContinuousLinearEquiv.apply_symm_apply,
      mul_zero, add_zero] at h
    change mvfderiv (𝓡 n) (fun x => g.inner x (B q.2 x) (Y x)) p V =
      g.inner p U W + g.inner p (B q.2 p) (D.connection Y p V) at h
    change mvfderiv (𝓡 n) (fun x => g.inner x (B q.2 x) (Y x)) p V =
      g.inner p Z (Y p) + g.inner p (B q.2 p) (D.connection Y p V) at hs
    rw [hYq] at hs
    linarith only [h, hs]
  by_contra hne
  have hpair := af3 (U - Z)
  have hz : g.inner p (U - Z) (U - Z) = 0 := by
    rw [(g.inner p).map_sub U Z]
    change g.inner p U (U - Z) - g.inner p Z (U - Z) = 0
    exact sub_eq_zero.mpr hpair
  exact (ne_of_gt (g.pos p (U - Z) (sub_ne_zero.mpr hne))) hz
theorem j1t {F : bY n M (Set.Icc a b)}
    (G : aRX F)
    (B : ℝ → (p : M) → Qc (𝓡 n) p)
    (q : G.charts.Point)
    (hB : Qr (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      (T% (G.charts.a1y B)) q)
    (V : Qc (𝓡 n) q.1) :
    G.charts.split q
      (G.connection.connection (G.charts.a1y B) q
        (G.charts.horizontal q V)) =
      ((F.connection q.2).connection (B q.2) q.1 V,
        (F.connection q.2).e4 q.1 V (B q.2 q.1)) := by
  let := G.charts.chartedSpace
  apply Prod.ext
  · exact G.zoM B q hB V
  · have hzero (r : G.charts.Point) :
        G.metric.inner r (G.charts.a1y B r) (G.charts.ajt r) = 0 := by
      rw [G.dGd]
      simp [aJa.a1y, aJa.horizontal]
    have h := aaH.bFF G.connection
      (FiberBundle.extend (Qa ℝ (Fin (n + 1))) (G.charts.horizontal q V))
      (hB.mdifferentiableAt (by simp))
      ((G.charts.b1a q).mdifferentiableAt (by simp))
    simp only [hzero, mvfderiv_const, zero_apply, FiberBundle.extend_apply_self,
      G.dGd] at h
    have hneg : G.metric.inner q (G.charts.a1y B q)
        (G.connection.connection G.charts.ajt q (G.charts.horizontal q V)) =
          -(F.connection q.2).e4 q.1 V (B q.2 q.1) := by
      rw [G.metric.symm]
      exact G.fIP q V (B q.2 q.1)
    rw [hneg] at h
    linarith
theorem jrA {F : bY n M (Set.Icc a b)}
    (G : aRX F)
    (B : ℝ → (p : M) → Qc (𝓡 n) p)
    (hB : G.charts.d5T (G.charts.a1y B))
    (q : G.charts.Point) (V : Qc (𝓡 n) q.1) :
    G.charts.split q
      (G.connection.connection (G.charts.a1y B) q
        (G.charts.horizontal q V)) =
      ((F.connection q.2).connection (B q.2) q.1 V,
        (F.connection q.2).e4 q.1 V (B q.2 q.1)) :=
  G.j1t B q (hB q) V
end PoincareMT.oY.aRX
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
namespace aJa
theorem zoX (C : aJa n M a b)
    (p : M) (t : aQq a b) (r : ℝ) :
    mfderiv (M' := C.Point) 𝓘(ℝ, ℝ) (𝓡 (n + 1))
      (fun s : aQq a b => (p, s)) t r =
        r • C.ajt (p, t) := by
  let := C.chartedSpace
  have h := mfderiv_comp_apply
    (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 n).prod 𝓘(ℝ, ℝ)) (I'' := 𝓡 (n + 1))
    (f := fun s : aQq a b => ((p, s) : a97 M a b))
    (g := (id : a97 M a b → C.Point)) t
    (C.bvg.mdifferentiableAt (by simp))
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) r
  erw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id] at h
  apply (C.split (p, t)).injective
  change C.split (p, t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (id ∘ fun s : aQq a b => ((p, s) :
      a97 M a b)) t r) = _
  rw [h]
  erw [C.gLZ]
  simp [ajt, mfderiv_id, mfderiv_const]
  rfl
theorem zoY (C : aJa n M a b)
    (f : C.Point → ℝ) (g : ℝ → ℝ) (q : C.Point) (d : ℝ)
    (hf : Qh (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f q)
    (hg : Qn g d (q.2 : ℝ))
    (heq : ∀ s : aQq a b, f (q.1, s) = g s) :
    mvfderiv (𝓡 (n + 1)) f q (C.ajt q) = d := by
  let := C.chartedSpace
  have hj : ContMDiff (M' := C.Point) 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞
      (fun s : aQq a b => (q.1, s)) :=
    C.bvg.comp (contMDiff_const.prodMk contMDiff_id)
  have h := mfderiv_comp_apply (f := fun s : aQq a b => ((q.1, s) : C.Point))
    (g := f) q.2 hf (hj.mdifferentiableAt (by simp)) (1 : ℝ)
  rw [C.zoX, one_smul] at h
  have hg' := mfderiv_comp_apply (f := (Subtype.val : aQq a b → ℝ))
    (g := g) q.2 hg.differentiableAt.mdifferentiableAt
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)) (1 : ℝ)
  rw [Poincare.l9.Realization.cIN] at hg'
  have hval : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (q.2 : ℝ) (1 : ℝ) = d := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ g (q.2 : ℝ) (1 : ℝ) = d
    rw [hg.hasFDerivAt.fderiv]
    simp
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : aQq a b => g s) q.2 (1 : ℝ) =
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (q.2 : ℝ) (1 : ℝ) at hg'
  rw [hval] at hg'
  have hfun : (fun s : aQq a b => f (q.1, s)) = (fun s : aQq a b => g s) :=
    funext heq
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : aQq a b => f (q.1, s)) q.2 (1 : ℝ) =
    mvfderiv (𝓡 (n + 1)) f q (C.ajt q) at h
  rw [hfun] at h
  exact h.symm.trans hg'
theorem zoZ (C : aJa n M a b)
    (B : ℝ → (p : M) → Qc (𝓡 n) p)
    (hB : C.d5T (C.a1y B))
    (p : M) (t : aQq a b) :
    Qr 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun r : ℝ => (⟨p, B r p⟩ : Ja (𝓡 n) M)) (t : ℝ) := by
  have h := ((C.p7w B).mp hB).comp
    ((contMDiff_const (c := p)).prodMk contMDiff_id)
  exact contMDiffAt_subtype_iff.mp (h t)
end aJa
namespace aRX
theorem jrC {F : bY n M (Set.Icc a b)}
    (G : aRX F)
    (B : ℝ → (p : M) → Qc (𝓡 n) p)
    (hB : G.charts.d5T (G.charts.a1y B))
    (q : G.charts.Point) (W : Qc (𝓡 n) q.1) :
    G.metric.inner q
      (G.connection.connection (G.charts.a1y B) q
        (G.charts.ajt q)) (G.charts.horizontal q W) =
      (F.metric q.2).inner q.1 (fdx B q.1 q.2) W -
        (F.connection q.2).e4 q.1 (B q.2 q.1) W := by
  let := G.charts.chartedSpace
  let : Bundle.RiemannianBundle (Qc (𝓡 (n + 1)) : G.charts.Point → Type _) :=
    ⟨G.metric.toRiemannianMetric⟩
  let C := G.charts
  let E := Qa ℝ (Fin n)
  let p := q.1
  let T := C.ajt
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  let L := (mdifferentiable_chart (I := 𝓡 n) p).mfderiv hp
  have hvalue : PoincareMT.aaE.Variation.Geometry.aaf p (L W) p = W := by
    have hi : (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) p).IsInvertible := ⟨L, rfl⟩
    exact hi.inverse_apply_self W
  let A := C.aHO p (L W) 0
  have hAr (s : aQq a b) : A (p, s) = C.horizontal (p, s) W := by
    dsimp only [A, aJa.aHO]
    rw [zero_smul, add_zero, hvalue]
  have hAq : A q = C.horizontal q W := hAr q.2
  have hopen : IsOpen {r : C.Point | r.1 ∈ (chartAt E p).source} :=
    (chartAt E p).open_source.preimage C.bT9.continuous
  have hA : Qr (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (T% A) q :=
    (C.c9p p (L W) 0).contMDiffAt (hopen.mem_nhds hp)
  have j4u : C.aHO p 0 1 = T := by
    funext r
    simp [aJa.aHO, PoincareMT.aaE.Variation.Geometry.aaf,
      VectorField.mpullback, aJa.horizontal, T]
  have hbr : VectorField.mlieBracket (𝓡 (n + 1)) T A q = 0 := by
    rw [← j4u]
    exact C.eyO p 0 (L W) 1 0 q hp
  have hcomm := aaH.c0x G.connection (X := T) (Y := A)
    ((C.b1a q).mdifferentiableAt (by simp)) (hA.mdifferentiableAt (by simp))
  rw [hbr] at hcomm
  have hconn := sub_eq_zero.mp hcomm
  have kJ : G.metric.inner q (C.a1y B q)
      (G.connection.connection A q (T q)) = -(F.connection q.2).e4 p (B q.2 p) W := by
    rw [G.metric.symm, hconn, hAq]
    change G.metric.inner q
      (G.connection.connection C.ajt q (C.horizontal q W))
      (C.horizontal q (B q.2 p)) = _
    rw [G.fIP, aaH.ricci_symm (F.connection q.2) p W (B q.2 p)]
  have hBt := C.zoZ B hB p q.2
  have an1 := fcP F (γ := fun _ : ℝ => p)
    (Y := fun r => B r p) (Z := fun _ => W) q.2.property
    mdifferentiableAt_const (hBt.mdifferentiableAt (by simp)) mdifferentiableAt_const
  have hpull : adf (F.connection q.2)
      (fun _ : ℝ => p) (fun r => B r p) q.2 = fdx B p q.2 := by
    simp only [adf, fdx,
      jV, mfderiv_const, zero_apply, map_zero, add_zero]
  have hconst : adf (F.connection q.2)
      (fun _ : ℝ => p) (fun _ => W) q.2 = 0 := by
    simp only [adf, jV, mfderiv_const,
      zero_apply, deriv_const, map_zero, zero_add]
  rw [hpull, hconst] at an1
  simp only [map_zero, add_zero] at an1
  have heq (s : aQq a b) :
      G.metric.inner (p, s) (C.a1y B (p, s)) (A (p, s)) =
        (F.metric s).inner p (B s p) W := by
    rw [hAr]
    exact G.iDU (p, s) (B s p) W
  have hd := C.zoY
    (fun r => G.metric.inner r (C.a1y B r) (A r))
    (fun r => (F.metric r).inner p (B r p) W) q _
    (((hB q).inner_bundle hA).mdifferentiableAt (by simp)) an1 heq
  have h := aaH.bFF G.connection T
    ((hB q).mdifferentiableAt (by simp)) (hA.mdifferentiableAt (by simp))
  change mvfderiv (𝓡 (n + 1))
      (fun r => G.metric.inner r (C.a1y B r) (A r)) q (T q) =
    G.metric.inner q (G.connection.connection (C.a1y B) q (T q)) (A q) +
      G.metric.inner q (C.a1y B q) (G.connection.connection A q (T q)) at h
  rw [hd, hAq, kJ] at h
  linarith only [h]
end aRX
end PoincareMT.oY
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
def cJ7 {G : uO.{u}} {F : kW.{u}}
    (H : aG8 G F) (p : G.point) : Prop :=
  ∀ ht : p.1 ∈ G.interval, auT F p.1 (H.forward p.1 ht p.2)
def c2W (G : uO.{u})
    (i : Σ q : G.alS, (G.box q).carrier.carrier) : Set G.point :=
  (fun p : (G.box i.1).interval × (G.box i.1).carrier.carrier =>
    (⟨p.1.1, (G.box i.1).forward p.1.1 p.1.2 p.2⟩ : G.point)) ''
      (univ ×ˢ connectedComponent i.2)
theorem jUJ (G : uO.{u})
    (i : Σ q : G.alS, (G.box q).carrier.carrier) :
    IsOpen (c2W G i) := by
  let : LocallyConnectedSpace (G.box i.1).carrier.carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) _
  exact (G.ctu i.1).isOpenMap _
    (isOpen_univ.prod isOpen_connectedComponent)
theorem yk0 (G : uO.{u}) :
    (univ : Set G.point) ⊆ ⋃ i, c2W G i := by
  intro p _
  obtain ⟨q, ht, x, hx⟩ := G.bIK p.1 p.2
  apply mem_iUnion.mpr
  refine ⟨⟨q, x⟩, ⟨(⟨p.1, ht⟩, x), ⟨mem_univ _, mem_connectedComponent⟩, ?_⟩⟩
  exact congrArg (fun z => (⟨p.1, z⟩ : G.point)) hx
theorem yk1
    {G : uO.{u}} {F : kW.{u}}
    (H : aG8 G F)
    (i : Σ q : G.alS, (G.box q).carrier.carrier)
    {p r : G.point} (hp : p ∈ c2W G i)
    (hr : r ∈ c2W G i) (hpr : p.1 ≤ r.1)
    (hpos : cJ7 H p) : cJ7 H r := by
  obtain ⟨⟨s, x⟩, ⟨_, hx⟩, rfl⟩ := hp
  obtain ⟨⟨t, y⟩, ⟨_, hy⟩, rfl⟩ := hr
  have hxy : y ∈ connectedComponent x := by
    simpa only [connectedComponent_eq hx] using hy
  intro ht
  exact pL7 H i.1 hxy s.2 t.2 hpr
    (hpos (ba0 G i.1 s.2))
theorem pLM
    {G : uO.{u}} {F : kW.{u}}
    (H : aG8 G F) {a b : ℝ} (hab : a ≤ b)
    (γ : ℝ → G.point) (hγ : Qk γ (Icc a b))
    (lB : MonotoneOn (fun s => (γ s).1) (Icc a b))
    (hstart : cJ7 H (γ a)) : cJ7 H (γ b) := by
  let c : (Σ q : G.alS, (G.box q).carrier.carrier) → Set (Icc a b) :=
    fun i => (fun s : Icc a b => γ s.1) ⁻¹' c2W G i
  have hc : ∀ i, IsOpen (c i) := fun i =>
    (jUJ G i).preimage (continuousOn_iff_continuous_domRestrict.mp hγ)
  have hcover : univ ⊆ ⋃ i, c i := by
    intro s _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (yk0 G (mem_univ (γ s.1)))
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht0, hmono, ⟨m, hm⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hc hcover
  have hind : ∀ n : ℕ, cJ7 H (γ (t n).1) := by
    intro n
    induction n with
    | zero => simpa only [ht0] using hstart
    | succ n ih =>
      obtain ⟨i, hi⟩ := hsub n
      have hle : t n ≤ t (n + 1) := hmono (Nat.le_succ n)
      exact yk1 H i
        (hi ⟨le_rfl, hle⟩) (hi ⟨hle, le_rfl⟩)
        (lB (t n).2 (t (n + 1)).2 hle) ih
  simpa only [hm m le_rfl] using hind m
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
open aaI
local notation "E" => cZ
local notation "Jet" => afh 3
noncomputable local instance aflX :
    Qi (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance aflY :
    Qo ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance aflZ :
    Qi Jet := Prod.normedAddCommGroup
noncomputable local instance afl0 :
    Qo ℝ Jet := Prod.normedSpace
theorem yiN {C : Set Jet} (hC : Qp C)
    (hinv : ∀ J ∈ C, J.1.IsInvertible) {error : ℝ} (yJ : 0 < error) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ J ∈ C, ∀ J' : Jet,
      ‖J' - J‖ ≤ delta → |rH.aFc J' - rH.aFc J| < error := by
  let diagonal : Set (Jet × Jet) := (fun J => (J, J)) '' C
  let U : Set (Jet × Jet) := {p | p.1.1.IsInvertible ∧ p.2.1.IsInvertible ∧
    |rH.aFc p.2 - rH.aFc p.1| < error}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hi1 := ((ebl 3).preimage continuous_fst).mem_nhds hp.1
    have hi2 := ((ebl 3).preimage continuous_snd).mem_nhds hp.2.1
    have hc1 := (rH.ctD hp.1).continuousAt.comp
      continuous_fst.continuousAt
    have hc2 := (rH.ctD hp.2.1).continuousAt.comp
      continuous_snd.continuousAt
    have he := (hc2.sub hc1).abs.eventually (gt_mem_nhds hp.2.2)
    filter_upwards [hi1, hi2, he] with p' h1 h2 hdiff
    exact ⟨h1, h2, hdiff⟩
  have hdiagonal : Qp diagonal := hC.image (continuous_id.prodMk continuous_id)
  have hsubset : diagonal ⊆ U := by
    rintro _ ⟨J, hJ, rfl⟩
    exact ⟨hinv J hJ, hinv J hJ, by simpa only [sub_self, abs_zero] using yJ⟩
  obtain ⟨delta, hdelta, lU⟩ := hdiagonal.exists_cthickening_subset_open hU hsubset
  refine ⟨delta, hdelta, ?_⟩
  intro J hJ J' iJ
  have hdist : dist (J, J') (J, J) ≤ delta := by
    change max (dist J J) (dist J' J) ≤ delta
    rw [dist_self, max_eq_right dist_nonneg, dist_eq_norm]
    exact iJ
  exact (lU (Metric.mem_cthickening_of_dist_le (J, J') (J, J) delta
    diagonal (mem_image_of_mem _ hJ) hdist)).2.2
theorem yiO {g0 : k5}
    (P : bTO.{u} g0) {c theta : ℝ}
    (hc : 0 < c) (lX : theta < 1)
    (apU : ∀ t ∈ Ico 0 P.agW.flow.base.lifetime, ∀ x : E,
      c / (1 - t) ≤ (P.agW.flow.connection t).aF x)
    {C : Set E} (hC : Qp C) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ t ∈ Icc 0 theta, ∀ x ∈ C,
      ∀ J : Jet,
        ‖J - aax (P.agW.flow.metric t).jd x‖ ≤ delta →
        c / (2 * (1 - t)) ≤ rH.aFc J := by
  let aX1 : ℝ × E → Jet := fun p =>
    aax (P.agW.flow.metric p.1).jd p.2
  have hsub : Icc (0 : ℝ) theta ⊆ Ico 0 P.agW.flow.base.lifetime := by
    rw [P.agW.aNY]
    exact fun _ ht => ⟨ht.1, ht.2.trans_lt lX⟩
  have hcont : Qk aX1 (Icc (0 : ℝ) theta ×ˢ C) :=
    (rH.iqV
      (uniqueDiffOn_Ico 0 P.agW.flow.base.lifetime)
      P.agW.flow.base.flow).mono (prod_mono hsub (subset_univ C))
  have hcompact : Qp (aX1 '' (Icc (0 : ℝ) theta ×ˢ C)) :=
    (isCompact_Icc.prod hC).image_of_continuousOn hcont
  obtain ⟨delta, hdelta, hbound⟩ := yiN hcompact
    (by
      rintro _ ⟨p, _hp, rfl⟩
      exact (P.agW.flow.metric p.1).akx p.2)
    (show 0 < c / 2 by positivity)
  refine ⟨delta, hdelta, ?_⟩
  intro t ht x hx J iJ
  have zL := hbound (aX1 (t, x)) (mem_image_of_mem _ ⟨ht, hx⟩) J iJ
  change |rH.aFc J -
    rH.aFc (aax
      (P.agW.flow.metric t).jd x)| < c / 2 at zL
  rw [rH.ev9 (P.agW.flow.connection t)] at zL
  have oq := apU t (hsub ht) x
  have hden : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt lX)
  have kF : c / 2 ≤ c / (2 * (1 - t)) := by
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2)
      (mul_pos (by norm_num) hden)).mpr
    nlinarith [ht.1]
  have hsplit : c / (1 - t) = 2 * (c / (2 * (1 - t))) := by
    field_simp
  linarith [(abs_lt.mp zL).1]
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
variable {F : kW.{u}} {C : l5.{u}}
  {origin c : ℝ} {U : Set C.carrier}
theorem gH2
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin 1 (Icc c 0) U)
    {x : C.carrier} (hx : x ∈ U) (hc : c ≤ 0) {B r : ℝ}
    (hB : 0 < B) (hr : 0 < r)
    (z5 : aUQ e x 0 ≤ 2 * r⁻¹ ^ 2)
    (apU : ∀ s ∈ Ioo c 0, origin + s / 1 ∉ F.lG →
      r⁻¹ ^ 2 ≤ aUQ e x s →
        |cvb e x s| ≤ B * aUQ e x s ^ 2)
    (tO : 64 * B * r⁻¹ ^ 2 * (-c) ≤ 1) :
    ∀ s ∈ Icc c 0, aUQ e x s ≤ 4 * r⁻¹ ^ 2 := by
  let f : ℝ → ℝ := fun t => aUQ e x (-t)
  let rate : ℝ → ℝ := fun t => -cvb e x (-t)
  let events : Set ℝ := (fun t : ℝ => origin - t) ⁻¹' F.lG
  have htime : Icc (origin + c) origin ⊆ F.vO := by
    apply F.aJc.out
    · simpa only [div_one] using
        e.afN (mem_image_of_mem _ (show c ∈ Icc c 0 from ⟨le_rfl, hc⟩))
    · simpa only [zero_div, add_zero] using
        e.afN (mem_image_of_mem _ (show 0 ∈ Icc c 0 from ⟨hc, le_rfl⟩))
  have hfinite : (events ∩ Ioc 0 (-c)).Finite := by
    have hf := F.chl isCompact_Icc htime
    have hinj : Function.Injective (fun t : ℝ => origin - t) := fun _ _ h => by linarith
    apply (hf.preimage hinj.injOn).subset
    intro t ht
    exact ⟨ht.1, by dsimp only [mem_Icc]; constructor <;> linarith [ht.2.1, ht.2.2]⟩
  have hcont : Qk f (Icc 0 (-c)) :=
    (pOl P ab5 e hx).comp
      continuous_neg.continuousOn (by intro t ht; constructor <;> linarith [ht.1, ht.2])
  have hderiv : ∀ t ∈ Ioo 0 (-c), t ∉ events → Qn f (rate t) t := by
    intro t ht hnot
    have hs : -t ∈ Ioo c 0 := by constructor <;> linarith [ht.1, ht.2]
    have cF2 : origin + -t / 1 ∉ F.lG := by
      simpa only [events, mem_preimage, div_one, sub_eq_add_neg] using hnot
    have h := (pOm P e hx hs cF2).comp t
      (hasDerivAt_neg t)
    simpa only [f, rate, Function.comp_def, div_one, mul_neg_one] using h
  have ivr : ∀ t ∈ Ioo 0 (-c), t ∉ events →
      r⁻¹ ^ 2 ≤ f t → rate t ≤ B * f t ^ 2 := by
    intro t ht hnot tW
    have hs : -t ∈ Ioo c 0 := by constructor <;> linarith [ht.1, ht.2]
    have cF2 : origin + -t / 1 ∉ F.lG := by
      simpa only [events, mem_preimage, div_one, sub_eq_add_neg] using hnot
    exact (neg_le_abs _).trans (apU (-t) hs cF2 tW)
  have hbound := pOn hB hr hfinite hcont hderiv
    (by simpa only [f, neg_zero] using z5) ivr tO
  intro s hs
  simpa only [f, neg_neg] using hbound (-s) (by constructor <;> linarith [hs.1, hs.2])
theorem yly
    (P : aqZ.{u}) (S : afB.{u})
    (ab5 : ai7 F)
    (e : rJ F C origin 1 (Icc c 0) U)
    {x : C.carrier} (hx : x ∈ U) (hc : c ≤ 0) {B r : ℝ}
    (hB : bcJ S ≤ B) (hr : 0 < r)
    (mo : ¬ auT F (origin + 0 / 1)
      (e.forward 0 ⟨hc, le_rfl⟩ x))
    (z5 : aUQ e x 0 ≤ 2 * r⁻¹ ^ 2)
    (ae8 : ∀ s (hs : s ∈ Ioo c 0), origin + s / 1 ∉ F.lG →
      r⁻¹ ^ 2 ≤ aUQ e x s →
        ajR F (origin + s / 1)
          (e.forward s (Ioo_subset_Icc_self hs) x) F.parameters.epsilon S.setup.C)
    (tO : 64 * B * r⁻¹ ^ 2 * (-c) ≤ 1) :
    ∀ s ∈ Icc c 0, aUQ e x s ≤ 4 * r⁻¹ ^ 2 := by
  apply gH2 P ab5 e hx hc
    ((exy S).trans_le hB) hr z5 _ tO
  intro s hs hnot tW
  have cRB : ¬ auT F (origin + s / 1)
      (e.forward s (Ioo_subset_Icc_self hs) x) := by
    intro hpos
    exact mo (iuZ e hx (Ioo_subset_Icc_self hs)
      ⟨hc, le_rfl⟩ hs.2.le hpos)
  have h := jUY S F (origin + s / 1)
    (e.forward s (Ioo_subset_Icc_self hs) x) (ae8 s hs hnot tW) cRB
  classical
  simpa only [aUQ, cvb, dif_pos (Ioo_subset_Icc_self hs)] using
    h.2.2.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M04
export PoincareMT.aaH (dA9)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (bcl)
end PoincareMT.M04
namespace PoincareMT.Proofs.wI
theorem ymo
    (P : aqZ.{u}) {K : agd}
    (p : afC K) {F : kW.{u}} {O : adG F}
    (old : apF p F O) (ab5 : ai7 F)
    {t B : ℝ} (ht : t ∈ abg O ∩ auk p.i)
    (x : (F.slice t).carrier) (mo : ¬ auT F t x)
    (hB : 1 ≤ B)
    (e : rJ F (F.slice t) t 1
      (Icc (-cTP B (p.r (Fin.last p.i))) 0)
      ((F.metric t).ball x (p.r (Fin.last p.i) / (8 * B))))
    (hbase : ∀ h y, y ∈ (F.metric t).ball x (p.r (Fin.last p.i) / (8 * B)) →
      HEq (e.forward 0 h y) y)
    (hRm : ∀ s hs y, y ∈ (F.metric t).ball x (p.r (Fin.last p.i) / (8 * B)) →
      (F.connection (t + s / 1)).iQ (e.forward s hs y) ≤
        52 * (p.r (Fin.last p.i))⁻¹ ^ 2) :
    ∃ hs : -a60 B (p.r (Fin.last p.i)) ∈
        Icc (-cTP B (p.r (Fin.last p.i))) 0,
      let A := e.forward (-a60 B (p.r (Fin.last p.i))) hs ''
        (F.metric t).ball x (bJB B (p.r (Fin.last p.i)))
      IsOpen A ∧ IsCompact (closure A) ∧
        closure A ⊆ aUP F (t + -a60 B (p.r (Fin.last p.i)) / 1) ∧
        ENNReal.ofReal (p.kappa (Fin.last p.i) *
          bJB B (p.r (Fin.last p.i)) ^ 3 / 8) ≤
          m7
            (F.metric (t + -a60 B (p.r (Fin.last p.i)) / 1)) A := by
  let r := p.r (Fin.last p.i)
  let rho := bJB B r
  have hr : 0 < r := p.r_pos _
  have jD : 0 < rho := jUL hB hr
  have l9M : rho ≤ F.parameters.epsilon := by
    rw [old.aaX]
    exact (ymp hB hr).trans (p.bd5 _)
  have adr : closure ((F.metric t).ball x rho) ⊆ (F.metric t).ball x (r / (8 * B)) := by
    have kF := M04.dA9 (F.metric t) x
      (by positivity : 0 < 2 * rho)
    rw [show 2 * rho / 2 = rho by ring] at kF
    intro y hy
    exact (kF hy).trans_le
      (ENNReal.ofReal_le_ofReal (l9N hB hr).le)
  have hsource := subset_closure.trans adr
  have hJ : Icc (-rho ^ 2) 0 ⊆ Icc (-cTP B r) 0 :=
    Icc_subset_Icc_left (neg_le_neg (ymq hB hr))
  let test := e.restrict hJ ordConnected_Icc hsource
  have z9 : ENNReal.ofReal (p.kappa (Fin.last p.i) * rho ^ 3) ≤
      m7 (F.metric t) ((F.metric t).ball x rho) := by
    apply old.asd (Fin.last p.i) (by simp) t ht (O.adn ht.1)
      x mo rho jD l9M test
    · intro h y hy
      exact hbase _ y (hsource hy)
    · intro s hs y hy
      exact (hRm s (hJ hs) y (hsource hy)).trans (ymr hB hr)
  have aqD : -a60 B r ∈ Ioc (-cTP B r) 0 :=
    ⟨neg_lt_neg (ixo hB hr),
      neg_nonpos.mpr (fYp hB hr).le⟩
  refine ⟨Ioc_subset_Icc_self aqD, ?_⟩
  apply yl6 P ab5 e (M04.bcl _ _ _) hbase
    aqD _ hRm (M04.bcl _ _ _)
    ((F.aLV t (O.adn ht.1)).of_isClosed_subset isClosed_closure
      (subset_univ _)) adr z9
  simpa only [neg_neg] using pZN hB hr
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH
variable {epsilon : ℝ} (S : b2x.{u} epsilon)
theorem b2x.iBw (hepsilon : 0 < epsilon) (n : ℕ) :
    (S.point n).2 ∈ Ioo (-(S.beta n * epsilon)⁻¹) (S.beta n * epsilon)⁻¹ := by
  apply iBy (mul_pos (S.beta_pos n) hepsilon) _ (S.bTh n)
  nlinarith [S.iBz n]
theorem b2x.p0U (hepsilon : 0 < epsilon) (n : ℕ) :
    ((S.input n).c3o (S.point n)).2 ∈
      Ioo (-(S.beta n * epsilon / 2)⁻¹) (S.beta n * epsilon / 2)⁻¹ := by
  let I := S.input n
  have hp : I.aG7.coordinate (S.point n) ∈ I.aG7.carrier := by
    rw [← I.aG7.baW]
    exact mem_image_of_mem _ ⟨mem_univ _, S.iBw hepsilon n⟩
  have ho : I.identify (I.aG7.coordinate (S.point n)) ∈ I.aNh.b9.carrier :=
    I.lYF (mem_image_of_mem I.identify hp)
  have h := (I.aNh.b9.aa3 _ ho).2
  simpa only [I.aNh.aaX, a1Y.c3o, I] using h
noncomputable def b2x.f0l (n : ℕ) : ℝ :=
  (S.time n + (S.input n).aBI) / (S.input n).aNh.b9.scale ^ 2
theorem b2x.yqr (n : ℕ) :
    S.f0l n ∈ Ioc (-1 : ℝ) 0 := by
  have hr : 0 < (S.input n).aNh.b9.scale ^ 2 := by
    linarith [S.gKv n]
  constructor
  · apply (lt_div_iff₀ hr).mpr
    nlinarith [(S.agF n).1, S.gKv n, (S.input n).dqI]
  · apply div_nonpos_of_nonpos_of_nonneg _ hr.le
    linarith [S.iBx n]
theorem b2x.p0T (n : ℕ) :
    -(S.input n).aBI + S.f0l n *
      (S.input n).aNh.b9.scale ^ 2 = S.time n := by
  have hr : (S.input n).aNh.b9.scale ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt (S.input n).aNh.b9.iO)
  dsimp only [b2x.f0l]
  rw [div_mul_cancel₀ _ hr]
  ring
theorem b2x.jYX (hepsilon : 0 < epsilon)
    (tau : ℕ → ℝ) (kB : ∀ n, tau n ∈ Ioc (-1 : ℝ) 0) :
    aSW (fun n p => (S.input n).dd9 (S.point n) (tau n) p -
      apG (tau n) p) (fun _ => 0) atTop := by
  have he (n : ℕ) : 0 < S.beta n * epsilon / 2 :=
    div_pos (mul_pos (S.beta_pos n) hepsilon) (by norm_num)
  have he0 : Tendsto (fun n => S.beta n * epsilon / 2) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div] using
      (S.gKu.mul_const epsilon).div_const (2 : ℝ)
  apply maz he he0 (fun n => ⟨(kB n).1.le, (kB n).2⟩)
    (fun n => ?_) (S.p0U hepsilon)
  obtain ⟨hs, bound, hbound, qO⟩ := (S.input n).aNh.comparison
  exact ⟨hs _ (kB n), bound, hbound, qO _ (kB n)⟩
theorem b2x.p0R (hepsilon : 0 < epsilon) :
    a9m (fun n => (S.input n).dd9 (S.point n) 0)
      (fun _ => 0) (apG 0) 0 atTop := by
  have yJ := S.jYX hepsilon (fun _ => 0)
    (fun _ => by norm_num)
  have oq : a9m (fun _ : ℕ => apG 0)
      (fun _ => 0) (apG 0) 0 atTop := fun _ => tendsto_const_nhds
  apply oq.p0P yJ (fun n => ?_)
    (fun _ => (b2f 0).contDiffAt)
  apply ((S.input n).p0F (S.point n) 0).smooth.contDiffAt
  apply (bjo _ _).mem_nhds
  apply bmU
  simpa only [(S.input n).aNh.aaX] using S.p0U hepsilon n
end PoincareMT.M45
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance : Qi (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qo ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance : Qi (afh 3) := Prod.normedAddCommGroup
noncomputable local instance : Qo ℝ (afh 3) := Prod.normedSpace
theorem yqw {epsilon beta : ℝ}
    (I : a1Y.{u} epsilon beta)
    (hpos : 0 < beta * epsilon) (cQ : beta * epsilon < 1 / 2)
    (z : e8)
    (hz : z.2 ∈ Ioo (-(beta * epsilon)⁻¹) (beta * epsilon)⁻¹) (t : ℝ) :
    aFc (aax
      (amj
        (oP (I.aWE.metric t) I.aG7.coordinate) z.1 z.2) 0) =
      (I.aWE.connection t).aF (I.aG7.coordinate z) := by
  let N := I.c2T hpos cQ
  let A := I.dFN z
  let U := aL0 N z.2
  have hU : IsOpen U := bjo N z.2
  have hx : (0 : E) ∈ U := bmU N hz
  have hA : Qb (𝓡 3) (𝓡 3) ∞ A U :=
    fun p hp => (a9g N z.1 z.2 hp).contMDiffWithinAt
  have hi (p : E) (hp : p ∈ U) : (mfderiv (𝓡 3) (𝓡 3) A p).IsInvertible :=
    chv N z.1 z.2 hp
  have hcoeff := eventually_of_mem (hU.mem_nhds hx)
    (fun p hp => I.iBu hpos cQ z t hp)
  have h := fUN
    (I.aWE.metric t) (I.aWE.connection t) hU hA hi hx
  rw [(maC hcoeff).self_of_nhds] at h
  simpa only [A, a1Y.dFN, Function.comp_apply,
    dTs] using h
theorem b2x.maB {epsilon d : ℝ}
    (S : b2x.{u} epsilon) (hepsilon : 0 < epsilon)
    (hd : Tendsto (fun n => (S.input n).aBI) atTop (𝓝 d))
    (z : ℕ → e8)
    (hz : ∀ n, (z n).2 ∈ Ioo (-(S.beta n * epsilon)⁻¹) (S.beta n * epsilon)⁻¹) :
    a9m
      (fun n => amj
        (oP ((S.input n).aWE.metric (-(S.input n).aBI))
          (S.input n).aG7.coordinate) (z n).1 (z n).2)
      (fun _ => 0) (apG (-d)) 0 atTop := by
  have he (n : ℕ) : 0 < S.beta n * epsilon := mul_pos (S.beta_pos n) hepsilon
  have he0 : Tendsto (fun n => S.beta n * epsilon) atTop (𝓝 0) := by
    simpa only [zero_mul] using S.gKu.mul_const epsilon
  have htime (n : ℕ) : -(S.input n).aBI ∈ Icc (-1 : ℝ) 0 :=
    ⟨neg_le_neg (S.fo2 n).le, neg_nonpos.mpr (S.input n).dqI.le⟩
  have hB (n : ℕ) : acF (S.beta n * epsilon) (-(S.input n).aBI)
      (oP ((S.input n).aWE.metric (-(S.input n).aBI))
        (S.input n).aG7.coordinate) := by
    obtain ⟨hs, bound, hbound, qO⟩ := (S.input n).fXS
    have ht : -(S.input n).aBI ∈ Icc (-(S.input n).aBI) (0 : ℝ) :=
      ⟨le_rfl, neg_nonpos.mpr (S.input n).dqI.le⟩
    exact ⟨hs _ ht, bound, hbound, qO _ ht⟩
  have yJ := maz he he0 htime hB hz
  have oq : a9m (fun n => apG
      (-(S.input n).aBI)) (fun _ => 0) (apG (-d)) 0 atTop :=
    fun m => (ypA m 0).continuousAt.tendsto.comp hd.neg
  exact oq.p0P yJ
    (fun n => gFb (hB n) (z n) (hz n))
    (fun n => (b2f _).contDiffAt)
theorem b2x.p0S {epsilon d : ℝ}
    (S : b2x.{u} epsilon) (hepsilon : 0 < epsilon) (hd0 : 0 ≤ d)
    (hd : Tendsto (fun n => (S.input n).aBI) atTop (𝓝 d)) :
    Tendsto (fun n => (S.input n).aNh.b9.scale ^ 2) atTop (𝓝 (1 + d)) := by
  classical
  choose q hq using fun n => (S.input n).aG7.brd
  let z : ℕ → e8 := fun n => (q n, 0)
  have he (n : ℕ) : 0 < S.beta n * epsilon := mul_pos (S.beta_pos n) hepsilon
  have hz (n : ℕ) : (z n).2 ∈ Ioo (-(S.beta n * epsilon)⁻¹) (S.beta n * epsilon)⁻¹ :=
    ⟨neg_lt_zero.mpr (inv_pos.mpr (he n)), inv_pos.mpr (he n)⟩
  let A := fun n => amj
    (oP ((S.input n).aWE.metric (-(S.input n).aBI))
      (S.input n).aG7.coordinate) (z n).1 (z n).2
  have hA := S.maB hepsilon hd z hz
  have hAs (n : ℕ) : ContDiffAt ℝ ∞ (A n) 0 := by
    have hp := he n
    let N := (S.input n).c2T hp (S.eWn n)
    have hx := bmU N (hz n)
    have h := ((S.input n).aWE.metric
      (-(S.input n).aBI)).aii
        (a9g N (q n) 0 hx)
    apply h.congr_of_eventuallyEq
    filter_upwards [(bjo N 0).mem_nhds hx] with p hp
    exact ((S.input n).iBu
      (he n) (S.eWn n) (z n) (-(S.input n).aBI) hp).symm
  have oq := (b2f (-d)).contDiffAt (x := (0 : E))
  have hd1 : -d < 1 := by linarith
  have hscalar := (ctD (n := 3)
    (J := aax (apG (-d)) 0)
    (fo1 hd1 0)).continuousAt.tendsto.comp
      ((hA.aax hAs oq).values)
  have yA (n : ℕ) := yqw (S.input n) (he n)
    (S.eWn n) (z n) (hz n) (-(S.input n).aBI)
  have dxb : Tendsto
      (fun n => ((S.input n).aWE.connection
        (-(S.input n).aBI)).aF (S.input n).center)
      atTop (𝓝 ((1 + d)⁻¹)) := by
    simpa only [Function.comp_def, yA, z, hq, mao hd1,
      sub_neg_eq_add] using hscalar
  have hnonzero : (1 + d)⁻¹ ≠ (0 : ℝ) := inv_ne_zero (by linarith)
  have hr := dxb.inv₀ hnonzero
  simpa only [a1Y.jYY, inv_inv] using hr
end PoincareMT.M45
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD.bGf
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qd (aCD k)] [∀ k, Qf cZ (aCD k)]
  [∀ k, Qg (𝓡 3) ∞ (aCD k)]
  {A : brk aEB aCD}
  (G : bGf A) (aVS : aO aEB)
theorem lP6 (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) (x v : cZ) :
    Real.exp (-6 * A.apC 0 * t) * aEB.inner x v v ≤
        (G.adP aVS P t).inner x v v ∧
      (G.adP aVS P t).inner x v v ≤
        Real.exp (6 * A.apC 0 * t) * aEB.inner x v v := by
  by_cases hzero : t = 0
  · subst t
    simp [G.isW]
  · have htpos : t ∈ Ioo 0 A.time := ⟨lt_of_le_of_ne ht.1 (Ne.symm hzero), ht.2⟩
    have heq := congrArg (fun B => B x v v) (G.ebN aVS P t)
    dsimp only at heq
    rw [G.ebL htpos] at heq
    change (G.adP aVS P t).inner x v v = G.coefficients (t, x) v v at heq
    rw [heq]
    exact G.dqc P htpos x v
theorem lP7 (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) (x v : cZ) :
    aEB.cV x v ≤
      Real.exp (3 * A.apC 0 * t) * (G.adP aVS P t).cV x v := by
  have h := mul_le_mul_of_nonneg_left (G.lP6 aVS P ht x v).1
    (Real.exp_nonneg (6 * A.apC 0 * t))
  have hcancel : Real.exp (6 * A.apC 0 * t) *
      Real.exp (-6 * A.apC 0 * t) = 1 := by
    rw [← Real.exp_add, show 6 * A.apC 0 * t +
      -6 * A.apC 0 * t = 0 by ring, Real.exp_zero]
  have d7 : aEB.inner x v v ≤ Real.exp (6 * A.apC 0 * t) *
      (G.adP aVS P t).inner x v v := by
    simpa only [← mul_assoc, hcancel, one_mul] using h
  have hexp : Real.exp (6 * A.apC 0 * t) =
      Real.exp (3 * A.apC 0 * t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have yT := Real.sqrt_le_sqrt d7
  rw [hexp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)] at yT
  exact yT
theorem lP8 (P : kD.{0})
    (hcomplete : mC aEB)
    {t : ℝ} (ht : t ∈ Ico 0 A.time) : mC ((G.cB0 aVS P).metric t) := by
  exact RiemannianMetric.jPT
    aEB (G.adP aVS P t) 0 hcomplete (Real.exp_pos _)
    (G.lP7 aVS P ht)
end PoincareMT.nD.bGf
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD.byP
variable {g0 : k5} {F : ao0 g0} {S : ℝ}
  (L : byP F S) (P : kD.{0})
  (E0 : aHV g0) {B : ℝ} (hS : 0 < S) (hSF : S ≤ F.lifetime) (hB : 0 < B)
  (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
    (F.flow.connection t).iQ x ≤ B)
theorem w0K
    {K : Set cZ} (hK : Qp K) :
    ∃ a : ℝ, 0 < a ∧ ∀ R : ℝ, ∀ x ∈ K,
      ∀ f : cZ → cZ,
      (∀ u v : Qc (𝓡 3) x, g0.metric.inner x u v =
        g0.metric.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x u)
          (mfderiv (𝓡 3) (𝓡 3) f x v)) →
      ∀ v : cZ, a * ‖v‖ ^ 2 ≤
        (dc1 g0.s9 (L.metric P E0 hS hSF hB kL) R).c7
          f x v v := by
  obtain ⟨a, _b, ha, _hb, yP⟩ :=
    L.w0L P E0 hS hSF hB kL hK
  obtain ⟨a0, ha0, z5⟩ := b4G hK
    (fun x _ => (g0.metric.afL x).continuousAt.continuousWithinAt)
    (fun x _ v hv => g0.metric.pos x v hv)
  refine ⟨min a a0, lt_min ha ha0, fun R x hx f hf v => ?_⟩
  have hleft := (mul_le_mul_of_nonneg_right (min_le_left a a0) (sq_nonneg ‖v‖)).trans
    (yP x hx f hf v).1
  have hright : min a a0 * ‖v‖ ^ 2 ≤ g0.metric.c7 f x v v := by
    change min a a0 * ‖v‖ ^ 2 ≤ g0.metric.inner (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x v)
    rw [← hf v v]
    exact (mul_le_mul_of_nonneg_right (min_le_right a a0) (sq_nonneg ‖v‖)).trans
      (z5 x hx v)
  let r := dc0 g0.s9 R (f x)
  have hr := puN g0.s9 R (f x)
  have hsum := add_le_add
    (mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left hright hr.1)
  change min a a0 * ‖v‖ ^ 2 ≤
    (1 - r) * (L.metric P E0 hS hSF hB kL).c7 f x v v +
      r * g0.metric.c7 f x v v
  nlinarith only [hsum]
set_option synthInstance.maxHeartbeats 400000 in
theorem w0M
    {K : Set cZ} (hK : Qp K) (m : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ j ≤ m, ∀ R : ℝ,
      ∀ {U : Set cZ}, IsOpen U →
      ∀ {f : cZ → cZ}, Qb (𝓡 3) (𝓡 3) ∞ f U →
      (∀ x ∈ U, (mfderiv (𝓡 3) (𝓡 3) f x).IsInvertible) →
      (∀ x ∈ U, ∀ u v : Qc (𝓡 3) x, g0.metric.inner x u v =
        g0.metric.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x u)
          (mfderiv (𝓡 3) (𝓡 3) f x v)) →
      ∀ q : ℝ, (∀ x ∈ U, ax0 g0.s9 (f x) =
        ax0 g0.s9 x + q) →
      ∀ x ∈ K, x ∈ U → ‖iteratedFDeriv ℝ j
        ((dc1 g0.s9 (L.metric P E0 hS hSF hB kL) R).c7
          f) x‖ ≤ G := by
  obtain ⟨G, hG, d7⟩ :=
    L.w0N P E0 hS hSF hB kL hK m
  have hρ : Qt ℝ ∞ (ax0 g0.s9) :=
    contMDiff_iff_contDiff.mp (dpU g0.s9)
  obtain ⟨A, hA, ewB⟩ := Real.smoothTransition.wYX hρ hK m
  let C (j : ℕ) := 2 * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A * G
  have hC (j : ℕ) : 0 ≤ C j := by
    dsimp [C]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      mul_nonneg          (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hA))
        (zero_le_one.trans hG))
  let H := max 1 (∑ j ∈ Finset.range (m + 1), C j)
  have hH (j : ℕ) (hj : j ≤ m) : C j ≤ H :=
    (Finset.single_le_sum (fun i _ => hC i) (by simpa using hj)).trans (le_max_right _ _)
  refine ⟨H, le_max_left _ _, ?_⟩
  intro j hj R U hU f hf hinv evI q ju x hx hxU
  let h := L.metric P E0 hS hSF hB kL
  let θ := fun y => dc0 g0.s9 R (f y)
  have hθ : Qj ℝ ∞ θ U :=
    (lOT g0.s9 R).comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.mp hf)
  have hcf : Qj ℝ ∞ (h.c7 f) U := fun y hy =>
    (h.aii (hf.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  have hcg : Qj ℝ ∞ (g0.metric.c7 f) U := fun y hy =>
    (g0.metric.aii (hf.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  have eqA : θ =ᶠ[𝓝 x] fun y =>
      Real.smoothTransition (ax0 g0.s9 y + (q - R)) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    dsimp [θ, dc0]
    rw [ju y hy]
    congr 1
    ring
  have w0O : (fun y => 1 - θ y) =ᶠ[𝓝 x] fun y =>
      1 - Real.smoothTransition (ax0 g0.s9 y + (q - R)) :=
    eqA.fun_comp (fun r : ℝ => 1 - r)
  have hzero : (L.fl9 P E0 hS hSF hB kL).metric 0 = g0.metric := by
    change L.dqd P E0 hS hSF hB kL 0 = _
    rw [L.isY P E0 hS hSF hB kL hS, F.aPW]
  have yP : (L.fl9 P E0 hS hSF hB kL).metric S = h :=
    L.pwH P E0 hS hSF hB kL
  have hfg (k : ℕ) (hk : k ≤ j) : ‖iteratedFDeriv ℝ k (h.c7 f) x‖ ≤ G := by
    rw [← yP]
    exact d7 k (hk.trans hj) hU hf hinv evI S ⟨hS.le, le_rfl⟩ x hx hxU
  have hgg (k : ℕ) (hk : k ≤ j) :
      ‖iteratedFDeriv ℝ k (g0.metric.c7 f) x‖ ≤ G := by
    rw [← hzero]
    exact d7 k (hk.trans hj) hU hf hinv evI 0 ⟨le_rfl, hS.le⟩ x hx hxU
  have hbound := wYH hU hθ hcf hcg hxU j
    (zero_le_one.trans hA)
    (fun k hk => by
      rw [(eqA.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
      exact (ewB k (hk.trans hj) (q - R) x hx).1)
    (fun k hk => by
      rw [(w0O.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
      exact (ewB k (hk.trans hj) (q - R) x hx).2) hfg hgg
  have heq : (dc1 g0.s9 h R).c7 f =
      fun y => (1 - θ y) • h.c7 f y +
        θ y • g0.metric.c7 f y :=
    funext (wUl g0.s9 h R f)
  rw [heq]
  exact hbound.trans (hH j hj)
theorem wZ7 (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ,
      ∀ D : aO (dc1 g0.s9
        (L.metric P E0 hS hSF hB kL) R),
      ∀ x : cZ, D.aah m x ≤ C := by
  let e := g0.s9
  let K := dUh e 3 ∪ isp e
  have hK : Qp K :=
    (jP2 e (by norm_num : (0 : ℝ) ≤ 3)).union
      (lOZ e)
  obtain ⟨a, ha, hell⟩ := L.w0K P E0 hS hSF hB kL hK
  obtain ⟨G, _hG, qO⟩ :=
    L.w0M P E0 hS hSF hB kL hK (2 + m)
  obtain ⟨C, hC, hbound⟩ := prY 3 m ha G
  refine ⟨C, hC, fun R D x => ?_⟩
  by_cases hx : x ∈ dUh e 3
  · have he : Qb (𝓡 3) (𝓡 3) ∞ (id : cZ → cZ) univ :=
      contMDiff_id.contMDiffOn
    have hi (y : cZ) (_hy : y ∈ (univ : Set cZ)) :
        (mfderiv (𝓡 3) (𝓡 3) (id : cZ → cZ) y).IsInvertible := by
      rw [mfderiv_id]
      exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
    have hm (y : cZ) (_hy : y ∈ (univ : Set cZ))
        (u v : Qc (𝓡 3) y) : g0.metric.inner y u v =
        g0.metric.inner (id y) (mfderiv (𝓡 3) (𝓡 3) id y u)
          (mfderiv (𝓡 3) (𝓡 3) id y v) := by
      rw [mfderiv_id]
      rfl
    apply hbound D isOpen_univ he hi (mem_univ x)
    · intro j hj
      exact qO j hj R isOpen_univ he hi hm 0 (fun y _ => by simp)
        x (Or.inl hx) (mem_univ x)
    · exact hell R x (Or.inl hx) id (hm x (mem_univ x))
  · have htail : x ∈ e.coordinate '' (univ ×ˢ Ioi (3 : ℝ)) := not_not.mp hx
    obtain ⟨z, hz, rfl⟩ := htail
    obtain ⟨y, hy, a0u⟩ := lO3 e z
    have hyU := lO0 e hy
    have he := lO1 e hz.2.le
    have hi := fun y hy => pu3 e hz.2.le (x := y) hy
    have hm := fun y hy u v => jP0 e hz.2.le (x := y) hy u v
    have hh (y : cZ) (hy : y ∈ aoG e) :
        ax0 e (amH e (z.2 - 4) y) =
          ax0 e y + (z.2 - 4) := by
      linarith [lO2 e hz.2.le hy]
    rw [← a0u]
    apply hbound D (aj6 e) he hi hyU
    · intro j hj
      exact qO j hj R (aj6 e) he hi hm (z.2 - 4) hh
        y (Or.inr hy) hyU
    · exact hell R y (Or.inr hy) _ (hm y hyU)
end PoincareMT.nD.byP
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bGf
open aaI aaI.Bootstrap
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qd (aCD k)] [∀ k, Qf cZ (aCD k)]
  [∀ k, Qg (𝓡 3) ∞ (aCD k)]
  {A : brk aEB aCD}
  (G : bGf A) (aVS : aO aEB)
theorem lQP (m : ℕ) {t : ℝ} (ht : t ∈ Ico 0 A.time)
    (x : cZ) :
    Tendsto (fun k => iteratedFDeriv ℝ m (A.coefficients (G.subsequence k) t) x)
      atTop (𝓝 (G.dc8 m (t, x))) := by
  by_cases hzero : t = 0
  · subst t
    rw [G.fV6]
    apply tendsto_const_nhds.congr'
    filter_upwards [G.strictMono.tendsto_atTop.eventually
      (A.ewA _ (isCompact_singleton (x := x)))] with k hk
    exact (A.fV1 (G.subsequence k) m (hk (mem_singleton x))).symm
  · have htpos : t ∈ Ioo 0 A.time := ⟨lt_of_le_of_ne ht.1 (Ne.symm hzero), ht.2⟩
    rw [G.eUb m htpos]
    exact G.fVX m htpos x
set_option synthInstance.maxHeartbeats 400000 in
theorem lQQ (m : ℕ) {t : ℝ} (ht : t ∈ Ico 0 A.time)
    (x : cZ) :
    Tendsto (fun k => ah6 m
      (fun p : ℝ × cZ => A.coefficients (G.subsequence k) p.1 p.2) (t, x))
      atTop (𝓝 (ah6 m G.aHv (t, x))) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact G.lQP j ht x
set_option synthInstance.maxHeartbeats 400000 in
theorem lQm (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) (x : cZ) :
    Tendsto (fun k => aax (A.coefficients (G.subsequence k) t) x) atTop
      (𝓝 (aax (G.adP aVS P t).jd x)) := by
  have h := (aEy 3).continuous.tendsto
    (ah6 2 G.aHv (t, x)) |>.comp
      (G.lQQ 2 ht x)
  simpa only [Function.comp_def, aRi,
    G.ebN aVS P t] using h
end PoincareMT.nD.bGf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bAX
open aaI aaI.Bootstrap
variable {g0 : k5} {A : brj g0}
  (G : bAX A)
set_option synthInstance.maxHeartbeats 400000 in
theorem lQn (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) (x u v : cZ) :
    HasDerivWithinAt (fun s => (G.adP P s).inner x u v)
      (-2 * (G.dED P t).e4 x u v) (Ico 0 A.time) t := by
  have h := ((G.lP5 P ht x).clm_apply
    (hasDerivWithinAt_const t (Ico 0 A.time) u)).clm_apply
      (hasDerivWithinAt_const t (Ico 0 A.time) v)
  have hop : a0J 3 (ah6 2 G.aHv (t, x)) u v =
      -2 * (G.dED P t).e4 x u v := by
    rw [a0J, Function.comp_apply, aRi,
      ← G.ebN P t]
    exact jPw (G.dED P t) x u v
  have d6f : (fun s => (G.adP P s).inner x u v) =
      (fun s => G.aHv (s, x) u v) :=
    funext (fun s => congrArg (fun B => B x u v) (G.ebN P s))
  rw [d6f]
  simpa only [map_zero, add_zero, zero_add, hop] using h
noncomputable def cB0 (P : kD.{0}) :
    bY 3 cZ (Ico 0 A.time) where
  metric := G.adP P
  connection := G.dED P
  interval := ordConnected_Ico
  nontrivial := ⟨0, ⟨le_rfl, A.af7⟩, A.time / 2,
    ⟨(half_pos A.af7).le, half_lt_self A.af7⟩, (half_pos A.af7).ne⟩
  smooth := G.lQo P
  equation t ht x u v := G.lQn P (t := t) ht x u v
theorem lQi (P : kD.{0}) :
    (G.cB0 P).metric 0 = g0.metric := G.isW P
theorem lQj (P : kD.{0}) :
    HEq ((G.cB0 P).connection 0) g0.connection := G.lQp P
end PoincareMT.nD.bAX
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
theorem wQl
    {n dH dA dS : ℕ}
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (V n)) (hU : IsOpen U) (hNE : Nonempty U),
      letI := hNE
      letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J')
        (R R' : ℝ → U → FS n),
        (∀ t x u v w, R t x u v w = (F.connection t).curvature x u v w) →
        (∀ t x u v w, R' t x u v w = (F'.connection t).curvature x u v w) →
        ∀ (t : ℝ), t ∈ interior J → t ∈ interior J' → ∀ p x : U,
          let B0 := (F.metric t).c7 (extChartAt (𝓡 n) p).symm
          let B1 := (F'.metric t).c7 (extChartAt (𝓡 n) p).symm
          let H := B0 (x : V n) - B1 (x : V n)
          let A : ℝ → FA n := fun s => CovariantDerivative.difference
            (F.connection s).connection (F'.connection s).connection x
          let S := fun y => R t ((extChartAt (𝓡 n) p).symm y) -
            R' t ((extChartAt (𝓡 n) p).symm y)
          (∀ j ≤ 3, ‖iteratedFDeriv ℝ j B0 (x : V n)‖ ≤ M) →
          (∀ j ≤ 3, ‖iteratedFDeriv ℝ j B1 (x : V n)‖ ≤ M) →
          (∀ v, a * ‖v‖ ^ 2 ≤ B0 (x : V n) v v) →
          (∀ v, a * ‖v‖ ^ 2 ≤ B1 (x : V n) v v) →
          ∀ ε : ℝ, 0 < ε →
            (∑ alpha : Fin dA, 2 * qA (A t) alpha *
              deriv (fun s => qA (A s) alpha) t) ≤
              ε * (∑ beta : Fin dS × Fin n,
                (fderiv ℝ (fun y => qS (S y) beta.1) (x : V n)
                  (EuclideanSpace.single beta.2 1)) ^ 2) +
                (C / ε + C) * ((∑ j, qH H j ^ 2) +
                  (∑ j, qA (A t) j ^ 2) + (∑ j, qS (S (x : V n)) j ^ 2)) := by
  obtain ⟨C, hC, hbound⟩ := wQV qH qA qS ha M
  refine ⟨C, hC, ?_⟩
  intro U hU hNE
  let := hNE
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J J' F F' R R' hR hR' t ht ht' p x B0 B1 H A S hj0 hj1 he0 he1 ε hε
  let R0 := fun y => R t ((extChartAt (𝓡 n) p).symm y)
  let R1 := fun y => R' t ((extChartAt (𝓡 n) p).symm y)
  have hc : ContDiffOn ℝ ∞ (fun y : V n => (t, y)) U :=
    contDiffOn_const.prodMk contDiffOn_id
  have hs0 : ContDiffOn ℝ ∞ R0 U :=
    (gFA U hU qS F R hR p).comp hc
      (fun _ hy => ⟨interior_subset ht, hy⟩)
  have hs1 : ContDiffOn ℝ ∞ R1 U :=
    (gFA U hU qS F' R' hR' p).comp hc
      (fun _ hy => ⟨interior_subset ht', hy⟩)
  have hd0 := (hs0.differentiableOn (by simp) (x : V n) x.property).differentiableAt
    (hU.mem_nhds x.property)
  have hd1 := (hs1.differentiableOn (by simp) (x : V n) x.property).differentiableAt
    (hU.mem_nhds x.property)
  have hr0 := fun y (_hy : y ∈ U) => jPk U hU F R hR p t y
  have hr1 := fun y (_hy : y ∈ U) => jPk U hU F' R' hR' p t y
  dsimp only [A]
  simp_rw [wQW U hU qA qS
    F F' ht ht' p x R0 R1 hr0 hr1 hd0 hd1]
  exact hbound U hU hNE (F.metric t) (F.connection t) (F'.metric t) (F'.connection t)
    p (x : V n) x.property hj0 hj1 he0 he1
    (fun beta => fderiv ℝ (fun y => qS (S y) beta.1) (x : V n)
      (EuclideanSpace.single beta.2 1)) H (A t) (S (x : V n)) ε hε
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem wQC
    {n dH dA dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {φ : V n → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) {a : ℝ} (ha : 0 < a) (M : ℝ) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {J J' : Set ℝ}
      (F : bY n U J) (F' : bY n U J') (p : U) {t : ℝ}, t ∈ J ∩ J' →
      let B0 := (F.metric t).c7 (extChartAt (𝓡 n) p).symm
      let B1 := (F'.metric t).c7 (extChartAt (𝓡 n) p).symm
      (∀ x ∈ tsupport φ, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j B0 x‖ ≤ M) →
      (∀ x ∈ tsupport φ, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j B1 x‖ ≤ M) →
      (∀ x ∈ tsupport φ, ∀ v, a * ‖v‖ ^ 2 ≤ B0 x v v) →
      (∀ x ∈ tsupport φ, ∀ v, a * ‖v‖ ^ 2 ≤ B1 x v v) →
      cJE U hU qH qA qS φ F F' p t ≤ B := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  obtain ⟨D, hD, hbound⟩ := wQX qH qA qS ha M
  have hwc : HasCompactSupport (fun x => φ x ^ 2) :=
    hφc.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  have hwi : Integrable (fun x : V n => φ x ^ 2) (volume : Measure (V n)) :=
    (hφ.pow 2).integrable_of_hasCompactSupport hwc
  refine ⟨(∫ x : V n, φ x ^ 2) * D, mul_nonneg (integral_nonneg (fun x => sq_nonneg _)) hD, ?_⟩
  intro J J' F F' p t ht B0 B1 hj0 hj1 he0 he1
  have hi := lNL U hU qH qA qS
    hφ hφc hφU F F' p ht
  have hp (x : V n) : φ x ^ 2 * bP1 U hU qH qA qS F F' p t x ≤
      φ x ^ 2 * D := by
    by_cases hx : x ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_left
        (hbound U hU inferInstance (F.metric t) (F.connection t) (F'.metric t)
          (F'.connection t) p x (hφU hx) (hj0 x hx) (hj1 x hx) (he0 x hx) (he1 x hx))
        (sq_nonneg _)
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0),
        zero_mul, le_refl]
  exact (integral_mono hi (hwi.mul_const D) hp).trans_eq (integral_mul_const _ _)
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem ptf
    {n dH dA dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {φ : V n → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') (p : U)
      {t : ℝ}, t ∈ J ∩ J' → cJE U hU qH qA qS φ F F' p t = 0 →
      ∀ x : U, φ x ≠ 0 → (F.metric t).inner x = (F'.metric t).inner x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  intro J J' F F' p t ht hzero x hx
  let r := (extChartAt (𝓡 n) p).symm
  let H : V n → FH n := fun y => (F.metric t).inner (r y) - (F'.metric t).inner (r y)
  let A : V n → FA n := fun y => CovariantDerivative.difference
    (F.connection t).connection (F'.connection t).connection (r y)
  let S : V n → FS n := fun y => bcE (F.connection t) (r y) -
    bcE (F'.connection t) (r y)
  let EH := ∑ i, ∫ y, (φ y * qH (H y) i) ^ 2
  let EA := ∑ i, ∫ y, (φ y * qA (A y) i) ^ 2
  let ES := ∑ i, ∫ y, (φ y * qS (S y) i) ^ 2
  have hsum : cJE U hU qH qA qS φ F F' p t = EH + EA + ES :=
    irO U hU qH qA qS hφ hφc hφU F F' p ht
  have hEH : 0 ≤ EH := Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
  have hEA : 0 ≤ EA := Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
  have hES : 0 ≤ ES := Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
  have a92 : EH = 0 := by linarith only [hsum, hzero, hEH, hEA, hES]
  obtain ⟨hsH, _hsA, _hsS⟩ := fVj U hU
    qH qA qS F F' (fun s y => bcE (F.connection s) y)
    (fun s y => bcE (F'.connection s) y)
    (fun s y u v w => cuT (F.connection s) y u v w)
    (fun s y u v w => cuT (F'.connection s) y u v w) p
  have hcH : ContinuousOn (fun y => qH (H y)) U := by
    intro y hy
    exact (hsH.continuousOn (t, y) ⟨ht, hy⟩).comp
      (continuous_const.prodMk continuous_id).continuousWithinAt (fun _ hz => ⟨ht, hz⟩)
  have hv := (ptg hU hcH hφ hφc hφU).mp a92 x hx
  have hH : H x = 0 := qH.injective (hv.trans (map_zero qH).symm)
  have hi := sub_eq_zero.mp hH
  change (F.metric t).inner (r x) = (F'.metric t).inner (r x) at hi
  dsimp only [r] at hi
  rw [show (extChartAt (𝓡 n) p).symm (x : V n) = x from
    flO hU p x] at hi
  exact hi
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem wQP
    {n dH dA dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {φ : V n → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    letI : MeasurableSpace (V n) := borel _
    letI : BorelSpace (V n) := ⟨rfl⟩
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') (p : U)
      {t : ℝ}, t ∈ J ∩ J' → ∀ H : V n → FH n,
      (∀ x : U, H x = (F.metric t).inner x - (F'.metric t).inner x) →
      (∑ i, ∫ x, (φ x * qH (H x) i) ^ 2) ≤
        cJE U hU qH qA qS φ F F' p t := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  intro J J' F F' p t ht H hH
  let r := (extChartAt (𝓡 n) p).symm
  let G : V n → FH n := fun x => (F.metric t).inner (r x) - (F'.metric t).inner (r x)
  let A : V n → FA n := fun x => CovariantDerivative.difference
    (F.connection t).connection (F'.connection t).connection (r x)
  let S : V n → FS n := fun x => bcE (F.connection t) (r x) -
    bcE (F'.connection t) (r x)
  let EA := ∑ i, ∫ x, (φ x * qA (A x) i) ^ 2
  let ES := ∑ i, ∫ x, (φ x * qS (S x) i) ^ 2
  have hsum : cJE U hU qH qA qS φ F F' p t =
      (∑ i, ∫ x, (φ x * qH (G x) i) ^ 2) + EA + ES :=
    irO U hU qH qA qS hφ hφc hφU F F' p ht
  have d7 : (∑ i, ∫ x, (φ x * qH (H x) i) ^ 2) =
      ∑ i, ∫ x, (φ x * qH (G x) i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _hi
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    change (φ x * qH (H x) i) ^ 2 = (φ x * qH (G x) i) ^ 2
    by_cases hx : φ x = 0
    · simp only [hx, zero_mul]
    have hxU : x ∈ U := hφU (subset_tsupport φ hx)
    have heq : H x = G x := by
      rw [hH ⟨x, hxU⟩]
      dsimp only [G, r]
      rw [show (extChartAt (𝓡 n) p).symm x = ⟨x, hxU⟩ from
        flO hU p ⟨x, hxU⟩]
    rw [heq]
  have hEA : 0 ≤ EA := Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
  have hES : 0 ≤ ES := Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
  rw [d7, hsum]
  linarith only [hEA, hES]
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
universe u
theorem wQK
    {n dH dA dS : ℕ} {M : Type u} [Qd M]
    [Qf (V n) M] [Qg (𝓡 n) ∞ M]
    (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
    {g g' : RiemannianMetric n M} (h : g = g')
    (D : aO g) (D' : aO g') (x : M) :
    b6O qH qA qS D D' x = 0 := by
  subst g'
  have hR : bcE D x = bcE D' x := by
    ext u v w
    exact (cuT D x u v w).trans
      ((D.jkG D' x u v w).trans (cuT D' x u v w).symm)
  simp only [b6O, sub_self, Proofs.M03.lyD,
    hR, map_zero, PiLp.zero_apply, sq, zero_mul, Finset.sum_const_zero, add_zero]
theorem lNK
    {n dH dA dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) (φ : V n → ℝ) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') (p : U) (t : ℝ),
      F.metric t = F'.metric t → cJE U hU qH qA qS φ F F' p t = 0 := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  intro J J' F F' p t h
  change (∫ x : V n, φ x ^ 2 * bP1 U hU qH qA qS F F' p t x) = 0
  apply integral_eq_zero_of_ae
  exact Filter.Eventually.of_forall (fun x => by
    change φ x ^ 2 * b6O qH qA qS
      (F.connection t) (F'.connection t) ((extChartAt (𝓡 n) p).symm x) = 0
    rw [wQK
      qH qA qS h (F.connection t) (F'.connection t), mul_zero])
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qd L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qf (Qa ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qg (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
variable {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [T3Space M] [Qq M] [Qu M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
variable (p : ℕ → (aza (I := I) (F := F) R).point)
  (hp : ∀ k, 0 < (aza (I := I) (F := F) R).scalar (p k))
  (hd : Tendsto (fun k => (aza (I := I) (F := F) R).scalar (p k)) atTop atTop)
  {J : Set ℝ} (C : ab9
    (bo4 (aza (I := I) (F := F) R) p hp hd) J)
theorem wPA (k : ℕ)
    (h0 : (0 : ℝ) ∈ Icc (-C.exhaustion.time k) 0) (x : C.limit.rS.carrier) :
    let Q := (G).scalar (p (C.subsequence k))
    let g := M13.ado (F.metric (p (C.subsequence k)).1) Q (hp (C.subsequence k))
    let D := M13.aol (F.connection (p (C.subsequence k)).1) Q (hp (C.subsequence k))
    let y := dpY R p hp hd C k x
    let z := (C.embedding k).aaF 0 h0 x
    (D.aF y, aje g D y,
      D.laplacian D.aF y + 2 * D.z6 y) =
      ((G).scalar z / Q,
        aje ((G).metric z.1) ((G).connection z.1) z.2 / Q ^ (3 / 2 : ℝ),
        (((G).connection z.1).laplacian ((G).connection z.1).aF z.2 +
          2 * ((G).connection z.1).z6 z.2) / Q ^ 2) := by
  let z := (C.embedding k).aaF 0 h0 x
  let Q := (G).scalar (p (C.subsequence k))
  let V (t : ℝ) : ℝ × ℝ × ℝ :=
    let g := M13.ado (F.metric t) Q (hp (C.subsequence k))
    let D := M13.aol (F.connection t) Q (hp (C.subsequence k))
    let y := bwa R z
    (D.aF y, aje g D y,
      D.laplacian D.aF y + 2 * D.z6 y)
  have ht : z.1 = (p (C.subsequence k)).1 := by
    change (p (C.subsequence k)).1 + 0 / _ = _
    rw [zero_div, add_zero]
  have h := wO2 R z (hp (C.subsequence k))
  change V z.1 = _ at h
  have akj := (congrArg V ht).symm.trans h
  simpa only [V, psK] using akj
theorem wPa
    (hJ : UniqueDiffOn ℝ J) {K : Set C.limit.rS.carrier}
    (hK : IsCompact K) (eta : ℝ) (jh : 0 < eta) :
    ∀ᶠ k : ℕ in atTop, K ⊆ C.exhaustion.space k ∧ ∀ x ∈ K,
      let Q := (G).scalar (p (C.subsequence k))
      let g := M13.ado (F.metric (p (C.subsequence k)).1) Q (hp (C.subsequence k))
      let D := M13.aol (F.connection (p (C.subsequence k)).1)
        Q (hp (C.subsequence k))
      let y := dpY R p hp hd C k x
      ‖(D.aF y, aje g D y,
          D.laplacian D.aF y + 2 * D.z6 y) -
        ((C.limit.flow.connection 0).aF x,
          aje (C.limit.flow.metric 0) (C.limit.flow.connection 0) x,
          (C.limit.flow.connection 0).laplacian (C.limit.flow.connection 0).aF x +
            2 * (C.limit.flow.connection 0).z6 x)‖ < eta := by
  filter_upwards [wNN
    R p hp hd C hJ hK eta jh] with k hk
  refine ⟨hk.1, ?_⟩
  intro x hx
  let W : ℝ × ℝ × ℝ :=
    ((C.limit.flow.connection 0).aF x,
      aje (C.limit.flow.metric 0) (C.limit.flow.connection 0) x,
      (C.limit.flow.connection 0).laplacian (C.limit.flow.connection 0).aF x +
        2 * (C.limit.flow.connection 0).z6 x)
  have he := wPA R p hp hd C k
    ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩ x
  exact (congrArg (fun v : ℝ × ℝ × ℝ => ‖v - W‖) he).trans_lt (hk.2 x hx)
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem pvj
    {g : RiemannianMetric 3 cZ} (e : ahQ g)
    {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    letI : MeasurableSpace cZ := borel _
    letI : BorelSpace cZ := ⟨rfl⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J J' : Set ℝ}
      (F : ℕ → bY 3 (aoG e) J)
      (F' : ℕ → bY 3 (aoG e) J')
      (p : aoG e) {t : ℝ}, t ∈ J ∩ J' →
      (∀ (i j : ℕ) (r : ℝ), (r = -1 ∨ r = 0 ∨ r = 1) → (i : ℝ) = r + (j : ℝ) →
        ∀ y ∈ dp8 e r, ∀ u v : TangentSpace (𝓡 3) y,
          ((F i).metric t).inner y u v =
            ((F j).metric t).inner (bd9 e p r y)
              (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y u)
              (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y v)) →
      (∀ (i j : ℕ) (r : ℝ), (r = -1 ∨ r = 0 ∨ r = 1) → (i : ℝ) = r + (j : ℝ) →
        ∀ y ∈ dp8 e r, ∀ u v : TangentSpace (𝓡 3) y,
          ((F' i).metric t).inner y u v =
            ((F' j).metric t).inner (bd9 e p r y)
              (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y u)
              (mfderiv (𝓡 3) (𝓡 3) (bd9 e p r) y v)) →
      let rho := fun j : ℕ => bP1
        (aoG e) (aj6 e) qH qA qS (F j) (F' j) p t
      ∀ j : ℕ, (∫ x in tsupport (aSU e), rho (j + 1) x) ≤
        C * ((∫ x, aSU e x ^ 2 * rho j x) +
          (∫ x, aSU e x ^ 2 * rho (j + 1) x) +
          (∫ x, aSU e x ^ 2 * rho (j + 2) x)) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let : MeasurableSpace cZ := borel _
  let : BorelSpace cZ := ⟨rfl⟩
  let K := bo5 e (31 / 10) (49 / 10)
  have hK : IsCompact K := dT9 e (by norm_num)
  have hKU : K ⊆ aoG e :=
    fU5 e (by norm_num) (by norm_num)
  have pwx : amH e (-(1 : ℝ)) '' bo5 e (41 / 10) (23 / 5) =
      bo5 e (31 / 10) (18 / 5) := by
    convert isN e (a := 41 / 10) (b := 23 / 5) (by norm_num) (-1) using 1
    norm_num
  have pwy : amH e (-(0 : ℝ)) '' bo5 e (17 / 5) (23 / 5) =
      bo5 e (17 / 5) (23 / 5) := by
    simpa using isN e (a := 17 / 5) (b := 23 / 5) (by norm_num) 0
  have pwA : amH e (-(-1 : ℝ)) '' bo5 e (17 / 5) (39 / 10) =
      bo5 e (22 / 5) (49 / 10) := by
    convert isN e (a := 17 / 5) (b := 39 / 10) (by norm_num) 1 using 1 <;>
      norm_num
  obtain ⟨Cl, hCl, hl⟩ := lPZ e qH qA qS hK hKU
    (dT9 e (a := 41 / 10) (b := 23 / 5) (by norm_num))
    (ewz e (by norm_num) (by norm_num))
    (r := 1) (Or.inr (Or.inr rfl))
    (by rw [pwx]; exact ewz e le_rfl (by norm_num))
    (fun x hx => gFX e
      (ewz e (by norm_num) le_rfl hx))
  obtain ⟨Cm, hCm, hm⟩ := lPZ e qH qA qS hK hKU
    (dT9 e (a := 17 / 5) (b := 23 / 5) (by norm_num))
    (ewz e (by norm_num) (by norm_num))
    (r := 0) (Or.inr (Or.inl rfl))
    (by rw [pwy]; exact ewz e (by norm_num) (by norm_num))
    (fun x hx => gFX e hx)
  obtain ⟨Ch, hCh, hh⟩ := lPZ e qH qA qS hK hKU
    (dT9 e (a := 17 / 5) (b := 39 / 10) (by norm_num))
    (ewz e (by norm_num) (by norm_num))
    (r := -1) (Or.inl rfl)
    (by rw [pwA]; exact ewz e (by norm_num) le_rfl)
    (fun x hx => gFX e
      (ewz e le_rfl (by norm_num) hx))
  let C := max Cl (max Cm Ch)
  have pwB : Cl ≤ C := le_max_left _ _
  have jQp : Cm ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have wZk : Ch ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hCl.trans pwB, ?_⟩
  intro J J' F F' p t ht hF hF' rho j
  have hli : ((j + 1 : ℕ) : ℝ) = 1 + (j : ℝ) := by push_cast; ring
  have hmi : ((j + 1 : ℕ) : ℝ) = 0 + ((j + 1 : ℕ) : ℝ) := by rw [zero_add]
  have hhi : ((j + 1 : ℕ) : ℝ) = -1 + ((j + 2 : ℕ) : ℝ) := by push_cast; ring
  have nW := hl (F (j + 1)) (F' (j + 1)) (F j) (F' j) p ht ht
    (hF (j + 1) j 1 (Or.inr (Or.inr rfl)) hli)
    (hF' (j + 1) j 1 (Or.inr (Or.inr rfl)) hli)
  have hmid := hm (F (j + 1)) (F' (j + 1)) (F (j + 1)) (F' (j + 1)) p ht ht
    (hF (j + 1) (j + 1) 0 (Or.inr (Or.inl rfl)) hmi)
    (hF' (j + 1) (j + 1) 0 (Or.inr (Or.inl rfl)) hmi)
  have tW := hh (F (j + 1)) (F' (j + 1)) (F (j + 2)) (F' (j + 2)) p ht ht
    (hF (j + 1) (j + 2) (-1) (Or.inl rfl) hhi)
    (hF' (j + 1) (j + 2) (-1) (Or.inl rfl) hhi)
  rw [pwx] at nW
  rw [pwy] at hmid
  rw [pwA] at tW
  let W : Fin 3 → Set cZ := ![bo5 e (31 / 10) (18 / 5),
    bo5 e (17 / 5) (23 / 5), bo5 e (22 / 5) (49 / 10)]
  have hW (i : Fin 3) : IsCompact (W i) := by
    fin_cases i <;> exact dT9 e (by norm_num)
  have hWU (i : Fin 3) : W i ⊆ aoG e := by
    fin_cases i <;> exact fU5 e (by norm_num) (by norm_num)
  have hc : ContinuousOn (rho (j + 1)) (aoG e) :=
    fVp _ _ qH qA qS _ _ p ht
  have h0 (k : ℕ) (x : cZ) : 0 ≤ rho k x :=
    flS _ _ qH qA qS _ _ p t x
  have hcover : tsupport (aSU e) ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin 3)), W i := by
    intro x hx
    rcases wZl e hx with (nW | hmid) | tW
    · exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨Finset.mem_univ _, nW⟩⟩
    · exact mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨Finset.mem_univ _, hmid⟩⟩
    · exact mem_iUnion.mpr ⟨2, mem_iUnion.mpr ⟨Finset.mem_univ _, tW⟩⟩
  have hsum := pv8 (μ := volume) Finset.univ
    (isClosed_tsupport (aSU e)).measurableSet (fun i _ => (hW i).measurableSet)
    (ContinuousOn.integrableOn_compact (bXN e).1
      (hc.mono (cBY e)))
    (fun i _ => ContinuousOn.integrableOn_compact (hW i) (hc.mono (hWU i))) (h0 (j + 1)) hcover
  have hsupport : (∫ x in tsupport (aSU e), rho (j + 1) x) ≤
      (∫ x in W 0, rho (j + 1) x) + (∫ x in W 1, rho (j + 1) x) +
        (∫ x in W 2, rho (j + 1) x) := by
    simpa only [Fin.sum_univ_three] using hsum
  have hE (k : ℕ) : 0 ≤ ∫ x, aSU e x ^ 2 * rho k x :=
    integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (h0 k x))
  calc
    _ ≤ (∫ x in W 0, rho (j + 1) x) + (∫ x in W 1, rho (j + 1) x) +
        (∫ x in W 2, rho (j + 1) x) := hsupport
    _ ≤ Cl * (∫ x, aSU e x ^ 2 * rho j x) +
        Cm * (∫ x, aSU e x ^ 2 * rho (j + 1) x) +
        Ch * (∫ x, aSU e x ^ 2 * rho (j + 2) x) :=
      add_le_add (add_le_add nW hmid) tW
    _ ≤ C * (∫ x, aSU e x ^ 2 * rho j x) +
        C * (∫ x, aSU e x ^ 2 * rho (j + 1) x) +
        C * (∫ x, aSU e x ^ 2 * rho (j + 2) x) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right pwB (hE j))
        (mul_le_mul_of_nonneg_right jQp (hE (j + 1))))
        (mul_le_mul_of_nonneg_right wZk (hE (j + 2)))
    _ = _ := by ring
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem wZu
    {g : RiemannianMetric 3 cZ} (e : ahQ g)
    {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    letI : MeasurableSpace cZ := borel _
    letI : BorelSpace cZ := ⟨rfl⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J J' : Set ℝ}
      (F : bY 3 cZ J) (F' : bY 3 cZ J')
      (p : aoG e) {t : ℝ}, t ∈ J ∩ J' →
      let dc := b6O qH qA qS (F.connection t) (F'.connection t)
      let rho := fun j : ℕ => bP1
        (aoG e) (aj6 e) qH qA qS
        (bhG e F j (by have := Nat.cast_nonneg (α := ℝ) j; linarith))
        (bhG e F' j (by have := Nat.cast_nonneg (α := ℝ) j; linarith)) p t
      (∫ x in {x | ax0 e x ≤ 6}, dc x) ≤
        C * ((∫ x, c2G e x ^ 2 * dc x) +
          (∫ x, aSU e x ^ 2 * rho 0 x) +
          (∫ x, aSU e x ^ 2 * rho 1 x)) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let : MeasurableSpace cZ := borel _
  let : BorelSpace cZ := ⟨rfl⟩
  obtain ⟨C0, hC0, h0⟩ := pwE e qH qA qS 0 (by norm_num)
    (dT9 e (a := 4) (b := 23 / 5) (by norm_num))
    (fU5 e (by norm_num) (by norm_num))
    (fun x hx => gFX e
      (ewz e (by norm_num) le_rfl hx))
  obtain ⟨C1, hC1, h1⟩ := pwE e qH qA qS 1 (by norm_num)
    (dT9 e (a := 17 / 5) (b := 4) (by norm_num))
    (fU5 e (by norm_num) (by norm_num))
    (fun x hx => gFX e
      (ewz e le_rfl (by norm_num) hx))
  let C := max 1 (max C0 C1)
  have h1C : 1 ≤ C := le_max_left _ _
  have h0C : C0 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCC : C1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, zero_le_one.trans h1C, ?_⟩
  intro J J' F F' p t ht dc rho
  have hc : Continuous dc := lON qH qA qS F F' ht
  have hd0 (x) : 0 ≤ dc x := fVA qH qA qS _ _ x
  have hr0 (j : ℕ) (x : cZ) : 0 ≤ rho j x :=
    flS _ _ qH qA qS _ _ p t x
  have hwc : HasCompactSupport (fun x => c2G e x ^ 2) :=
    (bXN e).2.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  have aqO : Integrable (fun x => c2G e x ^ 2 * dc x) :=
    ewo isOpen_univ ((c2D e).2.continuous.pow 2).continuousOn
      hwc (subset_univ _) hc.continuousOn
  have lP := lPJ
    (dT2 e 5).measurableSet aqO hd0
    (fun x hx => pwp e hx)
  have cJJ : amH e 0 '' bo5 e 4 (23 / 5) =
      bo5 e 4 (23 / 5) := by
    simpa using isN e (a := 4) (b := 23 / 5) (by norm_num) 0
  have cJK : amH e 1 '' bo5 e (17 / 5) 4 =
      bo5 e (22 / 5) 5 := by
    convert isN e (a := 17 / 5) (b := 4) (by norm_num) 1 using 1
    norm_num
  have he0 := h0 F F' p ht
  have he1 := h1 F F' p ht
  simp only [cJJ] at he0
  simp only [cJK] at he1
  let W : Fin 3 → Set cZ := ![{x | ax0 e x ≤ 5},
    bo5 e 4 (23 / 5), bo5 e (22 / 5) 5]
  have hW (i : Fin 3) : IsCompact (W i) := by
    fin_cases i
    · exact dT2 e 5
    · exact dT9 e (by norm_num)
    · exact dT9 e (by norm_num)
  have hcover : {x | ax0 e x ≤ 6} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin 3)), W i := by
    intro x hx
    rcases wZv e hx with (hc | h0) | h1
    · exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨Finset.mem_univ _, hc⟩⟩
    · exact mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨Finset.mem_univ _, h0⟩⟩
    · exact mem_iUnion.mpr ⟨2, mem_iUnion.mpr ⟨Finset.mem_univ _, h1⟩⟩
  have hsum := pv8 (μ := volume) Finset.univ
    (dT2 e 6).measurableSet (fun i _ => (hW i).measurableSet)
    (ContinuousOn.integrableOn_compact (dT2 e 6) hc.continuousOn)
    (fun i _ => ContinuousOn.integrableOn_compact (hW i) hc.continuousOn) hd0 hcover
  have hE0 : 0 ≤ ∫ x, c2G e x ^ 2 * dc x :=
    integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (hd0 x))
  have hE (j : ℕ) : 0 ≤ ∫ x, aSU e x ^ 2 * rho j x :=
    integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (hr0 j x))
  calc
    _ ≤ (∫ x in W 0, dc x) + (∫ x in W 1, dc x) + (∫ x in W 2, dc x) := by
      simpa only [Fin.sum_univ_three] using hsum
    _ ≤ (∫ x, c2G e x ^ 2 * dc x) +
        C0 * (∫ x, aSU e x ^ 2 * rho 0 x) +
        C1 * (∫ x, aSU e x ^ 2 * rho 1 x) :=
      add_le_add (add_le_add lP (by simpa [W, dc, rho] using he0))
        (by simpa [W, dc, rho] using he1)
    _ ≤ C * (∫ x, c2G e x ^ 2 * dc x) +
        C * (∫ x, aSU e x ^ 2 * rho 0 x) +
        C * (∫ x, aSU e x ^ 2 * rho 1 x) :=
      add_le_add (add_le_add (by simpa using mul_le_mul_of_nonneg_right h1C hE0)
        (mul_le_mul_of_nonneg_right h0C (hE 0))) (mul_le_mul_of_nonneg_right hCC (hE 1))
    _ = _ := by ring
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
open aDt
theorem pwD (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0)
    {S B : ℝ} (hS : 0 < S) (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B)
    {K : Set cZ} (hK : IsCompact K) (m : ℕ) :
    letI :=
      (isOpen_univ : IsOpen (univ : Set (V 3))).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI :=
      (isOpen_univ : IsOpen (univ : Set (V 3))).isOpenEmbedding_subtypeVal.isManifold_singleton
        (I := 𝓡 3) (n := ∞)
    ∃ a M : ℝ, 0 < a ∧ 1 ≤ M ∧ ∀ t ∈ Ico 0 S,
      ∀ (p : (univ : Set cZ)) (x : cZ), x ∈ K →
        (∀ j ≤ m, ‖iteratedFDeriv ℝ j
          (((b6Q F.flow).metric t).c7
            (extChartAt (𝓡 3) p).symm) x‖ ≤ M) ∧
        (∀ v : cZ, a * ‖v‖ ^ 2 ≤
          ((b6Q F.flow).metric t).c7
            (extChartAt (𝓡 3) p).symm x v v) := by
  let :=
    (isOpen_univ : IsOpen (univ : Set (V 3))).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let :=
    (isOpen_univ : IsOpen (univ : Set (V 3))).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
  obtain ⟨a, b, ha, _hb, hell⟩ :=
    fVW P F hSF hB.le kL hK
  obtain ⟨M, hM, qO⟩ :=
    jQr P E0 F hS hSF hB kL hK m
  have hid (x : cZ) (u v : TangentSpace (𝓡 3) x) :
      g0.metric.inner x u v = g0.metric.inner (id x)
        (mfderiv (𝓡 3) (𝓡 3) id x u) (mfderiv (𝓡 3) (𝓡 3) id x v) := by
    rw [mfderiv_id]
    rfl
  refine ⟨a, M, ha, hM, ?_⟩
  intro t ht p x hx
  rw [wUM]
  constructor
  · intro j hj
    apply qO j hj (U := univ) isOpen_univ contMDiff_id.contMDiffOn
      _ (fun y _ => hid y) t ht x hx (mem_univ _)
    intro y _
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ cZ, rfl⟩
  · exact fun v => (hell t ht x hx id (hid x) v).1
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
open aDt
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
  {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] Qa ℝ (Fin dH))
  (qA : FA 3 ≃L[ℝ] Qa ℝ (Fin dA))
  (qS : FS 3 ≃L[ℝ] Qa ℝ (Fin dS))
  {J J' : Set ℝ} (F : bY 3 cZ J)
  (F' : bY 3 cZ J') (p : aoG e)
noncomputable def ebK : ℕ → ℝ → ℝ :=
  letI := (isOpen_univ : IsOpen (univ : Set (V 3))).isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI := (isOpen_univ : IsOpen (univ : Set (V 3))).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  fun i => match i with
  | 0 => cJE univ isOpen_univ qH qA qS (c2G e)
      (b6Q F) (b6Q F') ⟨0, mem_univ _⟩
  | j + 1 => cJE (aoG e) (aj6 e)
      qH qA qS (aSU e)
      (bhG e F j (by have := Nat.cast_nonneg (α := ℝ) j; linarith))
      (bhG e F' j (by have := Nat.cast_nonneg (α := ℝ) j; linarith)) p
theorem pww (i : ℕ) (t : ℝ) :
    0 ≤ ebK e qH qA qS F F' p i t := by
  cases i <;> exact pth _ _ qH qA qS _ _ _ _ t
theorem wZx {K : Set ℝ} (hK : Qp K)
    (hKJ : K ⊆ J ∩ J') (i : ℕ) :
    Qk (ebK e qH qA qS F F' p i) K := by
  cases i with
  | zero =>
    exact lNS univ isOpen_univ qH qA qS
      (c2D e).2.continuous (bXN e).2
      (subset_univ _) _ _ _ hK hKJ
  | succ j =>
    exact lNS
      (aoG e) (aj6 e) qH qA qS
      (c2D e).1.continuous (bXN e).1
      (cBY e) _ _ _ hK hKJ
theorem wZy {t : ℝ} (ht : t ∈ interior (J ∩ J'))
    (i : ℕ) : Qx ℝ (ebK e qH qA qS F F' p i) t := by
  cases i with
  | zero =>
    exact lNT univ isOpen_univ qH qA qS
      (c2D e).2.continuous (bXN e).2
      (subset_univ _) _ _ _ ht
  | succ j =>
    exact lNT
      (aoG e) (aj6 e) qH qA qS
      (c2D e).1.continuous (bXN e).1
      (cBY e) _ _ _ ht
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 16
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afat :
    Qi (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afau :
    Qo ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afav :
    Qi (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afaw :
    Qo ℝ (afh 3) := Prod.normedSpace
theorem pox {g0 : k5}
    (S : agj g0) {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc (0 : ℝ) H, ∀ x : E,
      (S.flow.connection t).aF x ≤ M := by
  obtain ⟨K, hK, kq⟩ := S.flow.base.bf1 H hH0
    (by rwa [S.aNY])
  refine ⟨9 * K + 1, by positivity, ?_⟩
  intro t ht x
  have hscalar := iqZ (S.flow.connection t) x
  norm_num at hscalar
  have hnorm := (le_abs_self _).trans (kq t ht x)
  calc
    _ ≤ |(S.flow.connection t).aF x| := le_abs_self _
    _ ≤ 9 * (S.flow.connection t).iQ x := hscalar
    _ ≤ 9 * K := mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ ≤ 9 * K + 1 := by linarith
theorem wJj {C : Set (afh 3)}
    (hC : Qp C) {M : ℝ}
    (hinv : ∀ J ∈ C, J.1.IsInvertible)
    (hbound : ∀ J ∈ C, aFc J ≤ M) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ J ∈ C, ∀ J' : afh 3,
      ‖J' - J‖ ≤ delta → aFc J' < M + 1 := by
  let U : Set (afh 3) :=
    {J | J.1.IsInvertible ∧ aFc J < M + 1}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro J hJ
    have hi := (ebl 3).mem_nhds hJ.1
    have hs := (ctD hJ.1).continuousAt.eventually
      (gt_mem_nhds hJ.2)
    filter_upwards [hi, hs] with J' hI hS
    exact ⟨hI, hS⟩
  have hCU : C ⊆ U := fun J hJ =>
    ⟨hinv J hJ, (hbound J hJ).trans_lt (lt_add_one M)⟩
  obtain ⟨delta, hdelta, lU⟩ := hC.exists_cthickening_subset_open hU hCU
  refine ⟨delta, hdelta, ?_⟩
  intro J hJ J' iJ
  exact (lU (Metric.mem_cthickening_of_dist_le J' J delta C hJ
    (by simpa only [dist_eq_norm] using iJ))).2
theorem poz {g0 : k5}
    (S : agj g0) {H M : ℝ} (hH1 : H < 1)
    (hbound : ∀ t ∈ Icc (0 : ℝ) H, ∀ x : E,
      (S.flow.connection t).aF x ≤ M)
    {C : Set E} (hC : Qp C) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ t ∈ Icc (0 : ℝ) H, ∀ x ∈ C,
      ∀ J : afh 3,
        ‖J - aax (S.flow.metric t).jd x‖ ≤ delta →
          aFc J < M + 1 := by
  let jet : ℝ × E → afh 3 := fun p =>
    aax (S.flow.metric p.1).jd p.2
  have hsub : Icc (0 : ℝ) H ⊆ Ico (0 : ℝ) S.flow.base.lifetime := by
    rw [S.aNY]
    exact fun _ ht => ⟨ht.1, ht.2.trans_lt hH1⟩
  have hcont : Qk jet (Icc (0 : ℝ) H ×ˢ C) :=
    (iqV (uniqueDiffOn_Ico 0 S.flow.base.lifetime)
      S.flow.base.flow).mono (prod_mono hsub (subset_univ C))
  have hcompact : Qp (jet '' (Icc (0 : ℝ) H ×ˢ C)) :=
    (isCompact_Icc.prod hC).image_of_continuousOn hcont
  obtain ⟨delta, hdelta, aby⟩ := wJj hcompact
    (M := M) (by
      rintro _ ⟨p, _hp, rfl⟩
      exact (S.flow.metric p.1).akx p.2) (by
      rintro _ ⟨p, hp, rfl⟩
      change aFc (aax
        (S.flow.metric p.1).jd p.2) ≤ M
      rw [ev9 (S.flow.connection p.1)]
      exact hbound p.1 hp.1 p.2)
  exact ⟨delta, hdelta, fun t ht x hx J iJ =>
    aby (jet (t, x)) (mem_image_of_mem jet ⟨ht, hx⟩) J iJ⟩
end PoincareMT.rH
end
section
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => cZ
noncomputable def wJF (g₀ : k5) (L : E ≃L[ℝ] E) :
    Diffeomorph (𝓡 3) (𝓡 3) E E ∞ where
  toFun := bTQ g₀ L
  invFun := bPW g₀ L
  left_inv := lL9 g₀ L
  right_inv := lMd g₀ L
  contMDiff_toFun := (iq1 g₀ L).contMDiff
  contMDiff_invFun := (fUU g₀ L).contMDiff
theorem lMc
    (g₀ : k5) (L : E ≃L[ℝ] E)
    (hL : ∀ v w, g₀.metric.inner 0 (L v) (L w) = inner ℝ v w)
    {r : ℝ} (hr : 0 < r) (x : E) :
    bPW g₀ L x ∈ ball 0 r ↔ x ∈ g₀.metric.ball 0 r := by
  constructor
  · intro hx
    have h := mem_image_of_mem (bTQ g₀ L) hx
    rw [pqw g₀ L hL hr,
      lMd] at h
    exact h
  · intro hx
    have h := mem_image_of_mem (bPW g₀ L) hx
    rw [pqx g₀ L hL hr] at h
    exact h
theorem wJG
    {g₀ : k5} {S : l5.{u}}
    {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta R : ℝ}
    (Q : azy g₀ S g tip scale eta) (hR : 0 < R)
    (jh : eta ≤ min (1 / 2) (2 * R + 2)⁻¹) :
    Qp (closure (Q.aOH.ball tip R)) := by
  have kF : eta ≤ 1 / 2 := jh.trans (min_le_left _ _)
  have hinv := one_div_le_one_div_of_le Q.aIP (jh.trans (min_le_right _ _))
  simp only [one_div, inv_inv] at hinv
  have hroot : (1 / 2 : ℝ) ≤ Real.sqrt (1 - eta) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hbound : R ≤ Real.sqrt (1 - eta) * (2 * R + 1) := calc
    R ≤ (1 / 2) * (2 * R + 1) := by linarith
    _ ≤ Real.sqrt (1 - eta) * (2 * R + 1) :=
      mul_le_mul_of_nonneg_right hroot (by linarith)
  exact (Q.pqy (by linarith)
    (r := 2 * R + 1) (by linarith) (by linarith)).of_isClosed_subset isClosed_closure
      (closure_mono (fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal hbound)))
variable (g₀ : k5) (S : ℕ → l5.{u})
  (g : (n : ℕ) → RiemannianMetric 3 (S n).carrier)
  (tip : (n : ℕ) → (S n).carrier) (scale eta : ℕ → ℝ) {R : ℝ}
  (Q : (n : ℕ) → azy g₀ (S n) (g n) (tip n) (scale n) (eta n))
  (D : (n : ℕ) → aZ3 (Q n) R)
theorem wJz
    (jh : Tendsto eta atTop (𝓝 0)) (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap))
    (c1e : ∀ v w, g₀.metric.inner 0 (L v) (L w) = inner ℝ v w)
    {A : ℝ} (hA : 0 < A) (hAR : A < R / 2) :
    ∀ᶠ n in atTop, ∃ C : Qz (𝓡 3) (𝓡 3) E (S n).carrier ∞,
      (C : E → (S n).carrier) = (D n).map ∘ bPW g₀ L ∧
      C.source = g₀.metric.ball 0 A ∧ C.target = (Q n).aOH.ball (tip n) A ∧
      C 0 = tip n ∧ ∀ r : ℝ, 0 < r → r ≤ A →
        C '' g₀.metric.ball 0 r = (Q n).aOH.ball (tip n) r := by
  have hR : 0 < R := (D 0).radius_pos
  have hdelta : 0 < min (1 / 2 : ℝ) (2 * R + 2)⁻¹ :=
    lt_min (by norm_num) (inv_pos.mpr (by linarith))
  have hcompact : ∀ᶠ n in atTop, Qp (closure ((Q n).aOH.ball (tip n) R)) := by
    filter_upwards [jh.eventually (gt_mem_nhds hdelta)] with n hn
    exact wJG (Q n) hR hn.le
  filter_upwards [hcompact,
    wJH g₀ S g tip scale eta Q D jh L hL hA hAR]
    with n hn lC
  obtain ⟨e, he, hes, het⟩ := lC
  let C := (wJF g₀ L).symm.toPartialDiffeomorph.trans e
  have hmap : (C : E → (S n).carrier) = (D n).map ∘ bPW g₀ L := by
    change (fun x => e (bPW g₀ L x)) = _
    rw [he]
    rfl
  have hsource : C.source = g₀.metric.ball 0 A := by
    change univ ∩ bPW g₀ L ⁻¹' e.source = _
    rw [hes, univ_inter]
    ext x
    exact lMc g₀ L c1e hA x
  have htarget : C.target = (Q n).aOH.ball (tip n) A := by
    change e.target ∩ e.symm ⁻¹' univ = _
    rw [preimage_univ, inter_univ, het, (D n).image_ball hn hA (by linarith)]
  refine ⟨C, hmap, hsource, htarget, ?_, ?_⟩
  · rw [hmap]
    change (D n).map (L.symm (dEh g₀ 0)) = tip n
    rw [iq2, map_zero, (D n).map_zero]
  · intro r hr hrA
    calc
      C '' g₀.metric.ball 0 r =
          (D n).map '' (bPW g₀ L '' g₀.metric.ball 0 r) := by
        rw [image_image, hmap]
        rfl
      _ = (Q n).aOH.ball (tip n) r := by
        rw [pqx g₀ L c1e hr]
        exact (D n).image_ball hn hr (by linarith)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
structure a6X
    (e : rJ F C origin scale I U)
    (f : Qz (𝓡 3) (𝓡 3) E C.carrier ∞) where
  flow : bY 3 (⟨f.target, f.open_target⟩ : Opens C.carrier) I
  iqk : ∀ (s : ℝ) (hs : s ∈ I)
    (y : (⟨f.target, f.open_target⟩ : Opens C.carrier)) (v w : Qc (𝓡 3) y),
    (flow.metric s).inner y v w = scale * (F.metric (origin + s / scale)).inner
      (a4x e f s hs y)
      (mfderiv (𝓡 3) (𝓡 3) (a4x e f s hs) y v)
      (mfderiv (𝓡 3) (𝓡 3) (a4x e f s hs) y w)
theorem jNH
    (P : aqZ.{u}) (ab5 : ai7 F)
    {B : ℝ} (e : rJ F C origin scale (Ico 0 B) U)
    (hU : IsOpen U) (hB : 0 < B)
    (f : Qz (𝓡 3) (𝓡 3) E C.carrier ∞) (hmap : f.target ⊆ U) :
    Nonempty (a6X e f) := by
  obtain ⟨G, hcoeff⟩ := wEX P ab5 e hU hB f hmap
  exact ⟨⟨G, fun s hs => wEY e hU f hmap s hs (G.metric s)
    (fun p => hcoeff p s hs)⟩⟩
theorem a6X.iql
    {e : rJ F C origin scale I U}
    {f : Qz (𝓡 3) (𝓡 3) E C.carrier ∞}
    (G : a6X e f) (s : ℝ) (hs : s ∈ I)
    (y : (⟨f.target, f.open_target⟩ : Opens C.carrier)) (v w : Qc (𝓡 3) y) :
    (F.metric (origin + s / scale)).inner (a4x e f s hs y)
      (mfderiv (𝓡 3) (𝓡 3) (a4x e f s hs) y v)
      (mfderiv (𝓡 3) (𝓡 3) (a4x e f s hs) y w) =
        scale⁻¹ * (G.flow.metric s).inner y v w := by
  rw [G.iqk s hs y v w, ← mul_assoc, inv_mul_cancel₀ e.iO.ne', one_mul]
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ContinuousMap
universe u
namespace PoincareMT.rH
local notation "E" => cZ
def ah5.iqX {length : ℝ} {center : E}
    (N : ah5 length center) (g0 : k5) (R : ℝ)
    (hball : ∀ z : aZ,
      ah5.azv N z ∈ g0.metric.ball 0 R) :
    C(aZ, g0.metric.ball 0 R) :=
  ⟨fun z => ⟨ah5.azv N z, hball z⟩,
    (ah5.azv N).continuous.subtype_mk hball⟩
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale c : ℝ} {U : Set C.carrier}
variable (P : aqZ.{u}) (ab5 : ai7 F)
  (e : rJ F C origin scale (Ico 0 c) U) (hU : IsOpen U)
  (hT : origin + c / scale ∈ F.lG)
  [Nonempty (F.slice (origin + c / scale)).carrier]
  (r : ℝ) (hr : r ∈ Ico 0 c)
  (hr' : origin + r / scale ∈ Ico (F.event (origin + c / scale) hT).kQ
    (origin + c / scale))
  (f : Qz (𝓡 3) (𝓡 3) E C.carrier ∞)
  {g0 : k5} {R : ℝ}
  (hsource : f.source = g0.metric.ball 0 R) (htarget : f.target = U)
  (hscalar : ∀ x ∈ U, ∃ K : ℝ, ∀ s (hs : s ∈ Ico (0 : ℝ) c),
    (F.connection (origin + s / scale)).aF (e.forward s hs x) ≤ K)
include P ab5 hsource htarget hscalar
theorem jOo :
    (f.trans (b6L e hU hT r hr hr')).source = g0.metric.ball 0 R := by
  ext x
  change (x ∈ f.source ∧ f x ∈ (b6L e hU hT r hr hr').source) ↔ _
  rw [wIu P ab5 e hU hT r hr hr' hscalar]
  constructor
  · exact fun hx => hsource ▸ hx.1
  · intro hx
    have hxf : x ∈ f.source := hsource.symm ▸ hx
    exact ⟨hxf, htarget ▸ f.map_source hxf⟩
theorem lLX :
    Qb (𝓡 3) (𝓡 3) ∞
      (b6L e hU hT r hr hr' ∘ f) (g0.metric.ball 0 R) := by
  have hq := (f.trans (b6L e hU hT r hr hr')).contMDiffOn
  rwa [jOo P ab5 e hU hT r hr hr' f hsource htarget hscalar]
    at hq
theorem pp5 {x : E} (hx : x ∈ g0.metric.ball 0 R) :
    (mfderiv (𝓡 3) (𝓡 3) (b6L e hU hT r hr hr' ∘ f) x).IsInvertible := by
  let q := f.trans (b6L e hU hT r hr hr')
  have hxq : x ∈ q.source := by
    rwa [jOo P ab5 e hU hT r hr hr' f hsource htarget hscalar]
  exact ⟨(q.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hxq).mfderivToContinuousLinearEquiv
    (by simp), rfl⟩
noncomputable def flu :
    C(g0.metric.ball 0 R, (F.event (origin + c / scale) hT).terminal.carrier) :=
  ⟨fun x => b6L e hU hT r hr hr' (f x),
    (lLX P ab5 e hU hT r hr hr'
      f hsource htarget hscalar).continuousOn.domRestrict⟩
theorem pp7 :
    range (flu P ab5 e hU hT r hr hr'
      f hsource htarget hscalar) = b6L e hU hT r hr hr' '' U := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨f x, htarget ▸ f.map_source (hsource.symm ▸ x.property), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxt : x ∈ f.target := htarget.symm ▸ hx
    refine ⟨⟨f.symm x, hsource ▸ f.map_target hxt⟩, ?_⟩
    change b6L e hU hT r hr hr' (f (f.symm x)) = _
    exact congrArg (b6L e hU hT r hr hr') (f.right_inv hxt)
theorem pp8
    {length : ℝ} {center : E} (N : ah5 length center)
    (hball : ∀ z : aZ,
      ah5.azv N z ∈ g0.metric.ball 0 R) :
    Qm (𝓡 2) (𝓡 3) ∞
      ((flu P ab5 e hU hT r hr hr'
        f hsource htarget hscalar).comp
          (ah5.iqX N g0 R hball)) := by
  let q := f.trans (b6L e hU hT r hr hr')
  have aWh := jOo P ab5 e hU hT r hr hr'
    f hsource htarget hscalar
  change ContMDiff (𝓡 2) (𝓡 3) ∞ (q ∘ ah5.azv N)
  intro z
  exact (q.contMDiffOn.contMDiffAt (q.open_source.mem_nhds
    (aWh.symm ▸ hball z))).comp z (ah5.gEX N z)
theorem pp9
    {length : ℝ} {center : E} (N : ah5 length center)
    (hball : ∀ z : aZ,
      ah5.azv N z ∈ g0.metric.ball 0 R)
    (z : aZ) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 3)
      ((flu P ab5 e hU hT r hr hr'
        f hsource htarget hscalar).comp
          (ah5.iqX N g0 R hball)) z) := by
  let q := f.trans (b6L e hU hT r hr hr')
  have hxq : ah5.azv N z ∈ q.source := by
    rw [jOo P ab5 e hU hT r hr hr' f hsource htarget hscalar]
    exact hball z
  change Function.Injective (mfderiv (𝓡 2) (𝓡 3)
    (q ∘ ah5.azv N) z)
  rw [mfderiv_comp z (q.mdifferentiableAt (by simp) hxq)
    ((ah5.gEX N z).mdifferentiableAt (by simp))]
  exact (pp5 P ab5 e hU hT r hr hr'
    f hsource htarget hscalar (hball z)).injective.comp
      (ah5.wIc N z)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal ContinuousMap
namespace PoincareMT.rH
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem lL1 {K D k : ℝ}
    (hK : 0 < K) (hD : 0 < D) (hk : 0 < k) :
    ∃ oB : ℝ, 0 < oB ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
        [IsManifold (𝓡 3) ∞ M] [T2Space M]
        {g : RiemannianMetric 3 M} (N : d9 g), N.epsilon ≤ oB →
      ∀ (g0 : k5) (R h : ℝ), 0 < R → 0 < h →
      ∀ (sphere : C(aZ, g0.metric.ball 0 R))
        (transport : C(g0.metric.ball 0 R, M)),
      (∀ x, N.connection.aF (transport x) ≤ K / h ^ 2) →
      (∀ x y, g.edist (transport x) (transport y) < ENNReal.ofReal (h * D)) →
      ContMDiff (𝓡 2) (𝓡 3) ∞ (transport.comp sphere) →
      (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) (transport.comp sphere) z)) →
      (∀ z, ∀ u v : TangentSpace (𝓡 2) z,
        let f := transport.comp sphere
        let Df := mfderiv (𝓡 2) (𝓡 3) f z
        0 < g.inner (f z) (Df u) (Df u) * g.inner (f z) (Df v) (Df v) -
          (g.inner (f z) (Df u) (Df v)) ^ 2 →
          k / h ^ 2 < N.connection.oH (f z) (Df u) (Df v)) →
      Disjoint (range transport) N.lK := by
  have h2K : 0 < 2 * K := by positivity
  obtain ⟨ds, hds, hscalar⟩ := wI3
  obtain ⟨db, hdb, adr⟩ := wIV h2K hD
  obtain ⟨dn, hdn, ach⟩ := wH9 (div_pos hk h2K)
  refine ⟨min ds (min db dn), lt_min hds (lt_min hdb hdn), ?_⟩
  intro M _ _ _ _ g N cQ g0 R h hR hh sphere transport b2d hdiam hf ajq adH
  apply disjoint_left.mpr
  rintro y ⟨x, rfl⟩ hx
  have hc := hscalar N (cQ.trans (min_le_left _ _)) (transport x)
    (N.abQ hx)
  have hcenter : N.connection.aF N.center ≤ (2 * K) / h ^ 2 := by
    have aEM := mul_le_mul_of_nonneg_left (b2d x) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_div_assoc] at aEM
    exact hc.le.trans aEM
  have bdS : N.connection.aF N.center * h ^ 2 ≤ 2 * K :=
    (le_div_iff₀ (sq_pos_of_pos hh)).mp hcenter
  have hmem (y) : transport y ∈ N.carrier :=
    adr N (cQ.trans ((min_le_right _ _).trans (min_le_left _ _)))
      h hh bdS (transport x) hx (hdiam x y)
  apply ach N (cQ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    g0 R hR sphere transport hmem hf ajq
  intro z u v
  dsimp only
  intro acN
  have aar := adH z u v ((wIa N _ _ _).mp acN)
  have aiA := wIb N
    (div_nonneg hk.le (sq_nonneg h)) hcenter aar
  have hquot : (k / h ^ 2) / ((2 * K) / h ^ 2) = k / (2 * K) := by
    field_simp
  rwa [hquot] at aiA
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 16
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance ae9L : Qi
    (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9M : Qo ℝ
    (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae9N : Qi
    (afh 3) := Prod.normedAddCommGroup
noncomputable local instance ae9O : Qo ℝ
    (afh 3) := Prod.normedSpace
theorem poJ
    {g0 : k5} (S : agj g0)
    {theta : ℝ} (lX : theta < 1)
    {length : ℝ} {center : E} (N : ah5 length center)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (bBR : c ≤ theta)
    (B : ℝ → E → aaT 3)
    (iJ : ∀ s ∈ Ico (0 : ℝ) c, ∀ z : aZ,
      ‖aax (B s) (ah5.azv N z) -
        aax (S.flow.metric s).jd
          (ah5.azv N z)‖ ≤ d / 2) :
    ∃ s0 : ℝ, s0 < c ∧ ∀ s ∈ Ico (0 : ℝ) c, s0 ≤ s → ∀ z : aZ,
      ‖aax (B s) (ah5.azv N z) -
        aax (S.flow.metric c).jd
          (ah5.azv N z)‖ ≤ d := by
  have hsub : Icc (0 : ℝ) theta ⊆ Ico (0 : ℝ) S.flow.base.lifetime := by
    rw [S.aNY]
    exact fun _ ht => ⟨ht.1, ht.2.trans_lt lX⟩
  have hcont : Qk (fun p : ℝ × aZ =>
      aax (S.flow.metric p.1).jd
        (ah5.azv N p.2)) (Icc (0 : ℝ) theta ×ˢ univ) :=
    (iqV (uniqueDiffOn_Ico 0 S.flow.base.lifetime)
      S.flow.base.flow).comp
        (continuous_fst.prodMk
          ((ah5.azv N).continuous.comp continuous_snd)).continuousOn
        (fun _ hp => ⟨hsub hp.1, mem_univ _⟩)
  obtain ⟨delta, hdelta, hmod⟩ := hcont.iqB
    isCompact_Icc isCompact_univ (half_pos hd)
  refine ⟨c - delta / 2, sub_lt_self c (half_pos hdelta), ?_⟩
  intro s hs htail z
  have hsc : |s - c| < delta := by
    rw [abs_of_neg (sub_neg.mpr hs.2)]
    linarith
  have oq := hmod s ⟨hs.1, hs.2.le.trans bBR⟩ c ⟨hc.le, bBR⟩ hsc z
    (mem_univ z)
  rw [dist_eq_norm] at oq
  calc
    _ ≤ ‖aax (B s) (ah5.azv N z) -
        aax (S.flow.metric s).jd
          (ah5.azv N z)‖ +
      ‖aax (S.flow.metric s).jd
          (ah5.azv N z) -
        aax (S.flow.metric c).jd
          (ah5.azv N z)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ d / 2 + d / 2 := add_le_add (iJ s hs z) oq.le
    _ = d := by ring
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
variable {n d : ℕ} [NeZero n] {M : Type*} [Qd M]
  [Qq M] [Qu M] [T3Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
theorem tlG [Jb M]
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qc (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ)
    (T : F →L[ℝ] ℝ) (X Y : F →L[ℝ] E)
    (e₁ e₂ : Qe E M)
    (he₁ : Qb (𝓡 n) (𝓡 n) ∞ e₁ e₁.source)
    (ckT : Qb (𝓡 n) (𝓡 n) ∞ e₁.symm e₁.target)
    (he₂ : Qb (𝓡 n) (𝓡 n) ∞ e₂ e₂.source)
    (eKg : Qb (𝓡 n) (𝓡 n) ∞ e₂.symm e₂.target) :
    Qj ℝ ∞
      (hz8 D S T X Y e₁ e₂)
      (c8F T X Y e₁ e₂) := by
  apply Poincare.Analysis.Calculus.gp3
  · intro z hz
    simpa only [eKf, hz8] using
      (tj0 D hc hk m5 S amW hcover T X Y e₁ e₂ hz)
  · exact tjZ D S amW hcover T X Y
      e₁ e₂ he₁ he₂
  · exact tkb D hc hk m5 S
      amW hcover T X Y e₁ e₂ he₁ ckT he₂ eKg
theorem tlH [Jb M]
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qc (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ)
    (e₁ e₂ : Qe E M)
    (he₁ : Qb (𝓡 n) (𝓡 n) ∞ e₁ e₁.source)
    (ckT : Qb (𝓡 n) (𝓡 n) ∞ e₁.symm e₁.target)
    (he₂ : Qb (𝓡 n) (𝓡 n) ∞ e₂ e₂.source)
    (eKg : Qb (𝓡 n) (𝓡 n) ∞ e₂.symm e₂.target) :
    Qj ℝ ∞
      (fun z : (ℝ × E) × E => aDy
        (fun q => aC1 D (S q)) z.1.1 (e₁ z.1.2) (e₂ z.2))
      ((Ioi 0 ×ˢ e₁.source) ×ˢ e₂.source) := by
  let L : Qa ℝ (Fin (Module.finrank ℝ ((ℝ × E) × E))) ≃L[ℝ]
      ((ℝ × E) × E) := (toEuclidean).symm
  let T := (ContinuousLinearMap.fst ℝ ℝ E).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × E) E).comp L.toContinuousLinearMap)
  let X := (ContinuousLinearMap.snd ℝ ℝ E).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × E) E).comp L.toContinuousLinearMap)
  let Y := (ContinuousLinearMap.snd ℝ (ℝ × E) E).comp L.toContinuousLinearMap
  have hs := tlG D hc hk m5 S amW hcover
    T X Y e₁ e₂ he₁ ckT he₂ eKg
  intro z hz
  have hz' : L.symm z ∈ c8F T X Y e₁ e₂ := by
    simpa [c8F, T, X, Y] using And.intro hz.1.1 ⟨hz.1.2, hz.2⟩
  have h := (hs.contDiffAt
    ((n8b T X Y e₁ e₂).mem_nhds hz')).comp z
      L.symm.contDiff.contDiffAt
  have h' : ContDiffWithinAt ℝ ∞
      (hz8 D S T X Y e₁ e₂ ∘ L.symm)
      (L.symm ⁻¹' c8F T X Y e₁ e₂) z := h.contDiffWithinAt
  convert h' using 1
  · simp [hz8, T, X, Y, Function.comp_def,
      L.apply_symm_apply]
  · ext a
    simp only [c8F, Set.mem_setOf_eq, Set.mem_preimage,
      T, X, Y, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ]
    have hLa : L.toContinuousLinearMap (L.symm a) = a := L.apply_symm_apply a
    rw [hLa]
    constructor
    · rintro ⟨⟨ht, hx⟩, hy⟩
      exact ⟨ht, hx, hy⟩
    · rintro ⟨ht, hx, hy⟩
      exact ⟨⟨ht, hx⟩, hy⟩
theorem fbQ [Jb M]
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qc (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ) :
    Qb ((𝓘(ℝ, ℝ).prod (𝓡 n)).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × M) × M => aDy
        (fun q => aC1 D (S q)) p.1.1 p.1.2 p.2)
      ((Ioi 0 ×ˢ univ) ×ˢ univ) := by
  intro p hp
  let c₁ := chartAt E p.1.2
  let c₂ := chartAt E p.2
  have hx : p.1.2 ∈ c₁.source := mem_chart_source E p.1.2
  have hy : p.2 ∈ c₂.source := mem_chart_source E p.2
  let z : (ℝ × E) × E := ((p.1.1, c₁ p.1.2), c₂ p.2)
  have hz : z ∈ ((Ioi 0 ×ˢ c₁.target) ×ˢ c₂.target) :=
    ⟨⟨hp.1.1, c₁.map_source hx⟩, c₂.map_source hy⟩
  have hs := (tlH D hc hk m5 S amW hcover
    c₁.symm c₂.symm contMDiffOn_chart_symm contMDiffOn_chart
    contMDiffOn_chart_symm contMDiffOn_chart).contDiffAt
      (((isOpen_Ioi.prod c₁.open_target).prod c₂.open_target).mem_nhds hz)
  have tlI : Qr (𝓡 n) (𝓡 n) ∞ c₁ p.1.2 :=
    (contMDiffOn_chart (I := 𝓡 n) (H := E) (x := p.1.2)).contMDiffAt
    (c₁.open_source.mem_nhds hx)
  have tlJ : Qr (𝓡 n) (𝓡 n) ∞ c₂ p.2 :=
    (contMDiffOn_chart (I := 𝓡 n) (H := E) (x := p.2)).contMDiffAt
    (c₂.open_source.mem_nhds hy)
  have hφ : Qr ((𝓘(ℝ, ℝ).prod (𝓡 n)).prod (𝓡 n))
      𝓘(ℝ, (ℝ × E) × E) ∞
      (fun q : (ℝ × M) × M => ((q.1.1, c₁ q.1.2), c₂ q.2)) p :=
    (contMDiffAt_fst.fst.prodMk_space (tlI.comp p contMDiffAt_fst.snd)).prodMk_space
      (tlJ.comp p contMDiffAt_snd)
  have h := hs.contMDiffAt.comp p hφ
  apply (h.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(continuous_fst.snd.tendsto p) (c₁.open_source.mem_nhds hx),
    (continuous_snd.tendsto p) (c₂.open_source.mem_nhds hy)] with q hqx hqy
  simp only [Function.comp_def, c₁.left_inv hqx, c₂.left_inv hqy]
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.aO.Dirichlet
open Boundary b40
variable {n : ℕ} [NeZero n] {M : Type*} [Qd M]
  [Qq M] [Qu M] [T3Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Jb M] {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem tiB
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qc (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB n (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    {f : M → ℝ} (hf : Qy f) (hfc : Ql f)
    {t : ℝ} (ht : 0 < t) (x : M) :
    Tendsto (fun j => ∫ y, aC1 D (S j) t x y * f y ∂g.e6)
      atTop (𝓝 (∫ y, aDy
        (fun j => aC1 D (S j)) t x y * f y ∂g.e6)) := by
  let K := fun j => aC1 D (S j)
  have hK := fun j => crM D (S j)
  have hm := fun (t : ℝ) (ht : 0 < t) (x y : M) =>
    D.dlb S amW ht x y
  have hb := fun (t : ℝ) (ht : 0 < t) (x y : M) => D.eKa
    (Nat.pos_of_ne_zero (NeZero.ne n)) hc hk m5 S amW hcover ht x y
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf
  apply tendsto_integral_of_dominated_convergence
    (fun y => B * aDy K t x y)
  · intro j
    exact (((hK j).fbR ht x).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  · exact (mass hK hm hb ht x).1.const_mul B
  · intro j
    filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hK j).nonneg t ht x y)]
    calc
      _ ≤ K j t x y * B := mul_le_mul_of_nonneg_left (hB y) ((hK j).nonneg t ht x y)
      _ ≤ aDy K t x y * B :=
        mul_le_mul_of_nonneg_right (hy7 hb j ht x y)
          ((norm_nonneg (f y)).trans (hB y))
      _ = _ := mul_comm _ _
  · exact ae_of_all _ fun y => (eo0 hm hb ht x y).mul_const (f y)
theorem tiC
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qc (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB n (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    (e : Qe E M)
    (he : Qb (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qb (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {V K : Set E} (hV : IsOpen V) (hVc : Qp (closure V))
    (hVs : closure V ⊆ e.source) (hK : Qp K) (hKV : K ⊆ V)
    (hconv : Convex ℝ K)
    {f : M → ℝ} (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfc : Ql f) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → ∀ x ∈ interior K,
      ‖fderiv ℝ (fun z => (∫ y, aDy
        (fun j => aC1 D (S j)) t (e z) y * f y ∂g.e6) -
        f (e z)) x‖ ≤ C * t := by
  obtain ⟨C, hC, hbound⟩ := tiD
    D e he hei hV hVc hVs hK hKV f 1
  have hcompact : Qp (tsupport f ∪ e '' closure V) :=
    hfc.isCompact.union (hVc.image_of_continuousOn (e.continuousOn.mono hVs))
  obtain ⟨j₀, hj₀⟩ := hcompact.elim_directed_cover Ω (fun j => (S j).isOpen)
    (by rw [hcover]; exact subset_univ _) amW.directed_le
  refine ⟨C, hC, ?_⟩
  intro t ht x hx
  let L : ℝ≥0 := ⟨C * t, mul_nonneg hC.le ht.le⟩
  let U := fun j z =>
    (∫ y, aC1 D (S j) t (e z) y * f y ∂g.e6) - f (e z)
  let F := fun z => (∫ y, aDy
    (fun j => aC1 D (S j)) t (e z) y * f y ∂g.e6) - f (e z)
  have abE (z : E) : Tendsto (fun j => U j z) atTop (𝓝 (F z)) :=
    (tiB D hc hk m5 S amW hcover
      hf.continuous hfc ht (e z)).sub_const (f (e z))
  have zO : ∀ᶠ j in atTop, LipschitzOnWith L (U j) K := by
    filter_upwards [eventually_ge_atTop j₀] with j hj
    have aor := hj₀.trans (amW hj)
    let φ : aep D (Ω j) := ⟨f, hf, hfc, fun y hy => aor (Or.inl hy)⟩
    have hVΩ : e '' V ⊆ Ω j := fun y hy => aor (Or.inr ((image_mono subset_closure) hy))
    have hrep (z : E) : U j z =
        av1 D (S j) 0 t ht (toDomainL2 D (Ω j) (φ : aeI D (Ω j)))
          (e z) - f (e z) := by
      dsimp [U]
      congr 1
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω j) (fun y hy => by
        rw [(crM D (S j)).d4F
          t ht (e z) y (Or.inr hy), zero_mul])]
      simp only [cfb D (S j) ht]
      exact fbS D (S j) t ht (e z) φ
    have hsmooth : Qj ℝ ∞ (U j) V := by
      rw [show U j = _ from funext hrep]
      apply contMDiffOn_iff_contDiffOn.mp
      exact ((fbT D (S j) 0 t ht _).sub hf.contMDiffOn).comp
        (he.mono (subset_closure.trans hVs)) (fun z hz => hVΩ ⟨z, hz, rfl⟩)
    apply hconv.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hsmooth.contDiffAt (hV.mem_nhds (hKV hz))).differentiableAt (by simp))
    intro z hz
    change ‖fderiv ℝ (U j) z‖ ≤ C * t
    rw [show U j = _ from funext hrep]
    simpa only [norm_iteratedFDeriv_one] using hbound (S j) hVΩ φ rfl ht z hz
  have tiE : LipschitzOnWith L F K := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro y hy z hz
    apply le_of_tendsto ((abE y).dist (abE z))
    filter_upwards [zO] with j hj
    exact hj.dist_le_mul y hy z hz
  exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hx) tiE
end PoincareMT.aO.Dirichlet
end
end
section
open Set Filter Metric Topology
open scoped Topology Manifold ContDiff
noncomputable section
namespace PoincareMT.q6
variable {n : ℕ} {M : Type*} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem nTL
    {d : ℕ} {e : M → Qa ℝ (Fin d)}
    (he : Qm (𝓡 n) (𝓡 d) ∞ e) (yA : aKE (n := n) e) :
    ∀ p, Function.Injective (mfderiv (𝓡 n) (𝓡 d) e p) := by
  intro p u v huv
  obtain ⟨b, hb, L, hL⟩ := yA p
  apply (isInvertible_mfderiv_extChartAt hb).injective
  have hchain (w : Qc (𝓡 n) p) :
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b) p w =
        L (mfderiv (𝓡 n) (𝓡 d) e p w) := by
    rw [← hL.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n)]
    have h := mfderiv_comp_apply p
      L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt ((he p).mdifferentiableAt (by simp)) w
    erw [mfderiv_eq_fderiv, L.fderiv] at h
    change (mfderiv (𝓡 n) (𝓡 n) (fun q => L (e q)) p w : EuclideanSpace ℝ (Fin n)) = _
    exact h
  rw [hchain, hchain, huv]
theorem sLb
    {d : ℕ} {e : M → Qa ℝ (Fin d)} (he : Qy e)
    (hei : IsEmbedding e) (f : ℕ → C(aW, M)) (v : C(aW, M))
    (hvalue : Qw (fun j => e ∘ f j) (e ∘ v) atTop) :
    Tendsto f atTop (𝓝 v) := by
  let E : C(M, Qa ℝ (Fin d)) := ⟨e, he⟩
  have h := ContinuousMap.tendsto_of_tendstoLocallyUniformly
    (F := fun j => E.comp (f j)) (f := E.comp v) hvalue
  exact (E.isInducing_postcomp (X := aW) hei.isInducing).tendsto_nhds_iff.mpr h
theorem nTM
    (f : ℕ → C(aW, M)) (v : C(aW, M))
    (hlim : Tendsto f atTop (𝓝 v))
    (a : C(unitInterval × aW, M))
    {K : Set (unitInterval × aW)} (hK : Qp K)
    {U : Set (M × M)} (hU : IsOpen U)
    (hpair : ∀ x ∈ K, (v x.2, a x) ∈ U) :
    ∀ᶠ j in atTop, ∀ x ∈ K, (f j x.2, a x) ∈ U := by
  let Φ : C(aW, M) → C(unitInterval × aW, M × M) := fun F =>
    ⟨fun x => (F x.2, a x), (F.continuous.comp continuous_snd).prodMk a.continuous⟩
  have hΦ : Qy Φ := ContinuousMap.continuous_of_continuous_uncurry Φ
    ((continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd)).prodMk
      (a.continuous.comp continuous_snd))
  exact ContinuousMap.tendsto_nhds_compactOpen.mp (hΦ.continuousAt.tendsto.comp hlim)
    K hK U hU hpair
open scoped Bundle in
theorem nTN [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) {d : ℕ} {e : M → Qa ℝ (Fin d)}
    (he : Qm (𝓡 n) (𝓡 d) ∞ e) (yA : aKE (n := n) e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : aW → M), Qm (𝓡 2) (𝓡 n) 1 f →
      ∀ z w : aW, g.cV (f z) (mfderiv (𝓡 2) (𝓡 n) f z w) ≤
        C * ‖fderiv ℝ (e ∘ f) z‖ * ‖w‖ := by
  obtain ⟨c, hc, hbound⟩ := nTO g e he
    (nTL he yA)
  refine ⟨(Real.sqrt c)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hc), ?_⟩
  intro f hf z w
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let W := mfderiv (𝓡 2) (𝓡 n) f z w
  have h := hbound (f z) W
  have hchain := mfderiv_comp_apply z ((he (f z)).mdifferentiableAt (by simp))
    ((hf z).mdifferentiableAt one_ne_zero) w
  rw [mfderiv_eq_fderiv] at hchain
  rw [← hchain] at h
  have hw : g.inner (f z) W W = ‖W‖ ^ 2 := real_inner_self_eq_norm_sq W
  rw [hw] at h
  have hs : Real.sqrt c * ‖W‖ ≤ ‖fderiv ℝ (e ∘ f) z w‖ := by
    have hsq : (Real.sqrt c * ‖W‖) ^ 2 ≤ ‖fderiv ℝ (e ∘ f) z w‖ ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt hc.le]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  have ho := (fderiv ℝ (e ∘ f) z).le_opNorm w
  change ‖W‖ ≤ _
  calc
    ‖W‖ ≤ (‖fderiv ℝ (e ∘ f) z‖ * ‖w‖) / Real.sqrt c :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hc)).mpr (by
        simpa only [mul_comm] using hs.trans ho)
    _ = _ := by ring
theorem sLc [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) {d : ℕ} {e : M → Qa ℝ (Fin d)}
    (he : Qm (𝓡 n) (𝓡 d) ∞ e) (yA : aKE (n := n) e)
    (f : ℕ → aW → M) (hf : ∀ j, Qm (𝓡 2) (𝓡 n) 1 (f j))
    {v : aW → M} (hv : Qm (𝓡 2) (𝓡 n) 1 v)
    (nQ : Qw (fun j => fderiv ℝ (e ∘ f j))
      (fderiv ℝ (e ∘ v)) atTop)
    {K : Set aW} (hK : Qp K) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ j in atTop, ∀ z ∈ K, ∀ w : aW,
      g.cV (f j z) (mfderiv (𝓡 2) (𝓡 n) (f j) z w) ≤ L * ‖w‖ := by
  obtain ⟨C, hC, hbound⟩ := nTN g he yA
  have auN : Qt ℝ 1 (e ∘ v) :=
    contMDiff_iff_contDiff.mp ((he.of_le (by simp)).comp hv)
  obtain ⟨T, hT⟩ := hK.exists_bound_of_continuousOn
    (auN.continuous_fderiv one_ne_zero).continuousOn
  have hu : TendstoUniformlyOn (fun j => fderiv ℝ (e ∘ f j))
      (fderiv ℝ (e ∘ v)) atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      nQ.tendstoLocallyUniformlyOn
  refine ⟨C * (max T 0 + 1), mul_pos hC (by positivity), ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 (by norm_num)] with j hj
  intro z hz w
  have hd := hj z hz
  have ht : ‖fderiv ℝ (e ∘ f j) z‖ ≤ max T 0 + 1 := by
    have hn := norm_le_norm_add_norm_sub (fderiv ℝ (e ∘ v) z) (fderiv ℝ (e ∘ f j) z)
    rw [dist_eq_norm] at hd
    linarith [(hT z hz).trans (le_max_left T 0)]
  exact (hbound (f j) (hf j) z w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hC.le) (norm_nonneg w))
theorem sLd [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) {d : ℕ} {e : M → Qa ℝ (Fin d)}
    (he : Qm (𝓡 n) (𝓡 d) ∞ e) (yA : aKE (n := n) e)
    {f : aW → M} (hf : Qm (𝓡 2) (𝓡 n) 1 f)
    {K : Set aW} (hK : Qp K) :
    ∃ L : ℝ, 0 < L ∧ ∀ z ∈ K, ∀ w : aW,
      g.cV (f z) (mfderiv (𝓡 2) (𝓡 n) f z w) ≤ L * ‖w‖ := by
  obtain ⟨C, hC, hbound⟩ := nTN g he yA
  have auN : Qt ℝ 1 (e ∘ f) :=
    contMDiff_iff_contDiff.mp ((he.of_le (by simp)).comp hf)
  obtain ⟨T, hT⟩ := hK.exists_bound_of_continuousOn
    (auN.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨C * (max T 0 + 1), mul_pos hC (by positivity), fun z hz w => ?_⟩
  exact (hbound f hf z w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hT z hz).trans (by linarith [le_max_left T 0])) hC.le)
      (norm_nonneg w))
theorem sLe
    {Y : Type*} [Qd Y] {F : unitInterval × aW → Y}
    (hF : Qy F) {U : Set Y} (hU : IsOpen U) {R : ℝ} (hR : 0 < R)
    (agL : ∀ t : unitInterval, ∀ z : aW, ‖z‖ = R → F (t, z) ∈ U) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ t : unitInterval, ∀ z : aW,
      R - epsilon < ‖z‖ → ‖z‖ < R + epsilon → F (t, z) ∈ U := by
  have hc : (univ : Set unitInterval) ×ˢ sphere (0 : aW) R ⊆ F ⁻¹' U := by
    rintro ⟨t, z⟩ hz
    exact agL t z (by simpa only [mem_sphere_zero_iff_norm] using hz.2)
  obtain ⟨T, V, _, hV, hT, hsV, hTV⟩ := generalized_tube_lemma
    isCompact_univ (isCompact_sphere (0 : aW) R) (hU.preimage hF) hc
  obtain ⟨delta, hdelta, hdV⟩ :=
    (isCompact_sphere (0 : aW) R).exists_thickening_subset_open hV hsV
  let epsilon := min (R / 2) delta
  have hepsilon : 0 < epsilon := lt_min (half_pos hR) hdelta
  refine ⟨epsilon, hepsilon, ?_⟩
  intro t z hlo hhi
  have hr : 0 < ‖z‖ := by
    have he := min_le_left (R / 2) delta
    dsimp only [epsilon] at hlo
    linarith
  let p := (R / ‖z‖) • z
  have hp : p ∈ sphere (0 : aW) R := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hr.le)]
    exact div_mul_cancel₀ R hr.ne'
  have hd : dist z p = |‖z‖ - R| := by
    rw [dist_eq_norm]
    have heq : z - p = (1 - R / ‖z‖) • z := by simp only [p, sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, ← abs_of_pos hr, ← abs_mul]
    congr 1
    field_simp
    rw [abs_of_pos hr]
    ring
  have hdist : dist z p < delta := by
    rw [hd]
    exact (abs_lt.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩).trans_le
      (min_le_right (R / 2) delta)
  exact hTV ⟨hT (mem_univ t), hdV (Metric.mem_thickening_iff.mpr ⟨p, hp, hdist⟩)⟩
end PoincareMT.q6
end
end
section
open Set Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem sNt [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) {d : ℕ} (e : M → Qa ℝ (Fin d))
    (he : Qm (𝓡 n) (𝓡 d) ∞ e) (hei : IsClosedEmbedding e)
    (f : ℕ → aW → M) (hf : ∀ j, Qm (𝓡 2) (𝓡 n) ∞ (f j))
    (zQ : ∀ j z, agl g (f j) z ≤ 1 / 2) :
    ∃ (v : C(aW, M)) (k : ℕ → ℕ) (C : NNReal), StrictMono k ∧
      (∀ j, LipschitzWith C (e ∘ f j)) ∧
      (∀ j z, ‖fderiv ℝ (e ∘ f j) z‖ ≤ C) ∧
      Tendsto (fun j => (⟨f (k j), (hf (k j)).continuous⟩ : C(aW, M)))
        atTop (𝓝 v) ∧
      Qw (fun j => e ∘ f (k j)) (e ∘ v) atTop := by
  obtain ⟨B, hB, hd⟩ := gmM g e (he.of_le (by simp))
  let C : NNReal := ⟨Real.sqrt (2 * B), Real.sqrt_nonneg _⟩
  have hfd (j : ℕ) (z : aW) : ‖fderiv ℝ (e ∘ f j) z‖ ≤ C := by
    have h0 := hd (f j) ((hf j).of_le (by simp)) z 0
    have h1 := hd (f j) ((hf j).of_le (by simp)) z 1
    have hop := jhx (fderiv ℝ (e ∘ f j) z)
    have hnorm := norm_nonneg (fderiv ℝ (e ∘ f j) z)
    have yT : (C : ℝ) ^ 2 = 2 * B := Real.sq_sqrt (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (zQ j z) hB, C.coe_nonneg]
  have hfc (j : ℕ) : Qt ℝ ∞ (e ∘ f j) := contMDiff_iff_contDiff.mp (he.comp (hf j))
  have zO (j : ℕ) : LipschitzWith C (e ∘ f j) :=
    lipschitzWith_of_nnnorm_fderiv_le ((hfc j).differentiable (by simp)) (hfd j)
  have bVS : Equicontinuous (fun j => e ∘ f j) :=
    (LipschitzWith.uniformEquicontinuous _ C zO).equicontinuous
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn he.continuous.continuousOn
  let : T2Space (UniformOnFun aW (Qa ℝ (Fin d)) {K | Qp K}) :=
    UniformOnFun.t2Space_of_covering (by
      apply eq_univ_iff_forall.mpr
      intro z
      exact mem_sUnion.mpr ⟨{z}, isCompact_singleton, mem_singleton z⟩)
  let J : ℕ → C(aW, Qa ℝ (Fin d)) := fun j =>
    ⟨e ∘ f j, (hfc j).continuous⟩
  have fEd : Equicontinuous (fun v : range J => (v.1 : aW → _)) := by
    have hJ : (fun v : range J => (fun z => J v.2.choose z)) =
        (fun v : range J => (v.1 : aW → _)) := by
      funext v z
      exact congrArg (fun w : C(aW, Qa ℝ (Fin d)) => w z) v.2.choose_spec
    rw [← hJ]
    exact bVS.comp fun v : range J => v.2.choose
  have hc : Qp (closure (range J)) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := ContinuousMap.toFun) (fun _ h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
      (fun K _ => fEd.equicontinuousOn K) (by
        intro K _ z _
        refine ⟨Metric.closedBall 0 A, isCompact_closedBall _ _, ?_⟩
        rintro _ ⟨j, rfl⟩
        simpa only [mem_closedBall_zero_iff, J, ContinuousMap.coe_mk,
          Function.comp_apply] using hA (f j z) (mem_univ _))
  obtain ⟨u, _, k, hk, hlim⟩ := hc.tendsto_subseq
    (fun j => subset_closure (mem_range_self j))
  have ht := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
  have hrange (z) : u z ∈ range e := hei.isClosed_range.mem_of_tendsto
    (ht.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z))
    (Eventually.of_forall fun j => mem_range_self (f (k j) z))
  let v : aW → M := fun z => hei.isEmbedding.toHomeomorph.symm ⟨u z, hrange z⟩
  have hev : e ∘ v = u := by
    funext z
    exact congrArg Subtype.val (hei.isEmbedding.toHomeomorph.apply_symm_apply ⟨u z, hrange z⟩)
  have hv : Qy v := hei.isEmbedding.continuous_iff.mpr (hev ▸ u.continuous)
  refine ⟨⟨v, hv⟩, k, C, hk, zO, hfd, ?_, ?_⟩
  · apply (ContinuousMap.isEmbedding_postcomp
      (⟨e, he.continuous⟩ : C(M, Qa ℝ (Fin d))) hei.isEmbedding).tendsto_nhds_iff.mpr
    apply ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr
    change TendstoLocallyUniformly (fun j => e ∘ f (k j)) (e ∘ v) atTop
    simpa only [hev, J, ContinuousMap.coe_mk, Function.comp_apply] using! ht
  · simpa only [ContinuousMap.coe_mk, hev, J, Function.comp_apply] using! ht
omit [Qg (𝓡 n) ∞ M] in
theorem nTF
    {d : ℕ} (e : M → Qa ℝ (Fin d)) (yA : aKE (n := n) e)
    (f : ℕ → C(aW, M)) (f0 : C(aW, M))
    (hlim : Tendsto f atTop (𝓝 f0)) (a : aW) :
    ∃ (b : M) (L : Qa ℝ (Fin d) →L[ℝ] Qa ℝ (Fin n)) (r R : ℝ),
      0 < r ∧ 0 < R ∧
      Metric.closedBall ((extChartAt (𝓡 n) b) (f0 a)) r ⊆ (extChartAt (𝓡 n) b).target ∧
      (∀ z ∈ Metric.closedBall a R,
        f0 z ∈ (extChartAt (𝓡 n) b).source ∧
        (extChartAt (𝓡 n) b) (f0 z) ∈ Metric.ball ((extChartAt (𝓡 n) b) (f0 a)) r ∧
        (fun q => L (e q)) =ᶠ[𝓝 (f0 z)] (extChartAt (𝓡 n) b)) ∧
      ∀ᶠ j in atTop, ∀ z ∈ Metric.closedBall a R,
        f j z ∈ (extChartAt (𝓡 n) b).source ∧
        (extChartAt (𝓡 n) b) (f j z) ∈ Metric.ball ((extChartAt (𝓡 n) b) (f0 a)) r ∧
        (fun q => L (e q)) =ᶠ[𝓝 (f j z)] (extChartAt (𝓡 n) b) := by
  obtain ⟨b, hb, L, hL⟩ := yA (f0 a)
  let c := extChartAt (𝓡 n) b
  let W := interior {q : M | L (e q) = c q} ∩ c.source
  have hW : IsOpen W := isOpen_interior.inter (isOpen_extChartAt_source b)
  have hbW : f0 a ∈ W := ⟨mem_interior_iff_mem_nhds.mpr hL, hb⟩
  have hcb : c (f0 a) ∈ c.target := c.map_source hb
  have iJ : ∀ᶠ y in 𝓝 (c (f0 a)), y ∈ c.target ∧ c.symm y ∈ W := by
    have hcs : ContinuousAt c.symm (c (f0 a)) :=
      (continuousOn_extChartAt_symm b).continuousAt ((isOpen_extChartAt_target b).mem_nhds hcb)
    have hx : c.symm (c (f0 a)) ∈ W := by rwa [c.left_inv hb]
    filter_upwards [(isOpen_extChartAt_target b).mem_nhds hcb,
      hcs.preimage_mem_nhds (hW.mem_nhds hx)] with y hy hyW
    exact ⟨hy, hyW⟩
  obtain ⟨s, hs, hsB⟩ := Metric.mem_nhds_iff.mp iJ
  let r := s / 2
  have hr : 0 < r := half_pos hs
  have hball (y : Qa ℝ (Fin n))
      (hy : y ∈ Metric.closedBall (c (f0 a)) r) : y ∈ c.target ∧ c.symm y ∈ W :=
    hsB ((Metric.mem_closedBall.mp hy).trans_lt (by dsimp [r]; linarith))
  let V := c.source ∩ c ⁻¹' Metric.ball (c (f0 a)) r
  have hV : IsOpen V := (continuousOn_extChartAt b).isOpen_inter_preimage
    (isOpen_extChartAt_source b) Metric.isOpen_ball
  have hbV : f0 a ∈ V := ⟨hb, Metric.mem_ball_self hr⟩
  have adX {x : M} (hx : x ∈ V) : x ∈ c.source ∧
      c x ∈ Metric.ball (c (f0 a)) r ∧ (fun q => L (e q)) =ᶠ[𝓝 x] c := by
    have hxW : x ∈ W := by
      have h := (hball (c x) (Metric.ball_subset_closedBall hx.2)).2
      rwa [c.left_inv hx.1] at h
    refine ⟨hx.1, hx.2, ?_⟩
    filter_upwards [isOpen_interior.mem_nhds hxW.1] with y hy
    exact interior_subset (s := {q : M | L (e q) = c q}) hy
  have hsource : ∀ᶠ z in 𝓝 a, f0 z ∈ V :=
    f0.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hbV)
  obtain ⟨S, hS, hSB⟩ := Metric.mem_nhds_iff.mp hsource
  let R := S / 2
  have hR : 0 < R := half_pos hS
  have hlocal : MapsTo f0 (Metric.closedBall a R) V := by
    intro z hz
    exact hSB ((Metric.mem_closedBall.mp hz).trans_lt (by dsimp [R]; linarith))
  have htail : ∀ᶠ j in atTop, MapsTo (f j) (Metric.closedBall a R) V :=
    hlim (ContinuousMap.eventually_mapsTo (isCompact_closedBall _ _) hV hlocal)
  refine ⟨b, L, r, R, hr, hR, fun y hy => (hball y hy).1,
    fun z hz => adX (hlocal hz), ?_⟩
  exact htail.mono fun j hj z hz => adX (hj hz)
end PoincareMT.q6
end
end
section
open Set Filter
open scoped Topology Manifold ContDiff
noncomputable section
namespace PoincareMT.q6
open ah8
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local instance aeX1 : Qi (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeX2 : Qo ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeX3 :
    Qi (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeX4 :
    Qo ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def c7L (u : aW → E) (x : aW) (i j : Fin 2) : E :=
  fderiv ℝ (fun y => fderiv ℝ u y (b i)) x (b j)
private theorem sNr
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : aW → E) (x d : aW)
    (hG : Qx ℝ G (u x)) (hu : ContDiffAt ℝ 2 u x)
    (hsym : ∀ v w, G (u x) v w = G (u x) w v) :
    fderiv ℝ (fun y => ∑ k : Fin 2,
      G (u y) (fderiv ℝ u y (b k)) (fderiv ℝ u y (b k))) x d =
        ∑ k : Fin 2, fderiv ℝ G (u x) (fderiv ℝ u x d)
          (fderiv ℝ u x (b k)) (fderiv ℝ u x (b k)) +
        2 * ∑ k : Fin 2, G (u x) (fderiv ℝ u x (b k))
          (fderiv ℝ (fun y => fderiv ℝ u y (b k)) x d) := by
  have hdu (k : Fin 2) : Qx ℝ (fun y => fderiv ℝ u y (b k)) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hGu := hG.hasFDerivAt.comp x (hu.differentiableAt (by norm_num)).hasFDerivAt
  have hq := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => (hGu.clm_apply (hdu k).hasFDerivAt).clm_apply (hdu k).hasFDerivAt)
  have hqd := hq.fderiv
  simp only [Function.comp_apply] at hqd
  rw [hqd]
  simp only [Fin.sum_univ_two, add_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.flip_apply]
  rw [hsym (fderiv ℝ (fun y => fderiv ℝ u y (b 0)) x d),
    hsym (fderiv ℝ (fun y => fderiv ℝ u y (b 1)) x d)]
  ring
def crf (G : E →L[ℝ] E →L[ℝ] ℝ)
    (v : Fin 2 → E) (H : Fin 2 → Fin 2 → E) (d : ℝ) : E :=
  (2 / d) • ∑ i : Fin 2, ∑ k : Fin 2, (G (v k) (H k i)) • v i
def dMS (Gamma : E →L[ℝ] E →L[ℝ] E)
    (G : E →L[ℝ] E →L[ℝ] ℝ) (DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (v : Fin 2 → E) (lambda : ℝ) (dxJ : Fin 2 → ℝ) (d c : ℝ) : E :=
  -(∑ i : Fin 2, Gamma (v i) (v i)) - (c / d) •
    ∑ i : Fin 2, ((∑ k : Fin 2, DG (v i) (v k) (v k)) -
      (∑ k : Fin 2, G (v k) (v k)) * dxJ i / lambda) • v i
set_option maxHeartbeats 1200000 in
theorem sNs
    (Gamma : E → E →L[ℝ] E →L[ℝ] E)
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u : aW → E)
    (lambda : aW → ℝ) (x : aW) {rho c : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hG : DifferentiableAt ℝ G (u x))
    (aaY : DifferentiableAt ℝ lambda x) (hl : 0 < lambda x) (jD : 0 < rho)
    (hsym : ∀ v w, G (u x) v w = G (u x) w v)
    (hpos : ∀ v, 0 ≤ G (u x) v v)
    (heq : let q := fun y => (∑ k : Fin 2,
        G (u y) (fderiv ℝ u y (b k)) (fderiv ℝ u y (b k))) / lambda y
      ∑ i : Fin 2, aco Gamma u
        (fun y => (rho ^ 2 + q y) ^ c • fderiv ℝ u y (b i)) (b i) x = 0) :
    let v := fun i : Fin 2 => fderiv ℝ u x (b i)
    let H := c7L u x
    let d := rho ^ 2 * lambda x + ∑ k : Fin 2, G (u x) (v k) (v k)
    (∑ i : Fin 2, H i i) + c • crf (G (u x)) v H d =
      dMS (Gamma (u x)) (G (u x)) (fderiv ℝ G (u x)) v (lambda x)
        (fun i => fderiv ℝ lambda x (b i)) d c := by
  let Q := fun y => ∑ k : Fin 2,
    G (u y) (fderiv ℝ u y (b k)) (fderiv ℝ u y (b k))
  let q := fun y => Q y / lambda y
  let v := fun i : Fin 2 => fderiv ℝ u x (b i)
  let H := c7L u x
  let d := rho ^ 2 * lambda x + Q x
  have hdu (k : Fin 2) : DifferentiableAt ℝ (fun y => fderiv ℝ u y (b k)) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hQ : DifferentiableAt ℝ Q x := DifferentiableAt.fun_sum (u := Finset.univ)
    (fun k _ => (((hG.comp x (hu.differentiableAt (by norm_num))).clm_apply
      (hdu k)).clm_apply (hdu k)))
  have hlinv := (hasDerivAt_inv hl.ne').comp_hasFDerivAt x aaY.hasFDerivAt
  have hqd := hQ.hasFDerivAt.mul hlinv
  have hq : DifferentiableAt ℝ q x := by
    simpa only [q, div_eq_mul_inv, Pi.mul_apply, Function.comp_apply] using! hqd.differentiableAt
  have a3W : 0 ≤ Q x := Finset.sum_nonneg fun k _ => hpos _
  have hd : 0 < d := by dsimp [d]; positivity
  have aiL : 0 < rho ^ 2 + q x := by
    have := div_nonneg a3W hl.le
    dsimp [q]
    positivity
  have ht := nUx Gamma u (e := q) (rho := rho) (c := c)
    (b 0) (b 1) hq hu aiL (by simpa only [Fin.sum_univ_two, q, Q] using heq)
  have cyx (i : Fin 2) : fderiv ℝ q x (b i) =
      ((∑ k : Fin 2, fderiv ℝ G (u x) (v i) (v k) (v k)) +
        2 * ∑ k : Fin 2, G (u x) (v k) (H k i)) / lambda x -
        Q x * fderiv ℝ lambda x (b i) / lambda x ^ 2 := by
    have fEe : q = Q * ((fun y => y⁻¹) ∘ lambda) := by
      funext y
      simp only [q, Pi.mul_apply, Function.comp_apply, div_eq_mul_inv]
    rw [fEe, hqd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
    rw [sNr G u x (b i) hG hu hsym]
    change _ = ((∑ k : Fin 2, fderiv ℝ G (u x) (v i) (v k) (v k)) +
      2 * ∑ k : Fin 2, G (u x) (v k) (H k i)) / lambda x -
        Q x * fderiv ℝ lambda x (b i) / lambda x ^ 2
    dsimp only [v, H, c7L]
    ring
  have hc (i : Fin 2) : c / (rho ^ 2 + q x) * fderiv ℝ q x (b i) =
      c / d * ((∑ k : Fin 2, fderiv ℝ G (u x) (v i) (v k) (v k)) -
        Q x * fderiv ℝ lambda x (b i) / lambda x) +
      c * (2 / d) * ∑ k : Fin 2, G (u x) (v k) (H k i) := by
    rw [cyx]
    dsimp only [q, d]
    field_simp [hl.ne', hd.ne']
    ring
  change (∑ i : Fin 2, H i i) + c • crf (G (u x)) v H d =
    dMS (Gamma (u x)) (G (u x)) (fderiv ℝ G (u x)) v (lambda x)
      (fun i => fderiv ℝ lambda x (b i)) d c
  simp only [aco] at ht
  change (H 0 0 + Gamma (u x) (v 0) (v 0)) +
    (H 1 1 + Gamma (u x) (v 1) (v 1)) = _ at ht
  simp only [smul_add, smul_smul, neg_mul] at ht
  rw [hc 0, hc 1] at ht
  calc
    _ = ((H 0 0 + Gamma (u x) (v 0) (v 0)) +
      (H 1 1 + Gamma (u x) (v 1) (v 1))) +
      c • crf (G (u x)) v H d -
        (Gamma (u x) (v 0) (v 0) + Gamma (u x) (v 1) (v 1)) := by
          simp only [Fin.sum_univ_two]
          abel
    _ = _ := by
      rw [ht]
      simp only [crf, dMS, Fin.sum_univ_two,
        smul_add, smul_smul, Q, v]
      module
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qd M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
def dxD (g : RiemannianMetric n M) (alpha : ℝ)
    (f : aZ → M) : Prop :=
  ∀ (p : aZ) (b : M) (z : aW),
    f ((chartAt aW p).symm z) ∈ (extChartAt (𝓡 n) b).source →
    let v := f ∘ (chartAt aW p).symm
    let u := extChartAt (𝓡 n) b ∘ v
    let Gamma := abq.aaZ
      (g.c7 (extChartAt (𝓡 n) b).symm)
    let w := fun y => (1 + 2 * agl g v y / alG y) ^ (alpha - 1)
    ∑ i : Fin 2, ah8.aco Gamma u
      (fun y => w y • fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (EuclideanSpace.basisFun (Fin 2) ℝ i) z = 0
structure jho (g : RiemannianMetric n M)
    (f : ℕ → aZ → M) where
  dimension : ℕ
  observation : M → Qa ℝ (Fin dimension)
  sJW : Qm (𝓡 n) (𝓡 dimension) ∞ observation
  sJX : IsClosedEmbedding observation
  sJY : aKE (n := n) observation
  sphere : aZ → M
  smooth : Qm (𝓡 2) (𝓡 n) ∞ sphere
  nonconstant : ∃ p q : aZ, sphere p ≠ sphere q
  harmonic : ceB g sphere
  jhp : aOV g sphere ≤
    sInf (aGY g ''
      {h | Qm (𝓡 2) (𝓡 n) 1 h ∧ ¬ aFp h})
  retained : ¬ aFp sphere ∨
    ∃ (k : ℕ → ℕ) (center : ℕ → aZ) (scale : ℕ → ℝ),
      StrictMono k ∧ (∀ j, 0 < scale j) ∧ Tendsto scale atTop (𝓝 0) ∧
      let v := fun j z => f (k j) ((chartAt aW (center j)).symm (scale j • z))
      Qw (fun j => observation ∘ v j)
        (observation ∘ sphere ∘ aeJ) atTop ∧
      Qw (fun j => fderiv ℝ (observation ∘ v j))
        (fderiv ℝ (observation ∘ sphere ∘ aeJ)) atTop ∧
      ∀ R : ℝ, 0 < R →
        Tendsto (fun j => ∫ z in Metric.ball (0 : aW) R, abV g (v j) z)
          atTop (𝓝 (∫ z in Metric.ball (0 : aW) R, a3S g sphere z))
def nTi (g : RiemannianMetric n M) : Prop :=
  ∀ (alpha : ℕ → ℝ) (f : ℕ → aZ → M),
    Tendsto alpha atTop (𝓝 1) →
    (∀ j, 1 ≤ alpha j ∧ alpha j ≤ 33 / 32) →
    (∀ j, Qm (𝓡 2) (𝓡 n) ∞ (f j)) →
    (∀ j, ¬ aFp (f j)) →
    (∀ j (h : aZ → M), Qm (𝓡 2) (𝓡 n) ∞ h →
      ¬ aFp h →
      aMi g (alpha j) (f j) ≤ aMi g (alpha j) h) →
    (∀ j, dxD g (alpha j) (f j)) →
    Nonempty (jho g f)
end PoincareMT.q6
end
end
section
open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Elliptic.Iteration
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem nTw {O : Set Plane}
    {p : Fin 2 → Plane → ℝ} {H : Fin 2 → Fin 2 → Plane → ℝ}
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict O))
    (hH : ∀ i, MemLp (H i i) 2 (volume.restrict O))
    (hw : ∀ i, aaK i (H i i) (p i) O) :
    bBZ O p (fun x => -(∑ i : Fin 2, H i i x)) := by
  intro φ hφ hφc hφO
  have hi (i) := enH
    ((hp i).locallyIntegrable (by norm_num)) hφ hφc i
  have hj (i) := buY ((hH i).locallyIntegrable (by norm_num)) hφ hφc
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [neg_mul, Finset.sum_mul]
  rw [integral_neg, integral_finsetSum _ (fun i _ => hj i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hw i φ hφ hφc hφO
theorem sMK :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧
      ∀ {u : Plane → ℝ} {p : Fin 2 → Plane → ℝ} {H : Fin 2 → Fin 2 → Plane → ℝ},
      MemLp u 2 (volume.restrict (Metric.ball 0 1)) →
      (∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 1))) →
      (∀ i, aaK i (p i) u (Metric.ball 0 1)) →
      (∀ i j, MemLp (H i j) 2 (volume.restrict (Metric.ball 0 1))) →
      (∀ i j, aaK j (H i j) (p i) (Metric.ball 0 1)) →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
        aJ5 H (Metric.ball 0 r) ≤
          A * r ^ 2 * aJ5 H (Metric.ball 0 1) +
            B * ∫ x in Metric.ball 0 1, (∑ i : Fin 2, H i i x) ^ 2 := by
  obtain ⟨A, B, hA, hB, hbound⟩ := sKi
  refine ⟨A, B, hA, hB, ?_⟩
  intro u p H hu hp hw hH hwH r hr hr1
  let O : Set Plane := Metric.ball 0 1
  let g : Plane → ℝ := fun x => -(∑ i : Fin 2, H i i x)
  let G : Plane → ℝ := O.indicator g
  have hg : MemLp g 2 (volume.restrict O) :=
    (memLp_finsetSum _ (fun i _ => hH i i)).neg
  have hG : MemLp G 2 volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr hg
  have faf : MemLp G 2 (RiemannianMetric.aFI 2).e6 := by
    simpa only [RiemannianMetric.d3F] using hG
  let F : Lp ℝ 2 (RiemannianMetric.aFI 2).e6 := faf.toLp G
  have hFG : (F : Plane → ℝ) =ᵐ[volume] G := by
    simpa only [RiemannianMetric.d3F] using faf.coeFn_toLp
  have hF : (F : Plane → ℝ) =ᵐ[volume.restrict O] g := by
    filter_upwards [hFG.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx xQ
    exact hx.trans (indicator_of_mem xQ g)
  have heq : bBZ O p F := by
    intro φ hφ hφc hφO
    rw [nTw hp (fun i => hH i i) (fun i => hwH i i) φ hφ hφc hφO]
    apply integral_congr_ae
    filter_upwards [hF] with x hx using congrArg (fun t => t * φ x) hx.symm
  have hnorm : ‖F‖ ^ 2 = ∫ x in O, (∑ i : Fin 2, H i i x) ^ 2 := by
    change ‖faf.toLp G‖ ^ 2 = _
    rw [Lp.norm_toLp, cYk faf,
      RiemannianMetric.d3F]
    have hind : (fun x => G x ^ 2) = O.indicator (fun x => g x ^ 2) := by
      ext x
      by_cases hx : x ∈ O <;> simp [G, hx]
    rw [hind, integral_indicator Metric.isOpen_ball.measurableSet]
    simp only [g, neg_sq]
    rfl
  have kF : Metric.ball (0 : Plane) (1 / 2) ⊆ O := Metric.ball_subset_ball (by norm_num)
  have h := hbound F hu hp hw
    (fun i j => (hH i j).mono_measure (Measure.restrict_mono kF le_rfl))
    (fun i j => (hwH i j).restrict Metric.isOpen_ball kF) heq r hr hr1
  rw [hnorm] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (g8S kF hH) (show 0 ≤ A * r ^ 2 by positivity)) le_rfl)
theorem kLg {m : ℕ} {S : Set Plane}
    {H : Fin 2 → Fin 2 → Plane → Qa ℝ (Fin m)}
    (hH : ∀ i j, MemLp (H i j) 2 (volume.restrict S)) :
    aJ5 H S =
      ∑ a : Fin m, aJ5 (fun i j x => H i j x a) S := by
  have hcomp (a : Fin m) (i j : Fin 2) :
      MemLp (fun x => H i j x a) 2 (volume.restrict S) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hH i j)
  have hint (a : Fin m) := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => (hcomp a i j).integrable_sq))
  simp only [aJ5, Real.norm_eq_abs, sq_abs]
  rw [← integral_finsetSum _ (fun a _ => hint a)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∑ i : Fin 2, ∑ a : Fin m, ∑ j : Fin 2, H i j x a ^ 2 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm
theorem sJF :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ (m : ℕ)
      {u : Plane → Qa ℝ (Fin m)}
      {p : Fin 2 → Plane → Qa ℝ (Fin m)}
      {H : Fin 2 → Fin 2 → Plane → Qa ℝ (Fin m)},
      MemLp u 2 (volume.restrict (Metric.ball 0 1)) →
      (∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 1))) →
      (∀ i a, aaK i (fun x => p i x a) (fun x => u x a) (Metric.ball 0 1)) →
      (∀ i j, MemLp (H i j) 2 (volume.restrict (Metric.ball 0 1))) →
      (∀ i j a, aaK j (fun x => H i j x a) (fun x => p i x a)
        (Metric.ball 0 1)) →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
        aJ5 H (Metric.ball 0 r) ≤
          A * r ^ 2 * aJ5 H (Metric.ball 0 1) +
            B * ∫ x in Metric.ball 0 1, ‖∑ i : Fin 2, H i i x‖ ^ 2 := by
  obtain ⟨A, B, hA, hB, hbound⟩ := sMK
  refine ⟨A, B, hA, hB, ?_⟩
  intro m u p H hu hp hw hH hwH r hr hr1
  have hcomp (a : Fin m) (i j : Fin 2) :
      MemLp (fun x => H i j x a) 2 (volume.restrict (Metric.ball 0 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hH i j)
  have hscalar (a : Fin m) := hbound ((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hu)
    (fun i => (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hp i))
    (fun i => hw i a) (hcomp a) (fun i j => hwH i j a) r hr hr1
  have hsub : Metric.ball (0 : Plane) r ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (by linarith)
  have hsum (a : Fin m) : MemLp (fun x => ∑ i : Fin 2, H i i x a) 2
      (volume.restrict (Metric.ball 0 1)) := memLp_finsetSum _ (fun i _ => hcomp a i i)
  have r8 (x : Plane) (a : Fin m) :
      (∑ i : Fin 2, H i i x) a = ∑ i : Fin 2, H i i x a := by
    exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) a) (fun i : Fin 2 => H i i x) Finset.univ
  have htrace : (∫ x in Metric.ball 0 1, ‖∑ i : Fin 2, H i i x‖ ^ 2) =
      ∑ a : Fin m, ∫ x in Metric.ball 0 1, (∑ i : Fin 2, H i i x a) ^ 2 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq, r8]
    exact integral_finsetSum _ (fun a _ => (hsum a).integrable_sq)
  rw [kLg
      (fun i j => (hH i j).mono_measure (Measure.restrict_mono hsub le_rfl)),
    kLg hH, htrace]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => hscalar a
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qd M] [T3Space M]
  [Qs M] [Nonempty M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [NoncompactSpace M]
theorem nQk
    (g : RiemannianMetric 3 M) (D : aO g)
    (hcomplete : mC g)
    (hpos : D.bR0) :
    letI := g.toMetricSpace
    ∃ (p o : M) (c : ℝ),
      Poincare.Riemannian.ayY.aDP o c = {p} ∧
      jgf g ({p} : Set M) := by
  classical
  let := g.toMetricSpace
  let p := Classical.arbitrary M
  have hsec : D.ahW := hpos.nonnegative
  obtain ⟨R, _, hSne, _, _, _, kJd, hshift, jgg⟩ :=
    g.sDD D hcomplete hsec
      (fun _ _ => rfl) p (c := 1) zero_lt_one
  let S := {x ∈ Poincare.Riemannian.ayY.aDP p 1 |
    R ≤ Metric.infDist x (Poincare.Riemannian.ayY.aDP p 1)ᶜ}
  change S.Nonempty at hSne
  change interior S = ∅ at kJd
  change S = Poincare.Riemannian.ayY.aDP p (1 - R) at hshift
  change jgf g S at jgg
  have hsub : S.Subsingleton := by
    rw [hshift] at kJd ⊢
    exact g.sDE D hcomplete hsec
      (fun _ _ => rfl) hpos p (1 - R) kJd
  obtain ⟨q, hq⟩ := hSne
  have bHA : S = {q} := Set.Subset.antisymm
    (fun y hy => mem_singleton_iff.mpr (hsub hy hq)) (singleton_subset_iff.mpr hq)
  exact ⟨q, p, 1 - R, hshift.symm.trans bHA,
    by simpa only [jgf, ← bHA] using jgg⟩
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
open Poincare.Topology.Plane.Curves
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qd S]
  [Qf Plane S] [Qg (𝓡 2) ∞ S]
omit [Qg (𝓡 2) ∞ S] in
theorem kR3
    (F C : Qe Plane S) (b : Qv (Fin 3) ℝ Plane)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hC : Qb (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : Qb (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    {i j : Fin 3} (hij : i ≠ j) {p q : Plane} (hpq : p ≠ q)
    (acW : segment ℝ p q ⊆ C.source)
    (himage : (fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)) '' Icc (0 : ℝ) 1 ⊆
      C '' segment ℝ p q)
    (hpoint : F (b i) = C p) :
    ∃ r : ℝ, 0 < r ∧ anp F b i j =
      r • (mfderiv (𝓡 2) (𝓡 2) C p (q - p)) := by
  let γ : ℝ → S := fun t => C (AffineMap.lineMap p q t)
  let η : ℝ → S := fun t => F (AffineMap.lineMap (b i) (b j) t)
  let e := C.symm.trans m8.toHomeomorph.toOpenPartialHomeomorph
  let p' := m8 p
  let v' := m8 (q - p)
  have hp : p ∈ C.source := acW (left_mem_segment ℝ p q)
  have hv : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hmap (t : ℝ) : C (p + t • (q - p)) = γ t := by
    simp only [γ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have htarget (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p + t • (q - p) ∈ C.source := by
    apply acW
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, by simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩
  have hη (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Qr 𝓘(ℝ, ℝ) (𝓡 2) ∞ η t :=
    (dkR F b hF hFi hb i j ht).1
  have hmaps : MapsTo η (Icc (0 : ℝ) 1)
      ((fun t : ℝ => C (p + t • (q - p))) '' Icc (0 : ℝ) 1) := by
    intro t ht
    obtain ⟨z, hz, he⟩ := himage (mem_image_of_mem η ht)
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    refine ⟨s, hs, ?_⟩
    change C (p + s • (q - p)) = η t
    rw [hmap]
    exact he
  have tfB : Qb (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source :=
    m8.contDiff.contMDiff.comp_contMDiffOn
      (hCi.mono (fun _ hx => hx.1))
  have kR6 (t : ℝ) : e.symm (p' + t • v') = γ t := by
    change C (m8.symm (m8 p +
      t • m8 (q - p))) = γ t
    rw [map_add, map_smul, m8.symm_apply_apply,
      m8.symm_apply_apply, hmap]
  have jms (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p' + t • v' ∈ e.target := by
    refine ⟨mem_univ _, ?_⟩
    change m8.symm (m8 p +
      t • m8 (q - p)) ∈ C.source
    simpa only [map_add, map_smul, m8.symm_apply_apply] using htarget t ht
  have hv' : v' ≠ 0 := by
    exact fun h => hv (m8.injective (h.trans (map_zero _).symm))
  obtain ⟨φ, hφ, tfC, heq, huniq⟩ := aO.jk6
    e tfB p' v' hv' jms hη (by simpa only [kR6, hmap] using hmaps)
  have heq' : EqOn η (γ ∘ φ) (Icc (0 : ℝ) 1) := by
    intro t ht
    simpa only [Function.comp_apply, kR6] using heq t ht
  have hzero : φ 0 = 0 := by
    apply huniq 0 (by simp) 0 (by simp)
    rw [kR6]
    simpa only [γ, η, AffineMap.lineMap_apply_zero] using hpoint
  have fFP : InjOn η (Icc (0 : ℝ) 1) := by
    intro s hs t ht he
    apply AffineMap.lineMap_injective ℝ (b.ind.injective.ne hij)
    apply F.injOn
      (hb ((convex_convexHull ℝ (range b)).lineMap_mem
        (subset_convexHull ℝ _ (mem_range_self i))
        (subset_convexHull ℝ _ (mem_range_self j)) hs))
      (hb ((convex_convexHull ℝ (range b)).lineMap_mem
        (subset_convexHull ℝ _ (mem_range_self i))
        (subset_convexHull ℝ _ (mem_range_self j)) ht)) he
  have eJN : InjOn φ (Icc (0 : ℝ) 1) := by
    intro s hs t ht he
    apply fFP hs ht
    rw [heq' hs, heq' ht, Function.comp_apply, Function.comp_apply, he]
  have hcont : Qk φ (Icc (0 : ℝ) 1) :=
    fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn φ (Icc (0 : ℝ) 1) := by
    rcases hcont.strictMonoOn_of_injOn_Icc' zero_le_one eJN with hm | hm
    · exact hm
    · have hn := hm (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1) zero_lt_one
      have hp := (tfC (by simp : (1 : ℝ) ∈ Icc 0 1)).1
      rw [hzero] at hn
      exact (not_lt_of_ge hp hn).elim
  have hdiff : DifferentiableAt ℝ φ 0 := (hφ 0 (by simp)).differentiableAt (by simp)
  have hnonneg : 0 ≤ deriv φ 0 := by
    have h := hmono.monotoneOn.derivWithin_nonneg (x := 0)
    rwa [hdiff.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (by simp))] at h
  have hCp := (hC.contMDiffAt (C.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hd : Qn (fun t : ℝ => AffineMap.lineMap p q t) (q - p) 0 := by
    simpa only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, one_smul, id_eq]
      using ((hasDerivAt_id (0 : ℝ)).smul_const (q - p)).add_const p
  have kR7 : Qh (𝓡 2) (𝓡 2) C (AffineMap.lineMap p q (0 : ℝ)) := by
    simpa only [AffineMap.lineMap_apply_zero] using hCp
  have hγ : Qh 𝓘(ℝ, ℝ) (𝓡 2) γ 0 :=
    kR7.comp 0 hd.differentiableAt.mdifferentiableAt
  have aev := jk7 hγ
    ((hη 0 (by simp)).mdifferentiableAt (by simp)) hdiff hzero heq'
  have hne : deriv φ 0 ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at aev
    exact cPg F b hF hFi hb hij aev
  refine ⟨deriv φ 0, lt_of_le_of_ne hnonneg hne.symm, ?_⟩
  have h := congrArg (fun L => L 1) (mfderiv_comp (0 : ℝ)
    (by simpa using hCp) hd.differentiableAt.mdifferentiableAt)
  dsimp only [TangentSpace] at h aev ⊢
  simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
  rw [AffineMap.lineMap_apply_zero] at h
  exact aev.trans (congrArg (fun v => deriv φ 0 • v) h)
theorem dNX (c : Qv (Fin 3) ℝ Plane) (v : Plane) :
    v = (c.coord 1).linear v • (c 1 - c 0) +
      (c.coord 2).linear v • (c 2 - c 0) := by
  have hc := c.linear_combination_coord_eq_self (v + c 0)
  have hs := c.sum_coord_apply_eq_one (v + c 0)
  have he (k : Fin 3) : c.coord k (v + c 0) = (c.coord k).linear v + c.coord k (c 0) :=
    (c.coord k).map_vadd (c 0) v
  simp only [Fin.sum_univ_three, he, AffineBasis.coord_apply,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    if_true, if_false, add_zero] at hc hs
  have hz : (c.coord 0).linear v + 1 = 1 - (c.coord 1).linear v - (c.coord 2).linear v := by
    linarith
  rw [hz] at hc
  apply add_right_cancel (b := c 0)
  rw [← hc]
  module
theorem fFT
    (g : RiemannianMetric 2 S) (x : S) (c : Qv (Fin 3) ℝ Plane)
    (L : Plane →L[ℝ] Qc (𝓡 2) x) (v : Plane)
    (h1 : 0 < (c.coord 1).linear v) (h2 : 0 < (c.coord 2).linear v)
    (hne : L v ≠ 0) :
    g.agT x (L (c 1 - c 0)) (L (c 2 - c 0)) =
      g.agT x (L v) (L (c 1 - c 0)) +
      g.agT x (L v) (L (c 2 - c 0)) := by
  have he : L v = (c.coord 1).linear v • L (c 1 - c 0) +
      (c.coord 2).linear v • L (c 2 - c 0) := by
    conv_lhs => rw [dNX c v, map_add, map_smul, map_smul]
  have h := g.jlO x (L (c 1 - c 0))
    (L (c 2 - c 0)) h1.le h2.le (he ▸ hne)
  rw [← he, g.cYY x (L (c 1 - c 0)) (L v)] at h
  exact h
namespace ajc
variable {F : Qe Plane S} {lo : ℝ → ℝ}
  {a b ua wa ub wb ra rb : ℝ} (B : ajc F lo a b ua wa ub wb ra rb)
theorem tfD (i : Fin B.interface.count) {t : ℝ}
    (ht : t ∈ Icc (B.cut i.castSucc) (B.cut i.succ)) :
    0 < (B.crG i).linear (m8.symm
      (fderiv ℝ (B.cuts.coordinates B.acq B.ajT)
        (t, B.aur i t) (0, 1))) := by
  let Q := B.interface.aKJ B.acq B.ajT i
  let η := B.aur i t
  let x := Q.parameter.symm t
  let f : (ℝ × ℝ) → ℝ := fun q =>
    (B.cuts.coordinates B.acq B.ajT q).2 -
      B.interface.piece i (B.cuts.coordinates B.acq B.ajT q).1
  have htQ := Q.dk4 ht
  have fbK := Q.gpR ht
  have hz : η ∈ Ioo (-B.cuts.radius) B.cuts.radius :=
    (Q.ayI (Q.parameter.map_target htQ)).2
  have eJ5 : x ∈ B.domain := (Q.ayI (Q.parameter.map_target htQ)).1
  have hsource : (t, η) ∈ (B.cuts.coordinates B.acq B.ajT).source :=
    Q.fbL B.acq B.ajT
      ⟨ht, (Q.c8z ht).1.le, le_rfl⟩
  have aqP : Qt ℝ ∞ (B.interface.piece i) := by
    rw [(B.interface.piece i).decomp]
    exact (B.interface.piece i).linear.toContinuousLinearMap.contDiff.add contDiff_const
  have hc := (B.cuts.eoL B.acq B.ajT).contDiffAt
    ((B.cuts.coordinates B.acq B.ajT).open_source.mem_nhds hsource)
  have hfc : ContDiffAt ℝ ∞ f (t, η) := hc.snd.sub (aqP.contDiffAt.comp _ hc.fst)
  have hA := ((B.cuts.dNT η hz).contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt
    (by simp)
  have hB := ((B.cuts.dk6 η hz).contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt
    (by simp)
  have hlo := ((B.ajT x eJ5).contDiffAt (B.acq.mem_nhds eJ5)).differentiableAt
    (by simp)
  have hmap := Q.hu8 ht
  have hx : B.cuts.A η + t * (B.cuts.B η - B.cuts.A η) = x := congrArg Prod.fst hmap
  let v := deriv B.cuts.A η + t * (deriv B.cuts.B η - deriv B.cuts.A η)
  have aPC : Qn
      (fun z => B.cuts.A z + t * (B.cuts.B z - B.cuts.A z)) v η :=
    hA.hasDerivAt.add ((hB.hasDerivAt.sub hA.hasDerivAt).const_mul t)
  have hlo' : Qn lo (deriv lo x)
      (B.cuts.A η + t * (B.cuts.B η - B.cuts.A η)) := hx.symm ▸ hlo.hasDerivAt
  have hd : Qn (fun z => f (t, z))
      ((deriv lo x - (B.interface.piece i).linear 1) * v + 1) η := by
    convert! ((hlo'.comp η aPC).add (hasDerivAt_id η)).sub
      ((B.interface.piece i).hasDerivAt.comp η aPC) using 1
    · funext z
      simp [f, B.cuts.a33, b4Z]
    · ring
  have hfderiv : fderiv ℝ f (t, η) (0, 1) =
      (deriv lo x - (B.interface.piece i).linear 1) * v + 1 := by
    have hd' := (hfc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt η
      ((hasDerivAt_const η t).prodMk (hasDerivAt_id η))
    exact hd'.unique hd
  have mo : 0 < fderiv ℝ f (t, η) (0, 1) := by
    rw [hfderiv]
    have hp := B.interface.jmk i x fbK
    have hg : 0 < B.cuts.B η - B.cuts.A η := sub_pos.mpr (B.cuts.separated η hz)
    change 0 < dyA B.cuts.A B.cuts.B
      (x, (η, (B.interface.piece i).linear 1 - deriv lo x)) at hp
    unfold dyA at hp
    have hn := (div_pos_iff_of_pos_right (sq_pos_of_pos hg)).mp hp
    have hid :
        (1 - deriv B.cuts.A η * ((B.interface.piece i).linear 1 - deriv lo x)) *
            (B.cuts.B η - B.cuts.A η) -
          (x - B.cuts.A η) * ((deriv B.cuts.B η - deriv B.cuts.A η) *
            ((B.interface.piece i).linear 1 - deriv lo x)) =
        (B.cuts.B η - B.cuts.A η) *
          ((deriv lo x - (B.interface.piece i).linear 1) * v + 1) := by
      rw [← hx]
      dsimp [v]
      ring
    rw [hid] at hn
    exact (mul_pos_iff_of_pos_left hg).mp hn
  let l : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (B.crG i).comp
    m8.symm.toContinuousLinearMap.toLinearMap.toAffineMap
  let lc : (ℝ × ℝ) →ᴬ[ℝ] ℝ := ⟨l, l.continuous_of_finiteDimensional⟩
  have he : f = l ∘ B.cuts.coordinates B.acq B.ajT := by
    funext z
    simp [f, l, hv5, crK]
  rw [he] at mo
  change 0 < fderiv ℝ (lc ∘ B.cuts.coordinates B.acq B.ajT) (t, η) (0, 1) at mo
  rw [fderiv_comp _ lc.differentiableAt
    (hc.differentiableAt (by simp)), lc.fderiv] at mo
  exact mo
end ajc
namespace afO.aE6.azF
variable {D : afO (M := S)} {e : D.ajr} {R : D.regions}
  {C : Qe Plane S} {a b : ℝ}
  {G : D.aE6 e R C a b} {ua wa ub wb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  {δ ra rb : ℝ} (B : G.azF P δ ra rb)
theorem n60 (i : Fin B.faces.interface.count) :
    B.ajX i.castSucc ≠ B.ajX i.succ := by
  intro he
  have hh := congrArg (fun z : Plane => (G.frame z).1) he
  simp only [ajX, G.frame.apply_symm_apply] at hh
  exact (B.faces.interface.aof Fin.castSucc_lt_succ).ne hh
theorem kQS (i : Fin B.faces.interface.count)
    (k : Fin (B.faces.interface.count + 1)) (hk : k = i.castSucc ∨ k = i.succ) :
    G.frame.symm (B.faces.cuts.coordinates B.faces.acq B.faces.ajT
      (B.faces.cut k, B.faces.interface.height k)) = B.ajX k := by
  let Q := B.faces.interface.aKJ B.faces.acq B.faces.ajT i
  have ht : B.faces.cut k ∈ Icc (B.faces.cut i.castSucc) (B.faces.cut i.succ) := by
    rcases hk with rfl | rfl
    · exact left_mem_Icc.mpr (B.faces.aof Fin.castSucc_lt_succ).le
    · exact right_mem_Icc.mpr (B.faces.aof Fin.castSucc_lt_succ).le
  have u7 : Q.parameter.symm (B.faces.cut k) = B.faces.interface.cut k := by
    have h := Q.parameter.left_inv (Q.eoX (show
        B.faces.interface.cut k ∈ Icc (B.faces.interface.cut i.castSucc)
          (B.faces.interface.cut i.succ) from by
      rcases hk with rfl | rfl
      · exact left_mem_Icc.mpr (B.faces.interface.aof Fin.castSucc_lt_succ).le
      · exact right_mem_Icc.mpr (B.faces.interface.aof Fin.castSucc_lt_succ).le))
    rw [Q.map_eq] at h
    rcases hk with rfl | rfl
    · rwa [(B.faces.interface.d4D i).1] at h
    · rwa [(B.faces.interface.d4D i).2] at h
  have hh : B.faces.aur i (B.faces.cut k) = B.faces.interface.height k := by
    rcases hk with rfl | rfl
    · exact (B.faces.a1s i).1
    · exact (B.faces.a1s i).2
  have hp : B.faces.interface.piece i (B.faces.interface.cut k) =
      G.lower (B.faces.interface.cut k) + B.faces.interface.height k := by
    rcases hk with rfl | rfl
    · exact (B.faces.interface.ce8 i).1
    · exact (B.faces.interface.ce8 i).2
  have hmap := Q.hu8 ht
  change b4Z B.faces.cuts.A B.faces.cuts.B G.lower
    (B.faces.cut k, B.faces.aur i (B.faces.cut k)) = _ at hmap
  rw [hh, u7, hp] at hmap
  rw [B.faces.cuts.a33, hmap]
  rfl
theorem eoY (i : Fin B.faces.interface.count)
    (k : Fin (B.faces.interface.count + 1)) (hk : k = i.castSucc ∨ k = i.succ) :
    B.faces.vertex (k, true) = C (B.ajX k) := by
  simp only [ajc.vertex, if_true, B.faces.eJ7,
    d4B, m8.apply_symm_apply,
    B.kQS i k hk]
noncomputable def cyY (k : Fin (B.faces.interface.count + 1)) : Plane :=
  G.frame.symm (fderiv ℝ (B.faces.cuts.coordinates B.faces.acq B.faces.ajT)
    (B.faces.cut k, B.faces.interface.height k) (0, 1))
theorem fFY (i : Fin B.faces.interface.count)
    (k : Fin (B.faces.interface.count + 1)) (hk : k = i.castSucc ∨ k = i.succ) :
    0 < (B.aEr i).linear (B.cyY k) := by
  have ht : B.faces.cut k ∈ Icc (B.faces.cut i.castSucc) (B.faces.cut i.succ) := by
    rcases hk with rfl | rfl
    · exact left_mem_Icc.mpr (B.faces.aof Fin.castSucc_lt_succ).le
    · exact right_mem_Icc.mpr (B.faces.aof Fin.castSucc_lt_succ).le
  have hh : B.faces.aur i (B.faces.cut k) = B.faces.interface.height k := by
    rcases hk with rfl | rfl
    · exact (B.faces.a1s i).1
    · exact (B.faces.a1s i).2
  have h := B.faces.tfD i ht
  rw [hh] at h
  simpa [aEr, cyY] using h
theorem gpU
    (hC : Qb (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : Qb (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (i : Fin B.faces.interface.count) :
    B.faces.b4Y i = B.faces.interface.height i.succ •
      mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ) (B.cyY i.succ) := by
  let Q := B.faces.cuts.coordinates B.faces.acq B.faces.ajT
  let h := B.faces.interface.height i.succ
  let t := B.faces.cut i.succ
  let β : ℝ → Plane := fun s => G.frame.symm (Q (t, s * h))
  have ht : t ∈ Icc (B.faces.cut i.castSucc) (B.faces.cut i.succ) :=
    right_mem_Icc.mpr (B.faces.aof Fin.castSucc_lt_succ).le
  have hsource : (t, h) ∈ Q.source := by
    have hs := (B.faces.interface.aKJ B.faces.acq B.faces.ajT i).fbL
      B.faces.acq B.faces.ajT
        (show (t, B.faces.aur i t) ∈ {q : ℝ × ℝ |
          q.1 ∈ Icc (B.faces.cut i.castSucc) (B.faces.cut i.succ) ∧ 0 ≤ q.2 ∧
            q.2 ≤ B.faces.aur i q.1} from
          ⟨ht, ((B.faces.interface.aKJ B.faces.acq B.faces.ajT i).c8z ht).1.le,
            le_rfl⟩)
    simpa only [t, (B.faces.a1s i).2] using hs
  have hQ := ((B.faces.cuts.eoL B.faces.acq B.faces.ajT).contDiffAt
    (Q.open_source.mem_nhds hsource)).differentiableAt (by simp)
  have anc : Qn (fun s : ℝ => (t, s * h)) (0, h) 1 := by
    simpa using (hasDerivAt_const (1 : ℝ) t).prodMk ((hasDerivAt_id (1 : ℝ)).mul_const h)
  have hQ' : HasFDerivAt Q (fderiv ℝ Q (t, h)) (t, (1 : ℝ) * h) := by
    simpa only [one_mul] using hQ.hasFDerivAt
  have hβ := G.frame.symm.hasFDerivAt.comp_hasDerivAt (1 : ℝ)
    (hQ'.comp_hasDerivAt 1 anc)
  have hβ' : Qn β (h • B.cyY i.succ) 1 := by
    convert! hβ using 1
    symm
    change G.frame.symm (fderiv ℝ Q (t, h) (0, h)) = _
    have hh : ((0 : ℝ), h) = h • ((0 : ℝ), 1) := by ext <;> simp
    rw [hh, map_smul, map_smul]
    rfl
  have hpoint : β 1 = B.ajX i.succ := by
    simpa only [β, one_mul] using B.kQS i i.succ (Or.inr rfl)
  have hp : B.ajX i.succ ∈ C.source :=
    B.hwY i (right_mem_segment ℝ _ _)
  have hCp := (hC.contMDiffAt (C.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have kR7 : Qh (𝓡 2) (𝓡 2) C (β 1) := hpoint.symm ▸ hCp
  have hd := congrArg (fun L => L 1) (mfderiv_comp (1 : ℝ) kR7
    hβ'.differentiableAt.mdifferentiableAt)
  dsimp only [TangentSpace] at hd ⊢
  simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, hβ'.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, map_smul] at hd
  have hd' : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C ∘ β) 1 1 =
      h • mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ)
        (B.cyY i.succ) := by
    exact hd.trans (congrArg (fun z : Plane => h •
      (mfderiv (𝓡 2) (𝓡 2) C z (B.cyY i.succ) : Plane)) hpoint)
  rw [B.faces.ter
    (bH0 C G.frame hC hCi).1]
  convert! hd' using 1
theorem jmq
    (hC : Qb (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : Qb (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (i : Fin B.faces.interface.count) :
    ∃ r : ℝ, 0 < r ∧ B.faces.dyy i =
      r • mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.castSucc)
        (B.ajX i.succ - B.ajX i.castSucc) := by
  have hF := bH0 C G.frame hC hCi
  apply kR3
    (B.faces.adI (i, true)) C (B.faces.aa5 (i, true))
    (B.faces.ce5 hF.1 _) (B.faces.ckO hF.2 _)
    hC hCi (B.faces.bdy _) (by decide) (B.n60 i)
    (B.hwY i)
  · rw [B.hw5 i]
    have h := B.faces.ckQ (i, true) 0
    change ((B.faces.pair i).upper.boundary 0).map '' Icc (0 : ℝ) 1 = _ at h
    rw [h]
    simp [adz, AffineMap.lineMap_apply, add_comm]
  · rw [B.faces.b9s]
    exact B.eoY i i.castSucc (Or.inl rfl)
theorem jmr
    (hC : Qb (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : Qb (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (i : Fin B.faces.interface.count) :
    ∃ r : ℝ, 0 < r ∧ B.faces.dk3 i =
      r • mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ)
        (B.ajX i.castSucc - B.ajX i.succ) := by
  have hF := bH0 C G.frame hC hCi
  apply kR3
    (B.faces.adI (i, true)) C (B.faces.aa5 (i, true))
    (B.faces.ce5 hF.1 _) (B.faces.ckO hF.2 _)
    hC hCi (B.faces.bdy _) (by decide) (B.n60 i).symm
    (by simpa only [segment_symm] using B.hwY i)
  · rw [segment_symm, B.hw5 i]
    have h := B.faces.ckQ (i, true) 0
    change ((B.faces.pair i).upper.boundary 0).map '' Icc (0 : ℝ) 1 = _ at h
    rw [h]
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have he : adz (B.faces.aa5 (i, true) ((0 : Fin 3).succAbove 0))
        (B.faces.aa5 (i, true) ((0 : Fin 3).succAbove 1)) (1 - t) =
        AffineMap.lineMap (B.faces.aa5 (i, true) 1)
          (B.faces.aa5 (i, true) 2) (1 - t) := by
      simp [adz, AffineMap.lineMap_apply, add_comm]
    dsimp only [Function.comp_apply]
    rw [he]
    change B.faces.adI (i, true)
      (AffineMap.lineMap (B.faces.aa5 (i, true) 1) (B.faces.aa5 (i, true) 2) (1 - t)) = _
    rw [AffineMap.lineMap_apply_one_sub]
  · rw [B.faces.b9s]
    exact B.eoY i i.succ (Or.inr rfl)
theorem eJ6 (i : Fin B.faces.interface.count) (v : Plane) :
    (B.aEr i).linear v = (G.frame v).2 -
      (B.faces.interface.piece i).linear 1 * (G.frame v).1 := by
  have he : (B.faces.interface.piece i).linear (G.frame v).1 =
      (G.frame v).1 * (B.faces.interface.piece i).linear 1 := by
    simpa only [smul_eq_mul, mul_one] using
      (B.faces.interface.piece i).linear.map_smul (G.frame v).1 (1 : ℝ)
  change (m8 (m8.symm (G.frame v))).2 -
    (B.faces.interface.piece i).linear
      (m8 (m8.symm (G.frame v))).1 = _
  rw [m8.apply_symm_apply, he, mul_comm]
theorem n61 (i j : Fin B.faces.interface.count) :
    (B.aEr j).linear
      (B.ajX i.castSucc - B.ajX i.succ) =
      ((B.faces.interface.piece i).linear 1 - (B.faces.interface.piece j).linear 1) *
        (B.faces.interface.cut i.castSucc - B.faces.interface.cut i.succ) := by
  have hz : (B.aEr i).linear
      (B.ajX i.castSucc - B.ajX i.succ) = 0 := by
    change (B.aEr i).linear
      (B.ajX i.castSucc -ᵥ B.ajX i.succ) = 0
    rw [AffineMap.linearMap_vsub, vsub_eq_sub,
      B.d4E, B.eoN, sub_self]
  rw [B.eJ6] at hz ⊢
  simp only [map_sub, Prod.fst_sub, ajX, G.frame.apply_symm_apply] at hz ⊢
  linarith
theorem tfE (i j : Fin B.faces.interface.count) :
    (B.aEr i).linear
      (B.ajX j.succ - B.ajX j.castSucc) =
      ((B.faces.interface.piece j).linear 1 - (B.faces.interface.piece i).linear 1) *
        (B.faces.interface.cut j.succ - B.faces.interface.cut j.castSucc) := by
  have h := B.n61 j i
  rw [← neg_sub (B.ajX j.succ) (B.ajX j.castSucc), map_neg] at h
  linarith
theorem tfF
    (i j : Fin B.faces.interface.count) (hij : i.succ = j.castSucc)
    (σ : ℝ) (c : Qv (Fin 3) ℝ Plane)
    (hc1 : c.coord 1 = σ • B.aEr i)
    (hc2 : c.coord 2 = σ • B.aEr j)
    (hslope : 0 < σ * ((B.faces.interface.piece j).linear 1 -
      (B.faces.interface.piece i).linear 1)) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      B.ajX i.castSucc - B.ajX i.succ = r • (c 2 - c 0) ∧
      B.ajX j.succ - B.ajX i.succ = s • (c 1 - c 0) := by
  let u := B.ajX i.castSucc - B.ajX i.succ
  let v := B.ajX j.succ - B.ajX i.succ
  have hu1 : (c.coord 1).linear u = 0 := by
    rw [hc1]
    change σ * ((B.aEr i).linear
      (B.ajX i.castSucc -ᵥ B.ajX i.succ)) = 0
    rw [AffineMap.linearMap_vsub, vsub_eq_sub,
      B.d4E, B.eoN, sub_self, mul_zero]
  have hv2 : (c.coord 2).linear v = 0 := by
    rw [hc2]
    change σ * ((B.aEr j).linear
      (B.ajX j.succ -ᵥ B.ajX i.succ)) = 0
    rw [AffineMap.linearMap_vsub, vsub_eq_sub, hij,
      B.eoN, B.d4E, sub_self, mul_zero]
  have hu2 : 0 < (c.coord 2).linear u := by
    rw [hc2]
    change 0 < σ * (B.aEr j).linear u
    rw [B.n61]
    have j8 := B.faces.interface.aof (Fin.castSucc_lt_succ (i := i))
    nlinarith [mul_pos hslope (sub_pos.mpr j8)]
  have hv1 : 0 < (c.coord 1).linear v := by
    rw [hc1]
    change 0 < σ * (B.aEr i).linear v
    dsimp only [v]
    rw [hij, B.tfE]
    have j8 := B.faces.interface.aof (Fin.castSucc_lt_succ (i := j))
    nlinarith [mul_pos hslope (sub_pos.mpr j8)]
  refine ⟨(c.coord 2).linear u, (c.coord 1).linear v, hu2, hv1, ?_, ?_⟩
  · simpa only [hu1, zero_smul, zero_add] using dNX c u
  · simpa only [hv2, zero_smul, add_zero] using dNX c v
theorem n62
    (g : RiemannianMetric 2 S)
    (hC : ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (i j : Fin B.faces.interface.count) (hij : i.succ = j.castSucc)
    (σ : ℝ) (c : AffineBasis (Fin 3) ℝ Plane)
    (hc1 : c.coord 1 = σ • B.aEr i)
    (hc2 : c.coord 2 = σ • B.aEr j)
    (hslope : 0 < σ * ((B.faces.interface.piece j).linear 1 -
      (B.faces.interface.piece i).linear 1)) :
    let x := B.faces.vertex (i.succ, true)
    let L := mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ)
    g.agT x (B.faces.b4Y i) (B.faces.dk3 i) =
      g.agT x (B.faces.b4Y i) (L (c 2 - c 0)) ∧
    g.agT x (B.faces.b4Y i) (B.faces.dyy j) =
      g.agT x (B.faces.b4Y i) (L (c 1 - c 0)) := by
  obtain ⟨r, s, hr, hs, hu, hv⟩ := B.tfF i j hij σ c hc1 hc2 hslope
  obtain ⟨r', hr', hleft⟩ := B.jmr hC hCi i
  obtain ⟨s', hs', hright⟩ := B.jmq hC hCi j
  let L : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ)
  have hl : (B.faces.dk3 i : Plane) =
      r' • L (B.ajX i.castSucc - B.ajX i.succ) := hleft
  have hr : (B.faces.dyy j : Plane) =
      s' • L (B.ajX j.succ - B.ajX i.succ) := by
    have hp : (mfderiv (𝓡 2) (𝓡 2) C (B.ajX j.castSucc)
        (B.ajX j.succ - B.ajX j.castSucc) : Plane) =
        L (B.ajX j.succ - B.ajX i.succ) := by
      exact congrArg (fun k => (mfderiv (𝓡 2) (𝓡 2) C (B.ajX k)
        (B.ajX j.succ - B.ajX k) : Plane)) hij.symm
    exact hright.trans (congrArg (fun v : Plane => s' • v) hp)
  rw [hv, map_smul, smul_smul] at hr
  rw [hu, map_smul, smul_smul] at hl
  dsimp only
  constructor
  · rw [hl, g.cPf _ _ _ (mul_pos hr' (show 0 < r from by assumption))]
    rfl
  · rw [hr, g.cPf _ _ _ (mul_pos hs' hs)]
    rfl
theorem tfG
    (g : RiemannianMetric 2 S)
    (hC : ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (i j : Fin B.faces.interface.count) (hij : i.succ = j.castSucc)
    (hslope : (B.faces.interface.piece i).linear 1 < (B.faces.interface.piece j).linear 1)
    (c : AffineBasis (Fin 3) ℝ Plane)
    (hc1 : c.coord 1 = B.aEr i)
    (hc2 : c.coord 2 = B.aEr j) :
    let x := B.faces.vertex (i.succ, true)
    let L := mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ)
    g.agT x (B.faces.b4Y i) (B.faces.dk3 i) +
      g.agT x (B.faces.b4Y i) (B.faces.dyy j) =
        g.agT x (L (c 1 - c 0)) (L (c 2 - c 0)) := by
  have hang := B.n62 g hC hCi i j hij 1 c
    (by simpa only [one_smul] using hc1) (by simpa only [one_smul] using hc2)
    (by simpa only [one_mul] using sub_pos.mpr hslope)
  dsimp only at hang ⊢
  rw [hang.1, hang.2]
  let L : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ)
  let v := B.cyY i.succ
  have h1 : 0 < (c.coord 1).linear v := by
    rw [hc1]
    exact B.fFY i i.succ (Or.inr rfl)
  have h2 : 0 < (c.coord 2).linear v := by
    rw [hc2]
    exact B.fFY j i.succ (Or.inl hij)
  have hne : L v ≠ 0 := by
    intro hz
    have h := B.faces.n6n
      (bH0 C G.frame hC hCi).1
      (bH0 C G.frame hC hCi).2 i
    apply h
    rw [B.gpU hC hCi i]
    change B.faces.interface.height i.succ • L v = 0
    rw [hz, smul_zero]
  have hsplit := fFT g
    (B.faces.vertex (i.succ, true)) c L v h1 h2 hne
  dsimp only [TangentSpace] at hsplit ⊢
  rw [B.gpU hC hCi i,
    g.b9u _ _ _ (B.faces.interface.cGQ i.succ).1,
    g.b9u _ _ _ (B.faces.interface.cGQ i.succ).1]
  exact (add_comm _ _).trans hsplit.symm
theorem tfH
    (g : RiemannianMetric 2 S)
    (hC : ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (i j : Fin B.faces.interface.count) (hij : i.succ = j.castSucc)
    (hslope : (B.faces.interface.piece j).linear 1 < (B.faces.interface.piece i).linear 1)
    (c : AffineBasis (Fin 3) ℝ Plane)
    (hc1 : c.coord 1 = -B.aEr i)
    (hc2 : c.coord 2 = -B.aEr j) :
    let x := B.faces.vertex (i.succ, true)
    let L := mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ)
    g.agT x (B.faces.b4Y i) (B.faces.dk3 i) +
      g.agT x (B.faces.b4Y i) (B.faces.dyy j) =
        2 * Real.pi - g.agT x (L (c 1 - c 0)) (L (c 2 - c 0)) := by
  have hang := B.n62 g hC hCi i j hij (-1) c
    (by simpa only [neg_one_smul] using hc1) (by simpa only [neg_one_smul] using hc2)
    (by linarith)
  dsimp only at hang ⊢
  rw [hang.1, hang.2]
  let L : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ)
  let v := B.cyY i.succ
  have h1 : 0 < (c.coord 1).linear (-v) := by
    rw [hc1]
    change 0 < -(B.aEr i).linear (-v)
    rw [map_neg, neg_neg]
    exact B.fFY i i.succ (Or.inr rfl)
  have h2 : 0 < (c.coord 2).linear (-v) := by
    rw [hc2]
    change 0 < -(B.aEr j).linear (-v)
    rw [map_neg, neg_neg]
    exact B.fFY j i.succ (Or.inl hij)
  have hne : L (-v) ≠ 0 := by
    rw [map_neg, neg_ne_zero]
    intro hz
    have h := B.faces.n6n
      (bH0 C G.frame hC hCi).1
      (bH0 C G.frame hC hCi).2 i
    apply h
    rw [B.gpU hC hCi i]
    change B.faces.interface.height i.succ • L v = 0
    rw [hz, smul_zero]
  have hsplit := fFT g
    (B.faces.vertex (i.succ, true)) c L (-v) h1 h2 hne
  dsimp only [TangentSpace] at hsplit ⊢
  rw [L.map_neg v, g.cPh, g.cPh] at hsplit
  rw [B.gpU hC hCi i,
    g.b9u _ _ _ (B.faces.interface.cGQ i.succ).1,
    g.b9u _ _ _ (B.faces.interface.cGQ i.succ).1]
  change g.agT _ (L v) (L (c 2 - c 0)) +
    g.agT _ (L v) (L (c 1 - c 0)) =
      2 * Real.pi - g.agT _ (L (c 1 - c 0)) (L (c 2 - c 0))
  linarith
theorem s9S
    (g : RiemannianMetric 2 S)
    (hC : Qb (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : Qb (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (lines : (Fin B.faces.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    (i j : Fin B.faces.interface.count) (hij : i.succ = j.castSucc)
    (hslope : (B.faces.interface.piece j).linear 1 < (B.faces.interface.piece i).linear 1)
    (c : Qv (Fin 3) ℝ Plane) (hc0 : c 0 = B.ajX i.succ)
    (hc1 : c.coord 1 = -B.aEr i)
    (hc2 : c.coord 2 = -B.aEr j) :
    (∑ p : Fin B.faces.interface.count × Bool,
      afF g (B.faces.adI p)
        ((vE.single (B.faces.aa5 p) (B.faces.aa5 p).ind).ac7 (lines p))
        (C (c 0))) =
      g.agT (C (c 0))
        (mfderiv (𝓡 2) (𝓡 2) C (c 0) (c 1 - c 0))
        (mfderiv (𝓡 2) (𝓡 2) C (c 0) (c 2 - c 0)) := by
  have hF := bH0 C G.frame hC hCi
  have ayv := B.faces.kRY g hF.1 hF.2 lines i j hij
  have hang := B.tfH g hC hCi i j hij hslope c hc1 hc2
  dsimp only at hang
  have hv := B.eoY i i.succ (Or.inr rfl)
  rw [← hc0] at hv
  let angle : S → Plane → Plane → ℝ := fun x v w => g.agT x v w
  have hres : (∑ p : Fin B.faces.interface.count × Bool,
      afF g (B.faces.adI p)
        ((vE.single (B.faces.aa5 p) (B.faces.aa5 p).ind).ac7 (lines p))
        (B.faces.vertex (i.succ, true))) = angle (B.faces.vertex (i.succ, true))
          (mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ) (c 1 - c 0))
          (mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ) (c 2 - c 0)) := by
    dsimp only [angle]
    linarith
  have hd (k : Fin 3) : (mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ)
      (c k - c 0) : Plane) = mfderiv (𝓡 2) (𝓡 2) C (c 0) (c k - c 0) :=
    congrArg (fun z : Plane => (mfderiv (𝓡 2) (𝓡 2) C z (c k - c 0) : Plane)) hc0.symm
  rw [hv, hd 1, hd 2] at hres
  exact hres
theorem s9V
    (g : RiemannianMetric 2 S)
    (hC : Qb (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : Qb (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (lines : (Fin B.faces.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    (i j : Fin B.faces.interface.count) (hij : i.succ = j.castSucc)
    (hslope : (B.faces.interface.piece i).linear 1 < (B.faces.interface.piece j).linear 1)
    (c : Qv (Fin 3) ℝ Plane) (hc0 : c 0 = B.ajX i.succ)
    (hc1 : c.coord 1 = B.aEr i)
    (hc2 : c.coord 2 = B.aEr j) :
    (∑ p : Fin B.faces.interface.count × Bool,
      afF g (B.faces.adI p)
        ((vE.single (B.faces.aa5 p) (B.faces.aa5 p).ind).ac7 (lines p))
        (C (c 0))) =
      2 * Real.pi - g.agT (C (c 0))
        (mfderiv (𝓡 2) (𝓡 2) C (c 0) (c 1 - c 0))
        (mfderiv (𝓡 2) (𝓡 2) C (c 0) (c 2 - c 0)) := by
  have hF := bH0 C G.frame hC hCi
  have ayv := B.faces.kRY g hF.1 hF.2 lines i j hij
  have hang := B.tfG g hC hCi i j hij hslope c hc1 hc2
  dsimp only at hang
  have hv := B.eoY i i.succ (Or.inr rfl)
  rw [← hc0] at hv
  let angle : S → Plane → Plane → ℝ := fun x v w => g.agT x v w
  have hres : (∑ p : Fin B.faces.interface.count × Bool,
      afF g (B.faces.adI p)
        ((vE.single (B.faces.aa5 p) (B.faces.aa5 p).ind).ac7 (lines p))
        (B.faces.vertex (i.succ, true))) = 2 * Real.pi - angle (B.faces.vertex (i.succ, true))
          (mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ) (c 1 - c 0))
          (mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ) (c 2 - c 0)) := by
    dsimp only [angle]
    linarith
  have hd (k : Fin 3) : (mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ)
      (c k - c 0) : Plane) = mfderiv (𝓡 2) (𝓡 2) C (c 0) (c k - c 0) :=
    congrArg (fun z : Plane => (mfderiv (𝓡 2) (𝓡 2) C z (c k - c 0) : Plane)) hc0.symm
  rw [hv, hd 1, hd 2] at hres
  exact hres
theorem n63 (i : Fin B.faces.interface.count) :
    B.ajX i.succ - B.ajX i.castSucc =
      (B.faces.interface.cut i.succ - B.faces.interface.cut i.castSucc) •
        G.frame.symm (1, (B.faces.interface.piece i).linear 1) := by
  have hz : (B.aEr i).linear
      (B.ajX i.succ - B.ajX i.castSucc) = 0 := by
    change (B.aEr i).linear
      (B.ajX i.succ -ᵥ B.ajX i.castSucc) = 0
    rw [AffineMap.linearMap_vsub, vsub_eq_sub,
      B.eoN, B.d4E, sub_self]
  rw [B.eJ6] at hz
  simp only [map_sub, ajX, G.frame.apply_symm_apply, Prod.fst_sub, Prod.snd_sub] at hz
  apply G.frame.injective
  simp only [map_sub, map_smul, ajX, G.frame.apply_symm_apply]
  apply Prod.ext
  · simp
  · change _ = (B.faces.interface.cut i.succ - B.faces.interface.cut i.castSucc) *
      (B.faces.interface.piece i).linear 1
    simp only [Prod.snd_sub]
    linarith
theorem tfI
    (g : RiemannianMetric 2 S)
    (hC : Qb (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : Qb (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (i j : Fin B.faces.interface.count) (hij : i.succ = j.castSucc)
    (hslope : (B.faces.interface.piece i).linear 1 = (B.faces.interface.piece j).linear 1) :
    g.agT (B.faces.vertex (i.succ, true))
        (B.faces.b4Y i) (B.faces.dk3 i) +
      g.agT (B.faces.vertex (i.succ, true))
        (B.faces.b4Y i) (B.faces.dyy j) = Real.pi := by
  obtain ⟨r, hr, hleft⟩ := B.jmr hC hCi i
  obtain ⟨s, hs, hright⟩ := B.jmq hC hCi j
  let L : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) C (B.ajX i.succ)
  let u := G.frame.symm (1, (B.faces.interface.piece i).linear 1)
  let di := B.faces.interface.cut i.succ - B.faces.interface.cut i.castSucc
  let dj := B.faces.interface.cut j.succ - B.faces.interface.cut j.castSucc
  have hdi : 0 < di := sub_pos.mpr (B.faces.interface.aof (Fin.castSucc_lt_succ (i := i)))
  have hdj : 0 < dj := sub_pos.mpr (B.faces.interface.aof (Fin.castSucc_lt_succ (i := j)))
  have hld : B.ajX i.castSucc - B.ajX i.succ = -(di • u) := by
    rw [← B.n63 i]
    exact (neg_sub _ _).symm
  have hrd : B.ajX j.succ - B.ajX i.succ = dj • u := by
    rw [hij, B.n63 j]
    simp only [u, hslope, dj]
  have hl : (B.faces.dk3 i : Plane) = (r * di) • (-L u) := by
    change (B.faces.dk3 i : Plane) = r • L _ at hleft
    rw [hld, map_neg, map_smul, smul_neg, ← neg_smul, smul_smul] at hleft
    simpa only [neg_mul, neg_smul, smul_neg] using hleft
  have hp : (mfderiv (𝓡 2) (𝓡 2) C (B.ajX j.castSucc)
      (B.ajX j.succ - B.ajX j.castSucc) : Plane) =
      L (B.ajX j.succ - B.ajX i.succ) :=
    congrArg (fun k => (mfderiv (𝓡 2) (𝓡 2) C (B.ajX k)
      (B.ajX j.succ - B.ajX k) : Plane)) hij.symm
  have acX : (B.faces.dyy j : Plane) = (s * dj) • L u := by
    have he := hright.trans (congrArg (fun v : Plane => s • v) hp)
    rw [hrd, map_smul, smul_smul] at he
    exact he
  rw [hl, acX, g.cPf _ _ _ (mul_pos hr hdi),
    g.cPf _ _ _ (mul_pos hs hdj), g.eJQ]
  ring
theorem s9Y
    (g : RiemannianMetric 2 S)
    (hC : Qb (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : Qb (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (lines : (Fin B.faces.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    (i j : Fin B.faces.interface.count) (hij : i.succ = j.castSucc)
    (hslope : (B.faces.interface.piece i).linear 1 = (B.faces.interface.piece j).linear 1) :
    (∑ p : Fin B.faces.interface.count × Bool,
      afF g (B.faces.adI p)
        ((vE.single (B.faces.aa5 p) (B.faces.aa5 p).ind).ac7 (lines p))
        (C (B.ajX i.succ))) = Real.pi := by
  have hF := bH0 C G.frame hC hCi
  have ayv := B.faces.kRY g hF.1 hF.2 lines i j hij
  have hang := B.tfI g hC hCi i j hij hslope
  have hres : (∑ p : Fin B.faces.interface.count × Bool,
      afF g (B.faces.adI p)
        ((vE.single (B.faces.aa5 p) (B.faces.aa5 p).ind).ac7 (lines p))
        (B.faces.vertex (i.succ, true))) = Real.pi := by linarith
  rwa [B.eoY i i.succ (Or.inr rfl)] at hres
end afO.aE6.azF
end PoincareMT.Topology.Surface
end
end
section
open Set Classical
open scoped Manifold ContDiff Bundle Matrix
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.ajc
variable {S : Type*} [Qd S]
  [Qf (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
  {F : Qe Plane S}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
private theorem dk5 : B.agp.succ = Fin.last B.interface.count := by
  apply Fin.ext
  have hn := B.interface.count_pos
  simp only [agp, Fin.val_succ, Fin.val_last]
  omega
theorem n6p
    (w : (Fin B.interface.count × Bool) → Fin 3 → ℝ) (top : Bool) :
    (∑ p : Fin B.interface.count × Bool, ∑ k : Fin 3,
      if B.adI p (B.aa5 p k) = B.vertex (0, top)
      then w p k else 0) =
      if top then w (B.agr, true) 1
      else w (B.agr, false) 0 + w (B.agr, true) 0 := by
  have hstart (m : Fin B.interface.count) : m.castSucc = 0 ↔ m = B.agr := by
    change m.castSucc = B.agr.castSucc ↔ m = B.agr
    exact Fin.castSucc_inj
  simp_rw [B.jmh]
  cases top <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, cyU,
      Fin.reduceEq, if_true, if_false, Bool.false_eq_true, Prod.mk.injEq,
      and_true, and_false, Bool.true_eq_false, hstart, Fin.succ_ne_zero,
      add_zero, zero_add, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero]
  ring
theorem n6q
    (w : (Fin B.interface.count × Bool) → Fin 3 → ℝ) (top : Bool) :
    (∑ p : Fin B.interface.count × Bool, ∑ k : Fin 3,
      if B.adI p (B.aa5 p k) = B.vertex (Fin.last B.interface.count, top)
      then w p k else 0) =
      if top then w (B.agp, false) 2 + w (B.agp, true) 2
      else w (B.agp, false) 1 := by
  have j6 (m : Fin B.interface.count) :
      m.succ = Fin.last B.interface.count ↔ m = B.agp := by
    rw [← B.dk5]
    exact Fin.succ_inj
  simp_rw [B.jmh]
  cases top <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, cyU,
      Fin.reduceEq, if_true, if_false, Bool.false_eq_true, Prod.mk.injEq,
      and_true, and_false, Bool.true_eq_false, j6, Fin.castSucc_ne_last,
      add_zero, zero_add, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero]
  ring
theorem tev (g : RiemannianMetric 2 S)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target) (i : Fin B.interface.count) :
    au8 g (B.adI (i, false)) (B.aa5 (i, false)) 0 +
      au8 g (B.adI (i, true)) (B.aa5 (i, true)) 0 =
      g.agT (B.adI (i, false) (B.aa5 (i, false) 0))
        (anp (B.adI (i, false)) (B.aa5 (i, false)) 0 1)
        (anp (B.adI (i, true)) (B.aa5 (i, true)) 0 1) :=
  (B.pair i).n6r
    (B.interface.aKJ B.acq B.ajT i).parameter.open_target
    contDiffOn_const
    ((B.interface.aKJ B.acq B.ajT i).cPe B.ajT)
    (fGl F hF B.cuts B.acq B.ajT)
    (gpM F hFi B.cuts B.acq B.ajT)
    (fun _ ht => (B.interface.aKJ B.acq B.ajT i).dk4 ht) g
theorem tew (g : RiemannianMetric 2 S)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target) (i : Fin B.interface.count) :
    au8 g (B.adI (i, false)) (B.aa5 (i, false)) 2 +
      au8 g (B.adI (i, true)) (B.aa5 (i, true)) 2 =
      g.agT (B.adI (i, false) (B.aa5 (i, false) 2))
        (anp (B.adI (i, true)) (B.aa5 (i, true)) 2 1)
        (anp (B.adI (i, false)) (B.aa5 (i, false)) 2 1) := by
  rw [g.cYY]
  exact (B.pair i).n6o
    (B.interface.aKJ B.acq B.ajT i).parameter.open_target
    contDiffOn_const
    ((B.interface.aKJ B.acq B.ajT i).cPe B.ajT)
    (fGl F hF B.cuts B.acq B.ajT)
    (gpM F hFi B.cuts B.acq B.ajT)
    (fun _ ht => (B.interface.aKJ B.acq B.ajT i).dk4 ht) g
theorem n22 (g : RiemannianMetric 2 S)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (lines : (Fin B.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ p : Fin B.interface.count × Bool,
      afF g (B.adI p)
        ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p))
        (B.vertex (0, false))) =
      g.agT (B.vertex (0, false))
        (anp (B.adI (B.agr, false))
          (B.aa5 (B.agr, false)) 0 1)
        (anp (B.adI (B.agr, true))
          (B.aa5 (B.agr, true)) 0 1) := by
  rw [B.gpN g hF hFi lines, B.n6p]
  have h := B.tev g hF hFi B.agr
  rw [B.b9s] at h
  simpa [cyU, agr] using h
theorem n23 (g : RiemannianMetric 2 S)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (lines : (Fin B.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ p : Fin B.interface.count × Bool,
      afF g (B.adI p)
        ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p))
        (B.vertex (Fin.last B.interface.count, false))) =
      g.agT (B.vertex (Fin.last B.interface.count, false))
        (anp (B.adI (B.agp, false))
          (B.aa5 (B.agp, false)) 1 0)
        (anp (B.adI (B.agp, false))
          (B.aa5 (B.agp, false)) 1 2) := by
  rw [B.gpN g hF hFi lines, B.n6q]
  change g.agT (B.adI (B.agp, false) (B.aa5 (B.agp, false) 1))
      (anp _ _ 1 0) (anp _ _ 1 2) = _
  have hp : B.adI (B.agp, false) (B.aa5 (B.agp, false) 1) =
      B.vertex (Fin.last B.interface.count, false) := by
    rw [B.b9s]
    change B.vertex (B.agp.succ, false) = _
    rw [B.dk5]
  rw [hp]
theorem n6s (g : RiemannianMetric 2 S)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (lines : (Fin B.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ p : Fin B.interface.count × Bool,
      afF g (B.adI p)
        ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p))
        (B.vertex (0, true))) =
      g.agT (B.vertex (0, true))
        (anp (B.adI (B.agr, true))
          (B.aa5 (B.agr, true)) 1 2)
        (anp (B.adI (B.agr, true))
          (B.aa5 (B.agr, true)) 1 0) := by
  rw [B.gpN g hF hFi lines, B.n6p]
  change g.agT (B.adI (B.agr, true) (B.aa5 (B.agr, true) 1))
      (anp _ _ 1 0) (anp _ _ 1 2) = _
  have hp : B.adI (B.agr, true) (B.aa5 (B.agr, true) 1) =
      B.vertex (0, true) := by
    rw [B.b9s]
    rfl
  rw [hp]
  exact g.cYY _ _ _
theorem n6t (g : RiemannianMetric 2 S)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (lines : (Fin B.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ p : Fin B.interface.count × Bool,
      afF g (B.adI p)
        ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p))
        (B.vertex (Fin.last B.interface.count, true))) =
      g.agT (B.vertex (Fin.last B.interface.count, true))
        (anp (B.adI (B.agp, true))
          (B.aa5 (B.agp, true)) 2 1)
        (anp (B.adI (B.agp, false))
          (B.aa5 (B.agp, false)) 2 1) := by
  rw [B.gpN g hF hFi lines, B.n6q]
  have h := B.tew g hF hFi B.agp
  have hp : B.adI (B.agp, false) (B.aa5 (B.agp, false) 2) =
      B.vertex (Fin.last B.interface.count, true) := by
    rw [B.b9s]
    change B.vertex (B.agp.succ, true) = _
    rw [B.dk5]
  rw [hp] at h
  exact h
end PoincareMT.Topology.Surface.ajc
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
open Poincare.Topology.Plane.Triangles Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qd S]
  [Qf (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
omit [Qg (𝓡 2) ∞ S] in
theorem n5d
    (F G : Qe (Qa ℝ (Fin 2)) S)
    (b c : Qv (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hG : Qb (𝓡 2) (𝓡 2) ∞ G G.source)
    (hGi : Qb (𝓡 2) (𝓡 2) ∞ G.symm G.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (hc : convexHull ℝ (range c) ⊆ G.source)
    {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l)
    (himage : (fun t : ℝ => G (AffineMap.lineMap (c k) (c l) t)) '' Icc (0 : ℝ) 1 ⊆
      (fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)) '' Icc (0 : ℝ) 1)
    (hpoint : F (b i) = G (c k)) :
    ∃ a : ℝ, 0 < a ∧
      anp G c k l = a • anp F b i j := by
  let γ := fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)
  let η := fun t : ℝ => G (AffineMap.lineMap (c k) (c l) t)
  let e := awf F b
  let p := aAu i
  let v := aAu j - aAu i
  have hmap (t : ℝ) : e.symm (p + t • v) = γ t := by
    simpa only [e, p, v, γ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
      using fbq F b i j t
  have hv : v ≠ 0 := by
    intro hz
    have h := congrArg (bEV b) (sub_eq_zero.mp hz)
    rw [cGJ, cGJ] at h
    exact hij (b.ind.injective h).symm
  have htarget (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p + t • v ∈ e.target := by
    change p + t • v ∈ ((bEV b).toHomeomorph.toOpenPartialHomeomorph.trans F).source
    refine ⟨mem_univ _, hb ?_⟩
    change bEV b (p + t • v) ∈ convexHull ℝ (range b)
    have heq : p + t • v = AffineMap.lineMap (aAu i) (aAu j) t := by
      simp [p, v, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    rw [heq, hoC]
    exact (convex_convexHull ℝ (range b)).lineMap_mem
      (subset_convexHull ℝ _ (mem_range_self i)) (subset_convexHull ℝ _ (mem_range_self j)) ht
  have hη (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Qr 𝓘(ℝ, ℝ) (𝓡 2) ∞ η t :=
    (dkR G c hG hGi hc k l ht).1
  obtain ⟨φ, hφ, hmaps, heq, huniq⟩ := aO.jk6
    e (ce0 F b hFi) p v hv htarget hη
    (show MapsTo η (Icc (0 : ℝ) 1) ((fun t : ℝ => e.symm (p + t • v)) '' Icc (0 : ℝ) 1) from by
      simpa only [hmap] using (show MapsTo η (Icc (0 : ℝ) 1) (γ '' Icc (0 : ℝ) 1) from
        fun t ht => himage (mem_image_of_mem η ht)))
  have heq' : EqOn η (γ ∘ φ) (Icc (0 : ℝ) 1) := by
    intro t ht
    simpa only [Function.comp_apply, hmap] using heq t ht
  have hzero : φ 0 = 0 := by
    apply huniq 0 (by simp) 0 (by simp)
    rw [hmap]
    simpa only [η, γ, AffineMap.lineMap_apply_zero] using hpoint.symm
  have fFP : InjOn η (Icc (0 : ℝ) 1) := by
    intro s hs t ht he
    apply AffineMap.lineMap_injective ℝ (c.ind.injective.ne hkl)
    apply G.injOn
      (hc ((convex_convexHull ℝ (range c)).lineMap_mem
        (subset_convexHull ℝ _ (mem_range_self k)) (subset_convexHull ℝ _ (mem_range_self l)) hs))
      (hc ((convex_convexHull ℝ (range c)).lineMap_mem
        (subset_convexHull ℝ _ (mem_range_self k)) (subset_convexHull ℝ _ (mem_range_self l)) ht)) he
  have eJN : InjOn φ (Icc (0 : ℝ) 1) := by
    intro s hs t ht he
    apply fFP hs ht
    rw [heq' hs, heq' ht, Function.comp_apply, Function.comp_apply, he]
  have hcont : Qk φ (Icc (0 : ℝ) 1) :=
    fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn φ (Icc (0 : ℝ) 1) := by
    rcases hcont.strictMonoOn_of_injOn_Icc' zero_le_one eJN with hm | hm
    · exact hm
    · have hn := hm (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1) zero_lt_one
      have hp := (hmaps (by simp : (1 : ℝ) ∈ Icc 0 1)).1
      rw [hzero] at hn
      exact (not_lt_of_ge hp hn).elim
  have hdiff : DifferentiableAt ℝ φ 0 := (hφ 0 (by simp)).differentiableAt (by simp)
  have hnonneg : 0 ≤ deriv φ 0 := by
    have h := hmono.monotoneOn.derivWithin_nonneg (x := 0)
    rwa [hdiff.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (by simp))] at h
  have aev : anp G c k l =
      deriv φ 0 • anp F b i j :=
    jk7
      ((dkR F b hF hFi hb i j (by simp : (0 : ℝ) ∈ Icc 0 1)).1.mdifferentiableAt (by simp))
      ((hη 0 (by simp)).mdifferentiableAt (by simp)) hdiff hzero heq'
  have hne : deriv φ 0 ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at aev
    exact cPg G c hG hGi hc hkl aev
  exact ⟨deriv φ 0, lt_of_le_of_ne hnonneg hne.symm, aev⟩
namespace afO.aNz
variable {D : afO (M := S)}
  {P : ∀ p : D.vertices, aeO D.radius (p : S)}
  {region : D.vertices → Bool × Bool → D.regions} {chart : D.regions → S}
  {caps : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s))}
  {e : D.ajr} {R : D.regions} {a b trim : ℝ} {terminal : Bool}
  {G : D.aE6 e R (chartAt (Qa ℝ (Fin 2)) (chart R)).symm a b}
  (E : D.aNz P region chart caps e R G terminal trim)
def b0f : Fin 3 := if E.aZt = 1 then 2 else 1
def eJW : Fin 3 := if E.aZt = 1 then 1 else 2
theorem n5e : E.b0f ≠ E.eJW := by
  unfold b0f eJW
  split_ifs <;> decide
theorem hoE :
    (caps (D.afi e terminal)).coordinates E.ab0
      (afS (caps (D.afi e terminal)).iO E.b0f) =
        D.ahk e terminal trim := by
  have h := E.eoM
  rw [(caps _).amf] at h
  rcases E.eJO with he | he
  · simpa [b0f, he, adz] using h
  · simpa [b0f, he, adz, Fin.succAbove, Fin.lt_def] using h
theorem tbN (t : ℝ) :
    (chartAt (Qa ℝ (Fin 2)) (chart R)).symm
      (chartAt (Qa ℝ (Fin 2)) (chart R) (D.ahk e terminal trim) +
        t • E.direction) =
    (caps (D.afi e terminal)).coordinates E.ab0
      (AffineMap.lineMap
        (afS (caps (D.afi e terminal)).iO E.b0f)
        (afS (caps (D.afi e terminal)).iO E.eJW) t) := by
  rw [E.ckL, (caps _).amf]
  change (caps _).coordinates E.ab0 (adz _ _ _) = _
  by_cases he : E.aZt = 1
  · simp only [if_pos he, b0f, eJW]
    rw [← AffineMap.lineMap_apply_one_sub]
    congr 1
    simp [adz, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm,
      Fin.succAbove]
  · simp only [if_neg he, b0f, eJW]
    congr 1
    simp [adz, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm,
      Fin.succAbove]
theorem n5f {r : ℝ} (hr : r ≤ 1) :
    E.be8 r ⊆
      (fun t : ℝ => (caps (D.afi e terminal)).coordinates E.ab0
        (AffineMap.lineMap
          (afS (caps (D.afi e terminal)).iO E.b0f)
          (afS (caps (D.afi e terminal)).iO E.eJW) t)) ''
        Icc (0 : ℝ) 1 := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, ⟨ht.1, ht.2.trans hr⟩, (E.tbN t).symm⟩
noncomputable def cYS : Qc (𝓡 2) (D.ahk e terminal trim) :=
  anp ((caps (D.afi e terminal)).coordinates E.ab0)
    (afS (caps (D.afi e terminal)).iO)
    E.b0f E.eJW
theorem n3V (he : E.aZt = 2) :
    E.cYS = (caps (D.afi e terminal)).crB E.ab0.1 E.ab0.2 := by
  dsimp only [TangentSpace]
  simp only [cYS, b0f, eJW, he,
    show (2 : Fin 3) ≠ 1 by decide, if_false, Prod.eta,
    aeO.aqm.crB]
  exact congrArg (fun k : Fin 3 =>
    (anp ((caps (D.afi e terminal)).coordinates E.ab0)
      (afS (caps (D.afi e terminal)).iO) k 2 :
        EuclideanSpace ℝ (Fin 2))) (by simp [he])
theorem n3U (he : E.aZt = 1) :
    E.cYS = (caps (D.afi e terminal)).crC E.ab0.2 E.ab0.1 := by
  dsimp only [TangentSpace]
  simp only [cYS, b0f, eJW, he, if_true, Prod.eta,
    aeO.aqm.crC]
  exact congrArg (fun k : Fin 3 =>
    (anp ((caps (D.afi e terminal)).coordinates E.ab0)
      (afS (caps (D.afi e terminal)).iO) k 1 :
        EuclideanSpace ℝ (Fin 2))) (by simp [he])
theorem n3Q (he : E.aZt = 2) :
    D.ahk e terminal trim =
      (caps (D.afi e terminal)).akN E.ab0.1 := by
  rw [← E.hoE]
  simp only [b0f, he, show (2 : Fin 3) ≠ 1 by decide, if_false]
  exact (caps _).dNK E.ab0.1 E.ab0.2
theorem n3R (he : E.aZt = 1) :
    D.ahk e terminal trim =
      (caps (D.afi e terminal)).akO E.ab0.2 := by
  rw [← E.hoE]
  simp only [b0f, he, if_true]
  exact (caps _).dNL E.ab0.2 E.ab0.1
end afO.aNz
namespace ajc
variable {F : Qe (Qa ℝ (Fin 2)) S}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
theorem jlQ (t : ℝ) :
    B.adI (B.agr, true)
      (AffineMap.lineMap (B.aa5 (B.agr, true) 0)
        (B.aa5 (B.agr, true) 1) t) = (B.ajE false).map t := by
  have h := (B.pair B.agr).kRd
    (B.interface.aKJ B.acq B.ajT B.agr).parameter.open_target
    contDiffOn_const
    ((B.interface.aKJ B.acq B.ajT B.agr).cPe
      B.ajT) t
  rw [fbl] at h
  exact h
theorem jlR (t : ℝ) :
    B.adI (B.agp, false)
      (AffineMap.lineMap (B.aa5 (B.agp, false) 1)
        (B.aa5 (B.agp, false) 2) t) = (B.ajE true).map t := by
  have h := (B.pair B.agp).kRe
    (B.interface.aKJ B.acq B.ajT B.agp).parameter.open_target
    contDiffOn_const
    ((B.interface.aKJ B.acq B.ajT B.agp).cPe
      B.ajT) t
  rw [hn9] at h
  exact h
end ajc
namespace afO.aE6.azF
variable {D : afO (M := S)} {e : D.ajr} {R : D.regions}
  {C : Qe (Qa ℝ (Fin 2)) S} {a b : ℝ}
  {G : D.aE6 e R C a b} {ua wa ub wb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  {δ ra rb : ℝ} (B : G.azF P δ ra rb)
theorem go0 (hab : a ≤ b) :
    B.faces.adI (B.faces.agr, true)
      (B.faces.aa5 (B.faces.agr, true) 0) = (D.edge e.1 e.2).map a := by
  have h := B.faces.jlQ 0
  simp only [AffineMap.lineMap_apply_zero] at h
  rw [h, B.faces.bSf]
  change B.faces.coordinates (m8.symm (0, 0 * B.faces.height 0)) = _
  rw [zero_mul, B.bLe, G.jld]
  simp only [zero_mul, add_zero]
  exact (G.fFQ a (G.bEW (left_mem_Icc.mpr hab))).symm
theorem go1 (hab : a ≤ b) :
    B.faces.adI (B.faces.agp, false)
      (B.faces.aa5 (B.faces.agp, false) 1) = (D.edge e.1 e.2).map b := by
  have h := B.faces.jlR 0
  simp only [AffineMap.lineMap_apply_zero] at h
  rw [h, B.faces.bSf]
  change B.faces.coordinates (m8.symm (1, 0 * B.faces.height 1)) = _
  rw [zero_mul, B.bLe, G.jld]
  simp only [one_mul, add_sub_cancel]
  exact (G.fFQ b (G.bEW (right_mem_Icc.mpr hab))).symm
end afO.aE6.azF
namespace afO.aGE.aPD
variable {D : afO (M := S)}
  {P : ∀ p : D.vertices, aeO D.radius (p : S)}
  {region : D.vertices → Bool × Bool → D.regions} {chart : D.regions → S}
  {caps : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s))}
  {cut : D.ajr → Bool → ℝ} {e : D.ajr} {R : D.regions}
  {Q : D.aGE e R
    (chartAt (Qa ℝ (Fin 2)) (chart R)).symm (cut e false) (1 - cut e true)}
  (L : D.aNz P region chart caps e R (Q.piece Q.asn) false (cut e false))
  (T : D.aNz P region chart caps e R (Q.piece Q.asR) true (cut e true))
  (K : Q.aPD L.direction T.direction)
  {r δ : ℝ}
theorem s7X
    (B : (Q.piece Q.asn).azF (K.atz Q.asn) δ r r)
    (hr : r ≤ 1) :
    ∃ a : ℝ, 0 < a ∧
      anp
        (B.faces.adI (B.faces.agr, true))
        (B.faces.aa5 (B.faces.agr, true)) 0 1 = a • L.cYS := by
  have jU := bH0
    (chartAt (Qa ℝ (Fin 2)) (chart R)).symm (Q.piece Q.asn).frame
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
  apply n5d
    ((caps (D.afi e false)).coordinates L.ab0)
    (B.faces.adI (B.faces.agr, true))
    (afS (caps (D.afi e false)).iO)
    (B.faces.aa5 (B.faces.agr, true))
    ((caps _).bLd L.ab0) ((caps _).cYR L.ab0)
    (B.faces.ce5 jU.1 _) (B.faces.ckO jU.2 _)
    ((caps _).aVt L.ab0) (B.faces.bdy _)
    L.n5e (by decide : (0 : Fin 3) ≠ 1)
  · rw [funext B.faces.jlQ, B.faces.aVu]
    change B.faces.akV ⊆ _
    rw [K.n5g L T Q.asn B rfl]
    exact L.n5f hr
  · rw [L.hoE, B.go0 (Q.aAR Q.asn).le]
    simp only [Q.ceY, Q.aJ7, ahk, Bool.false_eq_true, if_false]
theorem s7Z
    (B : (Q.piece Q.asR).azF (K.atz Q.asR) δ r r)
    (hr : r ≤ 1) :
    ∃ a : ℝ, 0 < a ∧
      anp
        (B.faces.adI (B.faces.agp, false))
        (B.faces.aa5 (B.faces.agp, false)) 1 2 = a • T.cYS := by
  have jU := bH0
    (chartAt (Qa ℝ (Fin 2)) (chart R)).symm (Q.piece Q.asR).frame
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
  apply n5d
    ((caps (D.afi e true)).coordinates T.ab0)
    (B.faces.adI (B.faces.agp, false))
    (afS (caps (D.afi e true)).iO)
    (B.faces.aa5 (B.faces.agp, false))
    ((caps _).bLd T.ab0) ((caps _).cYR T.ab0)
    (B.faces.ce5 jU.1 _) (B.faces.ckO jU.2 _)
    ((caps _).aVt T.ab0) (B.faces.bdy _)
    T.n5e (by decide : (1 : Fin 3) ≠ 2)
  · rw [funext B.faces.jlR, B.faces.aVu]
    change B.faces.ajW ⊆ _
    rw [K.n5h L T Q.asR B rfl]
    exact T.n5f hr
  · rw [T.hoE, B.go1 (Q.aAR Q.asR).le]
    simp only [Q.b9r, Q.aId, ahk, if_true]
end afO.aGE.aPD
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.aeO.aqm
variable {S : Type*} [Qd S]
  [Qf (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
  {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
theorem tbv (i : Bool) : B.akN i ≠ p := by
  intro h
  have hv := (B.coordinates (i, true)).injOn
    (B.aVt _ (subset_convexHull ℝ _ (mem_range_self 1)))
    (B.aVt _ (subset_convexHull ℝ _ (mem_range_self 0)))
    (h.trans (B.hoe (i, true)).symm)
  have hi := (afS B.iO).ind.injective hv
  exact (by decide : (1 : Fin 3) ≠ 0) hi
theorem tbw (i : Bool) : B.akO i ≠ p := by
  intro h
  have hv := (B.coordinates (true, i)).injOn
    (B.aVt _ (subset_convexHull ℝ _ (mem_range_self 2)))
    (B.aVt _ (subset_convexHull ℝ _ (mem_range_self 0)))
    (h.trans (B.hoe (true, i)).symm)
  have hi := (afS B.iO).ind.injective hv
  exact (by decide : (2 : Fin 3) ≠ 0) hi
theorem tbx (i j : Bool) :
    B.akN i ∈ P.a7B (i, j) B.scale := by
  have h := B.c8l (i, j) 1 (by simp)
  rw [B.amf] at h
  have heq : B.akN i = P.aBb (i, j) (B.scale, 0) := by
    rw [← B.dNK i j]
    simpa [adz, Fin.succAbove, Fin.lt_def] using h
  exact ⟨B.scale, ⟨B.iO.le, le_rfl⟩, heq.symm⟩
theorem tby (i j : Bool) :
    B.akO i ∈ P.a7C (j, i) B.scale := by
  have h := B.dkV (j, i) 1 (by simp)
  rw [B.amf] at h
  have heq : B.akO i = P.aBb (j, i) (0, B.scale) := by
    rw [← B.dNL i j]
    simpa [adz] using h
  exact ⟨B.scale, ⟨B.iO.le, le_rfl⟩, heq.symm⟩
theorem cPc (i : Bool) (j : Bool × Bool) :
    B.akN i ∈ (B.face j).carrier ↔ j.1 = i := by
  constructor
  · intro h
    by_contra hne
    exact B.tbv i
      (P.hq7 (i := (i, true)) (Ne.symm hne)
        B.c8r.le
        ⟨B.tbx i true, B.c1g_sector j h⟩)
  · rcases j with ⟨j, k⟩
    intro h
    dsimp at h
    subst j
    rw [B.aCZ]
    exact ⟨afS B.iO 1,
      subset_convexHull ℝ _ (mem_range_self 1), B.dNK i k⟩
theorem cPd (i : Bool) (j : Bool × Bool) :
    B.akO i ∈ (B.face j).carrier ↔ j.2 = i := by
  constructor
  · intro h
    by_contra hne
    exact B.tbw i
      (P.hq9 (i := (true, i)) (Ne.symm hne)
        B.c8r.le
        ⟨B.tby i true, B.c1g_sector j h⟩)
  · rcases j with ⟨j, k⟩
    intro h
    dsimp at h
    subst k
    rw [B.aCZ]
    exact ⟨afS B.iO 2,
      subset_convexHull ℝ _ (mem_range_self 2), B.dNL i j⟩
theorem dNO
    (g : RiemannianMetric 2 S) (i : Bool × Bool)
    (lines : List (Plane →ᵃ[ℝ] ℝ)) {q : S} (hq : q ∉ (B.face i).carrier) :
    afF g (B.coordinates i)
      ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 lines) q = 0 := by
  classical
  let M := (vE.single (afS B.iO)
    (afS B.iO).ind).ac7 lines
  change afF g (B.coordinates i) M q = 0
  unfold afF
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro k _
  have hne : B.coordinates i (acE M t k) ≠ q := by
    intro heq
    apply hq
    rw [B.aCZ]
    refine ⟨acE M t k, ?_, heq⟩
    have hm := aMZ M t
      (subset_convexHull ℝ _ (mem_range_self k))
    simpa only [M, vE.bxH, vE.bH4] using hm
  simp only [if_neg hne]
theorem tbz (g : RiemannianMetric 2 S) (i : Bool)
    (lines : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ j : Bool, ∑ k : Bool,
      afF g (B.coordinates (j, k))
        ((vE.single (afS B.iO)
          (afS B.iO).ind).ac7 (lines (j, k)))
        (B.akN i)) =
    ∑ k : Bool, afF g (B.coordinates (i, k))
      ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines (i, k)))
      (B.akN i) := by
  classical
  apply Finset.sum_eq_single i
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro k _
    exact B.dNO g (j, k) _
      ((B.cPc i (j, k)).not.mpr hji)
  · simp
theorem tbA (g : RiemannianMetric 2 S) (i : Bool)
    (lines : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ j : Bool, ∑ k : Bool,
      afF g (B.coordinates (j, k))
        ((vE.single (afS B.iO)
          (afS B.iO).ind).ac7 (lines (j, k)))
        (B.akO i)) =
    ∑ k : Bool, afF g (B.coordinates (k, i))
      ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines (k, i)))
      (B.akO i) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_eq_single i
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro k _
    exact B.dNO g (k, j) _
      ((B.cPd i (k, j)).not.mpr hji)
  · simp
theorem kQC (g : RiemannianMetric 2 S) (i : Bool)
    (lines : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ j : Bool, ∑ k : Bool,
      afF g (B.coordinates (j, k))
        ((vE.single (afS B.iO)
          (afS B.iO).ind).ac7 (lines (j, k)))
        (B.akN i)) +
    (∑ j : Bool, g.agT (B.akN i)
      (B.cyS i) (B.crB i j)) = 2 * Real.pi := by
  rw [B.tbz]
  exact B.taY g i (fun j => lines (i, j))
theorem kQD (g : RiemannianMetric 2 S) (i : Bool)
    (lines : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ j : Bool, ∑ k : Bool,
      afF g (B.coordinates (j, k))
        ((vE.single (afS B.iO)
          (afS B.iO).ind).ac7 (lines (j, k)))
        (B.akO i)) +
    (∑ j : Bool, g.agT (B.akO i)
      (B.cyT i) (B.crC i j)) = 2 * Real.pi := by
  rw [B.tbA]
  exact B.taZ g i (fun j => lines (j, i))
end PoincareMT.Topology.Surface.aeO.aqm
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem n6b (b : Qv (Fin 3) ℝ Plane)
    (k v : Fin 3) :
    b v ∉ openSegment ℝ (b (k.succAbove 0)) (b (k.succAbove 1)) := by
  intro hv
  rw [openSegment_eq_image_lineMap] at hv
  obtain ⟨s, hs, heq⟩ := hv
  have hij : k.succAbove 0 ≠ k.succAbove 1 := by
    intro h
    have h01 : (0 : Fin 2) = 1 := Fin.succAbove_right_injective h
    norm_num at h01
  have hc := congrArg (b.coord (k.succAbove 0)) heq
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
    b.coord_apply_eq, b.coord_apply_ne hij, b.coord_apply] at hc
  split_ifs at hc <;> linarith [hs.1, hs.2]
theorem tdH (b : Qv (Fin 3) ℝ Plane)
    (k : Fin 3) :
    openSegment ℝ (b (k.succAbove 0)) (b (k.succAbove 1)) ⊆
      frontier (convexHull ℝ (range b)) := by
  rw [dyu]
  intro q hq
  apply mem_iUnion.mpr
  refine ⟨k, ?_⟩
  rw [affineSegment_eq_segment]
  exact openSegment_subset_segment ℝ _ _ hq
variable {S : Type*} [Qd S]
  [Qf (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
theorem tdI
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (M : vE) (f : Plane →ᵃ[ℝ] ℝ) (A : Set Plane)
    (hA : A ⊆ (interior M.tobzA.support)ᶜ)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source)
    (ayv : ∀ (t : M.Triangle) (v : M.Vertex), v ∈ t.1 → M.position v ∈ A →
      afF g F M (F (M.position v)) = Real.pi)
    (u : (M.aQn f).Triangle) (x : (M.aQn f).Vertex)
    (hx : x ∈ u.1) (hxA : (M.aQn f).position x ∈ A) :
    afF g F (M.aQn f)
      (F ((M.aQn f).position x)) = Real.pi := by
  obtain ⟨t, ⟨v, hv, hpos⟩ | j8⟩ := kRh M f u x hx
  · rw [hpos] at hxA ⊢
    rw [jlZ g F M f hF hFi hM t v hv]
    exact ayv t v hv hxA
  · exact n5S g F M f t j8 (hA hxA) hF hFi hM
theorem tdJ
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (M : vE) (lines : List (Plane →ᵃ[ℝ] ℝ)) (A : Set Plane)
    (hA : A ⊆ (interior M.tobzA.support)ᶜ)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source)
    (ayv : ∀ (t : M.Triangle) (v : M.Vertex), v ∈ t.1 → M.position v ∈ A →
      afF g F M (F (M.position v)) = Real.pi)
    (u : (M.ac7 lines).Triangle) (x : (M.ac7 lines).Vertex)
    (hx : x ∈ u.1) (hxA : (M.ac7 lines).position x ∈ A) :
    afF g F (M.ac7 lines)
      (F ((M.ac7 lines).position x)) = Real.pi := by
  induction lines generalizing M with
  | nil => exact ayv u x hx hxA
  | cons f fs ih =>
    exact ih (M.aQn f)
      (by simpa only [M.eoR f] using hA)
      (by simpa only [M.eoR f] using hM)
      (tdI g F M f A hA hF hFi hM ayv) u x hx hxA
theorem jme
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (b : Qv (Fin 3) ℝ Plane) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (u : ((vE.single b b.ind).ac7 lines).Triangle)
    (x : ((vE.single b b.ind).ac7 lines).Vertex) (hx : x ∈ u.1)
    (eJ3 : ((vE.single b b.ind).ac7 lines).position x ∉
      interior (convexHull ℝ (range b)))
    (aUm : ((vE.single b b.ind).ac7 lines).position x ∉ range b) :
    afF g F ((vE.single b b.ind).ac7 lines)
      (F (((vE.single b b.ind).ac7 lines).position x)) = Real.pi := by
  apply tdJ g F (vE.single b b.ind) lines
    {q | q ∉ interior (convexHull ℝ (range b)) ∧ q ∉ range b}
    (by simpa only [vE.bH4] using
      (show {q | q ∉ interior (convexHull ℝ (range b)) ∧ q ∉ range b} ⊆
        (interior (convexHull ℝ (range b)))ᶜ from fun _ h => h.1))
    hF hFi (by simpa only [vE.bH4] using hb) ?_ u x hx
    ⟨eJ3, aUm⟩
  intro t v hv hvA
  exact False.elim (hvA.2 (mem_range_self v))
theorem kRf
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (b : Qv (Fin 3) ℝ Plane) (lines : List (Plane →ᵃ[ℝ] ℝ)) (k : Fin 3)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (u : ((vE.single b b.ind).ac7 lines).Triangle)
    (x : ((vE.single b b.ind).ac7 lines).Vertex) (hx : x ∈ u.1)
    (biI : ((vE.single b b.ind).ac7 lines).position x ∈
      openSegment ℝ (b (k.succAbove 0)) (b (k.succAbove 1))) :
    afF g F ((vE.single b b.ind).ac7 lines)
      (F (((vE.single b b.ind).ac7 lines).position x)) = Real.pi := by
  apply jme g F b lines hF hFi hb u x hx
    (tdH b k biI).2
  rintro ⟨v, hv⟩
  rw [← hv] at biI
  exact n6b b k v biI
end PoincareMT.Topology.Surface
end
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qd S]
  [Qf (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
theorem td0
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (M : vE) (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source) :
    afF g F (M.aQn f) (F q) =
      if q ∈ interior M.tobzA.support then 2 * Real.pi else Real.pi := by
  split_ifs with h
  · exact n5u g F M f t hq h hF hFi hM
  · exact n5S g F M f t hq h hF hFi hM
theorem tc0
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (M : vE) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source)
    (u : (M.ac7 lines).Triangle) (x : (M.ac7 lines).Vertex)
    (hx : x ∈ u.1) :
    (∃ (t : M.Triangle) (v : M.Vertex), v ∈ t.1 ∧
      M.position v = (M.ac7 lines).position x ∧
      afF g F (M.ac7 lines)
        (F ((M.ac7 lines).position x)) =
          afF g F M (F ((M.ac7 lines).position x))) ∨
    afF g F (M.ac7 lines)
      (F ((M.ac7 lines).position x)) =
        if (M.ac7 lines).position x ∈ interior M.tobzA.support
        then 2 * Real.pi else Real.pi := by
  induction lines generalizing M with
  | nil => exact Or.inl ⟨u, x, hx, rfl, rfl⟩
  | cons f fs ih =>
    dsimp only [vE.ac7]
    have hM' : (M.aQn f).tobzA.support ⊆ F.source := by
      simpa only [M.eoR f] using hM
    rcases ih (M.aQn f) hM' u x hx with ⟨t, v, hv, hpos, n6e⟩ | hnew
    · obtain ⟨s, ⟨w, hw, ar3⟩ | j8⟩ :=
        kRh M f t v hv
      · left
        refine ⟨s, w, hw, ar3.symm.trans hpos, ?_⟩
        rw [n6e, ← hpos, ar3]
        exact jlZ g F M f hF hFi hM s w hw
      · right
        rw [n6e]
        simpa only [hpos] using
          td0 g F M f s j8 hF hFi hM
    · right
      simpa only [M.eoR f] using hnew
end PoincareMT.Topology.Surface
end
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem n58 (M : vE)
    (t u : M.Triangle) (htu : t ≠ u) :
    convexHull ℝ (range (acE M t)) ∩
      convexHull ℝ (range (acE M u)) ⊆
        frontier (convexHull ℝ (range (acE M t))) := by
  rcases fbG M t u htu with
    ⟨k, l, hk, _⟩ | ⟨v, hv, hsub⟩
  · rw [hk, dyu]
    exact subset_iUnion (fun i : Fin 3 => affineSegment ℝ
      (acE M t (i.succAbove 0)) (acE M t (i.succAbove 1))) k
  · intro z hz
    rw [mem_singleton_iff.mp (hsub hz)]
    obtain ⟨i, hi⟩ : M.position v ∈ range (acE M t) := by
      rw [aJD]
      exact ⟨v, hv, rfl⟩
    rw [← hi]
    refine ⟨subset_closure (subset_convexHull ℝ _ (mem_range_self i)), ?_⟩
    intro hint
    rw [(acE M t).interior_convexHull] at hint
    have h0 := hint 0
    have h1 := hint 1
    fin_cases i
    · norm_num [AffineBasis.coord_apply, Fin.ext_iff] at h1
    · norm_num [AffineBasis.coord_apply, Fin.ext_iff] at h0
    · norm_num [AffineBasis.coord_apply, Fin.ext_iff] at h0
theorem fGg (M : vE)
    (P : Finset M.Vertex → Prop) :
    (M.amV P).tobzA.support ⊆ M.tobzA.support := by
  rw [vE.toPlaneComplex_support, vE.toPlaneComplex_support]
  rintro q hq
  obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.mp hq
  exact mem_iUnion₂.mpr ⟨t, ((M.bOy P).mp ht).1, hqt⟩
theorem jl6 (M : vE)
    (P : Finset M.Vertex → Prop) {q : Plane}
    (hq : q ∈ interior (M.amV P).tobzA.support)
    (t : M.Triangle) (hqt : q ∈ convexHull ℝ (range (acE M t))) : P t.1 := by
  have bH5 : q ∈ closure (interior (M.azs t.1)) := by
    rw [M.hr8 t]
    simpa only [vE.azs, aJD] using hqt
  obtain ⟨z, hzS, hzt⟩ := Set.Nonempty.of_closure
    ⟨q, isOpen_interior.inter_closure ⟨hq, bH5⟩⟩
  have c8x := interior_subset hzS
  rw [vE.toPlaneComplex_support] at c8x
  obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp c8x
  have hu' := (M.bOy P).mp hu
  let U : M.Triangle := ⟨u, hu'.1⟩
  by_cases htu : t = U
  · exact htu ▸ hu'.2
  · have hinter := n58 M t U htu
    have hzt' : z ∈ interior (convexHull ℝ (range (acE M t))) := by
      simpa only [vE.azs, aJD] using hzt
    have td1 : z ∈ convexHull ℝ (range (acE M U)) := by
      rw [aJD]
      exact hzu
    exact False.elim ((hinter ⟨interior_subset hzt', td1⟩).2 hzt')
private def n6f (M : vE) (P : Finset M.Vertex → Prop)
    [DecidablePred P] :
    (M.amV P).Triangle ≃ {t : M.Triangle // P t.1} where
  toFun t := ⟨⟨t.1, ((M.bOy P).mp t.2).1⟩,
    ((M.bOy P).mp t.2).2⟩
  invFun t := ⟨t.1.1, (M.bOy P).mpr ⟨t.1.2, t.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
variable {S : Type*} [Qd S]
  [Qf (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
theorem td2
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (M : vE) (P : Finset M.Vertex → Prop) (x : S)
    (hinc : ∀ (t : M.Triangle) (k : Fin 3), F (acE M t k) = x → P t.1) :
    afF g F (M.amV P) x =
      afF g F M x := by
  let c (t : M.Triangle) := ∑ k : Fin 3,
    if F (acE M t k) = x then
      au8 g F (acE M t) k else 0
  have heq : afF g F (M.amV P) x =
      ∑ t : {t : M.Triangle // P t.1}, c t.1 := by
    unfold afF
    rw [← (n6f M P).symm.sum_comp]
    apply Finset.sum_congr rfl
    intro t _
    apply d4v g F _ _ _ x
    simp only [aJD]
    rfl
  rw [heq]
  change _ = ∑ t : M.Triangle, c t
  rw [← Finset.sum_subtype (Finset.univ.filter fun t : M.Triangle => P t.1) (by simp) c]
  apply Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro t ht hnot
  dsimp only [c]
  apply Finset.sum_eq_zero
  intro k _
  rw [if_neg]
  intro cye
  exact hnot (Finset.mem_filter.mpr ⟨ht, hinc t k cye⟩)
theorem td3
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (M : vE) (P : Finset M.Vertex → Prop)
    (hM : M.tobzA.support ⊆ F.source) {q : Plane}
    (hq : q ∈ interior (M.amV P).tobzA.support) :
    afF g F (M.amV P) (F q) =
      afF g F M (F q) := by
  apply td2
  intro t k heq
  have hk : acE M t k ∈ convexHull ℝ (range (acE M t)) :=
    subset_convexHull ℝ _ (mem_range_self k)
  have hkq : acE M t k = q := F.injOn
    (hM (aMZ M t hk))
    (hM (fGg M P (interior_subset hq))) heq
  exact jl6 M P hq t (hkq ▸ hk)
theorem td4
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (b : Qv (Fin 3) ℝ Plane) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (P : Finset ((vE.single b b.ind).ac7 lines).Vertex → Prop)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (u : (((vE.single b b.ind).ac7 lines).amV P).Triangle)
    (x : (((vE.single b b.ind).ac7 lines).amV P).Vertex)
    (hx : x ∈ u.1)
    (aga : (((vE.single b b.ind).ac7 lines).amV P).position x ∈
      interior (((vE.single b b.ind).ac7 lines).amV P).tobzA.support) :
    afF g F
      (((vE.single b b.ind).ac7 lines).amV P)
      (F ((((vE.single b b.ind).ac7 lines).amV P).position x)) =
        2 * Real.pi := by
  let M := (vE.single b b.ind).ac7 lines
  have hM : M.tobzA.support ⊆ F.source := by
    simpa only [M, vE.bxH, vE.bH4] using hb
  rw [td3 g F M P hM aga]
  exact gpv g F b lines hF hFi hb
    ⟨u.1, ((M.bOy P).mp u.2).1⟩ x hx
    (interior_mono (fGg M P) aga)
theorem tbR
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (b : Qv (Fin 3) ℝ Plane) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (P : Finset ((vE.single b b.ind).ac7 lines).Vertex → Prop)
    (hF : Qb (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : (((vE.single b b.ind).ac7 lines).amV P).tobzA.support ⊆
      F.source)
    (u : (((vE.single b b.ind).ac7 lines).amV P).Triangle)
    (x : (((vE.single b b.ind).ac7 lines).amV P).Vertex)
    (hx : x ∈ u.1)
    (aga : (((vE.single b b.ind).ac7 lines).amV P).position x ∈
      interior (((vE.single b b.ind).ac7 lines).amV P).tobzA.support) :
    afF g F
      (((vE.single b b.ind).ac7 lines).amV P)
      (F ((((vE.single b b.ind).ac7 lines).amV P).position x)) =
        2 * Real.pi := by
  have hq := hsource (interior_subset aga)
  rw [gpI g F hF hFi _ hq _ hsource]
  exact td4
    (fbD g F hF hFi _ hq) (OpenPartialHomeomorph.refl Plane)
    b lines P contMDiffOn_id contMDiffOn_id (by simp) u x hx aga
theorem n5I
    (g : RiemannianMetric 2 S) (F : Qe Plane S)
    (M : vE) (P : Finset M.Vertex → Prop) (x : S) :
    afF g F (M.amV P) x +
      afF g F (M.amV fun t => ¬P t) x =
        afF g F M x := by
  let c (t : M.Triangle) := ∑ k : Fin 3,
    if F (acE M t k) = x then
      au8 g F (acE M t) k else 0
  have heq (Q : Finset M.Vertex → Prop) [DecidablePred Q] :
      afF g F (M.amV Q) x =
        ∑ t : M.Triangle, if Q t.1 then c t else 0 := by
    have hsub : afF g F (M.amV Q) x =
        ∑ t : {t : M.Triangle // Q t.1}, c t.1 := by
      unfold afF
      rw [← (n6f M Q).symm.sum_comp]
      apply Finset.sum_congr rfl
      intro t _
      apply d4v g F _ _ _ x
      simp only [aJD]
      rfl
    rw [hsub, ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun t : M.Triangle => Q t.1)
      (by simp) c).symm
  simp only [heq]
  rw [← Finset.sum_add_distrib]
  change (∑ t : M.Triangle, _) = ∑ t : M.Triangle, c t
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : P t.1 <;> simp [ht]
end PoincareMT.Topology.Surface
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
variable {v : E3} {g : S2 -> E3} {B : Set Real}
theorem zV0 (D : adw v g B) :
    Qm (𝓡 1) (𝓡 2) ∞ (fun q : S1 => D.chart q) := by
  intro q
  exact (D.smooth.contMDiffAt (D.chart.open_source.mem_nhds
    (D.source (sphere_subset_closedBall q.property)))).comp q (contMDiff_coe_sphere q)
theorem zV1 (D : adw v g B) (q : S1) :
    Function.Injective (mfderiv (𝓡 1) (𝓡 2) (fun p : S1 => D.chart p) q) := by
  let d : Qz (𝓡 2) (𝓡 2) E2 S2 ∞ := {
    toPartialEquiv := D.chart.toPartialEquiv
    open_source := D.chart.open_source
    open_target := D.chart.open_target
    contMDiffOn_toFun := D.smooth
    contMDiffOn_invFun := D.bru }
  have hloc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ D.chart (q : E2) :=
    ⟨d, D.source (sphere_subset_closedBall q.property), fun _ _ => rfl⟩
  have hd := (D.smooth.contMDiffAt (D.chart.open_source.mem_nhds
    (D.source (sphere_subset_closedBall q.property)))).mdifferentiableAt (by simp)
  have hcoe : Qh (𝓡 1) (𝓡 2) (Subtype.val : S1 -> E2) q :=
    (contMDiff_coe_sphere (n := 1) (m := ∞) q).mdifferentiableAt (by simp)
  change Function.Injective (mfderiv (𝓡 1) (𝓡 2) (D.chart ∘ Subtype.val) q)
  rw [mfderiv_comp q hd hcoe]
  apply (hloc.mfderivToContinuousLinearEquiv (by simp)).injective.comp
  convert! injective_mvfderiv_subtypeVal_sphere q
theorem iJC (D : adw v g B)
    (F : Qe (S1 × Real) S2) {a b : Real}
    (hFs : F.source = univ ×ˢ Ioo a b)
    (hF : Qb Iprod (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) Iprod ∞ F.symm F.target)
    {h : S2 -> Real} (ju : ∀ q t, t ∈ Ioo a b -> h (F (q, t)) = t)
    (hc : D.center ∈ Ioo a b)
    (htarget : D.chart '' sphere (0 : E2) 1 ⊆ F.target)
    (axY : ∀ p ∈ D.chart '' sphere (0 : E2) 1, h p = D.center) :
    D.chart '' sphere (0 : E2) 1 = range (fun q : S1 => F (q, D.center)) := by
  have hrange : range (fun q : S1 => D.chart q) = D.chart '' sphere (0 : E2) 1 := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact mem_image_of_mem D.chart q.property
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  rw [← hrange]
  apply qt0 F hFs hF hFi ju hc
    (fun q : S1 => D.chart q) D.zV0 D.zV1
  · rwa [hrange]
  · exact fun q => axY _ (mem_image_of_mem D.chart q.property)
theorem zVA
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    {C : Set S2} (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (hC : IsPreconnected C)
    (F : Qe (S1 × Real) S2) {a b δ : Real} (hδ : 0 < δ)
    (hFs : F.source = univ ×ˢ Ioo (a - δ) (b + δ))
    (hF : Qb Iprod (𝓡 2) ∞ F F.source)
    (hFi : Qb (𝓡 2) Iprod ∞ F.symm F.target)
    {h : S2 -> Real} (hh : Qk h C)
    (ju : ∀ q t, t ∈ Ioo (a - δ) (b + δ) -> h (F (q, t)) = t)
    (adD : EqOn h (fun p => inner Real v (g p)) C)
    (hcover : C ⊆ F '' (univ ×ˢ Icc a b))
    (ha : a ∈ h '' C) (hb : b ∈ h '' C) :
    C = F '' (univ ×ˢ Icc a b) := by
  let : Qs S1 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := E2) (by rw [← Module.finrank_eq_rank]; norm_num)
      0 zero_le_one)
  have sW : Icc a b ⊆ Ioo (a - δ) (b + δ) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have htarget : C ⊆ F.target := by
    intro p hp
    obtain ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩ := hcover hp
    exact F.map_source (hFs ▸ ⟨mem_univ _, sW ht⟩)
  have fq (D : adw v g B) (hD : D ∈ L) :
      D.chart '' sphere (0 : E2) 1 ⊆ C := fun p hp =>
    ((dr8 L hpair lP D hD).superset hp).1
  have axY (D : adw v g B) (hD : D ∈ L) :
      ∀ p ∈ D.chart '' sphere (0 : E2) 1, h p = D.center := by
    intro p hp
    exact (adD (fq D hD hp)).trans (D.cv4 p hp)
  refine Poincare.Topology.zV2 F ?_ hC hh
    (fun q t ht => ju q t (sW ht)) hcover ha hb ?_
  · intro t ht
    apply ContinuousOn.comp_continuous hF.continuousOn (continuous_id.prodMk continuous_const)
    exact fun q => hFs ▸ ⟨mem_univ q, sW ht⟩
  · intro t ht q hq
    rw [eZh L hpair lP] at hq
    simp only [mem_iUnion] at hq
    obtain ⟨D, hD, hqD⟩ := hq
    have hct : D.center = t := (axY D hD _ hqD).symm.trans (ju q t (sW ht))
    have agL := D.iJC F hFs hF hFi ju
      (hct ▸ sW ht) ((fq D hD).trans htarget) (axY D hD)
    rw [← hct, ← agL]
    exact fq D hD
end Poincare.Manifold.kG.adw
end
end
