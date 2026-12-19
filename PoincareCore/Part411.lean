/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import PoincareCore.Part405
import PoincareCore.Part406
import PoincareCore.Part407
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => IsCompact
local notation:max "Qg" => OpenPartialHomeomorph
local notation:max "Qh" => ConnectedSpace
local notation:max "Qi" => Continuous
local notation:max "Qj" => ContDiff
local notation:max "Qk" => ContMDiffOn
local notation:max "Ql" => ContDiffOn
local notation:max "Qm" => MeasurableSpace
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => ContinuousOn
local notation:max "Qp" => LinearIndependent
local notation:max "Qq" => PartialDiffeomorph
local notation:max "Qr" => BorelSpace
local notation:max "Qs" => NoncompactSpace
local notation:max "Qt" => MetricSpace
local notation:max "Qu" => MeasurableSet
local notation:max "Qv" => TendstoUniformlyOn
local notation:max "Qw" => IsPathConnected
local notation:max "Qx" => IsLocalDiffeomorph
local notation:max "Qy" => Differentiable
local notation:max "Qz" => HasFDerivAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
open abq ah8 aRH
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem k66
    (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt g c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (b : M) {U : Set aW} (hU : IsOpen U)
    (dPL : U ⊆ ay3)
    (hf : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map U)
    (hfU : MapsTo A.map U (extChartAt (𝓡 n) b).source) :
    let u := (extChartAt (𝓡 n) b) ∘ A.map
    let B := g.c7 (extChartAt (𝓡 n) b).symm
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    ∀ z ∈ U,
      r • aco (aaZ B) u (fun y => fderiv ℝ u y (e 0)) (e 0) z +
      r⁻¹ • aco (aaZ B) u (fun y => fderiv ℝ u y (e 1)) (e 1) z =
        0 := by
  let c := extChartAt (𝓡 n) b
  let u := c ∘ A.map
  let B := g.c7 c.symm
  let Gamma := aaZ B
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let tau : aW → EuclideanSpace ℝ (Fin n) := fun x =>
    r • aco Gamma u (fun y => fderiv ℝ u y (e 0)) (e 0) x +
    r⁻¹ • aco Gamma u (fun y => fderiv ℝ u y (e 1)) (e 1) x
  have hu : ContDiffOn ℝ ∞ u U := by
    intro x hx
    have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (A.map x) :=
      contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hfU hx)
    exact (contMDiffAt_iff_contDiffAt.mp
      (hc.comp x (hf.contMDiffAt (hU.mem_nhds hx)))).contDiffWithinAt
  have htarget (x : aW) (hx : x ∈ U) : u x ∈ c.target := c.map_source (hfU hx)
  have hB (x : aW) (hx : x ∈ U) : ContDiffAt ℝ ∞ B (u x) :=
    (g.apf b).contDiffAt
      ((isOpen_extChartAt_target b).mem_nhds (htarget x hx))
  have ahj (x : aW) (hx : x ∈ U) : ContDiffAt ℝ ∞ Gamma (u x) :=
    aOg (hB x hx)
      (g.aDh b (htarget x hx))
  have lV (x : aW) (hx : x ∈ U) : cOJ B Gamma (u x) :=
    cYl g b (htarget x hx)
  have kB : ContDiffOn ℝ ∞ tau U := by
    intro x hx
    have hup := hu.contDiffAt (hU.mem_nhds hx)
    have hi (i : Fin 2) : ContDiffAt ℝ ∞
        (fun z => aco Gamma u (fun y => fderiv ℝ u y (e i)) (e i) z) x :=
      dxL (ahj x hx) hup
        ((hup.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) (e i)
    exact (((contDiffAt_const (c := r)).smul (hi 0)).add
      ((contDiffAt_const (c := r⁻¹)).smul (hi 1))).contDiffWithinAt
  have hpair (w : EuclideanSpace ℝ (Fin n)) :
      EqOn (fun x => B (u x) w (tau x)) (fun _ => 0) U := by
    apply q6.jhw
      (μ := (volume : Measure aW)) hU
    · intro x hx
      exact ((((hB x hx).comp x (hu.contDiffAt (hU.mem_nhds hx))).clm_apply
        contDiffAt_const).clm_apply
          (kB.contDiffAt (hU.mem_nhds hx))).continuousAt.continuousWithinAt
    · intro psi aad cOZ ud7
      let V : aW → EuclideanSpace ℝ (Fin n) := fun x => psi x • w
      have hV : ContDiff ℝ ∞ V := aad.smul contDiff_const
      have hVc : HasCompactSupport V := cOZ.smul_right
      have hVU : tsupport V ⊆ U :=
        (tsupport_smul_subset_left psi (fun _ => w)).trans ud7
      have hi (i : Fin 2) :=
        q6.kMj (μ := volume) (fun _ : Fin 1 => e i)
          hU hu hV.contDiffOn hB ahj lV hVc hVU
      simp only [Fin.sum_univ_one] at hi
      have ht := ud8
        A hr ai4 aD2 b hU dPL hf hfU V hV hVc hVU
      change (∫ x,
        r * B (u x) (aco Gamma u V (e 0) x) (fderiv ℝ u x (e 0)) +
        r⁻¹ * B (u x) (aco Gamma u V (e 1) x) (fderiv ℝ u x (e 1))) = 0 at ht
      rw [integral_add ((hi 0).1.const_mul r) ((hi 1).1.const_mul r⁻¹),
        integral_const_mul, integral_const_mul, (hi 0).2.2, (hi 1).2.2] at ht
      have hz : (∫ x, B (u x) (V x) (tau x)) = 0 := by
        simp only [tau, map_add, map_smul, smul_eq_mul]
        rw [integral_add ((hi 0).2.1.const_mul r) ((hi 1).2.1.const_mul r⁻¹),
          integral_const_mul, integral_const_mul]
        linarith
      simpa only [V, map_smul, smul_apply, smul_eq_mul] using hz
  change ∀ z ∈ U, tau z = 0
  intro z hz
  apply (g.aDh b (htarget z hz)).injective
  ext w
  simp only [map_zero, zero_apply]
  change B (u z) (tau z) w = 0
  have hsymm : B (u z) (tau z) w = B (u z) w (tau z) := g.symm _ _ _
  rw [hsymm]
  exact hpair w hz
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set
namespace PoincareMT
open Proofs.lT
theorem uo1 {H : ℝ → ℝ} {D : ℝ}
    (hH : ∀ x, H (x + c9) = H x + D) (x : ℝ) (j : ℤ) :
    H (x - (j : ℝ) * c9) = H x - (j : ℝ) * D := by
  have hP : c9 ≠ 0 := by unfold c9; positivity
  have hper : Function.Periodic (fun x => H x - (D / c9) * x) c9 := by
    intro x
    change H (x + c9) - D / c9 * (x + c9) =
      H x - D / c9 * x
    rw [hH]
    field_simp [hP]
    ring
  have h := hper.sub_int_mul_eq (x := x) j
  have hcoef : D / c9 * ((j : ℝ) * c9) = (j : ℝ) * D := by
    field_simp [hP]
  rw [mul_sub, hcoef] at h
  linarith
theorem oyE
    {X : Type*} {c : ℝ → X} (hc : Function.Periodic c c9)
    {f : ℝ → ℝ} (hf : ∀ x, f (x + c9) = f x + c9) (x : ℝ) :
    c (cQB f x) = c (f (bfA x)) := by
  rw [k82 hc]
  dsimp only [bfA]
  split_ifs with hx
  · rfl
  · rw [show x + c9 / 2 = (x - c9 / 2) + c9 by ring,
      hf, hc]
theorem oyF
    {H f : ℝ → ℝ} {D : ℝ} (hH : ∀ x, H (x + c9) = H x + D) (x : ℝ) :
    H (cQB f x) =
      H (f (x + c9 / 2)) - (eM8 f : ℝ) * D :=
  uo1 hH _ _
theorem uo2 {k D : ℝ}
    (p8 : lO (k * D) = lO 0) :
    Function.Periodic (fun x => lO (k * x)) D := by
  intro x
  have h := h7K p8 (x + D)
  simpa only [add_sub_cancel_right] using h.symm
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
open Proofs.lT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "K" => csU
local notation "T" => a6B
local notation "a" => c9 / 2
local instance (p : aW) : Decidable (p ∈ csU) :=
  Classical.propDecidable _
def cQA (u : aW → ℝ) (D : ℝ) (p : aW) : ℝ :=
  if p 0 < a then u (T p) else u (T p) + D
theorem k81 :
    csU ⊆ S := by
  intro p hp
  apply (aZJ p).mpr
  have hP : 0 < c9 := by unfold c9; positivity
  exact ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩
theorem uoW
    {u : aW → ℝ} {D : ℝ} :
    ∀ᵐ p ∂mu,
      cQA u D p =
        csU.piecewise (u ∘ T) (fun q => u (T q) + D) p := by
  classical
  have jU : ∀ᵐ p ∂mu, p ∈ S ∧ (p 0 < a ↔ p ∈ K) := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    refine ⟨hp, ?_⟩
    constructor
    · intro hleft
      exact ⟨(aZJ p).mp hp |>.1, hleft,
        (aZJ p).mp hp |>.2.2⟩
    · intro hpK
      exact hpK.2.1
  filter_upwards [jU] with p hp
  by_cases hk : p ∈ K
  · have hlt : p 0 < a := hp.2.mpr hk
    simp only [cQA, Set.piecewise, hk, hlt,
      Function.comp_apply]
  · have hlt : ¬p 0 < a := fun h => hk (hp.2.mp h)
    simp only [cQA, Set.piecewise, hk, hlt,
      Function.comp_apply]
theorem uoX
    {u : aW → ℝ} (hu : MemLp u 2 mu) (D : ℝ) :
    MemLp (cQA u D) 2 mu := by
  classical
  let _ : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    ((measure_mono interior_subset).trans_lt aR3.measure_lt_top).ne
  have huT : MemLp (u ∘ T) 2 mu := fKr hu
  have uoY : MemLp (fun p => u (T p) + D) 2 mu :=
    huT.add (memLp_const D)
  have hleft : MemLp (u ∘ T) 2 (volume.restrict K) := by
    simpa only [Measure.restrict_restrict, inter_eq_left.mpr
      k81] using
      huT.mono_measure (Measure.restrict_mono
        k81 le_rfl)
  have hpw := eM4
    jvv.measurableSet k81
    hleft uoY
  have heq :
      csU.piecewise (u ∘ T) (fun q => u (T q) + D) =ᵐ[mu]
        cQA u D := by
    filter_upwards [uoW (u := u) (D := D)] with p hp
    exact hp.symm
  exact MemLp.ae_eq heq hpw
theorem uoZ
    {u : aW → ℝ} {k : ℝ} {D : ℝ}
    (p8 : lO (k * D) = lO 0)
    {F : aW → aW}
    (auN : F =ᵐ[mu] fun p => lO (k * u p)) :
    (fun p => F (T p)) =ᵐ[mu]
      fun p => lO (k * cQA u D p) := by
  have hT := eq5.quasiMeasurePreserving.ae auN
  filter_upwards [hT] with p hp
  rw [hp]
  by_cases hleft : p 0 < a
  · simp [cQA, hleft]
  · have hshift := h7K p8 (u (T p) + D)
    simpa [cQA, hleft] using hshift
end PoincareMT
end
end
section
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace PoincareMT.bs8
open aqW
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
theorem jsU [CompleteSpace C] [ProperSpace C] {g : C → ℝ}
    {v d : ℝ → C} {v0 : C}
    {r ρ a b s : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hab : a < b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hg : Ql ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (hvb : MapsTo v (Icc a b) (closedBall 0 ρ))
    (hd : IntervalIntegrable d volume a b)
    (hinc : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, v u - v t = ∫ θ in t..u, d θ)
    (hs : s ∈ Icc 0 r) (x : aW) (test : aW → ℝ)
    (ht : Qj ℝ 1 test) (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun θ => bg3 g r v0 v x test i s θ) a b := by
  have hcone := (k3W hr hρ hab hv hg h0 hvb hd hinc hs).1
  have hτ : Qj ℝ 1 (fun θ => Proofs.lT.aoc θ i) := by
    fin_cases i
    · exact Real.contDiff_sin.neg
    · exact Real.contDiff_cos
  have hp : Qj ℝ 1 (fun θ => ad2 x (s, θ)) :=
    contDiff_const.add ((Proofs.lT.aDi.of_le (by simp)).const_smul s)
  exact (hτ.contDiffOn.absolutelyContinuousOnInterval.fun_mul hcone).fun_mul
    (ht.comp hp).contDiffOn.absolutelyContinuousOnInterval
theorem jsS {g : C → ℝ}
    (v : ℝ → C) {v0 : C}
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hg : Ql ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (θ : ℝ) (hv : v θ ∈ closedBall 0 ρ)
    (x : aW) (test : aW → ℝ) (ht : Qj ℝ 1 test) (i : Fin 2) :
    (∫ s in (0 : ℝ)..r, deriv (fun q => cad g r v0 v x test i q θ) s) =
      r * Proofs.lT.lO θ i * g (v θ) * test (ad2 x (r, θ)) := by
  have hc : Qj ℝ 1 (fun s => asZ r v0 v s θ) :=
    contDiff_const.add ((contDiff_id.div_const r).smul contDiff_const)
  have hm : MapsTo (fun s => asZ r v0 v s θ) (uIcc 0 r) (ball 0 (2 * ρ)) := by
    intro s hs
    rw [uIcc_of_le hr.le] at hs
    exact (closedBall_subset_ball (by linarith)) (cfI hr h0 hv hs)
  have hcone : Ql ℝ 1 (fun s => g (asZ r v0 v s θ)) (uIcc 0 r) :=
    hg.comp hc.contDiffOn hm
  have hp : Qj ℝ 1 (fun s => ad2 x (s, θ)) := by
    change ContDiff ℝ 1 (fun s : ℝ => x + s • Proofs.lT.lO θ)
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have aqc : Ql ℝ 1 (fun s => cad g r v0 v x test i s θ) (uIcc 0 r) :=
    ((((contDiff_id : Qj ℝ 1 (fun s : ℝ => s)).mul contDiff_const).contDiffOn.mul hcone).mul
      (ht.comp hp).contDiffOn)
  rw [aqc.absolutelyContinuousOnInterval.integral_deriv_eq_sub]
  simp [cad, asZ, hr.ne']
end PoincareMT.bs8
end
end
section
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace PoincareMT.bs8
open aqW
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
theorem gs8 {g : C → ℝ}
    {v : ℝ → C} {v0 : C}
    {r ρ a b : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hv : Qo v (Icc a b))
    (hg : Ql ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (hvb : MapsTo v (Icc a b) (closedBall 0 ρ))
    (x : aW) (test : aW → ℝ) (ht : Qj ℝ 1 test) (i : Fin 2) :
    Qo (fun p : ℝ × ℝ =>
      deriv (fun s => cad g r v0 v x test i s p.2) p.1)
      (Icc 0 r ×ˢ Icc a b) := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc a b
  have hQ := (dPr hr hρ hv hg h0 hvb).1
  have hA := (dPr hr hρ hv hg h0 hvb).2
  have hvp : Qo (fun p : ℝ × ℝ => v p.2 - v0) S :=
    (hv.comp continuous_snd.continuousOn (fun _ hp => hp.2)).sub continuousOn_const
  have heV : Qi (fun p : ℝ × ℝ => Proofs.lT.lO p.2) :=
    Proofs.lT.aDi.continuous.comp continuous_snd
  have he : Qi (fun p : ℝ × ℝ => Proofs.lT.lO p.2 i) :=
    (EuclideanSpace.proj i : aW →L[ℝ] ℝ).continuous.comp heV
  have hp : Qi (ad2 x) := continuous_const.add (continuous_fst.smul heV)
  have hψ := ht.continuous.comp hp
  have hψD := ((ht.continuous_fderiv one_ne_zero).comp hp).clm_apply heV
  have hR : Qo (fun p : ℝ × ℝ =>
      Proofs.lT.lO p.2 i * g (asZ r v0 v p.1 p.2) *
          test (ad2 x p) +
        p.1 * Proofs.lT.lO p.2 i *
          (r⁻¹ * fderiv ℝ g (asZ r v0 v p.1 p.2) (v p.2 - v0) *
              test (ad2 x p) +
            g (asZ r v0 v p.1 p.2) *
              fderiv ℝ test (ad2 x p) (Proofs.lT.lO p.2))) S :=
    ((he.continuousOn.mul hQ).mul hψ.continuousOn).add
      ((continuous_fst.continuousOn.mul he.continuousOn).mul
        (((continuousOn_const.mul (hA.clm_apply hvp)).mul hψ.continuousOn).add
          (hQ.mul hψD.continuousOn)))
  apply hR.congr
  intro p hpS
  have hm : asZ r v0 v p.1 p.2 ∈ ball (0 : C) (2 * ρ) :=
    (closedBall_subset_ball (by linarith))
      (cfI hr h0 (hvb hpS.2) hpS.1)
  exact (h5z r v0 v x test i p.1 p.2
    ((hg.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt one_ne_zero)
    (ht.differentiable one_ne_zero _)).deriv
theorem k31 {g : C → ℝ}
    {v d : ℝ → C} {v0 : C}
    {r ρ a b K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qo v (Icc a b))
    (hg : Ql ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (hvb : MapsTo v (Icc a b) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc a b)))
    (hD : ∀ y ∈ closedBall (0 : C) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) (test : aW → ℝ) (ht : Qj ℝ 1 test) (i : Fin 2) :
    IntegrableOn (fun p : ℝ × ℝ =>
      p.1 * (aW4 g r v0 v d p.1 p.2 i * test (ad2 x p) +
        g (asZ r v0 v p.1 p.2) *
          fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)))
      (Icc 0 r ×ˢ Icc a b) := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc a b
  have hS : Qf S := isCompact_Icc.prod isCompact_Icc
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  have aaL : IntegrableOn
      (fun p : ℝ × ℝ => aW4 g r v0 v d p.1 p.2 i) S :=
    (eL7 hr hρ hK hv hg h0 hvb hd hD i).integrable
      (by norm_num : (1 : ENNReal) ≤ 2)
  have hp : Qi (ad2 x) := continuous_const.add
    (continuous_fst.smul (Proofs.lT.aDi.continuous.comp continuous_snd))
  have hψ := ht.continuous.comp hp
  have hψD : Qi (fun p =>
      fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
    ((ht.continuous_fderiv one_ne_zero).comp hp).clm_apply continuous_const
  have hQ := (dPr hr hρ hv hg h0 hvb).1
  exact IntegrableOn.continuousOn_mul continuous_fst.continuousOn
    ((aaL.mul_continuousOn hψ.continuousOn hS).add
      ((hQ.mul hψD.continuousOn).integrableOn_compact hS)) hS
theorem jsR [CompleteSpace C] {g : C → ℝ}
    {v d : ℝ → C} {v0 : C}
    {r ρ a b K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K) (hab : a < b)
    (hv : Qo v (Icc a b))
    (hg : Ql ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (hvb : MapsTo v (Icc a b) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc a b)))
    (hinc : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, v u - v t = ∫ θ in t..u, d θ)
    (hD : ∀ y ∈ closedBall (0 : C) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) (test : aW → ℝ) (ht : Qj ℝ 1 test) (i : Fin 2) :
    IntegrableOn (fun p : ℝ × ℝ =>
      deriv (fun θ => bg3 g r v0 v x test i p.1 θ) p.2)
      (Icc 0 r ×ˢ Icc a b) := by
  have hI : IntervalIntegrable d volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      (hd.integrable (by norm_num : (1 : ENNReal) ≤ 2))
  have hθ := gs7 hab hI hinc
  have hprod : ∀ᵐ p ∂volume.restrict (Icc (0 : ℝ) r ×ˢ Icc a b),
      HasDerivAt v (d p.2) p.2 := by
    have h := (Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Icc (0 : ℝ) r))).ae hθ
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  have hR : IntegrableOn (fun p : ℝ × ℝ =>
      deriv (fun s => cad g r v0 v x test i s p.2) p.1) (Icc 0 r ×ˢ Icc a b) :=
    (gs8 hr hρ hv hg h0 hvb x test ht i).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  apply ((k31 hr hρ hK hv hg h0 hvb hd hD x test ht i).sub hR).congr
  filter_upwards [hprod, ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp hpS
  have hm : asZ r v0 v p.1 p.2 ∈ ball (0 : C) (2 * ρ) :=
    (closedBall_subset_ball (by linarith))
      (cfI hr h0 (hvb hpS.2) hpS.1)
  have h := gs9 r v0 v d x test i p.1 p.2 hp
    ((hg.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt one_ne_zero)
    (ht.differentiable one_ne_zero _)
  dsimp only [Pi.sub_apply]
  linarith
end PoincareMT.bs8
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem ovg
    (P : oY.ac5 F circumference) (gamma : ℝ → P.charts.Point)
    (L : cPI P gamma) :
    ∃ H : ℝ ≃o ℝ, ∀ x, H x = L.lift x := by
  have hstrict : StrictMono L.lift := strictMono_of_deriv_pos L.odV
  have hP : 0 < c9 := by unfold c9; positivity
  let D := (L.degree : ℝ) * circumference
  have hD : 0 < D := by
    have hh := hstrict hP
    have hp := L.bz4 0
    simp only [zero_add] at hp
    dsimp only [D]
    linarith
  have p8 : Function.Periodic (fun x => L.lift x - D / c9 * x) c9 := by
    intro x
    dsimp only
    rw [L.bz4]
    dsimp only [D]
    field_simp
    ring
  have hint (k : ℤ) : L.lift ((k : ℝ) * c9) = L.lift 0 + (k : ℝ) * D := by
    have hh := p8.int_mul_eq k
    have hcancel : D / c9 * ((k : ℝ) * c9) = (k : ℝ) * D := by
      field_simp
    simp only [mul_zero, sub_zero, hcancel] at hh
    linarith
  have hsurj : Function.Surjective L.lift := by
    intro y
    let k : ℤ := ⌊(y - L.lift 0) / D⌋
    have hlo : (k : ℝ) * D ≤ y - L.lift 0 :=
      (le_div_iff₀ hD).mp (Int.floor_le _)
    have hhi : y - L.lift 0 < ((k : ℝ) + 1) * D :=
      (div_lt_iff₀ hD).mp (Int.lt_floor_add_one _)
    apply intermediate_value_univ ((k : ℝ) * c9)
      (((k + 1 : ℤ) : ℝ) * c9) L.regular.continuous
    rw [hint k, hint (k + 1)]
    simp only [Int.cast_add, Int.cast_one]
    constructor <;> linarith
  exact ⟨hstrict.orderIsoOfSurjective L.lift hsurj, fun _ => rfl⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
def guS (a b : ℝ) : aW →L[ℝ] aW :=
  (a • (EuclideanSpace.proj 0 : aW →L[ℝ] ℝ) +
    b • (EuclideanSpace.proj 1 : aW →L[ℝ] ℝ)).smulRight e0 +
    (EuclideanSpace.proj 1 : aW →L[ℝ] ℝ).smulRight e1
theorem h8k (a b : ℝ) (v : aW) :
    guS a b v = g8 (a * v 0 + b * v 1) (v 1) := by
  ext i
  fin_cases i <;> simp [guS, g8]
theorem uuD (a b : ℝ) : (guS a b).det = a := by
  change LinearMap.det (guS a b).toLinearMap = a
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, h8k, g8]
theorem k9Q
    {T : aW → aW} (hT : Qy ℝ T)
    (kJ : ∀ p, T p 1 = p 1) (p v : aW) : fderiv ℝ T p v 1 = v 1 := by
  let L : aW →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hfun : L ∘ T = L := funext kJ
  have hd := (L.hasFDerivAt.comp p (hT p).hasFDerivAt).fderiv
  rw [hfun, L.fderiv] at hd
  exact (congrArg (fun A : aW →L[ℝ] ℝ => A v) hd).symm
theorem lao
    {T : aW → aW} (hT : Qy ℝ T)
    (kJ : ∀ p, T p 1 = p 1) (p : aW) :
    fderiv ℝ T p = guS (fderiv ℝ T p e0 0) (fderiv ℝ T p e1 0) := by
  ext v i
  have hv : v = v 0 • e0 + v 1 • e1 := by
    ext j
    fin_cases j <;> simp
  fin_cases i
  · rw [h8k]
    change fderiv ℝ T p v 0 = fderiv ℝ T p e0 0 * v 0 + fderiv ℝ T p e1 0 * v 1
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [h8k]
    exact k9Q hT kJ p v
theorem ozV
    {T : aW → aW} (hT : Qy ℝ T)
    (kJ : ∀ p, T p 1 = p 1) (p : aW) :
    (fderiv ℝ T p).det = fderiv ℝ T p e0 0 := by
  calc
    _ = (guS (fderiv ℝ T p e0 0) (fderiv ℝ T p e1 0)).det :=
      congrArg (fun A : aW →L[ℝ] aW => A.det)
        (lao hT kJ p)
    _ = _ := uuD _ _
theorem guF
    (T : aW ≃ₜ aW) (kJ : ∀ p, T p 1 = p 1) (p : aW) :
    T.symm p 1 = p 1 := by
  simpa only [Homeomorph.apply_symm_apply] using (kJ (T.symm p)).symm
theorem k9W
    (T : aW ≃ₜ aW) (hT : Qy ℝ T)
    (hi : Qy ℝ T.symm) (kJ : ∀ p, T p 1 = p 1) (p : aW) :
    fderiv ℝ T.symm (T p) e0 0 * fderiv ℝ T p e0 0 = 1 ∧
      fderiv ℝ T.symm (T p) e0 0 * fderiv ℝ T p e1 0 +
        fderiv ℝ T.symm (T p) e1 0 = 0 := by
  have hfun : T.symm ∘ T = id := by funext q; simp
  have hd := ((hi (T p)).hasFDerivAt.comp p (hT p).hasFDerivAt).fderiv
  rw [hfun, fderiv_id] at hd
  have aJ9 (i : Fin 2) := congrArg (fun A : aW →L[ℝ] aW =>
    A (EuclideanSpace.single i 1) 0) hd
  rw [lao hT kJ,
    lao hi (guF T kJ)] at aJ9
  constructor
  · simpa [ContinuousLinearMap.comp_apply, h8k, g8]
      using (aJ9 0).symm
  · simpa [ContinuousLinearMap.comp_apply, h8k, g8]
      using (aJ9 1).symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.ah9
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "nu" => volume.restrict (Icc (0 : ℝ) c9)
local instance : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr
  ((measure_mono interior_subset).trans_lt aR3.measure_lt_top).ne
theorem upz
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (he : Qn (𝓡 n) (𝓡 m) 1 e)
    (hA : Qk (𝓡 2) (𝓡 n) 1 A.annulus.map S)
    (hc0 : Qi (e ∘ c0)) (hc1 : Qi (e ∘ c1))
    (hH0 : ∀ y, H0 (y + c9) = H0 y + D)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + D)
    {U : aW → E} {O : Set aW} (hO : IsOpen O)
    (hsub : O ⊆ bWu) (hU : Qo U O)
    (hae : U =ᵐ[volume.restrict O] A.annulus.fez) :
    EqOn U (e ∘ A.annulus.map) (O ∩ S) ∧
      ∀ x, g8 x 0 ∈ O → U (g8 x 0) = e (c0 (A.arz x)) := by
  have hf : Qo (e ∘ A.annulus.map) S :=
    he.continuous.comp_continuousOn hA.continuousOn
  have auN : U =ᵐ[volume.restrict (O ∩ S)] (e ∘ A.annulus.map) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae,
      ae_restrict_mem (hO.inter isOpen_interior).measurableSet] with p hp upA
    have hn : ¬p 1 < 0 := not_lt.mpr
      (((aZJ p).mp upA.2).2.2.1.le)
    simpa only [amP.fez, cQt,
      if_neg hn] using hp
  have h0 : Qi (e ∘ (c0 ∘ A.arz)) :=
    hc0.comp (A.cQq hH0 hH1).1
  have h1 : Qi (e ∘ (c1 ∘ A.aBB)) :=
    hc1.comp (A.cQq hH0 hH1).2
  have hpoint := A.k7r he hA h0.integrableOn_Icc h1.integrableOn_Icc
  refine ⟨Measure.eqOn_open_of_ae_eq auN (hO.inter isOpen_interior)
    (hU.mono inter_subset_left) (hf.mono inter_subset_right), ?_⟩
  exact uhx hO hsub hU hf h0 auN
    ((Lp.memLp (A.annulus.column 1)).integrable (by norm_num))
    (hpoint.mono fun x hx s hs => (hx s hs).1)
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology ContDiff Manifold
namespace PoincareMT.ah9
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "I" => Icc (0 : ℝ) c9
theorem upK
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Qi Q) (hei : IsEmbedding e)
    {bound : ℝ} (hb : ∀ q, ‖Q q‖ ≤ bound) (hpos : ∀ q v, 0 ≤ Q q v v)
    {r : ℝ} (hr : 0 < r)
    (ai4 : ∀ C : ah9 (n := n) e R c0 c1 H0 H1 k D,
      A.annulus.anI Q r ≤ C.annulus.anI Q r)
    {aie ajd : ℝ → ℝ} (hm0 : Monotone aie) (hm1 : Monotone ajd)
    (hp0 : ∀ x, aie (x + c9) = aie x + c9)
    (hp1 : ∀ x, ajd (x + c9) = ajd x + c9)
    (hn0 : aie 0 ∈ I) (hn1 : ajd 0 ∈ I)
    {K : Set aW} [DecidablePred (· ∈ K)] (hK : Qu K) (hKS : K ⊆ S)
    (f : aW → M) (V : Fin 2 → aW → E)
    (hf : MemLp (e ∘ f) 2 (volume.restrict K))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict K))
    (ht : ∀ i, ∀ᵐ p ∂volume.restrict K,
      V i p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (f p)))
    (alh : ∀ (phi : aW → ℝ), Qj ℝ 1 phi → ∀ i : Fin 2,
      (∫ p in K, phi p • V i p) +
        (∫ p in K, fderiv ℝ phi p (EuclideanSpace.single i 1) • e (f p)) =
      (∫ p in K, phi p • A.annulus.column i p) +
        (∫ p in K, fderiv ℝ phi p (EuclideanSpace.single i 1) • e (A.annulus.map p)) +
      if i = 1 then
        (∫ x in I, phi (g8 x 1) • e (c1 (ajd x)) -
          phi (g8 x 0) • e (c0 (aie x))) -
        (∫ x in I, phi (g8 x 1) • e (c1 (A.aBB x)) -
          phi (g8 x 0) • e (c0 (A.arz x))) else 0)
    {u : aW → ℝ} {W : Fin 2 → aW → ℝ}
    (hu : MemLp u 2 (volume.restrict K))
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict K))
    (zW : ∀ (phi : aW → ℝ), Qj ℝ 1 phi → ∀ i : Fin 2,
      (∫ p in K, phi p * W i p) +
        (∫ p in K, fderiv ℝ phi p (EuclideanSpace.single i 1) * u p) =
      (∫ p in K, phi p * A.azH i p) +
        (∫ p in K, fderiv ℝ phi p (EuclideanSpace.single i 1) * A.phase p) +
      if i = 1 then
        (∫ x in I, phi (g8 x 1) * (H1 (ajd x) + A.offset) -
          phi (g8 x 0) * H0 (aie x)) -
        (∫ x in I, phi (g8 x 1) * (H1 (A.aBB x) + A.offset) -
          phi (g8 x 0) * H0 (A.arz x)) else 0)
    (auN : (fun p => R (e (K.piecewise f A.annulus.map p))) =ᵐ[mu]
      fun p => lO (k * K.piecewise u A.phase p)) :
    (∫ p in K, (Q (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) +
      Q (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)) / 2) ≤
      (max r r⁻¹) ^ 2 *
        ∫ p in K, (Q (f p) (V 0 p) (V 0 p) + Q (f p) (V 1 p) (V 1 p)) / 2 := by
  obtain ⟨B, cGs, upL⟩ := A.annulus.und
    (d0 := c0 ∘ aie) (d1 := c1 ∘ ajd) hK hKS f V hf hV ht alh
  have upM : (fun p => R (e (B.map p))) =ᵐ[mu]
      fun p => lO (k * K.piecewise u A.phase p) := by
    simpa only [cGs] using auN
  obtain ⟨C, _hc0, _hc1, bvz, upN, _hCu, _hCW, _hCoffset⟩ :=
    A.upB hm0 hm1 hp0 hp1 hn0 hn1 B
      hK hKS hu hW zW upM
  have hfm : AEStronglyMeasurable f (volume.restrict K) := by
    let : TopologicalSpace.PseudoMetrizableSpace M := hei.isInducing.pseudoMetrizableSpace
    exact hei.aestronglyMeasurable_comp_iff.mp hf.aestronglyMeasurable
  apply upO R A C Q hQ hei hb hpos hr (ai4 C)
    hK hKS f hfm V hV (bvz.trans cGs)
  intro i
  simpa only [upN i] using upL i
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Manifold SchwartzMap
namespace PoincareMT
open Proofs.lT
private theorem k9c {m : ℕ} {X : Type*}
    [Qm X] {mu : Measure X} {g : ℕ → X → Qa ℝ (Fin m)}
    (h : Tendsto (fun j => eLpNorm (g j) 2 mu) atTop (𝓝 0)) (a : Fin m) :
    Tendsto (fun j => eLpNorm (fun z => g j z a) 2 mu) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro j
  exact eLpNorm_mono (fun z => PiLp.norm_apply_le (g j z) a)
namespace ah9
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {axK : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
theorem upy
    (A : ah9 (n := n) e axK c0 c1 H0 H1 k D)
    (he : ContMDiff (𝓡 n) (𝓡 m) 1 e)
    (hA : ContMDiffOn (𝓡 2) (𝓡 n) 1 A.annulus.map S)
    (hc0 : Continuous (e ∘ c0)) (hc1 : Continuous (e ∘ c1))
    (hH0 : ∀ y, H0 (y + c9) = H0 y + D)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + D)
    {x H epsilon R : ℝ} (a8C : 0 < H) (hx : H < x)
    (hP : x + H < c9) (hH : H < 1)
    (hepsilon : 0 < epsilon) (hRH : R ≤ H) :
    let u := fun z => e (A.annulus.map (z + g8 x 0))
    let V := fun i z => A.annulus.column i (z + g8 x 0)
    let b := fun s => e (c0 (A.arz (s + x)))
    ∀ᵐ r ∂volume.restrict (Icc epsilon R), ∀ a : Fin m,
      MemLp (fun theta => u (r • lO theta) a)
        2 (volume.restrict (Icc (0 : ℝ) Real.pi)) ∧
      (∀ (test : 𝓢(aW, ℝ)) (i : Fin 2),
        (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
          V i z a * test z + u z a * fderiv ℝ test z (basis i)) =
          r * (∫ theta in (0 : ℝ)..Real.pi,
            u (r • lO theta) a * test (r • lO theta) * lO theta i) -
          (basis 1) i * ∫ s in (-r)..r, b s a * test (s • basis 0)) ∧
      MemLp (fun theta => -r * Real.sin theta * V 0 (r • lO theta) a +
        r * Real.cos theta * V 1 (r • lO theta) a)
          2 (volume.restrict (Icc (0 : ℝ) Real.pi)) ∧
      ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 Real.pi ∧
        (v =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)]
          fun theta => u (r • lO theta) a) ∧
        v 0 = b r a ∧ v Real.pi = b (-r) a ∧
        ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
          v t - v s = ∫ theta in s..t,
            -r * Real.sin theta * V 0 (r • lO theta) a +
              r * Real.cos theta * V 1 (r • lO theta) a := by
  obtain ⟨hu, hV, hb, f, hf, hval, hcol, htrace⟩ :=
    A.oyY he hA hc0 hc1 hH0 hH1 a8C hx hP hH
  apply ae_all_iff.mpr
  intro a
  have hder (j : ℕ) (z : aW) (i : Fin 2) :
      fderiv ℝ (fun y => f j y a) z (basis i) =
        (fderiv ℝ (f j) z (EuclideanSpace.single i 1)) a := by
    let L : E →L[ℝ] ℝ := EuclideanSpace.proj a
    have hd := (L.hasFDerivAt.comp z ((hf j).differentiable one_ne_zero z).hasFDerivAt).fderiv
    change fderiv ℝ (L ∘ f j) z (basis i) = _
    rw [hd, EuclideanSpace.basisFun_apply]
    rfl
  have w8 (s : ℝ) : s • basis 0 = g8 s 0 := by
    ext i
    fin_cases i <;> simp [g8, EuclideanSpace.basisFun_apply]
  apply oyZ hepsilon hRH
    (fun z => e (A.annulus.map (z + g8 x 0)) a)
    (fun i z => A.annulus.column i (z + g8 x 0) a)
    (fun s => e (c0 (A.arz (s + x))) a)
    (hu.eval_piLp a) (fun i => (hV i).eval_piLp a) (hb.eval_piLp a)
    (fun j z => f j z a) (fun j => by
      change ContDiff ℝ 1 ((EuclideanSpace.proj (𝕜 := ℝ) a) ∘ f j)
      exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (hf j))
  · simpa only [Pi.sub_def, PiLp.sub_apply] using k9c hval a
  · intro i
    simpa only [hder, PiLp.sub_apply] using k9c (hcol i) a
  · simpa only [w8, PiLp.sub_apply] using k9c htrace a
end ah9
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem uhm
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (e : Q.charts.Point → Qa ℝ (Fin m))
    (he : Qn (𝓡 ((n + 1) + 1)) (𝓡 m) ∞ e)
    (hemb : Topology.IsEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    (axK : Qa ℝ (Fin m) →L[ℝ] aW)
    (hR : ∀ q, axK (e q) = aSK q.1.2)
    (C : ℝ → Q.charts.Point)
    (hC : Qn (𝓘(ℝ, ℝ)) (𝓡 ((n + 1) + 1)) 1 C)
    (l7 : jV (n := (n + 1) + 1) C 0 ≠ 0) :
    ∃ (H : Qa ℝ (Fin m) → Qa ℝ (Fin ((n + 1) + 1)))
      (A : Qa ℝ (Fin ((n + 1) + 1)) → Q.charts.Point)
      (beta : Qa ℝ (Fin ((n + 1) + 1)) → ℝ)
      (L : NNReal) (rho delta eta K : ℝ),
      0 < rho ∧ 0 < delta ∧ 0 < eta ∧ eta ≤ rho / 4 ∧ 0 < K ∧
      H (e (C 0)) = 0 ∧ A 0 = C 0 ∧
      Qj ℝ 1 H ∧ LipschitzWith L H ∧ (∀ y, ‖fderiv ℝ H y‖ ≤ K) ∧
      Qk (𝓡 ((n + 1) + 1)) (𝓡 ((n + 1) + 1)) 1 A (ball 0 (2 * rho)) ∧
      Ql ℝ 1 beta (ball 0 (2 * rho)) ∧
      (∀ y ∈ ball 0 (2 * rho), axK (e (A y)) =
        Proofs.lT.lO ((c9 / circumference) * beta y)) ∧
      (∀ y ∈ closedBall 0 rho, ‖fderiv ℝ (e ∘ A) y‖ ≤ K) ∧
      (∀ q : Q.charts.Point, dist (e q) (e (C 0)) < delta →
        ‖H (e q)‖ < rho / 4 ∧ A (H (e q)) = q) ∧
      ∀ t ∈ Ioo (-eta) eta,
        H (e (C t)) = EuclideanSpace.single 0 t ∧
        A (EuclideanSpace.single 0 t) = C t := by
  let := Q.charts.chartedSpace
  obtain ⟨U, angle, hU, hCU, hangle, hquot⟩ :=
    ozg P Q (C 0)
  obtain ⟨H, A, L, rho, delta, eta, K, jD, hdelta, jh, uqs, hK,
    hH0, hA0, hH, zO, hHD, hA, hAU, hAD, hcap, mJ⟩ :=
    uqt e he hemb yA C hC l7 hU hCU
  refine ⟨H, A, angle ∘ A, L, rho, delta, eta, K, jD, hdelta, jh, uqs, hK,
    hH0, hA0, hH, zO, hHD, hA, ?_, ?_, hAD, hcap, mJ⟩
  · exact contMDiffOn_iff_contDiffOn.mp ((hangle.of_le (by simp)).comp hA hAU)
  · intro y hy
    rw [hR, ← hquot (A y) (hAU hy), dmt]
    rfl
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem uqA
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (q : Q.charts.Point)
    {z : Qa ℝ (Fin ((n + 1) + 1))}
    (hz : z ∈ (extChartAt (𝓡 ((n + 1) + 1)) q).target) :
    ∃ (O : Set (Qa ℝ (Fin ((n + 1) + 1))))
      (beta : Qa ℝ (Fin ((n + 1) + 1)) → ℝ),
      IsOpen O ∧ z ∈ O ∧ O ⊆ (extChartAt (𝓡 ((n + 1) + 1)) q).target ∧
      Ql ℝ ∞ beta O ∧ ∀ y ∈ O,
        P.circle.quotient (beta y) = ((extChartAt (𝓡 ((n + 1) + 1)) q).symm y).1.2 := by
  let c := extChartAt (𝓡 ((n + 1) + 1)) q
  obtain ⟨U, beta, hU, hzU, aam, hquot⟩ :=
    ozg P Q (c.symm z)
  let O := c.target ∩ c.symm ⁻¹' U
  have hi (y : Qa ℝ (Fin ((n + 1) + 1))) (hy : y ∈ c.target) :
      ContMDiffAt (𝓡 ((n + 1) + 1)) (𝓡 ((n + 1) + 1)) ∞ c.symm y :=
    (contMDiffOn_extChartAt_symm (n := ∞) q y hy).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hy)
  have hO : IsOpen O := isOpen_iff_mem_nhds.mpr fun y hy =>
    inter_mem ((isOpen_extChartAt_target q).mem_nhds hy.1)
      ((hi y hy.1).continuousAt (hU.mem_nhds hy.2))
  refine ⟨O, beta ∘ c.symm, hO, ⟨hz, hzU⟩, inter_subset_left, ?_, ?_⟩
  · intro y hy
    exact (contMDiffAt_iff_contDiffAt.mp
      (((aam (c.symm y) hy.2).contMDiffAt (hU.mem_nhds hy.2)).comp y
        (hi y hy.1))).contDiffWithinAt
  · intro y hy
    exact hquot (c.symm y) hy.2
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem upX
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    {e : Q.charts.Point → Qa ℝ (Fin m)} {gamma : ℝ → Q.charts.Point}
    (A : cfO (n := (n + 1) + 1) e gamma)
    {L : ℝ → ℝ} (hL : Qi L)
    (hquot : ∀ x, P.circle.quotient (L x) = (gamma x).1.2) :
    ∃ u : aW → ℝ, Qi u ∧
      (∀ p, P.circle.quotient (u p) = (A.map p).1.2) ∧
      ∀ x, u (lO x) = L x := by
  let f : aW → P.circle.Point := fun p => (A.map p).1.2
  have hf : Qi f := continuous_snd.comp (continuous_fst.comp A.continuous)
  have hbase : P.circle.quotient (L 0) = f (lO 0) := by
    dsimp only [f]
    rw [A.boundary]
    exact hquot 0
  let cov := AddCircle.isCoveringMap_coe circumference
  obtain ⟨u, hu, -⟩ := cov.existsUnique_continuousMap_lifts
    ⟨f, hf⟩ (lO 0) (L 0) hbase
  have huq (p : aW) : P.circle.quotient (u p) = (A.map p).1.2 := congrFun hu.2 p
  have hc : Continuous (lO : ℝ → aW) := by unfold lO; fun_prop
  have heq := cov.eq_of_comp_eq (u.continuous.comp hc) hL
    (show (fun x => (u (lO x) : AddCircle circumference)) =
      (fun x => (L x : AddCircle circumference)) from by
        funext x
        exact (huq _).trans ((congrArg (fun q : Q.charts.Point => q.1.2)
          (A.boundary x)).trans (hquot x).symm)) 0 hu.1
  exact ⟨u, u.continuous, huq, congrFun heq⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PoincareMT.ah9
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "S" => interior pJ
local notation "O" => bWu
local notation "I" => Icc (0 : ℝ) c9
local notation "ei" i => EuclideanSpace.single (i : Fin 2) (1 : ℝ)
theorem uqa
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (hH0 : ∀ y, H0 (y + c9) = H0 y + D)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + D)
    {x H : ℝ} (hx : H < x) (hP : x + H < c9) (hH : H < 1) :
    let K := closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}
    let u := fun z => A.phase (z + g8 x 0)
    let V := fun i z => A.azH i (z + g8 x 0)
    let b := fun s => H0 (A.arz (s + x))
    MemLp u 2 (volume.restrict K) ∧ (∀ i, MemLp (V i) 2 (volume.restrict K)) ∧
      MemLp b 2 (volume.restrict (Icc (-H) H)) ∧
      ∃ f : ℕ → aW → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
        Tendsto (fun j => eLpNorm (f j - u) 2 (volume.restrict K)) atTop (𝓝 0) ∧
        (∀ i, Tendsto (fun j => eLpNorm (fun z =>
          fderiv ℝ (f j) z (ei i) - V i z) 2 (volume.restrict K)) atTop (𝓝 0)) ∧
        Tendsto (fun j => eLpNorm (fun s => f j (g8 s 0) - b s)
          2 (volume.restrict (Icc (-H) H))) atTop (𝓝 0) := by
  classical
  let K := closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}
  let T := fun z : aW => z + g8 x 0
  have hT : MeasurePreserving T volume volume := measurePreserving_add_right volume _
  have hbase : ∀ᵐ z ∂volume.restrict K, T z ∈ S := guy hx hP hH
  have hK : MeasurableSet K := measurableSet_closedBall.inter
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  obtain ⟨oF, alb, hc, hs, iJ⟩ := uo8 hx hP hH
  let F := fun p => oF p * A.c95 p
  let W := fun i => (O).indicator (fun p => oF p * A.d6z i p +
    fderiv ℝ oF p (ei i) * A.c95 p)
  let beta := fun y => oF (g8 y 0) * H0 (A.arz y)
  obtain ⟨hF, hW, f, hf, hval, hcol, htrace⟩ :=
    A.uqI hH0 hH1 oF alb hc hs
  have bBY : (F ∘ T) =ᵐ[volume.restrict K] (fun z => A.phase (T z)) := by
    filter_upwards [hbase, ae_restrict_mem hK] with z hz hzK
    have hone : oF (T z) = 1 := (iJ z hzK.1).self_of_nhds
    simp only [Function.comp_apply, F, hone,
      c95, guv _ _ hz, one_mul]
  have dxv (i : Fin 2) : (W i ∘ T) =ᵐ[volume.restrict K]
      (fun z => A.azH i (T z)) := by
    filter_upwards [hbase, ae_restrict_mem hK] with z hz hzK
    have hone : oF (T z) = 1 := (iJ z hzK.1).self_of_nhds
    have hd : fderiv ℝ oF (T z) = 0 := by
      rw [(iJ z hzK.1).fderiv_eq]
      exact (hasFDerivAt_const (x := T z) (c := (1 : ℝ))).fderiv
    simp only [Function.comp_apply, W, indicator_of_mem (jvt hz),
      hone, hd, zero_apply,
      zero_mul, add_zero, one_mul, d6z,
      guv _ _ hz]
  have agN : Continuous (fun s => H0 (A.arz (s + x))) :=
    (H0.continuous.comp (A.cQq hH0 hH1).1).comp
      (continuous_id.add continuous_const)
  have hb : MemLp (fun s => H0 (A.arz (s + x))) 2
      (volume.restrict (Icc (-H) H)) :=
    (memLp_two_iff_integrable_sq agN.aestronglyMeasurable).mpr
      ((agN.pow 2).integrableOn_Icc)
  let g := fun j z => f j (T z)
  have hg (j : ℕ) : ContDiff ℝ 1 (g j) :=
    ((hf j).of_le (by simp)).comp (contDiff_id.add contDiff_const)
  have hder (j : ℕ) (z : aW) (i : Fin 2) :
      fderiv ℝ (g j) z (ei i) = fderiv ℝ (f j) (T z) (ei i) := by
    dsimp only [g, T]
    rw [fderiv_comp_add_right]
  have hpull {w : aW → ℝ} (hw : AEStronglyMeasurable w volume) :
      eLpNorm (w ∘ T) 2 (volume.restrict K) ≤ eLpNorm w 2 volume := by
    calc
      _ ≤ eLpNorm (w ∘ T) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = _ := eLpNorm_comp_measurePreserving hw hT
  refine ⟨((hF.comp_measurePreserving hT).restrict K).ae_eq bBY,
    (fun i => (((hW i).comp_measurePreserving hT).restrict K).ae_eq (dxv i)),
    hb, g, hg, ?_, ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hval
      (fun _ => bot_le)
    intro j
    calc
      _ = eLpNorm ((f j - F) ∘ T) 2 (volume.restrict K) := by
        apply eLpNorm_congr_ae
        filter_upwards [bBY] with z hz
        exact congrArg (fun a => g j z - a) hz.symm
      _ ≤ _ := hpull ((hf j).continuous.aestronglyMeasurable.sub hF.aestronglyMeasurable)
  · intro i
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcol i)
      (fun _ => bot_le)
    intro j
    calc
      _ = eLpNorm ((fun p => fderiv ℝ (f j) p (ei i) - W i p) ∘ T)
          2 (volume.restrict K) := by
        apply eLpNorm_congr_ae
        filter_upwards [dxv i] with z hz
        dsimp only [Function.comp_apply] at hz
        dsimp only [Function.comp_apply]
        rw [hder, hz]
      _ ≤ _ := hpull ((((hf j).continuous_fderiv (by simp)).clm_apply
          continuous_const).aestronglyMeasurable.sub (hW i).aestronglyMeasurable)
  · have w8 : Continuous (fun y : ℝ => g8 y 0) := by
      have hd : ContDiff ℝ 1 (fun y : ℝ => g8 y 0) := by
        apply contDiff_euclidean.mpr
        intro i
        fin_cases i
        · exact contDiff_id
        · exact contDiff_const
      exact hd.continuous
    have aam : Continuous beta := (alb.continuous.comp w8).mul
      (H0.continuous.comp (A.cQq hH0 hH1).1)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htrace
      (fun _ => bot_le)
    intro j
    have hec : Continuous (fun y => f j (g8 y 0) - beta y) :=
      ((hf j).continuous.comp w8).sub aam
    have heM : MemLp (fun y => f j (g8 y 0) - beta y)
        2 (volume.restrict I) :=
      (memLp_two_iff_integrable_sq hec.aestronglyMeasurable).mpr
        ((hec.pow 2).integrableOn_Icc)
    have hmem : ∀ᵐ s ∂volume.restrict (Icc (-H) H), s + x ∈ I := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hp := (h7L
      (measurePreserving_add_right volume x) measurableSet_Icc hmem heM).2
    calc
      _ = eLpNorm (fun s => f j (g8 (s + x) 0) - beta (s + x))
          2 (volume.restrict (Icc (-H) H)) := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hpoint : g8 s 0 ∈ closedBall (0 : aW) H := by
          have heq : g8 s 0 = EuclideanSpace.single (0 : Fin 2) s := by
            ext i
            fin_cases i <;> simp [g8]
          rw [mem_closedBall_zero_iff, heq, PiLp.norm_single, Real.norm_eq_abs]
          exact abs_le.mpr hs
        have ht : T (g8 s 0) = g8 (s + x) 0 := by
          ext i
          fin_cases i <;> simp [T, g8]
        have hone : oF (g8 (s + x) 0) = 1 := by
          rw [← ht]
          exact (iJ _ hpoint).self_of_nhds
        simp only [g, beta, ht, hone, one_mul]
      _ ≤ _ := hp
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology ContDiff ENNReal Manifold
namespace PoincareMT.ah9
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem uhb
    (e : M → E) (he : Qn (𝓡 n) (𝓡 m) 1 e) (hei : IsClosedEmbedding e)
    (yA : q6.aKE (n := n) e)
    (R : E →L[ℝ] aW) (c0 c1 : ℝ → M) (hc0 : Qi c0) (hc1 : Qi c1)
    (H0 H1 : ℝ ≃o ℝ) {frequency D : ℝ} (hf : frequency ≠ 0)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + D)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + D)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qi B)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ q, ‖B q‖ ≤ K)
    (hpos : ∀ q v, 0 ≤ B q v v) (hsymm : ∀ q v w, B q v w = B q w v)
    {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v)
    {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo ≤ hi)
    (A0 : ah9 (n := n) e R c0 c1 H0 H1 frequency D) :
    ∃ r ∈ Icc lo hi,
      ∃ L : ah9 (n := n) e R c0 c1 H0 H1 frequency D,
        ∀ s ∈ Icc lo hi,
          ∀ A : ah9 (n := n) e R c0 c1 H0 H1 frequency D,
            L.annulus.anI B r ≤ A.annulus.anI B s := by
  classical
  let X := ah9 (n := n) e R c0 c1 H0 H1 frequency D
  let T : Set ℝ := range (fun P : Icc lo hi × X => P.2.annulus.anI B P.1)
  have hne : T.Nonempty :=
    ⟨A0.annulus.anI B lo, (⟨lo, le_rfl, hlohi⟩, A0), rfl⟩
  have jG : BddBelow T := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact P.2.annulus.ouJ B hpos (hlo.le.trans P.1.property.1)
  obtain ⟨u, hanti, hlim, hu⟩ := exists_seq_tendsto_sInf hne jG
  change ∀ j, ∃ P : Icc lo hi × X, P.2.annulus.anI B P.1 = u j at hu
  choose P hP using hu
  let r := fun j : ℕ => ((P j).1 : ℝ)
  let A := fun j => (P j).2
  have hr (j : ℕ) : r j ∈ Icc lo hi := (P j).1.property
  have hA (j : ℕ) : (A j).annulus.anI B (r j) = u j := hP j
  let h7R := max lo⁻¹ hi
  have ae08 : 0 ≤ h7R := (inv_nonneg.mpr hlo.le).trans (le_max_left _ _)
  have hcols (j : ℕ) (i : Fin 2) :
      ‖(A j).annulus.column i‖ ^ 2 ≤ 2 * C * h7R * u 0 := by
    calc
      _ ≤ 2 * C * (A j).annulus.energy B :=
        (A j).annulus.unb B hB hei.isEmbedding hb hpos hC atg i
      _ ≤ 2 * C * (h7R * (A j).annulus.anI B (r j)) :=
        mul_le_mul_of_nonneg_left
          ((A j).annulus.ueC B hB hei.isEmbedding hb hpos hlo (hr j))
          (by positivity)
      _ = (2 * C * h7R) * u j := by rw [hA]; ring
      _ ≤ (2 * C * h7R) * u 0 :=
        mul_le_mul_of_nonneg_left (hanti (Nat.zero_le j)) (by positivity)
  obtain ⟨r0, hr0, k, hk, bOW⟩ := isCompact_Icc.tendsto_subseq hr
  obtain ⟨l, L, hl, -, aaj, htarget, -, -, -, -, -, -⟩ :=
    uqV e he hei yA R c0 c1 hc0 hc1 H0 H1 hf hH0 hH1
      (fun j => A (k j)) (fun j i => hcols (k j) i)
  have uqW : Tendsto (fun j => r (k (l j))) atTop (𝓝 r0) := bOW.comp hl.tendsto_atTop
  have hlsc := M64.uqX hei.isEmbedding B hB hK hb hpos hsymm
    hlo hr0 (fun j => r (k (l j))) (fun j => hr (k (l j))) uqW
    (fun j => (A (k (l j))).annulus) L.annulus (fun j i => hcols (k (l j)) i) aaj htarget
  have zQ : Tendsto (fun j => (A (k (l j))).annulus.anI B (r (k (l j))))
      atTop (𝓝 (sInf T)) := by
    simpa only [hA, Function.comp_def] using hlim.comp (hk.comp hl).tendsto_atTop
  rw [zQ.liminf_eq] at hlsc
  refine ⟨r0, hr0, L, fun s hs Q => hlsc.trans (csInf_le jG ?_)⟩
  exact ⟨(⟨s, hs⟩, Q), rfl⟩
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set MeasureTheory Topology
open scoped ContDiff Manifold
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem ah9.ug6
    {R : Qa ℝ (Fin m) →L[ℝ] aW} {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
    (hk : k ≠ 0) (hD : D ≠ 0)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + D)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + D)
    (hc0 : Qi (e ∘ c0)) (hc1 : Qi (e ∘ c1))
    (T : E →L[ℝ] ℝ) {v0 v1 : ℝ} (hne : v0 ≠ v1)
    (h0 : ∀ x, T (e (c0 x)) = v0) (h1 : ∀ x, T (e (c1 x)) = v1)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qi B)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K)
    (hpos : ∀ q v, 0 ≤ B q v v) {C : ℝ}
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v)
    {cap : ℝ} (hcap : 0 < cap) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
      ∀ A : ah9 (n := n) e R c0 c1 H0 H1 k D,
        ∀ r : ℝ, 0 < r → A.annulus.anI B r ≤ cap → r ∈ Ioo lo hi := by
  let alpha := D ^ 2 / (2 * c9 * max ((‖R‖ ^ 2 / k ^ 2) * C) 1)
  let beta := c9 * (v1 - v0) ^ 2 / (2 * max (‖T‖ ^ 2 * C) 1)
  have hP : 0 < c9 := by unfold c9; positivity
  have aal : 0 < alpha := div_pos (sq_pos_of_ne_zero hD)
    (mul_pos (mul_pos (by norm_num) hP) (lt_max_of_lt_right zero_lt_one))
  have aam : 0 < beta := div_pos
    (mul_pos hP (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)))
    (mul_pos (by norm_num) (lt_max_of_lt_right zero_lt_one))
  have oW : 0 < cap + 1 := by linarith
  let lo := beta / (cap + 1)
  let hi := max ((cap + 1) / alpha) (lo + 1)
  have hlo : 0 < lo := div_pos aam oW
  refine ⟨lo, hi, hlo, (lt_add_one lo).trans_le (le_max_right _ _), ?_⟩
  intro A r hr zQ
  have hh : alpha * r ≤ cap := by
    have hh := (A.ug7 hk B hB hei hb hpos atg hr).trans zQ
    calc
      alpha * r = r * D ^ 2 / (2 * c9 * max ((‖R‖ ^ 2 / k ^ 2) * C) 1) := by
        dsimp only [alpha]
        ring
      _ ≤ cap := hh
  have hv : beta * r⁻¹ ≤ cap := by
    have hv := (A.ug8 hH0 hH1 hc0 hc1 T h0 h1
      B hB hei hb hpos atg hr).trans zQ
    calc
      beta * r⁻¹ = r⁻¹ * c9 * (v1 - v0) ^ 2 / (2 * max (‖T‖ ^ 2 * C) 1) := by
        dsimp only [beta]
        ring
      _ ≤ cap := hv
  have nW : lo < r := by
    apply (div_lt_iff₀ oW).mpr
    have hh := mul_lt_mul_of_pos_right (hv.trans_lt (lt_add_one cap)) hr
    have heq : beta * r⁻¹ * r = beta := by field_simp
    rw [heq] at hh
    simpa only [mul_comm] using hh
  have apz : r < (cap + 1) / alpha := by
    apply (lt_div_iff₀ aal).mpr
    simpa only [mul_comm] using hh.trans_lt (lt_add_one cap)
  exact ⟨nW, apz.trans_le (le_max_left _ _)⟩
namespace M64
end M64
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
variable {n m : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem ovl
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (e : Q.charts.Point → Qa ℝ (Fin m))
    (he : Qn (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e)
    (R : Qa ℝ (Fin m) →L[ℝ] aW)
    (hR : ∀ q, R (e q) = aSK q.1.2)
    (c0 c1 : ℝ → Q.charts.Point) (hp0 : Function.Periodic c0 c9)
    (hp1 : Function.Periodic c1 c9) (H0 H1 : ℝ ≃o ℝ)
    (hzero : ∀ x, P.circle.quotient (H0 x) = (c0 x).1.2)
    (hone : ∀ x, P.circle.quotient (H1 x) = (c1 x).1.2)
    {D : ℝ} (hdegree : ∀ x, H0 (x + c9) = H0 x + D)
    (B : Q.charts.Point → Qa ℝ (Fin m) →L[ℝ]
      Qa ℝ (Fin m) →L[ℝ] ℝ)
    (hdiag : ∀ (q : Q.charts.Point) (v : Qd (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = (Q.flow.metric time).inner q v v)
    (aie ajd : aZI)
    (A : agw (Q.flow.metric time) (c0 ∘ aie.map) (c1 ∘ ajd.map))
    (hA : Qk (𝓡 2) (𝓡 ((n + 1) + 1)) 1 A.map S) :
    ∃ W : ah9 (n := (n + 1) + 1)
        e R c0 c1 H0 H1 (c9 / circumference) D,
      W.annulus.map = A.map ∧ ∀ r : ℝ,
        W.annulus.anI B r = cav (Q.flow.metric time) A r := by
  let ugf : agw (Q.flow.metric time)
      (c0 ∘ (guc aie).map)
      (c1 ∘ (guc ajd).map) := {
    A with
    bFl := fun x => (A.bFl x).trans
      (congrFun (ovm hp0 aie).symm x)
    bLx := fun x => (A.bLx x).trans
      (congrFun (ovm hp1 ajd).symm x) }
  obtain ⟨W, -, -, hmap, hcol, -⟩ := ugg P Q time
    e he R hR c0 c1 H0 H1 hzero hone hdegree
    (guc aie) (guc ajd)
    (Ico_subset_Icc_self (ovn aie))
    (Ico_subset_Icc_self (ovn ajd)) ugf hA
  refine ⟨W, hmap, ?_⟩
  intro r
  unfold amP.anI cav
  rw [dAh]
  apply integral_congr_ae
  filter_upwards [hcol 0, hcol 1, ae_restrict_of_ae A.beY,
    ae_restrict_mem isOpen_interior.measurableSet] with p h0 h1 hp hm
  rw [hmap, h0, h1,
    eMN (Q.flow.metric time) e he B hdiag
      (hp (interior_subset hm)) 0,
    eMN (Q.flow.metric time) e he B hdiag
      (hp (interior_subset hm)) 1]
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff ENNReal NNReal Bundle
namespace PoincareMT.agK
local notation "Cover" => ℝ × ℝ
def dmz (z : Cover) : aW :=
  g8 (c9 * z.1) (projIcc 0 1 (by norm_num) z.2)
private def ju0 : Cover →L[ℝ] aW :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (c9 • EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)
private theorem ujS (z : Cover) :
    ju0 z = g8 (c9 * z.1) z.2 := by
  ext i
  fin_cases i <;> simp [ju0, g8, EuclideanSpace.basisFun_apply, mul_comm]
theorem ujT :
    ∃ L : ℝ≥0, LipschitzWith L dmz := by
  have bqd : LipschitzWith 1
      (fun z : Cover => (z.1, (projIcc 0 1 (by norm_num) z.2 : ℝ))) := by
    simpa only [max_self, mul_one, Function.comp_def] using!
      LipschitzWith.prod_fst.prodMk
        (((LipschitzWith.subtype_val (Icc (0 : ℝ) 1)).comp
          (LipschitzWith.projIcc (by norm_num : (0 : ℝ) ≤ 1))).comp
            (LipschitzWith.prod_snd : LipschitzWith 1 (@Prod.snd ℝ ℝ)))
  refine ⟨‖ju0‖₊, ?_⟩
  simpa only [mul_one, Function.comp_def, ujS, dmz] using!
    ju0.lipschitz.comp bqd
theorem ujU {z : Cover} (hz : z.1 ∈ Icc (0 : ℝ) 1) :
    dmz z ∈ pJ := by
  have hP : 0 < c9 := by unfold c9; positivity
  have hc := (projIcc 0 1 (by norm_num) z.2).property
  change 0 ≤ c9 * z.1 ∧ c9 * z.1 ≤ c9 ∧
    0 ≤ (projIcc 0 1 (by norm_num) z.2 : ℝ) ∧ (projIcc 0 1 (by norm_num) z.2 : ℝ) ≤ 1
  exact ⟨mul_nonneg hP.le hz.1, by nlinarith [hz.2], hc⟩
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem owF
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1) :
    Qi (A.map ∘ dmz) ∧
      ∀ z : Cover, ∃ L : ℝ≥0, ∃ V ∈ 𝓝 z, ∀ x ∈ V, ∀ y ∈ V,
        g.edist (A.map (dmz x)) (A.map (dmz y)) ≤
          (L : ℝ≥0∞) * edist x y := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : R1Space M := T2Space.r1Space
  let : RegularSpace M := RegularSpace.of_hasBasis
    isCompact_isClosed_basis_nhds (fun _ _ ⟨_, _, h⟩ => h)
  let : T3Space M := ⟨⟩
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hA : LipschitzOnWith
      ⟨A.axD, A.aLK⟩ A.map pJ := by
    intro x hx y hy
    change g.edist (A.map x) (A.map y) ≤ _
    simpa only [ENNReal.coe_nnreal_eq, NNReal.coe_mk, edist_dist, dist_eq_norm] using!
      A.dme ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨L, hL⟩ := ujT
  have hcomp := hA.comp hL.lipschitzOnWith (fun _ hz => ujU hz)
  have hlocal : LocallyLipschitz (A.map ∘ dmz) := by
    apply ujV _ hcomp
    intro x s
    change A.map (g8 (c9 * (x + 1)) _) =
      A.map (g8 (c9 * x) _)
    rw [mul_add, mul_one, A.periodic]
  exact ⟨hlocal.continuous, fun z => hlocal z⟩
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
local notation "Band" => Set.prod (Ioo (1 : ℝ) 2) (Ioo (0 : ℝ) 1)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem owH {H : Plane → ℝ} {V : Cover → ℝ}
    (hHs : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hdV : ∀ z ∈ ajY, Qz V (aVH D H z) z)
    (P : ℝ) {z : Cover} (hz : z ∈ ajY) :
    DifferentiableAt ℝ (a1C H V P) z := by
  have hU := ((eq9 hHs).contDiffAt
    (bO2.mem_nhds hz)).differentiableAt (by simp)
  have dNs : DifferentiableAt ℝ (fun y => V y / P) z := by
    convert! ((hdV z hz).const_smul P⁻¹).differentiableAt using 1
    ext y
    simp [div_eq_mul_inv, mul_comm]
  exact hU.prodMk dNs
theorem ujW {H : Plane → ℝ} {V : Cover → ℝ}
    (hHc : Qi H)
    (hHs : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, Qz V (aVH D H z) z)
    {P : ℝ} (hP : 0 < P)
    (av3 : ∀ z ∈ ajY, V (z + (0, 1)) = V z + P)
    (hrange : ∀ x ∈ aaP, H x ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ z : Cover ∂volume, z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 →
      ∃ n : ℤ, z + (0, (n : ℝ)) ∈ a1C H V P '' Band := by
  let F := a1C H V P
  have aag : volume (F '' c91) = 0 := owB
    (fun z hz => owH D hHs hdV P hz)
  have hae : ∀ᵐ z : Cover ∂volume, z ∉ F '' c91 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using aag
  have hsurj := owL D hHc hHs ab7 hinner o9
    (fun z hz => (hdV z hz).continuousAt.continuousWithinAt) hdV hP av3 hrange
  filter_upwards [hae] with z ulA hzQ
  obtain ⟨x, hx⟩ := hsurj (⟨z, hzQ.1⟩ : bSA)
  have hxval : F (x : Cover) = z := congrArg Subtype.val hx
  have h7v : (x : Cover) ∉ c91 :=
    fun h => ulA ⟨x, h, hxval⟩
  let n : ℤ := ⌊(x : Cover).2⌋
  have aF3 : (x : Cover).2 ≠ (n : ℝ) := by
    intro heq
    apply h7v
    exact mem_iUnion.mpr ⟨n, x.property, heq⟩
  have ulB : 0 < Int.fract (x : Cover).2 := Int.fract_pos.mpr aF3
  let y : Cover := (x : Cover) - (0, (n : ℝ))
  have hy : y ∈ Band := by
    refine ⟨?_, ?_⟩
    · simpa only [y, Prod.fst_sub, sub_zero] using
        (show (x : Cover).1 ∈ Ioo (1 : ℝ) 2 from x.property)
    · exact ⟨ulB, Int.fract_lt_one _⟩
  refine ⟨-n, y, hy, ?_⟩
  have hshift := owC (H := H) hP.ne' av3 x.property n
  change F y = F (x : Cover) - (0, (n : ℝ)) at hshift
  change F y = z + (0, ((-n : ℤ) : ℝ))
  rw [hshift, hxval]
  ext <;> simp [sub_eq_add_neg]
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT.agK
local notation "Cover" => ℝ × ℝ
local notation "Band" => Set.prod (Ioo (1 : ℝ) 2) (Ioo (0 : ℝ) 1)
theorem owR {z : Cover} (hz : z ∈ ajY)
    (j8 : z ∉ c91) : z - (0, (⌊z.2⌋ : ℝ)) ∈ Band := by
  have hne : z.2 ≠ (⌊z.2⌋ : ℝ) := by
    intro heq
    exact j8 (mem_iUnion.mpr ⟨⌊z.2⌋, hz, heq⟩)
  exact ⟨by simpa [ajY] using hz, Int.fract_pos.mpr hne, Int.fract_lt_one _⟩
theorem uka {f : Cover → Cover}
    (av3 : ∀ z ∈ ajY, ∀ n : ℤ,
      f (z - (0, (n : ℝ))) = f z - (0, (n : ℝ)))
    (sW : InjOn f Band)
    (aDB : ∀ a ∈ f '' Band, ∀ k : ℤ, k ≠ 0 → a + (0, (k : ℝ)) ∉ f '' Band) :
    InjOn f (ajY \ c91) := by
  intro x hx y hy hxy
  let n : ℤ := ⌊x.2⌋
  let m : ℤ := ⌊y.2⌋
  let u := x - (0, (n : ℝ))
  let v := y - (0, (m : ℝ))
  have hu : u ∈ Band := owR hx.1 hx.2
  have hv : v ∈ Band := owR hy.1 hy.2
  have hfu : f u = f x - (0, (n : ℝ)) := av3 x hx.1 n
  have hfv : f v = f y - (0, (m : ℝ)) := av3 y hy.1 m
  have hshift : f u + (0, ((n - m : ℤ) : ℝ)) = f v := by
    rw [hfu, hfv, hxy]
    ext <;> simp
  have hnm : n = m := by
    by_contra hne
    exact aDB (f u) ⟨u, hu, rfl⟩ (n - m) (sub_ne_zero.mpr hne)
      (hshift ▸ show f v ∈ f '' Band from ⟨v, hv, rfl⟩)
  have huv : u = v := sW hu hv (by rw [hfu, hfv, hxy, hnm])
  have ukb : x - (0, (m : ℝ)) = y - (0, (m : ℝ)) := by
    simpa only [u, v, hnm] using huv
  exact sub_left_injective ukb
theorem ujY {f : Cover → Cover}
    (ho : ∀ z ∈ ajY, 𝓝 (f z) ≤ map f (𝓝 z))
    (aag : volume (f '' c91) = 0)
    (av3 : ∀ z ∈ ajY, ∀ n : ℤ,
      f (z - (0, (n : ℝ))) = f z - (0, (n : ℝ)))
    (sW : InjOn f Band)
    (aDB : ∀ a ∈ f '' Band, ∀ k : ℤ, k ≠ 0 → a + (0, (k : ℝ)) ∉ f '' Band) :
    InjOn f ajY := by
  have hoff := uka av3 sW aDB
  have h7k {S : Set Cover} (hS : IsOpen S) (hsub : S ⊆ ajY) :
      IsOpen (f '' S) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact ho z (hsub hz) (Filter.image_mem_map (hS.mem_nhds hz))
  intro x hx y hy hfxy
  by_contra hxy
  obtain ⟨r, hr, cQ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (bO2.mem_nhds hx)
      (isOpen_compl_singleton.mem_nhds hxy))
  let A := Metric.ball x r
  let B := ajY \ Metric.closedBall x r
  have bj6 : A ⊆ ajY :=
    fun z hz => (cQ (Metric.ball_subset_closedBall hz)).1
  have hyB : y ∈ B := ⟨hy, fun hyK => (cQ hyK).2 rfl⟩
  have hAo : IsOpen A := Metric.isOpen_ball
  have hBo : IsOpen B := bO2.sdiff Metric.isClosed_closedBall
  let W := (f '' A) ∩ (f '' B)
  have hWo : IsOpen W := (h7k hAo bj6).inter (h7k hBo sdiff_subset)
  have bxy : W.Nonempty := ⟨f x, ⟨x, Metric.mem_ball_self hr, rfl⟩,
    ⟨y, hyB, hfxy.symm⟩⟩
  have bx1 : 0 < volume W := hWo.measure_pos volume bxy
  have hex : ∃ a ∈ W, a ∉ f '' c91 := by
    by_contra h
    push Not at h
    have hle : volume W ≤ volume (f '' c91) := measure_mono h
    rw [aag] at hle
    exact bx1.not_ge hle
  obtain ⟨a, ⟨⟨u, hu, hfu⟩, ⟨v, hv, hfv⟩⟩, ha⟩ := hex
  have ukc : u ∉ c91 := fun h => ha ⟨u, h, hfu⟩
  have k4s : v ∉ c91 := fun h => ha ⟨v, h, hfv⟩
  have huv : u = v := hoff ⟨bj6 hu, ukc⟩ ⟨hv.1, k4s⟩ (hfu.trans hfv.symm)
  exact hv.2 (huv ▸ Metric.ball_subset_closedBall hu)
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function Metric
open scoped Topology
namespace PoincareMT
theorem uC4
    {gamma : ℝ → d6} {a b T : ℝ}
    (hab : a < b) (p8 : b - a < acA) (hT : 0 < T)
    (hg : Qi gamma) (hi : InjOn gamma (Icc 0 T))
    (h0 : gamma 0 = r9 1 a)
    (h1 : gamma T = r9 1 b)
    (lU : ∀ t ∈ Ioo 0 T, 1 < ‖gamma t‖ ∧ ‖gamma t‖ < 2) :
    ∃ U V : Set d6,
      IsOpen U ∧ IsOpen V ∧ Qw U ∧ Qw V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧ Disjoint U V ∧
      U ∪ V = (frontier U)ᶜ ∧ frontier V = frontier U ∧
      Qf (closure U) ∧ closure U ⊆ ap4 ∧
      (frontier U = r9 1 '' Icc a b ∪ gamma '' Icc 0 T ∨
        frontier U = r9 1 '' Icc b (a + acA) ∪
          gamma '' Icc 0 T) := by
  obtain ⟨U₁, V₁, hU₁, hV₁, h8X, eNu, lb7, d6P, hd₁, hc₁, dad, h8Y, hk₁⟩ :=
    jwR hab p8 hT hg hi h0 h1
      (fun t ht => (lU t ht).1)
  let rev : ℝ → d6 := fun t => gamma (T - t)
  have hrev : Qi rev := hg.comp (continuous_const.sub continuous_id)
  have lb8 : InjOn rev (Icc 0 T) := by
    intro s hs t ht heq
    have h := hi ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ heq
    linarith
  have h8Z : rev 0 = r9 1 b := by
    simpa only [rev, sub_zero] using h1
  have lb9 : rev T = r9 1 (a + acA) := by
    simpa only [rev, sub_self, cs4 1 a] using h0
  have lcb : ∀ t ∈ Ioo 0 T, 1 < ‖rev t‖ := by
    intro t ht
    exact (lU (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1
  have lcd : rev '' Icc 0 T = gamma '' Icc 0 T := by
    change (gamma ∘ fun t => T - t) '' Icc 0 T = _
    rw [image_comp, image_const_sub_Icc]
    simp only [sub_self, sub_zero]
  obtain ⟨U₂, V₂, hU₂, hV₂, lce, h89, eNv, lcf, hd₂, hc₂, dae, h9a, hk₂⟩ :=
    jwR (by linarith : b < a + acA)
      (by linarith : a + acA - b < acA) hT hrev lb8 h8Z lb9
      lcb
  rw [lcd] at hc₂ dae h9a
  have kN : gamma '' Icc 0 T ⊆ ap4 := by
    rintro p ⟨t, ht, rfl⟩
    by_cases ht0 : t = 0
    · subst t
      change 1 ≤ ‖gamma 0‖ ∧ ‖gamma 0‖ ≤ 2
      rw [h0, bg7]
      norm_num
    by_cases htT : t = T
    · subst t
      change 1 ≤ ‖gamma T‖ ∧ ‖gamma T‖ ≤ 2
      rw [h1, bg7]
      norm_num
    have h := lU t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),
      lt_of_le_of_ne ht.2 htT⟩
    exact ⟨h.1.le, h.2.le⟩
  have agL (J : Set ℝ) : r9 1 '' J ⊆ ap4 := by
    rintro p ⟨t, _, rfl⟩
    change 1 ≤ ‖r9 1 t‖ ∧ ‖r9 1 t‖ ≤ 2
    rw [bg7]
    norm_num
  have a5v : frontier U₁ ⊆ ap4 := by
    rw [dad]
    exact union_subset (agL _) kN
  have gvk : frontier U₂ ⊆ ap4 := by
    rw [dae]
    exact union_subset (agL _) kN
  have aLO : frontier U₂ ⊆ frontier U₁ ∪ closedBall (0 : d6) 1 := by
    rw [dae, dad]
    rintro p (⟨t, _, rfl⟩ | hp)
    · exact Or.inr (by simp only [mem_closedBall, dist_zero_right,
        bg7, le_refl])
    · exact Or.inl (Or.inr hp)
  let m := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  let p := r9 1 m
  have hp₁ : p ∈ frontier U₁ := by rw [dad]; exact Or.inl ⟨m, ⟨ham.le, hmb.le⟩, rfl⟩
  have hp₂ : p ∉ frontier U₂ := by
    rw [dae]
    rintro (⟨s, hs, hsp⟩ | ⟨t, ht, htp⟩)
    · have heq := cHI
        (show a + acA - m < acA by linarith)
        (show s ∈ Icc m (a + acA) from ⟨hmb.le.trans hs.1, hs.2⟩)
        (show m ∈ Icc m (a + acA) from ⟨le_rfl, by linarith⟩) hsp
      linarith [hs.1]
    · by_cases ht0 : t = 0
      · subst t
        rw [h0] at htp
        have heq := cHI p8
          (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩) ⟨ham.le, hmb.le⟩ htp
        exact ham.ne heq
      by_cases htT : t = T
      · subst t
        rw [h1] at htp
        have heq := cHI p8
          (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩) ⟨ham.le, hmb.le⟩ htp
        exact hmb.ne heq.symm
      have h := (lU t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),
        lt_of_le_of_ne ht.2 htT⟩).1
      rw [htp, bg7] at h
      exact (lt_irrefl (1 : ℝ)) h
  have hc₁' : U₁ ∪ V₁ = (frontier U₁)ᶜ := by rwa [dad]
  have hc₂' : U₂ ∪ V₂ = (frontier U₂)ᶜ := by rwa [dae]
  rcases oDz hU₁ hV₁ hU₂ hV₂
      eNu.isConnected.isPreconnected eNv d6P hd₁ hd₂ hc₁' hc₂' (dad.trans h8Y.symm)
      hk₁ hk₂ a5v gvk aLO (bg7 m) hp₁ hp₂ with h | h
  · exact ⟨U₁, V₁, hU₁, hV₁, h8X, eNu, lb7, d6P, hd₁, hc₁',
      h8Y.trans dad.symm, hk₁, h, Or.inl dad⟩
  · exact ⟨U₂, V₂, hU₂, hV₂, lce, h89, eNv, lcf, hd₂, hc₂',
      h9a.trans dae.symm, hk₂, h, Or.inr dae⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uIf
    {gamma : ℝ → d6} (hg : Qj ℝ ∞ gamma) {T p : ℝ}
    (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0) (hp : p ∈ Ioo (0 : ℝ) T)
    {D U V : Set d6} (hD : Qf D) (hpD : gamma p ∉ D)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc 0 T ∪ D)
    (hfV : frontier V = gamma '' Icc 0 T ∪ D)
    (face : auq d6)
    (C : Qg d6 d6)
    (basis : AffineBasis (Fin 3) ℝ d6)
    (hsource : convexHull ℝ (range basis) ⊆ C.source)
    (o7 : face.carrier = C '' convexHull ℝ (range basis))
    (fq : ∀ k : Fin 3, (face.boundary k).map = C ∘
      adz (basis (k.succAbove 0)) (basis (k.succAbove 1)))
    (hsub : face.carrier ⊆ closure U) (k : Fin 3)
    (u6 : (face.boundary k).map '' Icc (0 : ℝ) 1 ⊆ gamma '' Icc 0 T)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (htp : (face.boundary k).map t = gamma p) :
    ∃ W : Set d6, IsOpen W ∧ gamma p ∈ W ∧ W ∩ closure U ⊆ face.carrier := by
  let other := ⋃ j : {j : Fin 3 // j ≠ k}, (face.boundary j).map '' Icc (0 : ℝ) 1
  have hcompact : Qf other := isCompact_iUnion (fun j =>
    isCompact_Icc.image_of_continuousOn (face.boundary j).smooth.continuousOn)
  have fLz : gamma p ∉ other := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact ffl face C basis hsource fq
      (Ne.symm j.property) ht (htp.symm ▸ hj)
  have leF : closure (interior face.carrier) = face.carrier := by
    rw [o7]
    exact ckN C basis hsource
  have leG : gamma p ∈ face.carrier := face.aoL.frontier_subset
    (face.aPE k ⟨t, Ioo_subset_Icc_self ht, htp⟩)
  apply h9T hg hinj l7 hp
    hD hpD hU hV hdisj hfU hfV face.aoL leF hsub leG
    (hcompact.isClosed.isOpen_compl.mem_nhds fLz)
  rintro z ⟨leH, eNX⟩
  rw [face.bLg] at eNX
  obtain ⟨j, hj⟩ := mem_iUnion.mp eNX
  by_cases hjk : j = k
  · exact Or.inl (u6 (hjk ▸ hj))
  · exact False.elim (leH (mem_iUnion.mpr ⟨⟨j, hjk⟩, hj⟩))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uQU
    {gamma : ℝ → d6} {T : ℝ}
    (hg : Qj ℝ ∞ gamma) (hT : 0 < T)
    (h0 : ‖gamma 0‖ = 1) (lU : ∀ x ∈ Ioo 0 T, 1 < ‖gamma x‖)
    (as2 : 0 < inner ℝ (gamma 0) (deriv gamma 0))
    (aqe : gamma 0 = gamma T) : deriv gamma 0 ≠ deriv gamma T := by
  intro abx
  have uQV : ‖gamma T‖ = 1 := by rw [← aqe, h0]
  have hd : HasDerivAt (fun x => ‖gamma x‖ ^ 2)
      (2 * inner ℝ (gamma T) (deriv gamma T)) T :=
    (hg.differentiable (by simp) T).hasDerivAt.norm_sq
  have hpos : 0 < 2 * inner ℝ (gamma T) (deriv gamma T) := by
    rw [← aqe, ← abx]
    positivity
  have hslope := hd.tendsto_slope_zero_left.eventually_const_lt hpos
  have iJ : ∀ᶠ h in 𝓝[<] (0 : ℝ), h ∈ Ioo (-T) 0 :=
    Ioo_mem_nhdsLT (by linarith : -T < 0)
  obtain ⟨h, hh, hs⟩ := (iJ.and hslope).exists
  have hnorm := lU (T + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hdiff : 0 < ‖gamma (T + h)‖ ^ 2 - ‖gamma T‖ ^ 2 := by
    rw [uQV]
    nlinarith
  have abH : h⁻¹ * (‖gamma (T + h)‖ ^ 2 - ‖gamma T‖ ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (inv_lt_zero'.mpr hh.2) hdiff
  change 0 < h⁻¹ * (‖gamma (T + h)‖ ^ 2 - ‖gamma T‖ ^ 2) at hs
  exact (not_lt_of_ge hs.le) abH
theorem uP0
    (G : RiemannianMetric 2 d6)
    {gamma : ℝ → d6} {T : ℝ}
    (hg : Qj ℝ ∞ gamma) (ow : G.og gamma (Icc 0 T))
    (hT : 0 < T) (h0 : ‖gamma 0‖ = 1)
    (lU : ∀ x ∈ Ioo 0 T, 1 < ‖gamma x‖)
    (as2 : 0 < inner ℝ (gamma 0) (deriv gamma 0))
    (hunit : ∀ x ∈ Icc 0 T, G.inner (gamma x) (deriv gamma x) (deriv gamma x) = 1)
    (aqe : gamma 0 = gamma T) :
    Qp ℝ (![deriv gamma 0, -deriv gamma T] : Fin 2 → d6) := by
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hlast : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hreg (x : ℝ) (hx : x ∈ Icc 0 T) : deriv gamma x ≠ 0 := by
    intro hz
    have h := hunit x hx
    simp only [hz, map_zero] at h
    norm_num at h
  have aap := uQU hg hT h0 lU as2 aqe
  have a7r := ldG G hg ow hT hreg aqe
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨neg_ne_zero.mpr (hreg T hlast), ?_⟩
  intro c hc
  have hw : G.inner (gamma 0) (deriv gamma T) (deriv gamma T) = 1 := by
    rw [aqe]
    exact hunit T hlast
  have hsq : c ^ 2 = 1 := by
    have h := hunit 0 hzero
    rw [← hc] at h
    simp only [map_smul, smul_apply, smul_eq_mul, map_neg, neg_apply, hw] at h
    nlinarith only [h]
  have iad : c = 1 ∨ c = -1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [one_pow] using hsq)
  rcases iad with rfl | rfl
  · apply a7r
    simpa only [one_smul] using hc.symm
  · apply aap
    simpa only [neg_one_smul, neg_neg] using hc.symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uMH
    {gamma : ℝ → d6} (hg : Qj ℝ ∞ gamma) {T p : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0) (hp : p ∈ Ioo (0 : ℝ) T)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T)
    (face : auq d6)
    (C : Qg d6 d6)
    (basis : AffineBasis (Fin 3) ℝ d6)
    (hsource : convexHull ℝ (range basis) ⊆ C.source)
    (o7 : face.carrier = C '' convexHull ℝ (range basis))
    (fq : ∀ k : Fin 3, (face.boundary k).map = C ∘
      adz (basis (k.succAbove 0)) (basis (k.succAbove 1)))
    (hsub : face.carrier ⊆ closure U) (k : Fin 3)
    (u6 : (face.boundary k).map '' Icc (0 : ℝ) 1 ⊆ gamma '' Icc 0 T)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (htp : (face.boundary k).map t = gamma p) :
    ∃ W : Set d6, IsOpen W ∧ gamma p ∈ W ∧ W ∩ closure U ⊆ face.carrier := by
  let other := ⋃ j : {j : Fin 3 // j ≠ k}, (face.boundary j).map '' Icc (0 : ℝ) 1
  have hcompact : Qf other := isCompact_iUnion (fun j =>
    isCompact_Icc.image_of_continuousOn (face.boundary j).smooth.continuousOn)
  have fLz : gamma p ∉ other := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact ffl face C basis hsource fq
      (Ne.symm j.property) ht (htp.symm ▸ hj)
  have leF : closure (interior face.carrier) = face.carrier := by
    rw [o7]
    exact ckN C basis hsource
  have leG : gamma p ∈ face.carrier := face.aoL.frontier_subset
    (face.aPE k ⟨t, Ioo_subset_Icc_self ht, htp⟩)
  apply lgg hg j6 hinj l7 hp
    hU hV hdisj hfU hfV face.aoL leF hsub leG
    (hcompact.isClosed.isOpen_compl.mem_nhds fLz)
  rintro z ⟨leH, eNX⟩
  rw [face.bLg] at eNX
  obtain ⟨j, hj⟩ := mem_iUnion.mp eNX
  by_cases hjk : j = k
  · exact u6 (hjk ▸ hj)
  · exact False.elim (leH (mem_iUnion.mpr ⟨⟨j, hjk⟩, hj⟩))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.Triangles
namespace PoincareMT
theorem uFP
    (F : OpenPartialHomeomorph (ℝ × ℝ) d6) {r : ℝ} (hr : 0 < r)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ F.source)
    (face : auq d6)
    (o7 : face.carrier =
      F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r})
    (hzero : ∀ t : ℝ, (face.boundary 0).map t = F ((1 - t) * r, t * r))
    (hone : ∀ t : ℝ, (face.boundary 1).map t = F (0, t * r))
    (htwo : ∀ t : ℝ, (face.boundary 2).map t = F (t * r, 0)) :
    let C := m8.toHomeomorph.toOpenPartialHomeomorph.trans F
    convexHull ℝ (range (afS hr)) ⊆ C.source ∧
    face.carrier = C '' convexHull ℝ (range (afS hr)) ∧
    ∀ k : Fin 3, (face.boundary k).map = C ∘
      adz (afS hr (k.succAbove 0))
        (afS hr (k.succAbove 1)) := by
  dsimp only
  let C := m8.toHomeomorph.toOpenPartialHomeomorph.trans F
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact ⟨mem_univ _, hsource ((erB hr z).mp hz)⟩
  · rw [o7]
    ext z
    constructor
    · rintro ⟨q, hq, heq⟩
      refine ⟨m8.symm q,
        (erB hr _).mpr hq, ?_⟩
      change F (m8 (m8.symm q)) = z
      rwa [m8.apply_symm_apply]
    · rintro ⟨q, hq, heq⟩
      exact ⟨m8 q, (erB hr q).mp hq, heq⟩
  · intro k
    change (face.boundary k).map = C ∘ _
    fin_cases k
    · funext t
      change (face.boundary 0).map t =
        C (adz (afS hr 1) (afS hr 2) t)
      rw [hzero]
      simp [C, Function.comp_apply, adz, gvz,
        m8, mul_comm]
      congr 1
      ring
    · funext t
      change (face.boundary 1).map t =
        C (adz (afS hr 0) (afS hr 2) t)
      rw [hone]
      simp [C, Function.comp_apply, adz, gvz,
        m8, mul_comm]
    · funext t
      change (face.boundary 2).map t =
        C (adz (afS hr 0) (afS hr 1) t)
      rw [htwo]
      simp [C, Function.comp_apply, adz, gvz,
        m8, mul_comm]
theorem d61
    (F : Qg (ℝ × ℝ) d6) {r : ℝ} (hr : 0 < r)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ F.source)
    (hF : Ql ℝ ∞ F F.source) (hFi : Ql ℝ ∞ F.symm F.target) :
    ∃ face : auq d6,
      face.carrier = F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ∧
      (∀ t : ℝ, (face.boundary 0).map t = F ((1 - t) * r, t * r)) ∧
      (∀ t : ℝ, (face.boundary 1).map t = F (0, t * r)) ∧
      (∀ t : ℝ, (face.boundary 2).map t = F (t * r, 0)) ∧
      ∃ (C : Qg d6 d6)
        (b : AffineBasis (Fin 3) ℝ d6),
        Qk (𝓡 2) (𝓡 2) ∞ C C.source ∧
        Qk (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
        convexHull ℝ (range b) ⊆ C.source ∧
        face.carrier = C '' convexHull ℝ (range b) ∧
        ∀ k : Fin 3, (face.boundary k).map = C ∘
          adz (b (k.succAbove 0)) (b (k.succAbove 1)) := by
  obtain ⟨face, _, _, hc, _, hzero, hone, htwo⟩ :=
    uFO F hr hsource hF hFi
  let C := m8.toHomeomorph.toOpenPartialHomeomorph.trans F
  refine ⟨face, hc, hzero, hone, htwo, C, afS hr, ?_, ?_,
    uFP F hr hsource face hc hzero hone htwo⟩
  · exact contMDiffOn_iff_contDiffOn.mpr
      (hF.comp m8.contDiff.contDiffOn (fun _ hz => hz.2))
  · exact contMDiffOn_iff_contDiffOn.mpr
      (m8.symm.contDiff.comp_contDiffOn (hFi.mono (fun _ hz => hz.1)))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uGD
    {gamma : ℝ → d6} {T : ℝ}
    (hg : Qj ℝ ∞ gamma) (hT : 0 < T) (hreg : deriv gamma 0 ≠ 0)
    {S : Set d6} (abP : MapsTo gamma (Icc 0 T) S)
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : Qz phi L.toContinuousLinearMap (gamma 0))
    (hzero : phi (gamma 0) = 0)
    (aij : ∀ᶠ z in 𝓝 (gamma 0), z ∈ S → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2)
    (aqe : gamma 0 = gamma T) : deriv gamma 0 ≠ deriv gamma T := by
  intro abx
  have hd0 : HasDerivAt (phi ∘ gamma) (L (deriv gamma 0)) 0 :=
    jw.comp_hasDerivAt 0 ((hg.differentiable (by simp) 0).hasDerivAt)
  have eLV : Qz phi L.toContinuousLinearMap (gamma T) := aqe ▸ jw
  have hdT : HasDerivAt (phi ∘ gamma) (L (deriv gamma 0)) T := by
    simpa only [abx] using!
      eLV.comp_hasDerivAt T ((hg.differentiable (by simp) T).hasDerivAt)
  have hn0 : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      gamma x ∈ S → 0 ≤ (phi (gamma x)).1 ∧ 0 ≤ (phi (gamma x)).2 :=
    (hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually aij
  have hnT : ∀ᶠ x in 𝓝[<] T,
      gamma x ∈ S → 0 ≤ (phi (gamma x)).1 ∧ 0 ≤ (phi (gamma x)).2 :=
    (hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (aqe ▸ aij)
  have hnonneg : (0 : ℝ × ℝ) ≤ L (deriv gamma 0) := by
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd0).2
    filter_upwards [hn0, Ioo_mem_nhdsGT hT] with x hx hxt
    have hq := hx (abP (Ioo_subset_Icc_self hxt))
    change (0 : ℝ × ℝ) ≤ (x - 0)⁻¹ • (phi (gamma x) - phi (gamma 0))
    rw [hzero, sub_zero, sub_zero]
    exact ⟨mul_nonneg (inv_pos.mpr hxt.1).le hq.1,
      mul_nonneg (inv_pos.mpr hxt.1).le hq.2⟩
  have atw : L (deriv gamma 0) ≤ (0 : ℝ × ℝ) := by
    apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hdT).1
    filter_upwards [hnT, Ioo_mem_nhdsLT hT] with x hx hxt
    have hq := hx (abP (Ioo_subset_Icc_self hxt))
    change (x - T)⁻¹ • (phi (gamma x) - phi (gamma T)) ≤ (0 : ℝ × ℝ)
    rw [← aqe, hzero, sub_zero]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero'.mpr (sub_neg.mpr hxt.2)).le hq.1,
      mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero'.mpr (sub_neg.mpr hxt.2)).le hq.2⟩
  apply hreg
  apply L.injective
  simpa only [map_zero] using le_antisymm atw hnonneg
theorem uGE
    (G : RiemannianMetric 2 d6)
    {gamma : ℝ → d6} {s t T : ℝ}
    (hg : Qj ℝ ∞ gamma) (ow : G.og gamma (Icc 0 T))
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hreg : deriv gamma 0 ≠ 0)
    {S : Set d6} (abP : MapsTo gamma (Icc 0 T) S)
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : Qz phi L.toContinuousLinearMap (gamma 0))
    (hzero : phi (gamma 0) = 0)
    (aij : ∀ᶠ z in 𝓝 (gamma 0), z ∈ S → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2)
    (aqe : gamma s = gamma t) : deriv gamma s ≠ deriv gamma t := by
  intro abx
  let eta : ℝ → d6 := fun x => gamma (x + (t - s))
  have he : G.og eta (Icc 0 s) := by
    intro x hx
    apply ow.comp_add (t - s)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hg' : G.og gamma (Icc 0 s) :=
    fun x hx => ow x ⟨hx.1, hx.2.trans (hst.le.trans ht)⟩
  have erJ : eta s = gamma t := by
    dsimp only [eta]
    congr 1
    ring
  have hd (x : ℝ) : HasDerivAt eta (deriv gamma (x + (t - s))) x := by
    have h := ((hg.differentiable (by simp) (x + (t - s))).hasDerivAt).scomp x
      ((hasDerivAt_id x).add_const (t - s))
    simpa only [eta, Function.comp_def, id_eq, one_smul] using! h
  have hds : deriv eta s = deriv gamma t := by
    simpa only [show s + (t - s) = t by ring] using (hd s).deriv
  have jU : deriv (fun x => extChartAt (𝓡 2) (gamma s) (gamma x)) s =
      deriv (fun x => extChartAt (𝓡 2) (gamma s) (eta x)) s := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      using abx.trans hds.symm
  have heq := hg'.b4f he (convex_Icc _ _).isPreconnected
    (t₀ := s) ⟨hs, le_rfl⟩ (gamma s) (by simp)
    (aqe.trans erJ.symm) jU
  have wL : gamma 0 = gamma (t - s) := by
    simpa only [eta, zero_add] using
      (heq 0 (show (0 : ℝ) ∈ Icc 0 s from ⟨le_rfl, hs⟩)).self_of_nhds
  have jiX : deriv gamma 0 = deriv gamma (t - s) := by
    have h := (heq 0 (show (0 : ℝ) ∈ Icc 0 s from ⟨le_rfl, hs⟩)).deriv_eq
    simpa only [zero_add] using h.trans (hd 0).deriv
  exact uGD hg (sub_pos.mpr hst) hreg
    (fun x hx => abP ⟨hx.1, by linarith [hx.2]⟩) L jw hzero aij wL jiX
theorem uCw
    (G : RiemannianMetric 2 d6)
    {gamma : ℝ → d6} {s t T : ℝ}
    (hg : Qj ℝ ∞ gamma) (ow : G.og gamma (Icc 0 T))
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (hunit : ∀ x ∈ Icc 0 T, G.inner (gamma x) (deriv gamma x) (deriv gamma x) = 1)
    {S : Set d6} (abP : MapsTo gamma (Icc 0 T) S)
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : Qz phi L.toContinuousLinearMap (gamma 0))
    (hzero : phi (gamma 0) = 0)
    (aij : ∀ᶠ z in 𝓝 (gamma 0), z ∈ S → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2)
    (aqe : gamma s = gamma t) :
    Qp ℝ (![deriv gamma s, -deriv gamma t] : Fin 2 → d6) := by
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.le.trans ht⟩
  have htI : t ∈ Icc 0 T := ⟨hs.trans hst.le, ht⟩
  have hreg (x : ℝ) (hx : x ∈ Icc 0 T) : deriv gamma x ≠ 0 := by
    intro hz
    have h := hunit x hx
    simp only [hz, map_zero] at h
    norm_num at h
  have aap := uGE G hg ow
    hs hst ht (hreg 0 ⟨le_rfl, hs.trans (hst.le.trans ht)⟩)
    abP L jw hzero aij aqe
  have a7r := ldG G hg
    (fun x hx => ow x ⟨hs.trans hx.1, hx.2.trans ht⟩) hst
    (fun x hx => hreg x ⟨hs.trans hx.1, hx.2.trans ht⟩) aqe
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨neg_ne_zero.mpr (hreg t htI), ?_⟩
  intro c hc
  have hw : G.inner (gamma s) (deriv gamma t) (deriv gamma t) = 1 := by
    rw [aqe]
    exact hunit t htI
  have hsq : c ^ 2 = 1 := by
    have h := hunit s hsI
    rw [← hc] at h
    simp only [map_smul, smul_apply, smul_eq_mul, map_neg, neg_apply, hw] at h
    nlinarith only [h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show c ^ 2 = (1 : ℝ) ^ 2 by simpa using hsq)
      with rfl | rfl
  · apply a7r
    simpa only [one_smul] using hc.symm
  · apply aap
    simpa only [neg_one_smul, neg_neg] using hc.symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem oFV
    (G : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} {s t : ℝ}
    (hb : Qj ℝ ∞ beta)
    (hga : G.og alpha (Icc 0 s)) (hgb : G.og beta (Icc 0 t))
    (hs : 0 ≤ s) (hst : s ≤ t)
    (ha0 : ‖alpha 0‖ = 1) (hstart : alpha 0 ≠ beta 0)
    (a6C : ∀ x ∈ Ioc 0 t, 1 < ‖beta x‖)
    (nZ : alpha s = beta t) : deriv alpha s ≠ deriv beta t := by
  intro abx
  let eta : ℝ → d6 := fun x => beta (x + (t - s))
  have he : G.og eta (Icc 0 s) := by
    intro x hx
    apply hgb.comp_add (t - s)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have erJ : eta s = beta t := by
    dsimp only [eta]
    congr 1
    ring
  have hd : HasDerivAt eta (deriv beta t) s := by
    have h := ((hb.differentiable (by simp) (s + (t - s))).hasDerivAt).scomp s
      ((hasDerivAt_id s).add_const (t - s))
    simpa only [eta, Function.comp_def, id_eq, one_smul,
      show s + (t - s) = t by ring] using! h
  have jU : deriv (fun x => extChartAt (𝓡 2) (alpha s) (alpha x)) s =
      deriv (fun x => extChartAt (𝓡 2) (alpha s) (eta x)) s := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      using abx.trans hd.deriv.symm
  have heq := hga.b4f he (convex_Icc _ _).isPreconnected
    (t₀ := s) ⟨hs, le_rfl⟩ (alpha s) (by simp)
    (nZ.trans erJ.symm) jU
  have wL : alpha 0 = beta (t - s) := by
    simpa only [eta, zero_add] using
      (heq 0 (show (0 : ℝ) ∈ Icc 0 s from ⟨le_rfl, hs⟩)).self_of_nhds
  rcases hst.eq_or_lt with hst | hst
  · exact hstart (by simpa only [hst, sub_self] using wL)
  · have hnorm := a6C (t - s) ⟨sub_pos.mpr hst, by linarith⟩
    rw [← wL, ha0] at hnorm
    exact (lt_irrefl (1 : ℝ)) hnorm
theorem uI0
    (G : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} {s t : ℝ}
    (ha : Qj ℝ ∞ alpha) (hb : Qj ℝ ∞ beta)
    (hga : G.og alpha (Icc 0 s)) (hgb : G.og beta (Icc 0 t))
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha0 : ‖alpha 0‖ = 1) (hb0 : ‖beta 0‖ = 1)
    (hstart : alpha 0 ≠ beta 0)
    (a5w : ∀ x ∈ Ioc 0 s, 1 < ‖alpha x‖)
    (a6C : ∀ x ∈ Ioc 0 t, 1 < ‖beta x‖)
    (nZ : alpha s = beta t) : deriv alpha s ≠ deriv beta t := by
  rcases le_total s t with hst | hts
  · exact oFV G hb hga hgb hs hst
      ha0 hstart a6C nZ
  · exact Ne.symm (oFV G ha hgb hga ht hts
      hb0 hstart.symm a5w nZ.symm)
theorem uI1
    (G : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} {s t : ℝ}
    (ha : Qj ℝ ∞ alpha) (hb : Qj ℝ ∞ beta)
    (hga : G.og alpha (Icc 0 s)) (hgb : G.og beta (Icc 0 t))
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha0 : ‖alpha 0‖ = 1) (hb0 : ‖beta 0‖ = 1)
    (hstart : alpha 0 ≠ beta 0)
    (a5w : ∀ x ∈ Ioc 0 s, 1 < ‖alpha x‖)
    (a6C : ∀ x ∈ Ioc 0 t, 1 < ‖beta x‖)
    (gvU : G.inner (alpha s) (deriv alpha s) (deriv alpha s) = 1)
    (fLC : G.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    (nZ : alpha s = beta t) :
    deriv alpha s = -deriv beta t ∨
      Qp ℝ (![deriv alpha s, -deriv beta t] : Fin 2 → d6) := by
  by_cases a7r : deriv alpha s = -deriv beta t
  · exact Or.inl a7r
  right
  have aap := uI0 G ha hb hga hgb hs ht
    ha0 hb0 hstart a5w a6C nZ
  have hbne : deriv beta t ≠ 0 := by
    intro hz
    simp only [hz, map_zero] at fLC
    norm_num at fLC
  have hw : G.inner (alpha s) (deriv beta t) (deriv beta t) = 1 := by
    rw [nZ]
    exact fLC
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨neg_ne_zero.mpr hbne, ?_⟩
  intro c hc
  have hsq : c ^ 2 = 1 := by
    rw [← hc] at gvU
    simp only [map_smul, smul_apply, smul_eq_mul, map_neg, neg_apply, hw] at gvU
    nlinarith only [gvU]
  have iad : c = 1 ∨ c = -1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [one_pow] using hsq)
  rcases iad with rfl | rfl
  · apply a7r
    simpa only [one_smul] using hc.symm
  · apply aap
    simpa only [neg_one_smul, neg_neg] using hc.symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle Matrix ENNReal
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
def jwX
    (e : d6 → d6) (height : ℝ → ℝ)
    (S : Set ℝ) (target : ℝ → d6) (T : Set ℝ) : Set ℝ :=
  {t | t ∈ T ∧ ∃ a ∈ S, e !₂[a, height a] = target t}
theorem uDx
    (N : ajz) (e : d6 → d6)
    (he : Qy ℝ e)
    (F : Qg d6 d6)
    (hF : (F : d6 → d6) = e)
    (hFi : Ql ℝ ∞ F.symm F.target)
    {S T : Set ℝ} (hS : Qu S) (hT : Qu T)
    {height : ℝ → ℝ} (hh : Measurable height)
    {target : ℝ → d6} (htarget : Qj ℝ ∞ target)
    (eNy : InjOn target T)
    (hsource : ∀ a ∈ S, !₂[a, height a] ∈ F.source)
    (j6 : ∀ a ∈ S, e !₂[a, height a] ∈ target '' T)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ a ∈ S, ∀ v : d6,
      c ^ 2 * (aot N.metric 1 a ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
        N.metric.inner (e !₂[a, height a])
          (fderiv ℝ e !₂[a, height a] v) (fderiv ℝ e !₂[a, height a] v)) :
    Qu (jwX e height S target T) ∧
      ENNReal.ofReal c * (∫⁻ a in S, ENNReal.ofReal (aot N.metric 1 a)) ≤
        ∫⁻ t in jwX e height S target T,
          ENNReal.ofReal (Real.sqrt
            (N.metric.inner (target t) (deriv target t) (deriv target t))) := by
  classical
  let J := target ⁻¹' F.target
  let raw : ℝ → d6 := F.symm ∘ target
  have hJ : IsOpen J := F.open_target.preimage htarget.continuous
  have z8 : Ql ℝ ∞ raw J :=
    hFi.comp htarget.contDiffOn (fun _ hs => hs)
  let gamma : ℝ → d6 := J.piecewise raw 0
  have heq (t : ℝ) (ht : t ∈ J) : gamma t = raw t := by
    simp only [gamma, piecewise_eq_of_mem J raw 0 ht]
  have hgm : Measurable gamma := z8.continuousOn.measurable_piecewise
    continuous_zero.continuousOn hJ.measurableSet
  have hg : Ql ℝ ∞ gamma J := z8.congr (fun t ht => heq t ht)
  have hg0 : Measurable (fun t => gamma t 0) := by fun_prop
  have hg1 : Measurable (fun t => gamma t 1) := by fun_prop
  have hlift (t : ℝ) (ht : t ∈ J) : e (gamma t) = target t := by
    rw [heq t ht, ← hF]
    exact F.right_inv ht
  have hbase (a : ℝ) (ha : a ∈ S) (t : ℝ)
      (hat : e !₂[a, height a] = target t) :
      t ∈ J ∧ gamma t = !₂[a, height a] := by
    have ht : t ∈ J := by
      change target t ∈ F.target
      rw [← hat, ← hF]
      exact F.map_source (hsource a ha)
    refine ⟨ht, ?_⟩
    rw [heq t ht]
    change F.symm (target t) = !₂[a, height a]
    rw [← hat, ← hF]
    exact F.left_inv (hsource a ha)
  let B := (T ∩ J) ∩ {t | gamma t 0 ∈ S} ∩
    {t | gamma t 1 = height (gamma t 0)}
  have hB : Qu B :=
    ((hT.inter hJ.measurableSet).inter (hS.preimage hg0)).inter
      (measurableSet_eq_fun hg1 (hh.comp hg0))
  have hBJ : B ⊆ J := fun _ ht => ht.1.1.2
  have hBT : B ⊆ T := fun _ ht => ht.1.1.1
  have r7 (t : ℝ) (ht : t ∈ B) : gamma t 1 = height (gamma t 0) := ht.2
  have azW (t : ℝ) (ht : t ∈ B) : !₂[gamma t 0, height (gamma t 0)] = gamma t := by
    rw [← r7 t ht]
    ext i
    fin_cases i <;> rfl
  have fK9 : B = jwX e height S target T := by
    ext t
    constructor
    · intro ht
      refine ⟨hBT ht, gamma t 0, ht.1.2, ?_⟩
      rw [azW t ht]
      exact hlift t (hBJ ht)
    · rintro ⟨ht, a, ha, hat⟩
      obtain ⟨htJ, cHc⟩ := hbase a ha t hat
      exact ⟨⟨⟨ht, htJ⟩, by simpa only [mem_ofPred_eq, cHc, Matrix.cons_val_zero] using ha⟩,
        by simp only [mem_ofPred_eq, cHc, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]⟩
  have himage : (fun t => gamma t 0) '' B = S := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ht.1.2
    · intro a ha
      obtain ⟨t, ht, hta⟩ := j6 a ha
      obtain ⟨_, cHc⟩ := hbase a ha t hta.symm
      refine ⟨t, ?_, ?_⟩
      · rw [fK9]
        exact ⟨ht, a, ha, hta.symm⟩
      · simp only [cHc, Matrix.cons_val_zero]
  have uj := uDy N hJ hg
    (fun t _ => he (gamma t)) hlift hB hBJ hBT eNy r7 hc (by
      intro t ht v
      have h := hbound (gamma t 0) ht.1.2 v
      rw [azW t ht] at h
      exact h)
  rw [himage, fK9] at uj
  exact ⟨fK9 ▸ hB, uj⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle Matrix ENNReal
namespace PoincareMT
theorem uDR
    (N : ajz) (e : d6 → d6)
    (he : Qj ℝ ∞ e) {height : ℝ → ℝ} (hh : Measurable height)
    {S : Set ℝ} (hS : Qu S) (hSsub : S ⊆ Ico (0 : ℝ) acA)
    (hinj : InjOn (fun a => e !₂[a, height a]) S)
    (l7 : ∀ a ∈ S, Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, height a]))
    (j6 : ∀ a ∈ S, ‖e !₂[a, height a]‖ = 2)
    {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ a ∈ S, ∀ v : d6,
      c ^ 2 * (aot N.metric 1 a ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
        N.metric.inner (e !₂[a, height a])
          (fderiv ℝ e !₂[a, height a] v) (fderiv ℝ e !₂[a, height a] v)) :
    c * (∫ a in S, aot N.metric 1 a) ≤
      aki N.metric 2 0 acA := by
  classical
  rcases S.eq_empty_or_nonempty with bSz | hNonempty
  · simp only [bSz, setIntegral_empty, mul_zero]
    exact c0d N 2 0 acA Real.two_pi_pos.le
  have hInv (a : S) :
      ∃ F : Qg d6 d6,
        !₂[a.1, height a.1] ∈ F.source ∧
        (F : d6 → d6) = e ∧
        Ql ℝ ∞ F.symm F.target := by
    obtain ⟨F, hpoint, _, hF, _, hFi⟩ :=
      d6W isOpen_univ
        (contMDiff_iff_contDiff.mpr he).contMDiffOn (mem_univ !₂[a.1, height a.1])
        (l7 a a.2)
    exact ⟨F, hpoint, hF, hFi⟩
  choose F hpoint hF hFi using hInv
  obtain ⟨T, uDS, bdn⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun a : S => (F a).source) (fun a => (F a).open_source)
  have uDT : T.Nonempty := by
    obtain ⟨a, ha⟩ := hNonempty
    have hmem : !₂[a, height a] ∈ ⋃ b : S, (F b).source :=
      mem_iUnion.mpr ⟨⟨a, ha⟩, hpoint ⟨a, ha⟩⟩
    rw [← bdn] at hmem
    obtain ⟨b, hb⟩ := mem_iUnion.mp hmem
    obtain ⟨hbT, _⟩ := mem_iUnion.mp hb
    exact ⟨b, hbT⟩
  obtain ⟨v, hv⟩ := uDS.exists_eq_range uDT
  have hcover (a : ℝ) (ha : a ∈ S) : ∃ n : ℕ, !₂[a, height a] ∈ (F (v n)).source := by
    have hmem : !₂[a, height a] ∈ ⋃ b : S, (F b).source :=
      mem_iUnion.mpr ⟨⟨a, ha⟩, hpoint ⟨a, ha⟩⟩
    rw [← bdn] at hmem
    obtain ⟨b, hb⟩ := mem_iUnion.mp hmem
    obtain ⟨hbT, fB9⟩ := mem_iUnion.mp hb
    rw [hv] at hbT
    obtain ⟨n, rfl⟩ := hbT
    exact ⟨n, fB9⟩
  let A : ℕ → Set ℝ := fun n => S ∩ (fun a => !₂[a, height a]) ⁻¹' (F (v n)).source
  have r7 : Measurable (fun a => (!₂[a, height a] : d6)) := by fun_prop
  have hA (n : ℕ) : Qu (A n) :=
    hS.inter ((F (v n)).open_source.measurableSet.preimage r7)
  have lct : (⋃ n, A n) = S := by
    apply Subset.antisymm
    · intro a ha
      obtain ⟨n, hn⟩ := mem_iUnion.mp ha
      exact hn.1
    · intro a ha
      obtain ⟨n, hn⟩ := hcover a ha
      exact mem_iUnion.mpr ⟨n, ha, hn⟩
  let P := disjointed A
  have hP (n : ℕ) : Qu (P n) := MeasurableSet.disjointed hA n
  have aFO (n : ℕ) : P n ⊆ S := (disjointed_subset A n).trans inter_subset_left
  have bam (n : ℕ) (a : ℝ) (ha : a ∈ P n) :
      !₂[a, height a] ∈ (F (v n)).source := (disjointed_subset A n ha).2
  have dQf : (⋃ n, P n) = S := by rw [iUnion_disjointed, lct]
  let B : ℕ → Set ℝ := fun n => jwY e height (P n)
  have hlocal (n : ℕ) : Qu (B n) ∧
      ENNReal.ofReal c * (∫⁻ a in P n, ENNReal.ofReal (aot N.metric 1 a)) ≤
        ∫⁻ b in B n, ENNReal.ofReal (aot N.metric 2 b) :=
    uDO N e (he.differentiable (by simp))
      (F (v n)) (hF (v n)) (hFi (v n)) (hP n) hh (bam n)
      (fun a ha => j6 a (aFO n ha)) hc (fun a ha => hbound a (aFO n ha))
  have lcu : Pairwise (fun n m => Disjoint (B n) (B m)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro b hbn hbm
    obtain ⟨_, a, ha, hab⟩ := hbn
    obtain ⟨_, a', ha', ha'b⟩ := hbm
    have haa' := hinj (aFO n ha) (aFO m ha') (hab.trans ha'b.symm)
    exact Set.disjoint_left.mp (disjoint_disjointed A hnm) ha (haa'.symm ▸ ha')
  have hBsub : (⋃ n, B n) ⊆ Ico (0 : ℝ) acA := by
    intro b hb
    obtain ⟨n, hn⟩ := mem_iUnion.mp hb
    exact hn.1
  have uj : ENNReal.ofReal c *
      (∫⁻ a in S, ENNReal.ofReal (aot N.metric 1 a)) ≤
      ∫⁻ b in Ico (0 : ℝ) acA, ENNReal.ofReal (aot N.metric 2 b) := by
    calc
      _ = ∑' n, ENNReal.ofReal c *
          (∫⁻ a in P n, ENNReal.ofReal (aot N.metric 1 a)) := by
        rw [← dQf, lintegral_iUnion hP (disjoint_disjointed A), ENNReal.tsum_mul_left]
      _ ≤ ∑' n, ∫⁻ b in B n, ENNReal.ofReal (aot N.metric 2 b) :=
        ENNReal.tsum_le_tsum (fun n => (hlocal n).2)
      _ = ∫⁻ b in ⋃ n, B n, ENNReal.ofReal (aot N.metric 2 b) :=
        (lintegral_iUnion (fun n => (hlocal n).1) lcu _).symm
      _ ≤ _ := lintegral_mono_set hBsub
  have hs1 := (bWE N (by norm_num : (1 : ℝ) ≠ 0)).continuous
  have hs2 := (bWE N (by norm_num : (2 : ℝ) ≠ 0)).continuous
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hs1.integrableOn_Icc.mono_set (hSsub.trans Ico_subset_Icc_self))
    (Eventually.of_forall (fun _ => Real.sqrt_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal
      (hs2.integrableOn_Icc.mono_set Ico_subset_Icc_self)
      (Eventually.of_forall (fun _ => Real.sqrt_nonneg _)),
    ← ENNReal.ofReal_mul hc] at uj
  have hout : (∫ b in Ico (0 : ℝ) acA, aot N.metric 2 b) =
      aki N.metric 2 0 acA := by
    rw [aki, intervalIntegral.integral_of_le
      (show (0 : ℝ) ≤ acA from Real.two_pi_pos.le)]
    exact setIntegral_congr_set Ico_ae_eq_Ioc
  rw [hout] at uj
  exact (ENNReal.ofReal_le_ofReal_iff
    (c0d N 2 0 acA Real.two_pi_pos.le)).mp uj
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold Matrix
open Poincare.Topology.Plane.Triangles PoincareMT.Topology.Surface
namespace PoincareMT
theorem uMJ
    {gamma : ℝ → d6} (hg : Qj ℝ ∞ gamma) {T : ℝ} (hT : 0 < T)
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hind : Qp ℝ
      (![deriv gamma 0, -deriv gamma T] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T) :
    ∃ H : Qg (ℝ × ℝ) d6,
      (0 : ℝ × ℝ) ∈ H.source ∧ H 0 = gamma 0 ∧
      Ql ℝ ∞ H H.source ∧ Ql ℝ ∞ H.symm H.target ∧
      (∀ s : ℝ, H (s, 0) = gamma s) ∧
      (∀ s : ℝ, H (0, s) = gamma (T - s)) ∧
      (∀ q ∈ H.source, H q ∈ gamma '' Icc 0 T ↔
        (q.1 = 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.2 = 0)) ∧
      ((∀ q ∈ H.source, H q ∈ closure U ↔ 0 ≤ q.1 ∧ 0 ≤ q.2) ∨
        (∀ q ∈ H.source, H q ∈ closure U ↔ q.1 ≤ 0 ∨ q.2 ≤ 0)) := by
  obtain ⟨G, hG0, hbase, hG, hGi, mJ, aEv, bAh, _, _⟩ :=
    uOV hg hT j6 hinj hind
  let c := afS (show (0 : ℝ) < 1 by norm_num)
  have hc0 : c 0 = (0 : d6) := by ext i; fin_cases i <;> rfl
  have cW : G (c 0) ∈ frontier U := by
    rw [hc0, hbase, hfU]
    exact ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩
  have lgW : ∀ᶠ z in 𝓝 (c 0), G z ∈ frontier U ↔
      (c.coord 1 z = 0 ∧ 0 ≤ c.coord 2 z) ∨
        (0 ≤ c.coord 1 z ∧ c.coord 2 z = 0) := by
    simpa [hc0, hfU, c, erV] using bAh
  have kH := lbZ hU hV hdisj (hfU.trans hfV.symm)
    G c (hc0 ▸ hG0) cW lgW
  let e := m8.symm
  let J := e.toHomeomorph.toOpenPartialHomeomorph.trans G
  have hJ0 : (0 : ℝ × ℝ) ∈ J.source := by
    refine ⟨mem_univ _, ?_⟩
    change e 0 ∈ G.source
    simpa only [map_zero] using hG0
  have hJ : Ql ℝ ∞ J J.source :=
    (contMDiffOn_iff_contDiffOn.mp hG).comp e.contDiff.contDiffOn (fun _ hz => hz.2)
  have hJi : Ql ℝ ∞ J.symm J.target :=
    e.symm.contDiff.comp_contDiffOn
      ((contMDiffOn_iff_contDiffOn.mp hGi).mono (fun _ hz => hz.1))
  have he : Tendsto e (𝓝 0) (𝓝 (0 : d6)) := by
    simpa only [map_zero] using e.continuous.tendsto (0 : ℝ × ℝ)
  have aM0 : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), J q ∈ gamma '' Icc 0 T ↔
      (q.1 = 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.2 = 0) := by
    simpa [J, e, m8] using he.eventually bAh
  obtain ⟨positive, bCC⟩ : ∃ positive : Bool,
      ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), J q ∈ closure U ↔
        if positive then 0 ≤ q.1 ∧ 0 ≤ q.2 else q.1 ≤ 0 ∨ q.2 ≤ 0 := by
    rcases kH with hpos | hneg
    · refine ⟨true, ?_⟩
      have hpos' : ∀ᶠ z in 𝓝 (0 : d6),
          G z ∈ closure U ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 := by
        simpa [hc0, c, erV] using hpos
      simpa [J, e, m8] using he.eventually hpos'
    · refine ⟨false, ?_⟩
      have cev : ∀ᶠ z in 𝓝 (0 : d6),
          G z ∈ closure U ↔ z 0 ≤ 0 ∨ z 1 ≤ 0 := by
        simpa [hc0, c, erV] using hneg
      simpa [J, e, m8] using he.eventually cev
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (aM0.and bCC)
  let H := J.restrOpen (ball (0 : ℝ × ℝ) R) isOpen_ball
  refine ⟨H, ⟨hJ0, mem_ball_self hR⟩, ?_, hJ.mono inter_subset_left,
    hJi.mono inter_subset_left, ?_, ?_, ?_, ?_⟩
  · change G (e 0) = gamma 0
    simpa only [map_zero] using hbase
  · intro s
    simpa [H, J, e, m8] using mJ s
  · intro s
    simpa [H, J, e, m8] using aEv s
  · intro q hq
    exact (hball hq.2).1
  · cases positive
    · exact Or.inr (fun q hq => (hball hq.2).2)
    · exact Or.inl (fun q hq => (hball hq.2).2)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold Matrix
open Poincare.Topology.Plane.Triangles PoincareMT.Topology.Surface
namespace PoincareMT
theorem oDx
    {alpha beta : ℝ → d6} (ha : Qj ℝ ∞ alpha)
    (hb : Qj ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0)
    (hind : Qp ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    {K U V O : Set d6} (hK : Qf K) (hpK : alpha 0 ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B ∪ K)
    (hfV : frontier V = frontier U) (hO : IsOpen O) (hpO : alpha 0 ∈ O) :
    ∃ H : Qg (ℝ × ℝ) d6,
      (0 : ℝ × ℝ) ∈ H.source ∧ H 0 = alpha 0 ∧ H.target ⊆ O ∧
      Ql ℝ ∞ H H.source ∧ Ql ℝ ∞ H.symm H.target ∧
      (∀ s : ℝ, H (s, 0) = alpha s) ∧ (∀ s : ℝ, H (0, s) = beta s) ∧
      (∀ q ∈ H.source, H q ∈ frontier U ↔
        (q.1 = 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.2 = 0)) ∧
      ((∀ q ∈ H.source, H q ∈ closure U ↔ 0 ≤ q.1 ∧ 0 ≤ q.2) ∨
        (∀ q ∈ H.source, H q ∈ closure U ↔ q.1 ≤ 0 ∨ q.2 ≤ 0)) := by
  obtain ⟨G, hG0, cth, hG, hGi, mJ, aEv, _, _⟩ :=
    lcH isOpen_univ isOpen_univ
      (mem_univ 0) (mem_univ 0) ha.contDiffOn hb.contDiffOn hbase hind
  let c := afS (show (0 : ℝ) < 1 by norm_num)
  have hc0 : c 0 = (0 : d6) := by ext i; fin_cases i <;> rfl
  have cZF (s : ℝ) : AffineMap.lineMap (c 0) (c 1) s = !₂[s, 0] := by
    ext i
    fin_cases i <;> simp [c, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have feg (s : ℝ) : AffineMap.lineMap (c 0) (c 2) s = !₂[0, s] := by
    ext i
    fin_cases i <;> simp [c, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have bAh := leM G c (hc0 ▸ hG0) hA hB
    ha.continuous.continuousOn hb.continuous.continuousOn hai hbi
    (fun s => by rw [cZF]; exact mJ s)
    (fun s => by rw [feg]; exact aEv s) hK
    (by simpa only [hc0, cth] using hpK) hfU
  have cW : G (c 0) ∈ frontier U := by
    rw [hc0, cth, hfU]
    exact Or.inl (Or.inl ⟨0, ⟨le_rfl, hA.le⟩, rfl⟩)
  have kH := lbZ hU hV hdisj hfV.symm
    G c (hc0 ▸ hG0) cW bAh
  let e := m8.symm
  let J := e.toHomeomorph.toOpenPartialHomeomorph.trans G
  have hJ0 : (0 : ℝ × ℝ) ∈ J.source := by
    refine ⟨mem_univ _, ?_⟩
    change e 0 ∈ G.source
    simpa only [map_zero] using hG0
  have ffw : J 0 = alpha 0 := by
    change G (e 0) = alpha 0
    simpa only [map_zero] using cth
  have hJ : Ql ℝ ∞ J J.source :=
    (contMDiffOn_iff_contDiffOn.mp hG).comp e.contDiff.contDiffOn (fun _ hz => hz.2)
  have hJi : Ql ℝ ∞ J.symm J.target :=
    e.symm.contDiff.comp_contDiffOn
      ((contMDiffOn_iff_contDiffOn.mp hGi).mono (fun _ hz => hz.1))
  have he : Tendsto e (𝓝 0) (𝓝 (0 : d6)) := by
    simpa only [map_zero] using e.continuous.tendsto (0 : ℝ × ℝ)
  have fq : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), J q ∈ frontier U ↔
      (q.1 = 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.2 = 0) := by
    have lgW : ∀ᶠ z in 𝓝 (0 : d6), G z ∈ frontier U ↔
        (z 0 = 0 ∧ 0 ≤ z 1) ∨ (0 ≤ z 0 ∧ z 1 = 0) := by
      simpa [hc0, c, erV] using bAh
    simpa [J, e, m8] using he.eventually lgW
  obtain ⟨positive, bCC⟩ : ∃ positive : Bool,
      ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), J q ∈ closure U ↔
        if positive then 0 ≤ q.1 ∧ 0 ≤ q.2 else q.1 ≤ 0 ∨ q.2 ≤ 0 := by
    rcases kH with hpos | hneg
    · refine ⟨true, ?_⟩
      have hpos' : ∀ᶠ z in 𝓝 (0 : d6),
          G z ∈ closure U ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 := by
        simpa [hc0, c, erV] using hpos
      simpa [J, e, m8] using he.eventually hpos'
    · refine ⟨false, ?_⟩
      have cev : ∀ᶠ z in 𝓝 (0 : d6),
          G z ∈ closure U ↔ z 0 ≤ 0 ∨ z 1 ≤ 0 := by
        simpa [hc0, c, erV] using hneg
      simpa [J, e, m8] using he.eventually cev
  have iJ : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), J q ∈ O :=
    (J.continuousAt hJ0).eventually (hO.mem_nhds (ffw.symm ▸ hpO))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (fq.and (bCC.and iJ))
  let H := J.restrOpen (ball (0 : ℝ × ℝ) R) isOpen_ball
  refine ⟨H, ⟨hJ0, mem_ball_self hR⟩, ffw, ?_, hJ.mono inter_subset_left,
    hJi.mono inter_subset_left, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hs : H.symm z ∈ H.source := H.map_target hz
    have hmem : H (H.symm z) ∈ O := (hball hs.2).2.2
    rwa [H.right_inv hz] at hmem
  · intro s
    simpa [H, J, e, m8] using mJ s
  · intro s
    simpa [H, J, e, m8] using aEv s
  · intro q hq
    exact (hball hq.2).1
  · cases positive
    · exact Or.inr (fun q hq => (hball hq.2).2.1)
    · exact Or.inl (fun q hq => (hball hq.2).2.1)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
theorem lcp
    {U V : Set d6}
    (hU : IsOpen U) (hV : IsOpen V) (hpV : IsPreconnected V)
    (hbV : ¬ Bornology.IsBounded V) (hd : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (cW : frontier U = frontier V)
    (hsub : closure U ⊆ ap4)
    {a b c d T : ℝ}
    (agL : r9 1 '' Icc a b ⊆ frontier U)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (p8 : b - a < acA) (hT : 0 < T)
    {gamma : ℝ → d6}
    (hg : Qi gamma) (hi : InjOn gamma (Icc 0 T))
    (rP : (gamma 0 = r9 1 c ∧
        gamma T = r9 1 d) ∨
      (gamma 0 = r9 1 d ∧
        gamma T = r9 1 c))
    (hprefix : ∀ t ∈ Ioo 0 T, gamma t ∈ U) :
    ∃ U' V' : Set d6,
      IsOpen U' ∧ IsOpen V' ∧ Qw U' ∧ Qw V' ∧
      Bornology.IsBounded U' ∧ ¬ Bornology.IsBounded V' ∧ Disjoint U' V' ∧
      U' ∪ V' = (r9 1 '' Icc c d ∪ gamma '' Icc 0 T)ᶜ ∧
      frontier U' = r9 1 '' Icc c d ∪ gamma '' Icc 0 T ∧
      frontier V' = r9 1 '' Icc c d ∪ gamma '' Icc 0 T ∧
      Qf (closure U') ∧ U' ⊆ U ∧ closure U' ⊆ closure U ∧
      closure U' ⊆ ap4 := by
  have tO : d - c < acA := by linarith
  have hnorm : ∀ t ∈ Ioo 0 T, 1 < ‖gamma t‖ := by
    intro t ht
    exact (feX hU hsub
      (gamma t) (hprefix t ht)).1
  have wD : ∃ U' V' : Set d6,
      IsOpen U' ∧ IsOpen V' ∧ Qw U' ∧ Qw V' ∧
      Bornology.IsBounded U' ∧ ¬ Bornology.IsBounded V' ∧ Disjoint U' V' ∧
      U' ∪ V' = (r9 1 '' Icc c d ∪ gamma '' Icc 0 T)ᶜ ∧
      frontier U' = r9 1 '' Icc c d ∪ gamma '' Icc 0 T ∧
      frontier V' = r9 1 '' Icc c d ∪ gamma '' Icc 0 T ∧
      Qf (closure U') := by
    rcases rP with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact jwR hcd tO hT hg hi h0 h1 hnorm
    · let rev : ℝ → d6 := fun t => gamma (T - t)
      have hrev : Qi rev :=
        hg.comp (continuous_const.sub continuous_id)
      have lb8 : InjOn rev (Icc 0 T) := by
        intro s hs t ht heq
        have h := hi ⟨by linarith [hs.2], by linarith [hs.1]⟩
          ⟨by linarith [ht.2], by linarith [ht.1]⟩ heq
        linarith
      have h8Z : rev 0 = r9 1 c := by
        simpa only [rev, sub_zero] using h1
      have lb9 : rev T = r9 1 d := by
        simpa only [rev, sub_self] using h0
      have lcb : ∀ t ∈ Ioo 0 T, 1 < ‖rev t‖ := by
        intro t ht
        exact hnorm (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have lcd : rev '' Icc 0 T = gamma '' Icc 0 T := by
        change (gamma ∘ fun t => T - t) '' Icc 0 T = _
        rw [image_comp, image_const_sub_Icc]
        simp only [sub_self, sub_zero]
      obtain ⟨U', V', hU', hV', dAL, dmU, dav, d67, hd', hc', bLD, daw, hk'⟩ :=
        jwR hcd tO hT
          hrev lb8 h8Z lb9 lcb
      rw [lcd] at hc' bLD daw
      exact ⟨U', V', hU', hV', dAL, dmU, dav, d67, hd', hc', bLD, daw, hk'⟩
  obtain ⟨U', V', hU', hV', dAL, dmU, dav, d67, hd', hc', bLD, daw, hk'⟩ := wD
  have uGg : r9 1 '' Icc c d ⊆ frontier U :=
    (image_mono (Icc_subset_Icc hac hdb)).trans agL
  have ldA : gamma '' Icc 0 T ⊆ closure U := by
    rw [← closure_Ioo hT.ne]
    apply (image_closure_subset_closure_image hg).trans
    apply closure_mono
    rintro _ ⟨t, ht, rfl⟩
    exact hprefix t ht
  have eNs : frontier U' ⊆ closure U := by
    rw [bLD]
    exact union_subset (uGg.trans frontier_subset_closure) ldA
  have aGe : U' ⊆ U :=
    fKX hU hV hU' hV'
      hpV dav hbV hd hd' hcover (by simpa only [bLD] using hc') cW eNs
  have hclosure : closure U' ⊆ closure U := closure_mono aGe
  exact ⟨U', V', hU', hV', dAL, dmU, dav, d67, hd', hc', bLD, daw, hk',
    aGe, hclosure, hclosure.trans hsub⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
omit [Qe (𝓡 n) ∞ M] in
theorem uxL
    {gamma : ℝ → M} (kN : Qn 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    {sigma : ℝ → ℝ} (oO : Qj ℝ 1 sigma) (hmono : Monotone sigma)
    (ajq : ∀ x, jV (n := n) (gamma ∘ sigma) x ≠ 0) (x : ℝ) :
    0 < deriv sigma x := by
  have hn : deriv sigma x ≠ 0 := by
    intro hzero
    apply ajq x
    have abx := u9.b47 (kN.mdifferentiableAt (by norm_num))
      (oO.differentiable (by norm_num) x).hasDerivAt
    simpa +instances only [Function.comp_def, hzero, zero_smul] using! abx
  exact lt_of_le_of_ne hmono.deriv_nonneg (Ne.symm hn)
theorem uxM
    (F : bY n M (Icc a b)) (time : ℝ)
    {gamma : ℝ → M} (kN : Qn 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (gu1 : ∀ x, jV (n := n) gamma x ≠ 0)
    {sigma : ℝ → ℝ} (oO : Qj ℝ 1 sigma) (hmono : Monotone sigma)
    (ajq : ∀ x, jV (n := n) (gamma ∘ sigma) x ≠ 0) (x : ℝ) :
    ah2 F (fun y _ => gamma (sigma y)) time x =
      ah2 F (fun y _ => gamma y) time (sigma x) := by
  have hpos := uxL (kN.of_le (by norm_num)) oO hmono ajq
  have hS := u9.b9M F (fun y _ => gamma y)
    (t := time) kN gu1
  have hvec := u9.dOy F (fun y _ => gamma y)
    (kN.mdifferentiable (by norm_num)) (oO.differentiable (by norm_num)) hpos
      (hS.mdifferentiableAt (by norm_num) (x := sigma x))
  unfold ah2 abB
  rw [hvec]
theorem la0 [T2Space M] [CompactSpace M]
    (F : bY n M (Icc a b)) {time : ℝ} (htime : time ∈ Icc a b)
    {gamma : ℝ → M} (kN : Qn 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (hp : Function.Periodic gamma c9)
    (gu1 : ∀ x, jV (n := n) gamma x ≠ 0)
    (sigma : aZI) (oO : Qj ℝ 1 sigma.map)
    (ajq : ∀ x, jV (n := n) (gamma ∘ sigma.map) x ≠ 0) :
    aik F (fun y _ => gamma (sigma.map y)) time =
        aik F (fun y _ => gamma y) time ∧
      ∀ alpha beta : ℝ,
        akH F (fun y _ => gamma (sigma.map y)) time alpha beta =
          akH F (fun y _ => gamma y) time (sigma.map alpha) (sigma.map beta) ∧
        aNF F (fun y _ => gamma (sigma.map y)) time alpha beta =
          aNF F (fun y _ => gamma y) time (sigma.map alpha) (sigma.map beta) := by
  let : Nonempty M := ⟨gamma 0⟩
  obtain ⟨dimension, e, he, hemb, hinj⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨U, rho, hU, heU, jD, hre, _hmin, _huniq⟩ :=
    u9.czj e hemb he hinj
  have hcont := guZ F he hU heU jD hre htime kN gu1
  have hdiff := kN.mdifferentiable (by norm_num)
  refine ⟨uvP F (fun y _ => gamma y) (kN.of_le (by norm_num))
    hp sigma oO, ?_⟩
  intro alpha beta
  refine ⟨uvN F (fun y _ => gamma y) hdiff hcont.1 oO
    sigma.monotone alpha beta, ?_⟩
  unfold aNF
  calc
    _ = ∫ x in alpha..beta, ah2 F (fun y _ => gamma y) time (sigma.map x) *
        oc F (fun y _ => gamma (sigma.map y)) time x := by
      apply intervalIntegral.integral_congr
      intro x _hx
      dsimp only
      rw [uxM F time kN gu1 oO sigma.monotone ajq x]
    _ = _ := laH F (fun y _ => gamma y) hdiff oO
      sigma.monotone (ah2 F (fun y _ => gamma y) time) hcont.2 alpha beta
theorem uxN [T2Space M] [CompactSpace M]
    (F : bY n M (Icc a b)) {time : ℝ} (htime : time ∈ Icc a b)
    {gamma : ℝ → M} (kN : Qn 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (hp : Function.Periodic gamma c9)
    (gu1 : ∀ x, jV (n := n) gamma x ≠ 0)
    (sigma : aZI) (oO : Qj ℝ 1 sigma.map)
    (ajq : ∀ x, jV (n := n) (gamma ∘ sigma.map) x ≠ 0)
    {r delta : ℝ}
    (aqn : ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
      akH F (fun y _ => gamma y) time alpha beta ≤ r →
      aNF F (fun y _ => gamma y) time alpha beta < delta) :
    ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
      akH F (fun y _ => gamma (sigma.map y)) time alpha beta ≤ r →
      aNF F (fun y _ => gamma (sigma.map y)) time alpha beta < delta := by
  have ad5 := (la0 F htime kN hp gu1 sigma oO ajq).2
  intro alpha beta hab hper tO
  rw [(ad5 alpha beta).1] at tO
  rw [(ad5 alpha beta).2]
  apply aqn (sigma.map alpha) (sigma.map beta) (sigma.monotone hab) _ tO
  simpa only [sigma.bz4] using sigma.monotone hper
end PoincareMT.M64.aES
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap ENNReal
universe u
namespace PoincareMT.avb
open aqW atB
theorem opL {M : Type u} [Qb M]
    [Qc lQ M] [Qe (𝓡 3) ∞ M]
    (γ : q9 → M)
    (hγ : Qn (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (γ ∘ al7))
    (hreg : ∀ t, jV (n := 3) (γ ∘ al7) t ≠ 0) (p : q9) :
    Qn (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (γ ∘ aKb p) ∧
      jV (n := 3) (γ ∘ aKb p) 0 ≠ 0 := by
  let v := -Complex.orthonormalBasisOneI.repr.symm (p : aW)
  let a := Complex.arg v
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_neg, LinearIsometryEquiv.norm_map, p.property]
  have he : Complex.exp ((a : ℂ) * Complex.I) = v := by
    simpa only [hv, Complex.ofReal_one, one_mul, a] using Complex.norm_mul_exp_arg_mul_I v
  have aTm (t : ℝ) :
      Complex.orthonormalBasisOneI.repr.symm (al7 t : aW) =
        Complex.exp ((t : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I]
    rfl
  have afn (t : ℝ) : aKb p t = al7 (t + a) := by
    apply Subtype.ext
    apply Complex.orthonormalBasisOneI.repr.symm.injective
    change Complex.orthonormalBasisOneI.repr.symm
      (Complex.orthonormalBasisOneI.repr (awh v t)) = _
    rw [LinearIsometryEquiv.symm_apply_apply, aTm, Complex.ofReal_add,
      add_mul, Complex.exp_add, he]
    simp only [awh, mul_comm Complex.I (t : ℂ), mul_comm v]
  have hfun : γ ∘ aKb p = (γ ∘ al7) ∘ (fun t : ℝ => t + a) := by
    funext t
    simp only [Function.comp_apply, afn]
  have hs : Qn (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => t + a) :=
    (contDiff_id.add contDiff_const).contMDiff
  rw [hfun]
  refine ⟨hγ.comp hs, ?_⟩
  have hchain := congrArg (fun L : ℝ →L[ℝ] lQ => L 1)
    (mfderiv_comp 0 ((hγ (0 + a)).mdifferentiableAt (by simp))
      ((hs 0).mdifferentiableAt (by simp)))
  rw [mfderiv_eq_fderiv] at hchain
  change jV ((γ ∘ al7) ∘ (fun t : ℝ => t + a)) 0 =
    mfderiv (𝓘(ℝ, ℝ)) (𝓡 3) (γ ∘ al7) (0 + a)
      (fderiv ℝ (fun t : ℝ => t + a) 0 1) at hchain
  have hder : deriv (fun t : ℝ => t + a) 0 = 1 := by
    simpa only [id_eq] using ((hasDerivAt_id 0).add_const a).deriv
  rw [fderiv_apply_one_eq_deriv, hder, zero_add] at hchain
  rw [hchain]
  exact hreg a
theorem t3s {M : Type u} [Qb M]
    [Qc lQ M] [Qe (𝓡 3) ∞ M] {N : ℕ}
    (e : M → Qa ℝ (Fin N)) (he : Qn (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ q, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e q))
    (hemb : Topology.IsEmbedding e) (γ : q9 → M)
    (hγ : Qn (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (γ ∘ al7))
    (hreg : ∀ t, jV (n := 3) (γ ∘ al7) t ≠ 0) (p : q9) :
    ∃ (j : Fin 3) (H : Qa ℝ (Fin N) → lQ)
      (A : lQ → M) (L : NNReal) (ρ δ K : ℝ)
      (E : Qg q9 ℝ),
      0 < ρ ∧ 0 < δ ∧ 0 < K ∧ aKb p 0 ∈ E.source ∧
      Convex ℝ E.target ∧ H (e (γ (aKb p 0))) = 0 ∧
      Qj ℝ 1 H ∧ LipschitzWith L H ∧ (∀ y, ‖fderiv ℝ H y‖ ≤ K) ∧
      Qk (𝓡 3) (𝓡 3) 1 A (ball 0 (2 * ρ)) ∧
      (∀ y ∈ closedBall (0 : lQ) ρ, ‖fderiv ℝ (e ∘ A) y‖ ≤ K) ∧
      (∀ q : M, dist (e q) (e (γ (aKb p 0))) < δ →
        ‖H (e q)‖ < ρ / 4 ∧ A (H (e q)) = q) ∧
      (∀ z ∈ E.source, H (e (γ z)) = E z • EuclideanSpace.basisFun (Fin 3) ℝ j) ∧
      ∀ t ∈ E.target, A (t • EuclideanSpace.basisFun (Fin 3) ℝ j) = γ (E.symm t) := by
  obtain ⟨hC, hC0⟩ := opL γ hγ hreg p
  obtain ⟨j, H, A, L, ρ, δ, η, K, hρ, hδ, hη, hK, hH0, _hA0,
    hH, zO, hHD, hA, hAD, hcap, mJ⟩ :=
      t3t e he hinj hemb (γ ∘ aKb p) hC 0 hC0
  let E0 := gto p
  let E := (E0.symm.restrOpen (Ioo (-η) η) isOpen_Ioo).symm
  have htarget : E.target = Ioo (-Real.pi) Real.pi ∩ Ioo (-η) η := rfl
  have ht0 : (0 : ℝ) ∈ E.target := by
    rw [htarget]
    exact ⟨⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩, ⟨neg_neg_of_pos hη, hη⟩⟩
  have eMk : aKb p 0 ∈ E.source := E.map_target ht0
  refine ⟨j, H, A, L, ρ, δ, K, E, hρ, hδ, hK, eMk,
    htarget ▸ (convex_Ioo _ _).inter (convex_Ioo _ _), hH0,
    hH, zO, hHD, hA, hAD, hcap, ?_, ?_⟩
  · intro z hz
    have ht := E.map_source hz
    rw [htarget] at ht
    have h := (mJ (E z) (by simpa only [zero_sub, zero_add] using ht.2)).1
    have hEq : aKb p (E z) = z := E.left_inv hz
    simpa only [Function.comp_apply, sub_zero, hEq] using h
  · intro t ht
    rw [htarget] at ht
    change A (t • EuclideanSpace.basisFun (Fin 3) ℝ j) = γ (aKb p t)
    simpa only [Function.comp_apply, sub_zero] using
      (mJ t (by simpa only [zero_sub, zero_add] using ht.2)).2
private theorem t3u {N : ℕ}
    (H : EuclideanSpace ℝ (Fin N) → lQ) {L : NNReal} {K : ℝ}
    (hH : ContDiff ℝ 1 H) (zO : LipschitzWith L H)
    (hHD : ∀ y, ‖fderiv ℝ H y‖ ≤ K)
    {V W : ℝ → EuclideanSpace ℝ (Fin N)}
    (hV : AbsolutelyContinuousOnInterval V 0 Real.pi)
    (hW : MemLp W 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      V t - V s = ∫ θ in s..t, W θ) :
    let v := H ∘ V
    let d := fun θ => fderiv ℝ H (V θ) (W θ)
    AbsolutelyContinuousOnInterval v 0 Real.pi ∧
      MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)) ∧
      (∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
        v t - v s = ∫ θ in s..t, d θ) ∧
      (∫ θ in Icc (0 : ℝ) Real.pi, ‖d θ‖ ^ 2) ≤
        K ^ 2 * ∫ θ in Icc (0 : ℝ) Real.pi, ‖W θ‖ ^ 2 := by
  let v := H ∘ V
  let d := fun θ => fderiv ℝ H (V θ) (W θ)
  have hVC : ContinuousOn V (Icc (0 : ℝ) Real.pi) := by
    simpa only [uIcc_of_le Real.pi_pos.le] using hV.continuousOn
  have hDb (θ : ℝ) : ‖d θ‖ ≤ K * ‖W θ‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hHD _) (norm_nonneg _))
  have hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)) := by
    apply hW.of_le_mul _ (ae_of_all _ hDb)
    have hcoeff : AEStronglyMeasurable (fun θ => fderiv ℝ H (V θ))
        (volume.restrict (Icc (0 : ℝ) Real.pi)) :=
      ((hH.continuous_fderiv one_ne_zero).comp_continuousOn hVC).aestronglyMeasurable
        measurableSet_Icc
    have happ : Continuous (fun z :
        (EuclideanSpace ℝ (Fin N) →L[ℝ] lQ) × EuclideanSpace ℝ (Fin N) => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact happ.comp_aestronglyMeasurable (hcoeff.prodMk hW.1)
  have t3v : IntegrableOn W (Icc (0 : ℝ) Real.pi) :=
    hW.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hWI : IntervalIntegrable W volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mpr t3v
  refine ⟨jsL hV zO.lipschitzOnWith (mapsTo_univ _ _), hd, ?_, ?_⟩
  · intro s hs t ht
    have k4N : IntegrableOn d (Icc (0 : ℝ) Real.pi) :=
      hd.integrable (by norm_num : (1 : ENNReal) ≤ 2)
    have hdi : IntervalIntegrable d volume s t :=
      (k4N.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable
    ext j
    let pr : lQ →L[ℝ] ℝ := EuclideanSpace.proj j
    have hj (θ : ℝ) : fderiv ℝ (pr ∘ H) (V θ) (W θ) = pr (d θ) := by
      rw [(pr.hasFDerivAt.comp (V θ) ((hH.differentiable one_ne_zero _).hasFDerivAt)).fderiv]
      rfl
    have hi := (jsM Real.pi_pos hV
      (pr.lipschitz.comp zO).lipschitzOnWith (mapsTo_univ _ _)
      (fun θ _ => pr.differentiableAt.comp _ (hH.differentiable one_ne_zero _)) hWI hinc).2.2.2
        s hs t ht
    change pr (H (V t)) - pr (H (V s)) = pr (∫ θ in s..t, d θ)
    rw [← pr.intervalIntegral_comp_comm hdi]
    simpa only [Function.comp_apply, hj] using hi
  · rw [← integral_const_mul]
    apply integral_mono_ae hd.norm.integrable_sq (hW.norm.integrable_sq.const_mul _)
    exact ae_of_all _ fun θ => by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hDb θ) 2
private theorem t3w :
    Qi (fun z : q9 × ℝ => aNK
      (p := Complex.orthonormalBasisOneI.repr.symm (z.1 : aW))
      (by rw [LinearIsometryEquiv.norm_map]; exact z.1.property) z.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : q9 × ℝ => Complex.orthonormalBasisOneI.repr
    (Complex.orthonormalBasisOneI.repr.symm (z.1 : aW) *
      Complex.exp (Complex.I * Complex.orthonormalBasisOneI.repr.symm
        (z.2 • EuclideanSpace.basisFun (Fin 2) ℝ 0))))
  fun_prop
set_option maxHeartbeats 2000000 in
theorem t3x {M : Type u} [TopologicalSpace M]
    [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ q, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e q))
    (hemb : Topology.IsEmbedding e) (compact : IsCompact (univ : Set M))
    {γ : q9 → M} (hγ : Continuous γ)
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (γ ∘ al7))
    (l7 : ∀ t, jV (n := 3) (γ ∘ al7) t ≠ 0)
    (F : awE e γ) (hmin : F.cQj g) {p0 : ℂ} (hp0 : ‖p0‖ = 1) :
    ∃ R δ B η : ℝ, 0 < R ∧ 0 < δ ∧ 0 < B ∧ 0 < η ∧
      ∀ {p : ℂ} (hp : ‖p‖ = 1), dist p p0 < η → ∀ r : ℝ, 0 < r → r ≤ R →
      let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
      let P := aoX p
      MemLp (fun z => e (F.value (P z))) 2 (volume.restrict S) →
      (∀ i, MemLp (aW7 F p i) 2 (volume.restrict S)) →
      ∀ V W : ℝ → EuclideanSpace ℝ (Fin N),
        AbsolutelyContinuousOnInterval V 0 Real.pi →
        MapsTo V (Icc (0 : ℝ) Real.pi) (range e) →
        V 0 = e (γ (F.parameter (aNK hp r))) →
        V Real.pi = e (γ (F.parameter (aNK hp (-r)))) →
        MemLp W 2 (volume.restrict (Icc (0 : ℝ) Real.pi)) →
        (∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
          V t - V s = ∫ θ in s..t, W θ) →
        (∀ θ ∈ Icc (0 : ℝ) Real.pi, ‖V θ - V 0‖ < δ) →
        (∀ (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N),
          (∫ z in S, aW7 F p i z j * test z + e (F.value (P z)) j *
            fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
              r * (∫ θ in (0 : ℝ)..Real.pi,
                V θ j * test (r • Proofs.lT.lO θ) * Proofs.lT.lO θ i) -
              (EuclideanSpace.basisFun (Fin 2) ℝ 1) i *
                ∫ s in (-r)..r, e (γ (F.parameter (aNK hp s))) j *
                  test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0)) →
        (∫ z in S, axJ g e (fun z => F.value (P z))
          (aW7 F p) z) ≤ B * ∫ θ in Icc (0 : ℝ) Real.pi, ‖W θ‖ ^ 2 := by
  classical
  let b0 := F.parameter (aNK hp0 0)
  let op7 : q9 := ⟨-(b0 : aW), by simp only [norm_neg, b0.property]⟩
  have e97 : aKb op7 0 = b0 := by
    apply Subtype.ext
    change Complex.orthonormalBasisOneI.repr
      (awh (-Complex.orthonormalBasisOneI.repr.symm (-(b0 : aW))) 0) = b0
    simp only [map_neg, neg_neg, awh,
      mul_zero, Complex.exp_zero, mul_one, LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨j, H, A, L, ρ, δ0, K, E, hρ, hδ, hK, hEc, hconv, _hH0,
    hH, zO, hHD, hA, hAD, w7, mJ, k4O⟩ :=
      t3s e he hinj hemb γ hsmooth l7 op7
  rw [e97] at hEc w7
  obtain ⟨R0, hR0, hRπ, zQ⟩ :=
    t3y g he hinj hemb compact hγ F hmin
  let q0 : q9 := ⟨Complex.orthonormalBasisOneI.repr p0, by
    rw [LinearIsometryEquiv.norm_map, hp0]⟩
  let J := fun z : q9 × ℝ => aNK
    (p := Complex.orthonormalBasisOneI.repr.symm (z.1 : aW))
    (by rw [LinearIsometryEquiv.norm_map]; exact z.1.property) z.2
  have hJ : Continuous J := t3w
  have hJ0 : J (q0, 0) = aNK hp0 0 := by
    apply Subtype.ext
    simp only [J, q0, aNK, LinearIsometryEquiv.symm_apply_apply]
  have aam : Continuous (fun z => F.parameter (J z)) := F.parameter.continuous.comp hJ
  have hdist : Continuous (fun z => dist (e (γ (F.parameter (J z)))) (e (γ b0))) :=
    ((he.continuous.comp hγ).comp aam).dist continuous_const
  have t3z : ∀ᶠ z in 𝓝 (q0, (0 : ℝ)), F.parameter (J z) ∈ E.source :=
    aam.continuousAt.preimage_mem_nhds (E.open_source.mem_nhds (by simpa only [hJ0] using hEc))
  have iJ : ∀ᶠ z in 𝓝 (q0, (0 : ℝ)), F.parameter (J z) ∈ E.source ∧
      dist (e (γ (F.parameter (J z)))) (e (γ b0)) < δ0 / 2 :=
    t3z.and
      (hdist.continuousAt.eventually (Iio_mem_nhds (by
        simpa only [hJ0, b0, dist_self] using half_pos hδ)))
  obtain ⟨r0, hr0, cfw⟩ := Metric.mem_nhds_iff.mp iJ
  let R := min R0 (r0 / 2)
  have hR : 0 < R := lt_min hR0 (half_pos hr0)
  obtain ⟨c, C, hc, hC, d7⟩ := eqk g e he hinj compact
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let B := (C * K ^ 2 / 4) * (1 + Real.pi ^ 2) * K ^ 2
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨R, δ0 / 2, B, r0 / 2, hR, half_pos hδ, hB, half_pos hr0, ?_⟩
  intro p hp fJF r hr hrR
  dsimp only
  intro dPA dPB V W hV htarget hV0 hVπ hW hinc aE5 h5Q
  let jtq : q9 := ⟨-Complex.orthonormalBasisOneI.repr p, by
    rw [norm_neg, LinearIsometryEquiv.norm_map, hp]⟩
  have aPM (t : ℝ) : aNK hp t = aKb jtq t :=
    op0 hp t
  have cQ (t : ℝ) (ht : |t| ≤ R) :
      F.parameter (aNK hp t) ∈ E.source ∧
        dist (e (γ (F.parameter (aNK hp t)))) (e (γ b0)) < δ0 / 2 := by
    let q : q9 := ⟨Complex.orthonormalBasisOneI.repr p, by
      rw [LinearIsometryEquiv.norm_map, hp]⟩
    have dz3 : dist q q0 = dist p p0 :=
      Complex.orthonormalBasisOneI.repr.dist_map p p0
    have hqt : (q, t) ∈ ball (q0, (0 : ℝ)) r0 := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dz3, Real.dist_eq, sub_zero]
      exact ⟨fJF.trans (half_lt_self hr0),
        ht.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr0))⟩
    have hJq : J (q, t) = aNK hp t := by
      apply Subtype.ext
      simp only [J, q, aNK, LinearIsometryEquiv.symm_apply_apply]
    simpa only [mem_ofPred_eq, hJq] using cfw hqt
  let v := H ∘ V
  let d := fun θ => fderiv ℝ H (V θ) (W θ)
  have op8 : r ≤ R0 := hrR.trans (min_le_left _ _)
  have aeB := cQ r (by rwa [abs_of_pos hr])
  have aec := cQ (-r) (by rwa [abs_neg, abs_of_pos hr])
  have hcap (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
      ‖v θ‖ < ρ / 4 ∧ e (A (v θ)) = V θ := by
    obtain ⟨q, hq⟩ := htarget hθ
    have lZ : dist (e q) (e (γ b0)) < δ0 := by
      rw [hq]
      have hh := dist_triangle (V θ) (V 0) (e (γ b0))
      have fO : dist (V θ) (V 0) < δ0 / 2 := by
        rw [dist_eq_norm]
        exact aE5 θ hθ
      have hlast : dist (V 0) (e (γ b0)) < δ0 / 2 := by rw [hV0]; exact aeB.2
      linarith only [hh, fO, hlast]
    have hh := w7 q lZ
    exact ⟨by simpa only [v, Function.comp_apply, hq] using hh.1,
      by simpa only [v, Function.comp_apply, hq] using congrArg e hh.2⟩
  obtain ⟨hv, hd, hvi, hde⟩ := t3u H hH zO hHD hV hW hinc
  have hvc : ContinuousOn v (Icc (0 : ℝ) Real.pi) := by
    simpa only [uIcc_of_le Real.pi_pos.le] using hv.continuousOn
  have hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ) := by
    intro θ hθ
    rw [mem_closedBall_zero_iff]
    linarith [(hcap θ hθ).1]
  have hg : ContDiffOn ℝ 1 (e ∘ A) (ball 0 (2 * ρ)) :=
    contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn hA)
  have hv0 : v 0 = E (F.parameter (aNK hp r)) •
      EuclideanSpace.basisFun (Fin 3) ℝ j := by
    change H (V 0) = _
    rw [hV0]
    exact mJ _ aeB.1
  have hvπ : v Real.pi = E (F.parameter (aNK hp (-r))) •
      EuclideanSpace.basisFun (Fin 3) ℝ j := by
    change H (V Real.pi) = _
    rw [hVπ]
    exact mJ _ aec.1
  obtain ⟨beta, aam, kZ6, k4P⟩ :=
    t3A jtq hr (op8.trans_lt hRπ) E
      hconv F.parameter F.cZG (by
        intro t ht
        change F.parameter (aKb jtq t) ∈ E.source
        rw [← aPM t]
        exact (cQ t ((abs_le.mpr ht).trans hrR)).1)
  have t3B (s : ℝ) (hs : s ∈ Icc (-r) r) : beta (aNK hp s) =
      E.symm (AffineMap.lineMap (E (F.parameter (aNK hp (-r))))
        (E (F.parameter (aNK hp r))) ((s + r) / (2 * r))) := by
    simpa only [← aPM] using kZ6 s hs
  have hdiam (s : ℝ) (hs : s ∈ Icc (-r) r) :
      A (bmy r (v 0) (v Real.pi) s) = γ (beta (aNK hp s)) := by
    let t := AffineMap.lineMap (E (F.parameter (aNK hp (-r))))
      (E (F.parameter (aNK hp r))) ((s + r) / (2 * r))
    have ht : t ∈ E.target := hconv.lineMap_mem (E.map_source aec.1) (E.map_source aeB.1)
      ⟨div_nonneg (by linarith [hs.1]) (by linarith),
        (div_le_one (by linarith : 0 < 2 * r)).mpr (by linarith [hs.2])⟩
    have w8 : bmy r (v 0) (v Real.pi) s =
        t • EuclideanSpace.basisFun (Fin 3) ℝ j := by
      rw [bmy, hv0, hvπ]
      simp only [t, AffineMap.lineMap_apply_module, smul_smul, add_smul]
      module
    rw [w8, k4O t ht, t3B s hs]
  have hmatch (z : q9) (hz : z ∉ aNK hp '' Icc (-r) r) :
      beta z = F.parameter z := by
    apply k4P z
    simpa only [← show aNK hp = aKb jtq from funext aPM]
      using hz
  have mK := zQ hp r hr op8 A v d ρ K hρ hK.le hv hg hvb hd hvi hAD
    dPA dPB beta aam hmatch hdiam (by
      intro test i j
      rw [h5Q test i j]
      congr 2
      apply intervalIntegral.integral_congr
      intro θ hθ
      dsimp only
      rw [(hcap θ (by simpa only [uIcc_of_le Real.pi_pos.le] using hθ)).2])
  let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
  let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  have hm : m ∈ closedBall 0 ρ := by
    simpa only [m, smul_add] using (convex_closedBall (0 : lQ) ρ)
      (hvb ⟨le_rfl, Real.pi_pos.le⟩) (hvb ⟨Real.pi_pos.le, le_rfl⟩)
        (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  have hLp := eMj hr hρ hK.le hvc hg hm hvb hd hAD (0 : aW)
  have hEI : IntegrableOn (axJ g e (aYN A r m v 0)
      (aTu (e ∘ A) r m v d 0)) S :=
    gs1 g e he hinj hemb compact hLp.1.1 hLp.2
  have hder := k4L hr hρ hK.le hvc hg hm hvb hd hAD (0 : aW)
  have eJu : (∫ z in S, axJ g e (aYN A r m v 0)
      (aTu (e ∘ A) r m v d 0) z) ≤
      (C / 2) * ∫ z in S, ∑ i : Fin 2, ‖aTu (e ∘ A) r m v d 0 i z‖ ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono_ae hEI (hder.1.const_mul _)
    exact ae_of_all _ fun z =>
      (fJl g e d7 (aYN A r m v 0)
        (aTu (e ∘ A) r m v d 0) z).2
  have hmid := k4D hvc hd hvi
  calc
    _ ≤ ∫ z in S, axJ g e (aYN A r m v 0)
        (aTu (e ∘ A) r m v d 0) z := mK
    _ ≤ (C / 2) * ((K ^ 2 / 2) *
        ∫ θ in Icc (0 : ℝ) Real.pi, (‖v θ - m‖ ^ 2 + ‖d θ‖ ^ 2)) :=
      eJu.trans (mul_le_mul_of_nonneg_left hder.2 (by positivity))
    _ ≤ (C / 2) * ((K ^ 2 / 2) *
        ((1 + Real.pi ^ 2) * ∫ θ in Icc (0 : ℝ) Real.pi, ‖d θ‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (by positivity)) (by positivity)
    _ ≤ (C / 2) * ((K ^ 2 / 2) *
        ((1 + Real.pi ^ 2) * (K ^ 2 * ∫ θ in Icc (0 : ℝ) Real.pi, ‖W θ‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hde (by positivity)) (by positivity)) (by positivity)
    _ = _ := by dsimp only [B]; ring
end PoincareMT.avb
end
end
section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold
universe u
namespace PoincareMT.aLT
theorem tX2 {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {N : ℕ} (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : Qn (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    {U : Set aW} (hU : IsOpen U) (F : atO e U)
    (hmin : czI g F) (q : aW → M)
    (hqc : Qo q U) (hq : q =ᵐ[volume.restrict U] F.value) :
    Qk (𝓡 2) (𝓡 3) 1 q U := by
  intro x hx
  obtain ⟨R, ε, hR, hε, _hRU, gE, DE, X, hX, hXc, _hsource, hcap, _hmetric,
    _hfield, hEq⟩ := oob g e he hemb.injective hinj hU F hmin q hqc hq hx
  obtain ⟨s0, β, Λ, hs0, hβ, _hβ1, hΛ, _hsV, avF⟩ :=
    tXh g e he hinj hemb compact hU isOpen_ball F hmin X q hqc hq
      hx (mem_ball_self (show 0 < 8 * R by positivity)) (fun z _ => hX z)
  let s := min s0 R
  have hs : 0 < s := lt_min hs0 hR
  have hsR : s ≤ R := min_le_right _ _
  have hss0 : s ≤ s0 := min_le_left _ _
  have kLb (y : aW) (hy : y ∈ closedBall x (s / 2)) (r : ℝ)
      (hr : 0 < r) (hrs : r ≤ s / 2) :
      (∫ z in closedBall y r, ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) ≤
        Λ * r ^ (2 * β) :=
    avF y (closedBall_subset_closedBall (by linarith) hy) r hr (by linarith)
  have hX1 := tW0 DE x hR X hXc _ hε hcap
    (fun k φ hc hs => (hEq k φ hc hs).2) hs hsR hβ hΛ.le kLb
  have kIX : X.value = extChartAt (𝓡 3) (q x) ∘ q := funext hX
  have hq1 : ContMDiffAt (𝓡 2) (𝓡 3) 1 q x := by
    apply contMDiffAt_iff_target.mpr
    refine ⟨hqc.continuousAt (hU.mem_nhds hx), ?_⟩
    apply contMDiffAt_iff_contDiffAt.mpr
    rwa [kIX] at hX1
  exact hq1.contMDiffWithinAt
theorem tWV {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {N : ℕ} (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : Qn (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    {U : Set aW} (hU : IsOpen U) (F : atO e U)
    (hmin : czI g F) :
    ∃ q : aW → M, Qk (𝓡 2) (𝓡 3) 1 q U ∧
      q =ᵐ[volume.restrict U] F.value := by
  obtain ⟨q, hqc, hq, _hholder⟩ := F.tXw g he hinj hemb compact hU hmin
  exact ⟨q, tX2 g e he hinj hemb compact hU F hmin q hqc hq, hq⟩
end PoincareMT.aLT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.aKP
variable {M : Type*} [Qb M] [Qc lQ M]
  [Qe (𝓡 3) ∞ M] {a b : ℝ}
theorem t9r (gamma : yW (M := M)) :
    Function.Periodic (fun x =>
      (jV (n := 3) (qo gamma) x : lQ)) acA := by
  let c := qo gamma
  have hp : Function.Periodic c acA := Proofs.lT.bEE gamma
  intro x
  have hh := fJa (gamma := c) (phi := fun y => y + acA) (x := x)
    ((Proofs.lT.bn9 gamma (x + acA)).mdifferentiableAt
      one_ne_zero) ((hasDerivAt_id x).add_const acA)
  have he : c ∘ (fun y => y + acA) = c := funext hp
  have hh0 : (jV (n := 3) c (x + acA) : lQ) =
      (jV (n := 3) (c ∘ (fun y => y + acA)) x : lQ) := by
    simpa only [one_smul] using hh.symm
  exact hh0.trans (congrArg (fun f : ℝ → M =>
    (jV (n := 3) f x : lQ)) he)
theorem t9s (loops : ℝ → yW (M := M)) (t : ℝ) :
    Function.Periodic (fun x =>
      (jV (n := 3) (fun q => qo (loops q) x) t : lQ))
        acA := by
  intro x
  exact congrArg (fun c : ℝ → M => (jV (n := 3) c t : lQ))
    (funext (fun q => Proofs.lT.bEE (loops q) x))
theorem t9t (F : bY 3 M (Icc a b))
    (loops : ℝ → yW (M := M)) (t : ℝ) :
    Function.Periodic (fun x =>
      (adK F (fun y q => qo (loops q) y) t x : lQ))
        acA := by
  let c := qo (loops t)
  have hp : Function.Periodic c acA := Proofs.lT.bEE (loops t)
  have hv : Function.Periodic (fun x => (jV (n := 3) c x : lQ))
      acA := t9r (loops t)
  let speed := fun x => (F.metric t).cV (c x) (jV (n := 3) c x)
  have hs : Function.Periodic speed acA :=
    Proofs.lT.gl2 (F.metric t) (loops t)
  let Y := fun x => (speed x)⁻¹ • jV (n := 3) c x
  have hY : Function.Periodic (fun x => (Y x : lQ)) acA := by
    intro x
    dsimp only [Y]
    simp +instances only [hs x, hv x]
  intro x
  let e := trivializationAt lQ (Qd (𝓡 3) : M → Type _) (c x)
  let v := fun y => (e ⟨c y, Y y⟩).2
  have hvp : Function.Periodic v acA := by
    intro y
    dsimp only [v]
    simp +instances only [hY y]
    exact congrArg (fun p => (e ⟨p, (Y y : Qd (𝓡 3) p)⟩).2) (hp y)
  have hd : deriv v (x + acA) = deriv v x := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f : ℝ → lQ => deriv f x) (funext hvp)
  change (speed (x + acA))⁻¹ •
    adf (F.connection t) c Y (x + acA) =
      (speed x)⁻¹ • adf (F.connection t) c Y x
  rw [hs x]
  congr 1
  let B (p : M) (y w : lQ) (s : ℝ) : lQ :=
    let ep := trivializationAt lQ (Qd (𝓡 3) : M → Type _) p
    ep.symmL ℝ p (deriv (fun z => (ep ⟨c z, Y z⟩).2) s) +
      (F.connection t).connection
        (FiberBundle.extend lQ (x := p) (y : Qd (𝓡 3) p)) p
          (w : Qd (𝓡 3) p)
  change B (c (x + acA)) (Y (x + acA)) (jV c (x + acA))
      (x + acA) = B (c x) (Y x) (jV c x) x
  exact (congrArg (fun p => B p (Y (x + acA))
    (jV c (x + acA)) (x + acA)) (hp x)).trans
    ((congrArg₂ (fun y w : lQ => B (c x) y w (x + acA))
      (hY x) (hv x)).trans
      (congrArg (fun w => (e.symmL ℝ (c x) w +
        (F.connection t).connection (FiberBundle.extend lQ (Y x))
          (c x) (jV c x) : lQ)) hd))
theorem t9u (F : bY 3 M (Icc a b))
    (loops : ℝ → yW (M := M)) (t : ℝ) :
    Function.Periodic (fun x => (F.metric t).cV (qo (loops t) x)
      (jV (n := 3) (fun q => qo (loops q) x) t -
        adK F (fun y q => qo (loops q) y) t x)) acA := by
  intro x
  let B (p : M) (v h : lQ) :=
    (F.metric t).cV p ((v : Qd (𝓡 3) p) - h)
  change B (qo (loops t) (x + acA))
      (jV (n := 3) (fun q => qo (loops q) (x + acA)) t)
      (adK F (fun y q => qo (loops q) y) t (x + acA)) =
    B (qo (loops t) x)
      (jV (n := 3) (fun q => qo (loops q) x) t)
      (adK F (fun y q => qo (loops q) y) t x)
  rw [Proofs.lT.bEE (loops t) x]
  exact congrArg₂ (B (qo (loops t) x))
    (t9s loops t x) (t9t F loops t x)
end PoincareMT.aKP
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem tBO : kWp.{u} :=
  gl3.d3k.gl4
theorem tBP (aPI : kWp.{u})
    (cZh : dOo.{u}) : eK7.{u} := by
  classical
  have construction : kWp.{u} →
      dOo.{u} → eK7.{u} := by
    intro _ h62
    have analytic {n : ℕ} {M : Type u} [Qb M] [T2Space M]
        [SecondCountableTopology M]
        [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        {a b : ℝ} (F : bY n M (Set.Icc a b))
        (hcompact : Qf (Set.univ : Set M)) (G : bbY F) :
        d44 F G := by
      let : CompactSpace M := isCompact_univ_iff.mp hcompact
      apply tBQ F hcompact h62 G
        (u9.fHn F hcompact)
      · intro circumference a0x
        let : Fact (0 < circumference) := ⟨a0x⟩
        exact u9.fHn (G.product circumference a0x).flow isCompact_univ
      · exact tBR F hcompact h62 G
    refine ⟨fun _ hN => tBS hN, ?_, ?_, ?_⟩
    · intro n M _ _ _ _ _ a b F hcompact
      obtain ⟨G⟩ := tBT (F := F) h62 hcompact
      exact ⟨⟨G, analytic F hcompact G⟩⟩
    · intro M _ _ _ _ _ a b F hcompact G Gamma aag zeta axi _hzeta1
      obtain ⟨A⟩ := tBU F hcompact Gamma aag axi
      obtain ⟨C⟩ := odT G (analytic F hcompact G) A
        (fun circumference a0x => Classical.choice
          (odU F hcompact h62 G A circumference a0x))
      exact ⟨C.1⟩
    · intro M _ _ _ _ _ a b F hcompact G Gamma _hnull zeta _hzeta A
      exact odT G (analytic F hcompact G) A
        (fun circumference a0x => Classical.choice
          (odU F hcompact h62 G A circumference a0x))
  exact construction aPI cZh
theorem tBV : eK7.{u} :=
  tBP tBO
    tBW
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
open bY.cbL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qm M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz n M} {S : afq K}
theorem yCk
    (G : ahf S) (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hl : Qo l (univ ×ˢ Ioi (0 : ℝ)))
    (hl0 : ∀ z ∈ univ ×ˢ Ioi (0 : ℝ), 0 ≤ l z)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    {φ : G.limit.carrier.carrier × ℝ → ℝ}
    (hφ : Qn ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ univ ×ˢ Ioo α β) :
    cSB G.limit.flow (fun z => z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z)) φ = 0 := by
  let u := fun z : G.limit.carrier.carrier × ℝ =>
    z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z)
  have hu : Qo u (univ ×ˢ Icc α β) :=
    (G.mc2 P strictMono_id l hlim).mono
      (fun z hz => ⟨mem_univ _, hα.trans_le hz.2.1⟩)
  have ht : ∀ τ ∈ Icc α β, -τ ∈ interior (Iio (0 : ℝ)) := by
    intro τ hτ
    rw [interior_Iio]
    exact neg_neg_of_pos (hα.trans_le hτ.1)
  let T := pgW G.limit.flow ht hu
  let Φ : bSk (n := n)
      ((univ : Set G.limit.carrier.carrier) ×ˢ Ioo α β) := ⟨φ, hφ, hφc, hφs⟩
  have hT : ∀ ψ : bSk (n := n)
      ((univ : Set G.limit.carrier.carrier) ×ˢ Ioo α β),
      (∀ z, 0 ≤ ψ z) → 0 ≤ T ψ := by
    intro ψ hψ
    exact G.yB8 P strictMono_id l hlim hα
      ψ.property.1 ψ.property.2.1 ψ.property.2.2 hψ
  obtain ⟨χ, hχ, iCr, d3R⟩ :=
    G.yB4 P hl hl0 hlim hα hαβ
  let A := Prod.snd '' tsupport φ
  have hA : Qf A := hφc.isCompact.image continuous_snd
  have hAI : A ⊆ Ioo α β := by
    rintro τ ⟨z, hz, rfl⟩
    exact (hφs hz).2
  obtain ⟨η, hη, hηc, hηs, a1o, bbM, _⟩ :=
    Poincare.Manifold.fCm 𝓘(ℝ, ℝ) hA isOpen_Ioo hAI
  let Ψ := fun j => pgT (hχ j).1 (hχ j).2.1 hη.contDiff hηc hηs
  have hΨ : ∀ j z, 0 ≤ Ψ j z := by
    intro j z
    exact mul_nonneg ((hχ j).2.2 z.1).1 (a1o z.2).1
  have hone : ∀ᶠ j in atTop, ∀ z ∈ tsupport (Φ : G.limit.carrier.carrier × ℝ → ℝ),
      Ψ j z = 1 := by
    filter_upwards [iCr (Prod.fst '' tsupport φ) (hφc.isCompact.image continuous_fst)] with j hj
    intro z hz
    change χ j z.1 * η z.2 = 1
    rw [hj z.1 (mem_image_of_mem Prod.fst hz),
      bbM.self_of_nhdsSet z.2 (mem_image_of_mem Prod.snd hz), one_mul]
  exact wlz T hT Φ Ψ hΨ hone
    (d3R η hη.contDiff hηc hηs)
theorem p4K
    (G : ahf S) (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hl : Qo l (univ ×ˢ Ioi (0 : ℝ)))
    (hl0 : ∀ z ∈ univ ×ˢ Ioi (0 : ℝ), 0 ≤ l z)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    {φ : G.limit.carrier.carrier × ℝ → ℝ}
    (hφ : Qn ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ univ ×ˢ Ioi (0 : ℝ)) :
    cSB G.limit.flow (fun z => z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z)) φ = 0 := by
  obtain ⟨a, ha, nW⟩ := hφc.isCompact.exists_forall_le'
    continuous_snd.continuousOn (fun z hz => (hφs hz).2)
  obtain ⟨B, hB⟩ := hφc.isCompact.bddAbove_image continuous_snd.continuousOn
  apply G.yCk P hl hl0 hlim
    (α := a / 2) (β := max B a + 1) (half_pos ha)
    (by have := le_max_right B a; linarith) hφ hφc
  intro z hz
  have hzl : a ≤ z.2 := nW z hz
  have hzu : z.2 ≤ B := hB (mem_image_of_mem Prod.snd hz)
  exact ⟨mem_univ _, by linarith, by have := le_max_left B a; linarith⟩
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bGs
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable (C : ℕ → d5.{0} 3)
  (F : ∀ k, bY 3 (C k).carrier (Iic 0)) (p : ∀ k, (C k).carrier)
theorem yIR
    (P : auG)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (radius : ℕ → ℝ) (aao : Tendsto radius atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (radius k),
      |((F k).connection t).iQ x| ≤ 4)
    (aiA : ∀ k, ((F k).connection 0).aF (p k) = 1)
    (hbase : ∀ k t, t ≤ 0 → ((F k).connection t).aF (p k) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → δ ≤ η →
      ∀ G : al3 C (fun k t => (F k).metric (t - δ)) p δ,
        G.f9.aio (G.m4.metric 0) →
        (1 / 2 : ℝ) ≤ (G.m4.connection 0).aF G.base →
      ∀ Φ : e8 → G.f9.carrier,
        Qx ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ →
        (fun z v w => (G.m4.connection 0).aF G.base *
          oP (G.m4.metric 0) Φ z v w) = ada 0 →
        ∀ᶠ i in atTop, acF ε 0
          (oP ((F (G.subsequence i)).metric 0)
            (fun z => G.embedding i (Φ z))) := by
  let J := Icc (-ε⁻¹) ε⁻¹
  let d : ℕ := ⌊ε⁻¹⌋₊
  have hJ : Qf J := isCompact_Icc
  obtain ⟨C₀, Z, hC₀, hZ, acM⟩ :=
    lF6 hJ d
  obtain ⟨B, hB, yP⟩ := yIK C F p P
    hc hop radius aao hbound hJ d
  obtain ⟨D, hD, hscalar⟩ := p56 C F p P
    hc hop radius aao hbound aiA hbase
  obtain ⟨η, hη, a2B⟩ := lF7
    hε hC₀ (show 0 ≤ B + 2 * D * Z by positivity)
  refine ⟨η, hη, ?_⟩
  intro δ hδ aBe hδη G hcomplete hs Φ hΦ aeV
  let s := (G.m4.connection 0).aF G.base
  obtain ⟨o8, hsone⟩ := hscalar hδ G
  have htime := yP hδ aBe hs hsone G hcomplete Φ hΦ aeV
  let aeN (k : ℕ) := (F k).bd3 δ
  have hab : (-1 : ℝ) < δ / 2 := by linarith
  have hbδ : δ / 2 ≤ δ := by linarith
  have hsub : ∀ k : ℕ, Ioo (-1) (δ / 2) ⊆ (fun t : ℝ => t - δ) ⁻¹' Iic 0 := by
    intro k t ht
    change t - δ ≤ 0
    linarith [ht.2]
  let W := G.window aeN hab hbδ 0 hsub
  have hzero : (-1 : ℝ) < 0 ∧ 0 < δ / 2 := ⟨by norm_num, by linarith⟩
  let K : Set n6 := {0} ×ˢ J
  have hK : Qf K := isCompact_singleton.prod hJ
  have hKU : K ⊆ Metric.ball (0 : Qa ℝ (Fin 2)) (1 / 2) ×ˢ univ := by
    rintro x ⟨hx, _⟩
    exact ⟨by simpa only [mem_singleton_iff.mp hx] using
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)), mem_univ _⟩
  have z5 := W.lGb
    hzero hΦ.contMDiff hzero (by linarith : 0 < s) aeV hK hKU d hη
  filter_upwards [htime, z5,
    G.mej Φ hΦ (-ε⁻¹) ε⁻¹] with i ht hi he
  let f : e8 → (C (G.subsequence i)).carrier :=
    fun z => G.embedding i (Φ z)
  let U : Set e8 := univ ×ˢ Ioo (-ε⁻¹) ε⁻¹
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hf : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f U := he.contMDiffOn
  have hsmooth : akJ ε
      (oP ((F (G.subsequence i)).metric 0) f) := by
    simpa only [one_mul] using eSg
      ((F (G.subsequence i)).metric 0) hf 1
  refine ⟨hsmooth, ε ^ 2 / 4, by nlinarith [sq_pos_of_pos hε], ?_⟩
  intro z hz
  have hzU : z ∈ U := ⟨mem_univ _, hz⟩
  have hzJ : z.2 ∈ J := ⟨hz.1.le, hz.2.le⟩
  apply (acM ((F (G.subsequence i)).metric (-δ))
    ((F (G.subsequence i)).metric 0) hU hf z hzU hzJ hs hsone hD.le hδ.le hB hη.le
      o8 ?_ ?_).trans (a2B hδ.le hδη)
  · intro j hj
    have h := hi j hj z.1 (0, z.2) ⟨rfl, hzJ⟩
    change ‖iteratedFDeriv ℝ j
      (((F (G.subsequence i)).metric (0 + -δ)).aiY
        (fun y => G.embedding i (Φ ((chartAt (Qa ℝ (Fin 2)) z.1).symm y.1, y.2))))
        (0, z.2) - s⁻¹ • iteratedFDeriv ℝ j bFQ (0, z.2)‖ ≤ η at h
    rwa [zero_add] at h
  · intro j hj
    exact ht z.1 z.2 hzJ j hj
theorem mei
    (P : auG)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (radius : ℕ → ℝ) (aao : Tendsto radius atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (radius k),
      |((F k).connection t).iQ x| ≤ 4)
    (aiA : ∀ k, ((F k).connection 0).aF (p k) = 1)
    (hbase : ∀ k t, t ≤ 0 → ((F k).connection t).aF (p k) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → δ ≤ η →
      ∀ G : al3 C (fun k t => (F k).metric (t - δ)) p δ,
        G.f9.aio (G.m4.metric 0) →
        (1 / 2 : ℝ) ≤ (G.m4.connection 0).aF G.base →
      ∀ (Φ : e8 → G.f9.carrier) (x : aZ),
        Qx ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ →
        Φ (x, 0) = G.base →
        (∀ z w, Φ z = Φ w ↔ w = z ∨ w = (-z.1, z.2)) →
        (fun z v w => (G.m4.connection 0).aF G.base *
          oP (G.m4.metric 0) Φ z v w) = ada 0 →
        ∀ᶠ i in atTop,
          IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
            (G.embedding i ∘ Φ) (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) ∧
          (∀ z ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹, ∀ w ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹,
            G.embedding i (Φ z) = G.embedding i (Φ w) ↔ w = z ∨ w = (-z.1, z.2)) ∧
          G.embedding i (Φ (x, 0)) = p (G.subsequence i) ∧
          acF ε 0 (oP ((F (G.subsequence i)).metric 0)
            (G.embedding i ∘ Φ)) := by
  obtain ⟨η, hη, lZ⟩ := yIR C F p P
    hc hop radius aao hbound aiA hbase hε
  refine ⟨η, hη, ?_⟩
  intro δ hδ aBe hδη G hcomplete hs Φ x hΦ hx aiS aeV
  filter_upwards [lZ hδ aBe hδη G hcomplete hs Φ hΦ aeV,
    G.mej Φ hΦ (-ε⁻¹) ε⁻¹,
    G.p6J Φ hΦ.contMDiff.continuous aiS (-ε⁻¹) ε⁻¹]
    with i lZ hlocal hfibers
  exact ⟨hlocal, hfibers, by rw [hx, G.ay7], lZ⟩
end PoincareMT.bGs
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bGs
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable (C : ℕ → d5.{0} 3)
  (F : ∀ k, bY 3 (C k).carrier (Iic 0)) (p : ∀ k, (C k).carrier)
theorem md1
    (P : auG)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (radius : ℕ → ℝ) (aao : Tendsto radius atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (radius k),
      |((F k).connection t).iQ x| ≤ 4)
    (aiA : ∀ k, ((F k).connection 0).aF (p k) = 1)
    (hbase : ∀ k t, t ≤ 0 → ((F k).connection t).aF (p k) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (aHu : ε < 1 / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → δ ≤ η →
      ∀ G : al3 C (fun k t => (F k).metric (t - δ)) p δ,
        G.f9.aio (G.m4.metric 0) →
        (1 / 2 : ℝ) ≤ (G.m4.connection 0).aF G.base →
      ∀ (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
        (q : aZ), Φ (q, 0) = G.base →
        (fun z v w => (G.m4.connection 0).aF G.base *
          oP (G.m4.metric 0) Φ z v w) = ada 0 →
        ∀ᶠ i in atTop, ∃ N : d9 ((F (G.subsequence i)).metric 0),
          N.epsilon = ε ∧ N.scale = 1 ∧ N.center = p (G.subsequence i) ∧
          N.connection = (F (G.subsequence i)).connection 0 ∧
          N.cO = (fun z => G.embedding i (Φ z)) := by
  obtain ⟨η, hη, lZ⟩ := yG6 C F p P
    hc hop radius aao hbound aiA hbase hε
  refine ⟨η, hη, ?_⟩
  intro δ hδ aBe hδη G hcomplete hs Φ q hq aeV
  have hcl := lZ hδ aBe hδη G hcomplete hs Φ aeV
  let aeN (k : ℕ) := (F k).bd3 δ
  have hab : (-1 : ℝ) < δ / 2 := by linarith
  have hbδ : δ / 2 ≤ δ := by linarith
  have hsub : ∀ k : ℕ, Ioo (-1) (δ / 2) ⊆ (fun t : ℝ => t - δ) ⁻¹' Iic 0 := by
    intro k t ht
    change t - δ ≤ 0
    linarith [ht.2]
  let W := G.window aeN hab hbδ 0 hsub
  have hzero : (-1 : ℝ) < 0 ∧ 0 < δ / 2 := ⟨by norm_num, by linarith⟩
  filter_upwards [hcl, W.jLz hzero Φ hε] with i lZ he
  let e := W.evn hzero Φ ε i
  have b52 : (e : e8 → (C (G.subsequence i)).carrier) =
      (fun z => G.embedding i (Φ z)) := rfl
  obtain ⟨hsource, hsmooth, yQ, _⟩ := he
  have agO : e '' (univ ×ˢ ({0} : Set ℝ)) ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    apply e.map_source
    rw [hsource]
    have hpos := inv_pos.mpr hε
    exact ⟨hz.1, by simpa only [mem_singleton_iff.mp hz.2] using
      (show          (0 : ℝ) ∈ Ioo (-ε⁻¹) ε⁻¹ from ⟨neg_neg_of_pos hpos, hpos⟩)⟩
  refine ⟨{
    epsilon := ε
    epsilon_pos := hε
    aiJ := aHu
    scale := 1
    iO := zero_lt_one
    center := p (G.subsequence i)
    connection := (F (G.subsequence i)).connection 0
    aiy := by rw [aiA]; exact zero_lt_one
    aye := by rw [aiA, Real.one_rpow]
    carrier := e.target
    rO := e.open_target
    coordinate := dS6 e hsource
    cO := e
    cO_eq := fun z => rfl
    acz := hsmooth
    dD := e.symm
    aa3 := fun x hx => eu3 e hsource hx
    dD_left := eR6 e hsource
    dD_right := fjQ e hsource
    afX := yQ
    lK := e '' (univ ×ˢ ({0} : Set ℝ))
    amF := rfl
    aay := ?_
    abQ := agO
    aj0 := ⟨by
      simpa only [inv_one, one_pow, one_mul, b52] using lZ⟩
  }, rfl, rfl, rfl, rfl, b52⟩
  refine ⟨(q, 0), ⟨mem_univ _, mem_singleton _⟩, ?_⟩
  change G.embedding i (Φ (q, 0)) = p (G.subsequence i)
  rw [hq, G.ay7]
end PoincareMT.bGs
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afof (C : d5 3) : Qh C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
variable {κ : ℝ} (S : ami κ)
theorem yFs
    (P : auG) (hn : ¬ eyL S) :
    ∃ (C : d5.{0} 3) (g : RiemannianMetric 3 C.carrier)
      (D : aO g) (p : C.carrier),
      C.aio g ∧ (∀ x, D.iQ x = 0) ∧
      (∀ r : ℝ, 0 < r → ENNReal.ofReal (κ * r ^ 3) ≤
        m7 g (g.ball p r)) ∧
      m7 g (g.ball p 1) ≤
        ENNReal.ofReal ((3 / 4) * RiemannianMetric.axf 3) := by
  obtain ⟨j, ρ, K, _, _, aaS, _, hunit, _, hscalar, adh⟩ :=
    S.yFF P hn
  let C (k : ℕ) := (S.term (j k)).carrier
  let p (k : ℕ) : (C k).carrier := (S.term (j k)).base
  obtain ⟨G, hcomplete, _⟩ :=
    cck.yFH C K p P
      S.aqS aaS adh
  obtain ⟨B, hB, hbound⟩ := adh 1 (by norm_num)
  obtain ⟨δ, hδ, hδ1, z9⟩ :=
    cck.yFx
      C K p P hB hbound hunit
  have hs : 1 - δ < 1 := by linarith
  refine ⟨G.f9, G.m4.metric (1 - δ), G.m4.connection (1 - δ),
    G.base, hcomplete _ hs, ?_, ?_, ?_⟩
  · exact cck.p5N
      C K p G P hscalar _ hs
  · intro r hr
    exact cck.yFI
      C K p G P aaS hcomplete hscalar hs G.base hr
  · apply cck.yFJ C K p G hs
      (by norm_num : (0 : ℝ) < 1) (hcomplete _ hs)
    exact Eventually.of_forall fun k => by
      have htime : (1 - δ) - 1 = -δ := by ring
      rw [htime]
      exact z9 k
end PoincareMT.ami
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
structure ed0
    (S : aew.{u}) (kappa r₀ : ℝ) (T₀ : ℝ≥0∞) : Prop where
  bounds : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < T₀ →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
      ∀ᶠ k : ℕ in atTop,
        ∃ aHx : ℝ, 0 < aHx ∧ ∃ cvz : T < aHx,
          ENNReal.ofReal aHx < T₀ ∧
          ∃ e : bAW S k A aHx kappa r₀,
            (∀ s (hs : s ∈ Icc (-T) 0)
              (x : ((S.flow k).slice (S.base k).1).carrier),
              x ∈ S.aj2 k A →
              |(S.flow k).aPX
                ((bDy.bMU e cvz).aaF s hs x)| ≤
                B * S.scale k) ∧
            (∀ s (hs : s ∈ Icc (-T) 0)
              (x : ((S.flow k).slice (S.base k).1).carrier),
              x ∈ S.aj2 k A →
              ((S.flow k).connection
                ((bDy.bMU e cvz).aaF
                  s hs x).1).agn
                ((bDy.bMU e cvz).aaF s hs x).2 ≤
                eta * S.scale k)
theorem ed0.yQB
    {S : aew.{u}} {κ r : ℝ} {T₀ : ℝ≥0∞}
    (H : ed0 S κ r T₀)
    (T : ℝ) (hT : 0 < T) (hTT : ENNReal.ofReal T < T₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
      ∀ᶠ k : ℕ in atTop,
        ∃ aHx : ℝ, 0 < aHx ∧ T < aHx ∧
          ENNReal.ofReal aHx < T₀ ∧
          Nonempty (iDg S k A T B eta κ r) := by
  obtain ⟨B, hB, acg⟩ := H.bounds T hT hTT
  refine ⟨B, hB, ?_⟩
  intro A hA eta jh
  filter_upwards [acg A hA eta jh] with k hk
  obtain ⟨aHx, p9x, j1a, p9y, e, kq, aDz⟩ := hk
  exact ⟨aHx, p9x, j1a, p9y,
    ⟨mf7 e j1a kq aDz⟩⟩
theorem yQC
    (axL : bvE.{0})
    (bPi : deh.{0, 0})
    (bJI : cTX.{0})
    (bFE : c3z.{0, 0, 0, 0, 0})
    (S : aew.{u}) {T₀ : ℝ≥0∞} {kappa r₀ rho v : ℝ}
    (hT₀ : 0 < T₀) (jD : 0 < rho) (hv : 0 < v)
    (hcompact : bT0 S)
    (H : ed0 S kappa r₀ T₀)
    (z9 : ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (v / (Real.sqrt (S.scale k)) ^ 3) ≤
        m7 ((S.flow k).metric (S.base k).1)
          (S.aj2 k rho)) :
    Nonempty (ab9 S (acV T₀)) := by
  refine iDf axL bPi bJI bFE S hT₀
    jD hv hcompact ?_ z9
  intro T hT hTT
  obtain ⟨B, hB, acg⟩ := H.bounds T hT hTT
  refine ⟨B, hB, ?_⟩
  intro A hA eta jh
  filter_upwards [acg A hA eta jh] with k hk
  obtain ⟨aHx, p9x, j1a, p9y, e, kq, aDz⟩ := hk
  exact ⟨p8X e j1a kq aDz⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.M30
private theorem mf8
    {Y Z : Type*} [Qb Y] [PseudoMetricSpace Z]
    {I : Set ℝ} {K : Set Y} (hK : Qf K)
    {f : ℝ × Y → Z} (hf : Qo f (I ×ˢ K))
    {t : ℝ} (ht : t ∈ I) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝[I] t)) :
    Qv (fun k y => f (s k, y)) (fun y => f (t, y)) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro delta hdelta
  obtain ⟨V, hV, lZ⟩ := hK.mem_uniformity_of_prod
    (f := fun a y => f (a, y)) hf ht (Metric.dist_mem_uniformity hdelta)
  filter_upwards [hs.eventually hV] with k hk
  intro y hy
  simpa only [Set.mem_ofPred_eq, dist_comm] using! lZ (s k) hk y hy
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem yNI
    {M : Type u} [Qb M] [T2Space M] [T3Space M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qm M] [Qr M]
    {T epsilon C : ℝ} (hT : 0 < T) (hepsilon : 0 < epsilon)
    (b50 : epsilon ≤ 1 / 400)
    (F : bY 3 M (Icc (-T) 0))
    (hcomplete : mC (F.metric (-T)))
    (ae8 : ∀ t ∈ Ioc (-T) 0, ∀ x : M,
      4 < (F.connection t).aF x →
      ∃ N : d9 (F.metric t),
        N.epsilon = 2 * epsilon ∧ N.connection = F.connection t ∧
        (F.connection t).aF x ≤
          4 * max 1 C * (F.connection t).aF N.center ∧
        N.carrier ⊆ (F.metric t).ball x
          (4 * max 1 C + (2 * Real.pi + 2 * (2 * epsilon)⁻¹) * max 1 C + 1))
    (x : M) (hx : 4 < (F.connection (-T)).aF x) :
    ∃ N : d9 (F.metric (-T)),
      N.epsilon = 4 * epsilon ∧ N.connection = F.connection (-T) ∧
      (F.connection (-T)).aF x ≤
        16 * max 1 C * (F.connection (-T)).aF N.center := by
  classical
  let g := F.metric (-T)
  let D := F.connection (-T)
  let r := D.aF x
  let d := max 1 C
  let rho := 4 * d + (2 * Real.pi + 2 * (2 * epsilon)⁻¹) * d + 1
  have hd : 1 ≤ d := le_max_left _ _
  have akF : 0 < d := zero_lt_one.trans_le hd
  have hr : 0 < r := lt_trans (by norm_num : (0 : ℝ) < 4) hx
  have jD : 0 < rho := by dsimp [rho]; positivity
  have hleft : -T ∈ Icc (-T) (0 : ℝ) := ⟨le_rfl, by linarith⟩
  let t0 (k : ℕ) := -T + T * (1 / ((k : ℝ) + 1))
  have ht0 (k : ℕ) : t0 k ∈ Ioc (-T) 0 := by
    have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfrac : 0 < 1 / ((k : ℝ) + 1) := div_pos zero_lt_one hden
    have yNJ : 1 / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one hden).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) k])
    constructor <;> dsimp [t0]
    · linarith [mul_pos hT hfrac]
    · linarith [mul_le_mul_of_nonneg_left yNJ hT.le]
  have p8r : Tendsto t0 atTop (𝓝[Icc (-T) 0] (-T)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun k => ⟨(ht0 k).1.le, (ht0 k).2⟩⟩
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := -T)).add
        ((tendsto_const_nhds (x := T)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
  have dEj : Qv
      (fun k y => (F.connection (t0 k)).aF y)
      D.aF atTop ({x} : Set M) :=
    mf8 isCompact_singleton
      (F.bAa.continuousOn.mono
        (Set.prod_mono_right (subset_univ _))) hleft p8r
  have tW : ∀ᶠ k in atTop,
      4 < (F.connection (t0 k)).aF x ∧
        r / 2 ≤ (F.connection (t0 k)).aF x := by
    have hh := dEj.tendsto_at (mem_singleton x)
    exact (hh.eventually (Ioi_mem_nhds hx)).and
      (hh.eventually (Ici_mem_nhds (by change r / 2 < r; linarith only [hr])))
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp tW
  let t (k : ℕ) := t0 (k + n0)
  have ht (k : ℕ) : t k ∈ Ioc (-T) 0 := ht0 _
  have bOp : Tendsto t atTop (𝓝[Icc (-T) 0] (-T)) :=
    p8r.comp (tendsto_add_atTop_nat n0)
  have htx (k : ℕ) : 4 < (F.connection (t k)).aF x ∧
      r / 2 ≤ (F.connection (t k)).aF x := hn0 _ (by omega)
  choose N bFc cb2 p8s bJy using
    fun k => ae8 (t k) (ht k) x (htx k).1
  let R := 2 * rho + 1
  have hR : 0 < R := by dsimp [R]; linarith only [jD]
  have adr : 2 * rho < R := by dsimp [R]; linarith only
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let K := closure (g.ball x R)
  have hK : Qf K := by
    apply IsCompact.of_isClosed_subset
      (g.aEl hcomplete x R) isClosed_closure
    apply closure_minimal
      (fun y (hy : g.edist x y < ENNReal.ofReal R) => hy.le)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  obtain ⟨centers, radius, akf, hcover⟩ :=
    hK.jCp (𝓡 3) isOpen_univ (subset_univ K)
  let ι := {q : M // q ∈ centers}
  let q : ι → M := Subtype.val
  let c (i : ι) := extChartAt (𝓡 3) (q i)
  let V (i : ι) := ball (c i (q i)) (2 * radius (q i))
  let L (i : ι) := closedBall (c i (q i)) (radius (q i))
  have hrad (i : ι) : 0 < radius (q i) := (akf i.val i.property).2.1
  have hV (i : ι) : IsOpen (V i) := isOpen_ball
  have hL (i : ι) : Qf (L i) := isCompact_closedBall _ _
  have hLV (i : ι) : L i ⊆ V i := closedBall_subset_ball (by linarith [hrad i])
  have bP9 (i : ι) : V i ⊆ (c i).target :=
    fun _ hz => ((akf i.val i.property).2.2 (ball_subset_closedBall hz)).1
  have dVI (i : ι) : L i ⊆ (c i).target := (hLV i).trans (bP9 i)
  have asK : K ⊆ ⋃ i : ι, (c i).symm '' L i := by
    intro y hy
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hcover hy)
    obtain ⟨hzmem, hzy⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨⟨z, hzmem⟩, extChartAt (𝓡 3) z y,
      ball_subset_closedBall hzy.2, (extChartAt (𝓡 3) z).left_inv hzy.1⟩
  let e : Qq (𝓡 3) (𝓡 3) M M ∞ :=
    (Diffeomorph.refl (𝓡 3) M ∞).toPartialDiffeomorph
  have qO (i : ι) (m : ℕ) : Qv
      (fun k => iteratedFDeriv ℝ m
        ((F.metric (t k)).c7 (e ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop (L i) := by
    have hcoeff := F.smooth.c0S
      (hV i) ((contMDiffOn_extChartAt_symm (q i)).mono (bP9 i))
    have afe := nF.gxG
      (uniqueDiffOn_Icc (by linarith : -T < 0)) (hV i) hcoeff m
    exact mf8 (hL i)
      (afe.mono (Set.prod_mono_right (hLV i))) hleft bOp
  have hscalar : Qv
      (fun k y => (F.connection (t k)).aF y)
      D.aF atTop K :=
    mf8 hK
      (F.bAa.continuousOn.mono
        (Set.prod_mono_right (subset_univ _))) hleft bOp
  have yQ := mf9
    g (fun k => F.metric (t k)) (fun _ => e) K (fun _ => subset_univ K)
    q L hL dVI asK (fun i => qO i 0)
  have w7 : ∀ᶠ k in atTop, (N k).carrier ⊆ K := by
    filter_upwards [yQ] with k hk
    have hh := g.dcr (F.metric (t k))
      e.toOpenPartialHomeomorph x hR (by norm_num : (0 : ℝ) < 2) adr hK
      (subset_univ K)
      (fun z hz => (e.contMDiffOn_invFun.contMDiffAt
        (e.open_target.mem_nhds hz)).of_le (by simp)) hk
    intro z hz
    have aYy : z ∈ g.ball x (2 * rho) := by
      have hz' := hh (bJy k hz)
      change z ∈ id '' g.ball x (2 * rho) at hz'
      simpa only [image_id] using hz'
    exact subset_closure (aYy.trans_le (ENNReal.ofReal_le_ofReal adr.le))
  have afe : Qo D.aF K :=
    (F.atH (-T) hleft).continuous.continuousOn
  obtain ⟨b, hb⟩ := hK.bddAbove_image afe
  let a := r / (8 * d)
  have ha : 0 < a := by dsimp [a]; positivity
  have jG (k : ℕ) : a ≤ (F.connection (t k)).aF (N k).center := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * d)).mpr
    have hh := (htx k).2.trans (p8s k)
    change r / 2 ≤ 4 * d * (F.connection (t k)).aF (N k).center at hh
    nlinarith only [hh]
  have hbounds : ∀ᶠ k in atTop, (N k).carrier ⊆ K ∧
      (F.connection (t k)).aF (N k).center ≤ b + 1 := by
    filter_upwards [w7, Metric.tendstoUniformlyOn_iff.mp hscalar 1 zero_lt_one]
      with k hk b2h
    have hz : (N k).center ∈ K :=
      hk ((N k).abQ (N k).aay)
    have hbz := hb (mem_image_of_mem D.aF hz)
    have zL := b2h (N k).center hz
    rw [Real.dist_eq, abs_sub_lt_iff] at zL
    exact ⟨hk, by linarith only [hbz, zL.1, zL.2]⟩
  obtain ⟨n1, hn1⟩ := eventually_atTop.mp hbounds
  have hcap (k : ℕ) : (N (k + n1)).carrier ⊆ e '' K := by
    change (N (k + n1)).carrier ⊆ id '' K
    simpa only [image_id] using (hn1 (k + n1) (by omega)).1
  have byr : 2 * epsilon < 4 * epsilon := by linarith
  have jh : 4 * epsilon < 1 / 2 := by linarith
  have horder : ⌊(4 * epsilon)⁻¹⌋₊ + 1 ≤ ⌊(2 * epsilon)⁻¹⌋₊ := by
    apply Nat.le_floor
    have hinv : 400 ≤ epsilon⁻¹ := by
      have hh := inv_anti₀ hepsilon b50
      norm_num at hh
      exact hh
    have hf : (⌊(4 * epsilon)⁻¹⌋₊ : ℝ) ≤ (4 * epsilon)⁻¹ :=
      Nat.floor_le (by positivity)
    have aCV : (4 * epsilon)⁻¹ = epsilon⁻¹ / 4 := by
      rw [mul_inv_rev, div_eq_mul_inv]
    have htwo : (2 * epsilon)⁻¹ = epsilon⁻¹ / 2 := by
      rw [mul_inv_rev, div_eq_mul_inv]
    rw [aCV] at hf
    rw [aCV, htwo]
    push_cast
    linarith only [hinv, hf]
  have jQD := hscalar.seq_tendstoUniformlyOn
    (fun k => k + n1) (tendsto_add_atTop_nat n1)
  have aE3 := mga
    g D (fun k => F.metric (t (k + n1))) (fun k => F.connection (t (k + n1)))
    (mul_pos (by norm_num) hepsilon) byr jh horder univ isOpen_univ
    (fun _ => e) (fun _ => rfl) (fun k => N (k + n1)) (fun k => bFc (k + n1))
    K hK (subset_univ K) hcap a (b + 1) ha
    (fun k => ⟨jG (k + n1), (hn1 (k + n1) (by omega)).2⟩)
    jQD q L hL dVI (fun _ => subset_univ _) asK
    (fun i m _ => (qO i m).seq_tendstoUniformlyOn
      (fun k => k + n1) (tendsto_add_atTop_nat n1))
  obtain ⟨k, ecf, d8x⟩ := (aE3.and
    (Metric.tendstoUniformlyOn_iff.mp jQD (a / 2) (half_pos ha))).exists
  obtain ⟨p8t, eyS, eW3, aNL, _hVmap⟩ := ecf
  have hz : (N (k + n1)).center ∈ K := (hn1 _ (by omega)).1
    ((N (k + n1)).abQ (N (k + n1)).aay)
  have zL := d8x (N (k + n1)).center hz
  rw [Real.dist_eq, abs_sub_lt_iff] at zL
  have nW := jG (k + n1)
  have hratio := (htx (k + n1)).2.trans (p8s (k + n1))
  change r / 2 ≤ 4 * d *
    (F.connection (t (k + n1))).aF (N (k + n1)).center at hratio
  have hcenter : p8t.center = (N (k + n1)).center := eW3
  refine ⟨p8t, eyS, aNL, ?_⟩
  rw [hcenter]
  change r ≤ 16 * d * D.aF (N (k + n1)).center
  have kF : (F.connection (t (k + n1))).aF (N (k + n1)).center / 2 ≤
      D.aF (N (k + n1)).center := by linarith only [nW, zL.1, zL.2]
  have hh := mul_le_mul_of_nonneg_left kF (show (0 : ℝ) ≤ 16 * d by positivity)
  nlinarith only [hratio, hh]
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem yN7
    (axL : bvE.{0})
    (bPi : deh.{0, 0})
    (bJI : cTX.{0})
    (bFE : c3z.{0, 0, 0, 0, 0})
    (S : aew.{u})
    {T0 : ℝ≥0∞} {rho v : ℝ}
    (hT0 : 0 < T0) (jD : 0 < rho) (hv : 0 < v)
    (hcompact : bT0 S)
    (z9 : ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (v / (Real.sqrt (S.scale k)) ^ 3) ≤
        m7 ((S.flow k).metric (S.base k).1)
          (S.aj2 k rho))
    (T B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j)
    (aV7 : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < T0 → ∃ j, t ≤ T j)
    (hprefix : ∀ n : ℕ, ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ j : ℕ, j ≤ n → ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
        ∀ᶠ k : ℕ in atTop,
          Nonempty (aJN S (phi k) A (T j) (B j) eta)) :
    Nonempty (ab9 S (acV T0)) := by
  obtain ⟨sigma, oO, hC⟩ :=
    yN8 S T B hprefix
  let S' := bGt S sigma oO
  have bBP : bT0 S' :=
    fun A hA => oO.tendsto_atTop.eventually (hcompact A hA)
  have eS6 : ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (v / (Real.sqrt (S'.scale k)) ^ 3) ≤
        m7 ((S'.flow k).metric (S'.base k).1)
          (S'.aj2 k rho) := oO.tendsto_atTop.eventually z9
  have aAA : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < T0 →
      ∃ b : ℝ, 0 ≤ b ∧ ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
        ∀ᶠ k : ℕ in atTop,
          Nonempty (aJN S' k A t b eta) := by
    intro t ht epK
    obtain ⟨j, hj⟩ := aV7 t ht epK
    refine ⟨B j, hB j, ?_⟩
    intro A hA eta jh
    filter_upwards [hC j A hA eta jh] with k hk
    obtain ⟨E⟩ := hk
    have hI : Icc (-t) 0 ⊆ Icc (-(T j)) 0 :=
      Icc_subset_Icc (neg_le_neg hj) le_rfl
    exact ⟨{
      embedding := Cylinder.restrict E.embedding hI Subset.rfl
      aL2 := fun hs x hx => E.aL2 (hI hs) x hx
      apC := fun s hs x hx => E.apC s (hI hs) x hx
      bA1 := fun s hs x hx =>
        E.bA1 s (hI hs) x hx }⟩
  obtain ⟨G⟩ := iDf
    axL bPi bJI bFE S' hT0 jD hv bBP aAA eS6
  exact ⟨iDe G⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space d5.abd
private theorem yPX
    {X Z : Type*} [Qb X] [Qb Z]
    [Qc (Qa ℝ (Fin 3)) X]
    [Qc (Qa ℝ (Fin 3)) Z]
    (U : TopologicalSpace.Opens Z) (e : X → U)
    (he : Qx (𝓡 3) (𝓡 3) ∞ ((Subtype.val : U → Z) ∘ e)) :
    Qx (𝓡 3) (𝓡 3) ∞ e := by
  have hU := Poincare.auM (𝓡 3) U
  intro x
  have hix := hU (e x)
  apply ((he x).comp (𝓡 3) U hix.localInverse_isLocalDiffeomorphAt).congr_of_eventuallyEq
  filter_upwards [(he x).contMDiffAt.continuousAt.preimage_mem_nhds
    (hix.localInverse.open_source.mem_nhds hix.localInverse_mem_source)] with y hy
  exact Subtype.ext (hix.localInverse_right_inv hy).symm
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1800000 in
theorem yPY
    (axL : bvE.{u})
    {S : aew.{u}} {T : ℝ} (hT : 0 < T)
    (G : ab9 S (Ioc (-T) 0))
    (ajQ : ∀ k, da2 (S.flow k))
    (hcompact : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      Qf (closure (S.aj2 (G.subsequence k) A)))
    (aAA : ∀ A : ℝ, 0 < A →
      ∃ delta : ℝ, 0 < delta ∧ ∃ B : ℝ, 0 ≤ B ∧
        ∀ᶠ k : ℕ in atTop,
          Nonempty (aJN S (G.subsequence k)
            A (T + delta) B 1))
    (Y a3m : TopologicalSpace.Opens G.limit.carrier.carrier)
    (hY : Qf (closure (Y : Set G.limit.carrier.carrier)))
    (fGu : (Y : Set G.limit.carrier.carrier).Nonempty)
    (yPZ : Qf (closure (a3m : Set G.limit.carrier.carrier)))
    (adr : closure (Y : Set G.limit.carrier.carrier) ⊆ a3m) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ F : bY 3 Y (Icc (-(T + delta)) 0),
      (∀ t ∈ Ioc (-T) 0, ∀ (x : Y) (v w : Qd (𝓡 3) x),
        (F.metric t).inner x v w = (G.limit.flow.metric t).inner x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Y → G.limit.carrier.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Y → G.limit.carrier.carrier) x w)) ∧
      ∀ t ∈ Icc (-(T + delta)) 0, ∀ x : Y,
        (F.connection t).aaO x := by
  classical
  obtain ⟨W, delta, B, _, hdelta, _, N, E, f, P,
      _hf, agz, _hzero, _hball, _hpull, _hnative, hmatch, kq, aDz⟩ :=
    yP0 axL hT G ajQ hcompact aAA
      a3m yPZ
  let tau := T + delta / 2
  have b2c : T < tau := by dsimp [tau]; linarith
  have kB : 0 < tau := hT.trans b2c
  have hJsub : Icc (-tau) 0 ⊆ Icc (-(T + delta)) 0 := by
    intro t ht
    exact ⟨by dsimp [tau] at ht; linarith [ht.1], ht.2⟩
  have bWx : (Icc (-tau) (0 : ℝ)).Nontrivial :=
    ⟨-tau, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩, by linarith⟩
  let P0 (k : ℕ) : bY 3 a3m (Icc (-tau) 0) :=
    Poincare.Geometry.bY.ad8.asr (P k) hJsub ordConnected_Icc bWx
  have yP1 (k : ℕ) : (a3m : Set G.limit.carrier.carrier) ⊆
      G.exhaustion.space (k + N) := subset_closure.trans (agz k)
  have yP2 : ∀ k s (_hs : s ∈ Icc (-tau) 0)
      (hsG : s ∈ Icc (-G.exhaustion.time (k + N)) 0)
      (x : a3m) (v w : Qd (𝓡 3) x),
      ((P0 k).metric s).inner x v w =
        (G.embedding (k + N)).abL s hsG x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : a3m → G.limit.carrier.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : a3m → G.limit.carrier.carrier) x w) :=
    fun k s hs hsG x v w => hmatch k s (hJsub hs) hsG x v w
  have iaD (eta : ℝ) (jh : 0 < eta) : ∀ᶠ k : ℕ in atTop,
      ∀ t ∈ Icc (-tau) 0, ∀ x : a3m,
        ((P0 k).connection t).agn x ≤ eta :=
    (aDz eta jh).mono fun k hk t ht x => hk t (hJsub ht) x
  obtain ⟨L⟩ := yPU hT b2c G a3m N P0
    yP1 yP2 kq iaD (closure (Y : Set G.limit.carrier.carrier))
    hY (fGu.mono subset_closure) adr
  let inc : Y → L.domain := fun x => ⟨x.val, L.contains (subset_closure x.property)⟩
  have hinc : Qx (𝓡 3) (𝓡 3) ∞ inc :=
    yPX L.domain inc
      (Poincare.auM (𝓡 3) Y)
  have yP3 := Poincare.auM (𝓡 3) L.domain
  let F : bY 3 Y (Icc (-tau) 0) := L.flow.caM inc hinc
    (fun t => ((L.flow.metric t).atF inc hinc).abj)
  refine ⟨delta / 2, half_pos hdelta, F, ?_, ?_⟩
  · intro t ht x v w
    change (L.flow.metric t).inner (inc x)
      (mfderiv (𝓡 3) (𝓡 3) inc x v) (mfderiv (𝓡 3) (𝓡 3) inc x w) = _
    rw [L.p9m t ht]
    have hd := mfderiv_comp x ((yP3 (inc x)).mdifferentiableAt (by simp))
      ((hinc x).mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Y → G.limit.carrier.carrier) x =
      (mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : L.domain → G.limit.carrier.carrier) (inc x)).comp
          (mfderiv (𝓡 3) (𝓡 3) inc x) at hd
    exact congrArg₂ (fun a b => (G.limit.flow.metric t).inner x.val a b)
      (congrArg (fun A => A v) hd).symm (congrArg (fun A => A w) hd).symm
  · intro t ht x
    exact ((F.connection t).bOd
      (L.flow.connection t) isOpen_univ hinc.contMDiff.contMDiffOn
      (fun _ _ _ _ => rfl) (mem_univ x)).mpr (L.nonnegative t ht (inc x))
theorem yP4
    (axL : bvE.{u})
    {S : aew.{u}} {T : ℝ} (hT : 0 < T)
    (G : ab9 S (Ioc (-T) 0))
    (ajQ : ∀ k, da2 (S.flow k))
    (hcompact : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      Qf (closure (S.aj2 (G.subsequence k) A)))
    (aAA : ∀ A : ℝ, 0 < A →
      ∃ delta : ℝ, 0 < delta ∧ ∃ B : ℝ, 0 ≤ B ∧
        ∀ᶠ k : ℕ in atTop,
          Nonempty (aJN S (G.subsequence k)
            A (T + delta) B 1))
    (A : ℝ) (hA : 0 < A)
    (Y : TopologicalSpace.Opens G.limit.carrier.carrier)
    (hY : (Y : Set G.limit.carrier.carrier) =
      (G.limit.flow.metric 0).ball G.limit.base A) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ F : bY 3 Y (Icc (-(T + delta)) 0),
      (∀ t ∈ Ioc (-T) 0, ∀ (x : Y) (v w : Qd (𝓡 3) x),
        (F.metric t).inner x v w = (G.limit.flow.metric t).inner x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Y → G.limit.carrier.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Y → G.limit.carrier.carrier) x w)) ∧
      ∀ t ∈ Icc (-(T + delta)) 0, ∀ x : Y,
        (F.connection t).aaO x := by
  let g := G.limit.flow.metric 0
  let : Qt G.limit.carrier.carrier := G.limit.carrier.aTE g
  have hball (r : ℝ) : Metric.ball G.limit.base r = g.ball G.limit.base r := by
    simpa only [d5.bXB] using
      G.limit.carrier.dDV g G.limit.base r
  have jOp (r : ℝ) : Qf (closure (g.ball G.limit.base r)) := by
    apply IsCompact.of_isClosed_subset
      (g.aEl
        (G.limit.complete 0 G.limit.zero_mem) G.limit.base r) isClosed_closure
    apply closure_minimal
      (fun x (hx : g.edist G.limit.base x < ENNReal.ofReal r) => hx.le)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  let a3m : TopologicalSpace.Opens G.limit.carrier.carrier :=
    ⟨g.ball G.limit.base (A + 1), by rw [← hball]; exact Metric.isOpen_ball⟩
  have isd : Qf (closure (Y : Set G.limit.carrier.carrier)) := by
    rw [hY]
    exact jOp A
  have fGu : (Y : Set G.limit.carrier.carrier).Nonempty := by
    rw [hY, ← hball]
    exact ⟨G.limit.base, Metric.mem_ball_self hA⟩
  have adr : closure (Y : Set G.limit.carrier.carrier) ⊆ a3m := by
    change closure (Y : Set G.limit.carrier.carrier) ⊆ g.ball G.limit.base (A + 1)
    rw [hY, ← hball, ← hball]
    exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  exact yPY axL hT G ajQ hcompact aAA
    Y a3m isd fGu (jOp (A + 1)) adr
theorem yPF
    (axL : bvE.{u})
    {S : aew.{u}} {T : ℝ} (hT : 0 < T)
    (G : ab9 S (Ioc (-T) 0))
    (ajQ : ∀ k, da2 (S.flow k))
    (hcompact : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      Qf (closure (S.aj2 (G.subsequence k) A)))
    (aAA : ∀ A : ℝ, 0 < A →
      ∃ delta : ℝ, 0 < delta ∧ ∃ B : ℝ, 0 ≤ B ∧
        ∀ᶠ k : ℕ in atTop,
          Nonempty (aJN S (G.subsequence k)
            A (T + delta) B 1)) :
    ∃ aTM : bY 3 G.limit.carrier.carrier (Icc (-T) 0),
      (∀ t ∈ Ioc (-T) 0, aTM.metric t = G.limit.flow.metric t) ∧
      (∀ t ∈ Icc (-T) 0, G.limit.carrier.aio (aTM.metric t)) ∧
      (∀ t ∈ Icc (-T) 0, ∀ x : G.limit.carrier.carrier,
        (aTM.connection t).aaO x) ∧
      (∀ (x : G.limit.carrier.carrier) (v : Qd (𝓡 3) x),
        (G.limit.flow.metric 0).inner x v v ≤ (aTM.metric (-T)).inner x v v) ∧
      ∀ A : ℝ, 0 < A →
      ∀ U : TopologicalSpace.Opens G.limit.carrier.carrier,
        (U : Set G.limit.carrier.carrier) =
          (G.limit.flow.metric 0).ball G.limit.base A →
        ∃ delta : ℝ, 0 < delta ∧
          ∃ P : bY 3 U (Icc (-(T + delta)) 0),
            (∀ t ∈ Icc (-T) 0, ∀ (x : U) (v w : Qd (𝓡 3) x),
              (P.metric t).inner x v w = (aTM.metric t).inner x.val
                (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.carrier.carrier) x v)
                (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.carrier.carrier) x w)) ∧
            ∀ t ∈ Icc (-(T + delta)) 0, ∀ x : U,
              (P.connection t).aaO x := by
  exact yND hT G
    (fun A hA U hU => yP4
      axL hT G ajQ hcompact aAA A hA U hU)
end PoincareMT.M30
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yOo
    (hC : kD.{u})
    {S : aew.{u}} {T t aHx B : ℝ}
    {epsilon C kappa r0 mu : ℝ}
    (H : bf6 S epsilon C kappa r0 mu)
    (G : ab9 S (Ioc (-T) 0))
    (cvz : T < aHx)
    (aJO : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      Nonempty (bAW S k A aHx kappa r0))
    (ht : 0 < t) (htT : t < T)
    (hscalar : ∀ s ∈ Icc (-t) 0, ∀ x,
      (G.limit.flow.connection s).aF x ≤ B) :
    ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
      ∀ᶠ k : ℕ in atTop,
        Nonempty (aJN S (G.subsequence k)
          A t (13 * max 4 (B + 1)) eta) := by
  intro A hA eta jh
  have hprefix := p8W
    G hA cvz (aJO A hA) t ht htT (fun s hs x _hx => hscalar s hs x)
  have hD : 0 ≤ max 4 (B + 1) := le_trans (by norm_num) (le_max_left _ _)
  have ab5 := G.ahP.tendsto_atTop.eventually
    (j0M hC S H.branch
      (max 4 (B + 1)) hD eta jh)
  filter_upwards [hprefix, ab5] with k hk iDn
  obtain ⟨e, he⟩ := hk
  have hmax : max (max 4 (B + 1)) 1 = max 4 (B + 1) :=
    max_eq_left (le_trans (by norm_num) (le_max_left _ _))
  refine ⟨p8X e (htT.trans cvz) ?_ ?_⟩
  · intro s hs x hx
    let p := (bDy.bMU e (htT.trans cvz)).aaF s hs x
    have hp : p.1 ∈ (S.flow (G.subsequence k)).interval :=
      ((S.flow (G.subsequence k)).aXf p.1).mp ⟨p.2⟩
    have h := (iDn p.1 hp p.2 (he s hs x hx)).1
    simpa only [hmax] using h
  · intro s hs x hx
    let p := (bDy.bMU e (htT.trans cvz)).aaF s hs x
    have hp : p.1 ∈ (S.flow (G.subsequence k)).interval :=
      ((S.flow (G.subsequence k)).aXf p.1).mp ⟨p.2⟩
    exact (iDn p.1 hp p.2 (he s hs x hx)).2
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
local macro "P.m04.local_derivative_estimates_small" : term =>
  `(PoincareMT.kD.local_derivative_estimates_small
    (PoincareMT.kD.toCalculus $(Lean.mkIdent `P.m04)))
set_option autoImplicit false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem yLg
    (P : b6R.{u})
    (bPi : deh.{0, 0})
    (bJI : cTX.{0})
    (bFE : c3z.{0, 0, 0, 0, 0})
    (S : aew.{u}) {T₀ : ℝ≥0∞}
    (H : ddw S T₀) :
    Nonempty (ab9 S (acV T₀)) := by
  rcases H.lW6 with ⟨rho, v, jD, hv, z9⟩
  exact iDf
    P.m04.local_derivative_estimates_small bPi bJI bFE S
    H.cSP jD hv H.bXL (fun T hT hTT => H.cylinders T hT hTT)
    z9
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
local notation "GeneralizedBoundedDistanceHypotheses" =>
  PoincareMT.fYP
set_option autoImplicit false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space d5.abd
theorem p9c
    (P : b6R.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ (S : aew.{u}) (epsilon C : ℝ),
        0 < epsilon → epsilon ≤ oB → 0 < C →
        GeneralizedBoundedDistanceHypotheses S epsilon C →
      ∀ (T : ℝ), 0 < T →
      ∀ (G : ab9 S (Ioc (-T) 0))
        (X : Set G.limit.carrier.carrier),
        Qf X → IsConnected X →
      ∀ f1e : ℝ,
        (∀ t ∈ Ioc (-T) 0, ∃ y ∈ X,
          (G.limit.flow.connection t).aF y ≤ f1e) →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc (-T) 0, ∀ x ∈ X,
          (G.limit.flow.connection t).aF x ≤ B := by
  obtain ⟨oB, aQs, eW4, mK⟩ :=
    yQw P
  refine ⟨oB, aQs, eW4, ?_⟩
  intro S epsilon C hepsilon cn2 hC H T hT G X hX dbt f1e hmin
  let g := G.limit.flow.metric 0
  let : Qt G.limit.carrier.carrier := G.limit.carrier.aTE g
  obtain ⟨r, hr, hball⟩ := hX.isBounded.subset_ball_lt 0 G.limit.base
  obtain ⟨D, _hD, hdist⟩ := p9f P.m04 P.m06 G.limit
  apply mK S epsilon C hepsilon cn2 hC H T hT G X
    hX dbt (2 * r + D) f1e _ hmin
  intro t ht x hx y hy
  have apn : dist x G.limit.base < r := hball hx
  have azk : dist y G.limit.base < r := hball hy
  have yP : (g.edist x y).toReal ≤ 2 * r := by
    change dist x y ≤ 2 * r
    exact (dist_triangle_right x y G.limit.base).trans
      (by linarith)
  exact (hdist t ht x y).2.trans (add_le_add yP le_rfl)
theorem yPy
    (P : b6R.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ (S : aew.{u}) (epsilon C : ℝ),
        0 < epsilon → epsilon ≤ oB → 0 < C →
        GeneralizedBoundedDistanceHypotheses S epsilon C →
      ∀ (T : ℝ), 0 < T →
      ∀ G : ab9 S (Ioc (-T) 0),
        Qf (univ : Set G.limit.carrier.carrier) →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc (-T) 0,
          ∀ x : G.limit.carrier.carrier,
            (G.limit.flow.connection t).aF x ≤ B := by
  obtain ⟨oB, aQs, eW4, hbound⟩ :=
    p9c P
  refine ⟨oB, aQs, eW4, ?_⟩
  intro S epsilon C hepsilon cn2 hC H T hT G hcompact
  let : CompactSpace G.limit.carrier.carrier := isCompact_univ_iff.mp hcompact
  let : Qh G.limit.carrier.carrier := G.limit.connectedSpace
  have yQA : ∀ t ∈ Ioc (-T) 0, ∃ y ∈ (univ : Set G.limit.carrier.carrier),
      (G.limit.flow.connection t).aF y ≤ 1 := by
    intro t ht
    obtain ⟨y, hy⟩ := yQv P.m04 G.limit t ht
    exact ⟨y, mem_univ y, hy⟩
  obtain ⟨B, hB, hscalar⟩ := hbound S epsilon C hepsilon cn2 hC H T hT G univ
    hcompact isConnected_univ 1 yQA
  exact ⟨B, hB, fun t ht x => hscalar t ht x (mem_univ x)⟩
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
local notation "GeneralizedBoundedDistanceHypotheses" =>
  PoincareMT.fYP
set_option autoImplicit false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
private theorem yQf
    {M : Type u} [Qb M] [T2Space M] [T3Space M] [Qh M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (y p z : M) (hyp : y ≠ p) (hyz : y ≠ z) :
    ∃ U : Set M, IsOpen U ∧ y ∈ U ∧ p ∉ U ∧ z ∉ U ∧
      Nonempty (U ≃ₜ Qa ℝ (Fin 3)) ∧
      ∃ r : ℝ, 0 < r ∧ g.ball y r ⊆ U := by
  let : T1Space M := T2Space.t1Space
  let E := Qa ℝ (Fin 3)
  let c := chartAt E y
  have hyc : y ∈ c.source := mem_chart_source E y
  have hopen : IsOpen (({p, z} : Set M)ᶜ) :=
    ((Set.finite_singleton z).insert p).isClosed.isOpen_compl
  have yQg : y ∈ ({p, z} : Set M)ᶜ := by simp [hyp, hyz]
  have hO := c.symm.isOpen_inter_preimage hopen
  have hyO : c y ∈ c.target ∩ c.symm ⁻¹' ({p, z} : Set M)ᶜ := by
    exact ⟨c.map_source hyc, by simpa only [mem_preimage, c.left_inv hyc] using yQg⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO (c y) hyO
  have htarget : Metric.ball (c y) r ⊆ c.symm.source :=
    fun x hx => (hball hx).1
  let U := c.symm '' Metric.ball (c y) r
  have hU : IsOpen U := c.symm.isOpen_image_of_subset_source Metric.isOpen_ball htarget
  have hyU : y ∈ U := ⟨c y, Metric.mem_ball_self hr, c.left_inv hyc⟩
  have kO : U ⊆ ({p, z} : Set M)ᶜ := by
    rintro x ⟨w, hw, rfl⟩
    exact (hball hw).2
  have hpU : p ∉ U := fun hp => kO hp (by simp)
  have hzU : z ∉ U := fun hz => kO hz (by simp)
  let B : Qg E E := OpenPartialHomeomorph.univBall (c y) r
  have bBJ : B.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have eyV : B.target = Metric.ball (c y) r :=
    OpenPartialHomeomorph.univBall_target _ hr
  have a8c : B '' (univ : Set E) = Metric.ball (c y) r := by
    simpa only [bBJ, eyV] using B.image_source_eq_target
  let eB : E ≃ₜ Metric.ball (c y) r := (Homeomorph.Set.univ E).symm.trans
    (B.homeomorphOfImageSubsetSource (by rw [bBJ]) a8c)
  let eU : Metric.ball (c y) r ≃ₜ U :=
    c.symm.homeomorphOfImageSubsetSource htarget rfl
  let : Qt M := g.toMetricSpace
  obtain ⟨r0, hr0, cQ⟩ := Metric.isOpen_iff.mp hU y hyU
  refine ⟨U, hU, hyU, hpU, hzU, ⟨(eB.trans eU).symm⟩, r0, hr0, ?_⟩
  rwa [g.toMetricSpace_ball] at cQ
private theorem mgQ
    {R a d : ℝ} (hR : 0 < R) (_ha : 0 < a) (hd : 0 < d)
    (abo : (a / d) ^ 2 < R) : a * R ^ (-1 / 2 : ℝ) < d := by
  have hroot : a / d < Real.sqrt R := by
    nlinarith [Real.sq_sqrt hR.le, Real.sqrt_nonneg R, div_pos _ha hd]
  have hmul : a < d * Real.sqrt R := by
    simpa only [mul_comm] using (div_lt_iff₀ hd).mp hroot
  have aoK : R ^ (-1 / 2 : ℝ) = (Real.sqrt R)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring,
      Real.rpow_neg hR.le, ← Real.sqrt_eq_rpow]
  rw [aoK, ← div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.sqrt_pos.mpr hR)).mpr hmul
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
  d5.measurableSpace d5.borelSpace d5.abd
theorem yPt
    (P : b6R.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 400 ∧
      ∀ (S : aew.{u}) (epsilon C : ℝ),
        0 < epsilon → epsilon ≤ oB → 0 < C →
        GeneralizedBoundedDistanceHypotheses S epsilon C →
      ∀ (T : ℝ), 0 < T →
      ∀ G : ab9 S (Ioc (-T) 0),
        ¬ Qf (univ : Set G.limit.carrier.carrier) →
        ∃ y : G.limit.carrier.carrier, ∃ B : ℝ,
          0 ≤ B ∧ ∀ t, t ∈ Ioc (-T) 0 →
            (G.limit.flow.connection t).aF y ≤ B := by
  classical
  obtain ⟨yQh, yQi, yQj, hshape⟩ :=
    p9r.{u}
  let j09 := min (1 / 4 : ℝ)
    (min (1 / (4 * a7X * (2 * Real.pi + 2)))
      (1 / (16 * Real.pi * a7X)))
  have afo7 : 0 < j09 := by
    dsimp only [j09]
    exact lt_min (by norm_num) (lt_min (by positivity [dnA])
      (by positivity [dnA]))
  refine ⟨min yQh (j09 / 2),
    lt_min yQi (by positivity), (min_le_left _ _).trans yQj, ?_⟩
  intro S epsilon C hepsilon cn2 _hC H T _hT G amp
  let : Qh G.limit.carrier.carrier := G.limit.connectedSpace
  let : Qs G.limit.carrier.carrier := ⟨amp⟩
  let eta := 2 * epsilon
  have jh : 0 < eta := mul_pos (by norm_num) hepsilon
  have mgR : eta ≤ j09 := by
    have h := cn2.trans (min_le_right _ _)
    dsimp only [eta]
    linarith
  have p9s : eta ≤ 1 / 4 := mgR.trans (min_le_left _ _)
  have auU : eta ≤ 1 / (4 * a7X * (2 * Real.pi + 2)) :=
    mgR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have yQk : 8 * Real.pi * a7X * eta ≤ 1 / 2 := by
    have h := mgR.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hd : 0 < 16 * Real.pi * a7X := by
      positivity [dnA]
    have hm := (le_div_iff₀ hd).mp h
    nlinarith
  let g0 := G.limit.flow.metric 0
  obtain ⟨L, hL, c0R⟩ := p9f P.m04 P.m06 G.limit
  obtain ⟨d, p9t, y, z, hpy, hyz, hpz⟩ :=
    yNU g0
      (G.limit.complete 0 G.limit.zero_mem) G.limit.base L
  have hd : 0 < d := lt_trans (by norm_num : (0 : ℝ) < 1)
    ((le_max_left _ _).trans_lt p9t)
  have dPs : L ≤ d / 2 := by
    have h := (le_max_right _ _).trans_lt p9t
    linarith
  have hyp : y ≠ G.limit.base := by
    intro h
    rw [h] at hpy
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self,
      ENNReal.toReal_zero] at hpy
    linarith
  have l17 : y ≠ z := by
    intro h
    rw [h] at hyz
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self,
      ENNReal.toReal_zero] at hyz
    linarith
  have yQl : (g0.edist y G.limit.base).toReal = d := by
    let : Qt G.limit.carrier.carrier := g0.toMetricSpace
    change dist y G.limit.base = d
    rw [dist_comm]
    exact hpy
  obtain ⟨U, hU, _hyU, hpU, hzU, ⟨lC⟩, r0, hr0, b5u⟩ :=
    yQf g0 y G.limit.base z hyp l17
  let B := max 4 (max (((2 * Real.pi + 2 / eta) / d) ^ 2)
    (max ((2 * Real.pi / r0) ^ 2) ((8 * max 1 C / d) ^ 2)))
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  refine ⟨y, B, hB, ?_⟩
  intro t ht
  by_contra hbound
  have hBR : B < (G.limit.flow.connection t).aF y := lt_of_not_ge hbound
  let g := G.limit.flow.metric t
  let D := G.limit.flow.connection t
  let R := D.aF y
  have p9u : 4 < R := (le_max_left _ _).trans_lt hBR
  have hR : 0 < R := lt_trans (by norm_num) p9u
  have yQm : ((2 * Real.pi + 2 / eta) / d) ^ 2 < R :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hBR
  have yQn : (2 * Real.pi / r0) ^ 2 < R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hBR
  have yQo : (8 * max 1 C / d) ^ 2 < R :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hBR
  have iDk : (2 * Real.pi + 2 / eta) * R ^ (-1 / 2 : ℝ) < d :=
    mgQ hR (by positivity) hd yQm
  have yQp : (2 * Real.pi) * R ^ (-1 / 2 : ℝ) < r0 :=
    mgQ hR (by positivity) hr0 yQn
  have fpH : (8 * max 1 C) * R ^ (-1 / 2 : ℝ) < d :=
    mgQ hR (by positivity) hd yQo
  let : Qt G.limit.carrier.carrier := g.toMetricSpace
  have hdist (v w : G.limit.carrier.carrier) : dist v w = (g.edist v w).toReal := rfl
  let a := dist y G.limit.base
  let b := dist y z
  have iDx : d ≤ a ∧ a ≤ d + L := by
    change d ≤ (g.edist y G.limit.base).toReal ∧
      (g.edist y G.limit.base).toReal ≤ d + L
    have h := c0R t ht y G.limit.base
    change (g0.edist y G.limit.base).toReal ≤ _ ∧ _ ≤
      (g0.edist y G.limit.base).toReal + L at h
    simpa only [yQl] using h
  have iDy : d ≤ b ∧ b ≤ d + L := by
    change d ≤ (g.edist y z).toReal ∧ (g.edist y z).toReal ≤ d + L
    have h := c0R t ht y z
    change (g0.edist y z).toReal ≤ _ ∧ _ ≤ (g0.edist y z).toReal + L at h
    simpa only [hyz] using h
  have j6 : 2 * d ≤ dist G.limit.base z := by
    change 2 * d ≤ (g.edist G.limit.base z).toReal
    have h := (c0R t ht G.limit.base z).1
    change (g0.edist G.limit.base z).toReal ≤ _ at h
    simpa only [hpz] using h
  have ha : 0 < a := hd.trans_le iDx.1
  have hb : 0 < b := hd.trans_le iDy.1
  obtain ⟨gamma, axj, aTx, kN, _⟩ :=
    g.glN (G.limit.complete t ht) hdist y G.limit.base
  obtain ⟨sigma, bb1, bCk, oO, _⟩ :=
    g.glN (G.limit.complete t ht) hdist y z
  change gamma a = G.limit.base at aTx
  change sigma b = z at bCk
  have hsec : D.ahW := fun x v w =>
    D.aLF x
      (G.limit.au2 t ht x) v w
  have hcontradiction (ell : ℝ) (hell : 0 < ell) (edV : ell ≤ a) (dGa : ell ≤ b)
      (ahd : dist (gamma ell) (sigma ell) ≤
        (8 * Real.pi * a7X * eta) * ell) : False := by
    refine yNZ g D hdist (G.limit.complete t ht) hsec
      hd hL.le dPs iDx.1 iDx.2 iDy.1 iDy.2 kN oO
      (axj.trans bb1.symm) ?_ hell edV dGa ?_
    · simpa only [aTx, bCk] using j6
    · apply ahd.trans
      have h := mul_le_mul_of_nonneg_right yQk hell.le
      nlinarith
  have hleft : ∃ delta : ℝ, 0 < delta ∧ Icc (t - delta) t ⊆ Ioc (-T) 0 := by
    refine ⟨(t + T) / 2, by linarith [ht.1], ?_⟩
    intro s hs
    exact ⟨by linarith [ht.1, hs.1], hs.2.trans ht.2⟩
  rcases hshape G epsilon C hepsilon (cn2.trans (min_le_left _ _))
      (fun k => H.canonical (G.subsequence k)) t ht hleft y p9u with
    ⟨N, byk, yQq, baI⟩ | hcap | hcompact
  · have jg : N.scale = R ^ (-1 / 2 : ℝ) := by
      simpa only [yQq, baI] using N.aye
    have yQr : (2 * Real.pi + 2 * N.epsilon⁻¹) * N.scale < d := by
      simpa only [byk, jg, div_eq_mul_inv] using iDk
    have oL (x : G.limit.carrier.carrier) (hx : x ∈ N.carrier) : dist y x < d := by
      have h := N.eSf hx
      rw [baI] at h
      rw [hdist]
      exact (ENNReal.toReal_le_of_le_ofReal
        (by positivity [N.iO, N.epsilon_pos]) h).trans_lt
        yQr
    have yQs : G.limit.base ∉ N.carrier := fun hp =>
      (not_lt_of_ge iDx.1) (oL G.limit.base hp)
    have yQt : z ∉ N.carrier := fun hz => (not_lt_of_ge iDy.1) (oL z hz)
    have abC : N.cO ''
        (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)) ⊆ N.carrier := by
      intro x hx
      have hi : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
      exact ((N.bPx (by linarith) (by linarith)).mp hx).1
    have agO : N.lK ⊆ U := by
      intro x hx
      apply b5u
      have h := N.bR1 N.aay hx
      rw [baI] at h
      have j4 := ENNReal.toReal_le_of_le_ofReal
        (show 0 ≤ (2 * Real.pi) * N.scale by positivity [N.iO]) h
      have cQ : (g0.edist y x).toReal < r0 := by
        apply ((c0R t ht y x).1.trans j4).trans_lt
        simpa only [jg] using yQp
      change g0.edist y x < ENNReal.ofReal r0
      exact (ENNReal.lt_ofReal_iff_toReal_lt (g0.edist_ne_top y x)).mpr cQ
    obtain ⟨A, hA, _hAc, hAU, cW, kF⟩ :=
      yNN N hU lC agO
    have hpA : G.limit.base ∉ A := fun hp => hpU (hAU (subset_closure hp))
    have hzA : z ∉ A := fun hz => hzU (hAU (subset_closure hz))
    obtain ⟨ell, hell, edV, dGa, _hdepth, _habsolute, ahd⟩ :=
      yOL g N hdist
        (byk.symm ▸ p9s) (byk.symm ▸ auU) hA cW kF
        ha hb kN oO (axj.trans baI.symm) (bb1.trans baI.symm)
        (by simpa only [aTx] using hpA) (by simpa only [bCk] using hzA)
        (by simpa only [aTx] using fun hx => yQs (abC hx))
        (by simpa only [bCk] using fun hx => yQt (abC hx))
    apply hcontradiction ell hell edV dGa
    simpa only [byk] using ahd
  · obtain ⟨N, W, byk, _hNconnection, hW, _hWcompact, hyW, gLI,
      cW, _hoverlap, aao, _hscaleLower, _hscaleUpper⟩ := hcap
    have hpW : G.limit.base ∉ W := by
      intro hp
      have h := ENNReal.toReal_lt_of_lt_ofReal (aao (subset_closure hp))
      exact (not_lt_of_ge iDx.1) (h.trans fpH)
    have hzW : z ∉ W := by
      intro hz
      have h := ENNReal.toReal_lt_of_lt_ofReal (aao (subset_closure hz))
      exact (not_lt_of_ge iDy.1) (h.trans fpH)
    obtain ⟨ell, hell, edV, dGa, _hdepth, _habsolute, ahd⟩ :=
      yOX g N hdist
        (byk.symm ▸ p9s) hW cW hyW gLI ha hb kN oO
        axj bb1 (by simpa only [aTx] using hpW)
        (by simpa only [bCk] using hzW)
    apply hcontradiction ell hell edV dGa
    simpa only [byk] using ahd
  · exact amp hcompact
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
theorem yNG
    {S : aew.{u}} {T : ℝ}
    (G : ab9 S (Ioc (-T) 0))
    (_hT : 0 < T)
    {aHx kappa r₀ : ℝ} (bQj : T < aHx)
    (aJO : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      Nonempty (bAW S k A aHx kappa r₀))
    (hscalar : ∃ B : ℝ, 0 ≤ B ∧
      ∀ s, s ∈ Ioc (-T) 0 → ∀ x : G.limit.carrier.carrier,
        (G.limit.flow.connection s).aF x ≤ B) :
    ∃ D : ℝ, 4 ≤ D ∧
      ∀ A : ℝ, 0 < A → ∀ t : ℝ, 0 < t → ∀ htT : t < T,
        ∀ᶠ k : ℕ in atTop,
          ∃ e : bAW
              (bGt S G.subsequence G.ahP)
              k A aHx kappa r₀,
            ∀ s (hs : s ∈ Icc (-t) 0)
              (x : (((bGt S G.subsequence
                G.ahP).flow k).slice
                ((bGt S G.subsequence
                  G.ahP).base k).1).carrier),
              x ∈ (bGt S G.subsequence
                G.ahP).aj2 k A →
                ((bGt S G.subsequence
                  G.ahP).flow k).scalar
                  ((bDy.bMU e
                    (htT.trans bQj)).aaF s hs x) ≤
                  D * (bGt S G.subsequence
                    G.ahP).scale k := by
  obtain ⟨B, hB, hscalar⟩ := hscalar
  let S' : aew.{u} :=
    bGt S G.subsequence G.ahP
  let G' : ab9 S' (Ioc (-T) 0) := {
    limit := G.limit
    subsequence := id
    ahP := strictMono_id
    exhaustion := G.exhaustion
    embedding := G.embedding
    ay7 := G.ay7
    ebA := G.ebA
    aWC := G.aWC }
  let D : ℝ := max 4 (B + 1)
  have hD : 4 ≤ D := le_max_left _ _
  refine ⟨D, hD, ?_⟩
  intro A hA t ht htT
  have iDi : ∀ᶠ k : ℕ in atTop,
      Nonempty (bAW S' k A aHx kappa r₀) := by
    filter_upwards [G.ahP.tendsto_atTop.eventually
      (aJO A hA)] with k hk
    obtain ⟨e⟩ := hk
    exact ⟨{
      embedding := e.embedding
      aL2 := e.aL2
      asd := e.asd }⟩
  have hprefix := p8u
    (S := S') (T := T) G' hA bQj iDi (by
      intro s hs x hx
      exact hscalar s hs x)
      t ht htT
  filter_upwards [hprefix] with k hk
  obtain ⟨e, he⟩ := hk
  refine ⟨e, ?_⟩
  intro s hs x hx
  simpa only [D, S', G', bGt, Function.id_def,
    aew.scale, aew.aj2] using
    he s hs x hx
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u w
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
variable (S : aew.{u})
  (G : bep (ba7 S)
    (bDz S) 1) (j N : ℕ)
local notation "Y" => (TopologicalSpace.Opens.mk (G.exhaustion j) (G.ae9 j) :
  TopologicalSpace.Opens G.f9.carrier)
local notation "nu" => (fun k : ℕ => G.subsequence (k + N))
local notation "a" => (fun k : ℕ => Sigma.fst (S.base (nu k)))
local notation "Q" => (fun k : ℕ => S.scale (nu k))
local notation "b" => (fun (k : ℕ) (x : G.f9.carrier) =>
  Subtype.val (G.embedding (k + N) x))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem yRO
    {W T B : ℝ} (hT : 0 < T)
    (E : ∀ k, aJN S (nu k) W T B 1)
    (P : ℕ → bY 3 Y (Icc (-T) 0))
    (himage : ∀ k (x : Y), b k x.val ∈ S.aj2 (nu k) W)
    (hP : ∀ k s (hs : s ∈ Icc (-T) 0) (x : Y) (v w : TangentSpace (𝓡 3) x),
      ((P k).metric s).inner x v w = (E k).embedding.abL s hs
        (b k x.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => b k y.val) x v)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => b k y.val) x w))
    (yP : ∀ k (x : Y) (v w : TangentSpace (𝓡 3) x),
      ((P k).metric 0).inner x v w =
        (ba7 S (nu k)).inner (G.embedding (k + N) x.val)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => G.embedding (k + N) y.val) x v)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => G.embedding (k + N) y.val) x w))
    (D : aO G.adP) (epsilon aQJ : ℝ)
    (hdense : ∀ k, c0I
      (S.flow (nu k)) epsilon aQJ (a k) (S.base (nu k)).2)
    {ι : Type w} [Finite ι]
    (q : ι → G.f9.carrier)
    (U cvD : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (hU : ∀ i, IsOpen (U i))
    (cvC : ∀ i, U i ⊆ (extChartAt (𝓡 3) (q i)).target)
    (aHh : ∀ i, IsCompact (cvD i)) (hKU : ∀ i, cvD i ⊆ U i)
    (psi : ι → EuclideanSpace ℝ (Fin 3) → Y)
    (aad : ∀ i, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (psi i) (U i))
    (dek : ∀ i z, z ∈ U i →
      (psi i z).val = (extChartAt (𝓡 3) (q i)).symm z)
    (K : Set G.f9.carrier) (hK : IsCompact K)
    (dnV : K ⊆ G.exhaustion j)
    (hcover : K ⊆ ⋃ i, (extChartAt (𝓡 3) (q i)).symm '' cvD i)
    (d : ℕ) (p : G.f9.carrier) {r R : ℝ}
    (hr : 0 < r) (adr : 2 * r < R)
    (hball : closure (G.adP.ball p R) ⊆ K) :
    ∃ s : ℕ → ℝ, ∃ hs : ∀ k, s k ∈ Icc (-T) 0,
      (∀ k : ℕ, -(1 / ((k : ℝ) + 1)) < s k) ∧
      (∀ k, a k + s k / Q k ∈ (S.flow (nu k)).interval ∧
        cIf
          (S.flow (nu k)) epsilon aQJ (4 * Q k)
          (a k + s k / Q k)) ∧
      (∀ k i m, m ≤ d → ∀ z ∈ cvD i,
        ‖iteratedFDeriv ℝ m (((P k).metric (s k)).c7 (psi i)) z -
          iteratedFDeriv ℝ m (((P k).metric 0).c7 (psi i)) z‖ <
            1 / ((k : ℝ) + 1)) ∧
      (∀ k (x : Y), x.val ∈ K →
        |((P k).connection (s k)).aF x -
          ((P k).connection 0).aF x| < 1 / ((k : ℝ) + 1)) ∧
      let f := fun k (x : G.f9.carrier) =>
        (E k).embedding.forward (s k) (hs k) (b k x)
      let h : ∀ k, RiemannianMetric 3
          ((S.flow (nu k)).slice (a k + s k / Q k)).carrier := fun k => M13.ado
        ((S.flow (nu k)).metric (a k + s k / Q k)) (Q k) (S.aez (nu k))
      (∀ i m, m ≤ d → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m
          ((h k).c7 (f k ∘ (extChartAt (𝓡 3) (q i)).symm)))
        (iteratedFDeriv ℝ m
          (G.adP.c7 (extChartAt (𝓡 3) (q i)).symm))
        atTop (cvD i)) ∧
      TendstoUniformlyOn
        (fun k x => (S.flow (nu k)).scalar
          ((E k).embedding.aaF (s k) (hs k) (b k x)) / Q k)
        D.aF atTop K ∧
      (∀ᶠ k in atTop, ∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3)
          G.f9.carrier
          ((S.flow (nu k)).slice (a k + s k / Q k)).carrier ∞,
        e.source = G.exhaustion j ∧
        (e : G.f9.carrier →
          ((S.flow (nu k)).slice (a k + s k / Q k)).carrier) = f k ∧
        e.target = f k '' G.exhaustion j ∧
        (h k).ball (f k p) r ⊆ f k '' G.adP.ball p (2 * r)) := by
  classical
  let V := EuclideanSpace ℝ (Fin 3)
  let : NormedAddCommGroup (V →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let KY : Set Y := (Subtype.val : Y → G.f9.carrier) ⁻¹' K
  have hKY : IsCompact KY :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK
      (fun x hx => ⟨⟨x, dnV hx⟩, rfl⟩)
  have hchoose (k : ℕ) := yRK
    (S.flow (nu k)) ((S.flow (nu k)).aXf (a k) |>.mp
      ⟨(S.base (nu k)).2⟩) (S.base (nu k)).2 (hdense k)
    (S.aez (nu k)) hT (P k) U cvD hU aHh hKU psi aad
    KY hKY d (show 0 < 1 / ((k : ℝ) + 1) by positivity)
  choose s hs jzM hsI adX dOP dEj using hchoose
  let f := fun k (x : G.f9.carrier) =>
    (E k).embedding.forward (s k) (hs k) (b k x)
  let h : ∀ k, RiemannianMetric 3
      ((S.flow (nu k)).slice (a k + s k / Q k)).carrier := fun k => M13.ado
    ((S.flow (nu k)).metric (a k + s k / Q k)) (Q k) (S.aez (nu k))
  have hmaps (k : ℕ) (hk : j ≤ k + N) :=
    yRP S G j N k hk hT (E k)
      (P k) (himage k) (hP k) (s k) (hs k)
  have hdelta : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1g (i : ι) (m : ℕ) (hm : m ≤ d) : TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (((P k).metric (s k)).c7 (psi i)))
      (iteratedFDeriv ℝ m
        (G.adP.c7 (extChartAt (𝓡 3) (q i)).symm))
      atTop (cvD i) := by
    have hzero := G.mfj j N
      (fun k => (P k).metric 0) yP (q i) (U i) (hU i) (cvC i)
      (psi i) (aad i) (dek i) m (cvD i) (aHh i) (hKU i)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro eta jh
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hzero (eta / 2) (by positivity),
      hdelta.eventually (Iio_mem_nhds (show 0 < eta / 2 by positivity))]
      with k hk hdk z hz
    have hd : dist
        (iteratedFDeriv ℝ m (((P k).metric 0).c7 (psi i)) z)
        (iteratedFDeriv ℝ m (((P k).metric (s k)).c7 (psi i)) z)
        < eta / 2 := by
      have he := (dOP k i m hm z hz).trans hdk
      simpa only [dist_eq_norm, norm_sub_rev] using he
    have ht := dist_triangle
      (iteratedFDeriv ℝ m
        (G.adP.c7 (extChartAt (𝓡 3) (q i)).symm) z)
      (iteratedFDeriv ℝ m (((P k).metric 0).c7 (psi i)) z)
      (iteratedFDeriv ℝ m (((P k).metric (s k)).c7 (psi i)) z)
    have hz0 := hk z hz
    linarith
  have qO (i : ι) (m : ℕ) (hm : m ≤ d) : TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        ((h k).c7 (f k ∘ (extChartAt (𝓡 3) (q i)).symm)))
      (iteratedFDeriv ℝ m
        (G.adP.c7 (extChartAt (𝓡 3) (q i)).symm))
      atTop (cvD i) := by
    apply (h1g i m hm).congr
    filter_upwards [eventually_ge_atTop j] with k hk
    obtain ⟨e, hes, hef, _, d7, _⟩ := hmaps k (by omega)
    change (e : G.f9.carrier → _) = f k at hef
    change ∀ (x : Y) (v w : TangentSpace (𝓡 3) x),
      ((P k).metric (s k)).inner x v w = (h k).inner (e x.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => e y.val) x v)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => e y.val) x w) at d7
    let F : Y → ((S.flow (nu k)).slice (a k + s k / Q k)).carrier :=
      fun y => e y.val
    have hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F := by
      intro y
      have hys : y.val ∈ e.source := hes.symm ▸ y.property
      exact ((e.contMDiffOn y.val hys).contMDiffAt (e.open_source.mem_nhds hys)).comp y
        (contMDiff_subtype_val (U := Y) (n := ∞) y)
    have heq : EqOn (((P k).metric (s k)).c7 (psi i))
        ((h k).c7 (f k ∘ (extChartAt (𝓡 3) (q i)).symm)) (U i) := by
      intro z hz
      have lTb := (aad i z hz).contMDiffAt ((hU i).mem_nhds hz)
      have iJ : F ∘ psi i =ᶠ[𝓝 z] f k ∘ (extChartAt (𝓡 3) (q i)).symm := by
        filter_upwards [(hU i).mem_nhds hz] with y hy
        change e (psi i y).val = f k ((extChartAt (𝓡 3) (q i)).symm y)
        rw [dek i y hy, hef]
      have hd := (mfderiv_comp z ((hF (psi i z)).mdifferentiableAt (by simp))
        (lTb.mdifferentiableAt (by simp))).symm.trans iJ.mfderiv_eq
      ext v w
      change ((P k).metric (s k)).inner (psi i z)
        (mfderiv (𝓡 3) (𝓡 3) (psi i) z v)
        (mfderiv (𝓡 3) (𝓡 3) (psi i) z w) = _
      rw [d7]
      have hp := iJ.self_of_nhds
      change e (psi i z).val = f k ((extChartAt (𝓡 3) (q i)).symm z) at hp
      erw [congrArg (fun L => L v) hd, congrArg (fun L => L w) hd, hp]
      rfl
    intro z hz
    have iJ : ((P k).metric (s k)).c7 (psi i) =ᶠ[𝓝 z]
        (h k).c7 (f k ∘ (extChartAt (𝓡 3) (q i)).symm) := by
      filter_upwards [(hU i).mem_nhds (hKU i hz)] with y hy
      exact heq hy
    exact (iJ.iteratedFDeriv ℝ m).self_of_nhds
  have yRQ (k : ℕ) (hk : j ≤ k + N) (x : Y) :
      ((P k).connection 0).aF x =
        (S.flow (nu k)).scalar ⟨a k, b k x.val⟩ / Q k := by
    let F : Y → (deo S (nu k)).carrier :=
      fun y => G.embedding (k + N) y.val
    have hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F := by
      intro y
      exact ((Poincare.auM (𝓡 3) Y y).comp (𝓡 3)
        (deo S (nu k)).carrier
        (G.aRj (k + N)
          ⟨y.val, G.auQ hk y.property⟩)).contMDiffAt
    have yA := ((P k).connection 0).av9
      (ba7 S (nu k)).abj isOpen_univ hF.contMDiffOn
      (fun y _ v w => yP k y v w) (mem_univ x)
    exact yA.trans (mg0 S (nu k) _ (F x))
  have hscalar : TendstoUniformlyOn
      (fun k x => (S.flow (nu k)).scalar
        ((E k).embedding.aaF (s k) (hs k) (b k x)) / Q k)
      D.aF atTop K := by
    have yRR := p9Z S G D K hK
    have hshift : TendstoUniformlyOn
        (fun k x => (S.flow (nu k)).scalar ⟨a k, b k x⟩ / Q k)
        D.aF atTop K :=
      fun L hL => (tendsto_add_atTop_nat N).eventually (yRR L hL)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro eta jh
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hshift (eta / 2) (by positivity),
      hdelta.eventually (Iio_mem_nhds (show 0 < eta / 2 by positivity)),
      eventually_ge_atTop j] with k hk hdk hjk x hx
    let y : Y := ⟨x, dnV hx⟩
    obtain ⟨_, _, _, _, _, yA⟩ := hmaps k (by omega)
    have hdiff : |(S.flow (nu k)).scalar
        ((E k).embedding.aaF (s k) (hs k) (b k x)) / Q k -
        (S.flow (nu k)).scalar ⟨a k, b k x⟩ / Q k| < 1 / ((k : ℝ) + 1) := by
      rw [← yA y, ← yRQ k (by omega) y]
      exact dEj k y hx
    have hd : dist ((S.flow (nu k)).scalar ⟨a k, b k x⟩ / Q k)
        ((S.flow (nu k)).scalar
          ((E k).embedding.aaF (s k) (hs k) (b k x)) / Q k) < eta / 2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hdiff.trans hdk
    have ht := dist_triangle (D.aF x)
      ((S.flow (nu k)).scalar ⟨a k, b k x⟩ / Q k)
      ((S.flow (nu k)).scalar
        ((E k).embedding.aaF (s k) (hs k) (b k x)) / Q k)
    have hx0 := hk x hx
    linarith
  have acM (i : ι) : ∀ᶠ k in atTop, ∀ z ∈ cvD i, ∀ v : V,
      (1 / 4 : ℝ) * G.adP.c7
          (extChartAt (𝓡 3) (q i)).symm z v v ≤
        (h k).c7 (f k ∘ (extChartAt (𝓡 3) (q i)).symm) z v v ∧
      (h k).c7 (f k ∘ (extChartAt (𝓡 3) (q i)).symm) z v v ≤
        4 * G.adP.c7
          (extChartAt (𝓡 3) (q i)).symm z v v := by
    let c := extChartAt (𝓡 3) (q i)
    have hct : cvD i ⊆ c.target := (hKU i).trans (cvC i)
    have hc (z : V) (hz : z ∈ c.target) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm z :=
      (contMDiffOn_extChartAt_symm (q i)).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3) (q i)).mem_nhds hz)
    have hcont : ContinuousOn (G.adP.c7 c.symm) (cvD i) :=
      fun z hz => (G.adP.aii
        (hc z (hct hz))).continuousAt.continuousWithinAt
    have hpos : ∀ z ∈ cvD i, ∀ v : V, v ≠ 0 →
        0 < G.adP.c7 c.symm z v v := by
      intro z hz v hv
      have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm z).IsInvertible :=
        Poincare.Manifold.VectorField.b4g (hct hz)
      apply G.adP.pos
      intro hzero
      apply hv
      apply hi.injective
      rw [map_zero]
      exact hzero
    obtain ⟨alpha, aal, jG⟩ :=
      b4G (aHh i) hcont hpos
    have hcoeff : TendstoUniformlyOn
        (fun k => (h k).c7 (f k ∘ c.symm))
        (G.adP.c7 c.symm) atTop (cvD i) := by
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using!
        (ContinuousMultilinearMap.uniformContinuous_eval_const
          (0 : Fin 0 → V)).comp_tendstoUniformlyOn (qO i 0 (Nat.zero_le d))
    filter_upwards [(Metric.tendstoUniformlyOn_iff
      (α := V →L[ℝ] V →L[ℝ] ℝ)).mp hcoeff ((3 / 4) * alpha) (by positivity)]
      with k hk z hz v
    have he := ContinuousLinearMap.idX
      (G.adP.c7 c.symm z)
      ((h k).c7 (f k ∘ c.symm) z) aal
      (show (0 : ℝ) < 3 by norm_num) (jG z hz)
      (by simpa only [show (3 : ℝ) / (1 + 3) = 3 / 4 by norm_num,
        dist_eq_norm, norm_sub_rev] using (hk z hz).le) v
    norm_num at he
    exact he
  refine ⟨s, hs, jzM, ?_, dOP, ?_, qO, hscalar, ?_⟩
  · intro k
    exact ⟨hsI k, adX k⟩
  · intro k x hx
    exact dEj k x hx
  · have hall := Filter.eventually_all.mpr acM
    filter_upwards [hall, eventually_ge_atTop j] with k hk hjk
    obtain ⟨e, hes, hef, het, _, _⟩ := hmaps k (by omega)
    change (e : G.f9.carrier → _) = f k at hef
    refine ⟨e, hes, hef, het, ?_⟩
    let eH := e.toOpenPartialHomeomorph
    have hsource : closure (G.adP.ball p R) ⊆ eH.source := by
      change closure (G.adP.ball p R) ⊆ e.source
      rw [hes]
      exact hball.trans dnV
    have hnorm : ∀ x ∈ closure (G.adP.ball p R), ∀ v : TangentSpace (𝓡 3) x,
        G.adP.cV x v ≤
          2 * (h k).cV (eH x) (mfderiv (𝓡 3) (𝓡 3) eH x v) := by
      intro x hx v
      obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.mp (hcover (hball hx))
      let c := extChartAt (𝓡 3) (q i)
      have hzt : z ∈ c.target := cvC i (hKU i hz)
      have hxc : x ∈ c.source := hzx ▸ c.map_target hzt
      have hcx : c x = z := by rw [← hzx]; exact c.right_inv hzt
      have hdiff : MDifferentiableAt (𝓡 3) (𝓡 3) (f k) x := by
        rw [← hef]
        exact ((e.contMDiffOn x (hsource hx)).contMDiffAt
          (e.open_source.mem_nhds (hsource hx))).mdifferentiableAt (by simp)
      have hrel := RiemannianMetric.jBb G.adP (h k)
        hxc hdiff (fun w => by rw [hcx]; exact hk i z hz w) v
      have zQ : G.adP.inner x v v ≤
          4 * (h k).inner (f k x) (mfderiv (𝓡 3) (𝓡 3) (f k) x v)
            (mfderiv (𝓡 3) (𝓡 3) (f k) x v) := by
        linarith [hrel.1]
      change G.adP.cV x v ≤
        2 * (h k).cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
      rw [hef]
      calc
        G.adP.cV x v ≤ Real.sqrt
            (4 * (h k).inner (f k x) (mfderiv (𝓡 3) (𝓡 3) (f k) x v)
              (mfderiv (𝓡 3) (𝓡 3) (f k) x v)) := Real.sqrt_le_sqrt zQ
        _ = 2 * (h k).cV (f k x) (mfderiv (𝓡 3) (𝓡 3) (f k) x v) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
          norm_num [RiemannianMetric.cV]
    have hdiff : eH.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨e.contMDiffOn.mdifferentiableOn (by simp),
        e.symm.contMDiffOn.mdifferentiableOn (by simp)⟩
    have yQ := G.adP.cGW (h k) eH hdiff hsource hnorm
    have w7 := G.adP.dcr
      (h k) eH p (by linarith : 0 < R) (by norm_num : (0 : ℝ) < 2) adr
      (hK.of_isClosed_subset isClosed_closure hball) hsource
      (fun y hy => ((e.symm.contMDiffOn y hy).contMDiffAt
        (e.open_target.mem_nhds hy)).of_le (by simp)) yQ
    change (h k).ball (e p) r ⊆ e '' G.adP.ball p (2 * r) at w7
    simpa only [hef] using w7
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
def mff : Prop :=
  ∃ fpC : ℝ, 0 < fpC ∧
    ∀ (S : aew.{u}) (epsilon C kappa r₀ mu : ℝ),
      epsilon ≤ fpC →
      bf6 S epsilon C kappa r₀ mu →
      bDu S →
      ∃ phi : ℕ → ℕ, ∃ jw : StrictMono phi,
        Nonempty (eWV
          (bGt S phi jw) kappa r₀)
theorem yLi
    (P : b6R.{u})
    (bPi : deh.{0, 0})
    (bJI : cTX.{0})
    (bFE : c3z.{0, 0, 0, 0, 0})
    (tO : mff.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      mfd.{u} l8 := by
  obtain ⟨fnW, iDB, mgU, hbound⟩ :=
    p9B P
  obtain ⟨fpC, ySk, tO⟩ := tO
  refine ⟨min fnW fpC, lt_min iDB ySk,
    (min_le_left _ _).trans mgU, ?_⟩
  intro S epsilon C kappa r₀ mu hepsilon H
  have iDD := hbound S epsilon C kappa r₀ mu
    (hepsilon.trans (min_le_left _ _)) H
  obtain ⟨phi, jw, bww⟩ := tO S epsilon C kappa r₀ mu
    (hepsilon.trans (min_le_right _ _)) H iDD
  obtain ⟨bww⟩ := bww
  exact yM6
    (ySf P bPi bJI bFE
      (bGt S phi jw) (gLz H phi jw)
      (j0Q iDD phi jw) bww)
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem yRY
    (hC : kD.{u}) {S : aew.{u}}
    {epsilon aQJ kappa r₀ mu : ℝ}
    (H : bf6 S epsilon aQJ kappa r₀ mu)
    (hbound : bDu S) :
    ∃ G : bep (ba7 S)
        (bDz S) 1,
      G.f9.aio G.adP ∧
        ∀ A : ℝ, 0 < A → ∃ l : ℕ, ∀ᶠ k in atTop,
          (ba7 S (G.subsequence k)).ball
            (bDz S (G.subsequence k)) A ⊆
              G.embedding k '' G.exhaustion l := by
  classical
  have mg6 : p7B.{u} :=
    nF.u7T
  obtain ⟨sigma, oO, R, rho, N, hsize, hcovers, kq⟩ :=
    ySO mg6 hC H hbound
  let : ∀ k, Qt (deo S (sigma k)).carrier :=
    fun k => (deo S (sigma k)).aTE
      (ba7 S (sigma k))
  let cover := fun k j (hjk : j ≤ k) => Classical.choice (hcovers k j hjk)
  obtain ⟨G, hcomplete, aR7⟩ := yMi
    (fun k => ba7 S (sigma k))
    (fun k => bDz S (sigma k))
    (fun k => (ba7 S (sigma k)).abj)
    hsize cover (fun _ _ _ => rfl) kq
  exact ⟨G.reindex oO, hcomplete, aR7⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
  bY.aMS bY.aTa
  oz.cbE oz.dDq
theorem wbi
    (P : aXn.{u})
    {kappa D : ℝ} (aaS : 0 < kappa) (hD : 0 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : awl kappa,
      Qf (univ : Set K.carrier.carrier) →
      au4 (K.flow.flow.metric 0) univ ≤ D →
      ∀ x : K.carrier.carrier, ∀ v w : Qd (𝓡 3) x,
        Qp ℝ ![v, w] →
        c < (K.flow.flow.connection 0).oH x v w := by
  classical
  by_contra h
  push Not at h
  have hbad (k : ℕ) := h (1 / ((k : ℝ) + 1)) (by positivity)
  choose K hcompact hdiam x v w hind aKA using hbad
  let S : ami kappa := ⟨aaS, K⟩
  obtain ⟨L⟩ := P.cSn ⟨kappa, aaS, S⟩
  have abE := L.cmU.wbh hD hcompact hdiam
  let : CompactSpace L.convergence.limit.carrier.carrier := ⟨abE⟩
  have mo : (L.convergence.limit.flow.flow.connection 0).bR0 :=
    pca
      ((L.convergence.limit.flow.ulift : oz 3
        (ULift.{u} L.convergence.limit.carrier.carrier)).gC7
          P.dDf isCompact_univ 0 le_rfl)
  obtain ⟨c, hc, cQc⟩ :=
    L.cmU.pb6
      mo (show 0 < D + 1 by linarith)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
  obtain ⟨k, hk, bV5⟩ := (cQc.and
    (L.convergence.ahP.tendsto_atTop.eventually
      (eventually_ge_atTop n))).exists
  have hnk : (n : ℝ) ≤ L.convergence.subsequence k := by exact_mod_cast bV5
  have cQ : 1 / ((L.convergence.subsequence k : ℝ) + 1) < c :=
    (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn
  have hball : x (L.convergence.subsequence k) ∈
      ((S.term (L.convergence.subsequence k)).flow.flow.metric 0).ball
        (S.term (L.convergence.subsequence k)).base (D + 1) :=
    jKO _ (hcompact _)
      ((hdiam _).trans_lt (by linarith)) _ _
  have abo := hk (x (L.convergence.subsequence k)) hball
    (v (L.convergence.subsequence k)) (w (L.convergence.subsequence k))
    (hind (L.convergence.subsequence k))
  exact (not_lt_of_ge (aKA (L.convergence.subsequence k))) (cQ.trans abo)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem wfe
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    (N : d9 (G.limit.flow.flow.metric 0))
    (hN : Qf (closure N.carrier)) (cQ : N.epsilon < 1 / 200) :
    ∀ᶠ k in atTop,
      ∃ B : d9 ((S.term (G.subsequence k)).flow.flow.metric 0),
        B.epsilon = N.epsilon ∧
        B.center = ((e k).toFun (0, N.center)).2 ∧
        B.connection = (S.term (G.subsequence k)).flow.flow.connection 0 ∧
        B.scale = (((S.term (G.subsequence k)).flow.flow.connection 0).aF
          ((e k).toFun (0, N.center)).2) ^ (-1 / 2 : ℝ) ∧
        B.cO = G.aWz e N N.epsilon k ∧
        B.dD = (G.aWz e N N.epsilon k).symm ∧
        B.lK = (fun x => ((e k).toFun (0, x)).2) '' N.lK ∧
        B.carrier = (fun x => ((e k).toFun (0, x)).2) '' N.carrier ∧
        ∀ a b : ℝ, B.region a b = (fun x => ((e k).toFun (0, x)).2) '' N.region a b := by
  obtain ⟨k₀, hk₀⟩ := G.aoZ hN
  filter_upwards [hconv.inP nT N hN cQ,
    hconv.wfa nT N hN,
    eventually_ge_atTop k₀] with k lZ aae hk
  have hsource := aae.1
  have hR := aae.2
  have agz : N.carrier ⊆ G.exhaustion k :=
    subset_closure.trans (hk₀.trans (G.auQ hk))
  let B := G.dcs e N N.epsilon_pos N.aiJ k hsource hR lZ
  refine ⟨B, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact G.lEq e N N.epsilon_pos N.aiJ k
      hsource hR lZ
  · exact G.inL e N N.epsilon_pos N.aiJ k
      hsource hR lZ rfl agz
  · intro a b
    exact G.lEs e N N.epsilon_pos N.aiJ k
      hsource hR lZ rfl agz a b
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aFe
variable {kappa : ℝ} {S : ami kappa}
  (G : aFe S)
  (e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j))
theorem we7
    (N : d9 (G.limit.flow.flow.metric 0)) (hcenter : N.center = G.limit.base)
    (k : ℕ)
    (hbase : (e k).toFun (0, G.limit.base) = (0, (S.term (G.subsequence k)).base))
    (hsource : (G.aWz e N N.epsilon k).source = N.acG)
    (lZ : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun u => oP ((S.term (G.subsequence k)).flow.flow.metric u)
        (G.aWz e N N.epsilon k))) :
    ∃ Nk : amh (S.term (G.subsequence k)).flow 0 N.epsilon,
      Nk.center = (S.term (G.subsequence k)).base ∧
      Nk.duration = 1 ∧ Nk.adU.scale = 1 ∧
      Nk.adU.cO = G.aWz e N N.epsilon k ∧
      Nk.adU.carrier = (G.aWz e N N.epsilon k).target := by
  have fj2 := (S.term (G.subsequence k)).bC9
  have hb : ((e k).toFun (0, N.center)).2 = (S.term (G.subsequence k)).base := by
    rw [hcenter, hbase]
  have lFi : ((S.term (G.subsequence k)).flow.flow.connection 0).aF
      ((e k).toFun (0, N.center)).2 = 1 := by
    rw [hb, fj2]
  have hR : 0 < ((S.term (G.subsequence k)).flow.flow.connection 0).aF
      ((e k).toFun (0, N.center)).2 := by rw [lFi]; exact zero_lt_one
  have hzero : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  have ink : acF N.epsilon 0 (fun z v w =>
      ((S.term (G.subsequence k)).flow.flow.connection 0).aF
          ((e k).toFun (0, N.center)).2 *
        oP ((S.term (G.subsequence k)).flow.flow.metric 0)
          (G.aWz e N N.epsilon k) z v w) := by
    obtain ⟨hs, B, hB, hbound⟩ := lZ
    simpa only [lFi, one_mul] using
      (show acF N.epsilon 0
        (oP ((S.term (G.subsequence k)).flow.flow.metric 0)
          (G.aWz e N N.epsilon k)) from
        ⟨hs 0 hzero, B, hB, hbound 0 hzero⟩)
  let b9 := G.dcs e N N.epsilon_pos N.aiJ k hsource hR ink
  have hmap : b9.cO = G.aWz e N N.epsilon k := rfl
  let Nk : amh (S.term (G.subsequence k)).flow 0 N.epsilon := {
    agF := le_rfl
    center := (S.term (G.subsequence k)).base
    duration := 1
    cRJ := zero_lt_one
    d92 := by simpa only [one_mul] using fj2
    adU := b9
    bhz := hb
    aZU := rfl
    bPO := rfl
    aj0 := by
      simpa only [fj2, div_one, zero_add, one_mul, hmap] using lZ }
  refine ⟨Nk, rfl, rfl, ?_, rfl, rfl⟩
  change (((S.term (G.subsequence k)).flow.flow.connection 0).aF
    ((e k).toFun (0, N.center)).2) ^ (-1 / 2 : ℝ) = 1
  rw [lFi, Real.one_rpow]
end aFe
theorem bdZ.lEb
    {kappa : ℝ} {S : ami kappa}
    {G : aFe S} (yP : bdZ G)
    {epsilon : ℝ} (N : amh G.limit.flow 0 epsilon)
    (hcenter : N.center = G.limit.base) (cQ : epsilon < 1 / 200) :
    ∀ᶠ k in atTop,
      ∃ Nk : amh (S.term (G.subsequence k)).flow 0 epsilon,
        Nk.center = (S.term (G.subsequence k)).base ∧
        Nk.duration = 1 ∧ Nk.adU.scale = 1 := by
  obtain ⟨e, he, nT, hconv⟩ := yP.dTg
  have aC5 : (G.limit.flow.flow.connection 0).aF N.center = 1 := by
    rw [hcenter]
    exact G.limit.bC9
  have lZ : aiP N.adU.epsilon (Ioc (-1 : ℝ) 0)
      (fun u => oP (G.limit.flow.flow.metric u)
        N.adU.cO) := by
    rw [N.aZU]
    simpa only [aC5, div_one, zero_add, one_mul] using N.aj0
  have hcompact := N.adU.djY (G.limit.flow.complete 0 le_rfl)
  have aEn : N.adU.epsilon < 1 / 200 := by
    rw [N.aZU]
    exact cQ
  filter_upwards [hconv.we5 nT
      N.adU hcompact aEn lZ,
    G.gDk e N.adU hcompact]
    with k acg aM4
  obtain ⟨Nk, hc, hd, hs, _, _⟩ := G.we7 e
    N.adU (N.bhz.trans hcenter) k (he k).2 aM4.1 acg
  have akj : ∃ Nk : amh (S.term (G.subsequence k)).flow 0
      N.adU.epsilon,
      Nk.center = (S.term (G.subsequence k)).base ∧
      Nk.duration = 1 ∧ Nk.adU.scale = 1 := ⟨Nk, hc, hd, hs⟩
  rw [← N.aZU]
  exact akj
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl bY.bZx
  bY.bZy
theorem v97
    (P : a6Q.{u})
    (eaf : fSL)
    {kappa D : ℝ} (aaS : 0 < kappa) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qm M] [Qr M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
        (K : oz 3 M)
        (aWA : RiemannianMetric.aHG (K.flow.metric 0)),
        ¬ Qf (univ : Set M) →
        aBl K.flow kappa →
        (K.flow.connection 0).aF aWA.center = 1 →
        ∀ x ∈ (K.flow.metric 0).ball aWA.center D,
        ∀ v w : Qd (𝓡 3) x, Qp ℝ ![v, w] →
          c < (K.flow.connection 0).oH x v w := by
  obtain ⟨c, hc, hbound⟩ := v93
    P eaf aaS hD
  refine ⟨c, hc, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K aWA amp aUG aiA x hx v w hvw
  let : Qs M := ⟨amp⟩
  let B := K.toSmallBased aWA.center aaS aUG aiA
  let e := Poincare.Manifold.buK (𝓡 3) M
  have hnc : Qs B.carrier.carrier :=
    e.toHomeomorph.isClosedEmbedding.noncompactSpace
  let eag := K.lDv aWA.center aaS aUG aiA aWA
  have hcenter : eag.center = B.base := rfl
  have hx' : e x ∈ (B.flow.flow.metric 0).ball B.base D := by
    change (K.flow.shrink.metric 0).edist (equivShrink M aWA.center) (equivShrink M x) < _
    rw [bY.cj6, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hx
  have hind : Qp ℝ
      ![mfderiv (𝓡 3) (𝓡 3) e x v, mfderiv (𝓡 3) (𝓡 3) e x w] := by
    let de := e.mfderivToContinuousLinearEquiv (by simp) x
    convert! hvw.map' de.toLinearMap (LinearMap.ker_eq_bot.mpr de.injective) using 1
    funext i
    fin_cases i <;> rfl
  have h := hbound B hnc ⟨eag, hcenter⟩ (e x) hx'
    (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) hind
  have hsec := Homothety.dkO
    (K.flow.metric 0) (B.flow.flow.metric 0) e 1 zero_lt_one
    (K.flow.gCX 0) (K.flow.connection 0) (B.flow.flow.connection 0) x v w
  simpa only [div_one] using h.trans_eq hsec
theorem v98
    (P : a6Q.{u})
    (eaf : fSL)
    {D : ℝ} (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qm M] [Qr M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
        (K : oz 3 M)
        (aWA : RiemannianMetric.aHG (K.flow.metric 0)),
        ¬ Qf (univ : Set M) →
        ∀ x ∈ (K.flow.metric 0).ball aWA.center
          (D * (K.flow.connection 0).aF aWA.center ^ (-1 / 2 : ℝ)),
        ∀ v w : Qd (𝓡 3) x, Qp ℝ ![v, w] →
          c * (K.flow.connection 0).aF aWA.center <
            (K.flow.connection 0).oH x v w := by
  obtain ⟨kappa, aaS, aUG⟩ := P.boU
  obtain ⟨c, hc, hbound⟩ := v97
    P eaf aaS hD
  refine ⟨c, hc, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K aWA amp x hx v w hvw
  let L : oz 3 M := {
    K with
    kappa := kappa
    aqS := aaS
    asd := aUG K (K.dDh amp)
  }
  obtain ⟨A⟩ := P.normalization M L aWA.center 0 le_rfl
  have jg : A.scale = (K.flow.connection 0).aF aWA.center := A.baS
  have hR : 0 < (K.flow.connection 0).aF aWA.center := jg ▸ A.iO
  have htarget : aBl A.target.flow kappa := by
    have hk : A.target.kappa = kappa := A.dTi
    rw [← hk]
    exact A.target.asd
  let eag := A.lDw aWA
  have aiA : (A.target.flow.connection 0).aF eag.center = 1 :=
    A.bk0
  have hx' : x ∈ (A.target.flow.metric 0).ball eag.center D := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt
      ((A.target.flow.metric 0).edist_ne_top eag.center x)).mpr
    rw [show eag.center = aWA.center from rfl, A.toReal_edist_zero, jg]
    have yT : 0 < Real.sqrt ((K.flow.connection 0).aF aWA.center) :=
      Real.sqrt_pos.mpr hR
    have aoK : (K.flow.connection 0).aF aWA.center ^ (-1 / 2 : ℝ) =
        (Real.sqrt ((K.flow.connection 0).aF aWA.center))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg hR.le, ← Real.sqrt_eq_rpow]
    have gC0 := (ENNReal.lt_ofReal_iff_toReal_lt
      ((K.flow.metric 0).edist_ne_top aWA.center x)).mp hx
    rw [aoK] at gC0
    change Real.sqrt ((K.flow.connection 0).aF aWA.center) *
      ((K.flow.metric 0).edist aWA.center x).toReal < D
    calc
      _ < Real.sqrt ((K.flow.connection 0).aF aWA.center) *
          (D * (Real.sqrt ((K.flow.connection 0).aF aWA.center))⁻¹) :=
        mul_lt_mul_of_pos_left gC0 yT
      _ = D := by field_simp
  have h := hbound A.target eag amp htarget aiA x hx' v w hvw
  have d7 : ame (L.flow.metric 0) (A.target.flow.metric 0)
      (Diffeomorph.refl (𝓡 3) M ∞) A.scale := by
    intro z a b
    simpa [Diffeomorph.coe_refl, mfderiv_id] using A.ahN 0 z a b
  have hsec := Homothety.dkO
    (L.flow.metric 0) (A.target.flow.metric 0) (Diffeomorph.refl (𝓡 3) M ∞)
    A.scale A.iO d7 (L.flow.connection 0) (A.target.flow.connection 0) x v w
  have hsec' : (A.target.flow.connection 0).oH x v w =
      (L.flow.connection 0).oH x v w / A.scale := by
    simpa [Diffeomorph.coe_refl, mfderiv_id] using hsec
  simpa only [L, jg] using (lt_div_iff₀ A.iO).mp (h.trans_eq hsec')
theorem v9m
    (P : a6Q.{u})
    (eaf : fSL)
    {D : ℝ} (hD : 1 < D) :
    ∃ D₁ : ℝ, 1 < D₁ ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qm M] [Qr M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
        (K : oz 3 M)
        (aWA : RiemannianMetric.aHG (K.flow.metric 0)),
        ¬ Qf (univ : Set M) →
        ∀ x ∈ (K.flow.metric 0).ball aWA.center
          (D * (K.flow.connection 0).aF aWA.center ^ (-1 / 2 : ℝ)),
        ∀ v w : Qd (𝓡 3) x, Qp ℝ ![v, w] →
          D₁⁻¹ * (K.flow.connection 0).aF aWA.center <
            (K.flow.connection 0).oH x v w := by
  obtain ⟨c, hc, hbound⟩ := v98
    P eaf (zero_lt_one.trans hD)
  let D₁ := 2 + c⁻¹
  have hD₁ : 1 < D₁ := by
    have := inv_pos.mpr hc
    dsimp [D₁]
    linarith
  have jG : D₁⁻¹ ≤ c := inv_le_of_inv_le₀ hc (by dsimp [D₁]; linarith)
  refine ⟨D₁, hD₁, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K aWA amp x hx v w hvw
  obtain ⟨A⟩ := P.normalization M K aWA.center 0 le_rfl
  have hR : 0 < (K.flow.connection 0).aF aWA.center := A.baS ▸ A.iO
  exact (mul_le_mul_of_nonneg_right jG hR.le).trans_lt
    (hbound K aWA amp x hx v w hvw)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem v9k
    (P : a6Q.{u})
    {epsilon : ℝ} (hε : 0 < epsilon) (au7 : epsilon < 1 / 4)
    (lDs : epsilon ≤ buV) :
    ∃ D : ℝ, 1 < D ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qm M] [Qr M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
        (K : oz 3 M)
        (_hnoncompact : ¬ Qf (univ : Set M))
        (S : RiemannianMetric.aHG (K.flow.metric 0)) (x : M),
        x ∉ (K.flow.metric 0).ball S.center
          (D * (K.flow.connection 0).aF S.center ^ (-1 / 2 : ℝ)) →
        ∃ N : amh K 0 epsilon, N.center = x := by
  obtain ⟨L, hL, hlocal⟩ := wal P hε au7
  obtain ⟨D₀, hD₀, aDB⟩ := wao P hL.le
  refine ⟨D₀ + 2, by linarith, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K amp S x hx
  let : Qs M := not_compactSpace_iff.mp fun hcompact =>
    amp (isCompact_univ_iff.mpr hcompact)
  let R : M → ℝ := (K.flow.connection 0).aF
  have hR (y : M) : 0 < R y := by
    obtain ⟨A⟩ := P.normalization M K y 0 le_rfl
    change 0 < (K.flow.connection 0).aF y
    exact A.baS ▸ A.iO
  have hroot (y : M) : 0 < Real.sqrt (R y) := Real.sqrt_pos.mpr (hR y)
  let r : ℝ := D₀ / Real.sqrt (R S.center)
  have hr : 0 < r := div_pos hD₀ (hroot S.center)
  let U : Set M := {y | r < ((K.flow.metric 0).edist S.center y).toReal}
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp
    (S.wap hr.le)
  let G : Set U := {y | ∃ N : amh K 0 epsilon, N.center = y.val}
  let O : U → U → Prop := fun a b =>
    Real.sqrt (R b.val) * ((K.flow.metric 0).edist a.val b.val).toReal < 1 ∧
      R b.val < 4 * R a.val
  have bFH : Qi (fun y : U => R y.val) :=
    (K.flow.connection 0).ayr.comp continuous_subtype_val
  have jKE (a : U) :
      Qi (fun b : U => ((K.flow.metric 0).edist a.val b.val).toReal) :=
    ((K.flow.metric 0).aSv a.val).comp continuous_subtype_val
  have hrow (a : U) : IsOpen {b | O a b} :=
    (isOpen_lt ((Real.continuous_sqrt.comp bFH).mul (jKE a)) continuous_const).inter
      (isOpen_lt bFH continuous_const)
  have aPw (b : U) : IsOpen {a | O a b} := by
    have hd : Qi (fun a : U => ((K.flow.metric 0).edist a.val b.val).toReal) := by
      simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using jKE b
    exact (isOpen_lt (continuous_const.mul hd) continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul bFH))
  have hrefl (a : U) : O a a := by
    constructor
    · simp [RiemannianMetric.edist, Manifold.riemannianEDist_self]
    · have := hR a.val
      dsimp [R] at *
      linarith
  obtain ⟨z, hz, N, hN⟩ := K.wak P S.center
    (S.eSk K) hε au7 r
  have hG : G.Nonempty := ⟨⟨z, hz⟩, N, hN⟩
  have a85 : ∀ a ∈ G, ∀ b, O a b → b ∈ G := by
    rintro a ⟨N, hN⟩ b ⟨iJ, hratio⟩
    have hcenter : N.adU.center = a.val := N.bhz.trans hN
    have jg : Real.sqrt (R b.val) * N.adU.scale ≤ 2 := by
      rw [N.adU.aye,
        N.adU.jBM (K.flow.connection 0), hcenter]
      change Real.sqrt (R b.val) * R a.val ^ (-1 / 2 : ℝ) ≤ 2
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (hR a.val).le, ← Real.sqrt_eq_rpow,
        ← div_eq_mul_inv, div_le_iff₀ (hroot a.val)]
      have hs := Real.sqrt_le_sqrt hratio.le
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num)] at hs
      norm_num at hs
      exact hs
    have hd : D₀ < Real.sqrt (R S.center) *
        ((K.flow.metric 0).edist b.val S.center).toReal := by
      have hb : r < ((K.flow.metric 0).edist S.center b.val).toReal := b.property
      have hh := (div_lt_iff₀ (hroot S.center)).mp hb
      simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm, mul_comm] using hh
    have acH := aDB K S.center b.val (K.dDh amp) hd
    apply hlocal K amp S N.adU b.val
      (N.aZU.trans_le lDs)
    · simpa only [hcenter] using iJ.le
    · exact jg
    · simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using acH
  have kL := pcf.waq G hG O hrow aPw hrefl a85
  have hxU : x ∈ U := by
    have ckh : R S.center ^ (-1 / 2 : ℝ) = (Real.sqrt (R S.center))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (hR S.center).le, ← Real.sqrt_eq_rpow]
    have hd : (D₀ + 2) / Real.sqrt (R S.center) ≤
        ((K.flow.metric 0).edist S.center x).toReal := by
      apply le_of_not_gt
      intro hlt
      apply hx
      apply (ENNReal.lt_ofReal_iff_toReal_lt
        ((K.flow.metric 0).edist_ne_top S.center x)).mpr
      change ((K.flow.metric 0).edist S.center x).toReal <
        (D₀ + 2) * R S.center ^ (-1 / 2 : ℝ)
      rwa [ckh, ← div_eq_mul_inv]
    exact (div_lt_div_of_pos_right (by linarith : D₀ < D₀ + 2)
      (hroot S.center)).trans_le hd
  have hxG : (⟨x, hxU⟩ : U) ∈ G := by rw [kL]; trivial
  exact hxG
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT
local instance ae6A :
    Qc (Qa ℝ (Fin 3)) e8 :=
  RiemannianMetric.aAN (n := 2) (M := aZ)
local instance ae6B : Qe (𝓡 3) ∞ e8 :=
  RiemannianMetric.aKB (n := 2) (M := aZ)
theorem jLg (z : e8)
    (v w : aiK z) :
    aHr.inner (aLm z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) aLm z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) aLm z w) =
      (ac3 (ady 2) 2 (by norm_num)).inner z.1 v.1 w.1 +
        v.2 * w.2 := by
  rw [d73, a0l]
  simp only [ada, sub_zero, mul_one, buU,
    RiemannianMetric.a8E]
theorem pe8 (D : aO aHr)
    (z : e8) : D.aF z = 1 := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  let gS := ady 2
  let DS := gS.abj
  have hS : DS.aF z.1 = 2 := by
    have h := DS.e9d z.1 1
      (kIg DS z.1)
    norm_num at h
    exact h
  have ad7 := RiemannianMetric.d34
    (ac3 gS 2 (by norm_num)) aHr
    (asA gS DS 2 (by norm_num)) D
    aLm jLg z
  change D.aF z = _ at ad7
  rw [ad7, bnW, hS]
  norm_num
theorem wgO (D : aO aHr) :
    RiemannianMetric.aJ6 D (Prod.snd ∘ aLm.symm) ∧
      RiemannianMetric.aIC D (Prod.snd ∘ aLm.symm) := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  exact RiemannianMetric.jji
    (ac3 (ady 2) 2 (by norm_num)) aHr D
    aLm jLg
theorem wgP (D : aO aHr)
    (z : e8) (v w : Qd (𝓡 3) z) :
    D.e4 z v w = (1 / 2 : ℝ) *
      (aHr.inner z v w -
        mvfderiv (𝓡 3) (Prod.snd ∘ aLm.symm) z v *
          mvfderiv (𝓡 3) (Prod.snd ∘ aLm.symm) z w) := by
  obtain ⟨hu, hz⟩ := wgO D
  have hr : Qn (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (Prod.snd ∘ aLm.symm) :=
    contMDiff_snd.comp aLm.symm.contMDiff
  simpa only [pe8] using
    D.lmD D.bRZ
      hr hu hz z v w
theorem pe9 (z : e8)
    (v : aiK z) :
    mvfderiv (𝓡 3) (Prod.snd ∘ aLm.symm)
      (aLm z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) aLm z v) = v.2 := by
  let e := aLm
  let r : e8 → ℝ := Prod.snd ∘ e.symm
  have hr : Qn (𝓡 3) 𝓘(ℝ, ℝ) ∞ r := contMDiff_snd.comp e.symm.contMDiff
  have heq : r ∘ e = Prod.snd := by
    funext x
    simp [r]
  have h := mfderiv_comp_apply z (hr.mdifferentiable (by simp) _)
    (e.contMDiff.mdifferentiable (by simp) _) v
  rw [heq, mfderiv_snd] at h
  exact h.symm
theorem wgQ (D : aO aHr)
    (z : e8) (v w : aiK z) :
    D.e4 (aLm z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) aLm z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) aLm z w) =
      (ady 2).inner z.1 v.1 w.1 := by
  rw [wgP, jLg,
    pe9, pe9,
    a0l]
  ring
def evl (q : aZ)
    (p : n6) : e8 :=
  aLm
    ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2)
theorem pe6 (q : aZ) :
    Qn 𝓘(ℝ, n6) (𝓡 3) ∞
      (evl q) := by
  have hc : Qn (𝓡 2) (𝓡 2) ∞
      (chartAt (Qa ℝ (Fin 2)) q).symm := by
    rw [← contMDiffOn_univ]
    simpa only [bfL] using
      (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := q))
  let L₁ := ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ
  let L₂ := ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ
  exact aLm.contMDiff.comp
    ((hc.comp L₁.contMDiff).prodMk L₂.contMDiff)
theorem jLh (q : aZ)
    (p v : n6) :
    mfderiv 𝓘(ℝ, n6) (𝓡 3)
      (evl q) p v =
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) aLm
      ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2)
      (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm p.1 v.1,
        v.2) := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  have hc : MDifferentiableAt (𝓡 2) (𝓡 2) c.symm p.1 := by
    apply ((contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := q)).contMDiffAt
      ?_).mdifferentiableAt (by simp)
    exact c.open_target.mem_nhds (by rw [bfL]; trivial)
  let L₁ := ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ
  let L₂ := ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ
  have h₁ := hc.comp p L₁.mdifferentiableAt
  have h₂ := L₂.mdifferentiableAt (x := p)
  have hh := mfderiv_comp p
    (aLm.contMDiff.mdifferentiable (by simp) _) (h₁.prodMk h₂)
  have hL₁ : mfderiv 𝓘(ℝ, n6) (𝓡 2) Prod.fst p = L₁ :=
    L₁.mfderiv_eq
  have hL₂ : mfderiv 𝓘(ℝ, n6) 𝓘(ℝ, ℝ) L₂ p = L₂ :=
    L₂.mfderiv_eq
  rw [mfderiv_prodMk h₁ h₂, mfderiv_comp p hc L₁.mdifferentiableAt, hL₁, hL₂] at hh
  exact congrArg (fun L => L v) hh
theorem wgL (q : aZ)
    (p v w : n6) :
    aHr.inner (evl q p)
      (mfderiv 𝓘(ℝ, n6) (𝓡 3)
        (evl q) p v)
      (mfderiv 𝓘(ℝ, n6) (𝓡 3)
        (evl q) p w) = bFQ p v w := by
  rw [jLh, jLh]
  change aHr.inner (aLm _) _ _ = _
  rw [jLg, a0l,
    cOo, ctI]
  ring
theorem wgN (D : aO aHr)
    (q : aZ) (p v w : n6) :
    D.e4 (evl q p)
      (mfderiv 𝓘(ℝ, n6) (𝓡 3)
        (evl q) p v)
      (mfderiv 𝓘(ℝ, n6) (𝓡 3)
        (evl q) p w) =
      (16 / (‖p.1‖ ^ 2 + 4) ^ 2) * ⟪v.1, w.1⟫_ℝ := by
  rw [jLh, jLh]
  change D.e4 (aLm _) _ _ = _
  rw [wgQ, cOo]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff
namespace PoincareMT
theorem vbm :
    let := RiemannianMetric.aAN (n := 2) (M := aZ)
    let := RiemannianMetric.aKB (n := 2) (M := aZ)
    ∀ (D : aO aHr) (z : e8)
      (v w : TangentSpace (𝓡 3) z),
      D.e4 z v w = (1 / 2 : ℝ) * (aHr.inner z v w -
        mvfderiv (𝓡 3) (Prod.snd ∘ aLm.symm) z v *
        mvfderiv (𝓡 3) (Prod.snd ∘ aLm.symm) z w) := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  dsimp only
  intro D z v w
  let g2 := ac3 (ady 2) 2 (by norm_num)
  have d7 (p : aZ × ℝ)
      (a b : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) p) :
      aHr.inner (aLm p)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) aLm p a)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) aLm p b) =
        g2.inner p.1 a.1 b.1 + a.2 * b.2 := by
    rw [d73]
    change 2 * (1 - 0) * (ady 2).inner p.1 a.1 b.1 + a.2 * b.2 =
      2 * (ady 2).inner p.1 a.1 b.1 + a.2 * b.2
    ring
  obtain ⟨hu, hz⟩ := RiemannianMetric.jji
    g2 aHr D aLm d7
  have h := D.lmD
    D.dBG
    (contMDiff_snd.comp aLm.symm.contMDiff) hu hz z v w
  rwa [oQA] at h
theorem vbn
    (x v w : Qa ℝ (Fin 3)) :
    dRm.e4 x v w = (1 / 2 : ℝ) *
      (jBJ.inner x v w -
        ((RiemannianMetric.alu 2).symm v).2 *
        ((RiemannianMetric.alu 2).symm w).2) := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (x := (0 : Qa ℝ (Fin 3)))
    (r := (1 : ℝ))).mpr zero_le_one
  let q : aZ := ⟨p, hp⟩
  let T := (RiemannianMetric.alu 2).symm
  let r : e8 → ℝ := Prod.snd ∘ aLm.symm
  have hr : Qn (𝓡 3) 𝓘(ℝ, ℝ) ∞ r :=
    contMDiff_snd.comp aLm.symm.contMDiff
  have hcomp : r ∘ fgL q = fun y => (T y).2 := by
    funext y
    simp [r, fgL, T]
  have ju (a : Qa ℝ (Fin 3)) :
      mvfderiv (𝓡 3) r (fgL q x)
        (mfderiv (𝓡 3) (𝓡 3) (fgL q) x a) = (T a).2 := by
    have hc := mfderiv_comp_apply x (hr.mdifferentiable (by simp) _)
      ((lmE q).mdifferentiable (by simp) _) a
    rw [hcomp, mfderiv_eq_fderiv, T.hasFDerivAt.snd.fderiv] at hc
    exact hc.symm
  have h := dRm.bgB
    aHr.abj isOpen_univ
    (lmE q).contMDiffOn
    (fun y _ a b => lmF q y a b)
    (mem_univ x) v w
  rw [vbm,
    ← lmF q] at h
  change _ = (1 / 2 : ℝ) * (_ - mvfderiv (𝓡 3) r _ _ * mvfderiv (𝓡 3) r _ _) at h
  rwa [ju, ju] at h
theorem vaU
    (v : Qa ℝ (Fin 3)) :
    dRm.e4 0 v v =
      ‖((RiemannianMetric.alu 2).symm v).1‖ ^ 2 := by
  rw [vbn]
  change (1 / 2 : ℝ) * (ctH 0 v v - _) = _
  simp only [ctH,
    RiemannianMetric.dkD, map_zero, ctI]
  norm_num [real_inner_self_eq_norm_sq]
  ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
theorem oSG :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∃ K : ℝ, 0 < K ∧
        ∀ (F : uO.{u}) (t epsilon : ℝ)
          (S : zS F t epsilon)
          (H : btv (C := F.slice t)
            (U := ak9 S) (J := bfO)
            (a7Y S) (zS.bqX S)),
          epsilon ≤ l8 → ∀ s ∈ Icc (-(1 / 2 : ℝ)) 0,
            ∀ x : ak9 S,
              (H.rescaling.flow.connection s).iQ x ≤ K := by
  obtain ⟨l8, aIk, ap3, K, hK, hbound⟩ :=
    vgb
  refine ⟨l8, aIk, ap3, K, hK, ?_⟩
  intro F t epsilon S H cQ s hs x
  have kF : epsilon < 1 / 2 :=
    lt_of_le_of_lt (cQ.trans ap3) (by norm_num)
  have hs' : s ∈ Ioc (-1 : ℝ) 0 := ⟨by linarith [hs.1], hs.2⟩
  let z := S.dD x.val
  have hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    S.aa3 x.val x.property
  have hpoint : aPR S z = x := by
    apply Subtype.ext
    exact oSH S x
  have hnorm := hbound epsilon s S.epsilon_pos cQ hs
    (oP (H.rescaling.flow.metric s) (aPR S))
    (zS.vf2 S H s hs') z hz
    (jCM S H kF s z.1 z.2)
    (vf3 S H kF s z.1 hz)
    (vf4 S H kF s z.1 hz)
  rw [vf5 S H kF s z.1 hz] at hnorm
  change (H.rescaling.flow.connection s).iQ (aPR S z) ≤ K
    at hnorm
  simpa only [hpoint] using hnorm
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem zS.vgj
    {F : uO.{u}} {t epsilon : ℝ}
    (S : zS F t epsilon)
    (H : btv (C := F.slice t)
      (U := ak9 S) (J := bfO)
      (a7Y S) (zS.bqX S))
    (hepsilon : epsilon < 1 / 2) {r : ℝ} (hr : r ≤ epsilon⁻¹ / 8) :
    ((zS.aRk S H).metric 0).ball
        (baF S) r =
      (Subtype.val : ak9 S → (F.slice t).carrier) ⁻¹'
        (F.metric t).ball S.center (S.scale * r) := by
  let N := bPt S hepsilon
  let g := ag0 (F.metric t) (ak9 S)
  let h := (zS.aRk S H).metric 0
  have hball : (F.metric t).ball S.center (S.scale * r) ⊆
      (ak9 S : Set (F.slice t).carrier) := by
    intro x hx
    have aao : S.scale * r ≤ N.scale * N.epsilon⁻¹ / 8 := by
      change S.scale * r ≤ S.scale * epsilon⁻¹ / 8
      nlinarith [mul_le_mul_of_nonneg_left hr S.iO.le]
    exact (N.fOC N.aay
      (hx.trans_le (ENNReal.ofReal_le_ofReal aao))).1
  have hq : 0 < S.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr S.iO)
  have hhom : ame g h (Diffeomorph.refl (𝓡 3) (ak9 S) ∞)
      (S.scale⁻¹ ^ 2) := by
    intro x v w
    simp only [Diffeomorph.coe_refl, mfderiv_id]
    exact zS.fOD S H x v w
  have abK := M13.homothety_ball_image g h
    (Diffeomorph.refl (𝓡 3) (ak9 S) ∞) (S.scale⁻¹ ^ 2) hq hhom
    (baF S) (S.scale * r)
  have aao : Real.sqrt (S.scale⁻¹ ^ 2) * (S.scale * r) = r := by
    rw [Real.sqrt_sq (inv_nonneg.mpr S.iO.le)]
    field_simp [S.iO.ne']
  rw [aao] at abK
  calc
    h.ball (baF S) r =
        g.ball (baF S) (S.scale * r) := by
      simpa using abK.symm
    _ = _ := fgC (F.metric t) (ak9 S)
      (baF S) hball
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.nF
local notation "E3" => EuclideanSpace ℝ (Fin 3)
variable {F : uO.{u}} {t epsilon : ℝ}
  (S : zS F t epsilon)
  (H : btv (C := F.slice t)
    (U := ak9 S) (J := bfO)
    (a7Y S) (zS.bqX S))
theorem oS9
    (hepsilon : epsilon ≤ (1 / 200 : ℝ)) {R : ℝ} (hR : R < 1 / 8)
    (dQ : Qq (𝓡 3) (𝓡 3) E3 (ak9 S) ∞)
    (hsource : dQ.source = Metric.ball 0 R)
    (htarget : dQ.target =
      ((zS.aRk S H).metric 0).ball
        (baF S) R)
    {z : E3} (hz : z ∈ Metric.ball 0 R) :
    |(S.dD (dQ z).val).2| ≤ epsilon⁻¹ / 2 := by
  have kF : epsilon < 1 / 2 := hepsilon.trans_lt (by norm_num)
  let N := zS.dRz S H kF
  have hinv : (200 : ℝ) ≤ epsilon⁻¹ := by
    have hh := one_div_le_one_div_of_le S.epsilon_pos hepsilon
    norm_num at hh
    exact hh
  have aao : R ≤ epsilon⁻¹ / 8 := by linarith
  have hball : dQ z ∈
      ((zS.aRk S H).metric 0).ball
        (baF S) R := by
    rw [← htarget]
    exact dQ.toPartialEquiv.map_source (hsource.symm ▸ hz)
  have bkM : dQ z ∈
      ((zS.aRk S H).metric 0).ball
        N.center (N.scale * N.epsilon⁻¹ / 8) := by
    change ((zS.aRk S H).metric 0).edist
      (baF S) (dQ z) < ENNReal.ofReal (1 * epsilon⁻¹ / 8)
    simpa only [one_mul] using
      hball.trans_le (ENNReal.ofReal_le_ofReal aao)
  have hm := N.fOC N.aay bkM
  have hh : -(epsilon⁻¹ / 2) < (S.dD (dQ z).val).2 ∧
      (S.dD (dQ z).val).2 < epsilon⁻¹ / 2 := hm.2
  exact (abs_lt.mpr hh).le
variable {M : Type v} [Qb M]
  [Qc E3 M] [Qe (𝓡 3) ∞ M]
def d8m
    (dQ : Qq (𝓡 3) (𝓡 3) E3 (ak9 S) ∞)
    (e : Qq (𝓡 3) (𝓡 3) M (F.slice t).carrier ∞) :
    Qq (𝓡 3) (𝓡 3) E3 M ∞ :=
  (dQ.trans (gyu (ak9 S)
    ⟨baF S⟩)).trans e.symm
omit [Qe (𝓡 3) ∞ M] in
@[simp] theorem vg3
    (dQ : Qq (𝓡 3) (𝓡 3) E3 (ak9 S) ∞)
    (e : Qq (𝓡 3) (𝓡 3) M (F.slice t).carrier ∞) (z : E3) :
    d8m S dQ e z = e.symm (dQ z).val := rfl
omit [Qe (𝓡 3) ∞ M] in
theorem loD
    (hepsilon : epsilon ≤ (1 / 200 : ℝ)) {R : ℝ} (hR : R < 1 / 8)
    (dQ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 (ak9 S) ∞)
    (hsource : dQ.source = Metric.ball 0 R)
    (htarget : dQ.target =
      ((zS.aRk S H).metric 0).ball
        (baF S) R)
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) M (F.slice t).carrier ∞)
    (ify : Set M)
    (lP : ∀ y ∈ S.carrier,
      |(S.dD y).2| ≤ 2 * epsilon⁻¹ / 3 →
        y ∈ e.target ∧ e.symm y ∈ ify) :
    let Psi := d8m S dQ e
    Psi.source = Metric.ball 0 R ∧
      (∀ z ∈ Metric.ball 0 R, Psi z ∈ ify ∧ e (Psi z) = (dQ z).val) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Psi (Metric.ball 0 R) ∧
      ContinuousOn Psi (Metric.ball 0 R) ∧
      IsOpen (Psi '' Metric.ball 0 R) ∧ Psi '' Metric.ball 0 R ⊆ ify := by
  let Psi := d8m S dQ e
  have anG (z : E3) (hz : z ∈ Metric.ball 0 R) :
      (dQ z).val ∈ e.target ∧ e.symm (dQ z).val ∈ ify := by
    have hh := oS9 S H hepsilon hR dQ hsource htarget hz
    apply lP (dQ z).val (dQ z).property
    exact hh.trans (by have hi := inv_pos.mpr S.epsilon_pos; linarith)
  have aMq : Psi.source = Metric.ball 0 R := by
    change (dQ.source ∩ dQ ⁻¹' (univ : Set (ak9 S)) ∩
      (fun z => (dQ z).val) ⁻¹' e.target) = Metric.ball 0 R
    simp only [preimage_univ, inter_univ]
    rw [hsource]
    ext z
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, (anG z hz).1⟩⟩
  have hpoint (z : E3) (hz : z ∈ Metric.ball 0 R) :
      Psi z ∈ ify ∧ e (Psi z) = (dQ z).val :=
    ⟨(anG z hz).2, e.toPartialEquiv.right_inv (anG z hz).1⟩
  have hsmooth : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Psi (Metric.ball 0 R) := by
    simpa only [aMq] using Psi.contMDiffOn
  refine ⟨aMq, hpoint, hsmooth, hsmooth.continuousOn, ?_, ?_⟩
  · rw [← aMq, Psi.toPartialEquiv.image_source_eq_target]
    exact Psi.open_target
  · rintro _ ⟨z, hz, rfl⟩
    exact (hpoint z hz).1
omit [Qe (𝓡 3) ∞ M] in
theorem vg4
    (dQ : Qq (𝓡 3) (𝓡 3) E3 (ak9 S) ∞)
    (hzero : dQ 0 = baF S)
    (e : Qq (𝓡 3) (𝓡 3) M (F.slice t).carrier ∞)
    {q : M} (hcenter : e.symm S.center = q) :
    d8m S dQ e 0 = q := by
  rw [vg3, hzero]
  exact hcenter
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
private def loN : mO where
  domain := Icc (-(1 / 2 : ℝ)) 0
  ordConnected := ordConnected_Icc
  nontrivial := ⟨-(1 / 2 : ℝ), by norm_num, 0, by norm_num, by norm_num⟩
variable {F : uO.{u}} {t epsilon : ℝ}
  (S : zS F t epsilon)
  (H : btv (C := F.slice t)
    (U := ak9 S) (J := bfO)
    (a7Y S) (zS.bqX S))
  (Q : ℝ) (hQ : 0 < Q)
include hQ
theorem zS.ifA : 0 < Q * S.scale ^ 2 :=
  mul_pos hQ (sq_pos_of_pos S.iO)
def zS.fOI :
    bIN (I := loN)
      (zS.aRk S H) (Q * S.scale ^ 2)
      (zS.ifA S Q hQ) 0 :=
  Classical.choice (M13.fNN loN
    (zS.aRk S H) (Q * S.scale ^ 2)
    (zS.ifA S Q hQ) 0)
theorem zS.jCS {tau s : ℝ}
    (ko : tau ≤ Q * S.scale ^ 2 / 4) (hs : s ∈ Icc (-tau) 0) :
    s / (Q * S.scale ^ 2) ∈ Icc (-(1 / 4 : ℝ)) 0 := by
  have ha := zS.ifA S Q hQ
  constructor
  · apply (le_div_iff₀ ha).2
    linarith [hs.1]
  · exact div_nonpos_of_nonpos_of_nonneg hs.2 ha.le
def zS.bye (tau : ℝ) (kB : 0 < tau)
    (ko : tau ≤ Q * S.scale ^ 2 / 4) :
    bY 3 (ak9 S) (Icc (-tau) 0) := by
  let R := zS.fOI S H Q hQ
  have hsub : Icc (-tau) 0 ⊆
      (alD (Q * S.scale ^ 2)
        (zS.ifA S Q hQ) 0
        loN).domain := by
    intro s hs
    apply (a4i _ _ _ _ _).2
    have aiw := zS.jCS S Q hQ ko hs
    change (0 + s / (Q * S.scale ^ 2)) ∈ Icc (-(1 / 2 : ℝ)) 0
    exact ⟨by linarith [aiw.1], by simpa using aiw.2⟩
  exact Poincare.Geometry.bY.ad8.asr R.flow
    hsub ordConnected_Icc
    ⟨-tau, ⟨le_rfl, neg_nonpos.mpr kB.le⟩,
      0, ⟨neg_nonpos.mpr kB.le, le_rfl⟩, ne_of_lt (neg_lt_zero.mpr kB)⟩
theorem zS.loJ (tau : ℝ) (kB : 0 < tau)
    (ko : tau ≤ Q * S.scale ^ 2 / 4) (s : ℝ)
    (x : ak9 S) (v w : Qd (𝓡 3) x) :
    ((zS.bye S H Q hQ tau kB ko).metric s).inner
        x v w =
      (Q * S.scale ^ 2) *
        ((zS.aRk S H).metric
          (s / (Q * S.scale ^ 2))).inner x v w := by
  change ((zS.fOI S H Q hQ).flow.metric s).inner
    x v w = _
  simpa only [am6, zero_add] using
    (zS.fOI S H Q hQ).ahN s x v w
@[simp] theorem zS.ae2T
    (tau : ℝ) (kB : 0 < tau) (ko : tau ≤ Q * S.scale ^ 2 / 4) (s : ℝ) :
    (zS.bye S H Q hQ tau kB ko).connection s =
      (zS.fOI S H Q hQ).flow.connection s := rfl
theorem zS.vg6
    (tau : ℝ) (kB : 0 < tau) (ko : tau ≤ Q * S.scale ^ 2 / 4)
    (x : ak9 S) (v w : Qd (𝓡 3) x) :
    ((zS.bye S H Q hQ tau kB ko).metric 0).inner
        x v w =
      Q * (F.metric t).inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : ak9 S → (F.slice t).carrier)
          x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : ak9 S → (F.slice t).carrier)
          x w) := by
  rw [zS.loJ, zero_div,
    zS.oSW,
    zS.fOD]
  field_simp [S.iO.ne']
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem vHg {q r : G.Point} (h : q = r)
    {v : Qd (gI n) q} {w : G.Horizontal r} (hv : HEq v w.val) :
    HEq (G.e9.aou q v) w := by
  cases h
  rw [eq_of_heq hv, G.e9.bIL]
theorem vHh (E : acB G T x)
    (Z W : G.Horizontal x) {s : ℝ} (hs : (Z, s) ∈ E.domain) (j : G.jN.index)
    (β : ℝ → (G.oZ.interval (G.jN.interval j)).Point × G.jN.wA j)
    (hβ : MDifferentiableAt (𝓘(ℝ, ℝ)) (gI n) β 0)
    (hrec : (fun r : ℝ => E.gamma (Z + r • W) s) =ᶠ[𝓝 0]
      (fun r => (G.jN.cylinder j).tol9 (β r))) :
    HEq (E.differential Z s hs W) ((G.jN.metric j).abS
      (β 0).1 (β 0).2 (fderiv ℝ (fun r => (β r).2.val) 0 (1 : ℝ))) := by
  have hgauge := gz9 j hβ hrec (1 : ℝ)
  have hpoint : E.gamma (Z + (0 : ℝ) • W) s = E.gamma Z s := by simp only [zero_smul, add_zero]
  have aAt := vHg hpoint (heq_of_eq (jGe E Z W hs))
  exact aAt.symm.trans hgauge
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem eQx (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hz : (Z, s) ∈ aFx G E) :
    ∃ H : alT G T (s ^ 2) x E, Z ∈ H.carrier := by
  obtain ⟨τ, H, hτ, hZ, hs⟩ := hz.1
  change s = Real.sqrt τ at hs
  have heq : τ = s ^ 2 := by rw [hs, Real.sq_sqrt hτ.le]
  subst τ
  exact ⟨H, hZ⟩
theorem ihY (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hz : (Z, s) ∈ aFx G E) :
    ∃ H : alT G T (s ^ 2) x E, Z ∈ H.carrier ∧
      ∃ p : zH G T 0 (s ^ 2) x (E.gamma Z s),
        ajV p ∧ E.action Z s = ag5 G p ∧
        E.bmG Z s = aQx G T 0 (s ^ 2) x (E.gamma Z s) := by
  have hpos : 0 < s := fP2 E hz
  have akt := dRZ E hz
  obtain ⟨H, hZH⟩ := eQx E hz
  have hb := eQy E ((H.bAB Z).mp hZH)
  unfold caV at hb
  rw [Real.sqrt_sq hpos.le] at hb
  obtain ⟨_, p, d7R, hpmin, _⟩ := hb
  let R := E.path Z s akt hpos
  have aak : EqOn R.curve p.curve (Ioo 0 (s ^ 2)) := by
    intro r hr
    exact (E.cH8 Z s akt hpos r (Ioo_subset_Icc_self hr)).trans
      (d7R (Ioo_subset_Icc_self hr)).symm
  have hmin : ajV R := (lwQ R p aak).mpr hpmin
  refine ⟨H, hZH, R, hmin, E.bPp Z s akt hpos, ?_⟩
  calc
    E.bmG Z s = E.action Z s / (2 * s) := E.c0M Z s akt hpos
    _ = ag5 G R / (2 * Real.sqrt (s ^ 2)) := by
      rw [Real.sqrt_sq hpos.le, E.bPp Z s akt hpos]
    _ = aQx G T 0 (s ^ 2) x (E.gamma Z s) :=
      (gzH R hmin).symm
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped ContDiff Topology
universe u
namespace PoincareMT.k6.cbk
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {f : ℝ × ℝ → G.Point} {U : Set ℝ} {T b c : ℝ}
  {j : G.jN.index}
  {lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
    G.jN.wA j}
  (D : cbk f U T 0 b c 0 j lift)
theorem lwn (j5 : aaM.{u} n)
    (hc : c ∈ Ioo 0 b) (P : ℝ → Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hprefix : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w : ℝ × Qa ℝ (Fin n),
      fderiv ℝ D.cue (r, (lift (f (c, r))).2.val) w = P r w.2) :
    ∀ᶠ r in 𝓝 (0 : ℝ),
      fderiv ℝ D.cost (r, 0) (1, 0) =
        (P r + fderiv ℝ D.cmC (lift (f (c, r))).2.val)
          (deriv (fun t => (lift (f (c, t))).2.val) r) ∧
      ∀ v : Qa ℝ (Fin n), fderiv ℝ D.cost (r, 0) (0, v) =
        (P r + fderiv ℝ D.cmC (lift (f (c, r))).2.val) v := by
  let a := fun r => (lift (f (c, r))).2.val
  have ha : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ a r :=
    ((D.av5.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun _ h => h.differentiableAt (by simp))
  have nT : ∀ᶠ r in 𝓝 (0 : ℝ), (0, a r) ∈ D.parameters :=
    (continuousAt_const.prodMk D.av5.continuousAt).preimage_mem_nhds
      (D.cgK.mem_nhds D.aCc)
  filter_upwards [D.o0r, nT, ha, hprefix] with r hr hrf hra hp
  have hL := (D.fQx j5 hc hr).differentiableAt (by simp)
  have hS := (D.fQy j5 hc hrf).differentiableAt (by simp)
  have zF (w : ℝ × Qa ℝ (Fin n)) :
      fderiv ℝ D.cost (r, 0) w =
        (P r + fderiv ℝ D.cmC (a r)) (fderiv ℝ a r w.1 + w.2) :=
    Proofs.M09.lwo D.cue D.cmC a (P r) r hL hS hra hp w
  refine ⟨?_, ?_⟩
  · simpa only [add_zero, fderiv_apply_one_eq_deriv, a] using zF (1, 0)
  · intro v
    simpa only [map_zero, zero_add, a] using zF (0, v)
end PoincareMT.k6.cbk
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {f : ℝ × ℝ → G.Point} {U : Set ℝ} {T b c : ℝ}
  {j : G.jN.index}
  {lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
    G.jN.wA j} {x y : G.Point}
namespace cbk
variable (D : cbk f U T 0 b c 0 j lift)
theorem vFK (j5 : aaM.{u} n)
    (hc : c ∈ Ioo 0 b) (m : zH G T 0 (b ^ 2) x y)
    (heq : EqOn (fun t => f (Real.sqrt t, 0)) m.curve (Icc 0 (b ^ 2))) :
    D.cost (0, 0) = ag5 G m := by
  have hb : 0 < b := hc.1.trans hc.2
  have hC : nU 0 (b ^ 2) = Icc 0 b := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hb.le]
  let α := fun s => D.family (s, (0, (lift (f (c, 0))).2.val))
  have hα : Qk (𝓘(ℝ, ℝ)) (gI n) ∞ α (Icc 0 b) :=
    D.smooth.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun _ hs => ⟨hs, D.aCc⟩)
  have lB (s : ℝ) (hs : s ∈ nU 0 (b ^ 2)) :
      G.e9.rW (α s) = T - s ^ 2 := D.clock s (hC ▸ hs) _ D.aCc
  have aak : EqOn (fun t => α (Real.sqrt t)) m.curve (Icc 0 (b ^ 2)) := by
    intro t ht
    have hs : Real.sqrt t ∈ Icc 0 b :=
      ⟨Real.sqrt_nonneg t, (Real.sqrt_le_sqrt ht.2).trans_eq (Real.sqrt_sq hb.le)⟩
    exact (D.recovery _ D.aCc _ hs).trans (heq ht)
  have ajC : (∫ s in 0..b, a4q G α (Icc 0 b) s) = ag5 G m := by
    simpa only [hC, Real.sqrt_zero, Real.sqrt_sq hb.le] using
      o0s j5 m α (hC.symm ▸ hα) lB aak
  have hd := (ijf j5 (uniqueDiffOn_Icc hb) hα).continuousOn
  have hpre : IntervalIntegrable (a4q G α (Icc 0 b)) MeasureTheory.volume 0 c :=
    (hd.mono (fun _ hs => ⟨hs.1, hs.2.trans hc.2.le⟩)).intervalIntegrable_of_Icc hc.1.le
  have htail : IntervalIntegrable (a4q G α (Icc 0 b)) MeasureTheory.volume c b :=
    (hd.mono (fun _ hs => ⟨hc.1.le.trans hs.1, hs.2⟩)).intervalIntegrable_of_Icc hc.2.le
  simpa only [cost, cue, cmC, doC, add_zero, α] using
    (intervalIntegral.integral_add_adjacent_intervals hpre htail).trans ajC
theorem lwx (j5 : aaM.{u} n)
    (hc : c ∈ Ioo 0 b) (m : zH G T 0 (b ^ 2) x y)
    (hmin : ajV m)
    (heq : EqOn (fun t => f (Real.sqrt t, 0)) m.curve (Icc 0 (b ^ 2)))
    (hleft : ∀ r ∈ U, f (0, r) = x) (hright : f (b, 0) = y) :
    IsLocalMin D.cost (0, 0) := by
  have hb : 0 < b := hc.1.trans hc.2
  have hC : nU 0 (b ^ 2) = Icc 0 b := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hb.le]
  let A := fun z : ℝ × Qa ℝ (Fin n) =>
    (z.1, (lift (f (c, z.1))).2.val + z.2)
  let B := fun z : ℝ × Qa ℝ (Fin n) =>
    ((0 : ℝ), (lift (f (c, z.1))).2.val + z.2)
  have ha : ContinuousAt
      (fun z : ℝ × Qa ℝ (Fin n) => (lift (f (c, z.1))).2.val + z.2) (0, 0) :=
    (D.av5.comp (0, 0) contDiffAt_fst).continuousAt.add continuousAt_snd
  have hAN : D.parameters ∈ 𝓝 (A (0, 0)) := by
    simpa only [A, add_zero] using D.cgK.mem_nhds D.aCc
  have hBN : D.parameters ∈ 𝓝 (B (0, 0)) := by
    simpa only [B, add_zero] using D.cgK.mem_nhds D.aCc
  have hA := (continuousAt_fst.prodMk ha).preimage_mem_nhds hAN
  have hB := (continuousAt_const.prodMk ha).preimage_mem_nhds hBN
  change ∀ᶠ z in 𝓝 (0, 0), D.cost (0, 0) ≤ D.cost z
  rw [D.vFK j5 hc m heq]
  filter_upwards [hA, hB] with z hzA hzB
  let α := fun s => D.family (s, A z)
  let β := fun s => D.family (s, B z)
  have hα : Qk (𝓘(ℝ, ℝ)) (gI n) ∞ α (Icc 0 b) :=
    D.smooth.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hs => ⟨hs, hzA⟩)
  have hβ : Qk (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc 0 b) :=
    D.smooth.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hs => ⟨hs, hzB⟩)
  have fih (s : ℝ) (hs : s ∈ nU 0 (b ^ 2)) :
      G.e9.rW (α s) = T - s ^ 2 := D.clock s (hC ▸ hs) _ hzA
  have cbh (s : ℝ) (hs : s ∈ nU 0 (b ^ 2)) :
      G.e9.rW (β s) = T - s ^ 2 := D.clock s (hC ▸ hs) _ hzB
  have hαx : α (Real.sqrt 0) = x := by
    rw [Real.sqrt_zero]
    exact (D.initial _ hzA).trans (hleft _ (D.gz7 _ hzA))
  have hβx : β (Real.sqrt 0) = x := by
    rw [Real.sqrt_zero]
    exact (D.initial _ hzB).trans (hleft _ (D.gz7 _ hzB))
  have hβy : β (Real.sqrt (b ^ 2)) = y := by
    rw [Real.sqrt_sq hb.le]
    exact (D.final _ hzB).trans hright
  have hjoin : α (Real.sqrt (c ^ 2)) = β (Real.sqrt (c ^ 2)) := by
    rw [Real.sqrt_sq hc.1.le]
    obtain ⟨hyA, hmA⟩ := D.marked _ hzA
    obtain ⟨hyB, hmB⟩ := D.marked _ hzB
    exact hmA.trans hmB.symm
  have hcc : c ^ 2 ∈ Ioo 0 (b ^ 2) := ⟨sq_pos_of_pos hc.1, sq_lt_sq' (by linarith [hc.1]) hc.2⟩
  have hcomp := vFL j5 m hmin hcc α β
    (hC.symm ▸ hα) (hC.symm ▸ hβ) fih cbh hαx hβx hβy hjoin
  simpa only [cost, cue, cmC, doC, nU,
    Real.sqrt_zero, Real.sqrt_sq hb.le, Real.sqrt_sq hc.1.le, α, β, A, B] using hcomp
end cbk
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
private theorem dox {q r : G.Point} (h : q = r)
    {v : G.Horizontal q} {w : G.Horizontal r} (hv : v.val = w.val) : HEq v w := by
  cases h
  exact heq_of_eq (Subtype.ext hv)
private theorem vFu {q r : G.Point} (h : q = r)
    {v w : G.Horizontal q} {v' w' : G.Horizontal r} (hv : HEq v v') (hw : HEq w w') :
    G.e9.q8.inner q v w = G.e9.q8.inner r v' w' := by
  cases h
  cases hv
  cases hw
  rfl
namespace cbk
variable {f : ℝ × ℝ → G.Point} {U : Set ℝ} {T B c : ℝ}
  {j : G.jN.index}
  {lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
    G.jN.wA j}
  (D : cbk f U T 0 B c 0 j lift)
theorem vFt
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (hc : c ∈ Ioo 0 B) {x y : G.Point} {p : zH G T 0 (c ^ 2) x y}
    (R : agU G p)
    (E : ahK G R.curve (nU 0 (c ^ 2)) R.zP)
    (aCz : ∀ s ∈ nU 0 (c ^ 2), ∀ W,
      aCy G R E s W = 0)
    (r : ℝ) (hr : (r, (lift (f (c, r))).2.val) ∈ D.parameters)
    (hbase : ∀ s ∈ Icc 0 c, f (s, r) = R.curve s)
    (hleft : ∀ u ∈ U, f (0, u) = x) (ξ : Qa ℝ (Fin n))
    (abx : HEq (R.zP c) ((G.jN.metric j).abS
      (lift (f (c, 0))).1 (lift (f (c, r))).2 ξ))
    (d : ℝ × Qa ℝ (Fin n)) :
    fderiv ℝ D.cue (r, (lift (f (c, r))).2.val) d =
      ((G.jN.metric j).metric (lift (f (c, 0))).1.val).inner (lift (f (c, r))).2 ξ d.2 := by
  have hC : nU 0 (c ^ 2) = Icc 0 c := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hc.1.le]
  have hsub : nU 0 (c ^ 2) ⊆ Icc 0 B :=
    fun _ hs => ⟨(hC ▸ hs).1, (hC ▸ hs).2.trans hc.2.le⟩
  let z : ℝ × Qa ℝ (Fin n) := (r, (lift (f (c, r))).2.val)
  have hzero (s : ℝ) (hs : s ∈ nU 0 (c ^ 2)) :
      D.family (s, z) = R.curve s :=
    (D.recovery z hr s (hsub hs)).trans (hbase s (hC ▸ hs))
  obtain ⟨V, u7, hV⟩ := vFv j5 R D.family D.cgK
    D.smooth hsub D.clock z d hr hzero
  have hs0 : (0 : ℝ) ∈ nU 0 (c ^ 2) := by
    rw [hC]
    exact ⟨le_rfl, hc.1.le⟩
  have hsc : c ∈ nU 0 (c ^ 2) := by
    rw [hC]
    exact ⟨hc.1.le, le_rfl⟩
  have faP : axO V (Real.sqrt 0) = 0 := by
    rw [Real.sqrt_zero]
    exact D.vFw V z d u7 (hV 0 hs0) hleft
  have hdiff : DifferentiableAt ℝ
      (doC G D.family (Icc 0 B) (Real.sqrt 0) (Real.sqrt (c ^ 2))) z := by
    rw [Real.sqrt_zero, Real.sqrt_sq hc.1.le]
    exact (D.fQx j5 hc hr).differentiableAt (by simp)
  have hderiv := vFx v8 j5 E aCz V D.family
    D.smooth hsub D.clock z d u7 hV faP hdiff
  have hfun : doC G D.family (Icc 0 B) (Real.sqrt 0) (Real.sqrt (c ^ 2)) =
      D.cue := by
    rw [Real.sqrt_zero, Real.sqrt_sq hc.1.le]
    rfl
  rw [hfun] at hderiv
  obtain ⟨hy, aaL⟩ := D.vFy V hsc z d hr u7 (hV c hsc)
  obtain ⟨hy', hmark⟩ := D.marked z hr
  have hpoint : R.curve c = (G.jN.cylinder j).tol9
      ((lift (f (c, 0))).1, (lift (f (c, r))).2) :=
    (hzero c hsc).symm.trans hmark
  have fL9 : HEq (axO V c) ((G.jN.metric j).abS
      (lift (f (c, 0))).1 (lift (f (c, r))).2 d.2) :=
    dox hpoint aaL
  have hpair := vFu hpoint abx fL9
  rw [← (G.jN.metric j).ahN] at hpair
  have fq := congrArg (fun s => G.e9.q8.inner (R.curve s)
    (R.zP s) (axO V s)) (Real.sqrt_sq hc.1.le)
  exact hderiv.trans (fq.trans hpair)
end cbk
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x y : G.Point} {Z : G.Horizontal x}
theorem ijl
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (P : aIj G T τ x y Z) (W : G.Horizontal x) :
    ∃ h : P.adZ.curve 0 = x,
      h ▸ bjg (bTq jo j5 P W) 0 =
        (2 : ℝ) • W := by
  obtain ⟨b, ⟨t₀, x₀⟩, rfl⟩ := G.jN.covers x
  let base := (G.jN.cylinder b).tol9 (t₀, x₀)
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal base) :=
    (metric.toCore base).toNormedAddCommGroupOfTopology
      (metric.continuousAt base) (metric.isVonNBounded base)
  let : InnerProductSpace ℝ (G.Horizontal base) :=
    .ofCoreOfTopology (metric.toCore base) (metric.continuousAt base) (metric.isVonNBounded base)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let Q := bTq jo j5 P W
  let S := Real.sqrt τ
  have hS : 0 < S := Real.sqrt_pos.mpr P.path.ad4
  have hC : nU 0 τ = Icc 0 S := by
    simp only [nU, Real.sqrt_zero, S]
  have hbase : G.e9.rW base = T := by
    simpa only [ald.rW, sub_zero] using P.path.a0H
  have akt : (Z, S) ∈ aXj G T base := by
    refine Or.inr ⟨hS, y, ?_⟩
    rw [show S ^ 2 = τ from Real.sq_sqrt P.path.ad4.le]
    exact ⟨P⟩
  obtain ⟨U, hU, hZU, ajU, hsm⟩ :=
    gAo jo j5 hbase hS akt
  obtain ⟨N, hN, hZN, hNU, d, hd, hdS, β, hβ, hrec, lB, hzero⟩ :=
    o0A b t₀ x₀ hU hZU hS
      (fun z : G.Horizontal base × ℝ => aNV G T base z.1 z.2) hsm
      (fun A _ => fiz A)
  have hsub : Icc 0 d ⊆ Icc 0 S := Icc_subset_Icc le_rfl hdS
  have bPB : Icc 0 d ⊆ nU 0 τ := by rwa [hC]
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have fQA (A : G.Horizontal base) (hA : A ∈ N) :
      Qk (𝓘(ℝ, ℝ)) (gI n) ∞ (fun t => β (A, t)) (Icc 0 d) :=
    hβ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ ht => ⟨hA, ht⟩)
  have dCy (t : ℝ) (ht : t ∈ Icc 0 d) :
      (G.jN.cylinder b).tol9 (β (Z, t)) = P.adZ.curve t :=
    (hrec (Z, t) ⟨hZN, ht⟩).trans (doD jo j5 P (bPB ht))
  have hcl (t : ℝ) (ht : t ∈ Icc 0 d) : (β (Z, t)).1.val = T - t ^ 2 :=
    (lB (Z, t) ⟨hZN, ht⟩).trans
      (gAp hbase (ajU ⟨hNU hZN, hsub ht⟩))
  let f : ℝ × G.Horizontal base → Qa ℝ (Fin n) := fun z => (β (z.2, z.1)).2.val
  have hf : Ql ℝ ∞ f (Icc 0 d ×ˢ N) := by
    have hval : Qn (𝓡 n) (𝓡 n) ∞
        (Subtype.val : G.jN.wA b → Qa ℝ (Fin n)) :=
      contMDiff_subtype_val
    have hq := hval.comp_contMDiffOn (fun z hz => (hβ z hz).snd)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hq
    exact hq.contDiffOn.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun _ hz => ⟨hz.2, hz.1⟩)
  let Y : ℝ → Qa ℝ (Fin n) := fun t => fderiv ℝ (fun A => f (t, A)) Z W
  let j := (G.jN.metric b).abS t₀ x₀
  let L : G.Horizontal base →L[ℝ] Qa ℝ (Fin n) := j.symm.toContinuousLinearMap
  have hv : (fun A => derivWithin (fun t => f (t, A)) (Icc 0 d) 0) =ᶠ[𝓝 Z]
      (fun A => (2 : ℝ) • L A) := by
    filter_upwards [hN.mem_nhds hZN] with A hA
    exact vF4 jo j5 b t₀ x₀ hS hd hdS
      (ajU ⟨hNU hA, hS.le, le_rfl⟩) (fQA A hA)
      (fun t ht => hrec (A, t) ⟨hA, ht⟩) (hzero A hA)
  have hlin : Qz (fun A => (2 : ℝ) • L A) ((2 : ℝ) • L) Z :=
    L.hasFDerivAt.const_smul (2 : ℝ)
  have hYd : derivWithin Y (Icc 0 d) 0 = (2 : ℝ) • L W := by
    have h := (o0g hd hN f hf h0 hZN W).derivWithin
      (uniqueDiffOn_Icc hd 0 h0)
    rw [hv.fderiv_eq, hlin.fderiv] at h
    exact h
  have hY0 : Y 0 = 0 := by
    have heq : (fun A => f (0, A)) =ᶠ[𝓝 Z] (fun _ => x₀.val) := by
      filter_upwards [hN.mem_nhds hZN] with A hA
      exact congrArg (fun z => z.2.val) (hzero A hA)
    change fderiv ℝ (fun A => f (0, A)) Z W = 0
    rw [heq.fderiv_eq, fderiv_const_apply]
    rfl
  have aaL (t : ℝ) (ht : t ∈ Icc 0 d) : HEq (Q.field t)
      ((G.jN.metric b).abS (β (Z, t)).1 (β (Z, t)).2 (Y t)) := by
    have hp : Qk (𝓘(ℝ, G.Horizontal base)) (gI n) ∞
        (fun A => β (A, t)) N :=
      hβ.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hA => ⟨hA, ht⟩)
    have hg : (fun A => aNV G T base A t) =ᶠ[𝓝 Z]
        (fun A => (G.jN.cylinder b).tol9 (β (A, t))) := by
      filter_upwards [hN.mem_nhds hZN] with A hA
      exact (hrec (A, t) ⟨hA, ht⟩).symm
    have hdiff := gz9 b
      ((hp.contMDiffAt (hN.mem_nhds hZN)).mdifferentiableAt (by simp)) hg W
    exact (ijm jo j5 P W (bPB ht)).trans hdiff
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  let F := Classical.choice (cmy b v8)
  have hR := P.adZ.smooth.mono P.adZ.adn
  have hres := cRV Q.extension bPB
    (uniqueDiffOn_Icc hd 0 h0) ((hR 0 (bPB h0)).mdifferentiableWithinAt (by simp))
  have fO := (heq_of_eq hres).trans
    (dR7 b v8 F T x₀ (fQA Z hZN)
      dCy hcl (bXg Q.extension bPB) Y aaL h0
      (uniqueDiffOn_Icc hd 0 h0))
  rw [hzero Z hZN, hY0, map_zero, add_zero, hYd] at fO
  change HEq (bjg Q 0) (j ((2 : ℝ) • j.symm W)) at fO
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply] at fO
  let hstart := P.bSZ.choose
  exact ⟨hstart, eq_of_heq ((eqRec_heq hstart (bjg Q 0)).trans fO)⟩
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point}
private theorem lwv {p q : G.Point} (h : p = q)
    (v : Qd (gI n) p) :
    (show ahC n from (h ▸ v : TangentSpace (gI n) q)) = v := by
  cases h
  rfl
noncomputable def jF7 (E : acB G T x)
    (hτ : 0 < τ) (q₀ : (G.slices (T - τ)).Point) : alT G T τ x E := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  let C : Set (G.Horizontal x) := {Z | c1m G T τ x E Z}
  let f := dCz E τ hτ.le q₀
  have hC : IsOpen C := o0M E hτ.le
  have akt (Z : G.Horizontal x) (hZ : Z ∈ C) : (Z, Real.sqrt τ) ∈ E.domain := hZ.choose
  have hbij (Z : G.Horizontal x) (hZ : Z ∈ C) :
      Function.Bijective (E.differential Z (Real.sqrt τ) (akt Z hZ)) := hZ.choose_spec.1
  have hsm : jEA G f C :=
    fun Z hZ => (jF8 E hτ.le q₀ (akt Z hZ)).contMDiffWithinAt
  refine {
    ai5 := hτ
    carrier := C
    rO := hC
    awG := akt
    av4 := fun Z => E.gamma Z (Real.sqrt τ)
    cgc := fun _ _ => rfl
    bhl := fun Z hZ => ?_
    ahe := f
    bPn := fun Z hZ => gAq E hτ.le q₀ (akt Z hZ)
    eQt := fun Z hZ => E.differential Z (Real.sqrt τ) (akt Z hZ)
    ltv := fun _ _ => rfl
    ltw := hbij
    oXn := ?_
    dQ8 := hsm.continuousOn
    jEz := hsm
    ihT := ?_
    ltx := ?_
    c0L := fun Z hZ => (eQy E hZ).2
    oXo := hbij
    bAB := fun _ => Iff.rfl
    lkJ := fun _ hZ => vGF E hτ.le hZ }
  · simpa only [Real.sq_sqrt hτ.le] using E.clock Z _ (akt Z hZ)
  · exact E.fPN.comp (continuousOn_id.prodMk continuousOn_const)
      (fun Z hZ => akt Z hZ)
  · intro Z hZ
    obtain ⟨e, hZe, heC, hef, hinv, _⟩ :=
      o0N E hτ.le q₀ hC akt hZ (hbij Z hZ)
    change EqOn (e : G.Horizontal x → (G.slices (T - τ)).Point) f e.source at hef
    have himage : f '' e.source = e.target :=
      (image_congr (fun W hW => (hef hW).symm)).trans e.image_source_eq_target
    refine ⟨e.source, e.target, e.symm, e.open_source, e.open_target, hZe, ?_, heC,
      himage, e.continuousOn_symm, ?_, fun _ hq => e.map_target hq, hsm.mono heC, hinv, ?_, ?_⟩
    · rw [← hef hZe]
      exact e.map_source hZe
    · intro S hS hSe
      have heq : f '' S = e '' S := image_congr (fun W hW => (hef (hSe hW)).symm)
      rw [heq]
      exact e.isOpen_image_of_subset_source hS hSe
    · intro W hW
      rw [← hef hW]
      exact e.left_inv hW
    · intro q hq
      rw [← hef (e.map_target hq)]
      exact e.right_inv hq
  · intro Z hZ W
    exact (lwv (gAq E hτ.le q₀ (akt Z hZ))
      (((G.slices (T - τ)).aoE (f Z)) (ltL G f Z W)).val).trans
        (o0O E hτ.le q₀ (akt Z hZ) W)
theorem lwO (E : acB G T x) (hτ : 0 < τ)
    (akt : ∃ Z, (Z, Real.sqrt τ) ∈ E.domain) : Nonempty (alT G T τ x E) := by
  obtain ⟨Z, hZ⟩ := akt
  let q₀ : (G.slices (T - τ)).Point :=
    ⟨E.gamma Z (Real.sqrt τ), by simpa only [Real.sq_sqrt hτ.le] using E.clock Z _ hZ⟩
  exact ⟨jF7 E hτ q₀⟩
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {C : Type u} [Qb C]
  [Qc (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  [T3Space C] [Qh C] [SecondCountableTopology C]
  [Qm C] [Qr C] {K : mO}
  {e : auf G.e9 (G.oZ.interval K) C}
  {g : aPa e} {F : bY n C K.domain} {iE : ℝ}
  (t₀ : (G.oZ.interval K).Point) (c₀ : C)
  (D : ctB G C K e g F t₀.val iE)
  (v8 : aR5.{u, u} G.wC G.oZ)
  (bPC : d8V G)
include D v8 bPC
theorem vJN
    (E : acB G t₀.val (e.tol9 (t₀, c₀)))
    (A : alj F t₀.val iE c₀)
    (W : Qd (𝓡 n) c₀) {τ : ℝ}
    (hreg : (W, τ) ∈ A.toapa.ahS) :
    c1m G t₀.val τ (e.tol9 (t₀, c₀)) E
      (g.abS t₀ c₀ W) := by
  have hlocal : (W, τ) ∈ A.toapa.lxO := by
    rw [← A.o13]
    exact hreg
  obtain ⟨hτ, hmax, hbij, N, hN, hWN, huniq⟩ := hlocal
  have aeF (V : Qd (𝓡 n) c₀) (hV : V ∈ N) :=
    o14 t₀ c₀ D v8 bPC E
      A.toapa V (huniq V hV)
  have hvalid := (A.path W τ hτ hmax).agF τ ⟨hτ.le, le_rfl⟩
  have heq (V : Qd (𝓡 n) c₀) (hV : V ∈ N) :
      E.gamma (g.abS t₀ c₀ V) (Real.sqrt τ) =
        e.tol9 (⟨t₀.val - τ, hvalid⟩, A.gamma V τ) := by
    have lB := E.clock _ _ (aeF V hV).1.1
    have hr := fQL D (aeF V hV).2.1
      ⟨t₀.val - τ, hvalid⟩ (by simpa only [Real.sq_sqrt hτ.le] using lB)
    rw [(aeF V hV).2.2] at hr
    exact hr.symm
  have hW := (aeF W hWN).1.1
  have hd := (o15 t₀ c₀ D v8 E
    A.toapa hτ hmax hvalid W hW N hN hWN
    (fun V hV => (aeF V hV).1.1) heq).mpr hbij
  let L := g.abS t₀ c₀
  refine ⟨hW, hd, L '' N, L.toHomeomorph.isOpenMap N hN, ⟨W, hWN, rfl⟩, ?_⟩
  rintro Z ⟨V, hV, rfl⟩
  exact (aeF V hV).1
theorem vJO
    (E : acB G t₀.val (e.tol9 (t₀, c₀)))
    (A : alj F t₀.val iE c₀) {τ : ℝ}
    (hτ : 0 < τ) (hmax : τ < iE)
    (Z : G.Horizontal (e.tol9 (t₀, c₀)))
    (aBd : c1m G t₀.val τ (e.tol9 (t₀, c₀)) E Z) :
    ((g.abS t₀ c₀).symm Z, τ) ∈ A.toapa.ahS := by
  obtain ⟨hZD, hbij, N, hN, hZN, huniq⟩ := aBd
  let L := g.abS t₀ c₀
  let W := L.symm Z
  let U := L ⁻¹' N
  have hU : IsOpen U := hN.preimage L.continuous
  have hWU : W ∈ U := by simpa only [U, W, mem_preimage, L.apply_symm_apply] using hZN
  have aeF (V : Qd (𝓡 n) c₀) (hV : V ∈ U) :=
    o16 t₀ c₀ D v8 bPC E A hτ hmax
      (L V) (huniq (L V) hV)
  have akt (V : Qd (𝓡 n) c₀) (hV : V ∈ U) : (L V, Real.sqrt τ) ∈ E.domain :=
    (huniq (L V) hV).1
  have hvalid := (A.path W τ hτ hmax).agF τ ⟨hτ.le, le_rfl⟩
  have heq (V : Qd (𝓡 n) c₀) (hV : V ∈ U) :
      E.gamma (L V) (Real.sqrt τ) = e.tol9 (⟨t₀.val - τ, hvalid⟩, A.gamma V τ) := by
    have hr := fQL D (aeF V hV).2.1
      ⟨t₀.val - τ, hvalid⟩
      (by simpa only [Real.sq_sqrt hτ.le] using E.clock _ _ (akt V hV))
    rw [(aeF V hV).2.2, ContinuousLinearEquiv.symm_apply_apply] at hr
    exact hr.symm
  have hW : (g.abS t₀ c₀ W, Real.sqrt τ) ∈ E.domain := by
    simpa only [W, L, ContinuousLinearEquiv.apply_symm_apply] using hZD
  have hb : Function.Bijective
      (E.differential (g.abS t₀ c₀ W) (Real.sqrt τ) hW) := by
    have h (Y : G.Horizontal (e.tol9 (t₀, c₀))) (hY : Y = Z)
        (hYD : (Y, Real.sqrt τ) ∈ E.domain) :
        Function.Bijective (E.differential Y (Real.sqrt τ) hYD) := by
      subst Y
      exact hbij
    exact h _ (L.apply_symm_apply Z) hW
  have hd := (o15 t₀ c₀ D v8 E
    A.toapa hτ hmax hvalid W hW U hU hWU akt heq).mp hb
  refine ⟨?_, hd⟩
  simpa only [L, W, ContinuousLinearEquiv.apply_symm_apply] using (aeF W hWU).1
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace PoincareMT.RiemannianMetric
private abbrev E (n : ℕ) := Qa ℝ (Fin n)
theorem gDS
    {n m : ℕ} {Y : Type*} [Qt Y]
    (g : RiemannianMetric n (E n)) (h : RiemannianMetric m (E m))
    (F : Qg (E n) Y) (G : Qg (E m) Y)
    (hF : ∀ x ∈ F.source, ∀ y ∈ F.source, dist (F x) (F y) = (g.edist x y).toReal)
    (hG : ∀ x ∈ G.source, ∀ y ∈ G.source, dist (G x) (G y) = (h.edist x y).toReal) :
    ∀ x ∈ (F.trans G.symm).source, ∀ y ∈ (F.trans G.symm).source,
      h.edist ((F.trans G.symm) x) ((F.trans G.symm) y) = g.edist x y := by
  intro x hx y hy
  change x ∈ F.source ∧ F x ∈ G.target at hx
  change y ∈ F.source ∧ F y ∈ G.target at hy
  apply (ENNReal.toReal_eq_toReal_iff' (h.edist_ne_top _ _) (g.edist_ne_top _ _)).mp
  change (h.edist (G.symm (F x)) (G.symm (F y))).toReal = (g.edist x y).toReal
  rw [← hG _ (G.map_target hx.2) _ (G.map_target hy.2),
    G.right_inv hx.2, G.right_inv hy.2, hF x hx.1 y hy.1]
theorem pjV
    {n m : ℕ} {Y : Type*} [Qt Y]
    (g : RiemannianMetric n (E n)) (h : RiemannianMetric m (E m))
    (F : Qg (E n) Y) (G : Qg (E m) Y)
    (hF : ∀ x ∈ F.source, ∀ y ∈ F.source, dist (F x) (F y) = (g.edist x y).toReal)
    (hG : ∀ x ∈ G.source, ∀ y ∈ G.source, dist (G x) (G y) = (h.edist x y).toReal) :
    Ql ℝ ∞ (F.trans G.symm) (F.trans G.symm).source :=
  g.ipg h (F.trans G.symm).open_source
    (g.gDS h F G hF hG)
theorem pjW
    {n : ℕ} {Y : Type*} [MetricSpace Y]
    (g h : RiemannianMetric (n + 1) (E (n + 1)))
    (F G : OpenPartialHomeomorph (E (n + 1)) Y)
    (hF : ∀ x ∈ F.source, ∀ y ∈ F.source, dist (F x) (F y) = (g.edist x y).toReal)
    (hG : ∀ x ∈ G.source, ∀ y ∈ G.source, dist (G x) (G y) = (h.edist x y).toReal)
    (f₁ f₂ : E (n + 1) → ℝ)
    (hf₁ : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f₁)
    (hf₂ : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f₂)
    (dDS : ∀ x ∈ F.source, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f₁ x ≠ 0)
    (eaD : ∀ x ∈ G.source, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f₂ x ≠ 0)
    (c : ℝ) :
    let U₁ : Opens (E (n + 1)) := ⟨F.source, F.open_source⟩
    let U₂ : Opens (E (n + 1)) := ⟨G.source, G.open_source⟩
    letI : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf₁ U₁ dDS n c
    letI := ahu hf₂ U₂ eaD n c
    ∀ T : OpenPartialHomeomorph (akZ f₁ U₁ c) (akZ f₂ U₂ c),
      (∀ x ∈ T.source, G (aai f₂ U₂ c (T x)) = F (aai f₁ U₁ c x)) →
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ T T.source := by
  let U₁ : Opens (E (n + 1)) := ⟨F.source, F.open_source⟩
  let U₂ : Opens (E (n + 1)) := ⟨G.source, G.open_source⟩
  let : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf₁ U₁ dDS n c
  let := ahu hf₂ U₂ eaD n c
  dsimp only
  intro T hT x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply (cxU hf₂ n c U₂ eaD T x).mpr
  have aJB : aai f₁ U₁ c x ∈ (F.trans G.symm).source := by
    change aai f₁ U₁ c x ∈ F.source ∧ F (aai f₁ U₁ c x) ∈ G.target
    refine ⟨x.1.2, ?_⟩
    rw [← hT x hx]
    exact G.map_source (T x).1.2
  have hs : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
      (F.trans G.symm) (aai f₁ U₁ c x) :=
    ((g.pjV h F G hF hG).contDiffAt
      ((F.trans G.symm).open_source.mem_nhds aJB)).contMDiffAt
  have hcomp := hs.comp x (aTb hf₁ U₁ dDS n c x)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [T.open_source.mem_nhds hx] with z hz
  change aai f₂ U₂ c (T z) = G.symm (F (aai f₁ U₁ c z))
  rw [← hT z hz]
  exact (G.left_inv (T z).1.2).symm
theorem ws3
    {n : ℕ} {Y : Type*} [MetricSpace Y]
    (g h : RiemannianMetric (n + 1) (E (n + 1)))
    (F G : OpenPartialHomeomorph (E (n + 1)) Y)
    (hF : ∀ x ∈ F.source, ∀ y ∈ F.source, dist (F x) (F y) = (g.edist x y).toReal)
    (hG : ∀ x ∈ G.source, ∀ y ∈ G.source, dist (G x) (G y) = (h.edist x y).toReal)
    (f₁ f₂ : E (n + 1) → ℝ)
    (hf₁ : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f₁)
    (hf₂ : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f₂)
    (dDS : ∀ x ∈ F.source, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f₁ x ≠ 0)
    (eaD : ∀ x ∈ G.source, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f₂ x ≠ 0)
    (c : ℝ) :
    let U₁ : Opens (E (n + 1)) := ⟨F.source, F.open_source⟩
    let U₂ : Opens (E (n + 1)) := ⟨G.source, G.open_source⟩
    letI : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf₁ U₁ dDS n c
    letI := ahu hf₂ U₂ eaD n c
    letI := alx hf₁ U₁ dDS n c
    letI := alx hf₂ U₂ eaD n c
    ∀ T : OpenPartialHomeomorph (akZ f₁ U₁ c) (akZ f₂ U₂ c),
      (∀ x ∈ T.source, G (aai f₂ U₂ c (T x)) = F (aai f₁ U₁ c x)) →
      ∀ x ∈ T.source, ∀ v w : E n,
        (arI hf₂ U₂ eaD c h).inner (T x)
          (mfderiv (𝓡 n) (𝓡 n) T x v) (mfderiv (𝓡 n) (𝓡 n) T x w) =
            (arI hf₁ U₁ dDS c g).inner x v w := by
  let U₁ : Opens (E (n + 1)) := ⟨F.source, F.open_source⟩
  let U₂ : Opens (E (n + 1)) := ⟨G.source, G.open_source⟩
  let : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf₁ U₁ dDS n c
  let := ahu hf₂ U₂ eaD n c
  let := alx hf₁ U₁ dDS n c
  let := alx hf₂ U₂ eaD n c
  dsimp only
  intro T hT x hx v w
  change TangentSpace (𝓡 n) x at v w
  have aJB : aai f₁ U₁ c x ∈ (F.trans G.symm).source := by
    change aai f₁ U₁ c x ∈ F.source ∧ F (aai f₁ U₁ c x) ∈ G.target
    refine ⟨x.1.2, ?_⟩
    rw [← hT x hx]
    exact G.map_source (T x).1.2
  have hsT := (g.pjW h F G hF hG
    f₁ f₂ hf₁ hf₂ dDS eaD c T hT).contMDiffAt (T.open_source.mem_nhds hx)
  obtain ⟨hsA, _, d7⟩ := g.ipd h (F.trans G.symm)
    (g.gDS h F G hF hG)
  have heq : aai f₂ U₂ c ∘ T =ᶠ[𝓝 x]
      (F.trans G.symm) ∘ aai f₁ U₁ c := by
    filter_upwards [T.open_source.mem_nhds hx] with z hz
    change aai f₂ U₂ c (T z) = G.symm (F (aai f₁ U₁ c z))
    rw [← hT z hz]
    exact (G.left_inv (T z).1.2).symm
  have hderiv := heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 (n + 1))
  rw [mfderiv_comp x
      ((aTb hf₂ U₂ eaD n c (T x)).mdifferentiableAt (by simp))
      (hsT.mdifferentiableAt (by simp)),
    mfderiv_comp x
      ((hsA.contMDiffAt ((F.trans G.symm).open_source.mem_nhds aJB)).mdifferentiableAt (by simp))
      ((aTb hf₁ U₁ dDS n c x).mdifferentiableAt (by simp))] at hderiv
  have hvec (a : TangentSpace (𝓡 n) x) :
      mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f₂ U₂ c) (T x)
        (mfderiv (𝓡 n) (𝓡 n) T x a) =
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (F.trans G.symm) (aai f₁ U₁ c x)
        (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f₁ U₁ c) x a) :=
    congrArg (fun A => A a) hderiv
  change h.inner (aai f₂ U₂ c (T x))
    (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f₂ U₂ c) (T x)
      (mfderiv (𝓡 n) (𝓡 n) T x v))
    (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f₂ U₂ c) (T x)
      (mfderiv (𝓡 n) (𝓡 n) T x w)) =
    g.inner (aai f₁ U₁ c x)
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f₁ U₁ c) x v)
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f₁ U₁ c) x w)
  rw [hvec v, hvec w]
  have hvalue : aai f₂ U₂ c (T x) = (F.trans G.symm) (aai f₁ U₁ c x) :=
    heq.self_of_nhds
  rw [hvalue]
  exact d7 _ aJB _ _
end PoincareMT.RiemannianMetric
namespace Poincare.air.alU.ar7
variable {X : Type*} [Qt X] {p : X} {mK : ap7 p} {n : ℕ}
def dDQ (d₁ d₂ : ar7 mK n)
    (z₁ : d₁.Level) (z₂ : d₂.Level) : Qg d₁.Level d₂.Level :=
  (d₁.cm3 z₁).trans (d₂.cm3 z₂).symm
theorem lIj (d₁ d₂ : ar7 mK n)
    (z₁ : d₁.Level) (z₂ : d₂.Level) {x : d₁.Level}
    (hx : x ∈ (d₁.dDQ d₂ z₁ z₂).source) :
    d₂.ajB (aai d₂.potential d₂.source (1 / 2)
      (d₁.dDQ d₂ z₁ z₂ x)) =
        d₁.ajB (aai d₁.potential d₁.source (1 / 2) x) := by
  have htarget : d₁.cm3 z₁ x ∈ (d₂.cm3 z₂).target := hx.2
  have hh := congrArg Subtype.val ((d₂.cm3 z₂).right_inv htarget)
  exact hh
theorem pjE (d₁ d₂ : ar7 mK n)
    (z₁ : d₁.Level) (z₂ : d₂.Level) :
    Qk (𝓡 n) (𝓡 n) ∞ (d₁.dDQ d₂ z₁ z₂)
      (d₁.dDQ d₂ z₁ z₂).source :=
  d₁.metric.pjW d₂.metric
    d₁.ajB d₂.ajB d₁.distance d₂.distance
    d₁.potential d₂.potential d₁.smooth d₂.smooth d₁.regular d₂.regular (1 / 2)
    (d₁.dDQ d₂ z₁ z₂) (fun _ hx => d₁.lIj d₂ z₁ z₂ hx)
theorem wsr
    (d₁ d₂ : ar7 mK n)
    (z₁ : d₁.Level) (z₂ : d₂.Level) {x : d₁.Level}
    (hx : x ∈ (d₁.dDQ d₂ z₁ z₂).source)
    (v w : EuclideanSpace ℝ (Fin n)) :
    letI : Fact (Module.finrank ℝ (avh n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
    (PoincareMT.RiemannianMetric.arI d₂.smooth d₂.source d₂.regular (1 / 2) d₂.metric).inner
      (d₁.dDQ d₂ z₁ z₂ x)
      (mfderiv (𝓡 n) (𝓡 n) (d₁.dDQ d₂ z₁ z₂) x v)
      (mfderiv (𝓡 n) (𝓡 n) (d₁.dDQ d₂ z₁ z₂) x w) =
        (PoincareMT.RiemannianMetric.arI d₁.smooth d₁.source d₁.regular (1 / 2) d₁.metric).inner
          x v w :=
  d₁.metric.ws3 d₂.metric
    d₁.ajB d₂.ajB d₁.distance d₂.distance
    d₁.potential d₂.potential d₁.smooth d₂.smooth d₁.regular d₂.regular (1 / 2)
    (d₁.dDQ d₂ z₁ z₂) (fun _ hx => d₁.lIj d₂ z₁ z₂ hx)
    x hx v w
theorem wso (d₁ d₂ : ar7 mK n)
    (z₁ : d₁.Level) (z₂ : d₂.Level) :
    Ql ℝ ∞ ((d₁.chart z₁).symm.trans (d₂.chart z₂))
      ((d₁.chart z₁).symm.trans (d₂.chart z₂)).source := by
  let a₁ := chartAt (Qa ℝ (Fin n)) z₁
  let a₂ := chartAt (Qa ℝ (Fin n)) z₂
  let T := d₁.dDQ d₂ z₁ z₂
  have heq : (d₁.chart z₁).symm.trans (d₂.chart z₂) =
      (a₁.symm.trans T).trans a₂ := by
    simp only [chart, dDQ, cm3, a₁, a₂, T,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc]
  rw [heq]
  have h₁ : Qk (𝓡 n) (𝓡 n) ∞ a₁.symm a₁.target := contMDiffOn_chart_symm
  have h₂ : Qk (𝓡 n) (𝓡 n) ∞ a₂ a₂.source := contMDiffOn_chart
  have hT : Qk (𝓡 n) (𝓡 n) ∞ T T.source :=
    d₁.pjE d₂ z₁ z₂
  have fO : Qk (𝓡 n) (𝓡 n) ∞ (a₁.symm.trans T) (a₁.symm.trans T).source := by
    exact hT.comp (h₁.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
  have ajC : Qk (𝓡 n) (𝓡 n) ∞ ((a₁.symm.trans T).trans a₂)
      ((a₁.symm.trans T).trans a₂).source := by
    exact h₂.comp (fO.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
  exact contMDiffOn_iff_contDiffOn.mp ajC
end Poincare.air.alU.ar7
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Poincare.air.alU
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
theorem wwS
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g₀ : RiemannianMetric n M) (D₀ : aO g₀)
    (hcomplete : mC g₀) (hsec : D₀.ahW) (p : M)
    (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k) (hQzero : Tendsto Q atTop (𝓝 0))
    (g : ℕ → RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    {r S : ℝ} (hr : 0 < r) (azm : r < 1 / 8) (hrS : r < S) :
    letI := g₀.toMetricSpace
    let hc := g₀.a4u D₀ hcomplete hsec p
    let L := fun k => 1 / Real.sqrt (Q k)
    ∀ (η : ℕ → awm p)
      (Φ : ℕ → ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞)
      (δ : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ k j, (Φ k j).source = Metric.ball 0 S ∧
        (Φ k j).target = (ac3 g₀ (Q k) (hQ k)).ball (ai6 (η j) (L k)) S ∧
        Φ k j 0 = ai6 (η j) (L k) ∧
        ∀ x ∈ Metric.ball 0 S,
          (ac3 g₀ (Q k) (hQ k)).edist (ai6 (η j) (L k)) (Φ k j x) =
            ENNReal.ofReal ‖x‖) →
      (∀ j, TendstoUniformlyOn
        (fun k (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
          ((ac3 g₀ (Q k) (hQ k)).edist (Φ k j z.1) (Φ k j z.2)).toReal)
        (fun z => ((g j).edist z.1 z.2).toReal) atTop
        (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r)) →
      (∀ i j x, x ∈ Metric.closedBall 0 r → ∀ y, y ∈ Metric.closedBall 0 r →
        Tendsto (fun k => ((ac3 g₀ (Q k) (hQ k)).edist (Φ k i x) (Φ k j y)).toReal)
          atTop (𝓝 (δ i j x y))) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ e : ∀ j, aWB (g j) r → AsymptoticCone p hc,
        (∀ j, Isometry (e j)) ∧
        (∀ i j x y, dist (e i x) (e j y) = δ i j x.val y.val) ∧
        (∀ j, e j ⟨0, Metric.mem_closedBall_self hr.le⟩ = aZY hc (1, η j)) ∧
        (∀ j, Metric.ball (aZY hc (1, η j)) r ⊆ range (e j)) ∧
        ∀ j, TendstoUniformly
          (fun k (x : aWB (g j) r) =>
            ((ac3 g₀ (Q (σ k)) (hQ (σ k))).edist p (Φ (σ k) j x.val)).toReal)
          (fun x => (alk hc (e j x) : ℝ)) atTop := by
  let := g₀.toMetricSpace
  let hc := g₀.a4u D₀ hcomplete hsec p
  let L := fun k => 1 / Real.sqrt (Q k)
  dsimp only
  intro η Φ δ abp hdist mD
  have hL (k : ℕ) : 0 < L k := one_div_pos.mpr (Real.sqrt_pos.mpr (hQ k))
  have jg (k : ℕ) (x y : M) :
      ((ac3 g₀ (Q k) (hQ k)).edist x y).toReal = (g₀.edist x y).toReal / L k := by
    rw [beT, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    dsimp only [L]
    rw [div_div_eq_mul_div, div_one, mul_comm]
  have hcenter (k j : ℕ) :
      ((ac3 g₀ (Q k) (hQ k)).edist p (ai6 (η j) (L k))).toReal = 1 := by
    rw [jg]
    have hrad : (g₀.edist p (ai6 (η j) (L k))).toReal = L k := by
      change dist p (ai6 (η j) (L k)) = L k
      simpa only [b6D, zero_sub, abs_neg, abs_of_pos (hL k)] using
        cm4 (η j) (le_refl 0) (hL k).le
    rw [hrad, div_self (hL k).ne']
  obtain ⟨τ, hτ, hLτ, himage, U, hU, ψ, e, hrel, eSY, he, hlim, hδ, _⟩ :=
    g₀.wwT D₀ hcomplete hsec p Q hQ hQzero
      (fun j k => ai6 (η j) (L k)) (fun k j => Φ k j) g hr azm
      (fun k j => by rw [hcenter]; norm_num)
      (fun k j x hx => (abp k j).2.2.2 x
        (Metric.closedBall_subset_ball hrS hx)) hdist δ mD
  have hε : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have eaJ : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) / 4) (U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_div] using hε.div_const 4
  have aR7 := g₀.wwU
    (fun k => ac3 g₀ (Q (τ k)) (hQ (τ k))) g p hr azm hrS
    (fun k => L (τ k)) hLτ (fun k => jg (τ k)) hc η (fun k => Φ (τ k)) ψ e
    (fun k : ℕ => 1 / ((k : ℝ) + 1)) (fun k : ℕ => (1 / ((k : ℝ) + 1)) / 4)
    (fun k j => (abp (τ k) j).1) (fun k j => (abp (τ k) j).2.1)
    (fun k j => (abp (τ k) j).2.2.1) (fun k j => (abp (τ k) j).2.2.2)
    (fun k => by positivity) hε eaJ himage hrel
    (fun k x y z w hx hy => (eSY k x y z w hx hy).le) he hlim
  obtain ⟨σ, hσ, ads⟩ :=
    wwV hc hU τ hτ L hLτ
      (fun k j (x : aWB (g j) r) => Φ k j x.val)
      (fun k j x => (ψ k j x).val) (fun j x => (e j x).val)
      (fun k : ℕ => (1 / ((k : ℝ) + 1)) / 4) hrel
      (fun j => isometry_subtype_coe.uniformContinuous.comp_tendstoUniformly (hlim j))
  refine ⟨σ, hσ, fun j x => (e j x).val,
    fun j => isometry_subtype_coe.comp (he j), hδ,
    (fun j => (aR7 j).1), (fun j => (aR7 j).2), fun j => ?_⟩
  simpa only [jg, toMetricSpace_dist] using ads j
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter Poincare.Gluing Poincare.air.alU
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
theorem wwz
    {n : ℕ} {X : Type*} [Qt X] {p : X}
    (hc : ap7 p)
    (g : ℕ → RiemannianMetric n (Qa ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r)
    (hbound : ∀ j (x v : Qa ℝ (Fin n)),
      ‖v‖ / 2 ≤ (g j).cV x v ∧ (g j).cV x v ≤ 3 * ‖v‖ / 2)
    (η : ℕ → awm p)
    (hdense : DenseRange (fun j =>
      evH hc (byF hc (η j))))
    (e : ∀ j, aWB (g j) r → AsymptoticCone p hc)
    (he : ∀ j, Isometry (e j))
    (hcenter : ∀ j, e j ⟨0, Metric.mem_closedBall_self hr.le⟩ =
      aZY hc (1, η j))
    (hcover : ∀ j, Metric.ball (e j ⟨0, Metric.mem_closedBall_self hr.le⟩) r ⊆ range (e j)) :
    {a : AsymptoticCone p hc | alk hc a = 1} ⊆
      ⋃ j, range ((g j).cBD hr (e j)) := by
  intro z hz
  obtain ⟨j, hj⟩ := hdense.exists_dist_lt
    (⟨z, hz⟩ : at4 p hc) (by positivity : 0 < r / 8)
  apply mem_iUnion.mpr
  refine ⟨j, (g j).wwA hr (hbound j) (e j) (he j)
    (hcover j) ?_⟩
  change dist z (e j ⟨0, Metric.mem_closedBall_self hr.le⟩) < r / 8
  rw [hcenter]
  exact hj
theorem wwr
    {n : ℕ} {X : Type*} [Qt X] [ProperSpace X] {p : X}
    (hc : ap7 p)
    (g : ℕ → RiemannianMetric n (Qa ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r)
    (hbound : ∀ j (x v : Qa ℝ (Fin n)),
      ‖v‖ / 2 ≤ (g j).cV x v ∧ (g j).cV x v ≤ 3 * ‖v‖ / 2)
    (η : ℕ → awm p)
    (hdense : DenseRange (fun j =>
      evH hc (byF hc (η j))))
    (e : ∀ j, aWB (g j) r → AsymptoticCone p hc)
    (he : ∀ j, Isometry (e j))
    (hcenter : ∀ j, e j ⟨0, Metric.mem_closedBall_self hr.le⟩ =
      aZY hc (1, η j))
    (hcover : ∀ j, Metric.ball (e j ⟨0, Metric.mem_closedBall_self hr.le⟩) r ⊆ range (e j))
    (D : ℕ → ℕ → C(Metric.ball (0 : Qa ℝ (Fin n)) (r / 4) ×
      Metric.ball (0 : Qa ℝ (Fin n)) (r / 4), ℝ))
    (O : avO (fun _ : ℕ => Metric.ball (0 : Qa ℝ (Fin n)) (r / 4)))
    (hrel : ∀ i j x y, O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
    (mD : ∀ i j x y,
      dist ((g i).cBD hr (e i) x) ((g j).cBD hr (e j) y) =
        D i j (x, y)) :
    ∃ f : Quotient O.setoid → AsymptoticCone p hc,
      Topology.IsOpenEmbedding f ∧
      (∀ j x, f (O.include j x) = (g j).cBD hr (e j) x) ∧
      range f = ⋃ j, range ((g j).cBD hr (e j)) ∧
      {a : AsymptoticCone p hc | alk hc a = 1} ⊆ range f ∧
      Qf (f ⁻¹' {a : AsymptoticCone p hc | alk hc a = 1}) := by
  let f := adN.fkM O hrel
    (fun j => (g j).cBD hr (e j)) mD
  have hopen : Topology.IsOpenEmbedding f :=
    adN.wwa O hrel _ mD
      (fun j => (g j).wwB hr (hbound j) (e j) (he j) (hcover j))
  have hrange : range f = ⋃ j, range ((g j).cBD hr (e j)) :=
    adN.wv6 O hrel _ mD
  have hunit : {a : AsymptoticCone p hc | alk hc a = 1} ⊆ range f := by
    rw [hrange]
    exact wwz hc g hr hbound η hdense e he hcenter hcover
  exact ⟨f, hopen, (fun _ _ => rfl), hrange, hunit,
    hopen.isEmbedding.isInducing.isCompact_preimage'
      (pkv hc) hunit⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem wpD
    (hC : ai0.{u})
    (piK : ∀ d : ℕ, 2 ≤ d → ∀ C : d5.{u} d,
      Qs C.carrier → ∀ G : bY d C.carrier (Iic 0),
      (∀ t ≤ 0, mC (G.metric t)) →
      (∀ t ≤ 0, ∀ x, (G.connection t).aaO x) →
      ∀ K : ℝ, 0 ≤ K →
      (∀ t ≤ 0, ∀ x, (G.connection t).iQ x ≤ K) →
      ∀ κ : ℝ, 0 < κ →
      (∀ t ≤ 0, ∀ x, ∀ r : ℝ, 0 < r →
        (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (G.metric t).ball x r,
          (G.connection s).iQ y ≤ r⁻¹ ^ 2) →
        ENNReal.ofReal (κ * r ^ d) ≤ (G.metric t).e6 ((G.metric t).ball x r)) →
      (∃ q, 0 < (G.connection 0).aF q) →
      ∀ t : ℝ, t < 0 → ∀ p,
        ¬ BddAbove (range (fun x =>
          ((G.metric t).edist p x).toReal ^ 2 * (G.connection t).aF x)))
    {n : ℕ} (hn : 2 ≤ n) {M : Type u}
    [Qb M] [T3Space M] [SecondCountableTopology M]
    [Qh M] [Qs M] [Qm M] [Qr M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (aBm : ∃ q, 0 < (F.connection 0).aF q) :
    ∀ t ≤ 0, ∀ p : M, (F.metric t).aEt p = 0 ∧
      Tendsto (fun r : ℝ =>
        ((F.metric t).e6 ((F.metric t).ball p r)).toReal / r ^ n)
        atTop (𝓝 0) := by
  have wpE : ∀ d : ℕ, 2 ≤ d → ∀ C : d5.{u} d,
      Qs C.carrier → ∀ G : bY d C.carrier (Iic 0),
      (∀ t ≤ 0, mC (G.metric t)) →
      (∀ t ≤ 0, ∀ x, (G.connection t).aaO x) →
      ∀ K : ℝ, 0 ≤ K →
      (∀ t ≤ 0, ∀ x, (G.connection t).iQ x ≤ K) →
      ∀ κ : ℝ, 0 < κ →
      (∀ t ≤ 0, ∀ x, ∀ r : ℝ, 0 < r →
        (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (G.metric t).ball x r,
          (G.connection s).iQ y ≤ r⁻¹ ^ 2) →
        ENNReal.ofReal (κ * r ^ d) ≤ (G.metric t).e6 ((G.metric t).ball x r)) →
      (∃ q, 0 < (G.connection 0).aF q) →
      ∀ t ≤ 0, ∀ p, ¬ 0 < (G.metric t).aEt p := by
    apply Nat.le_induction
    · intro C hNC G hc hop K hK hb κ hκ bJg hflat t ht p hv
      let : Qh C.carrier := connectedSpace_iff_univ.mpr C.connected
      let : Qs C.carrier := hNC
      have aFo := piK 2 le_rfl C hNC G hc hop K hK hb κ hκ bJg hflat
        (t - 1) (by linarith) p
      exact wpF hC G hc hop
        hK hb hκ bJg (by linarith : t - 1 < 0) ht (by linarith : t - 1 ≤ t)
        p hv aFo
    · intro d hd ih C hNC G hc hop K hK hb κ hκ bJg hflat t ht p hv
      let : Qh C.carrier := connectedSpace_iff_univ.mpr C.connected
      let : Qs C.carrier := hNC
      have aFo := piK (d + 1) (by omega) C hNC G hc hop K hK hb κ hκ
        bJg hflat (t - 1) (by linarith) p
      obtain ⟨D, wpG, H, base, κ', hκ', hcomp, kq, hnorm, hscalar, z9,
          _, fTD⟩ :=
        wpH (by omega)
          hC G hc hop hK hb hκ bJg (by linarith : t - 1 < 0) ht
          (by linarith : t - 1 ≤ t) p hv aFo
      exact ih D wpG H hcomp kq (4 * (((d + 1 : ℕ) : ℝ)) ^ 2) (by positivity)
        hnorm κ' hκ' fTD ⟨base, hscalar⟩ 0 le_rfl base z9
  let C : d5.{u} n := d5.btL n M
  have hno := wpE n hn C (show NoncompactSpace M from inferInstance)
    F hcomplete yZ K hK hbound κ hκ ark aBm
  intro t ht p
  have m5 (x : M) (v : Qd (𝓡 n) x) :
      0 ≤ (F.connection t).e4 x v v :=
    ((F.connection t).aH9
      (hC.acO n M (F.metric t) (F.connection t)) x (yZ t ht x) v).1
  have abE := (F.metric t).dlz (F.connection t)
    (by omega) (hcomplete t ht) m5 p
  have aKe : 0 ≤ (F.metric t).aEt p := by
    apply ge_of_tendsto abE
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    positivity
  have hzero := le_antisymm (le_of_not_gt (hno t ht p)) aKe
  exact ⟨hzero, by simpa only [hzero] using abE⟩
end PoincareMT.bY
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  bY.aMS bY.aTa
  bY.aK7 bY.aK8 bY.aK9
  cbE ezf
local instance afty {n : ℕ} (C : d5 n) :
    Qh C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qm M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz 3 M} {S : afq K}
set_option maxHeartbeats 800000 in
theorem zg5
    (P : byO.{u}) (L : awI S)
    {t₀ : ℝ} (ht₀ : t₀ < 0) (p : L.convergence.limit.carrier.carrier)
    (aFo : ¬ BddAbove
      (range (L.convergence.limit.flow.connection t₀).aF))
    {η : ℝ} (hη : 0 < η) :
    ∃ (q : ℕ → L.convergence.limit.carrier.carrier) (r : ℕ → ℝ)
      (hQ : ∀ i, 0 < (L.convergence.limit.flow.connection t₀).aF (q i)),
      let F := L.convergence.limit.flow
      let Q := fun i => (F.connection t₀).aF (q i)
      let R := fun i => r i * Real.sqrt (Q i)
      let H := fun i =>
        (F.ulift : bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0)).cCS
          (Q i) (hQ i) t₀
      (∀ i, 0 < r i ∧
        (∀ x ∈ (F.metric t₀).ball (q i) (r i), (F.connection t₀).aF x ≤ 4 * Q i) ∧
        ∀ s ≤ t₀, ∀ x ∈ (F.metric t₀).ball (q i) (r i),
          (F.connection s).iQ x ≤ 36 * Q i) ∧
      Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal) atTop atTop ∧
      Tendsto Q atTop atTop ∧ Tendsto R atTop atTop ∧
      Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal * Real.sqrt (Q i)) atTop atTop ∧
      Tendsto (fun i => r i / ((F.metric t₀).edist p (q i)).toReal) atTop (𝓝 0) ∧
      (∀ i, ((H i).connection 0).aF (ULift.up (q i)) = 1) ∧
      ∃ ν : ℝ, 0 < ν ∧
        (∀ᶠ i in atTop, ENNReal.ofReal ν ≤
          ((H i).metric 0).e6 (((H i).metric 0).ball (ULift.up (q i)) 1)) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < η ∧
          ∃ G : al3
            (fun _ => (d5.btL 3
              (ULift.{u} L.convergence.limit.carrier.carrier)).shrink)
            (fun i t => (H i).shrink.metric (t - δ))
            (fun i => equivShrink (ULift.{u} L.convergence.limit.carrier.carrier)
              (ULift.up (q i))) δ,
            (∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) ∧
            (1 / 2 : ℝ) ≤ 9 * (G.m4.connection 0).iQ G.base ∧
            ((1 / 2 : ℝ) ≤ (G.m4.connection 0).aF G.base ∧
              (G.m4.connection 0).aF G.base ≤ 1) ∧
            (0 < (G.m4.connection 0).iQ G.base ∧
             (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
               (G.m4.connection t).iQ x ≤ 36) ∧
             (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
               (G.m4.connection t).aaO x) ∧
             (letI := G.f9.aTE (G.m4.metric 0)
              ∃ gamma : ℝ → G.f9.carrier, Isometry gamma ∧ gamma 0 = G.base)) ∧
            let V := (G.m4.ulift :
              bY 3 (ULift.{u} G.f9.carrier) (Iio δ))
            ∃ C : d5.{u} 2,
              letI : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
              ∃ A : oz 2 C.carrier,
                A.kappa = K.kappa / 1458 ∧
                Nonempty (bC7 A) ∧
                ∃ e : (C.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯
                    ULift.{u} G.f9.carrier,
                  (∀ t ≤ 0, ∀ (z : C.carrier × ℝ)
                    (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
                    (V.metric t).inner (e z)
                      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
                      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
                        (A.flow.metric t).inner z.1 v.1 w.1 + v.2 * w.2) ∧
                  (∀ t ≤ 0, ∀ x,
                    (A.flow.connection t).iQ (e.symm x).1 =
                      (V.connection t).iQ x) := by
  let : ConnectedSpace L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  obtain ⟨D, hD, lqm⟩ :=
    bY.pgr
      P.curvature (by norm_num : 0 < 2)
  have hη' : 0 < min η (1 / (2 * D)) := lt_min hη (by positivity)
  obtain ⟨q, r, hQ, adh, hd, hQt, hRt, hdQ, hratio, aC5,
    ν, hν, z9, δ, hδ, aBe, qi0, G, hcomplete, bBU, apj,
    oq⟩ :=
      L.zgY
        P ht₀ p aFo hη'
  let F := L.convergence.limit.flow
  let V : bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0) := F.ulift
  let Q := fun i => (F.connection t₀).aF (q i)
  let R := fun i => r i * Real.sqrt (Q i)
  let H := fun i => V.cCS (Q i) (hQ i) t₀
  have htime (i : ℕ) (s : ℝ) (hs : s ∈ Iio (-t₀ * Q i)) : t₀ + s / Q i < 0 := by
    have h := (div_lt_iff₀ (hQ i)).mpr hs
    linarith
  have ko (i : ℕ) (a : ℝ) : Icc a 0 ⊆ interior (Iio (-t₀ * Q i)) := by
    rw [isOpen_Iio.interior_eq]
    intro s hs
    exact hs.2.trans_lt (mul_pos (neg_pos.mpr ht₀) (hQ i))
  have cBz (i : ℕ) (s : ℝ) (hs : s ∈ Iio (-t₀ * Q i)) :
      mC ((H i).metric s) := by
    apply V.dDO
    exact (F.daL _).mpr (L.convergence.limit.complete _ (htime i s hs))
  have cuG (i : ℕ) (s : ℝ) (hs : s ∈ Iio (-t₀ * Q i))
      (x : ULift.{u} L.convergence.limit.carrier.carrier) :
      ((H i).connection s).aaO x := by
    apply V.cJk
    exact (F.cAl _ x).mpr
      (L.convergence.limit.au2 _ (htime i s hs) x.down)
  have hball (i : ℕ) : ((H i).metric 0).ball (ULift.up (q i)) (R i) =
      (V.metric t₀).ball (ULift.up (q i)) (r i) := by
    change (ac3 (V.metric (t₀ + 0 / Q i)) (Q i) (hQ i)).ball _ _ = _
    rw [cJj, zero_div, add_zero]
    dsimp only [R]
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (hQ i)).ne']
  have dpr (i : ℕ) (s : ℝ) (hs : s ≤ 0)
      (x : ULift.{u} L.convergence.limit.carrier.carrier)
      (hx : x ∈ ((H i).metric 0).ball (ULift.up (q i)) (R i)) :
      ((H i).connection s).aF x ≤ 4 := by
    have hst : t₀ + s / Q i ≤ t₀ :=
      add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (hQ i).le)
    have hx' : x.down ∈ (F.metric t₀).ball (q i) (r i) := by
      have := (hball i) ▸ hx
      simpa only [RiemannianMetric.ball, Set.mem_ofPred_eq, V, F.cHT] using this
    have hscalar := (L.convergence.limit.eXR
      L.dFX x.down (hst.trans_lt ht₀) ht₀ hst).trans
        ((adh i).2.1 x.down hx')
    dsimp only [H, bY.cCS]
    rw [bY.dDK, F.bWR]
    have h := mul_le_mul_of_nonneg_left hscalar (inv_nonneg.mpr (hQ i).le)
    calc
      _ ≤ (Q i)⁻¹ * (4 * Q i) := h
      _ = 4 := by
        rw [← mul_assoc, mul_comm _ 4, mul_assoc, inv_mul_cancel₀ (hQ i).ne', mul_one]
  have bfD (i : ℕ) (s : ℝ) (hs : s ≤ 0) :
      ((H i).connection s).aF (ULift.up (q i)) ≤ 1 := by
    have hst : t₀ + s / Q i ≤ t₀ :=
      add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (hQ i).le)
    have hscalar := L.convergence.limit.eXR
      L.dFX (q i) (hst.trans_lt ht₀) ht₀ hst
    dsimp only [H, bY.cCS]
    rw [bY.dDK, F.bWR]
    exact (mul_le_mul_of_nonneg_left hscalar (inv_nonneg.mpr (hQ i).le)).trans_eq
      (inv_mul_cancel₀ (hQ i).ne')
  let A : ℕ → ℝ := fun i => (i : ℝ) + 1
  have hA : Tendsto A atTop atTop := tendsto_atTop_mono
    (fun i => show (i : ℝ) ≤ A i by dsimp [A]; linarith) tendsto_natCast_atTop_atTop
  have fNY := lqm
    (fun _ => d5.btL 3 (ULift.{u} L.convergence.limit.carrier.carrier))
    (fun i => Iio (-t₀ * Q i)) H (fun i => ULift.up (q i)) A R hA hRt
    (fun i => ko i (-A i))
    (fun i s hs => cBz i s (interior_subset (ko i (-A i) hs)))
    (fun i s hs => cuG i s (interior_subset (ko i (-A i) hs)))
    (fun i s hs => dpr i s hs.2) aC5
    (fun i s hs => bfD i s hs.2) hδ aBe.le G
  have hδD : δ * (2 * D) < 1 :=
    (lt_div_iff₀ (by positivity : 0 < 2 * D)).mp
      (qi0.trans_le (min_le_right _ _))
  refine ⟨q, r, hQ, adh, hd, hQt, hRt, hdQ, hratio, aC5,
    ν, hν, z9, δ, hδ, aBe, qi0.trans_le (min_le_left _ _), G,
    hcomplete, bBU, ⟨?_, fNY.2⟩, apj, oq⟩
  linarith [fNY.1]
end awI
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
noncomputable section
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
private theorem zeV
    {C : d5.{0} 3} {T : ℝ} (F : bY 3 C.carrier (Iio T)) (hT : 0 < T)
    (p : C.carrier) (q : ℕ → C.carrier)
    (hcomplete : mC (F.metric 0))
    (hsec : (F.connection 0).ahW)
    (alQ : Tendsto (fun k => ((F.metric 0).edist p (q k)).toReal) atTop atTop)
    (L : al3 (fun _ => C) (fun _ => F.metric) q T)
    (aHw : L.f9.aio (L.m4.metric 0)) :
    letI := L.f9.aTE (L.m4.metric 0)
    ∃ γ : ℝ → L.f9.carrier, Isometry γ ∧ γ 0 = L.base := by
  let : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
  let g := F.metric 0
  let d := fun i => (g.edist p (q (L.subsequence i))).toReal
  let r := fun i => Real.sqrt (d i + 1)
  have hd : Tendsto d atTop atTop := alQ.comp L.ahP.tendsto_atTop
  have hd0 (i : ℕ) : 0 ≤ d i := ENNReal.toReal_nonneg
  have hr (i : ℕ) : 0 < r i := Real.sqrt_pos.mpr (by linarith [hd0 i])
  have qik : Tendsto r atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun i => by linarith) hd)
  have cQ : Tendsto (fun i => r i / d i) atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop qik).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hd))
    have hh' : Tendsto (fun i => (1 / r i) * (1 + 1 / d i)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hh
    apply hh'.congr'
    filter_upwards [hd.eventually_gt_atTop 0] with i hi
    have hsq : r i ^ 2 = d i + 1 := Real.sq_sqrt (by linarith [hd0 i])
    field_simp [(hr i).ne', hi.ne']
    nlinarith [hsq]
  obtain ⟨σ, hσ, s, minus, plus, hs, _, bZz, hbase, aec, aeB, hangle⟩ :=
    g.jMN (F.connection 0) hcomplete hsec
      p (fun i => q (L.subsequence i)) r (fun _ => 1) hr (fun _ => zero_lt_one)
      hd (by simpa only [Real.sqrt_one, mul_one] using hd)
      (by simpa only [Real.sqrt_one, mul_one] using qik) cQ (K := 0) le_rfl
  simp only [beT, Real.sqrt_one, ENNReal.ofReal_one, one_mul]
    at aec aeB hangle
  apply L.lI7
    (C := fun _ => C) (J := fun _ => Iio T) (fun _ => F) hT
    (fun a b hb => Filter.Eventually.of_forall fun _ _ ht => ht.2.trans_lt hb)
    aHw σ hσ minus plus (fun i => (hbase i).1) (fun i => (hbase i).2.1)
    bZz bZz aec aeB hangle
  intro i a ha b hb
  apply g.evA (F.connection 0) hcomplete hsec
    (half_pos (hs i).1) (half_pos (hs i).1) (hbase i).1 (hbase i).2.1
  · intro a ha b hb
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top _ _), aec i a ha b hb]
  · intro a ha b hb
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top _ _), aeB i a ha b hb]
  · exact ha
  · exact hb
namespace apL
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl bY.bZx
  bY.bZy
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qm M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {S : akq 3 M} (G : apL S)
theorem zeW (p : M) (q : ℕ → M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (t : ℝ) (ht : t < 1) :
    Tendsto (fun k => ((G.aED.metric t).edist p (q k)).toReal) atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  let K := {x : M | (G.aED.metric t).edist p x ≤ ENNReal.ofReal R}
  have hK : Qf K := (G.aED.metric t).aEl
    (G.mmB t ht) p R
  obtain ⟨B, hB⟩ := hK.bddAbove_image (S.metric.aSv p).continuousOn
  filter_upwards [alQ.eventually_gt_atTop B] with k hk
  by_contra hnot
  have hdist : ((G.aED.metric t).edist p (q k)).toReal ≤ R :=
    (lt_of_not_ge hnot).le
  have hmem : q k ∈ K := by
    change (G.aED.metric t).edist p (q k) ≤ ENNReal.ofReal R
    rw [← ENNReal.ofReal_toReal ((G.aED.metric t).edist_ne_top p (q k))]
    exact ENNReal.ofReal_le_ofReal hdist
  exact (not_le.mpr hk) (hB (mem_image_of_mem _ hmem))
theorem zeX (p : M) (q : ℕ → M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (L : al3
      (fun _ => afq.a4G (M := M))
      (fun _ => G.aED.shrink.metric)
      (fun k => equivShrink M (q k)) 1)
    (hcomplete : L.f9.aio (L.m4.metric 0))
    (t : ℝ) (ht : t < 1) :
    letI := L.f9.aTE (L.m4.metric t)
    ∃ γ : ℝ → L.f9.carrier, Isometry γ ∧ γ 0 = L.base := by
  let C := afq.a4G (n := 3) (M := M)
  let F : bY 3 C.carrier (Iio (1 - t)) :=
    G.aED.shrink.translate t
      (by
        rintro _ ⟨s, hs, rfl⟩
        change s < 1 - t at hs
        change s + t < 1
        linarith)
      ordConnected_Iio ⟨-t - 1, by change -t - 1 < 1 - t; linarith,
        -t, by change -t < 1 - t; linarith, by linarith⟩
  have zeY : mC (F.metric 0) := by
    change mC (G.aED.shrink.metric (0 + t))
    rw [zero_add]
    exact (G.aED.e8C t).mpr
      (G.mmB t ht)
  have hsec : (F.connection 0).ahW := by
    intro x v w
    apply (F.connection 0).aLF
    change (G.aED.shrink.connection (0 + t)).aaO x
    rw [zero_add]
    exact (G.aED.fMl t x).mpr
      (G.qh8 t ht _)
  have zeZ : Tendsto (fun k => ((F.metric 0).edist
      (equivShrink M p) (equivShrink M (q k))).toReal) atTop atTop := by
    change Tendsto (fun k => ((G.aED.shrink.metric (0 + t)).edist
      (equivShrink M p) (equivShrink M (q k))).toReal) atTop atTop
    simpa only [zero_add, G.aED.cj6, Equiv.symm_apply_apply] using
      G.zeW p q alQ t ht
  have aHw : (L.fqh t).f9.aio
      ((L.fqh t).m4.metric 0) := by
    change L.f9.aio (L.m4.metric (0 + t))
    rw [zero_add]
    exact G.mmH L hcomplete t ht
  have w8 := zeV F (sub_pos.mpr ht) (equivShrink M p)
    (fun k => equivShrink M (q k)) zeY hsec zeZ (L.fqh t) aHw
  change (letI := L.f9.aTE (L.m4.metric (0 + t))
    ∃ γ : ℝ → L.f9.carrier, Isometry γ ∧ γ 0 = L.base) at w8
  rw [zero_add] at w8
  exact w8
end apL
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.apL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qm M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {S : akq 3 M} (G : apL S) {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
def bwy (k : ℕ) (x : L.f9.carrier) : M :=
  (equivShrink M).symm (L.embedding k x)
def bDD (k : ℕ) (x : L.f9.carrier) : ℝ :=
  S.bYa (q (L.subsequence k)) (G.bwy L k x)
theorem j3S (k : ℕ) :
    G.bwy L k L.base = q (L.subsequence k) := by
  simp only [bwy, L.ay7, Equiv.symm_apply_apply]
@[simp] theorem mmL (k : ℕ) :
    G.bDD L k L.base = 0 := by
  rw [bDD, G.j3S,
    S.zfS]
theorem gM0 (k : ℕ) :
    Qk (𝓡 3) (𝓡 3) ∞ (G.bwy L k) (L.exhaustion k) := by
  exact (Poincare.Manifold.buK (𝓡 3) M).symm.contMDiff.comp_contMDiffOn
    (L.aRj k).contMDiffOn
theorem iF0 (k : ℕ) :
    Qk (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (G.bDD L k) (L.exhaustion k) :=
  (S.j3R (q (L.subsequence k))).comp_contMDiffOn
    (G.gM0 L k)
theorem qiF (k : ℕ) (x : L.f9.carrier)
    (hx : x ∈ L.exhaustion k) (v w : Qd (𝓡 3) x) :
    S.metric.inner (G.bwy L k x)
      (mfderiv (𝓡 3) (𝓡 3) (G.bwy L k) x v)
      (mfderiv (𝓡 3) (𝓡 3) (G.bwy L k) x w) =
      bX6 L.f9
        (afq.a4G (M := M))
        (G.aED.shrink.metric 0) (L.embedding k) x v w := by
  let d := (Poincare.Manifold.buK (𝓡 3) M).symm
  have hd := mfderiv_comp x (d.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (((L.aRj k).contMDiffOn.contMDiffAt
      ((L.ae9 k).mem_nhds hx)).mdifferentiableAt (by simp))
  change S.metric.inner (d (L.embedding k x))
    (mfderiv (𝓡 3) (𝓡 3) (d ∘ L.embedding k) x v)
    (mfderiv (𝓡 3) (𝓡 3) (d ∘ L.embedding k) x w) = _
  rw [hd]
  change S.metric.inner _ _ _ = (G.aED.metric 0).inner _ _ _
  rw [G.iFV]
  rfl
theorem iFZ
    (hD : S.connection.adt) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop) :
    Tendsto (fun k => S.bjD (q (L.subsequence k))) atTop atTop :=
  (S.zfT hD p q alQ).comp
    L.ahP.tendsto_atTop
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY.Splitting
open RiemannianMetric
private theorem mm5
    {n : ℕ} {N : Type*} [Qb N]
    [Qc (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    {g h : RiemannianMetric n N} (D : aO g) (E : aO h)
    (heq : g = h) (x : N) : D.aF x = E.aF x := by
  subst h
  simp only [aO.aF, aO.e4, D.bHY E]
variable {M : Type u} [Qb M] [T2Space M] [T3Space M]
  [Qh M] [SecondCountableTopology M] [Qm M] [Qr M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem gM4.ziO
    {F : bY 3 M (Iic 0)} {r φ : M → ℝ} {κ : ℝ}
    {hr : Qn (𝓡 3) 𝓘(ℝ, ℝ) ∞ r}
    {hu : aJ6 (F.connection 0) r}
    (hprod : gM4 F hr hu φ κ)
    (hc : mC (F.metric 0)) (hz : aIC (F.connection 0) r)
    (x : M) : (F.connection 0).aF x = 1 := by
  letI : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun y (_ : y ∈ (⊤ : Opens M)) => awM hu y
  letI := ahu hr (⊤ : Opens M) hreg 2 0
  letI := alx hr (⊤ : Opens M) hreg 2 0
  obtain ⟨hconn, A, _, d7, ⟨cert⟩, hφ, adR, _⟩ := hprod
  letI : Qh (aty r) := hconn
  letI : CompactSpace (aty r) := cert.compact
  have hA (y : aty r) : (A.flow.connection 0).aF y = 1 := by
    have h := (A.flow.connection 0).j38
      hφ adR (cert.cSs 0 le_rfl) y
    norm_num at h
    exact h
  let h := arI hr (⊤ : Opens M) hreg 0 (F.metric 0)
  have hh (y : aty r) : h.abj.aF y = 1 :=
    (mm5 (A.flow.connection 0) h.abj d7 y).symm.trans
      (hA y)
  obtain ⟨_, _, _, Φ, e, _, _, _, _, _, hscalar, _⟩ :=
    dNc hc hr hu hz
  exact (hscalar x).symm.trans (hh (e.symm x).1)
end PoincareMT.bY.Splitting
namespace PoincareMT.apL
open bY.Splitting RiemannianMetric
variable {M : Type u} [Qb M] [T2Space M] [T3Space M]
  [Qh M] [SecondCountableTopology M] [Qm M] [Qr M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {S : akq 3 M} (G : apL S)
theorem ziP
    (hP : byO.{u})
    (x : M) (v w : Qd (𝓡 3) x)
    (hv : S.metric.inner x v v = 1) (hw : S.metric.inner x w w = 1)
    (hvw : S.metric.inner x v w = 0)
    (hzero : S.connection.jW x v w v w = 0) :
    ∀ y : M, (G.flow.connection (-1)).aF y = 1 := by
  obtain ⟨hc, hcard, bJL⟩ :=
    G.qje hP x v w hv hw hvw hzero
  obtain ⟨hc', _, ad5⟩ :=
    G.gM3 hP.curvature x v w hv hw hvw hzero
  letI := azN (G.amX.connection 0) hc
  letI := aEW (G.amX.connection 0) hc
  letI := gM2 hc
  letI := cuA (G.amX.connection 0) hc
  letI : Qm (auR (G.amX.connection 0)) :=
    borel (auR (G.amX.connection 0))
  letI : Qr (auR (G.amX.connection 0)) := ⟨rfl⟩
  obtain ⟨hc0, hr, hu, hz, _⟩ := ad5
  intro y
  have hnonempty : (am7 (G.amX.connection 0) ⁻¹'
      {y}).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    change Nat.card (am7 (G.amX.connection 0) ⁻¹'
      {y}) ≠ 0
    rw [hcard y]
    norm_num)
  obtain ⟨p, hp⟩ := hnonempty
  change am7 (G.amX.connection 0) p = y at hp
  let L := bDb G.amX hc
  let C := Poincare.atD (Qa ℝ (Fin 3)) p
  let F := L.baq p
  letI : SecondCountableTopology C := (F.metric 0).secondCountableTopology
  obtain ⟨_, hrC, huC, hprod⟩ := bJL p
  obtain ⟨_, hcomplete, _, _, hzC⟩ :=
    j35 (L.connection 0) hr hu hz hc0 p
  let q : C := ⟨p, mem_connectedComponent⟩
  have hscalar := hprod.ziO hcomplete hzC q
  rw [L.c0u p 0 q,
    mm0] at hscalar
  change (G.amX.connection 0).aF
    (am7 (G.amX.connection 0) p) = 1 at hscalar
  rw [hp] at hscalar
  have heq : G.amX.metric 0 = G.flow.metric (-1) :=
    G.eze.trans G.drH.symm
  exact (bY.Splitting.mm5
    (G.amX.connection 0) (G.flow.connection (-1)) heq y).symm.trans hscalar
include G in
theorem zhM
    (hP : byO.{u})
    (x : M) (v w : Qd (𝓡 3) x)
    (hv : S.metric.inner x v v = 1) (hw : S.metric.inner x w w = 1)
    (hvw : S.metric.inner x v w = 0)
    (hzero : S.connection.jW x v w v w = 0) :
    ∀ y : M, S.connection.aF y = 1 := by
  intro y
  exact (bY.Splitting.mm5
    (G.flow.connection (-1)) S.connection G.drH y).symm.trans
      (G.ziP hP x v w hv hw hvw hzero y)
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace Poincare.Geometry.Manifold.ahV
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY.Splitting
open RiemannianMetric
variable {M : Type u} [Qb M] [T2Space M] [T3Space M]
  [Qh M] [SecondCountableTopology M] [Qm M] [Qr M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem gM4.zhR
    {F : bY 3 M (Iic 0)} {r φ : M → ℝ} {κ : ℝ}
    {hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r}
    {hu : aJ6 (F.connection 0) r}
    (hprod : gM4 F hr hu φ κ)
    (τ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hτ : Function.Involutive τ)
    (hfree : ∀ x, τ x ≠ x) (ano : ∀ x, r (τ x) = -r x)
    (d7 : ∀ (x : M) (a b : TangentSpace (𝓡 3) x),
      (F.metric 0).inner (τ x) (mfderiv (𝓡 3) (𝓡 3) τ x a)
        (mfderiv (𝓡 3) (𝓡 3) τ x b) = (F.metric 0).inner x a b) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
      ⟨finrank_euclideanSpace_fin⟩
    let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
    letI := ahu hr (⊤ : Opens M) hreg 2 0
    letI := alx hr (⊤ : Opens M) hreg 2 0
    let g := arI hr (⊤ : Opens M) hreg 0 (F.metric 0)
    ∃ s : aty r ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ,
      ∀ x (a b : TangentSpace (𝓡 2) x),
        g.inner x a b = 2 * (ady 2).inner (s x)
          (mfderiv (𝓡 2) (𝓡 2) s x a) (mfderiv (𝓡 2) (𝓡 2) s x b) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
  letI := ahu hr (⊤ : Opens M) hreg 2 0
  letI := alx hr (⊤ : Opens M) hreg 2 0
  obtain ⟨hconn, A, _, hA, ⟨cert⟩, hφ, adR, _⟩ := hprod
  let : ConnectedSpace (aty r) := hconn
  let : CompactSpace (aty r) := cert.compact
  let σ := iF5 hr (awM hu) τ hτ ano
  have hσ : ∀ x (a b : TangentSpace (𝓡 2) x),
      (A.flow.metric 0).inner (σ x) (mfderiv (𝓡 2) (𝓡 2) σ x a)
        (mfderiv (𝓡 2) (𝓡 2) σ x b) = (A.flow.metric 0).inner x a b := by
    rw [hA]
    exact zit hr (awM hu)
      τ hτ ano (F.metric 0) d7
  obtain ⟨s, hs⟩ := ziB
    (A.flow.connection 0) hφ adR (cert.cSs 0 le_rfl) σ hσ
    (zis hr (awM hu) τ hτ ano hfree)
  refine ⟨s, ?_⟩
  intro x a b
  exact (congrArg (fun g : RiemannianMetric 2 (aty r) => g.inner x a b) hA).symm.trans
    (hs x a b)
end PoincareMT.bY.Splitting
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open Proofs.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} [Qb M]
  [Qc E M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem lY7 (N : d9 g) (lambda c : ℝ)
    {z : e8}
    (hz : lambda * z.2 + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v w : aiK z) :
    oP g (N.cO ∘ ayO lambda c) z v w =
      awJ lambda c (oP g N.cO) z v w := by
  have hN := (N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show ayO lambda c z ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from
        ⟨mem_univ _, hz⟩))).mdifferentiableAt (by simp)
  have hA : MDifferentiableAt Ic Ic (ayO lambda c) z :=
    (eUV lambda c).contMDiffAt.mdifferentiableAt (by simp)
  unfold oP awJ
  rw [mfderiv_comp z hN hA]
  simp only [ContinuousLinearMap.comp_apply, ivT, Function.comp_apply]
theorem pIU (N : d9 g)
    (cQ : N.epsilon ≤ 1 / 1200)
    {epsilon lambda c : ℝ} (hepsilon : 0 < epsilon)
    (aHs : 6 * N.epsilon ≤ epsilon) (q : aZ)
    (hc : c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (aaY : 0 ≤ lambda)
    (jg : (N.scale ^ 2 * N.connection.aF (N.cO (q, c))) *
      lambda ^ 2 = 1)
    (hdomain : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      lambda * s + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    acF epsilon 0 (fun z v w =>
      N.connection.aF (N.cO (q, c)) *
        oP g (N.cO ∘ ayO lambda c) z v w) := by
  let beta := N.scale ^ 2 * N.connection.aF (N.cO (q, c))
  let B : e8 → V →L[ℝ] V →L[ℝ] ℝ := fun z =>
    let G : E →L[ℝ] E →L[ℝ] ℝ := g.inner (N.cO z)
    let L : V →L[ℝ] E := mfderiv Ic (𝓡 3) N.cO z
    N.scale⁻¹ ^ 2 • G.bilinearComp L L
  obtain ⟨g1, D1, U, hU, hpU, hcoeff, hscalar⟩ :=
    xDG N q hc
  have lZ := xFM N.epsilon_pos cQ hepsilon aHs
    B N.aj0.close g1 D1 q hU hcoeff c hc hpU hscalar.symm aaY jg hdomain
  have heq (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
      (v w : aiK z) :
      beta * awJ lambda c (fun z v w => B z v w) z v w =
        N.connection.aF (N.cO (q, c)) *
          oP g (N.cO ∘ ayO lambda c) z v w := by
    rw [lY7 N lambda c (hdomain z.2 hz)]
    change (N.scale ^ 2 * N.connection.aF (N.cO (q, c))) *
      (N.scale⁻¹ ^ 2 * _) = _
    field_simp [N.iO.ne']
    rfl
  refine ⟨lZ.1.congr_cylinder heq, ?_⟩
  obtain ⟨bound, hbound, nQ⟩ := lZ.2
  refine ⟨bound, hbound, fun z hz => ?_⟩
  rw [← nD.lNm heq 0 _ hz]
  exact nQ z hz
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private theorem xHn {gamma epsilon : ℝ}
    (kN : 0 < gamma) (aHs : 6 * gamma ≤ epsilon) :
    -gamma⁻¹ < gamma⁻¹ - (101 / 100 : ℝ) * epsilon⁻¹ ∧
    gamma⁻¹ - (101 / 100 : ℝ) * epsilon⁻¹ ≤
      gamma⁻¹ - (99 / 100 : ℝ) * epsilon⁻¹ ∧
    gamma⁻¹ - (99 / 100 : ℝ) * epsilon⁻¹ < gamma⁻¹ := by
  have he : epsilon⁻¹ ≤ gamma⁻¹ / 6 := by
    have hge : gamma * 6 ≤ epsilon := by linarith
    calc
      epsilon⁻¹ = 1 / epsilon := by rw [one_div]
      _ ≤ 1 / (gamma * 6) := one_div_le_one_div_of_le
        (mul_pos kN (by norm_num)) hge
      _ = gamma⁻¹ / 6 := by field_simp
  have hL : 0 < gamma⁻¹ := inv_pos.mpr kN
  have aqp : 0 < epsilon⁻¹ := by
    have : 0 < epsilon := by linarith
    exact inv_pos.mpr this
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith
theorem xzs (N : d9 g)
    (cQ : N.epsilon ≤ 1 / 1200)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (aHs : 6 * N.epsilon ≤ epsilon) (q : aZ) :
    ∃ c lambda b : ℝ,
      c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
      0 < lambda ∧
      lambda = (N.scale ^ 2 * N.connection.aF
        (N.cO (q, c))) ^ (-1 / 2 : ℝ) ∧
      c + lambda * epsilon⁻¹ = N.epsilon⁻¹ ∧
      b = c - lambda * epsilon⁻¹ ∧
      -N.epsilon⁻¹ < b ∧ b < N.epsilon⁻¹ := by
  have he : epsilon⁻¹ ≤ N.epsilon⁻¹ / 6 := by
    have hge : N.epsilon * 6 ≤ epsilon := by linarith
    calc
      epsilon⁻¹ = 1 / epsilon := by rw [one_div]
      _ ≤ 1 / (N.epsilon * 6) := one_div_le_one_div_of_le
        (mul_pos N.epsilon_pos (by norm_num)) hge
      _ = N.epsilon⁻¹ / 6 := by field_simp
  let L := N.epsilon⁻¹
  let e := epsilon⁻¹
  let a := L - (101 / 100 : ℝ) * e
  let b0 := L - (99 / 100 : ℝ) * e
  have aqp : 0 < epsilon⁻¹ := inv_pos.mpr hepsilon
  have hJ := xHn N.epsilon_pos aHs
  have hsub (c : ℝ) (hc : c ∈ Icc a b0) :
      c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    dsimp [a, b0, L, e] at hc ⊢
    have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
    rcases hc with ⟨hca, hcb⟩
    have hcpos : 0 < c := by nlinarith [hca, hL, he]
    constructor
    · linarith
    · nlinarith [hcb, aqp]
  let lam : ℝ → ℝ := fun c =>
    (N.scale ^ 2 * N.connection.aF (N.cO (q, c))) ^
      (-1 / 2 : ℝ)
  have xHo : Qo lam (Icc a b0) := by
    apply (xyq N cQ q).mono
    intro c hc
    exact hsub c hc
  let f : ℝ → ℝ := fun c => c + lam c * e
  have hfcont : Qo f (Icc a b0) :=
    (continuousOn_id.add (xHo.mul continuousOn_const)).congr
      (fun _ _ => by rfl)
  have rP := hJ
  have hfa : f a ≤ L := by
    have hla := fXI cQ
      (fnb N cQ q
        (hsub a ⟨le_rfl, rP.2.1⟩))
    change a + lam a * e ≤ L
    dsimp [a, e, L, lam]
    nlinarith [hla.2.2.2, aqp]
  have hfb : L ≤ f b0 := by
    have hlb := fXI cQ
      (fnb N cQ q
        (hsub b0 ⟨rP.2.1, le_rfl⟩))
    change L ≤ b0 + lam b0 * e
    dsimp [b0, e, L, lam]
    nlinarith [hlb.2.2.1, aqp]
  have himg : L ∈ f '' Icc a b0 := by
    apply (intermediate_value_Icc rP.2.1 hfcont)
    exact ⟨hfa, hfb⟩
  obtain ⟨c, hc, hfc⟩ := himg
  let lambda := lam c
  let b := c - lambda * e
  have hcb : b = c - lambda * epsilon⁻¹ := by rfl
  have hcl : c + lambda * epsilon⁻¹ = N.epsilon⁻¹ := by
    exact hfc
  have hbound : b ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    have hl := fXI cQ
      (fnb N cQ q (hsub c hc))
    have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
    have hle : epsilon⁻¹ ≤ N.epsilon⁻¹ / 6 := he
    change -N.epsilon⁻¹ < c - lam c * epsilon⁻¹ ∧
      c - lam c * epsilon⁻¹ < N.epsilon⁻¹
    dsimp [lam]
    rcases hc with ⟨lZ3, pLx⟩
    dsimp [a, b0, L, e] at lZ3 pLx
    have hcpos : 0 < c := by nlinarith [lZ3, hL, he]
    constructor <;> nlinarith [hl.2.2.1, hl.2.2.2, lZ3, pLx, he, aqp, hcpos]
  refine ⟨c, lambda, b, hsub c hc,
    (fXI cQ
      (fnb N cQ q (hsub c hc))).2.1,
    rfl, hcl, hcb, hbound.1, hbound.2⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem xyB (N : d9 g)
    (cQ : N.epsilon ≤ 1 / 1200) {y : M} (hy : y ∈ N.carrier) :
    (1 / 4 : ℝ) ≤ N.scale ^ 2 * N.connection.aF y := by
  have hz := (N.aa3 y hy).2
  have h := fnb N cQ
    (N.dD y).1 hz
  rw [show N.cO ((N.dD y).1, (N.dD y).2) = y
    from M36.bk7 N hy] at h
  have hlo := (abs_le.mp h).1
  linarith
theorem pID (N : d9 g)
    (cQ : N.epsilon ≤ 1 / 1200) {y : M} (hy : y ∈ N.carrier)
    {r : ℝ} (hr : 0 < r)
    (hbounded : BddAbove (N.connection.aF '' g.ball y r))
    (hnormal : aem g N.connection (g.ball y r) = r⁻¹ ^ 2) :
    r ≤ 2 * N.scale := by
  have hcenter : y ∈ g.ball y r := by
    let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 3) y y < ENNReal.ofReal r
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr hr
  have jvH : N.connection.aF y ≤ r⁻¹ ^ 2 := by
    rw [← hnormal]
    have h := le_csSup hbounded (mem_image_of_mem N.connection.aF hcenter)
    simpa only [aem, image_eq_range] using h
  have hfloor := xyB N cQ hy
  have hmul := mul_le_mul_of_nonneg_left jvH (sq_nonneg N.scale)
  have hnonneg : 0 ≤ N.scale * r⁻¹ := mul_nonneg N.iO.le (inv_nonneg.mpr hr.le)
  have hdiv : (1 / 2 : ℝ) ≤ N.scale / r := by
    have ad7 : (1 / 2 : ℝ) ≤ N.scale * r⁻¹ := by
      apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hnonneg).mp
      nlinarith only [hfloor, hmul]
    simpa only [div_eq_mul_inv] using ad7
  have h := (le_div_iff₀ hr).mp hdiv
  linarith
variable [T3Space M] [SecondCountableTopology M] [Qm M] [Qr M]
theorem xyC (N : d9 g)
    (cQ : N.epsilon ≤ 1 / 1200) {y : M} (hy : y ∈ N.lK)
    {r : ℝ} (hr : 0 < r) (bn5 : r ≤ 2 * N.scale) :
    ENNReal.ofReal (r ^ 3 / 432) ≤ m7 g (g.ball y r) := by
  have agO := (M36.b2a N).mp hy
  have hinv : (1200 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := inv_anti₀ N.epsilon_pos cQ
    norm_num at h
    exact h
  have bHz : N.cO ((N.dD y).1, (0 : ℝ)) = y := by
    rw [← agO.2]
    exact M36.bk7 N agO.1
  rw [← bHz]
  exact pIE N (N.dD y).1
    (by linarith) (by linarith) hr bn5
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xEP
    (S : afB.{u}) {aXv : ℝ} (cnI : 0 < aXv) :
    ∃ Q0 R : ℝ, 0 < Q0 ∧ S.n5.s9.radius + 5 < R ∧
      ∀ A : ℝ, R ≤ A → ∀ eta : ℝ, 0 < eta → eta ≤ 1 / 1000 →
        ∃ delta : ℝ, 0 < delta ∧
        ∀ (F : kW.{u}), F.n5 = S.n5 →
          F.aj5 = S.constants →
          F.parameters.epsilon = S.setup.epsilon → F.parameters.C = S.setup.C →
        ∀ model : anL F.n5,
          HEq model S.apM.agW.flow →
        ∀ (W : al9 F) (H : apc W) {base Q r : ℝ}
          (ht : base ∈ H.generalized.interval), 0 < base → 0 < Q →
          ai7 F → apl F (Ico 0 base) r → r⁻¹ ^ 2 ≤ Q →
        ∀ x : (H.generalized.slice base).carrier,
          H.generalized.scalar ⟨base, x⟩ = Q → Q0 ≤ Q →
        ∀ (hT : base ∈ F.lG), ∀ [Nonempty (F.slice base).carrier],
          F.parameters.delta base ≤ delta →
        ∀ (i : Fin (F.event base hT).w6) (y : (F.slice base).carrier),
          y ∈ (F.metric base).ball (H.history.forward base ht x) (aXv / Real.sqrt Q) →
          y ∈ ((F.event base hT).caps i).carrier →
          ∃ j : Fin (F.event base hT).w6,
            ∃ e : rJ F (F.slice base) base ((F.parameters.h base)⁻¹ ^ 2)
                (Icc 0 0)
                ((F.metric base).ball ((F.event base hT).caps j).tip
                  (A * F.parameters.h base)),
              ∃ initial : asT F base hT j A,
                atT F model A eta e initial.chart ∧
                (∀ hs w, w ∈ (F.metric base).ball ((F.event base hT).caps j).tip
                  (A * F.parameters.h base) → HEq (e.forward 0 hs w) w) ∧
                ((F.metric base).ball (H.history.forward base ht x) (aXv / Real.sqrt Q) ⊆
                  (F.metric base).ball ((F.event base hT).caps j).tip
                    (R * F.parameters.h base)) ∧
                ∃ z ∈ F.n5.metric.ball 0 A,
                  initial.chart z = H.history.forward base ht x ∧
                  F.n5.metric.edist 0 z ≤ ENNReal.ofReal (2 * R) := by
  obtain ⟨Q0, R, aeY, hQ0, hR, aPB, capture⟩ :=
    xyH S cnI.le
  have aja : 0 < R := by linarith [S.n5.s9.radius_pos]
  refine ⟨Q0, R, hQ0, hR, ?_⟩
  intro A hRA eta jh auU
  have hA : 0 < A := aja.trans_le hRA
  obtain ⟨awi, bov, birth⟩ :=
    lYY S.n5 S.constants hA jh
  let delta := min aeY awi
  refine ⟨delta, lt_min aPB bov, ?_⟩
  intro F z5 bsQ hepsilon hC model oq W H base Q r ht hbase hQ
    ab5 aya ap3 x jg abo hT hn cQ i y hy bqO
  obtain ⟨j, w7⟩ := capture F z5 bsQ hepsilon hC W H ht hbase hQ
    ab5 aya ap3 x jg abo hT
      (cQ.trans (min_le_left _ _)) i y hy bqO
  have bMt : model.base.lifetime = 1 := by
    have hpair : (⟨F.n5, model⟩ :
        Σ g : k5, anL g) =
        ⟨S.n5, S.apM.agW.flow⟩ :=
      Sigma.ext z5 oq
    exact (congrArg (fun p : Σ g : k5, anL g =>
      p.2.base.lifetime) hpair).trans S.apM.agW.aNY
  obtain ⟨e, initial, comparison, based⟩ := birth F z5 bsQ model bMt
    base hT (cQ.trans (min_le_right _ _)) j
  have hcenter : H.history.forward base ht x ∈
      (F.metric base).ball (H.history.forward base ht x) (aXv / Real.sqrt Q) := by
    change (F.metric base).edist _ _ < ENNReal.ofReal (aXv / Real.sqrt Q)
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr (div_pos cnI (Real.sqrt_pos.mpr hQ))
  obtain ⟨z, hz, hzp, hzR⟩ := iwE aja hRA
    jh auU e initial comparison (show (0 : ℝ) ∈ Icc 0 0 from ⟨le_rfl, le_rfl⟩)
      (based _) (w7 hcenter)
  exact ⟨j, e, initial, comparison, based, w7, z, hz, hzp, hzR⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open Proofs.wI
theorem pKy
    (P : aqZ.{u}) {g0 : k5}
    (standard : agj g0)
    {aXv K c : ℝ} (cnI : 0 ≤ aXv) (hK : 0 < K) (hc : 0 < c) :
    ∃ azj aIQ aI8 : ℝ,
      1 / 2 < azj ∧ azj < aIQ ∧ aIQ < 1 ∧
      g0.s9.radius + 5 < aI8 ∧
      ∀ cnJ : ℝ, ∃ A adu aeY : ℝ,
        cnJ < A ∧ aI8 < A ∧
        g0.s9.radius + 5 < A ∧ 0 < adu ∧ adu ≤ 1 / 2 ∧
        0 < aeY ∧
        ∀ (F : kW.{u}), F.n5 = g0 →
        ∀ (O dqC : adG F), HEq O.anT standard.flow →
          ai7 F →
        ∀ {constants : agd} (setup : a76 constants)
          {start nO aKn : ℝ},
          cbR setup F dqC start nO aKn → aKn ≤ aeY →
          O.H ∈ abg dqC ∩ Ici start →
        ∀ {Q a : ℝ} (ha : a ∈ Ico (-1 : ℝ) 0) (p : (F.slice O.H).carrier),
        ∀ E : rJ F (F.slice O.H) O.H Q (Icc a 0)
            ((F.metric O.H).ball p (aXv / Real.sqrt Q)),
          (∀ hs x, x ∈ (F.metric O.H).ball p (aXv / Real.sqrt Q) →
            HEq (E.forward 0 hs x) x) →
          (∀ s (hs : s ∈ Icc a 0),
            ∀ x ∈ (F.metric O.H).ball p (aXv / Real.sqrt Q),
              (F.connection (O.H + s / Q)).aF
                (E.forward s hs x) ≤ K * Q) →
          let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
          let t := O.H + a / Q
          let d := (O.H - t) / (F.parameters.h t) ^ 2
          (∀ x ∈ (F.metric O.H).ball p (aXv / Real.sqrt Q),
            ∀ v : TangentSpace (𝓡 3) x,
            (F.metric t).inner (E.forward a bottom x)
                (mfderiv (𝓡 3) (𝓡 3) (E.forward a bottom) x v)
                (mfderiv (𝓡 3) (𝓡 3) (E.forward a bottom) x v) ≤
              2 * (F.metric O.H).inner x v v) →
          ∀ (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
          ∀ (i : Fin (F.event t hT).w6) (contact : (F.slice O.H).carrier),
            contact ∈ (F.metric O.H).ball p (aXv / Real.sqrt Q) →
            E.forward a bottom contact ∈ ((F.event t hT).caps i).carrier →
            (F.parameters.h t) ^ 2 ≤ 1 →
          ∀ eta : ℝ, 0 < eta → eta ≤ adu →
            (∀ (J : Set ℝ) (V : Set (F.slice t).carrier)
              (f : rJ F (F.slice t) t
                ((F.parameters.h t)⁻¹ ^ 2) J V)
              (initial : asT F t hT i A),
              atT F O.anT A eta f initial.chart →
              ∀ (s : ℝ) (hs : s ∈ J), s ≤ aIQ →
              ∀ z ∈ F.n5.metric.ball 0 A,
                c / (2 * (1 - s) * (F.parameters.h t) ^ 2) ≤
                  (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
                    (f.forward s hs (initial.chart z))) →
            bJn F O t hT i A eta aIQ →
            0 < d ∧ d < azj ∧
              ∃ closed : rJ F (F.slice t) t
                  ((F.parameters.h t)⁻¹ ^ 2) (Icc 0 d)
                  ((F.metric t).ball ((F.event t hT).caps i).tip
                    (A * F.parameters.h t)),
                ∃ initial : asT F t hT i A,
                  atT F O.anT A eta closed initial.chart ∧
                  (∀ hs z, z ∈ (F.metric t).ball ((F.event t hT).caps i).tip
                    (A * F.parameters.h t) → HEq (closed.forward 0 hs z) z) ∧
                  (∀ x ∈ (F.metric O.H).ball p (aXv / Real.sqrt Q),
                    E.forward a bottom x ∈
                      (F.metric t).ball ((F.event t hT).caps i).tip
                        (aI8 * F.parameters.h t)) ∧
                  (∀ x ∈ (F.metric O.H).ball p (aXv / Real.sqrt Q),
                    E.forward a bottom x ∈
                      (F.metric t).ball ((F.event t hT).caps i).tip
                        (A * F.parameters.h t)) ∧
                  ∀ htop x, x ∈ (F.metric O.H).ball p (aXv / Real.sqrt Q) →
                    HEq (closed.forward d htop (E.forward a bottom x)) x := by
  obtain ⟨azj, aIQ, ht1, bA2, ht2, _hsigma, _hsigma1, apU⟩ :=
    lX1 hc zero_le_one hK.le
  obtain ⟨A0, hA0, w7⟩ :=
    xEb g0 cnI hK hc
  refine ⟨azj, aIQ, A0, ht1, bA2, ht2, hA0, ?_⟩
  intro cnJ
  obtain ⟨A, adu, aeY, _hApos, d55, aqQ, a5R, aPB, iv1⟩ :=
    lXT P standard
      (by linarith only [ht1]) (bA2.trans ht2) (max A0 cnJ)
  have bna : A0 < A := (le_max_left _ _).trans_lt d55
  have hRA : cnJ < A := (le_max_right _ _).trans_lt d55
  have hA := hA0.trans bna
  refine ⟨A, adu, aeY, hRA, bna, hA, aqQ, a5R, aPB, ?_⟩
  intro F z5 O dqC oq ab5 constants setup start nO aKn
    aSb hdelta htime Q a ha p E agZ hscalar
  dsimp only
  intro d7 hT hn i contact kS hcap ju eta jh auU hbound aSc
  let U := (F.metric O.H).ball p (aXv / Real.sqrt Q)
  have hU : IsOpen U := M04.bcl _ _ _
  let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
  let t := O.H + a / Q
  let h := F.parameters.h t
  let d := (O.H - t) / h ^ 2
  let V := E.forward a bottom '' U
  let W := (F.metric t).ball ((F.event t hT).caps i).tip (A * h)
  have hQ := E.iO
  have hh : 0 < h :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have htH : t < O.H := by
    dsimp only [t]
    exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos ha.2 hQ)
  have czu : F.n5.s9.radius + 5 < A :=
    z5.symm ▸ hA
  have hfloor := fm5 O hT i
    (by linarith only [ht1, bA2]) czu htH hbound aSc
    (E.forward a bottom contact) hcap
  have nT (x : (F.slice O.H).carrier) (hx : x ∈ U) :
      E.forward a bottom x ∈ (F.metric t).ball
        ((F.event t hT).caps i).tip (A0 * h) :=
    w7 F z5 ha.2 p E hT i contact kS hcap hfloor
      (hscalar a bottom contact kS) d7 x hx
  have dE3 (x : (F.slice O.H).carrier) (hx : x ∈ U) :
      E.forward a bottom x ∈ W := by
    have eVe := nT x hx
    change (F.metric t).edist ((F.event t hT).caps i).tip
        (E.forward a bottom x) < ENNReal.ofReal (A0 * h) at eVe
    change (F.metric t).edist ((F.event t hT).caps i).tip
        (E.forward a bottom x) < ENNReal.ofReal (A * h)
    exact eVe.trans_le
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right bna.le hh.le))
  have aoM := lX2 O E hU ha.2 hT i czu hK.le
    ht1 bA2 ht2 apU (by linarith only [ha.1]) contact kS hcap
      (fun s hs => hscalar s hs contact kS) hbound aSc
  have cyy : d < azj := by
    apply (div_lt_iff₀ (sq_pos_of_pos hh)).mpr
    apply (mul_lt_mul_iff_right₀ hQ).mp
    calc
      Q * (O.H - t) = -a := by dsimp only [t]; field_simp [hQ.ne']; ring
      _ < azj * (Q * h ^ 2) := aoM
      _ = Q * (azj * h ^ 2) := by ring
  obtain ⟨hd, f, cJV, iv2⟩ :=
    Proofs.je.pHR E hU ha.2 h hh agZ
  have hyV : E.forward a bottom contact ∈ V := mem_image_of_mem _ kS
  obtain ⟨e, initial, comparison, fm6⟩ :=
    Proofs.je.lXN O hT i czu V f cJV
      (E.forward a bottom contact) hyV hcap (cyy.trans bA2) aSc
  have lB : t + d / (h⁻¹ ^ 2) = O.H := by
    rw [dTP]
    dsimp only [d]
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hh).ne']
    ring
  obtain ⟨closed, hclosed, fm7, _old, _contact⟩ := iv1
    F z5 O.anT oq ab5 dqC setup aSb hdelta t hT hn i d
      hd cyy.le W V e f initial eta jh auU comparison ju
      (lB.symm ▸ htime) fm6 cJV (E.forward a bottom contact)
      (dE3 contact kS) hyV
  refine ⟨hd, cyy, closed, initial, hclosed, fm7, nT, dE3, ?_⟩
  intro htop x hx
  have heq : closed.forward d htop (E.forward a bottom x) =
      f.forward d htop (E.forward a bottom x) := by
    apply rH.ebb closed f hd.le Subset.rfl Subset.rfl
      (E.forward a bottom x) (dE3 x hx) (mem_image_of_mem _ hx)
    exact eq_of_heq ((fm7 _ _ (dE3 x hx)).trans
      (cJV _ _ (mem_image_of_mem _ hx)).symm)
  exact (heq_of_eq heq).trans (iv2 htop x hx)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xCV
    {F : kW.{u}} {base Q tau : ℝ}
    (U : TopologicalSpace.Opens (F.slice base).carrier) (p0 : U)
    (e : rJ F (F.slice base) base Q (Icc (-tau) 0) U)
    (h0 : (0 : ℝ) ∈ Icc (-tau) 0)
    (hid : ∀ y : U, bXS U p0 e h0 y = y.val) :
    ∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y := by
  intro hs y hy
  have hmap := (fmT U p0 e h0).2.2
  have hpoint := congrArg
    (fun z : (t : ℝ) × (U → (F.slice t).carrier) =>
      (⟨z.1, z.2 ⟨y, hy⟩⟩ : (t : ℝ) × (F.slice t).carrier)) hmap
  exact (Sigma.mk.inj hpoint).2.symm.trans (heq_of_eq (hid ⟨y, hy⟩))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {T : ℝ} (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
  (old : bPS F T hT i)
theorem xAI
    (cQ : F.parameters.delta T ≤ 1 / 200) (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0)
    {x : (F.event T hT).terminal.carrier} (hx : x ∈ ((F.event T hT).vP i).b9.carrier) :
    (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) / 4 <
        (F.connection (T + s / (((F.event T hT).vP i).b9.scale⁻¹ ^ 2))).aF
          (old.cylinder.forward s hs x) ∧
      (F.connection (T + s / (((F.event T hT).vP i).b9.scale⁻¹ ^ 2))).aF
          (old.cylinder.forward s hs x) ≤ 2 * (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) := by
  let q := ((F.event T hT).vP i).b9.scale⁻¹ ^ 2
  let R := (F.connection (T + s / q)).aF (old.cylinder.forward s hs x)
  have hq : 0 < q := sq_pos_of_pos (inv_pos.mpr ((F.event T hT).vP i).b9.iO)
  have zL : |R / q - 1 / (1 - s)| ≤ (16 / 5 : ℝ) * F.parameters.delta T :=
    xAJ hT i old cQ s hs hx
  have hden : 0 < 1 - s := by linarith only [hs.2]
  have hlo : (1 / 2 : ℝ) < 1 / (1 - s) :=
    (lt_div_iff₀ hden).mpr (by linarith only [hs.1])
  have hhi : 1 / (1 - s) ≤ (1 : ℝ) :=
    (div_le_iff₀ hden).mpr (by linarith only [hs.2])
  have nW : (1 / 4 : ℝ) < R / q := by
    have h := (abs_le.mp zL).1
    linarith only [h, hlo, cQ]
  have tW : R / q ≤ (2 : ℝ) := by
    have h := (abs_le.mp zL).2
    linarith only [h, hhi, cQ]
  refine ⟨?_, (div_le_iff₀ hq).mp tW⟩
  have h := (lt_div_iff₀ hq).mp nW
  change q / 4 < R
  linarith only [h]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open M36 rH M45
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {C : l5.{u}}
  {g : RiemannianMetric 3 C.carrier} (N : d9 g)
  {origin scale : ℝ} {I : Set ℝ}
  (e : rJ F C origin scale I N.carrier)
theorem lYe (s : ℝ) (hs : s ∈ I)
    (q : aZ) (g1 : RiemannianMetric 3 E) {y : E}
    (hy : y ∈ aL0 N 0)
    (hcoeff : ∀ i j : Fin 3,
      g1.inner y (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh (azP e N.cO s)
        (chartAt E2 q) (lN.wP y) i j)
    (v w : TangentSpace (𝓡 3) y) :
    let f := e.forward s hs ∘ aku N q 0
    g1.inner y v w = scale * (F.metric (origin + s / scale)).inner (f y)
      (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w) := by
  let f := e.forward s hs ∘ aku N q 0
  have hmem : aku N q 0 y ∈ N.carrier := chI N q 0 hy
  have baO := (a9g N q 0 hy).mdifferentiableAt (by simp)
  have yI := ((e.aa6 s hs).contMDiffAt
    (N.rO.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hchain : mfderiv (𝓡 3) (𝓡 3) f y =
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) (aku N q 0 y)).comp
        (mfderiv (𝓡 3) (𝓡 3) (aku N q 0) y) :=
    mfderiv_comp y yI baO
  have d7 : g1.inner y =
      scale • (F.metric (origin + s / scale)).c7 f y := by
    apply cg4
    intro i j
    change g1.inner y (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      scale * (F.metric (origin + s / scale)).inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y (EuclideanSpace.basisFun (Fin 3) ℝ i))
        (mfderiv (𝓡 3) (𝓡 3) f y (EuclideanSpace.basisFun (Fin 3) ℝ j))
    rw [hcoeff]
    have jU : lN.wP y =
        (aDs y, ahr y + 0) := by
      apply Prod.ext
      · rfl
      · exact (add_zero _).symm
    rw [jU]
    have hd (k : Fin 3) : mfderiv (𝓡 3) (𝓡 3) f y
        (EuclideanSpace.basisFun (Fin 3) ℝ k) =
        mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) (aku N q 0 y)
          (mfderiv (𝓡 3) (𝓡 3) (aku N q 0) y
            (EuclideanSpace.basisFun (Fin 3) ℝ k)) :=
      congrArg (fun A => A (EuclideanSpace.basisFun (Fin 3) ℝ k)) hchain
    rw [hd i, hd j, dpN N q 0 hy,
      dpN N q 0 hy]
    have hP (k : Fin 3) : aDs (EuclideanSpace.basisFun (Fin 3) ℝ k) =
        (oK k).1 :=
      congrArg Prod.fst (b1T k)
    simp only [vh, azP, dif_pos hs,
      rJ.abL, bXy, hP,
      f, Function.comp_apply, aku, aw9]
  exact congrArg (fun B => B v w) d7
theorem xyL (s : ℝ) (hs : s ∈ I)
    (q : aZ) (g1 : RiemannianMetric 3 E) (D1 : aO g1)
    {W : Set E} (hW : IsOpen W)
    (hcoeff : ∀ y ∈ W, ∀ i j : Fin 3,
      g1.inner y (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh (azP e N.cO s)
        (chartAt E2 q) (lN.wP y) i j)
    {y : E} (hyW : y ∈ W) (hy : y ∈ aL0 N 0)
    (v w : TangentSpace (𝓡 3) y) :
    let f := e.forward s hs ∘ aku N q 0
    D1.e4 y v w = (F.connection (origin + s / scale)).e4 (f y)
      (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w) := by
  let f := e.forward s hs ∘ aku N q 0
  have hU : IsOpen (W ∩ aL0 N 0) := hW.inter (bjo N 0)
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (W ∩ aL0 N 0) := by
    intro z hz
    have hmem := chI N q 0 hz.2
    have yI := (e.aa6 s hs).contMDiffAt (N.rO.mem_nhds hmem)
    exact (yI.comp z (a9g N q 0 hz.2)).contMDiffWithinAt
  exact D1.ptX (F.connection (origin + s / scale)) e.iO hU hf
    (fun z hz v w => lYe N e s hs q g1 hz.2
      (hcoeff z hz.1) v w) ⟨hyW, hy⟩ v w
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xwb
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ azj aIQ : ℝ,
      1 / 2 < azj ∧ azj < aIQ ∧ aIQ < 1 ∧
      ∀ R : ℝ, ∃ A adu : ℝ, R < A ∧
      S.n5.s9.radius + 5 < A ∧
      0 < adu ∧ adu ≤ 1 / 2 ∧
      ∀ eta : ℝ, 0 < eta → eta ≤ adu →
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
          ∀ (F : kW.{u}) (O : adG F),
            O.H ≤ wO (p.i + 1) →
          ∀ old : apF p F O,
            ayj F → ai7 F →
            aJk p F O nO cutoff →
            (∀ t ∈ abg O ∩ aOG p,
              F.parameters.delta t ≤ cutoff) →
          ∀ T : ℝ, T ∈ Ico (wO p.i) O.H →
            apl F (Ico 0 T) nO →
          ∀ (N : bfY F T F.parameters.epsilon),
            nO⁻¹ ^ 2 ≤ (F.connection T).aF N.b9.center →
          ∀ (U : TopologicalSpace.Opens (F.slice T).carrier),
            (U : Set (F.slice T).carrier) = N.b9.carrier →
          ∀ E : rJ F (F.slice T) T 1
              (Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) U,
            (∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x) →
            (∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
              (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0),
              ∀ x ∈ U,
                HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x)
                  (N.cylinder.forward s hs x)) →
            let a := -(N.b9.scale⁻¹ ^ 2)⁻¹
            let ha : a ∈ Icc a 0 :=
              ⟨le_rfl, neg_nonpos.mpr (inv_pos.mpr N.cylinder.iO).le⟩
            let t := T + a / 1
            let d := (T - t) / (F.parameters.h t) ^ 2
            ∀ (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
            ∀ (i : Fin (F.event t hT).w6) (contact : U),
              E.forward a ha contact.val ∈ ((F.event t hT).caps i).carrier →
              0 < d ∧ d < azj ∧
                ∃ closed : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2)
                    (Icc 0 d)
                    ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)),
                  ∃ initial : asT F t hT i A,
                    atT F
                      (O.aUS old.alW).anT
                      A eta closed initial.chart ∧
                    (∀ hs z, z ∈ (F.metric t).ball ((F.event t hT).caps i).tip
                      (A * F.parameters.h t) → HEq (closed.forward 0 hs z) z) ∧
                    (∀ x ∈ U, E.forward a ha x ∈ (F.metric t).ball
                      ((F.event t hT).caps i).tip (A * F.parameters.h t)) ∧
                    ∀ htop x, x ∈ U →
                      HEq (closed.forward d htop (E.forward a ha x)) x := by
  obtain ⟨c, hc, dE0⟩ :=
    PoincareMT.je.ivX S.apM
  have cQ : p.setup.epsilon ≤ 1 / 200 :=
    p.setup.a3g.trans (min_le_left _ _)
  obtain ⟨azj, aIQ, ht1, bA2, ht2, radii⟩ :=
    xwc
      P S.apM.agW
      p.setup.epsilon_pos cQ hc
  refine ⟨azj, aIQ, ht1, bA2, ht2, ?_⟩
  intro R
  obtain ⟨A, cTo, cCh, hRA, hA, cSW, a5R, dE1, included⟩ := radii R
  have agt : 0 < A := by linarith [S.n5.s9.radius_pos]
  obtain ⟨fm1, d8w, _hetaRHalf, cIr⟩ := dE0 A agt aIQ ht2
  let adu := min cTo fm1
  refine ⟨A, adu, hRA, hA,
    lt_min cSW d8w, (min_le_left _ _).trans a5R, ?_⟩
  intro eta jh auU nO aqL akr
  have lXH : eta ≤ cTo := auU.trans (min_le_left _ _)
  have xwd : eta ≤ fm1 := auU.trans (min_le_right _ _)
  obtain ⟨cTp, eco, cCo, eUX⟩ :=
    PoincareMT.je.ivY S p hp nO aqL akr
      A eta aIQ agt jh (by linarith only [ht1, bA2]) ht2
  let cutoff := min cTp (min cCh (1 / 2))
  have aix : 0 < cutoff := lt_min eco (lt_min dE1 (by norm_num))
  have cCr : cutoff ≤ cTp := min_le_left _ _
  have fXy : cutoff ≤ cCh := (min_le_right _ _).trans (min_le_left _ _)
  have fXz : cutoff ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cutoff, aix, cCr.trans cCo, ?_⟩
  intro F O hH old aGd ab5 next overlap T hT ae8 N tW U hU
    E agZ hagree
  dsimp only
  intro cnz hn i contact kS
  have aIi : 0 < T :=
    (show 0 < wO p.i by unfold wO; positivity).trans_le hT.1
  let raw := O.ecp T aIi hT.2.le
  let dqA : apF p F raw := old.cnD hT.2.le
  let short := raw.aUS dqA.alW
  have z5 : F.n5 = S.n5 := by
    rw [old.alW, hp.ayk, S.brb]
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq : HEq short.anT S.apM.agW.flow :=
    (wI.b2q raw dqA.alW).trans bjw
  have aya : apl F (abg O ∩ Iio T) nO := by
    intro t ht
    exact ae8 t ⟨ht.1.1, ht.2⟩
  have caps := eUX F O hH old aGd ab5 (next.bwg cCr)
    (fun t ht => (overlap t ht).trans cCr) T aIi hT.2.le aya
  let Q := N.b9.scale⁻¹ ^ 2
  let a := -Q⁻¹
  let t := T + a / 1
  have hQ : 0 < Q := N.cylinder.iO
  have aoW : Q = (F.connection T).aF N.b9.center := by
    rw [← N.a9U]
    exact iuQ N.b9
  have acR : wO (p.i - 1) < t := by
    have hb := lVA p aqL akr hT.1
      (show nO⁻¹ ^ 2 ≤ Q by rw [aoW]; exact tW)
    simpa only [t, a, div_one, sub_eq_add_neg] using hb
  have xwe : 0 < wO (p.i - 1) := by
    unfold wO
    positivity
  have htT : t < T := by
    dsimp only [t, a]
    simp only [div_one]
    linarith only [inv_pos.mpr hQ]
  have fm2 : t ∈ abg raw :=
    ⟨(xwe.trans acR).le, htT⟩
  have gHJ : t ∈ abg O :=
    ⟨fm2.1, htT.trans hT.2⟩
  have aSc : bJn F short t cnz i A eta aIQ :=
    caps t cnz fm2 acR.le i
  have scales := old.eTx hH akr next overlap
  have ecq : F.parameters.delta t ≤ 1 / 2 :=
    (scales.bcC t ⟨gHJ, acR.le⟩).trans fXz
  have ecr : (F.parameters.delta t) ^ 2 ≤ 1 := by
    have hd1 : F.parameters.delta t ≤ 1 := by linarith only [ecq]
    simpa only [one_pow] using
      pow_le_pow_left₀ (F.parameters.avI t gHJ.1).le hd1 2
  have hh : 0 < F.parameters.h t := F.parameters.h_pos t gHJ.1
  have ju : (F.parameters.h t) ^ 2 ≤ 1 := by
    have xwf : F.parameters.epsilon ≤ 1 := by linarith [F.parameters.a3g]
    have ecs : F.parameters.r t ≤ 1 :=
      (F.parameters.bd5 t gHJ.1).trans xwf
    have hle : F.parameters.h t ≤ 1 := calc
      _ ≤ F.parameters.delta t ^ 2 * F.parameters.r t := F.parameters.h_le t gHJ.1
      _ ≤ 1 * F.parameters.r t :=
        mul_le_mul_of_nonneg_right ecr (F.parameters.r_pos t gHJ.1).le
      _ = F.parameters.r t := one_mul _
      _ ≤ 1 := ecs
    simpa only [one_pow] using pow_le_pow_left₀ hh.le hle 2
  let N0 : bfY F short.H p.setup.epsilon := {
    b9 := N.b9
    aaX := N.aaX.trans old.aaX
    a9U := N.a9U
    cylinder := N.cylinder
    dpx := N.dpx
    aj0 := by simpa only [old.aaX] using N.aj0 }
  have ao4 : short.H ∈ abg O ∩
      Ici (wO (p.i - 1)) :=
    ⟨⟨aIi.le, hT.2⟩, acR.le.trans htT.le⟩
  let : Nonempty (F.slice (short.H + -(N0.b9.scale⁻¹ ^ 2)⁻¹ / 1)).carrier := hn
  apply included F z5 short O oq ab5 p.setup scales fXy ao4
    N0 U hU E agZ hagree cnz i contact kS ju eta jh lXH
      ?_ aSc
  intro J V f initial comparison s hs hst z hz
  exact cIr F z5 short oq t cnz hn i J V f initial
    (ivQ jh xwd comparison) hh s hs hst z hz
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
theorem xwo (P : alX.{u})
    {F : kW.{u}} {T epsilon : ℝ}
    (N : bfY F T epsilon) (cQ : epsilon ≤ 1 / 200)
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hU : (U : Set (F.slice T).carrier) = N.b9.carrier)
    (E : rJ F (F.slice T) T 1
      (Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) U)
    (agZ : ∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x)
    (hagree : ∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
      (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0),
      ∀ x ∈ U,
        HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x))
    (s : ℝ) (hs : s ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) (x : U) :
    |(F.connection (T + s / 1)).aF (E.forward s hs x.val) /
        (N.b9.scale⁻¹ ^ 2) - 1 / (1 - (N.b9.scale⁻¹ ^ 2) * s)| ≤
      (16 / 5 : ℝ) * epsilon := by
  let Q := N.b9.scale⁻¹ ^ 2
  have hQ : 0 < Q := N.cylinder.iO
  have acR : -Q⁻¹ < (0 : ℝ) := neg_neg_of_pos (inv_pos.mpr hQ)
  have hzero : (0 : ℝ) ∈ Icc (-Q⁻¹) 0 := ⟨acR.le, le_rfl⟩
  have hcenter : N.b9.center ∈ (U : Set (F.slice T).carrier) := by
    rw [hU]
    exact N.b9.abQ N.b9.aay
  obtain ⟨G, yA⟩ := ivR P acR U
    ⟨N.b9.center, hcenter⟩ E
  have yP := gHF U E hzero agZ G
    (fun y v w => (yA 0 hzero y).1 v w)
  obtain ⟨N0, hepsilon, jg, _hconnection, _hcenter0, o7, apV⟩ :=
    gHG N.b9 U hU (G.metric T) (G.connection T) yP
  have avE : ∀ v ∈ Ioc (-1 : ℝ) 0, v / Q ∈ Icc (-Q⁻¹) 0 := by
    intro v hv
    have hp := gHH N hv
    exact ⟨hp.1.le, hp.2⟩
  have acg := ivS N U hU E G
    (fun v hv y w w' => (yA v hv y).1 w w') avE hagree
    N0 hepsilon jg apV
  have cej : aiP N0.epsilon (Ioc (-1 : ℝ) 0)
      (fun v z w w' => Q * oP
        (G.metric (T + v / Q)) N0.cO z w w') := by
    simpa only [jg] using acg
  have lB (v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 0) :
      T + v / Q ∈ Icc (T + -Q⁻¹) (T + 0) := by
    have hlo := div_le_div_of_nonneg_right hv.1 hQ.le
    have hhi : v / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hv.2 hQ.le
    simp only [neg_div, one_div] at hlo
    constructor <;> linarith only [hlo, hhi]
  have u7 : Q * s ∈ Icc (-1 : ℝ) 0 := by
    have hlo := mul_le_mul_of_nonneg_left hs.1 hQ.le
    have hcancel : Q * (-Q⁻¹) = -1 := by field_simp
    rw [hcancel] at hlo
    exact ⟨hlo, mul_nonpos_of_nonneg_of_nonpos hQ.le hs.2⟩
  have cui : T + Q * s / Q = T + s / 1 := by
    rw [mul_div_cancel_left₀ _ hQ.ne', div_one]
  have aY0 : N0.epsilon ≤ 1 / 200 := by
    rw [hepsilon, N.aaX]
    exact cQ
  have hx : x ∈ N0.carrier := o7.symm ▸ mem_univ x
  have h := xxg P.m04 G T N0 aY0 hQ
    lB cej (Q * s) u7 x hx
  rw [cui, (yA s hs x).2.1, hepsilon, N.aaX] at h
  exact h
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open M04
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}}
  (G : ab9 V (acV ⊤))
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : Qe (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem pOy
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    {kappa C : ℝ} (aaS : 0 < kappa)
    (hnc : cCy G.limit kappa) :
    letI : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
    let K : oz 3 G.limit.rS.carrier :=
      (exB P.m04 G.limit kappa aaS hnc).certificate.solution
    ∀ _N : d94 K 0 C,
      ∃ a : ℝ, 0 < a ∧
        (∀ x : G.limit.rS.carrier, ∀ u v : TangentSpace (𝓡 3) x,
          aO.afl (G.limit.flow.metric 0) x u v →
            a < (G.limit.flow.connection 0).oH x u v) ∧
        ∀ᶠ k in atTop,
          let f := bll G F R k
          let g := M13.ado
            ((F (G.subsequence k)).metric
              ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
            (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
          let D := M13.aol
            ((F (G.subsequence k)).connection
              ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
            (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
          G.exhaustion.space k = univ ∧
            f.target = connectedComponent (f G.limit.base) ∧
            0 < aem g D f.target ∧
            ∀ y ∈ f.target, ∀ u v : TangentSpace (𝓡 3) y,
              aO.afl g y u v →
                0 < D.oH y u v ∧
                  C⁻¹ * aem g D f.target < D.oH y u v := by
  let : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
  dsimp only
  intro N
  let : CompactSpace G.limit.carrier.carrier := isCompact_univ_iff.mp N.compact
  let R0 := fjK (G.limit.flow.metric 0) (G.limit.flow.connection 0)
  have hR0 : 0 < R0 := N.c1T
  have hC : 0 < C := N.an2
  obtain ⟨B, hB, b1Q⟩ := N.gCx
  obtain ⟨a, ha, haB⟩ := exists_between (mul_lt_mul_of_pos_right hB hR0)
  have ha0 : 0 < a := (mul_pos (inv_pos.mpr hC) hR0).trans ha
  let eta := (C * a - R0) / 2
  have o8 : R0 < C * a := by
    have h := mul_lt_mul_of_pos_left ha hC
    simpa only [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] using h
  have jh : 0 < eta := by dsimp only [eta]; linarith
  have aby : C⁻¹ * (R0 + eta) < a := by
    calc
      _ < C⁻¹ * (C * a) := mul_lt_mul_of_pos_left (by dsimp only [eta]; linarith)
        (inv_pos.mpr hC)
      _ = a := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  have hsec (x : G.limit.rS.carrier) (u v : TangentSpace (𝓡 3) x)
      (huv : aO.afl (G.limit.flow.metric 0) x u v) :
      a < (G.limit.flow.connection 0).oH x u v :=
    haB.trans_le (b1Q x u v huv.1 huv.2.1 huv.2.2)
  have hbounded : BddAbove (range (G.limit.flow.connection 0).aF) :=
    (isCompact_range
      (nD.atH (G.limit.flow.connection 0)).continuous).bddAbove
  have hscalar (x : G.limit.rS.carrier) :
      (G.limit.flow.connection 0).aF x ≤ R0 :=
    le_csSup hbounded (mem_range_self x)
  refine ⟨a, ha0, hsec, ?_⟩
  filter_upwards [l2s
    G P F R N.compact a hsec jh] with k hk
  let f := bll G F R k
  let g : RiemannianMetric 3
      ((F (G.subsequence k)).slice
        ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k))).carrier :=
    M13.ado ((F (G.subsequence k)).metric
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
      (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
  let D : aO g := M13.aol
    ((F (G.subsequence k)).connection
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
    (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
  have hsource : f.source = univ :=
    (ddH _ _ _ _ _ _).trans hk.1
  have j4 (y : f.target) : D.aF y.val ≤ R0 + eta := by
    have yJ := (hk.2.2 (f.toPartialEquiv.symm y.val)).2.2
    change |D.aF (f.toPartialEquiv (f.toPartialEquiv.symm y.val)) -
      (G.limit.flow.connection 0).aF (f.toPartialEquiv.symm y.val)| < eta at yJ
    rw [f.toPartialEquiv.right_inv y.property] at yJ
    have h := (abs_lt.mp yJ).2
    exact (by linarith [hscalar (f.toPartialEquiv.symm y.val)] :
      D.aF y.val < R0 + eta).le
  have xQB : BddAbove (range (fun y : f.target => D.aF y.val)) :=
    ⟨R0 + eta, by rintro z ⟨y, rfl⟩; exact j4 y⟩
  let y0 : f.target := ⟨f G.limit.base, f.map_source (hsource ▸ mem_univ _)⟩
  have hsup : aem g D f.target ≤ R0 + eta :=
    csSup_le ⟨D.aF y0.val, mem_range_self y0⟩
      (by rintro z ⟨y, rfl⟩; exact j4 y)
  have hpos : 0 < aem g D f.target := by
    have nW : 6 * a ≤ D.aF y0.val := (hk.2.2 G.limit.base).2.1
    exact (mul_pos (by norm_num : (0 : ℝ) < 6) ha0).trans_le
      (nW.trans (le_csSup xQB (mem_range_self y0)))
  refine ⟨hk.1, hk.2.1, hpos, ?_⟩
  intro y hy u v huv
  change g.inner y u u = 1 ∧ g.inner y v v = 1 ∧ g.inner y u v = 0 at huv
  have hall := (hk.2.2 (f.toPartialEquiv.symm y)).1
  change ∀ u v : TangentSpace (𝓡 3) (f.toPartialEquiv (f.toPartialEquiv.symm y)),
    a * aj1 g (f.toPartialEquiv (f.toPartialEquiv.symm y)) u v ≤
      D.jW (f.toPartialEquiv (f.toPartialEquiv.symm y)) u v u v at hall
  rw [f.toPartialEquiv.right_inv hy] at hall
  have adH : a ≤ D.oH y u v := by
    simpa only [aO.oH, aj1, huv.1, huv.2.1,
      huv.2.2, one_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one, div_one]
      using hall u v
  exact ⟨ha0.trans_le adH,
    ((mul_le_mul_of_nonneg_left hsup (inv_pos.mpr hC).le).trans_lt aby).trans_le adH⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : Qe (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xQU
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    (hcompact : Qf (univ : Set G.limit.rS.carrier))
    (a : ℝ) (hsec : ∀ x : G.limit.rS.carrier,
      ∀ u v : Qd (𝓡 3) x,
        aO.afl (G.limit.flow.metric 0) x u v →
          a < (G.limit.flow.connection 0).oH x u v) :
    Qv (fun k x =>
      (M13.aol ((F (G.subsequence k)).connection
        ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))).aF
          (bll G F R k x))
      (G.limit.flow.connection 0).aF atTop univ := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eta jh
  filter_upwards [l2s
    G P F R hcompact a hsec jh] with k hk x _hx
  rw [Real.dist_eq, abs_sub_comm]
  exact (hk.2.2 x).2.2
theorem xQV
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    (hcompact : Qf (univ : Set G.limit.rS.carrier))
    {a : ℝ} (ha : 0 < a) (hsec : ∀ x : G.limit.rS.carrier,
      ∀ u v : Qd (𝓡 3) x,
        aO.afl (G.limit.flow.metric 0) x u v →
          a < (G.limit.flow.connection 0).oH x u v) :
    Qv (fun k x =>
      (M13.aol ((F (G.subsequence k)).connection
        ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))).aF
          (bll G F R k x) ^ (-1 / 2 : ℝ))
      (fun x => (G.limit.flow.connection 0).aF x ^ (-1 / 2 : ℝ))
      atTop univ := by
  let : CompactSpace G.limit.carrier.carrier := isCompact_univ_iff.mp hcompact
  let R0 := fjK (G.limit.flow.metric 0) (G.limit.flow.connection 0)
  let r0 := (G.limit.flow.connection 0).aF
  let r : ℕ → G.limit.rS.carrier → ℝ := fun k x =>
    (M13.aol ((F (G.subsequence k)).connection
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
      (V.scale (G.subsequence k)) (V.aez (G.subsequence k))).aF
        (bll G F R k x)
  have hbounded : BddAbove (range r0) :=
    (isCompact_range
      (nD.atH (G.limit.flow.connection 0)).continuous).bddAbove
  have j4 (x : G.limit.rS.carrier) : r0 x ≤ R0 :=
    le_csSup hbounded (mem_range_self x)
  have jG (x : G.limit.rS.carrier) : 6 * a < r0 x :=
    gG8 (G.limit.flow.connection 0) x a (hsec x)
  have ahM (x : G.limit.rS.carrier) (_hx : x ∈ (univ : Set _)) :
      r0 x ∈ Icc (3 * a) (R0 + 1) := by
    constructor
    · linarith [jG x]
    · linarith [j4 x]
  have cQc : ∀ᶠ k in atTop, ∀ x ∈ (univ : Set G.limit.rS.carrier),
      r k x ∈ Icc (3 * a) (R0 + 1) := by
    filter_upwards [l2s
      G P F R hcompact a hsec zero_lt_one] with k hk x _hx
    have hl : 6 * a ≤ r k x := (hk.2.2 x).2.1
    have he : |r k x - r0 x| < 1 := (hk.2.2 x).2.2
    exact ⟨by linarith, by linarith [(abs_lt.mp he).2, j4 x]⟩
  have afe : Qo (fun s : ℝ => s ^ (-1 / 2 : ℝ))
      (Icc (3 * a) (R0 + 1)) :=
    continuousOn_id.rpow_const (by
      intro x hx
      left
      change x ≠ 0
      linarith [hx.1])
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually cQc ahM
    (isCompact_Icc.uniformContinuousOn_of_continuous afe)
    (xQU G P F R hcompact a hsec)
end PoincareMT.je
end
